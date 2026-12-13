"""Exact fixed-design fits and a conditional randomisation experiment."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from statistics import median

N = 40
X = range(N)
B = 10_000
SWAP = {10: 50, 50: 10, 3: 8, 8: 3, 20: 40, 40: 20}
WEIGHTS = tuple(4 + (10 <= x < 30) for x in X)
METHODS = ("ols", "lad", "sen", "huber", "weighted_huber")
TABLES = (
    ("sine", Q(1, 24)), ("chord", Q(1, 24)),
    ("centre", Q(1, 24)), ("centre", Q(1, 30)),
    ("mean", Q(1, 32)), ("equant", Q(1, 24)),
)
MASK = 2**64 - 1


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def breakdown():
    """Maximal fraction of weighted L1 mass removable at each budget."""
    def share(m, w):
        worst = Q(0)
        for knot in (*X, None):
            mass = sorted(w[i] * (1 if knot is None else abs(i - knot)) for i in X)
            worst = max(worst, Q(sum(mass[-m:]), sum(mass)))
        return worst

    shares = [share(10, WEIGHTS), share(11, WEIGHTS), share(10, [1] * N)]
    require(shares == [Q(1001, 2150), Q(543, 1075), Q(1, 2)], "Huber mass")
    clean = [comb(N - m, 2) for m in (10, 11, 12)]
    require(clean[1] > comb(N, 2) // 2 > clean[2], "slope majority")
    return dict(weighted_mass_10=str(shares[0]), weighted_mass_11=str(shares[1]),
                unweighted_mass_10=str(shares[2]), clean_pairs_10_to_12=clean,
                pairs=comb(N, 2))


def solve(y, w, active):
    # active[i] is zero in the quadratic part, otherwise the residual sign.
    inside = [i for i in X if not active[i]]
    s, t, u = (sum(w[i] * i**k for i in inside) for k in range(3))
    p, q = (sum(w[i] * i**k * (2 * active[i] if active[i] else y[i])
                for i in X) for k in range(2))
    d = s * u - t * t
    require(d > 0, "singular score equations")
    return Q(p * u - q * t, d), Q(s * q - t * p, d)


def huber(y, w, start):
    a, b = start
    for _ in range(80):
        r = [y[i] - a - b * i for i in X]
        active = [(z > 2) - (z < -2) for z in r]
        candidate = solve(y, w, active)
        if (a, b) == candidate:
            score = [w[i] * min(2, max(-2, r[i])) for i in X]
            require(sum(score) == sum(i * score[i] for i in X) == 0, "Huber score")
            require(sum(abs(z) < 2 for z in r) >= 2, "Huber uniqueness")
            return candidate
        a, b = candidate
    raise ValueError("unresolved Huber active set")


def fits(y):
    require(len(y) == N and all(abs(z) <= 3000 for z in y), "fit range")
    slopes = []
    best = None
    for i, j in combinations(X, 2):
        d, p = j - i, y[j] - y[i]
        c = d * y[i] - p * i
        slopes.append(Q(p, d))
        loss = Q(sum(abs(d * y[x] - c - p * x) for x in X), d)
        if best is None or loss < best:
            best, lad = loss, (Q(c, d), Q(p, d))
    b = median(slopes)
    sen = median(y[i] - b * i for i in X), b
    unit = (1,) * N
    return (solve(y, unit, [0] * N), lad, sen,
            huber(y, unit, sen), huber(y, WEIGHTS, sen))


def drift(t, i):
    # Known intercept and slope in sixths, plus bounded deterministic jitter.
    return 7 + i + ((7 * i + 3 * t) % 5 - 2)


def swap(z):
    for power in (1, 60):
        digit = z // power % 60
        if digit in SWAP:
            return z + (SWAP[digit] - digit) * power
    return None


def design(table):
    """Scan the quarter-degree grid once per table, before any assignment."""
    columns = []
    for t, (kind, e) in enumerate(TABLES):
        rows = []
        for k in range(1, 721):
            lo, hi = table(kind, Q(k, 4), e)
            scale = 60**6 * (60 if kind == "sine" else 1)
            a, b = (round(v * scale) for v in (lo, hi))
            require(0 <= a == b <= 180 * 60**6, "ambiguous node")
            clean = a + drift(t, len(rows))
            if swap(clean) is not None:
                rows.append((k, a))
                if len(rows) == N:
                    break
        require(len(rows) == N, "insufficient eligible rows")
        columns.append(rows)
    return columns


def words(seed):
    """SplitMix64. Reject the short initial residue classes before reduction."""
    while True:
        seed = (seed + 0x9e3779b97f4a7c15) & MASK
        z = ((seed ^ (seed >> 30)) * 0xbf58476d1ce4e5b9) & MASK
        z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK
        yield z ^ (z >> 31)


def assignment(stream, m):
    # First m distinct labels of a random order. No need to draw the suffix.
    bits = 0
    while bits.bit_count() < m:
        z = next(stream)
        if z >= (1 << 64) % N:
            bits |= 1 << (z % N)
    return bits


def holm(counts):
    adjusted = [0] * len(counts)
    running = 0
    for left, i in enumerate(sorted(range(len(counts)), key=counts.__getitem__)):
        running = max(running, (len(counts) - left) * (1 + counts[i]))
        adjusted[i] = min(B + 1, running)
    return adjusted


def tail(m, f, tp):
    return Q(sum(comb(f, k) * comb(N - f, m - k) for k in range(tp, min(f, m) + 1)),
             comb(N, m))


HEADER = ("table\tchanged\tmethod\tassigned_hex\tflags_hex\tintercept\tslope\t"
          "abs_intercept_error\tabs_slope_error\ttp\tfp\trecall\tprecision\tfpr\t"
          "null_hash\texceedances\tp\tholm\texact_tail")


def replay(columns):
    records, counts = [], []
    for t, rows in enumerate(columns):
        for m in (4, 10):
            seed = 100 * t + m
            label = assignment(words(seed), m)
            y = []
            for i, (_, ref) in enumerate(rows):
                z = ref + drift(t, i)
                y.append((swap(z) if label >> i & 1 else z) - ref)
            flags, observed = [], []
            for method, (a, b) in zip(METHODS, fits(y), strict=True):
                mask = sum(1 << i for i in X if abs(y[i] - a - b * i) > 4)
                tp, f = (mask & label).bit_count(), mask.bit_count()
                flags.append(mask)
                observed.append(tp)
                records.append([t, m, method, f"{label:010x}", f"{mask:010x}",
                                a, b, abs(a - 7), abs(b - 1), tp, f - tp,
                                Q(tp, m), Q(tp, f) if f else "NA", Q(f - tp, N - m)])
            stream = words(2**63 + seed)
            hits, digest = [0] * len(flags), 0
            for _ in range(B):
                trial = assignment(stream, m)
                digest = (digest * 31 + trial) & MASK
                for j, mask in enumerate(flags):
                    hits[j] += (trial & mask).bit_count() >= observed[j]
            for record in records[-len(flags):]:
                record.append(f"{digest:016x}")
            counts.extend(hits)

    lines = [HEADER]
    for row, hits, adj in zip(records, counts, holm(counts), strict=True):
        m, tp, fp = row[1], row[9], row[10]
        row.extend([hits, Q(hits + 1, B + 1), Q(adj, B + 1), tail(m, tp + fp, tp)])
        lines.append("\t".join(map(str, row)))
    return "\n".join(lines) + "\n"
