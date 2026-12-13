"""Rebuild all mathematical receipts and inputs for the C replays."""
import csv
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cubic
import interpolation as grid
import regression as reg
from regression import require


def inverse(mean, e):
    """Isolate t = |cos E - e| on the physical ray from the equant."""
    q2 = {30: Q(3, 4), 60: Q(1, 4), 120: Q(1, 4), 150: Q(3, 4)}[mean]
    sign = 1 if mean < 90 else -1
    p = [q2 * (1 - e**2), -2 * sign * e * q2, -1]
    (lo, hi), proof = cubic.isolate(p, 1 - sign * e, 16)
    left, right = sorted([e + sign * lo, e + sign * hi])

    # Locate E using decreasing cosine. Forward mean and longitude both
    # increase because their derivatives have numerators 1 ± e cos E.
    a, b = Q(0), Q(180)
    for _ in range(76):
        mid = (a + b) / 2
        u, v = grid.table("sine", abs(90 - mid))
        if mid > 90:
            u, v = -v, -u
        if u > right:
            a = mid
        elif v < left:
            b = mid
        else:
            raise ValueError("unresolved cosine comparison")
    require(grid.table("mean", a, e)[1] < mean < grid.table("mean", b, e)[0],
            "forward mean residual")
    low = grid.table("longitude", a, e)[0]
    high = grid.table("longitude", b, e)[1]

    def angle(u, v):
        r = round(u * 60**9)
        require(u <= v and r == round(v * 60**9), "ambiguous inverse")
        return cubic.sexagesimal(r, 9)

    return dict(horizontal_projection=proof, eccentric_anomaly=angle(a, b),
                longitude=angle(low, high), equation=angle(mean-high, mean-low))


def summary(tsv):
    rows = list(csv.DictReader(tsv.splitlines(), delimiter="\t"))
    require(len(rows) == len(reg.TABLES) * 2 * len(reg.METHODS), "test family")
    result = {}
    for m in (4, 10):
        methods = {}
        for name in reg.METHODS:
            records = [r for r in rows if int(r["changed"]) == m and r["method"] == name]
            require(len(records) == len(reg.TABLES), "missing experiment")
            tp = sum(int(r["tp"]) for r in records)
            fp = sum(int(r["fp"]) for r in records)
            methods[name] = dict(
                recall=str(Q(tp, m * len(records))),
                precision=str(Q(tp, tp + fp)) if tp + fp else "NA",
                false_alarm=str(Q(fp, (reg.N - m) * len(records))),
                max_abs_errors=[str(max(Q(r[field]) for r in records))
                                for field in ("abs_intercept_error", "abs_slope_error")],
                holm_rejections=sum(Q(r["holm"]) <= Q(1, 20) for r in records))
        result[str(m)] = methods
    return result


def stencil_replay(bounds):
    trap = bounds["midpoint_trap"]
    witnesses = [g for by_step in bounds["grids"].values() for g in by_step.values()]
    rows = [(w["nodes_in_sixths"], Q(w["t"])) for w in witnesses + [trap]]
    rows.extend((nodes, t) for _, nodes, t in grid.midpoints(
        Q(trap["step_degrees"]), Q(trap["synthetic_eccentricity"])))
    inputs, outputs = [], []
    for nodes, t in rows:
        n, d = t.numerator, t.denominator
        inputs.append(" ".join(map(str, [*nodes, n, d])))
        denominator = 2*d*d * grid.SCALE
        numerator = grid._quadratic(nodes, t) * denominator
        require(numerator.denominator == 1, "quadratic denominator")
        outputs.append(f"{numerator}/{denominator}")
    return "\n".join(inputs) + "\n", "\n".join(outputs) + "\n"


def replay(destination):
    roots = cubic.certify()
    for degrees in (1, 3):
        a, b = grid.table("sine", degrees)
        lo, hi = map(Q, roots[f"sin{degrees}"]["cell"])
        require(a < lo < hi < b, "series versus algebraic enclosure")
    sin3 = Q(roots["sin3"]["cell"][0])
    digits = cubic.sexagesimal(int(sin3 * 60**20), 20).split(";")[1]
    q = Q(0)
    updates = []
    for _ in range(roots["iteration"]["steps"]):
        z = (sin3 + 4*q**3) * 60**16 // 3
        updates.append(cubic.sexagesimal(z, 16))
        q = Q(z, 60**16)
    require(str(q) == roots["iteration"]["iterate"], "iteration replay")
    require(cubic.binary64(q) == Q(roots["traps"]["input"]), "binary conversion of iterate")
    updates.extend(roots["traps"][k] for k in ("binary64_tenth", "binary64_shifted_scaled"))

    bounds = grid.certify()
    stencils, interpolated = stencil_replay(bounds)
    # Both grids are subsets of the quarter-degree lattice.
    for kind in bounds["grids"]:
        for k in range(721):
            grid._node(grid.table(kind, Q(k, 4)))
    inverse_rows = {str(m): inverse(m, grid.ECCENTRICITY) for m in (30, 60, 120, 150)}
    tables = reg.design(grid.table)
    nodes = "".join(f"{k} {a}\n" for column in tables for k, a in column)
    results = reg.replay(tables)
    receipt = {
        "roots": roots, "interpolation": bounds,
        "inverse_equant_e_1_over_24_by_mean_degrees": inverse_rows,
        "synthetic": {
            "tables": [[kind, str(e) if kind not in ("sine", "chord") else None]
                       for kind, e in reg.TABLES],
            "rows_per_table": reg.N, "assignments_per_test": reg.B,
            "fixed_design": reg.breakdown(), "by_replacements": summary(results),
            "nodes_sha256": sha256(nodes.encode()).hexdigest(),
            "results_sha256": sha256(results.encode()).hexdigest(),
        },
    }
    destination.mkdir()
    for name, body in (
        ("certificate.json", json.dumps(receipt, indent=2, sort_keys=True) + "\n"),
        ("stencils.txt", stencils), ("values.txt", interpolated),
        ("results.tsv", results), ("nodes.txt", nodes),
        ("input.txt", digits.replace(",", " ") + "\n"),
        ("digits.txt", "\n".join(updates) + "\n"),
    ):
        (destination / name).write_bytes(body.encode("ascii"))


if __name__ == "__main__":
    replay(Path(sys.argv[1]))
