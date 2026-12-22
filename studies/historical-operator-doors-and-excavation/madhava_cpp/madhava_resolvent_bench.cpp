#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
template <class F> using V = vector<F>;
using D = V<double>;
void check(bool ok) {
  if (!ok)
    throw runtime_error("numerical check failed");
}
struct Random {
  uint64_t s[4]{};
  Random() {
    uint64_t x = 91;
    for (auto &a : s) {
      auto z = (x += 0x9e3779b97f4a7c15ULL);
      z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
      z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
      a = z ^ (z >> 31);
    }
  }
  double operator()() {
    auto r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
    s[2] ^= s[0];
    s[3] ^= s[1];
    s[1] ^= s[2];
    s[0] ^= s[3];
    s[2] ^= t;
    s[3] = rotl(s[3], 45);
    return double(r >> 11) * 0x1p-52 - 1;
  }
} rng;
// Form Q diag(lam) Q^t by random plane rotations.
D dense(D lam) {
  int n = int(lam.size());
  D m(n * n);
  for (int i = 0; i < n; i++)
    m[i * n + i] = lam[i];
  for (int k = 0; k < 10 * n; k++) {
    int i = k % n, j = (i + 1 + int((rng() + 1) * 0.5 * (n - 1))) % n;
    double a = 3 * rng(), c = cos(a), s = sin(a);
    auto turn = [&](double &x, double &y) {
      double z = c * x - s * y;
      y = s * x + c * y;
      x = z;
    };
    for (int l = 0; l < n; l++)
      turn(m[i * n + l], m[j * n + l]);
    for (int l = 0; l < n; l++)
      turn(m[l * n + i], m[l * n + j]);
  }
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      m[i * n + j] = m[j * n + i];
  return m;
}
template <class F> F dot(const V<F> &x, const V<F> &y) {
  return inner_product(x.begin(), x.end(), y.begin(), F(0));
}
template <class F> void add(V<F> &x, F a, const V<F> &y) {
  for (size_t i = 0; i < x.size(); i++)
    x[i] += a * y[i];
}
template <class F> V<F> applyM(const V<F> &m, const V<F> &x) {
  int n = int(x.size());
  V<F> y(n);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      y[j] += m[i * n + j] * x[i];
  return y;
}
template <class F> V<F> factor(V<F> m, int n, int shift) {
  for (int i = 0; i < n; i++)
    for (int j = 0; j <= i; j++) {
      F v = m[i * n + j] + (i == j ? shift : 0);
      for (int k = 0; k < j; k++)
        v -= m[i * n + k] * m[j * n + k];
      if (i == j)
        check(v > 0);
      m[i * n + j] = i == j ? sqrt(v) : v / m[j * n + j];
    }
  return m;
}
template <class F> V<F> solve(const V<F> &l, V<F> x) {
  int n = int(x.size());
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < i; j++)
      x[i] -= l[i * n + j] * x[j];
    x[i] /= l[i * n + i];
  }
  for (int i = n - 1; i >= 0; i--) {
    for (int j = i + 1; j < n; j++)
      x[i] -= l[j * n + i] * x[j];
    x[i] /= l[i * n + i];
  }
  return x;
}
template <class F, class Op>
V<F> cg(Op op, V<F> r, double tol, int cap, int &steps) {
  V<F> x(r.size()), p = r;
  F rr = dot(r, r);
  double stop = rr * tol * tol;
  for (int k = 0; k < cap && rr > stop; k++) {
    auto q = op(p);
    F alpha = rr / dot(p, q);
    add(x, alpha, p);
    add(r, -alpha, q);
    F next = dot(r, r);
    for (size_t i = 0; i < p.size(); i++)
      p[i] = r[i] + (next / rr) * p[i];
    rr = next;
    steps++;
  }
  return x;
}
volatile double sink;
template <class Fn> long long median(Fn f) {
  array<long long, 5> t{};
  sink = f();
  for (auto &v : t) {
    auto a = chrono::steady_clock::now();
    sink = f();
    v = chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now() -
                                                   a)
            .count();
  }
  sort(t.begin(), t.end());
  return t[2];
}
const D radii{.5, .9, .99, 1, 1.5, 4};
void spectral(ostream *out) {
  for (int d : {16, 64, 256})
    for (double rho : radii)
      for (int n : {0, 2, 4})
        for (int j : {1, 2, 4, 8}) {
          D a(d, rho), x(d);
          for (int i = 0; i < d / 2; i++)
            a[i] = 0;
          auto run = [&]() {
            for (int i = 0; i < d; i++) {
              double u = a[i], b = 1 / (2 + u), t = -u * b, p = 1, v = 0;
              for (int k = 0; k < n; k++) {
                v += p;
                p *= -u;
              }
              for (int k = 0; k < j; k++) {
                v += 2 * b * p;
                p *= t;
              }
              x[i] = v;
            }
            return accumulate(x.begin(), x.end(), 0.);
          };
          run();
          double err = 0;
          for (int i = 0; i < d; i++)
            err = max(err, abs(x[i] - 1 / (1 + a[i])));
          double th = pow(rho, n + j) / ((1 + rho) * pow(2 + rho, j));
          check(abs(err - th) < 1e-12);
          if (out)
            *out << "{\"suite\":\"A\",\"d\":" << d << ",\"rho\":" << rho
                 << ",\"N\":" << n << ",\"j\":" << j << ",\"error\":" << err
                 << ",\"theory\":" << th
                 << ",\"flops\":" << d * (3 + 2 * n + 4 * j)
                 << ",\"ns\":" << median(run) << "},\n";
        }
}
enum Method { Plain, Cached, Inner, Direct, CG, Cheb, Rescue, Restart };
const string names[]{"Neumann", "Cayley",    "InnerCG", "Direct",
                     "CG",      "Chebyshev", "Rescue",  "Restart"};
struct Stats {
  int steps = 0, inner = 0, first_inner = 0;
  double residual = 0;
};
template <class F>
V<F> iterate(Method method, const V<F> &m, const V<F> &l, const V<F> &y,
             double lo, double hi, double tol, Stats &st, int fixed,
             const V<F> &prefix, const V<F> &tail) {
  int d = int(y.size());
  auto op = [&](const V<F> &p) { return applyM(m, p); };
  if (method == Direct) {
    st.steps++;
    return solve(l, y);
  }
  if (method == CG)
    return cg(op, y, tol * .9, 4 * d, st.steps);
  V<F> x(d), r = y, delta(d);
  if (method == Rescue) {
    x = prefix;
    r = tail;
  }
  double stop = dot(y, y) * tol * tol * .81;
  double center = (hi + lo) / 2, h = (hi - lo) / 2, alpha = 0;
  int cap = fixed ? fixed : 4096;
  for (int k = 0; k < cap; k++) {
    if (!fixed && dot(r, r) <= stop)
      break;
    st.steps++;
    if (method == Plain) {
      add(x, F(1), r);
      add(r, F(-1), op(r));
      if (dot(r, r) > 1e24)
        break;
    } else if (method == Cheb) {
      double beta = k ? pow(h * alpha, 2) / (k == 1 ? 2 : 4) : 0;
      alpha = 1 / (center - beta / (k ? alpha : 1));
      for (int i = 0; i < d; i++)
        delta[i] = F(alpha) * r[i] + F(beta) * delta[i];
      add(x, F(1), delta);
      r = y;
      add(r, F(-1), op(x));
    } else {
      auto shifted = [&](const V<F> &p) {
        auto q = op(p);
        add(q, F(1), p);
        return q;
      };
      auto z = method == Inner
                   ? cg(shifted, r, sizeof(F) == 4 ? 1e-6 : 1e-13, 32, st.inner)
                   : solve(l, r);
      if (st.steps == 1)
        st.first_inner = st.inner;
      add(x, F(2), z);
      for (int i = 0; i < d; i++)
        r[i] = 2 * z[i] - r[i];
    }
  }
  return x;
}
template <class F>
Stats bench(ostream *out, string suite, const D &m, const D &rhs, double lo,
            double hi, double tol, Method method, double spike = 0,
            double damp = 0, int j = 0) {
  int d = int(sqrt(m.size())), K = int(rhs.size()) / d;
  V<F> mat(m.begin(), m.end()), l, prefix(d),
      tail(rhs.begin(), rhs.begin() + d);
  if (method == Rescue)
    for (int k = 0; k < 8; k++) {
      add(prefix, F(1), tail);
      add(tail, F(-1), applyM(mat, tail));
    }
  long long setup = 0;
  if (method == Direct || method == Cached || method >= Rescue) {
    setup = median([&]() {
      l = factor(mat, d, method != Direct);
      return l.back();
    });
  }
  V<V<F>> ys, answers(K);
  for (int k = 0; k < K; k++)
    ys.emplace_back(rhs.begin() + k * d, rhs.begin() + (k + 1) * d);
  Stats st;
  auto run = [&]() {
    st = {};
    double sum = 0;
    for (int k = 0; k < K; k++) {
      answers[k] =
          iterate(method, mat, l, ys[k], lo, hi, tol, st, j, prefix, tail);
      sum += accumulate(answers[k].begin(), answers[k].end(), 0.);
    }
    return sum;
  };
  auto ns = median(run);
  for (int k = 0; k < K; k++) {
    D b(rhs.begin() + k * d, rhs.begin() + (k + 1) * d),
        x(answers[k].begin(), answers[k].end());
    auto r = applyM(m, x);
    add(r, -1., b);
    double rel = sqrt(dot(r, r) / dot(b, b));
    check(isfinite(rel));
    st.residual = max(rel, st.residual);
  }
  if (out)
    *out << "{\"suite\":\"" << suite << "\",\"method\":\"" << names[method]
         << "\",\"bits\":" << 8 * sizeof(F) << ",\"d\":" << d << ",\"K\":" << K
         << ",\"lo\":" << lo << ",\"hi\":" << hi << ",\"spike\":" << spike
         << ",\"a\":" << damp << ",\"tol\":" << tol
         << ",\"N\":" << (method == Rescue ? 8 : 0) << ",\"j\":" << j
         << ",\"first_inner\":" << st.first_inner << ",\"prefix_residual\":"
         << (method == Rescue ? sqrt(dot(tail, tail) / dot(ys[0], ys[0])) : 0)
         << ",\"iterations\":" << st.steps << ",\"inner\":" << st.inner
         << ",\"residual\":" << st.residual << ",\"setup_ns\":" << setup
         << ",\"ns\":" << ns << "}";
  return st;
}
D random_rhs(int size) {
  D y(size);
  for (auto &v : y)
    v = rng();
  return y;
}
int main(int argc, char **argv) {
  if (argc == 2 && string(argv[1]) == "--self-test") {
    spectral(nullptr);
    D m = dense({.25, .75, 1., 1.5}), y = random_rhs(4);
    for (auto f : {Direct, CG, Cheb, Cached, Inner})
      check(bench<double>(nullptr, "", m, y, .25, 1.5, 1e-13, f).residual <
            1e-12);
    auto l = factor(m, 4, 1);
    D u(16);
    for (int i = 0; i < 4; i++) {
      D e(4);
      e[i] = 1;
      auto t = solve(l, e);
      auto v = applyM(m, t);
      add(v, -1., t);
      add(v, 1., e);
      for (int k = 0; k < 4; k++)
        u[k * 4 + i] = v[k];
    }
    auto x = solve(l, solve(factor(u, 4, 0), y));
    add(x, -.5, solve(factor(m, 4, 0), y));
    check(2 * sqrt(dot(x, x)) < 1e-12);
    cout << "PASS Cholesky CG Chebyshev Cayley InnerCG identity <1e-12 "
            "spectral 216/216 <1e-12\n";
    return 0;
  }
  if (argc != 3 || string(argv[1]) != "--json")
    return 2;
  ofstream out(argv[2]);
  out.exceptions(ios::badbit | ios::failbit);
  out << setprecision(17) << "[\n";
  spectral(&out);
  bool first = true;
  auto group = [&](string suite, D lam, int K, double tol, double spike = 0,
                   double a = 0) {
    int d = int(lam.size());
    D m = dense(lam), y = random_rhs(K * d);
    double lo = *min_element(lam.begin(), lam.end()),
           hi = *max_element(lam.begin(), lam.end());
    for (int bits : {64, 32}) {
      if (bits == 32 && suite != "D")
        continue;
      for (auto f : {Plain, Cached, Inner, Direct, CG, Cheb}) {
        if (!first) {
          out << ",\n";
        }
        first = false;
        if (bits == 64)
          bench<double>(&out, suite, m, y, lo, hi, tol, f, spike, a);
        else
          bench<float>(&out, suite, m, y, lo, hi, tol, f, spike, a);
      }
    }
    if (suite == "D" || (suite == "C" && a == 0))
      for (int j : {2, 4})
        for (auto f : {Rescue, Restart}) {
          out << ",\n";
          bench<double>(&out, suite, m, y, lo, hi, tol, f, spike, a, j);
        }
  };
  for (int d : {64, 256}) {
    Random base = rng;
    for (int k : {1, 16, 64})
      for (double tol : {1e-6, 1e-10}) {
        D lam(d);
        for (int i = 0; i < d; i++)
          lam[i] = 1 + .75 * i / (d - 1);
        rng = base;
        group("B", lam, k, tol);
      }
  }
  for (double peak : {1.5, 2.5, 6.})
    for (double a : {0., .15, .5, 1.}) {
      D lam(128);
      lam[0] = peak;
      for (int i = 1; i < 128; i++)
        lam[i] = .05 + .7 / pow(i, .65);
      double mean = accumulate(lam.begin(), lam.end(), 0.) / 128;
      for (auto &v : lam) {
        v = (v + a * mean) / (1 + a);
      }
      group("C", lam, 1, 1e-10, peak, a);
    }
  for (double eps : {.01, .0001, .000001}) {
    D lam(16);
    lam[0] = eps;
    for (int i = 1; i < 16; i++)
      lam[i] = .1 * i;
    group("D", lam, 1, 1e-6);
  }
  out << "\n]\n";
  out.close();
}
