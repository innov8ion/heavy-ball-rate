#!/usr/bin/env python3
"""Emit `HeavyBall/CertB.lean`: the certificate of Theorem B of Hernanz (arXiv:2611.12310) as
functions of s = kappa^(-1/2), and the proof that it is valid for 0 < s <= 1/20.

usage: emit_b.py out_dir   (run from the repository root)

The tuning and the matrix P are the paper's (see `theorem_b.py`). The decompositions into
squares are recomputed here, without fractions in the vectors. Every polynomial that has to be
positive on (0, 1/20] is written as a combination, with non-negative coefficients, of the products
s^j (1 - 20 s)^(n - j); Lean checks that identity with `ring` and concludes with `positivity`.
Nothing here is trusted: Lean checks every identity and inequality."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from math import comb, gcd
from functools import reduce

from ratfn import Poly, Rat  # noqa: E402
import theorem_b as T  # noqa: E402

Z, one = Rat(0), Rat(1)
s, q, ell, r, h, beta, P, F, G = T.s, T.q, T.ell, T.r, T.h, T.beta, T.P, T.F, T.G
HALF = Fr(1, 20)
MID = Fr(1, 40)

# ---------------------------------------------------------------- polynomials with integer coefficients

POLYS = {}      # name -> integer coefficient list (positive on (0, 1/20])
ORDER = []


def int_form(p):
    """p = (a/b) * p_int with p_int primitive integer; return (Fr(a, b), list)."""
    den = reduce(lambda x, y: x * y // gcd(x, y), (c.denominator for c in p.c), 1)
    ints = [int(c * den) for c in p.c]
    g = reduce(gcd, (abs(x) for x in ints))
    return Fr(g, den), [x // g for x in ints]


def register(name, ints):
    """Register a primitive integer polynomial that is positive on (0, 1/20]."""
    p = Poly(ints)
    k = 0
    while p.c[k] == 0:
        k += 1
    p0 = Poly(p.c[k:])
    assert T.sturm_count(p0, Fr(0), HALF) == 0 and p0(0) > 0 and p0(HALF) > 0, name
    for nm, other in POLYS.items():
        if other == ints:
            return nm
    POLYS[name] = ints
    ORDER.append(name)
    return name


class Q:
    """A rational function written as scalar * num / den, with num and den registered positive
    polynomials and a sign."""

    def __init__(self, name, x):
        self.x = x
        if x.is_zero():
            self.sign, self.lean = 0, "0"
            return
        cn, n = int_form(x.n)
        cd, d = int_form(x.d)
        sn = 1 if Poly(n)(MID) > 0 else -1
        sd = 1 if Poly(d)(MID) > 0 else -1
        n = [sn * v for v in n]
        d = [sd * v for v in d]
        self.sign = sn * sd
        c = cn / cd
        self.num = register(name + "N", n) if Poly(n).deg() > 0 else None
        self.den = register(name + "D", d) if Poly(d).deg() > 0 else None
        self.cnum = self.sign * c.numerator * (n[0] if self.num is None else 1)
        self.cden = c.denominator * (d[0] if self.den is None else 1)
        top = (f"{self.cnum}" if self.num is None else
               (f"{self.num} s" if self.cnum == 1 else f"-{self.num} s" if self.cnum == -1 else f"{self.cnum} * {self.num} s"))
        bot = (None if self.den is None and self.cden == 1 else f"{self.cden}" if self.den is None else
               (f"{self.den} s" if self.cden == 1 else f"({self.cden} * {self.den} s)"))
        self.lean = top if bot is None else f"{top} / {bot}"
        # check
        val = Fr(self.cnum, self.cden) * (Poly(POLYS[self.num])(MID) if self.num else 1) / (Poly(POLYS[self.den])(MID) if self.den else 1)
        assert val == x(MID)

    def pos_proof(self):
        """A Lean term proving 0 < self (requires sign > 0), given hs0 hs1."""
        assert self.sign > 0
        top = f"(by norm_num : (0 : ℝ) < {self.cnum})" if self.num is None else (
            f"({self.num}_pos hs0 hs1)" if self.cnum == 1 else f"(mul_pos (by norm_num) ({self.num}_pos hs0 hs1))")
        if self.den is None and self.cden == 1:
            return top
        bot = f"(by norm_num : (0 : ℝ) < {self.cden})" if self.den is None else (
            f"({self.den}_pos hs0 hs1)" if self.cden == 1 else f"(mul_pos (by norm_num) ({self.den}_pos hs0 hs1))")
        return f"(div_pos {top} {bot})"


def neg_proof(x):
    """A Lean term proving self < 0 (requires sign < 0)."""
    assert x.sign < 0 and x.num is not None
    top = f"(neg_lt_zero.mpr ({x.num}_pos hs0 hs1))" if x.cnum == -1 else \
        f"(mul_neg_of_neg_of_pos (by norm_num) ({x.num}_pos hs0 hs1))"
    bot = f"(by norm_num : (0 : ℝ) < {x.cden})" if x.den is None else (
        f"({x.den}_pos hs0 hs1)" if x.cden == 1 else f"(mul_pos (by norm_num) ({x.den}_pos hs0 hs1))")
    return f"(div_neg_of_neg_of_pos {top} {bot})"


def lean_poly(ints, var="s"):
    out = []
    for k, a in enumerate(ints):
        if a == 0:
            continue
        mon = "" if k == 0 else (f" * {var}" if k == 1 else f" * {var} ^ {k}")
        out.append((a, f"{abs(a)}{mon}"))
    txt = ("-" if out[0][0] < 0 else "") + out[0][1]
    for a, m in out[1:]:
        txt += (" - " if a < 0 else " + ") + m
    return txt


def bernstein(ints):
    """p(s) = sum_j c_j s^j t^(n-j) with t = 1 - 20 s and c_j >= 0."""
    p = Poly(ints)
    for n in range(p.deg(), p.deg() + 400):
        c = []
        for j in range(n + 1):
            c.append(sum(p.c[i] * comb(n - i, j - i) * 20 ** (j - i) for i in range(min(j, p.deg()) + 1)))
        if all(v >= 0 for v in c):
            return n, c
    raise RuntimeError("no Bernstein certificate")


def pos_lemma(name):
    ints = POLYS[name]
    n, c = bernstein(ints)
    terms = []
    for j, v in enumerate(c):
        if v == 0:
            continue
        v = Fr(v)
        co = f"{v.numerator}" if v.denominator == 1 else f"({v.numerator} / {v.denominator})"
        mon = co
        if j:
            mon += " * s" if j == 1 else f" * s ^ {j}"
        if n - j:
            mon += " * t" if n - j == 1 else f" * t ^ {n - j}"
        terms.append(mon)
    assert c[n] > 0
    L = [f"theorem {name}_pos {{s : ℝ}} (hs0 : 0 < s) (hs1 : s ≤ 1 / 20) : 0 < {name} s := by",
         "  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 - 20 * s := ⟨_, rfl⟩",
         "  have ht0 : 0 ≤ t := by rw [ht]; linarith",
         f"  have e : {name} s = {' + '.join(terms)} := by",
         "    subst ht",
         f"    unfold {name}",
         "    ring",
         "  rw [e]",
         "  positivity"]
    return "\n".join(L), n


# ---------------------------------------------------------------- the decompositions

def lcm_den(xs):
    d = Poly([1])
    for x in xs:
        if not x.is_zero():
            g = T.pgcd(d, x.d)
            d = d * x.d.divmod(g)[0]
    return Rat(d)


def ff_ldl(Mx):
    """Fraction-free LDL of a symmetric 3x3 matrix of rational functions:
    w^T M w = d1 (l1.w)^2 + d2 (l2.w)^2 + d3 (l3.w)^2 with polynomial vectors l."""
    a, b, c = Mx[0]
    d, e = Mx[1][1], Mx[1][2]
    f = Mx[2][2]
    m2 = a * d - b * b
    N = a * e - b * c
    m3 = T.det(Mx)
    k1 = lcm_den([a, b, c])
    l1 = [k1 * a, k1 * b, k1 * c]
    d1 = 1 / (a * k1 * k1)
    k2 = lcm_den([m2, N])
    l2 = [Z, k2 * m2, k2 * N]
    d2 = 1 / (a * m2 * k2 * k2)
    l3 = [Z, Z, one]
    d3 = m3 / m2
    for i in range(3):
        for j in range(3):
            assert Mx[i][j] == d1 * l1[i] * l1[j] + d2 * l2[i] * l2[j] + d3 * l3[i] * l3[j]
    return (d1, d2, d3), (l1, l2, l3)


def perm_mat(Mx, order):
    return [[Mx[i][j] for j in order] for i in order]


def unperm(v, order):
    out = [Z] * len(v)
    for k, i in enumerate(order):
        out[i] = v[k]
    return out


# dissipation: F3 in the order (x_{t-1}, p_t, p_{t-1}); v = (x_t, x_{t-1}, p_{t-1}, p_t)
ordF = [0, 2, 1]
(d1, d2, d3), ls3 = ff_ldl(perm_mat(T.F3, ordF))
ls = []
for l in ls3:
    w = unperm(l, ordF)                       # in the order (x_{t-1}, p_{t-1}, p_t)
    ls.append([-w[0] / r, w[0], w[1], w[2]])  # the null vector (1, 1/r, 0, 0)
# clear the denominator r in the first two vectors
rr = Rat(r.n)
ds = [d1, d2, d3]
for k in range(3):
    if any(x.d.deg() > 0 for x in ls[k]):
        ls[k] = [x * rr for x in ls[k]]
        ds[k] = ds[k] / (rr * rr)
    assert all(x.d.deg() == 0 for x in ls[k])
for i in range(4):
    for j in range(4):
        assert F[i][j] == sum((ds[k] * ls[k][i] * ls[k][j] for k in range(3)), Z)

# lower bound: G in the order (p, x_{t-1}, x_t); coordinates (x_t, x_{t-1}, p_{t-1})
ordG = [2, 1, 0]
(g1, g2, e3), ms3 = ff_ldl(perm_mat(G, ordG))
ms = [unperm(m, ordG) + [Z] for m in ms3]     # in the order (u, w, s, p)
assert ms[2][:3] == [one, Z, Z]
for i in range(3):
    for j in range(3):
        assert G[i][j] == g1 * ms[0][i] * ms[0][j] + g2 * ms[1][i] * ms[1][j] + e3 * ms[2][i] * ms[2][j]

# the constants K and M
K = 1 / (8 * s)
M = 1 / (s * s)
k1 = K - P[0][0]
k2 = K - (-P[0][1] + P[0][2] * ell)
k3 = K - (P[1][1] - 2 * P[1][2] * ell + P[2][2] * ell * ell + ell / 2)
km = e3 * M * M - K

if __name__ == "__main__":
    out = os.path.join(sys.argv[1], "CertB.lean")
    qP = {(i, j): Q(f"p{i+1}{j+1}", P[i][j]) for i in range(3) for j in range(i, 3)}
    signs = {k: v.sign for k, v in qP.items()}
    assert signs == {(0, 0): 1, (0, 1): -1, (0, 2): 1, (1, 1): 1, (1, 2): -1, (2, 2): 1}, signs
    qd = [Q(f"d{k+1}", ds[k]) for k in range(3)]
    qg = [Q("g1", g1), Q("g2", g2), Q("e3", e3)]
    qk = [Q("k1", k1), Q("k2", k2), Q("k3", k3), Q("km", km)]
    assert all(x.sign > 0 for x in qd + qg + qk)

    def vec(v):
        items = []
        for x in v:
            if x.is_zero():
                items.append("0")
            else:
                assert x.d.deg() == 0
                c, ints = int_form(x.n)
                c = c / x.d.c[0]
                body = lean_poly(ints)
                if c == 1:
                    items.append(body)
                elif c.denominator == 1:
                    items.append(f"{c.numerator} * ({body})")
                else:
                    items.append(f"{c.numerator} * ({body}) / {c.denominator}")
        return "(" + ", ".join(items) + ")"

    L = []
    A = L.append
    A("module\n\npublic import HeavyBall.Certificate\n")
    A("/-! Generated by `gen/emit_b.py`; do not edit.\n\n"
      "The certificate of Theorem B of Hernanz (arXiv:2611.12310), as functions of `s = κ^(-1/2)`,\n"
      "for `0 < s ≤ 1/20`. The tuning is that of the paper's (4) and the matrix `P` is that of its\n"
      "Appendix A, written with positive denominators. The decompositions into squares were\n"
      "recomputed. Every polynomial that must be positive on `(0, 1/20]` is written as a combination\n"
      "of the products `s ^ j * (1 - 20 * s) ^ (n - j)` with non-negative coefficients. -/\n")
    A("set_option linter.style.longLine false\nset_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n\n@[expose] public section\n\nnamespace HeavyBall.TheoremB\n")
    degs = {}
    for name in ORDER:
        A(f"/-- A polynomial that is positive on `(0, 1/20]`. -/\nnoncomputable def {name} (s : ℝ) : ℝ :=\n  {lean_poly(POLYS[name])}\n")
        txt, n = pos_lemma(name)
        degs[name] = (len(POLYS[name]) - 1, n)
        A(txt + "\n")
    A("/-- The rate `r = 1 - (8 - 64 s) s²`. -/\nnoncomputable def rate (s : ℝ) : ℝ := 1 - (8 - 64 * s) * s ^ 2\n")
    A("/-- The step size times `L`. -/\nnoncomputable def step (s : ℝ) : ℝ := (8 - 64 * s) * s * (4 + (8 - 64 * s) * s)\n")
    A("/-- The momentum. -/\nnoncomputable def momentum (s : ℝ) : ℝ := rate s * (rate s - 4 * s)\n")
    A("/-- The certificate of Theorem B. -/\nnoncomputable def cert (s : ℝ) : Cert where")
    A("  q := s ^ 2\n  h := step s\n  β := momentum s\n  r := rate s")
    for (i, j), x in qP.items():
        A(f"  P{i+1}{j+1} := {x.lean}")
    for k in range(3):
        A(f"  d{k+1} := {qd[k].lean}")
    for k in range(3):
        A(f"  l{k+1} := {vec(ls[k])}")
    A(f"  g1 := {qg[0].lean}\n  g2 := {qg[1].lean}\n  e3 := {qg[2].lean}")
    A(f"  m1 := {vec(ms[0])}\n  m2 := {vec(ms[1])}")
    A("  K := 1 / (8 * s)\n  M := 1 / s ^ 2\n")
    allp = ", ".join(ORDER)
    dens = sorted({x.den for x in list(qP.values()) + qd + qg + qk if x.sign and x.den})
    names = ['uu', 'uw', 'us', 'up', 'ww', 'ws', 'wp', 'ss', 'sp', 'pp']
    zeros = "mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, neg_zero, zero_sub"
    A("variable {s : ℝ}\n")

    def nonzero():
        A("  have hq : 1 - s ^ 2 ≠ 0 := by nlinarith")
        A("  have hs : s ≠ 0 := hs0.ne'")
        for dn in dens:
            A(f"  have h{dn} : {dn} s ≠ 0 := ({dn}_pos hs0 hs1).ne'")

    def finish(ind="  "):
        A(f"{ind}all_goals field_simp")
        A(f"{ind}all_goals (try simp only [{allp}])")
        A(f"{ind}all_goals ring")

    for n in names:
        A(f"theorem diss_{n} (hs0 : 0 < s) (hs1 : s ≤ 1 / 20) : (cert s).diss Gram.E{n} =\n"
          f"    (cert s).d1 * Gram.E{n}.ip (cert s).l1 (cert s).l1 + (cert s).d2 * Gram.E{n}.ip (cert s).l2 (cert s).l2 +\n"
          f"      (cert s).d3 * Gram.E{n}.ip (cert s).l3 (cert s).l3 := by")
        nonzero()
        A(f"  simp only [Cert.diss, Cert.formP, Gram.ip, cert, Gram.E{n}, rate, step, momentum, {zeros}]")
        finish()
        A("")
    for n in names:
        A(f"theorem lower_{n} (hs0 : 0 < s) (hs1 : s ≤ 1 / 20) :\n"
          f"    (cert s).formP Gram.E{n} (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) +\n"
          f"      1 / (2 * (1 - (cert s).q)) * Gram.E{n}.ip (0, 0, 1, 0) (0, 0, 1, 0) =\n"
          f"    (cert s).g1 * Gram.E{n}.ip (cert s).m1 (cert s).m1 + (cert s).g2 * Gram.E{n}.ip (cert s).m2 (cert s).m2 +\n"
          f"      (cert s).e3 * Gram.E{n}.ip (1, 0, 0, 0) (1, 0, 0, 0) := by")
        nonzero()
        A(f"  simp only [Cert.formP, Gram.ip, cert, Gram.E{n}, {zeros}]")
        finish()
        A("")
    A("/-- The certificate is valid for every `0 < s ≤ 1/20`, that is, for every `κ ≥ 400`. -/")
    A("theorem cert_valid (hs0 : 0 < s) (hs1 : s ≤ 1 / 20) : (cert s).Valid := by")
    A("  have hs2 : s ^ 2 ≤ 1 / 400 := by nlinarith")
    nonzero()
    A("  refine")
    A("    { q_pos := by simp only [cert]; positivity")
    A("      q_lt := by simp only [cert]; nlinarith")
    A("      r_pos := by")
    A("        have h3 : 0 ≤ s ^ 3 := by positivity")
    A("        simp only [cert, rate]")
    A("        nlinarith")
    A("      r_le := by")
    A("        have h3 : 0 ≤ (8 - 64 * s) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)")
    A("        simp only [cert, rate]")
    A("        linarith")
    for k in range(3):
        A(f"      d{k+1}_nonneg := le_of_lt {qd[k].pos_proof()}")
    A(f"      g1_nonneg := le_of_lt {qg[0].pos_proof()}")
    A(f"      g2_nonneg := le_of_lt {qg[1].pos_proof()}")
    A(f"      e3_pos := {qg[2].pos_proof()}")
    A("      M_nonneg := by simp only [cert]; positivity")
    A("      diss_eq := Cert.diss_eq_of_units " + " ".join(f"(diss_{n} hs0 hs1)" for n in names))
    A("      lower_eq := Cert.lower_eq_of_units " + " ".join(f"(lower_{n} hs0 hs1)" for n in names))
    A("      K1 := ?_\n      K2 := ?_\n      K3 := ?_\n      KM := ?_ }")

    def absrw(x):
        return f"abs_of_pos {x.pos_proof()}" if x.sign > 0 else f"abs_of_neg {neg_proof(x)}"

    def kproof(rws, lhs, kx):
        A("  · simp only [cert]")
        A(f"    rw [{', '.join(rws)}, ← sub_nonneg]")
        A(f"    have e : {lhs} = {kx.lean} := by")
        finish("      ")
        A("    rw [e]")
        A(f"    exact le_of_lt {kx.pos_proof()}")
    p = qP
    kproof([absrw(p[(0, 0)])], f"1 / (8 * s) - {p[(0,0)].lean}", qk[0])
    kproof([absrw(p[(0, 1)]), absrw(p[(0, 2)])],
           f"1 / (8 * s) - (-({p[(0,1)].lean}) + {p[(0,2)].lean} * (1 - s ^ 2))", qk[1])
    kproof([absrw(p[(1, 1)]), absrw(p[(1, 2)]), absrw(p[(2, 2)])],
           f"1 / (8 * s) - ({p[(1,1)].lean} + 2 * -({p[(1,2)].lean}) * (1 - s ^ 2) + {p[(2,2)].lean} * (1 - s ^ 2) ^ 2 + (1 - s ^ 2) / 2)", qk[2])
    A("  · simp only [cert]")
    A("    rw [← sub_nonneg]")
    A(f"    have e : {qg[2].lean} * (1 / s ^ 2) ^ 2 - 1 / (8 * s) = {qk[3].lean} := by")
    finish("      ")
    A("    rw [e]")
    A(f"    exact le_of_lt {qk[3].pos_proof()}")
    A("\nend HeavyBall.TheoremB\n\nend\n")
    with open(out, "w") as f:
        f.write("\n".join(L))
    print("polynomials:", {k: v for k, v in degs.items()})
