"""Theorem B of Hernanz (arXiv:2611.12310): the certificate as rational functions of
s = kappa^(-1/2), rebuilt from the paper's tuning (4) and the matrix P of its Appendix A.

Run directly, this prints the degrees and the exact root counts on [0, 1/20] of every entry and
minor. Nothing here is trusted by the Lean proof."""
import sys
from fractions import Fraction as Fr
from ratfn import Poly, Rat, S, pgcd

s = Rat(S)
one = Rat(1)
q = s * s
ell = 1 - q
C = 8 - 64 * s
r = 1 - C * s * s
h = C * s * (4 + C * s)
beta = r * (r - 4 * s)

P11 = Rat(Poly([-1, -12, -100, -1632, -1920, 25600]), Poly([0, 64]) * Poly([-1, -2, 16])) / (r * r)
P12 = -Rat(Poly([-1, -12, -92, -1632, -1984, 26112]), Poly([0, 64]) * Poly([-1, -2, 16])) / r
P13 = Rat(Poly([2, 9, 88, 1984]), Poly([8])) / r
P22 = Rat(Poly([1, 10, 80, 1664]), Poly([0, 64]))
P23 = -Rat(Poly([2, 9, 88, 1984]), Poly([8]))
P33 = s * Rat(Poly([2, 14, 441, 3210]))
P = [[P11, P12, P13], [P12, P22, P23], [P13, P23, P33]]

Z = Rat(0)


def quad_of(terms):
    Fm = [[Z] * 4 for _ in range(4)]
    for w, a, b in terms:
        for i in range(4):
            for j in range(4):
                Fm[i][j] = Fm[i][j] + w * (a[i] * b[j] + a[j] * b[i]) * Fr(1, 2)
    return Fm


def build_F():
    a = 1 + beta - h * q
    X, Xm, Pm, Pt = [one, Z, Z, Z], [Z, one, Z, Z], [Z, Z, one, Z], [Z, Z, Z, one]
    Xp = [a, -beta, Z, -h]
    xi, xip = [X, Xm, Pm], [Xp, X, Pt]
    terms = []
    for i in range(3):
        for j in range(3):
            terms.append((r * r * P[i][j], xi[i], xi[j]))
            terms.append((-P[i][j], xip[i], xip[j]))
    d1 = [Pm[i] - Pt[i] for i in range(4)]
    dx = [Xm[i] - X[i] for i in range(4)]
    terms.append((r * r, Pt, dx))
    terms.append((r * r / (2 * ell), d1, d1))
    terms.append((-(1 - r * r), Pt, X))
    terms.append(((1 - r * r) / (2 * ell), Pt, Pt))
    return quad_of(terms)


F = build_F()
v0 = [one, 1 / r, Z, Z]
assert all((sum((F[i][j] * v0[j] for j in range(4)), Z)).is_zero() for i in range(4)), "F v0 != 0"
assert (1 + beta - h * q) == r + beta / r
print("F v0 = 0 and 1 + beta - h q = r + beta/r: checked")

F3 = [[F[i][j] for j in range(1, 4)] for i in range(1, 4)]
G = [[P[i][j] for j in range(3)] for i in range(3)]
G[2][2] = G[2][2] + 1 / (2 * ell)


def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    t = Z
    for j in range(n):
        t = t + (-1) ** j * M[0][j] * det([row[:j] + row[j + 1:] for row in M[1:]])
    return t


def minors(M, order):
    return [det([[M[i][j] for j in order[:k]] for i in order[:k]]) for k in range(1, len(M) + 1)]


def sturm_count(p, a, b):
    """Number of distinct real roots of p in (a, b]."""
    seq = [p, Poly([i * c for i, c in enumerate(p.c)][1:])]
    while not seq[-1].is_zero():
        seq.append(-seq[-2].divmod(seq[-1])[1])
    seq.pop()

    def var(x):
        vals = [v for v in (f(x) for f in seq) if v != 0]
        return sum(1 for i in range(len(vals) - 1) if (vals[i] > 0) != (vals[i + 1] > 0))
    return var(a) - var(b)


def describe(name, x):
    n, d = x.n, x.d
    # strip powers of s
    def strip(p):
        k = 0
        while p.c[k] == 0:
            k += 1
        return k, Poly(p.c[k:])
    kn, n0 = strip(n)
    kd, d0 = strip(d)
    sn = sturm_count(n0, Fr(0), Fr(1, 20)) + (1 if n0(0) == 0 else 0)
    sd = sturm_count(d0, Fr(0), Fr(1, 20)) + (1 if d0(0) == 0 else 0)
    val = x(Fr(1, 20))
    print(f"{name}: s^{kn - kd} * (deg {n0.deg()}) / (deg {d0.deg()}); roots in [0,1/20]: num {sn}, den {sd}; "
          f"value at 1/20 = {float(val):.4g}; at 1/1000 = {float(x(Fr(1, 1000))):.4g}")


if __name__ == "__main__":
    import itertools
    for i in range(3):
        for j in range(i, 3):
            describe(f"P{i+1}{j+1}", P[i][j])
    for i in range(4):
        for j in range(i, 4):
            describe(f"F{i+1}{j+1}", F[i][j])
    print("--- F3 minors, all orders")
    for order in itertools.permutations(range(3)):
        ms = minors(F3, list(order))
        print(order, [(m.n.deg(), m.d.deg()) for m in ms])
        for k, m in enumerate(ms):
            describe(f"  F3{order} minor {k+1}", m)
    print("--- G minors")
    for order in itertools.permutations(range(3)):
        ms = minors(G, list(order))
        print(order, [(m.n.deg(), m.d.deg()) for m in ms])
        for k, m in enumerate(ms):
            describe(f"  G{order} minor {k+1}", m)
