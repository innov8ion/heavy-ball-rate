"""Heavy-ball certificates at fixed condition numbers (Hernanz, arXiv:2611.12310, Section 6 and
Appendix C), re-derived from the paper's description in exact arithmetic."""
from fractions import Fraction as Fr

ROWS = {  # kappa: (c, beta, h = gamma L, P22, P23, P33)   -- Table 4
    100:   (Fr(629, 125), Fr(203195907, 312500000), Fr(4958407, 3125000), Fr(368289, 10**6), Fr(-82409, 250000), Fr(40071, 250000)),
    400:   (Fr(6173, 1000), Fr(101480295257, 125 * 10**9), Fr(133279034566039, 123070937500000), Fr(521519, 10**6), Fr(-146987, 500000), Fr(4403, 50000)),
    1000:  (Fr(3367, 500), Fr(878213437313, 10**12), Fr(387381978567129, 496633000000000), Fr(351169, 500000), Fr(-139493, 500000), Fr(14499, 250000)),
    10000: (Fr(1887, 250), Fr(960020029523, 10**12), Fr(74017896690099, 249811300000000), Fr(349997, 200000), Fr(-51973, 200000), Fr(393, 20000)),
}

def quad_of(vecs_weights):
    """Sum of w * (a.v)(b.v) as a symmetric 4x4 matrix, v = (x_t, x_{t-1}, p_{t-1}, p_t)."""
    Fm = [[Fr(0)] * 4 for _ in range(4)]
    for w, a, b in vecs_weights:
        for i in range(4):
            for j in range(4):
                Fm[i][j] += Fr(w) * (a[i] * b[j] + a[j] * b[i]) * Fr(1, 2)
    return Fm

def build_F(kappa, r, beta, h, P):
    q = Fr(1, kappa); ell = 1 - q; a = 1 + beta - h * q
    X, Xm, Pm, Pt = [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]
    Xp = [a, -beta, 0, -h]                        # x_{t+1}
    xi  = [X, Xm, Pm]                             # xi_t
    xip = [Xp, X, Pt]                             # xi_{t+1}
    terms = []
    for i in range(3):
        for j in range(3):
            terms.append((r * r * P[i][j], xi[i], xi[j]))
            terms.append((-P[i][j], xip[i], xip[j]))
    # - r^2 I1 (without the phi terms): I1 = -<p_t, x_{t-1} - x_t> - |p_{t-1} - p_t|^2 / (2 ell)
    d1 = [Pm[i] - Pt[i] for i in range(4)]; dx = [Xm[i] - X[i] for i in range(4)]
    terms.append((r * r, Pt, dx)); terms.append((r * r / (2 * ell), d1, d1))
    # - (1 - r^2) I2: I2 = <p_t, x_t> - |p_t|^2 / (2 ell)
    terms.append((-(1 - r * r), Pt, X)); terms.append(((1 - r * r) / (2 * ell), Pt, Pt))
    return quad_of(terms)

def det(Xm):
    n = len(Xm)
    if n == 1: return Xm[0][0]
    return sum((-1) ** j * Xm[0][j] * det([row[:j] + row[j + 1:] for row in Xm[1:]]) for j in range(n))

def minors(Xm): return [det([row[:k] for row in Xm[:k]]) for k in range(1, len(Xm) + 1)]

def solve(Arows, rhs):
    n = len(Arows[0]); W = [list(Arows[i]) + [rhs[i]] for i in range(len(Arows))]
    piv = []
    r0 = 0
    for c in range(n):
        p = next((r for r in range(r0, len(W)) if W[r][c] != 0), None)
        if p is None: continue
        W[r0], W[p] = W[p], W[r0]; W[r0] = [v / W[r0][c] for v in W[r0]]
        for r in range(len(W)):
            if r != r0: W[r] = [vr - W[r][c] * vc for vr, vc in zip(W[r], W[r0])]
        piv.append(c); r0 += 1
    assert all(all(v == 0 for v in W[r]) for r in range(r0, len(W))), "inconsistent"
    return [W[i][n] for i in range(n)]

def certificate(kappa):
    c, beta, h, P22, P23, P33 = ROWS[kappa]
    q = Fr(1, kappa); ell = 1 - q; r = 1 - c / kappa
    assert r * r - (1 + beta - h * q) * r + beta == 0, "r is not a root for curvature q"
    # P11, P12, P13 from F v0 = 0, v0 = (1, 1/r, 0, 0); F is affine in them
    def Fof(P11, P12, P13):
        P = [[P11, P12, P13], [P12, P22, P23], [P13, P23, P33]]
        return build_F(kappa, r, beta, h, P)
    v0 = [Fr(1), 1 / r, Fr(0), Fr(0)]
    base = [sum(Fof(Fr(0), Fr(0), Fr(0))[i][j] * v0[j] for j in range(4)) for i in range(4)]
    cols = []
    for k in range(3):
        e = [Fr(int(k == m)) for m in range(3)]
        col = [sum(Fof(*e)[i][j] * v0[j] for j in range(4)) - base[i] for i in range(4)]
        cols.append(col)
    P11, P12, P13 = solve([[cols[k][i] for k in range(3)] for i in range(4)], [-b for b in base])
    P = [[P11, P12, P13], [P12, P22, P23], [P13, P23, P33]]
    F = Fof(P11, P12, P13)
    assert all(sum(F[i][j] * v0[j] for j in range(4)) == 0 for i in range(4))
    F3 = [row[1:] for row in F[1:]]
    G = [row[:] for row in P]; G[2][2] += 1 / (2 * ell)
    return dict(kappa=kappa, c=c, r=r, beta=beta, h=h, q=q, ell=ell, P=P, F=F, F3=F3, G=G)

if __name__ == "__main__":
    for kappa in ROWS:
        C = certificate(kappa)
        mF, mG = minors(C["F3"]), minors(C["G"])
        # dominant root on quadratics: curvature 1 has complex roots of modulus sqrt(beta) < r, or real roots below r
        a1 = 1 + C["beta"] - C["h"]; disc1 = a1 * a1 - 4 * C["beta"]
        print(kappa, "c =", float(C["c"]), "r =", float(C["r"]), "| F3 minors > 0:", [m > 0 for m in mF], [f"{float(m):.3e}" for m in mF],
              "| G minors > 0:", [m > 0 for m in mG], [f"{float(m):.3e}" for m in mG], "| disc(curv 1) < 0:", disc1 < 0, "beta < r^2:", C["beta"] < C["r"] ** 2,
              "| GD constant 2k/(k+1) =", round(2 * kappa / (kappa + 1), 4))
        print("    P11, P12, P13 digits:", [len(str(x.numerator)) for x in C["P"][0]], "P =", [[round(float(v), 5) for v in row] for row in C["P"]])
