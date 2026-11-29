"""Exact univariate polynomials and rational functions over Q (no dependencies)."""
from fractions import Fraction as Fr


class Poly:
    __slots__ = ("c",)

    def __init__(self, c=()):
        c = [Fr(x) for x in c]
        while c and c[-1] == 0:
            c.pop()
        self.c = tuple(c)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Poly) else Poly([x])

    def deg(self):
        return len(self.c) - 1

    def is_zero(self):
        return not self.c

    def lead(self):
        return self.c[-1]

    def __add__(self, o):
        o = Poly.lift(o)
        n = max(len(self.c), len(o.c))
        return Poly([(self.c[i] if i < len(self.c) else 0) + (o.c[i] if i < len(o.c) else 0) for i in range(n)])

    __radd__ = __add__

    def __neg__(self):
        return Poly([-x for x in self.c])

    def __sub__(self, o):
        return self + (-Poly.lift(o))

    def __rsub__(self, o):
        return Poly.lift(o) - self

    def __mul__(self, o):
        o = Poly.lift(o)
        if self.is_zero() or o.is_zero():
            return Poly()
        r = [Fr(0)] * (len(self.c) + len(o.c) - 1)
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    r[i + j] += a * b
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        r = Poly([1])
        for _ in range(n):
            r = r * self
        return r

    def divmod(self, o):
        assert not o.is_zero()
        q, r = [Fr(0)] * max(1, len(self.c) - len(o.c) + 1), list(self.c)
        while len(r) >= len(o.c) and any(r):
            while r and r[-1] == 0:
                r.pop()
            if len(r) < len(o.c):
                break
            k = len(r) - len(o.c)
            f = r[-1] / o.c[-1]
            q[k] = f
            for i, b in enumerate(o.c):
                r[i + k] -= f * b
        return Poly(q), Poly(r)

    def __eq__(self, o):
        return self.c == Poly.lift(o).c

    def __hash__(self):
        return hash(self.c)

    def __call__(self, x):
        v = Fr(0)
        for a in reversed(self.c):
            v = v * x + a
        return v

    def monic(self):
        return self * (1 / self.lead())

    def __repr__(self):
        return "Poly(" + ", ".join(str(x) for x in self.c) + ")"


def pgcd(a, b):
    while not b.is_zero():
        a, b = b, a.divmod(b)[1]
    return a.monic() if not a.is_zero() else a


class Rat:
    """n/d in lowest terms, d monic."""
    __slots__ = ("n", "d")

    def __init__(self, n, d=None):
        n = Poly.lift(n)
        d = Poly([1]) if d is None else Poly.lift(d)
        assert not d.is_zero()
        g = pgcd(n, d) if not n.is_zero() else d.monic()
        n, d = n.divmod(g)[0], d.divmod(g)[0]
        l = d.lead()
        self.n, self.d = n * (1 / l), d * (1 / l)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Rat) else Rat(x)

    def __add__(self, o):
        o = Rat.lift(o)
        return Rat(self.n * o.d + o.n * self.d, self.d * o.d)

    __radd__ = __add__

    def __neg__(self):
        return Rat(-self.n, self.d)

    def __sub__(self, o):
        return self + (-Rat.lift(o))

    def __rsub__(self, o):
        return Rat.lift(o) - self

    def __mul__(self, o):
        o = Rat.lift(o)
        return Rat(self.n * o.n, self.d * o.d)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Rat.lift(o)
        return Rat(self.n * o.d, self.d * o.n)

    def __rtruediv__(self, o):
        return Rat.lift(o) / self

    def __pow__(self, n):
        return Rat(self.n ** n, self.d ** n)

    def __eq__(self, o):
        o = Rat.lift(o)
        return self.n == o.n and self.d == o.d

    def is_zero(self):
        return self.n.is_zero()

    def __call__(self, x):
        return self.n(x) / self.d(x)

    def __repr__(self):
        return f"Rat(deg {self.n.deg()}/{self.d.deg()})"


S = Poly([0, 1])
