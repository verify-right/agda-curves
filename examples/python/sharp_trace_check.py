"""Regression for Curves.SharpTraceHyperelliptic: y^2 = x^3 - x over F_5 (g = 1, one point at infinity).

N_r counts points over F_{5^r} including infinity. Checks N_r = 8, 32, 104, 640, the power sums
p_r = (q^r + 1) - N_r of L = 1 + c1 T + c2 T^2, Newton's p_1 = -c1 (so c1 = N_1 - q - 1 = 2),
the functional equation c2 = q, and c1^2 <= (2g)^2 q. Also checks Curves.ZetaHyperelliptic.zeta-rational
modulo T^5: Z from n z_n = sum_k N_k z_{n-k} satisfies (1 - T)(1 - 5T) Z = 1 + 2T + 5T^2.

Prime power q = 9 (Curves.HasseWeilBoundPower): the same curve over F_9 = F_3[i]/(i^2 + 1) and F_81.
Affine counts 15 and 63, so N_1 = 16, the squared error (N_1 - q - 1)^2 = 36 and the bound (2g)^2 q = 36
holds with equality. F_81 is built as F_3[X]/(m) for an irreducible quartic m; any model gives the same count.
  Run: python3 sharp_trace_check.py
"""
from fractions import Fraction
from itertools import product

P, G = 5, 1


def mulmod(a, b, m, P=P):
    r = len(m) - 1
    prod = [0] * (2 * r)
    for i in range(r):
        for j in range(r):
            prod[i + j] = (prod[i + j] + a[i] * b[j]) % P
    for k in range(2 * r - 1, r - 1, -1):
        c = prod[k]
        if c:
            for i in range(r + 1):
                prod[k - r + i] = (prod[k - r + i] - c * m[i]) % P
    return tuple(prod[:r])


def irreducible(r, P=P):
    """Monic degree-r polynomial m (little endian) with x^(P^r) = x and x^(P^d) != x for proper d | r."""
    if r == 1:
        return (0, 1)
    x = tuple(1 if i == 1 else 0 for i in range(r))
    for low in product(range(P), repeat=r):
        m = low + (1,)
        xs, cur = [x], x
        for _ in range(r):
            nxt = cur
            for _ in range(P - 1):
                nxt = mulmod(nxt, cur, m, P)
            xs.append(nxt)
            cur = nxt
        if xs[r] == x and all(xs[d] != x for d in range(1, r) if r % d == 0):
            return m
    raise RuntimeError


def points(r, P=P, m=None):
    m = m or irreducible(r, P)
    els = list(product(range(P), repeat=r))
    sq = {}
    for y in els:
        s = mulmod(y, y, m, P) if r > 1 else ((y[0] * y[0]) % P,)
        sq[s] = sq.get(s, 0) + 1
    mul = (lambda a, b: mulmod(a, b, m, P)) if r > 1 else (lambda a, b: ((a[0] * b[0]) % P,))
    total = 0
    for x in els:
        cube = mul(mul(x, x), x)
        rhs = tuple((u - v) % P for u, v in zip(cube, x))
        total += sq.get(rhs, 0)
    return total + 1


N = {r: points(r) for r in range(1, 5)}
pw = {r: P**r + 1 - N[r] for r in N}
assert [N[r] for r in range(1, 5)] == [8, 32, 104, 640], N
c1 = -pw[1]
e1 = pw[1]
e2 = (pw[1] ** 2 - pw[2]) // 2
assert c1 == 2 and c1 == N[1] - P - 1
assert e2 == P  # functional equation c2 = q
assert pw[3] == e1 * pw[2] - e2 * pw[1] and pw[4] == e1 * pw[3] - e2 * pw[2]
assert c1 * c1 <= (2 * G) ** 2 * P
z = [Fraction(1)]
for n in range(1, 5):
    z.append(sum(N[k] * z[n - k] for k in range(1, n + 1)) / Fraction(n))
at = lambda i: z[i] if i >= 0 else 0
numerator = [at(n) - (P + 1) * at(n - 1) + P * at(n - 2) for n in range(5)]
assert numerator == [1, c1, e2, 0, 0], numerator
print("N =", [N[r] for r in N], "p =", [pw[r] for r in pw], "c1 =", c1, "c1^2 =", c1 * c1, "<=", 4 * G * G * P)

# q = 9: F_9 = F_3[i]/(i^2 + 1), F_81 = F_3[X]/(m) with m irreducible of degree 4.
A9 = points(2, 3, (1, 0, 1)) - 1
A81 = points(4, 3) - 1
assert (A9, A81) == (15, 63), (A9, A81)
err9 = (A9 + 1 - 9 - 1) ** 2
assert err9 == 36 and err9 <= (2 * G) ** 2 * 9
print("q = 9: affine counts over F_9, F_81 =", A9, A81, "squared error", err9, "<=", (2 * G) ** 2 * 9)
