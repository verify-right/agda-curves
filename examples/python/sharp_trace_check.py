"""Regression for Curves.SharpTraceHyperelliptic: y^2 = x^3 - x over F_5 (g = 1, one point at infinity).

N_r counts points over F_{5^r} including infinity. Checks N_r = 8, 32, 104, 640, the power sums
p_r = (q^r + 1) - N_r of L = 1 + c1 T + c2 T^2, Newton's p_1 = -c1 (so c1 = N_1 - q - 1 = 2),
the functional equation c2 = q, and c1^2 <= (2g)^2 q. Also checks Curves.ZetaHyperelliptic.zeta-rational
modulo T^5: Z from n z_n = sum_k N_k z_{n-k} satisfies (1 - T)(1 - 5T) Z = 1 + 2T + 5T^2.
  Run: python3 sharp_trace_check.py
"""
from fractions import Fraction
from itertools import product

P, G = 5, 1


def mulmod(a, b, m):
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


def irreducible(r):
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
                nxt = mulmod(nxt, cur, m)
            xs.append(nxt)
            cur = nxt
        if xs[r] == x and all(xs[d] != x for d in range(1, r) if r % d == 0):
            return m
    raise RuntimeError


def points(r):
    m = irreducible(r)
    els = list(product(range(P), repeat=r))
    sq = {}
    for y in els:
        s = mulmod(y, y, m) if r > 1 else ((y[0] * y[0]) % P,)
        sq[s] = sq.get(s, 0) + 1
    mul = (lambda a, b: mulmod(a, b, m)) if r > 1 else (lambda a, b: ((a[0] * b[0]) % P,))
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
