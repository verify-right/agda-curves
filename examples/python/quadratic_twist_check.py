"""Regression for Curves.QuadraticTwistCount.twist and Curves.HasseWeilTwist over F_5.

F = x^3 - x, a = 2 (a nonsquare mod 5), f = a F. S_f(n) = #{(x, y) in F_{5^n}^2 : y^2 = f(x)}.
Checks S_F(1) = 7, S_f(1) = 3, S_F(2) = S_f(2) = 31, the twist identity
S_f(n) - 5^n = chi(a)^n (S_F(n) - 5^n) for n = 1..4 with chi(2) = -1, and (S_f(1) + 1 - 5 - 1)^2 <= 4 * 5.
Also shows that y -> c y is not a bijection between the two fibres: over F_5, x = 2 gives F(x) = 1 (two y)
and f(x) = 2 (no y).
  Run: python3 quadratic_twist_check.py
"""
P = 5
MOD = {}  # monic irreducible moduli over F_5, low degree first


def mul(a, b, m):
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


def elements(r):
    if r == 0:
        yield ()
        return
    for rest in elements(r - 1):
        for c in range(P):
            yield rest + (c,)


def count(n, a):
    m = MOD[n]
    els = list(elements(n))
    squares = {}
    for y in els:
        s = mul(y, y, m)
        squares[s] = squares.get(s, 0) + 1
    total = 0
    for x in els:
        x3 = mul(mul(x, x, m), x, m)
        v = tuple((a * (x3[i] - x[i])) % P for i in range(n))
        total += squares.get(v, 0)
    return total


def is_field(n):
    m = MOD[n]
    one = (1,) + (0,) * (n - 1)
    els = list(elements(n))
    return all(any(mul(x, y, m) == one for y in els) for x in els if any(x))


def find_modulus(n):
    # first monic polynomial of degree n (low degree first) whose quotient is a field
    for tail in elements(n):
        MOD[n] = list(tail) + [1]
        if is_field(n):
            return


for n in range(1, 5):
    find_modulus(n)
chi2 = -1
assert pow(2, (P - 1) // 2, P) == P - 1
SF = {n: count(n, 1) for n in MOD}
Sf = {n: count(n, 2) for n in MOD}
assert (SF[1], Sf[1], SF[2], Sf[2]) == (7, 3, 31, 31), (SF, Sf)
for n in MOD:
    assert Sf[n] - P ** n == chi2 ** n * (SF[n] - P ** n), n
assert (Sf[1] + 1 - P - 1) ** 2 <= 4 * P
assert (2 ** 3 - 2) % P == 1 and (2 * (2 ** 3 - 2)) % P == 2
print("S_F:", SF, "S_f:", Sf, "ok")
