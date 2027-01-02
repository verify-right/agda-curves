# agda-curves

For a monic squarefree polynomial of positive degree d over a field of odd size q, the number N of **affine** solutions of y² = f(x) satisfies

    |N − q| ≤ ((3d + 3)(33 + 2d) + 2d) √q.

The proof uses natural numbers throughout. It gives a degree-dependent constant. For monic f of odd degree 2g+1 over F_q, q an odd prime power, the sharp constant 2g is proved by another method: see [sharp Hasse-Weil bound](#sharp-hasse-weil-bound). Positive degree matters because f = 1 gives 2q points.

## Problem

Let q = 2E + 1 be odd, F = Fin q a finite field, f ∈ F[X] monic of degree d. For c ∈ F put

    N(c) = #{ x ∈ F : f(x) ≠ 0 and f(x)^E = c }.

By Euler's criterion (`LinearAlgebra.EulerCriterion`), N(1) counts the x where f(x) is a nonzero square and N(−1) those where it is a nonsquare. The points of y² = f(x) with y ≠ 0 are counted by 2·N(1), so N(1) is the main term of the point count. A trivial bound gives only N(1) ≤ q.

## Stepanov's method

Stepanov (1969) bounds N(c) from above by constructing an auxiliary polynomial that vanishes to high order at every counted point.

1. **Auxiliary polynomial.** Take W = Σ_{l<L, j<K} (u_lj + v_lj f^E) X^j · X^(lq) with coefficients u, v in F. Since f^q = f(X^q) in F[X], the Hasse derivatives H_k W for k < M ≤ E, multiplied by f^k, are again of the form (polynomial of controlled degree) + f^E · (polynomial of controlled degree) in X and X^q (the polynomials B_{k,j} below). At a point x with f(x)^E = c the identity f^k H_k(f^E X^j)(x) = c·B_{k,j}(x) turns "H_k W (x) = 0 for all k < M" into a linear system with M·(Md+K+L) equations (coefficients of low-degree polynomials) in 2LK unknowns. If M(Md+K+L) < 2LK, the system has a nonzero solution (`LinearAlgebra.WideKernel.wide-kernel`: a linear system with more unknowns than equations has a nonzero solution; this replaces the pigeonhole argument constructively).
2. **Nonvanishing.** If `NonSquare f` (below) holds and 2(K−1)+d < q, then W ≠ 0. W is the value at (X, X^q) of U(X,Y) + f^E V(X,Y), where U, V have X-degree small enough that this value determines (U, V) (`Polynomial.XqDigits.digits-unique`); `Curves.StepanovNonvanishing.nonvanishing` shows it is nonzero unless U = V = 0, using f^q = f(X^q) and a degree comparison.
3. **Multiplicity.** H_k W(x) = 0 for k < M at a point x implies (X − x)^M ∣ W (Taylor expansion, `Algebra.Polynomial.HasseTaylor`). The counted points are distinct, so the multiplicities add up to at most deg W (`Algebra.Polynomial.MultiplicityBound.multiplicity-bound`), and deg W < (L−1)q + Ed + K.

Together: M·N(c) ≤ (L−1)q + Ed + K.

## Theorems

Hypotheses of all four: q = 2E + 1; f monic of degree d (`Degree f d`, `coeff f d ≡ 1`); `NonSquare f`, i.e. for all u, v with u ≠ 0, f·u² ≉ v². Odd d implies `NonSquare f` (`Curves.StepanovNonvanishing.odd⇒NonSquare`: deg(f u²) is odd, deg(v²) is even). Conversely, `Curves.MonicNonSquare.nonSquare` shows that any f that is not g·g for a polynomial g satisfies `NonSquare f`, over a ring with decidable zero test, no zero divisors and inverses of nonzero elements; no squarefreeness is needed.

| | Statement | Agda name |
|---|---|---|
| A | 1 ≤ L, 1 ≤ K, M ≤ E, M(Md+K+L) < 2LK, 2(K∸1)+d < q ⟹ M·N(c) ≤ (L∸1)q + Ed + K, for every c | `Curves.StepanovBound.stepanov` |
| B | 4d³+10d²+12d+4 ≤ q ⟹ (d+1)q ≤ 4(d+1)·N(1) + 4d²+d+1 | `Curves.SquareValues.square-values` |
| C | same hypotheses ⟹ (d+1)q ≤ 4(d+1)·N(−1) + 4d²+d+1 | `Curves.SquareValues.nonsquare-values` |
| D | same hypotheses ⟹ there are a, b with a ≠ 0, a ≠ 1, f(a) ≠ 0, b·b = f(a) | `Curves.SquareValueExists.square-value-exists` |

B and C follow from A with L = d+2, M = 2d+2, K = E+1∸d (`Curves.StepanovArithmetic.parameters-∸`) and the covering inequality q ≤ N(1) + N(−1) + d (`Curves.StepanovCover.cover`: every x with f(x) ≠ 0 has f(x)^E = ±1, and f has at most d roots). The upper bound of A for N(−1), with the cover, gives a lower bound for N(1), and conversely (`Curves.StepanovArithmetic.count`, `counts`). So N(±1) ≥ q/4 − d when q ≥ 4d³+10d²+12d+4. These fixed parameters leave a linear error.

### Superelliptic curves y^m = f(x)

Hypotheses: F a finite field of size q = s², s a power of the characteristic with s > (g+1)², gcd(m,d) = 1, deg f = d, and g = (m−1)(d−1)/2, the genus of the numerical semigroup ⟨m,d⟩. Here g is not proved equal to the geometric genus.

| Statement | Agda name |
|---|---|
| N + 1 ≤ q + (2g+1)s for the affine solutions, f monic | `Curves.TwoMapSuperellipticBound.affine-bound` |
| N ≤ q + E and q ≤ N + (m−1)E, with E = (2g+1)s − 1 | `Curves.TwoMapTwist.two-sided-bound` |
| the same two bounds for non-monic f | `Curves.TwoMapNonMonic.affine-bound`, `two-sided-bound` |
| F[X][Y]/(Y^m − f) ≅ F[x]^m as rings, and the monomials x^i y^j (j < m) of weight ≤ k span | `Curves.SuperellipticQuotientIso.iso`, `Curves.SuperellipticQuotientSpan.span` |
| every ℕ-valued valuation with W(x) > 0 is a multiple of the pole order at infinity | `Curves.TwoMapInfinity.unique-pole` |
| gap count g = Σ⌊jd/m⌋ = (m−1)(d−1)/2, largest gap 2g−1, dim R_k = k+1−g | `Curves.SemigroupCount`, `Curves.SemigroupFloorSum` |
| for q = mE+1, \|N − q\| ≤ m(6(md+1)M + d) with integer parameters, and N ≤ mq + d for all q | `Curves.StepanovParametersBound.bound-indep`, `Curves.StepanovParametersSmall.trivial` |
| Newton identities and Lemma 1.5.1 for seminorms valued in an ordered field | `Curves.NewtonIdentities.newton`, `Curves.NewtonOrderedDominant.circle-lemma` |

Not proved for this family: the sharp constant 2g, zeta rationality, a smooth projective model, gcd(m,d) > 1.

### Sharp Hasse-Weil bound

For the hyperelliptic equation y² = f(x). Hypotheses: F = F_q with q = p^a, p an odd prime and p·1 = 0 in F, and f = X^(2g+1) + f₀ with deg f₀ ≤ 2g. Let N₁ be the number of affine solutions plus one point at infinity. Squarefreeness of f is not assumed.

| Statement | Agda name |
|---|---|
| (N₁ − q − 1)² ≤ (2g)²·q, that is \|N₁ − (q+1)\| ≤ 2g√q | `Curves.HasseWeilBoundPower.FromCharacteristic.hasse-weil`; prime q: `Curves.HasseWeilBound.hasse-weil` |

The proof uses quadratic character sums: [docs/hasse-weil-character-sum.md](docs/hasse-weil-character-sum.md). Not proved: the bound for non-prime base fields, for even degree, or for all smooth projective curves.

### Zeta functions

For y² = X^(2g+1) + f₀(X) over F_q, q an odd prime, and every g ≥ 0, let N_r be the number of affine solutions over the extension of degree r plus one point at infinity, and Z(T) = exp(Σ_{r≥1} N_r Tʳ/r) over ℚ.

| Statement | Agda name |
|---|---|
| (1 − T)(1 − qT)·Z(T) = L(T), L with integer coefficients and L(0) = 1 | `Curves.ZetaHyperelliptic.zeta-rational`, `L-zero` |
| deg L ≤ 2g | `Curves.ZetaHyperelliptic.L-degree` |
| Z is the only series with Z(0) = 1 and T·Z′ = (Σ N_r Tʳ)·Z, and it agrees with Σ Fᵏ/k!, F = Σ N_r Tʳ/r | `Curves.PointCountZeta.zeta-unique`, `zeta-powers` |

For example y² = x³ − x over F₅ has N = 8, 32, 104, 640, … and L = 1 + 2T + 5T² ([numerical check](examples/python/sharp_trace_check.py)). Only coefficients of f₀ of degree ≤ 2g enter the equation. Squarefreeness is not assumed; without it Z belongs to these point counts and not to a smooth curve. Not proved: the functional equation of L and the construction of a smooth model.

For general curves, `Curves.ZetaRationality.rationality` and `Curves.ZetaSharpBound.zeta-rational` are conditional. They assume A_n = h·(1 + q + … + q^(n−g)) for all n ≥ max(0, 2g − 1), where A_n is the number of effective divisors of degree n. This count, a consequence of Riemann–Roch, is not proved for any curve of positive genus. For the projective line over a finite field, `Curves.ZetaProjectiveLineClosedPoints` proves it with g = 0 and h = 1 (`divisor-count`) and deduces Z(T)·(1 − T)(1 − qT) = 1 (`zeta-rational`). There the closed points are defined as the monic irreducible polynomials and ∞.

## How to get a square-root error

Let Z count roots of f. Each nonzero square has two distinct square roots, zero has one, and a nonsquare has none. Thus N = 2N(1) + Z. [AffineFibres.affine-count](src/Curves/AffineFibres.agda) supplies the solutions above every x and proves each list exhaustive and free of repetitions.

Take the largest positive t with 4t² + d ≤ E, or zero if none fits. For t > 0 choose

    M = 2t,    K = 4t²,    L = t + 2d + 2.

The leading term of (L−1)q/M is q/2. The remaining terms have size at most (3d+3)q/(2t). Maximality gives q ≤ (33+2d)t², so each 2N(±1) is at most q + H with H = (3d+3)(33+2d)t. For t = 0 we have q ≤ 9+2d and use N(c) ≤ q with t replaced by 1 in H. Now Z ≤ d gives the upper estimate. Combining the upper estimate for N(−1) with the cover gives q ≤ 2N(1) + H + 2d.

[StepanovError.squarefree-bound](src/Curves/StepanovError.agda) constructs r with r² ≤ q and proves both inequalities with error (3d+3)(33+2d)r + 2d. [AffineFibres.affine-error](src/Curves/AffineFibres.agda) combines the point count with the error bound, using r ≥ 1 to absorb 2d into the coefficient of r. Squarefreeness means that f = g²h forces all positive-degree coefficients of g to vanish. Taking h = 1 excludes polynomial squares. The more general `bound` accepts `NonSquare f` directly.

For example, over the field of five elements x³−x vanishes at three inputs and takes nonzero square values at the other two. This gives seven points. Run `scala-cli run examples/scala/AffineError.scala` to compare the fibre formula with direct enumeration on five prime fields. The program is an independent test.

Full module list: [docs/THEOREM-INDEX.md](docs/THEOREM-INDEX.md).

## Where the lemmas live

| Lemma | Library / module |
|---|---|
| Euler's criterion for `Fin q`, `LinearAlgebra.WideKernel.wide-kernel`, `LinearAlgebra.FiniteFieldFrobenius`, `LinearAlgebra.FiniteFieldBinomial` | `agda-linear-algebra` |
| Hasse derivatives (`Algebra.Polynomial.HasseDeriv`, `HasseClearing`, `HasseFrobenius`, `HasseTaylor`), digits in base X^q (`Polynomial.XqDigits`), `multiplicity-bound`, `Polynomial.ListTaylor` | `agda-polynomial-algebra` |
| Auxiliary polynomial, nonvanishing, theorems A to D | `agda-curves` (this repository) |

Dependencies are declared in `agda-curves.agda-lib`; standard-library 2.4.

## Executable demonstration

`examples/scala/StepanovCounts.scala` evaluates the statements for f = x³ + x + 1 (monic, d = 3, odd degree, so `NonSquare`) over Z/q for several primes q. It computes N(1) and N(−1) by brute force, takes L = d+2, M = 2d+2, K = E+1−d in A, reports whether the hypotheses of A hold, and checks the B/C inequality when 4d³+10d²+12d+4 = 238 ≤ q. This is a test of the inequalities on finitely many cases. It is not a proof and not a verified extraction of the Agda development.

Run (either one):

    scala-cli run examples/scala/StepanovCounts.scala
    scalac examples/scala/StepanovCounts.scala && scala StepanovCounts

Output (compiled with Scala 2.13.11, saved as `examples/scala/StepanovCounts.out.txt`):

```
f = x^3 + x + 1, d = 3, threshold 4d^3+10d^2+12d+4 = 238
A uses L = d+2, M = 2d+2, K = E+1-d.  Bound A: M*N(c) <= (L-1)q + E*d + K.
B/C: (d+1)q <= 4(d+1)N + 4d^2+d+1, checked only when threshold <= q.

    q   N(1)  N(-1)  hypA  A:M*N1  A:M*N-1   A rhs  A ok  thr  B/C lhs   B rhs   C rhs  B,C ok
    7      2      5 false      16       40      38   n/a false       28      72     120     n/a
   11      6      4 false      48       32      62   n/a false       44     136     104     n/a
   31     15     14 false     120      112     182   n/a false      124     280     264     n/a
   61     24     36 false     192      288     362   n/a false      244     424     616     n/a
  101     52     49 false     416      392     602   n/a false      404     872     824     n/a
  163     94     69 false     752      552     974   n/a false      652    1544    1144     n/a
  239    130    108  true    1040      864    1430  true true      956    2120    1768    true
  241    109    131  true     872     1048    1442  true true      964    1784    2136    true
  499    264    234  true    2112     1872    2990  true true     1996    4264    3784    true
 1009    516    492  true    4128     3936    6050  true true     4036    8296    7912    true
 2003   1002    998  true    8016     7984   12014  true true     8012   16072   16008    true
```

Columns: `hypA`, hypotheses of A for these L, K, M; `A ok`, whether M·N(±1) ≤ (L−1)q + Ed + K for both signs; `thr`, whether the threshold of B/C holds; `B/C ok`, whether both B and C hold. For q < 239 the hypotheses of A fail (for example M ≤ E fails for q = 7) and nothing is claimed; at q = 7 the inequality in fact fails for N(−1) (40 > 38), so the hypotheses matter. At the tested q ≥ 239 all inequalities hold, as the theorems require. The fixed-parameter lower bounds are about q/4.

## Verification

Each module checks with `agda --safe --without-K` (Agda 2.10.0 local build; CI uses 2.9.0). The recorded check times of the individual modules are about 2.6 to 9 s with about 0.6 to 1.4 GB, once the interfaces of the dependencies exist; rebuilding `HasseClearing` and `HasseFrobenius` in `agda-polynomial-algebra` takes several minutes.

## References

- S. A. Stepanov, "The number of points of a hyperelliptic curve over a finite prime field", Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969). [Theorem, equation (2)](https://www.mathnet.ru/eng/im2197) treats monic odd degree n ≥ 3 and primes p > 9n². The integer parameters above give a different constant.
- W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in Mathematics 536, Springer, 1976, [Chapter I, pp. 3–37](https://doi.org/10.1007/BFb0080439), for background on these equations.
- Treatments in Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 11: unverified.
