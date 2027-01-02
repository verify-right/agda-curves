# Hasse–Weil bound for y² = f(x) by character sums

## Problem

Let q = p^a be a power of an odd prime p, F_q a field on Fin q, and f a monic polynomial of degree 2g+1 over F_q. Let N be the number of points of y² = f(x) over F_q, counting one point at infinity. The Hasse–Weil bound for this curve is

  (N − q − 1)² ≤ 4g²·q.

Squarefreeness of f is not assumed. The general theorem is Weil's; the elementary proofs by Stepanov (hyperelliptic case) and Bombieri (all curves) bound point counts directly. The route here is different: it uses only the quadratic character, counting of irreducible polynomials, and linear algebra. It follows the classical "L-function" argument for character sums, so no Riemann–Roch and no curve theory appear.

## Idea

Write N_r for the number of points over F_{q^r}. The character sum over F_{q^r} counts affine points:

  #{(x,y)} = Σ_x (1 + χ_r(f(x))) = q^r + Σ_x χ_r(f(x)).

The error terms Σ_x χ_r(f(x)) are power sums of a single polynomial L(T) of degree ≤ 2g. An elementary estimate of power sums then gives the bound.

## Steps

1. **Quadratic character and fibre count.** For a in F_q, #{y : y² = a} = 1 + χ(a), where χ(a) = a^h (q = 2h+1) is the Euler-criterion character. *Agda:* `LinearAlgebra.FiniteFieldQuadraticCharacter` (`χ`, `χ-mul`, `nonsquare`, `fibre`).
2. **Norm compatibility.** The quadratic character of F_{q^r} is the quadratic character of F_q composed with the norm: (N_r x)^h = x^H with H = (q^r−1)/2. *Agda:* `LinearAlgebra.FiniteFieldNormCharacter` (`norm-suc`, `euler-norm`, `norm-zero`).
3. **Resultant weights.** For a monic irreducible π of degree d over F_q, set w(π) = χ(Res(π, f)) (up to the sign (−1)^{(2g+1)d} built into the weight). The resultant of π and f equals the norm of f at a root of π, so step 2 gives χ_{q^d}(f(α)) = w(π) for every root α of π. The conjugates of α are its q-power Frobenius images; π has exactly these roots. *Agda:* `Matrix.ResultantWeight`, `Matrix.ResultantRoot`, `Matrix.ResultantFactors`, `LinearAlgebra.FiniteFieldResultantNorm` (`res-conjugates`, `norm-res`), `LinearAlgebra.FiniteFieldResultantSymmetry` (`res-symmetry`), `LinearAlgebra.FiniteFieldIrreducibleRoots` (`roots-exactly`, `no-roots`), `LinearAlgebra.FiniteFieldConjugates`.
4. **Numerator L(T).** Define L(T) = Σ_n c_n Tⁿ, c_n = Σ over monic h of degree n of w(h) with w multiplicative on products of monic polynomials. Then c₀ = 1 (the empty product), and c_n = 0 for n > 2g: for n ≥ 2g+1 the sum over monic h of degree n of the character of Res(h, f) vanishes, because Res(h, f) depends only on h mod f, and the values of h mod f cover F_q[X]/(f) uniformly while χ is a non-trivial character on an odd-degree weight. *Agda:* `Matrix.QuadraticLVanishing` (`Lcoeff-zero`, `Lcoeff-vanishes`), `Matrix.PolynomialMonic`, `Algebra.VectorSum`, `Algebra.VectorSumFin.finiteSum`, `Matrix.QuadraticLSeries` (`L-zero`, `L-vanishes`).
5. **Weighted monic-polynomial identity and log-derivative form.** Unique factorisation of monic polynomials into monic irreducibles gives the Euler product Σ_h w(h)Tᵈᵉᵍʰ = Π_π (1 − w(π)T^{deg π})⁻¹. Taking the logarithmic derivative, the power sums of L's inverse roots satisfy

     p_r = −Σ_{d | r} d · Σ_{deg π = d} w(π)^{r/d}.

   The counting identity behind this is: per degree n, the weighted sum over monic h equals the weighted count of products of irreducibles (`MonicGauss.per-monic`, `Weighted.degree-identity`, `point-identity`). *Agda:* `Algebra.ScaledSum`, `Algebra.MonicWeightedSum`, `Polynomial.LogDerivativeSeries`, `Polynomial.PowerSumRecursion`, `Polynomial.LogDerivative`.
6. **Frobenius orbits and irreducible counts.** Affine points over F_{q^r} with f(x) ∈ F_{q^r} are grouped by the minimal polynomial π of x over F_q; an irreducible of degree d | r contributes d points x of F_{q^r}. Summing w(π)^{r/d} over the d roots gives the divisor sum

     S_div(r) = Σ_{deg π | r} deg π · w(π)^{r/deg π}   (`S-divisor`, `Sdiv`).

   Hence #affine points over F_{q^r} = q^r + S_div(r) (`count`, `affine-count≡`, `FiniteFieldQuadraticSumCountAll.count`). No formula for the number of irreducibles is needed; only that the roots of π are its d distinct conjugates.
7. **Power sums.** Combining 5 and 6, for all r ≥ 1,

     p_r(L) = −(N_r − q^r − 1),

   with the single point at infinity accounted for by the −1. *Agda:* `Curves.HasseWeilLSeries` (`power-sum`), `Matrix.QuadraticPowerSumAll` (`power-sum-all-ℤ`, `power-sum-all-ℚ`).
8. **Uniform window estimate and sharp trace bound.** L has integer coefficients, degree ≤ 2g, c₀ = 1 and c₁ = −p₁ = N₁ − q − 1. Write L(T) = Π(1 − α_iT). The coarse bound |N_{2(j+1)} − q^{2(j+1)} − 1| ≤ 2g·q^{(j+1)}·(1 + o(1)) (a "window" valid for all large even extensions, `Curves.PointEstimateFamily.window`) bounds each |α_i|² by q asymptotically. The standard tensor-power argument turns the coarse window into the sharp statement |p_r| ≤ 2g·q^{r/2} at r = 1, whence (c₁)² ≤ (2g)²·q. *Agda:* `Curves.SharpTraceFromPointCounts` (`Interface`, `sharp-ℤ`, `degree-zero`), `Curves.SharpTraceHyperelliptic` (`sharp-trace`, `hasse-weil-odd`, `hasse-weil-zero`, `powerSum-one`), `Curves.ExtensionAffineCountWindow` (`X≡`), `Curves.HasseWeilOddBound`.

**Final assembly.** `Curves.HasseWeilBound.hasse-weil : ∀ g f₀ → Below f₀ (suc (g+g)) → (N₁−q−1)² ≤ (2g)²·q`, with f = X^(2g+1) + f₀. For g = 0 it is `Curves.HasseWeilZeroFinal`, for g ≥ 1 `Curves.HasseWeilOddBound.bound`. Both use the point count `FiniteFieldQuadraticSumCountAll.count`; the second also uses the window comparison `HasseWeilOddBound.X≡`.

## Zeta rationality

Let Z(T) = exp(Σ_{r≥1} N_r Tʳ/r) over ℚ. Then Z(0) = 1 and T·Z′ = (Σ N_r Tʳ)·Z. By step 7, N_r = 1 + qʳ − p_r(L), so (1−T)(1−qT)·Z and L have the same logarithmic derivative −Σ p_r(L)Tʳ and the same constant coefficient 1. Comparing coefficients of Tⁿ determines n·z_n from z_0, …, z_{n−1}, and n can be cancelled in ℚ. Hence

  (1−T)(1−qT)·Z(T) = L(T), deg L ≤ 2g, L(0) = 1, L ∈ ℤ[T].

This holds for every g ≥ 0 and uses neither step 8 nor Riemann–Roch. *Agda:* `Curves.FormalExponential`, `Curves.ZetaFromPowerSums.rational`, `Curves.PointCountZeta`, `Curves.ZetaHyperelliptic` (`zeta-rational`, `L-degree`, `L-zero`). The functional equation of L is not proved.

## Example: y² = x³ − x over F₅ (g = 1)

N_r = 8, 32, 104, 640 for r = 1..4. Power sums p_r = (5^r + 1) − N_r = −2, −6, 22, −14. Newton's identity p₁ = −c₁ gives c₁ = 2 = N₁ − q − 1, and c₂ = 5 = q (functional equation), so L(T) = 1 + 2T + 5T². The bound holds: c₁² = 4 ≤ 4·1²·5 = 20. Reproduce with `python3 examples/python/sharp_trace_check.py`; the script also asserts the recurrences p₃ = e₁p₂ − e₂p₁, p₄ = e₁p₃ − e₂p₂, and (1−T)(1−5T)·Z = L modulo T⁵. This is a numerical regression test; there is no Agda instance of this example.

## Assumptions

Parameters of `Curves.HasseWeilBound`: F_q on `Fin (suc Q)` with commutative-ring structure, inverses for nonzero elements, 1 ≢ 0, characteristic equation `rep _⊕_ 𝟘 (suc Q) 𝟙 ≡ 𝟘`, `Prime (suc Q)`, h with h + h ≡ Q (q odd), and ⊖𝟙 ≢ 𝟙. No postulates, axioms or holes (checked by grep). The proofs are constructive; the polynomial modules' weights live in ℤ, ℚ.

## Status of the claims

- *Review status:* this document was written by a documentation agent from the module headers, not from a line-by-line reading of the modules. Step descriptions may be imprecise.
- *Proved in Agda* (agent-reported checks, exit 0; not yet re-run by a human): all steps above, including the final theorem.
- *Tested, not proved:* the F₅ example (Python only).
- *Prime powers:* `Curves.HasseWeilBoundPower` proves the bound over F_q with q = p^a, p an odd prime, p·1 = 0. The windows use suc t = p^(a·suc j); the point counts, L-series and trace bound keep q. Regression: y² = x³ − x over F_9 = F_3[i]/(i² + 1) has 15 and 63 affine points over F_9 and F_81, squared error 36 = (2g)²·q (`examples/python/sharp_trace_check.py`).
- *Not claimed:* even degree, characteristic 2, or zeta rationality over non-prime fields (`Curves.ZetaHyperelliptic` is stated for prime fields). Performance: the tower sums `Sdiv` and the fibre sums are declared opaque with a definitional equation (`Sdiv-def`, `sum-def`) to avoid expensive unfolding; this does not affect the statements.

## References

Verified to exist (pages opened or found):

- S. Kopparty, *The Weil bounds*, Topics in Finite Fields, Rutgers, Fall 2013 (rev. 2017): <https://sites.math.rutgers.edu/~sk1233/courses/finitefields-F13/weil.pdf>. Stepanov/Bombieri proofs of the character-sum bounds, including the quadratic character (Theorem 2 of the notes treats Yᵉ − g(X)). *Related result*, not the route formalised here.
- T. Tao, *The Bombieri–Stepanov proof of the Hasse–Weil bound*, 2 May 2014: <https://terrytao.wordpress.com/2014/05/02/the-bombieri-stepanov-proof-of-the-hasse-weil-bound/>. Expository source for Weil's theorem for curves; *not* ported.
- R. Lidl, H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its Applications 20, Cambridge UP, 1997: <https://www.cambridge.org/universitypress/subjects/mathematics/algebra/finite-fields-2nd-edition> (publisher page found by search; direct fetch returned 403).
- MIT 18.782 Lecture 37 (Hasse–Weil for curves): <https://math.mit.edu/~roed/courses/18.782/LectureNotes37.pdf> (found by search only).

**Unverified:** chapter numbers (Ch. 6 character sums, Ch. 3 polynomials over finite fields) and any theorem numbers in Lidl–Niederreiter; the attribution of the L-function/numerator argument to a specific theorem there; that the coarse-to-sharp "tensor power" step matches a published statement (it is the standard Weil/Bombieri amplification, cited here from memory). Relation to the literature: the Agda development is a constructive formalisation of the classical character-sum argument, not a port of a specific Lean or paper proof.
