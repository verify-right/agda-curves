# Theorem index

Modules of `agda-curves`. All modules check with `--safe --without-K`; there are no postulates.

Origin: the Lean code, paper or textbook cited in the comments of the module. A cited Lean theorem may be a counterpart instead of the source. Empty: not recorded yet.

| Module | Summary | Origin |
|---|---|---|
| `Curves.DecDomain` | `DecDomain R`: decidable `a ≈ 0` and no zero divisors for a commutative ring R. |  |
| `Curves.PolynomialDegree` | Setoid-equality degrees over a `DecDomain`: `degree-unique`, `view`, `lead-*`, `degree-*`, `zero-product`; `polyDomain`: R[X] is again a `DecDomain`, so R[X][Y] has no zero divisors. | Lang, *Algebra* |
| `Curves.StepanovNonvanishing` | `nonvanishing`: with q = 2E+1, f monic of degree d, `NonSquare f`, f^q = f(X^q) and 2K+d < q, U(X,X^q) + f^E V(X,X^q) ≠ 0 for U, V ∈ R[X][Y] with X-degrees ≤ K, not both zero (Stepanov step 6). `odd⇒NonSquare`: odd degree implies `NonSquare f`. |  |
| `Curves.FinSumHom` | `sum-hom`: a monoid homomorphism commutes with finite sums; `sum-cong`, `sum-zero`. |  |
| `Curves.PolynomialKernel` | `kernel-grids`: for two L x K grids of polynomials in M columns, each with degree bound N and M*N < 2LK, there are grids of field scalars u, v, not all zero, with sum u_lj P_ljk + sum v_lj Q_ljk = 0 for all k (via `wide-kernel`). `kernel-family`: the same for one family. |  |
| `Curves.MonicNonSquare` | `nonSquare`: over a field (decidable zero, no zero divisors, inverses), if f ≉ g·g for every g then `NonSquare f`. `solution⇒square`: f·u² ≈ v², u ≠ 0 implies f ≈ g·g, by strong induction on deg u with `descent` ((u,v) ↦ (r, f·u − q·v), v = q·u + r) and `quotient-remainder` (division with remainder). |  |
| `Curves.StepanovEvaluation` | `Grids.low-eval`: with W = Wu u + Wv v = Σ_l (U_l + f^E V_l) X^(lq) over F_q (q = 2E+1), for k < M ≤ E and f(x)^E = c: f(x)^k (H_k W)(x) = (Σ u·Pᵤ + Σ v·Pᵥ)(x), Pᵤ = (f^k H_k X^j) X^l, Pᵥ = c·B_{k,j} X^l. Also `fermat`, `pow-q` (x^(lq) = x^l), `eval-term`. |  |
| `Curves.TabulatePolynomial` | `coeff-tabulate`, `coeff-tabulate-high`: the coefficients of `tabulate g`. |  |
| `Curves.StepanovSubstitution` | `Wu≈subst`: Wu g = (rows g)(X, X^q); `Wv≈`: Wv g = f^E Wu g; `frob`: f^q = f(X^q) as `subst q (lift f)`; `subst-tabulate`, `tab-row`. |  |
| `Curves.StepanovAuxiliary` | `auxiliary-polynomial`: for f monic of degree d, NonSquare, c in F_q (q = 2E+1), M <= E, M(Md+K+L) < 2LK and 2(K∸1)+d < q, there are u, v with W = Wu u + Wv v nonzero and (H_k W)(x) = 0 for all k < M and x with f(x)^E = c, f(x) != 0. Also `bᵤ`, `bᵥ` (degree bounds), `vanishing-at`, `nonvanishing-W`, `bound-arith`. |  |
| `Curves.StepanovBound` | `stepanov` (theorem A): 1 <= L, 1 <= K, M <= E, M(Md+K+L) < 2LK, 2(K∸1)+d < q give M·N c <= (L∸1)q + Ed + K, where N c = length of the filter of `allFin q` by f x != 0, (f x)^E = c. Also `below-W` (degree bound of W), `unit-sep`. |  |
| `Curves.StepanovArithmetic` | `parameters`, `parameters-∸`: if 4d³+10d²+12d+4 ≤ q = 2E+1 and K+d = E+1 (or K = E+1∸d), then 1 ≤ d+2, 1 ≤ K, 2d+2 ≤ E, M(Md+K+L) < 2LK and 2(K∸1)+d < q for L = d+2, M = 2d+2. |  |
| `Curves.StepanovArithmetic` (counting) | `count`, `counts`: from M·N₂ ≤ (L-1)q + E·d + K (L = d+2, M = 2d+2, q = 2E+1, K+d = E+1) and q ≤ N₁+N₂+d, (d+1)q ≤ 4(d+1)N₁ + 4d²+d+1; `counts` gives it for N₁ and N₂ from the bounds for both. |  |
| `Curves.StepanovCover` | `cover`: for f of degree d over F = Fin q, q = 2E+1, q ≤ N 1 + N (-1) + d. Also `cover-length` (a list is no longer than three covering filters). |  |
| `Curves.SquareValues` | `square-values` (B), `nonsquare-values` (C): f monic of degree d, `NonSquare f`, 4d³+10d²+12d+4 ≤ q = 2E+1 give (d+1)q ≤ 4(d+1)N 1 + 4d²+d+1 and (d+1)q ≤ 4(d+1)N (-1) + 4d²+d+1. |  |
| `Curves.SquareValueExists` | `square-value-exists` (D): under the hypotheses of B there are a, b with a ≠ 0, a ≠ 1, f a ≠ 0 and b·b = f a. |  |
| [Curves.StepanovScale](../src/Curves/StepanovScale.agda) | `scale`, `conditions`, `radius²`, `estimate` and `combine` choose integer parameters and bound both signs, including small fields. |  |
| [Curves.StepanovError](../src/Curves/StepanovError.agda) | `bound` assumes a monic polynomial satisfying `NonSquare`. `squarefree-bound` derives the [affine error estimate](../README.md#how-to-get-a-square-root-error) from positive degree and squarefreeness. |  |
| [Curves.AffineFibres](../src/Curves/AffineFibres.agda) | `affine-count` certifies the exact number of solutions by fibres. `affine-error` also supplies r² ≤ q and both inequalities with error C(d)r. |  |
