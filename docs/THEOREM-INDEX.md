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
| [Curves.StepanovParameters](../src/Curves/StepanovParameters.agda) | Integer parameters for `Curves.StepanovBoundMany.stepanov`: K = E ∸ d, M with q ≤ 4M² (e.g. ⌊√q⌋), L = ⌊M(Md+K)/(mK−M)⌋ + 1. `Good m E d M` (1 ≤ m, 1 ≤ M ≤ E, q ≤ 4M², 2md+2M+2 ≤ q) gives, by `hypotheses`, 1 ≤ L, 1 ≤ K, M(Md+K+L) < mLK and m(K∸1)+md < q. `estimate`: M N ≤ (L∸1)q + (m∸1)Ed + K implies m N ≤ q + 6(md+1)M. Natural-number arithmetic only; not yet connected to `Curves.StepanovErrorMany.Error`. Compared with `Curves.StepanovScaleMany` (m N ≤ q + (2d+2+m)m(8m+d)·r, r ≈ √(E/2m)): constant about 4 times smaller at q ≥ 60 (m,d) = (2,1),(2,3),(3,2),(5,4), and applicable for smaller q only when 2md+2M+2 ≤ q (none at q = 21, d = 3 or q = 51, d = 4, m = 5). Both are O(√q); the constant 2md is not obtained. | Schmidt, LNM 536, Ch. I |
| [Curves.AffineFibres](../src/Curves/AffineFibres.agda) | `affine-count` certifies the exact number of solutions by fibres. `affine-error` also supplies r² ≤ q and both inequalities with error C(d)r. |  |
| `Curves.StepanovIndependence` | `independence`: for f of degree d with gcd(m, d) = 1 and U_i ∈ R[X][Y] of X-degree ≤ K, not all zero, Σ_{i<m} U_i(X, X^q) f^(iE) ≠ 0 when q = mE+1 and m·K + m·d < q. Generalizes `nonvanishing` (m = 2). | Schmidt, *Equations over Finite Fields*, LNM 536, Ch. I |
| `Curves.PolynomialKernelMany` | `kernel-grids`: for m grids P_i of L x K polynomials in M columns with degree bound N and M·N < m·L·K there are scalars w, not all zero, with Σ w_ilj P_iljk = 0 for all k. | |
| `Curves.StepanovEvaluationMany` | `Grids.low-eval`: for W = Σ_i Σ_l Σ_j w_ilj f^(n_i) X^j X^(lq) over F_q (q = m·E+1), k < M ≤ q and f(x)^(n_i) = c_i: f(x)^k (H_k W)(x) = (Σ w·P)(x). Also `fermat`, `eval-pow`. | |
| `Curves.StepanovSubstitutionMany` | `Wn≈subst`: Wn f e g = (rows g)(X, X^q) · f^e; `frob`: f^q = f(X^q). | |
| `Curves.StepanovAuxiliaryMany` | `auxiliary-polynomial`: gcd(m, d) = 1, M ≤ E, M(Md+K+L) < m·L·K and m(K∸1)+m·d < q give W ≠ 0 with (H_k W)(x) = 0 for k < M and every x with f(x) ≠ 0, f(x)^E = c. | Schmidt, LNM 536, Ch. I |
| `Curves.StepanovBoundMany` | `stepanov`: the hypotheses of `auxiliary-polynomial` give M·N c ≤ (L∸1)q + (m∸1)E·d + K, N c = #{x \| f x ≠ 0, (f x)^E = c}. Generalizes `Curves.StepanovBound`. | Schmidt, LNM 536, Ch. I |
| `Curves.RootsOfUnity` | `μ`, `μ-unique`, `μ-bound`: the m-th roots of unity of Fin q are distinct and at most m (m ≥ 1); `xm1-degree`, `eval-xm1`. | Lang, *Algebra*, IV Cor. 1.6 |
| `Curves.StepanovCoverMany` | `cover`: q = mE+1 ≤ Σ_{c ∈ μ_m} N c + d; `roots≤d`. Generalizes `Curves.StepanovCover`. | |
| `Curves.StepanovScaleMany` | `scale`, `conditions`, `radius²`, `cap`, `estimate`, `combine`: parameters M = m·t, K = 2m·t², L = t+d+2 satisfy the hypotheses of `stepanov` and give m·N c ≤ q + C r, C = `constant m d`. | |
| `Curves.StepanovErrorMany` | `bound`: for gcd(m, d) = 1, m ≥ 1 and q = mE+1, the count n = m·N 1 + #roots f of y^m = f(x) satisfies n ≤ q + m(C r + d) and q ≤ n + m(C r + d) with r² ≤ q. Generalizes `Curves.StepanovError.bound`. | Schmidt, LNM 536, Ch. I-II |
| `Curves.GradedDeterminant` | `det-graded`: if every entry of an n×n matrix lies in grade t of a ring grading B, det lies in grade n·t; `box-not`: a sum with one term outside grade n and all others inside is outside grade n. | |
| `Curves.XqBelow` | `Bd`, `Bd-*`, `det-Bd`: X-degree bounds on R[X][Y] are closed under +, ×, and det (bound n·t). | |
| `Curves.NormMatrix` | `M`, `null-row`, `det-zero`: matrix of multiplication by Σ U_i Zⁱ on C[Z]/(F₁Zᵐ − F₂) (scaled by F₁); if F₂ = F₁wᵐ and Σ U_i wⁱ = 0 then det M = 0. | Lang, *Algebra*, VI §5 |
| `Curves.NormMatrixHom` | `det-M-hom`: a ring homomorphism h maps det M(U, F₁, F₂) to det M(h U, h F₁, h F₂). | |
| `Curves.NormVanishing` | `norm-vanishes`: if Σ U_i(X, X^q)·f^(iE) = 0, f^q = f(X^q) and m(K+d) < q, then det M(U, f(X), f(Y)) = 0 in R[X][Y]. | |
| `Curves.PlaceValuation` | `grading`, `Ex`, `Ex-*`, `Ex-notB`: for p with the Euclid property, the grading B n x := pⁿ ∣ x and exact valuations (x = y·pᵛ, p ∤ y). | |
| `Curves.WordSums` | `sum-or-zero`: for τ : Vec (Fin n) n, ε τ = 0 or Στ = Σ id; `ε-unit`: ε of a word with distinct letters is ±1. | |
| `Curves.CyclicIndex` | `δ`, `lap`, `δ-spec`, `δ-inj`, `δ-injˡ`: cyclic difference (j−k) mod m and its wrap indicator. | |
| `Curves.WeightSums` | `wsum-identity`, `wsum-strict`: sums of weights along a word; equality forces the identity word. | |
| `Curves.ValuationDeterminant` | `det-nonzero`: if U_i has valuation v_i, F₁ valuation 0, F₂ valuation a, and w_i = m·v_i + a·i is minimal at i₀ and injective on i < m, then det M(U, F₁, F₂) ≠ 0. | Lang, *Algebra*, VI §5 |
| `Curves.NormSpecialization` | `specialize`: det M(U, F₁, F₂) = 0 over R[X][Y] implies det of the specialization at X = x vanishes over R[Y]. | |
| `Curves.ResidueSeparation` | `separated`: m·v_i + a·i = m·v_j + a·j with gcd(m, a) = 1 and i, j < m gives i = j; `minimum`. | |
| `Curves.PlaceExistence` | `valuation`: every nonzero polynomial of bounded degree has a p-adic valuation, for p of positive degree with decidable divisibility. | |
| `Curves.GoodPlaceDeterminant` | `det-nonzero`: valuation grading at a place p with Ex a F₂, Ex 0 F₁, gcd(m, a) = 1 and some U_i ≠ 0 gives det M ≠ 0. | Lang, *Algebra*, VI §5 |
| `Curves.GoodPlaceIndependence` | `independence`, `independence-pos`: Σ U_i(X, X^q) f^(iE) ≠ 0 for f with a good place (prime p, multiplicity a coprime to m). | Schmidt, LNM 536, Ch. II |
| `Curves.StepanovAuxiliaryMany` | `Indep f d`: the independence hypothesis; `indep-coprime`: the case gcd(m, d) = 1. | |
| `Curves.StepanovErrorMany` | `bound-indep`: `Error m d (affine f)` from any `Indep f d`; `bound` is the gcd(m, d) = 1 case. | Schmidt, LNM 536, Ch. II |
| `Curves.StepanovErrorPlace` | `separation`: g of degree ≤ K vanishing where f ≠ 0 is zero when K + d < q; `bound-place`: `Error m d (affine f)` for f with a good place of multiplicity a, gcd(m, a) = 1. | Schmidt, LNM 536, Ch. II |
| `Curves.PolynomialDivision` | `dec∣`: divisibility `b ∣ a` of polynomials over a discrete field is decidable for b ≠ 0 (remainder of `Euclid.divide`). | Lang, *Algebra*, IV §1 |
| `Curves.IrreduciblePrime` | `euclid`: if p has degree d ≥ 1 and every divisor of positive degree has degree ≥ d (`Irr p d`), then p ∣ x·y gives p ∣ x or p ∣ y (Bezout). | Lang, *Algebra*, IV §1 |
| `Curves.MonicDivisor` | `exists-irr`: a monic polynomial of degree n ≥ 1 over Fin (suc n) has a monic divisor p with `Irr p d`, 1 ≤ d (strong induction, finite search by `decVec`). | Lang, *Algebra*, IV §1 |
| `Curves.OddPlace` | `place-any`: the same place for any f of degree k that is not c·g^l; `place`: a monic f of degree k over Fin (suc n) that is not g^l (l ≥ 2) has a prime place p (`Irr p d`, d ≥ 1) and an exact valuation f = z·pᵃ, p ∤ z, with l ∤ a. | Lang, *Algebra*, VI §9 |
| `Curves.StepanovErrorPower` | `bound-power`: `Error m d (affine f)` for monic f not an l-th power, m = l^k, l prime; `bound-nonsquare`: m = 2, f monic and not a square (d even allowed); `bound-power-any`, `bound-nonsquare-any`: the same without monicity, for f not a constant times an l-th power (square). | Schmidt, LNM 536, Ch. II |
| `Curves.NormTransfer` | `norm`, `Place.At.rank-divides`, `Place.At.transfer`: if Aᵏ = xI in rank r and x has exact valuation e, then k divides re. For k = rℓ > 0, ℓ divides e. | Determinant multiplicativity and exact valuations |
| `Curves.RankDivisibility` | `rank-multiple`: for each prime p dividing m > 0, allow a different e with p ∤ e and m ∣ re. Then m ∣ r, including repeated prime factors. | Euclid’s lemma, `Data.Nat.Primality.Factorisation.factorise` |
| `Curves.CompositeRank` | `composite-rank`: over a finite field, Aᵐ = f u bᵐ I with u a nonzero constant, b nonzero and f of known degree excluding c gˡ for every prime l dividing m > 0 forces m to divide the matrix dimension. `prime-step` rules out degree t with 0 < t < l using just one place and dimension Nt. `at-point` forces every coefficient to vanish for a singular specialized norm matrix. | `OddPlace.place-any`, `NormTransfer`, `RankDivisibility` |
| `Curves.SingularImage` | `image`: a nonzero singular square matrix has a nonzero minor of strictly intermediate size with every one-step border zero. | `Matrix.SkeletonReconstruction.scaled-skeleton` |
| `Curves.CyclicAction` | `cycle`, `scalar`: a scaled cyclic action on rows with wrap factor a and a cancellable maximal minor has (n+1)st power a dⁿ⁺¹ I. | `Matrix.CoAdjugate.left-coadjugate` |
| `Curves.NormShift` | `shift`: each shifted column of M is a column times a scalar when a F₁ = F₂. | `NormMatrix.entry-ge`, `entry-lt` |
| `Curves.NormImage` | `nonsingular`: a nonzero norm matrix is nonsingular if there are no smaller representations of Zᵐ = a after clearing a nonzero denominator. | `SingularImage`, `NormShift`, `CyclicAction` |
| `Curves.CompositeIndependence` | `independence`: coefficient separation after Frobenius substitution for every positive exponent under `CompositeRank.Primitive`. | `NormVanishing`, `NormSpecialization`, `CompositeRank.at-point` |
| `Curves.StepanovErrorComposite` | `independence`, `bound-composite`: for q = mE + 1 and m positive, f of degree d, f ≠ c gˡ for every prime l dividing m, obtain `StepanovErrorMany.Error m d (affine f)`. | `StepanovErrorPlace.separation`, `StepanovErrorMany.bound-indep` |
| `Curves.TowerBasis` | `Coordinates.flatten-nested`, `nested-flatten`, `Powers.basis`, `degree-product`: flatten successive power coordinates and identify their monomials under w = zˡ. | `Data.Fin.Properties.combine-remQuot`, `remQuot-combine` |
| `Curves.BinomialInverse` | `stage-inverse`: at every positive divisor of a primitive exponent, construct a two-sided inverse of the cleared multiplication matrix with an explicit nonzero common denominator. | `CompositeRank.at-point`, `Matrix.GramProjector` |
| `Curves.SaturatedCover` | `saturated` proves that a finite cover with no spare capacity fills each set. | List filtering, natural cancellation |
| `Curves.PowerFibres` | `Fibres.one`, `full`, `empty` count solutions to yᵐ = a for q = 1 + mE using Fermat as input. | `Curves.SaturatedCover`, `Curves.RootsOfUnity` |
| `Curves.AffineFibresMany` | `affine-count` identifies enumeration with the fibre formula. `enumerated-bound` bounds the actual point count. | `Curves.PowerFibres`, `Curves.StepanovErrorComposite` |
