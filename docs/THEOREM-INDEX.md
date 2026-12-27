# Theorem index

Modules of `agda-curves`. All modules check with `--safe --without-K`; there are no postulates.

| Module | Summary |
|---|---|
| `Curves.DecDomain` | `DecDomain R`: decidable `a ≈ 0` and no zero divisors for a commutative ring R. |
| `Curves.PolynomialDegree` | Setoid-equality degrees over a `DecDomain`: `degree-unique`, `view`, `lead-*`, `degree-*`, `zero-product`; `polyDomain`: R[X] is again a `DecDomain`, so R[X][Y] has no zero divisors. |
| `Curves.StepanovNonvanishing` | `nonvanishing`: with q = 2E+1, f monic of degree d, `NonSquare f`, f^q = f(X^q) and 2K+d < q, U(X,X^q) + f^E V(X,X^q) ≠ 0 for U, V ∈ R[X][Y] with X-degrees ≤ K, not both zero (Stepanov step 6). `odd⇒NonSquare`: odd degree implies `NonSquare f`. |
