{-# OPTIONS --safe --without-K #-}
-- The Stepanov parameters of `Curves.StepanovParameters` give the Weil-type statement of
-- `Curves.StepanovErrorMany.Error`.
--
-- Setting: F = Fin q, q = mE + 1, m ≥ 1, f of degree d with independence `SA.Indep f d` (for instance
-- gcd(m, d) = 1). Let n = m · N 1 + #roots f (`Curves.StepanovErrorMany.affine`).
--
-- `error-of-good`: if `P.Good m E d M` for some M, then `SE.Error m d n`, i.e. there is r with
-- 1 ≤ r, r² ≤ q and |n − q| ≤ m (C r + d), where C = `Curves.StepanovScaleMany.constant m d`.
--
-- Proof. Let M be admissible. Let r be the least integer with q ≤ 4r² (so r ≤ M and r² ≤ q; see
-- `shrink`). Then `P.Good m E d r` holds, because 2md + 2r + 2 ≤ 2md + 2M + 2 ≤ q. Bound-indep
-- (`Curves.StepanovParametersBound.bound-indep`) with the multiplicity r gives |n − q| ≤ m (6(md+1) r + d).
-- Finally 6(md + 1) ≤ C (`constant-bound`), so the radius r serves as the radius of `Error`.
--
-- Source: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Ch. I §3 and Ch. II.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (yes; no)
module Curves.StepanovParametersError {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)

import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovBoundMany {m} {E} isField inverse nontrivial as SB
import Curves.StepanovErrorMany {m} {E} isField inverse nontrivial as SE
import Curves.StepanovParameters as P
import Curves.StepanovParametersBound {m} {E} isField inverse nontrivial as PB
import Curves.StepanovScaleMany as Sc

-- (j+2)² + (3j² + 4j) = 4(j+1)².
sq-eq : ∀ j → suc (suc j) * suc (suc j) + (3 * j * j + 4 * j) ≡ 4 * (suc j * suc j)
sq-eq = solve-∀

-- (k+1)² ≤ q whenever 4k² ≤ q (k ≥ 0).
sq-le : ∀ p k → 4 * (k * k) ≤ suc p → suc k * suc k ≤ suc p
sq-le p zero _ = s≤s z≤n
sq-le p (suc j) h = NP.≤-trans (NP.m≤m+n _ (3 * j * j + 4 * j)) (NP.≤-trans (NP.≤-reflexive (sq-eq j)) h)

shrink-step : ∀ p k → (∃ λ r → 1 ≤ r × r ≤ k × suc p ≤ 4 * (r * r) × r * r ≤ suc p) →
  ∃ λ r → 1 ≤ r × r ≤ suc k × suc p ≤ 4 * (r * r) × r * r ≤ suc p
shrink-step p k (r , 1≤r , r≤k , q≤4r² , r²≤q) = r , 1≤r , NP.≤-trans r≤k (NP.n≤1+n k) , q≤4r² , r²≤q

-- Least-type reduction: q ≤ 4M² gives r ≤ M with q ≤ 4r² and r² ≤ q (q = suc p).
shrink : ∀ p M → suc p ≤ 4 * (M * M) →
  ∃ λ r → 1 ≤ r × r ≤ M × suc p ≤ 4 * (r * r) × r * r ≤ suc p
shrink p zero ()
shrink p (suc k) h with suc p NP.≤? 4 * (k * k)
... | yes h′ = shrink-step p k (shrink p k h′)
... | no h′ = suc k , s≤s z≤n , NP.≤-refl , h , sq-le p k (NP.<⇒≤ (NP.≰⇒> h′))


-- 6(md + 1) ≤ C = (2d + 2 + m) m (8m + d) for m ≥ 1; the difference is a polynomial with
-- nonnegative coefficients in a = m − 1 and d.
constant-poly : ∀ a d → 6 * (suc a * d + 1) + (13 * d + 30 * a * d + 17 * a * a * d + 2 * d * d + 2 * a * d * d
    + 18 + 56 * a + 40 * a * a + 8 * a * a * a)
  ≡ (2 * d + 2 + suc a) * (suc a * (8 * suc a + d))
constant-poly = solve-∀

constant-bound : ∀ m d → 1 ≤ m → 6 * (m * d + 1) ≤ Sc.constant m d
constant-bound zero _ ()
constant-bound (suc a) d _ = NP.≤-trans (NP.m≤m+n _ _) (NP.≤-reflexive (constant-poly a d))

-- Main statement.
error-of-good : ∀ f {d M} → D1.Degree f d → SA.Indep f d → P.Good m E d M →
  SE.Error m d (SE.affine f)
error-of-good f {d} {M} Df ind g with shrink (m * E) M (P.Good.q≤4M² g)
... | r , 1≤r , r≤M , q≤4r² , r²≤q = r , 1≤r , r²≤q , upper , lower
  where
  gr : P.Good m E d r
  gr = record
    { 1≤m = P.Good.1≤m g
    ; 1≤M = 1≤r
    ; M≤E = NP.≤-trans r≤M (P.Good.M≤E g)
    ; q≤4M² = q≤4r²
    ; big = NP.≤-trans (s≤s (s≤s (NP.+-monoʳ-≤ (2 * (m * d)) (NP.*-monoʳ-≤ 2 r≤M)))) (P.Good.big g)
    }
  bnd = PB.bound-indep f Df ind gr
  mono : m * (6 * (m * d + 1) * r + d) ≤ m * (Sc.constant m d * r + d)
  mono = NP.*-monoʳ-≤ m (NP.+-monoˡ-≤ d (NP.*-monoˡ-≤ r (constant-bound m d (P.Good.1≤m g))))
  upper = NP.≤-trans (proj₁ bnd) (NP.+-monoʳ-≤ (suc (m * E)) mono)
  lower = NP.≤-trans (proj₂ bnd) (NP.+-monoʳ-≤ (SE.affine f) mono)
