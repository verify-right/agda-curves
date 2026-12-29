{-# OPTIONS --safe --without-K #-}
-- Independence of the terms U_i(X, X^q)·f^(iE) when f has a place of multiplicity coprime to m.
--
-- Setting. As in `Curves.StepanovIndependence`: q = mE + 1, f ∈ R[X] with X-degree at most d and f^q = f(X^q), and
-- U_0, …, U_{m−1} ∈ R[X][Y] of X-degree at most K with m(K + d) < q. Instead of gcd(m, deg f) = 1, assume
--   * a place: a prime element p ∈ R[Y] of positive degree (Euclid property, decidable divisibility) such that
--     f, as a polynomial in Y, has exact p-adic valuation a with gcd(m, a) = 1;
--   * separation: a polynomial of X-degree at most K that vanishes at every c ∈ R with f(c) ≠ 0 is zero.
-- Result (`independence`). If some U_i ≠ 0 then Σ_{i<m} U_i(X, X^q)·f^(iE) ≠ 0.
-- Proof. A relation gives det M(U, f(X), f(Y)) = 0 in R[X][Y] (`Curves.NormVanishing`). For c with f(c) ≠ 0 the
-- specialization X = c (`Curves.NormSpecialization`) has F₁ = f(c), of valuation 0, and F₂ = f, of valuation a, so the
-- determinant is nonzero unless every U_i(c, ·) = 0 (`Curves.GoodPlaceDeterminant`). Then each Y-coefficient of
-- U_i vanishes wherever f ≠ 0 and is zero by separation.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.GoodPlaceIndependence {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
import Polynomial.ListRing R as X
import Polynomial.ListRing X.polyRing as Y
import Polynomial.XqDigits R as D
import Curves.PolynomialDegree R Dom as D1
import Curves.StepanovNonvanishing R Dom as NV
import Curves.StepanovIndependence R Dom as SI
import Curves.XqBelow R Dom as XB
import Curves.NormVanishing R Dom as NVan
import Curves.NormSpecialization R Dom as NS
import Curves.GoodPlaceDeterminant R Dom as GPD
import Curves.NormMatrix X.polyRing as NX
private module R = CommutativeRing R
private module C = CommutativeRing X.polyRing

module _ (p : X.Poly) (d : ℕ) (Dp : D1.Degree p (suc d))
  where
  import Curves.PlaceValuation X.polyRing D1.polyDomain p (D1.degree-nonzero Dp) as PV
  open PV using (Div; Ex)

  module _ (euclid : ∀ x y → Div (x C.* y) → Div x ⊎ Div y) (decDiv : ∀ y → Dec (Div y))
    (m′ a : ℕ) (cop : Coprime (suc m′) a) where
    m = suc m′

    independence : ∀ E K dd (f : X.Poly) (U : ℕ → Y.Poly) →
      Ex a f →
      D1.Bound f dd →
      NV.pow (suc (m * E)) f X.≈ₚ D.subst (suc (m * E)) (D.lift f) →
      (∀ i → i < m → XB.Bd K (U i)) →
      m * (K + dd) < suc (m * E) →
      (∀ g → D1.Bound g K → (∀ x → ¬ (X.eval f x R.≈ R.0#) → X.eval g x R.≈ R.0#) → g X.≈ₚ []) →
      (Σ ℕ λ i → i < m × ¬ (U i Y.≈ₚ [])) →
      ¬ D1.Zero (SI.sumTerms (SI.term (suc (m * E)) E f U) m)
    independence E K dd f U fEx Bf frob bU small sep (i₀ , i₀<m , nz) dep = nz (Y.coeffs λ j → coeff-zero j)
      where
      det0 = NVan.norm-vanishes m′ E K dd f U Bf frob bU small dep

      -- every U_i(x, ·) vanishes at a point x with f(x) ≠ 0
      at : ∀ x → ¬ (X.eval f x R.≈ R.0#) → ∀ i → i < m → NS.At.mapP x (U i) X.≈ₚ []
      at x fx i i<m with D1.decZero (NS.At.mapP x (U i))
      ... | yes z = z
      ... | no nzc = ⊥-elim (GPD.det-nonzero p d Dp euclid decDiv m′ a cop (λ k → NS.At.mapP x (U k))
            (NS.At.mapP x (Y.const f)) (NS.At.mapP x (D.lift f)) ex1 ex2 (i , i<m , nzc)
            (NS.At.specialize x {m} U (Y.const f) (D.lift f) det0))
        where
        κ : D1.Degree (X.eval f x ∷ []) 0
        κ = D1.degree-at fx (λ { (suc n) _ → R.refl })
        ex1 : Ex 0 (NS.At.mapP x (Y.const f))
        ex1 = _ , C.sym (C.*-identityʳ _) , GPD.p∤deg0 p d Dp euclid decDiv κ
        ex2 : Ex a (NS.At.mapP x (D.lift f))
        ex2 = Data.Product.Base.proj₁ fEx , C.trans (NS.At.mapP-lift x f) (Data.Product.Base.proj₁ (Data.Product.Base.proj₂ fEx)) , Data.Product.Base.proj₂ (Data.Product.Base.proj₂ fEx)

      coeff-zero : ∀ j → Y.coeff (U i₀) j X.≈ₚ []
      coeff-zero j = sep (Y.coeff (U i₀) j) (bU i₀ i₀<m j) λ x fx →
        R.trans (R.sym (NS.At.map-coeff x (U i₀) j)) (X.at (at x fx i₀ i₀<m) j)

  -- The same, for any m ≥ 1 (the result above is stated with m = m′ + 1).
  module _ (euclid : ∀ x y → Div (x C.* y) → Div x ⊎ Div y) (decDiv : ∀ y → Dec (Div y)) (a : ℕ) where
    independence-pos : ∀ m → Coprime m a → 1 ≤ m → ∀ E K dd (f : X.Poly) (U : ℕ → Y.Poly) →
      Ex a f →
      D1.Bound f dd →
      NV.pow (suc (m * E)) f X.≈ₚ D.subst (suc (m * E)) (D.lift f) →
      (∀ i → i < m → XB.Bd K (U i)) →
      m * (K + dd) < suc (m * E) →
      (∀ g → D1.Bound g K → (∀ x → ¬ (X.eval f x R.≈ R.0#) → X.eval g x R.≈ R.0#) → g X.≈ₚ []) →
      (Σ ℕ λ i → i < m × ¬ (U i Y.≈ₚ [])) →
      ¬ D1.Zero (SI.sumTerms (SI.term (suc (m * E)) E f U) m)
    independence-pos (suc m″) cop _ = independence euclid decDiv m″ a cop
