{-# OPTIONS --safe --without-K #-}
-- Specialization X ↦ c of the norm determinant.
--
-- For c ∈ R, evaluation at c is a ring homomorphism R[X] → R, and applying it to the coefficients gives a ring
-- homomorphism `mapP` : R[X][Y] → R[Y] (`Polynomial.Map`), with mapP (const f) = const (f(c)) and mapP (lift f) = f.
-- By `Curves.NormMatrixHom`, a vanishing norm determinant det M(U, f(X), f(Y)) over R[X][Y] gives
-- det M(U(c, ·), f(c), f(Y)) = 0 over R[Y].
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.NormSpecialization {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base using (ℕ; suc)
open import Data.List.Base using ([])
import Polynomial.ListRing R as X
import Polynomial.ListRing X.polyRing as Y
import Polynomial.XqDigits R as D
import Polynomial.MkHom as MK
import Matrix.Determinant X.polyRing as DX
import Matrix.Determinant Y.polyRing as DY
import Curves.StepanovNonvanishing R Dom as NV
import Curves.NormMatrix X.polyRing as NX
import Curves.NormMatrix Y.polyRing as NY
private module R = CommutativeRing R
private module GX = CommutativeRing X.polyRing

module At (x : R.Carrier) where
  ev : X.Poly → R.Carrier
  ev p = X.eval p x

  ev-hom : _
  ev-hom = MK.MkHom.isRingHom X.polyRing R ev (X.eval-cong x) (λ p q → X.eval-+ p q x) (λ p q → X.eval-* p q x) (X.eval-const R.1# x)

  import Polynomial.Map X.polyRing R ev ev-hom as Mp
  open Mp public using (mapP; map-coeff; map-cong; map-+; map-*; map-const)

  one : mapP (CommutativeRing.1# Y.polyRing) X.≈ₚ CommutativeRing.1# X.polyRing
  one = X.cons-cong (X.eval-const R.1# x) X.≈-refl

  mapP-hom : _
  mapP-hom = MK.MkHom.isRingHom Y.polyRing X.polyRing mapP map-cong map-+ map-* one

  mapP-lift : ∀ f → mapP (D.lift f) X.≈ₚ f
  mapP-lift f = X.coeffs λ i → R.trans (map-coeff (D.lift f) i)
    (R.trans (X.eval-cong x (NV.coeff-lift f i)) (X.eval-const (X.coeff f i) x))

  -- Specialization of a vanishing norm determinant.
  import Curves.NormMatrixHom Y.polyRing X.polyRing mapP mapP-hom as H

  specialize : ∀ {m} U F₁ F₂ → DY.det (NY.M {m} U F₁ F₂) Y.≈ₚ [] →
    DX.det (NX.M {m} (λ i → mapP (U i)) (mapP F₁) (mapP F₂)) X.≈ₚ []
  specialize {m} U F₁ F₂ z = X.≈-trans (X.≈-sym (H.det-M-hom {m} U F₁ F₂)) (map-cong z)
