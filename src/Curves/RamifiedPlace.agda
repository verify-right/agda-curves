{-# OPTIONS --safe --without-K #-}
-- The ramified places of y^m = f(x) for squarefree f: the hypotheses of `Curves.RamifiedPlaceOrder`, discharged.
--
-- Setting. F a finite field, p ∈ F[x] irreducible of degree ≥ 1 with p ∣ f, and f squarefree in the sense of
-- `Curves.StepanovError.Squarefree` (f ≈ g²·h forces g constant).
-- Results.
--   `euclid`, `dec-Div`, `val`  p is prime, p-divisibility is decidable, every nonzero polynomial has an exact valuation;
--   `u-prime`                   f = u·p gives p ∤ u (p ∣ u would make p² ∣ f);
--   `module Order`              `Curves.RamifiedPlaceOrder` at p: ord_P with uniformizer y.
-- The decidable domain is `Curves.PolynomialDegree.polyDomain`; its ring `Polynomial.ListRing.polyRing` is
-- definitionally `Algebra.Polynomial.Base.polyRing`, so no transport is needed.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_; z≤n; s≤s)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.RamifiedPlace {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField using (polyRing; Ring; divides)
open import Data.Fin.Properties using (_≟_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.PolynomialDegree Ring OP.dom as D1
import Curves.PlaceExistence Ring OP.dom as PE
import Curves.GoodPlaceDeterminant Ring OP.dom as GP
import Curves.RamifiedPlaceOrder as RPO
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below using (f)
private module C = CommutativeRing polyRing
open import Relation.Binary.Reasoning.Setoid C.setoid

module _ (p : Poly isField) (e : ℕ) (Dp : PD.Degree p (suc e)) (irr : IP.Irr p (suc e)) where

  private dp = OP.toD1 Dp
  open import Curves.PlaceValuation polyRing D1.polyDomain p (PE.p≉0 p e dp) using (Div; Ex)

  euclid : ∀ x y → Div (x C.* y) → Div x ⊎ Div y
  euclid x y (z , h) with IP.euclid Dp (s≤s z≤n) irr x y (divides z h)
  ... | inj₁ (divides w q) = inj₁ (w , q)
  ... | inj₂ (divides w q) = inj₂ (w , q)

  dec-Div : ∀ x → Dec (Div x)
  dec-Div x with PDiv.dec∣ p x (PD.degree-nonzero Dp)
  ... | yes (divides z q) = yes (z , q)
  ... | no h = no λ { (z , q) → h (divides z q) }

  val : ∀ x → ¬ x C.≈ C.0# → Σ ℕ (λ v → Ex v x)
  val x nz with GP.vx p e dp euclid dec-Div x
  ... | inj₁ h = ⊥-elim (nz h)
  ... | inj₂ h = h

  module _ (sqf : ∀ g h → f C.≈ (g C.* g) C.* h → D1.Bound g 0)
           (u : Poly isField) (f≈ : f C.≈ u C.* p) where

    u-prime : ¬ Div u
    u-prime (w , u≈) = D1.leading dp (sqf p w f≈ppw (suc e) (s≤s z≤n))
      where
      f≈ppw : f C.≈ (p C.* p) C.* w
      f≈ppw = begin
        f                   ≈⟨ f≈ ⟩
        u C.* p             ≈⟨ C.*-congʳ u≈ ⟩
        (w C.* p) C.* p     ≈⟨ C.*-assoc w p p ⟩
        w C.* (p C.* p)     ≈⟨ C.*-comm w (p C.* p) ⟩
        (p C.* p) C.* w     ∎

    private module O = RPO isField inverse nontrivial m′ d d>0 f₀ f₀-below D1.polyDomain p (PE.p≉0 p e dp)
    module Order = O.At euclid u f≈ u-prime val
