{-# OPTIONS --safe --without-K #-}
-- The rational points of P¹ over F_{q^r} and the closed-point count Σ_{d∣r} d·B_d.
--
-- Let F = F_q be a field on Fin q, q = suc Q, and let count d be the number of closed points of degree d of P¹
-- over F (`Curves.ProjectiveLineClosedPoints`). For r ≥ 1 let F_{q^r} = `Ext (r − 1)` of
-- `LinearAlgebra.FiniteFieldMonicTower`, the field F[X]/(f) on Fin (q^r) for a monic irreducible f of degree r.
--   `points-over`: P¹(F_{q^r}) = F_{q^r} ⊎ {∞} ↔ Fin (Σ_{d∣r} d·count d).
-- P¹(F_{q^r}) is represented by normal forms; `Curves.ProjectiveLinePoints` proves that these are the classes of
-- nonzero pairs modulo scalars. Proof: P¹(F_{q^r}) has q^r + 1 points (`points`), and `point-count` says
-- Σ_{d∣r} d·count d = q^r + 1. The bijection is therefore a cardinality statement: it does not send a point to a
-- closed point of degree d ∣ r (the Galois-orbit map) and that map is not formalized here.
-- Reference: M. Mustață, Zeta Functions in Algebraic Geometry, Proposition 2.7,
--   https://public.websites.umich.edu/~mmustata/zeta_book.pdf.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.ProjectiveLineExtensionPoints {Q : ℕ}
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Data.Fin.Base using (cast)
open import Data.Fin.Properties using (cast-involutive)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Function.Construct.Composition using (_↔-∘_)
open import Relation.Binary.PropositionalEquality using (sym)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import NumberTheory.FormalEulerProduct (DiscreteOrderedField.commutativeRing ℚ-field) using (pointCount)
open import Curves.ProjectiveLineClosedPoints isField inverse nontrivial using (count)
open import Curves.ZetaProjectiveLineClosedPoints isField inverse nontrivial using (point-count)
import LinearAlgebra.FiniteFieldMonicTower isField inverse nontrivial as Tower
import Curves.ProjectiveLinePoints as P¹

private
  module E (r : ℕ) = Tower.Ext r
  module L (r : ℕ) = P¹ (E.isField r) (E.inverse r) (E.nontrivial r)

  cast-iso : ∀ {m n} → m ≡ n → Fin m ↔ Fin n
  cast-iso eq = mk↔ₛ′ (cast eq) (cast (sym eq))
    (λ x → cast-involutive eq (sym eq) x) (λ y → cast-involutive (sym eq) eq y)

-- P¹ over the field with q^(suc r) elements.
points-over : ∀ r → L.Point r ↔ Fin (pointCount count (suc r))
points-over r = cast-iso (sym (point-count r)) ↔-∘ L.points r
