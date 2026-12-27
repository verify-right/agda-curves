{-# OPTIONS --safe --without-K #-}
-- A commutative ring with decidable `a ≈ 0` and no zero divisors, in the constructive form
-- used for finite fields: only the two properties of the ring that the degree arguments need.
open import Level using (_⊔_)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_; Dec)
module Curves.DecDomain {c ℓ} (R : CommutativeRing c ℓ) where
open CommutativeRing R using (_≈_; _*_; 0#)

record DecDomain : Set (c ⊔ ℓ) where
  field
    dec : ∀ a → Dec (a ≈ 0#)
    integral : ∀ {a b} → ¬ a ≈ 0# → ¬ b ≈ 0# → ¬ (a * b ≈ 0#)
