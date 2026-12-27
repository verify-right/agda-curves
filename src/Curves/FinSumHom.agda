{-# OPTIONS --safe --without-K #-}
-- Finite sums over Fin n in a monoid: congruence, vanishing, and commutation with additive maps.
--
-- `sum-hom`: if h : M → N preserves the unit and the operation (up to ≈), then h (Σᵢ f i) = Σᵢ h (f i).
-- It is used for coefficient extraction, evaluation, Hasse derivatives and multiplication by a fixed polynomial,
-- each of which is additive.
open import Algebra.Bundles using (Monoid)
module Curves.FinSumHom {a ℓ} (M : Monoid a ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open Monoid M
open import Algebra.Properties.Monoid.Sum M using (sum)

sum-cong : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → sum f ≈ sum g
sum-cong {zero} e = refl
sum-cong {suc n} e = ∙-cong (e zero) (sum-cong (λ i → e (suc i)))

sum-zero : ∀ {n} {f : Fin n → Carrier} → (∀ i → f i ≈ ε) → sum f ≈ ε
sum-zero {zero} e = refl
sum-zero {suc n} e = trans (∙-cong (e zero) (sum-zero (λ i → e (suc i)))) (identityˡ ε)

module Into {b m} (N : Monoid b m) where
  private
    module N = Monoid N
  open import Algebra.Properties.Monoid.Sum N as SN′ using () renaming (sum to sumᴺ)

  sum-hom : ∀ {n} (h : Carrier → N.Carrier) → h ε N.≈ N.ε →
    (∀ x y → h (x ∙ y) N.≈ h x N.∙ h y) → (f : Fin n → Carrier) → h (sum f) N.≈ sumᴺ (λ i → h (f i))
  sum-hom {zero} h h0 h+ f = h0
  sum-hom {suc n} h h0 h+ f = N.trans (h+ (f zero) (sum (λ i → f (suc i))))
    (N.∙-cong N.refl (sum-hom h h0 h+ (λ i → f (suc i))))
