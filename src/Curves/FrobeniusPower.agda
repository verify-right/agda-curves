{-# OPTIONS --safe --without-K #-}
-- Additivity of x ↦ x^s for s = p^e in a commutative ring of characteristic p, and its extension to finite sums.
--
--   `frobenius-power`  (x + y)^(p^e) = x^(p^e) + y^(p^e), by induction on e from `Algebra.Frobenius.Characteristic`;
--   `Sum.frob-sum`     (Σᵢ fᵢ)^s = Σᵢ fᵢ^s for any s > 0 at which x ↦ x^s is additive.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. V, §5 (the Frobenius endomorphism).
open import Algebra.Bundles using (CommutativeRing)

module Curves.FrobeniusPower {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _<_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open CommutativeRing R hiding (_*_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (^-congˡ; ^-assocʳ) renaming (_^_ to _^ᴿ_)
open import Algebra.Properties.Semiring.Mult semiring using () renaming (_×_ to _×ᴿ_)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum)
import Algebra.Frobenius as Frobenius

frobenius-power : ∀ {p} → Prime p → p ×ᴿ 1# ≈ 0# →
  ∀ e x y → (x + y) ^ᴿ (p ^ e) ≈ x ^ᴿ (p ^ e) + y ^ᴿ (p ^ e)
frobenius-power {p} pr char zero x y = trans (*-identityʳ (x + y)) (+-cong (sym (*-identityʳ x)) (sym (*-identityʳ y)))
frobenius-power {p} pr char (suc e) x y = begin
  (x + y) ^ᴿ (p * p ^ e)                      ≈⟨ ^-assocʳ (x + y) p (p ^ e) ⟨
  ((x + y) ^ᴿ p) ^ᴿ (p ^ e)                   ≈⟨ ^-congˡ (p ^ e) (Frobenius.Characteristic.frobenius-+ R pr char x y) ⟩
  (x ^ᴿ p + y ^ᴿ p) ^ᴿ (p ^ e)                ≈⟨ frobenius-power pr char e (x ^ᴿ p) (y ^ᴿ p) ⟩
  (x ^ᴿ p) ^ᴿ (p ^ e) + (y ^ᴿ p) ^ᴿ (p ^ e)  ≈⟨ +-cong (^-assocʳ x p (p ^ e)) (^-assocʳ y p (p ^ e)) ⟩
  x ^ᴿ (p * p ^ e) + y ^ᴿ (p * p ^ e)         ∎

module Sum (s : ℕ) (s>0 : 0 < s) (frobenius : ∀ x y → (x + y) ^ᴿ s ≈ x ^ᴿ s + y ^ᴿ s) where

  zero-pow : 0# ^ᴿ s ≈ 0#
  zero-pow = go s s>0
    where
    go : ∀ n → 0 < n → 0# ^ᴿ n ≈ 0#
    go (suc n) _ = zeroˡ (0# ^ᴿ n)

  frob-sum : ∀ {n} (f : Fin n → Carrier) → sum f ^ᴿ s ≈ sum (λ i → f i ^ᴿ s)
  frob-sum {zero} f = zero-pow
  frob-sum {suc n} f = trans (frobenius (f Fin.zero) _) (+-congˡ (frob-sum (λ i → f (Fin.suc i))))
