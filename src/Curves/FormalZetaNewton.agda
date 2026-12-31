{-# OPTIONS --safe --without-K #-}
-- The elementary symmetric polynomials and power sums of `Curves.NewtonIdentities` in the form used by the formal
-- zeta function.
--
--   `coeff-factors`:  the coefficient of Tᵏ in ∏(1 − α_i T) is (−1)ᵏ e_k(α);
--   `powerSum-newton`: p_{n+1}(α) is the power sum of `Polynomial.PowerSumRecursion` of that product.
-- With `NumberTheory.FormalZetaRational.Rational.rational-counts`, a numerator ∏(1 − β_j T) and a denominator
-- ∏(1 − α_i T) give N_n = p_n(α) − p_n(β).
-- Reference: I. G. Macdonald, Symmetric Functions and Hall Polynomials, 2nd ed., 1995, I (2.2) and (2.11').
open import Algebra.Bundles using (CommutativeRing)
module Curves.FormalZetaNewton {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Algebra.Properties.Ring ring using (-0#≈0#; -‿distribˡ-*; -‿distribʳ-*; -‿+-comm)
open import Polynomial.ListRing R using (coeff; const; _*ₚ_; _·_; coeff-*-cons; coeff-+; coeff-·)
open import Polynomial.PowerSumRecursion R using (factors; linear; powerSum; powerSum-factors; sumOfPowers; power)
open import Curves.NewtonIdentities R using (e; p; pw; alt)
import Relation.Binary.Reasoning.Setoid setoid as ≈-Reasoning

private
  coeff-shifted : ∀ a q n → coeff ((- a ∷ []) *ₚ q) n ≈ - a * coeff q n
  coeff-shifted a q n = trans (coeff-*-cons (- a) [] q n) (trans (+-congˡ (nothing n)) (+-identityʳ _))
    where
    nothing : ∀ n → coeff (0# ∷ [] *ₚ q) n ≈ 0#
    nothing zero = refl
    nothing (suc n) = refl

  coeff-linear-zero : ∀ a q → coeff (linear a *ₚ q) 0 ≈ coeff q 0
  coeff-linear-zero a q = trans (coeff-*-cons 1# (- a ∷ []) q 0) (trans (+-identityʳ _) (*-identityˡ _))

  coeff-linear-suc : ∀ a q n → coeff (linear a *ₚ q) (suc n) ≈ coeff q (suc n) + - a * coeff q n
  coeff-linear-suc a q n = trans (coeff-*-cons 1# (- a ∷ []) q (suc n)) (+-cong (*-identityˡ _) (coeff-shifted a q n))

private
  e-zero : ∀ xs → e xs 0 ≈ 1#
  e-zero [] = refl
  e-zero (_ ∷ _) = refl

coeff-factors : ∀ xs k → coeff (factors xs) k ≈ alt k * e xs k
coeff-factors [] zero = sym (*-identityˡ 1#)
coeff-factors [] (suc k) = sym (zeroʳ _)
coeff-factors (x ∷ xs) zero =
  trans (coeff-linear-zero x (factors xs)) (trans (coeff-factors xs 0) (*-congˡ (e-zero xs)))
coeff-factors (x ∷ xs) (suc k) = begin
  coeff (linear x *ₚ factors xs) (suc k)                      ≈⟨ coeff-linear-suc x (factors xs) k ⟩
  coeff (factors xs) (suc k) + - x * coeff (factors xs) k     ≈⟨ +-cong (coeff-factors xs (suc k)) (*-congˡ (coeff-factors xs k)) ⟩
  alt (suc k) * e xs (suc k) + - x * (alt k * e xs k)         ≈⟨ +-congˡ swap ⟩
  alt (suc k) * e xs (suc k) + alt (suc k) * (x * e xs k)     ≈⟨ sym (distribˡ _ _ _) ⟩
  alt (suc k) * (e xs (suc k) + x * e xs k)                   ∎
  where
  open ≈-Reasoning
  swap : - x * (alt k * e xs k) ≈ - alt k * (x * e xs k)
  swap = trans (sym (-‿distribˡ-* x _)) (trans (-‿cong (trans (sym (*-assoc x (alt k) _))
    (trans (*-congʳ (*-comm x (alt k))) (*-assoc (alt k) x _)))) (-‿distribˡ-* (alt k) _))

private
  pw≈power : ∀ x n → pw x n ≈ power x n
  pw≈power x zero = refl
  pw≈power x (suc n) = *-congˡ (pw≈power x n)

  p≈sumOfPowers : ∀ xs n → p xs n ≈ sumOfPowers xs n
  p≈sumOfPowers [] n = refl
  p≈sumOfPowers (x ∷ xs) n = +-cong (pw≈power x n) (p≈sumOfPowers xs n)

powerSum-newton : ∀ xs n → powerSum (factors xs) (suc n) ≈ p xs (suc n)
powerSum-newton xs n = trans (powerSum-factors xs n) (sym (p≈sumOfPowers xs (suc n)))
