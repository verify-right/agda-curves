{-# OPTIONS --safe --without-K #-}
-- Rational sequences for the quantitative Newton identities: powers, prefix
-- sums and the bound sequence M_C with M_C(0) = 1 and
--   (n+1) M_C(n+1) = C · (M_C(0) + … + M_C(n)).
-- They are the sequences of Curves.NewtonOrderedSeries at ℚ.
module Curves.NewtonSeries where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base as Z using (+_)
import Data.Integer.Properties as ZP
open import Data.Rational.Base using (ℚ; mkℚ; 1ℚ; _+_; _*_; 1/_)
open import Data.Nat.Coprimality using (1-coprimeTo) renaming (sym to sym-coprime)
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised.Base as U
import Data.Rational.Unnormalised.Properties as UP
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Curves.NewtonOrderedRat using (ℚ-ordered)
import Curves.NewtonIdentities QP.+-*-commutativeRing as I

open import Curves.NewtonOrderedSeries ℚ-ordered public
  using (qpw; prefix; prefix-shift; prefix-scale; S; M; prefix-M)

-- the natural number k as a rational, with numerator k and denominator 1
kℚ : ℕ → ℚ
kℚ k = mkℚ (+ k) 0 (sym-coprime (1-coprimeTo k))

kℚ-suc : ∀ m → kℚ (suc m) ≡ 1ℚ + kℚ m
kℚ-suc m = QP.toℚᵘ-injective (UP.≃-trans (U.*≡* eq) (UP.≃-sym (QP.toℚᵘ-homo-+ 1ℚ (kℚ m))))
  where
  eq : + suc m Z.* + 1 ≡ (+ 1 Z.* + 1 Z.+ + m Z.* + 1) Z.* + 1
  eq = trans (ZP.*-identityʳ (+ suc m)) (trans (ZP.pos-+ 1 m)
    (sym (trans (ZP.*-identityʳ _) (cong (λ z → + 1 Z.+ z) (ZP.*-identityʳ (+ m))))))

-- kℚ is the image of the natural numbers in the ring ℚ.
kℚ≡nat : ∀ n → kℚ n ≡ I.nat n
kℚ≡nat zero = refl
kℚ≡nat (suc n) = trans (kℚ-suc n) (cong (λ t → 1ℚ + t) (kℚ≡nat n))

private
  recip : ∀ {x y} .{{_ : Data.Rational.Base.NonZero x}} .{{_ : Data.Rational.Base.NonZero y}} → x ≡ y → 1/ x ≡ 1/ y
  recip refl = refl

-- The computation rule of M_C with the reciprocal of kℚ (n+1).
M-suc : ∀ C n → M C (suc n) ≡ (1/ kℚ (suc n)) * (C * S C n)
M-suc C n = cong (_* (C * S C n)) (recip {{_}} {{_}} (sym (kℚ≡nat (suc n))))
