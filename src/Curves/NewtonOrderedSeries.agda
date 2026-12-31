{-# OPTIONS --safe --without-K #-}
-- Sequences of the quantitative Newton estimates over an ordered field F
-- (Curves.NewtonOrderedField): powers, prefix sums, and the bound sequence M_C
-- with M_C(0) = 1 and (n+1) M_C(n+1) = C · (M_C(0) + … + M_C(n)).
-- Curves.NewtonSeries is the instance at ℚ.
open import Curves.NewtonOrderedField
module Curves.NewtonOrderedSeries (F : OrderedField) where

open OrderedField F
open Lemmas F
open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Ring.IntegerSolver commutativeRing using (solve; _:=_; _:+_; _:*_)
open import Curves.NewtonIdentities commutativeRing using (nat)

qpw : Carrier → ℕ → Carrier
qpw B zero = 1#
qpw B (suc k) = B * qpw B k

-- a 0 + … + a n
prefix : (ℕ → Carrier) → ℕ → Carrier
prefix a zero = a 0
prefix a (suc n) = prefix a n + a (suc n)

prefix-shift : ∀ a n → prefix a (suc n) ≡ a 0 + prefix (λ i → a (suc i)) n
prefix-shift a zero = refl
prefix-shift a (suc n) = trans (cong (_+ a (suc (suc n))) (prefix-shift a n))
  (solve 3 (λ x y z → (x :+ y) :+ z := x :+ (y :+ z)) refl (a 0) (prefix (λ i → a (suc i)) n) (a (suc (suc n))))

prefix-scale : ∀ B a n → prefix (λ i → B * a i) n ≡ B * prefix a n
prefix-scale B a zero = refl
prefix-scale B a (suc n) = trans (cong (_+ B * a (suc n)) (prefix-scale B a n))
  (sym (solve 3 (λ B x y → B :* (x :+ y) := (B :* x) :+ (B :* y)) refl B (prefix a n) (a (suc n))))

-- n + 1 is invertible: a natural number is nonnegative, so nat (n + 1) = 1 + nat n ≥ 1 ≠ 0.
nat-nonneg : ∀ n → 0# ≤ nat n
nat-nonneg zero = ≤-refl
nat-nonneg (suc n) = ≤-trans (≤-reflexive (sym (+-identityˡ 0#)))
  (+-mono-≤ 0≤1 (nat-nonneg n))

nat≢0 : ∀ n → nat (suc n) ≢ 0#
nat≢0 n e = 1≢0 (≤-antisym (≤-trans (≤-reflexive (sym (+-identityʳ 1#)))
  (≤-trans (+-mono-≤ ≤-refl (nat-nonneg n)) (≤-reflexive e))) 0≤1)

-- M_C and its prefix sums S_C
S : Carrier → ℕ → Carrier
M : Carrier → ℕ → Carrier
S C zero = 1#
S C (suc n) = S C n + M C (suc n)
M C zero = 1#
M C (suc n) = inv (nat (suc n)) (nat≢0 n) * (C * S C n)

prefix-M : ∀ C n → prefix (M C) n ≡ S C n
prefix-M C zero = refl
prefix-M C (suc n) = cong (_+ M C (suc n)) (prefix-M C n)

-- Powers: (B^a)·(B^b) = B^(a+b) and (B^a)^b = B^(a·b).
qpw-+ : ∀ B a b → qpw B (a N.+ b) ≡ qpw B a * qpw B b
qpw-+ B zero b = sym (*-identityˡ (qpw B b))
qpw-+ B (suc a) b = trans (cong (B *_) (qpw-+ B a b)) (sym (*-assoc B (qpw B a) (qpw B b)))

qpw-* : ∀ B a b → qpw (qpw B a) b ≡ qpw B (a N.* b)
qpw-* B a zero = cong (qpw B) (sym (NP.*-zeroʳ a))
qpw-* B a (suc b) = trans (cong (qpw B a *_) (qpw-* B a b))
  (trans (sym (qpw-+ B a (a N.* b))) (cong (qpw B) (sym (NP.*-suc a b))))
