{-# OPTIONS --safe --without-K #-}
-- Rational sequences for the quantitative Newton identities: powers, prefix
-- sums and the bound sequence M_C with M_C(0) = 1 and
--   (n+1) M_C(n+1) = C · (M_C(0) + … + M_C(n)).
module Curves.NewtonSeries where

open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; mkℚ; 0ℚ; 1ℚ; _+_; _*_; 1/_; _≤_)
open import Data.Nat.Coprimality using (1-coprimeTo) renaming (sym to sym-coprime)
open import Data.Rational.Properties as QP using (≤-trans; ≤-refl; ≤-reflexive)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
import Ring.IntegerSolver QP.+-*-commutativeRing as Q

qpw : ℚ → ℕ → ℚ
qpw B zero = 1ℚ
qpw B (suc k) = B * qpw B k

-- a 0 + … + a n
prefix : (ℕ → ℚ) → ℕ → ℚ
prefix a zero = a 0
prefix a (suc n) = prefix a n + a (suc n)

prefix-shift : ∀ a n → prefix a (suc n) ≡ a 0 + prefix (λ i → a (suc i)) n
prefix-shift a zero = refl
prefix-shift a (suc n) = trans (cong (_+ a (suc (suc n))) (prefix-shift a n))
  (Q.solve 3 (λ x y z → (x Q.:+ y) Q.:+ z Q.:= x Q.:+ (y Q.:+ z)) refl (a 0) (prefix (λ i → a (suc i)) n) (a (suc (suc n))))

prefix-scale : ∀ B a n → prefix (λ i → B * a i) n ≡ B * prefix a n
prefix-scale B a zero = refl
prefix-scale B a (suc n) = trans (cong (_+ B * a (suc n)) (prefix-scale B a n))
  (sym (QP.*-distribˡ-+ B (prefix a n) (a (suc n))))

-- the natural number k as a rational, with numerator k and denominator 1
kℚ : ℕ → ℚ
kℚ k = mkℚ (+ k) 0 (sym-coprime (1-coprimeTo k))

-- M_C and its prefix sums S_C
S : ℚ → ℕ → ℚ
M : ℚ → ℕ → ℚ
S C zero = 1ℚ
S C (suc n) = S C n + M C (suc n)
M C zero = 1ℚ
M C (suc n) = (1/ kℚ (suc n)) * (C * S C n)

prefix-M : ∀ C n → prefix (M C) n ≡ S C n
prefix-M C zero = refl
prefix-M C (suc n) = cong (_+ M C (suc n)) (prefix-M C n)
