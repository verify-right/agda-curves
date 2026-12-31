{-# OPTIONS --safe --without-K #-}
-- The natural-number point-estimate window transferred to the ordered field ℚ.
--
-- Input (ℕ), from `Curves.PointEstimateCombine` with Y = field size and X = N₀ + I:
--     X ≤ Y + C·s + 1      and      Y + 1 ≤ X + C·s          (the second is the lower bound with suc Y)
-- Output (ℚ), with x = fromℕ X, y = fromℕ (suc Y), c = fromℕ C, σ = fromℕ s:
--     −c·σ ≤ x − y      and      x − y ≤ c·σ.
-- These two linear inequalities say |x − y| ≤ c·σ, the shape of `Curves.ZetaSharpBound.Curve`
-- hypothesis `point-estimate` before the absolute value is written as `∣·∣`.
--
-- `fromℕ` is the ring map of `Arithmetic.IntegerTransport` for the ℚ-field, the same map
-- `Curves.ZetaSharpBound` uses.  Proof: monotonicity of fromℕ on ℕ-inequalities, then ring identities.
module Curves.PointEstimateRational where

import Data.Nat.Base as ℕ
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field)
  using (fromℕ; fromℕ-+; fromℕ-*)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; subst₂)
open import Data.Product.Base using (_×_; _,_)
open Facts ℚ-field

-- Rewrite both sides of an inequality by equalities.
le-eq : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a ≤ b → a′ ≤ b′
le-eq ea eb = subst₂ _≤_ ea eb

0≤fromℕ : ∀ n → 0# ≤ fromℕ n
0≤fromℕ ℕ.zero = ≤-refl
0≤fromℕ (ℕ.suc n) = ≤-trans 0≤1 (le-eq (+-identityʳ 1#) refl (+-monoʳ-≤ 1# (0≤fromℕ n)))

fromℕ-≤ : ∀ {m n} → m ℕ.≤ n → fromℕ m ≤ fromℕ n
fromℕ-≤ {n = n} ℕ.z≤n = 0≤fromℕ n
fromℕ-≤ (ℕ.s≤s h) = +-monoʳ-≤ 1# (fromℕ-≤ h)

-- X ≤ Y + C·s gives fromℕ X ≤ fromℕ Y + fromℕ C · fromℕ s.
window : ∀ X Y C s → X ℕ.≤ Y ℕ.+ (C ℕ.* s) → fromℕ X ≤ fromℕ Y + (fromℕ C * fromℕ s)
window X Y C s h = ≤-trans (fromℕ-≤ h)
  (≤-reflexive (trans (fromℕ-+ Y (C ℕ.* s)) (cong (fromℕ Y +_) (fromℕ-* C s))))

-- The two-sided window: |X − (Y + 1)| ≤ C·s as two linear inequalities.
window-two-sided : ∀ X Y C s → X ℕ.≤ ℕ.suc Y ℕ.+ (C ℕ.* s) → ℕ.suc Y ℕ.≤ X ℕ.+ (C ℕ.* s) →
  (- (fromℕ C * fromℕ s) ≤ fromℕ X + - fromℕ (ℕ.suc Y)) ×
  (fromℕ X + - fromℕ (ℕ.suc Y) ≤ fromℕ C * fromℕ s)
window-two-sided X Y C s hX hY = lower , upper
  where
  x = fromℕ X
  y = fromℕ (ℕ.suc Y)
  cs = fromℕ C * fromℕ s

  ring-up : ∀ a c → (a + c) + - a ≡ c
  ring-up = λ a c → solve 2 (λ a c → (a :+ c) :+ :- a := c) refl a c

  ring-neg : ∀ a b → - (b + - a) ≡ a + - b
  ring-neg = λ a b → solve 2 (λ a b → :- (b :+ :- a) := a :+ :- b) refl a b

  upper : x + - y ≤ cs
  upper = le-eq refl (ring-up y cs) (+-monoˡ-≤ (- y) (window X (ℕ.suc Y) C s hX))

  lower : - cs ≤ x + - y
  lower = le-eq refl (ring-neg x y)
    (neg-antimono (le-eq refl (ring-up x cs) (+-monoˡ-≤ (- x) (window (ℕ.suc Y) X C s hY))))
