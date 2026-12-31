{-# OPTIONS --safe --without-K #-}
-- The rational numbers as an ordered field (Curves.NewtonOrderedField).
-- The ℚ-valued statements of Curves.NewtonBound are the instances at this field.
module Curves.NewtonOrderedRat where

open import Curves.NewtonOrderedField
open import Data.Rational.Base as QB using (ℚ; 0ℚ; 1ℚ; nonNegative; 1/_)
open import Data.Rational.Properties as QP using (≤-trans; ≤-reflexive; *-zeroʳ; *-zeroˡ; *-monoˡ-≤-nonNeg; ≤-total; neg-antimono-≤)
open import Data.Sum.Base using (inj₁; inj₂)
import Ring.IntegerSolver QP.+-*-commutativeRing as Q
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

private
  mul⁺ : ∀ {a b} → 0ℚ QB.≤ a → 0ℚ QB.≤ b → 0ℚ QB.≤ a QB.* b
  mul⁺ {a} {b} 0≤a 0≤b = ≤-trans (≤-reflexive (sym (*-zeroʳ a)))
    (*-monoˡ-≤-nonNeg a {{nonNegative 0≤a}} 0≤b)

  -- squares are nonnegative: by totality of the order on ℚ
  sq⁺ : ∀ a → 0ℚ QB.≤ a QB.* a
  sq⁺ a with ≤-total 0ℚ a
  ... | inj₁ 0≤a = mul⁺ 0≤a 0≤a
  ... | inj₂ a≤0 = ≤-trans (≤-reflexive refl) (≤-trans (mul⁺ -a≥0 -a≥0)
      (≤-reflexive (Q.solve 1 (λ a → (Q.:- a) Q.:* (Q.:- a) Q.:= a Q.:* a) refl a)))
    where
    -a≥0 : 0ℚ QB.≤ QB.- a
    -a≥0 = neg-antimono-≤ a≤0

ℚ-ordered : OrderedField
ℚ-ordered = record
  { Carrier = ℚ
  ; _+_ = QB._+_
  ; _*_ = QB._*_
  ; -_ = QB.-_
  ; 0# = 0ℚ
  ; 1# = 1ℚ
  ; _≤_ = QB._≤_
  ; isCommutativeRing = QP.+-*-isCommutativeRing
  ; ≤-isPartialOrder = QP.≤-isPartialOrder
  ; +-mono-≤ = QP.+-mono-≤
  ; mul⁺ = mul⁺
  ; sq⁺ = sq⁺
  ; 0≤1 = QP.nonNegative⁻¹ 1ℚ
  ; 1≢0 = λ ()
  ; inv = λ x x≢0 → (1/ x) {{QB.≢-nonZero x≢0}}
  ; inv-spec = λ x x≢0 → QP.*-inverseʳ x {{QB.≢-nonZero x≢0}}
  }

-- The strict order of Curves.NewtonOrderedField.Lemmas (≤ and ≢) is that of ℚ.
open Lemmas ℚ-ordered using (_<_)

<⇒strict : ∀ {x y} → x QB.< y → x < y
<⇒strict x<y = QP.<⇒≤ x<y , QP.<⇒≢ x<y

strict⇒< : ∀ {x y} → x < y → x QB.< y
strict⇒< {x} {y} (x≤y , x≢y) with QP.<-cmp x y
... | tri< x<y _ _ = x<y
... | tri≈ _ x≡y _ = ⊥-elim (x≢y x≡y)
... | tri> _ _ y<x = ⊥-elim (QP.<-irrefl refl (QP.<-≤-trans y<x x≤y))
