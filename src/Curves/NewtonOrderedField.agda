{-# OPTIONS --safe --without-K #-}
-- Ordered fields for the quantitative Newton estimates.
--
-- The estimates in Curves.NewtonBound use only the following structure on the
-- values of a seminorm: a commutative ring, a partial order compatible with
-- + and with products of nonnegatives, inverses of nonzero elements, and the
-- fact that squares are nonnegative.  Totality of the order and decidability
-- of equality are not assumed, so real numbers with a constructive reading
-- of the order fit the interface.  The axiom 1 ≢ 0 makes every natural number
-- n + 1 invertible (Curves.NewtonOrderedSeries).
--
-- The rational numbers are an instance in Curves.NewtonOrderedRat.
module Curves.NewtonOrderedField where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _,_)
open import Level using (0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Data.Product.Base using (_×_)

record OrderedField : Set₁ where
  infix 4 _≤_
  infixl 6 _+_
  infixl 7 _*_
  field
    Carrier : Set
    _+_ _*_ : Carrier → Carrier → Carrier
    -_ : Carrier → Carrier
    0# 1# : Carrier
    _≤_ : Rel Carrier 0ℓ
    isCommutativeRing : IsCommutativeRing _≡_ _+_ _*_ -_ 0# 1#
    ≤-isPartialOrder : IsPartialOrder _≡_ _≤_
    +-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → x + u ≤ y + v
    mul⁺ : ∀ {a b} → 0# ≤ a → 0# ≤ b → 0# ≤ a * b
    sq⁺ : ∀ a → 0# ≤ a * a
    0≤1 : 0# ≤ 1#
    1≢0 : 1# ≢ 0#
    inv : (x : Carrier) → x ≢ 0# → Carrier
    inv-spec : ∀ x (x≢0 : x ≢ 0#) → x * inv x x≢0 ≡ 1#

  commutativeRing : CommutativeRing 0ℓ 0ℓ
  commutativeRing = record
    { Carrier = Carrier ; _≈_ = _≡_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_
    ; 0# = 0# ; 1# = 1# ; isCommutativeRing = isCommutativeRing }

module Lemmas (F : OrderedField) where
  open OrderedField F
  open import Ring.IntegerSolver commutativeRing using (solve; _:=_; _:+_; _:*_; :-_)
  open CommutativeRing commutativeRing public
    using (+-identityˡ; +-identityʳ; +-comm; *-comm; *-assoc; *-identityˡ; *-identityʳ; -‿inverseʳ; -‿inverseˡ; zeroˡ; zeroʳ)

  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl = IsPartialOrder.refl ≤-isPartialOrder

  ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
  ≤-trans = IsPartialOrder.trans ≤-isPartialOrder

  ≤-reflexive : ∀ {x y} → x ≡ y → x ≤ y
  ≤-reflexive = IsPartialOrder.reflexive ≤-isPartialOrder

  ≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
  ≤-antisym = IsPartialOrder.antisym ≤-isPartialOrder

  -- strict order: a < b iff a ≤ b and a ≢ b.  Trichotomy is not assumed.
  infix 4 _<_
  _<_ : Carrier → Carrier → Set
  a < b = a ≤ b × a ≢ b

  sub-nonneg : ∀ {p q} → p ≤ q → 0# ≤ q + - p
  sub-nonneg {p} {q} h = ≤-trans (≤-reflexive (sym (-‿inverseʳ p))) (+-mono-≤ h ≤-refl)

  nonneg-sub : ∀ {p q} → 0# ≤ q + - p → p ≤ q
  nonneg-sub {p} {q} h = ≤-trans (≤-reflexive (sym (+-identityˡ p)))
    (≤-trans (+-mono-≤ h ≤-refl) (≤-reflexive (solve 2 (λ q p → (q :+ (:- p)) :+ p := q) refl q p)))

  inv-cancel : ∀ k (k≢0 : k ≢ 0#) x → inv k k≢0 * (k * x) ≡ x
  inv-cancel k k≢0 x = trans (solve 3 (λ i k x → i :* (k :* x) := (i :* k) :* x) refl (inv k k≢0) k x)
    (trans (cong (_* x) (trans (*-comm (inv k k≢0) k) (inv-spec k k≢0)))
      (CommutativeRing.*-identityˡ commutativeRing x))

  -- Cancellation: a factor x ≠ 0 with x·y = 0 forces y = 0.
  mul-zero-factor : ∀ {x} y → x ≢ 0# → x * y ≡ 0# → y ≡ 0#
  mul-zero-factor {x} y x≢0 e = trans (sym (inv-cancel x x≢0 y))
    (trans (cong (inv x x≢0 *_) e) (zeroʳ (inv x x≢0)))

  -- a + x = a implies x = 0.
  +-cancelˡ-zero : ∀ a x → a + x ≡ a → x ≡ 0#
  +-cancelˡ-zero a x h = trans (sym (solve 2 (λ a x → (:- a) :+ (a :+ x) := x) refl a x))
    (trans (cong (λ t → (- a) + t) h) (-‿inverseˡ a))

  -- Monotonicity of products with a nonnegative factor.
  mulˡ : ∀ {r p q} → 0# ≤ r → p ≤ q → r * p ≤ r * q
  mulˡ {r} {p} {q} 0≤r p≤q = nonneg-sub (≤-trans (mul⁺ 0≤r (sub-nonneg p≤q))
    (≤-reflexive (solve 3 (λ r p q → r :* (q :+ (:- p)) := (r :* q) :+ (:- (r :* p))) refl r p q)))

  mulʳ : ∀ {r p q} → 0# ≤ r → p ≤ q → p * r ≤ q * r
  mulʳ {r} {p} {q} 0≤r p≤q = ≤-trans (≤-reflexive (*-comm p r))
    (≤-trans (mulˡ 0≤r p≤q) (≤-reflexive (*-comm r q)))

  mul-mono : ∀ {x y X Y} → 0# ≤ x → 0# ≤ Y → x ≤ X → y ≤ Y → x * y ≤ X * Y
  mul-mono {x} {y} {X} {Y} 0≤x 0≤Y x≤X y≤Y = ≤-trans (mulˡ 0≤x y≤Y) (mulʳ 0≤Y x≤X)

  -- x⁻¹ = (x⁻¹)² · x, so the inverse of a nonnegative nonzero element is nonnegative.
  inv-eq : ∀ x (x≢0 : x ≢ 0#) → inv x x≢0 ≡ (inv x x≢0 * inv x x≢0) * x
  inv-eq x x≢0 = trans (sym (*-identityʳ i))
    (trans (cong (i *_) (sym (inv-spec x x≢0)))
      (solve 2 (λ i x → i :* (x :* i) := (i :* i) :* x) refl i x))
    where i = inv x x≢0

  inv-nonneg : ∀ {x} (x≢0 : x ≢ 0#) → 0# ≤ x → 0# ≤ inv x x≢0
  inv-nonneg {x} x≢0 0≤x = ≤-trans (mul⁺ (sq⁺ (inv x x≢0)) 0≤x) (≤-reflexive (sym (inv-eq x x≢0)))
