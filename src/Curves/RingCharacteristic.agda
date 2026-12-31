{-# OPTIONS --safe --without-K #-}
-- Additive unital maps preserve n-fold sums, hence the characteristic.
--
-- For a type A with a binary operation _+_ and a zero 0A, the n-fold sum n·x = x + ⋯ + x (n terms) is
-- `rep _+_ 0A n x`. In a commutative ring this is the operation `_×_` of `Algebra.Properties.Monoid.Mult`
-- (the definitions agree by unfolding). If h : A → B preserves +, 0 and 1, then h (n·x) = n·h(x)
-- (`rep-hom`). Consequently, if A has characteristic p (p·1 = 0) and h is unital, so does B
-- (`char-transfer`). The field extension F_q ⊆ F_{q^n} uses this to keep the characteristic.
--
-- Reference: Lidl and Niederreiter, Finite Fields, 2nd ed., Theorem 1.1.
module Curves.RingCharacteristic where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)

rep : {A : Set} → (A → A → A) → A → ℕ → A → A
rep _+_ 0A zero x = 0A
rep _+_ 0A (suc n) x = x + rep _+_ 0A n x

rep-hom : {A B : Set} {_+A_ : A → A → A} {0A : A} {_+B_ : B → B → B} {0B : B} (h : A → B) →
  (∀ x y → h (x +A y) ≡ h x +B h y) → h 0A ≡ 0B → ∀ n x → h (rep _+A_ 0A n x) ≡ rep _+B_ 0B n (h x)
rep-hom h add zer zero x = zer
rep-hom {_+B_ = _+B_} h add zer (suc n) x =
  trans (add x (rep _ _ n x)) (cong (λ y → h x +B y) (rep-hom h add zer n x))

char-transfer : {A B : Set} {_+A_ : A → A → A} {0A 1A : A} {_+B_ : B → B → B} {0B 1B : B} (h : A → B) →
  (∀ x y → h (x +A y) ≡ h x +B h y) → h 0A ≡ 0B → h 1A ≡ 1B → ∀ p → rep _+A_ 0A p 1A ≡ 0A →
  rep _+B_ 0B p 1B ≡ 0B
char-transfer {1A = 1A} h add zer one p c =
  trans (cong (λ y → rep _ _ p y) (sym one))
    (trans (sym (rep-hom h add zer p 1A)) (trans (cong h c) zer))

-- The integer multiple of `Algebra.Properties.Semiring.Mult` (the × of `Curves.PointEstimateDeltaOne`) is the
-- n-fold sum `rep`, for the ring with the given operations. Stated for an abstract ring so that no
-- unfolding of a concrete ring is needed when it is applied.
module MultRep {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

  private
    F : CommutativeRing _ _
    F = record { isCommutativeRing = isF }
    module F = CommutativeRing F

  open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)

  mult-rep : ∀ p → p ×ᶠ 𝟙 ≡ rep _⊕_ 𝟘 p 𝟙
  mult-rep zero = refl
  mult-rep (suc p) = cong (𝟙 ⊕_) (mult-rep p)
