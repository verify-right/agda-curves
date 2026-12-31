{-# OPTIONS --safe --without-K #-}
-- Quantitative Newton identities over an ordered field F (Curves.NewtonOrderedField).
-- If ‖p_r‖ ≤ C B^r for all r ≥ 1, then ‖e_k‖ ≤ M_C(k) B^k, with M_C from
-- Curves.NewtonOrderedSeries.  Curves.NewtonBound is the instance at F = ℚ.
--
-- The seminorm is any function ‖·‖ : R → F on a commutative ring R satisfying the
-- axioms of `Seminorm` below.  No roots, splitting field or real numbers are used.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.NewtonOrderedField
module Curves.NewtonOrderedBound (F : OrderedField) {c ℓ} (R : CommutativeRing c ℓ) where

import Level

open OrderedField F
open Lemmas F
open import Data.Nat.Base as N using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Nat.Induction using (<-rec)
open import Data.List.Base using (List)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Ring.IntegerSolver commutativeRing using (solve; con; _:=_; _:+_; _:*_; :-_)
open import Curves.NewtonOrderedSeries F
open import Curves.NewtonIdentities commutativeRing using (nat)
open import Curves.NewtonIdentities R using (p; e; alt; g; conv; newton; e0) renaming (nat to natᴿ)
open CommutativeRing R using () renaming
  (Carrier to A; _≈_ to _≈_; _+_ to _+ᴿ_; _*_ to _*ᴿ_; -_ to -ᴿ_; 0# to 0ᴿ; 1# to 1ᴿ;
   refl to ≈refl; sym to ≈sym; trans to ≈trans; +-cong to +ᴿ-cong; *-cong to *ᴿ-cong;
   +-identityˡ to +ᴿ-identityˡ; +-identityʳ to +ᴿ-identityʳ; zeroʳ to zeroᴿʳ)

record Seminorm : Set (c Level.⊔ ℓ) where
  field
    ‖_‖ : A → Carrier
    nonneg : ∀ a → 0# ≤ ‖ a ‖
    ‖‖-cong : ∀ {a b} → a ≈ b → ‖ a ‖ ≤ ‖ b ‖
    triangle : ∀ a b → ‖ a +ᴿ b ‖ ≤ ‖ a ‖ + ‖ b ‖
    submult : ∀ a b → ‖ a *ᴿ b ‖ ≤ ‖ a ‖ * ‖ b ‖
    neg : ∀ a → ‖ -ᴿ a ‖ ≤ ‖ a ‖
    one : ‖ 1ᴿ ‖ ≤ 1#
    nat-mul : ∀ k a → nat k * ‖ a ‖ ≤ ‖ natᴿ k *ᴿ a ‖

module _ (Nm : Seminorm) where
  open Seminorm Nm

  -- ‖Σ_{i≤n} f(n-i) h(i)‖ ≤ B^(n+1) · c · Σ_{i≤n} a(i)
  conv-bound : ∀ {B c} → 0# ≤ B → 0# ≤ c → ∀ h → (∀ i → ‖ h i ‖ ≤ c * qpw B (suc i)) →
    ∀ n f a → (∀ i → i N.≤ n → ‖ f i ‖ ≤ a i * qpw B i) →
    ‖ conv f h n ‖ ≤ qpw B (suc n) * (c * prefix a n)
  conv-bound {B} {c} 0≤B 0≤c h hh zero f a hf =
    ≤-trans (submult (f 0) (h 0))
      (≤-trans (mul-mono (nonneg (f 0)) (≤-trans (nonneg (h 0)) (hh 0)) (hf 0 z≤n) (hh 0))
        (≤-reflexive (solve 3 (λ a c B → (a :* con (+ 1)) :* (c :* (B :* con (+ 1))) := (B :* con (+ 1)) :* (c :* a))
          refl (a 0) c B)))
  conv-bound {B} {c} 0≤B 0≤c h hh (suc n) f a hf =
    ≤-trans (triangle (f 0 *ᴿ h (suc n)) (conv (λ i → f (suc i)) h n))
      (≤-trans (+-mono-≤ first rest)
        (≤-reflexive (trans (cong (λ t → (a 0 * 1#) * (c * qpw B (suc (suc n))) + qpw B (suc n) * (c * t)) (prefix-scale B (λ i → a (suc i)) n))
          (trans (solve 5 (λ a0 c B P S → (a0 :* con (+ 1)) :* (c :* (B :* (B :* P))) :+ (B :* P) :* (c :* (B :* S))
              := (B :* (B :* P)) :* (c :* (a0 :+ S))) refl (a 0) c B (qpw B n) (prefix (λ i → a (suc i)) n))
            (cong (λ t → qpw B (suc (suc n)) * (c * t)) (sym (prefix-shift a n)))))))
    where
    first = ≤-trans (submult (f 0) (h (suc n)))
      (mul-mono (nonneg (f 0)) (≤-trans (nonneg (h (suc n))) (hh (suc n))) (hf 0 z≤n) (hh (suc n)))
    rest = conv-bound 0≤B 0≤c h hh n (λ i → f (suc i)) (λ i → B * a (suc i))
      (λ i i≤n → ≤-trans (hf (suc i) (s≤s i≤n)) (≤-reflexive (solve 3 (λ a B P → (a :* (B :* P)) := (B :* a) :* P) refl (a (suc i)) B (qpw B i))))

  alt-bound : ∀ i → ‖ alt i ‖ ≤ 1#
  alt-bound zero = one
  alt-bound (suc i) = ≤-trans (neg (alt i)) (alt-bound i)

  module _ {B C : Carrier} (0≤B : 0# ≤ B) (0≤C : 0# ≤ C) (xs : List A)
    (hp : ∀ r → ‖ p xs (suc r) ‖ ≤ C * qpw B (suc r)) where

    g-bound : ∀ i → ‖ g xs i ‖ ≤ C * qpw B (suc i)
    g-bound i = ≤-trans (submult (alt i) (p xs (suc i)))
      (≤-trans (mul-mono (nonneg (alt i)) (≤-trans (nonneg _) (hp i)) (alt-bound i) (hp i))
        (≤-reflexive (*-identityˡ _)))

    -- ‖e_k‖ ≤ M_C(k) B^k
    newton-bound : ∀ k → ‖ e xs k ‖ ≤ M C k * qpw B k
    newton-bound = <-rec _ λ
      { zero _ → ≤-trans (≤-trans (‖‖-cong (e0 xs)) one) (≤-reflexive (sym (*-identityˡ 1#)))
      ; (suc n) ih → stepB n ih }
      where
      stepB : ∀ n → (∀ {i} → i N.< suc n → ‖ e xs i ‖ ≤ M C i * qpw B i) → ‖ e xs (suc n) ‖ ≤ M C (suc n) * qpw B (suc n)
      stepB n ih = ≤-trans (≤-reflexive (sym (inv-cancel (nat (suc n)) (nat≢0 n) ‖ e xs (suc n) ‖)))
        (≤-trans (mulˡ (inv-nonneg (nat≢0 n) (nat-nonneg (suc n))) bound)
          (≤-reflexive (solve 4 (λ i c s b → i :* (b :* (c :* s)) := (i :* (c :* s)) :* b) refl
            (inv (nat (suc n)) (nat≢0 n)) C (S C n) (qpw B (suc n)))))
        where
        bound : nat (suc n) * ‖ e xs (suc n) ‖ ≤ qpw B (suc n) * (C * S C n)
        bound = ≤-trans (nat-mul (suc n) (e xs (suc n)))
          (≤-trans (‖‖-cong (newton xs n))
            (≤-trans (conv-bound 0≤B 0≤C (g xs) g-bound n (e xs) (M C) (λ i i≤n → ih (s≤s i≤n)))
              (≤-reflexive (cong (λ t → qpw B (suc n) * (C * t)) (prefix-M C n)))))
