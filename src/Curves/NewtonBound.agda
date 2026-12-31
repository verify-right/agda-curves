{-# OPTIONS --safe --without-K #-}
-- Quantitative Newton identities.  If ‖p_r‖ ≤ C B^r for all r ≥ 1, then
-- ‖e_k‖ ≤ M_C(k) B^k, with M_C from Curves.NewtonSeries; M_C depends on C and k only.
--
-- ‖·‖ is any ℚ-valued seminorm on the commutative ring.  For complex numbers
-- one takes a rational upper bound of the modulus.  The module assumes no roots.
open import Algebra.Bundles using (CommutativeRing)
module Curves.NewtonBound {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#; setoid) renaming (refl to ≈refl; sym to ≈sym; trans to ≈trans)
import Level
open import Data.Nat.Base as N using (ℕ; zero; suc; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.List.Base using (List)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as QB using (ℚ; 0ℚ; 1ℚ; nonNegative; positive; 1/_)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _/_ to _/ℚ_)
open import Data.Rational.Properties as QP using (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
import Ring.IntegerSolver QP.+-*-commutativeRing as Q
open QP.≤-Reasoning
open import Curves.NewtonSeries
open import Curves.NewtonIdentities R

record Seminorm : Set (c Level.⊔ ℓ) where
  field
    ‖_‖ : Carrier → ℚ
    nonneg : ∀ a → 0ℚ ≤ℚ ‖ a ‖
    ‖‖-cong : ∀ {a b} → a ≈ b → ‖ a ‖ ≤ℚ ‖ b ‖
    triangle : ∀ a b → ‖ a + b ‖ ≤ℚ ‖ a ‖ +ℚ ‖ b ‖
    submult : ∀ a b → ‖ a * b ‖ ≤ℚ ‖ a ‖ *ℚ ‖ b ‖
    neg : ∀ a → ‖ - a ‖ ≤ℚ ‖ a ‖
    one : ‖ 1# ‖ ≤ℚ 1ℚ
    nat-mul : ∀ k a → kℚ k *ℚ ‖ a ‖ ≤ℚ ‖ nat k * a ‖

module _ (Nm : Seminorm) where
  open Seminorm Nm

  private
    mulˡ : ∀ {r p q} → 0ℚ ≤ℚ r → p ≤ℚ q → r *ℚ p ≤ℚ r *ℚ q
    mulˡ {r} 0≤r = QP.*-monoˡ-≤-nonNeg r {{nonNegative 0≤r}}

    mulʳ : ∀ {r p q} → 0ℚ ≤ℚ r → p ≤ℚ q → p *ℚ r ≤ℚ q *ℚ r
    mulʳ {r} 0≤r = QP.*-monoʳ-≤-nonNeg r {{nonNegative 0≤r}}

    mul-mono : ∀ {x y X Y} → 0ℚ ≤ℚ x → 0ℚ ≤ℚ Y → x ≤ℚ X → y ≤ℚ Y → x *ℚ y ≤ℚ X *ℚ Y
    mul-mono {x} {y} {X} {Y} 0≤x 0≤Y x≤X y≤Y = ≤-trans (mulˡ 0≤x y≤Y) (mulʳ 0≤Y x≤X)

    qpw-nonneg : ∀ {B} → 0ℚ ≤ℚ B → ∀ k → 0ℚ ≤ℚ qpw B k
    qpw-nonneg 0≤B zero = QP.nonNegative⁻¹ 1ℚ
    qpw-nonneg {B} 0≤B (suc k) = ≤-trans (≤-reflexive (sym (QP.*-zeroˡ 0ℚ))) (mul-mono (≤-refl {0ℚ}) (qpw-nonneg 0≤B k) 0≤B (qpw-nonneg 0≤B k))

  -- ‖Σ_{i≤n} f(n-i) h(i)‖ ≤ B^(n+1) · c · Σ_{i≤n} a(i)
  conv-bound : ∀ {B c} → 0ℚ ≤ℚ B → 0ℚ ≤ℚ c → ∀ h → (∀ i → ‖ h i ‖ ≤ℚ c *ℚ qpw B (suc i)) →
    ∀ n f a → (∀ i → i N.≤ n → ‖ f i ‖ ≤ℚ a i *ℚ qpw B i) →
    ‖ conv f h n ‖ ≤ℚ qpw B (suc n) *ℚ (c *ℚ prefix a n)
  conv-bound {B} {c} 0≤B 0≤c h hh zero f a hf =
    ≤-trans (submult (f 0) (h 0))
      (≤-trans (mul-mono (nonneg (f 0)) (≤-trans (nonneg (h 0)) (hh 0)) (hf 0 z≤n) (hh 0))
        (≤-reflexive (Q.solve 3 (λ a c B → (a Q.:* Q.con (+ 1)) Q.:* (c Q.:* (B Q.:* Q.con (+ 1))) Q.:= (B Q.:* Q.con (+ 1)) Q.:* (c Q.:* a)) refl (a 0) c B)))
  conv-bound {B} {c} 0≤B 0≤c h hh (suc n) f a hf =
    ≤-trans (triangle (f 0 * h (suc n)) (conv (λ i → f (suc i)) h n))
      (≤-trans (+-mono-≤ first rest)
        (≤-reflexive (trans (cong (λ t → (a 0 *ℚ 1ℚ) *ℚ (c *ℚ qpw B (suc (suc n))) +ℚ qpw B (suc n) *ℚ (c *ℚ t)) (prefix-scale B (λ i → a (suc i)) n))
          (trans (Q.solve 5 (λ a0 c B P S → (a0 Q.:* Q.con (+ 1)) Q.:* (c Q.:* (B Q.:* (B Q.:* P))) Q.:+ (B Q.:* P) Q.:* (c Q.:* (B Q.:* S))
              Q.:= (B Q.:* (B Q.:* P)) Q.:* (c Q.:* (a0 Q.:+ S))) refl (a 0) c B (qpw B n) (prefix (λ i → a (suc i)) n))
            (cong (λ t → qpw B (suc (suc n)) *ℚ (c *ℚ t)) (sym (prefix-shift a n)))))))
    where
    first = ≤-trans (submult (f 0) (h (suc n)))
      (mul-mono (nonneg (f 0)) (≤-trans (nonneg (h (suc n))) (hh (suc n))) (hf 0 z≤n) (hh (suc n)))
    rest = conv-bound 0≤B 0≤c h hh n (λ i → f (suc i)) (λ i → B *ℚ a (suc i))
      (λ i i≤n → ≤-trans (hf (suc i) (s≤s i≤n)) (≤-reflexive (Q.solve 3 (λ a B P → (a Q.:* (B Q.:* P)) Q.:= (B Q.:* a) Q.:* P) refl (a (suc i)) B (qpw B i))))

  alt-bound : ∀ i → ‖ alt i ‖ ≤ℚ 1ℚ
  alt-bound zero = one
  alt-bound (suc i) = ≤-trans (neg (alt i)) (alt-bound i)

  module _ {B C : ℚ} (0≤B : 0ℚ ≤ℚ B) (0≤C : 0ℚ ≤ℚ C) (xs : List Carrier)
    (hp : ∀ r → ‖ p xs (suc r) ‖ ≤ℚ C *ℚ qpw B (suc r)) where

    g-bound : ∀ i → ‖ g xs i ‖ ≤ℚ C *ℚ qpw B (suc i)
    g-bound i = ≤-trans (submult (alt i) (p xs (suc i)))
      (≤-trans (mul-mono (nonneg (alt i)) (≤-trans (nonneg _) (hp i)) (alt-bound i) (hp i))
        (≤-reflexive (QP.*-identityˡ _)))

    -- ‖e_k‖ ≤ M_C(k) B^k
    newton-bound : ∀ k → ‖ e xs k ‖ ≤ℚ M C k *ℚ qpw B k
    newton-bound = <-rec _ λ
      { zero _ → ≤-trans (‖‖-cong (e0 xs)) one
      ; (suc n) ih → stepB n ih }
      where
      stepB : ∀ n → (∀ {i} → i < suc n → ‖ e xs i ‖ ≤ℚ M C i *ℚ qpw B i) → ‖ e xs (suc n) ‖ ≤ℚ M C (suc n) *ℚ qpw B (suc n)
      stepB n ih = begin
        ‖ e xs (suc n) ‖
          ≡⟨ sym (trans (cong (_*ℚ ‖ e xs (suc n) ‖) (QP.*-inverseˡ (kℚ (suc n)))) (QP.*-identityˡ _)) ⟩
        (1/ kℚ (suc n) *ℚ kℚ (suc n)) *ℚ ‖ e xs (suc n) ‖
          ≡⟨ QP.*-assoc (1/ kℚ (suc n)) (kℚ (suc n)) ‖ e xs (suc n) ‖ ⟩
        1/ kℚ (suc n) *ℚ (kℚ (suc n) *ℚ ‖ e xs (suc n) ‖)
          ≤⟨ mulˡ (QP.nonNegative⁻¹ (1/ kℚ (suc n))) bound ⟩
        1/ kℚ (suc n) *ℚ (qpw B (suc n) *ℚ (C *ℚ S C n))
          ≡⟨ Q.solve 4 (λ i c s b → i Q.:* (b Q.:* (c Q.:* s)) Q.:= (i Q.:* (c Q.:* s)) Q.:* b) refl (1/ kℚ (suc n)) C (S C n) (qpw B (suc n)) ⟩
        M C (suc n) *ℚ qpw B (suc n) ∎
        where
        bound : kℚ (suc n) *ℚ ‖ e xs (suc n) ‖ ≤ℚ qpw B (suc n) *ℚ (C *ℚ S C n)
        bound = ≤-trans (nat-mul (suc n) (e xs (suc n)))
          (≤-trans (‖‖-cong (newton xs n))
            (≤-trans (conv-bound 0≤B 0≤C (g xs) g-bound n (e xs) (M C) (λ i i≤n → ih (s≤s i≤n)))
              (≤-reflexive (cong (λ t → qpw B (suc n) *ℚ (C *ℚ t)) (prefix-M C n)))))
