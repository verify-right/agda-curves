{-# OPTIONS --safe --without-K #-}
-- Quantitative Newton identities.  If ‖p_r‖ ≤ C B^r for all r ≥ 1, then
-- ‖e_k‖ ≤ M_C(k) B^k, with M_C from Curves.NewtonSeries; M_C depends on C and k only.
--
-- The estimates are those of Curves.NewtonOrderedBound at ℚ.
--
-- ‖·‖ is any ℚ-valued seminorm on the commutative ring.  For complex numbers
-- one takes a rational upper bound of the modulus.  The module assumes no roots.
open import Algebra.Bundles using (CommutativeRing)
module Curves.NewtonBound {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 1#)
import Level
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.List.Base using (List)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_)
open import Relation.Binary.PropositionalEquality.Core using (subst)
open import Curves.NewtonSeries
open import Curves.NewtonIdentities R
open import Curves.NewtonOrderedRat using (ℚ-ordered)
import Curves.NewtonOrderedBound ℚ-ordered R as G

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

-- A ℚ-valued seminorm is a seminorm with values in the ordered field ℚ.
generic : Seminorm → G.Seminorm
generic Nm = record
  { ‖_‖ = ‖_‖ ; nonneg = nonneg ; ‖‖-cong = ‖‖-cong ; triangle = triangle ; submult = submult
  ; neg = neg ; one = one
  ; nat-mul = λ k a → subst (λ t → t *ℚ ‖ a ‖ ≤ℚ ‖ nat k * a ‖) (kℚ≡nat k) (nat-mul k a) }
  where open Seminorm Nm

module _ (Nm : Seminorm) where
  open Seminorm Nm

  -- ‖Σ_{i≤n} f(n-i) h(i)‖ ≤ B^(n+1) · c · Σ_{i≤n} a(i)
  conv-bound : ∀ {B c} → 0ℚ ≤ℚ B → 0ℚ ≤ℚ c → ∀ h → (∀ i → ‖ h i ‖ ≤ℚ c *ℚ qpw B (suc i)) →
    ∀ n f a → (∀ i → i N.≤ n → ‖ f i ‖ ≤ℚ a i *ℚ qpw B i) →
    ‖ conv f h n ‖ ≤ℚ qpw B (suc n) *ℚ (c *ℚ prefix a n)
  conv-bound = G.conv-bound (generic Nm)

  alt-bound : ∀ i → ‖ alt i ‖ ≤ℚ 1ℚ
  alt-bound = G.alt-bound (generic Nm)

  module _ {B C : ℚ} (0≤B : 0ℚ ≤ℚ B) (0≤C : 0ℚ ≤ℚ C) (xs : List Carrier)
    (hp : ∀ r → ‖ p xs (suc r) ‖ ≤ℚ C *ℚ qpw B (suc r)) where

    g-bound : ∀ i → ‖ g xs i ‖ ≤ℚ C *ℚ qpw B (suc i)
    g-bound = G.g-bound (generic Nm) 0≤B 0≤C xs hp

    -- ‖e_k‖ ≤ M_C(k) B^k
    newton-bound : ∀ k → ‖ e xs k ‖ ≤ℚ M C k *ℚ qpw B k
    newton-bound = G.newton-bound (generic Nm) 0≤B 0≤C xs hp
