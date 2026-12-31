{-# OPTIONS --safe --without-K #-}
-- The dominant-term estimate of Lemma 1.5.1 and the full lemma for a
-- ℚ-valued absolute value.
--
-- Let ‖·‖ be a seminorm (Curves.NewtonBound) that is also supermultiplicative,
-- ‖a‖‖b‖ ≤ ‖ab‖, with 1 ≤ ‖1‖; so ‖·‖ is multiplicative.  For a list ys ++ ds
-- with ‖y‖ ≤ ρ′ on ys, ‖d‖ = ρ on ds, k = |ds| ≥ 1, ρ′ < ρ:
--   * `e-bound`:     ‖e_i(L)‖ ≤ C(|L|, i) ρ^i  when every ‖x‖ ≤ ρ;
--   * `top-lower`:   ρ^k ≤ ‖e_k(ds)‖, since e_k(ds) is the product of ds;
--   * `dom-split`:   ‖e_k(ds)‖ ≤ ‖e_k(ys ++ ds)‖ + μ ρ^(k-1) ρ′,
--                    μ = `tail` |ys| k = C(|ys|+k, k) − 1 (`tail-bin`);
--   * `circle-lemma`: if moreover ‖p_m(ys ++ ds)‖ ≤ C B^m for all m ≥ 1 and
--                    0 ≤ B < ρ, then ⊥.  The exponent r is `circle-r`, explicit.
-- This is the proof in the RH report §1.5 with the real moduli replaced by the
-- values of a ℚ-valued absolute value; the exact equality ‖d‖ = ρ is used.
-- The estimates are those of Curves.NewtonOrderedDominant at ℚ.
open import Algebra.Bundles using (CommutativeRing)
module Curves.NewtonDominant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _+_; _*_; 1#; 0#)
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.List.Base using (List; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_; -_ to -ℚ_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Curves.NewtonSeries
open import Curves.NewtonThreshold
open import Curves.NewtonIdentities R using (pw; e; p)
open import Curves.NewtonBound R using (Seminorm; generic)
open import Curves.NewtonOrderedRat using (ℚ-ordered; <⇒strict)
import Curves.NewtonOrderedDominant ℚ-ordered R as G

open G public using (bin; bin-nonneg; bin-above; bin-diag; tail; tail-bin; tail-nonneg; e-high; pw-+; pw-*; p-map-pw)

module _ (Nm : Seminorm) where
  open Seminorm Nm

  zero-norm : ‖ 0# ‖ ≤ℚ 0ℚ
  zero-norm = G.zero-norm (generic Nm)

  -- ‖a‖ ≤ ‖a + b‖ + ‖b‖
  rev-triangle : ∀ a b → ‖ a ‖ ≤ℚ ‖ a + b ‖ +ℚ ‖ b ‖
  rev-triangle = G.rev-triangle (generic Nm)

  e-bound : ∀ {ρ} → 0ℚ ≤ℚ ρ → ∀ L → All (λ x → ‖ x ‖ ≤ℚ ρ) L → ∀ i → ‖ e L i ‖ ≤ℚ bin (length L) i *ℚ qpw ρ i
  e-bound = G.e-bound (generic Nm)

  pw-upper : ∀ {β x} → 0ℚ ≤ℚ β → ‖ x ‖ ≤ℚ β → ∀ n → ‖ pw x n ‖ ≤ℚ qpw β n
  pw-upper = G.pw-upper (generic Nm)

  -- Lower bounds need multiplicativity.
  module _ (supermult : ∀ a b → ‖ a ‖ *ℚ ‖ b ‖ ≤ℚ ‖ a * b ‖) (one-lower : 1ℚ ≤ℚ ‖ 1# ‖) where

    pw-lower : ∀ {β x} → 0ℚ ≤ℚ β → β ≤ℚ ‖ x ‖ → ∀ n → qpw β n ≤ℚ ‖ pw x n ‖
    pw-lower = G.pw-lower (generic Nm) supermult one-lower

    -- e_|ds|(ds) is the product of ds.
    top-lower : ∀ {ρ} → 0ℚ ≤ℚ ρ → ∀ ds → All (λ d → ρ ≤ℚ ‖ d ‖) ds → qpw ρ (length ds) ≤ℚ ‖ e ds (length ds) ‖
    top-lower = G.top-lower (generic Nm) supermult one-lower

  -- One dominant term and μ others.
  dom-split : ∀ {ρ ρ′} → 0ℚ ≤ℚ ρ′ → ρ′ ≤ℚ ρ → ∀ d ds → All (λ x → ‖ x ‖ ≤ℚ ρ) (d ∷ ds) →
    ∀ ys → All (λ y → ‖ y ‖ ≤ℚ ρ′) ys →
    ‖ e (d ∷ ds) (suc (length ds)) ‖ ≤ℚ
      ‖ e (ys ++ d ∷ ds) (suc (length ds)) ‖ +ℚ tail (length ys) (suc (length ds)) *ℚ (qpw ρ (length ds) *ℚ ρ′)
  dom-split = G.dom-split (generic Nm)

  -- The Newton–Kronecker circle lemma for a ℚ-valued absolute value.
  circle-r : (C B ρ ρ′ μ : ℚ) (k : ℕ) → 0ℚ <ℚ ρ +ℚ -ℚ ρ′ → 0ℚ <ℚ qpw ρ k +ℚ -ℚ qpw B k → ℕ
  circle-r C B ρ ρ′ μ k g₁ g₂ =
    suc (threshold ((1ℚ +ℚ 1ℚ) *ℚ M C k) (qpw B k) _ g₂ N.+ threshold ((1ℚ +ℚ 1ℚ) *ℚ μ) ρ′ _ g₁)

  module _ (supermult : ∀ a b → ‖ a ‖ *ℚ ‖ b ‖ ≤ℚ ‖ a * b ‖) (one-lower : 1ℚ ≤ℚ ‖ 1# ‖) where

    circle-lemma : ∀ {B C ρ ρ′ : ℚ} → 0ℚ ≤ℚ B → 0ℚ ≤ℚ C → 0ℚ ≤ℚ ρ′ → ρ′ <ℚ ρ → B <ℚ ρ →
      ∀ ys d ds → All (λ y → ‖ y ‖ ≤ℚ ρ′) ys → All (λ x → ‖ x ‖ ≡ ρ) (d ∷ ds) →
      (∀ m → ‖ p (ys ++ d ∷ ds) (suc m) ‖ ≤ℚ C *ℚ qpw B (suc m)) → ⊥
    circle-lemma 0≤B 0≤C 0≤ρ′ ρ′<ρ B<ρ =
      G.circle-lemma (generic Nm) supermult one-lower ℚ-archimedean 0≤B 0≤C 0≤ρ′ (<⇒strict ρ′<ρ) (<⇒strict B<ρ)
