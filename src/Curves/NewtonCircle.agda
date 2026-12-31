{-# OPTIONS --safe --without-K #-}
-- Final step of Lemma 1.5.1 (Newton–Kronecker circle lemma), as a contradiction
-- at one explicit exponent r.
--
-- Data, all hypotheses of this module (nothing is constructed from roots):
--   ys        the r-th powers ω_i^r of the numbers (as a list in the ring),
--   Br, ρr, ρ′r   the r-th powers B^r, ρ^r, ρ′^r of rational bounds,
--   μ         C(n,k) − 1,   k = suc j,
--   hp        ‖p_i(ys)‖ ≤ C (Br)^i for i ≥ 1   (the hypothesis |s_{ri}| ≤ C B^{ri}),
--   lower     ‖e_k(ys)‖ ≥ ρr^k − μ ρr^j ρ′r    (one dominant term, μ others),
-- and the two threshold inequalities for r,
--   2 μ ρ′r ≤ ρr    and    2 M_C(k) Br^k < ρr^k   (written ρr · ρr^j).
-- These are 2μ(ρ′/ρ)^r ≤ 1 and 2 M_C(k) (B/ρ)^{kr} < 1, so they hold for all
-- large r when ρ′ < ρ and B < ρ.  The module proves that they contradict hp,
-- as the instance at ℚ of Curves.NewtonOrderedCircle.
open import Algebra.Bundles using (CommutativeRing)
module Curves.NewtonCircle {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier)
open import Data.Nat.Base using (ℕ; suc)
open import Data.List.Base using (List)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
open import Data.Empty using (⊥)
open import Curves.NewtonSeries
open import Curves.NewtonBound R
open import Curves.NewtonIdentities R using (p; e)
open import Curves.NewtonOrderedRat using (ℚ-ordered; <⇒strict)
import Curves.NewtonOrderedCircle ℚ-ordered R as G

module _ (Nm : Seminorm) where
  open Seminorm Nm using (‖_‖)

  -- Contradiction at one exponent: a dominant term ρr^k against Newton's bound.
  circle-contradiction : ∀ {Br ρr ρ′r C μ : ℚ} → 0ℚ ≤ℚ Br → 0ℚ ≤ℚ C → 0ℚ ≤ℚ ρr →
    ∀ (ys : List Carrier) j → 0ℚ ≤ℚ qpw ρr j →
    (∀ i → ‖ p ys (suc i) ‖ ≤ℚ C *ℚ qpw Br (suc i)) →
    (1ℚ +ℚ 1ℚ) *ℚ (μ *ℚ ρ′r) ≤ℚ ρr →
    qpw ρr (suc j) ≤ℚ ‖ e ys (suc j) ‖ +ℚ μ *ℚ (qpw ρr j *ℚ ρ′r) →
    (1ℚ +ℚ 1ℚ) *ℚ (M C (suc j) *ℚ qpw Br (suc j)) <ℚ qpw ρr (suc j) → ⊥
  circle-contradiction {Br} {ρr} {ρ′r} {C} {μ} 0≤Br 0≤C 0≤ρr ys j 0≤A hp small lower gap =
    G.circle-contradiction (generic Nm) {Br} {ρr} {ρ′r} {C} {μ} 0≤Br 0≤C 0≤ρr ys j 0≤A hp small lower (<⇒strict gap)
