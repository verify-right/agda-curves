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
-- large r when ρ′ < ρ and B < ρ.  The module proves that they contradict hp.
open import Algebra.Bundles using (CommutativeRing)
module Curves.NewtonCircle {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier)
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.List.Base using (List)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as QB using (ℚ; 0ℚ; 1ℚ)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_; -_ to -ℚ_)
open import Data.Rational.Properties as QP using (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open QP.≤-Reasoning
import Ring.IntegerSolver QP.+-*-commutativeRing as Q
open import Curves.NewtonSeries
open import Curves.NewtonBound R
open import Curves.NewtonIdentities R using (p; e)

-- The arithmetic core, in ℚ.  X = a·A is the dominant term ρr^k and Y = μ·A·a′ the others.
private
  mulˡ : ∀ {r p q} → 0ℚ ≤ℚ r → p ≤ℚ q → r *ℚ p ≤ℚ r *ℚ q
  mulˡ {r} 0≤r = QP.*-monoˡ-≤-nonNeg r {{QB.nonNegative 0≤r}}

  diff-nonneg : ∀ {p q} → p ≤ℚ q → 0ℚ ≤ℚ q +ℚ -ℚ p
  diff-nonneg {p} {q} p≤q = ≤-trans (≤-reflexive (sym (QP.+-inverseʳ p))) (QP.+-monoˡ-≤ (-ℚ p) p≤q)

circle-arith : ∀ {a a′ A μ K b′ E} → 0ℚ ≤ℚ A →
  (1ℚ +ℚ 1ℚ) *ℚ (μ *ℚ a′) ≤ℚ a →
  a *ℚ A ≤ℚ E +ℚ μ *ℚ (A *ℚ a′) → E ≤ℚ K *ℚ b′ →
  (1ℚ +ℚ 1ℚ) *ℚ (K *ℚ b′) <ℚ a *ℚ A → ⊥
circle-arith {a} {a′} {A} {μ} {K} {b′} {E} 0≤A small lower upper gap =
  QP.<-irrefl refl (begin-strict
    two *ℚ (K *ℚ b′) <⟨ gap ⟩
    X ≤⟨ X≤2E ⟩
    two *ℚ E ≤⟨ mulˡ (QP.nonNegative⁻¹ two) upper ⟩
    two *ℚ (K *ℚ b′) ∎)
  where
  two = 1ℚ +ℚ 1ℚ
  X = a *ℚ A
  Y = μ *ℚ (A *ℚ a′)
  2Y≤X : two *ℚ Y ≤ℚ X
  2Y≤X = ≤-trans (≤-reflexive (Q.solve 4 (λ t m A a′ → t Q.:* (m Q.:* (A Q.:* a′)) Q.:= A Q.:* (t Q.:* (m Q.:* a′))) refl two μ A a′))
    (≤-trans (mulˡ 0≤A small) (≤-reflexive (Q.solve 2 (λ A a → A Q.:* a Q.:= a Q.:* A) refl A a)))
  X-Y≤E : X +ℚ -ℚ Y ≤ℚ E
  X-Y≤E = ≤-trans (QP.+-monoˡ-≤ (-ℚ Y) lower)
    (≤-reflexive (Q.solve 2 (λ E Y → (E Q.:+ Y) Q.:+ Q.:- Y Q.:= E) refl E Y))
  X≤2E : X ≤ℚ two *ℚ E
  X≤2E = begin
    X ≡⟨ Q.solve 1 (λ x → x Q.:= x Q.:+ Q.con (+ 0)) refl X ⟩
    X +ℚ 0ℚ ≤⟨ QP.+-monoʳ-≤ X (diff-nonneg 2Y≤X) ⟩
    X +ℚ (X +ℚ -ℚ (two *ℚ Y)) ≡⟨ Q.solve 2 (λ x y → x Q.:+ (x Q.:+ Q.:- ((Q.con (+ 1) Q.:+ Q.con (+ 1)) Q.:* y)) Q.:= (Q.con (+ 1) Q.:+ Q.con (+ 1)) Q.:* (x Q.:+ Q.:- y)) refl X Y ⟩
    two *ℚ (X +ℚ -ℚ Y) ≤⟨ mulˡ (QP.nonNegative⁻¹ two) X-Y≤E ⟩
    two *ℚ E ∎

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
    circle-arith {ρr} {ρ′r} {qpw ρr j} {μ} {M C (suc j)} {qpw Br (suc j)} {‖ e ys (suc j) ‖} 0≤A small lower (newton-bound Nm 0≤Br 0≤C ys hp (suc j)) gap
