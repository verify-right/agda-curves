{-# OPTIONS --safe --without-K #-}
-- Final step of Lemma 1.5.1 (Newton–Kronecker circle lemma) over an ordered field F
-- (Curves.NewtonOrderedField), for a seminorm on a commutative ring R: a contradiction
-- at one explicit exponent.  Curves.NewtonCircle is the instance at F = ℚ.
--
-- Data, all hypotheses (nothing is constructed from roots):
--   ys        the r-th powers of the numbers (as a list in R),
--   Br, ρr, ρ′r   the r-th powers B^r, ρ^r, ρ′^r of bounds,
--   μ         C(n,k) − 1,   k = suc j.
-- Hypotheses, all of the module:
--   hp        ‖p_i(ys)‖ ≤ C Br^i for i ≥ 1,
--   lower     ‖e_k(ys)‖ ≥ ρr^k − μ ρr^j ρ′r    (one dominant term, μ others),
--   small     2 μ ρ′r ≤ ρr,
--   gap       2 M_C(k) Br^k < ρr^k.
-- The module proves that these contradict Curves.NewtonOrderedBound.newton-bound.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.NewtonOrderedField
module Curves.NewtonOrderedCircle (F : OrderedField) {c ℓ} (R : CommutativeRing c ℓ) where

open OrderedField F
open Lemmas F
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Ring.IntegerSolver commutativeRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Curves.NewtonIdentities R using (p; e)
open import Curves.NewtonOrderedSeries F using (qpw; M)
open import Curves.NewtonOrderedBound F R

private
  two : Carrier
  two = 1# + 1#

  two-nonneg : 0# ≤ two
  two-nonneg = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono-≤ 0≤1 0≤1)

  -- The arithmetic core.  X = a·A is the dominant term ρr^k and Y = μ·A·a′ the others.
  circle-arith : ∀ {a a′ A μ K b′ E} → 0# ≤ A →
    two * (μ * a′) ≤ a →
    a * A ≤ E + μ * (A * a′) → E ≤ K * b′ →
    two * (K * b′) < a * A → ⊥
  circle-arith {a} {a′} {A} {μ} {K} {b′} {E} 0≤A small lower upper (gapLe , gapNe) = gapNe (≤-antisym gapLe Xle)
    where
    X = a * A
    Y = μ * (A * a′)
    2Y≤X : two * Y ≤ X
    2Y≤X = ≤-trans (≤-reflexive (solve 4 (λ t m A a′ → t :* (m :* (A :* a′)) := A :* (t :* (m :* a′)))
                    refl two μ A a′))
      (≤-trans (mulˡ 0≤A small) (≤-reflexive (solve 2 (λ A a → A :* a := a :* A) refl A a)))
    X-Y≤E : X + - Y ≤ E
    X-Y≤E = ≤-trans (+-mono-≤ lower ≤-refl)
      (≤-reflexive (solve 2 (λ E Y → (E :+ Y) :+ (:- Y) := E) refl E Y))
    X≤2E : X ≤ two * E
    X≤2E = ≤-trans (≤-reflexive (sym (+-identityʳ X)))
      (≤-trans (+-mono-≤ ≤-refl (sub-nonneg 2Y≤X))
        (≤-trans (≤-reflexive (solve 2 (λ x y → x :+ (x :+ (:- ((con (+ 1) :+ con (+ 1)) :* y)))
            := (con (+ 1) :+ con (+ 1)) :* (x :+ (:- y))) refl X Y))
          (mulˡ two-nonneg X-Y≤E)))
    Xle : X ≤ two * (K * b′)
    Xle = ≤-trans X≤2E (mulˡ two-nonneg upper)

module _ (Nm : Seminorm) where
  open Seminorm Nm using (‖_‖)

  -- Contradiction at one exponent: a dominant term ρr^k against Newton's bound.
  circle-contradiction : ∀ {Br ρr ρ′r C μ : Carrier} → 0# ≤ Br → 0# ≤ C → 0# ≤ ρr →
    ∀ (ys : List (CommutativeRing.Carrier R)) j → 0# ≤ qpw ρr j →
    (∀ i → ‖ p ys (suc i) ‖ ≤ C * qpw Br (suc i)) →
    two * (μ * ρ′r) ≤ ρr →
    qpw ρr (suc j) ≤ ‖ e ys (suc j) ‖ + μ * (qpw ρr j * ρ′r) →
    two * (M C (suc j) * qpw Br (suc j)) < qpw ρr (suc j) → ⊥
  circle-contradiction {Br} {ρr} {ρ′r} {C} {μ} 0≤Br 0≤C 0≤ρr ys j 0≤A hp small lower gap =
    circle-arith 0≤A small lower (newton-bound Nm 0≤Br 0≤C ys hp (suc j)) gap
