{-# OPTIONS --safe --without-K #-}
-- Many nonzero square values and many nonzero nonsquare values (theorems B and C).
--
-- Setting. F = Fin q is a field with q = 2E + 1. f ∈ F[X] is monic of degree d, `NonSquare f`, and
-- 4d³ + 10d² + 12d + 4 ≤ q. N c = #{x | f x ≠ 0, (f x)^E = c}. Then
--     (d + 1)·q ≤ 4·(d + 1)·N 1 + 4d² + d + 1            (`square-values`, B: nonzero squares)
--     (d + 1)·q ≤ 4·(d + 1)·N (-1) + 4d² + d + 1         (`nonsquare-values`, C: nonsquares).
--
-- Proof. `Curves.StepanovBound.stepanov` for c = 1 and c = -1 with L = d + 2, K = E + 1 ∸ d, M = 2d + 2, whose
-- hypotheses hold by `Curves.StepanovArithmetic.parameters-∸`; the covering q ≤ N 1 + N (-1) + d of
-- `Curves.StepanovCover.cover`; and `Curves.StepanovArithmetic.counts`.
--
-- Source: Lean `four_mul_card_filter_quadraticChar_eq_one_ge`, google-deepmind/formal-papers
-- PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean (rev a83cc06f); W. M. Schmidt, Equations over Finite Fields:
-- An Elementary Approach, Ch. I.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_$_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
module Curves.SquareValues {E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (E + E)) → Fin (suc (E + E)) → Fin (suc (E + E))}
  {⊖_ : Fin (suc (E + E)) → Fin (suc (E + E))} {𝟘 𝟙 : Fin (suc (E + E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Curves.StepanovAuxiliary {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovNonvanishing Ring SA.dom as NV
import Curves.StepanovBound {E} isField inverse nontrivial as SB
import Curves.StepanovCover {E} isField inverse nontrivial as SC
import Curves.StepanovArithmetic as AR
open import Data.Nat.Base as ℕ using (_*_; _≤_; _<_; _∸_; _^_; _+_; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst)

private
  q = SB.q

  q≡ : q ≡ 2 * E + 1
  q≡ = trans (cong suc (cong (E +_) (sym (ℕP.+-identityʳ E)))) (ℕP.+-comm 1 (2 * E))

  -- K + d = E + 1 for K = E + 1 ∸ d, since 1 ≤ K.
  1≰0 : ¬ (1 ≤ 0)
  1≰0 ()

  K+d : ∀ d → 1 ≤ E + 1 ∸ d → (E + 1 ∸ d) + d ≡ suc E
  K+d d 1≤K = trans (ℕP.m∸n+n≡m {E + 1} {d} (ℕP.<⇒≤ (ℕP.m∸n≢0⇒n<m {E + 1} {d} (λ z → 1≰0 (subst (1 ≤_) z 1≤K))))) (ℕP.+-comm E 1)

module _ (f : Poly) {d : ℕ} (Df : D1.Degree f d) (mon : coeff f d ≡ 𝟙) (NS : NV.NonSquare f)
  (big : 4 * d ^ 3 + 10 * d ^ 2 + 12 * d + 4 ≤ q) where

  private
    P = AR.parameters-∸ d E q q≡ big

    both = AR.counts d E q (E + 1 ∸ d) (SB.N f 𝟙) (SB.N f (⊖ 𝟙)) q≡ (K+d d (proj₁ (proj₂ P)))
      (SB.stepanov f Df mon NS 𝟙 (proj₁ P) (proj₁ (proj₂ P)) (proj₁ (proj₂ (proj₂ P))) (proj₁ (proj₂ (proj₂ (proj₂ P)))) (proj₂ (proj₂ (proj₂ (proj₂ P)))))
      (SB.stepanov f Df mon NS (⊖ 𝟙) (proj₁ P) (proj₁ (proj₂ P)) (proj₁ (proj₂ (proj₂ P))) (proj₁ (proj₂ (proj₂ (proj₂ P)))) (proj₂ (proj₂ (proj₂ (proj₂ P)))))
      (SC.cover f Df)

  -- B.
  square-values : (d + 1) * q ≤ 4 * (d + 1) * SB.N f 𝟙 + 4 * d ^ 2 + d + 1
  square-values = proj₁ both

  -- C.
  nonsquare-values : (d + 1) * q ≤ 4 * (d + 1) * SB.N f (⊖ 𝟙) + 4 * d ^ 2 + d + 1
  nonsquare-values = proj₂ both
