{-# OPTIONS --safe --without-K #-}
-- Covering of F = Fin q, q = 2E + 1, by the values of f: for f of degree d,
--     q ≤ N 1 + N (-1) + d                                              (`cover`),
-- where N c = #{x | f x ≠ 0, (f x)^E = c} (`Curves.StepanovBound.N`).
--
-- Proof. By Euler's criterion (`LinearAlgebra.EulerCriterion.power-dichotomy`) every x has f x = 0, (f x)^E = 1 or
-- (f x)^E = -1. So `allFin q` is covered by the three filters (`cover-length`), and the filter of roots has at most d
-- elements by `Algebra.Polynomial.Roots.Domain.roots-bound`. Disjointness is not needed.
--
-- Source: step 8 of Stepanov's method for y² = f(x), W. M. Schmidt, Equations over Finite Fields: An Elementary
-- Approach, Ch. I; Lean `four_mul_card_filter_quadraticChar_eq_one_ge`, google-deepmind/formal-papers
-- PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean (rev a83cc06f).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_$_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
module Curves.StepanovCover {E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (E + E)) → Fin (suc (E + E)) → Fin (suc (E + E))}
  {⊖_ : Fin (suc (E + E)) → Fin (suc (E + E))} {𝟘 𝟙 : Fin (suc (E + E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Roots isField _≟_ as Roots
import LinearAlgebra.FieldIntegral isField inverse as FI
import Algebra.Polynomial.Degree isField _≟_ as PD
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
import Curves.StepanovAuxiliary {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovBound {E} isField inverse nontrivial as SB
import LinearAlgebra.EulerCriterion isField inverse nontrivial E refl as EC
open import Data.Nat.Base as ℕ using (_≤_; _+_; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; filter; allFin; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Properties using (length-tabulate)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
private module F = CommutativeRing Ring
private module RD = Roots.Domain nontrivial FI.integral

private
  q = SB.q

  filter-yes : ∀ {P : Fin q → Set} (P? : ∀ x → Dec (P x)) x xs → P x →
    length (filter P? (x ∷ xs)) ≡ suc (length (filter P? xs))
  filter-yes P? x xs p with P? x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p p)

  filter-no : ∀ {P : Fin q → Set} (P? : ∀ x → Dec (P x)) x xs → ¬ P x →
    length (filter P? (x ∷ xs)) ≡ length (filter P? xs)
  filter-no P? x xs ¬p with P? x
  ... | yes p = ⊥-elim (¬p p)
  ... | no _ = refl

  filter-mono : ∀ {P : Fin q → Set} (P? : ∀ x → Dec (P x)) x xs →
    length (filter P? xs) ≤ length (filter P? (x ∷ xs))
  filter-mono P? x xs with P? x
  ... | yes _ = ℕP.n≤1+n _
  ... | no _ = ℕP.≤-refl

  sum-mono : ∀ {a a′ b b′ c c′} → a ≤ a′ → b ≤ b′ → c ≤ c′ → a + b + c ≤ a′ + b′ + c′
  sum-mono ha hb hc = ℕP.+-mono-≤ (ℕP.+-mono-≤ ha hb) hc

  -- Length of a list is at most the total length of three filters that cover it.
  stepA : ∀ {n a b c a′ b′ c′} → n ≤ a + b + c → a′ ≡ suc a → b ≤ b′ → c ≤ c′ → suc n ≤ a′ + b′ + c′
  stepA ih refl hb hc = s≤s (ℕP.≤-trans ih (sum-mono ℕP.≤-refl hb hc))

  stepB : ∀ {n a b c a′ b′ c′} → n ≤ a + b + c → a ≤ a′ → b′ ≡ suc b → c ≤ c′ → suc n ≤ a′ + b′ + c′
  stepB {b = b} {a′ = a′} {c′ = c′} ih ha refl hc = ℕP.≤-trans (s≤s (ℕP.≤-trans ih (sum-mono ha ℕP.≤-refl hc)))
    (ℕP.≤-reflexive (sym (cong (_+ c′) (ℕP.+-suc a′ b))))

  stepC : ∀ {n a b c a′ b′ c′} → n ≤ a + b + c → a ≤ a′ → b ≤ b′ → c′ ≡ suc c → suc n ≤ a′ + b′ + c′
  stepC {c = c} {a′ = a′} {b′ = b′} ih ha hb refl = ℕP.≤-trans (s≤s (ℕP.≤-trans ih (sum-mono ha hb ℕP.≤-refl)))
    (ℕP.≤-reflexive (sym (ℕP.+-suc (a′ + b′) c)))

  -- Length of a list is at most the total length of three filters that cover it.
  cover-length : ∀ {A B C : Fin q → Set} (A? : ∀ x → Dec (A x)) (B? : ∀ x → Dec (B x)) (C? : ∀ x → Dec (C x)) →
    (∀ x → A x ⊎ B x ⊎ C x) → ∀ xs →
    length xs ≤ length (filter A? xs) + length (filter B? xs) + length (filter C? xs)
  cover-length A? B? C? cv [] = z≤n
  cover-length A? B? C? cv (x ∷ xs) = step (cv x) (cover-length A? B? C? cv xs)
    where
    step : _ → _ → _
    step (inj₁ p) ih = stepA ih (filter-yes A? x xs p) (filter-mono B? x xs) (filter-mono C? x xs)
    step (inj₂ (inj₁ p)) ih = stepB ih (filter-mono A? x xs) (filter-yes B? x xs p) (filter-mono C? x xs)
    step (inj₂ (inj₂ p)) ih = stepC ih (filter-mono A? x xs) (filter-mono B? x xs) (filter-yes C? x xs p)

-- The pow of `LinearAlgebra.EulerCriterion` is `_^_`.
pow-^ : ∀ n x → EC.pow n x ≡ x ^ n
pow-^ ℕ.zero x = refl
pow-^ (suc n) x = cong (x F.*_) (pow-^ n x)

module _ (f : Poly) where

  isZero : ∀ x → Dec (eval f x ≡ 𝟘)
  isZero x = eval f x ≟ 𝟘

  rootsOf : List (Fin q)
  rootsOf = filter isZero (allFin q)

module _ (f : Poly) {d : ℕ} (Df : D1.Degree f d) where
  private
    roots = rootsOf f
    zero? = isZero f
  roots≤d : length roots ≤ d
  roots≤d = RD.roots-bound {f} {d} roots (PD.degree-at (D1.leading Df) (D1.above Df))
    (APP.filter⁺ zero? (UP.allFin⁺ q)) (AllP.all-filter zero? (allFin q))

  private
    covers : ∀ x → SB.counted f 𝟙 x ⊎ SB.counted f (⊖ 𝟙) x ⊎ eval f x ≡ 𝟘
    covers x = go (eval f x ≟ 𝟘)
      where
      go : Dec (eval f x ≡ 𝟘) → _
      go (yes z) = inj₂ (inj₂ z)
      go (no nz) = from (EC.power-dichotomy (eval f x) nz)
        where
        from : _ → _
        from (inj₁ e) = inj₁ (nz , trans (sym (pow-^ E (eval f x))) e)
        from (inj₂ e) = inj₂ (inj₁ (nz , trans (sym (pow-^ E (eval f x))) e))

  -- Every x has f x = 0, (f x)^E = 1 or (f x)^E = -1, and f has at most d roots: q ≤ N 1 + N (-1) + d.
  cover : q ≤ SB.N f 𝟙 + SB.N f (⊖ 𝟙) + d
  cover = ℕP.≤-trans (ℕP.≤-reflexive (sym (length-tabulate (λ x → x))))
    (ℕP.≤-trans (cover-length (SB.counted? f 𝟙) (SB.counted? f (⊖ 𝟙)) zero? covers (allFin q))
      (ℕP.+-monoʳ-≤ _ roots≤d))
