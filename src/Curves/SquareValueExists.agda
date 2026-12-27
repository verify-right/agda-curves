{-# OPTIONS --safe --without-K #-}
-- A nonzero square value of f other than at 0 and 1 (theorem D).
--
-- Setting. F = Fin q is a field with q = 2E + 1. f ∈ F[X] is monic of degree d, `NonSquare f`, and
-- 4d³ + 10d² + 12d + 4 ≤ q. Then there are a, b with a ≠ 0, a ≠ 1, f a ≠ 0 and f a = b·b (`square-value-exists`).
--
-- Proof. `NonSquare f` gives d ≥ 1: for d = 0 f is the constant 1 and f·1² = 1². Theorem B
-- (`Curves.SquareValues.square-values`) then gives N 1 ≥ 3: N 1 ≤ 2 would give (d+1)q ≤ 4d² + 9d + 9, but
-- 2q ≥ 8d³ + 20d² + 24d + 8 > 4d² + 9d + 9 for d ≥ 1. Of three distinct points counted by N 1 one is
-- neither 0 nor 1. A counted point has f a ≠ 0 and (f a)^E = 1, so f a is a square by
-- `LinearAlgebra.EulerCriterion.square-of-power-one`.
--
-- Source: Lean `exists_ne_zero_ne_one_isSquare_eval_of_cubic_le_card`, google-deepmind/formal-papers
-- PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean (rev a83cc06f).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_$_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
module Curves.SquareValueExists {E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (E + E)) → Fin (suc (E + E)) → Fin (suc (E + E))}
  {⊖_ : Fin (suc (E + E)) → Fin (suc (E + E))} {𝟘 𝟙 : Fin (suc (E + E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Curves.StepanovAuxiliary {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovNonvanishing Ring SA.dom as NV
import Curves.StepanovBound {E} isField inverse nontrivial as SB
import Curves.StepanovCover {E} isField inverse nontrivial as SC
import Curves.SquareValues {E} isField inverse nontrivial as SV
import LinearAlgebra.EulerCriterion isField inverse nontrivial E refl as EC
import Polynomial.ListRing Ring as X
open import Data.Nat.Base as ℕ using (_*_; _≤_; _<_; _+_; _^_; suc; s≤s; z≤n)
open import Data.Nat.Properties using (_≤?_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:+_; _:=_; _:^_; con)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst; refl)
private module F = CommutativeRing Ring
private module RG = CommutativeRing X.polyRing

private
  q = SB.q

  1≰0 : ¬ (1 ≤ 0)
  1≰0 ()

  -- Arithmetic: for d ≥ 1 the threshold on q excludes N ≤ 2.
  small-excluded : ∀ d → 1 ≤ d → ∀ q → 4 * d ^ 3 + 10 * d ^ 2 + 12 * d + 4 ≤ q →
    (d + 1) * q ≤ 4 * (d + 1) * 2 + 4 * d ^ 2 + d + 1 → ⊥
  small-excluded (suc e) _ q big h = ℕP.<-irrefl refl (ℕP.<-≤-trans lt two-q)
    where
    B = 4 * suc e ^ 3 + 10 * suc e ^ 2 + 12 * suc e + 4
    T = 4 * (suc e + 1) * 2 + 4 * suc e ^ 2 + suc e + 1
    -- 2B = T + (8e³ + 40e² + 71e + 38) for d = e + 1.
    ident : ∀ e → 2 * (4 * (1 + e) ^ 3 + 10 * (1 + e) ^ 2 + 12 * (1 + e) + 4) ≡
      (4 * ((1 + e) + 1) * 2 + 4 * (1 + e) ^ 2 + (1 + e) + 1) + (1 + (8 * e ^ 3 + 40 * e ^ 2 + 71 * e + 37))
    ident e = solve 1 (λ e → con 2 :* (con 4 :* (con 1 :+ e) :^ 3 :+ con 10 :* (con 1 :+ e) :^ 2 :+ con 12 :* (con 1 :+ e) :+ con 4)
      := (con 4 :* ((con 1 :+ e) :+ con 1) :* con 2 :+ con 4 :* (con 1 :+ e) :^ 2 :+ (con 1 :+ e) :+ con 1) :+ (con 1 :+ (con 8 :* e :^ 3 :+ con 40 :* e :^ 2 :+ con 71 :* e :+ con 37))) refl e
    lt : T < 2 * B
    lt = subst (T <_) (sym (ident e)) (ℕP.m<m+n T (s≤s z≤n))
    two-q : 2 * B ≤ T
    two-q = ℕP.≤-trans (ℕP.*-monoʳ-≤ 2 big) (ℕP.≤-trans (ℕP.*-monoˡ-≤ q (s≤s (ℕP.m≤n+m 1 e))) h)

  -- From (d+1)q ≤ 4(d+1)n + 4d² + d + 1 and the threshold on q, n ≥ 3.
  three-aux : ∀ d → 1 ≤ d → ∀ q → 4 * d ^ 3 + 10 * d ^ 2 + 12 * d + 4 ≤ q → ∀ n →
    (d + 1) * q ≤ 4 * (d + 1) * n + 4 * d ^ 2 + d + 1 → 3 ≤ n
  three-aux d 1≤d q big n h with 3 ≤? n
  ... | yes 3≤n = 3≤n
  ... | no ¬3≤n = ⊥-elim (small-excluded d 1≤d q big (ℕP.≤-trans h
    (ℕP.+-monoˡ-≤ 1 (ℕP.+-monoˡ-≤ d (ℕP.+-monoˡ-≤ (4 * d ^ 2) (ℕP.*-monoʳ-≤ (4 * (d + 1)) (ℕP.≤-pred (ℕP.≰⇒> ¬3≤n))))))))

  good : Fin q → Set
  good t = t ≢ 𝟘 × t ≢ 𝟙

  decide-good : ∀ t → good t ⊎ (t ≡ 𝟘 ⊎ t ≡ 𝟙)
  decide-good t with t ≟ 𝟘 | t ≟ 𝟙
  ... | no n0 | no n1 = inj₁ (n0 , n1)
  ... | yes z | _ = inj₂ (inj₁ z)
  ... | _ | yes o = inj₂ (inj₂ o)

  -- Of three distinct elements one is neither 0 nor 1.
  pick : ∀ x y z → x ≢ y → x ≢ z → y ≢ z → good x ⊎ good y ⊎ good z
  pick x y z xy xz yz = go (decide-good x) (decide-good y) (decide-good z)
    where
    go : _ → _ → _ → _
    go (inj₁ g) _ _ = inj₁ g
    go _ (inj₁ g) _ = inj₂ (inj₁ g)
    go _ _ (inj₁ g) = inj₂ (inj₂ g)
    go (inj₂ (inj₁ x0)) (inj₂ (inj₁ y0)) _ = ⊥-elim (xy (trans x0 (sym y0)))
    go (inj₂ (inj₁ x0)) (inj₂ (inj₂ y1)) (inj₂ (inj₁ z0)) = ⊥-elim (xz (trans x0 (sym z0)))
    go (inj₂ (inj₁ x0)) (inj₂ (inj₂ y1)) (inj₂ (inj₂ z1)) = ⊥-elim (yz (trans y1 (sym z1)))
    go (inj₂ (inj₂ x1)) (inj₂ (inj₂ y1)) _ = ⊥-elim (xy (trans x1 (sym y1)))
    go (inj₂ (inj₂ x1)) (inj₂ (inj₁ y0)) (inj₂ (inj₁ z0)) = ⊥-elim (yz (trans y0 (sym z0)))
    go (inj₂ (inj₂ x1)) (inj₂ (inj₁ y0)) (inj₂ (inj₂ z1)) = ⊥-elim (xz (trans x1 (sym z1)))

module _ (f : Poly) {d : ℕ} (Df : D1.Degree f d) (mon : coeff f d ≡ 𝟙) (NS : NV.NonSquare f) where

  private
    one : X.Poly
    one = X.const 𝟙

    -- A monic polynomial of degree 0 is 1.
    degree-zero : ∀ {d} → D1.Degree f d → coeff f d ≡ 𝟙 → d ≡ 0 → f X.≈ₚ one
    degree-zero Df mon refl = X.coeffs λ { ℕ.zero → mon ; (suc n) → D1.above Df (suc n) (s≤s z≤n) }

    -- NonSquare f forces d ≥ 1.
    positive : ∀ d → D1.Degree f d → coeff f d ≡ 𝟙 → 1 ≤ d
    positive (suc _) _ _ = s≤s z≤n
    positive ℕ.zero Df mon = ⊥-elim (NS one one (λ z → nontrivial (X.at z 0))
      (RG.trans (RG.*-cong (degree-zero Df mon refl) RG.refl) (RG.*-identityˡ (one X.*ₚ one))))

    -- Three distinct counted points yield one that is neither 0 nor 1.
    extract : ∀ xs → AllPairs _≢_ xs → All (SB.counted f 𝟙) xs → 3 ≤ length xs →
      ∃ λ a → SB.counted f 𝟙 a × good a
    extract [] _ _ ()
    extract (_ ∷ []) _ _ (s≤s ())
    extract (_ ∷ _ ∷ []) _ _ (s≤s (s≤s ()))
    extract (x ∷ y ∷ z ∷ _) ((xy ∷ xz ∷ _) ∷ (yz ∷ _) ∷ _) (cx ∷ cy ∷ cz ∷ _) _ = pick′ (pick x y z xy xz yz)
      where
      pick′ : good x ⊎ good y ⊎ good z → _
      pick′ (inj₁ g) = x , cx , g
      pick′ (inj₂ (inj₁ g)) = y , cy , g
      pick′ (inj₂ (inj₂ g)) = z , cz , g

  -- There are a ≠ 0, a ≠ 1 and b with f a ≠ 0 and f a = b·b.
  square-value-exists : 4 * d ^ 3 + 10 * d ^ 2 + 12 * d + 4 ≤ q →
    ∃ λ a → ∃ λ b → a ≢ 𝟘 × a ≢ 𝟙 × eval f a ≢ 𝟘 × b F.* b ≡ eval f a
  square-value-exists big = finish (extract (SB.points f 𝟙) (SB.points-distinct f 𝟙) (SB.points-counted f 𝟙) three)
    where
    three : 3 ≤ SB.N f 𝟙
    three = three-aux d (positive d Df mon) q big (SB.N f 𝟙) (SV.square-values f Df mon NS big)

    finish : (∃ λ a → SB.counted f 𝟙 a × good a) → _
    finish (a , (nz , e) , (a0 , a1)) with EC.square-of-power-one (eval f a) (trans (SC.pow-^ E (eval f a)) e)
    ... | b , _ , bb = a , b , a0 , a1 , nz , bb
