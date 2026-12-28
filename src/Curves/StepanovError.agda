{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_$_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
module Curves.StepanovError {E : ℕ}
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
import Curves.MonicNonSquare Ring SA.dom as MN
import Polynomial.ListRing Ring as P
open import Curves.StepanovScale
open import Data.Nat.Base using (_*_; _≤_; _<_; _∸_; zero; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.List.Base using (length; allFin)
open import Data.List.Properties using (length-tabulate; length-filter)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import Relation.Nullary using (¬_)

private q = SB.q

-- Count by vertical fibres. A nonzero square has two roots, zero has one.
affine : Poly → ℕ
affine f = 2 * SB.N f 𝟙 + length (SC.rootsOf f)

Error : ℕ → ℕ → Set
Error d n = ∃ λ r → 1 ≤ r × r * r ≤ q ×
  n ≤ q + (constant d * r + 2 * d) × q ≤ n + (constant d * r + 2 * d)

bound : ∀ f {d} → D1.Degree f d → coeff f d ≡ 𝟙 → NV.NonSquare f → Error d (affine f)
bound f {d} deg mon ns = finish (scale E d)
  where
  positive : ∀ t → 1 ≤ radius t
  positive zero = s≤s z≤n
  positive (suc _) = s≤s z≤n

  finish : (∃ λ t → E < K (suc t) + d × (1 ≤ t → K t + d ≤ E)) → Error d (affine f)
  finish (t , hi , fits) = radius t , positive t , radius² t E d fits ,
    combine q d (SB.N f 𝟙) (SB.N f (⊖ 𝟙)) (length (SC.rootsOf f)) (constant d * radius t)
      (SC.cover f deg) (SC.roots≤d f deg) (count 𝟙) (count (⊖ 𝟙))
    where
    count : ∀ c → 2 * SB.N f c ≤ q + constant d * radius t
    count c = estimate t E d (SB.N f c) hi fits
      (≤-trans (length-filter (SB.counted? f c) (allFin q)) (≤-reflexive (length-tabulate (λ x → x))))
      λ p → apply (conditions t d E p (fits p))
      where
      apply : 1 ≤ L t d × 1 ≤ K t × 2 * t ≤ E ×
        2 * t * (2 * t * d + K t + L t d) < 2 * L t d * K t ×
        2 * (K t ∸ 1) + d < q →
        2 * t * SB.N f c ≤ (L t d ∸ 1) * q + E * d + K t
      apply (l , k , m , dim , sep) = SB.stepanov f deg mon ns c {L t d} {K t} {2 * t} l k m dim sep

-- Every square divisor has a constant base.
Squarefree : Poly → Set
Squarefree f = ∀ g h → f P.≈ₚ ((g P.*ₚ g) P.*ₚ h) → D1.Bound g 0

squarefree-bound : ∀ f {d} → 1 ≤ d → D1.Degree f d → coeff f d ≡ 𝟙 → Squarefree f → Error d (affine f)
squarefree-bound f {d} pos deg mon sf = bound f deg mon
  (MN.nonSquare (λ {a} → inverse a) f not-square)
  where
  not-square : ∀ g → ¬ (f P.≈ₚ (g P.*ₚ g))
  not-square g eq = D1.leading deg (trans (P.at eq d) (D1.above-* g g {0} {0} b b d pos))
    where
    b = sf g (P.const 𝟙) (P.≈-trans eq (P.≈-sym (P.*-identityʳ (g P.*ₚ g))))
