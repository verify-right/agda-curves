{-# OPTIONS --safe --without-K #-}
-- Specialize at every good point and separate the coefficient polynomials.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.CompositeIndependence {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Data.Fin.Properties using (_≟_)

open import Data.List.Base using ([])
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
import Curves.OddPlace {n} isField inverse nontrivial as OP
import Curves.CompositeRank {n} isField inverse nontrivial as CR
import Curves.PolynomialDegree Ring OP.dom as D1
import Curves.StepanovNonvanishing Ring OP.dom as NV
import Curves.StepanovIndependence Ring OP.dom as SI
import Curves.XqBelow Ring OP.dom as XB
import Polynomial.ListRing Ring as X
import Polynomial.XqDigits Ring as DX
import Polynomial.ListRing polyRing as Y
import Curves.NormSpecialization Ring OP.dom as NS
import Curves.NormVanishing Ring OP.dom as NVa

independence : ∀ m → 1 ≤ m → ∀ E K d f U →
  D1.Degree f d → CR.Primitive m f →
  NV.pow (suc (m * E)) f X.≈ₚ DX.subst (suc (m * E)) (DX.lift f) →
  (∀ i → i < m → XB.Bd K (U i)) →
  m * (K + d) < suc (m * E) →
  (∀ g → D1.Bound g K → (∀ x → eval f x ≢ 𝟘 → eval g x ≡ 𝟘) → g ≈ₚ []) →
  (Σ ℕ λ i → i < m × ¬ (U i Y.≈ₚ [])) →
  ¬ D1.Zero (SI.sumTerms (SI.term (suc (m * E)) E f U) m)
independence (suc k) pos E K d f U df prim frob bd budget sep (i , lt , nz) dep =
  nz (Y.coeffs λ j → sep (Y.coeff (U i) j) (bd i lt j) λ x fx →
    P.trans (P.sym (NS.At.map-coeff x (U i) j)) (X.at (vanish x fx) j))
  where
  m = suc k
  sing = NVa.norm-vanishes k E K d f U (D1.above df) frob bd budget dep
  vanish : ∀ x → eval f x ≢ 𝟘 → NS.At.mapP x (U i) ≈ₚ []
  vanish x fx = CR.at-point k f df prim (λ t → NS.At.mapP x (U t)) (eval f x) fx
    (NS.At.mapP x (DX.lift f)) (NS.At.mapP-lift x f)
    (NS.At.specialize x {m} U (Y.const f) (DX.lift f) sing) i lt

