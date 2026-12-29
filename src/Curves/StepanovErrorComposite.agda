{-# OPTIONS --safe --without-K #-}
-- The Stepanov bound with a separate non-power test at each prime dividing m.
-- A dependence produces a singular norm matrix after specialization.
-- Its image would give a scalar matrix root in dimension strictly between 0 and m.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovErrorComposite {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Data.Nat.Base using (_*_; _<_; _≤_; >-nonZero; s≤s)
open import Data.Product.Base using (_,_)
import Relation.Binary.PropositionalEquality as P
import Data.Nat.Properties as NP

private
  module C = CommutativeRing polyRing
import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.StepanovErrorMany {m} {E} isField inverse nontrivial as SE
import Curves.StepanovSubstitutionMany {m Data.Nat.Base.* E} isField inverse nontrivial as SS
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovNonvanishing Ring SA.dom as NV
import Curves.XqBelow Ring SA.dom as XB
import Polynomial.ListRing Ring as X
import Polynomial.XqDigits Ring as DX
import Polynomial.ListTaylor Ring as LT
import Curves.StepanovErrorPlace {m} {E} isField inverse nontrivial as SP
import Curves.CompositeIndependence {m * E} isField inverse nontrivial as CI
import Curves.CompositeRank {m * E} isField inverse nontrivial as CR

module _ (f : Poly) {d} (df : D1.Degree f d) (prim : CR.Primitive m f) (pos : 1 ≤ m) where
  independence : SA.Indep f d
  independence K U b small nz = CI.independence m pos E K d f U df prim frob
    (λ i lt → XB.Below-bd {K} {U i} (b i lt)) budget (SP.separation f df K sep) nz
    where
    budget = NP.≤-trans (NP.≤-reflexive (P.cong suc (NP.*-distribˡ-+ m K d))) small
    sep : K + d < suc (m * E)
    sep = NP.≤-trans (s≤s (NP.m≤n*m (K + d) m ⦃ >-nonZero pos ⦄)) budget
    frob : NV.pow (suc (m * E)) f X.≈ₚ DX.subst (suc (m * E)) (DX.lift f)
    frob = C.trans {NV.pow (suc (m * E)) f} {LT.pow f (suc (m * E))} {DX.subst (suc (m * E)) (DX.lift f)} (SA.pow-eq (suc (m * E)) f) (SS.frob f)

  bound-composite : SE.Error m d (SE.affine f)
  bound-composite = SE.bound-indep f df independence pos
