{-# OPTIONS --safe --without-K #-}
-- The point count n = m·N 1 + #roots f of y^m = f(x) over F_q, q = mE + 1, for f with a good place.
--
-- `Curves.StepanovErrorMany.bound` needs gcd(m, deg f) = 1. Here it is replaced by a good place: a prime element
-- p ∈ F_q[Y] of positive degree (Euclid property, decidable divisibility) such that f, as a polynomial in Y, has exact
-- p-adic valuation a with gcd(m, a) = 1. This covers every f that is not an l-th power for each prime l dividing m, when
-- m is a prime power, as well as m = 2 with deg f even and f not a square, whenever such a place is available.
--
-- `bound-place`: the same conclusion `Error m d (affine f)` as `bound`.
-- Proof: `Curves.GoodPlaceIndependence.independence-pos` gives the independence hypothesis `Curves.StepanovAuxiliaryMany.Indep`
-- of `Curves.StepanovErrorMany.bound-indep`. Its separation hypothesis holds because a polynomial g of degree ≤ K with
-- g·f vanishing at all q points and K + d < q is zero (`Algebra.Polynomial.Roots.Domain.roots-bound`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovErrorPlace {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Data.Fin.Properties using (_≟_)
import Algebra.Polynomial.Roots isField _≟_ as Roots
import Algebra.Polynomial.Degree isField _≟_ as PD
import LinearAlgebra.FieldIntegral isField inverse as FI
import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.StepanovErrorMany {m} {E} isField inverse nontrivial as SE
import Curves.StepanovSubstitutionMany {m Data.Nat.Base.* E} isField inverse nontrivial as SS
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovNonvanishing Ring SA.dom as NV
import Curves.GoodPlaceIndependence Ring SA.dom as GPI
import Curves.XqBelow Ring SA.dom as XB
import Polynomial.ListRing Ring as X
import Polynomial.XqDigits Ring as DX
import Polynomial.ListTaylor Ring as LT
open import Data.Nat.Base using (_*_; _≤_; _<_; z≤n; s≤s; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Coprimality using (Coprime)
open import Data.List.Base using (length; allFin; [])
open import Data.List.Properties using (length-tabulate)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
import Data.List.Relation.Unary.All as All
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; trans; sym; cong)
private
  q = suc (m * E)
  module F = CommutativeRing Ring
  module RD = Roots.Domain nontrivial FI.integral

-- A polynomial of degree ≤ K vanishing wherever f ≠ 0 is zero when K + d < q.
separation : ∀ f {d} → D1.Degree f d → ∀ K → K + d < q → ∀ g → D1.Bound g K →
  (∀ x → ¬ (eval f x ≡ 𝟘) → eval g x ≡ 𝟘) → g ≈ₚ []
separation f {d} Df K lt g Bg vz with D1.view g
... | D1.zero-poly z = z
... | D1.degree γ Dg = ⊥-elim (NP.<⇒≱ (NP.≤-trans (s≤s (NP.+-monoˡ-≤ d γ≤K)) lt) len)
  where
  γ≤K : _
  γ≤K = NP.≮⇒≥ λ K<γ → D1.leading Dg (Bg γ K<γ)
  Dh : D1.Degree (g *ₚ f) (γ + d)
  Dh = D1.degree-* Dg Df
  pt : ∀ x → eval (g *ₚ f) x ≡ 𝟘
  pt x = trans (eval-* g f x) (by (eval f x ≟ 𝟘))
    where
    by : Dec (eval f x ≡ 𝟘) → _
    by (yes z) = trans (cong (λ t → eval g x F.* t) z) (F.zeroʳ _)
    by (no nz) = trans (cong (λ t → t F.* eval f x) (vz x nz)) (F.zeroˡ _)
  zs : All.All (λ x → eval (g *ₚ f) x ≡ 𝟘) (allFin q)
  zs = All.universal pt (allFin q)
  len : q ≤ γ + d
  len = NP.≤-trans (NP.≤-reflexive (sym (length-tabulate (λ i → i))))
    (RD.roots-bound {g *ₚ f} {γ + d} (allFin q) (PD.degree-at (D1.leading Dh) (D1.above Dh)) (UP.allFin⁺ q) zs)

-- The place: p ∈ F_q[Y] of degree 1 + d′, prime (Euclid), with decidable divisibility.
module _ (p : Poly) (d′ : ℕ) (Dp : D1.Degree p (suc d′)) where
 import Curves.PlaceValuation X.polyRing D1.polyDomain p (D1.degree-nonzero Dp) as PV
 module _ (euclid : ∀ x y → PV.Div (x *ₚ y) → PV.Div x ⊎ PV.Div y)
  (decDiv : ∀ y → Dec (PV.Div y)) (a : ℕ) (cop : Coprime m a) where

  bound-place : ∀ f {d} → D1.Degree f d → PV.Ex a f → 1 ≤ m → SE.Error m d (SE.affine f)
  bound-place f {d} Df fEx 1≤m = SE.bound-indep f Df ind 1≤m
    where
    frobf : NV.pow (suc (m * E)) f X.≈ₚ DX.subst (suc (m * E)) (DX.lift f)
    frobf = X.≈-trans {NV.pow (suc (m * E)) f} {LT.pow f (suc (m * E))} {DX.subst (suc (m * E)) (DX.lift f)} (SA.pow-eq (suc (m * E)) f) (SS.frob f)

    ind : SA.Indep f d
    ind K U b small nz = GPI.independence-pos p d′ Dp euclid decDiv a m cop 1≤m E K d f U fEx
      (λ n lt → D1.above Df n lt) frobf (λ i i<m → XB.Below-bd {K} {U i} (b i i<m))
      (NP.≤-trans (NP.≤-reflexive (cong suc (NP.*-distribˡ-+ m K d))) small) (λ g Bg → separation f Df K (NP.≤-trans (s≤s (NP.≤-trans (NP.≤-reflexive (sym (NP.+-identityʳ _))) (NP.*-monoˡ-≤ (K + d) 1≤m))) (NP.≤-trans (NP.≤-reflexive (cong suc (NP.*-distribˡ-+ m K d))) small)) g Bg) nz
