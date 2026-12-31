{-# OPTIONS --safe --without-K #-}
-- Point count on y^m = f(x) over F = Fin q, q = mE + 1, for every q: a trivial bound and the Stepanov window of
-- `Curves.StepanovParametersBound` in one statement.
--
-- `trivial`: for every f of degree d, the affine count n = m · N 1 + #roots f satisfies n ≤ m q + d.
-- `combined`: n ≤ m q + d always, and whenever some M satisfies `P.Good m E d M` (small q may admit none),
--     n ≤ q + m (6 (md + 1) M + d)   and   q ≤ n + m (6 (md + 1) M + d).
-- The hypotheses of `Curves.StepanovParameters` are not satisfied for every q; `Curves.StepanovParametersExamples`
-- records small cases on both sides. The trivial bound needs no independence hypothesis.
--
-- Proof of `trivial`. Each count N c is at most q (a subfamily of F), and #roots f ≤ d by the degree bound.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; zero)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
module Curves.StepanovParametersSmall {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Data.Nat.Properties as NP
open import Data.List.Base using (allFin; filter)
open import Data.List.Properties using (length-tabulate; length-filter)
open import Relation.Binary.PropositionalEquality using (sym)

import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovBoundMany {m} {E} isField inverse nontrivial as SB
import Curves.StepanovCoverMany {m} {E} isField inverse nontrivial as SC
import Curves.StepanovErrorMany {m} {E} isField inverse nontrivial as SE
import Curves.StepanovParameters as P
import Curves.StepanovParametersBound {m} {E} isField inverse nontrivial as PB

private
  q = SB.q

  N≤q : ∀ f c → SB.N f c ≤ q
  N≤q f c = NP.≤-trans (length-filter (SB.counted? f c) (allFin q)) (NP.≤-reflexive (length-tabulate (λ x → x)))

trivial : ∀ f {d} → D1.Degree f d → SE.affine f ≤ m * q + d
trivial f Df = NP.+-mono-≤ (NP.*-monoʳ-≤ m (N≤q f 𝟙)) (SC.roots≤d f Df)

combined : ∀ f {d} → D1.Degree f d → SA.Indep f d →
  SE.affine f ≤ m * q + d × (∀ {M} → (g : P.Good m E d M) →
    SE.affine f ≤ q + m * (6 * (m * d + 1) * M + d) × q ≤ SE.affine f + m * (6 * (m * d + 1) * M + d))
combined f Df ind = trivial f Df , λ g → PB.bound-indep f Df ind g
