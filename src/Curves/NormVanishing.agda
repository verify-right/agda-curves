{-# OPTIONS --safe --without-K #-}
-- Vanishing of the norm determinant in R[X][Y] from a dependence relation Σ U_i(X, X^q)·f^(iE) = 0.
--
-- Setting. q = mE + 1, f ∈ R[X] with X-degree bound d and f^q = f(X^q) (`frob`), and U_0, …, U_{m−1} ∈ R[X][Y] of X-degree
-- at most K. Let M be the norm matrix (`Curves.NormMatrix`) over R[X][Y] of multiplication by V = Σ U_i Zⁱ on
-- R[X][Y][Z]/(f(X)·Zᵐ − f(Y)), with F₁ = f(X) = `Y.const f` and F₂ = f(Y) = `lift f`.
--
-- Result (`norm-vanishes`). If Σ_{i<m} U_i(X, X^q)·f^(iE) = 0 and m(K + d) < q then det M = 0 in R[X][Y].
-- Proof. Substituting Y ↦ X^q is a ring homomorphism, so subst q (det M) = det (subst q M) (`Curves.NormMatrixHom`).
-- The substituted matrix is the norm matrix with F₁ = f, F₂ = f(X^q) = f·(f^E)^m and w = f^E, and Σ U_i(X, X^q)·wⁱ = 0
-- by hypothesis, so its determinant vanishes (`Curves.NormMatrix.det-zero`). Every entry of M has X-degree ≤ K + d, hence
-- det M has X-degree ≤ m(K + d) < q (`Curves.XqBelow.det-Bd`), and `digits-unique` shows that det M = 0.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.NormVanishing {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List.Base using ([])
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Nullary using (yes; no; Dec)
import Polynomial.ListRing R as X
import Polynomial.ListRing X.polyRing as Y
import Polynomial.XqDigits R as D
import Polynomial.MkHom as MK
import Curves.PolynomialDegree R Dom as D1
import Curves.StepanovNonvanishing R Dom as NV
import Curves.StepanovIndependence R Dom as SI
import Curves.XqBelow R Dom as XB
import Curves.NormMatrix Y.polyRing as NY
import Curves.NormMatrix X.polyRing as NX
import Curves.NormMatrixHom
open import Data.Nat.Properties using () renaming (_≤?_ to _≤?′_)
private
  module R = CommutativeRing R
  module GX = CommutativeRing X.polyRing
  module GY = CommutativeRing Y.polyRing

subst-hom : ∀ q → _
subst-hom q = MK.MkHom.isRingHom Y.polyRing X.polyRing (D.subst q) (D.subst-cong {q}) (D.subst-+ q) (D.subst-* q) (D.subst-const q GX.1#)

------------------------------------------------------------------------
-- Powers of f and the sum Σ U_i wⁱ.

pow-+ : ∀ a b f → NV.pow (a ℕ.+ b) f X.≈ₚ NV.pow a f X.*ₚ NV.pow b f
pow-+ zero b f = X.≈-sym (X.*-identityˡ _)
pow-+ (suc a) b f = X.≈-trans (X.*-cong {f} X.≈-refl (pow-+ a b f)) (X.≈-sym (X.*-assoc f _ _))

-- (f^E)^i = f^(i·E), with the powers of `Curves.NormMatrix` over R[X].
pw-pow : ∀ E f i → NX.pw (NV.pow E f) i X.≈ₚ NV.pow (i ℕ.* E) f
pw-pow E f zero = X.≈-refl
pw-pow E f (suc i) = X.≈-trans (X.*-cong {NV.pow E f} X.≈-refl (pw-pow E f i)) (X.≈-sym (pow-+ E (i ℕ.* E) f))

ΣN-snoc : ∀ n (g : ℕ → X.Poly) → NX.ΣN (suc n) g X.≈ₚ NX.ΣN n g X.+ₚ g n
ΣN-snoc zero g = X.+-comm (g 0) []
ΣN-snoc (suc n) g = X.≈-trans (X.+-cong {g 0} X.≈-refl (ΣN-snoc n (λ i → g (suc i)))) (X.≈-sym (X.+-assoc (g 0) _ _))

ΣN-sumTerms : ∀ n (g : ℕ → X.Poly) → NX.ΣN n g X.≈ₚ SI.sumTerms g n
ΣN-sumTerms zero g = X.≈-refl
ΣN-sumTerms (suc n) g = X.≈-trans (ΣN-snoc n g) (X.≈-trans (X.+-comm (NX.ΣN n g) (g n)) (X.+-cong {g n} X.≈-refl (ΣN-sumTerms n g)))

------------------------------------------------------------------------
-- Main result.

import Matrix.Determinant Y.polyRing as DY

norm-vanishes : ∀ m′ E K d (f : X.Poly) (U : ℕ → Y.Poly) →
  D1.Bound f d →
  NV.pow (suc (suc m′ ℕ.* E)) f X.≈ₚ D.subst (suc (suc m′ ℕ.* E)) (D.lift f) →
  (∀ i → i < suc m′ → XB.Bd K (U i)) →
  suc m′ ℕ.* (K ℕ.+ d) < suc (suc m′ ℕ.* E) →
  D1.Zero (SI.sumTerms (SI.term (suc (suc m′ ℕ.* E)) E f U) (suc m′)) →
  DY.det (NY.M {suc m′} U (Y.const f) (D.lift f)) Y.≈ₚ []
norm-vanishes m′ E K d f U Bf frob bU small dep = digits
  where
  m = suc m′
  q = suc (m ℕ.* E)
  Fc = Y.const f
  Fl = D.lift f
  MY = NY.M {m} U Fc Fl
  Δ = DY.det MY
  module Hq = Curves.NormMatrixHom Y.polyRing X.polyRing (D.subst q) (subst-hom q)
  w = NV.pow E f

  bd-entry : ∀ (j k : Fin m) → XB.Bd (K ℕ.+ d) (MY j k)
  bd-entry j k = go (toℕ k ℕP.≤? toℕ j)
    where
    bFc : XB.Bd d Fc
    bFc = XB.Bd-const {d} {f} Bf
    go : Dec (toℕ k ≤ toℕ j) → XB.Bd (K ℕ.+ d) (MY j k)
    go (yes p) = ≡.subst (XB.Bd (K ℕ.+ d)) (≡.sym (NY.entry-ge U Fc Fl m (toℕ j) (toℕ k) p)) prod
      where
      i = toℕ j ∸ toℕ k
      bi : XB.Bd K (U i)
      bi = bU i (ℕP.≤-<-trans (ℕP.m∸n≤m (toℕ j) (toℕ k)) (toℕ<n j))
      prod : XB.Bd (K ℕ.+ d) (U i Y.*ₚ Fc)
      prod = XB.Bd-* {K} {d} {U i} {Fc} bi bFc
    go (no ¬p) = ≡.subst (XB.Bd (K ℕ.+ d)) (≡.sym (NY.entry-lt U Fc Fl m (toℕ j) (toℕ k) ¬p)) prod
      where
      i = (toℕ j ℕ.+ m) ∸ toℕ k
      bi : XB.Bd K (U i)
      bi = bU i (ℕP.m<n+o⇒m∸n<o (toℕ j ℕ.+ m) (toℕ k) (ℕP.+-monoˡ-< m (ℕP.≰⇒> ¬p)))
      prod : XB.Bd (K ℕ.+ d) (U i Y.*ₚ Fl)
      prod = XB.Bd-mono {K ℕ.+ 0} {K ℕ.+ d} {U i Y.*ₚ Fl} (ℕP.+-monoʳ-≤ K (ℕ.z≤n {d})) (XB.Bd-* {K} {0} {U i} {Fl} bi (XB.Bd-lift f))

  bΔ : D.Below q Δ
  bΔ = D.Below-mono {suc (m ℕ.* (K ℕ.+ d))} {q} {Δ} small (XB.Bd-below {m ℕ.* (K ℕ.+ d)} {Δ} (XB.det-Bd (K ℕ.+ d) MY bd-entry))

  b0 : D.Below q []
  b0 = D.Below-mono {1} {q} {[]} (ℕ.s≤s ℕ.z≤n) (XB.Bd-below {0} {[]} (XB.Bd-zero {0}))

  hF : D.subst q Fl X.≈ₚ D.subst q Fc X.*ₚ NX.pw w m
  hF = X.≈-trans (X.≈-sym frob)
    (X.≈-trans (X.*-cong {f} X.≈-refl (X.≈-sym (pw-pow E f m)))
      (X.*-cong {_} {D.subst q Fc} (X.≈-sym (D.subst-const q f)) X.≈-refl))

  hS : NX.ΣN m (λ i → D.subst q (U i) X.*ₚ NX.pw w i) X.≈ₚ []
  hS = X.≈-trans (NX.ΣN-cong m (λ i _ → X.*-cong {D.subst q (U i)} X.≈-refl (pw-pow E f i)))
    (X.≈-trans (ΣN-sumTerms m (SI.term q E f U)) dep)

  vanish : D.subst q Δ X.≈ₚ []
  vanish = X.≈-trans (Hq.det-M-hom {m} U Fc Fl)
    (NX.det-zero {m′} (λ i → D.subst q (U i)) (D.subst q Fc) (D.subst q Fl) w hF hS)

  digits : Δ Y.≈ₚ []
  digits = D.digits-unique {q} {Δ} {[]} bΔ b0 vanish
