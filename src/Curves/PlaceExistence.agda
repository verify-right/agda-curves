{-# OPTIONS --safe --without-K #-}
-- Exact valuations at a place of positive degree in R[Y].
--
-- Setting. R is a decidable integral domain, C = R[Y], p ∈ C a polynomial of degree d ≥ 1 for which divisibility by p
-- is decidable. In `Curves.PlaceValuation` terms, B n x means pⁿ ∣ x.
-- Results.
--   * `bounded`: if x has degree δ and pⁿ ∣ x then n ≤ δ (degrees add under products, d ≥ 1).
--   * `valuation`: every x of degree δ has an exact valuation: some v with x = y·pᵛ and p ∤ y.
-- Proof of `valuation`: divide by p while possible; each division raises the grade by one, and `bounded` stops it.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.PlaceExistence {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_; Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
import Polynomial.ListRing R as X
import Curves.PolynomialDegree R Dom as D1
open import Curves.NormMatrix X.polyRing using (pw)
private module R = CommutativeRing R
private module C = CommutativeRing X.polyRing

module _ (p : X.Poly) (d : ℕ) (Dp : D1.Degree p (suc d)) where

  p≉0 : ¬ (p C.≈ C.0#)
  p≉0 = D1.degree-nonzero Dp

  import Curves.PlaceValuation X.polyRing D1.polyDomain p p≉0 as PV
  open PV using (Div; B; Ex; pp)

  1≉0 : ¬ (R.1# R.≈ R.0#)
  1≉0 h = D1.leading Dp (R.trans (R.sym (R.*-identityʳ _)) (R.trans (R.*-congˡ h) (R.zeroʳ _)))

  pw-degree : ∀ n → D1.Degree (pp n) (n * suc d)
  pw-degree zero = D1.degree-at 1≉0 (λ { (suc n) _ → R.refl })
  pw-degree (suc n) = D1.degree-* Dp (pw-degree n)

  bounded : ∀ {n x δ} → D1.Degree x δ → B n x → n ≤ δ
  bounded {n} {x} {δ} Dx (y , e) with D1.view y
  ... | D1.zero-poly z = ⊥-elim (D1.degree-nonzero Dx (X.≈-trans e (X.≈-trans (C.*-cong z C.refl) (C.zeroˡ (pp n)))))
  ... | D1.degree γ Dy = P.subst (n ≤_) (D1.degree-unique Dx′ Dx) (NP.≤-trans (NP.m≤m*n n (suc d)) (NP.m≤n+m _ γ))
    where
    Dx′ : D1.Degree x (γ + n * suc d)
    Dx′ = D1.degree-cong (X.≈-sym e) (D1.degree-* Dy (pw-degree n))

  module _ (decDiv : ∀ y → Dec (Div y)) where

    B-suc : ∀ {k x y z} → x C.≈ y C.* pp k → y C.≈ z C.* p → B (suc k) x
    B-suc {k} {x} {y} {z} e f = z , C.trans e (C.trans (C.*-cong f C.refl) (C.*-assoc z p (pp k)))

    go : ∀ {x δ} → D1.Degree x δ → ∀ fuel k → δ ≤ k + fuel → B k x → Σ ℕ (λ v → Ex v x)
    go {x} {δ} Dx fuel k le bk@(y , e) with decDiv y
    ... | no ¬div = k , y , e , ¬div
    go {x} {δ} Dx zero k le (y , e) | yes (z , f) =
      ⊥-elim (NP.<-irrefl P.refl (NP.≤-trans (NP.≤-trans (bounded Dx (B-suc {k} {x} {y} {z} e f)) le) (NP.≤-reflexive (NP.+-identityʳ k))))
    go {x} {δ} Dx (suc fuel) k le (y , e) | yes (z , f) =
      go Dx fuel (suc k) (NP.≤-trans le (NP.≤-reflexive (NP.+-suc k fuel))) (B-suc {k} {x} {y} {z} e f)

    valuation : ∀ {x δ} → D1.Degree x δ → Σ ℕ (λ v → Ex v x)
    valuation {x} {δ} Dx = go Dx δ 0 (NP.≤-reflexive P.refl) (x , C.sym (C.*-identityʳ x))
