{-# OPTIONS --safe --without-K #-}
-- The p-adic valuation of a factored polynomial counts the factors divisible by p.
--
-- Setting. A = Fin (suc n) a finite field, F = A[X], p a monic prime with the Euclid property
-- (`Curves.PlaceValuation`), and f ≈ c·q₁⋯q_r with c ≠ 0 and monic primes qᵢ (`Curves.PrimeFactorList`).
-- Result (`factored-valuation`). v_p(c·q₁⋯q_r) = #{i : p ∣ qᵢ} (`Curves.PrimeFactorCount.count`).
-- Proof. A monic prime q has v_p(q) = 1 if p ∣ q (the cofactor has degree 0 because q is irreducible) and
-- v_p(q) = 0 otherwise; c has v_p(c) = 0; exact valuations add (`Curves.PlaceValuation.Ex-*`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. II, §5 (valuations in a factorial ring).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
open import Data.Product.Base using (∃)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Curves.DecDomain using (DecDomain)
import Algebra.Polynomial.Base
module Curves.PrimeFactorValuation {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (Dom : DecDomain (Algebra.Polynomial.Base.polyRing isField))
  where

open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.DegreeBound isField as DB
open DB.Decidable _≟_ using (module Field)
open Field inverse using (integral)
open PD.Domain integral using (degree-*)
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
import Curves.IrreduciblePrime isField _≟_ inverse as IP
open import Curves.PrimeFactorList isField inverse nontrivial using (MonicPrime; poly; deg; degree; irr; positive; prod)
open import Curves.PrimeFactorCount isField inverse nontrivial using (count; [_∣_]; ind)
open import Algebra.Bundles using (CommutativeRing)
private module PR = CommutativeRing polyRing
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)

module _ (P : MonicPrime) where

  private
    p = poly P
    dp = deg P
    Dp = degree P
    1≤dp = positive P
    p≉0 : ¬ p PR.≈ PR.0#
    p≉0 = PD.degree-nonzero Dp

  open import Curves.PlaceValuation polyRing Dom p p≉0 using (Div; Ex; pp)
  import Curves.PlaceValuation polyRing Dom p p≉0 as PV

  private
    -- A multiple of p has degree ≥ deg p.
    div-degree : ∀ {y e} → PD.Degree y e → Div y → dp ≤ e
    div-degree {y} {e} Dy (z , yz) with PD.view z
    ... | PD.zero-poly zz = ⊥-elim (PD.degree-nonzero Dy (PR.trans yz (PR.trans (PR.*-congʳ zz) (PR.zeroˡ p))))
    ... | PD.degree k Dz _ = subst (dp ≤_) (PD.degree-unique (PD.degree-cong (PR.sym yz) (degree-* Dz Dp)) Dy)
            (NP.m≤n+m dp k)

    -- Elements of degree 0 have valuation 0.
    Ex-unit : ∀ {y} → PD.Degree y 0 → Ex 0 y
    Ex-unit Dy = _ , PR.sym (PR.*-identityʳ _) , λ dv → NP.<-irrefl refl (NP.≤-trans 1≤dp (div-degree Dy dv))

    ∣⇒Div : ∀ {x} → p ∣ x → Div x
    ∣⇒Div (divides q e) = q , e

    Div⇒∣ : ∀ {x} → Div x → p ∣ x
    Div⇒∣ (q , e) = divides q e

  module _ (euclid : ∀ x y → Div (PR._*_ x y) → Div x ⊎ Div y) where

    private
      -- v_p(q) for a monic prime q.
      Ex-yes : ∀ q → p ∣ poly q → Ex 1 (poly q)
      Ex-yes q (divides k e) with PD.view k
      ... | PD.zero-poly z = ⊥-elim (PD.degree-nonzero (degree q) (PR.trans e (PR.trans (PR.*-congʳ z) (PR.zeroˡ p))))
      ... | PD.degree j Dk _ = k , PR.trans e (PR.*-congˡ {k} (PR.sym (PR.*-identityʳ p))) , λ dv →
            NP.<-irrefl refl (NP.≤-trans 1≤dp (subst (dp ≤_) j0 (div-degree Dk dv)))
        where
        dj : j ℕ.+ dp ≡ deg q
        dj = PD.degree-unique (PD.degree-cong (PR.sym e) (degree-* Dk Dp)) (degree q)
        -- p ∣ q and q irreducible: deg p ≥ deg q, so j = 0.
        j0 : j ≡ 0
        j0 = NP.n≤0⇒n≡0 (NP.+-cancelʳ-≤ dp j 0 (subst (ℕ._≤ 0 ℕ.+ dp) (sym dj) (irr q p dp (divides k e) Dp 1≤dp)))

      Ex-no : ∀ q → ¬ p ∣ poly q → Ex 0 (poly q)
      Ex-no q n = poly q , PR.sym (PR.*-identityʳ (poly q)) , λ dv → n (Div⇒∣ dv)

      Ex-one : ∀ q {k y} (dec : Dec (p ∣ poly q)) → Ex k y → Ex (ind dec ℕ.+ k) (poly q *ₚ y)
      Ex-one q {k} (yes d) e = PV.Ex-* euclid {1} {k} (Ex-yes q d) e
      Ex-one q {k} (no d) e = PV.Ex-* euclid {0} {k} (Ex-no q d) e

      Ex-count : ∀ qs → Ex (count P qs) (prod qs)
      Ex-count [] = Ex-unit (PD.degree-at nontrivial (λ { (suc k) _ → refl }))
      Ex-count (q ∷ qs) = Ex-one q (PDiv.dec∣ p (poly q) p≉0) (Ex-count qs)

    -- v_p(c·q₁⋯q_r) = #{i : p ∣ qᵢ}.
    factored-valuation : ∀ c → c ≢ 𝟘 → ∀ qs → Ex (count P qs) (const c *ₚ prod qs)
    factored-valuation c c≢0 qs = PV.Ex-* euclid {0} {count P qs} {const c} {prod qs} (Ex-unit {const c} (PD.degree-at c≢0 (λ { (suc k) _ → refl }))) (Ex-count qs)
