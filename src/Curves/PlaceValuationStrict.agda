{-# OPTIONS --safe --without-K #-}
-- Exact valuations at a prime element are unique and satisfy the strict triangle law.
--
-- Setting as in `Curves.PlaceValuation`: C a decidable integral domain, p ≉ 0 prime (p ∣ xy ⇒ p ∣ x or p ∣ y), and
-- Ex v x : x = y·pᵛ with p ∤ y.
-- Results.
--   `Ex-nonzero`  Ex v x ⇒ x ≉ 0.
--   `Ex-unique`   Ex u x and Ex v x ⇒ u = v.
--   `Ex-+`        Ex u x, Ex v y and u < v ⇒ Ex u (x + y).
--   `B-Ex`        pⁿ ∣ x and Ex e x ⇒ n ≤ e.
-- Together with `Curves.PlaceValuation.Ex-*` these are the axioms of a discrete valuation v_p on the nonzero elements
-- (v_p(xy) = v_p x + v_p y; v_p x < v_p y ⇒ v_p(x + y) = v_p x).
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Definition 1.1.9 and Lemma 1.1.11.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
open import Relation.Nullary using (¬_)
module Curves.PlaceValuationStrict {c ℓ} (C : CommutativeRing c ℓ) (Dom : DecDomain C)
  (p : CommutativeRing.Carrier C) (p≉0 : ¬ CommutativeRing._≈_ C p (CommutativeRing.0# C))
  where

open CommutativeRing C hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver C using (solve; _:=_; _:+_; _:*_; :-_)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Curves.NormMatrix C using (pw-+)
open import Curves.PlaceValuation C Dom p p≉0

-- Exponents are explicit: they occur in Ex only under pp, which does not determine them.
Ex→B : ∀ v {x} → Ex v x → B v x
Ex→B v (a , ex , _) = a , ex

open DecDomain Dom
import Relation.Binary.PropositionalEquality as Eq

module _ (euclid : ∀ x y → Div (x * y) → Div x ⊎ Div y) where

  Ex-*′ : ∀ u v {x y} → Ex u x → Ex v y → Ex (u ℕ.+ v) (x * y)
  Ex-*′ u v = Ex-* euclid {u} {v}

  Ex-nonzero : ∀ v {x} → Ex v x → ¬ x ≈ 0#
  Ex-nonzero v {x} (a , ex , na) x≈0 = integral a≉0 (pp-nonzero euclid v) (trans (sym ex) x≈0)
    where
    a≉0 : ¬ a ≈ 0#
    a≉0 a≈0 = na (0# , trans a≈0 (sym (zeroˡ p)))

  Ex-unique : ∀ u v {x} → Ex u x → Ex v x → u Eq.≡ v
  Ex-unique u v {x} eu ev with ℕP.<-cmp u v
  ... | tri< u<v _ _ = ⊥-elim (Ex-notB euclid {u} eu (B-≤ euclid {suc u} {v} u<v (Ex→B v ev)))
  ... | tri≈ _ e _ = e
  ... | tri> _ _ v<u = ⊥-elim (Ex-notB euclid {v} ev (B-≤ euclid {suc v} {u} v<u (Ex→B u eu)))

  -- If pⁿ ∣ x and x has valuation e then n ≤ e.
  B-Ex : ∀ n e {x} → B n x → Ex e x → n ℕ.≤ e
  B-Ex n e b ex with ℕP.≤-<-connex n e
  ... | inj₁ n≤e = n≤e
  ... | inj₂ e<n = ⊥-elim (Ex-notB euclid {e} ex (B-≤ euclid {suc e} {n} e<n b))

  Ex-+ : ∀ u v {x y} → Ex u x → Ex v y → u < v → Ex u (x + y)
  Ex-+ u v {x} {y} (a , ex , na) (b , ey , nb) u<v = a + b * pp (suc k) , e , nd
    where
    k : ℕ
    k = proj₁ (ℕP.m≤n⇒∃[o]m+o≡n u<v)
    v≡ : suc u ℕ.+ k Eq.≡ v
    v≡ = proj₂ (ℕP.m≤n⇒∃[o]m+o≡n u<v)
    pv : pp v ≈ pp (suc k) * pp u
    pv = trans (reflexive (Eq.cong pp (Eq.trans (Eq.sym v≡) (Eq.trans (Eq.cong suc (ℕP.+-comm u k)) Eq.refl))))
               (pw-+ p (suc k) u)
    e : x + y ≈ (a + b * pp (suc k)) * pp u
    e = begin
      x + y                             ≈⟨ +-cong ex (trans ey (*-congˡ pv)) ⟩
      a * pp u + b * (pp (suc k) * pp u) ≈⟨ solve 4 (λ a′ b′ s t → a′ :* t :+ b′ :* (s :* t) := (a′ :+ b′ :* s) :* t)
                                              refl a b (pp (suc k)) (pp u) ⟩
      (a + b * pp (suc k)) * pp u        ∎
    nd : ¬ Div (a + b * pp (suc k))
    nd (z , h) = na (z + - (b * pp k) , (begin
      a                                  ≈⟨ solve 2 (λ a′ s → a′ := (a′ :+ s) :+ :- s) refl a (b * pp (suc k)) ⟩
      (a + b * pp (suc k)) + - (b * pp (suc k)) ≈⟨ +-cong h (-‿cong (solve 3 (λ b′ p′ t → b′ :* (p′ :* t) := (b′ :* t) :* p′)
                                                                       refl b p (pp k))) ⟩
      z * p + - (b * pp k * p)           ≈⟨ solve 3 (λ z′ w p′ → z′ :* p′ :+ :- (w :* p′) := (z′ :+ :- w) :* p′) refl z (b * pp k) p ⟩
      (z + - (b * pp k)) * p             ∎))
