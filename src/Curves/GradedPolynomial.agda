{-# OPTIONS --safe --without-K #-}
-- ℤ-gradings of commutative rings, and their extension to polynomial rings.
--
-- A grading predicate on a commutative ring S is a family Hom k ⊆ S (k ∈ ℤ, "homogeneous of degree k") that
-- respects ≈, contains 0, is closed under sums and negatives, contains 1 in degree 0 and satisfies Hom k · Hom l ⊆ Hom (k + l)
-- (`Grading`).  The trivial grading of a ring with decidable degree is concentrated in degree 0 (`trivial`).
-- If X is given the weight w, then p = Σ pᵢ Xⁱ is homogeneous of degree k when each pᵢ is homogeneous of degree
-- k − w·i (`Lift.HomX`); this is again a grading of S[X] (`Lift.grading`).  Iterating gives the gradings of
-- F[u, v] by total degree (weights 1, 1) and of F[u, v][t] with t of weight −1; the elements of degree 0 of the
-- latter are the Σ c t^(i+j) uⁱ vʲ, which are the images of the Taylor substitution of `Curves.SuperellipticJet`.
--
-- Proof of the product rule: the coefficient (p·q)ₙ = Σ_{i≤n} pᵢ q_{n−i} (`Polynomial.CauchyProduct.coeff-*`) is
-- a sum of terms of degree (k − w·i) + (l − w·(n − i)) = (k + l) − w·n.
--
-- Reference: graded rings, N. Bourbaki, Algebra I, Chapter II, §11 and Chapter III, §2.3 (polynomial algebras
-- graded by weights); S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §2 (homogeneous polynomials).
open import Algebra.Bundles using (CommutativeRing)

module Curves.GradedPolynomial where

open import Level using (suc; _⊔_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _-_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base as ℕ using (ℕ; zero; _<_; _∸_; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
import Polynomial.ListRing as LR
import Polynomial.CauchyProduct as CP
import Polynomial.BoundedSum as BS

record Grading {c ℓ} (S : CommutativeRing c ℓ) : Set (c ⊔ suc ℓ) where
  open CommutativeRing S hiding (refl)
  open CommutativeRing S using () renaming (refl to ≈-refl)
  field
    Hom    : ℤ → Carrier → Set ℓ
    Hom-cong : ∀ {k a b} → a ≈ b → Hom k a → Hom k b
    Hom-0  : ∀ k → Hom k 0#
    Hom-+  : ∀ {k a b} → Hom k a → Hom k b → Hom k (a + b)
    Hom-neg : ∀ {k a} → Hom k a → Hom k (- a)
    Hom-*  : ∀ {k l a b} → Hom k a → Hom l b → Hom (k ℤ.+ l) (a * b)
    Hom-1  : Hom (+ 0) 1#

  Hom-deg : ∀ {k k′ a} → k ≡ k′ → Hom k a → Hom k′ a
  Hom-deg refl h = h

-- Everything in degree 0.
trivial : ∀ {c ℓ} (S : CommutativeRing c ℓ) → Grading S
trivial S = record
  { Hom = λ k a → ¬ k ≡ + 0 → a ≈ 0#
  ; Hom-cong = λ e h k≠ → trans (sym e) (h k≠)
  ; Hom-0 = λ _ _ → refl′
  ; Hom-+ = λ ha hb k≠ → trans (+-cong (ha k≠) (hb k≠)) (+-identityʳ 0#)
  ; Hom-neg = λ ha k≠ → trans (-‿cong (ha k≠)) (-0#≈0#)
  ; Hom-* = mul
  ; Hom-1 = λ k≠ → Data.Empty.⊥-elim (k≠ refl) }
  where
  open CommutativeRing S renaming (refl to refl′)
  open import Algebra.Properties.Ring ring using (-0#≈0#)
  import Data.Empty
  mul : ∀ {k l a b} → (¬ k ≡ + 0 → a ≈ 0#) → (¬ l ≡ + 0 → b ≈ 0#) → ¬ k ℤ.+ l ≡ + 0 → a * b ≈ 0#
  mul {k} {l} {a} {b} ha hb kl≠ with k ℤP.≟ + 0
  ... | no k≠ = trans (*-cong (ha k≠) refl′) (zeroˡ b)
  ... | yes refl = trans (*-cong refl′ (hb (λ l≡ → kl≠ (P.trans (ℤP.+-identityˡ l) l≡)))) (zeroʳ a)

module Lift {c ℓ} (S : CommutativeRing c ℓ) (G : Grading S) (w : ℤ) where
  open CommutativeRing S using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; sym; trans)
  open Grading G
  open LR S using (Poly; coeff; coeff-+; coeff-neg; at; _+ₚ_; _*ₚ_; -ₚ_; polyRing)
  open CP S using (coeff-*)
  open BS S using (sumN)

  -- p is homogeneous of degree k: the coefficient of Xⁱ has degree k − w·i.
  record HomX (k : ℤ) (p : Poly) : Set ℓ where
    constructor homX
    field coeff-hom : ∀ i → Hom (k - w ℤ.* + i) (coeff p i)
  open HomX public

  private
    shift : ∀ k i → (k - w) - w ℤ.* + i ≡ k - w ℤ.* + ℕ.suc i
    shift k i = P.trans (lemma k w (+ i)) (P.cong (λ z → k - w ℤ.* z) (P.sym (ℤP.pos-+ 1 i)))
      where
      lemma : ∀ k w j → (k - w) - w ℤ.* j ≡ k - w ℤ.* (+ 1 ℤ.+ j)
      lemma = solve-∀

    split : ∀ k l n d → d ℕ.≤ n → (k - w ℤ.* + d) ℤ.+ (l - w ℤ.* + (n ∸ d)) ≡ (k ℤ.+ l) - w ℤ.* + n
    split k l n d le = P.trans (lemma k l w (+ d) (+ (n ∸ d)))
      (P.cong (λ z → (k ℤ.+ l) - w ℤ.* z) (P.trans (P.sym (ℤP.pos-+ d (n ∸ d))) (P.cong +_ (NP.m+[n∸m]≡n le))))
      where
      lemma : ∀ k l w d e → (k - w ℤ.* d) ℤ.+ (l - w ℤ.* e) ≡ (k ℤ.+ l) - w ℤ.* (d ℤ.+ e)
      lemma = solve-∀

    zero-deg : ∀ k → k - w ℤ.* + 0 ≡ k
    zero-deg k = P.trans (P.cong (k -_) (ℤP.*-zeroʳ w)) (ℤP.+-identityʳ k)

  HomX-cong : ∀ {k p q} → LR._≈ₚ_ S p q → HomX k p → HomX k q
  HomX-cong e h = homX λ i → Hom-cong (at e i) (coeff-hom h i)

  HomX-[] : ∀ k → HomX k []
  HomX-[] k = homX λ i → Hom-0 _

  HomX-∷ : ∀ {k a p} → Hom k a → HomX (k - w) p → HomX k (a ∷ p)
  HomX-∷ {k} ha hp = homX λ where
    zero → Hom-deg (P.sym (zero-deg k)) ha
    (ℕ.suc i) → Hom-deg (shift k i) (coeff-hom hp i)

  HomX-+ : ∀ {k p q} → HomX k p → HomX k q → HomX k (p +ₚ q)
  HomX-+ {p = p} {q} hp hq = homX λ i → Hom-cong (sym (coeff-+ p q i)) (Hom-+ (coeff-hom hp i) (coeff-hom hq i))

  HomX-neg : ∀ {k p} → HomX k p → HomX k (-ₚ p)
  HomX-neg {p = p} hp = homX λ i → Hom-cong (sym (coeff-neg p i)) (Hom-neg (coeff-hom hp i))

  private
    Hom-sumN : ∀ {k} n (f : ℕ → Carrier) → (∀ d → d < n → Hom k (f d)) → Hom k (sumN n f)
    Hom-sumN zero f h = Hom-0 _
    Hom-sumN (ℕ.suc n) f h = Hom-+ (Hom-sumN n f (λ d lt → h d (NP.m<n⇒m<1+n lt))) (h n NP.≤-refl)

  HomX-* : ∀ {k l p q} → HomX k p → HomX l q → HomX (k ℤ.+ l) (p *ₚ q)
  HomX-* {k} {l} {p} {q} hp hq = homX λ n → Hom-cong (sym (coeff-* p q n))
    (Hom-sumN (ℕ.suc n) _ (λ d lt → Hom-deg (split k l n d (NP.≤-pred lt)) (Hom-* (coeff-hom hp d) (coeff-hom hq (n ∸ d)))))

  HomX-1 : HomX (+ 0) (1# ∷ [])
  HomX-1 = HomX-∷ {+ 0} {1#} {[]} Hom-1 (HomX-[] (+ 0 - w))

  grading : Grading (polyRing)
  grading = record
    { Hom = HomX ; Hom-cong = λ {k} {p} {q} → HomX-cong {k} {p} {q} ; Hom-0 = HomX-[]
    ; Hom-+ = λ {k} {p} {q} → HomX-+ {k} {p} {q} ; Hom-neg = λ {k} {p} → HomX-neg {k} {p} ; Hom-* = λ {k} {l} {p} {q} → HomX-* {k} {l} {p} {q} ; Hom-1 = HomX-1 }

-- A predicate closed under the ring operations gives a subring (`Subring.ring0`); its equality is that of S on the
-- underlying elements, so the inclusion is an injective ring map and the ring laws transfer
-- (`Algebra.Morphism.RingMonomorphism`).  The predicate need not respect ≈; this allows the degree-0 elements of
-- F[u, v][t] inside the truncation F[u, v][t]/(tˢ), whose equality ignores high coefficients.
-- (`Algebra.SubcommutativeRing` of agda-module-theory is the same construction; agda-curves does not depend on it.)
module Subring {c ℓ p} (S : CommutativeRing c ℓ) (H : CommutativeRing.Carrier S → Set p)
  (H-0 : H (CommutativeRing.0# S)) (H-1 : H (CommutativeRing.1# S))
  (H-+ : ∀ {a b} → H a → H b → H (CommutativeRing._+_ S a b))
  (H-* : ∀ {a b} → H a → H b → H (CommutativeRing._*_ S a b))
  (H-neg : ∀ {a} → H a → H (CommutativeRing.-_ S a)) where
  open CommutativeRing S hiding (refl; ring)
  open CommutativeRing S using () renaming (refl to ≈-refl)
  open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
  open import Algebra.Bundles using (RawRing)
  open import Algebra.Morphism.Structures using (IsRingMonomorphism)
  import Algebra.Morphism.RingMonomorphism as Mono

  El : Set _
  El = Σ Carrier H

  raw : RawRing _ _
  raw = record
    { Carrier = El ; _≈_ = λ x y → proj₁ x ≈ proj₁ y
    ; _+_ = λ x y → proj₁ x + proj₁ y , H-+ (proj₂ x) (proj₂ y)
    ; _*_ = λ x y → proj₁ x * proj₁ y , H-* (proj₂ x) (proj₂ y)
    ; -_ = λ x → - proj₁ x , H-neg (proj₂ x)
    ; 0# = 0# , H-0 ; 1# = 1# , H-1 }

  mono : IsRingMonomorphism raw (CommutativeRing.rawRing S) proj₁
  mono = record
    { isRingHomomorphism = record
      { isSemiringHomomorphism = record
        { isNearSemiringHomomorphism = record
          { +-isMonoidHomomorphism = record
            { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = λ e → e } ; homo = λ _ _ → ≈-refl }
            ; ε-homo = ≈-refl }
          ; *-homo = λ _ _ → ≈-refl }
        ; 1#-homo = ≈-refl }
      ; -‿homo = λ _ → ≈-refl }
    ; injective = λ e → e }

  ring0 : CommutativeRing _ _
  ring0 = record { isCommutativeRing = Mono.isCommutativeRing mono isCommutativeRing }

-- The elements of degree 0 of a graded ring.
module Degree0 {c ℓ} (S : CommutativeRing c ℓ) (G : Grading S) where
  open Grading G
  open Subring S (Hom (+ 0)) (Hom-0 _) Hom-1 Hom-+ Hom-* Hom-neg public
