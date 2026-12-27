{-# OPTIONS --safe --without-K #-}
-- Degrees and zero divisors of polynomials over a decidable integral domain, with setoid equality.
--
-- Setting. R is a commutative ring with decidable `a ≈ 0` and no zero divisors. R[X] is `Polynomial.ListRing R`.
-- `Degree p d`: coefficient d of p is not ≈ 0 and all higher coefficients are ≈ 0.
-- Results.
--   degree-unique, degree-cong   the degree is unique and invariant under ≈ₚ
--   view                         every p is ≈ₚ [] or has a degree
--   lead-*, degree-*             Degree p d → Degree q e → coeff (p *ₚ q) (d + e) ≈ coeff p d * coeff q e and
--                                Degree (p *ₚ q) (d + e)
--   decZero, integral            R[X] is again a decidable integral domain, so the construction can be iterated
--                                (R[X][Y]).
-- This is the setoid version of `Algebra.Polynomial.Degree`, which is stated for propositional equality and so does
-- not apply to R[X][Y]. Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1
-- (degree of a product over an integral domain).
open import Level using (_⊔_)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Curves.DecDomain using (DecDomain)
module Curves.PolynomialDegree {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open DecDomain Dom
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
import Polynomial.ListRing R as P
open P using (Poly; coeff; coeffs; at; _≈ₚ_; _+ₚ_; _*ₚ_; _·_)
open CommutativeRing R using (_≈_; _*_; 0#; refl; sym; trans; +-identityˡ; +-cong; *-cong; zeroʳ)

private
  _⊕_ = CommutativeRing._+_ R

Zero : Poly → Set ℓ
Zero p = p ≈ₚ []

-- Every coefficient above d vanishes.
Bound : Poly → ℕ → Set ℓ
Bound p d = ∀ n → d < n → coeff p n ≈ 0#

record Degree (p : Poly) (d : ℕ) : Set ℓ where
  constructor degree-at
  field
    leading : ¬ (coeff p d ≈ 0#)
    above : Bound p d
open Degree public

degree-cong : ∀ {p q d} → p ≈ₚ q → Degree p d → Degree q d
degree-cong {d = d} e D = degree-at (λ z → leading D (trans (at e d) z)) (λ n lt → trans (sym (at e n)) (above D n lt))

degree-nonzero : ∀ {p d} → Degree p d → ¬ Zero p
degree-nonzero {d = d} D z = leading D (at z d)

degree-unique : ∀ {p d e} → Degree p d → Degree p e → d ≡ e
degree-unique {d = d} {e} D E with ℕP.<-cmp d e
... | tri< lt _ _ = ⊥-elim (leading E (above D e lt))
... | tri≈ _ eq _ = eq
... | tri> _ _ gt = ⊥-elim (leading D (above E d gt))

shift : ∀ {a p d} → Degree p d → Degree (a ∷ p) (suc d)
shift D = degree-at (leading D) λ { (suc n) (s≤s lt) → above D n lt }

unshift : ∀ {a p d} → Degree (a ∷ p) (suc d) → Degree p d
unshift D = degree-at (leading D) λ n lt → above D (suc n) (s≤s lt)

bound-tail : ∀ {a p d} → Bound (a ∷ p) (suc d) → Bound p d
bound-tail b n lt = b (suc n) (s≤s lt)

bound-const : ∀ {a p} → Bound (a ∷ p) 0 → Zero p
bound-const b = coeffs λ n → b (suc n) (s≤s z≤n)

------------------------------------------------------------------------
-- Zero or a degree.

data View (p : Poly) : Set (c ⊔ ℓ) where
  zero-poly : Zero p → View p
  degree : ∀ d → Degree p d → View p

view : ∀ p → View p
view [] = zero-poly P.≈-refl
view (a ∷ p) with view p
... | degree d D = degree (suc d) (shift D)
... | zero-poly z with dec a
...   | yes a≈0 = zero-poly (coeffs λ { zero → a≈0 ; (suc n) → at z n })
...   | no a≉0 = degree 0 (degree-at a≉0 λ { (suc n) _ → at z n })

------------------------------------------------------------------------
-- Products.

private
  *0 : ∀ {x} a → x ≈ 0# → a * x ≈ 0#
  *0 a x0 = trans (*-cong refl x0) (zeroʳ a)

  -- (a ∷ p)·q = a·q when p = 0.
  cons-zero : ∀ a p q → Zero p → (a ∷ p) *ₚ q ≈ₚ a · q
  cons-zero a p q z = coeffs λ n → trans (P.coeff-*-cons a p q n) (trans (+-cong refl (zero-tail n)) (trans (≡-id n) (sym (P.coeff-· a q n))))
    where
    zero-tail : ∀ n → coeff (0# ∷ p *ₚ q) n ≈ 0#
    zero-tail zero = refl
    zero-tail (suc n) = at (P.zero-* q z) n
    ≡-id : ∀ n → (a * coeff q n) ⊕ 0# ≈ a * coeff q n
    ≡-id n = CommutativeRing.+-identityʳ R _

above-* : ∀ p q {d e} → Bound p d → Bound q e → Bound (p *ₚ q) (d + e)
above-* [] q bp bq n lt = refl
above-* (a ∷ p) q {zero} {e} bp bq n lt =
  trans (at (cons-zero a p q (bound-const bp)) n) (trans (P.coeff-· a q n) (*0 a (bq n lt)))
above-* (a ∷ p) q {suc d} {e} bp bq zero ()
above-* (a ∷ p) q {suc d} {e} bp bq (suc m) (s≤s lt) =
  trans (P.coeff-*-cons a p q (suc m))
    (trans (+-cong (*0 a (bq (suc m) (s≤s (ℕP.≤-trans (ℕP.m≤n+m e d) (ℕP.<⇒≤ lt)))))
                   (above-* p q (bound-tail bp) bq m lt))
           (+-identityˡ 0#))

lead-* : ∀ {p q d e} → Degree p d → Degree q e → coeff (p *ₚ q) (d + e) ≈ coeff p d * coeff q e
lead-* {[]} D E = ⊥-elim (leading D refl)
lead-* {a ∷ p} {q} {zero} {e} D E =
  trans (at (cons-zero a p q (bound-const (above D))) e) (P.coeff-· a q e)
lead-* {a ∷ p} {q} {suc d} {e} D E =
  trans (P.coeff-*-cons a p q (suc (d + e)))
    (trans (+-cong (*0 a (above E (suc (d + e)) (s≤s (ℕP.m≤n+m e d)))) (lead-* (unshift D) E))
           (+-identityˡ _))

degree-* : ∀ {p q d e} → Degree p d → Degree q e → Degree (p *ₚ q) (d + e)
degree-* {p} {q} D E = degree-at
  (λ z → integral (leading D) (leading E) (trans (sym (lead-* D E)) z))
  (above-* p q (above D) (above E))

------------------------------------------------------------------------
-- R[X] is again a decidable integral domain.

decZero : ∀ p → Dec (Zero p)
decZero p with view p
... | zero-poly z = yes z
... | degree d D = no (degree-nonzero D)

integralₚ : ∀ {p q} → ¬ Zero p → ¬ Zero q → ¬ Zero (p *ₚ q)
integralₚ {p} {q} np nq z with view p | view q
... | zero-poly zp | _ = np zp
... | degree _ _ | zero-poly zq = nq zq
... | degree _ D | degree _ E = degree-nonzero (degree-* D E) z

zero-product : ∀ p q → Zero (p *ₚ q) → Zero p ⊎ Zero q
zero-product p q z with decZero p | decZero q
... | yes zp | _ = inj₁ zp
... | no _ | yes zq = inj₂ zq
... | no np | no nq = ⊥-elim (integralₚ np nq z)

-- The iteration step: R[X] is again a decidable integral domain.
polyDomain : DecDomain P.polyRing
polyDomain = record { dec = decZero ; integral = integralₚ }
