{-# OPTIONS --safe --without-K #-}
-- Divisibility of polynomials over a finite (or any discrete) field is decidable.
--
-- Setting. A is a field with decidable equality (propositional equality on A), F = A[X] is `Polynomial.ListRing`.
-- Result (`dec∣`). For b ≠ 0 and every a, either b ∣ a or not b ∣ a.
-- Proof. Divide a = q·b + r with length r = deg b (`Algebra.Polynomial.Euclid.divide`). If r = 0 then b ∣ a. If b ∣ a = k·b,
-- then r = (k − q)·b; for k − q ≠ 0 this has degree ≥ deg b, contradicting length r = deg b, so r = 0 (the remainder is
-- unique). Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1, Theorem 1.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Curves.PolynomialDivision {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.Euclid isField _≟_ inverse as E
import LinearAlgebra.FieldIntegral isField inverse as FI
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
open import Data.Nat.Base as ℕ using (ℕ; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
private module PDD = PD.Domain FI.integral
private module F = CommutativeRing Ring

-- Coefficients beyond the length vanish.
coeff-length : ∀ q k → length q ≤ k → coeff q k ≡ 𝟘
coeff-length [] k _ = refl
coeff-length (x ∷ q) (ℕ.suc k) (s≤s l) = coeff-length q k l

r-equation : ∀ a b q r k → a ≈ₚ q *ₚ b +ₚ r → a ≈ₚ k *ₚ b → r ≈ₚ (k +ₚ (-ₚ q)) *ₚ b
r-equation a b q r k eq ek = begin
  r                                 ≈⟨ P.solve 3 (λ q b r → r P.:= (q P.:* b P.:+ r) P.:+ (P.:- (q P.:* b))) ≈-refl q b r ⟩
  (q *ₚ b +ₚ r) +ₚ (-ₚ (q *ₚ b))   ≈⟨ +-cong (≈-sym eq) ≈-refl ⟩
  a +ₚ (-ₚ (q *ₚ b))               ≈⟨ +-cong ek ≈-refl ⟩
  k *ₚ b +ₚ (-ₚ (q *ₚ b))          ≈⟨ P.solve 3 (λ k q b → k P.:* b P.:+ (P.:- (q P.:* b)) P.:= (k P.:+ (P.:- q)) P.:* b) ≈-refl k q b ⟩
  (k +ₚ (-ₚ q)) *ₚ b               ∎

-- A remainder shorter than a nonzero divisor is zero when the divisor divides the dividend.
remainder-zero : ∀ a b q r {d} → PD.Degree b d → a ≈ₚ q *ₚ b +ₚ r → length r ≡ d → b ∣ a → r ≈ₚ []
remainder-zero a b q r {d} D eq len (divides k ek) with PD.view (k +ₚ (-ₚ q))
... | PD.zero-poly z = ≈-trans r-eq (≈-trans (*-cong z ≈-refl) ≈-refl)
  where
  r-eq : r ≈ₚ (k +ₚ (-ₚ q)) *ₚ b
  r-eq = r-equation a b q r k eq ek
... | PD.degree e H _ = ⊥-elim (PD.leading Hb (trans (sym (at (r-equation a b q r k eq ek) (e + d)))
    (coeff-length r (e + d) (NP.≤-trans (NP.≤-reflexive len) (NP.m≤n+m d e)))))
  where Hb = PDD.degree-* H D

dec∣ : ∀ b a → ¬ (b ≈ₚ []) → Dec (b ∣ a)
dec∣ b a nb with PD.view b
... | PD.zero-poly z = ⊥-elim (nb z)
... | PD.degree d D _ = go (E.divide a b D) 
  where
  go : E.Division a b d → Dec (b ∣ a)
  go Dv with PD._≈?_ (E.Division.remainder Dv) []
  ... | yes z = yes (divides (E.Division.quotient Dv) (≈-trans (E.Division.equation Dv) (≈-trans (+-cong ≈-refl z) (+-identityʳₚ _))))
  ... | no nz = no λ dv → nz (remainder-zero a b (E.Division.quotient Dv) (E.Division.remainder Dv) D (E.Division.equation Dv) (E.Division.short Dv) dv)
