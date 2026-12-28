{-# OPTIONS --safe --without-K #-}
-- The Stepanov auxiliary polynomial for y^m = f(x) in the form Σ_i U_i(X, X^q) f^(n_i).
--
-- Setting. As in `Curves.StepanovEvaluationMany`: F = Fin q, q = N + 1. For a grid g : Fin L → Fin K → F let
-- `rows g` ∈ F[X][Y] be the polynomial in Y whose coefficient of Y^l is Σ_{j<K} g l j X^j (a list of lists).
--
-- Results.
--   `Wn≈subst`  Wn f e g = rows g (X, X^q) · f^e, the substitution `Polynomial.XqDigits.subst q`.
--   `frob`      f^q = f(X^q) as `subst q (lift f)`, from `Algebra.Polynomial.HasseFrobenius.frobenius-poly` and a^q = a.
--
-- Proof. Horner's rule for a table: `tabulate h = Σ_j h j X^j` in F[X] and `subst q (tabulate P) = Σ_l P l X^(l q)`
-- in F[X], by induction on the length, using that multiplication by a polynomial commutes with finite sums.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovSubstitutionMany {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)}
  {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Algebra.Polynomial.DegreeBound isField using (Below)
import Algebra.Polynomial.HasseClearing isField as HC
import Algebra.Polynomial.HasseFrobenius isField as HF
open import Polynomial.ListRing Ring using (X-shift; cons-decompose)
open import Polynomial.ListTaylor Ring using (pow; compose)
import Polynomial.XqDigits Ring as D
import Curves.StepanovEvaluationMany {N} isField inverse nontrivial as SE
import Curves.TabulatePolynomial (CommutativeRing.+-monoid Ring) as TF
open import Data.Nat.Base as ℕ using (_*_)
open import Data.Fin.Base as Fin using (toℕ)
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Properties.Monoid.Sum (CommutativeRing.+-monoid polyRing) using () renaming (sum to sumP)
import Curves.FinSumHom (CommutativeRing.+-monoid polyRing) as SP
open SP.Into (CommutativeRing.+-monoid polyRing) using () renaming (sum-hom to sumP-hom)
private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing

q : ℕ
q = SE.q

------------------------------------------------------------------------
-- Frobenius for polynomials in the form f^q = f(X^q).

pow-X-Xq : ∀ n → pow X n ≈ₚ D.Xq n
pow-X-Xq ℕ.zero = ≈-refl
pow-X-Xq (suc n) = ≈-trans (X-shift (pow X n)) (cons-cong F.refl (pow-X-Xq n))

compose-subst : ∀ n f {g} → g ≈ₚ D.Xq n → compose f g ≈ₚ D.subst n (D.lift f)
compose-subst n [] ge = ≈-refl
compose-subst n (a ∷ p) ge = +-cong {const a} {const a} ≈-refl (*-cong ge (compose-subst n p ge))

frob : ∀ f → pow f q ≈ₚ D.subst q (D.lift f)
frob f = ≈-trans (HF.frobenius-poly SE.van SE.fermat f) (compose-subst q f (pow-X-Xq q))

------------------------------------------------------------------------
-- Finite sums commute with multiplication.

mul-sum : ∀ p {n} (g : Fin.Fin n → Poly) → p *ₚ sumP g ≈ₚ sumP (λ i → p *ₚ g i)
mul-sum p g = sumP-hom (p *ₚ_) (*-zeroʳ p) (*-distribˡ p) g

sum-mul : ∀ r {n} (g : Fin.Fin n → Poly) → sumP g *ₚ r ≈ₚ sumP (λ i → g i *ₚ r)
sum-mul r g = sumP-hom (_*ₚ r) (≈-refl {[]}) (λ x y → *-distribʳ x y r) g

------------------------------------------------------------------------
-- A table is a sum of monomials.

tab-row : ∀ {K} (h : Fin.Fin K → Fin.Fin q) → tabulate h ≈ₚ sumP (λ j → h j · pow X (toℕ j))
tab-row {ℕ.zero} h = ≈-refl
tab-row {suc K} h = ≈-trans (cons-decompose (h Fin.zero) (tabulate (h ∘ Fin.suc)))
  (+-cong (≈-sym (cons-cong (F.*-identityʳ (h Fin.zero)) ≈-refl))
    (≈-trans (*-congʳ X (tab-row (h ∘ Fin.suc)))
      (≈-trans (mul-sum X (λ j → h (Fin.suc j) · pow X (toℕ j)))
        (SP.sum-cong (λ j → *-· X (h (Fin.suc j)) (pow X (toℕ j)))))))

------------------------------------------------------------------------
-- Horner form: substituting Y ↦ X^q in a table of rows.

pow-X-mul : ∀ l → pow X (l * q) ≈ₚ pow (D.Xq q) l
pow-X-mul ℕ.zero = ≈-refl
pow-X-mul (suc l) = ≈-trans (HC.pow-+ X q (l * q))
  (*-cong (pow-X-Xq q) (pow-X-mul l))

swap : ∀ x a b → x *ₚ (a *ₚ b) ≈ₚ a *ₚ (x *ₚ b)
swap x a b = ≈-trans (≈-sym (*-assoc x a b)) (≈-trans (*-cong (*-comm x a) ≈-refl) (*-assoc a x b))

subst-tabulate : ∀ {L} (P : Fin.Fin L → Poly) →
  D.subst q (tabulate P) ≈ₚ sumP (λ l → P l *ₚ pow X (toℕ l * q))
subst-tabulate {ℕ.zero} P = ≈-refl
subst-tabulate {suc L} P = ≈-trans
  (+-cong ≈-refl (≈-trans (*-congʳ (D.Xq q) (subst-tabulate (P ∘ Fin.suc)))
    (≈-trans (mul-sum (D.Xq q) (λ l → P (Fin.suc l) *ₚ pow X (toℕ l * q)))
      (SP.sum-cong (λ l → swap (D.Xq q) (P (Fin.suc l)) (pow X (toℕ l * q)))))))
  (+-cong (≈-sym (*-identityʳ (P Fin.zero))) (SP.sum-cong (λ l → *-congʳ (P (Fin.suc l)) (≈-sym (pow-X-mul-suc l)))))
  where
  pow-X-mul-suc : ∀ l → pow X (toℕ (Fin.suc {L} l) * q) ≈ₚ D.Xq q *ₚ pow X (toℕ l * q)
  pow-X-mul-suc l = ≈-trans (HC.pow-+ X q (toℕ l * q)) (*-cong (pow-X-Xq q) ≈-refl)

------------------------------------------------------------------------------------------------------------------------------------------
-- Wn f e g = rows g (X, X^q) · f^e.

import Polynomial.ListRing Ring as LR

-- The Y-polynomial whose Y^l-coefficient is Σ_{j<K} g l j X^j.
rows : ∀ {L K} → (Fin.Fin L → Fin.Fin K → Fin.Fin q) → List Poly
rows g = tabulate (λ l → tabulate (g l))

Wn≈subst : ∀ f e {L K} (g : Fin.Fin L → Fin.Fin K → Fin.Fin q) →
  SE.Wn f e g ≈ₚ D.subst q (rows g) *ₚ pow f e
Wn≈subst f e {L} {K} g = ≈-trans (SP.sum-cong outer)
  (≈-trans (≈-sym (sum-mul (pow f e) (λ l → tabulate (g l) *ₚ pow X (toℕ l * q))))
    (*-congˡ (pow f e) (≈-sym (subst-tabulate (λ l → tabulate (g l))))))
  where
  outer : ∀ l → sumP (λ j → g l j · ((pow f e *ₚ pow X (toℕ j)) *ₚ pow X (toℕ l * q)))
                ≈ₚ (tabulate (g l) *ₚ pow X (toℕ l * q)) *ₚ pow f e
  outer l = ≈-trans (SP.sum-cong term)
    (≈-trans (≈-sym (sum-mul (pow f e) (λ j → g l j · (pow X (toℕ j) *ₚ pow X (toℕ l * q)))))
      (*-congˡ (pow f e) (≈-trans (SP.sum-cong (λ j → ≈-sym (LR.·-* (g l j) (pow X (toℕ j)) (pow X (toℕ l * q)))))
        (≈-trans (≈-sym (sum-mul (pow X (toℕ l * q)) (λ j → g l j · pow X (toℕ j))))
          (*-congˡ (pow X (toℕ l * q)) (≈-sym (tab-row (g l))))))))
    where
    term : ∀ j → g l j · ((pow f e *ₚ pow X (toℕ j)) *ₚ pow X (toℕ l * q))
                 ≈ₚ (g l j · (pow X (toℕ j) *ₚ pow X (toℕ l * q))) *ₚ pow f e
    term j = ≈-trans (·-cong F.refl (≈-trans (*-congˡ (pow X (toℕ l * q)) (*-comm (pow f e) (pow X (toℕ j))))
               (≈-trans (*-assoc (pow X (toℕ j)) (pow f e) (pow X (toℕ l * q)))
                 (≈-trans (*-congʳ (pow X (toℕ j)) (*-comm (pow f e) (pow X (toℕ l * q))))
                   (≈-sym (*-assoc (pow X (toℕ j)) (pow X (toℕ l * q)) (pow f e)))))))
             (≈-sym (LR.·-* (g l j) (pow X (toℕ j) *ₚ pow X (toℕ l * q)) (pow f e)))
