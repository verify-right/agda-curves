{-# OPTIONS --safe --without-K #-}
-- Regularity of the differentials xⁱ dx / yʲ of y^m = f(x) at an affine place.
--
-- The places are not constructed here.  `AffinePlace` lists the laws of a place P over a finite value of x that the
-- argument uses; they are hypotheses.  For f squarefree and char F ∤ m they hold as follows
-- (H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3 and Theorem 3.4.6):
--   unramified place (f(x(P)) ≠ 0):  ord y = 0 and ord dx = 0, so `tame` reads 0 = (m − 1)·0;
--   branch place (f(x(P)) = 0):      ord y = 1 and ord dx = m − 1.
--
-- Results, with ord_P(g dx) = ord_P g + ord_P dx.  Indices: j ≤ m − 1.
--   `ord-ω`        ord_P(xⁱ dx / yʲ) = i·ord_P x + (m − 1 − j)·ord_P y;
--   `regular-ω`    hence xⁱ dx / yʲ is regular at P;
--   `η-unit`       ord_P(dx / y^(m−1)) = 0.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.DifferentialFinite {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Data.Nat.Base as ℕ using (zero; _+_; _∸_; _≤_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Curves.SuperellipticFunctionField isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
open import Curves.DifferentialInfinity isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (ω; ω-NonZero)

private module S = +-*-Solver
open import Algebra.Properties.AbelianGroup ℤP.+-0-abelianGroup using () renaming (∙-cancelˡ to cancelℤ)

record AffinePlace : Set where
  field
    ordₚ : Frac → ℤ
    ordₚ-cong : ∀ {z w} → z ≈ᶠ w → NonZero z → ordₚ z ≡ ordₚ w
    ordₚ-mul : ∀ z w → NonZero z → NonZero w → ordₚ (z *ᶠ w) ≡ ordₚ z ℤ.+ ordₚ w
    ord-dx : ℤ
    x-integral : 0ℤ ℤ.≤ ordₚ x
    y-integral : 0ℤ ℤ.≤ ordₚ y
    tame : ord-dx ≡ + m′ ℤ.* ordₚ y

  ordΩ : Frac → ℤ
  ordΩ g = ordₚ g ℤ.+ ord-dx

  private
    one≉0′ : NonZero 1ᶠ
    one≉0′ = one≉0

  ordₚ-one : ordₚ 1ᶠ ≡ 0ℤ
  ordₚ-one = cancelℤ (ordₚ 1ᶠ) (ordₚ 1ᶠ) 0ℤ (P.trans (P.sym (ordₚ-mul 1ᶠ 1ᶠ one≉0′ one≉0′))
    (P.trans (ordₚ-cong (K.*-identityˡ 1ᶠ) (*-NonZero {1ᶠ} {1ᶠ} one≉0′ one≉0′)) (P.sym (ℤP.+-identityʳ _))))

  ordₚ-pow : ∀ z → NonZero z → ∀ n → ordₚ (pow z n) ≡ + n ℤ.* ordₚ z
  ordₚ-pow z nz zero = ordₚ-one
  ordₚ-pow z nz (suc n) = P.trans (ordₚ-mul z (pow z n) nz (pow-NonZero {z} nz n))
    (P.trans (P.cong (λ w → ordₚ z ℤ.+ w) (ordₚ-pow z nz n)) (P.sym (ℤP.suc-* (+ n) (ordₚ z))))

  ordₚ-inv : ∀ z (nz : NonZero z) → ordₚ (inv z nz) ≡ ℤ.- ordₚ z
  ordₚ-inv z nz = cancelℤ (ordₚ z) _ _ (P.trans (P.sym (ordₚ-mul z (inv z nz) nz (inv-NonZero z nz)))
    (P.trans (ordₚ-cong (*ᶠ-inverse z nz) (*-NonZero {z} {inv z nz} nz (inv-NonZero z nz)))
      (P.trans ordₚ-one (P.sym (ℤP.+-inverseʳ (ordₚ z))))))

  private
    y^≉0 : ∀ j → NonZero (pow y j)
    y^≉0 = pow-NonZero {y} y≉0

    ord-y^-inv : ∀ j → ordₚ (inv (pow y j) (y^≉0 j)) ≡ ℤ.- (+ j ℤ.* ordₚ y)
    ord-y^-inv j = P.trans (ordₚ-inv (pow y j) (y^≉0 j)) (P.cong ℤ.-_ (ordₚ-pow y y≉0 j))

  ord-ω : ∀ i j → j ≤ m′ → ordΩ (ω i j) ≡ + i ℤ.* ordₚ x ℤ.+ + (m′ ∸ j) ℤ.* ordₚ y
  ord-ω i j j≤ = P.trans (P.cong₂ ℤ._+_ (P.trans (ordₚ-mul (pow x i) (inv (pow y j) (y^≉0 j)) (pow-NonZero {x} x≉0 i)
        (inv-NonZero (pow y j) (y^≉0 j))) (P.cong₂ ℤ._+_ (ordₚ-pow x x≉0 i) (ord-y^-inv j)))
      (P.trans tame (P.cong (ℤ._* ordₚ y) (P.cong +_ (P.sym (NP.m+[n∸m]≡n j≤))))))
    (S.solve 4 (λ u j y k → (u S.:+ S.:- (j S.:* y)) S.:+ (j S.:+ k) S.:* y S.:= u S.:+ k S.:* y) refl
      (+ i ℤ.* ordₚ x) (+ j) (ordₚ y) (+ (m′ ∸ j)))

  private
    nonneg : ∀ n {w} → 0ℤ ℤ.≤ w → 0ℤ ℤ.≤ + n ℤ.* w
    nonneg n {+ k} _ = P.subst (0ℤ ℤ.≤_) (ℤP.pos-* n k) (ℤ.+≤+ ℕ.z≤n)

  regular-ω : ∀ i j → j ≤ m′ → 0ℤ ℤ.≤ ordΩ (ω i j)
  regular-ω i j j≤ = P.subst (0ℤ ℤ.≤_) (P.sym (ord-ω i j j≤))
    (ℤP.+-mono-≤ (nonneg i x-integral) (nonneg (m′ ∸ j) y-integral))

  η-unit : ordΩ (inv (pow y m′) (y^≉0 m′)) ≡ 0ℤ
  η-unit = cancel (+ m′ ℤ.* ordₚ y) (ord-y^-inv m′) tame
    where
    cancel : ∀ {a b} z → a ≡ ℤ.- z → b ≡ z → a ℤ.+ b ≡ 0ℤ
    cancel z P.refl P.refl = ℤP.+-inverseˡ z
