{-# OPTIONS --safe --without-K #-}
-- The local basis at infinity bⱼ = y^j / x^⌈jd/m⌉ of y^m = f(x), as elements of the function field, and their
-- orders at the place P∞ (`Curves.SuperellipticFunctionField.ord`, ord x = −m, ord y = −d), for m ≥ 2.
--
-- Results.
--   `ord-b`            ord bⱼ = δⱼ = m⌈jd/m⌉ − jd ≥ 0, so bⱼ is integral at P∞;
--   `ord-b-inv`        ord (1/bⱼ) = −δⱼ.  Since y^m = f, e#ⱼ = y^(m−j)/(m f) = y^(−j)/m (`Curves.SuperellipticTraceDual`),
--                      so 1/bⱼ = x^⌈jd/m⌉·y^(−j) = m·x^⌈jd/m⌉·e#ⱼ is the dual basis vector up to the unit m;
--   `dual-generator`   some 0 < j < m has ord (1/bⱼ) = −(m − 1) (`defect-max`): the trace-dual lattice has an
--                      element of order −(m−1), the different exponent of the tame, totally ramified P∞.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Prop. 3.7.3, Thm. 3.5.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticInfinityBasis {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (n d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc (suc n)) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Data.Nat.Base using (_+_; _*_; _∸_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Curves.SuperellipticFunctionField isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (Frac; _*ᶠ_; NonZero; *-NonZero; inv; inv-NonZero; ord; ord-*; ord-inv; x; y; x≉0; y≉0; ord-x; ord-y;
         pow; pow-NonZero; ord-pow)
open import Curves.SuperellipticDifferentInfinity n d cop using (m; ceil; defect; ceil-eq; defect-max)

private
  module S = +-*-Solver

  nz-x : ∀ k → NonZero (pow x k)
  nz-x = pow-NonZero {x} x≉0

  nz-y : ∀ k → NonZero (pow y k)
  nz-y = pow-NonZero {y} y≉0

-- bⱼ = y^j · (x^⌈jd/m⌉)^(−1).
b : ℕ → Frac
b j = pow y j *ᶠ inv (pow x (ceil j)) (nz-x (ceil j))

b-NonZero : ∀ j → NonZero (b j)
b-NonZero j = *-NonZero {pow y j} {inv (pow x (ceil j)) (nz-x (ceil j))} (nz-y j) (inv-NonZero (pow x (ceil j)) (nz-x (ceil j)))

private
  -- c ≡ a + e in ℕ gives c − a = e in ℤ.
  diff : ∀ a e c → c ≡ a + e → + c ℤ.- + a ≡ + e
  diff a e c eq = P.trans (P.cong (λ t → + t ℤ.- + a) eq)
    (P.trans (P.cong (ℤ._- + a) (ℤP.pos-+ a e)) (S.solve 2 (λ A E → (A S.:+ E) S.:- A S.:= E) refl (+ a) (+ e)))

ord-b : ∀ j → ord (b j) ≡ + defect j
ord-b j = P.trans (ord-* (pow y j) (inv (pow x c) (nz-x c)) (nz-y j) (inv-NonZero (pow x c) (nz-x c)))
  (P.trans (P.cong₂ ℤ._+_ (P.trans (ord-pow y y≉0 j) (P.cong (λ w → + j ℤ.* w) ord-y))
                          (P.trans (ord-inv (pow x c) (nz-x c)) (P.cong ℤ.-_ (P.trans (ord-pow x x≉0 c) (P.cong (λ w → + c ℤ.* w) ord-x)))))
  (P.trans (S.solve 4 (λ J D C M → J S.:* (S.:- D) S.:+ S.:- (C S.:* (S.:- M)) S.:= M S.:* C S.:- J S.:* D) refl (+ j) (+ d) (+ c) (+ m))
  (P.trans (P.cong₂ ℤ._-_ (P.sym (ℤP.pos-* m c)) (P.sym (ℤP.pos-* j d)))
    (diff (j * d) (defect j) (m * c) (ceil-eq j)))))
  where c = ceil j

ord-b-inv : ∀ j → ord (inv (b j) (b-NonZero j)) ≡ ℤ.- (+ defect j)
ord-b-inv j = P.trans (ord-inv (b j) (b-NonZero j)) (P.cong ℤ.-_ (ord-b j))

dual-generator : ∃ λ j → 0 < j × j < m × ord (inv (b j) (b-NonZero j)) ≡ ℤ.- (+ (m ∸ 1))
dual-generator with defect-max
... | j , 0<j , j<m , eq = j , 0<j , j<m , P.trans (ord-b-inv j) (P.cong (λ t → ℤ.- (+ t)) eq)
