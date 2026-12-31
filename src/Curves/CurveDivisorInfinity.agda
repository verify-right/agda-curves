{-# OPTIONS --safe --without-K #-}
-- The pole divisors of x and y on y^m = f(x), f monic of degree d, gcd(m, d) = 1: div∞ x = m·P∞, div∞ y = d·P∞.
--
-- x = ∞ has one place P∞: by `Curves.SuperellipticFunctionField.unique-place` every pole order with W x > 0 is a
-- positive multiple of −ord.  The points over ∞ are therefore the one-element type ⊤, and the part of the pole
-- divisor of z ∈ K over ∞ is max(0, −ord z)·P∞.  For x, y and their monomials, which lie in F[x, y]/(y^m − f),
-- this is the whole pole divisor; the finite places are not constructed.
--
-- Results.
--   `poles-x`, `poles-y`   div∞ x = m·P∞ and div∞ y = d·P∞;  `degree-x`, `degree-y` give m and d.
--   `poles-monomial`       div∞ (x^i y^j) = (i·m + j·d)·P∞.
--   `pullback-x`, `pullback-y`  these are the pull-backs of the point ∞ of the line along x (e = m) and y (e = d),
--                          with residue degree f = 1, so that Σ e·f = m, respectively d.  f = 1 is data here: the
--                          residue field of P∞ is not constructed.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Definition 1.4.2,
-- Theorem 1.4.11 and Proposition 6.3.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.CurveDivisorInfinity {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Data.Nat.Base using (_+_; _*_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Unit.Properties using () renaming (_≟_ to _≟⊤_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Divisor _≟⊤_
open import Algebra.DivisorPullback _≟⊤_ _≟⊤_
open import Curves.SuperellipticFunctionField isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (Frac; x; y; ord; ord-x; ord-y; ord-monomial; pow; _*ᶠ_)

private
  m : ℕ
  m = suc m′

P∞ : ⊤
P∞ = tt

-- The pole divisor of z over x = ∞.
poles : Frac → Divisor
poles z = single P∞ (0ℤ ℤ.⊔ (ℤ.- ord z))

private
  of-order : ∀ z n → ord z ≡ ℤ.- (+ n) → poles z ≡ single P∞ (+ n)
  of-order z n e = cong (single P∞) (trans (cong (λ k → 0ℤ ℤ.⊔ (ℤ.- k)) e)
    (trans (cong (0ℤ ℤ.⊔_) (ℤP.neg-involutive (+ n))) (ℤP.i≤j⇒i⊔j≡j (ℤ.+≤+ Data.Nat.Base.z≤n))))

  degree-of : ∀ {D} n → D ≡ single P∞ (+ n) → degree D ≡ + n
  degree-of n e = trans (cong degree e) (degree-single P∞ (+ n))

poles-x : poles x ≡ single P∞ (+ m)
poles-x = of-order x m ord-x

poles-y : poles y ≡ single P∞ (+ d)
poles-y = of-order y d ord-y

poles-monomial : ∀ i j → poles (pow x i *ᶠ pow y j) ≡ single P∞ (+ (i * m + j * d))
poles-monomial i j = of-order (pow x i *ᶠ pow y j) (i * m + j * d) (ord-monomial i j)

degree-x : degree (poles x) ≡ + m
degree-x = degree-of m poles-x

degree-y : degree (poles y) ≡ + d
degree-y = degree-of d poles-y

effective-poles : ∀ z → Effective (poles z)
effective-poles z P = Relation.Binary.PropositionalEquality.subst (0ℤ ℤ.≤_)
  (sym (trans (coeff-single P∞ (0ℤ ℤ.⊔ (ℤ.- ord z)) P) (at-same P∞ _))) (ℤP.i≤i⊔j 0ℤ (ℤ.- ord z))

-- The map of the points over ∞ to the point ∞ of the line.
over-∞ : FiniteMap
over-∞ = record
  { φ = λ _ → P∞
  ; fibre = λ _ → P∞ ∷ []
  ; over = λ _ → refl ∷ []
  ; complete = λ _ → here refl
  ; unique = λ _ → [] ∷ []
  }

private
  module Ramified (e : ℕ) where
    open Pullback over-∞ (λ _ → e) public

    pulled : ∀ z → poles z ≡ single P∞ (+ e) → pullback (single P∞ 1ℤ) ≡ poles z
    pulled z h = trans (cong (λ k → single P∞ k) (ℤP.*-identityʳ (+ e))) (sym h)

    open Degree (λ _ → 1) e (λ _ → trans (NP.+-identityʳ (e * 1)) (NP.*-identityʳ e)) public

pullback-x : Ramified.pullback m (single P∞ 1ℤ) ≡ poles x
pullback-x = Ramified.pulled m x poles-x

pullback-y : Ramified.pullback d (single P∞ 1ℤ) ≡ poles y
pullback-y = Ramified.pulled d y poles-y
