{-# OPTIONS --safe --without-K #-}
-- The degree as a pole order on F[x], F a finite field.
--
-- `degreeValuation : Valuation polyRing` has ν p = deg p (and ν 0 = 0). Its laws are the degree of a product over
-- an integral domain, deg (pq) = deg p + deg q, and the degree of a sum with a smaller-degree summand,
-- deg (p + q) = deg q when deg p < deg q. The fraction field of F[x] with this valuation
-- (`Curves.SuperellipticFunctionFieldFraction`) carries ord∞ (a/b) = deg b − deg a, the order at x = ∞.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Example 1.2.1 (the infinite
-- place of the rational function field, ν∞(f/g) = deg g − deg f).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.PolynomialDegreeValuation {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_<_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Base isField using (Poly; _≈ₚ_; at; polyRing)
open import Algebra.Polynomial.DegreeBound isField as DB using (below-mono)
open import Algebra.Polynomial.Degree isField _≟_
  using (Degree; degree-at; leading; view; zero-poly; degree; degree-unique; degree-cong; module Domain)
open import Curves.WeightedBasisValuation using (Valuation)
open DB.Decidable _≟_ using (degree-below; degree-+; module Field)
open Field inverse using (integral)
open Domain integral using (degree-*)

private
  module PR = CommutativeRing polyRing

deg : Poly → ℕ
deg p with view p
... | zero-poly _ = 0
... | degree n _ _ = n

deg-degree : ∀ p {n} → Degree p n → deg p ≡ n
deg-degree p D with view p
... | zero-poly z = ⊥-elim (leading D (at z _))
... | degree k E _ = degree-unique E D

has-degree : ∀ p → ¬ (p ≈ₚ []) → Degree p (deg p)
has-degree p nz with view p
... | zero-poly z = ⊥-elim (nz z)
... | degree n E _ = E

private
  nonzero : ∀ {p n} → Degree p n → ¬ (p ≈ₚ [])
  nonzero D z = leading D (at z _)

  deg-cong : ∀ {p q} → p ≈ₚ q → deg p ≡ deg q
  deg-cong {p} {q} e with view q
  ... | degree n E _ = deg-degree p (degree-cong (PR.sym e) E)
  ... | zero-poly z with view p
  ...   | zero-poly _ = P.refl
  ...   | degree n E _ = ⊥-elim (leading E (P.trans (at e n) (at z n)))

  product : ∀ {p q} (np : ¬ (p ≈ₚ [])) (nq : ¬ (q ≈ₚ [])) → Degree (p PR.* q) (deg p Data.Nat.Base.+ deg q)
  product {p} {q} np nq = degree-* (has-degree p np) (has-degree q nq)

  strict : ∀ {p q} → ¬ (p ≈ₚ []) → ¬ (q ≈ₚ []) → deg p < deg q → ¬ (p PR.+ q ≈ₚ []) × deg (p PR.+ q) ≡ deg q
  strict {p} {q} np nq lt = nonzero D , deg-degree (p PR.+ q) D
    where
    D : Degree (p PR.+ q) (deg q)
    D = degree-cong (PR.+-comm q p) (degree-+ (has-degree q nq) (below-mono lt (degree-below (has-degree p np))))

degreeValuation : Valuation polyRing
degreeValuation = record
  { ν = deg
  ; ν-cong = deg-cong
  ; *-nonzero = λ np nq → nonzero (product np nq)
  ; ν-* = λ {p} {q} np nq → deg-degree (p PR.* q) (product np nq)
  ; +-strict = strict
  }
