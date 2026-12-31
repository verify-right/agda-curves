{-# OPTIONS --safe --without-K #-}
-- Division by a polynomial in the coordinate ring A = F[x][y]/(y^m − f) of y^m = f(x), deg f = d.
--
-- Result (`reduce`).  Let u ∈ F[x] have degree e ≥ 1.  Every a = Σ_j a_j y^j ∈ A (j < m) is
--     a = u·q + r   with   r ∈ V_T,   T = m·(e − 1) + (m − 1)·d.
-- Proof: divide each coefficient, a_j = q_j·u + r_j with deg r_j < e (`Algebra.Polynomial.Euclid.divide`); the term
-- r_j y^j has weight m·deg r_j + j·d ≤ m·(e − 1) + (m − 1)·d.
--
-- `Coprime-case.threshold`: for gcd(m, d) = 1, with g the genus constant of `Curves.PoleSpaceGenus`,
--     T + 1 = m·e + 2g,   i.e. T = m·e + 2g − 1,
-- by `Curves.PoleSpaceGenusExact.genus-exact` ((m − 1)·d + 1 = 2g + m).
--
-- Use: if a linear map A → Q vanishes on u·A, its restriction to V_t (t ≥ T) has the same image
-- (`Curves.RiemannRochQuotient`).  This is the division step of the weak Riemann–Roch formula; compare
-- H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 1.5.17 (ℓ(A) = deg A + 1 − g
-- for deg A ≥ 2g − 1), whose proof uses the canonical class instead.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.RiemannRochDivision {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.PoleSpaceDimensionWeight isField inverse nontrivial m′ d d>0 f₀ f₀-below using (In; σ-below)
open import Algebra.Polynomial.Base isField using (_≈ₚ_; _*ₚ_; _+ₚ_; polyRing)
open import Algebra.Polynomial.DegreeBound isField using (below-length; below-mono)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (_+_; _*_; _≤_; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (_≟_; toℕ<n)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Degree isField _≟_ using (Degree)
import Algebra.Polynomial.Euclid isField _≟_ inverse as E

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing

-- The reduction bound T = m·(e − 1) + (m − 1)·d, written with e = suc e′.
bound : ℕ → ℕ
bound e′ = e′ * m + m′ * d

-- a = u·q + r with r ∈ V_T.
record Reduction (u : P) (T : ℕ) (a : V) : Set where
  field
    quotient remainder : V
    equation : a ≋ (u • quotient) ⊞ remainder
    small : In T remainder

reduce : ∀ u {e′} → Degree u (suc e′) → ∀ a → Reduction u (bound e′) a
reduce u {e′} D a = record
  { quotient = λ j → E.Division.quotient (dv j)
  ; remainder = λ j → E.Division.remainder (dv j)
  ; equation = λ j → PR.trans (E.Division.equation (dv j)) (PR.+-congʳ (PR.*-comm (E.Division.quotient (dv j)) u))
  ; small = small
  }
  where
  dv : ∀ j → E.Division (a j) u (suc e′)
  dv j = E.divide (a j) u D

  small : ∀ j → Below isField (sh (toℕ j * d) (σ (E.Division.remainder (dv j)))) (suc (bound e′))
  small j = below-mono le (sh-below (toℕ j * d) (σ-below r e′ r-below))
    where
    r = E.Division.remainder (dv j)
    r-below : Below isField r (suc e′)
    r-below = P.subst (Below isField r) (E.Division.short (dv j)) (below-length r)
    le : toℕ j * d + suc (e′ * m) ≤ suc (bound e′)
    le = P.subst (_≤ suc (bound e′)) (NP.+-comm (suc (e′ * m)) (toℕ j * d))
      (s≤s (NP.+-monoʳ-≤ (e′ * m) (NP.*-monoˡ-≤ d (NP.≤-pred (toℕ<n j)))))

-- With gcd(m, d) = 1: T + 1 = m·e + 2g.
module Coprime-case (cop : Coprime m d) where
  open import Curves.PoleSpaceGenus m d 1 m d (s≤s ℕ.z≤n) d>0 (s≤s ℕ.z≤n)
    (P.sym (NP.*-identityˡ m)) (P.sym (NP.*-identityˡ d)) cop using (g)
  open import Curves.PoleSpaceGenusExact m d 1 m d (s≤s ℕ.z≤n) d>0 (s≤s ℕ.z≤n)
    (P.sym (NP.*-identityˡ m)) (P.sym (NP.*-identityˡ d)) cop using (genus-exact)

  threshold : ∀ e′ → suc (bound e′) ≡ m * suc e′ + (g + g)
  threshold e′ = NP.+-cancelʳ-≡ 1 _ _
    (P.trans (r₁ (e′ * m) (m′ * d)) (P.trans (P.cong (e′ * m +_) (P.sym genus-exact)) (r₂ e′ m′ g)))
    where
    r₁ : ∀ a b → suc (a + b) + 1 ≡ a + (b + 2)
    r₁ = solve-∀
    r₂ : ∀ e′ m′ g → e′ * suc m′ + ((g + g) + (suc m′ + 1)) ≡ (suc m′ * suc e′ + (g + g)) + 1
    r₂ = solve-∀
