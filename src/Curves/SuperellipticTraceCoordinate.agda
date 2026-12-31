{-# OPTIONS --safe --without-K #-}
-- The constant coordinate of h·y^(m−j) in R = F[x][y]/(y^m − f).
--
-- Setting as in `Curves.SuperellipticRing`: v ∈ F[x]^m stands for Σ_{j<m} v_j y^j and μ is multiplication by y.
-- Results.
--   * `mu^-at`: (μⁿ v)_c = v_{c′} when c = n + c′ (multiplication by yⁿ shifts the coordinates below the wrap-around).
--   * `coord0-shift`: for 1 ≤ j < m, the coordinate of y⁰ in h·y^(m−j) is f·h_j.
-- Use. The trace of multiplication by v on the basis 1, y, …, y^(m−1) is m·v₀ (the diagonal entry (v·yⁱ)ᵢ is v₀), so
-- `coord0-shift` gives Tr(h·y^(m−j)) = m·f·h_j, the coefficient-recovery step of the integral closure of R.
-- The identification of this trace with m·v₀ and the integrality of traces are not proved here.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3 (Kummer extensions).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.SuperellipticTraceCoordinate {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
private module PR = CommutativeRing polyRing
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (V; mu; mu^; act; act-mu^; act-one; 1v; f)
open import Data.Nat.Base using (zero; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; inject₁)
open import Data.Fin.Properties using (toℕ-fromℕ; toℕ-inject₁; toℕ-injective)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

private
  m : ℕ
  m = suc m′

mu^-at : ∀ n (v : V) (c c′ : Fin m) → toℕ c ≡ n + toℕ c′ → mu^ n v c ≡ v c′
mu^-at zero v c c′ q = cong v (toℕ-injective q)
mu^-at (suc n) v zero c′ ()
mu^-at (suc n) v (suc c) c′ q = mu^-at n v (inject₁ c) c′ (trans (toℕ-inject₁ c) (NP.suc-injective q))

coord0-shift : ∀ (h : V) k (c′ : Fin m) → k + toℕ c′ ≡ m′ → PR._≈_ (act h (mu^ (suc k) 1v) zero) (PR._*_ f (h c′))
coord0-shift h k c′ q = PR.trans (act-mu^ h (suc k) 1v zero)
  (PR.*-congˡ {f} (PR.trans (PR.reflexive (mu^-at k (act h 1v) (fromℕ m′) c′ (trans (toℕ-fromℕ m′) (sym q))))
    (act-one h c′)))
