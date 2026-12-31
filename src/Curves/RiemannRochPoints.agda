{-# OPTIONS --safe --without-K #-}
-- Executable spaces Vₜ(E) = {h ∈ Vₜ : h(P_a) = 0 for all a} on y^m = f(x), and Riemann's inequality for them.
--
-- Here Vₜ is the span of the monomials xⁱyʲ (j < m) of weight j·d + i·m ≤ t, with coordinates F^(dim t)
-- (`Curves.PoleSpaceDimensionBasis.emb`), and P_1, …, P_n are rational affine points of the curve.  When
-- gcd(m, d) = 1, Vₜ = L(t·∞) (`Curves.PoleSpaceBasis`); for distinct points and E = P_1 + … + P_n, Vₜ(E) is then
-- L(t·∞ − E) once a zero at P_a is identified with v_{P_a} ≥ 1 (place layer, not used here).
--
-- Results.
--   `evalMatrix P t`   the n × dim t matrix H with H a c = (c-th basis function)(P_a).
--   `ev-emb`           h = emb t x satisfies h(P_a) = H_a · x; so x ∈ ker H iff h vanishes at every P_a
--                      (`kernel⇒vanish`, `vanish⇒kernel`), and every vanishing h ∈ Vₜ comes from ker H
--                      (`PoleSpaceDimensionBasis.emb-onto`).  `LinearAlgebra.Elimination.Solve` computes a basis
--                      of ker H, so Vₜ(E) and its dimension `ℓ P t = nullity H` are computable.
--   `riemann-dim`      dim Vₜ ≤ ℓ + n  (rank H ≤ n and rank + nullity = dim Vₜ).
--   `riemann`          with gcd(m, d) = 1 and g = (m−1)(d−1)/2:  t + 1 ≤ ℓ + n + g for every t, i.e.
--                      ℓ(t∞ − E) ≥ t + 1 − g − deg E (Riemann's inequality; Stichtenoth, Algebraic Function Fields
--                      and Codes, 2nd ed., GTM 254, Theorem 1.4.17).  The points need not be distinct here.
-- Multiplicities (jets) and equality ℓ = t + 1 − g − n for large t are not proved here.

open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.RiemannRochPoints {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticPoint isField inverse nontrivial m′ d d>0 f₀ f₀-below using (OnCurve; module Eval)
open import Curves.PoleSpaceDimensionBasis isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (dim; emb; emb-combo; emb-cong; dim-eq)
open import Curves.PoleSpaceDimensionZeros isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (combo; coeff-combo; δ; pick)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (_+_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (divides)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; dot; module Solve)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)

private
  m : ℕ
  m = suc m′
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  F′ = Fin (suc N)

open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
import Curves.FinSumHom Fd.+-monoid as SF

-- A rational affine point of the curve.
Point : Set
Point = Σ (F′ × F′) OnCurve

evP : Point → V → F′
evP ((x , y) , on) = Eval.ev x y on

-- The evaluation matrix of the monomial basis of Vₜ at the points.
evalMatrix : ∀ {n} → (Fin n → Point) → ∀ t → Matrix n (dim t)
evalMatrix P t a c = evP (P a) (emb t (δ c))

-- emb t x is the linear combination of the basis functions emb t (δ c) with coefficients x.
emb-basis : ∀ t (x : Fin (dim t) → F′) → emb t x ≋ combo x (λ c → emb t (δ c))
emb-basis t x j = PR.trans (emb-cong t (λ a → P.sym (pick x a)) j)
  (coeffs λ n → P.trans (emb-combo t x (λ c → δ c) j n) (P.sym (coeff-combo x (λ c → emb t (δ c)) j n)))
  where module PR = CommutativeRing polyRing

ev-combo : ∀ p {K} (z : Fin K → F′) (vec : Fin K → V) → evP p (combo z vec) ≡ sumF (λ k → z k ⊗ evP p (vec k))
ev-combo ((x , y) , on) z vec = P.trans (E.ev-Σ (λ k → const (z k) • vec k))
  (SF.sum-cong (λ k → P.trans (E.ev-scale (const (z k)) (vec k)) (P.cong (_⊗ E.ev (vec k)) (eval-const (z k) x))))
  where module E = Eval x y on

ev-emb : ∀ {n} (P : Fin n → Point) t (x : Fin (dim t) → F′) a → evP (P a) (emb t x) ≡ dot (evalMatrix P t a) x
ev-emb P t x a with P a
... | p@((x₀ , y₀) , on) = P.trans (Eval.ev-cong x₀ y₀ on (emb-basis t x))
  (P.trans (ev-combo p x (λ c → emb t (δ c))) (SF.sum-cong (λ c → Fd.*-comm (x c) _)))

kernel⇒vanish : ∀ {n} (P : Fin n → Point) t x → Kernel (evalMatrix P t) x → ∀ a → evP (P a) (emb t x) ≡ 𝟘
kernel⇒vanish P t x k a = P.trans (ev-emb P t x a) (k a)

vanish⇒kernel : ∀ {n} (P : Fin n → Point) t x → (∀ a → evP (P a) (emb t x) ≡ 𝟘) → Kernel (evalMatrix P t) x
vanish⇒kernel P t x v a = P.trans (P.sym (ev-emb P t x a)) (v a)

-- ℓ = dim Vₜ(E), computed by Gaussian elimination.
ℓ : ∀ {n} → (Fin n → Point) → ℕ → ℕ
ℓ P t = Solve.nullity (evalMatrix P t)

riemann-dim : ∀ {n} (P : Fin n → Point) t → dim t ≤ ℓ P t + n
riemann-dim {n} P t = P.subst (_≤ ℓ P t + n) (Solve.rank-nullity H)
  (P.subst (Solve.rank H + ℓ P t ≤_) (NP.+-comm n (ℓ P t)) (NP.+-monoˡ-≤ (ℓ P t) (rank≤rows H)))
  where H = evalMatrix P t

-- Riemann's inequality for coprime m, d, with g the genus constant of `Curves.PoleSpaceGenus` (Δ = 1), which
-- equals (m−1)(d−1)/2 by `Curves.PoleSpaceGenusExact.genus-exact`.
module Coprime-case (cop : Coprime m d) where
  open import Curves.PoleSpaceGenus m d 1 m d (ℕ.s≤s ℕ.z≤n) d>0 (ℕ.s≤s ℕ.z≤n)
    (P.sym (NP.*-identityˡ m)) (P.sym (NP.*-identityˡ d)) cop using (g; lower)

  riemann : ∀ {n} (P : Fin n → Point) t → suc t ≤ ℓ P t + n + g
  riemann {n} P t = NP.≤-trans (lower t (divides t (P.sym (NP.*-identityʳ t))))
    (NP.+-monoˡ-≤ g (P.subst (_≤ ℓ P t + n) (dim-eq t) (riemann-dim P t)))
