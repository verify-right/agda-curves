{-# OPTIONS --safe --without-K #-}
-- Pole spaces cut out by a finite quotient of the coordinate ring, and Riemann's inequality for them.
--
-- Setting.  A = F[x][y]/(y^m − f), represented as V = F[x]^m (`Curves.SuperellipticRing`).  A `QuotientData u`
-- is an F-linear map φ : A → F^C that vanishes on u·A and is onto.  The intended instance is the jet map
--     A → ⊕_P A/m_P^{c_P},     C = Σ_P c_P·deg P,
-- for a finite effective divisor E = Σ c_P P and a polynomial u with u·A ⊆ ∏ m_P^{c_P}; then
-- ker(φ|V_t) ≅ L(t·∞ − E) once places are available (`Curves.RiemannRochPoints` treats distinct rational points;
-- `Curves.RiemannRochPointQuotient` is that instance).  Nothing here refers to places.
--
-- Results.
--   `jetMatrix t`   the C × dim t matrix of φ on the monomial basis of V_t;  `φ-emb`: φ(emb t x) = M·x.
--   `ℓ t`           nullity of the matrix, computed by `LinearAlgebra.Elimination.Solve`;  `kernel⇔`: x lies in the
--                   kernel iff φ(emb t x) = 0.
--   `riemann-dim`   dim V_t ≤ ℓ t + C.
--   `Coprime-case.riemann`   for gcd(m, d) = 1:  t + 1 ≤ ℓ t + C + g, i.e. ℓ ≥ t + 1 − g − C
--                   (Riemann's inequality; Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254,
--                   Theorem 1.4.17).
-- The map need not be onto for these inequalities; `onto` and `ideal` are used in `Curves.RiemannRochWeak`.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.RiemannRochQuotient {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.PoleSpaceDimensionBasis isField inverse nontrivial m′ d d>0 f₀ f₀-below using (dim; emb; dim-eq)
open import Curves.PoleSpaceDimensionZeros isField inverse nontrivial m′ d d>0 f₀ f₀-below using (combo; δ)
open import Curves.RiemannRochPoints isField inverse nontrivial m′ d d>0 f₀ f₀-below using (emb-basis)
open import Algebra.Polynomial.Base isField using (const; _*ₚ_; polyRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; _+_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (divides)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ)
import Relation.Binary.PropositionalEquality as P
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; dot; module Solve)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)

private
  m : ℕ
  m = suc m′
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  module PR = CommutativeRing polyRing
  F′ = Fin (suc N)

open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
import Curves.FinSumHom Fd.+-monoid as SF

-- An F-linear map A → F^C, zero on u·A and onto.
record QuotientData (u : P) : Set where
  field
    C : ℕ
    φ : V → Fin C → F′
    cong : ∀ {a b} → a ≋ b → ∀ i → φ a i ≡ φ b i
    additive : ∀ a b i → φ (a ⊞ b) i ≡ φ a i ⊕ φ b i
    scale : ∀ c a i → φ (const c • a) i ≡ c ⊗ φ a i
    ideal : ∀ q i → φ (u • q) i ≡ 𝟘
    onto : ∀ (z : Fin C → F′) → Σ V λ a → ∀ i → φ a i ≡ z i

module Quotient {u : P} (Q : QuotientData u) where
  open QuotientData Q public

  φ-0 : ∀ i → φ 0v i ≡ 𝟘
  φ-0 i = P.trans (cong (λ j → PR.sym (PR.zeroʳ u)) i) (ideal 0v i)

  φ-Σv : ∀ {K} (h : Fin K → V) i → φ (Σv h) i ≡ sumF (λ k → φ (h k) i)
  φ-Σv {zero} h i = φ-0 i
  φ-Σv {suc K} h i = P.trans (additive (h zero) (Σv (λ k → h (suc k))) i)
    (P.cong (φ (h zero) i ⊕_) (φ-Σv (λ k → h (suc k)) i))

  φ-combo : ∀ {K} (z : Fin K → F′) (vec : Fin K → V) i → φ (combo z vec) i ≡ sumF (λ k → z k ⊗ φ (vec k) i)
  φ-combo z vec i = P.trans (φ-Σv (λ k → const (z k) • vec k) i) (SF.sum-cong (λ k → scale (z k) (vec k) i))

  -- The matrix of φ on the monomial basis of V_t.
  jetMatrix : ∀ t → Matrix C (dim t)
  jetMatrix t i c = φ (emb t (δ c)) i

  φ-emb : ∀ t x i → φ (emb t x) i ≡ dot (jetMatrix t i) x
  φ-emb t x i = P.trans (cong (emb-basis t x) i)
    (P.trans (φ-combo x (λ c → emb t (δ c)) i) (SF.sum-cong (λ c → Fd.*-comm (x c) _)))

  kernel⇒zero : ∀ t x → Kernel (jetMatrix t) x → ∀ i → φ (emb t x) i ≡ 𝟘
  kernel⇒zero t x k i = P.trans (φ-emb t x i) (k i)

  zero⇒kernel : ∀ t x → (∀ i → φ (emb t x) i ≡ 𝟘) → Kernel (jetMatrix t) x
  zero⇒kernel t x z i = P.trans (P.sym (φ-emb t x i)) (z i)

  -- ℓ t = dim ker(φ|V_t).
  ℓ : ℕ → ℕ
  ℓ t = Solve.nullity (jetMatrix t)

  riemann-dim : ∀ t → dim t ≤ ℓ t + C
  riemann-dim t = P.subst (_≤ ℓ t + C) (Solve.rank-nullity H)
    (P.subst (Solve.rank H + ℓ t ≤_) (NP.+-comm C (ℓ t)) (NP.+-monoˡ-≤ (ℓ t) (rank≤rows H)))
    where H = jetMatrix t

  -- Riemann's inequality for coprime m, d (Δ = 1).
  module Coprime-case (cop : Coprime m d) where
    open import Curves.PoleSpaceGenus m d 1 m d (ℕ.s≤s ℕ.z≤n) d>0 (ℕ.s≤s ℕ.z≤n)
      (P.sym (NP.*-identityˡ m)) (P.sym (NP.*-identityˡ d)) cop using (g; lower)

    riemann : ∀ t → suc t ≤ ℓ t + C + g
    riemann t = NP.≤-trans (lower t (divides t (P.sym (NP.*-identityʳ t))))
      (NP.+-monoˡ-≤ g (P.subst (_≤ ℓ t + C) (dim-eq t) (riemann-dim t)))
