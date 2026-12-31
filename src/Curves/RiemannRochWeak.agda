{-# OPTIONS --safe --without-K #-}
-- The weak eventual dimension formula for pole spaces cut out by a finite quotient of A = F[x][y]/(y^m − f).
--
-- Setting: Q is a `Curves.RiemannRochQuotient.QuotientData u` (φ : A → F^C linear, onto, zero on u·A) and
-- deg u = e ≥ 1.  Write T = m·(e − 1) + (m − 1)·d (`Curves.RiemannRochDivision.bound`).
--
-- Results.
--   `onto-t`      for t ≥ T, φ restricted to V_t is onto: given z, take a with φ(a) = z, reduce a = u·q + r with
--                 r ∈ V_T ⊆ V_t (`Curves.RiemannRochDivision.reduce`), and φ(r) = φ(a) because φ(u·q) = 0.
--   `rank-full`   for t ≥ T, the C × dim t matrix of φ|V_t has rank C (it has a right inverse, `rank-right-inverse`).
--   `ℓ-dim`       for t ≥ T, ℓ t + C = dim V_t.
--   `Coprime-case.ℓ-exact`   for gcd(m, d) = 1 and t + 1 ≥ m·e + 2g:  ℓ t + C + g = t + 1,
--                 i.e. ℓ(t·∞ − E) = t + 1 − g − deg E once places identify ker(φ|V_t) with L(t·∞ − E).
-- The threshold t ≥ m·deg u + 2g − 1 is not the sharp Riemann–Roch range t ≥ 2g − 1 + C; compare
-- H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 1.5.17.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.RiemannRochWeak {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.PoleSpaceDimensionBasis isField inverse nontrivial m′ d d>0 f₀ f₀-below using (dim; emb; emb-onto; dim-eq)
open import Curves.PoleSpaceDimensionWeight isField inverse nontrivial m′ d d>0 f₀ f₀-below using (In-mono)
open import Curves.RiemannRochDivision isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (bound; Reduction; reduce)
import Curves.RiemannRochDivision isField inverse nontrivial m′ d d>0 f₀ f₀-below as Div
open import Curves.RiemannRochQuotient isField inverse nontrivial m′ d d>0 f₀ f₀-below using (QuotientData; module Quotient)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (_+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (divides)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Degree isField _≟_ using (Degree)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; Id; rank-cong; rank-identity; rank-transpose)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (∙-transpose; Id-sym)

private
  m : ℕ
  m = suc m′
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  F′ = Fin (suc N)

-- A matrix with a right inverse has full row rank.
rank-right-inverse : ∀ {n k} (H : Matrix n k) (X : Matrix k n) → (∀ i j → (H ∙ X) i j ≡ Id n i j) → Solve.rank H ≡ n
rank-right-inverse {n} H X HX = NP.≤-antisym (rank≤rows H)
  (NP.≤-trans (NP.≤-reflexive (P.sym (rank-identity n)))
    (NP.≤-trans (NP.≤-reflexive (rank-cong λ i j → P.trans (P.sym (Id-sym n i j)) (P.trans (P.sym (HX j i)) (∙-transpose H X i j))))
      (NP.≤-trans (rank-product (X ᵀ) (H ᵀ)) (NP.≤-reflexive (rank-transpose H)))))

module _ {u : P} {e′ : ℕ} (deg-u : Degree u (suc e′)) (Q : QuotientData u) where
  open Quotient Q hiding (module Coprime-case)

  -- φ restricted to V_t is onto for t ≥ T.
  onto-t : ∀ t → bound e′ ≤ t → ∀ z → Σ (Fin (dim t) → F′) λ x → ∀ i → φ (emb t x) i ≡ z i
  onto-t t le z = proj₁ coords , λ i → P.trans (P.sym (cong (proj₂ coords) i))
    (P.trans (P.sym (Fd.+-identityˡ _)) (P.trans (P.cong (_⊕ φ r i) (P.sym (ideal (Reduction.quotient Rd) i)))
      (P.trans (P.sym (additive (u • Reduction.quotient Rd) r i))
        (P.trans (P.sym (cong (Reduction.equation Rd) i)) (proj₂ (onto z) i)))))
    where
    Rd = reduce u deg-u (proj₁ (onto z))
    r = Reduction.remainder Rd
    coords = emb-onto t r (In-mono {bound e′} {t} {r} le (Reduction.small Rd))

  rank-full : ∀ t → bound e′ ≤ t → Solve.rank (jetMatrix t) ≡ C
  rank-full t le = rank-right-inverse (jetMatrix t) X HX
    where
    X : Matrix (dim t) C
    X c a = proj₁ (onto-t t le (Id C a)) c
    HX : ∀ i a → (jetMatrix t ∙ X) i a ≡ Id C i a
    HX i a = P.trans (P.sym (φ-emb t (λ c → X c a) i)) (P.trans (proj₂ (onto-t t le (Id C a)) i) (Id-sym C i a))

  ℓ-dim : ∀ t → bound e′ ≤ t → ℓ t + C ≡ dim t
  ℓ-dim t le = P.trans (NP.+-comm (ℓ t) C)
    (P.trans (P.cong (_+ ℓ t) (P.sym (rank-full t le))) (Solve.rank-nullity (jetMatrix t)))

  -- The weak eventual dimension formula, gcd(m, d) = 1.
  module Coprime-case (cop : Coprime m d) where
    open import Curves.PoleSpaceGenus m d 1 m d (ℕ.s≤s ℕ.z≤n) d>0 (ℕ.s≤s ℕ.z≤n)
      (P.sym (NP.*-identityˡ m)) (P.sym (NP.*-identityˡ d)) cop using (g; lower; upper)
    open Div.Coprime-case cop using (threshold)

    ℓ-exact : ∀ t → m * suc e′ + (g + g) ≤ suc t → ℓ t + C + g ≡ suc t
    ℓ-exact t le = P.trans (P.cong (_+ g) (P.trans (ℓ-dim t T≤) (dim-eq t)))
      (NP.≤-antisym (upper t (NP.≤-trans (NP.m≤n+m (m′ * d) (e′ * m)) T≤)) (lower t (divides t (P.sym (NP.*-identityʳ t)))))
      where
      T≤ : bound e′ ≤ t
      T≤ = NP.≤-pred (P.subst (_≤ suc t) (P.sym (threshold e′)) le)
