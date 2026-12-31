{-# OPTIONS --safe --without-K #-}
-- Riemann–Roch equality ℓ(t∞ − E) = t + 1 − g − deg E for distinct rational affine points on y^m = f(x),
-- gcd(m, d) = 1, in the large-degree range.
--
-- Setting.  `Curves.RiemannRochPoints`: H = evalMatrix P t is the n × dim t matrix of the monomial basis of Vₜ
-- evaluated at the points P_1, …, P_n, and ℓ P t = nullity H = dim Vₜ(E).
--
-- Results.
--   `rank-full`   for distinct points and t ≥ n·(m + d), rank H = n.
--   `ℓ-exact`     with gcd(m, d) = 1, t ≥ (m − 1)·d and t ≥ n·(m + d):  ℓ P t + n + g = t + 1,
--                 i.e. ℓ(t∞ − E) = t + 1 − g − deg E.
--
-- Proof.  The interpolants e_a ∈ V_{n(m+d)} with e_a(P_b) = δ_ab (`Curves.PoleSpaceDimensionZeros.Interpolation`)
-- have coordinates X_a in Vₜ (`emb-onto`), so H·X = I_n.  Then n = rank I_n = rank (Xᵀ·Hᵀ) ≤ rank Hᵀ = rank H ≤ n.
-- Rank–nullity gives n + ℓ = dim Vₜ, and dim Vₜ + g = t + 1 for t ≥ (m − 1)·d (`Curves.PoleSpaceGenus.upper`,
-- `lower`).  The points may share x-coordinates.  The threshold n·(m + d) is not sharp: the sharp range
-- t ≥ 2g − 1 + n needs the Riemann–Roch theorem with the canonical divisor, which is not proved here.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 1.5.17
-- (Riemann–Roch, ℓ(A) = deg A + 1 − g for deg A ≥ 2g − 1); this module proves the specialization to
-- A = t∞ − E with a non-sharp bound on t.

open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.RiemannRochExact {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.RiemannRochPoints isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (Point; evP; evalMatrix; ev-emb; ℓ)
open import Curves.PoleSpaceDimensionBasis isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (dim; emb; emb-onto; dim-eq)
open import Curves.PoleSpaceDimensionWeight isField inverse nontrivial m′ d d>0 f₀ f₀-below using (In-mono)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below using (_≋_)
open import Curves.SuperellipticPoint isField inverse nontrivial m′ d d>0 f₀ f₀-below using (module Eval)
import Curves.PoleSpaceDimensionZeros isField inverse nontrivial m′ d d>0 f₀ f₀-below as Z
open import Data.Nat.Base as ℕ using (_+_; _*_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (divides)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as Eq
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; dot; module Solve)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; Id; rank-cong; rank-identity; rank-transpose)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (∙-transpose; Id-sym)

private
  m : ℕ
  m = suc m′

-- Points with distinct coordinates.
Distinct : ∀ {n} → (Fin n → Point) → Set
Distinct P = ∀ a b → proj₁ (P a) ≡ proj₁ (P b) → a ≡ b

module _ {n} (P : Fin n → Point) (dist : Distinct P) where
  open Z.Interpolation (λ a → proj₁ (P a)) (λ a → proj₂ (P a)) dist using (interp; interp-In; interp-self; interp-other)

  -- The evaluation matrix has full row rank once Vₜ contains the interpolants.
  rank-full : ∀ t → n * (m + d) ≤ t → Solve.rank (evalMatrix P t) ≡ n
  rank-full t le = NP.≤-antisym (rank≤rows H) n≤
    where
    H = evalMatrix P t
    coords : ∀ a → Σ (Fin (dim t) → _) λ c → interp a ≋ emb t c
    coords a = emb-onto t (interp a) (In-mono {n * (m + d)} {t} {interp a} le (interp-In a))
    X : Matrix (dim t) n
    X c a = proj₁ (coords a) c

    HX : ∀ b a → (H ∙ X) b a ≡ Id n b a
    HX b a = Eq.trans (Eq.sym (ev-emb P t (λ c → X c a) b))
      (Eq.trans (Eq.sym (Eval.ev-cong _ _ (proj₂ (P b)) (proj₂ (coords a))))
        (go (a ≟ b)))
      where
      go : _ → evP (P b) (interp a) ≡ Id n b a
      go (yes Eq.refl) = Eq.trans (interp-self a) (Eq.sym (id-diag a))
        where
        id-diag : ∀ a → Id n a a ≡ 𝟙
        id-diag a with a ≟ a
        ... | yes _ = Eq.refl
        ... | no ne = Data.Empty.⊥-elim (ne Eq.refl)
          where import Data.Empty
      go (no ne) = Eq.trans (interp-other a b ne) (Eq.sym (id-off b a (λ e → ne (Eq.sym e))))
        where
        id-off : ∀ b a → b ≢ a → Id n b a ≡ 𝟘
        id-off b a ne with b ≟ a
        ... | yes e = Data.Empty.⊥-elim (ne e)
          where import Data.Empty
        ... | no _ = Eq.refl

    n≤ : n ≤ Solve.rank H
    n≤ = NP.≤-trans (NP.≤-reflexive (Eq.sym (rank-identity n)))
      (NP.≤-trans (NP.≤-reflexive (rank-cong λ i j → Eq.trans (Eq.sym (Id-sym n i j)) (Eq.trans (Eq.sym (HX j i)) (∙-transpose H X i j))))
        (NP.≤-trans (rank-product (X ᵀ) (H ᵀ)) (NP.≤-reflexive (rank-transpose H))))

  -- n + ℓ = dim Vₜ in the same range.
  ℓ-dim : ∀ t → n * (m + d) ≤ t → n + ℓ P t ≡ dim t
  ℓ-dim t le = Eq.trans (Eq.cong (_+ ℓ P t) (Eq.sym (rank-full t le))) (Solve.rank-nullity (evalMatrix P t))

  -- Riemann–Roch equality for coprime m, d: ℓ(t∞ − E) + deg E + g = t + 1.
  module Coprime-case (cop : Coprime m d) where
    open import Curves.PoleSpaceGenus m d 1 m d (ℕ.s≤s ℕ.z≤n) d>0 (ℕ.s≤s ℕ.z≤n)
      (Eq.sym (NP.*-identityˡ m)) (Eq.sym (NP.*-identityˡ d)) cop using (g; T₀; lower; upper)

    ℓ-exact : ∀ t → T₀ ≤ t → n * (m + d) ≤ t → ℓ P t + n + g ≡ suc t
    ℓ-exact t T₀≤ le = Eq.trans (Eq.cong (_+ g) (NP.+-comm (ℓ P t) n))
      (Eq.trans (Eq.cong (_+ g) (Eq.trans (ℓ-dim t le) (dim-eq t)))
        (NP.≤-antisym (upper t T₀≤) (lower t (divides t (Eq.sym (NP.*-identityʳ t))))))
