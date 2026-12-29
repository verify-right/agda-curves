{-# OPTIONS --safe --without-K #-}
-- The norm determinant over R[Y] is nonzero at a good place.
--
-- Setting. R is a decidable integral domain, p ∈ R[Y] is a prime element of positive degree (Euclid property) with
-- decidable divisibility, m = m′ + 1, a ∈ ℕ coprime to m, U₀, …, U_{m−1}, F₁, F₂ ∈ R[Y], F₁ has p-adic valuation 0 and
-- F₂ has valuation a.
-- Result (`det-nonzero`). If some Uᵢ ≠ 0 (i < m) then det M(U, F₁, F₂) ≠ 0.
-- Proof. Uᵢ has an exact valuation vᵢ (`Curves.PlaceExistence`); set vᵢ to a large V if Uᵢ = 0. The weights
-- wᵢ = m·vᵢ + a·i are injective on i < m since gcd(a, m) = 1 (`Curves.ResidueSeparation`); the minimum is at an index
-- with Uᵢ ≠ 0. Apply `Curves.ValuationDeterminant.det-nonzero`.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.GoodPlaceDeterminant {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Coprimality using (Coprime; sym)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_; Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Polynomial.ListRing R as X
import Curves.PolynomialDegree R Dom as D1
import Curves.PlaceExistence R Dom as PE
open import Curves.ResidueSeparation
private module C = CommutativeRing X.polyRing

module _ (p : X.Poly) (d : ℕ) (Dp : D1.Degree p (suc d)) where
  import Curves.PlaceValuation X.polyRing D1.polyDomain p (PE.p≉0 p d Dp) as PV
  open PV using (Div; B; Ex; pp)
  import Curves.ValuationDeterminant X.polyRing D1.polyDomain p (PE.p≉0 p d Dp) as VD

  module _ (euclid : ∀ x y → Div (x C.* y) → Div x ⊎ Div y) (decDiv : ∀ y → Dec (Div y)) where
    open import Curves.NormMatrix X.polyRing using (M)
    open import Matrix.Determinant X.polyRing using (det)

    -- p does not divide a nonzero constant.
    p∤deg0 : ∀ {x} → D1.Degree x 0 → ¬ Div x
    p∤deg0 {x} Dx (z , e) = absurd (PE.bounded p d Dp {1} {x} {0} Dx (PE.B-suc p d Dp decDiv {0} {x} {x} {z} (C.sym (C.*-identityʳ x)) e))
      where
      absurd : 1 ≤ 0 → ⊥
      absurd ()

    p∤1 : ¬ Div C.1#
    p∤1 = p∤deg0 (D1.degree-at (PE.1≉0 p d Dp) (λ { (suc n) _ → R.refl }))
      where module R = CommutativeRing R

    Val : X.Poly → Set _
    Val x = (x C.≈ C.0#) ⊎ Σ ℕ (λ v → Ex v x)

    vx : ∀ x → Val x
    vx x with D1.view x
    ... | D1.zero-poly z = inj₁ z
    ... | D1.degree δ Dx = inj₂ (PE.valuation p d Dp decDiv Dx)

    -- the valuation, or `big` for a zero polynomial
    pickv : ∀ {x} → ℕ → Val x → ℕ
    pickv big (inj₁ _) = big
    pickv big (inj₂ (v , _)) = v

    spec : ∀ {x} V (s : Val x) →
      (Σ ℕ λ v → Ex v x × pickv V s ≡ v × pickv 0 s ≡ v) ⊎ (x C.≈ C.0# × pickv V s ≡ V)
    spec V (inj₁ z) = inj₂ (z , P.refl)
    spec V (inj₂ (v , e)) = inj₁ (v , e , P.refl , P.refl)

    module _ (m′ a : ℕ) (cop : Coprime (suc m′) a) (U : ℕ → X.Poly) (F₁ F₂ : X.Poly)
      (F₁Ex : Ex 0 F₁) (F₂Ex : Ex a F₂) where
      m = suc m′

      val : ℕ → ℕ → ℕ
      val big i = pickv big (vx (U i))

      sumv : ℕ → ℕ
      sumv zero = 0
      sumv (suc n) = val 0 n + sumv n

      val0≤sum : ∀ i n → i < n → val 0 i ≤ sumv n
      val0≤sum i (suc n) (s≤s le) with NP.<-cmp i n
      ... | tri< lt _ _ = NP.≤-trans (val0≤sum i n lt) (NP.m≤n+m (sumv n) (val 0 n))
      ... | tri≈ _ P.refl _ = NP.m≤m+n (val 0 i) (sumv i)
      ... | tri> _ _ gt = ⊥-elim (NP.<⇒≱ gt le)

      V : ℕ
      V = suc (m * sumv m + a * m)

      vv : ℕ → ℕ
      vv = val V

      w : ℕ → ℕ
      w i = m * vv i + a * i

      Ub : ∀ i → i < m → B (vv i) (U i)
      Ub i _ with spec {U i} V (vx (U i))
      ... | inj₁ (v , (y , e , _) , eq , _) = P.subst (λ n → B n (U i)) (P.sym eq) (y , e)
      ... | inj₂ (z , _) = PV.B-cong euclid {vv i} {C.0#} {U i} (C.sym z) (PV.B-zero euclid {vv i})

      det-nonzero : (Σ ℕ λ i → i < m × ¬ (U i C.≈ C.0#)) → ¬ (det (M {m} U F₁ F₂) C.≈ C.0#)
      det-nonzero (i1 , i1<m , nz) = VD.det-nonzero euclid p∤1 m′ a vv U F₁ F₂ i0 F₁Ex F₂Ex Ub U₀ i0<m w (λ _ → P.refl) min
        (separated m a vv cop)
        where
        mn = minimum m′ w
        i0 = proj₁ mn
        i0<m = proj₁ (proj₂ mn)
        min = proj₂ (proj₂ mn)

        -- the weight at the nonzero index i1 is below V
        small : w i1 < V
        small with spec {U i1} V (vx (U i1))
        ... | inj₂ (z , _) = ⊥-elim (nz z)
        ... | inj₁ (v1 , _ , eV , e0) = s≤s (NP.+-mono-≤
          (NP.≤-trans (NP.≤-reflexive (P.cong (m *_) eV)) (NP.*-monoʳ-≤ m (NP.≤-trans (NP.≤-reflexive (P.sym e0)) (val0≤sum i1 m i1<m))))
          (NP.*-monoʳ-≤ a (NP.<⇒≤ i1<m)))

        U₀ : Ex (vv i0) (U i0)
        U₀ with spec {U i0} V (vx (U i0))
        ... | inj₁ (v0 , ex0 , eV , _) = P.subst (λ n → Ex n (U i0)) (P.sym eV) ex0
        ... | inj₂ (_ , eV) = ⊥-elim (NP.<⇒≱ (NP.≤-trans small (NP.≤-trans (NP.m≤n*m V m) (NP.≤-trans (NP.≤-reflexive (P.sym (P.cong (m *_) eV))) (NP.m≤m+n _ _)))) (min i1 i1<m))
