{-# OPTIONS --safe --without-K #-}
-- The degree of the norm N(g) ∈ F[x] of g ∈ R = F[x][y]/(y^m − f) is the pole order of g at infinity.
--
-- Setting. f = X^d + f₀ monic of degree d > 0, gcd(m, d) = 1, f primitive (`Curves.CompositeRank.Primitive`).
-- N(g) = det of the norm matrix of g (`Curves.SuperellipticDomain.Norm`), and ν g is the pole order at the
-- unique place P∞ over x = ∞ (`Curves.TwoMapSuperelliptic.ν`, the degree of Σ_j g_j(t^m)·t^(jd)).
--
-- Result (`norm-degree`). For g ≠ 0, deg N(g) = ν g. In valuation terms v_∞(N g) = f(P∞|∞)·v_{P∞}(g) with
-- residue degree 1: the infinite part of the norm formula deg div(g) = 0.
-- Proof. With Dᵢ = deg gᵢ the weights wᵢ = m·Dᵢ + d·i of the non-zero coordinates are bounded by ν g
-- (`ν-monomial`), attained (`ν-attained`) and pairwise distinct (`Curves.SemigroupMembership.rep-unique`).
-- `Curves.NormMatrixDegree.det-degree` then gives deg det = ν g.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3 and
-- Theorem 3.1.11 (degree of the norm of a divisor); S. Lang, Algebra, GTM 211, Ch. VI, §5.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticNormDegree {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (V; _≋_; 0v; f; sh; sh-coeff; sh-below; ν; ν-monomial; ν-attained; P)
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below using (Norm; Norm-M)
open import Algebra.Polynomial.Base isField using (polyRing; coeff; const; _≈ₚ_; at; _+ₚ_; ≈-sym)
open import Algebra.Polynomial.DegreeBound isField as DB using (below; vanish; below-cong)
open import Data.Fin.Properties using (_≟_; toℕ-fromℕ<; toℕ<n; fromℕ<-toℕ)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above; degree-cong; degree-unique; View; view; zero-poly; degree)
open DB.Decidable _≟_ using (degree-below; degree-+)
import Curves.NormMatrixDegree isField _≟_ inverse nontrivial as ND
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.OddPlace {N} isField inverse nontrivial as OP
open import Algebra.Polynomial.Base isField using (Ring)
import Curves.PolynomialDegree Ring OP.dom as D1
open import Curves.SemigroupMembership (suc m′) d (Data.Nat.Base.s≤s Data.Nat.Base.z≤n) cop using (rep-unique)
open import Data.Nat.Base using (zero; _+_; _*_; _≤_)
import Data.Nat.Base
import Data.Nat.Properties as NP
open import Data.Fin.Base using (toℕ; fromℕ<)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_)
import Algebra.Bundles
open import Matrix.Determinant polyRing using (det)
import Curves.NormMatrix polyRing as NM
open Algebra.Bundles.CommutativeRing polyRing using (1#)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as Eq

private
  m : ℕ
  m = suc m′

  -- f = X^d + f₀ has degree d.
  f-degree : Degree f d
  f-degree = degree-+ {r = f₀} lead f₀-below
    where
    lead : Degree (sh d (const 𝟙)) d
    lead = degree-at (λ z → nontrivial (Eq.trans (Eq.sym (sh-coeff d (const 𝟙) 0)) (Eq.trans (Eq.cong (coeff (sh d (const 𝟙))) (NP.+-identityʳ d)) z)))
      (λ n lt → vanish (Eq.subst (Below isField (sh d (const 𝟙))) (NP.+-comm d 1) (sh-below d {const 𝟙} {1} (below λ { zero () ; (suc i) _ → Eq.refl }))) n lt)

  -- A degree bound read off a view.
  Dv : ∀ {p} → View p → ℕ
  Dv (zero-poly _) = 0
  Dv (degree e _ _) = e

  Dv-bound : ∀ {p} (v : View p) → ND.Bd (Dv v) p
  Dv-bound (zero-poly z) = below-cong (≈-sym z) (below λ i _ → Eq.refl)
  Dv-bound (degree e D _) = degree-below D

  Dv-degree : ∀ {p} (v : View p) → ¬ p ≈ₚ [] → Degree p (Dv v)
  Dv-degree (zero-poly z) nz = ⊥-elim (nz z)
  Dv-degree (degree e D _) nz = D

  Dv-unique : ∀ {p e} (v : View p) → Degree p e → Dv v ≡ e
  Dv-unique (zero-poly z) D = ⊥-elim (leading D (at z _))
  Dv-unique (degree e D _) D′ = degree-unique D D′

module _ {d′} (df : D1.Degree f d′) (prim : CR.Primitive m f) where

  private
    module PR = Algebra.Bundles.CommutativeRing polyRing

    module _ (g : V) where
      U : ℕ → P
      U i with i NP.<? m
      ... | yes p = g (fromℕ< p)
      ... | no _ = []

      U-at : ∀ j → U (toℕ j) ≈ₚ g j
      U-at j with toℕ j NP.<? m
      ... | yes p = PR.reflexive (Eq.cong g (fromℕ<-toℕ j p))
      ... | no ¬p = ⊥-elim (¬p (toℕ<n j))

      -- U i for i < m is the coordinate g (fromℕ< i<m).
      U-lt : ∀ i (lt : i < m) → U i ≈ₚ g (fromℕ< lt)
      U-lt i lt = PR.trans (PR.reflexive (Eq.cong U (Eq.sym (toℕ-fromℕ< lt)))) (U-at (fromℕ< lt))

      D : ℕ → ℕ
      D i = Dv (view (U i))

      w : ℕ → ℕ
      w i = m * D i + d * i

      module _ (g≉0 : ¬ g ≋ 0v) where
        att = ν-attained g g≉0
        j₀ = proj₁ att
        a₀ = proj₁ (proj₂ att)
        i₀ = toℕ j₀

        -- g_{j₀} has degree a₀.
        deg₀ : Degree (g j₀) a₀
        deg₀ = degree-at (proj₁ (proj₂ (proj₂ att))) high
          where
          high : ∀ n → a₀ < n → coeff (g j₀) n ≡ 𝟘
          high n lt with coeff (g j₀) n ≟ 𝟘
          ... | yes z = z
          ... | no nz = ⊥-elim (NP.<-irrefl Eq.refl (NP.<-≤-trans
            (NP.+-monoʳ-< (toℕ j₀ * d) (NP.*-monoˡ-< m lt))
            (Eq.subst (toℕ j₀ * d + n * m ≤_) (proj₂ (proj₂ (proj₂ att))) (ν-monomial g j₀ n nz))))

        U₀ : Degree (U i₀) a₀
        U₀ = degree-cong (PR.sym (U-at j₀)) deg₀

        D₀ : D i₀ ≡ a₀
        D₀ = Dv-unique (view (U i₀)) U₀

        w₀ : w i₀ ≡ ν g
        w₀ = Eq.trans (Eq.cong₂ _+_ (Eq.trans (Eq.cong (m *_) D₀) (NP.*-comm m a₀)) (NP.*-comm d i₀))
               (Eq.trans (NP.+-comm (a₀ * m) (i₀ * d)) (Eq.sym (proj₂ (proj₂ (proj₂ att)))))

        -- Every non-zero coordinate has weight ≤ ν g.
        w-max : ∀ i → i < m → ¬ U i ≈ₚ [] → w i ≤ w i₀
        w-max i lt nz = Eq.subst (w i ≤_) (Eq.sym w₀) (Eq.subst (_≤ ν g) eq (ν-monomial g j (D i) lead))
          where
          j = fromℕ< lt
          Dg : Degree (g j) (D i)
          Dg = degree-cong (U-lt i lt) (Dv-degree (view (U i)) nz)
          lead = leading Dg
          eq : toℕ j * d + D i * m ≡ w i
          eq = Eq.trans (Eq.cong₂ _+_ (Eq.trans (Eq.cong (_* d) (toℕ-fromℕ< lt)) (NP.*-comm i d)) (NP.*-comm (D i) m))
                 (NP.+-comm (d * i) (m * D i))

        w-inj : ∀ i i′ → i < m → i′ < m → w i ≡ w i′ → i ≡ i′
        w-inj i i′ lt lt′ e = proj₁ (rep-unique {D i} {D i′} {i} {i′} lt lt′ (Eq.trans (flip i) (Eq.trans e (Eq.sym (flip i′)))))
          where
          flip : ∀ k → D k * m + k * d ≡ w k
          flip k = Eq.cong₂ _+_ (NP.*-comm (D k) m) (NP.*-comm k d)

        i₀<m : i₀ < m
        i₀<m = toℕ<n j₀

        det-deg : Degree (det (NM.M {m} (U) 1# f)) (w i₀)
        det-deg = ND.det-degree m′ d D U f i₀ f-degree (λ i _ → Dv-bound (view (U i))) (Eq.subst (Degree (U i₀)) (Eq.sym D₀) U₀)
          i₀<m w (λ _ → Eq.refl) w-max w-inj

  -- deg N(g) = ν g for g ≠ 0.
  norm-degree : ∀ g → ¬ g ≋ 0v → Degree (Norm df prim g) (ν g)
  norm-degree g g≉0 = Eq.subst (Degree (Norm df prim g)) (w₀ g g≉0)
    (degree-cong (PR.sym (Norm-M df prim g (U g) (U-at g))) (det-deg g g≉0))
