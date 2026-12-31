{-# OPTIONS --safe --without-K #-}
-- Pole spaces R_k = {v : ν v ≤ k} of the coordinate ring of y^m = f(x) (`Curves.TwoMapSuperelliptic`).
--
-- Notation as in `Curves.TwoMapSuperelliptic`: V = F[x]^m, the product is `act`, ν is the pole order and
-- Nm is the norm.  The pole order is a degree bound on the norm:
--
--     ν v ≤ k   ⇔   Below isField (Nm v) (k + 1)      (`ν≤→below`, `below→ν≤`),
--
-- that is, v lies in R_k exactly when Nm v has no coefficient of degree above k.
--
-- Results (constructive; the hypotheses are those of `Curves.TwoMapSuperelliptic`).
--   `ν-act-≤`      ν(u·v) ≤ ν u + ν v for all u, v.
--   `R-mul`        R_a · R_b ⊆ R_(a+b).
--   `R-mono`       R_a ⊆ R_b for a ≤ b (filtration).
--   `R-lower-mul`  R_(<a) · R_b ⊆ R_(<a+b), where R_(<a) = {ν < a}; this is the multiplication of the
--                  associated graded ring gr R = ⊕_k R_k / R_(<k) on the pieces of degree a and b.
--
-- Proofs use the Degree/Below calculus of `Algebra.Polynomial.DegreeBound` and the identity `Nm-act` of
-- `Curves.TwoMapSuperelliptic`: Nm(u·v) = Nm u · Nm v + r with r of degree below ν u + ν v.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst)

module Curves.PoleSpaceAlgebra {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (below; vanish; below-mono; below-+; below-*; below-cong)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; leading; View; view; zero-poly; degree)
open DB.Decidable _≟_ using (degree-below)
import Data.Nat.Properties as NP

------------------------------------------------------------------------
-- The pole order as a degree bound on the norm.

-- Transport along an equation between degrees (`ν-degree` gives ν v ≡ n).
below-via : ∀ {p x y} → y ≡ x → Below isField p (suc x) → Below isField p (suc y)
below-via refl B = B

≤-via : ∀ {x y k} → y ≡ x → x ≤ k → y ≤ k
≤-via refl le = le

below-ν : ∀ v → Below isField (Nm v) (suc (ν v))
below-ν v = aux (view (Nm v))
  where
  aux : View (Nm v) → Below isField (Nm v) (suc (ν v))
  aux (zero-poly z) = below λ i _ → at z i
  aux (degree n D _) = below-via {Nm v} {n} {ν v} (ν-degree v D) (degree-below D)

ν≤→below : ∀ {v k} → ν v ≤ k → Below isField (Nm v) (suc k)
ν≤→below {v} {k} le = below-mono (s≤s le) (below-ν v)

-- A zero norm has pole order 0.
ν-zero : ∀ v → Nm v ≈ₚ [] → ν v ≡ 0
ν-zero v z with view (Nm v)
... | zero-poly _ = refl
... | degree n D _ = ⊥-elim (leading D (at z n))

below→ν≤ : ∀ {v k} → Below isField (Nm v) (suc k) → ν v ≤ k
below→ν≤ {v} {k} B = aux (view (Nm v))
  where
  aux : View (Nm v) → ν v ≤ k
  aux (zero-poly z) = ≤-via (ν-zero v z) z≤n
  aux (degree n D _) = ≤-via {n} {ν v} {k} (ν-degree v D) (NP.≮⇒≥ λ lt → leading D (vanish B n lt))

------------------------------------------------------------------------
-- Products: ν(u·v) ≤ ν u + ν v.

below-prod : ∀ u v → Below isField (Nm u *ₚ Nm v) (suc (ν u + ν v))
below-prod u v = subst (Below isField (Nm u *ₚ Nm v)) (NP.+-suc (ν u) (ν v)) (below-* (below-ν u) (below-ν v))

ν-act-≤ : ∀ u v → ν (act u v) ≤ ν u + ν v
ν-act-≤ u v = below→ν≤ {act u v} {ν u + ν v} (below-cong (≈-sym eq) (below-+ (below-prod u v) (below-mono (NP.n≤1+n (ν u + ν v)) low)))
  where
  res = Nm-act u v (ν u) (ν v) (below-ν u) (below-ν v)
  eq : Nm (act u v) ≈ₚ (Nm u *ₚ Nm v +ₚ proj₁ res)
  eq = proj₁ (proj₂ res)
  low : Below isField (proj₁ res) (ν u + ν v)
  low = proj₂ (proj₂ res)

R-mul : ∀ {u v a b} → ν u ≤ a → ν v ≤ b → ν (act u v) ≤ a + b
R-mul {u} {v} {a} {b} la lb = NP.≤-trans (ν-act-≤ u v) (NP.+-mono-≤ la lb)

------------------------------------------------------------------------
-- Filtration.

R-mono : ∀ {v a b} → a ≤ b → ν v ≤ a → ν v ≤ b
R-mono le lt = NP.≤-trans lt le

-- R_(<a) · R_b ⊆ R_(<a+b).  The case ν u = 0 is covered: then a ≥ 1.
R-lower-mul : ∀ {u v a b} → suc (ν u) ≤ a → ν v ≤ b → suc (ν (act u v)) ≤ a + b
R-lower-mul {u} {v} {a} {b} la lb = NP.≤-trans (s≤s (ν-act-≤ u v)) (NP.+-mono-≤ la lb)
