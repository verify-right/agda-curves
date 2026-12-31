{-# OPTIONS --safe --without-K #-}
-- The pole order at infinity of y^m = f(x) read through the shifted leading monomial of a row.
--
-- Setting.  f = X^d + f₀ is monic of degree d, gcd(m, d) = 1, m = suc m′.  An element of the affine
-- coordinate ring F[x][y]/(y^m − f) is a row v : Fin m → F[x] standing for Σ_j v_j y^j
-- (`Curves.TwoMapSuperelliptic`).  Its pole order ν v is the degree of Nm v = Σ_j v_j(t^m) t^(jd).
--
-- Shifted weak Popov view.  Take the weight W = m and column shifts s j = j·d in
-- `LinearAlgebra.WeakPopov.Lead`.  The shifted degree of the monomial x^e y^j is W·e + s j = m·e + j·d,
-- which is the weight of the monomial in ν.  The leading monomial of a row v (`WP.Lead v j e`) is the
-- monomial of largest key; the key refines the shifted degree (`WP.key-sdeg`).
--
-- Results.
--   `shift-eq`   the shifted degree of (j, e) is the weight j·d + e·m of the monomial x^e y^j;
--   `ν-lead`     if (j, e) is the leading monomial of a row v, then ν v = m·e + j·d.
--
-- No tie occurs: the pivot is unique (`WP.lead-unique`), and the weights j·d + e·m of distinct columns
-- are distinct, since gcd(m, d) = 1.  Only the shifted degree of the pivot is needed here.
--
-- Reference: T. Mulders and A. Storjohann, On lattice reduction for polynomial matrices, J. Symbolic
-- Comput. 35 (2003) 377–401, doi:10.1016/S0747-7171(02)00139-6, §2 (weak Popov form).
-- The pole order and the monomial weights are those of `Curves.TwoMapSuperelliptic` (ν, ν-monomial,
-- ν-attained), which follow the Bombieri–Stepanov weighting of y^m = f(x).

open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _*_; _+_; _≤_; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; Σ; _×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; subst)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
import Data.Nat.Properties as NP

module Curves.ShiftedPoleOrder {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
import LinearAlgebra.WeakPopov.Lead isField _≟_ inverse {n = suc m′} m′ (λ j → toℕ j * d) as WP
open import Algebra.Polynomial.Base isField using (coeff; at)
open import Algebra.Polynomial.Degree isField _≟_ using (leading)

-- The shifted degree of the column j in degree e is the weight of x^e y^j.
shift-eq : ∀ (j : Fin (suc m′)) e → WP.sdeg j e ≡ toℕ j * d + e * suc m′
shift-eq j e = trans (NP.+-comm (suc m′ * e) (toℕ j * d)) (cong (toℕ j * d +_) (NP.*-comm (suc m′) e))

-- A row whose leading monomial is x^e y^j has pole order equal to its shifted degree.
ν-lead : ∀ (v : V) {j : Fin (suc m′)} {e} → WP.Lead v j e → ν v ≡ WP.sdeg j e
ν-lead v {j} {e} L = NP.≤-antisym upper lower
  where
  nz : coeff (v j) e ≢ 𝟘
  nz = leading (WP.pivot L)

  nonzero : ¬ (v ≋ 0v)
  nonzero q = nz (trans (at (q j) e) refl)

  lower : WP.sdeg j e ≤ ν v
  lower = subst (_≤ ν v) (sym (shift-eq j e)) (ν-monomial v j e nz)

  upper : ν v ≤ WP.sdeg j e
  upper with ν-attained v nonzero
  ... | (j₀ , a₀ , nz₀ , eq) = subst (_≤ WP.sdeg j e) (trans (shift-eq j₀ a₀) (sym eq))
                             (WP.key-sdeg {j₀} {j} {a₀} {e} (WP.largest L j₀ a₀ nz₀))
