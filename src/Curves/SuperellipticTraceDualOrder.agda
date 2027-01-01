{-# OPTIONS --safe --without-K #-}
-- Orders at P∞ of the trace-dual basis b#ⱼ = minv·bⱼ⁻¹ (`Curves.SuperellipticTraceDualInfinity`), for y^m = f(x),
-- m ≥ 2, gcd(m, d) = 1, char F ∤ m.
--
-- Results.
--   `ord-minv`          ord (minv) = 0: minv = 1/(m·1) is a nonzero constant, so a unit at P∞;
--   `ord-b#`            ord b#ⱼ = −δⱼ, δⱼ = m⌈jd/m⌉ − jd ∈ [0, m − 1];
--   `dual-generator#`   some 0 < j < m has ord b#ⱼ = −(m − 1).
-- So every b#ⱼ lies in π^(−(m−1))·O_P∞ and one has order exactly −(m − 1): the different exponent of the tame,
-- totally ramified place P∞ is m − 1.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Thm. 3.5.1 (Dedekind's different
-- theorem), Prop. 3.7.3.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticTraceDualOrder {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (n d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc (suc n)) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Base isField using (_≈ₚ_; polyRing; at)
open import Algebra.Polynomial.DegreeBound isField as DB using (below; below-+; below-length)
open DB.Decidable _≟_ using (below-degree)
open import Curves.PolynomialDegreeValuation isField inverse using (deg; has-degree)
open import Curves.SuperellipticRing isField inverse nontrivial (suc n) d d>0 f₀ f₀-below using (_≋_; 0v)
open import Curves.SuperellipticFunctionField isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (NonZero; ord; ord-*; inv; inv-NonZero)
open import Curves.SuperellipticFunctionFieldTrace isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (module Q; emb; ord-emb)
open import Curves.SuperellipticTraceRing isField inverse nontrivial (suc n) d d>0 f₀ f₀-below using () renaming (_×_ to _⨯_)
open import Curves.SuperellipticInfinityBasis isField inverse nontrivial n d d>0 cop f₀ f₀-below
  using (b; b-NonZero; ord-b-inv)
open import Curves.SuperellipticDifferentInfinity n d cop using (m; defect; defect-max)
open import Curves.SuperellipticTraceDualInfinity isField inverse nontrivial n d d>0 cop f₀ f₀-below
  using (minv; b#)

private
  module PR = CommutativeRing polyRing

  M-below : ∀ k → Below isField (k ⨯ PR.1#) 1
  M-below zero    = below λ i _ → P.refl
  M-below (suc k) = below-+ (below-length PR.1#) (M-below k)

  one≢0 : ¬ (PR.1# ≈ₚ [])
  one≢0 z = nontrivial (at z 0)

  emb-nz : ∀ s → Q.NonZero s → NonZero (emb s)
  emb-nz s ns h = ns (PR.trans (PR.sym (PR.*-identityʳ (Q.num s))) (h zero))

module _ (tame : ¬ (m ⨯ PR.1# ≈ₚ [])) where

  private
    deg-M : deg (m ⨯ PR.1#) ≡ 0
    deg-M = NP.n<1⇒n≡0 (below-degree (has-degree (m ⨯ PR.1#) tame) (M-below m))

  ord-minv : ord (emb (minv tame)) ≡ + 0
  ord-minv = P.trans (ord-emb (minv tame) one≢0)
    (P.trans (P.cong₂ (λ a c → + m ℤ.* (+ a ℤ.- + c)) deg-M Q.ν-1) (ℤP.*-zeroʳ (+ m)))

  ord-b# : ∀ j → ord (b# tame j) ≡ ℤ.- (+ defect j)
  ord-b# j = P.trans (ord-* (emb (minv tame)) (inv (b j) (b-NonZero j)) (emb-nz (minv tame) one≢0) (inv-NonZero (b j) (b-NonZero j)))
    (P.trans (P.cong₂ ℤ._+_ ord-minv (ord-b-inv j)) (ℤP.+-identityˡ _))

  dual-generator# : ∃ λ j → 0 < j × j < m × ord (b# tame j) ≡ ℤ.- (+ (m ∸ 1))
  dual-generator# with defect-max
  ... | j , 0<j , j<m , eq = j , 0<j , j<m , P.trans (ord-b# j) (P.cong (λ t → ℤ.- (+ t)) eq)
