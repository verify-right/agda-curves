{-# OPTIONS --safe --without-K #-}
-- The prime element π = p·1 of the coordinate ring R = F[x][y]/(y^m − f) at a non-zero polynomial p ∈ F[x]:
-- the hypotheses `cancel`, `dec-D` and `dec0` of `Curves.IdempotentPlaceOrder` for R and π.
--
-- Results.
--   `cancel`   π·a = π·b ⇒ a = b: π·a = p·a coordinatewise (`SuperellipticDomain.act-ι`), and F[x] is a domain;
--   `π^-ι`     πʲ = pʲ·1;
--   `D⇔`       a ∈ πʲR ⇔ pʲ divides every coordinate a_c;
--   `dec-D`    so πʲR-membership is decidable (`Curves.PolynomialDivision.dec∣`);
--   `dec0`     a = 0 is decidable.
-- No assumption on p beyond p ≠ 0. Reference: R is free over F[x] with basis 1, y, …, y^{m−1}, so
-- R/πʲR = (F[x]/pʲ)^m; S. Lang, Algebra, GTM 211, Ch. III, §4 (free modules).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticPlaceData {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below using (ι; ι-hom; act-ι)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (zero)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (¬_; Dec)
open import Relation.Nullary.Decidable using (map′)
open import Data.List.Base using ([])
import Algebra.Polynomial.Degree isField _≟_ as PD
import LinearAlgebra.FieldIntegral isField inverse as FI
import Curves.PolynomialDivision isField _≟_ inverse as PDiv

private
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module PDD = PD.Domain FI.integral
  open IsRingHomomorphism ι-hom using (*-homo; 1#-homo)

module At (p : P) (p≠0 : ¬ p ≈ₚ []) where

  π : V
  π = ι p

  cancel : ∀ {a b} → act π a ≋ act π b → a ≋ b
  cancel e c = PDD.cancel p p≠0 (PR.trans (PR.sym (act-ι p _ c)) (PR.trans (e c) (act-ι p _ c)))

  open import Curves.IdempotentPlaceOrder R π cancel public using (π^; D; dv)

  -- Polynomial powers.
  _^ₚ_ : P → ℕ → P
  q ^ₚ zero = PR.1#
  q ^ₚ suc j = q *ₚ (q ^ₚ j)

  ^-nonzero : ∀ j → ¬ (p ^ₚ j) ≈ₚ []
  ^-nonzero zero z = nontrivial (at z 0)
  ^-nonzero (suc j) z with PDD.zero-product p (p ^ₚ j) z
  ... | inj₁ zp = p≠0 zp
  ... | inj₂ zq = ^-nonzero j zq

  π^-ι : ∀ j → π^ j ≋ ι (p ^ₚ j)
  π^-ι zero = R.sym 1#-homo
  π^-ι (suc j) = R.trans (R.*-congˡ {π} (π^-ι j)) (R.sym (*-homo p (p ^ₚ j)))

  D⇔ : ∀ j v → (D j v → ∀ c → (p ^ₚ j) ∣ v c) × ((∀ c → (p ^ₚ j) ∣ v c) → D j v)
  D⇔ j v = to , from
    where
    to : D j v → ∀ c → (p ^ₚ j) ∣ v c
    to (dv w h) c = divides (w c) (PR.trans (h c) (PR.trans (R.*-congʳ {w} (π^-ι j) c)
                      (PR.trans (act-ι (p ^ₚ j) w c) (PR.*-comm (p ^ₚ j) (w c)))))
    from : (∀ c → (p ^ₚ j) ∣ v c) → D j v
    from h = dv (λ c → _∣_.quotient (h c)) λ c → PR.trans (_∣_.equation (h c))
      (PR.trans (PR.*-comm _ (p ^ₚ j)) (PR.sym (PR.trans (R.*-congʳ {λ c → _∣_.quotient (h c)} (π^-ι j) c)
        (act-ι (p ^ₚ j) _ c))))

  dec-D : ∀ j v → Dec (D j v)
  dec-D j v = let (to , from) = D⇔ j v in
    map′ from to (all? λ c → PDiv.dec∣ (p ^ₚ j) (v c) (^-nonzero j))

  dec0 : ∀ a → Dec (a ≋ 0v)
  dec0 a = all? λ c → a c PD.≈? []
