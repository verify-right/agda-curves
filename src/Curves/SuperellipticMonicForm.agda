{-# OPTIONS --safe --without-K #-}
-- The curve polynomial f = X^(m+1) + f₀ of `Curves.SuperellipticRing` is the monic polynomial
-- `Matrix.Resultant.monic m (coeff f₀)` with lower coefficients g i = coeff f₀ i, up to coefficientwise equality (`f≈monic`).
-- `Resultant.monic` reads only g 0, …, g m, so it depends only on the coefficients below the degree (`monic-cong`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; s≤s)
open import Data.Nat.Base using (z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃)
import Data.List.Base
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
import Matrix.Resultant as Resultant
import Curves.SuperellipticRing

module Curves.SuperellipticMonicForm {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m : ℕ)
  where

open import Algebra.Polynomial.Base isField using (Poly; coeff; coeff-+; const; _+ₚ_; _≈ₚ_; ≈-sym)
open import Algebra.Polynomial.DegreeBound isField using (Below; vanish)
import LinearAlgebra.MonicRootFactorization isField _≟_ inverse nontrivial as MRF
open import Algebra.Polynomial.MonicCount isField _≟_ inverse using (monic-of-degree)

-- The list g j, …, 1 of `Resultant.monic` depends only on g i for i < j + k.
tail-cong : ∀ (g g′ : ℕ → Fin (suc N)) B k j → j + k ≤ B → (∀ i → i < B → g i ≡ g′ i) →
  Resultant.tail-poly isField m g k j ≡ Resultant.tail-poly isField m g′ k j
tail-cong g g′ B zero j le e = refl
tail-cong g g′ B (suc k) j le e =
  let le′ : suc j + k ≤ B
      le′ = subst (_≤ B) (NP.+-suc j k) le
  in cong₂′ (e j (NP.≤-trans (s≤s (NP.m≤m+n j k)) le′)) (tail-cong g g′ B k (suc j) le′ e)
  where
  cong₂′ : ∀ {a b : Fin (suc N)} {p p′} → a ≡ b → p ≡ p′ → a Data.List.Base.∷ p ≡ b Data.List.Base.∷ p′
  cong₂′ refl refl = refl

monic-cong : ∀ (g g′ : ℕ → Fin (suc N)) → (∀ i → i < suc m → g i ≡ g′ i) →
  Resultant.monic isField m g ≡ Resultant.monic isField m g′
monic-cong g g′ e = tail-cong g g′ (suc m) (suc m) 0 NP.≤-refl e

module _ (f₀ : Poly) (f₀-below : Below f₀ (suc m)) where
  private module RF = Curves.SuperellipticRing isField inverse nontrivial 1 (suc m) (s≤s z≤n) f₀ f₀-below

  coeff-f-low : ∀ i → i < suc m → coeff RF.f i ≡ coeff f₀ i
  coeff-f-low i lt = trans (coeff-+ (RF.sh (suc m) (const 𝟙)) f₀ i)
    (trans (cong (_⊕ coeff f₀ i) (RF.sh-low (suc m) (const 𝟙) i lt)) (IsCommutativeRing.+-identityˡ isField _))

  coeff-f-top : coeff RF.f (suc m) ≡ 𝟙
  coeff-f-top = trans (coeff-+ (RF.sh (suc m) (const 𝟙)) f₀ (suc m))
    (trans (cong₂′ (trans (cong (coeff (RF.sh (suc m) (const 𝟙))) (sym (NP.+-identityʳ (suc m))))
        (RF.sh-coeff (suc m) (const 𝟙) 0)) (vanish f₀-below (suc m) NP.≤-refl))
      (IsCommutativeRing.+-identityʳ isField 𝟙))
    where
    cong₂′ : ∀ {a b c e : Fin (suc N)} → a ≡ b → c ≡ e → a ⊕ c ≡ b ⊕ e
    cong₂′ refl refl = refl

  coeff-f-high : ∀ k → suc m < k → coeff RF.f k ≡ 𝟘
  coeff-f-high k lt = trans (coeff-+ (RF.sh (suc m) (const 𝟙)) f₀ k)
    (trans (cong₂′ (above-sh k lt) (vanish f₀-below k (NP.<⇒≤ lt))) (IsCommutativeRing.+-identityʳ isField 𝟘))
    where
    cong₂′ : ∀ {a b c e : Fin (suc N)} → a ≡ b → c ≡ e → a ⊕ c ≡ b ⊕ e
    cong₂′ refl refl = refl
    tail0 : ∀ t → coeff (const 𝟙) (suc t) ≡ 𝟘
    tail0 t = refl
    above-sh′ : ∀ n j → n < j → coeff (RF.sh n (const 𝟙)) j ≡ 𝟘
    above-sh′ zero (suc t) _ = tail0 t
    above-sh′ (suc n) (suc j) (s≤s lt) = above-sh′ n j lt
    above-sh = above-sh′ (suc m)

  -- f = X^(m+1) + f₀ is `Resultant.monic m (coeff f₀)`.
  f≈monic : RF.f ≈ₚ Resultant.monic isField m (coeff f₀)
  f≈monic = ≈-sym (subst (_≈ₚ RF.f) (sym (monic-cong (coeff f₀) (coeff RF.f) (λ i lt → sym (coeff-f-low i lt))))
    (MRF.monic-tail m RF.f (monic-of-degree coeff-f-top coeff-f-high)))
