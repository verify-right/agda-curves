{-# OPTIONS --safe --without-K #-}
-- The window count `Curves.PointEstimateFamily.X` of y² = X^d + f₀ over F_{q^(2(j+1))}, for the quadratic case m = 2 and
-- I = 1 (one point at infinity), in terms of the closed-form count over the tower field `Ext (k j)`.
--
-- `Curves.ExtensionFieldFamily` builds the j-th field as `Ext (k j)` (`LinearAlgebra.FiniteFieldMonicTower`) moved along the
-- bijection `finite j`. `Curves.ExtensionAffineCount.Curve.length-affine` applies to this data, so no uniqueness
-- theorem for finite fields is needed. Given AA with AA (k j) the affine count over `Ext (k j)` (`countE`), the hypothesis
-- `X≡` of `Curves.HasseWeilOddFinal` follows.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _^_; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (length)
open import Data.Product.Base using (∃; Σ; proj₁; proj₂)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Curves.RingCharacteristic using (rep)
import Curves.ExtensionAffineCount as G

module Curves.ExtensionAffineCountWindow (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (p a : ℕ) (prime : Prime p) (card : suc Q ≡ p ^ a)
  (charF : rep _⊕_ 𝟘 p 𝟙 ≡ 𝟘)
  (d : ℕ) (d>0 : 0 < d) (cop : Coprime 2 d)
  (f₀ : Poly isFieldF) (f₀-below : Below isFieldF f₀ d)
  where

import Curves.ExtensionFieldFamily Q isFieldF inverseF 1≢0F p charF as EF
import Curves.PointEstimateFamily Q isFieldF inverseF 1≢0F p a prime card charF 1 d d>0 cop as W
module P = EF.Polynomial {d = d} f₀ f₀-below

I : ℕ → ℕ
I _ = 1

I≤1 : ∀ j → I j ≤ 1
I≤1 _ = NP.≤-refl


-- The window curve over the j-th field: its number of affine points, the affine count over `Ext (k j)`, and their equality.
pkg : ∀ j → Σ ℕ (λ L → Σ ℤ (λ C → ℤ.+ L ≡ C))
pkg j = G.Curve.result isFieldF inverseF 1≢0F d d>0 cop f₀ f₀-below (EF.E.isField j) (EF.E.inverse j)
  (EF.E.nontrivial j) (EF.finite j) (EF.E.embed j) (EF.E.embed-add j) (EF.E.embed-zero j) (EF.E.embed-one j)
  (EF.Tr.isField j) (EF.Tr.inverse j) (EF.Tr.nontrivial j) (EF.Tr.encode-+ j) (EF.Tr.encode-* j) refl refl (P.f j) refl
  (P.f-below j)

lenE : ℕ → ℕ
lenE j = proj₁ (pkg j)

-- The affine count of y² = X^d + f₀ over `Ext (k j)`.
countE : ℕ → ℤ
countE j = proj₁ (proj₂ (pkg j))

length-affine : ∀ j → ℤ.+ lenE j ≡ countE j
length-affine j = proj₂ (proj₂ (pkg j))

X-len : ∀ j → W.X f₀ f₀-below I I≤1 j ≡ lenE j + 1
X-len j = refl

idx : ∀ j → j + (suc j + 0) ≡ EF.k j
idx j = trans (cong (j +_) (NP.+-identityʳ (suc j))) (NP.+-suc j j)

-- Hypothesis `X≡` of `Curves.HasseWeilOddFinal`.
X≡ : (AA : ℕ → ℕ) → (∀ j → ℤ.+ AA (EF.k j) ≡ countE j) →
  ∀ j → W.X f₀ f₀-below I I≤1 j ≡ suc (AA (j + (suc j + 0)))
X≡ AA AA≡ j = trans (X-len j) (trans (NP.+-comm (lenE j) 1)
  (cong suc (trans (ℤP.+-injective (trans (length-affine j) (sym (AA≡ j)))) (cong AA (sym (idx j))))))
