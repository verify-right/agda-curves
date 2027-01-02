{-# OPTIONS --safe --without-K #-}
-- The point-estimate windows of `Curves.ZetaSharpGcdOne` for y^m = f(x) over the fields F_{q^(2 suc j)}.
--
-- Data. A field F_q on Fin (suc Q) (`isFieldF`, `inverseF`, `1≢0F`) with q = suc Q = p^a (`card`) for a prime p
-- (`prime`) and p·1 = 0 (`charF`); m = suc m′ and d with gcd(m, d) = 1 (`cop`); a base polynomial f₀ with deg f₀ < d
-- (`f₀-below`); and, for each j, the number I j of points at infinity, with I j ≤ 1 (`I≤1`).
--
-- Field family. `Curves.ExtensionFieldFamily` gives, for each j, a field on Fin (suc (N j)) with
-- suc (N j) = q^(2 suc j), and the polynomial f j = f₀ mapped into it.
--
-- Output (`window`). With X j = #{affine points of y^m = f j(x)} + I j and s = q^(suc j),
--     X j ≤ q^(2 suc j) + C·s      and      q^(2 suc j) + 1 ≤ X j + C·s,
-- where C = Cn + 1 and Cn = Kt + Lt + 1, Kt = (2g+1) + B³, Lt = m′(2g+1) + B, B = (g+1)², g the genus of
-- `Curves.TwoMapSuperellipticBound` (the same for every j, since it depends on m′ and d only). This is
-- the hypothesis `window` of `Curves.ZetaSharpGcdOne.gcd-one-sharp-bound` with the constant suc Cn.
--
-- Proof. `Curves.PointEstimateDeltaOne.point-estimate` for the j-th field, with t = q^(suc j) − 1 and
-- suc t = p^(a · suc j) (`ExtensionFieldFamily.suct-pow`, from ^-*-assoc), followed by rewriting
-- suc (N j) = q^(2 suc j) and suc t = q^(suc j).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; proj₁; proj₂; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
import Data.Nat.Properties as NP
open import Data.List.Base using (length)
open import Curves.RingCharacteristic using (rep)

module Curves.PointEstimateFamily (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (p a : ℕ) (prime : Prime p) (card : suc Q ≡ p ^ a)
  (charF : rep _⊕_ 𝟘 p 𝟙 ≡ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  where

import Curves.ExtensionFieldFamily Q isFieldF inverseF 1≢0F p charF as EF
open import Algebra.Polynomial.Base isFieldF using (Poly)
open import Algebra.Polynomial.DegreeBound isFieldF using (Below)
import Curves.TwoMapSuperellipticBound
import Curves.PointEstimateDeltaOne

-- 2 · suc j = suc j + suc j.
two-eq : ∀ j → 2 * suc j ≡ suc j + suc j
two-eq j = cong (suc j +_) (NP.+-identityʳ (suc j))

-- q^(2 suc j) = suc (N j).
size-eq : ∀ j → suc (EF.Nj j) ≡ (suc Q) ^ (2 * suc j)
size-eq j = trans (EF.sucN j) (cong ((suc Q) ^_) (trans (EF.ℓ-eq j) (sym (two-eq j))))

module _ (f₀ : Poly) (f₀-below : Below f₀ d) (I : ℕ → ℕ) (I≤1 : ∀ j → I j ≤ 1) where

  module P = EF.Polynomial {d = d} f₀ f₀-below

  -- The j-th curve y^m = f j(x) over the j-th field.
  private
   module SB (j : ℕ) where
    open Curves.TwoMapSuperellipticBound (EF.Tr.isField j) (EF.Tr.inverse j) (EF.Tr.nontrivial j)
      m′ d d>0 cop (P.f j) (P.f-below j) public using (g; affine)

  private
   module PD (j : ℕ) = Curves.PointEstimateDeltaOne {N = EF.Nj j} (EF.Tr.isField j) (EF.Tr.inverse j)
    (EF.Tr.nontrivial j) m′ d d>0 cop (P.f j) (P.f-below j)

  -- Affine points: X j = #{affine points} + I j.
  X : ℕ → ℕ
  X j = length (SB.affine j) + I j

  -- The window constant Cn = Kt + Lt + 1 for the genus g = g(0); the genus is the same for every j.
  Kt : ℕ → ℕ
  Kt x = suc (x + x) + (suc x * suc x) * (suc x * suc x) * (suc x * suc x)

  Lt : ℕ → ℕ
  Lt x = m′ * suc (x + x) + suc x * suc x

  Cn : ℕ
  Cn = Kt (SB.g 0) + Lt (SB.g 0) + 1

  plus-one : ∀ x → x + 1 ≡ suc x
  plus-one x = trans (NP.+-suc x zero) (cong suc (NP.+-identityʳ x))

  eq-upper : ∀ j → suc (EF.Nj j) + suc Cn * suc (EF.tj j) ≡ (suc Q) ^ (2 * suc j) + suc Cn * (suc Q) ^ suc j
  eq-upper j = cong₂ _+_ (size-eq j) (cong (suc Cn *_) (EF.suct j))

  eq-lower : ∀ A j → A + suc Cn * suc (EF.tj j) ≡ A + suc Cn * (suc Q) ^ suc j
  eq-lower A j = cong (A +_) (cong (suc Cn *_) (EF.suct j))

  -- Rewriting the point-estimate of PointEstimateDeltaOne into the form of ZetaSharpGcdOne.
  le-window : ∀ {A C j} → A ≤ suc (EF.Nj j) + C * suc (EF.tj j) → C ≡ suc Cn →
    A ≤ (suc Q) ^ (2 * suc j) + suc Cn * (suc Q) ^ suc j
  le-window {A} {C} {j} h c = NP.≤-trans (subst (λ z → A ≤ suc (EF.Nj j) + z * suc (EF.tj j)) c h)
    (NP.≤-reflexive (eq-upper j))

  le-window-lower : ∀ {A C j} → suc (suc (EF.Nj j)) ≤ A + C * suc (EF.tj j) → C ≡ suc Cn →
    suc ((suc Q) ^ (2 * suc j)) ≤ A + suc Cn * (suc Q) ^ suc j
  le-window-lower {A} {C} {j} h c = NP.≤-trans (NP.≤-reflexive (sym (cong suc (size-eq j))))
    (NP.≤-trans (subst (λ z → suc (suc (EF.Nj j)) ≤ A + z * suc (EF.tj j)) c h)
      (NP.≤-reflexive (eq-lower A j)))

  -- The window of the j-th field, from PointEstimateDeltaOne.point-estimate with t = q^(suc j) − 1, e = suc j.
  point : ∀ j → (length (SB.affine j) + I j ≤ suc (EF.Nj j) + (Kt (SB.g j) + Lt (SB.g j) + 1 + 1) * suc (EF.tj j))
    × (suc (suc (EF.Nj j)) ≤ length (SB.affine j) + I j + (Kt (SB.g j) + Lt (SB.g j) + 1 + 1) * suc (EF.tj j))
  point j = PD.point-estimate j (EF.tj j) p (a * suc j) prime
    (trans (EF.MR.mult-rep j p) (EF.char-j j)) (EF.suct-pow {a} card j) (EF.square j) (I j) (I≤1 j)

  window : ∀ j → (X j ≤ (suc Q) ^ (2 * suc j) + suc Cn * (suc Q) ^ suc j) ×
    (suc ((suc Q) ^ (2 * suc j)) ≤ X j + suc Cn * (suc Q) ^ suc j)
  -- The genus does not depend on the field: SB.g j and SB.g 0 are the same term of the semigroup count.
  g-eq : ∀ j → SB.g j ≡ SB.g 0
  g-eq j = refl

  -- The constant of PointEstimateDeltaOne for the j-th field is suc Cn.
  const-eq : ∀ j → Kt (SB.g j) + Lt (SB.g j) + 1 + 1 ≡ suc Cn
  const-eq j = trans (plus-one (Kt (SB.g j) + Lt (SB.g j) + 1)) (cong (λ z → suc (Kt z + Lt z + 1)) (g-eq j))

  window j = le-window {j = j} (proj₁ (point j)) (const-eq j) , le-window-lower {j = j} (proj₂ (point j)) (const-eq j)
