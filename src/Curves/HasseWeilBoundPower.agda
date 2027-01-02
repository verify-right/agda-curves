{-# OPTIONS --safe --without-K #-}
-- Hasse–Weil bound for y² = X^(2g+1) + f₀(X) over a finite field F_q of odd characteristic, q = p^a, for every g:
--     (N₁ − q − 1)² ≤ (2g)²·q,   N₁ = #{affine points over F_q} + 1.
--
-- Hypotheses: F_q is a field on Fin (suc Q); p = 2k + 1 is prime, q = suc Q = p^a and p·1 = 0 in F (`charF`).
--   * `hasse-weil` additionally takes the base half h (q = 2h + 1) and −1 ≠ 1 (`neg`), so that the L-series
--     `Curves.HasseWeilLSeries` of a client is the same term. g = 0: `Curves.HasseWeilZeroFinal`;
--     g = g′ + 1: `Curves.HasseWeilOddBound.bound`.
--   * `FromCharacteristic.hasse-weil` derives h and `neg` once from p, k, a by `FiniteFieldOddFacts.Base`.
-- The prime field case (p = q, a = 1) is `Curves.HasseWeilBound`.
--
-- Proof. The point count over the extension of degree r + 1 is q^(r+1) + Sdiv (r+1)
-- (`LinearAlgebra.FiniteFieldQuadraticSumCountAll.count`, a character-sum identity). The point-estimate windows over
-- F_{q^(2(j+1))} (`Curves.PointEstimateFamily`, Bombieri–Stepanov with suc t = p^(a(j+1))) bound the power sums of
-- the L-polynomial, which gives the sharp trace bound (`Curves.SharpTraceHyperelliptic`).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Mult using () renaming (_×_ to mult)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; proj₁; proj₂)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Curves.RingCharacteristic using (rep; module MultRep)

module Curves.HasseWeilBoundPower (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (p k a : ℕ) (prime : Prime p) (p≡ : p ≡ suc (k + k)) (card : suc Q ≡ p ^ a)
  (charF : rep _⊕_ 𝟘 p 𝟙 ≡ 𝟘)
  where

open import Algebra.Polynomial.Base isFieldF using (Poly; coeff)
open import Algebra.Polynomial.DegreeBound isFieldF using (Below)
open MultRep isFieldF using (mult-rep)
import LinearAlgebra.FiniteFieldQuadraticSumCountAll as CountAll
import LinearAlgebra.FiniteFieldOddFacts as OF
import Curves.HasseWeilOddBound as OB
import Curves.HasseWeilZeroFinal as ZF
import Curves.HasseWeilLSeries

-- p·1 = 0 in the form of `Algebra.Properties.Semiring.Mult`.
charF-mult : mult (CommutativeRing.semiring (record { isCommutativeRing = isFieldF })) p 𝟙 ≡ 𝟘
charF-mult = trans (mult-rep p) charF

module Half (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙) where

  module LS (g : ℕ) (f₀ : Poly) =
    Curves.HasseWeilLSeries Q isFieldF inverseF 1≢0F h h>0 odd-F neg (g + g) (coeff f₀) g refl

  private
    module All (g : ℕ) (f₀ : Poly) =
      CountAll isFieldF inverseF 1≢0F p k a prime p≡ card charF-mult h h>0 odd-F neg (g + g) (coeff f₀) g refl

  -- The number of affine points of y² = X^(2g+1) + f₀(X) over the extension of degree r + 1.
  AA : ℕ → Poly → ℕ → ℕ
  AA g f₀ = All.AA g f₀

  count : ∀ g f₀ r → + AA g f₀ r ≡ + (suc Q ^ suc r) ℤ.+ LS.Sdiv g f₀ (suc r)
  count g f₀ r = trans (All.count g f₀ r) (cong (λ z → + (suc Q ^ suc r) ℤ.+ z)
    (sym (LS.Sdiv-def g f₀ (suc r))))

  -- N₁ = suc (AA g f₀ 0): the affine points over F_q and the point at infinity.
  hasse-weil : ∀ g f₀ → Below f₀ (suc (g + g)) →
    (suc (AA g f₀ 0) ⊖ (suc Q + 1)) ℤ.* (suc (AA g f₀ 0) ⊖ (suc Q + 1)) ℤ.≤ + ((g + g) * (g + g) * suc Q)
  hasse-weil zero f₀ b =
    ZF.hasse-weil-zero-final Q isFieldF inverseF 1≢0F p a prime card charF h h>0 odd-F neg f₀ (AA zero f₀) (count zero f₀)
  hasse-weil (suc g′) f₀ b = OB.bound Q isFieldF inverseF 1≢0F p k a prime p≡ card charF g′ h h>0 odd-F neg f₀ b

-- The base half h and −1 ≠ 1, computed once from p = 2k + 1 and q = p^a.
module FromCharacteristic where

  private
    module Odd = OF.Base isFieldF 1≢0F p k a p≡ card charF-mult

  h : ℕ
  h = proj₁ Odd.half-F

  open Half h (proj₁ (proj₂ Odd.half-F)) (proj₂ (proj₂ Odd.half-F)) Odd.neg-F public
