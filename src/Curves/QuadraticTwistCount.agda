{-# OPTIONS --safe --without-K #-}
-- Twisting the affine count of y² = f(x) by a constant, over one extension K = F[X]/(g) = F_{qⁿ}, n = eg + 1.
--
-- Setting: F = F_q odd (q = 2h + 1, q = p^r, p prime), K of size qⁿ = 2H + 1, χ_F and χ_K the quadratic
-- characters, S(f) = Σ_{x ∈ K} #{y ∈ K : y² = f(x)} (`FiniteFieldTowerFibreSum.sum`).
--   * `norm-embed`: N_n(a) = aⁿ for a ∈ F, where N_n(x) = x^(1 + q + ⋯ + q^(n−1)).
--     Proof: induction with `FiniteFieldNormCharacter.norm-suc`, N_(n+1)(a) = a · N_n(a)^q, and a^q = a
--     (`FiniteFieldTower.Tower.embed-fixed`).
--   * `χK-embed`: χ_K(a) = χ_F(a)ⁿ, from `FiniteFieldExtensionCharacter.χ-norm` and `χF-pow`.
--   * `twist`: S(a·f) − qⁿ = χ_F(a)ⁿ · (S(f) − qⁿ) in ℤ, for every a ∈ F and f ∈ F[X].
--     Proof: S(f) − qⁿ = Σ_x χ_K(f x) (`FiniteFieldQuadraticSum.affine-count-χ`) and
--     χ_K(a · f x) = χ_K(a) χ_K(f x) (`χ-mul`). No hypothesis on a or f: for a = 0 both sides are 0.
-- No bijection on y is used: for a nonsquare a the fibres #{y : y² = a v} and #{y : y² = v} differ.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Chapter 5 (character sums).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃)
open import Data.List.Base using (List; []; length)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
import LinearAlgebra.FiniteFieldTower as FFT
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)
open import LinearAlgebra.FiniteFieldTowerPowers using (module Powers)

module Curves.QuadraticTwistCount {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin (suc q₀))) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : suc q₀ ≡ p ^ r)
  (char-F : TowerExtension.multF isFieldF inverseF 1≢0F g eg J p 𝟙 ≡ 𝟘)
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ q₀) (neg-F : (⊖ 𝟙) ≢ 𝟙)
  (H : ℕ) (H>0 : 0 ℕ.< H) (odd-K : H + H + 1 ≡ suc q₀ ^ suc eg)
  where

import Algebra.Polynomial.Base isFieldF as PF
import LinearAlgebra.FiniteFieldQuadraticSum as QSum
import LinearAlgebra.FiniteFieldTowerFibreSum isFieldF inverseF 1≢0F as TF

private
  import Algebra.Polynomial.Base
  import LinearAlgebra.FiniteFieldBaseChange
  import LinearAlgebra.QuadraticFibreSum
  import LinearAlgebra.FiniteFieldUnitsFin
  import LinearAlgebra.FiniteFieldQuadraticCharacter
  import LinearAlgebra.FiniteFieldNormCharacter
  import LinearAlgebra.FiniteFieldExtensionCharacter
  import Algebra.Properties.Monoid.Sum
  import Algebra.Properties.Semiring.Sum
  module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
  module PK = Algebra.Polynomial.Base TG.isField
  module BC = LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J
  module QS (f : PF.Poly) = QSum isFieldF inverseF 1≢0F g eg J p r prime card-F char-F f h h>0 odd-F neg-F H H>0 odd-K
  module Q0 = QS []
  module FS = LinearAlgebra.QuadraticFibreSum TG.isField TG.inverse TG.nontrivial
  module UF = LinearAlgebra.FiniteFieldUnitsFin {suc q₀} isFieldF inverseF 1≢0F
  module UK = LinearAlgebra.FiniteFieldUnitsFin {suc q₀ ^ suc eg} TG.isField TG.inverse TG.nontrivial
  module QK = LinearAlgebra.FiniteFieldQuadraticCharacter TG.isField FinP._≟_ TG.inverse TG.nontrivial
  module NC = LinearAlgebra.FiniteFieldNormCharacter TG.isField TG.inverse TG.nontrivial
  module EC = LinearAlgebra.FiniteFieldExtensionCharacter (TowerExtension.extension isFieldF inverseF 1≢0F g eg J)
  module FR = CommutativeRing (record { isCommutativeRing = isFieldF })
  module KR = CommutativeRing (record { isCommutativeRing = TG.isField })
  module PowK = Powers TG.isField
  module MS = Algebra.Properties.Monoid.Sum ℤP.+-0-monoid
  module SS = Algebra.Properties.Semiring.Sum ℤP.+-*-semiring


open import Algebra.Properties.CommutativeSemiring.Exp FR.commutativeSemiring using () renaming (_^_ to _^F_)
open import Algebra.Properties.CommutativeSemiring.Exp KR.commutativeSemiring using () renaming (_^_ to _^K_)

-- The quadratic character of F and integer powers.
χ : Fin (suc q₀) → ℤ
χ = Q0.χF

zpow : ℤ → ℕ → ℤ
zpow = Q0.zpow

private
  χK : TG.K → ℤ
  χK = Q0.χK

  len-F : length UF.units ≡ h + h
  len-F = UF.length-units-odd {h} (cong suc (sym odd-F))

  len-K : length UK.units ≡ H + H
  len-K = UK.length-units-odd {H} (trans (sym odd-K) (ℕP.+-comm (H + H) 1))

  neg-K : (TG.-K TG.1K) ≢ TG.1K
  neg-K e = neg-F (TG.embed-injective (trans (BC.embed-neg 𝟙)
    (trans (cong TG.-K_ TG.embed-one) (trans e (sym TG.embed-one)))))

  χK-mul : ∀ u v → χK (u TG.*K v) ≡ χK u ℤ.* χK v
  χK-mul = QK.χ-mul UK.unitList H H>0 len-K neg-K

-- N_n(a) = aⁿ for a ∈ F.
norm-embed : ∀ n a → NC.norm q₀ n (TG.embed a) ≡ TG.embed (a ^F n)
norm-embed zero a = sym TG.embed-one
norm-embed (suc n) a = begin
  NC.norm q₀ (suc n) e              ≡⟨ NC.norm-suc q₀ n e ⟩
  e TG.*K (NC.norm q₀ n e ^K suc q₀) ≡⟨ cong (λ z → e TG.*K (z ^K suc q₀)) (norm-embed n a) ⟩
  e TG.*K (TG.embed b ^K suc q₀)     ≡⟨ cong (e TG.*K_) fixed ⟩
  e TG.*K TG.embed b                 ≡⟨ sym (TG.embed-mul a b) ⟩
  TG.embed (a ⊗ b)                   ∎
  where
  open ≡-Reasoning
  e = TG.embed a
  b = a ^F n
  fixed : TG.embed b ^K suc q₀ ≡ TG.embed b
  fixed = trans (sym (PowK.pow≡^ (suc q₀) (TG.embed b))) (TG.embed-fixed b)

-- χ_K(a) = χ_F(a)ⁿ for a ∈ F.
χK-embed : ∀ a → χK (TG.embed a) ≡ zpow (χ a) (suc eg)
χK-embed a = trans (EC.χ-norm UF.unitList h h>0 len-F neg-F odd-F UK.unitList H H>0 len-K neg-K odd-K (TG.embed a) (a ^F suc eg)
  (sym (norm-embed (suc eg) a))) (Q0.χF-pow (suc eg) a)

private
  -- S(f) − qⁿ = Σ_x χ_K(f x).
  cancel : ∀ m s → (m ℤ.+ s) ℤ.- m ≡ s
  cancel m s = trans (cong (ℤ._- m) (ℤP.+-comm m s))
    (trans (ℤP.+-assoc s m (ℤ.- m)) (trans (cong (λ z → s ℤ.+ z) (ℤP.+-inverseʳ m)) (ℤP.+-identityʳ s)))

  S≡ : ∀ f → TF.sum g eg J f ≡ QS.affine-count f
  S≡ f = trans (TF.sum-def g eg J f) (FS.computation (BC.mapP f))

  char-sum : ∀ f → TF.sum g eg J f ℤ.- ℤ.+ (suc q₀ ^ suc eg) ≡ MS.sum (λ x → χK (PK.eval (BC.mapP f) x))
  char-sum f = trans (cong (ℤ._- ℤ.+ (suc q₀ ^ suc eg)) (trans (S≡ f) (QS.affine-count-χ f)))
    (cancel (ℤ.+ (suc q₀ ^ suc eg)) _)

  eval-· : ∀ a f x → PK.eval (BC.mapP (a PF.· f)) x ≡ TG.embed a TG.*K PK.eval (BC.mapP f) x
  eval-· a f x = trans (PK.eval-cong x (BC.map-· a f)) (PK.eval-· (TG.embed a) (BC.mapP f) x)

-- S(a·f) − qⁿ = χ_F(a)ⁿ · (S(f) − qⁿ).
twist : ∀ a f → TF.sum g eg J (a PF.· f) ℤ.- ℤ.+ (suc q₀ ^ suc eg)
              ≡ zpow (χ a) (suc eg) ℤ.* (TF.sum g eg J f ℤ.- ℤ.+ (suc q₀ ^ suc eg))
twist a f = trans (char-sum (a PF.· f))
  (trans (MS.sum-cong-≗ (λ x → trans (cong χK (eval-· a f x)) (χK-mul (TG.embed a) _)))
    (trans (sym (SS.*-distribˡ-sum (χK (TG.embed a)) (λ x → χK (PK.eval (BC.mapP f) x))))
      (cong₂ ℤ._*_ (χK-embed a) (sym (char-sum f)))))
