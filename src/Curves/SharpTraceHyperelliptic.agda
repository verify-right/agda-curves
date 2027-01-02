{-# OPTIONS --safe --without-K #-}
-- The sharp trace inequality (N₁ − q − 1)² ≤ (2g)²·q for y² = f(x), deg f = 2g+1, from point counts.
--
-- Data: the field F_q, the curve y² = f₀(x) with d = 2g+1 (g = suc g′; `cop` : Coprime 2 d is proved) and the
-- coarse windows of `Curves.PointEstimateFamily.window` at the even extensions r = 2(j+1).
--
-- Abstract hypotheses (not proved here):
--   * N r is the number of points over F_{q^r}; `N-even` : N (2(j+1)) = X j, where X j = #{affine (x,y) over
--     F_{q^(2(j+1))} with y² = f₀(x)} + 1 (one point at infinity, I j = 1 since deg f is odd). It stays a hypothesis
--     because N is abstract at odd r; it is the definition of N on even r;
--   * `power-sum`: for the numerator L = 1 + c₁T + … + c_{2g}T^{2g} (c₀ = 1, c₁ = z ∈ ℤ),
--       powerSum L r = −(N r − q^r − 1)   for all r ≥ 1.
-- Conclusion (`sharp-trace` = `hasse-weil-odd`; `hasse-weil-zero` for g = 0): (N 1 − q − 1)² ≤ (2g)²·q in ℤ. The windows only cover even r; the
-- case r = 1 is identified separately: powerSum L 1 = −c₁ (`powerSum-one`), so c₁ = N 1 − q − 1.
--
-- Interface: `Curves.SharpTraceFromPointCounts.Interface` (m = 2g−1, Q = q−1, Cn of the window).
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Divisibility using (_∣_; ∣1⇒≡1; ∣m+n∣m⇒∣n; ∣m⇒∣m*n)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Data.Product.Base using (∃; proj₁; proj₂; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ)
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Curves.RingCharacteristic using (rep)
open import Rational.IntegerEmbedding using (ι; -‿homo; injective)
import Data.Integer.Properties as ℤP
import Data.Rational.Properties as QP
import Data.Nat.Properties as NP
open import Curves.SharpTraceFromPointCounts
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
import Matrix.OrderedSymmetricForm as OSF
import Curves.PointEstimateFamily

module Curves.SharpTraceHyperelliptic (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (p a : ℕ) (prime : Prime p) (card : suc Q ≡ p ^ a)
  (charF : rep _⊕_ 𝟘 p 𝟙 ≡ 𝟘)
  (g′ : ℕ)
  where

private
  R = OSF.DiscreteOrderedField.commutativeRing ℚ-field
open import Polynomial.PowerSumRecursion R using (powerSum; powerSum-suc)
open import Polynomial.LogDerivative R using (series)
open import Arithmetic.IntegerTransport R using (fromℤ)

open import Algebra.Polynomial.Base isFieldF using (Poly)
open import Algebra.Polynomial.DegreeBound isFieldF using (Below)

-- 2 and the odd degree 2g+1 = 2(g′+1)+1 are coprime: a common divisor of 2(g′+1)+1 and 2 divides 2(g′+1), hence 1.
cop : Coprime 2 (suc (suc g′ + suc g′))
cop {d} (d∣2 , d∣n) = ∣1⇒≡1 (∣m+n∣m⇒∣n d∣n+ d∣even)
  where
  k = suc g′ + suc g′
  d∣even : d ∣ k
  d∣even = subst (d ∣_) (cong (λ x → suc g′ + x) (NP.+-identityʳ (suc g′))) (∣m⇒∣m*n (suc g′) d∣2)
  d∣n+ : d ∣ k + 1
  d∣n+ = subst (d ∣_) (NP.+-comm 1 k) d∣n

-- g = 0 (deg f = 1): L = 1 has no roots, all power sums vanish, so N₁ = q + 1 and (N₁ − q − 1)² ≤ 0.
hasse-weil-zero : (c : ℕ → ℚ) (c0 : c 0 ≡ 1ℚ) (N : ℕ → ℕ)
  (power-sum : ∀ r → powerSum (series 1 c) (suc r) ≡ ι ((suc Q ℕ.^ suc r + 1) ⊖ N (suc r))) →
  (N 1 ⊖ (suc Q + 1)) ℤ.* (N 1 ⊖ (suc Q + 1)) ℤ.≤ + 0
hasse-weil-zero c c0 N power-sum = subst (λ x → x ℤ.* x ℤ.≤ + 0) (sym n0) ℤP.≤-refl
  where
  p0 : powerSum (series 1 c) 1 ≡ ι (+ 0)
  p0 = trans (powerSum-suc (series 1 c) 0) refl

  a0 : (suc Q ℕ.^ 1 + 1) ⊖ N 1 ≡ + 0
  a0 = injective {(suc Q ℕ.^ 1 + 1) ⊖ N 1} {+ 0} (trans (sym (power-sum 0)) p0)

  n0 : N 1 ⊖ (suc Q + 1) ≡ + 0
  n0 = trans (ℤP.⊖-swap (N 1) (suc Q + 1)) (cong ℤ.-_ (subst (λ a → (a + 1) ⊖ N 1 ≡ + 0) (NP.*-identityʳ (suc Q)) a0))

module _ (f₀ : Poly) (f₀-below : Below f₀ (suc (suc g′ + suc g′)))
  -- N r: the number of points over F_{q^r}. The family `X` counts, for even r = 2(j+1), the affine points of
  -- y² = f₀(x) over F_{q^r} plus I j = 1 point at infinity (odd degree 2g+1: the unique point at infinity).
  (N : ℕ → ℕ)
  (c : ℕ → ℚ) (c0 : c 0 ≡ 1ℚ) (z : ℤ) (c1 : c 1 ≡ fromℤ z)
  where

  private
    module W0 = Curves.PointEstimateFamily Q isFieldF inverseF 1≢0F p a prime card charF 1 (suc (suc g′ + suc g′)) (s≤s z≤n) cop

    I : ℕ → ℕ
    I _ = 1

    I≤1 : ∀ j → I j ≤ 1
    I≤1 _ = NP.≤-refl

    X : ℕ → ℕ
    X = W0.X f₀ f₀-below I I≤1

    Cn : ℕ
    Cn = W0.Cn f₀ f₀-below I I≤1

    window = W0.window f₀ f₀-below I I≤1

  -- The count X j of affine points over F_{q^(2(j+1))} plus the point at infinity (hypothesis `N-even` identifies N with it).
  Xcount : ℕ → ℕ
  Xcount = X

  -- Degree bound n = 2g = suc m with g = suc g′, so m = 2g − 1.
  m : ℕ
  m = g′ + suc g′

  L = series (suc (suc m)) c

  module _
    (N-even : ∀ j → N (2 * suc j) ≡ Xcount j)
    (power-sum : ∀ r → powerSum L (suc r) ≡ ι ((suc Q ℕ.^ suc r + 1) ⊖ N (suc r)))
    where

    interface : Interface m Q Cn
    interface = record
      { c = c ; c0 = c0 ; z = z ; c1 = c1 ; count = N
      ; power-sum = λ j → power-sum (j + (suc j + 0))
      ; window-up = λ j → NP.≤-trans (NP.≤-reflexive (N-even j)) (proj₁ (window j))
      ; window-lo = λ j → NP.≤-trans (proj₂ (window j)) (NP.+-monoˡ-≤ _ (NP.≤-reflexive (sym (N-even j))))
      }

    private
      A₁ = suc Q + 1

      p₁ : powerSum L 1 ≡ ι (A₁ ⊖ N 1)
      p₁ = subst (λ a → powerSum L 1 ≡ ι (a + 1 ⊖ N 1)) (NP.*-identityʳ (suc Q)) (power-sum 0)

    -- p₁ = −c₁ (Newton's identity at r = 1; p₀ = 0).
    powerSum-one : powerSum L 1 ≡ ℚ.- c 1
    powerSum-one = trans (powerSum-suc L 0) (trans (cong₂ ℚ._+_ (cong ℚ.-_ (QP.+-identityʳ (c 1)))
      (cong ℚ.-_ (trans (QP.+-identityʳ _) (QP.*-zeroʳ (c 1))))) (QP.+-identityʳ (ℚ.- c 1)))


    -- c₁ = N₁ − q − 1, with N₁ the count at the base field.
    c1-count : z ≡ N 1 ⊖ A₁
    c1-count = injective {z} {N 1 ⊖ A₁} (trans (sym (trans c1 (fromℤ-ι z))) (QP.neg-injective
      (trans (sym powerSum-one) (trans p₁ (trans (cong ι (ℤP.⊖-swap A₁ (N 1))) (-‿homo (N 1 ⊖ A₁)))))))

    -- Sharp trace inequality: (N₁ − q − 1)² ≤ (2g)²·q, where 2g = suc m.
    sharp-trace : (N 1 ⊖ A₁) ℤ.* (N 1 ⊖ A₁) ℤ.≤ + (suc m * suc m * suc Q)
    sharp-trace = subst (λ x → x ℤ.≤ + (suc m * suc m * suc Q)) (cong₂ ℤ._*_ c1-count c1-count) (Interface.sharp-ℤ interface)

    -- Hasse–Weil for y² = f(x), deg f = 2g+1, g = suc g′: the sharp trace bound, with hypotheses `N-even` (the
    -- definition of N on even r as affine points + the point at infinity) and `power-sum` (the point-count identity).
    hasse-weil-odd : (N 1 ⊖ A₁) ℤ.* (N 1 ⊖ A₁) ℤ.≤ + (suc m * suc m * suc Q)
    hasse-weil-odd = sharp-trace
