{-# OPTIONS --safe --without-K #-}
-- The zeta series of a sequence of point counts, over ℚ.
--
-- N r is the number of points over the extension of degree r + 1. `zeta N` is the coefficient sequence of
--     Z(T) = exp(Σ_{r≥1} N_{r−1} Tʳ/r),
-- computed by z₀ = 1, (n+1)·z_{n+1} = Σ_{i≤n} Nᵢ·z_{n−i} (`zeta-isExp`).
--   `zeta-unique`:  no other rational sequence satisfies these equations;
--   `zeta-powers`:  zₙ is the coefficient of Tⁿ in Σ_{k≤M} Fᵏ/k!, F = Σ_{1≤r≤M} (N_{r−1}/r)·Tʳ, for every M ≥ n;
--   `rational`:     if c₀ = 1, cₙ = 0 for n > m, and the power sums of P = Σ_{n≤m} cₙTⁿ are q^(r+1) + 1 − N r, then
--                   (1−T)(1−qT)·Z = P, coefficient by coefficient (`Curves.ZetaFromPowerSums.rational` over ℚ).
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., 2009, Corollary 5.1.16.
module Curves.PointCountZeta where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
import Data.Integer.Properties as ℤP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Rational.IntegerEmbedding using (ι; +-homo; *-homo; -‿homo; injective)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
import Matrix.OrderedSymmetricForm as OSF

-- ℚ with the ring structure of `ℚ-field`.
R : CommutativeRing _ _
R = OSF.DiscreteOrderedField.commutativeRing ℚ-field

open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid R) using () renaming (_×_ to _·ℕ_)
open import Algebra.Properties.AbelianGroup ℤP.+-0-abelianGroup using (xyx⁻¹≈y)
open import Polynomial.ListRing R using (Poly; coeff)
open import Polynomial.PowerSumRecursion R using (Series; _⊛_; powerSum; power)
open import Polynomial.LogDerivative R using (series; coeff-series)
open import Curves.ZetaRationality R using (denominator)
open import Curves.FormalExponential R using (IsExp; module Reciprocals)
import Curves.ZetaFromPowerSums R as FromPowerSums

private
  ·ℕ-one : ∀ n → n ·ℕ 1ℚ ≡ ι (+ n)
  ·ℕ-one zero = refl
  ·ℕ-one (suc n) = trans (cong (1ℚ ℚ.+_) (·ℕ-one n)) (sym (+-homo (+ 1) (+ n)))

  nonzero : ∀ n → ι (+ suc n) ≢ 0ℚ
  nonzero n e with injective {+ suc n} {+ 0} e
  ... | ()

  inverse : ∀ n → _
  inverse n = OSF.DiscreteOrderedField.inverse ℚ-field (ι (+ suc n)) (nonzero n)

-- 1/(n+1).
recip : ℕ → ℚ
recip n = proj₁ (inverse n)

private
  recip-inverse : ∀ n → suc n ·ℕ recip n ≡ 1ℚ
  recip-inverse n = trans (sym (×1-* (suc n) (recip n))) (trans (cong (ℚ._* recip n) (·ℕ-one (suc n))) (proj₂ (inverse n)))
    where open import Polynomial.LogDerivative R using (×1-*)

  module E = Reciprocals recip recip-inverse

embed : (ℕ → ℕ) → Series
embed N r = ι (+ N r)

zeta : (ℕ → ℕ) → Series
zeta N = E.expSeries (embed N)

zeta-isExp : ∀ N → IsExp (embed N) (zeta N)
zeta-isExp N = E.expSeries-isExp (embed N)

zeta-unique : ∀ N {z} → IsExp (embed N) z → ∀ n → z n ≡ zeta N n
zeta-unique N {z} e = E.isExp-unique {embed N} {z} {zeta N} e (zeta-isExp N)

zeta-powers : ∀ N M n → n ≤ M → zeta N n ≡ coeff (E.expSum (E.exponent M (embed N)) M) n
zeta-powers N = E.expSeries-powers (embed N)

private
  power-ι : ∀ q k → power (ι (+ q)) k ≡ ι (+ (q ^ k))
  power-ι q zero = refl
  power-ι q (suc k) = trans (cong (ι (+ q) ℚ.*_) (power-ι q k))
    (trans (sym (*-homo (+ q) (+ (q ^ k)))) (cong ι (sym (ℤP.pos-* q (q ^ k)))))

  -- n = (1 + x) − ((x + 1) − n).
  solve-count : ∀ x n → + n ≡ (+ 1 ℤ.+ + x) ℤ.+ ℤ.- ((x ℕ.+ 1) ⊖ n)
  solve-count x n = sym (trans (cong₂ ℤ._+_ (cong +_ (NP.+-comm 1 x))
      (trans (sym (ℤP.⊖-swap n (x ℕ.+ 1))) (sym (ℤP.m-n≡m⊖n n (x ℕ.+ 1)))))
    (trans (sym (ℤP.+-assoc (+ (x ℕ.+ 1)) (+ n) (ℤ.- + (x ℕ.+ 1)))) (xyx⁻¹≈y (+ (x ℕ.+ 1)) (+ n))))

  count-ι : ∀ q r n → ι (+ n) ≡ (1ℚ ℚ.+ power (ι (+ q)) (suc r)) ℚ.+ ℚ.- ι ((q ^ suc r ℕ.+ 1) ⊖ n)
  count-ι q r n = trans (cong ι (solve-count x n)) (trans (+-homo (+ 1 ℤ.+ + x) (ℤ.- w))
    (cong₂ ℚ._+_ (trans (+-homo (+ 1) (+ x)) (cong (1ℚ ℚ.+_) (sym (power-ι q (suc r))))) (-‿homo w)))
    where
    x = q ^ suc r
    w = (x ℕ.+ 1) ⊖ n

  coeff-series-high : ∀ M (f : Series) n → M ≤ n → coeff (series M f) n ≡ 0ℚ
  coeff-series-high zero f n _ = refl
  coeff-series-high (suc M) f (suc n) (ℕ.s≤s M≤n) = coeff-series-high M (λ i → f (suc i)) n M≤n

rational : ∀ q m (c : Series) N → c 0 ≡ 1ℚ → (∀ n → m < n → c n ≡ 0ℚ) →
  (∀ r → powerSum (series (suc m) c) (suc r) ≡ ι ((q ^ suc r ℕ.+ 1) ⊖ N r)) →
  ∀ n → (denominator (ι (+ q)) ⊛ zeta N) n ≡ c n
rational q m c N c0 vanishes sums n = trans
  (FromPowerSums.rational E.torsion-free (ι (+ q)) (series (suc m) c) c0 {embed N} {zeta N} (zeta-isExp N)
    (λ r → trans (count-ι q r (N r)) (cong (λ x → (1ℚ ℚ.+ power (ι (+ q)) (suc r)) ℚ.+ ℚ.- x) (sym (sums r)))) n)
  (coefficient (n NP.<? suc m))
  where
  coefficient : _ → coeff (series (suc m) c) n ≡ c n
  coefficient (yes n≤m) = coeff-series (suc m) c n n≤m
  coefficient (no n≰m) = trans (coeff-series-high (suc m) c n (NP.≮⇒≥ n≰m)) (sym (vanishes n (NP.≮⇒≥ n≰m)))
