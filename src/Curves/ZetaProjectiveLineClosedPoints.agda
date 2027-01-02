{-# OPTIONS --safe --without-K #-}
-- The zeta function of the projective line, with B_d the number of closed points of degree d.
--
-- Let F be a field on Fin q, q = Q+1, and let `count d` be the number of closed points of degree d of P¹ over F:
-- monic irreducible polynomials of degree d, and ∞ for d = 1 (`Curves.ProjectiveLineClosedPoints`).
--   `point-count`:       Σ_{d∣r} d·count d = q^r+1 for r ≥ 1;
--   `euler`:             the coefficient of Tⁿ in Z = ∏_{d≥1} (1−Tᵈ)^(−count d) is lineCount q (n+1) = Σ_{i≤n} qⁱ;
--   `zeta-rational`:     Z·(1−T)(1−qT) = 1, modulo every T^(M+1);
--   `effective-divisors`: the effective divisors of degree n on the closed points of degree at most k, for any k ≥ n,
--                        are in bijection with Fin (lineCount q (n+1)).
-- An effective divisor is a list of multiplicities, one for each entry of `listed k`, which contains every closed
-- point of degree at most k once; a point of degree above n has multiplicity 0 (`Curves.EffectiveDivisors`).
-- The hypotheses are the field axioms. The closed points are defined by the standard description above, not derived
-- from a scheme. Proof: count d is the B_d of `Curves.ZetaProjectiveLine` by the Gauss count.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 3.25; M. Mustață, Zeta Functions in
--   Algebraic Geometry, Proposition 2.7, https://public.websites.umich.edu/~mmustata/zeta_book.pdf.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.ZetaProjectiveLineClosedPoints {Q : ℕ}
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (zero)
import Data.Nat.Properties as NP
open import Data.List.Base using (map)
open import Data.Product.Base using (proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as ℚP
open import Function.Bundles using (_↔_)
open import Function.Properties.Inverse using (↔-sym)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Group
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import LinearAlgebra.ProjectiveCount using (lineCount)
open import NumberTheory.DivisorMobius using (Σ≤-cong; restrict-cong)
open import NumberTheory.FormalEulerProduct (DiscreteOrderedField.commutativeRing ℚ-field)
  using (pointCount; module Degree)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field) using (fromℕ)
open import Polynomial.ListRing (DiscreteOrderedField.commutativeRing ℚ-field) using (coeff; const; _*ₚ_; at; coeffs; _≈ₚ_)
open import Polynomial.ListTruncated (DiscreteOrderedField.commutativeRing ℚ-field) using (_≈[_]_; agree; truncated)
open import Curves.EffectiveDivisors using (Divisor; divisorCount; size; truncation) renaming (enumerate to divisors)
open import Curves.ZetaSharpBoundDivisors using (euler-divisorCount)
import Curves.ZetaRationality (DiscreteOrderedField.commutativeRing ℚ-field) as Z
import Curves.ZetaSharpBound as Sharp
import Curves.ZetaProjectiveLine
open import Curves.ProjectiveLineClosedPoints isField inverse nontrivial
  using (count; count-one; count-lyndon; listed; weight; degrees-listed)

private
  module P = Curves.ZetaProjectiveLine.Line Q

  q : ℕ
  q = suc Q

  count≡B : ∀ d → count d ≡ P.B d
  count≡B zero = refl
  count≡B (suc zero) = count-one
  count≡B (suc (suc e)) = count-lyndon e

  pointCount-cong : ∀ {B B′ : ℕ → ℕ} → (∀ d → B d ≡ B′ d) → ∀ n → pointCount B n ≡ pointCount B′ n
  pointCount-cong {B} {B′} eq n = Σ≤-cong n λ d _ _ →
    restrict-cong n {λ e → e ℕ.* B e} {λ e → e ℕ.* B′ e} d (cong (d ℕ.*_) (eq d))

  euler-cong : ∀ M {B B′ : ℕ → ℕ} → (∀ d → B d ≡ B′ d) → ∀ k → Degree.euler M B k ≡ Degree.euler M B′ k
  euler-cong M eq zero = refl
  euler-cong M eq (suc k) = cong₂ _*ₚ_ (euler-cong M eq k) (cong (Degree.power M (Degree.geometric M (suc k))) (eq (suc k)))

  nonneg : ∀ n → 0ℚ ℚ.≤ fromℕ n
  nonneg zero = ℚP.≤-refl
  nonneg (suc n) = ℚP.+-mono-≤ (ℚP.nonNegative⁻¹ 1ℚ) (nonneg n)

  positive : ∀ n → 0ℚ ℚ.< fromℕ (suc n)
  positive n = ℚP.+-mono-<-≤ (ℚP.positive⁻¹ 1ℚ) (nonneg n)

  fromℕ-injective : ∀ m n → fromℕ m ≡ fromℕ n → m ≡ n
  fromℕ-injective zero zero _ = refl
  fromℕ-injective zero (suc n) e = ⊥-elim (ℚP.<-irrefl e (positive n))
  fromℕ-injective (suc m) zero e = ⊥-elim (ℚP.<-irrefl (sym e) (positive m))
  fromℕ-injective (suc m) (suc n) e = cong suc (fromℕ-injective m n
    (Algebra.Properties.Group.∙-cancelˡ ℚP.+-0-group 1ℚ (fromℕ m) (fromℕ n) e))

point-count : ∀ r → pointCount count (suc r) ≡ suc (q ℕ.^ suc r)
point-count r = trans (pointCount-cong count≡B (suc r)) (P.point-count r)

euler : ∀ M n → n ℕ.≤ M → coeff (Degree.zeta M count) n ≡ fromℕ (lineCount q (suc n))
euler M n n≤M = trans (cong (λ z → coeff z n) (euler-cong M count≡B M)) (P.euler M n n≤M)

private
  module C = Sharp.Curve Q 1 0 count P.A euler P.count

  numerator-one : C.numerator ≈ₚ const 1ℚ
  numerator-one = coeffs λ { zero → C.numerator-one ; (suc m) → refl }

-- Z.denominator x = (1−T)(1−xT).
zeta-rational : ∀ M → Degree.zeta M count *ₚ Z.denominator (fromℕ q) ≈[ suc M ] const 1ℚ
zeta-rational M = CommutativeRing.trans (truncated (suc M)) (C.zeta-rational M) (agree λ m _ → at numerator-one m)

------------------------------------------------------------------------
-- Effective divisors.

divisor-count : ∀ n → divisorCount count n ≡ lineCount q (suc n)
divisor-count n = fromℕ-injective _ _
  (trans (sym (euler-divisorCount count n n NP.≤-refl)) (euler n n NP.≤-refl))

effective-divisors : ∀ k n → n ℕ.≤ k → Divisor (map weight (listed k)) n ↔ Fin (lineCount q (suc n))
effective-divisors k n n≤k = subst (λ c → Divisor ds n ↔ Fin c) size-value (↔-sym (proj₂ (divisors ds n)))
  where
  ds = map weight (listed k)
  size-value : size ds n ≡ lineCount q (suc n)
  size-value = trans (cong (λ es → size es n) (degrees-listed k)) (trans (truncation count n k n≤k) (divisor-count n))
