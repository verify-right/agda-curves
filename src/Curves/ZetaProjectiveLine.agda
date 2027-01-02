{-# OPTIONS --safe --without-K #-}
-- The hypotheses of `Curves.ZetaSharpBound.Curve` hold for the divisor counts of the projective line.
--
-- Let q = Q+1. Over 𝔽_q the line has q+1 closed points of degree 1 and, for d ≥ 2, one closed point of degree d
-- for each monic irreducible polynomial of degree d. Here B_d is defined by the combinatorial count with the same
-- value: the number `lyndon q d` of primitive necklaces of length d over q letters, plus 1 when d = 1.
--   `points-one`:   B_1 = q+1;
--   `point-count`:  N_r = Σ_{d∣r} d·B_d = q^r+1 for r ≥ 1;
--   `euler`:        A_n = Σ_{i≤n} qⁱ is the coefficient of Tⁿ in ∏_{d≥1} (1−Tᵈ)^(−B_d);
--   `count`:        A_n = 1·lineCount q (n+1), so g = 0 and h = 1;
--   `estimate`:     |N_{2j} − (q^{2j}+1)| ≤ 1·qʲ;
--   `sharp-bound`:  (N_1 − q − 1)² ≤ 0.
-- q is any positive natural number; no field occurs. For a field on Fin q, `Curves.ZetaProjectiveLineClosedPoints`
-- proves that B_d counts the closed points of degree d and A_n the effective divisors of degree n.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 3.25 (Gauss count);
--   C. Moreau, Sur les permutations circulaires distinctes, 1872 (necklace count); M. Mustață, Zeta Functions in
--   Algebraic Geometry, Proposition 2.7, https://public.websites.umich.edu/~mmustata/zeta_book.pdf.
module Curves.ZetaProjectiveLine where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; _∣?_; 1∣_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Product.Base using (_,_)
import NumberTheory.DivisorMobius
import LinearAlgebra.ProjectiveCount
import Polynomial.PowerSumRecursion
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as ℚP
open import Data.List.Base using ([])
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import LinearAlgebra.ProjectiveCount using (lineCount)
open import NumberTheory.DivisorMobius using (Σ≤; divisorSum; restrict; restrict-yes; restrict-no)
open import Combinatorics.FinSum using (Σ; Σ-cong)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.Necklace using (lyndon; lyndon-divisor-sum)
open import NumberTheory.FormalEulerProduct (DiscreteOrderedField.commutativeRing ℚ-field)
  using (pointCount; module Degree)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field)
  using (fromℕ; fromℕ-+; fromℕ-*)
open import Polynomial.ListRing (DiscreteOrderedField.commutativeRing ℚ-field)
  using (Poly; coeff; const; hd; _*ₚ_; -ₚ_; _+ₚ_; _≈ₚ_; coeffs; at; coeff-+; coeff-neg)
import Polynomial.ListRing (DiscreteOrderedField.commutativeRing ℚ-field) as L
open import Polynomial.LogDerivative (DiscreteOrderedField.commutativeRing ℚ-field) using (series; coeff-series; ×1-*)
open import Polynomial.ListTruncated (DiscreteOrderedField.commutativeRing ℚ-field)
  using (_≈[_]_; agree; low; truncated)
open import Polynomial.PowerSumRecursion (DiscreteOrderedField.commutativeRing ℚ-field) using (powerSum; hd-*)
open import Algebra.GraeffeGrowthBound ℚ-field using (∣_∣; abs-le)
open import Matrix.TraceSquareBound ℚ-field using (_^_)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid (DiscreteOrderedField.commutativeRing ℚ-field))
  using (_×_)
import Curves.ZetaRationality (DiscreteOrderedField.commutativeRing ℚ-field) as Z
import Curves.ZetaSharpBound as Sharp

private
  R = DiscreteOrderedField.commutativeRing ℚ-field
  open CommutativeRing R using (_+_; _*_; -_)

  ----------------------------------------------------------------------
  -- Divisor sums of naturals.

  fin-sum : ∀ n (f : ℕ → ℕ) → Σ (suc n) (λ d → f (toℕ d)) ≡ f 0 ℕ.+ Σ≤ n f
  fin-sum zero f = refl
  fin-sum (suc n) f = cong (f 0 ℕ.+_) (trans (fin-sum n (λ m → f (suc m))) (shift n))
    where
    shift : ∀ k → f 1 ℕ.+ Σ≤ k (λ m → f (suc m)) ≡ Σ≤ (suc k) f
    shift zero = NP.+-identityʳ (f 1)
    shift (suc k) = trans (sym (NP.+-assoc (f 1) _ _)) (cong (ℕ._+ f (suc (suc k))) (shift k))

  bit-restrict : ∀ n f d → bit (does (d ∣? n)) ℕ.* f d ≡ restrict n f d
  bit-restrict n f d with d ∣? n
  ... | yes d∣n = NP.*-identityˡ (f d)
  ... | no _ = refl

  necklace-sum : ∀ q r → q ℕ.^ suc r ≡ divisorSum (suc r) (λ d → d ℕ.* lyndon q d)
  necklace-sum q r = trans (lyndon-divisor-sum q (suc r))
    (trans (Σ-cong {suc (suc r)} (λ d → bit-restrict (suc r) (λ e → e ℕ.* lyndon q e) (toℕ d)))
      (trans (fin-sum (suc r) (restrict (suc r) (λ e → e ℕ.* lyndon q e)))
        (cong (ℕ._+ divisorSum (suc r) (λ d → d ℕ.* lyndon q d)) zero-term)))
    where
    zero-term : restrict (suc r) (λ e → e ℕ.* lyndon q e) 0 ≡ 0
    zero-term with 0 ∣? suc r
    ... | yes _ = refl
    ... | no _ = refl

  ----------------------------------------------------------------------
  -- Rationals.

  nonneg : ∀ n → 0ℚ ℚ.≤ fromℕ n
  nonneg zero = ℚP.≤-refl
  nonneg (suc n) = ℚP.+-mono-≤ (ℚP.nonNegative⁻¹ 1ℚ) (nonneg n)

  positive : ∀ n → 0ℚ ℚ.< fromℕ (suc n)
  positive n = ℚP.+-mono-<-≤ (ℚP.positive⁻¹ 1ℚ) (nonneg n)

  ×-fromℕ : ∀ n → n × 1ℚ ≡ fromℕ n
  ×-fromℕ zero = refl
  ×-fromℕ (suc n) = cong (1ℚ +_) (×-fromℕ n)

  torsion-free : ∀ n x y → suc n × x ≡ suc n × y → x ≡ y
  torsion-free n x y e with DiscreteOrderedField.inverse ℚ-field (fromℕ (suc n))
                              (λ z → ℚP.<-irrefl (sym z) (positive n))
  ... | b , inv = trans (sym (back x)) (trans (cong (b *_) scaled) (back y))
    where
    open CommutativeRing R using (*-assoc; *-comm; *-identityˡ)
    a = fromℕ (suc n)
    mult : ∀ z → suc n × z ≡ a * z
    mult z = trans (sym (×1-* (suc n) z)) (cong (_* z) (×-fromℕ (suc n)))
    scaled : a * x ≡ a * y
    scaled = trans (sym (mult x)) (trans e (mult y))
    back : ∀ z → b * (a * z) ≡ z
    back z = trans (sym (*-assoc b a z)) (trans (cong (_* z) (trans (*-comm b a) inv)) (*-identityˡ z))

module Line (Q : ℕ) where

  q : ℕ
  q = suc Q

  B : ℕ → ℕ
  B zero = 0
  B (suc zero) = suc (lyndon q 1)
  B (suc (suc d)) = lyndon q (suc (suc d))

  A : ℕ → ℕ
  A n = lineCount q (suc n)

  points-one : B 1 ≡ suc q
  points-one = cong suc (sym (trans (sym (NP.*-identityʳ q))
    (trans (necklace-sum q 0) (NP.*-identityˡ (lyndon q 1)))))

  -- The extra point of degree 1 adds 1 to every divisor sum.
  private
    extra : ∀ r k → Σ≤ (suc k) (restrict (suc r) (λ d → d ℕ.* B d))
                    ≡ suc (Σ≤ (suc k) (restrict (suc r) (λ d → d ℕ.* lyndon q d)))
    extra r zero = trans (restrict-yes (suc r) (λ d → d ℕ.* B d) (1∣ suc r))
      (trans (NP.*-identityˡ (B 1))
        (cong suc (sym (trans (restrict-yes (suc r) (λ d → d ℕ.* lyndon q d) (1∣ suc r)) (NP.*-identityˡ (lyndon q 1))))))
    extra r (suc k) = cong₂ ℕ._+_ (extra r k)
      (NumberTheory.DivisorMobius.restrict-cong (suc r) {λ d → d ℕ.* B d} {λ d → d ℕ.* lyndon q d} (suc (suc k)) refl)

  point-count : ∀ r → pointCount B (suc r) ≡ suc (q ℕ.^ suc r)
  point-count r = trans (extra r r) (cong suc (sym (necklace-sum q r)))

  ----------------------------------------------------------------------
  -- The Euler product.

  count : ∀ n → 2 ℕ.* 0 ℕ.∸ 1 ℕ.≤ n → A n ≡ 1 ℕ.* lineCount q (suc n ℕ.∸ 0)
  count n _ = sym (NP.*-identityˡ (A n))

  euler : ∀ M n → n ℕ.≤ M → coeff (Degree.zeta M B) n ≡ fromℕ (A n)
  euler M n n≤M = trans (low zeta≈s n (s≤s n≤M)) (coeff-series (suc M) a n (s≤s n≤M))
    where
    open Degree M
    module T = CommutativeRing (truncated (suc M))

    a : ℕ → ℚ
    a m = fromℕ (A m)

    s D zetaB : Poly
    s = series (suc M) a
    D = Z.denominator (fromℕ q)
    zetaB = zeta B

    geo-line : ∀ m → Z.geo (fromℕ q) m ≡ fromℕ (lineCount q m)
    geo-line zero = refl
    geo-line (suc m) = trans (cong (λ x → 1ℚ + fromℕ q * x) (geo-line m))
      (trans (cong (1ℚ +_) (sym (fromℕ-* q (lineCount q m))))
        (cong fromℕ (sym (LinearAlgebra.ProjectiveCount.lineCount-suc Q m))))

    counts : ∀ m → 2 ℕ.* 0 ℕ.∸ 1 ℕ.≤ m → a m ≡ 1ℚ * Z.geo (fromℕ q) (suc m ℕ.∸ 0)
    counts m _ = sym (trans (CommutativeRing.*-identityˡ R _) (geo-line (suc m)))

    module E = Z.Eventual (fromℕ q) 1ℚ 0 a counts

    -- s·(1−T)(1−qT) = 1.
    A0 : hd E.numerator ≡ 1ℚ
    A0 = trans E.numerator-constant (trans (sym (geo-line 1))
      (trans (cong (1ℚ +_) (CommutativeRing.zeroʳ R (fromℕ q))) (CommutativeRing.+-identityʳ R 1ℚ)))

    numerator-one : E.numerator ≈ₚ const 1ℚ
    numerator-one = coeffs λ { zero → A0 ; (suc m) → refl }

    sD : s *ₚ D ≈[ suc M ] const 1ℚ
    sD = T.trans (E.series-rationality M s (λ m m≤M → coeff-series (suc M) a m (s≤s m≤M)))
      (agree λ m _ → at numerator-one m)

    -- T·Z′/Z = Σ (qⁿ+1)Tⁿ, the power sums of (1−T)(1−qT).
    logD-zeta : LogD zetaB (powerSums D)
    logD-zeta = logD-cong {zetaB} {zetaB} {countSeries (pointCount B)} {powerSums D} T.refl
      (agree λ m m<N → trans (coeff-series (suc M) (λ k → pointCount B k × 1ℚ) m m<N)
        (trans (value m) (sym (coeff-series (suc M) (powerSum D) m m<N))))
      (zeta-logD B)
      where
      value : ∀ m → pointCount B m × 1ℚ ≡ powerSum D m
      value zero = refl
      value (suc r) = trans (×-fromℕ (pointCount B (suc r)))
        (trans (cong fromℕ (point-count r))
          (sym (trans (Z.powerSum-Q (fromℕ q) r) (cong (1ℚ +_) (power-q (suc r))))))
        where
        power-q : ∀ k → Polynomial.PowerSumRecursion.power R (fromℕ q) k ≡ fromℕ (q ℕ.^ k)
        power-q zero = sym (CommutativeRing.+-identityʳ R 1ℚ)
        power-q (suc k) = trans (cong (fromℕ q *_) (power-q k)) (sym (fromℕ-* q (q ℕ.^ k)))

    zetaD : zetaB *ₚ D ≈[ suc M ] const 1ℚ
    zetaD = logD-determines torsion-free {zetaB *ₚ D} {const 1ℚ} {[]} refl
      (logD-cong {zetaB *ₚ D} {zetaB *ₚ D} {powerSums D +ₚ (-ₚ powerSums D)} {[]} T.refl
        (agree λ m _ → at (L.-ₚ-inverseʳ (powerSums D)) m)
        (logD-* {zetaB} {D} {powerSums D} { -ₚ powerSums D} logD-zeta (logD-poly D refl)))
      logD-one
      (trans (coeff-head (zetaB *ₚ D)) (hd-* zetaB D (trans (sym (coeff-head zetaB)) (zeta-constant B)) refl))

    zeta≈s : zetaB ≈[ suc M ] s
    zeta≈s = begin
      zetaB                 ≈⟨ T.sym (T.*-identityʳ zetaB) ⟩
      zetaB *ₚ const 1ℚ     ≈⟨ T.*-congˡ {zetaB} (T.sym (T.trans (T.*-comm D s) sD)) ⟩
      zetaB *ₚ (D *ₚ s)     ≈⟨ T.sym (T.*-assoc zetaB D s) ⟩
      (zetaB *ₚ D) *ₚ s     ≈⟨ T.*-congʳ {s} zetaD ⟩
      const 1ℚ *ₚ s         ≈⟨ T.*-identityˡ s ⟩
      s                     ∎
      where open import Relation.Binary.Reasoning.Setoid T.setoid

  open Sharp.Curve Q 1 0 B A euler count public
    using (N; zeta-rational; trace; sharp-bound)

  -- The point estimate holds with C = 1: the difference vanishes.
  estimate : ∀ j → ∣ fromℕ (N (2 ℕ.* suc j)) + - fromℕ (suc (q ℕ.^ (2 ℕ.* suc j))) ∣
                     ℚ.≤ fromℕ 1 ℚ.* fromℕ q ^ suc j
  estimate j = abs-le
    (subst (ℚ._≤ bound) (sym zero-difference) positive-bound)
    (subst (λ x → ℚ.- x ℚ.≤ bound) (sym zero-difference) positive-bound)
    where
    r = 2 ℕ.* suc j
    bound = fromℕ 1 * fromℕ q ^ suc j
    zero-difference : fromℕ (N r) + - fromℕ (suc (q ℕ.^ r)) ≡ 0ℚ
    zero-difference = trans (cong (λ n → fromℕ n + - fromℕ (suc (q ℕ.^ r))) (point-count (j ℕ.+ suc (j ℕ.+ 0))))
      (CommutativeRing.-‿inverseʳ R (fromℕ (suc (q ℕ.^ r))))
    power-nonneg : ∀ k → fromℕ q ^ k ≡ fromℕ (q ℕ.^ k)
    power-nonneg zero = sym (CommutativeRing.+-identityʳ R 1ℚ)
    power-nonneg (suc k) = trans (cong (fromℕ q *_) (power-nonneg k)) (sym (fromℕ-* q (q ℕ.^ k)))
    positive-bound : 0ℚ ℚ.≤ bound
    positive-bound = subst (0ℚ ℚ.≤_)
      (sym (trans (cong (fromℕ 1 *_) (power-nonneg (suc j))) (sym (fromℕ-* 1 (q ℕ.^ suc j)))))
      (nonneg (1 ℕ.* q ℕ.^ suc j))

  sharp-bound-line : (fromℕ (N 1) + - fromℕ (suc q)) * (fromℕ (N 1) + - fromℕ (suc q))
                       ℚ.≤ fromℕ (4 ℕ.* 0 ℕ.* 0 ℕ.* q)
  sharp-bound-line = sharp-bound 0 estimate
