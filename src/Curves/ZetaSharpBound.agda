{-# OPTIONS --safe --without-K #-}
-- From the divisor counts of a curve to the sharp trace bound (N₁ − q − 1)² ≤ 4g²q.
--
-- Data: naturals q = Q+1, h, g, C = Cn+1 and two sequences: B_d (closed points of degree d) and A_n (effective
-- divisors of degree n). Write N_r = Σ_{d∣r} d·B_d. The hypotheses are
--   `euler`: A_n is the coefficient of Tⁿ in ∏_{d≥1} (1−Tᵈ)^(−B_d) (`NumberTheory.FormalEulerProduct`);
--   `count`: A_n = h·(number of lines of 𝔽_qⁿ⁺¹⁻ᵍ) for n ≥ max(0, 2g−1)
--            (`LinearAlgebra.ProjectiveCount.lineCount`, (q−1)·lineCount q m = qᵐ − 1);
--   `point-estimate` (argument of `sharp-bound`): |N_{2j} − (q^{2j} + 1)| ≤ C·qʲ for j ≥ 1.
-- Conclusions, with P = Σ_{n≤2g} c_nTⁿ and Q(T) = (1−T)(1−qT) (`Curves.ZetaRationality`):
--   `zeta-rational`: Z·Q ≡ P modulo every T^(M+1), P(0) = 1;
--   `trace`:         a_r(P) = q^r + 1 − N_r for r ≥ 1, where Σ a_r Tʳ = −T·P′/P;
--   `sharp-bound`:   (N₁ − q − 1)² ≤ 4g²q.
-- The Euler product identity, the eventual count (Riemann–Roch and |Picⁿ| = h) and the point estimate are not proved.
-- No complex roots are used.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., 2009, Theorems 5.1.15 and 5.2.3.
module Curves.ZetaSharpBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.List.Base as List
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import LinearAlgebra.ProjectiveCount using (lineCount; lineCount-suc)
open import NumberTheory.FormalEulerProduct (DiscreteOrderedField.commutativeRing ℚ-field)
  using (pointCount; module Degree)
open import NumberTheory.FormalZetaRational (DiscreteOrderedField.commutativeRing ℚ-field) using (module Rational)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field)
  using (fromℕ; fromℤ; fromℕ-+; fromℕ-*; fromℤ-+; fromℤ-neg)
open import Polynomial.ListRing (DiscreteOrderedField.commutativeRing ℚ-field) using (Poly; coeff; hd; _*ₚ_)
open import Polynomial.LogDerivative (DiscreteOrderedField.commutativeRing ℚ-field) using (series)
open import Polynomial.ListTruncated (DiscreteOrderedField.commutativeRing ℚ-field) using (_≈[_]_)
open import Polynomial.PowerSumRecursion (DiscreteOrderedField.commutativeRing ℚ-field)
  using (powerSum; powerSum-suc; power; _⊛_)
open import Algebra.GraeffeGrowthBound ℚ-field using (∣_∣; abs-le; abs-ge; abs-ge-neg)
open import Matrix.TraceSquareBound ℚ-field using (_^_)
open import Matrix.SharpTraceRational using (sharp-trace-ℚ)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid (DiscreteOrderedField.commutativeRing ℚ-field))
  using (_×_)
import Curves.ZetaRationality (DiscreteOrderedField.commutativeRing ℚ-field) as Z

private
  R = DiscreteOrderedField.commutativeRing ℚ-field
  open Facts ℚ-field using (solve; _:=_; _:+_; _:*_; :-_; con; neg-neg)
    renaming (≤-refl to ≤ℚ-refl; ≤-trans to ≤ℚ-trans)
  open CommutativeRing R using (_+_; _*_; -_)

  ×-fromℕ : ∀ n → n × 1ℚ ≡ fromℕ n
  ×-fromℕ zero = refl
  ×-fromℕ (suc n) = cong (1ℚ +_) (×-fromℕ n)

  power-fromℕ : ∀ q n → power (fromℕ q) n ≡ fromℕ (q ℕ.^ n)
  power-fromℕ q zero = sym (CommutativeRing.+-identityʳ R 1ℚ)
  power-fromℕ q (suc n) = trans (cong (fromℕ q *_) (power-fromℕ q n)) (sym (fromℕ-* q (q ℕ.^ n)))

  geo-lineCount : ∀ p m → Z.geo (fromℕ (suc p)) m ≡ fromℕ (lineCount (suc p) m)
  geo-lineCount p zero = refl
  geo-lineCount p (suc m) = trans (cong (λ x → 1ℚ + fromℕ (suc p) * x) (geo-lineCount p m))
    (trans (cong (1ℚ +_) (sym (fromℕ-* (suc p) (lineCount (suc p) m))))
      (cong fromℕ (sym (lineCount-suc p m))))

  four : ∀ g q → (2 ℕ.* g) ℕ.* (2 ℕ.* g) ℕ.* q ≡ 4 ℕ.* g ℕ.* g ℕ.* q
  four = solve-∀

module Curve (Q h g : ℕ) (B A : ℕ → ℕ)
  (euler : ∀ M n → n ℕ.≤ M → coeff (Degree.zeta M B) n ≡ fromℕ (A n))
  (count : ∀ n → 2 ℕ.* g ∸ 1 ℕ.≤ n → A n ≡ h ℕ.* lineCount (suc Q) (suc n ∸ g)) where

  q : ℕ
  q = suc Q

  N : ℕ → ℕ
  N = pointCount B

  private
    counts : ∀ n → 2 ℕ.* g ∸ 1 ℕ.≤ n → fromℕ (A n) ≡ fromℕ h * Z.geo (fromℕ q) (suc n ∸ g)
    counts n n≥ = trans (cong fromℕ (count n n≥))
      (trans (fromℕ-* h _) (cong (fromℕ h *_) (sym (geo-lineCount Q (suc n ∸ g)))))

  open Z.Eventual (fromℕ q) (fromℕ h) g (λ n → fromℕ (A n)) counts public

  denominator : Poly
  denominator = Z.denominator (fromℕ q)

  private
    A0 : fromℕ (A 0) ≡ 1ℚ
    A0 = trans (sym (euler 0 0 z≤n)) (Degree.zeta-constant 0 B)

  numerator-one : hd numerator ≡ 1ℚ
  numerator-one = trans numerator-constant A0

  zeta-rational : ∀ M → Degree.zeta M B *ₚ denominator ≈[ suc M ] numerator
  zeta-rational M = series-rationality M (Degree.zeta M B) (euler M)

  -- a_r(P) = q^r + 1 − N_r.
  trace : ∀ r → powerSum numerator (suc r) ≡ (fromℕ (q ℕ.^ suc r) + 1ℚ) + - fromℕ (N (suc r))
  trace r = trans (solve 2 (λ a n → a := (a :+ n) :+ :- n) refl (powerSum numerator (suc r)) (fromℕ (N (suc r))))
    (cong (_+ - fromℕ (N (suc r))) (trans (cong (powerSum numerator (suc r) +_) (sym (×-fromℕ (N (suc r)))))
      (trans (Rational.rational-counts (suc r) B numerator denominator numerator-one refl (zeta-rational (suc r))
               (suc r) NP.≤-refl)
      (trans (Z.powerSum-Q (fromℕ q) r)
      (trans (cong (1ℚ +_) (power-fromℕ q (suc r))) (CommutativeRing.+-comm R 1ℚ (fromℕ (q ℕ.^ suc r))))))))

  private
    constant-action : ∀ (r : Poly) (s : ℕ → ℚ) → s 0 ≡ 0ℚ → (r ⊛ s) 0 ≡ 0ℚ
    constant-action List.[] s e = refl
    constant-action (a List.∷ r) s e = trans (cong (λ x → a * x + 0ℚ) e)
      (solve 1 (λ a → a :* con (ℤ.+ 0) :+ con (ℤ.+ 0) := con (ℤ.+ 0)) refl a)

  -- c₁ = −a₁(P) = N₁ − q − 1.
  linear-coefficient : coeff numerator 1 ≡ fromℕ (N 1) + - fromℕ (suc q)
  linear-coefficient = begin
    c                                             ≡⟨ solve 1 (λ c → c := :- (:- (c :+ con (ℤ.+ 0)) :+ :- con (ℤ.+ 0))) refl c ⟩
    - (- (c + 0ℚ) + - 0ℚ)                         ≡⟨ cong (λ z → - (- (c + 0ℚ) + - z))
                                                       (sym (constant-action (List.drop 1 numerator) (powerSum numerator) refl)) ⟩
    - (- (c + 0ℚ) + - (List.drop 1 numerator ⊛ powerSum numerator) 0)
                                                  ≡⟨ cong -_ (sym (powerSum-suc numerator 0)) ⟩
    - powerSum numerator 1                        ≡⟨ cong -_ (trace 0) ⟩
    - ((fromℕ (q ℕ.^ 1) + 1ℚ) + - n)              ≡⟨ cong (λ k → - ((fromℕ k + 1ℚ) + - n)) (NP.^-identityʳ q) ⟩
    - ((fromℕ q + 1ℚ) + - n)                      ≡⟨ solve 2 (λ x n → :- ((x :+ con (ℤ.+ 1)) :+ :- n) := n :+ :- (con (ℤ.+ 1) :+ x))
                                                       refl (fromℕ q) n ⟩
    n + - fromℕ (suc q)                           ∎
    where
    open ≡-Reasoning
    c = coeff numerator 1
    n = fromℕ (N 1)

  private
    t : ℚ
    t = fromℕ (N 1) + - fromℕ (suc q)

    Estimate : ℕ → Set
    Estimate Cn = ∀ j → ∣ fromℕ (N (2 ℕ.* suc j)) + - fromℕ (suc (q ℕ.^ (2 ℕ.* suc j))) ∣
                          ℚ.≤ fromℕ (suc Cn) ℚ.* fromℕ q ^ suc j

    even-power-sums : ∀ Cn → Estimate Cn → ∀ j →
      ∣ powerSum numerator (2 ℕ.* suc j) ∣ ℚ.≤ fromℕ (suc Cn) ℚ.* fromℕ q ^ suc j
    even-power-sums Cn estimate j = abs-le
      (subst (ℚ._≤ bound) (sym value) (≤ℚ-trans (abs-ge-neg x) (estimate j)))
      (subst (ℚ._≤ bound) (sym (trans (cong -_ value) (neg-neg x))) (≤ℚ-trans (abs-ge x) (estimate j)))
      where
      r = 2 ℕ.* suc j
      x = fromℕ (N r) + - fromℕ (suc (q ℕ.^ r))
      bound = fromℕ (suc Cn) * fromℕ q ^ suc j
      value : powerSum numerator r ≡ - x
      value = trans (trace (j ℕ.+ suc (j ℕ.+ 0)))
        (solve 2 (λ a n → (a :+ con (ℤ.+ 1)) :+ :- n := :- (n :+ :- (con (ℤ.+ 1) :+ a))) refl (fromℕ (q ℕ.^ r)) (fromℕ (N r)))

    -- The case 2g = m + 1 is the sharp trace bound; in genus 0 the coefficient c₁ vanishes.
    by-degree : ∀ Cn → Estimate Cn → ∀ d → d ≡ 2 ℕ.* g → t * t ℚ.≤ fromℕ (d ℕ.* d ℕ.* q)
    by-degree Cn estimate zero e = subst (λ z → z * z ℚ.≤ 0ℚ) (sym t≡0) ≤ℚ-refl
      where
      t≡0 : t ≡ 0ℚ
      t≡0 = trans (sym linear-coefficient) (trans (sym (rationality 1))
        (vanishing 1 (subst (ℕ._< 1) e (s≤s z≤n))))
    by-degree Cn estimate (suc m) e = subst (λ c → c * c ℚ.≤ fromℕ (suc m ℕ.* suc m ℕ.* q))
      (trans (rationality 1) linear-coefficient)
      (sharp-trace-ℚ m numeratorCoeff c-constant z c-linear Q Cn
        (subst (λ d → ∀ j → ∣ powerSum (series (suc d) numeratorCoeff) (2 ℕ.* suc j) ∣
                              ℚ.≤ fromℕ (suc Cn) ℚ.* fromℕ q ^ suc j)
          (sym e) (even-power-sums Cn estimate)))
      where
      c-constant : numeratorCoeff 0 ≡ 1ℚ
      c-constant = trans (Z.c-zero (fromℕ q) (λ n → fromℕ (A n))) A0
      z : ℤ
      z = ℤ.+ N 1 ℤ.- ℤ.+ suc q
      z-value : fromℤ z ≡ t
      z-value = trans (fromℤ-+ (ℤ.+ N 1) (ℤ.- (ℤ.+ suc q))) (cong (fromℕ (N 1) +_) (fromℤ-neg (ℤ.+ suc q)))
      c-linear : numeratorCoeff 1 ≡ fromℤ z
      c-linear = trans (rationality 1) (trans linear-coefficient (sym z-value))

  -- (N₁ − q − 1)² ≤ 4g²q.
  sharp-bound : ∀ Cn →
    (point-estimate : ∀ j → ∣ fromℕ (N (2 ℕ.* suc j)) + - fromℕ (suc (q ℕ.^ (2 ℕ.* suc j))) ∣
                              ℚ.≤ fromℕ (suc Cn) ℚ.* fromℕ q ^ suc j) →
    (fromℕ (N 1) + - fromℕ (suc q)) * (fromℕ (N 1) + - fromℕ (suc q)) ℚ.≤ fromℕ (4 ℕ.* g ℕ.* g ℕ.* q)
  sharp-bound Cn estimate = subst (λ k → t * t ℚ.≤ fromℕ k) (four g q) (by-degree Cn estimate (2 ℕ.* g) refl)
