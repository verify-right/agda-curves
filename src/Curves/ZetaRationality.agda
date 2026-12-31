{-# OPTIONS --safe --without-K #-}
-- An eventually geometric divisor count makes the formal zeta function rational.
--
-- Let A be a sequence in a commutative ring, q and h elements, g a natural number and G(m) = Σ_{i<m} qⁱ. Assume
--     A_n = h·G(n+1−g)   for n ≥ max(0, 2g−1).
-- With Q = (1−T)(1−qT) and c = Q ⊛ A, that is c_n = A_n − (q+1)·A_{n−1} + q·A_{n−2} with A_{−1} = A_{−2} = 0:
--   `recurrence`:  c_{n+2} = 0 for n ≥ max(0, 2g−1);
--   `vanishing`:   c_n = 0 for n > 2g;
--   `rationality`: Q·ΣA_nT^n = P, where P = Σ_{n≤2g} c_nT^n, coefficient by coefficient;
--   `series-rationality`: Z·Q ≡ P mod T^(M+1) for every Z that agrees with A up to degree M;
--   `numerator-constant`: c_0 = A_0;
--   `powerSum-Q`:  the power sums of Q are 1 + qⁿ.
-- The eventual count is a hypothesis: nothing here proves Riemann–Roch or the finiteness of Pic⁰.
-- Reference: R. Griffon, Riemann–Roch and the Rationality of Zeta, Theorem 4.21; H. Stichtenoth, Algebraic Function
--   Fields and Codes, 2nd ed., 2009, Theorem 5.1.15.
open import Algebra.Bundles using (CommutativeRing)
module Curves.ZetaRationality {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Data.Integer.Base using (+_)
open import Polynomial.ListRing R using (Poly; coeff; coeffs; at; hd; _*ₚ_; _≈ₚ_)
import Polynomial.ListRing R as L
open import Polynomial.ListTruncated R using (_≈[_]_; agree)
open import Polynomial.PowerSumRecursion R
  using (Series; _⊛_; delay; ⊛-coeff; ⊛-local; powerSum; powerSum-cong; powerSum-factors; factors; linear; power)
open import Polynomial.LogDerivative R using (series; coeff-series)
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
import Relation.Binary.Reasoning.Setoid setoid as ≈-Reasoning

-- (1 − T)(1 − qT).
denominator : Carrier → Poly
denominator q = 1# ∷ - (1# + q) ∷ q ∷ []

geo : Carrier → ℕ → Carrier
geo q zero = 0#
geo q (suc m) = 1# + q * geo q m

private
  delay-nil : ∀ (A : Series) n → delay ([] ⊛ A) n ≈ 0#
  delay-nil A zero = refl
  delay-nil A (suc n) = refl

  geo-recurrence : ∀ q h m →
    1# * (h * geo q (suc (suc m))) + (- (1# + q) * (h * geo q (suc m)) + q * (h * geo q m)) ≈ 0#
  geo-recurrence q h m = solve 3 (λ q h x →
    let y = con (+ 1) :+ q :* x
        z = con (+ 1) :+ q :* y
    in con (+ 1) :* (h :* z) :+ (:- (con (+ 1) :+ q) :* (h :* y) :+ q :* (h :* x)) := con (+ 0)) refl q h (geo q m)

  coeff-series-high : ∀ N f n → N ≤ n → coeff (series N f) n ≈ 0#
  coeff-series-high zero f n _ = refl
  coeff-series-high (suc N) f (suc n) (s≤s N≤n) = coeff-series-high N (λ m → f (suc m)) n N≤n

c-zero : ∀ q (A : Series) → (denominator q ⊛ A) 0 ≈ A 0
c-zero q A = trans (+-identityʳ _) (*-identityˡ _)

c-one : ∀ q (A : Series) → (denominator q ⊛ A) 1 ≈ A 1 + - (1# + q) * A 0
c-one q A = +-cong (*-identityˡ _) (+-identityʳ _)

c-suc-suc : ∀ q (A : Series) n →
  (denominator q ⊛ A) (suc (suc n)) ≈ 1# * A (suc (suc n)) + (- (1# + q) * A (suc n) + q * A n)
c-suc-suc q A n = +-congˡ (+-congˡ (trans (+-congˡ (delay-nil A n)) (+-identityʳ _)))

denominator-factors : ∀ q → denominator q ≈ₚ factors (1# ∷ q ∷ [])
denominator-factors q = coeffs λ
  { zero → solve 1 (λ q → con (+ 1) := con (+ 1) :* (con (+ 1) :* con (+ 1) :+ con (+ 0)) :+ con (+ 0)) refl q
  ; (suc zero) → solve 1 (λ q → :- (con (+ 1) :+ q) :=
      con (+ 1) :* (:- q :* con (+ 1) :+ con (+ 0)) :+ (:- con (+ 1) :* (con (+ 1) :* con (+ 1) :+ con (+ 0)) :+ con (+ 0))) refl q
  ; (suc (suc zero)) → solve 1 (λ q → q := :- con (+ 1) :* (:- q :* con (+ 1) :+ con (+ 0))) refl q
  ; (suc (suc (suc n))) → refl }

private
  power-one : ∀ n → power 1# n ≈ 1#
  power-one zero = refl
  power-one (suc n) = trans (*-identityˡ _) (power-one n)

powerSum-Q : ∀ q n → powerSum (denominator q) (suc n) ≈ 1# + power q (suc n)
powerSum-Q q n = trans (powerSum-cong {denominator q} {factors (1# ∷ q ∷ [])} refl (denominator-factors q) (suc n))
  (trans (powerSum-factors (1# ∷ q ∷ []) n) (+-cong (power-one (suc n)) (+-identityʳ _)))

module Eventual (q h : Carrier) (g : ℕ) (A : Series)
  (count : ∀ n → 2 ℕ.* g ∸ 1 ≤ n → A n ≈ h * geo q (suc n ∸ g)) where

  numeratorCoeff : Series
  numeratorCoeff = denominator q ⊛ A

  numerator : Poly
  numerator = series (suc (2 ℕ.* g)) numeratorCoeff

  private
    -- 2g − 1 ≤ n gives g ≤ n + 1.
    g≤ : ∀ n → 2 ℕ.* g ∸ 1 ≤ n → g ≤ suc n
    g≤ n n≥ = NP.≤-trans (NP.m≤m+n g (g ℕ.+ 0)) (NP.≤-trans (NP.m≤n+m∸n (2 ℕ.* g) 1) (s≤s n≥))

  recurrence : ∀ n → 2 ℕ.* g ∸ 1 ≤ n → numeratorCoeff (suc (suc n)) ≈ 0#
  recurrence n n≥ = begin
    numeratorCoeff (suc (suc n))                                     ≈⟨ c-suc-suc q A n ⟩
    1# * A (suc (suc n)) + (- (1# + q) * A (suc n) + q * A n)        ≈⟨ +-cong (*-congˡ two) (+-cong (*-congˡ one) (*-congˡ base)) ⟩
    1# * (h * geo q (suc (suc m))) + (- (1# + q) * (h * geo q (suc m)) + q * (h * geo q m)) ≈⟨ geo-recurrence q h m ⟩
    0#                                                               ∎
    where
    open ≈-Reasoning
    m = suc n ∸ g
    g≤n = g≤ n n≥
    up : suc (suc n) ∸ g ≡.≡ suc m
    up = NP.+-∸-assoc 1 g≤n
    base : A n ≈ h * geo q m
    base = count n n≥
    one : A (suc n) ≈ h * geo q (suc m)
    one = trans (count (suc n) (NP.m≤n⇒m≤1+n n≥)) (reflexive (≡.cong (λ k → h * geo q k) up))
    two : A (suc (suc n)) ≈ h * geo q (suc (suc m))
    two = trans (count (suc (suc n)) (NP.m≤n⇒m≤1+n (NP.m≤n⇒m≤1+n n≥)))
      (reflexive (≡.cong (λ k → h * geo q k) (≡.trans (NP.+-∸-assoc 1 (NP.m≤n⇒m≤1+n g≤n)) (≡.cong suc up))))

  vanishing : ∀ n → 2 ℕ.* g < n → numeratorCoeff n ≈ 0#
  vanishing (suc zero) lt = begin
    numeratorCoeff 1                            ≈⟨ c-one q A ⟩
    A 1 + - (1# + q) * A 0                      ≈⟨ +-cong (at-genus 1) (*-congˡ (at-genus 0)) ⟩
    h * geo q 2 + - (1# + q) * (h * geo q 1)    ≈⟨ solve 2 (λ q h →
      let y = con (+ 1) :+ q :* con (+ 0)
      in h :* (con (+ 1) :+ q :* y) :+ :- (con (+ 1) :+ q) :* (h :* y) := con (+ 0)) refl q h ⟩
    0#                                          ∎
    where
    open ≈-Reasoning
    g≡0 : g ≡.≡ 0
    g≡0 = NP.m+n≡0⇒m≡0 g (NP.n≤0⇒n≡0 (NP.≤-pred lt))
    at-genus : ∀ n → A n ≈ h * geo q (suc n)
    at-genus n = trans (count n (≡.subst (λ j → 2 ℕ.* j ∸ 1 ≤ n) (≡.sym g≡0) z≤n))
      (reflexive (≡.cong (λ j → h * geo q (suc n ∸ j)) g≡0))
  vanishing (suc (suc n)) lt = recurrence n (NP.∸-monoˡ-≤ 1 (NP.≤-pred lt))

  rationality : ∀ n → numeratorCoeff n ≈ coeff numerator n
  rationality n with n NP.<? suc (2 ℕ.* g)
  ... | yes n< = sym (coeff-series (suc (2 ℕ.* g)) numeratorCoeff n n<)
  ... | no n≮ = trans (vanishing n (NP.≮⇒≥ n≮)) (sym (coeff-series-high (suc (2 ℕ.* g)) numeratorCoeff n (NP.≮⇒≥ n≮)))

  series-rationality : ∀ M Z → (∀ n → n ≤ M → coeff Z n ≈ A n) → Z *ₚ denominator q ≈[ suc M ] numerator
  series-rationality M Z agrees = agree λ n n<N → trans (at (L.*-comm Z (denominator q)) n)
    (trans (sym (⊛-coeff (denominator q) Z n))
    (trans (⊛-local (denominator q) n
             (λ m m≤n → agrees m (NP.≤-trans m≤n (NP.≤-pred n<N))))
    (rationality n)))

  numerator-constant : hd numerator ≈ A 0
  numerator-constant = c-zero q A
