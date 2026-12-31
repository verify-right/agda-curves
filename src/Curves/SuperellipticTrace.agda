{-# OPTIONS --safe --without-K #-}
-- The trace of R[y]/(y^m − f) over R, computed in the basis 1, y, …, y^(m−1).
--
-- An element z = Σ_{k<m} z_k y^k is a coefficient function z : ℕ → R; only the values at k < m are read.
-- Multiplication by y is `mulY`: (y·z)_0 = f·z_(m−1) and (y·z)_(k+1) = z_k.  Multiplication by y^i is
-- `mulY` iterated i times.  The trace of z is the trace of the R-linear map w ↦ z·w; its diagonal entry at
-- y^i is the y^i-coefficient of y^i·z, so `Tr z = Σ_{i<m} (y^i·z)_i`.
--
-- Results (all propositional equalities, no ring laws used).
--   `mulY-high`      (y^i·z)_k = z_(k−i)        for i ≤ k;
--   `mulY-low`       (y^i·z)_k = f·z_(k+m−i)    for k < i ≤ m;
--   `trace-coeff`    Tr z = m × z_0 (m-fold sum);
--   `pair-zero`      (y^0·z)_0 = z_0;  `pair-pos`: (y^i·z)_0 = f·z_(m−i) for 0 < i ≤ m.
-- Hence Tr(y^i·z) = m × z_0 for i = 0 and m × (f·z_(m−i)) for 0 < i < m (`trace-pair-zero`, `trace-pair-pos`).
-- For z = y^j these give the trace form of the basis (`trace-form-*`): Tr(1) = m × 1, Tr(y^i·y^(m−i)) = m × f,
-- and Tr(y^i·y^j) = m × 0 otherwise.  Equivalently Tr(y^s) = m·f^(s/m) if m ∣ s and 0 otherwise, for s < 2m.
-- When R = k(x), f is squarefree of positive degree and char k ∤ m, T^m − f is irreducible and this R-trace
-- is the trace of the function field over k(x).
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Def. 3.6.1 (trace of a
-- separable extension as trace of the multiplication map) and Prop. 3.7.3 (Kummer extensions).

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s)

module Curves.SuperellipticTrace {c} {Carrier : Set c} (_*_ : Carrier → Carrier → Carrier)
  (_+ᴿ_ : Carrier → Carrier → Carrier) (0ᴿ 1ᴿ : Carrier) (m : ℕ) (f : Carrier) where

import Data.Nat.Properties as NP
open NP using (≤-refl; m≤n⇒m≤1+n)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; trans)
open import Relation.Nullary using (yes; no)
open NP using (_≟_)
open import Data.Empty using (⊥-elim)

-- Coefficient functions.
El : Set c
El = ℕ → Carrier

-- Multiplication by y.
mulY : El → El
mulY z zero    = f * z (m ∸ 1)
mulY z (suc k) = z k

-- Multiplication by y^i.
mulYⁱ : ℕ → El → El
mulYⁱ zero    z = z
mulYⁱ (suc i) z = mulY (mulYⁱ i z)

mulY-high : ∀ i z k → i ≤ k → mulYⁱ i z k ≡ z (k ∸ i)
mulY-high zero    z k       _         = refl
mulY-high (suc i) z (suc k) (s≤s i≤k) = mulY-high i z k i≤k

private
  pred≤ : ∀ i → suc i ≤ m → i ≤ m ∸ 1
  pred≤ i (s≤s i≤m′) = i≤m′

  top : ∀ i → (m ∸ 1) ∸ i ≡ m ∸ suc i
  top i = NP.∸-+-assoc m 1 i

mulY-low : ∀ i z k → k < i → i ≤ m → mulYⁱ i z k ≡ f * z (k + m ∸ i)
mulY-low (suc i) z zero    _         i<m =
  cong (f *_) (trans (mulY-high i z (m ∸ 1) (pred≤ i i<m)) (cong z (top i)))
mulY-low (suc i) z (suc k) (s≤s k<i) i<m = mulY-low i z k k<i (NP.<⇒≤ i<m)

-- Sums over k < n, and the m-fold sum n × a.
sumTo : ℕ → El → Carrier
sumTo zero    g = 0ᴿ
sumTo (suc n) g = g n +ᴿ sumTo n g

_×_ : ℕ → Carrier → Carrier
n × a = sumTo n (λ _ → a)

sumTo-cong : ∀ n {g h : El} → (∀ k → k < n → g k ≡ h k) → sumTo n g ≡ sumTo n h
sumTo-cong zero    _  = refl
sumTo-cong (suc n) eq =
  trans (cong (_+ᴿ sumTo n _) (eq n ≤-refl)) (cong (_ +ᴿ_) (sumTo-cong n (λ k k<n → eq k (m≤n⇒m≤1+n k<n))))

-- The trace of multiplication by z.
Tr : El → Carrier
Tr z = sumTo m (λ i → mulYⁱ i z i)

private
  n∸n : ∀ n → n ∸ n ≡ 0
  n∸n = NP.n∸n≡0

trace-coeff : ∀ z → Tr z ≡ m × z 0
trace-coeff z = sumTo-cong m (λ i _ → trans (mulY-high i z i ≤-refl) (cong z (n∸n i)))

-- The pairing with y^i reads one coefficient.
pair-zero : ∀ z → mulYⁱ 0 z 0 ≡ z 0
pair-zero z = refl

pair-pos : ∀ i z → 0 < i → i ≤ m → mulYⁱ i z 0 ≡ f * z (m ∸ i)
pair-pos i z 0<i i≤m = mulY-low i z 0 0<i i≤m

trace-pair-zero : ∀ z → Tr (mulYⁱ 0 z) ≡ m × z 0
trace-pair-zero z = trace-coeff z

trace-pair-pos : ∀ i z → 0 < i → i ≤ m → Tr (mulYⁱ i z) ≡ m × (f * z (m ∸ i))
trace-pair-pos i z 0<i i≤m = trans (trace-coeff (mulYⁱ i z)) (cong (m ×_) (pair-pos i z 0<i i≤m))

-- The basis vector y^j.
basis : ℕ → El
basis j k with j ≟ k
... | yes _ = 1ᴿ
... | no  _ = 0ᴿ

basis-same : ∀ j → basis j j ≡ 1ᴿ
basis-same j with j ≟ j
... | yes _  = refl
... | no j≢j = ⊥-elim (j≢j refl)

basis-other : ∀ j k → j ≢ k → basis j k ≡ 0ᴿ
basis-other j k j≢k with j ≟ k
... | yes j≡k = ⊥-elim (j≢k j≡k)
... | no  _   = refl

-- The trace form of the basis 1, y, …, y^(m−1).
trace-form-00 : Tr (mulYⁱ 0 (basis 0)) ≡ m × 1ᴿ
trace-form-00 = trace-coeff (basis 0)

trace-form-0j : ∀ j → j ≢ 0 → Tr (mulYⁱ 0 (basis j)) ≡ m × 0ᴿ
trace-form-0j j j≢0 = trans (trace-coeff (basis j)) (cong (m ×_) (basis-other j 0 j≢0))

trace-form-dual : ∀ i → 0 < i → i ≤ m → Tr (mulYⁱ i (basis (m ∸ i))) ≡ m × (f * 1ᴿ)
trace-form-dual i 0<i i≤m =
  trans (trace-pair-pos i (basis (m ∸ i)) 0<i i≤m) (cong (λ t → m × (f * t)) (basis-same (m ∸ i)))

trace-form-other : ∀ i j → 0 < i → i ≤ m → j ≢ m ∸ i → Tr (mulYⁱ i (basis j)) ≡ m × (f * 0ᴿ)
trace-form-other i j 0<i i≤m j≢ =
  trans (trace-pair-pos i (basis j) 0<i i≤m) (cong (λ t → m × (f * t)) (basis-other j (m ∸ i) j≢))
