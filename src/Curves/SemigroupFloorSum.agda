{-# OPTIONS --safe --without-K #-}
-- The floor sum  Σ_{j<m} ⌊j·d/m⌋ = (m−1)(d−1)/2  for coprime m, d ≥ 1.
--
-- Pairing j ↔ m − j: for 0 < j < m the remainders j·d mod m and (m−j)·d mod m are non-zero and add up to m
-- (this is the statement that the remainders permute {1,…,m−1} symmetrically), so the quotients add up to d − 1
-- (`pair`).  Summing over j gives  2·Σ⌊j·d/m⌋ = (m−1)(d−1)  (`floor-sum-twice`).  Together with
-- `Curves.SemigroupCount.genus-twice` this identifies the number g of gaps of ⟨m, d⟩ with the floor sum.
--
-- Reference: J. L. Ramírez Alfonsín, "The Diophantine Frobenius Problem" (2005), §2.1, and the classical
-- identity Σ_{j=1}^{m−1} ⌊jd/m⌋ = (m−1)(d−1)/2 (Eisenstein's lemma for coprime m, d).
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Coprimality using (Coprime)

module Curves.SemigroupFloorSum (m d : ℕ) (m>0 : 0 < m) (d>0 : 0 < d) (cop : Coprime m d) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _∸_; _≤_; s≤s; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.Nat.Divisibility using (_∣_; n∣m*n; ∣⇒≤; m%n≡0⇒n∣m)
open import Data.Nat.DivMod
open import Data.Nat.Coprimality using (coprime-divisor)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Curves.SemigroupSum
import Curves.SemigroupCount m d m>0 d>0 cop as C

private
  instance
    m≢0 : NonZero m
    m≢0 = ℕ.>-nonZero m>0
    d≢0 : NonZero d
    d≢0 = ℕ.>-nonZero d>0

floor : ℕ → ℕ
floor j = (j * d) / m

private
  div-unique : ∀ x a r → x ≡ a * m + r → r < m → x / m ≡ a
  div-unique x a r eq r<m =
    trans (/-congˡ eq)
      (trans (+-distrib-/-∣ˡ r (n∣m*n a))
        (trans (cong₂ _+_ (m*n/n≡m a m) (m<n⇒m/n≡0 r<m)) (NP.+-identityʳ a)))

-- For 0 < j < m:  ⌊j·d/m⌋ + ⌊(m−j)·d/m⌋ = d − 1.
pair : ∀ j → 0 < j → j < m → floor j + floor (m ∸ j) + 1 ≡ d
pair j 0<j j<m = trans (cong (λ z → q + z + 1) (div-unique ((m ∸ j) * d) D M X≡ M<m))
  (trans (solve 2 (λ q D → q :+ D :+ con 1 := (con 1 :+ q) :+ D) refl q D) h2)
  where
  instance j≢0 = ℕ.>-nonZero 0<j
  q = floor j
  r = (j * d) % m
  r<m : r < m
  r<m = m%n<n (j * d) m
  r≢0 : r ≡ 0 → ⊥
  r≢0 r0 = NP.<⇒≱ j<m (∣⇒≤ (coprime-divisor cop (subst (m ∣_) (NP.*-comm j d) (m%n≡0⇒n∣m (j * d) m r0))))
  r>0 : 0 < r
  r>0 = NP.n≢0⇒n>0 r≢0
  q<d : q < d
  q<d = m<n*o⇒m/o<n (subst (j * d <_) (NP.*-comm m d) (NP.*-monoˡ-< d j<m))
  D = d ∸ suc q
  M = m ∸ r
  M<m : M < m
  M<m = NP.∸-monoʳ-< r>0 (NP.<⇒≤ r<m)
  h1 : (m ∸ j) * d + (r + q * m) ≡ m * d
  h1 = trans (cong ((m ∸ j) * d +_) (sym (m≡m%n+[m/n]*n (j * d) m)))
         (trans (sym (NP.*-distribʳ-+ d (m ∸ j) j)) (cong (_* d) (NP.m∸n+n≡m (NP.<⇒≤ j<m))))
  h2 : suc q + D ≡ d
  h2 = NP.m+[n∸m]≡n q<d
  h3 : r + M ≡ m
  h3 = NP.m+[n∸m]≡n (NP.<⇒≤ r<m)
  X≡ : (m ∸ j) * d ≡ D * m + M
  X≡ = NP.+-cancelʳ-≡ (r + q * m) _ _
         (trans h1 (trans (cong (m *_) (sym h2))
           (trans (solve 3 (λ m q D → m :* (con 1 :+ q :+ D) := D :* m :+ m :+ q :* m) refl m q D)
             (trans (cong (λ z → D * m + z + q * m) (sym (trans (NP.+-comm M r) h3)))
                (solve 5 (λ D m M r q → D :* m :+ (M :+ r) :+ q :* m := (D :* m :+ M) :+ (r :+ q :* m)) refl D m M r q)))))

private
  sumTo-const : ∀ c N → sumTo (λ _ → c) N ≡ N * c
  sumTo-const c zero = refl
  sumTo-const c (suc N) = trans (NP.+-comm (sumTo (λ _ → c) N) c) (cong (c +_) (sumTo-const c N))

  eqN : suc (m ∸ 1) ≡ m
  eqN = trans (NP.+-comm 1 (m ∸ 1)) (NP.m∸n+n≡m m>0)

  N : ℕ
  N = m ∸ 1

  T : ℕ
  T = sumTo (λ j → floor (suc j)) N

  S≡T : sumTo floor m ≡ T
  S≡T = trans (cong (sumTo floor) (sym eqN)) (trans (sumTo-head floor N) (cong (_+ T) (0/n≡0 m)))

  step : ∀ j → j < N → floor (suc (N ∸ suc j)) ≡ floor (N ∸ j)
  step j j<N = cong floor (sym (NP.+-∸-assoc 1 {N} {suc j} j<N))

  pair′ : ∀ j → j < N → floor (suc j) + floor (N ∸ j) ≡ d ∸ 1
  pair′ j j<N = trans (sym (NP.m+n∸n≡m _ 1)) (cong (_∸ 1) (subst (λ z → floor (suc j) + floor (z ∸ suc j) + 1 ≡ d) (sym eqN) (pair (suc j) (s≤s z≤n) (subst (suc j <_) eqN (s≤s j<N)))))

  T≡U : T ≡ sumTo (λ j → floor (N ∸ j)) N
  T≡U = trans (sumTo-rev (λ j → floor (suc j)) N) (sumTo-cong N step)

-- 2·Σ_{j<m} ⌊j·d/m⌋ = (m−1)(d−1).
floor-sum-twice : sumTo floor m + sumTo floor m ≡ C.W
floor-sum-twice =
  trans (cong₂ _+_ S≡T S≡T)
    (trans (cong (T +_) T≡U)
      (trans (sym (sumTo-+ (λ j → floor (suc j)) (λ j → floor (N ∸ j)) N))
        (trans (sumTo-cong N pair′) (sumTo-const (d ∸ 1) N))))

-- The number of gaps of ⟨m, d⟩ is Σ_{j<m} ⌊j·d/m⌋ = (m−1)(d−1)/2.
genus-floor-sum : C.g ≡ sumTo floor m
genus-floor-sum = trans (half C.g C.genus-twice) (sym (half (sumTo floor m) floor-sum-twice))
  where
  half : ∀ x → x + x ≡ C.W → x ≡ C.W / 2
  half x h = trans (sym (m*n/n≡m x 2)) (cong (_/ 2) (trans (solve 1 (λ x → x :* con 2 := x :+ x) refl x) h))
