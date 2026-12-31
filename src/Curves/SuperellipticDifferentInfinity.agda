{-# OPTIONS --safe --without-K #-}
-- Valuation arithmetic for the trace dual at infinity of y^m = f(x), deg f = d, gcd(m, d) = 1.
--
-- At the unique place P∞ over x = ∞ one has v(x) = −m and v(y) = −d.  The integral closure B of
-- R∞ = k[1/x]_(1/x) has the basis bⱼ = y^j / x^⌈jd/m⌉ (j < m), and its trace-dual basis is x^⌈jd/m⌉·e#ⱼ,
-- with e#₀ = 1/m and e#ⱼ = y^(m−j)/(m f) (`Curves.SuperellipticTraceDual`).  Hence
--   v(bⱼ)              = m⌈jd/m⌉ − jd = δⱼ,
--   v(x^⌈jd/m⌉·e#ⱼ)    = jd − m⌈jd/m⌉ = −δⱼ.
-- This module proves the arithmetic of δⱼ = m⌈jd/m⌉ − jd:
--   `ceil-eq`        m·⌈jd/m⌉ = jd + δⱼ, where ⌈jd/m⌉ is computed by division with remainder;
--   `defect-<`       δⱼ < m, so v(bⱼ) ∈ {0, …, m−1};
--   `defect-pos`     0 < δⱼ for 0 < j < m (uses gcd(m, d) = 1);
--   `defect-inj`     j ↦ δⱼ is injective on j < m, so the v(bⱼ) are the residues 0, …, m−1;
--   `defect-max`     some 0 < j < m has δⱼ = m − 1 (pigeonhole, `Data.Fin.Properties.pigeonhole`).
-- So the minimum valuation of the dual basis is −(m−1), attained, and each −1, …, −(m−1) occurs once.  With
-- B-module closure this gives B# = π^(−(m−1)) B for a uniformizer π at P∞: the different exponent of the
-- tamely, totally ramified place P∞ is m − 1.  The place-level statement is not proved here.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Prop. 3.7.3 (Kummer
-- extensions) and Thm. 3.5.1 (Dedekind's different theorem: d = e − 1 for tame ramification).

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s; _/_; _%_)
open import Data.Nat.Coprimality using (Coprime; coprime-divisor)

module Curves.SuperellipticDifferentInfinity (m′ d : ℕ) (cop : Coprime (suc (suc m′)) d) where

import Data.Nat.Properties as NP
import Data.Nat.DivMod as DM
open import Data.Nat.Divisibility using (_∣_; divides; ∣⇒≤; m%n≡0⇒n∣m)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

m : ℕ
m = suc (suc m′)

-- Remainder, rounding-up step and defect.
r : ℕ → ℕ
r j = (j * d) % m

step : ℕ → ℕ
step zero    = 0
step (suc _) = 1

δ : ℕ → ℕ
δ zero    = 0
δ (suc k) = m ∸ suc k

ceil : ℕ → ℕ
ceil j = (j * d) / m + step (r j)

defect : ℕ → ℕ
defect j = δ (r j)

private
  general : ∀ n ρ q → n ≡ ρ + q * m → ρ < m → m * (q + step ρ) ≡ n + δ ρ
  general n zero q eq _ = begin
    m * (q + 0)  ≡⟨ cong (m *_) (NP.+-identityʳ q) ⟩
    m * q        ≡⟨ NP.*-comm m q ⟩
    q * m        ≡⟨ sym eq ⟩
    n            ≡⟨ sym (NP.+-identityʳ n) ⟩
    n + 0        ∎
    where open ≡-Reasoning
  general n (suc k) q eq k<m = begin
    m * (q + 1)                         ≡⟨ NP.*-distribˡ-+ m q 1 ⟩
    m * q + m * 1                       ≡⟨ cong₂′ (NP.*-comm m q) (NP.*-identityʳ m) ⟩
    q * m + m                           ≡⟨ cong (q * m +_) (sym (NP.m+[n∸m]≡n (NP.<⇒≤ k<m))) ⟩
    q * m + (suc k + (m ∸ suc k))       ≡⟨ sym (NP.+-assoc (q * m) (suc k) _) ⟩
    (q * m + suc k) + (m ∸ suc k)       ≡⟨ cong (_+ (m ∸ suc k)) (trans (NP.+-comm (q * m) (suc k)) (sym eq)) ⟩
    n + (m ∸ suc k)                     ∎
    where
    open ≡-Reasoning
    cong₂′ : ∀ {a b c e} → a ≡ b → c ≡ e → a + c ≡ b + e
    cong₂′ refl refl = refl

ceil-eq : ∀ j → m * ceil j ≡ j * d + defect j
ceil-eq j = general (j * d) (r j) ((j * d) / m) (DM.m≡m%n+[m/n]*n (j * d) m) (DM.m%n<n (j * d) m)

private
  δ-< : ∀ ρ → δ ρ < m
  δ-< zero    = s≤s z≤n
  δ-< (suc k) = s≤s (NP.m∸n≤m (suc m′) k)

  δ-pos : ∀ ρ → ρ ≢ 0 → ρ < m → 0 < δ ρ
  δ-pos zero    ne _   = ⊥-elim (ne refl)
  δ-pos (suc k) _  k<m = NP.m<n⇒0<n∸m k<m

defect-< : ∀ j → defect j < m
defect-< j = δ-< (r j)

-- For 0 < j < m, m ∤ jd.
private
  cd : ∀ {j} → m ∣ j * d → m ∣ j
  cd {j} h = coprime-divisor cop (subst (m ∣_) (NP.*-comm j d) h)

  not-div : ∀ j → 0 < j → j < m → ¬ (m ∣ j * d)
  not-div (suc j) _ j<m m∣jd = NP.<⇒≱ j<m (∣⇒≤ (cd m∣jd))

  r-nonzero : ∀ j → 0 < j → j < m → r j ≢ 0
  r-nonzero j 0<j j<m r≡0 = not-div j 0<j j<m (m%n≡0⇒n∣m (j * d) m r≡0)

defect-pos : ∀ j → 0 < j → j < m → 0 < defect j
defect-pos j 0<j j<m = δ-pos (r j) (r-nonzero j 0<j j<m) (DM.m%n<n (j * d) m)

-- Injectivity.
private
  δ-inj : ∀ a b → a < m → b < m → δ a ≡ δ b → a ≡ b
  δ-inj zero    zero    _   _   _  = refl
  δ-inj zero    (suc b) _   b<m eq = ⊥-elim (NP.<⇒≢ (NP.m<n⇒0<n∸m b<m) eq)
  δ-inj (suc a) zero    a<m _   eq = ⊥-elim (NP.<⇒≢ (NP.m<n⇒0<n∸m a<m) (sym eq))
  δ-inj (suc a) (suc b) a<m b<m eq = NP.∸-cancelˡ-≡ (NP.<⇒≤ a<m) (NP.<⇒≤ b<m) eq

  -- Equal remainders give m ∣ jd ∸ id.
  sub-div : ∀ i j → r i ≡ r j → m ∣ (j ∸ i) * d
  sub-div i j eq = subst (m ∣_) (sym (NP.*-distribʳ-∸ d j i)) (divides (qj ∸ qi) (begin
    j * d ∸ i * d                        ≡⟨ cong₂ _∸_ (DM.m≡m%n+[m/n]*n (j * d) m) (DM.m≡m%n+[m/n]*n (i * d) m) ⟩
    (r j + qj * m) ∸ (r i + qi * m)      ≡⟨ cong (λ t → (t + qj * m) ∸ (r i + qi * m)) (sym eq) ⟩
    (r i + qj * m) ∸ (r i + qi * m)      ≡⟨ NP.[m+n]∸[m+o]≡n∸o (r i) (qj * m) (qi * m) ⟩
    qj * m ∸ qi * m                      ≡⟨ sym (NP.*-distribʳ-∸ m qj qi) ⟩
    (qj ∸ qi) * m                        ∎))
    where
    open ≡-Reasoning
    qi = (i * d) / m
    qj = (j * d) / m

  small-div : ∀ k → k < m → m ∣ k → k ≡ 0
  small-div zero    _   _   = refl
  small-div (suc k) k<m m∣k = ⊥-elim (NP.<⇒≱ k<m (∣⇒≤ m∣k))

  ∸≡0 : ∀ i j → j < m → r i ≡ r j → j ∸ i ≡ 0
  ∸≡0 i j j<m eq = small-div (j ∸ i) (NP.≤-<-trans (NP.m∸n≤m j i) j<m) (cd (sub-div i j eq))

defect-inj : ∀ i j → i < m → j < m → defect i ≡ defect j → i ≡ j
defect-inj i j i<m j<m eq = NP.≤-antisym (NP.m∸n≡0⇒m≤n (∸≡0 j i i<m (sym req))) (NP.m∸n≡0⇒m≤n (∸≡0 i j j<m req))
  where
  req : r i ≡ r j
  req = δ-inj (r i) (r j) (DM.m%n<n (i * d) m) (DM.m%n<n (j * d) m) eq

-- Some 0 < j < m has δⱼ = m − 1.
private
  D : Fin (suc m′) → ℕ
  D k = defect (suc (toℕ k))

  idx<m : ∀ (k : Fin (suc m′)) → suc (toℕ k) < m
  idx<m k = s≤s (FinP.toℕ<n k)

  D-pos : ∀ k → 0 < D k
  D-pos k = defect-pos (suc (toℕ k)) (s≤s z≤n) (idx<m k)

  -- Values 1 ≤ e < m with e ≢ m − 1 lie in 1 … m − 2; e − 1 < m − 2.
  shrink : ∀ e → 0 < e → e < m → e ≢ suc m′ → e ∸ 1 < m′
  shrink (suc e) _ (s≤s e<) ne with NP.m≤n⇒m<n∨m≡n e<
  ... | inj₁ (s≤s lt) = lt
  ... | inj₂ eq       = ⊥-elim (ne eq)

  unshift : ∀ a b → 0 < a → 0 < b → a ∸ 1 ≡ b ∸ 1 → a ≡ b
  unshift (suc a) (suc b) _ _ eq = cong suc eq

defect-max : ∃ λ j → 0 < j × j < m × defect j ≡ m ∸ 1
defect-max with FinP.any? (λ k → D k NP.≟ suc m′)
... | yes (k , eq) = suc (toℕ k) , s≤s z≤n , idx<m k , eq
... | no none = ⊥-elim (NP.<-irrefl (cong toℕ i≡j) i<j)
  where
  g : Fin (suc m′) → Fin m′
  g k = fromℕ< (shrink (D k) (D-pos k) (defect-< (suc (toℕ k))) (λ eq → none (k , eq)))
  pig = FinP.pigeonhole (NP.n<1+n m′) g
  i = proj₁ pig
  j = proj₁ (proj₂ pig)
  i<j = proj₁ (proj₂ (proj₂ pig))
  gi≡gj = proj₂ (proj₂ (proj₂ pig))
  Di≡Dj : D i ≡ D j
  Di≡Dj = unshift (D i) (D j) (D-pos i) (D-pos j)
    (trans (sym (FinP.toℕ-fromℕ< _)) (trans (cong toℕ gi≡gj) (FinP.toℕ-fromℕ< _)))
  i≡j : i ≡ j
  i≡j = FinP.toℕ-injective (NP.suc-injective (defect-inj _ _ (idx<m i) (idx<m j) Di≡Dj))
