{-# OPTIONS --safe --without-K #-}
-- Arithmetic of the index j − k mod m used by the norm matrix `Curves.NormMatrix`.
--
-- For j, k < m put  δ j k = j − k if k ≤ j, and j + m − k otherwise,  and  lap j k = 0 respectively 1.
-- Then  k + δ j k = j + m·lap j k  and  δ j k < m  (`δ-spec`, `δ<`).  The map k ↦ δ j k is injective on k < m
-- (`δ-inj`), and k = δ j i is the unique k < m with δ j k = i (`δ-δ`, `δ-inj`).
module Curves.CyclicIndex where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)

δ : ℕ → ℕ → ℕ → ℕ
δ m j k with k NP.≤? j
... | yes _ = j ∸ k
... | no _ = j + m ∸ k

lap : ℕ → ℕ → ℕ
lap j k with k NP.≤? j
... | yes _ = 0
... | no _ = 1

δ-spec : ∀ m j k → k < m → k + δ m j k ≡ j + m * lap j k
δ-spec m j k k<m with k NP.≤? j
... | yes k≤j = P.trans (NP.m+[n∸m]≡n k≤j) (P.sym (P.trans (P.cong (j +_) (NP.*-zeroʳ m)) (NP.+-identityʳ j)))
... | no k≰j = P.trans (NP.m+[n∸m]≡n (NP.≤-trans (NP.<⇒≤ k<m) (NP.m≤n+m m j))) (P.cong (j +_) (P.sym (NP.*-identityʳ m)))

lap≤1 : ∀ j k → lap j k ≤ 1
lap≤1 j k with k NP.≤? j
... | yes _ = z≤n
... | no _ = s≤s z≤n

δ< : ∀ m j k → j < m → k < m → δ m j k < m
δ< m j k j<m k<m with k NP.≤? j
... | yes k≤j = NP.≤-<-trans (NP.m∸n≤m j k) j<m
... | no k≰j = P.subst ((j + m ∸ k) <_) (NP.m+n∸m≡n k m)
  (NP.∸-monoˡ-< (NP.+-monoˡ-< m (NP.≰⇒> k≰j)) (NP.≤-trans (NP.<⇒≤ k<m) (NP.m≤n+m m j)))

private
  two : ∀ m x y l l′ → x < m → y < m → l ≤ 1 → l′ ≤ 1 → x + m * l′ ≡ y + m * l → x ≡ y
  two m x y zero zero x<m y<m _ _ e =
    P.trans (P.sym (NP.+-identityʳ x)) (P.trans (P.cong (x +_) (P.sym (NP.*-zeroʳ m)))
      (P.trans e (P.trans (P.cong (y +_) (NP.*-zeroʳ m)) (NP.+-identityʳ y))))
  two m x y (suc zero) (suc zero) x<m y<m _ _ e = NP.+-cancelʳ-≡ m x y (P.trans (P.cong (x +_) (P.sym (NP.*-identityʳ m)))
    (P.trans e (P.cong (y +_) (NP.*-identityʳ m))))
  two m x y zero (suc zero) x<m y<m _ _ e =
    ⊥-elim (NP.<⇒≱ y<m (P.subst (m ≤_) e′ (NP.m≤n+m m x)))
    where
    e′ : x + m ≡ y
    e′ = P.trans (P.cong (x +_) (P.sym (NP.*-identityʳ m))) (P.trans e (P.trans (P.cong (y +_) (NP.*-zeroʳ m)) (NP.+-identityʳ y)))
  two m x y (suc zero) zero x<m y<m _ _ e =
    ⊥-elim (NP.<⇒≱ x<m (P.subst (m ≤_) (P.sym e′) (NP.m≤n+m m y)))
    where
    e′ : x ≡ y + m
    e′ = P.trans (P.sym (NP.+-identityʳ x)) (P.trans (P.cong (x +_) (P.sym (NP.*-zeroʳ m))) (P.trans e (P.cong (y +_) (NP.*-identityʳ m))))
  two m x y (suc (suc l)) l′ _ _ (s≤s ()) _ _
  two m x y l (suc (suc l′)) _ _ _ (s≤s ()) _

-- The residue j − k mod m is determined by k.
δ-uniq : ∀ m j k x y l₁ l₂ → x < m → y < m → l₁ ≤ 1 → l₂ ≤ 1 → k + x ≡ j + m * l₁ → k + y ≡ j + m * l₂ → x ≡ y
δ-uniq m j k x y l₁ l₂ x<m y<m h₁ h₂ e₁ e₂ = two m x y l₁ l₂ x<m y<m h₁ h₂ (NP.+-cancelʳ-≡ k _ _ chain)
  where
  open P.≡-Reasoning
  r₁ = m * l₁
  r₂ = m * l₂
  chain : (x + r₂) + k ≡ (y + r₁) + k
  chain = begin
    (x + r₂) + k  ≡⟨ solve 3 (λ x a k → (x :+ a) :+ k := (k :+ x) :+ a) P.refl x r₂ k ⟩
    (k + x) + r₂  ≡⟨ P.cong (_+ r₂) e₁ ⟩
    (j + r₁) + r₂ ≡⟨ solve 3 (λ j a b → (j :+ a) :+ b := (j :+ b) :+ a) P.refl j r₁ r₂ ⟩
    (j + r₂) + r₁ ≡⟨ P.cong (_+ r₁) (P.sym e₂) ⟩
    (k + y) + r₁  ≡⟨ solve 3 (λ k y a → (k :+ y) :+ a := (y :+ a) :+ k) P.refl k y r₁ ⟩
    (y + r₁) + k  ∎

-- δ j (δ j i) = i.
δ-δ : ∀ m j i → j < m → i < m → δ m j (δ m j i) ≡ i
δ-δ m j i j<m i<m = δ-uniq m j k (δ m j k) i (lap j k) (lap j i) (δ< m j k j<m k<m) i<m (lap≤1 j k) (lap≤1 j i)
  (δ-spec m j k k<m) (P.trans (NP.+-comm k i) (δ-spec m j i i<m))
  where
  k = δ m j i
  k<m = δ< m j i j<m i<m

-- k ↦ δ j k is injective on k < m.
δ-inj : ∀ m j k k′ → k < m → k′ < m → δ m j k ≡ δ m j k′ → k ≡ k′
δ-inj m j k k′ k<m k′<m e = δ-uniq m j (δ m j k) k k′ (lap j k) (lap j k′) k<m k′<m (lap≤1 j k) (lap≤1 j k′)
  (P.trans (NP.+-comm (δ m j k) k) (δ-spec m j k k<m))
  (P.trans (NP.+-comm (δ m j k) k′) (P.trans (P.cong (k′ +_) e) (δ-spec m j k′ k′<m)))

δ-ge : ∀ m j k → k ≤ j → δ m j k ≡ j ∸ k
δ-ge m j k h with k NP.≤? j
... | yes _ = P.refl
... | no ¬h = ⊥-elim (¬h h)

δ-lt : ∀ m j k → ¬ k ≤ j → δ m j k ≡ j + m ∸ k
δ-lt m j k h with k NP.≤? j
... | yes h′ = ⊥-elim (h h′)
... | no _ = P.refl

lap-ge : ∀ j k → k ≤ j → lap j k ≡ 0
lap-ge j k h with k NP.≤? j
... | yes _ = P.refl
... | no ¬h = ⊥-elim (¬h h)

lap-lt : ∀ j k → ¬ k ≤ j → lap j k ≡ 1
lap-lt j k h with k NP.≤? j
... | yes h′ = ⊥-elim (h h′)
... | no _ = P.refl

-- j ↦ δ j i is injective on j < m.
δ-injˡ : ∀ m i j j′ → i < m → j < m → j′ < m → δ m j i ≡ δ m j′ i → j ≡ j′
δ-injˡ m i j j′ i<m j<m j′<m e = two m j j′ (lap j′ i) (lap j i) j<m j′<m (lap≤1 j′ i) (lap≤1 j i)
  (P.trans (P.sym (δ-spec′ j)) (P.trans (P.cong (i +_) e) (δ-spec′ j′)))
  where
  δ-spec′ : ∀ j → i + δ m j i ≡ j + m * lap j i
  δ-spec′ j = δ-spec m j i i<m
