{-# OPTIONS --safe --without-K #-}
-- Counting the monomials xⁱyʲ (j < m) of y^m = f(x) by weight, for any m > 0 and d (no coprimality).
--
-- The weight of xⁱyʲ is j·d + i·m.  `count n` is the number of monomials of weight exactly n: the j < m with
-- j·d ≤ n and m ∣ n − j·d (then i = (n − j·d)/m is determined).
--
-- Result.
--   `dim-count`  for t < B,  #{(j, i) : j < m, i < B, j·d + i·m ≤ t} = Σ_{n ≤ t} count n.
-- The left side is the number of admissible pairs of a grid `Fin m × Fin B`, as in `Curves.PoleSpaceBasis.Supp`
-- with B = t + 1; when gcd(m, d) = 1 these monomials form a basis of the pole space (`PoleSpaceBasis.span-basis`,
-- `independent`), so the left side is its dimension.  Growth bounds on `count` are in `Curves.PoleSpaceDimension`.
--
-- Proof: [x ≤ t] = Σ_{n ≤ t} [x = n], exchange the two finite sums, and note that for n < B exactly one i < B
-- has j·d + i·m = n when m ∣ n − j·d, and none otherwise.
open import Data.Nat.Base using (ℕ; _<_)

module Curves.PoleSpaceDimensionCount (m d : ℕ) (m>0 : 0 < m) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _∸_; _≤_; s≤s; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)

------------------------------------------------------------------------
-- Finite sums and indicators.

Σ< : (ℕ → ℕ) → ℕ → ℕ
Σ< f zero = 0
Σ< f (suc k) = Σ< f k + f k

ind : ∀ {P : Set} → Dec P → ℕ
ind (yes _) = 1
ind (no _) = 0

Σ<-cong : ∀ {f g} k → (∀ j → j < k → f j ≡ g j) → Σ< f k ≡ Σ< g k
Σ<-cong zero _ = refl
Σ<-cong (suc k) e = cong₂ _+_ (Σ<-cong k (λ j lt → e j (NP.m<n⇒m<1+n lt))) (e k NP.≤-refl)

Σ<-zero : ∀ {f} k → (∀ j → j < k → f j ≡ 0) → Σ< f k ≡ 0
Σ<-zero zero _ = refl
Σ<-zero (suc k) e = cong₂ _+_ (Σ<-zero k (λ j lt → e j (NP.m<n⇒m<1+n lt))) (e k NP.≤-refl)

Σ<-split : ∀ f x y → Σ< f (x + y) ≡ Σ< f x + Σ< (λ j → f (x + j)) y
Σ<-split f x zero = trans (cong (Σ< f) (NP.+-identityʳ x)) (sym (NP.+-identityʳ _))
Σ<-split f x (suc y) = begin
    Σ< f (x + suc y)                            ≡⟨ cong (Σ< f) (NP.+-suc x y) ⟩
    Σ< f (x + y) + f (x + y)                    ≡⟨ cong (_+ f (x + y)) (Σ<-split f x y) ⟩
    Σ< f x + Σ< (λ j → f (x + j)) y + f (x + y) ≡⟨ NP.+-assoc (Σ< f x) _ _ ⟩
    Σ< f x + Σ< (λ j → f (x + j)) (suc y)       ∎
  where open ≡-Reasoning

Σ<-+ : ∀ f g k → Σ< (λ j → f j + g j) k ≡ Σ< f k + Σ< g k
Σ<-+ f g zero = refl
Σ<-+ f g (suc k) = trans (cong (_+ (f k + g k)) (Σ<-+ f g k)) (solve (Σ< f k) (Σ< g k) (f k) (g k))
  where
  solve : ∀ a b c e → a + b + (c + e) ≡ a + c + (b + e)
  solve a b c e = trans (NP.+-assoc a b (c + e)) (trans (cong (a +_) (trans (sym (NP.+-assoc b c e))
    (trans (cong (_+ e) (NP.+-comm b c)) (NP.+-assoc c b e)))) (sym (NP.+-assoc a c (b + e))))

-- Reversal n ↦ k − n of a sum over n ≤ k.
Σ<-rev : ∀ f k → Σ< (λ n → f (k ∸ n)) (suc k) ≡ Σ< f (suc k)
Σ<-rev f zero = refl
Σ<-rev f (suc k) = trans (Σ<-split (λ n → f (suc k ∸ n)) 1 (suc k))
  (trans (cong (f (suc k) +_) (Σ<-rev f k)) (NP.+-comm (f (suc k)) (Σ< f (suc k))))

-- Exchange of finite double sums.
Σ<-swap : ∀ (h : ℕ → ℕ → ℕ) a b → Σ< (λ i → Σ< (h i) b) a ≡ Σ< (λ n → Σ< (λ i → h i n) a) b
Σ<-swap h zero b = sym (Σ<-zero b (λ _ _ → refl))
Σ<-swap h (suc a) b = trans (cong (_+ Σ< (h a) b) (Σ<-swap h a b)) (sym (Σ<-+ (λ n → Σ< (λ i → h i n) a) (h a) b))

Σ<-≥ : ∀ f k i → i < k → f i ≤ Σ< f k
Σ<-≥ f (suc k) i lt with NP.m≤n⇒m<n∨m≡n (NP.≤-pred lt)
... | inj₁ i<k = NP.≤-trans (Σ<-≥ f k i i<k) (NP.m≤m+n _ _)
... | inj₂ refl = NP.m≤n+m _ _

-- At most one index below k satisfies P.
at-most-one : ∀ {P : ℕ → Set} (dec : ∀ b → Dec (P b)) k →
              (∀ b b′ → b < b′ → b′ < k → P b → P b′ → ⊥) → Σ< (λ b → ind (dec b)) k ≤ 1
at-most-one dec zero _ = z≤n
at-most-one {P} dec (suc k) u with dec k
... | no _ = subst (_≤ 1) (sym (NP.+-identityʳ _))
               (at-most-one dec k (λ b b′ lt lt′ → u b b′ lt (NP.m<n⇒m<1+n lt′)))
... | yes pk = NP.≤-reflexive (cong (_+ 1) (Σ<-zero k none))
  where
  none : ∀ j → j < k → ind (dec j) ≡ 0
  none j lt with dec j
  ... | yes pj = ⊥-elim (u j k lt NP.≤-refl pj pk)
  ... | no _ = refl

------------------------------------------------------------------------
-- Monomials of weight exactly n.

Hit : ℕ → ℕ → Set
Hit n j = j * d ≤ n × m ∣ n ∸ j * d

hit? : ∀ n j → Dec (Hit n j)
hit? n j = (j * d NP.≤? n) ×? (m ∣? (n ∸ j * d))

count : ℕ → ℕ
count n = Σ< (λ j → ind (hit? n j)) m

------------------------------------------------------------------------
-- Admissible pairs.

private
  instance
    m-nz : NonZero m
    m-nz = ℕ.>-nonZero m>0

  -- [x ≤ t] = Σ_{n ≤ t} [x = n].
  le-sum : ∀ x t → ind (x NP.≤? t) ≡ Σ< (λ n → ind (x NP.≟ n)) (suc t)
  le-sum x zero with x NP.≤? 0 | x NP.≟ 0
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes p | no q = ⊥-elim (q (NP.n≤0⇒n≡0 p))
  ... | no p | yes refl = ⊥-elim (p z≤n)
  le-sum x (suc t) = trans (step (x NP.≤? suc t) (x NP.≤? t) (x NP.≟ suc t)) (cong (_+ ind (x NP.≟ suc t)) (le-sum x t))
    where
    step : (a : Dec (x ≤ suc t)) (b : Dec (x ≤ t)) (c : Dec (x ≡ suc t)) → ind a ≡ ind b + ind c
    step (yes _) (yes _) (no _) = refl
    step (yes _) (no _) (yes _) = refl
    step (no _) (no _) (no _) = refl
    step (yes p) (yes q) (yes refl) = ⊥-elim (NP.<-irrefl refl q)
    step (yes p) (no q) (no r) = ⊥-elim (r (NP.≤-antisym p (NP.≮⇒≥ (λ lt → q (NP.≤-pred lt)))))
    step (no p) (yes q) _ = ⊥-elim (p (NP.m≤n⇒m≤1+n q))
    step (no p) _ (yes refl) = ⊥-elim (p NP.≤-refl)

  -- Exactly one i < B has j·d + i·m = n when Hit n j, none otherwise.
  exact : ∀ B n j → n < B → Σ< (λ i → ind (j * d + i * m NP.≟ n)) B ≡ ind (hit? n j)
  exact B n j n<B with hit? n j
  ... | no nh = Σ<-zero B z
    where
    z : ∀ i → i < B → ind (j * d + i * m NP.≟ n) ≡ 0
    z i _ with j * d + i * m NP.≟ n
    ... | no _ = refl
    ... | yes e = ⊥-elim (nh (subst (j * d ≤_) e (NP.m≤m+n _ _) ,
                               divides i (trans (cong (_∸ j * d) (sym e)) (NP.m+n∸m≡n (j * d) (i * m)))))
  ... | yes (le , divides i e) = NP.≤-antisym
          (at-most-one (λ i → j * d + i * m NP.≟ n) B u)
          (NP.≤-trans (NP.≤-reflexive (sym hit1)) (Σ<-≥ (λ i → ind (j * d + i * m NP.≟ n)) B i i<B))
    where
    eq : j * d + i * m ≡ n
    eq = trans (cong (j * d +_) (sym e)) (NP.m+[n∸m]≡n le)
    hit1 : ind (j * d + i * m NP.≟ n) ≡ 1
    hit1 with j * d + i * m NP.≟ n
    ... | yes _ = refl
    ... | no ne = ⊥-elim (ne eq)
    i<B : i < B
    i<B = NP.≤-<-trans (NP.≤-trans (NP.m≤m*n i m) (NP.m≤n+m (i * m) (j * d))) (subst (_< B) (sym eq) n<B)
    u : ∀ b b′ → b < b′ → b′ < B → j * d + b * m ≡ n → j * d + b′ * m ≡ n → ⊥
    u b b′ lt _ e₁ e₂ = NP.<-irrefl (NP.*-cancelʳ-≡ b b′ m (NP.+-cancelˡ-≡ (j * d) _ _ (trans e₁ (sym e₂)))) lt

dim-count : ∀ B t → t < B →
            Σ< (λ j → Σ< (λ i → ind (j * d + i * m NP.≤? t)) B) m ≡ Σ< count (suc t)
dim-count B t t<B = begin
    Σ< (λ j → Σ< (λ i → ind (j * d + i * m NP.≤? t)) B) m
      ≡⟨ Σ<-cong m (λ j _ → Σ<-cong B (λ i _ → le-sum (j * d + i * m) t)) ⟩
    Σ< (λ j → Σ< (λ i → Σ< (λ n → ind (j * d + i * m NP.≟ n)) (suc t)) B) m
      ≡⟨ Σ<-cong m (λ j _ → Σ<-swap (λ i n → ind (j * d + i * m NP.≟ n)) B (suc t)) ⟩
    Σ< (λ j → Σ< (λ n → Σ< (λ i → ind (j * d + i * m NP.≟ n)) B) (suc t)) m
      ≡⟨ Σ<-cong m (λ j _ → Σ<-cong (suc t) (λ n n≤t → exact B n j (NP.≤-<-trans (NP.≤-pred n≤t) t<B))) ⟩
    Σ< (λ j → Σ< (λ n → ind (hit? n j)) (suc t)) m
      ≡⟨ Σ<-swap (λ j n → ind (hit? n j)) m (suc t) ⟩
    Σ< count (suc t) ∎
  where open ≡-Reasoning
