{-# OPTIONS --safe --without-K #-}
-- Dimension count for a reduced basis of a Riemann–Roch space on y^m = f(x), gcd(m, d) = 1, d = deg f.
--
-- Setting.  Let ν be the pole order at the unique place ∞ (ν x = m, ν y = d).  Hess's algorithm computes an
-- F[x]-basis b_0, …, b_{m−1} of the ideal J_E of an effective divisor E with affine support, whose pole orders
-- lie in distinct classes mod m.  Index b_j by the class of j·d; since b_j lies in the finite maximal order,
-- ν b_j = j·d + k_j·m with k_j ≥ 0, and Σ_j k_j = deg E.  By the predictable-degree property
--     ℓ(t∞ − E) = Σ_j max(0, ⌊(t − ν b_j)/m⌋ + 1) = Σ_j (m + t ∸ ν b_j) / m.
-- This module proves the arithmetic identity behind the dimension formula: if every term is
-- positive or just at the boundary, i.e. ν b_j ≤ t + m for all j, then
--     `reduced-count`:  Σ_{j<m} (m + t ∸ (j·d + k_j·m)) / m  +  Σ_{j<m} k_j  +  g  =  t + 1,
-- with g = (m−1)(d−1)/2 the genus (`Curves.SemigroupCount.g`).  With Σ k_j = deg E this is
-- ℓ(t∞ − E) = t + 1 − g − deg E.  The basis, its existence and the predictable-degree property are not
-- formalized here; the hypotheses are only on the numbers k_j.  The bound ν b_j ≤ t + m holds for
-- t ≥ (m−1)·d + m·deg E − m (a computable, non-sharp threshold); the sharp threshold deg ≥ 2g − 1 needs
-- the duality m·k_j ≤ deg E, which is not proved.
--
-- `row-floor` is the case k = 0: the number of i ≥ 0 with i·m + c ≤ t equals (m + t ∸ c)/m.
--
-- Reference: F. Hess, "Computing Riemann–Roch spaces in algebraic function fields and related topics",
-- J. Symbolic Comput. 33 (2002) 425–445, doi:10.1006/jsco.2001.0513, §5 (reduced bases and the dimension
-- of L(D)); this module is the specialization of that count to the Kummer case with one place at infinity.

open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Coprimality using (Coprime)

module Curves.PredictableDegreeCount (m d : ℕ) (m>0 : 0 < m) (d>0 : 0 < d) (cop : Coprime m d) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _∸_; _≤_; _⊓_; s≤s; z≤n; NonZero; _/_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m*n/n≡m; m/n*n≤m; /-monoˡ-≤; m<n*o⇒m/o<n; [m∸n*o]/o≡m/o∸n)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Curves.SemigroupSum using (sumTo; sumTo-cong; sumTo-+; [_])
open import Curves.SemigroupCount m d m>0 d>0 cop using (W; g; dim; dim-formula)

private
  instance
    m≢0 : NonZero m
    m≢0 = ℕ.>-nonZero m>0

  ind-iff : ∀ {A B : Set} (a : Dec A) (b : Dec B) → (A → B) → (B → A) → [ a ] ≡ [ b ]
  ind-iff (yes _) (yes _) _ _ = refl
  ind-iff (no _) (no _) _ _ = refl
  ind-iff (yes a) (no b) f _ = ⊥-elim (b (f a))
  ind-iff (no a) (yes b) _ h = ⊥-elim (a (h b))

  -- Floor property: a ≤ y / m iff a·m ≤ y.
  floor-intro : ∀ a y → a * m ≤ y → a ≤ y / m
  floor-intro a y le = subst (_≤ y / m) (m*n/n≡m a m) (/-monoˡ-≤ m le)

  floor-elim : ∀ a y → a ≤ y / m → a * m ≤ y
  floor-elim a y le = NP.≤-trans (NP.*-monoˡ-≤ m le) (m/n*n≤m y m)

  -- i·m + c ≤ t  iff  i < (m + t ∸ c)/m.
  row-iff→ : ∀ t c i → i * m + c ≤ t → suc i ≤ (m + t ∸ c) / m
  row-iff→ t c i le = floor-intro (suc i) (m + t ∸ c)
    (NP.m+n≤o⇒m≤o∸n (m + i * m) (subst (_≤ m + t) (sym (NP.+-assoc m (i * m) c)) (NP.+-monoʳ-≤ m le)))

  row-iff← : ∀ t c i → suc i ≤ (m + t ∸ c) / m → i * m + c ≤ t
  row-iff← t c i le with c NP.≤? m + t
  ... | yes c≤ = NP.+-cancelˡ-≤ m _ _ (subst (_≤ m + t) (NP.+-assoc m (i * m) c)
                    (NP.m≤o∸n⇒m+n≤o (m + i * m) c≤ (floor-elim (suc i) (m + t ∸ c) le)))
  ... | no c≰ = ⊥-elim (NP.<⇒≱ m>0 (NP.≤-trans (NP.m≤m+n m (i * m))
                    (subst (m + i * m ≤_) (NP.m≤n⇒m∸n≡0 (NP.≰⇒≥ c≰ ))
                      (floor-elim (suc i) (m + t ∸ c) le))))

  prefix : ∀ r K → sumTo (λ i → [ i NP.<? r ]) K ≡ r ⊓ K
  prefix r zero = sym (NP.⊓-zeroʳ r)
  prefix r (suc K) with K NP.<? r
  ... | yes K<r = trans (cong (_+ 1) (trans (prefix r K) (NP.m≥n⇒m⊓n≡n (NP.<⇒≤ K<r))))
                    (trans (NP.+-comm K 1) (sym (NP.m≥n⇒m⊓n≡n K<r)))
  ... | no K≮r = trans (NP.+-identityʳ _) (trans (prefix r K)
                    (trans (NP.m≤n⇒m⊓n≡m (NP.≮⇒≥ K≮r)) (sym (NP.m≤n⇒m⊓n≡m (NP.≤-trans (NP.≮⇒≥ K≮r) (NP.n≤1+n K))))))

  quot≤ : ∀ t c → (m + t ∸ c) / m ≤ suc t
  quot≤ t c = NP.<⇒≤pred (m<n*o⇒m/o<n {o = m} (NP.≤-<-trans (NP.m∸n≤m (m + t) c)
                (NP.+-monoʳ-< m (NP.≤-<-trans (NP.m≤m*n t m)
                  (subst (t * m <_) (NP.+-comm (t * m) m) (NP.m<m+n (t * m) m>0))))))

-- The number of i ≤ t with i·m + c ≤ t is (m + t ∸ c)/m = max(0, ⌊(t − c)/m⌋ + 1).
row-floor : ∀ t c → sumTo (λ i → [ i * m + c NP.<? suc t ]) (suc t) ≡ (m + t ∸ c) / m
row-floor t c =
  trans (sumTo-cong (suc t) (λ i _ → ind-iff (i * m + c NP.<? suc t) (i NP.<? (m + t ∸ c) / m)
          (λ { (s≤s le) → row-iff→ t c i le }) (λ le → s≤s (row-iff← t c i le))))
    (trans (prefix ((m + t ∸ c) / m) (suc t)) (NP.m≤n⇒m⊓n≡m (quot≤ t c)))

-- dim t of `Curves.SemigroupCount` as a sum of floors, one per residue class j·d.
dim-floor : ∀ t → dim t ≡ sumTo (λ j → (m + t ∸ j * d) / m) m
dim-floor t = sumTo-cong m (λ j _ → row-floor t (j * d))

-- Shifting the pole order by k·m lowers the term by k, as long as the term stays nonnegative.
shift-term : ∀ t c k → c + k * m ≤ m + t → (m + t ∸ (c + k * m)) / m + k ≡ (m + t ∸ c) / m
shift-term t c k le =
  trans (cong (λ z → z / m + k) (sym (NP.∸-+-assoc (m + t) c (k * m))))
    (trans (cong (_+ k) ([m∸n*o]/o≡m/o∸n (m + t ∸ c) k m))
      (NP.m∸n+n≡m (floor-intro k (m + t ∸ c) (NP.m+n≤o⇒m≤o∸n (k * m)
          (subst (_≤ m + t) (NP.+-comm c (k * m)) le)))))

private
  W≤ : ∀ t k → (m ∸ 1) * d + k * m ≤ m + t → W ≤ suc t
  W≤ t k le = NP.+-cancelˡ-≤ (m ∸ 1) _ _
    (subst₂ (_≤_) (trans (cong ((m ∸ 1) *_) (sym (NP.suc-pred d {{ℕ.>-nonZero d>0}}))) (NP.*-suc (m ∸ 1) (d ∸ 1)))
                  (trans (cong (_+ t) (sym (NP.suc-pred m))) (sym (NP.+-suc (m ∸ 1) t)))
      (NP.≤-trans (NP.m≤m+n _ (k * m)) le))
    where open import Relation.Binary.PropositionalEquality using (subst₂)

-- The count identity: if ν b_j = j·d + k_j·m ≤ t + m for all j < m, then
-- Σ_j (m + t ∸ ν b_j)/m + Σ_j k_j + g = t + 1.
reduced-count : ∀ (k : ℕ → ℕ) t → (∀ j → j < m → j * d + k j * m ≤ m + t) →
                sumTo (λ j → (m + t ∸ (j * d + k j * m)) / m) m + sumTo k m + g ≡ suc t
reduced-count k t bound =
  trans (cong (_+ g) (trans (sym (sumTo-+ (λ j → (m + t ∸ (j * d + k j * m)) / m) k m))
          (trans (sumTo-cong m (λ j j<m → shift-term t (j * d) (k j) (bound j j<m))) (sym (dim-floor t)))))
    (dim-formula t (W≤ t (k (m ∸ 1)) (bound (m ∸ 1) (pred< m m>0))))
  where
  pred< : ∀ n → 0 < n → n ∸ 1 < n
  pred< (suc n) _ = NP.n<1+n n
