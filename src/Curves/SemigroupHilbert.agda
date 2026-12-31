{-# OPTIONS --safe --without-K #-}
-- Hilbert series, symmetry and conductor of the numerical semigroup S = ⟨m, d⟩, gcd(m, d) = 1.
--
-- χ n is 1 if n ∈ S and 0 otherwise, so H(t) = Σ χ(n) tⁿ is the Hilbert series of S. g is the number of gaps of S
-- (the semigroup genus; it need not equal the geometric genus of a curve with this semigroup).
--
-- Results, coefficientwise.
--   `hilbert-rows`  (1 − tᵐ)·H(t) = Σ_{j<m} t^(jd).
--   `hilbert`       (1 − tᵐ)(1 − t^d)·H(t) = 1 − t^(md).
-- Restated from `Curves.SemigroupCount` in terms of g:
--   `symmetric`     for n < 2g:  n ∉ S  if and only if  2g − 1 − n ∈ S.
--   `conductor`     every n ≥ 2g lies in S, and if g > 0 then 2g − 1 does not.
--
-- References: J. L. Ramírez Alfonsín, The Diophantine Frobenius Problem, OLSM 30 (2005), §2.1 and §3 (the series
-- (1 − t^(md))/((1 − tᵐ)(1 − t^d))); E. Kunz, Proc. AMS 25 (1970) 748–751 (symmetry).
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Coprimality using (Coprime)

module Curves.SemigroupHilbert (m d : ℕ) (m>0 : 0 < m) (d>0 : 0 < d) (cop : Coprime m d) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _∸_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Curves.SemigroupSum using ([_]; search)
open import Curves.SemigroupMembership m d m>0 cop using (In; in?; rep-unique; gap-bound)
open import Curves.SemigroupCount m d m>0 d>0 cop using (W; W-eq; χ; g; genus-twice; largest-gap; reflect)

2g≡W : g + g ≡ W
2g≡W = genus-twice

------------------------------------------------------------------------
-- Symmetry and conductor.

symmetric : ∀ n → n < g + g → (¬ In n → In (g + g ∸ suc n)) × (In (g + g ∸ suc n) → ¬ In n)
symmetric n lt = subst (λ w → (¬ In n → In (w ∸ suc n)) × (In (w ∸ suc n) → ¬ In n)) (sym 2g≡W)
    (both (in? n) (in? (W ∸ suc n)) (reflect n (subst (n <_) 2g≡W lt)))
  where
  both : (a : Dec (In n)) (b : Dec (In (W ∸ suc n))) → 1 ∸ [ a ] ≡ [ b ] →
         (¬ In n → In (W ∸ suc n)) × (In (W ∸ suc n) → ¬ In n)
  both (yes a) (yes b) ()
  both (yes a) (no b) _ = (λ na → ⊥-elim (na a)) , (λ h → ⊥-elim (b h))
  both (no a) (yes b) _ = (λ _ → b) , (λ _ → a)
  both (no a) (no b) ()

conductor : (∀ n → g + g ≤ n → In n) × (0 < g → ¬ In (g + g ∸ 1))
conductor = above , last
  where
  above : ∀ n → g + g ≤ n → In n
  above n le with in? n
  ... | yes a = a
  ... | no a = ⊥-elim (NP.n≮n (m * d) (subst (_≤ m * d) W-eq (NP.≤-trans
          (NP.+-monoˡ-≤ d (NP.+-monoˡ-≤ m (subst (_≤ n) 2g≡W le))) (gap-bound n a))))
  last : 0 < g → ¬ In (g + g ∸ 1)
  last g>0 = proj₁ (largest-gap {g + g ∸ 1} (trans (NP.m+[n∸m]≡n (NP.≤-trans g>0 (NP.m≤m+n g g))) 2g≡W))

------------------------------------------------------------------------
-- The Hilbert series.

-- The coefficient of tⁿ in tᵏ·Σ f(i) tⁱ.
shift : ℕ → (ℕ → ℕ) → ℕ → ℕ
shift k f n with k NP.≤? n
... | yes _ = f (n ∸ k)
... | no _ = 0

-- n = j·d with j < m.
Row : ℕ → Set
Row n = Σ ℕ λ j → j < m × j * d ≡ n

row? : ∀ n → Dec (Row n)
row? n = search (λ j → j * d ≡ n) (λ j → (j * d) NP.≟ n) m

private
  row-in : ∀ {n} → Row n → In n
  row-in (j , j<m , e) = j , j<m , 0 , e

  up : ∀ {n} → m ≤ n → In (n ∸ m) → In n
  up {n} le (j , j<m , i , e) = j , j<m , suc i , trans (NP.+-assoc m (i * m) (j * d)) (trans (cong (m +_) e) (NP.m+[n∸m]≡n le))

  disjoint : ∀ {n} → Row n → m ≤ n → In (n ∸ m) → ⊥
  disjoint {n} (j , j<m , e) le (j′ , j′<m , i , e′) =
    NP.0≢1+n (proj₂ (rep-unique {0} {suc i} {j} {j′} j<m j′<m
      (trans e (sym (trans (NP.+-assoc m (i * m) (j′ * d)) (trans (cong (m +_) e′) (NP.m+[n∸m]≡n le)))))))

  split : ∀ {n} → In n → ¬ Row n → m ≤ n × In (n ∸ m)
  split (j , j<m , zero , e) no-row = ⊥-elim (no-row (j , j<m , e))
  split {n} (j , j<m , suc i , e) _ = subst (m ≤_) e′ (NP.m≤m+n m (i * m + j * d)) ,
    (j , j<m , i , trans (sym (NP.m+n∸m≡n m (i * m + j * d))) (cong (_∸ m) e′))
    where
    e′ : m + (i * m + j * d) ≡ n
    e′ = trans (sym (NP.+-assoc m (i * m) (j * d))) e

-- (1 − tᵐ) H = Σ_{j<m} t^(jd).
hilbert-rows : ∀ n → χ n ≡ shift m χ n + [ row? n ]
hilbert-rows n with m NP.≤? n
... | yes le = go (in? n) (in? (n ∸ m)) (row? n)
  where
  go : (a : Dec (In n)) (b : Dec (In (n ∸ m))) (r : Dec (Row n)) → [ a ] ≡ [ b ] + [ r ]
  go _ (yes b) (yes r) = ⊥-elim (disjoint r le b)
  go (yes _) (yes _) (no _) = refl
  go (no a) (yes b) (no _) = ⊥-elim (a (up le b))
  go (yes _) (no _) (yes _) = refl
  go (no a) (no _) (yes r) = ⊥-elim (a (row-in r))
  go (yes a) (no b) (no r) = ⊥-elim (b (proj₂ (split a r)))
  go (no _) (no _) (no _) = refl
... | no nle = go (in? n) (row? n)
  where
  go : (a : Dec (In n)) (r : Dec (Row n)) → [ a ] ≡ [ r ]
  go (yes _) (yes _) = refl
  go (yes a) (no r) = ⊥-elim (nle (proj₁ (split a r)))
  go (no a) (yes r) = ⊥-elim (a (row-in r))
  go (no _) (no _) = refl

private
  indicator : ∀ {A B : Set} (a : Dec A) (b : Dec B) → (A → B) → (B → A) → [ a ] ≡ [ b ]
  indicator (yes _) (yes _) _ _ = refl
  indicator (no _) (no _) _ _ = refl
  indicator (yes a) (no b) f _ = ⊥-elim (b (f a))
  indicator (no a) (yes b) _ h = ⊥-elim (a (h b))

  never : Dec ⊥
  never = no λ b → b

  -- (1 − t^d) Σ_{j<m} t^(jd) = 1 − t^(md).
  rows : ∀ n → [ row? n ] + [ (m * d) NP.≟ n ] ≡ shift d (λ k → [ row? k ]) n + [ 0 NP.≟ n ]
  rows zero with d NP.≤? 0
  ... | yes le = ⊥-elim (NP.<⇒≱ d>0 le)
  ... | no _ = cong₂ _+_ (indicator (row? 0) (0 NP.≟ 0) (λ _ → refl) (λ _ → 0 , m>0 , refl))
    (indicator ((m * d) NP.≟ 0) never (λ e → ⊥-elim (NP.<-irrefl (sym e) (NP.*-mono-< m>0 d>0))) (λ ()))
  rows n@(suc _) with d NP.≤? n
  ... | no nle = cong₂ _+_ (indicator (row? n) never low (λ ()))
      (indicator ((m * d) NP.≟ n) never (λ e → ⊥-elim (nle (subst (d ≤_) e (md≥d m>0)))) (λ ()))
    where
    md≥d : ∀ {k} → 0 < k → d ≤ k * d
    md≥d {suc k} _ = NP.m≤m+n d (k * d)
    low : Row n → ⊥
    low (zero , _ , ())
    low (suc j , _ , e) = nle (subst (d ≤_) e (NP.m≤m+n d (j * d)))
  ... | yes le = trans (go (row? n) ((m * d) NP.≟ n) (row? (n ∸ d))) (sym (NP.+-identityʳ _))
    where
    back : Row (n ∸ d) → Σ ℕ λ j → j < m × suc j * d ≡ n
    back (j , j<m , e) = j , j<m , trans (cong (d +_) e) (NP.m+[n∸m]≡n le)
    down : ∀ j → suc j * d ≡ n → j * d ≡ n ∸ d
    down j e = trans (sym (NP.m+n∸m≡n d (j * d))) (cong (_∸ d) e)
    go : (a : Dec (Row n)) (b : Dec (m * d ≡ n)) (c : Dec (Row (n ∸ d))) → [ a ] + [ b ] ≡ [ c ]
    go (yes (zero , _ , ())) _ _
    go (yes (suc j , j<m , e)) (yes md) _ = ⊥-elim (NP.<-irrefl
      (NP.*-cancelʳ-≡ (suc j) m d {{ℕ.>-nonZero d>0}} (trans e (sym md))) j<m)
    go (yes (suc j , j<m , e)) (no _) (yes _) = refl
    go (yes (suc j , j<m , e)) (no _) (no c) = ⊥-elim (c (j , NP.<-trans (NP.n<1+n j) j<m , down j e))
    go (no a) (yes md) (yes _) = refl
    go (no a) (yes md) (no c) = ⊥-elim (c (last m m>0 refl))
      where
      last : ∀ k → 0 < k → k ≡ m → Row (n ∸ d)
      last (suc k) _ e = k , NP.≤-reflexive e , down k (trans (cong (_* d) e) md)
    go (no a) (no b) (yes c) with back c
    ... | j , j<m , e with NP.m≤n⇒m<n∨m≡n j<m
    ...   | inj₁ lt = ⊥-elim (a (suc j , lt , e))
    ...   | inj₂ eq = ⊥-elim (b (trans (cong (_* d) (sym eq)) e))
    go (no _) (no _) (no _) = refl

-- (1 − tᵐ)(1 − t^d) H = 1 − t^(md), written without subtraction.
hilbert : ∀ n → χ n + shift d (shift m χ) n + [ (m * d) NP.≟ n ] ≡ shift m χ n + shift d χ n + [ 0 NP.≟ n ]
hilbert n = trans (cong (λ v → v + shift d (shift m χ) n + [ (m * d) NP.≟ n ]) (hilbert-rows n))
  (trans (arrange (shift m χ n) [ row? n ] (shift d (shift m χ) n) [ (m * d) NP.≟ n ])
  (trans (cong (λ v → shift m χ n + shift d (shift m χ) n + v) (rows n))
  (trans (arrange′ (shift m χ n) (shift d (shift m χ) n) (shift d (λ k → [ row? k ]) n) [ 0 NP.≟ n ])
  (cong (λ v → shift m χ n + v + [ 0 NP.≟ n ]) (sym distrib)))))
  where
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver
  arrange : ∀ a b c e → a + b + c + e ≡ a + c + (b + e)
  arrange = solve 4 (λ a b c e → a :+ b :+ c :+ e := a :+ c :+ (b :+ e)) refl
  arrange′ : ∀ a b c e → a + b + (c + e) ≡ a + (b + c) + e
  arrange′ = solve 4 (λ a b c e → a :+ b :+ (c :+ e) := a :+ (b :+ c) :+ e) refl
  distrib : shift d χ n ≡ shift d (shift m χ) n + shift d (λ k → [ row? k ]) n
  distrib with d NP.≤? n
  ... | yes _ = hilbert-rows (n ∸ d)
  ... | no _ = refl
