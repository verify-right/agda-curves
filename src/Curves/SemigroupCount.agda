{-# OPTIONS --safe --without-K #-}
-- Gap count, genus and dimension formula for the numerical semigroup S = ⟨m, d⟩, gcd(m, d) = 1.
--
-- Write W = (m−1)(d−1).  Results (m, d ≥ 1 coprime; the cases m = 1 or d = 1 have W = 0 and are included):
--
--   `gaps-stable`    the number g of gaps is  g = #{n ∉ S : n < K}  for every K ≥ W;
--   `genus-twice`    2·g = W, so g = (m−1)(d−1)/2;
--   `largest-gap`    if W = F+1 then F = m·d − m − d is a gap and every n > F lies in S;
--   `dim-formula`    dim k := #{(i, j) : 0 ≤ j < m, i·m + j·d ≤ k}  satisfies  dim k + g = k + 1  whenever k + 1 ≥ W,
--                    i.e. dim k = k + 1 − g for k ≥ max(0, 2g − 1).
--   `enum`           the elements of S below K, as a list, with length  K − g  for K ≥ W.
--
-- The proof counts n < K by membership; it uses the reflection n ↦ W−1−n, which exchanges gaps and elements
-- (`Curves.SemigroupMembership.symmetry`, `not-both`), and the normal form j ↦ j·d mod m.
--
-- Reference: J. L. Ramírez Alfonsín, "The Diophantine Frobenius Problem", Oxford Lecture Series in
-- Mathematics 30 (2005), §2.1; the symmetry argument is that of Apéry/Sylvester, see also
-- Kunz, "The value-semigroup of a one-dimensional Gorenstein ring", Proc. AMS 25 (1970) 748–751.
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Coprimality using (Coprime)

module Curves.SemigroupCount (m d : ℕ) (m>0 : 0 < m) (d>0 : 0 < d) (cop : Coprime m d) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _∸_; _≤_; s≤s; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.Nat.DivMod using (_/_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Properties as LP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Curves.SemigroupSum
open import Curves.SemigroupMembership m d m>0 cop

private
  instance
    m≢0 : NonZero m
    m≢0 = ℕ.>-nonZero m>0

W : ℕ
W = (m ∸ 1) * (d ∸ 1)

private
  W+m+d : ∀ a b → 0 < a → 0 < b → (a ∸ 1) * (b ∸ 1) + a + b ≡ suc (a * b)
  W+m+d zero b () _
  W+m+d (suc a) zero _ ()
  W+m+d (suc a) (suc b) _ _ = solve 2 (λ a b → a :* b :+ (con 1 :+ a) :+ (con 1 :+ b) := con 1 :+ (con 1 :+ a) :* (con 1 :+ b)) refl a b

W-eq : W + m + d ≡ suc (m * d)
W-eq = W+m+d m d m>0 d>0

------------------------------------------------------------------------
-- Indicators and counts below K.

χ γ : ℕ → ℕ
χ n = [ in? n ]
γ n = 1 ∸ χ n

elems gaps : ℕ → ℕ
elems = sumTo χ
gaps = sumTo γ

χ+γ : ∀ n → χ n + γ n ≡ 1
χ+γ n with in? n
... | yes _ = refl
... | no _ = refl

private
  sumTo-1 : ∀ K → sumTo (λ _ → 1) K ≡ K
  sumTo-1 zero = refl
  sumTo-1 (suc K) = trans (NP.+-comm (sumTo (λ _ → 1) K) 1) (cong suc (sumTo-1 K))

elems+gaps : ∀ K → elems K + gaps K ≡ K
elems+gaps K = trans (sym (sumTo-+ χ γ K)) (trans (sumTo-cong K (λ n _ → χ+γ n)) (sumTo-1 K))

In⇒In′ : ∀ {n} → In n → In′ n
In⇒In′ (j , _ , i , e) = i , j , e

-- Every gap is below W.
gap<W : ∀ {n} → ¬ In n → suc n ≤ W
gap<W {n} ¬in = NP.+-cancelʳ-≤ m _ _ (NP.+-cancelʳ-≤ d _ _ (subst (suc (n + m + d) ≤_) (sym W-eq) (s≤s (gap-bound n ¬in))))

private
  hyp : ∀ n → n < W → n + (W ∸ suc n) + m + d ≡ m * d
  hyp n n<W = NP.suc-injective (trans (cong (λ z → z + m + d) (NP.m+[n∸m]≡n n<W)) W-eq)

-- The reflection n ↦ W−1−n exchanges gaps and elements.
reflect : ∀ n → n < W → γ n ≡ χ (W ∸ suc n)
reflect n n<W with in? n | in? (W ∸ suc n)
... | yes a | yes b = ⊥-elim (not-both (hyp n n<W) (In⇒In′ a) (In⇒In′ b))
... | yes a | no b = refl
... | no a | yes b = refl
... | no a | no b = ⊥-elim (b (symmetry (hyp n n<W) a))

------------------------------------------------------------------------
-- The genus.

-- g = number of gaps of S.
g : ℕ
g = gaps W

private
  tail : ∀ (f : ℕ → ℕ) K → W ≤ K → (∀ n → W ≤ n → f n ≡ 0) → sumTo f K ≡ sumTo f W
  tail f zero W≤K z = cong (sumTo f) (sym (NP.n≤0⇒n≡0 W≤K))
  tail f (suc K) W≤K z with W NP.≤? K
  ... | yes W≤K′ = trans (cong₂ _+_ (tail f K W≤K′ z) (z K W≤K′)) (NP.+-identityʳ _)
  ... | no W≰K = cong (sumTo f) (NP.≤-antisym (NP.≤-trans NP.≤-refl (NP.≮⇒≥ λ s → W≰K (NP.≤-pred s))) W≤K)

-- Gaps are counted exactly once below any K ≥ W.
gaps-stable : ∀ K → W ≤ K → gaps K ≡ g
gaps-stable K W≤K = tail γ K W≤K z
  where
  z : ∀ n → W ≤ n → γ n ≡ 0
  z n W≤n with in? n
  ... | yes _ = refl
  ... | no a = ⊥-elim (NP.<⇒≱ (gap<W a) W≤n)

-- 2g = W = (m−1)(d−1).
genus-twice : g + g ≡ W
genus-twice = trans (cong (_+ g) (sym elems≡g)) (elems+gaps W)
  where
  elems≡g : elems W ≡ g
  elems≡g = trans (sumTo-rev χ W) (sym (sumTo-cong W reflect))

genus-div : g ≡ W / 2
genus-div = sym (trans (cong (_/ 2) (sym (trans (NP.*-comm g 2) (trans (cong (g +_) (NP.+-identityʳ g)) genus-twice)))) (DM.m*n/n≡m g 2))
  where import Data.Nat.DivMod as DM

-- F = m·d − m − d is the largest gap.
largest-gap : ∀ {F} → suc F ≡ W → ¬ In F × (∀ n → F < n → In n)
largest-gap {F} eq = (λ a → not-both h (0 , 0 , refl) (In⇒In′ a)) , beyond
  where
  h : F + m + d ≡ m * d
  h = NP.suc-injective (subst (λ z → z + m + d ≡ suc (m * d)) (sym eq) W-eq)
  beyond : ∀ n → F < n → In n
  beyond n F<n with in? n
  ... | yes a = a
  ... | no a = ⊥-elim (NP.<⇒≱ (gap<W a) (subst (_≤ n) eq F<n))

------------------------------------------------------------------------
-- Dimension formula.  dim k counts the lattice points (i, j), 0 ≤ j < m, i·m + j·d ≤ k.

dim : ℕ → ℕ
dim k = sumTo (λ j → sumTo (λ i → [ i * m + j * d NP.<? suc k ]) (suc k)) m

private
  -- For n < K, the number of i < K with i·m + j·d = n is 1 if n has a representation with this j and 0 otherwise.
  rep-count : ∀ K j n → n < K → sumTo (λ i → δ (i * m + j * d) n) K ≡ [ rep? n j ]
  rep-count K j n n<K = trans (unique-sum (λ i → i * m + j * d ≡ n) (λ i → (i * m + j * d) NP.≟ n) K uniq)
                              same
    where
    P = λ i → i * m + j * d ≡ n
    uniq : ∀ i i′ → i < K → i′ < K → P i → P i′ → i ≡ i′
    uniq i i′ _ _ a b = NP.*-cancelʳ-≡ i i′ m (NP.+-cancelʳ-≡ _ _ _ (trans a (sym b)))
    same : [ search P (λ i → (i * m + j * d) NP.≟ n) K ] ≡ [ rep? n j ]
    same with search P (λ i → (i * m + j * d) NP.≟ n) K | rep? n j
    ... | yes _ | yes _ = refl
    ... | no _ | no _ = refl
    ... | yes (i , _ , e) | no b = ⊥-elim (b (i , e))
    ... | no a | yes (i , e) = ⊥-elim (a (i , NP.≤-<-trans (subst (i ≤_) e (NP.≤-trans (NP.m≤m*n i m) (NP.m≤m+n (i * m) (j * d)))) n<K , e))

  -- Σ_{j<m} [j-th representation of n exists] = χ n, by the normal form.
  col-count : ∀ n → sumTo (λ j → [ rep? n j ]) m ≡ χ n
  col-count n = unique-sum (Rep n) (rep? n) m uniq
    where
    uniq : ∀ j j′ → j < m → j′ < m → Rep n j → Rep n j′ → j ≡ j′
    uniq j j′ j<m j′<m (i , a) (i′ , b) = Data.Product.Base.proj₁ (rep-unique {i} {i′} {j} {j′} j<m j′<m (trans a (sym b)))

  row-count : ∀ k j → sumTo (λ i → [ i * m + j * d NP.<? suc k ]) (suc k) ≡ sumTo (λ n → [ rep? n j ]) (suc k)
  row-count k j =
    trans (sumTo-cong (suc k) (λ i _ → lt-sum (i * m + j * d) (suc k)))
      (trans (sumTo-swap (λ i n → δ (i * m + j * d) n) (suc k) (suc k))
             (sumTo-cong (suc k) (λ n n<K → rep-count (suc k) j n n<K)))

-- The lattice points below the line counted by the dimension formula are the elements of S up to k.
dim-elems : ∀ k → dim k ≡ elems (suc k)
dim-elems k =
  trans (sumTo-cong m (λ j _ → row-count k j))
    (trans (sumTo-swap (λ j n → [ rep? n j ]) m (suc k))
           (sumTo-cong (suc k) (λ n _ → col-count n)))

-- dim k = k + 1 − g for k + 1 ≥ W = 2g, that is, for k ≥ max(0, 2g − 1).
dim-formula : ∀ k → W ≤ suc k → dim k + g ≡ suc k
dim-formula k W≤ = trans (cong₂ _+_ (dim-elems k) (sym (gaps-stable (suc k) W≤))) (elems+gaps (suc k))

------------------------------------------------------------------------
-- Explicit enumeration of the elements below K.

private
  pick : ∀ {A : Set} → Dec A → ℕ → List ℕ
  pick (yes _) n = n ∷ []
  pick (no _) n = []

  length-pick : ∀ {A : Set} (a? : Dec A) n → length (pick a? n) ≡ [ a? ]
  length-pick (yes _) n = refl
  length-pick (no _) n = refl

enum : ℕ → List ℕ
enum zero = []
enum (suc K) = enum K ++ pick (in? K) K

length-enum : ∀ K → length (enum K) ≡ elems K
length-enum zero = refl
length-enum (suc K) = trans (LP.length-++ (enum K) {pick (in? K) K}) (cong₂ _+_ (length-enum K) (length-pick (in? K) K))
