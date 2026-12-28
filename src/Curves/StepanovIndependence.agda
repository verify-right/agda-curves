{-# OPTIONS --safe --without-K #-}
-- Independence of the powers f^(iE), 0 ≤ i < m, over the substituted polynomials, for q = mE + 1.
--
-- Setting. R is a commutative ring with decidable zero test and no zero divisors (`DecDomain`). R[X] is
-- `Polynomial.ListRing R`, R[X][Y] is `Polynomial.ListRing` of that ring, and for P ∈ R[X][Y],
-- P(X, X^q) is `Polynomial.XqDigits.subst q P`.
--
-- Result (`independence`). Let q = mE + 1, f ∈ R[X] of degree d with gcd(m, d) = 1, and U_0, …, U_{m−1} ∈ R[X][Y] with
-- X-degrees at most K, where m·K + m·d < q. If some U_i ≠ 0, then
--     Σ_{i<m} U_i(X, X^q) · f^(iE) ≠ 0   in R[X].
-- This replaces the squaring argument of `Curves.StepanovNonvanishing` (m = 2) by a comparison of leading degrees.
--
-- Proof. If U_i ≠ 0 has Y-degree l and its leading coefficient has X-degree j ≤ K, then U_i(X, X^q) has degree
-- l·q + j (`subst-degree`) and the i-th term has degree l·q + j + i·E·d (`term-degree`). Two terms i < k with the
-- same degree give, after multiplying by m and using mE = q − 1,
--     (m·l)·q + (m·j + δ·d) = (m·l′ + δ·d)·q + m·j′,   δ = k − i.
-- Both remainders are below q, so m·j + δ·d = m·j′ and m divides δ·d. Since gcd(m, d) = 1, m divides δ, which is
-- impossible for 0 < δ < m (`degrees-distinct`). A sum of nonzero polynomials of pairwise distinct degrees is
-- nonzero (`sum-view`).
--
-- The case gcd(m, d) > 1 needs the general independence of 1, g, …, g^(m−1) over R(X, Y) for g^m = f(Y)/f(X); it is
-- not covered.
--
-- Source: Stepanov's method for y^m = f(x), W. M. Schmidt, Equations over Finite Fields: An Elementary
-- Approach, LNM 536, Ch. II. The degree comparison here is a direct argument; the source's case analysis was not consulted.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.StepanovIndependence {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using (_divMod_; result)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties
open import Data.Product.Base using (_×_; _,_; proj₂; proj₁)
open import Data.Nat.Divisibility using (_∣_; ∣m+n∣m⇒∣n; m∣m*n; ∣⇒≤)
open import Data.Nat.Coprimality using (Coprime; coprime-divisor)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using ([])
open import Data.Product.Base using (∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
import Polynomial.ListRing R as X
import Polynomial.ListRing X.polyRing as Y
import Polynomial.XqDigits R as D
import Curves.StepanovNonvanishing R Dom as NV
import Curves.PolynomialDegree R Dom as D1
import Curves.PolynomialDegree X.polyRing D1.polyDomain as D2
private module R = CommutativeRing R
private module G = CommutativeRing X.polyRing

private
  below-lemma : ∀ quot l q r → r < q → quot < l → r + quot * q < l * q
  below-lemma quot l q r r<q q<l =
    ℕP.<-≤-trans (ℕP.+-monoˡ-< (quot * q) r<q) (ℕP.*-monoˡ-≤ q q<l)

  coeff-≡ : ∀ (p : X.Poly) {m n} → m ≡ n → X.coeff p m R.≈ X.coeff p n
  coeff-≡ p ≡.refl = R.refl

-- Leading term of P(X, X^q).
subst-degree : ∀ q P l j → j < q → D.Below q P → D2.Degree P l → D1.Degree (Y.coeff P l) j →
  D1.Degree (D.subst q P) (l * q + j)
subst-degree (suc q′) P l j j<q b DP DC = D1.degree-at lead above
  where
  q = suc q′
  lead : ¬ (X.coeff (D.subst q P) (l * q + j) R.≈ R.0#)
  lead z = D1.leading DC (R.trans (R.sym (D.digit q P l j j<q b)) z)

  digit-at : ∀ n quot r → r < q → n ≡ quot * q + r → X.coeff (D.subst q P) n R.≈ X.coeff (Y.coeff P quot) r
  digit-at n quot r r<q ≡.refl = D.digit q P quot r r<q b

  go : ∀ n quot r → r < q → n ≡ quot * q + r → l * q + j < n → X.coeff (D.subst q P) n R.≈ R.0#
  go n quot r r<q n≡ lt with ℕP.<-cmp quot l
  ... | tri> _ _ l<quot = R.trans (digit-at n quot r r<q n≡) (X.at (D2.above DP quot l<quot) r)
  ... | tri≈ _ ≡.refl _ = R.trans (digit-at n quot r r<q n≡) (D1.above DC r (ℕP.+-cancelˡ-< (l * q) j r (≡.subst (l * q + j <_) n≡ lt)))
  ... | tri< quot<l _ _ = ⊥-elim (ℕP.<-irrefl ≡.refl (ℕP.<-≤-trans (≡.subst (_< l * q) (≡.sym (≡.trans n≡ (ℕP.+-comm (quot * q) r))) (below-lemma quot l q r r<q quot<l)) (ℕP.≤-trans (ℕP.m≤m+n (l * q) j) (ℕP.<⇒≤ lt)) ))

  above : D1.Bound (D.subst q P) (l * q + j)
  above n lt with n divMod q
  ... | result quot rem eq = go n quot (toℕ rem) (Data.Fin.Properties.toℕ<n rem) (≡.trans eq (ℕP.+-comm (toℕ rem) (quot * q))) lt

------------------------------------------------------------------------
-- Leading degrees of the terms i = 0, …, m − 1 are pairwise distinct.

private
  next-block : ∀ q x r → r < q → x * q + r < suc x * q
  next-block q x r r<q = ≡.subst (x * q + r <_) (ℕP.+-comm (x * q) q) (ℕP.+-monoʳ-< (x * q) r<q)

  lower-block : ∀ q x x′ r r′ → r < q → x < x′ → x * q + r < x′ * q + r′
  lower-block q x x′ r r′ r<q x<x′ =
    ℕP.<-≤-trans (next-block q x r r<q) (ℕP.≤-trans (ℕP.*-monoˡ-≤ q x<x′) (ℕP.m≤m+n (x′ * q) r′))

-- Division with remainder is unique.
div-unique : ∀ q x r x′ r′ → r < q → r′ < q → x * q + r ≡ x′ * q + r′ → x ≡ x′ × r ≡ r′
div-unique q x r x′ r′ r<q r′<q eq with ℕP.<-cmp x x′
... | tri≈ _ ≡.refl _ = ≡.refl , ℕP.+-cancelˡ-≡ (x * q) r r′ eq
... | tri< x<x′ _ _ = ⊥-elim (ℕP.<-irrefl eq (lower-block q x x′ r r′ r<q x<x′))
... | tri> _ _ x′<x = ⊥-elim (ℕP.<-irrefl (≡.sym eq) (lower-block q x′ x r′ r r′<q x′<x))

private
  -- Multiplying lhs by m and adding δ·d gives the same as rearranging into the form (x·q + r).
  rearrange-l : ∀ m E l j i δ d →
    (m * l) * suc (m * E) + (m * j + δ * d) + (m * (i * E * d)) ≡
    m * (l * suc (m * E) + j + i * E * d) + δ * d
  rearrange-l = solve-∀

  rearrange-r : ∀ m E l′ j′ i δ d →
    (m * l′ + δ * d) * suc (m * E) + m * j′ + (m * (i * E * d)) ≡
    m * (l′ * suc (m * E) + j′ + (i + δ) * E * d) + δ * d
  rearrange-r = solve-∀

-- Distinct terms have distinct leading degrees. The number m of terms is coprime to the degree d of f.
degrees-distinct : ∀ m d E l l′ j j′ i δ K → Coprime m d → 0 < δ → i + δ < m → j ≤ K → j′ ≤ K →
  m * K + m * d < suc (m * E) →
  l * suc (m * E) + j + i * E * d ≢ l′ * suc (m * E) + j′ + (i + δ) * E * d
degrees-distinct m d E l l′ j j′ i δ K cop 0<δ iδ<m jK j′K small eq = ℕP.<-irrefl ≡.refl (ℕP.<-≤-trans (ℕP.≤-<-trans (ℕP.m≤m+n δ i) (ℕP.≤-<-trans (ℕP.≤-reflexive (ℕP.+-comm δ i)) iδ<m)) (∣⇒≤ ⦃ ℕ.>-nonZero 0<δ ⦄ m∣δ))
  where
  q = suc (m * E)
  mj<q : m * j + δ * d < q
  mj<q = ℕP.≤-<-trans (ℕP.+-mono-≤ (ℕP.*-monoʳ-≤ m jK) (ℕP.*-monoˡ-≤ d (ℕP.<⇒≤ (ℕP.≤-<-trans (ℕP.m≤m+n δ i) (ℕP.≤-<-trans (ℕP.≤-reflexive (ℕP.+-comm δ i)) iδ<m))))) small
  mj′<q : m * j′ < q
  mj′<q = ℕP.≤-<-trans (ℕP.≤-trans (ℕP.*-monoʳ-≤ m j′K) (ℕP.m≤m+n (m * K) (m * d))) small
  balance : (m * l) * q + (m * j + δ * d) + m * (i * E * d) ≡ (m * l′ + δ * d) * q + m * j′ + m * (i * E * d)
  balance = ≡.trans (rearrange-l m E l j i δ d)
            (≡.trans (≡.cong (λ z → m * z + δ * d) eq) (≡.sym (rearrange-r m E l′ j′ i δ d)))
  uniq : (m * l) * q + (m * j + δ * d) ≡ (m * l′ + δ * d) * q + m * j′
  uniq = ℕP.+-cancelʳ-≡ _ _ _ balance
  rem≡ : m * j + δ * d ≡ m * j′
  rem≡ = proj₂ (div-unique q (m * l) (m * j + δ * d) (m * l′ + δ * d) (m * j′) mj<q mj′<q uniq)
  m∣δd : m ∣ δ * d
  m∣δd = ∣m+n∣m⇒∣n (≡.subst (m ∣_) (≡.sym rem≡) (m∣m*n j′)) (m∣m*n j)
  m∣δ : m ∣ δ
  m∣δ = coprime-divisor cop (≡.subst (m ∣_) (ℕP.*-comm δ d) m∣δd)

------------------------------------------------------------------------
-- A sum of polynomials of pairwise distinct degrees is nonzero.

degree-+ˡ : ∀ {p s a b} → D1.Degree p a → D1.Degree s b → a < b → D1.Degree (p X.+ₚ s) b
degree-+ˡ {p} {s} {a} {b} Dp Ds a<b = D1.degree-at
  (λ z → D1.leading Ds (R.trans (R.sym (R.trans (R.+-cong (D1.above Dp b a<b) R.refl) (R.+-identityˡ _)))
                                (R.trans (R.sym (X.coeff-+ p s b)) z)))
  (λ n lt → R.trans (X.coeff-+ p s n) (R.trans (R.+-cong (D1.above Dp n (ℕP.<-trans a<b lt)) (D1.above Ds n lt)) (R.+-identityˡ _)))

degree-+ʳ : ∀ {p s a b} → D1.Degree p a → D1.Degree s b → b < a → D1.Degree (p X.+ₚ s) a
degree-+ʳ {p} {s} {a} {b} Dp Ds b<a = D1.degree-at
  (λ z → D1.leading Dp (R.trans (R.sym (R.trans (R.+-cong R.refl (D1.above Ds a b<a)) (R.+-identityʳ _)))
                                (R.trans (R.sym (X.coeff-+ p s a)) z)))
  (λ n lt → R.trans (X.coeff-+ p s n) (R.trans (R.+-cong (D1.above Dp n lt) (D1.above Ds n (ℕP.<-trans b<a lt))) (R.+-identityˡ _)))

zero-step : ∀ (T : ℕ → X.Poly) n → D1.Zero (T n) → (∀ i → i < n → D1.Zero (T i)) → ∀ i → i < suc n → D1.Zero (T i)
zero-step T n zn allz i i<sn with ℕP.<-cmp i n
... | tri< i<n _ _ = allz i i<n
... | tri≈ _ ≡.refl _ = zn
... | tri> _ _ n<i = ⊥-elim (ℕP.≤⇒≯ (ℕP.≤-pred i<sn) n<i)

-- Σ T n = T 0 + (T 1 + … ), a sum of n terms.
sumTerms : (ℕ → X.Poly) → ℕ → X.Poly
sumTerms T zero = []
sumTerms T (suc n) = T n X.+ₚ sumTerms T n

-- Either all terms vanish, or the sum has the degree of one of its terms.
sum-view : ∀ (T : ℕ → X.Poly) n →
  (∀ i k d d′ → i < k → k < n → D1.Degree (T i) d → D1.Degree (T k) d′ → d ≢ d′) →
  (D1.Zero (sumTerms T n) × (∀ i → i < n → D1.Zero (T i))) ⊎
  (∃ λ d → D1.Degree (sumTerms T n) d × ∃ λ i → i < n × D1.Degree (T i) d)
sum-view T zero hyp = inj₁ (X.≈-refl , λ i ())
sum-view T (suc n) hyp with sum-view T n (λ i k d d′ i<k k<n → hyp i k d d′ i<k (ℕP.<-trans k<n (ℕP.n<1+n n)))
... | inj₁ (z , allz) with D1.view (T n)
...   | D1.zero-poly zn = inj₁ (X.≈-trans (X.+-cong zn z) (G.+-identityˡ []) ,
          zero-step T n zn allz)
...   | D1.degree a Da = inj₂ (a , D1.degree-cong (X.≈-sym (X.≈-trans (X.+-cong X.≈-refl z) (X.+-identityʳₚ _))) Da , n , ℕP.n<1+n n , Da)
sum-view T (suc n) hyp | inj₂ (d , Dσ , i , i<n , Di) with D1.view (T n)
... | D1.zero-poly zn = inj₂ (d , D1.degree-cong (X.≈-sym (X.≈-trans (X.+-cong zn X.≈-refl) (G.+-identityˡ _))) Dσ , i , ℕP.<-trans i<n (ℕP.n<1+n n) , Di)
... | D1.degree a Da with ℕP.<-cmp a d
...   | tri< a<d _ _ = inj₂ (d , degree-+ˡ Da Dσ a<d , i , ℕP.<-trans i<n (ℕP.n<1+n n) , Di)
...   | tri≈ _ a≡d _ = ⊥-elim (hyp i n d a i<n (ℕP.n<1+n n) Di Da (≡.sym a≡d))
...   | tri> _ _ d<a = inj₂ (a , degree-+ʳ Da Dσ d<a , n , ℕP.n<1+n n , Da)

------------------------------------------------------------------------
-- Independence.

private
  pow-degree : ∀ {f d} n → D1.Degree f d → D1.Degree (NV.pow n f) (n * d)
  pow-degree {f} {d} zero D = D1.degree-at (λ z → D1.leading D (one≈0 z)) (λ { (suc n) _ → R.refl })
    where
    -- 1 ≈ 0 would make the nonzero leading coefficient zero.
    one≈0 : R.1# R.≈ R.0# → X.coeff f d R.≈ R.0#
    one≈0 h = R.trans (R.sym (R.*-identityʳ _)) (R.trans (R.*-cong R.refl h) (R.zeroʳ _))
  pow-degree (suc n) D = D1.degree-* D (pow-degree n D)

-- Σ_{i<m} U_i(X, X^q) · f^(iE) with U_i ∈ R[X][Y], as a polynomial in R[X].
term : ℕ → ℕ → X.Poly → (ℕ → Y.Poly) → ℕ → X.Poly
term q E f U i = D.subst q (U i) X.*ₚ NV.pow (i * E) f

-- Each nonzero term has the leading degree l·q + j + i·E·d, where l is the Y-degree of U_i and j the X-degree of its
-- leading coefficient.
term-degree : ∀ q E K f d U i → K < q → D1.Degree f d → D.Below (suc K) (U i) → ¬ (U i Y.≈ₚ []) →
  ∃ λ l → ∃ λ j → j ≤ K × D1.Degree (term q E f U i) (l * q + j + i * E * d)
term-degree q E K f d U i K<q Df b nz with D2.view (U i)
... | D2.zero-poly z = ⊥-elim (nz z)
... | D2.degree l Dl with D1.view (Y.coeff (U i) l)
...   | D1.zero-poly z = ⊥-elim (D2.leading Dl z)
...   | D1.degree j Dj = l , j , j≤K , D1.degree-* (subst-degree q (U i) l j (ℕP.≤-<-trans j≤K K<q) (D.Below-mono {suc K} {q} {U i} K<q b) Dl Dj) (pow-degree (i * E) Df)
  where
  j≤K : j ≤ K
  j≤K = ℕP.≤-pred (ℕP.≰⇒> (λ sK≤j → D1.leading Dj (b l j sK≤j)))

degrees-distinct′ : ∀ m d E l l′ j j′ i k δ K → Coprime m d → 0 < δ → i + δ ≡ k → k < m → j ≤ K → j′ ≤ K →
  m * K + m * d < suc (m * E) →
  l * suc (m * E) + j + i * E * d ≢ l′ * suc (m * E) + j′ + k * E * d
degrees-distinct′ m d E l l′ j j′ i k δ K cop 0<δ ≡.refl k<m jK j′K small =
  degrees-distinct m d E l l′ j j′ i δ K cop 0<δ k<m jK j′K small

private
  term-zero : ∀ q E f U i → U i Y.≈ₚ [] → D1.Zero (term q E f U i)
  term-zero q E f U i z = X.zero-* (NV.pow (i * E) f) (D.subst-cong {q} z)

-- Result. Let q = mE + 1, f ∈ R[X] of degree d with gcd(m, d) = 1, and U_0, …, U_{m−1} ∈ R[X][Y] with X-degrees at
-- most K, where m·K + m·d < q. If some U_i ≠ 0, then Σ_{i<m} U_i(X, X^q) f^(iE) ≠ 0.
independence : ∀ m d E K f (U : ℕ → Y.Poly) → Coprime m d → D1.Degree f d →
  (∀ i → i < m → D.Below (suc K) (U i)) → m * K + m * d < suc (m * E) →
  (∃ λ i → i < m × ¬ (U i Y.≈ₚ [])) → ¬ D1.Zero (sumTerms (term (suc (m * E)) E f U) m)
independence m d E K f U cop Df b small (i₀ , i₀<m , nz₀) zero-sum = go (sum-view T m distinct)
  where
  q = suc (m * E)
  T = term q E f U
  instance _ = ℕ.>-nonZero (ℕP.≤-<-trans z≤n i₀<m)
  K<q : suc K ≤ q
  K<q = ℕP.<-≤-trans (ℕP.≤-<-trans (ℕP.≤-trans (ℕP.m≤n*m K m) (ℕP.m≤m+n (m * K) (m * d))) small) ℕP.≤-refl
  nonzeroU : ∀ i d₁ → D1.Degree (T i) d₁ → ¬ (U i Y.≈ₚ [])
  nonzeroU i d₁ D z = D1.degree-nonzero D (term-zero q E f U i z)
  distinct : ∀ i k d₁ d₂ → i < k → k < m → D1.Degree (T i) d₁ → D1.Degree (T k) d₂ → d₁ ≢ d₂
  distinct i k d₁ d₂ i<k k<m D₁ D₂ eq with term-degree q E K f d U i K<q Df (b i (ℕP.<-trans i<k k<m)) (nonzeroU i d₁ D₁)
                                          | term-degree q E K f d U k K<q Df (b k k<m) (nonzeroU k d₂ D₂)
  ... | l , j , jK , Dt₁ | l′ , j′ , j′K , Dt₂ with ℕP.m≤n⇒∃[o]m+o≡n i<k
  ... | o , ik = degrees-distinct′ m d E l l′ j j′ i k (suc o) K cop (s≤s z≤n) (≡.trans (ℕP.+-suc i o) ik) k<m jK j′K small
        (≡.trans (≡.sym (D1.degree-unique D₁ Dt₁)) (≡.trans eq (D1.degree-unique D₂ Dt₂)))
  go : (D1.Zero (sumTerms T m) × (∀ i → i < m → D1.Zero (T i))) ⊎ (∃ λ e → D1.Degree (sumTerms T m) e × ∃ λ i → i < m × D1.Degree (T i) e) → _
  go (inj₁ (_ , allz)) with term-degree q E K f d U i₀ K<q Df (b i₀ i₀<m) nz₀
  ... | _ , _ , _ , Dt = D1.degree-nonzero Dt (allz i₀ i₀<m)
  go (inj₂ (e , De , _)) = D1.degree-nonzero De zero-sum
