{-# OPTIONS --safe --without-K #-}
-- The count of the candidate differentials xⁱ dx / yʲ of y^m = f(x), deg f = d, Δ = gcd(m, d).
--
-- A pair (i, j) is admissible when 1 ≤ j < m and m(i + 1) ≤ jd − Δ.  This module is arithmetic only: it does not
-- define differentials or valuations, does not prove that xⁱ dx / yʲ is regular or that these form a basis, and
-- does not prove that the count is the geometric genus.  Those statements need squarefree f and char ∤ m.
--
-- Results, with count = #{admissible (i, j)}:
--   `bounded`, `row-count`   row j has ⌊(jd − Δ)/m⌋ admissible i, all below d.
--   `floor-Δ`                ⌊(jd − Δ)/m⌋ = ⌊(jd − 1)/m⌋ for j > 0, as Δ divides m and jd.
--   `pair`                   ⌊(jd−1)/m⌋ + ⌊((m−j)d−1)/m⌋ + [m ∣ jd] + 1 = d for 0 < j < m.
--   `exceptional`            m ∣ jd for exactly Δ − 1 values 0 < j < m.  These are the multiples of q = m/Δ
--                            (`PoleSpaceGenus.q∣`, `PoleSpaceGenusExact.q∣⇒`).
--   `count≡g`                count = g, the pole-space genus of `Curves.PoleSpaceGenus`.
--   `twice`                  2·count + (Δ − 1) = (m − 1)(d − 1).
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3 (genus of
-- Kummer extensions).
open import Data.Nat.Base using (ℕ; _<_; _*_)
open import Data.Nat.Coprimality using (Coprime)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Curves.DifferentialBasisCount (m d Δ q d′ : ℕ) (m>0 : 0 < m) (d>0 : 0 < d) (Δ>0 : 0 < Δ)
                                     (m≡ : m ≡ Δ * q) (d≡ : d ≡ Δ * d′) (cop : Coprime q d′) where

open import Data.Nat.Base using (zero; suc; _+_; _∸_; _≤_; s≤s; z≤n; NonZero; >-nonZero; _/_; _%_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod
  using (m≡m%n+[m/n]*n; m%n<n; m/n*n≤m; /-monoˡ-≤; m*n/n≡m; m<n⇒m/n≡0; +-distrib-/-∣ʳ)
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides; m%n≡0⇒n∣m; ∣m+n∣m⇒∣n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)

open import Curves.PoleSpaceDimensionCount m d m>0 using (Σ<; ind; Σ<-cong; Σ<-zero; Σ<-+)
open import Curves.PoleSpaceGenus m d Δ q d′ m>0 d>0 Δ>0 m≡ d≡ cop using (T₀; Dim; g; g+Dim-T₀)
open import Curves.PoleSpaceGenusExact m d Δ q d′ m>0 d>0 Δ>0 m≡ d≡ cop
  using (ind-iff; prefix; floor-pair; hits; Dim-rows; genus-exact)

private
  instance
    m-nz : NonZero m
    m-nz = >-nonZero m>0

  Δ≤ : ∀ {x} → 0 < x → Δ ∣ x → Δ ≤ x
  Δ≤ {x} x>0 (divides zero e) = ⊥-elim (NP.<-irrefl (sym e) x>0)
  Δ≤ {x} x>0 (divides (suc k) e) = subst (Δ ≤_) (sym e) (NP.m≤m+n Δ (k * Δ))

  pos : ∀ j → 0 < j → 0 < j * d
  pos (suc j) _ = NP.≤-trans d>0 (NP.m≤m+n d (j * d))

  -- #{i < B : i < c} = c for c ≤ B.
  below : ∀ c B → c ≤ B → Σ< (λ i → ind (suc i NP.≤? c)) B ≡ c
  below zero B _ = Σ<-zero B (λ i _ → ind-iff (suc i NP.≤? 0) (no λ x → x) (λ ()) (λ ()))
  below (suc c) B c<B =
    trans (Σ<-cong B (λ i _ → ind-iff (suc i NP.≤? suc c) (i NP.≤? c) NP.≤-pred s≤s)) (prefix c B c<B)

-- Admissible exponents satisfy i < d, so the box j < m, i < d contains every admissible pair.
bounded : ∀ i j → j ≤ m → m * suc i ≤ j * d ∸ Δ → i < d
bounded i j j≤ a = NP.*-cancelˡ-≤ m (NP.≤-trans a (NP.≤-trans (NP.m∸n≤m (j * d) Δ) (NP.*-monoˡ-≤ d j≤)))

rowCount : ℕ → ℕ
rowCount j = Σ< (λ i → ind (m * suc i NP.≤? j * d ∸ Δ)) d

row-count : ∀ j → j ≤ m → rowCount j ≡ (j * d ∸ Δ) / m
row-count j j≤ =
  trans (Σ<-cong d (λ i _ → ind-iff (m * suc i NP.≤? n) (suc i NP.≤? c) (to i) (from i))) (below c d c≤)
  where
  n = j * d ∸ Δ
  c = n / m
  to : ∀ i → m * suc i ≤ n → suc i ≤ c
  to i a = subst (_≤ c) (m*n/n≡m (suc i) m) (/-monoˡ-≤ m (subst (_≤ n) (NP.*-comm m (suc i)) a))
  from : ∀ i → suc i ≤ c → m * suc i ≤ n
  from i a = NP.≤-trans (NP.≤-reflexive (NP.*-comm m (suc i))) (NP.≤-trans (NP.*-monoˡ-≤ m a) (m/n*n≤m n m))
  c≤ : c ≤ d
  c≤ = NP.*-cancelˡ-≤ m (NP.≤-trans (NP.≤-reflexive (NP.*-comm m c))
         (NP.≤-trans (m/n*n≤m n m) (NP.≤-trans (NP.m∸n≤m (j * d) Δ) (NP.*-monoˡ-≤ d j≤))))

floor-Δ : ∀ j → 0 < j → (j * d ∸ Δ) / m ≡ (j * d ∸ 1) / m
floor-Δ j j>0 = NP.≤-antisym (/-monoˡ-≤ m (NP.∸-monoʳ-≤ (j * d) Δ>0))
  (subst (_≤ (j * d ∸ Δ) / m) (m*n/n≡m c m) (/-monoˡ-≤ m below-Δ))
  where
  c = (j * d ∸ 1) / m
  n>0 : 0 < j * d
  n>0 = pos j j>0
  cm< : c * m < j * d
  cm< = NP.≤-<-trans (m/n*n≤m (j * d ∸ 1) m)
          (NP.≤-reflexive (NP.m+[n∸m]≡n {1} {j * d} n>0))
  Δ∣diff : Δ ∣ j * d ∸ c * m
  Δ∣diff = divides (j * d′ ∸ c * q) (trans (cong₂ _∸_
             (trans (cong (j *_) d≡) (r j Δ d′)) (trans (cong (c *_) m≡) (r c Δ q)))
             (sym (NP.*-distribʳ-∸ Δ (j * d′) (c * q))))
    where
    r : ∀ a b e → a * (b * e) ≡ (a * e) * b
    r = solve-∀
  below-Δ : c * m ≤ j * d ∸ Δ
  below-Δ = NP.m+n≤o⇒m≤o∸n (c * m) (NP.≤-trans (NP.+-monoʳ-≤ (c * m) (Δ≤ (NP.m<n⇒0<n∸m cm<) Δ∣diff))
              (NP.≤-reflexive (NP.m+[n∸m]≡n (NP.<⇒≤ cm<))))

-- ⌊(n − 1)/m⌋ + [m ∣ n] = ⌊n/m⌋ for n > 0.
floor-pred : ∀ n → 0 < n → (n ∸ 1) / m + ind (m ∣? n) ≡ n / m
floor-pred n n>0 = go (m ∣? n)
  where
  m∸1< : m ∸ 1 < m
  m∸1< = NP.≤-reflexive (NP.m+[n∸m]≡n {1} {m} m>0)
  shift : ∀ r k → r < m → (r + k * m) / m ≡ k
  shift r k r< = trans (+-distrib-/-∣ʳ r (divides k refl)) (cong₂ _+_ (m<n⇒m/n≡0 r<) (m*n/n≡m k m))
  go : (dec : Dec (m ∣ n)) → (n ∸ 1) / m + ind dec ≡ n / m
  go (yes (divides zero e)) = ⊥-elim (NP.<-irrefl (sym e) n>0)
  go (yes (divides (suc c) e)) = trans (cong (λ w → w / m + 1) n∸1)
    (trans (cong (_+ 1) (shift (m ∸ 1) c m∸1<)) (trans (NP.+-comm c 1)
      (sym (trans (cong (_/ m) e) (m*n/n≡m (suc c) m)))))
    where
    n∸1 : n ∸ 1 ≡ (m ∸ 1) + c * m
    n∸1 = trans (cong (_∸ 1) e) (NP.+-∸-comm (c * m) m>0)
  go (no ndiv) = help (n % m) refl
    where
    help : ∀ r → n % m ≡ r → (n ∸ 1) / m + 0 ≡ n / m
    help zero e = ⊥-elim (ndiv (m%n≡0⇒n∣m n m e))
    help (suc r) e = trans (NP.+-identityʳ _) (trans (cong (λ w → (w ∸ 1) / m) n≡)
      (shift r (n / m) (NP.<-trans (NP.n<1+n r) (subst (_< m) e (m%n<n n m)))))
      where
      n≡ : n ≡ suc r + n / m * m
      n≡ = trans (m≡m%n+[m/n]*n n m) (cong (_+ n / m * m) e)

pair : ∀ j → 0 < j → j < m →
       (j * d ∸ 1) / m + ((m ∸ j) * d ∸ 1) / m + ind (m ∣? j * d) + 1 ≡ d
pair j j>0 j<m = NP.+-cancelʳ-≡ e _ _ (begin
  A + B + e + 1 + e       ≡⟨ r A B e ⟩
  (A + e) + (B + e) + 1   ≡⟨ cong₂ (λ x y → x + y + 1) (floor-pred (j * d) (pos j j>0)) B+e ⟩
  j * d / m + (m ∸ j) * d / m + 1 ≡⟨ floor-pair j (NP.<⇒≤ j<m) ⟩
  d + e                   ∎)
  where
  open ≡-Reasoning
  A = (j * d ∸ 1) / m
  B = ((m ∸ j) * d ∸ 1) / m
  e = ind (m ∣? j * d)
  r : ∀ A B e → A + B + e + 1 + e ≡ (A + e) + (B + e) + 1
  r = solve-∀
  k = m ∸ j
  j+k : j + k ≡ m
  j+k = NP.m+[n∸m]≡n (NP.<⇒≤ j<m)
  -- m ∣ (m − j)d iff m ∣ jd, both meaning q ∣ j.
  same : ind (m ∣? k * d) ≡ e
  same = ind-iff (m ∣? k * d) (m ∣? j * d) (flip k j (trans (NP.+-comm k j) j+k)) (flip j k j+k)
    where
    flip : ∀ a b → a + b ≡ m → m ∣ a * d → m ∣ b * d
    flip a b ab h = ∣m+n∣m⇒∣n (subst (m ∣_) (trans (cong (_* d) (sym ab)) (NP.*-distribʳ-+ d a b)) (divides d (NP.*-comm m d))) h
  B+e : B + e ≡ k * d / m
  B+e = trans (cong (B +_) (sym same)) (floor-pred (k * d) (pos k (NP.m<n⇒0<n∸m j<m)))

pair-divisible : ∀ j → 0 < j → j < m → m ∣ j * d → (j * d ∸ 1) / m + ((m ∸ j) * d ∸ 1) / m + 2 ≡ d
pair-divisible j j>0 j<m h = trans (sym (NP.+-assoc _ 1 1))
  (trans (cong (λ w → (j * d ∸ 1) / m + ((m ∸ j) * d ∸ 1) / m + w + 1) (ind-iff (yes h) (m ∣? j * d) (λ x → x) (λ x → x)))
    (pair j j>0 j<m))

pair-generic : ∀ j → 0 < j → j < m → ¬ m ∣ j * d → (j * d ∸ 1) / m + ((m ∸ j) * d ∸ 1) / m + 1 ≡ d
pair-generic j j>0 j<m h = trans (cong (_+ 1) (trans (sym (NP.+-identityʳ _))
  (cong ((j * d ∸ 1) / m + ((m ∸ j) * d ∸ 1) / m +_) (ind-iff (no h) (m ∣? j * d) (λ x → x) (λ x → x)))))
  (pair j j>0 j<m)

-- Σ_{0<j<m} [m ∣ jd] = Δ − 1.
exceptional : Σ< (λ k → ind (m ∣? suc k * d)) (m ∸ 1) ≡ Δ ∸ 1
exceptional = trans (sym (NP.m+n∸n≡m _ 1)) (cong (_∸ 1) hits)

-- The number of admissible pairs (i, j), j = k + 1.
count : ℕ
count = Σ< (λ k → rowCount (suc k)) (m ∸ 1)

private
  k<⇒ : ∀ k → k < m ∸ 1 → suc k ≤ m
  k<⇒ k lt = NP.≤-trans lt (NP.m∸n≤m m 1)

count≡floors-Δ : count ≡ Σ< (λ k → (suc k * d ∸ Δ) / m) (m ∸ 1)
count≡floors-Δ = Σ<-cong (m ∸ 1) (λ k lt → row-count (suc k) (k<⇒ k lt))

count≡floors-1 : count ≡ Σ< (λ k → (suc k * d ∸ 1) / m) (m ∸ 1)
count≡floors-1 = trans count≡floors-Δ (Σ<-cong (m ∸ 1) (λ k _ → floor-Δ (suc k) (s≤s z≤n)))

private
  -- Dim T₀ = m + count + (Δ − 1).
  Dim-count : Dim T₀ + 1 ≡ m + count + Δ
  Dim-count = trans (cong (_+ 1) (trans Dim-rows (cong (m +_) split)))
    (trans (r m count H) (cong (m + count +_) hits))
    where
    H = Σ< (λ k → ind (m ∣? suc k * d)) (m ∸ 1)
    split : Σ< (λ k → suc k * d / m) (m ∸ 1) ≡ count + H
    split = trans (Σ<-cong (m ∸ 1) (λ k _ → sym (floor-pred (suc k * d) (pos (suc k) (s≤s z≤n)))))
      (trans (Σ<-+ (λ k → (suc k * d ∸ 1) / m) (λ k → ind (m ∣? suc k * d)) (m ∸ 1))
        (cong (_+ H) (sym count≡floors-1)))
    r : ∀ m c H → m + (c + H) + 1 ≡ m + c + (H + 1)
    r = solve-∀

-- The admissible pairs are counted by the pole-space genus.
count≡g : count ≡ g
count≡g = sym (NP.+-cancelʳ-≡ (g + m + Δ) g count (begin
  g + (g + m + Δ)          ≡⟨ r₁ g m Δ ⟩
  (g + g) + (m + Δ)        ≡⟨ genus-exact ⟩
  T₀ + 2                   ≡⟨ r₂ T₀ ⟩
  suc T₀ + 1               ≡⟨ cong (_+ 1) (sym g+Dim-T₀) ⟩
  g + Dim T₀ + 1           ≡⟨ NP.+-assoc g (Dim T₀) 1 ⟩
  g + (Dim T₀ + 1)         ≡⟨ cong (g +_) Dim-count ⟩
  g + (m + count + Δ)      ≡⟨ r₃ g m count Δ ⟩
  count + (g + m + Δ)      ∎))
  where
  open ≡-Reasoning
  r₁ : ∀ g m Δ → g + (g + m + Δ) ≡ (g + g) + (m + Δ)
  r₁ = solve-∀
  r₂ : ∀ T → T + 2 ≡ suc T + 1
  r₂ = solve-∀
  r₃ : ∀ g m c Δ → g + (m + c + Δ) ≡ c + (g + m + Δ)
  r₃ = solve-∀

-- 2·count + (Δ − 1) = (m − 1)(d − 1).
twice : (count + count) + (Δ ∸ 1) ≡ (m ∸ 1) * (d ∸ 1)
twice = NP.+-cancelʳ-≡ (m + 1) _ _ (begin
  (count + count) + (Δ ∸ 1) + (m + 1)  ≡⟨ r₁ count (Δ ∸ 1) m ⟩
  (count + count) + (m + suc (Δ ∸ 1))  ≡⟨ cong₂ (λ c e → (c + c) + (m + e)) count≡g (NP.m+[n∸m]≡n Δ>0) ⟩
  (g + g) + (m + Δ)                    ≡⟨ genus-exact ⟩
  T₀ + 2                               ≡⟨ box (m ∸ 1) (d ∸ 1) (sym (NP.m+[n∸m]≡n m>0)) (sym (NP.m+[n∸m]≡n d>0)) ⟩
  (m ∸ 1) * (d ∸ 1) + (m + 1)          ∎)
  where
  open ≡-Reasoning
  r₁ : ∀ c e m → (c + c) + e + (m + 1) ≡ (c + c) + (m + suc e)
  r₁ = solve-∀
  r₂ : ∀ a b → a * suc b + 2 ≡ a * b + (suc a + 1)
  r₂ = solve-∀
  -- T₀ = (m − 1)d.
  box : ∀ a b → m ≡ suc a → d ≡ suc b → T₀ + 2 ≡ a * b + (m + 1)
  box a b ea eb = trans (cong₂ (λ x y → (x ∸ 1) * y + 2) ea eb)
    (trans (r₂ a b) (cong (λ x → a * b + (x + 1)) (sym ea)))
