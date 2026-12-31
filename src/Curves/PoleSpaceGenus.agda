{-# OPTIONS --safe --without-K #-}
-- The genus constant of the pole spaces Vₜ of y^m = f(x) for any Δ = gcd(m, d), from the monomial count alone.
--
-- Write m = Δ·q, d = Δ·d′ with gcd(q, d′) = 1 and Dim t = Σ_{n≤t} count n = dim Vₜ (`PoleSpaceDimensionBasis.dim-eq`).
-- Put T₀ = (m − 1)·d and g = T₀ + 1 − Dim T₀.
--
-- Results.
--   `count-full`  count n = Δ when Δ ∣ n and n ≥ T₀ (here: Δ ≤ count n; `count-≤Δ` gives the other half).
--                 With n = Δn′, take j₀ < q with j₀d′ ≡ n′ mod q (`SemigroupMembership.cover` for q, d′); the
--                 Δ exponents j = aq + j₀, a < Δ, are all below m, so j·d ≤ T₀ ≤ n and m ∣ n − j·d.
--   `lower`       Dim t + g ≥ t + 1 when Δ ∣ t.
--   `upper`       Dim T + g ≤ T + 1 when T ≥ T₀.
--   `genus-lower` T₀ + 2 ≤ 2g + m + Δ, that is 2g ≥ (m − 1)d − m − Δ + 2.  Put W = T₀ − m.  For n ≤ W,
--                 count n + count (W − n) ≤ Δ (`pair`): hits j = aq + b of n and j′ = a′q + b′ of W − n with
--                 a + a′ + 1 = Δ, b, b′ < q would give (b + b′ + 1)d + (i + i′ + 1)m = m·d′, so q ∣ b + b′ + 1 and
--                 then m·d′ < m·d′.  Summing over n ≤ W with n ↦ W − n gives 2·Dim W ≤ W + Δ; the last m weights
--                 add at most m (`growth`).  So 2·Dim T₀ ≤ T₀ + m + Δ.  Numerically (m, d ≤ 24) equality holds,
--                 2g = (m − 1)(d − 1) − Δ + 1, the genus of y^m = f(x) for squarefree f; only ≥ is proved.
-- So t ↦ t + 1 − Dim t is non-decreasing from multiples of Δ (`growth`), constant g on multiples of Δ beyond T₀.
-- For gcd(m, d) = 1 this is the genus of the semigroup ⟨m, d⟩; in general it is the Riemann–Roch defect
-- ℓ(t·∞) = t + 1 − g of the monomial spaces, an upper bound for the genus of the normalized curve.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 1.4.17 (Riemann's
-- theorem: ℓ(A) ≥ deg A + 1 − g, with equality for deg A large) and Proposition 6.3.2.
open import Data.Nat.Base using (ℕ; _<_; _*_)
open import Data.Nat.Coprimality using (Coprime)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Curves.PoleSpaceGenus (m d Δ q d′ : ℕ) (m>0 : 0 < m) (d>0 : 0 < d) (Δ>0 : 0 < Δ)
                             (m≡ : m ≡ Δ * q) (d≡ : d ≡ Δ * d′) (cop : Coprime q d′) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _∸_; _≤_; s≤s; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides; ∣n⇒∣m*n; ∣m+n∣m⇒∣n; ∣m∣n⇒∣m+n; ∣-refl; _∣0; *-cancelˡ-∣; m∣m*n; n∣m*n)
open import Data.Nat.Coprimality using (coprime-divisor)
open import Data.Product.Base using (Σ; _×_)
open import Relation.Nullary using (¬_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; sym; trans; subst)

open import Curves.PoleSpaceDimension m d Δ q d′ m>0 Δ>0 m≡ d≡ cop
  using (Σ<; ind; Hit; hit?; count; growth; block; count-≤Δ; count-zero; module Window)
open import Curves.PoleSpaceDimensionCount m d m>0 using (Σ<-split; Σ<-cong; Σ<-≥; Σ<-+; at-most-one)

private
  pos : ∀ k → m ≡ Δ * k → 0 < k
  pos (suc _) _ = s≤s z≤n
  pos zero e = ⊥-elim (NP.<-irrefl (sym (trans e (NP.*-zeroʳ Δ))) m>0)

  q>0 : 0 < q
  q>0 = pos q m≡

  ind-yes : ∀ n j → Hit n j → ind (hit? n j) ≡ 1
  ind-yes n j h with hit? n j
  ... | yes _ = refl
  ... | no nh = ⊥-elim (nh h)

open import Curves.SemigroupMembership q d′ q>0 cop using (cover)

------------------------------------------------------------------------
-- Full weights.

T₀ : ℕ
T₀ = (m ∸ 1) * d

count-full : ∀ n → Δ ∣ n → T₀ ≤ n → Δ ≤ count n
count-full n (divides n′ n≡) T₀≤n with cover n′
... | j₀ , j₀<q , inj₂ (t , e) = ⊥-elim (NP.<-irrefl refl (NP.<-≤-trans lt j₀d′≤))
  where
  j₀<m : j₀ < m
  j₀<m = NP.<-≤-trans j₀<q (subst (q ≤_) (sym m≡) (NP.m≤n*m q Δ {{ℕ.>-nonZero Δ>0}}))
  j₀d≤n : j₀ * d ≤ n
  j₀d≤n = NP.≤-trans (NP.*-monoˡ-≤ d (NP.≤-pred (subst (suc j₀ ≤_) (sym (NP.suc-pred m {{ℕ.>-nonZero m>0}})) j₀<m)))
            (subst (λ w → w * d ≤ n) (sym (NP.pred[m∸n]≡m∸[1+n] m 0)) T₀≤n)
  j₀d′≤ : j₀ * d′ ≤ n′
  j₀d′≤ = NP.*-cancelʳ-≤ (j₀ * d′) n′ Δ {{ℕ.>-nonZero Δ>0}}
            (subst₂′ (trans (cong (j₀ *_) d≡) (trans (cong (j₀ *_) (NP.*-comm Δ d′)) (sym (NP.*-assoc j₀ d′ Δ)))) n≡ j₀d≤n)
    where
    subst₂′ : ∀ {a b c e} → a ≡ b → c ≡ e → a ≤ c → b ≤ e
    subst₂′ refl refl le = le
  lt : n′ < j₀ * d′
  lt = subst (n′ <_) e (NP.m<m+n n′ (NP.<-≤-trans q>0 (NP.m≤m+n q (t * q))))
... | j₀ , j₀<q , inj₁ (i , e) = subst (Δ ≤_) (cong (λ w → Σ< h w) (sym m≡)) (blocks Δ NP.≤-refl)
  where
  h = λ j → ind (hit? n j)

  -- n = j₀·d + i·m and (aq + j₀)·d = j₀·d + (a·d′)·m.
  n-eq : n ≡ j₀ * d + i * m
  n-eq = trans n≡ (trans (cong (_* Δ) (sym e)) (trans (ring₁ i q j₀ d′ Δ) (cong₂ (λ x y → j₀ * y + i * x) (sym m≡) (sym d≡))))
    where
    ring₁ : ∀ i q j d′ Δ → (i * q + j * d′) * Δ ≡ j * (Δ * d′) + i * (Δ * q)
    ring₁ = solve-∀

  j-eq : ∀ a → (a * q + j₀) * d ≡ j₀ * d + (a * d′) * m
  j-eq a = trans (cong ((a * q + j₀) *_) d≡) (trans (ring₂ a q j₀ d′ Δ) (cong₂ (λ x y → j₀ * y + (a * d′) * x) (sym m≡) (sym d≡)))
    where
    ring₂ : ∀ a q j d′ Δ → (a * q + j) * (Δ * d′) ≡ j * (Δ * d′) + (a * d′) * (Δ * q)
    ring₂ = solve-∀

  hit : ∀ a → a < Δ → Hit n (a * q + j₀)
  hit a a<Δ = le , divides (i ∸ a * d′) diff
    where
    j<m : a * q + j₀ < m
    j<m = subst (a * q + j₀ <_) (sym m≡) (NP.<-≤-trans (NP.+-monoʳ-< (a * q) j₀<q)
            (subst (_≤ Δ * q) (NP.+-comm q (a * q)) (NP.*-monoˡ-≤ q a<Δ)))
    le : (a * q + j₀) * d ≤ n
    le = NP.≤-trans (NP.*-monoˡ-≤ d (NP.≤-pred (subst (suc (a * q + j₀) ≤_) (sym (NP.suc-pred m {{ℕ.>-nonZero m>0}})) j<m)))
           (subst (λ w → w * d ≤ n) (sym (NP.pred[m∸n]≡m∸[1+n] m 0)) T₀≤n)
    diff : n ∸ (a * q + j₀) * d ≡ (i ∸ a * d′) * m
    diff = trans (cong₂ _∸_ n-eq (j-eq a)) (trans (NP.[m+n]∸[m+o]≡n∸o (j₀ * d) (i * m) ((a * d′) * m))
             (sym (NP.*-distribʳ-∸ m i (a * d′))))

  blocks : ∀ a → a ≤ Δ → a ≤ Σ< h (a * q)
  blocks zero _ = z≤n
  blocks (suc a) le = subst (suc a ≤_) (sym (trans (cong (Σ< h) (NP.+-comm q (a * q))) (Σ<-split h (a * q) q)))
    (subst (_≤ Σ< h (a * q) + Σ< (λ b → h (a * q + b)) q) (NP.+-comm a 1)
      (NP.+-mono-≤ (blocks a (NP.≤-trans (NP.n≤1+n a) le))
        (NP.≤-trans (NP.≤-reflexive (sym (ind-yes n (a * q + j₀) (hit a le)))) (Σ<-≥ (λ b → h (a * q + b)) q j₀ j₀<q))))

------------------------------------------------------------------------
-- The dimension function and g.

Dim : ℕ → ℕ
Dim t = Σ< count (suc t)

Dim-split : ∀ K t → Dim (K + t) ≡ Dim K + Σ< (λ k → count (K + suc k)) t
Dim-split K t = trans (Σ<-split count (suc K) t) (cong (Dim K +_) (Σ<-cong t (λ j _ → cong count (sym (NP.+-suc K j)))))

g : ℕ
g = suc T₀ ∸ Dim T₀

private
  ΔT₀ : Δ ∣ T₀
  ΔT₀ = ∣n⇒∣m*n (m ∸ 1) (subst (Δ ∣_) (sym d≡) (divides d′ (NP.*-comm Δ d′)))

  count0 : count 0 ≤ 1
  count0 = at-most-one (hit? 0) m u
    where
    u : ∀ b b′ → b < b′ → b′ < m → Hit 0 b → Hit 0 b′ → ⊥
    u b (suc b′) _ _ _ (le , _) = NP.<-irrefl refl (NP.<-≤-trans (NP.<-≤-trans d>0 (NP.m≤m+n d (b′ * d))) le)

  Dim≤ : Dim T₀ ≤ suc T₀
  Dim≤ = NP.≤-trans (NP.≤-reflexive (Dim-split 0 T₀)) (NP.+-mono-≤ count0 (growth 0 T₀ (Δ ∣0)))

  g+Dim : g + Dim T₀ ≡ suc T₀
  g+Dim = NP.m∸n+n≡m Dim≤

  -- Σ over c·Δ full weights after K ≥ T₀, Δ ∣ K.
  full-window : ∀ c K → Δ ∣ K → T₀ ≤ K → c * Δ ≤ Σ< (λ k → count (K + suc k)) (c * Δ)
  full-window zero K _ _ = z≤n
  full-window (suc c) K ΔK le = subst (Δ + c * Δ ≤_) (sym (Σ<-split f Δ (c * Δ)))
      (NP.+-mono-≤ first (subst (c * Δ ≤_) (sym (Σ<-cong (c * Δ) shift))
        (full-window c (K + Δ) (∣m∣n⇒∣m+n ΔK ∣-refl) (NP.≤-trans le (NP.m≤m+n K Δ)))))
    where
    f = λ k → count (K + suc k)
    r = ℕ.pred Δ
    sr : suc r ≡ Δ
    sr = NP.suc-pred Δ {{ℕ.>-nonZero Δ>0}}
    first : Δ ≤ Σ< f Δ
    first = NP.≤-trans (count-full (K + Δ) (∣m∣n⇒∣m+n ΔK ∣-refl) (NP.≤-trans le (NP.m≤m+n K Δ)))
      (subst (λ w → count (K + w) ≤ Σ< f Δ) sr (Σ<-≥ f Δ r (subst (r <_) sr NP.≤-refl)))
    shift : ∀ k → k < c * Δ → f (Δ + k) ≡ count ((K + Δ) + suc k)
    shift k _ = cong count (trans (cong (K +_) (sym (NP.+-suc Δ k))) (sym (NP.+-assoc K Δ (suc k))))

upper : ∀ T → T₀ ≤ T → Dim T + g ≤ suc T
upper T le = subst (λ w → Dim w + g ≤ suc w) (NP.m+[n∸m]≡n le) (bound (T ∸ T₀))
  where
  bound : ∀ e → Dim (T₀ + e) + g ≤ suc (T₀ + e)
  bound e = begin
    Dim (T₀ + e) + g                          ≡⟨ cong (_+ g) (Dim-split T₀ e) ⟩
    Dim T₀ + Σ< (λ k → count (T₀ + suc k)) e + g ≤⟨ NP.+-monoˡ-≤ g (NP.+-monoʳ-≤ (Dim T₀) (growth T₀ e ΔT₀)) ⟩
    Dim T₀ + e + g                            ≡⟨ ring₃ (Dim T₀) e g ⟩
    (g + Dim T₀) + e                          ≡⟨ cong (_+ e) g+Dim ⟩
    suc (T₀ + e)                              ∎
    where
    open NP.≤-Reasoning
    ring₃ : ∀ D e g → D + e + g ≡ (g + D) + e
    ring₃ = solve-∀

lower : ∀ t → Δ ∣ t → suc t ≤ Dim t + g
lower t Δt with NP.≤-total t T₀
... | inj₁ t≤ = NP.+-cancelʳ-≤ (Dim T₀) (suc t) (Dim t + g) (NP.≤-trans (NP.+-monoʳ-≤ (suc t) step) (NP.≤-reflexive eq))
  where
  e = T₀ ∸ t
  T≡ : t + e ≡ T₀
  T≡ = NP.m+[n∸m]≡n t≤
  step : Dim T₀ ≤ Dim t + e
  step = subst (_≤ Dim t + e) (trans (sym (Dim-split t e)) (cong Dim T≡)) (NP.+-monoʳ-≤ (Dim t) (growth t e Δt))
  eq : suc t + (Dim t + e) ≡ Dim t + g + Dim T₀
  eq = trans (ring₄ t (Dim t) e) (trans (cong (λ w → Dim t + suc w) T≡)
         (trans (cong (Dim t +_) (sym g+Dim)) (sym (NP.+-assoc (Dim t) g (Dim T₀)))))
    where
    ring₄ : ∀ t D e → suc t + (D + e) ≡ D + suc (t + e)
    ring₄ = solve-∀
... | inj₂ T₀≤ = subst (λ w → suc w ≤ Dim w + g) T≡ (bound (∣m+n∣m⇒∣n (subst (Δ ∣_) (sym T≡) Δt) ΔT₀))
  where
  e = t ∸ T₀
  T≡ : T₀ + e ≡ t
  T≡ = NP.m+[n∸m]≡n T₀≤
  bound : Δ ∣ e → suc (T₀ + e) ≤ Dim (T₀ + e) + g
  bound (divides c e≡) = begin
    suc (T₀ + e)                              ≡⟨ cong (_+ e) (sym g+Dim) ⟩
    (g + Dim T₀) + e                          ≤⟨ NP.+-monoʳ-≤ (g + Dim T₀) full ⟩
    (g + Dim T₀) + Σ< (λ k → count (T₀ + suc k)) e ≡⟨ ring₅ g (Dim T₀) _ ⟩
    Dim T₀ + Σ< (λ k → count (T₀ + suc k)) e + g ≡⟨ cong (_+ g) (sym (Dim-split T₀ e)) ⟩
    Dim (T₀ + e) + g                          ∎
    where
    open NP.≤-Reasoning
    full : e ≤ Σ< (λ k → count (T₀ + suc k)) e
    full = subst (λ w → w ≤ Σ< (λ k → count (T₀ + suc k)) w) (sym e≡) (full-window c T₀ ΔT₀ NP.≤-refl)
    ring₅ : ∀ g D S → (g + D) + S ≡ D + S + g
    ring₅ = solve-∀

------------------------------------------------------------------------
-- The lower bound 2g ≥ T₀ − m − Δ + 2.

private
  Σ<-rev : ∀ f k → Σ< (λ n → f (k ∸ n)) (suc k) ≡ Σ< f (suc k)
  Σ<-rev f zero = refl
  Σ<-rev f (suc k) = trans (Σ<-split (λ n → f (suc k ∸ n)) 1 (suc k))
    (trans (cong (f (suc k) +_) (Σ<-rev f k)) (NP.+-comm (f (suc k)) (Σ< f (suc k))))

  Σ<-≤1 : ∀ f k → (∀ j → j < k → f j ≤ 1) → Σ< f k ≤ k
  Σ<-≤1 f zero _ = z≤n
  Σ<-≤1 f (suc k) b = subst (Σ< f k + f k ≤_) (NP.+-comm k 1)
    (NP.+-mono-≤ (Σ<-≤1 f k (λ j lt → b j (NP.m<n⇒m<1+n lt))) (b k NP.≤-refl))

  witness : ∀ {P : ℕ → Set} (dec : ∀ b → Relation.Nullary.Dec (P b)) k →
            ¬ Σ< (λ b → ind (dec b)) k ≡ 0 → Σ ℕ (λ b → b < k × P b)
  witness dec zero nz = ⊥-elim (nz refl)
  witness dec (suc k) nz with dec k
  ... | yes p = k , NP.≤-refl , p
  ... | no _ with witness dec k (λ e → nz (trans (NP.+-identityʳ _) e))
  ...   | b , lt , p = b , NP.m<n⇒m<1+n lt , p

  B : ℕ → ℕ → ℕ
  B n a = Σ< (λ b → ind (hit? n (a * q + b))) q

  count-blocks : ∀ n → count n ≡ Σ< (B n) Δ
  count-blocks n = trans (cong (Σ< h) m≡) (go Δ)
    where
    h = λ j → ind (hit? n j)
    go : ∀ a → Σ< h (a * q) ≡ Σ< (B n) a
    go zero = refl
    go (suc a) = trans (cong (Σ< h) (NP.+-comm q (a * q))) (trans (Σ<-split h (a * q) q) (cong (_+ B n a) (go a)))

  -- n = j·d + i·m for a hit j of n.
  hit-eq : ∀ n j → Hit n j → Σ ℕ (λ i → n ≡ j * d + i * m)
  hit-eq n j (le , divides i e) = i , trans (sym (NP.m∸n+n≡m le)) (trans (cong (_+ j * d) e) (NP.+-comm (i * m) (j * d)))

  -- m ∣ k·d gives q ∣ k.
  q∣ : ∀ k → m ∣ k * d → q ∣ k
  q∣ k m∣kd = coprime-divisor cop (*-cancelˡ-∣ Δ {{ℕ.>-nonZero Δ>0}} (subst₂′ m≡ (trans (cong (k *_) d≡) (ring₆ k Δ d′)) m∣kd))
    where
    subst₂′ : ∀ {a b c e} → a ≡ b → c ≡ e → a ∣ c → b ∣ e
    subst₂′ refl refl x = x
    ring₆ : ∀ k Δ d′ → k * (Δ * d′) ≡ Δ * (d′ * k)
    ring₆ = solve-∀

  -- k·d + c·m = m·d′ with k, c > 0 is impossible: q ∣ k forces k·d ≥ m·d′.
  no-solution : ∀ k c → suc k * d + suc c * m ≡ m * d′ → ⊥
  no-solution k c eq = go (q∣ (suc k) m∣kd)
    where
    m∣kd : m ∣ suc k * d
    m∣kd = ∣m+n∣m⇒∣n (subst (m ∣_) (trans (sym eq) (NP.+-comm (suc k * d) (suc c * m))) (m∣m*n d′)) (n∣m*n (suc c))
    go : q ∣ suc k → ⊥
    go (divides zero ())
    go (divides (suc t) e) = NP.<-irrefl refl (subst (0 <_) m0 m>0)
      where
      qd : suc k * d ≡ m * d′ + t * (m * d′)
      qd = trans (cong (_* d) e) (trans (cong (λ w → (suc t * q) * w) d≡)
             (trans (ring₇ t q Δ d′) (cong (λ w → w * d′ + t * (w * d′)) (sym m≡))))
        where
        ring₇ : ∀ t q Δ d′ → (suc t * q) * (Δ * d′) ≡ (Δ * q) * d′ + t * ((Δ * q) * d′)
        ring₇ = solve-∀
      rest : t * (m * d′) + suc c * m ≡ 0
      rest = NP.+-cancelˡ-≡ (m * d′) _ 0 (trans (sym (NP.+-assoc (m * d′) _ _))
               (trans (cong (_+ suc c * m) (sym qd)) (trans eq (sym (NP.+-identityʳ (m * d′))))))
      m0 : m ≡ 0
      m0 = NP.m+n≡0⇒m≡0 m (NP.m+n≡0⇒n≡0 (t * (m * d′)) rest)

module Pairing (mT : m ≤ T₀) where

  W : ℕ
  W = T₀ ∸ m

  W+m : W + m ≡ T₀
  W+m = NP.m∸n+n≡m mT

  ΔW : Δ ∣ W
  ΔW = ∣m+n∣m⇒∣n (subst (Δ ∣_) (trans (sym W+m) (NP.+-comm W m)) ΔT₀) (subst (Δ ∣_) (sym m≡) (m∣m*n q))

  private
    md : m * d ≡ T₀ + d
    md = trans (cong (_* d) (sym (NP.suc-pred m {{ℕ.>-nonZero m>0}})))
           (trans (cong (λ w → d + w * d) (sym (NP.pred[m∸n]≡m∸[1+n] m 0))) (NP.+-comm d T₀))

    clash : ∀ n n′ a a′ b b′ → n + n′ ≡ W → suc (a + a′) ≡ Δ →
            Hit n (a * q + b) → Hit n′ (a′ * q + b′) → ⊥
    clash n n′ a a′ b b′ nn aa h h′ with hit-eq n (a * q + b) h | hit-eq n′ (a′ * q + b′) h′
    ... | i , e | i′ , e′ = no-solution (b + b′) (i + i′) (NP.+-cancelˡ-≡ ((a + a′) * q * d) _ _ (trans (sym (ring₈ a a′ q b b′ d i i′ m))
            (trans total (trans (cong (_* d) m≡) (trans (cong (λ w → (w * q) * d) (sym aa))
              (trans (ring₉ (a + a′) q d) (cong ((a + a′) * q * d +_) qd)))))))
      where
      ring₈ : ∀ a a′ q b b′ d i i′ m → ((a * q + b) * d + i * m) + ((a′ * q + b′) * d + i′ * m) + m + d
                                      ≡ (a + a′) * q * d + (suc (b + b′) * d + suc (i + i′) * m)
      ring₈ = solve-∀
      ring₉ : ∀ s q d → (suc s * q) * d ≡ s * q * d + q * d
      ring₉ = solve-∀
      qd : q * d ≡ m * d′
      qd = trans (cong (q *_) d≡) (trans (ring₁₀ q Δ d′) (cong (_* d′) (sym m≡)))
        where
        ring₁₀ : ∀ q Δ d′ → q * (Δ * d′) ≡ (Δ * q) * d′
        ring₁₀ = solve-∀
      total : ((a * q + b) * d + i * m) + ((a′ * q + b′) * d + i′ * m) + m + d ≡ m * d
      total = trans (cong (λ w → w + m + d) (sym (cong₂ _+_ e e′)))
                (trans (cong (_+ d) (trans (cong (_+ m) nn) W+m)) (sym md))

    block-pair : ∀ n n′ a a′ → n + n′ ≡ W → suc (a + a′) ≡ Δ → B n a + B n′ a′ ≤ 1
    block-pair n n′ a a′ nn aa with B n a NP.≟ 0 | B n′ a′ NP.≟ 0
    ... | yes z | _ = subst (λ w → w + B n′ a′ ≤ 1) (sym z) (block n′ a′)
    ... | no _ | yes z = subst (λ w → B n a + w ≤ 1) (sym z) (subst (_≤ 1) (sym (NP.+-identityʳ _)) (block n a))
    ... | no z | no z′ with witness (λ b → hit? n (a * q + b)) q z | witness (λ b → hit? n′ (a′ * q + b)) q z′
    ...   | b , _ , h | b′ , _ , h′ = ⊥-elim (clash n n′ a a′ b b′ nn aa h h′)

  -- count n + count (W − n) ≤ Δ.
  pair : ∀ n → n ≤ W → count n + count (W ∸ n) ≤ Δ
  pair n le = begin
    count n + count n′                                        ≡⟨ cong₂ _+_ (trans (count-blocks n) (cong (Σ< (B n)) (sym sr)))
                                                                   (trans (count-blocks n′) (trans (cong (Σ< (B n′)) (sym sr)) (sym (Σ<-rev (B n′) r)))) ⟩
    Σ< (B n) (suc r) + Σ< (λ a → B n′ (r ∸ a)) (suc r)       ≡⟨ sym (Σ<-+ (B n) (λ a → B n′ (r ∸ a)) (suc r)) ⟩
    Σ< (λ a → B n a + B n′ (r ∸ a)) (suc r)                   ≤⟨ Σ<-≤1 _ (suc r) each ⟩
    suc r                                                     ≡⟨ sr ⟩
    Δ                                                         ∎
    where
    open NP.≤-Reasoning
    n′ = W ∸ n
    r = ℕ.pred Δ
    sr : suc r ≡ Δ
    sr = NP.suc-pred Δ {{ℕ.>-nonZero Δ>0}}
    each : ∀ a → a < suc r → B n a + B n′ (r ∸ a) ≤ 1
    each a lt = block-pair n n′ a (r ∸ a) (NP.m+[n∸m]≡n le) (trans (cong suc (NP.m+[n∸m]≡n (NP.≤-pred lt))) sr)

  private
    Pf : ℕ → ℕ
    Pf n with n NP.≤? W
    ... | yes _ = count n + count (W ∸ n)
    ... | no _ = 0

    Pf-≤Δ : ∀ n → Pf n ≤ Δ
    Pf-≤Δ n with n NP.≤? W
    ... | yes le = pair n le
    ... | no _ = z≤n

    Pf-zero : ∀ n → ¬ Δ ∣ n → Pf n ≡ 0
    Pf-zero n nd with n NP.≤? W
    ... | no _ = refl
    ... | yes le = cong₂ _+_ (count-zero n nd) (count-zero (W ∸ n) nd′)
      where
      nd′ : ¬ Δ ∣ W ∸ n
      nd′ dWn = nd (∣m+n∣m⇒∣n (subst (Δ ∣_) (sym (trans (NP.+-comm (W ∸ n) n) (NP.m+[n∸m]≡n le))) ΔW) dWn)

    Pf-eq : ∀ n → n < suc W → count n + count (W ∸ n) ≡ Pf n
    Pf-eq n lt with n NP.≤? W
    ... | yes _ = refl
    ... | no n≰ = ⊥-elim (n≰ (NP.≤-pred lt))

  -- 2·Dim W ≤ W + Δ.
  Dim-W : Dim W + Dim W ≤ W + Δ
  Dim-W = begin
    Dim W + Dim W                                   ≡⟨ cong (Dim W +_) (sym (Σ<-rev count W)) ⟩
    Σ< count (suc W) + Σ< (λ n → count (W ∸ n)) (suc W) ≡⟨ sym (Σ<-+ count (λ n → count (W ∸ n)) (suc W)) ⟩
    Σ< (λ n → count n + count (W ∸ n)) (suc W)     ≡⟨ Σ<-cong (suc W) Pf-eq ⟩
    Σ< Pf (suc W)                                   ≡⟨ Σ<-split Pf 1 W ⟩
    Pf 0 + Σ< (λ k → Pf (suc k)) W                  ≤⟨ NP.+-mono-≤ (Pf-≤Δ 0) (Window.window Pf Pf-≤Δ Pf-zero 0 W (Δ ∣0)) ⟩
    Δ + W                                           ≡⟨ NP.+-comm Δ W ⟩
    W + Δ                                           ∎
    where open NP.≤-Reasoning

  Dim-T₀ : Dim T₀ + Dim T₀ ≤ T₀ + (m + Δ)
  Dim-T₀ = begin
    Dim T₀ + Dim T₀                               ≤⟨ NP.+-mono-≤ step step ⟩
    (Dim W + m) + (Dim W + m)                     ≡⟨ ring₁₁ (Dim W) m ⟩
    (Dim W + Dim W) + (m + m)                     ≤⟨ NP.+-monoˡ-≤ (m + m) Dim-W ⟩
    (W + Δ) + (m + m)                             ≡⟨ ring₁₂ W Δ m ⟩
    (W + m) + (m + Δ)                             ≡⟨ cong (_+ (m + Δ)) W+m ⟩
    T₀ + (m + Δ)                                  ∎
    where
    open NP.≤-Reasoning
    step : Dim T₀ ≤ Dim W + m
    step = subst (_≤ Dim W + m) (trans (sym (Dim-split W m)) (cong Dim W+m)) (NP.+-monoʳ-≤ (Dim W) (growth W m ΔW))
    ring₁₁ : ∀ D m → (D + m) + (D + m) ≡ (D + D) + (m + m)
    ring₁₁ = solve-∀
    ring₁₂ : ∀ W Δ m → (W + Δ) + (m + m) ≡ (W + m) + (m + Δ)
    ring₁₂ = solve-∀

private
  Dim-T₀′ : Dim T₀ + Dim T₀ ≤ T₀ + (m + Δ)
  Dim-T₀′ with NP.≤-total m T₀
  ... | inj₁ mT = Pairing.Dim-T₀ mT
  ... | inj₂ T₀m with NP.m≤n⇒m<n∨m≡n T₀m
  ...   | inj₁ lt = NP.≤-trans (NP.+-mono-≤ Dim≤ Dim≤) (NP.≤-trans (NP.≤-reflexive (ring₁₃ T₀))
                      (NP.+-monoʳ-≤ T₀ (NP.+-mono-≤ lt Δ>0)))
    where
    ring₁₃ : ∀ T → suc T + suc T ≡ T + (suc T + 1)
    ring₁₃ = solve-∀
  ...   | inj₂ e = Pairing.Dim-T₀ (NP.≤-reflexive (sym e))

-- 2g ≥ (m − 1)·d − m − Δ + 2, stated without subtraction.
genus-lower : T₀ + 2 ≤ (g + g) + (m + Δ)
genus-lower = NP.+-cancelʳ-≤ (Dim T₀ + Dim T₀) (T₀ + 2) ((g + g) + (m + Δ)) (begin
  T₀ + 2 + (Dim T₀ + Dim T₀)                    ≤⟨ NP.+-monoʳ-≤ (T₀ + 2) Dim-T₀′ ⟩
  T₀ + 2 + (T₀ + (m + Δ))                       ≡⟨ ring₁₄ T₀ (m + Δ) ⟩
  suc T₀ + suc T₀ + (m + Δ)                     ≡⟨ cong (λ w → w + w + (m + Δ)) (sym g+Dim) ⟩
  (g + Dim T₀) + (g + Dim T₀) + (m + Δ)         ≡⟨ ring₁₅ g (Dim T₀) (m + Δ) ⟩
  (g + g) + (m + Δ) + (Dim T₀ + Dim T₀)         ∎)
  where
  open NP.≤-Reasoning
  ring₁₄ : ∀ T M → T + 2 + (T + M) ≡ suc T + suc T + M
  ring₁₄ = solve-∀
  ring₁₅ : ∀ g D M → (g + D) + (g + D) + M ≡ (g + g) + M + (D + D)
  ring₁₅ = solve-∀
