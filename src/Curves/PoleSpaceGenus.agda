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
open import Data.Nat.Divisibility using (_∣_; divides; ∣n⇒∣m*n; ∣m+n∣m⇒∣n; ∣m∣n⇒∣m+n; ∣-refl; _∣0)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; sym; trans; subst)

open import Curves.PoleSpaceDimension m d Δ q d′ m>0 Δ>0 m≡ d≡ cop using (Σ<; ind; Hit; hit?; count; growth)
open import Curves.PoleSpaceDimensionCount m d m>0 using (Σ<-split; Σ<-cong; Σ<-≥; at-most-one)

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
