{-# OPTIONS --safe --without-K #-}
-- The exact value of the pole-space genus of y^m = f(x) for any Δ = gcd(m, d):
--
--     2g + m + Δ = T₀ + 2,   that is   2g = (m − 1)(d − 1) − Δ + 1,
--
-- with T₀ = (m − 1)d, Dim t = Σ_{n≤t} count n and g = T₀ + 1 − Dim T₀ as in `Curves.PoleSpaceGenus`
-- (which proves the inequality `genus-lower`).  This is the Riemann–Hurwitz value of the genus of y^m = f(x) for
-- squarefree f and char ∤ m; for general primitive f the pole-space genus g can exceed the geometric genus
-- (y² = x³ over F₅: g = 1, normalization genus 0).
--
-- Proof, by rows.  `dim-count` counts the pairs (j, i), j < m, with j·d + i·m ≤ T₀ row by row.  Row j has
-- 1 + ⌊(T₀ − jd)/m⌋ entries; with k = m − 1 − j this is 1 + ⌊kd/m⌋, so Dim T₀ = m + S, S = Σ_{0<k<m} ⌊kd/m⌋.
-- For 0 < k < m, kd and (m − k)d add up to md, so their remainders add up to 0 or m, and
--     ⌊kd/m⌋ + ⌊(m − k)d/m⌋ + 1 = d + [m ∣ kd]       (`floor-pair`).
-- Pairing k with m − k gives 2S + (m − 1) = (m − 1)d + H, H = #{0 < k < m : m ∣ kd}.  With m = Δq, d = Δd′ and
-- gcd(q, d′) = 1, m ∣ kd iff q ∣ k, so H = Δ − 1 (`hits`).  Hence 2·Dim T₀ = T₀ + m + Δ.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3 (Kummer
-- extensions: the genus formula), and Theorem 1.4.17 (Riemann's theorem) for the meaning of g.
open import Data.Nat.Base using (ℕ; _<_; _*_)
open import Data.Nat.Coprimality using (Coprime)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Curves.PoleSpaceGenusExact (m d Δ q d′ : ℕ) (m>0 : 0 < m) (d>0 : 0 < d) (Δ>0 : 0 < Δ)
                                  (m≡ : m ≡ Δ * q) (d≡ : d ≡ Δ * d′) (cop : Coprime q d′) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _∸_; _≤_; s≤s; z≤n; NonZero; _/_; _%_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n<n; 0/n≡0; m*n/n≡m; m/n*n≤m; /-monoˡ-≤)
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides; ∣m+n∣m⇒∣n; m%n≡0⇒n∣m; n∣m⇒m%n≡0; _∣0; ∣1⇒≡1)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Relation.Binary.PropositionalEquality
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; sym; trans; subst)

open import Curves.PoleSpaceDimensionCount m d m>0 using (Σ<; ind; dim-count; Σ<-cong; Σ<-zero; Σ<-split; Σ<-+; Σ<-rev)
open import Curves.PoleSpaceGenus m d Δ q d′ m>0 d>0 Δ>0 m≡ d≡ cop using (T₀; Dim; g; q∣; g+Dim-T₀)

private
  instance
    m-nz : NonZero m
    m-nz = ℕ.>-nonZero m>0

  p : ℕ
  p = m ∸ 1

  m≡sp : m ≡ suc p
  m≡sp = sym (NP.suc-pred m)

  T₀≡ : T₀ ≡ p * d
  T₀≡ = refl

  ind-iff : ∀ {A B : Set} (a : Dec A) (b : Dec B) → (A → B) → (B → A) → ind a ≡ ind b
  ind-iff (yes _) (yes _) _ _ = refl
  ind-iff (no _) (no _) _ _ = refl
  ind-iff (yes x) (no y) f _ = ⊥-elim (y (f x))
  ind-iff (no x) (yes y) _ h = ⊥-elim (x (h y))

  always : Dec ⊤
  always = yes tt

  never : Dec ⊥
  never = no λ ()

  Σ<-const : ∀ c k → Σ< (λ _ → c) k ≡ k * c
  Σ<-const c zero = refl
  Σ<-const c (suc k) = trans (cong (_+ c) (Σ<-const c k)) (NP.+-comm (k * c) c)

  -- Σ_{i<B} [i ≤ c] = c + 1 for c < B.
  prefix : ∀ c B → c < B → Σ< (λ i → ind (i NP.≤? c)) B ≡ suc c
  prefix c B c<B = trans (cong (Σ< h) (sym (NP.m+[n∸m]≡n c<B)))
    (trans (Σ<-split h (suc c) (B ∸ suc c)) (trans (cong₂ _+_ ones (Σ<-zero (B ∸ suc c) none)) (NP.+-identityʳ (suc c))))
    where
    h = λ i → ind (i NP.≤? c)
    ones : Σ< h (suc c) ≡ suc c
    ones = trans (Σ<-cong (suc c) (λ i lt → ind-iff (i NP.≤? c) always (λ _ → tt) (λ _ → NP.≤-pred lt)))
                 (trans (Σ<-const 1 (suc c)) (NP.*-identityʳ (suc c)))
    none : ∀ j → j < B ∸ suc c → h (suc c + j) ≡ 0
    none j _ with suc c + j NP.≤? c
    ... | no _ = refl
    ... | yes le = ⊥-elim (NP.<-irrefl refl (NP.≤-trans (s≤s (NP.m≤m+n c j)) le))

  -- Row j of the grid below T₀ has 1 + ⌊(T₀ − jd)/m⌋ entries.
  row : ℕ → ℕ
  row j = Σ< (λ i → ind (j * d + i * m NP.≤? T₀)) (suc T₀)

  row-eq : ∀ j → j * d ≤ T₀ → row j ≡ suc ((T₀ ∸ j * d) / m)
  row-eq j le = trans (Σ<-cong (suc T₀) (λ i _ → ind-iff (j * d + i * m NP.≤? T₀) (i NP.≤? c) to from))
                      (prefix c (suc T₀) (s≤s c≤))
    where
    r = T₀ ∸ j * d
    c = r / m
    c≤ : c ≤ T₀
    c≤ = NP.≤-trans (NP.≤-trans (NP.m≤m*n c m) (m/n*n≤m r m)) (NP.m∸n≤m T₀ (j * d))
    to : ∀ {i} → j * d + i * m ≤ T₀ → i ≤ c
    to {i} a = subst (_≤ c) (m*n/n≡m i m) (/-monoˡ-≤ m (NP.+-cancelˡ-≤ (j * d) (i * m) r
                 (subst (j * d + i * m ≤_) (sym (NP.m+[n∸m]≡n le)) a)))
    from : ∀ {i} → i ≤ c → j * d + i * m ≤ T₀
    from {i} i≤ = subst (j * d + i * m ≤_) (NP.m+[n∸m]≡n le)
                    (NP.+-monoʳ-≤ (j * d) (NP.≤-trans (NP.*-monoˡ-≤ m i≤) (m/n*n≤m r m)))

  -- Remainders r, r′ < m with r + r′ + (A + B)m = me add up to 0 or m.
  core : ∀ r r′ A B e → r < m → r′ < m → r + r′ + (A + B) * m ≡ m * e →
         (r ≡ 0 → A + B + 1 ≡ e + 1) × (¬ r ≡ 0 → A + B + 1 ≡ e)
  core r r′ A B e r< r′< sp = go (∣m+n∣m⇒∣n (subst (m ∣_) (trans (sym sp) (NP.+-comm (r + r′) _)) (divides e (NP.*-comm m e)))
                                             (divides (A + B) refl))
    where
    go : m ∣ r + r′ → _
    go (divides zero rr) = (λ _ → cong (_+ 1) AB) , (λ nz → ⊥-elim (nz (NP.m+n≡0⇒m≡0 r rr)))
      where
      AB : A + B ≡ e
      AB = NP.*-cancelʳ-≡ (A + B) e m (trans (cong (_+ (A + B) * m) (sym rr)) (trans sp (NP.*-comm m e)))
    go (divides (suc zero) rr) = (λ r0 → ⊥-elim (NP.<-irrefl refl (NP.<-≤-trans r′< (NP.≤-reflexive (sym (r′≡ r0)))))) , (λ _ → AB)
      where
      rr′ : r + r′ ≡ m
      rr′ = trans rr (NP.+-identityʳ m)
      r′≡ : r ≡ 0 → r′ ≡ m
      r′≡ r0 = trans (cong (_+ r′) (sym r0)) rr′
      AB : A + B + 1 ≡ e
      AB = NP.*-cancelʳ-≡ (A + B + 1) e m (trans (ring A B m) (trans (cong (_+ (A + B) * m) (sym rr′)) (trans sp (NP.*-comm m e))))
        where
        ring : ∀ A B m → (A + B + 1) * m ≡ m + (A + B) * m
        ring = solve-∀
    go (divides (suc (suc c)) rr) = ⊥-elim (NP.<-irrefl refl (NP.<-≤-trans (NP.+-mono-< r< r′<)
      (NP.≤-trans (NP.m≤m+n (m + m) (c * m)) (NP.≤-reflexive (trans (ring c m) (sym rr))))))
      where
      ring : ∀ c m → m + m + c * m ≡ suc (suc c) * m
      ring = solve-∀

  floor-sum : ∀ X Y e → X + Y ≡ m * e → X / m + Y / m + 1 ≡ e + ind (m ∣? X)
  floor-sum X Y e eq = fin (m ∣? X)
    where
    sp : X % m + Y % m + (X / m + Y / m) * m ≡ m * e
    sp = trans (ring (X % m) (Y % m) (X / m) (Y / m) m) (trans (cong₂ _+_ (sym (m≡m%n+[m/n]*n X m)) (sym (m≡m%n+[m/n]*n Y m))) eq)
      where
      ring : ∀ r r′ A B m → r + r′ + (A + B) * m ≡ (r + A * m) + (r′ + B * m)
      ring = solve-∀
    c = core (X % m) (Y % m) (X / m) (Y / m) e (m%n<n X m) (m%n<n Y m) sp
    fin : (dec : Dec (m ∣ X)) → X / m + Y / m + 1 ≡ e + ind dec
    fin (yes x) = proj₁ c (n∣m⇒m%n≡0 X m x)
    fin (no n) = trans (proj₂ c (λ r0 → n (m%n≡0⇒n∣m X m r0))) (sym (NP.+-identityʳ e))

  -- ⌊kd/m⌋ + ⌊(m − k)d/m⌋ + 1 = d + [m ∣ kd] for k ≤ m.
  floor-pair : ∀ k → k ≤ m → k * d / m + (m ∸ k) * d / m + 1 ≡ d + ind (m ∣? k * d)
  floor-pair k le = floor-sum (k * d) ((m ∸ k) * d) d
    (trans (sym (NP.*-distribʳ-+ d k (m ∸ k))) (cong (_* d) (NP.m+[n∸m]≡n le)))

  -- m ∣ kd iff q ∣ k.
  q∣⇒ : ∀ k → q ∣ k → m ∣ k * d
  q∣⇒ k (divides c e) = divides (c * d′) (trans (cong (_* d) e) (trans (cong₂ (λ x y → (c * x) * y) refl d≡)
    (trans (ring c q Δ d′) (cong ((c * d′) *_) (sym m≡)))))
    where
    ring : ∀ c q Δ d′ → (c * q) * (Δ * d′) ≡ (c * d′) * (Δ * q)
    ring = solve-∀

  q>0 : 0 < q
  q>0 = go q m≡
    where
    go : ∀ k → m ≡ Δ * k → 0 < k
    go (suc _) _ = s≤s z≤n
    go zero e = ⊥-elim (NP.<-irrefl (sym (trans e (NP.*-zeroʳ Δ))) m>0)

  -- One multiple of q in each block [aq, aq + q).
  block : ∀ a → Σ< (λ b → ind (q ∣? (a * q + b))) q ≡ 1
  block a = trans (cong (Σ< h) (sym (NP.suc-pred q {{ℕ.>-nonZero q>0}})))
    (trans (Σ<-split h 1 (ℕ.pred q)) (cong₂ _+_ first (Σ<-zero (ℕ.pred q) rest)))
    where
    h = λ b → ind (q ∣? (a * q + b))
    first : Σ< h 1 ≡ 1
    first = ind-iff (q ∣? (a * q + 0)) always (λ _ → tt)
      (λ _ → divides a (NP.+-identityʳ (a * q)))
    rest : ∀ j → j < ℕ.pred q → h (1 + j) ≡ 0
    rest j lt = ind-iff (q ∣? (a * q + suc j)) never (λ qd → small (∣m+n∣m⇒∣n qd (divides a refl))) λ ()
      where
      small : q ∣ suc j → ⊥
      small (divides zero ())
      small (divides (suc t) e) = NP.<-irrefl refl (NP.<-≤-trans sj<q (subst (q ≤_) (sym e) (NP.m≤m+n q (t * q))))
        where
        sj<q : suc j < q
        sj<q = subst (suc j <_) (NP.suc-pred q {{ℕ.>-nonZero q>0}}) (s≤s lt)

  multiples : ∀ a → Σ< (λ k → ind (q ∣? k)) (a * q) ≡ a
  multiples zero = refl
  multiples (suc a) = trans (cong (Σ< h) (NP.+-comm q (a * q))) (trans (Σ<-split h (a * q) q)
    (trans (cong₂ _+_ (multiples a) (block a)) (NP.+-comm a 1)))
    where h = λ k → ind (q ∣? k)

  -- H + 1 = Δ, H = #{0 < k < m : m ∣ kd}.
  H : ℕ
  H = Σ< (λ k → ind (m ∣? suc k * d)) p

  hits : H + 1 ≡ Δ
  hits = trans (NP.+-comm H 1) (trans (cong (_+ H) (sym h0)) (trans (sym (Σ<-split h 1 p)) (trans (cong (Σ< h) (sym m≡sp))
    (trans (Σ<-cong m (λ k _ → ind-iff (m ∣? k * d) (q ∣? k) (q∣ k) (q∣⇒ k)))
      (trans (cong (Σ< (λ k → ind (q ∣? k))) m≡) (multiples Δ))))))
    where
    h = λ k → ind (m ∣? k * d)
    h0 : h 0 ≡ 1
    h0 = ind-iff (m ∣? 0) always (λ _ → tt) (λ _ → m ∣0)

  -- Pairing k with m − k.
  F : ℕ → ℕ
  F k = suc k * d / m

  hk : ℕ → ℕ
  hk k = ind (m ∣? suc k * d)

  pair-sum : ∀ p′ → suc p′ ≡ m → Σ< F p′ + Σ< F p′ + p′ ≡ p′ * d + Σ< hk p′
  pair-sum zero _ = refl
  pair-sum (suc p″) e = begin
    Σ< F (suc p″) + Σ< F (suc p″) + suc p″
      ≡⟨ cong (λ w → Σ< F (suc p″) + w + suc p″) (sym (Σ<-rev F p″)) ⟩
    Σ< F (suc p″) + Σ< (λ k → F (p″ ∸ k)) (suc p″) + suc p″
      ≡⟨ cong₂ _+_ (sym (Σ<-+ F (λ k → F (p″ ∸ k)) (suc p″))) (sym (trans (Σ<-const 1 (suc p″)) (NP.*-identityʳ (suc p″)))) ⟩
    Σ< (λ k → F k + F (p″ ∸ k)) (suc p″) + Σ< (λ _ → 1) (suc p″)
      ≡⟨ sym (Σ<-+ (λ k → F k + F (p″ ∸ k)) (λ _ → 1) (suc p″)) ⟩
    Σ< (λ k → F k + F (p″ ∸ k) + 1) (suc p″)
      ≡⟨ Σ<-cong (suc p″) each ⟩
    Σ< (λ k → d + hk k) (suc p″)
      ≡⟨ trans (Σ<-+ (λ _ → d) hk (suc p″)) (cong (_+ Σ< hk (suc p″)) (Σ<-const d (suc p″))) ⟩
    suc p″ * d + Σ< hk (suc p″) ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    each : ∀ k → k < suc p″ → F k + F (p″ ∸ k) + 1 ≡ d + hk k
    each k lt = trans (cong (λ w → F k + w * d / m + 1) mk) (floor-pair (suc k) (subst (suc k ≤_) e (NP.m≤n⇒m≤1+n lt)))
      where
      mk : suc (p″ ∸ k) ≡ m ∸ suc k
      mk = trans (sym (NP.+-∸-assoc 1 (NP.≤-pred lt))) (cong (_∸ suc k) e)

  -- Rows: Dim T₀ = m + Σ_{k<p} ⌊(k+1)d/m⌋.
  jd≤ : ∀ j → j < m → j * d ≤ T₀
  jd≤ j lt = NP.*-monoˡ-≤ d (NP.≤-pred (subst (j <_) m≡sp lt))

  G : ℕ → ℕ
  G j = suc ((T₀ ∸ j * d) / m)

  Dim-rows : Dim T₀ ≡ m + Σ< F p
  Dim-rows = begin
    Dim T₀                                  ≡⟨ sym (dim-count (suc T₀) T₀ NP.≤-refl) ⟩
    Σ< row m                                ≡⟨ Σ<-cong m (λ j lt → row-eq j (jd≤ j lt)) ⟩
    Σ< G m                                  ≡⟨ cong (Σ< G) m≡sp ⟩
    Σ< G (suc p)                            ≡⟨ sym (Σ<-rev G p) ⟩
    Σ< (λ k → G (p ∸ k)) (suc p)            ≡⟨ Σ<-cong (suc p) rev ⟩
    Σ< (λ k → 1 + k * d / m) (suc p)        ≡⟨ Σ<-+ (λ _ → 1) (λ k → k * d / m) (suc p) ⟩
    Σ< (λ _ → 1) (suc p) + Σ< (λ k → k * d / m) (suc p)
      ≡⟨ cong₂ _+_ (trans (Σ<-const 1 (suc p)) (trans (NP.*-identityʳ (suc p)) (sym m≡sp)))
                   (trans (Σ<-split (λ k → k * d / m) 1 p) (cong (_+ Σ< F p) (0/n≡0 m))) ⟩
    m + Σ< F p                              ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    rev : ∀ k → k < suc p → G (p ∸ k) ≡ 1 + k * d / m
    rev k lt = cong (λ w → suc (w / m)) (trans (sym (NP.*-distribʳ-∸ d p (p ∸ k))) (cong (_* d) (NP.m∸[m∸n]≡n (NP.≤-pred lt))))

  arith : ∀ p X H Δ T → X + X + p ≡ T + H → H + 1 ≡ Δ → (suc p + X) + (suc p + X) ≡ T + (suc p + Δ)
  arith p X H Δ T e₁ e₂ = trans (r₁ p X) (trans (cong (λ w → suc p + suc w) e₁) (trans (r₂ p T H) (cong (λ w → T + (suc p + w)) e₂)))
    where
    r₁ : ∀ p X → (suc p + X) + (suc p + X) ≡ suc p + suc (X + X + p)
    r₁ = solve-∀
    r₂ : ∀ p T H → suc p + suc (T + H) ≡ T + (suc p + (H + 1))
    r₂ = solve-∀

-- 2·Dim T₀ = T₀ + m + Δ.
Dim-exact : Dim T₀ + Dim T₀ ≡ T₀ + (m + Δ)
Dim-exact = trans (cong (λ w → w + w) Dim-rows)
  (subst (λ w → (w + Σ< F p) + (w + Σ< F p) ≡ T₀ + (w + Δ)) (sym m≡sp)
    (arith p (Σ< F p) (Σ< hk p) Δ T₀ (pair-sum p (sym m≡sp)) hits))

-- 2g + m + Δ = T₀ + 2, the equality form of `PoleSpaceGenus.genus-lower`.
genus-exact : (g + g) + (m + Δ) ≡ T₀ + 2
genus-exact = NP.+-cancelʳ-≡ (Dim T₀ + Dim T₀) _ _ (trans (r₃ g (Dim T₀) (m + Δ))
  (trans (cong (λ w → w + w + (m + Δ)) g+Dim-T₀) (trans (r₄ T₀ (m + Δ)) (cong (T₀ + 2 +_) (sym Dim-exact)))))
  where
  r₃ : ∀ g D M → g + g + M + (D + D) ≡ (g + D) + (g + D) + M
  r₃ = solve-∀
  r₄ : ∀ T M → suc T + suc T + M ≡ T + 2 + (T + M)
  r₄ = solve-∀
