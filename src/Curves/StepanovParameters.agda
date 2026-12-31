{-# OPTIONS --safe --without-K #-}
-- Integer parameters M (any M with q ≤ 4M², e.g. M = ⌊√q⌋), K = E ∸ d and L = ⌊M(Md+K)/(mK−M)⌋ + 1
-- for `Curves.StepanovBoundMany.stepanov` on y^m = f(x) over F_q, q = mE + 1.
--
-- `hypotheses`: if 1 ≤ m, 1 ≤ M ≤ E, q ≤ 4M² and 2md + 2M + 2 ≤ q, then 1 ≤ L, 1 ≤ K and
--     M(Md+K+L) < m L K,     m(K ∸ 1) + m d < q.
-- `estimate`: under the same assumptions, M N ≤ (L ∸ 1) q + (m ∸ 1) E d + K implies  m N ≤ q + 6 (m d + 1) M.
--
-- Proof of `estimate`. Put D = mK − M and S = M²(md+1). The definition of L gives (L ∸ 1) D ≤ M(Md+K), hence
-- D·(m(L ∸ 1)) ≤ M D + S. The hypothesis 2md + 2M + 2 ≤ q gives q ≤ 2D, so q·m(L ∸ 1) ≤ M q + 2S (the floor in L
-- is the only loss). Also m((m ∸ 1) E d + K) ≤ q (m d + 1) ≤ 4S by q ≤ 4M². Cancel M.
-- The minimiser of Md + qd/(Mm) is √(q/m), not √q; M = ⌊√q⌋ is merely an admissible choice, and the constant
-- is not 2md. Only ℕ arithmetic occurs.
module Curves.StepanovParameters where

open import Data.Nat
open import Data.Nat.DivMod using (_/_; m/n*n≤m; m%n<n; m≡m%n+[m/n]*n)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong; trans; refl; subst)

K : ℕ → ℕ → ℕ
K E d = E ∸ d

-- D′ = mK − M − 1.
D′ : ℕ → ℕ → ℕ → ℕ → ℕ
D′ m E d M = m * K E d ∸ M ∸ 1

L : ℕ → ℕ → ℕ → ℕ → ℕ
L m E d M = suc (M * (M * d + K E d) / suc (D′ m E d M))

private
  -- x < (⌊x/n⌋ + 1) n
  lt-div : ∀ x n .{{_ : NonZero n}} → x < suc (x / n) * n
  lt-div x n = begin-strict
    x                     ≡⟨ m≡m%n+[m/n]*n x n ⟩
    x % n + (x / n) * n   <⟨ +-monoˡ-< ((x / n) * n) (m%n<n x n) ⟩
    n + (x / n) * n       ≡⟨ refl ⟩
    suc (x / n) * n       ∎
    where open ≤-Reasoning

  id1 : ∀ M d K Lm → M * (M * d + K + suc Lm) ≡ M * (M * d + K) + M * suc Lm
  id1 = solve-∀

  id2 : ∀ Lm M D → suc Lm * D + M * suc Lm ≡ suc Lm * (M + D)
  id2 = solve-∀

  id3 : ∀ Lm m K → suc Lm * (m * K) ≡ m * (suc Lm * K)
  id3 = solve-∀

  id4 : ∀ D m Lm → D * (m * Lm) ≡ m * (Lm * D)
  id4 = solve-∀

  id5 : ∀ m M d K → m * (M * (M * d + K)) ≡ M * M * (m * d) + M * (m * K)
  id5 = solve-∀

  id6 : ∀ M m d D → M * M * (m * d) + M * (M + D) ≡ M * D + M * M * (m * d + 1)
  id6 = solve-∀

  id7 : ∀ m d K → suc (m * (d + K)) ≡ (m * d + m * K) + 1
  id7 = solve-∀

  id8 : ∀ m d M D → m * d + (M + D) + 1 ≡ (m * d + M + 1) + D
  id8 = solve-∀

  id9 : ∀ m Lm q A → m * (Lm * q + A) ≡ m * Lm * q + m * A
  id9 = solve-∀

  id10 : ∀ M q S → M * q + 2 * S + 4 * S ≡ M * q + 6 * S
  id10 = solve-∀

  id11 : ∀ M q m d → M * q + 6 * (M * M * (m * d + 1)) ≡ M * (q + 6 * (m * d + 1) * M)
  id11 = solve-∀

  -- m((m∸1)E d + K) + slack = q (m d + 1), E = d + K, m = 1 + m′
  id12 : ∀ m′ d K → suc (suc m′ * (d + K)) * (suc m′ * d + 1)
    ≡ suc m′ * (m′ * (d + K) * d + K) + ((suc m′ * d + 1) + (suc m′ * (d + K) * d + suc m′ * d))
  id12 = solve-∀

  id13 : ∀ D → D + D ≡ 2 * D
  id13 = solve-∀

  id17 : ∀ M q Δ → (M + Δ) * q ≡ M * q + Δ * q
  id17 = solve-∀

  id18 : ∀ Δ D → Δ * (2 * D) ≡ 2 * (D * Δ)
  id18 = solve-∀

  id19 : ∀ m M N → M * (m * N) ≡ m * (M * N)
  id19 = solve-∀

  id21 : ∀ M m d → (4 * (M * M)) * (m * d + 1) ≡ 4 * (M * M * (m * d + 1))
  id21 = solve-∀

  idE : ∀ m d K → m * (d + K) ≡ m * d + m * K
  idE = solve-∀

  idT : ∀ m d M → m * d + 2 * M + 1 ≡ (m * d + M + 1) + M
  idT = solve-∀

  idM : ∀ m d M → m * d + 2 * M + 1 ≡ M + (m * d + M + 1)
  idM = solve-∀

  idB : ∀ m d M → suc (2 * (m * d) + 2 * M) ≡ m * d + (m * d + 2 * M + 1) 
  idB = solve-∀

suc-pred′ : ∀ n → 1 ≤ n → suc (n ∸ 1) ≡ n
suc-pred′ (suc n) _ = refl

-- Arithmetic of the parameters, with E = d + K, m = 1 + m′, M = 1 + M′ and D = mK − M = 1 + D′.
module Core (m′ d K M′ D′ : ℕ)
  (eqD : suc m′ * K ≡ suc M′ + suc D′) (bigD : suc m′ * d + suc M′ + 1 ≤ suc D′)
  (q≤4M² : suc (suc m′ * (d + K)) ≤ 4 * (suc M′ * suc M′)) where
  m = suc m′
  M = suc M′
  D = suc D′
  q = suc (m * (d + K))
  x = M * (M * d + K)
  Lm = x / D
  P = m * Lm
  S = M * M * (m * d + 1)
  A = ((m ∸ 1) * (d + K)) * d + K

  dim : M * (M * d + K + suc Lm) < m * (suc Lm * K)
  dim = begin-strict
    M * (M * d + K + suc Lm)  ≡⟨ id1 M d K Lm ⟩
    x + M * suc Lm            <⟨ +-monoˡ-< (M * suc Lm) (lt-div x D) ⟩
    suc Lm * D + M * suc Lm   ≡⟨ id2 Lm M D ⟩
    suc Lm * (M + D)          ≡⟨ cong (suc Lm *_) (sym eqD) ⟩
    suc Lm * (m * K)          ≡⟨ id3 Lm m K ⟩
    m * (suc Lm * K)          ∎
    where open ≤-Reasoning

  factC : D * P ≤ M * D + S
  factC = begin
    D * (m * Lm)                         ≡⟨ id4 D m Lm ⟩
    m * (Lm * D)                         ≤⟨ *-monoʳ-≤ m (m/n*n≤m x D) ⟩
    m * x                                ≡⟨ id5 m M d K ⟩
    M * M * (m * d) + M * (m * K)        ≡⟨ cong (λ z → M * M * (m * d) + M * z) eqD ⟩
    M * M * (m * d) + M * (M + D)        ≡⟨ id6 M m d D ⟩
    M * D + S                            ∎
    where open ≤-Reasoning

  qD : q ≤ 2 * D
  qD = begin
    q                         ≡⟨ id7 m d K ⟩
    m * d + m * K + 1         ≡⟨ cong (λ z → m * d + z + 1) eqD ⟩
    m * d + (M + D) + 1       ≡⟨ id8 m d M D ⟩
    (m * d + M + 1) + D       ≤⟨ +-monoˡ-≤ D bigD ⟩
    D + D                     ≡⟨ id13 D ⟩
    2 * D                     ∎
    where open ≤-Reasoning

  factD : P * q ≤ M * q + 2 * S
  factD with P ≤? M
  ... | yes p = ≤-trans (*-monoˡ-≤ q p) (m≤m+n (M * q) (2 * S))
  ... | no ¬p with m≤n⇒∃[o]m+o≡n (<⇒≤ (≰⇒> ¬p))
  ...   | Δ , eqΔ = begin
    P * q                   ≡⟨ cong (_* q) (sym eqΔ) ⟩
    (M + Δ) * q             ≡⟨ id17 M q Δ ⟩
    M * q + Δ * q           ≤⟨ +-monoʳ-≤ (M * q) (*-monoʳ-≤ Δ qD) ⟩
    M * q + Δ * (2 * D)     ≡⟨ cong (M * q +_) (id18 Δ D) ⟩
    M * q + 2 * (D * Δ)     ≤⟨ +-monoʳ-≤ (M * q) (*-monoʳ-≤ 2 DΔ≤S) ⟩
    M * q + 2 * S           ∎
    where
    open ≤-Reasoning
    DΔ≤S : D * Δ ≤ S
    DΔ≤S = +-cancelˡ-≤ (M * D) _ _ (begin
      M * D + D * Δ     ≡⟨ cong (_+ D * Δ) (*-comm M D) ⟩
      D * M + D * Δ     ≡⟨ sym (*-distribˡ-+ D M Δ) ⟩
      D * (M + Δ)       ≡⟨ cong (D *_) eqΔ ⟩
      D * P             ≤⟨ factC ⟩
      M * D + S         ∎)

  factE : m * A ≤ q * (m * d + 1)
  factE = ≤-trans (m≤m+n (m * A) _) (≤-reflexive (sym (id12 m′ d K)))

  -- m N ≤ q + 6 (m d + 1) M from M N ≤ Lm q + A.
  estimate : ∀ N → M * N ≤ Lm * q + ((m ∸ 1) * (d + K)) * d + K → m * N ≤ q + 6 * (m * d + 1) * M
  estimate N H = *-cancelˡ-≤ M (begin
    M * (m * N)                            ≡⟨ id19 m M N ⟩
    m * (M * N)                            ≤⟨ *-monoʳ-≤ m (≤-trans H (≤-reflexive (+-assoc (Lm * q) (((m ∸ 1) * (d + K)) * d) K))) ⟩
    m * (Lm * q + A)                       ≡⟨ id9 m Lm q A ⟩
    P * q + m * A                          ≤⟨ +-mono-≤ factD factE ⟩
    (M * q + 2 * S) + q * (m * d + 1)      ≤⟨ +-monoʳ-≤ (M * q + 2 * S) (≤-trans (*-monoˡ-≤ (m * d + 1) q≤4M²) (≤-reflexive (id21 M m d))) ⟩
    (M * q + 2 * S) + 4 * S                ≡⟨ id10 M q S ⟩
    M * q + 6 * S                          ≡⟨ id11 M q m d ⟩
    M * (q + 6 * (m * d + 1) * M)          ∎)
    where open ≤-Reasoning

-- Hypotheses.
record Good (m E d M : ℕ) : Set where
  field
    1≤m : 1 ≤ m
    1≤M : 1 ≤ M
    M≤E : M ≤ E
    q≤4M² : suc (m * E) ≤ 4 * (M * M)
    big : suc (suc (2 * (m * d) + 2 * M)) ≤ suc (m * E)

private
  -- E = d + K, m K = M + D, and the bounds on D.
  record Facts (m E d M : ℕ) : Set where
    field
      eqE : d + K E d ≡ E
      eqD : m * K E d ≡ M + suc (D′ m E d M)
      bigD : m * d + M + 1 ≤ suc (D′ m E d M)
      1≤K : 1 ≤ K E d
      sep : m * (K E d ∸ 1) + m * d < suc (m * E)

  facts : ∀ {m E d M} → Good m E d M → Facts m E d M
  facts {m} {E} {d} {M} g = record { eqE = eqE ; eqD = eqD ; bigD = bigD ; 1≤K = 1≤K ; sep = sep }
    where
    open Good g
    big′ : suc (2 * (m * d) + 2 * M) ≤ m * E
    big′ = s≤s⁻¹ big
    md≤mE : m * d ≤ m * E
    md≤mE = ≤-trans (≤-trans (m≤m+n (m * d) (m * d + 2 * M + 1)) (≤-reflexive (sym (idB m d M)))) big′
    d≤E : d ≤ E
    d≤E = *-cancelˡ-≤ m {{≢-nonZero⁻¹ᵐ 1≤m}} md≤mE
      where ≢-nonZero⁻¹ᵐ : ∀ {m} → 1 ≤ m → NonZero m
            ≢-nonZero⁻¹ᵐ (s≤s _) = _
    eqE : d + K E d ≡ E
    eqE = m+[n∸m]≡n d≤E
    mE : m * E ≡ m * d + m * K E d
    mE = trans (cong (m *_) (sym eqE)) (idE m d (K E d))
    bigmK : m * d + 2 * M + 1 ≤ m * K E d
    bigmK = +-cancelˡ-≤ (m * d) _ _ (begin
      m * d + (m * d + 2 * M + 1)   ≡⟨ sym (idB m d M) ⟩
      suc (2 * (m * d) + 2 * M)     ≤⟨ big′ ⟩
      m * E                         ≡⟨ mE ⟩
      m * d + m * K E d             ∎)
      where open ≤-Reasoning
    M≤mK : M ≤ m * K E d
    M≤mK = ≤-trans (≤-trans (m≤m+n M _) (≤-reflexive (sym (idM m d M)))) bigmK
    T = m * K E d ∸ M
    eqT : M + T ≡ m * K E d
    eqT = m+[n∸m]≡n M≤mK
    bigT : m * d + M + 1 ≤ T
    bigT = ≤-trans (≤-reflexive (sym (trans (cong (_∸ M) (idT m d M)) (m+n∸n≡m (m * d + M + 1) M))))
      (∸-monoˡ-≤ M bigmK)
    1≤T : 1 ≤ T
    1≤T = ≤-trans (m≤n+m 1 (m * d + M)) bigT
    eqD : m * K E d ≡ M + suc (D′ m E d M)
    eqD = trans (sym eqT) (cong (M +_) (sym (suc-pred′ T 1≤T)))
    bigD : m * d + M + 1 ≤ suc (D′ m E d M)
    bigD = ≤-trans bigT (≤-reflexive (sym (suc-pred′ T 1≤T)))
    nz : ∀ k → 1 ≤ m * k → 1 ≤ k
    nz zero h rewrite *-zeroʳ m with h
    ... | ()
    nz (suc k) _ = s≤s z≤n
    1≤K : 1 ≤ K E d
    1≤K = nz (K E d) (≤-trans (m≤n+m 1 (m * d + 2 * M)) bigmK)
    sep : m * (K E d ∸ 1) + m * d < suc (m * E)
    sep = s≤s (≤-trans (+-monoˡ-≤ (m * d) (*-monoʳ-≤ m (m∸n≤m (K E d) 1))) (≤-reflexive (trans (+-comm (m * K E d) (m * d)) (sym mE))))

module _ {m E d M : ℕ} (g : Good m E d M) where
  private module F = Facts (facts g)

  -- Reduce to `Core` by matching m = 1 + m′, M = 1 + M′.
  hypotheses :
    1 ≤ L m E d M × 1 ≤ K E d × M ≤ E ×
    M * (M * d + K E d + L m E d M) < m * (L m E d M * K E d) × m * (K E d ∸ 1) + m * d < suc (m * E)
  hypotheses with Good.1≤m g | Good.1≤M g
  ... | s≤s {n = m′} z≤n | s≤s {n = M′} z≤n =
    s≤s z≤n , F.1≤K , Good.M≤E g , Core.dim m′ d (K E d) M′ (D′ (suc m′) E d (suc M′)) F.eqD F.bigD q≤ , F.sep
    where q≤ = subst (λ e → suc (suc m′ * e) ≤ 4 * (suc M′ * suc M′)) (sym F.eqE) (Good.q≤4M² g)

  estimate : ∀ N → M * N ≤ (L m E d M ∸ 1) * suc (m * E) + ((m ∸ 1) * E) * d + K E d →
    m * N ≤ suc (m * E) + 6 * (m * d + 1) * M
  estimate N with Good.1≤m g | Good.1≤M g
  ... | s≤s {n = m′} z≤n | s≤s {n = M′} z≤n = go E F.eqE
    where
    q≤ = subst (λ e → suc (suc m′ * e) ≤ 4 * (suc M′ * suc M′)) (sym F.eqE) (Good.q≤4M² g)
    go : ∀ e → d + K E d ≡ e →
      suc M′ * N ≤ (L (suc m′) E d (suc M′) ∸ 1) * suc (suc m′ * e) + ((suc m′ ∸ 1) * e) * d + K E d →
      suc m′ * N ≤ suc (suc m′ * e) + 6 * (suc m′ * d + 1) * suc M′
    go .(d + K E d) refl = Core.estimate m′ d (K E d) M′ (D′ (suc m′) E d (suc M′)) F.eqD F.bigD q≤ N
