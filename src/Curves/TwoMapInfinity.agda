{-# OPTIONS --safe --without-K #-}
-- The place at infinity of y^m = f(x), f monic of degree d, gcd(m, d) = 1: uniqueness of the pole order.
--
-- Let R = F[x, y]/(y^m − f) (`Curves.TwoMapSuperelliptic.R`) and ν₀ its weighted-degree pole order
-- (`Curves.TwoMapSuperelliptic.valuation`), ν₀(Σ_j a_j(x) y^j) = max_j (m·deg a_j + j·d).
--
-- Results.
--   `ν₀-x`, `ν₀-y`   ν₀(x) = m and ν₀(y) = d.
--   `unique-pole`    Every `Valuation` W on R (ℕ-valued, additive, strict ultrametric) with W(x) > 0 is a positive
--                    multiple of ν₀: there is k > 0 with W(x) = k·m, W(y) = k·d and W(v) = k·ν₀(v) for all v ≠ 0.
--   `complete-bound` N_affine + 1 ≤ q + (2g+1)·s, read as a bound for N_affine plus the single point at infinity.
--
-- Proof of `unique-pole`. W vanishes on F^× (W(c) + W(c⁻¹) = W(1) = 0), so W(p(x)) = deg p · W(x) by strict
-- domination of the top term. From y^m = f(x): m·W(y) = d·W(x); gcd(m, d) = 1 gives W(x) = k·m, W(y) = k·d.
-- Write v = Σ_{j<m} a_j(x) y^j. The non-zero terms have W = k·(m·deg a_j + j·d) = k·ν₀, and their ν₀ are distinct
-- because i·m + j·d determines j < m (`Curves.SemigroupMembership.rep-unique`). The strict triangle inequality
-- for both W and ν₀ (`scaled`) gives W(v) = k·ν₀(v).
--
-- Scope. This is the valuation-theoretic statement "R has exactly one place over x = ∞, with ν(x) = m, ν(y) = d".
-- It is stated for ℕ-valued pole orders on R; the smooth projective model, its function field and its places are
-- not constructed, so `complete-bound` counts the point at infinity by definition, not as a point of a model.
--
-- Sources: H. Stichtenoth, Algebraic Function Fields and Codes, GTM 254, Proposition 6.3.1 (Kummer extensions:
-- total ramification at infinity when gcd(m, deg f) = 1); R. Matsumoto, "The C_ab curve", 1998 (the single point
-- at infinity of C_ab curves); E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _<_; _≤_; _^_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.TwoMapInfinity {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (vanish)
open import Polynomial.ListRing (record { isCommutativeRing = isField }) using (cons-decompose)
open import Curves.WeightedBasisValuation using (Valuation)
import Curves.TwoMapSuperelliptic as SS
import Curves.TwoMapSuperellipticBound as SB
open import Curves.SemigroupMembership (suc m′) d (Data.Nat.Base.s≤s Data.Nat.Base.z≤n) cop using (rep-unique)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-injective; toℕ-inject₁; fromℕ≢inject₁; toℕ-fromℕ; inject₁-injective; suc-injective)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above; unshift; constant-degree; degree-nonzero; view; zero-poly; degree)
open import Data.Nat.Base using (zero; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Coprimality using (coprime-divisor)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; inject₁)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (length; []; _∷_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as P using (refl)

private
  m : ℕ
  m = suc m′
  q : ℕ
  q = suc N
  F : CommutativeRing _ _
  F = record { isCommutativeRing = isField }
  module F = CommutativeRing F
  module PR = CommutativeRing polyRing

open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)

------------------------------------------------------------------------
-- Two valuations that agree up to a factor k on the terms of a sum with distinct ν₀ agree on the sum.

module Scaled {c ℓ} (A : CommutativeRing c ℓ) (W W₀ : Valuation A) where
  private
    module A = CommutativeRing A
    module W = Valuation W
    module W₀ = Valuation W₀

  0≢s : ∀ {n} {j : Fin n} → zero ≢ suc j
  0≢s ()

  sumA : ∀ {n} → (Fin n → A.Carrier) → A.Carrier
  sumA {zero} t = A.0#
  sumA {suc n} t = t zero A.+ sumA (λ i → t (suc i))

  Result : ∀ {n} → ℕ → (Fin n → A.Carrier) → Set _
  Result {n} k t = sumA t A.≈ A.0# ⊎
    (¬ (sumA t A.≈ A.0#) × W.ν (sumA t) ≡ k * W₀.ν (sumA t) × Σ (Fin n) λ j → ¬ (t j A.≈ A.0#) × W₀.ν (t j) ≡ W₀.ν (sumA t))

  scaled : ∀ {n} k′ (t : Fin n → A.Carrier) → (∀ j → t j A.≈ A.0# ⊎ ¬ (t j A.≈ A.0#)) →
    (∀ j → ¬ (t j A.≈ A.0#) → W.ν (t j) ≡ suc k′ * W₀.ν (t j)) →
    (∀ i j → ¬ (t i A.≈ A.0#) → ¬ (t j A.≈ A.0#) → W₀.ν (t i) ≡ W₀.ν (t j) → i ≡ j) → Result (suc k′) t
  scaled {zero} k′ t dec sc dist = inj₁ A.refl
  scaled {suc n} k′ t dec sc dist with scaled k′ (λ i → t (suc i)) (λ i → dec (suc i)) (λ i → sc (suc i))
                                          (λ i j a b e → suc-injective (dist (suc i) (suc j) a b e)) | dec zero
  ... | inj₁ z′ | inj₁ z₀ = inj₁ (A.trans (A.+-cong z₀ z′) (A.+-identityˡ A.0#))
  ... | inj₁ z′ | inj₂ n₀ = inj₂ ((λ z → n₀ (A.trans (A.sym e) z)) ,
        P.trans (W.ν-cong e) (P.trans (sc zero n₀) (P.cong (suc k′ *_) (P.sym (W₀.ν-cong e)))) , zero , n₀ , P.sym (W₀.ν-cong e))
    where e = A.trans (A.+-congˡ z′) (A.+-identityʳ (t zero))
  ... | inj₂ (n′ , we , j , nj , wj) | inj₁ z₀ = inj₂ ((λ z → n′ (A.trans (A.sym e) z)) ,
        P.trans (W.ν-cong e) (P.trans we (P.cong (suc k′ *_) (P.sym (W₀.ν-cong e)))) , suc j , nj , P.trans wj (P.sym (W₀.ν-cong e)))
    where e = A.trans (A.+-congʳ z₀) (A.+-identityˡ _)
  ... | inj₂ (n′ , we , j , nj , wj) | inj₂ n₀ with NP.<-cmp (W₀.ν (t zero)) (W₀.ν (sumA (λ i → t (suc i))))
  ...   | tri< lt _ _ = inj₂ (proj₁ sW , P.trans (proj₂ sW) (P.trans we (P.cong (suc k′ *_) (P.sym (proj₂ s₀)))) ,
          suc j , nj , P.trans wj (P.sym (proj₂ s₀)))
    where
    s₀ = W₀.+-strict n₀ n′ lt
    sW = W.+-strict n₀ n′ (P.subst₂ _<_ (P.sym (sc zero n₀)) (P.sym we) (NP.*-monoʳ-< (suc k′) lt))
  ...   | tri≈ _ eq _ = ⊥-elim (0≢s (dist zero (suc j) n₀ nj (P.trans eq (P.sym wj))))
  ...   | tri> _ _ gt = inj₂ ((λ z → proj₁ sW (A.trans (A.+-comm _ _) z)) ,
          P.trans (W.ν-cong (A.+-comm _ _)) (P.trans (proj₂ sW) (P.trans (sc zero n₀) (P.cong (suc k′ *_) (P.sym (P.trans (W₀.ν-cong (A.+-comm _ _)) (proj₂ s₀)))))) ,
          zero , n₀ , P.sym (P.trans (W₀.ν-cong (A.+-comm _ _)) (proj₂ s₀)))
    where
    s₀ = W₀.+-strict n′ n₀ gt
    sW = W.+-strict n′ n₀ (P.subst₂ _<_ (P.sym we) (P.sym (sc zero n₀)) (NP.*-monoʳ-< (suc k′) gt))

------------------------------------------------------------------------
-- The coordinate ring.

open SS isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (V; _≋_; _⊞_; _•_; 0v; 1v; Σv; mu; mu^; act; e; Linear; determined; act-linear; act-mu; act-one; expand; R; valuation; ν-attained; f; sh; sh-coeff)

private
  module R = CommutativeRing R
  module V₀ = Valuation valuation

  swap : ∀ x y z → x *ₚ (y *ₚ z) ≈ₚ y *ₚ (x *ₚ z)
  swap x y z = PR.trans (PR.sym (PR.*-assoc x y z)) (PR.trans (PR.*-congʳ (PR.*-comm x y)) (PR.*-assoc y x z))

  mu-cong : ∀ {u v} → u ≋ v → mu u ≋ mu v
  mu-cong h zero = PR.*-congˡ {f} (h (fromℕ m′))
  mu-cong h (suc j) = h (inject₁ j)

-- The polynomials in x: p ↦ p(x) ∈ R.
emb : Poly isField → V
emb p = p • 1v

x̂ ŷ : V
x̂ = emb X
ŷ = mu 1v

private
  scale-linear : ∀ p → Linear (p •_)
  scale-linear p = record { cong = λ h j → PR.*-congˡ {p} (h j) ; add = λ u v j → PR.distribˡ p (u j) (v j) ; scale = λ c v j → swap p c (v j) }

  mu-scale : ∀ p v → p • mu v ≋ mu (p • v)
  mu-scale p v zero = swap p f _
  mu-scale p v (suc j) = PR.refl

  emb-act : ∀ p v → act (emb p) v ≋ p • v
  emb-act p = determined (act-linear (emb p)) (scale-linear p) (act-mu (emb p)) (mu-scale p) (act-one (emb p))

  emb-cong : ∀ {p p′} → p ≈ₚ p′ → emb p ≋ emb p′
  emb-cong h j = PR.*-congʳ h

  emb-+ : ∀ p p′ → emb (p +ₚ p′) ≋ emb p ⊞ emb p′
  emb-+ p p′ j = PR.distribʳ (1v j) p p′

  emb-* : ∀ p p′ → emb (p *ₚ p′) ≋ act (emb p) (emb p′)
  emb-* p p′ j = PR.trans (PR.*-assoc p p′ (1v j)) (PR.sym (emb-act p (emb p′) j))

  emb-reflect : ∀ {p} → emb p ≋ 0v → p ≈ₚ []
  emb-reflect {p} h = PR.trans (PR.sym (PR.*-identityʳ p)) (h zero)

  one≢0 : ¬ (1v ≋ 0v)
  one≢0 h = nontrivial (at (h zero) zero)

  -- Powers of y.
  e-same : ∀ j → e j j ≡ const 𝟙
  e-same j with j ≟ j
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  e-other : ∀ j c → c ≢ j → e j c ≡ []
  e-other j c ne with c ≟ j
  ... | yes h = ⊥-elim (ne h)
  ... | no _ = refl

  mu-e : ∀ j → mu (e (inject₁ j)) ≋ e (suc j)
  mu-e j zero = PR.trans (PR.*-congˡ {f} (PR.reflexive (e-other (inject₁ j) (fromℕ m′) fromℕ≢inject₁))) (PR.zeroʳ f)
  mu-e j (suc c) with c ≟ j
  ... | yes refl = PR.reflexive (e-same (inject₁ c))
  ... | no ne = PR.reflexive (e-other (inject₁ j) (inject₁ c) (λ h → ne (inject₁-injective h)))

  mu^-e : ∀ n j → toℕ j ≡ n → mu^ n 1v ≋ e j
  mu^-e zero zero _ zero = PR.refl
  mu^-e zero zero _ (suc c) = PR.refl
  mu^-e (suc n) (suc j) h c = PR.trans (mu-cong (mu^-e n (inject₁ j) (P.trans (toℕ-inject₁ j) (NP.suc-injective h))) c) (mu-e j c)

  yp-suc : ∀ j → mu^ (suc j) 1v ≋ act (mu^ j 1v) ŷ
  yp-suc j c = R.sym (R.trans (act-mu (mu^ j 1v) 1v) (mu-cong (act-one (mu^ j 1v)))) c

  yp-m : mu^ m 1v ≋ emb f
  yp-m = R.trans (mu-cong (mu^-e m′ (fromℕ m′) (toℕ-fromℕ m′))) last
    where
    last : mu (e (fromℕ m′)) ≋ emb f
    last zero = PR.*-congˡ {f} (PR.reflexive (e-same (fromℕ m′)))
    last (suc c) = PR.trans (PR.reflexive (e-other (fromℕ m′) (inject₁ c) (λ h → fromℕ≢inject₁ (P.sym h)))) (PR.sym (PR.zeroʳ f))

  -- f has degree d.
  f-degree : Degree f d
  f-degree = degree-at lead high
    where
    shd : ∀ i → coeff (sh d (const 𝟙)) (d + i) ≡ coeff (const 𝟙) i
    shd = sh-coeff d (const 𝟙)
    fsplit : ∀ n → coeff f n ≡ coeff (sh d (const 𝟙)) n ⊕ coeff f₀ n
    fsplit n = coeff-+ (sh d (const 𝟙)) f₀ n
    lead : coeff f d ≢ 𝟘
    lead z = nontrivial (P.trans (P.sym (F.+-identityʳ 𝟙)) (P.trans (P.cong₂ _⊕_ (P.trans (P.sym (shd 0)) (P.cong (coeff (sh d (const 𝟙))) (NP.+-identityʳ d)))
      (P.sym (vanish f₀-below d NP.≤-refl))) (P.trans (P.sym (P.trans (fsplit d) (P.cong (_⊕ coeff f₀ d) (P.cong (coeff (sh d (const 𝟙))) refl)))) z)))
    high : ∀ n → d < n → coeff f n ≡ 𝟘
    high n lt = P.trans (fsplit n) (P.trans (P.cong₂ _⊕_ hi (vanish f₀-below n (NP.<⇒≤ lt))) (F.+-identityʳ 𝟘))
      where
      hi : coeff (sh d (const 𝟙)) n ≡ 𝟘
      hi with NP.m≤n⇒∃[o]m+o≡n lt
      ... | o , eq = P.subst (λ n → coeff (sh d (const 𝟙)) n ≡ 𝟘) (P.trans (NP.+-suc d o) eq) (shd (suc o))

------------------------------------------------------------------------
-- An arbitrary pole order W on R.

module Pole (W : Valuation R) where
  open Valuation W renaming (ν to w)

  private
    nz : V → Set
    nz v = ¬ (v ≋ 0v)

    w1 : w 1v ≡ 0
    w1 = NP.+-cancelˡ-≡ (w 1v) _ _ (P.trans (P.trans (P.sym (ν-* one≢0 one≢0)) (ν-cong (act-one 1v))) (P.sym (NP.+-identityʳ _)))

    w-unit : ∀ c → c ≢ 𝟘 → w (emb (const c)) ≡ 0
    w-unit c c≢0 = NP.m+n≡0⇒m≡0 _ (P.trans (P.sym (ν-* nc nc′)) (P.trans (ν-cong (R.trans (R.sym (emb-* (const c) (const c′)))
        (R.trans (emb-cong (PR.sym (const-hom c c′))) (emb-cong (cons-cong (proj₂ (inverse c c≢0)) (PR.refl {[]})))))) one))
      where
      c′ = proj₁ (inverse c c≢0)
      const-hom : ∀ a b → const (a ⊗ b) ≈ₚ const a *ₚ const b
      const-hom a b = PR.sym (PR.trans (*-const (const a) b) (cons-cong (F.*-comm b a) PR.refl))
      nc : nz (emb (const c))
      nc h = c≢0 (at (emb-reflect {const c} h) zero)
      nc′ : nz (emb (const c′))
      nc′ h = nontrivial (P.trans (P.sym (proj₂ (inverse c c≢0))) (P.trans (P.cong (c ⊗_) (at (emb-reflect {const c′} h) zero)) (F.zeroʳ c)))
      one : w (emb (const 𝟙)) ≡ 0
      one = P.trans (ν-cong (λ j → PR.*-identityˡ (1v j))) w1

    x≢0 : nz x̂
    x≢0 h = nontrivial (at (emb-reflect {X} h) 1)

    emb-nz : ∀ {p n} → Degree p n → nz (emb p)
    emb-nz {p} D h = degree-nonzero D (emb-reflect {p} h)

    y≢0 : nz ŷ
    y≢0 h = emb-nz f-degree (R.trans (R.sym yp-m) (R.trans (yp-suc m′) (R.trans (R.*-congˡ {mu^ m′ 1v} h) (R.zeroʳ (mu^ m′ 1v)))))

    yp-nz : ∀ j → nz (mu^ j 1v)
    yp-nz zero = one≢0
    yp-nz (suc j) h = *-nonzero (yp-nz j) y≢0 (R.trans (R.sym (yp-suc j)) h)

    w-yp : ∀ j → w (mu^ j 1v) ≡ j * w ŷ
    w-yp zero = w1
    w-yp (suc j) = P.trans (ν-cong (yp-suc j)) (P.trans (ν-* (yp-nz j) y≢0)
      (P.trans (P.cong (_+ w ŷ) (w-yp j)) (NP.+-comm (j * w ŷ) (w ŷ))))

  module Positive (a>0 : 0 < w x̂) where
    private
      a = w x̂
      b = w ŷ

      decompose : ∀ c p → emb (c ∷ p) ≋ emb (const c) ⊞ act x̂ (emb p)
      decompose c p = R.trans (emb-cong (cons-decompose c p)) (R.trans (emb-+ (const c) (X *ₚ p)) (R.+-congˡ (emb-* X p)))

      w-poly : ∀ p n → Degree p n → w (emb p) ≡ n * a
      w-poly [] n D = ⊥-elim (leading D refl)
      w-poly (c ∷ p) zero D = P.trans (ν-cong (emb-cong (cons-cong refl (constant-degree D)))) (w-unit c (leading D))
      w-poly (c ∷ p) (suc n) D with c ≟ 𝟘
      ... | yes c≡0 = P.trans (ν-cong (R.trans (decompose c p) (R.trans (R.+-congʳ zc) (R.+-identityˡ _)))) xp
        where
        D′ = unshift D
        zc : emb (const c) ≋ 0v
        zc = emb-cong {const c} {[]} (coeffs λ { zero → c≡0 ; (suc i) → refl })
        xp : w (act x̂ (emb p)) ≡ suc n * a
        xp = P.trans (ν-* x≢0 (emb-nz D′)) (P.cong (a +_) (w-poly p n D′))
      ... | no c≢0 = P.trans (ν-cong (decompose c p)) (P.trans (proj₂ (+-strict nc nxp lt)) xp)
        where
        D′ = unshift D
        nc : nz (emb (const c))
        nc h = c≢0 (at (emb-reflect {const c} h) zero)
        nxp : nz (act x̂ (emb p))
        nxp = *-nonzero x≢0 (emb-nz D′)
        xp : w (act x̂ (emb p)) ≡ suc n * a
        xp = P.trans (ν-* x≢0 (emb-nz D′)) (P.cong (a +_) (w-poly p n D′))
        lt : w (emb (const c)) < w (act x̂ (emb p))
        lt = P.subst₂ _<_ (P.sym (w-unit c c≢0)) (P.sym xp) (NP.<-≤-trans a>0 (NP.m≤m+n a (n * a)))

      relation : m * b ≡ d * a
      relation = P.trans (P.sym (w-yp m)) (P.trans (ν-cong yp-m) (w-poly f d f-degree))

      m∣a : m ∣ a
      m∣a = coprime-divisor cop (divides b (P.trans (P.sym relation) (NP.*-comm m b)))

      factor : Σ ℕ λ k′ → a ≡ suc k′ * m
      factor with m∣a
      ... | divides zero eq = ⊥-elim (NP.<-irrefl (P.sym eq) a>0)
      ... | divides (suc k′) eq = k′ , eq

    k′ : ℕ
    k′ = proj₁ factor

    x-order : w x̂ ≡ suc k′ * m
    x-order = proj₂ factor

    y-order : w ŷ ≡ suc k′ * d
    y-order = NP.*-cancelʳ-≡ b (suc k′ * d) m (P.trans (NP.*-comm b m) (P.trans relation (P.trans (P.cong (d *_) x-order)
      (solve 3 (λ d k m → d :* (k :* m) := (k :* d) :* m) refl d (suc k′) m))))
      where open +-*-Solver

    -- W(p(x)·y^j) = k·(m·deg p + j·d).
    term : ∀ p n j → Degree p n → w (act (emb p) (mu^ j 1v)) ≡ suc k′ * (n * m + j * d)
    term p n j D = P.trans (ν-* (emb-nz D) (yp-nz j)) (P.trans (P.cong₂ _+_ (P.trans (w-poly p n D) (P.cong (n *_) x-order))
        (P.trans (w-yp j) (P.cong (j *_) y-order)))
      (solve 5 (λ n j k m d → n :* (k :* m) :+ j :* (k :* d) := k :* (n :* m :+ j :* d)) refl n j (suc k′) m d))
      where open +-*-Solver

    term-nz : ∀ p n j → Degree p n → nz (act (emb p) (mu^ j 1v))
    term-nz p n j D = *-nonzero (emb-nz D) (yp-nz j)

------------------------------------------------------------------------
-- The weighted degree ν₀.

ν₀-x : V₀.ν x̂ ≡ m
ν₀-x with ν-attained x̂ (λ h → nontrivial (at (emb-reflect {X} h) 1))
... | suc j , a , h , _ = ⊥-elim (h (at (PR.zeroʳ X) a))
... | zero , zero , h , _ = ⊥-elim (h (at (PR.*-identityʳ X) zero))
... | zero , suc zero , _ , eq = P.trans eq (NP.+-identityʳ m)
... | zero , suc (suc i) , h , _ = ⊥-elim (h (at (PR.*-identityʳ X) (suc (suc i))))

private
  module P₀ = Pole.Positive valuation (P.subst (0 <_) (P.sym ν₀-x) (s≤s z≤n))

  k₀ : P₀.k′ ≡ 0
  k₀ = NP.suc-injective (NP.*-cancelʳ-≡ (suc P₀.k′) 1 m (P.trans (P.sym P₀.x-order) (P.trans ν₀-x (P.sym (NP.+-identityʳ m)))))

  one* : ∀ n → suc P₀.k′ * n ≡ n
  one* n = P.trans (P.cong (λ k → suc k * n) k₀) (NP.+-identityʳ n)

ν₀-y : V₀.ν ŷ ≡ d
ν₀-y = P.trans P₀.y-order (one* d)

-- Every pole order W on R with W(x) > 0 is k·ν₀ for some k > 0.
unique-pole : (W : Valuation R) → 0 < Valuation.ν W x̂ →
  Σ ℕ λ k → 0 < k × Valuation.ν W x̂ ≡ k * m × Valuation.ν W ŷ ≡ k * d ×
    (∀ v → ¬ (v ≋ 0v) → Valuation.ν W v ≡ k * V₀.ν v)
unique-pole W a>0 = suc PW.k′ , s≤s z≤n , PW.x-order , PW.y-order , main
  where
  module PW = Pole.Positive W a>0
  module Wv = Valuation W
  open Scaled R W valuation using (sumA; scaled; Result)

  main : ∀ v → ¬ (v ≋ 0v) → Wv.ν v ≡ suc PW.k′ * V₀.ν v
  main v v≢0 = finish (scaled PW.k′ t dec sc dist)
    where
    t : Fin m → V
    t j = act (emb (v j)) (mu^ (toℕ j) 1v)

    Σv-sumA : ∀ {n} (g : Fin n → V) → Σv g ≋ sumA g
    Σv-sumA {zero} g c = PR.refl
    Σv-sumA {suc n} g c = PR.+-congˡ (Σv-sumA (λ i → g (suc i)) c)

    whole : v ≋ sumA t
    whole = R.trans (expand v) (R.trans (Σv-sumA (λ j → v j • mu^ (toℕ j) 1v))
      (sumA-cong (λ j → R.sym (emb-act (v j) (mu^ (toℕ j) 1v)))))
      where
      sumA-cong : ∀ {n} {g h : Fin n → V} → (∀ j → g j ≋ h j) → sumA g ≋ sumA h
      sumA-cong {zero} e = R.refl
      sumA-cong {suc n} e = R.+-cong (e zero) (sumA-cong (λ i → e (suc i)))

    dec : ∀ j → t j ≋ 0v ⊎ ¬ (t j ≋ 0v)
    dec j with view (v j)
    ... | zero-poly z = inj₁ (R.trans (R.*-congʳ (emb-cong {v j} {[]} z)) (R.zeroˡ (mu^ (toℕ j) 1v)))
    ... | degree n D _ = inj₂ (PW.term-nz (v j) n (toℕ j) D)

    degree-of : ∀ j → ¬ (t j ≋ 0v) → Σ ℕ (Degree (v j))
    degree-of j nz with view (v j)
    ... | zero-poly z = ⊥-elim (nz (R.trans (R.*-congʳ (emb-cong {v j} {[]} z)) (R.zeroˡ (mu^ (toℕ j) 1v))))
    ... | degree n D _ = n , D

    ν₀-t : ∀ j (nz : ¬ (t j ≋ 0v)) → V₀.ν (t j) ≡ proj₁ (degree-of j nz) * m + toℕ j * d
    ν₀-t j nz = P.trans (P₀.term (v j) _ (toℕ j) (proj₂ (degree-of j nz))) (one* _)

    sc : ∀ j → ¬ (t j ≋ 0v) → Wv.ν (t j) ≡ suc PW.k′ * V₀.ν (t j)
    sc j nz = P.trans (PW.term (v j) _ (toℕ j) (proj₂ (degree-of j nz))) (P.cong (suc PW.k′ *_) (P.sym (ν₀-t j nz)))

    dist : ∀ i j → ¬ (t i ≋ 0v) → ¬ (t j ≋ 0v) → V₀.ν (t i) ≡ V₀.ν (t j) → i ≡ j
    dist i j ni nj e = toℕ-injective (proj₁ (rep-unique {proj₁ (degree-of i ni)} {proj₁ (degree-of j nj)} {toℕ i} {toℕ j} (toℕ<n i) (toℕ<n j) (P.trans (P.sym (ν₀-t i ni)) (P.trans e (ν₀-t j nj)))))

    finish : Result (suc PW.k′) t → Wv.ν v ≡ suc PW.k′ * V₀.ν v
    finish (inj₁ z) = ⊥-elim (v≢0 (R.trans whole z))
    finish (inj₂ (_ , eq , _)) = P.trans (Wv.ν-cong whole) (P.trans eq (P.cong (suc PW.k′ *_) (P.sym (V₀.ν-cong whole))))

------------------------------------------------------------------------
-- The complete count: affine points and the point at infinity.

module _ (s p exponent-of-p : ℕ) (prime : Prime p) (char : p ×ᶠ 𝟙 ≡ 𝟘)
  (power : s ≡ p ^ exponent-of-p) (square : q ≡ s * s)
  (large : suc (SB.g isField inverse nontrivial m′ d d>0 cop f₀ f₀-below) * suc (SB.g isField inverse nontrivial m′ d d>0 cop f₀ f₀-below) < s) where

  private
    module B = SB isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
    g = B.g

  complete-count : ℕ
  complete-count = suc (length B.affine)

  complete-bound : complete-count ≤ s * s + suc (g + g) * s
  complete-bound = B.affine-bound s p exponent-of-p prime char power square large
