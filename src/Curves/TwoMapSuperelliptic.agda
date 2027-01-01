{-# OPTIONS --safe --without-K #-}
-- Affine points of y^m = f(x) over F_q, q = s²:   N_affine + 1 ≤ q + (2g+1)·s,   2g = (m−1)(d−1).
--
-- Hypotheses: f = X^d + f₀ monic of degree d > 0, gcd(m, d) = 1, s = p^e with p prime and p = 0 in F,
-- s > (g+1)². No smoothness or squarefreeness: g is the genus of the semigroup ⟨m,d⟩ (the arithmetic genus).
--
-- Construction. The coordinate ring F[x][y]/(y^m − f) is F[x]^m: the vector v stands for Σ_{j<m} v_j y^j, and
-- multiplication by y is μ (`mu`), so a·v = Σ_j a_j μ^j v. A linear map commuting with μ is determined by its
-- value at 1; this gives commutativity and associativity. The pole order ν is the degree of
--     Nm v = Σ_j v_j(t^m) t^(jd) ∈ F[t]                       (x = t^m, y ≈ t^d at infinity).
-- The exponents of different j do not meet (gcd(m, d) = 1), so Nm is injective, and Nm(a·b) − Nm a · Nm b has
-- degree below ν a + ν b because t^(md) − f(t^m) has degree at most m(d−1). Hence ν is a valuation, the
-- monomials x^i y^j with im + jd ≤ k span {ν ≤ k}, and `Curves.TwoMapBound` applies.
--
-- Sources: E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430,
-- https://www.numdam.org/item/SB_1972-1973__15__234_0/ ; W. M. Schmidt, Equations over Finite Fields, LNM 536;
-- the weighted-degree valuation is that of C_{ab} curves (S. Miura; R. Matsumoto, "The C_ab curve", 1998).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _<_; _≤_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.TwoMapSuperelliptic {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (vanish; below; below-+; below-*; below-mono; below-cong)
open import Data.Nat.Base using (zero; _∸_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; inject₁)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ; toℕ-inject₁; toℕ-injective; fromℕ≢inject₁; inject₁-injective; suc-injective; any?)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary using (¬_; yes; no; ¬?)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Curves.SemigroupMembership (suc m′) d (s≤s z≤n) cop using (rep-unique)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above; view; zero-poly; degree; degree-unique; degree-cong; module Domain)
open DB.Decidable _≟_ using (degree-below; below-degree; degree-+; module Field)
open Field inverse using (integral)
open Domain integral using (degree-*)

private
  m : ℕ
  m = suc m′

  F : CommutativeRing _ _
  F = record { isCommutativeRing = isField }
  module F = CommutativeRing F
  module PR = CommutativeRing polyRing

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below public

open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)
open import Algebra.Properties.Monoid.Sum PR.+-monoid using (sum-init-last)
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.CommutativeMonoid.Sum PR.+-commutativeMonoid using (∑-distrib-+; ∑-comm)
open import Algebra.Properties.Semiring.Sum PR.semiring using (*-distribˡ-sum; *-distribʳ-sum)
import Curves.FinSumHom PR.+-monoid as SP
import Curves.FinSumHom F.+-monoid as SF
open SP.Into F.+-monoid using () renaming (sum-hom to sum-coeff)
open import Relation.Binary.Reasoning.Setoid PR.setoid

------------------------------------------------------------------------
-- The norm Nm v = Σ v_j(t^m) t^(jd) and its degree.

term : V → Fin m → P
term v j = sh (toℕ j * d) (σ (v j))

Nm : V → P
Nm v = sumP (term v)

Nm-cong : ∀ {u v} → u ≋ v → Nm u ≈ₚ Nm v
Nm-cong p = sumP-cong _ _ (λ j → sh-cong (toℕ j * d) (σ-cong (p j)))

Nm-+ : ∀ u v → Nm (u ⊞ v) ≈ₚ Nm u +ₚ Nm v
Nm-+ u v = PR.trans (sumP-cong _ (λ j → term u j +ₚ term v j)
    (λ j → PR.trans (sh-cong (toℕ j * d) (σ-+ (u j) (v j))) (sh-+ (toℕ j * d) (σ (u j)) (σ (v j)))))
  (∑-distrib-+ (term u) (term v))

Nm-scale : ∀ c v → Nm (c • v) ≈ₚ σ c *ₚ Nm v
Nm-scale c v = PR.trans (sumP-cong _ (λ j → σ c *ₚ term v j) step) (PR.sym (*-distribˡ-sum (σ c) (term v)))
  where
  step : ∀ j → term (c • v) j ≈ₚ σ c *ₚ term v j
  step j = begin
    sh k (σ (c *ₚ v j))     ≈⟨ sh-cong k (σ-* c (v j)) ⟩
    sh k (σ c *ₚ σ (v j))   ≈⟨ sh-cong k (PR.*-comm (σ c) (σ (v j))) ⟩
    sh k (σ (v j) *ₚ σ c)   ≈⟨ sh-* k (σ (v j)) (σ c) ⟨
    term v j *ₚ σ c         ≈⟨ PR.*-comm (term v j) (σ c) ⟩
    σ c *ₚ term v j         ∎
    where k = toℕ j * d

private
  -- Different j do not meet.
  apart : ∀ (j k : Fin m) a b → toℕ j * d + a * m ≡ toℕ k * d + b * m → k ≡ j
  apart j k a b q = toℕ-injective (P.sym (proj₁ (rep-unique {a} {b} {toℕ j} {toℕ k} (toℕ<n j) (toℕ<n k)
    (P.trans (NP.+-comm (a * m) _) (P.trans q (NP.+-comm _ (b * m)))))))

  term-split : ∀ v j t → coeff (term v j) t ≢ 𝟘 → Σ ℕ λ a → t ≡ toℕ j * d + a * m × coeff (term v j) t ≡ coeff (v j) a
  term-split v j t h with sh-split (toℕ j * d) (σ (v j)) t h
  ... | k , q , val with σ-support (v j) k (λ z → h (P.trans val z))
  ...   | a , r = a , P.trans q (P.cong (toℕ j * d +_) r) , P.trans val (P.trans (P.cong (coeff (σ (v j))) r) (σ-at (v j) a))

  coeff-Nm : ∀ v t → coeff (Nm v) t ≡ sumF (λ j → coeff (term v j) t)
  coeff-Nm v t = sum-coeff (λ p → coeff p t) refl (λ p q → coeff-+ p q t) (term v)

Nm-at : ∀ v j a → coeff (Nm v) (toℕ j * d + a * m) ≡ coeff (v j) a
Nm-at v j a = P.trans (coeff-Nm v t) (P.trans (single (λ k → coeff (term v k) t) j others)
  (P.trans (sh-coeff (toℕ j * d) (σ (v j)) (a * m)) (σ-at (v j) a)))
  where
  t = toℕ j * d + a * m
  single : ∀ {n} (g : Fin n → Fin (suc N)) c → (∀ k → k ≢ c → g k ≡ 𝟘) → sumF g ≡ g c
  single {suc n} g zero h = P.trans (P.cong (g zero ⊕_) (SF.sum-zero {n} {λ i → g (suc i)} (λ i → h (suc i) (λ ())))) (F.+-identityʳ _)
  single {suc n} g (suc c) h = P.trans (P.cong₂ _⊕_ (h zero (λ ())) (single (λ i → g (suc i)) c (λ k ne → h (suc k) (λ q → ne (suc-injective q))))) (F.+-identityˡ _)
  others : ∀ k → k ≢ j → coeff (term v k) t ≡ 𝟘
  others k ne with coeff (term v k) t ≟ 𝟘
  ... | yes z = z
  ... | no nz with term-split v k t nz
  ...   | b , q , _ = ⊥-elim (ne (apart j k a b q))

Nm-support : ∀ v t → coeff (Nm v) t ≢ 𝟘 → Σ (Fin m) λ j → Σ ℕ λ a → t ≡ toℕ j * d + a * m
Nm-support v t h with any? (λ j → ¬? (coeff (term v j) t ≟ 𝟘))
... | yes (j , nz) with term-split v j t nz
...   | a , q , _ = j , a , q
Nm-support v t h | no none = ⊥-elim (h (P.trans (coeff-Nm v t) (SF.sum-zero {m} {λ j → coeff (term v j) t} zs)))
  where
  zs : ∀ j → coeff (term v j) t ≡ 𝟘
  zs j with coeff (term v j) t ≟ 𝟘
  ... | yes z = z
  ... | no nz = ⊥-elim (none (j , nz))

Nm-reflects : ∀ v → Nm v ≈ₚ [] → v ≋ 0v
Nm-reflects v z j = coeffs λ a → P.trans (P.sym (Nm-at v j a)) (at z (toℕ j * d + a * m))

term-below : ∀ v j {k} → Below isField (Nm v) k → Below isField (term v j) k
term-below v j {k} B = below go
  where
  go : ∀ i → k ≤ i → coeff (term v j) i ≡ 𝟘
  go i le with coeff (term v j) i ≟ 𝟘
  ... | yes z = z
  ... | no nz with term-split v j i nz
  ...   | a , q , val = P.trans val (P.trans (P.sym (Nm-at v j a)) (vanish B _ (P.subst (k ≤_) q le)))

------------------------------------------------------------------------
-- Multiplication by y multiplies the leading term by t^d.

private
  σf : σ f ≈ₚ sh (m * d) (const 𝟙) +ₚ σ f₀
  σf = PR.trans (σ-+ (sh d (const 𝟙)) f₀) (PR.+-congʳ {σ f₀}
    (PR.trans (σ-shd d (const 𝟙)) (PR.trans (sh-cong (d * m) (σ-const 𝟙)) (PR.reflexive (P.cong (λ k → sh k (const 𝟙)) (NP.*-comm d m))))))

  σf₀-below : Below isField (σ f₀) (suc (m * (d ∸ 1)))
  σf₀-below = below go
    where
    go : ∀ i → suc (m * (d ∸ 1)) ≤ i → coeff (σ f₀) i ≡ 𝟘
    go i le with coeff (σ f₀) i ≟ 𝟘
    ... | yes z = z
    ... | no nz with σ-support f₀ i nz
    ...   | a , q = P.trans (P.cong (coeff (σ f₀)) q) (P.trans (σ-at f₀ a) (vanish f₀-below a d≤a))
      where
      d≤a : d ≤ a
      d≤a = NP.≮⇒≥ λ a<d → NP.<-irrefl refl (NP.<-≤-trans le (P.subst (_≤ m * (d ∸ 1)) (P.sym q)
              (NP.≤-trans (NP.*-monoˡ-≤ m (NP.∸-monoˡ-≤ 1 a<d)) (NP.≤-reflexive (NP.*-comm (d ∸ 1) m)))))

  last : Fin m
  last = fromℕ m′

  err : V → P
  err v = σ f₀ *ₚ σ (v last)

  Nm-mu : ∀ v → Nm (mu v) ≈ₚ sh d (Nm v) +ₚ err v
  Nm-mu v = begin
    σ (f *ₚ v last) +ₚ rest                  ≈⟨ PR.+-congʳ {rest} head ⟩
    (top +ₚ err v) +ₚ rest                   ≈⟨ PR.+-assoc top (err v) rest ⟩
    top +ₚ (err v +ₚ rest)                   ≈⟨ PR.+-congˡ {top} (PR.+-comm (err v) rest) ⟩
    top +ₚ (rest +ₚ err v)                   ≈⟨ PR.+-assoc top rest (err v) ⟨
    (top +ₚ rest) +ₚ err v                   ≈⟨ PR.+-congʳ {err v} shifted ⟨
    sh d (Nm v) +ₚ err v                     ∎
    where
    rest = sumP (λ j → term (mu v) (suc j))
    top = sh (m * d) (σ (v last))
    head : σ (f *ₚ v last) ≈ₚ top +ₚ err v
    head = begin
      σ (f *ₚ v last)                                   ≈⟨ σ-* f (v last) ⟩
      σ f *ₚ σ (v last)                                 ≈⟨ PR.*-congʳ σf ⟩
      (sh (m * d) (const 𝟙) +ₚ σ f₀) *ₚ σ (v last)     ≈⟨ PR.distribʳ (σ (v last)) (sh (m * d) (const 𝟙)) (σ f₀) ⟩
      sh (m * d) (const 𝟙) *ₚ σ (v last) +ₚ err v      ≈⟨ PR.+-congʳ {err v} (PR.trans (sh-* (m * d) (const 𝟙) (σ (v last))) (sh-cong (m * d) (*-identityˡ (σ (v last))))) ⟩
      top +ₚ err v                                      ∎
    sum-last : ∀ {n} (g : Fin (suc n) → P) → sumP g ≈ₚ g (fromℕ n) +ₚ sumP (λ j → g (inject₁ j))
    sum-last {n} g = PR.trans (sum-init-last g) (PR.+-comm (sumP (λ j → g (inject₁ j))) (g (fromℕ n)))
    shifted : sh d (Nm v) ≈ₚ top +ₚ rest
    shifted = PR.trans (sh-sum d (term v)) (PR.trans (sum-last (λ j → sh d (term v j))) (PR.+-cong at-last (sumP-cong _ _ at-rest)))
      where
      at-last : sh d (term v last) ≈ₚ top
      at-last = PR.reflexive (P.trans (sh-sh d (toℕ last * d) (σ (v last))) (P.cong (λ k → sh (d + k * d) (σ (v last))) (toℕ-fromℕ m′)))
      at-rest : ∀ j → sh d (term v (inject₁ j)) ≈ₚ term (mu v) (suc j)
      at-rest j = PR.reflexive (P.trans (sh-sh d (toℕ (inject₁ j) * d) (σ (v (inject₁ j))))
        (P.cong (λ k → sh (d + k * d) (σ (v (inject₁ j)))) (toℕ-inject₁ j)))

  err-below : ∀ v k → Below isField (Nm v) (suc k) → Below isField (err v) (d + k)
  err-below v k B with m′ * d NP.≤? suc k
  ... | yes le = below-mono bound (below-* σf₀-below low)
    where
    low : Below isField (σ (v last)) (suc k ∸ m′ * d)
    low = P.subst (λ n → Below isField (σ (v last)) (suc k ∸ n * d)) (toℕ-fromℕ m′) (sh-bounded (toℕ last * d) (term-below v last B))
    bound : m * (d ∸ 1) + (suc k ∸ m′ * d) ≤ d + k
    bound = weight-bound d d>0 le
      where
      weight-bound : ∀ d → 0 < d → m′ * d ≤ suc k → m * (d ∸ 1) + (suc k ∸ m′ * d) ≤ d + k
      weight-bound (suc d₁) _ le = NP.≤-trans (NP.+-monoˡ-≤ (suc k ∸ a) (NP.+-monoʳ-≤ d₁ (NP.*-monoʳ-≤ m′ (NP.n≤1+n d₁))))
        (NP.≤-reflexive (P.trans (NP.+-assoc d₁ a (suc k ∸ a)) (P.trans (P.cong (d₁ +_) (NP.m+[n∸m]≡n le)) (NP.+-suc d₁ k))))
        where a = m′ * suc d₁
  ... | no ¬le = below-cong (PR.sym (PR.trans (PR.*-congˡ {σ f₀} zero-last) (PR.zeroʳ (σ f₀)))) (below λ i _ → refl)
    where
    zero-last : σ (v last) ≈ₚ []
    zero-last = coeffs λ i → P.trans (P.sym (sh-coeff (toℕ last * d) (σ (v last)) i))
      (vanish (term-below v last B) _ (NP.≤-trans (NP.<⇒≤ (NP.≰⇒> ¬le)) (NP.≤-trans (NP.≤-reflexive (P.cong (_* d) (P.sym (toℕ-fromℕ m′)))) (NP.m≤m+n _ i))))

-- Nm(y^j v) = t^(jd) Nm v + lower terms.
Nm-mu^ : ∀ v k → Below isField (Nm v) (suc k) → ∀ j →
  Σ P λ r → Nm (mu^ j v) ≈ₚ sh (j * d) (Nm v) +ₚ r × Below isField r (j * d + k)
Nm-mu^ v k B zero = [] , PR.sym (PR.+-identityʳ (Nm v)) , (below λ i _ → refl)
Nm-mu^ v k B (suc j) with Nm-mu^ v k B j
... | r , eq , low = sh d r +ₚ err (mu^ j v) , eq′ , low′
  where
  u = mu^ j v
  Bu : Below isField (Nm u) (suc (j * d + k))
  Bu = below-cong (PR.sym eq) (below-+ (P.subst (Below isField (sh (j * d) (Nm v))) (NP.+-suc (j * d) k) (sh-below (j * d) B))
                                       (below-mono (NP.n≤1+n _) low))
  eq′ : Nm (mu u) ≈ₚ sh (d + j * d) (Nm v) +ₚ (sh d r +ₚ err u)
  eq′ = begin
    Nm (mu u)                                       ≈⟨ Nm-mu u ⟩
    sh d (Nm u) +ₚ err u                            ≈⟨ PR.+-congʳ {err u} (PR.trans (sh-cong d eq) (sh-+ d (sh (j * d) (Nm v)) r)) ⟩
    (sh d (sh (j * d) (Nm v)) +ₚ sh d r) +ₚ err u   ≈⟨ PR.+-assoc (sh d (sh (j * d) (Nm v))) (sh d r) (err u) ⟩
    sh d (sh (j * d) (Nm v)) +ₚ (sh d r +ₚ err u)   ≡⟨ P.cong (_+ₚ (sh d r +ₚ err u)) (sh-sh d (j * d) (Nm v)) ⟩
    sh (d + j * d) (Nm v) +ₚ (sh d r +ₚ err u)      ∎
  low′ : Below isField (sh d r +ₚ err u) (d + j * d + k)
  low′ = P.subst (Below isField (sh d r +ₚ err u)) (P.sym (NP.+-assoc d (j * d) k)) (below-+ (sh-below d low) (err-below u (j * d + k) Bu))

-- Nm(a·b) = Nm a · Nm b + lower terms.
Nm-act : ∀ a b n k → Below isField (Nm a) (suc n) → Below isField (Nm b) (suc k) →
  Σ P λ r → Nm (act a b) ≈ₚ Nm a *ₚ Nm b +ₚ r × Below isField r (n + k)
Nm-act a b n k Ba Bb = sumP rest , equation , sum-below rest low
  where
  powers = λ j → Nm-mu^ b k Bb (toℕ j)
  r = λ j → proj₁ (powers j)
  rest = λ j → σ (a j) *ₚ r j
  sum-below : ∀ {l} (g : Fin l → P) → (∀ i → Below isField (g i) (n + k)) → Below isField (sumP g) (n + k)
  sum-below {zero} g h = below λ i _ → refl
  sum-below {suc l} g h = below-+ (h zero) (sum-below (λ i → g (suc i)) (λ i → h (suc i)))
  part : ∀ j → Nm (a j • mu^ (toℕ j) b) ≈ₚ term a j *ₚ Nm b +ₚ rest j
  part j = begin
    Nm (a j • mu^ (toℕ j) b)                        ≈⟨ Nm-scale (a j) (mu^ (toℕ j) b) ⟩
    σ (a j) *ₚ Nm (mu^ (toℕ j) b)                   ≈⟨ PR.*-congˡ {σ (a j)} (proj₁ (proj₂ (powers j))) ⟩
    σ (a j) *ₚ (sh J (Nm b) +ₚ r j)                 ≈⟨ PR.distribˡ (σ (a j)) (sh J (Nm b)) (r j) ⟩
    σ (a j) *ₚ sh J (Nm b) +ₚ rest j                ≈⟨ PR.+-congʳ {rest j} move ⟩
    term a j *ₚ Nm b +ₚ rest j                      ∎
    where
    J = toℕ j * d
    move : σ (a j) *ₚ sh J (Nm b) ≈ₚ sh J (σ (a j)) *ₚ Nm b
    move = begin
      σ (a j) *ₚ sh J (Nm b)   ≈⟨ PR.*-comm (σ (a j)) (sh J (Nm b)) ⟩
      sh J (Nm b) *ₚ σ (a j)   ≈⟨ sh-* J (Nm b) (σ (a j)) ⟩
      sh J (Nm b *ₚ σ (a j))   ≈⟨ sh-cong J (PR.*-comm (Nm b) (σ (a j))) ⟩
      sh J (σ (a j) *ₚ Nm b)   ≈⟨ sh-* J (σ (a j)) (Nm b) ⟨
      sh J (σ (a j)) *ₚ Nm b   ∎
  total : ∀ {l} (g : Fin l → V) → Nm (Σv g) ≈ₚ sumP (λ i → Nm (g i))
  total {zero} g = sumP-zero (term 0v) (λ j → sh-[] (toℕ j * d))
  total {suc l} g = PR.trans (Nm-+ (g zero) (Σv (λ i → g (suc i)))) (PR.+-congˡ {Nm (g zero)} (total (λ i → g (suc i))))
  equation : Nm (act a b) ≈ₚ Nm a *ₚ Nm b +ₚ sumP rest
  equation = PR.trans (total (λ j → a j • mu^ (toℕ j) b)) (PR.trans (sumP-cong _ (λ j → term a j *ₚ Nm b +ₚ rest j) part)
    (PR.trans (∑-distrib-+ (λ j → term a j *ₚ Nm b) rest) (PR.+-congʳ {sumP rest} (PR.sym (*-distribʳ-sum (Nm b) (term a))))))
  low : ∀ j → Below isField (rest j) (n + k)
  low j with toℕ j * d NP.≤? n
  ... | yes le = below-mono (NP.≤-reflexive (P.trans (P.sym (NP.+-assoc (n ∸ J) J k)) (P.cong (_+ k) (NP.m∸n+n≡m le))))
          (below-* (P.subst (Below isField (σ (a j))) (NP.+-∸-assoc 1 le) (sh-bounded J (term-below a j Ba))) (proj₂ (proj₂ (powers j))))
    where J = toℕ j * d
  ... | no ¬le = below-cong (PR.sym (zero-* {σ (a j)} (r j) zero-a)) (below λ i _ → refl)
    where
    zero-a : σ (a j) ≈ₚ []
    zero-a = coeffs λ i → P.trans (P.sym (sh-coeff (toℕ j * d) (σ (a j)) i))
      (vanish (term-below a j Ba) _ (NP.≤-trans (NP.≰⇒> ¬le) (NP.m≤m+n _ i)))

------------------------------------------------------------------------
-- The pole order.

ν : V → ℕ
ν v with view (Nm v)
... | zero-poly _ = 0
... | degree n _ _ = n

ν-degree : ∀ v {n} → Degree (Nm v) n → ν v ≡ n
ν-degree v D with view (Nm v)
... | zero-poly z = ⊥-elim (leading D (at z _))
... | degree k E _ = degree-unique E D

Nm-degree : ∀ v → ¬ (v ≋ 0v) → Degree (Nm v) (ν v)
Nm-degree v v≉0 with view (Nm v)
... | zero-poly z = ⊥-elim (v≉0 (Nm-reflects v z))
... | degree n E _ = E

ν-cong : ∀ {a b} → a ≋ b → ν a ≡ ν b
ν-cong {a} {b} q with view (Nm b)
... | degree n E _ = ν-degree a (degree-cong (PR.sym (Nm-cong q)) E)
... | zero-poly z with view (Nm a)
...   | zero-poly _ = refl
...   | degree n E _ = ⊥-elim (leading E (P.trans (at (Nm-cong q) n) (at z n)))

private
  nonzero : ∀ v {n} → Degree (Nm v) n → ¬ (v ≋ 0v)
  nonzero v D q = leading D (at (PR.trans (Nm-cong q) (sumP-zero (term 0v) (λ j → sh-[] (toℕ j * d)))) _)

  deg-product : ∀ {s p q : P} {m n} → (Σ P λ r → s ≈ₚ p *ₚ q +ₚ r × Below isField r (m + n)) →
    Degree p m → Degree q n → Degree s (m + n)
  deg-product (r , eq , low) D E = degree-cong (PR.sym eq) (degree-+ (degree-* D E) low)

  product : ∀ a b → ¬ (a ≋ 0v) → ¬ (b ≋ 0v) → Degree (Nm (act a b)) (ν a + ν b)
  product a b a≉0 b≉0 = deg-product {Nm (act a b)} {Nm a} {Nm b} {ν a} {ν b}
    (Nm-act a b (ν a) (ν b) (degree-below (Nm-degree a a≉0)) (degree-below (Nm-degree b b≉0)))
    (Nm-degree a a≉0) (Nm-degree b b≉0)

valuation : Valuation R
valuation = record
  { ν = ν
  ; ν-cong = ν-cong
  ; *-nonzero = λ {a} {b} a≉0 b≉0 → nonzero (act a b) (product a b a≉0 b≉0)
  ; ν-* = λ {a} {b} a≉0 b≉0 → ν-degree (act a b) (product a b a≉0 b≉0)
  ; +-strict = λ {a} {b} a≉0 b≉0 lt → strict a b a≉0 b≉0 lt
  }
  where
  strict : ∀ a b → ¬ (a ≋ 0v) → ¬ (b ≋ 0v) → ν a < ν b → ¬ (a ⊞ b ≋ 0v) × ν (a ⊞ b) ≡ ν b
  strict a b a≉0 b≉0 lt = nonzero (a ⊞ b) D , ν-degree (a ⊞ b) D
    where
    D : Degree (Nm (a ⊞ b)) (ν b)
    D = degree-cong (PR.sym (PR.trans (Nm-+ a b) (PR.+-comm (Nm a) (Nm b))))
          (degree-+ (Nm-degree b b≉0) (below-mono lt (degree-below (Nm-degree a a≉0))))

-- ν v = max over j with v_j ≠ 0 of (j·d + m·deg v_j): every monomial is below ν, and one attains it.
ν-monomial : ∀ v j a → coeff (v j) a ≢ 𝟘 → toℕ j * d + a * m ≤ ν v
ν-monomial v j a h = NP.≮⇒≥ λ lt → nz (above D _ lt)
  where
  nz : coeff (Nm v) (toℕ j * d + a * m) ≢ 𝟘
  nz z = h (P.trans (P.sym (Nm-at v j a)) z)
  D = Nm-degree v (λ q → h (at (q j) a))

ν-attained : ∀ v → ¬ (v ≋ 0v) → Σ (Fin m) λ j → Σ ℕ λ a → coeff (v j) a ≢ 𝟘 × ν v ≡ toℕ j * d + a * m
ν-attained v v≉0 with Nm-degree v v≉0
... | D with Nm-support v (ν v) (leading D)
...   | j , a , q = j , a , (λ z → leading D (P.trans (P.cong (coeff (Nm v)) q) (P.trans (Nm-at v j a) z))) , q
