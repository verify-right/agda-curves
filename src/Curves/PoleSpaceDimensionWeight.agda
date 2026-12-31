{-# OPTIONS --safe --without-K #-}
-- Weighted pole spaces Vₜ of y^m = f(x) by coordinates, for any m > 0 and d > 0, and their product rule.
--
-- In the ring R = F[x]^m of `Curves.SuperellipticRing`, v = Σ_j v_j y^j lies in Vₜ when every term has weight ≤ t:
--     deg(σ v_j) + j·d ≤ t,   σ : x ↦ t^m,      i.e. m·deg v_j + j·d ≤ t   (`In t v`).
-- This is the span of the monomials xⁱyʲ (j < m, m·i + j·d ≤ t) counted in `Curves.PoleSpaceDimensionCount`.
-- Unlike the pole order of `Curves.TwoMapSuperelliptic`, the condition is imposed term by term, so different
-- terms of equal weight (possible when gcd(m, d) > 1) never cancel in the bound.
--
-- Results.
--   `In-mono`, `In-0`, `In-⊞`, `In-Σv`   Vₜ is an increasing family of subgroups closed under finite sums.
--   `In-mu`    y·Vₜ ⊆ V_{t+d}  (y^m = f and deg σ f = m·d).
--   `In-act`   V_a·V_b ⊆ V_{a+b}.
-- Proof of `In-act`: a·v = Σ_j a_j·(y^j v), and a weight estimate for each shifted product (`prod`).
-- Reference: weighted degree of C_{ab} curves, S. Miura (1993); R. Matsumoto, "The C_ab curve" (1998).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.PoleSpaceDimensionWeight {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (vanish; below; below-+; below-*; below-mono; below-cong; below-zero)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; _+_; _*_; _∸_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Data.Fin.Base as Fin
open import Data.Fin.Base using (toℕ; fromℕ; inject₁)
open import Data.Fin.Properties using (toℕ-fromℕ; toℕ-inject₁)
open import Data.List.Base using ([]; _∷_)
import Relation.Binary.PropositionalEquality as P

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing

open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)

------------------------------------------------------------------------
-- The weight condition.

wterm : V → Fin m → P
wterm v j = sh (toℕ j * d) (σ (v j))

In : ℕ → V → Set
In t v = ∀ j → Below isField (wterm v j) (suc t)

-- deg σ p ≤ k·m when deg p ≤ k.
σ-below : ∀ p k → Below isField p (suc k) → Below isField (σ p) (suc (k * m))
σ-below [] k B = below λ i _ → P.refl
σ-below (a ∷ p) zero B = below-+ {const a} {sh m (σ p)} {1} (below λ { (suc i) _ → P.refl })
  (below-cong (PR.sym (PR.trans (sh-cong m (σ-cong {p} (below-zero {p} (below λ i le → vanish B (suc i) (s≤s le))))) (sh-[] m)))
    (below λ i _ → P.refl))
σ-below (a ∷ p) (suc k) B = below-+ {const a} {sh m (σ p)} {suc (suc k * m)} (below-mono (s≤s z≤n) (below λ { (suc i) _ → P.refl }))
  (P.subst (Below isField (sh m (σ p))) (NP.+-suc m (k * m))
    (sh-below m (σ-below p k (below λ i le → vanish B (suc i) (s≤s le)))))


private
  σ-zero : ∀ {p} → p ≈ₚ [] → σ p ≈ₚ []
  σ-zero z = σ-cong z

  below-[] : ∀ {p} k → p ≈ₚ [] → Below isField p k
  below-[] k z = below-cong (PR.sym z) (below λ i _ → P.refl)

  σf-below : Below isField (σ f) (suc (m * d))
  σf-below = below-cong (PR.sym (σ-+ (sh d (const 𝟙)) f₀)) (below-+ lead tail₀)
    where
    lead : Below isField (σ (sh d (const 𝟙))) (suc (m * d))
    lead = below-cong (PR.sym (PR.trans (σ-shd d (const 𝟙)) (sh-cong (d * m) (σ-const 𝟙))))
      (P.subst (Below isField (sh (d * m) (const 𝟙))) (P.trans (NP.+-comm (d * m) 1) (P.cong suc (NP.*-comm d m)))
        (sh-below (d * m) (below λ { (suc i) _ → P.refl })))
    d′ = ℕ.pred d
    sd : suc d′ ≡ d
    sd = NP.suc-pred d {{ℕ.>-nonZero d>0}}
    tail₀ : Below isField (σ f₀) (suc (m * d))
    tail₀ = below-mono (s≤s (NP.≤-trans (NP.*-monoˡ-≤ m (NP.≤-trans (NP.n≤1+n d′) (NP.≤-reflexive sd)))
                                         (NP.≤-reflexive (NP.*-comm d m))))
              (σ-below f₀ d′ (P.subst (Below isField f₀) (P.sym sd) f₀-below))

  arith : ∀ a b n → (a + suc (b + n)) ∸ n ≡ suc (a + b)
  arith a b n = P.trans (P.cong (_∸ n) (ring₁ a b n)) (NP.m+n∸n≡m (suc (a + b)) n)
    where
    ring₁ : ∀ a b n → a + suc (b + n) ≡ suc (a + b) + n
    ring₁ = solve-∀

  -- The weight of a shifted product.
  prod : ∀ n k {p q a b} → Below isField (sh n p) (suc a) → Below isField (sh k q) (suc (b + n)) →
         Below isField (sh k (p *ₚ q)) (suc (a + b))
  prod n k {p} {q} {a} {b} B₁ B₂ = P.subst (Below isField (sh k (p *ₚ q))) (arith a b n)
    (sh-bounded n (below-cong eq (below-* B₁ B₂)))
    where
    eq : sh n p *ₚ sh k q ≈ₚ sh n (sh k (p *ₚ q))
    eq = PR.trans (sh-* n p (sh k q)) (sh-cong n (PR.trans (PR.*-comm p (sh k q))
           (PR.trans (sh-* k q p) (sh-cong k (PR.*-comm q p)))))

  σ-sum : ∀ {n} (g : Fin n → P) → σ (sumP g) ≈ₚ sumP (λ i → σ (g i))
  σ-sum {zero} g = PR.refl
  σ-sum {suc n} g = PR.trans (σ-+ (g Fin.zero) _) (PR.+-congˡ (σ-sum (λ i → g (Fin.suc i))))

  below-sum : ∀ {n} (g : Fin n → P) k → (∀ i → Below isField (g i) k) → Below isField (sumP g) k
  below-sum {zero} g k _ = below λ i _ → P.refl
  below-sum {suc n} g k B = below-+ (B Fin.zero) (below-sum (λ i → g (Fin.suc i)) k (λ i → B (Fin.suc i)))

------------------------------------------------------------------------
-- Closure properties.

In-mono : ∀ {s t v} → s ≤ t → In s v → In t v
In-mono le B j = below-mono (s≤s le) (B j)

In-0 : ∀ t → In t 0v
In-0 t j = below-[] (suc t) (sh-[] (toℕ j * d))

In-⊞ : ∀ {t a b} → In t a → In t b → In t (a ⊞ b)
In-⊞ {t} {a} {b} A B j = below-cong (PR.sym (PR.trans (sh-cong (toℕ j * d) (σ-+ (a j) (b j))) (sh-+ (toℕ j * d) (σ (a j)) (σ (b j))))) (below-+ (A j) (B j))

In-Σv : ∀ {n t} (g : Fin n → V) → (∀ i → In t (g i)) → In t (Σv g)
In-Σv {n} {t} g B j = below-cong (PR.sym (PR.trans (sh-cong _ (σ-sum (λ i → g i j))) (sh-sum (toℕ j * d) (λ i → σ (g i j)))))
  (below-sum (λ i → wterm (g i) j) (suc t) (λ i → B i j))

In-mu : ∀ {t v} → In t v → In (t + d) (mu v)
In-mu {t} {v} B Fin.zero = below-cong (PR.sym (σ-* f (v (fromℕ m′))))
  (P.subst (Below isField (σ f *ₚ σ (v (fromℕ m′)))) ar
    (sh-bounded (m′ * d) (prod 0 (m′ * d) {a = m * d} {b = t} σf-below
      (P.subst (λ w → Below isField (sh (m′ * d) (σ (v (fromℕ m′)))) (suc w)) (P.sym (NP.+-identityʳ t))
        (P.subst (λ i → Below isField (sh (i * d) (σ (v (fromℕ m′)))) (suc t)) (toℕ-fromℕ m′) (B (fromℕ m′)))))))
  where
  ar : suc (m * d + t) ∸ m′ * d ≡ suc (t + d)
  ar = P.trans (P.cong (_∸ m′ * d) (ring₂ d m′ t)) (NP.m+n∸n≡m (suc (t + d)) (m′ * d))
    where
    ring₂ : ∀ d m′ t → suc (d + m′ * d + t) ≡ suc (t + d) + m′ * d
    ring₂ = solve-∀
In-mu {t} {v} B (Fin.suc j) = P.subst (Below isField (sh (suc (toℕ j) * d) (σ (v (inject₁ j))))) (P.trans (NP.+-suc d t) (P.cong suc (NP.+-comm d t)))
  (P.subst (λ w → Below isField w (d + suc t)) (sh-sh d (toℕ j * d) (σ (v (inject₁ j))))
    (P.subst (λ w → Below isField w (d + suc t)) P.refl
      (sh-below d (P.subst (λ i → Below isField (sh (i * d) (σ (v (inject₁ j)))) (suc t)) (toℕ-inject₁ j) (B (inject₁ j))))))

In-mu^ : ∀ {t v} n → In t v → In (t + n * d) (mu^ n v)
In-mu^ {t} {v} zero B = In-mono {t} {t + 0} {v} (NP.m≤m+n t 0) B
In-mu^ {t} {v} (suc n) B = P.subst (λ w → In w (mu^ (suc n) v)) (P.trans (NP.+-assoc t (n * d) d) (P.cong (t +_) (NP.+-comm (n * d) d)))
  (In-mu {t + n * d} {mu^ n v} (In-mu^ {t} {v} n B))

In-act : ∀ {a b u v} → In a u → In b v → In (a + b) (act u v)
In-act {a} {b} {u} {v} A B = In-Σv (λ j → u j • mu^ (toℕ j) v) term
  where
  term : ∀ j → In (a + b) (u j • mu^ (toℕ j) v)
  term j j′ = below-cong (PR.sym (sh-cong (toℕ j′ * d) (σ-* (u j) (mu^ (toℕ j) v j′))))
    (prod (toℕ j * d) (toℕ j′ * d) (A j) (In-mu^ (toℕ j) B j′))
