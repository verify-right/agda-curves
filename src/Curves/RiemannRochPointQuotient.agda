{-# OPTIONS --safe --without-K #-}
-- Evaluation at distinct rational points as a `QuotientData`, and the weak Riemann–Roch formula for them.
--
-- Setting: P_1, …, P_n distinct rational affine points of y^m = f(x) (`Curves.RiemannRochExact.Distinct`
-- condition, stated here as `Distinct`), φ(h) = (h(P_1), …, h(P_n)) : A → F^n, and u ∈ F[x] with u(x_a) = 0 for
-- every point.  Then φ vanishes on u·A, and φ is onto because the interpolants e_a with e_a(P_b) = δ_ab
-- (`Curves.PoleSpaceDimensionZeros.Interpolation`) span F^n.
--
-- Results.
--   `points`         the `QuotientData u` above, C = n.  Its kernel dimension is `Curves.RiemannRochPoints.ℓ`
--                    by definition (`ℓ-same`).
--   `vanishing xs`   ∏_a (x − x_a), monic of degree n, zero at every x_a (repeated x-values allowed).
--   `Coprime-case.ℓ-exact`   gcd(m, d) = 1, u of degree e ≥ 1 vanishing at all x_a, and t + 1 ≥ m·e + 2g:
--                    ℓ(t∞ − E) + n + g = t + 1.  With u = ∏ over the distinct x-values, e ≤ n.
--   `Coprime-case.ℓ-exact-product`   the case u = `vanishing`, e = n ≥ 1: t + 1 ≥ m·n + 2g suffices.
-- `Curves.RiemannRochExact` proves the same equality for t ≥ max((m − 1)·d, n·(m + d)); since
-- m·n + 2g − 1 = m·(n − 1) + (m − 1)·d, the threshold here is smaller by (n − 1)·d.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 1.5.17.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.RiemannRochPointQuotient {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticPoint isField inverse nontrivial m′ d d>0 f₀ f₀-below using (module Eval)
open import Curves.RiemannRochPoints isField inverse nontrivial m′ d d>0 f₀ f₀-below using (Point; evP; ev-combo)
import Curves.RiemannRochPoints isField inverse nontrivial m′ d d>0 f₀ f₀-below as Pts
open import Curves.PoleSpaceDimensionZeros isField inverse nontrivial m′ d d>0 f₀ f₀-below using (combo; δ; pick)
import Curves.PoleSpaceDimensionZeros isField inverse nontrivial m′ d d>0 f₀ f₀-below as Z
open import Curves.RiemannRochQuotient isField inverse nontrivial m′ d d>0 f₀ f₀-below using (QuotientData; module Quotient)
import Curves.RiemannRochWeak isField inverse nontrivial m′ d d>0 f₀ f₀-below as Weak
open import Algebra.Polynomial.Base isField using (const; eval; eval-*; eval-const; _*ₚ_; coeff)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at)
open import Algebra.Polynomial.Roots isField _≟_ using (lin; eval-lin)
open import Algebra.Polynomial.MultiplicityBound isField _≟_ nontrivial using (lin-degree; degree-monic)

private
  m : ℕ
  m = suc m′
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  F′ = Fin (suc N)

open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
import Curves.FinSumHom Fd.+-monoid as SF

-- ∏_a (x − x_a).
vanishing : ∀ {n} → (Fin n → F′) → P
vanishing {zero} xs = const 𝟙
vanishing {suc n} xs = lin (xs zero) *ₚ vanishing (λ a → xs (suc a))

vanishing-degree : ∀ {n} (xs : Fin n → F′) → Degree (vanishing xs) n × (coeff (vanishing xs) n ≡ 𝟙)
vanishing-degree {zero} xs = degree-at nontrivial (λ { (suc k) _ → P.refl }) , P.refl
vanishing-degree {suc n} xs =
  let D , one = vanishing-degree (λ a → xs (suc a))
      DP , eqc = degree-monic (lin (xs zero)) D (proj₁ (lin-degree (xs zero))) (proj₂ (lin-degree (xs zero)))
  in DP , P.trans eqc one

vanishing-zero : ∀ {n} (xs : Fin n → F′) a → eval (vanishing xs) (xs a) ≡ 𝟘
vanishing-zero {suc n} xs zero = P.trans (eval-* (lin (xs zero)) rest (xs zero))
  (P.trans (P.cong (_⊗ eval rest (xs zero)) (P.trans (eval-lin (xs zero) (xs zero)) (Fd.-‿inverseʳ (xs zero))))
    (Fd.zeroˡ (eval rest (xs zero))))
  where rest = vanishing (λ b → xs (suc b))
vanishing-zero {suc n} xs (suc a) = P.trans (eval-* (lin (xs zero)) rest (xs (suc a)))
  (P.trans (P.cong (eval (lin (xs zero)) (xs (suc a)) ⊗_) (vanishing-zero (λ b → xs (suc b)) a))
    (Fd.zeroʳ (eval (lin (xs zero)) (xs (suc a)))))
  where rest = vanishing (λ b → xs (suc b))

Distinct : ∀ {n} → (Fin n → Point) → Set
Distinct Q = ∀ a b → proj₁ (Q a) ≡ proj₁ (Q b) → a ≡ b

xs : ∀ {n} → (Fin n → Point) → Fin n → F′
xs Q a = proj₁ (proj₁ (Q a))

module _ {n} (Q : Fin n → Point) (dist : Distinct Q) where
  open Z.Interpolation (λ a → proj₁ (Q a)) (λ a → proj₂ (Q a)) dist using (interp; interp-self; interp-other)

  private
    ev-interp : ∀ k b → evP (Q b) (interp k) ≡ δ k b
    ev-interp k b with b ≟ k
    ... | yes P.refl = interp-self k
    ... | no ne = interp-other k b (λ e → ne (P.sym e))

  points : ∀ u → (∀ a → eval u (xs Q a) ≡ 𝟘) → QuotientData u
  points u u-zero = record
    { C = n
    ; φ = λ v a → evP (Q a) v
    ; cong = λ e a → Eval.ev-cong _ _ (proj₂ (Q a)) e
    ; additive = λ v w a → Eval.ev-+ _ _ (proj₂ (Q a)) v w
    ; scale = λ c v a → P.trans (Eval.ev-scale _ _ (proj₂ (Q a)) (const c) v) (P.cong (_⊗ evP (Q a) v) (eval-const c (xs Q a)))
    ; ideal = λ q a → P.trans (Eval.ev-scale _ _ (proj₂ (Q a)) u q) (P.trans (P.cong (_⊗ evP (Q a) q) (u-zero a)) (Fd.zeroˡ _))
    ; onto = λ z → combo z interp , λ b → P.trans (ev-combo (Q b) z interp)
        (P.trans (SF.sum-cong (λ k → P.cong (z k ⊗_) (ev-interp k b))) (pick z b))
    }

  ℓ-same : ∀ u (u-zero : ∀ a → eval u (xs Q a) ≡ 𝟘) t → Quotient.ℓ (points u u-zero) t ≡ Pts.ℓ Q t
  ℓ-same u u-zero t = P.refl

  module Coprime-case (cop : Coprime m d) where
    open import Curves.PoleSpaceGenus m d 1 m d (ℕ.s≤s ℕ.z≤n) d>0 (ℕ.s≤s ℕ.z≤n)
      (P.sym (NP.*-identityˡ m)) (P.sym (NP.*-identityˡ d)) cop using (g)

    ℓ-exact : ∀ u {e′} → Degree u (suc e′) → (u-zero : ∀ a → eval u (xs Q a) ≡ 𝟘) →
              ∀ t → m * suc e′ + (g + g) ≤ suc t → Pts.ℓ Q t + n + g ≡ suc t
    ℓ-exact u D u-zero = Weak.Coprime-case.ℓ-exact D (points u u-zero) cop

    ℓ-exact-product : ∀ {n′} → n ≡ suc n′ → ∀ t → m * n + (g + g) ≤ suc t → Pts.ℓ Q t + n + g ≡ suc t
    ℓ-exact-product P.refl = ℓ-exact (vanishing (xs Q)) (proj₁ (vanishing-degree (xs Q))) (vanishing-zero (xs Q))
