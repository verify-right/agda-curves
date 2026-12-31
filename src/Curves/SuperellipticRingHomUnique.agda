{-# OPTIONS --safe --without-K #-}
-- Uniqueness in the universal property of the coordinate ring R = F[x][y]/(y^m − f) (`Curves.SuperellipticRing`).
--
-- Statement (`ring-hom-unique`). Let A be a commutative ring and let ρ, ρ′ : R → A be ring homomorphisms.
-- If ρ and ρ′ agree on the constants F[x] (the elements c·1 = `c • 1v`, c ∈ F[x]) and on y (`mu 1v`), then ρ = ρ′.
-- So a ring map out of R is determined by its restriction to F[x] and the image of y.
-- The existence part is `Curves.SuperellipticAlgebraMap.Map.ψ-hom`, which gives ψ(v) = Σ_j φ(v_j)·Y^j.
--
-- Proof. Two facts about R = F[x]^m, where the product is `act` (multiplication by a polynomial in y):
-- (1) Multiplication by y is `mu`: mu w = act (mu 1) w. Both sides are F[x]-linear maps that commute with mu
--     and agree on 1, so they are equal (`Curves.SuperellipticRing.determined`).
-- (2) Multiplication by a constant c·1 is scalar multiplication: act (c·1) w = c·w, by the same argument.
-- Expansion: v = Σ_j v_j·μ^j(1) (`expand`), so by (2) v = Σ_j (v_j·1)·μ^j(1) in R.
-- A ring map ρ sends this to ρ(v) = Σ_j ρ(v_j·1)·ρ(μ^j 1). Induction with (1) shows ρ(μ^j 1) = ρ′(μ^j 1)
-- when ρ(μ 1) = ρ′(μ 1), and ρ(v_j·1) = ρ′(v_j·1) by hypothesis.
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1 (universal property of polynomial rings) and
-- Chapter II, §1 (quotients). The module-level argument is the one used for `Curves.SuperellipticAlgebraMap`.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_)
import Data.Nat.Base as ℕ
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)

module Curves.SuperellipticRingHomUnique {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; inject₁)
open import Relation.Binary.PropositionalEquality as P using (refl)

private
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R

open PR using (_≈_; _*_; _+_)

------------------------------------------------------------------------
-- Linearity of μ and of scalar multiplication. (Local copies: the lemmas of `Curves.SuperellipticRing`
-- that are proved inside it are private.)

private
  swap : ∀ x y z → x * (y * z) ≈ y * (x * z)
  swap x y z = PR.trans (PR.sym (PR.*-assoc x y z)) (PR.trans (PR.*-congʳ (PR.*-comm x y)) (PR.*-assoc y x z))

  mu-cong : ∀ {u v} → u ≋ v → mu u ≋ mu v
  mu-cong e zero = PR.*-congˡ {f} (e (fromℕ m′))
  mu-cong e (suc j) = e (inject₁ j)

  mu-add : ∀ u v → mu (u ⊞ v) ≋ (mu u ⊞ mu v)
  mu-add u v zero = PR.distribˡ f (u (fromℕ m′)) (v (fromℕ m′))
  mu-add u v (suc j) = PR.refl

  mu-scale : ∀ c v → mu (c • v) ≋ (c • mu v)
  mu-scale c v zero = swap f c (v (fromℕ m′))
  mu-scale c v (suc j) = PR.refl

  mu-linear : Linear mu
  mu-linear = record { cong = mu-cong ; add = mu-add ; scale = mu-scale }

  scalar-linear : ∀ c → Linear (c •_)
  scalar-linear c = record
    { cong = λ e j → PR.*-congˡ {c} (e j)
    ; add = λ u v j → PR.distribˡ c (u j) (v j)
    ; scale = λ c′ v j → swap c c′ (v j) }

------------------------------------------------------------------------
-- Multiplication by y and by constants in R.

-- Multiplication by y is μ: both sides are linear, commute with μ and agree on 1.
mu-act : ∀ w → mu w ≋ act (mu 1v) w
mu-act = determined {S = mu} mu-linear (act-linear (mu 1v))
  (λ _ j → PR.refl) (λ v → act-mu (mu 1v) v) (λ j → PR.sym (act-one (mu 1v) j))

-- Multiplication by a constant c·1 is scalar multiplication.
scalar-act : ∀ c w → act (c • 1v) w ≋ (c • w)
scalar-act c = determined {S = act (c • 1v)} {T = c •_} (act-linear (c • 1v)) (scalar-linear c)
  (λ v → act-mu (c • 1v) v) (λ v j → PR.sym (mu-scale c v j)) (act-one (c • 1v))

------------------------------------------------------------------------
-- Ring homomorphisms out of R.

module Unique {a ℓa} (A : CommutativeRing a ℓa) where

  private
    module A = CommutativeRing A

  open import Algebra.Properties.Monoid.Sum A.+-monoid using (sum)
  import Curves.FinSumHom A.+-monoid as SA

  -- Sums are preserved by a ring homomorphism.
  ρ-Σ : ∀ {ρ : V → A.Carrier} → IsRingHomomorphism R.rawRing A.rawRing ρ →
    ∀ {n} (g : Fin n → V) → ρ (Σv g) A.≈ sum (λ i → ρ (g i))
  ρ-Σ {ρ} ρ-hom {ℕ.zero} g = IsRingHomomorphism.0#-homo ρ-hom
  ρ-Σ {ρ} ρ-hom {ℕ.suc n} g = A.trans (IsRingHomomorphism.+-homo ρ-hom (g zero) (Σv (λ i → g (suc i))))
    (A.+-congˡ (ρ-Σ ρ-hom (λ i → g (suc i))))

  -- v = Σ_j (v_j·1)·μ^j(1) in R, so ρ(v) = Σ_j ρ(v_j·1)·ρ(μ^j 1).
  ρ-expand : ∀ {ρ : V → A.Carrier} → IsRingHomomorphism R.rawRing A.rawRing ρ → ∀ v →
    ρ v A.≈ sum (λ j → ρ (v j • 1v) A.* ρ (mu^ (toℕ j) 1v))
  ρ-expand {ρ} ρ-hom v = A.trans (IsRingHomomorphism.⟦⟧-cong ρ-hom (expand v))
    (A.trans (ρ-Σ ρ-hom (λ j → v j • mu^ (toℕ j) 1v)) (SA.sum-cong term))
    where
    term : ∀ j → ρ (v j • mu^ (toℕ j) 1v) A.≈ ρ (v j • 1v) A.* ρ (mu^ (toℕ j) 1v)
    term j = A.trans (IsRingHomomorphism.⟦⟧-cong ρ-hom (λ k → PR.sym (scalar-act (v j) (mu^ (toℕ j) 1v) k)))
      (IsRingHomomorphism.*-homo ρ-hom (v j • 1v) (mu^ (toℕ j) 1v))

  -- Two ring maps that agree on y agree on every μ^n(1).
  mu^-agree : ∀ {ρ ρ′ : V → A.Carrier} → IsRingHomomorphism R.rawRing A.rawRing ρ →
    IsRingHomomorphism R.rawRing A.rawRing ρ′ → ρ (mu 1v) A.≈ ρ′ (mu 1v) → ∀ n → ρ (mu^ n 1v) A.≈ ρ′ (mu^ n 1v)
  mu^-agree {ρ} {ρ′} ρ-hom ρ′-hom y ℕ.zero = A.trans (IsRingHomomorphism.1#-homo ρ-hom) (A.sym (IsRingHomomorphism.1#-homo ρ′-hom))
  mu^-agree {ρ} {ρ′} ρ-hom ρ′-hom y (ℕ.suc n) = A.trans (IsRingHomomorphism.⟦⟧-cong ρ-hom (mu-act (mu^ n 1v)))
    (A.trans (IsRingHomomorphism.*-homo ρ-hom (mu 1v) (mu^ n 1v))
    (A.trans (A.*-cong y (mu^-agree ρ-hom ρ′-hom y n))
    (A.sym (A.trans (IsRingHomomorphism.⟦⟧-cong ρ′-hom (mu-act (mu^ n 1v)))
      (IsRingHomomorphism.*-homo ρ′-hom (mu 1v) (mu^ n 1v))))))

  -- Uniqueness: ring maps agreeing on F[x] (constants c·1) and on y are equal.
  ring-hom-unique : ∀ {ρ ρ′ : V → A.Carrier} → IsRingHomomorphism R.rawRing A.rawRing ρ →
    IsRingHomomorphism R.rawRing A.rawRing ρ′ →
    (∀ c → ρ (c • 1v) A.≈ ρ′ (c • 1v)) → ρ (mu 1v) A.≈ ρ′ (mu 1v) → ∀ v → ρ v A.≈ ρ′ v
  ring-hom-unique {ρ} {ρ′} ρ-hom ρ′-hom hc hy v = A.trans (ρ-expand ρ-hom v)
    (A.trans (SA.sum-cong term) (A.sym (ρ-expand ρ′-hom v)))
    where
    term : ∀ j → ρ (v j • 1v) A.* ρ (mu^ (toℕ j) 1v) A.≈ ρ′ (v j • 1v) A.* ρ′ (mu^ (toℕ j) 1v)
    term j = A.*-cong (hc (v j)) (mu^-agree ρ-hom ρ′-hom hy (toℕ j))
