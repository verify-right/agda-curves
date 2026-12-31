{-# OPTIONS --safe --without-K #-}
-- The universal property of the coordinate ring R = F[x][y]/(y^m − f) of `Curves.SuperellipticRing`:
-- a ring map φ : F[x] → A into a commutative ring A and an element Y ∈ A with Y^m = φ(f) give the ring map
--     ψ : R → A,   v ↦ Σ_{j<m} φ(v_j)·Y^j          (`Map.ψ-hom`),
-- with ψ(c·1) = φ(c) on F[x] and ψ(y) = Y (`Map.ψ-const`, `Map.ψ-y`).
--
-- Proof. ψ is additive and F[x]-linear because φ is. ψ(μ v) = Y·ψ(v) because the top coefficient v_{m−1} of v
-- moves to position 0 multiplied by f, and φ(f) = Y^m (`ψ-mu`). Then ψ(a·v) = Σ_j φ(a_j) Y^j ψ(v), since
-- a·v = Σ_j a_j μ^j v.  This is `Curves.SuperellipticPoint.Eval` with F replaced by any commutative ring;
-- the case A = F, φ = evaluation at x₀, Y = y₀ is evaluation at the point (x₀, y₀).
-- Client: the Taylor jets of `Curves.SuperellipticJet` (A a truncated polynomial ring).
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1 (universal property of polynomial rings)
-- and Chapter II, §1 (quotients).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.SuperellipticAlgebraMap {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Data.Nat.Base using (zero)
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; inject₁)
open import Data.Fin.Properties using (toℕ-fromℕ; toℕ-inject₁)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R

module Map {a ℓa} (A : CommutativeRing a ℓa) (φ : P → CommutativeRing.Carrier A)
  (φ-hom : IsRingHomomorphism PR.rawRing (CommutativeRing.rawRing A) φ)
  (Y : CommutativeRing.Carrier A)
  where

  private
    module A = CommutativeRing A
    module φ = IsRingHomomorphism φ-hom
  open A using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#)
  open import Algebra.Properties.Monoid.Sum A.+-monoid using (sum; sum-init-last)
  open import Algebra.Properties.CommutativeMonoid.Sum A.+-commutativeMonoid using (∑-distrib-+)
  open import Algebra.Properties.Semiring.Sum A.semiring using (*-distribˡ-sum; *-distribʳ-sum)
  open import Algebra.Properties.Semiring.Exp A.semiring using (_^_)
  open import Algebra.Properties.Ring A.ring using (-‿distribˡ-*; -‿+-comm; -0#≈0#)
  import Curves.FinSumHom A.+-monoid as SA
  open import Relation.Binary.Reasoning.Setoid A.setoid

  module _ (on : Y ^ m ≈ φ f) where

    yp : Fin m → Carrier
    yp j = Y ^ toℕ j

    ψ : V → Carrier
    ψ v = sum (λ j → φ (v j) * yp j)

    private
      shuffle : ∀ x y z → x * (y * z) ≈ y * (x * z)
      shuffle x y z = A.trans (A.sym (A.*-assoc x y z)) (A.trans (A.*-congʳ (A.*-comm x y)) (A.*-assoc y x z))

    ψ-cong : ∀ {u v} → u ≋ v → ψ u ≈ ψ v
    ψ-cong {u} {v} h = SA.sum-cong {f = λ j → φ (u j) * yp j} {g = λ j → φ (v j) * yp j} (λ j → A.*-congʳ (φ.⟦⟧-cong (h j)))

    ψ-+ : ∀ u v → ψ (u ⊞ v) ≈ ψ u + ψ v
    ψ-+ u v = A.trans (SA.sum-cong (λ j → A.trans (A.*-congʳ (φ.+-homo (u j) (v j))) (A.distribʳ (yp j) _ _)))
      (∑-distrib-+ (λ j → φ (u j) * yp j) (λ j → φ (v j) * yp j))

    ψ-scale : ∀ c v → ψ (c • v) ≈ φ c * ψ v
    ψ-scale c v = A.trans (SA.sum-cong (λ j → A.trans (A.*-congʳ (φ.*-homo c (v j))) (A.*-assoc (φ c) _ (yp j))))
      (A.sym (*-distribˡ-sum (φ c) (λ j → φ (v j) * yp j)))

    ψ-0 : ψ 0v ≈ 0#
    ψ-0 = SA.sum-zero (λ j → A.trans (A.*-congʳ φ.0#-homo) (A.zeroˡ (yp j)))

    -- Multiplication by y is multiplication by Y, because Y^m = φ(f).
    ψ-mu : ∀ v → ψ (mu v) ≈ Y * ψ v
    ψ-mu v = begin
        ψ (mu v)                                                ≡⟨⟩
        φ (f *ₚ v L) * 1# + rest′                               ≈⟨ A.+-cong head tail ⟩
        Y * (φ (v L) * yp L) + Y * rest                         ≈⟨ A.sym (A.distribˡ Y _ _) ⟩
        Y * (φ (v L) * yp L + rest)                             ≈⟨ A.*-congˡ (A.+-comm _ rest) ⟩
        Y * (rest + φ (v L) * yp L)                             ≈⟨ A.*-congˡ (A.sym (sum-init-last (λ j → φ (v j) * yp j))) ⟩
        Y * ψ v                                                 ∎
      where
      L = fromℕ m′
      rest = sum (λ j → φ (v (inject₁ j)) * yp (inject₁ j))
      rest′ = sum (λ j → φ (v (inject₁ j)) * yp (suc j))
      head : φ (f *ₚ v L) * 1# ≈ Y * (φ (v L) * yp L)
      head = begin
          φ (f *ₚ v L) * 1#             ≈⟨ A.*-identityʳ _ ⟩
          φ (f *ₚ v L)                  ≈⟨ φ.*-homo f (v L) ⟩
          φ f * φ (v L)                 ≈⟨ A.*-congʳ (A.sym on) ⟩
          Y ^ m * φ (v L)               ≈⟨ A.*-comm _ _ ⟩
          φ (v L) * (Y * Y ^ m′)        ≈⟨ A.sym (shuffle Y (φ (v L)) (Y ^ m′)) ⟩
          Y * (φ (v L) * Y ^ m′)        ≡⟨ P.cong (λ n → Y * (φ (v L) * Y ^ n)) (P.sym (toℕ-fromℕ m′)) ⟩
          Y * (φ (v L) * yp L)          ∎
      tail : rest′ ≈ Y * rest
      tail = A.trans (SA.sum-cong (λ j → A.trans
          (A.reflexive (P.cong (λ n → φ (v (inject₁ j)) * (Y * Y ^ n)) (P.sym (toℕ-inject₁ j))))
          (A.sym (shuffle Y (φ (v (inject₁ j))) (yp (inject₁ j))))))
        (A.sym (*-distribˡ-sum Y (λ j → φ (v (inject₁ j)) * yp (inject₁ j))))

    ψ-mu^ : ∀ n v → ψ (mu^ n v) ≈ (Y ^ n) * ψ v
    ψ-mu^ zero v = A.sym (A.*-identityˡ _)
    ψ-mu^ (suc n) v = A.trans (ψ-mu (mu^ n v)) (A.trans (A.*-congˡ (ψ-mu^ n v)) (A.sym (A.*-assoc _ _ _)))

    ψ-Σ : ∀ {n} (h : Fin n → V) → ψ (Σv h) ≈ sum (λ i → ψ (h i))
    ψ-Σ {zero} h = ψ-0
    ψ-Σ {suc n} h = A.trans (ψ-+ (h zero) (Σv (λ i → h (suc i)))) (A.+-congˡ (ψ-Σ (λ i → h (suc i))))

    ψ-act : ∀ u v → ψ (act u v) ≈ ψ u * ψ v
    ψ-act u v = A.trans (ψ-Σ (λ j → u j • mu^ (toℕ j) v)) (A.trans
      (SA.sum-cong (λ j → A.trans (ψ-scale (u j) (mu^ (toℕ j) v))
        (A.trans (A.*-congˡ (ψ-mu^ (toℕ j) v)) (A.sym (A.*-assoc _ _ _)))))
      (A.sym (*-distribʳ-sum (ψ v) (λ j → φ (u j) * yp j))))

    ψ-1 : ψ 1v ≈ 1#
    ψ-1 = A.trans (A.+-cong (A.trans (A.*-identityʳ _) φ.1#-homo)
        (SA.sum-zero {f = λ j → φ (1v (suc j)) * yp (suc j)} (λ j → A.trans (A.*-congʳ φ.0#-homo) (A.zeroˡ _)))) (A.+-identityʳ _)

    ψ-neg : ∀ v → ψ (R.-_ v) ≈ - ψ v
    ψ-neg v = A.trans (SA.sum-cong {f = λ j → φ (-ₚ (v j)) * yp j} {g = λ j → - (φ (v j) * yp j)} (λ j → A.trans (A.*-congʳ (φ.-‿homo (v j))) (A.sym (-‿distribˡ-* _ _))))
      (negate (λ j → φ (v j) * yp j))
      where
      negate : ∀ {n} (h : Fin n → Carrier) → sum (λ i → - h i) ≈ - sum h
      negate {zero} h = A.sym -0#≈0#
      negate {suc n} h = A.trans (A.+-congˡ (negate (λ i → h (suc i)))) (-‿+-comm _ _)

    ψ-hom : IsRingHomomorphism R.rawRing A.rawRing ψ
    ψ-hom = record
      { isSemiringHomomorphism = record
        { isNearSemiringHomomorphism = record
          { +-isMonoidHomomorphism = record
            { isMagmaHomomorphism = record
              { isRelHomomorphism = record { cong = ψ-cong }
              ; homo = ψ-+ }
            ; ε-homo = ψ-0 }
          ; *-homo = ψ-act }
        ; 1#-homo = ψ-1 }
      ; -‿homo = ψ-neg
      }

    -- On F[x], ψ is φ.
    ψ-const : ∀ c → ψ (c • 1v) ≈ φ c
    ψ-const c = A.trans (ψ-scale c 1v) (A.trans (A.*-congˡ ψ-1) (A.*-identityʳ _))

    -- y = e₁ = μ 1 goes to Y.
    ψ-y : ψ (mu 1v) ≈ Y
    ψ-y = A.trans (ψ-mu 1v) (A.trans (A.*-congˡ ψ-1) (A.*-identityʳ Y))
