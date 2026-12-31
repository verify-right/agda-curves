{-# OPTIONS --safe --without-K #-}
-- The Euler product counts effective divisors.
--
-- Over a commutative ring, for every sequence B of point counts, with A_n = `divisorCount B n`
-- (`Curves.EffectiveDivisors`) and Z_M = ∏_{d≤M} (1 − Tᵈ)^(−B d) (`NumberTheory.FormalEulerProduct`):
--   `points-coeff`: the coefficient of Tⁿ in ∏_{points} 1/(1 − T^{deg P}) is the number of effective divisors of
--                   degree n, for n below the truncation order;
--   `zeta-coeff`:   the coefficient of Tⁿ in Z_M is A_n·1, for n ≤ M. At M = n this is the finite product;
--                   larger M does not change the coefficient.
-- Only finite products and coefficient identities are used.
-- Reference: M. Mustață, Zeta Functions in Algebraic Geometry, Proposition 2.7,
--   https://public.websites.umich.edu/~mmustata/zeta_book.pdf.
open import Algebra.Bundles using (CommutativeRing)
module Curves.EulerDivisors {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.List.Base using (List; []; _∷_; _++_; replicate)
open import Data.Product.Base using (Σ; _,_)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Polynomial.ListRing R using (Poly; coeff; const; _+ₚ_; _*ₚ_; at; coeff-+)
import Polynomial.ListRing R as L
open import Polynomial.ListTruncated R
open import Polynomial.LogDerivative R
open import NumberTheory.FormalEulerProduct R using (module Degree)
open import Curves.EffectiveDivisors
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_; ×-homo-+)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

module _ (M : ℕ) where

  open Degree M

  private module T = CommutativeRing (truncated (suc M))

  -- ∏_{P} 1/(1 − T^{deg P}).
  pointProduct : List ℕ → Poly
  pointProduct [] = const 1#
  pointProduct (δ ∷ ds) = geometric (suc δ) *ₚ pointProduct ds

  private
    -- F = S/(1 − Tᵈ) satisfies F = S + Tᵈ·F.
    unfold : ∀ δ S → geometric (suc δ) *ₚ S ≈[ suc M ] S +ₚ Xpow (suc δ) *ₚ (geometric (suc δ) *ₚ S)
    unfold δ S = T.trans (T.*-congʳ {S} (geometric-fixed (suc δ)))
      (T.trans (T.distribʳ S (const 1#) (Xpow (suc δ) *ₚ geometric (suc δ)))
      (T.+-cong (T.*-identityˡ S) (T.*-assoc (Xpow (suc δ)) (geometric (suc δ)) S)))

    split : ∀ δ S n → n < suc M →
      coeff (geometric (suc δ) *ₚ S) n ≈ coeff S n + coeff (shift (suc δ) (geometric (suc δ) *ₚ S)) n
    split δ S n n<N = trans (low (unfold δ S) n n<N)
      (trans (coeff-+ S (Xpow (suc δ) *ₚ (geometric (suc δ) *ₚ S)) n)
        (+-congˡ (at (Xpow-* (suc δ) (geometric (suc δ) *ₚ S)) n)))

  points-coeff : ∀ ds n → n < suc M → coeff (pointProduct ds) n ≈ size ds n × 1#
  points-coeff [] zero _ = sym (+-identityʳ 1#)
  points-coeff [] (suc n) _ = refl
  points-coeff (δ ∷ ds) = <-rec (λ n → n < suc M → coeff F n ≈ size (δ ∷ ds) n × 1#) by-degree
    where
    d = suc δ
    F = pointProduct (δ ∷ ds)

    below : ∀ n → n < d → n < suc M → coeff F n ≈ size (δ ∷ ds) n × 1#
    below n n<d n<N = trans (split δ (pointProduct ds) n n<N)
      (trans (+-cong (points-coeff ds n n<N) (coeff-shift-below d F n n<d))
      (trans (+-identityʳ _) (reflexive (≡.cong (_× 1#) (≡.sym (size-low δ ds n n<d))))))

    above : ∀ m → coeff F m ≈ size (δ ∷ ds) m × 1# → d ℕ.+ m < suc M →
            coeff F (d ℕ.+ m) ≈ size (δ ∷ ds) (d ℕ.+ m) × 1#
    above m ih n<N = begin
      coeff F (d ℕ.+ m)                                            ≈⟨ split δ (pointProduct ds) (d ℕ.+ m) n<N ⟩
      coeff (pointProduct ds) (d ℕ.+ m) + coeff (shift d F) (d ℕ.+ m) ≈⟨ +-cong (points-coeff ds (d ℕ.+ m) n<N) shifted ⟩
      size ds (d ℕ.+ m) × 1# + size (δ ∷ ds) m × 1#                ≈⟨ sym (×-homo-+ 1# (size ds (d ℕ.+ m)) _) ⟩
      (size ds (d ℕ.+ m) ℕ.+ size (δ ∷ ds) m) × 1#                 ≡⟨ ≡.cong (_× 1#) (≡.sym (size-step δ ds m)) ⟩
      size (δ ∷ ds) (d ℕ.+ m) × 1#                                 ∎
      where
      open SetoidReasoning setoid
      shifted : coeff (shift d F) (d ℕ.+ m) ≈ size (δ ∷ ds) m × 1#
      shifted = trans (coeff-shift-above d F (d ℕ.+ m) (NP.m≤m+n d m))
        (trans (reflexive (≡.cong (coeff F) (NP.m+n∸m≡n d m))) ih)

    by-degree : ∀ n → (∀ {m} → m < n → m < suc M → coeff F m ≈ size (δ ∷ ds) m × 1#) →
                n < suc M → coeff F n ≈ size (δ ∷ ds) n × 1#
    by-degree n rec n<N = cases (n NP.<? d)
      where
      from-sum : (Σ ℕ λ m → d ℕ.+ m ≡.≡ n) → coeff F n ≈ size (δ ∷ ds) n × 1#
      from-sum (m , ≡.refl) =
        above m (rec (s≤s (NP.m≤n+m m δ)) (NP.≤-<-trans (NP.m≤n+m m d) n<N)) n<N
      cases : Dec (n < d) → coeff F n ≈ size (δ ∷ ds) n × 1#
      cases (yes n<d) = below n n<d n<N
      cases (no n≮d) = from-sum (NP.m≤n⇒∃[o]m+o≡n (NP.≮⇒≥ n≮d))

  private
    replicate-product : ∀ b δ ds →
      power (geometric (suc δ)) b *ₚ pointProduct ds ≈[ suc M ] pointProduct (replicate b δ ++ ds)
    replicate-product zero δ ds = T.*-identityˡ (pointProduct ds)
    replicate-product (suc b) δ ds = T.trans (T.*-assoc (geometric (suc δ)) (power (geometric (suc δ)) b) (pointProduct ds))
      (T.*-congˡ {geometric (suc δ)} (replicate-product b δ ds))

  euler-points : ∀ B k → euler B k ≈[ suc M ] pointProduct (points B k)
  euler-points B zero = T.refl
  euler-points B (suc k) = T.trans (T.*-comm (euler B k) (power (geometric (suc k)) (B (suc k))))
    (T.trans (T.*-congˡ {power (geometric (suc k)) (B (suc k))} (euler-points B k))
      (replicate-product (B (suc k)) k (points B k)))

  zeta-coeff : ∀ B n → n ≤ M → coeff (zeta B) n ≈ divisorCount B n × 1#
  zeta-coeff B n n≤M = trans (low (euler-points B M) n (s≤s n≤M))
    (trans (points-coeff (points B M) n (s≤s n≤M)) (reflexive (≡.cong (_× 1#) (truncation B n M n≤M))))
