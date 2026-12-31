{-# OPTIONS --safe --without-K #-}
-- The polynomial X^N − X lies in the kernel of evaluation at every point of a finite field L with N elements.
--
-- Setting. F and L are commutative rings, ρ : F → L a ring homomorphism (for the curve application, F = F_q and
-- L a finite field containing F_q). For ξ ∈ L, the evaluation `evalφ · ξ : F[X] → L` along ρ is the ring homomorphism
-- of `Polynomial.ListEval`. Its kernel is the set of g with g(ξ) = 0.
--
-- Results.
--   * `g-in-kernel`: if ξ^N = ξ for all ξ ∈ L (the Frobenius identity; N = |L|), then g(ξ) = 0 for all ξ ∈ L,
--     where g = X^N − X = Mono N +ₚ ((−1) · X).
--   * `g-nonzero`: if 1 ≠ 0 in F, then g is not the zero polynomial (its coefficient of X^N is 1).
-- The Frobenius identity is a hypothesis here. For a finite field with carrier Fin q it is
-- `LinearAlgebra.FiniteFieldFrobenius.frobenius`, with `foldr _⊗_ 𝟙 (replicate q x)` equal to `powL q x` by definition.
-- The result needs N ≥ 2, which is the case `suc (suc M)`; for N = 1 the polynomial X^N − X is zero.
--
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.1 and Lemma 2.3 (x^q = x in F_q).
-- The kernel of evaluation is the ideal used for the minimal polynomial in Lang, Algebra, rev. 3rd ed., Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Nullary using (¬_)
module Curves.FiniteFieldKernel {c ℓ c′ ℓ′} (F : CommutativeRing c ℓ) (L : CommutativeRing c′ ℓ′)
  (ρ : CommutativeRing.Carrier F → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing F) (CommutativeRing.rawRing L) ρ)
  (1≉0 : ¬ (CommutativeRing._≈_ F (CommutativeRing.1# F) (CommutativeRing.0# F))) where

module F = CommutativeRing F
module L = CommutativeRing L
module H = IsRingHomomorphism hom

open import Polynomial.ListRing F as PF using (Poly; coeff; coeff-+; coeff-·; at; _+ₚ_; _·_; X)
open import Polynomial.ListEval F L ρ hom using (evalφ; evalφ-+; evalφ-·; evalφ-1; evalφ-X)
open import Data.List.Base using ([]; _∷_)

-- The power ξ^n in L, as the fold `foldr _*_ 1 (replicate n ξ)` of the Frobenius lemma.
powL : ℕ → L.Carrier → L.Carrier
powL zero ξ = L.1#
powL (suc n) ξ = ξ L.* powL n ξ

-- The monomial X^n, coefficients from the constant term up.
Mono : ℕ → Poly
Mono zero = F.1# ∷ []
Mono (suc n) = F.0# ∷ Mono n

-- The polynomial X^(suc (suc M)) − X, written as X^N + (−1)·X.
g : ℕ → Poly
g M = Mono (suc (suc M)) +ₚ ((F.- F.1#) · X)

------------------------------------------------------------------------
-- Evaluation of the monomials.

eval-Mono : ∀ n ξ → evalφ (Mono n) ξ L.≈ powL n ξ
eval-Mono zero ξ = evalφ-1 ξ
eval-Mono (suc n) ξ = L.trans (L.+-cong H.0#-homo (L.*-cong L.refl (eval-Mono n ξ))) (L.+-identityˡ _)

-- ρ(−1) = −1 in L.
ρ-neg1 : ρ (F.- F.1#) L.≈ L.- L.1#
ρ-neg1 = L.trans (H.-‿homo F.1#) (L.-‿cong H.1#-homo)

-- (−1)·ξ + ξ = 0 in L.
neg1-cancel : ∀ ξ → (L.- L.1#) L.* ξ L.+ ξ L.≈ L.0#
neg1-cancel ξ = L.trans (L.+-cong L.refl (L.sym (L.*-identityˡ ξ)))
  (L.trans (L.sym (L.distribʳ ξ (L.- L.1#) L.1#))
  (L.trans (L.*-cong (L.-‿inverseˡ L.1#) L.refl) (L.zeroˡ ξ)))

------------------------------------------------------------------------
-- Kernel of evaluation.

-- Frobenius in L: ξ^N = ξ for all ξ. Then g(ξ) = ξ − ξ = 0.
g-in-kernel : ∀ M → (∀ ξ → powL (suc (suc M)) ξ L.≈ ξ) → ∀ ξ → evalφ (g M) ξ L.≈ L.0#
g-in-kernel M frob ξ = L.trans (evalφ-+ (Mono (suc (suc M))) ((F.- F.1#) · X) ξ)
  (L.trans (L.+-cong (L.trans (eval-Mono (suc (suc M)) ξ) (frob ξ))
                     (L.trans (evalφ-· (F.- F.1#) X ξ) (L.*-cong ρ-neg1 (evalφ-X ξ))))
           (L.trans (L.+-comm ξ _) (neg1-cancel ξ)))

------------------------------------------------------------------------
-- Non-vanishing of g.

coeff-Mono : ∀ n → coeff (Mono n) n F.≈ F.1#
coeff-Mono zero = F.refl
coeff-Mono (suc n) = coeff-Mono n

-- The coefficient of X^(suc (suc M)) in g is 1 (the term (−1)·X has degree 1 < suc (suc M)).
coeff-g : ∀ M → coeff (g M) (suc (suc M)) F.≈ F.1#
coeff-g M = F.trans (coeff-+ (Mono (suc (suc M))) ((F.- F.1#) · X) (suc (suc M)))
  (F.trans (F.+-cong (coeff-Mono (suc (suc M)))
                     (F.trans (coeff-· (F.- F.1#) X (suc (suc M))) (F.zeroʳ (F.- F.1#))))
           (F.+-identityʳ F.1#))

g-nonzero : ∀ M → ¬ (g M PF.≈ₚ [])
g-nonzero M e = 1≉0 (F.trans (F.sym (coeff-g M)) (at e (suc (suc M))))
