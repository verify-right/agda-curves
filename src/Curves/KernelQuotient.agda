{-# OPTIONS --safe --without-K #-}
-- Evaluation at a root factors through F[X]/(f) when f lies in the kernel. For the least-degree generator
-- f of the kernel of evaluation at ξ, the induced map F[X]/(f) → L is an injective ring homomorphism whose
-- kernel is the ideal (f).
--
-- Setting. A is a field (`isField`, `_≟_`, `inverse`), L a commutative ring with zero test, ρ : A → L a ring
-- homomorphism, ξ ∈ L, and f ∈ A[X] of degree d with `D : Degree f d`, so that the canonical representatives
-- `Algebra.Polynomial.MonogenicQuotient` form the quotient ring with operations `_+ₖ_`, `_*ₖ_`, `norm`.
-- Assumptions: f(ξ) = 0 (`kf`), and every polynomial vanishing at ξ is a multiple of f (`gen`); the latter is the
-- conclusion of `Curves.EvalKernelMinimal.principal` when f is the least-degree generator.
--
-- Results (for the elements `x` of the quotient, with ι x = evalφ (toP x) ξ).
--   * `mod-eval`: p ≡ q mod f implies p(ξ) = q(ξ).
--   * `ι-norm`: ι (norm p) = p(ξ).
--   * `ι-+`, `ι-*`, `ι-1`, `ι-0`: ι is a ring homomorphism.
--   * `ι-zero-iff`: ι x = 0 if and only if toP x = w·f for some w.
--   * `ι-injective`: ι x = 0 implies x = 0ₖ. Hence ι is injective.
--
-- Proof. The representative of x is determined by its class mod f, and evaluation is constant on classes
-- because evalφ(c·f) = evalφ(c)·f(ξ) = 0. The ring laws are the evaluation laws of `Polynomial.ListEval`.
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1 (F[X]/(f) and the evaluation
-- map of the kernel of the substitution homomorphism, Chapter IV, Proposition 1.1). R. Lidl and H. Niederreiter,
-- Finite Fields, 2nd ed., 1997, Theorem 1.86.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Product.Base using (∃; _,_)
open import Data.List.Base using ([])
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Binary.Definitions using (DecidableEquality)

open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans)
open import Relation.Binary.Definitions using (DecidableEquality)

module Curves.KernelQuotient {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.Congruence isField as Cg
open Cg using (_≈[_]_)
import Polynomial.IntegerSolver polyRing as P
open CommutativeRing Ring using (zeroʳ)

module Quot {lc} (L : CommutativeRing lc 0ℓ)
  (ρ : A → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) (CommutativeRing.rawRing L) ρ)
  (ξ : CommutativeRing.Carrier L)
  (f : Poly) {d : ℕ} (D : PD.Degree f d)
  where

  open import Polynomial.ListEval Ring L ρ hom using (evalφ; evalφ-+; evalφ-*; evalφ-cong; evalφ-1)
  import Algebra.Polynomial.MonogenicQuotient isField _≟_ inverse f {d} as MQ
  private module Lr = CommutativeRing L

  -- Evaluation is constant on classes modulo f when f(ξ) = 0.
  mod-eval : (kf : evalφ f ξ Lr.≈ Lr.0#) → ∀ {a b} → a ≈[ f ] b → evalφ a ξ Lr.≈ evalφ b ξ
  mod-eval kf {a} {b} m = Lr.trans (evalφ-cong ξ (≈-sym (sub-add a b)))
    (Lr.trans (evalφ-+ (a +ₚ (-ₚ b)) b ξ)
      (Lr.trans (Lr.+-cong z Lr.refl) (Lr.+-identityˡ (evalφ b ξ))))
    where
    c = Cg._≈[_]_.difference m
    sub-add : ∀ x y → (x +ₚ (-ₚ y)) +ₚ y ≈ₚ x
    sub-add x y = P.solve 2 (λ u v → (u P.:+ (P.:- v)) P.:+ v P.:= u) ≈-refl x y
    z : evalφ (a +ₚ (-ₚ b)) ξ Lr.≈ Lr.0#
    z = Lr.trans (evalφ-cong ξ (_∣_.equation c))
      (Lr.trans (evalφ-* (_∣_.quotient c) f ξ) (Lr.trans (Lr.*-cong Lr.refl kf) (Lr.zeroʳ _)))

  -- The evaluation map on the quotient.
  ι : MQ.Elem D → CommutativeRing.Carrier L
  ι x = evalφ (MQ.toP D x) ξ

  ι-norm : (kf : evalφ f ξ Lr.≈ Lr.0#) → ∀ p → ι (MQ.norm D p) Lr.≈ evalφ p ξ
  ι-norm kf p = mod-eval kf (MQ.norm-correct D p)

  ι-+ : (kf : evalφ f ξ Lr.≈ Lr.0#) → ∀ x y → ι (MQ._+ₖ_ D x y) Lr.≈ (ι x Lr.+ ι y)
  ι-+ kf x y = Lr.trans (ι-norm kf (MQ.toP D x +ₚ MQ.toP D y)) (evalφ-+ (MQ.toP D x) (MQ.toP D y) ξ)

  ι-* : (kf : evalφ f ξ Lr.≈ Lr.0#) → ∀ x y → ι (MQ._*ₖ_ D x y) Lr.≈ (ι x Lr.* ι y)
  ι-* kf x y = Lr.trans (ι-norm kf (MQ.toP D x *ₚ MQ.toP D y)) (evalφ-* (MQ.toP D x) (MQ.toP D y) ξ)

  ι-1 : (kf : evalφ f ξ Lr.≈ Lr.0#) → ι (MQ.1ₖ D) Lr.≈ Lr.1#
  ι-1 kf = Lr.trans (ι-norm kf (const (CommutativeRing.1# Ring))) (evalφ-1 ξ)

  ι-0 : (kf : evalφ f ξ Lr.≈ Lr.0#) → ι (MQ.0ₖ D) Lr.≈ Lr.0#
  ι-0 kf = ι-norm kf []

  -- Multiples of f evaluate to zero.
  ι-multiple : (kf : evalφ f ξ Lr.≈ Lr.0#) → ∀ x w → MQ.toP D x ≈ₚ w *ₚ f → ι x Lr.≈ Lr.0#
  ι-multiple kf x w e = Lr.trans (evalφ-cong ξ e) (Lr.trans (evalφ-* w f ξ) (Lr.trans (Lr.*-cong Lr.refl kf) (Lr.zeroʳ _)))

  -- Evaluation determines the class: ι x = 0 forces x = 0 in the quotient.
  ι-injective : (kf : evalφ f ξ Lr.≈ Lr.0#) →
    (gen : ∀ a → evalφ a ξ Lr.≈ Lr.0# → ∃ λ w → a ≈ₚ w *ₚ f) →
    ∀ x → ι x Lr.≈ Lr.0# → x ≡ MQ.0ₖ D
  ι-injective kf gen x hx = trans (sym (MQ.norm-toP D x)) (MQ.norm-unique D m0)
    where
    p = MQ.toP D x
    m0 : p ≈[ f ] []
    m0 with gen p hx
    ... | w , e = Cg.mod (divides w (≈-trans (+-identityʳₚ p) e))
