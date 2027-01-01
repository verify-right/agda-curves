{-# OPTIONS --safe --without-K #-}
-- The infinity criterion: c·x^{−d} lies in the valuation ring at infinity of k(x) exactly when deg c ≤ d.
--
-- Q = k(x) is the fraction field of F[x] with ord∞ (a/b) = deg b − deg a (`Curves.PolynomialDegreeValuation`,
-- `Curves.SuperellipticFunctionFieldFraction`); R∞ = {z : z = 0 or ord∞ z ≥ 0} (`Integral`). For c ∈ F[x] and d ∈ ℤ,
-- `scaled c d` is c·x^{−d} ∈ Q. `criterion`: Integral (scaled c d) ⇔ Lt (width d) c, i.e. all coefficients of c from
-- max(0, d + 1) on vanish (deg c ≤ d, and c = 0 when d < 0).
-- `lattice-criterion`: for V = ⊕ R∞·x^{dᵢ}uᵢ, the element Σ cᵢuᵢ has coefficients cᵢ·x^{−dᵢ}, so it lies in V
-- exactly when deg cᵢ ≤ dᵢ for every i: the fields `criterion⇒`, `criterion⇐` of `Curves.SimultaneousBasisModel`.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Example 1.2.1;
--   F. Hess, J. Symbolic Comput. 33 (2002) 425–445, §4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
import Data.Fin.Base
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (¬_; Dec)
module Curves.InfinityDegreeCriterion {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above; module Domain)
import LinearAlgebra.FieldIntegral
open import Polynomial.ListTaylor Ring using (pow)
open import Polynomial.UnitNodeVanishing Ring using (Lt)
open import Curves.PolynomialDegreeValuation isField inverse using (degreeValuation; deg; deg-degree; has-degree)
open import Algebra.Polynomial.BoundedDimension isField _≟_ inverse 1≢0 using (width)
import Curves.SuperellipticFunctionFieldFraction
open import Data.Nat.Base as ℕ using (zero; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; +≤+)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Matrix.QuotientRelation polyRing using (Col)
open import Curves.SimultaneousBasisModel isField _≟_ inverse 1≢0 using (Bounded)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P

private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing
  open Domain (LinearAlgebra.FieldIntegral.integral isField inverse) using (degree-*)

-- The fraction field is a parameter so that it is the same instance as `Q` in the trace modules.
module _ (dec : ∀ p → Dec (p ≈ₚ [])) (one≢0 : ¬ (const 𝟙 ≈ₚ [])) where
  module Q = Curves.SuperellipticFunctionFieldFraction polyRing degreeValuation dec one≢0

  -- z ∈ R∞.
  Integral : Q.Frac → Set
  Integral z = Q.NonZero z → + 0 ℤ.≤ Q.ord z

  private
    X-degree : Degree X 1
    X-degree = degree-at 1≢0 λ { zero () ; (suc zero) (ℕ.s≤s ()) ; (suc (suc i)) _ → P.refl }

    one-degree : Degree (const 1#) 0
    one-degree = degree-at 1≢0 λ { zero () ; (suc i) _ → P.refl }

    Xpow-degree : ∀ k → Degree (pow X k) k
    Xpow-degree zero = one-degree
    Xpow-degree (suc k) = degree-* X-degree (Xpow-degree k)

    nz-of : ∀ {p n} → Degree p n → ¬ (p ≈ₚ [])
    nz-of D z = leading D (at z _)

  -- c·x^{−d}.
  scaled : Poly → ℤ → Q.Frac
  scaled c (+ k) = c Q./ pow X k [ nz-of (Xpow-degree k) ]
  scaled c -[1+ k ] = (c *ₚ pow X (suc k)) Q./ const 1# [ one≢0 ]

  private
    open import Data.Integer.Solver using (module +-*-Solver)
    open +-*-Solver using (solve; _:=_; _:+_; _:-_)

    nonneg⇒ : ∀ k n → + 0 ℤ.≤ + k ℤ.- + n → n ≤ k
    nonneg⇒ k n h = ℤP.drop‿+≤+ (P.subst₂ ℤ._≤_ (ℤP.+-identityʳ (+ n))
      (solve 2 (λ a b → a :+ (b :- a) := b) P.refl (+ n) (+ k)) (ℤP.+-monoʳ-≤ (+ n) h))

    nonneg⇐ : ∀ k n → n ≤ k → + 0 ℤ.≤ + k ℤ.- + n
    nonneg⇐ k n le = P.subst (+ 0 ℤ.≤_) (P.sym (P.trans (ℤP.m-n≡m⊖n k n) (ℤP.⊖-≥ le))) (+≤+ ℕ.z≤n)

    width-pos : ∀ k → width (+ k) ≡ suc k
    width-pos k = P.trans (NP.⊔-identityʳ (k ℕ.+ 1)) (NP.+-comm k 1)

    width-neg : ∀ k → width -[1+ k ] ≡ 0
    width-neg zero = P.refl
    width-neg (suc k) = P.refl

    ord-pos : ∀ c k (nc : Q.NonZero (scaled c (+ k))) → Q.ord (scaled c (+ k)) ≡ + k ℤ.- + deg c
    ord-pos c k nc = P.cong (λ w → + w ℤ.- + deg c) (deg-degree (pow X k) (Xpow-degree k))

  -- c·x^{−d} ∈ R∞ ⇔ deg c ≤ d.
  criterion⇐ : ∀ c d → Lt (width d) c → Integral (scaled c d)
  criterion⇐ c (+ k) lt nc = P.subst (+ 0 ℤ.≤_) (P.sym (ord-pos c k nc)) (nonneg⇐ k (deg c) le)
    where
    D = has-degree c nc
    lt′ : Lt (suc k) c
    lt′ = P.subst (λ w → Lt w c) (width-pos k) lt
    le : deg c ≤ k
    le with deg c NP.≤? k
    ... | yes h = h
    ... | no h = ⊥-elim (leading D (lt′ (deg c) (NP.≰⇒> h)))
  criterion⇐ c -[1+ k ] lt nc = ⊥-elim (nc (PR.trans (PR.*-congʳ c≈0) (PR.zeroˡ (pow X (suc k)))))
    where
    lt′ : Lt 0 c
    lt′ = P.subst (λ w → Lt w c) (width-neg k) lt
    c≈0 : c ≈ₚ []
    c≈0 = coeffs λ i → lt′ i ℕ.z≤n

  criterion⇒ : ∀ c d → Integral (scaled c d) → Lt (width d) c
  criterion⇒ c (+ k) h = P.subst (λ w → Lt w c) (P.sym (width-pos k)) go
    where
    go : Lt (suc k) c
    go i le with dec c
    ... | yes z = at z i
    ... | no nc = above (has-degree c nc) i (NP.<-≤-trans (ℕ.s≤s (nonneg⇒ k (deg c) (P.subst (+ 0 ℤ.≤_) (ord-pos c k nc) (h nc)))) le)
  criterion⇒ c -[1+ k ] h = P.subst (λ w → Lt w c) (P.sym (width-neg k)) go
    where
    go : Lt 0 c
    go i _ with dec c
    ... | yes z = at z i
    ... | no nc = ⊥-elim (neg (h nz))
      where
      D = degree-* (has-degree c nc) (Xpow-degree (suc k))
      nz : Q.NonZero (scaled c -[1+ k ])
      nz = nz-of D
      e : Q.ord (scaled c -[1+ k ]) ≡ -[1+ deg c ℕ.+ k ]
      e = P.trans (P.cong₂ (λ u w → + u ℤ.- + w) (deg-degree (const 1#) one-degree)
        (P.trans (deg-degree (c *ₚ pow X (suc k)) D) (NP.+-suc (deg c) k))) P.refl
      neg : ¬ (+ 0 ℤ.≤ Q.ord (scaled c -[1+ k ]))
      neg h′ with P.subst (+ 0 ℤ.≤_) e h′
      ... | ()

  -- Σ cᵢuᵢ ∈ V = ⊕ R∞·x^{dᵢ}uᵢ: its coefficients cᵢ·x^{−dᵢ} in that basis lie in R∞.
  InV : ∀ {n} → (Fin n → ℤ) → Col n → Set
  InV d c = ∀ i → Integral (scaled (c i Data.Fin.Base.zero) (d i))

  lattice-criterion⇒ : ∀ {n} (d : Fin n → ℤ) c → InV d c → Bounded d c
  lattice-criterion⇒ d c h i = criterion⇒ (c i Data.Fin.Base.zero) (d i) (h i)

  lattice-criterion⇐ : ∀ {n} (d : Fin n → ℤ) c → Bounded d c → InV d c
  lattice-criterion⇐ d c b i = criterion⇐ (c i Data.Fin.Base.zero) (d i) (b i)
