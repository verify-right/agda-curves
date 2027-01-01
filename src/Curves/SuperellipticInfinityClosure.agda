{-# OPTIONS --safe --without-K #-}
-- Products of the basis bⱼ = y^j / x^cⱼ at infinity (cⱼ = ⌈jd/m⌉, `Curves.SuperellipticInfinityBasis`), in the
-- function field K of y^m = f(x).
--
-- Results, with Xₑ = 1/xᵉ (ord Xₑ = m·e ≥ 0, so Xₑ lies in the valuation ring at P∞):
--   `closure`   bᵢ·bⱼ = b_(i+j)·X_e with e = cᵢ + cⱼ − c_(i+j) ≥ 0 (`ceil-subadd`);
--   `shift`     b_(k+m) = u·b_k with u = y^m/x^d and ord u = 0 (`ceil-shift`), so u is a unit at P∞;
--   `wrap`      for i + j = m + k: bᵢ·bⱼ = u·b_k·X_e with e = cᵢ + cⱼ − (c_k + d) ≥ 0 (`ceil-wrap`).
-- Together: the k[1/x]-span (indeed the O∞-span) of b₀, …, b_(m−1) is closed under multiplication.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Prop. 3.7.3.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticInfinityClosure {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (n d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc (suc n)) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero; _+_; _*_; _∸_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality as P using (refl)
import Curves.SuperellipticRing isField inverse nontrivial (suc n) d d>0 f₀ f₀-below as SR
open import Curves.SuperellipticFunctionField isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (Frac; K; _≈ᶠ_; frac-eq; cross; num; den; _*ᶠ_; NonZero; *-NonZero; inv; inv-NonZero; ord; ord-*; ord-inv; x; y;
         x≉0; y≉0; ord-x; ord-y; pow; pow-NonZero; ord-pow)
open import Curves.SuperellipticDifferentInfinity n d cop using (m; ceil)
open import Curves.SuperellipticInfinityCeil n d cop using (ceil-subadd; ceil-shift; ceil-wrap)
open import Curves.SuperellipticInfinityBasis isField inverse nontrivial n d d>0 cop f₀ f₀-below using (b)

private
  module S = +-*-Solver
  open import Algebra.Properties.CommutativeSemigroup K.*-commutativeSemigroup using (medial)

  nz-x : ∀ k → NonZero (pow x k)
  nz-x = pow-NonZero {x} x≉0

  pow-+ : ∀ z a c → pow z (a + c) ≈ᶠ pow z a *ᶠ pow z c
  pow-+ z zero c = K.sym (K.*-identityˡ (pow z c))
  pow-+ z (suc a) c = K.trans (K.*-congˡ {z} (pow-+ z a c)) (K.sym (K.*-assoc z (pow z a) (pow z c)))

  -- The inverse depends only on the class of z, and inverts products termwise.
  inv-cong : ∀ {z w} (h : NonZero z) (k : NonZero w) → z ≈ᶠ w → inv z h ≈ᶠ inv w k
  inv-cong {z} {w} h k e = frac-eq (CR.trans (CR.*-comm (den z) (num w)) (CR.trans (CR.sym (cross e)) (CR.*-comm (num z) (den w))))
    where module CR = CommutativeRing SR.R

  inv-* : ∀ z w (h : NonZero z) (k : NonZero w) →
    inv z h *ᶠ inv w k ≈ᶠ inv (z *ᶠ w) (*-NonZero {z} {w} h k)
  inv-* z w h k = K.refl

-- Xₑ = 1/xᵉ.
X : ℕ → Frac
X e = inv (pow x e) (nz-x e)

ord-X : ∀ e → ord (X e) ≡ + (m * e)
ord-X e = P.trans (ord-inv (pow x e) (nz-x e)) (P.trans (P.cong ℤ.-_ (P.trans (ord-pow x x≉0 e) (P.cong (λ w → + e ℤ.* w) ord-x)))
  (P.trans (S.solve 2 (λ E M → S.:- (E S.:* (S.:- M)) S.:= M S.:* E) refl (+ e) (+ m)) (P.sym (ℤP.pos-* m e))))

private
  X-+ : ∀ a c → X (a + c) ≈ᶠ X a *ᶠ X c
  X-+ a c = inv-cong (nz-x (a + c)) (*-NonZero {pow x a} {pow x c} (nz-x a) (nz-x c)) (pow-+ x a c)

  Y : ℕ → Frac
  Y = pow y

  pair : ∀ i j a c → (Y i *ᶠ X a) *ᶠ (Y j *ᶠ X c) ≈ᶠ Y (i + j) *ᶠ X (a + c)
  pair i j a c = K.trans (medial (Y i) (X a) (Y j) (X c))
    (K.*-cong (K.sym (pow-+ y i j)) (K.sym (X-+ a c)))

  split : ∀ k a e → Y k *ᶠ X (a + e) ≈ᶠ (Y k *ᶠ X a) *ᶠ X e
  split k a e = K.trans (K.*-congˡ {Y k} (X-+ a e)) (K.sym (K.*-assoc (Y k) (X a) (X e)))

  X-≡ : ∀ {a c} → a ≡ c → X a ≈ᶠ X c
  X-≡ refl = K.refl

closure : ∀ i j → b i *ᶠ b j ≈ᶠ b (i + j) *ᶠ X (ceil i + ceil j ∸ ceil (i + j))
closure i j = K.trans (pair i j (ceil i) (ceil j))
  (K.trans (K.*-congˡ {Y (i + j)} (X-≡ (P.sym (NP.m+[n∸m]≡n (ceil-subadd i j)))))
  (split (i + j) (ceil (i + j)) (ceil i + ceil j ∸ ceil (i + j))))

-- u = y^m/x^d.
u : Frac
u = Y m *ᶠ X d

u-NonZero : NonZero u
u-NonZero = *-NonZero {Y m} {X d} (pow-NonZero {y} y≉0 m) (inv-NonZero (pow x d) (nz-x d))

ord-u : ord u ≡ + 0
ord-u = P.trans (ord-* (Y m) (X d) (pow-NonZero {y} y≉0 m) (inv-NonZero (pow x d) (nz-x d)))
  (P.trans (P.cong₂ ℤ._+_ (P.trans (ord-pow y y≉0 m) (P.cong (λ w → + m ℤ.* w) ord-y)) (ord-X d))
  (P.trans (P.cong (λ w → + m ℤ.* ℤ.- (+ d) ℤ.+ w) (ℤP.pos-* m d))
    (S.solve 2 (λ M D → M S.:* (S.:- D) S.:+ M S.:* D S.:= S.con (+ 0)) refl (+ m) (+ d))))

shift : ∀ k → b (k + m) ≈ᶠ u *ᶠ b k
shift k = K.trans (K.*-congˡ {Y (k + m)} (X-≡ (ceil-shift k)))
  (K.trans (K.*-cong (pow-+ y k m) (X-+ (ceil k) d))
  (K.trans (medial (Y k) (Y m) (X (ceil k)) (X d)) (K.*-comm (Y k *ᶠ X (ceil k)) (Y m *ᶠ X d))))

wrap : ∀ i j k → i + j ≡ m + k → b i *ᶠ b j ≈ᶠ (u *ᶠ b k) *ᶠ X (ceil i + ceil j ∸ (ceil k + d))
wrap i j k e = K.trans (pair i j (ceil i) (ceil j))
  (K.trans (K.*-congˡ {Y (i + j)} (X-≡ (P.sym (NP.m+[n∸m]≡n (ceil-wrap i j k e)))))
  (K.trans (split (i + j) (ceil k + d) (ceil i + ceil j ∸ (ceil k + d)))
  (K.*-congʳ {X (ceil i + ceil j ∸ (ceil k + d))} (K.trans (K.*-cong (Y-≡ ij) (X-≡ (P.sym (ceil-shift k)))) (shift k)))))
  where
  ij : i + j ≡ k + m
  ij = P.trans e (NP.+-comm m k)
  Y-≡ : ∀ {a c} → a ≡ c → Y a ≈ᶠ Y c
  Y-≡ refl = K.refl
