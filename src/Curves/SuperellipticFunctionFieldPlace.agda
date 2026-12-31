{-# OPTIONS --safe --without-K #-}
-- The pole order at infinity of y^m = f(x) is unique, for f of degree d with any leading coefficient.
--
-- Data. A commutative ring A over the finite field F (a ring homomorphism ι : F → A), 1 ≉ 0, a pole order W on A
-- (`Curves.WeightedBasisValuation.Valuation`), and x, y ∈ A with x ≉ 0, W x > 0, y^m = f(x), deg f = d > 0,
-- gcd(m, d) = 1. The coordinate ring F[x, y]/(y^m − f) is the main example; f need not be monic.
--
-- Results.
--   `orders`       W x = k·m and W y = k·d for one k > 0.
--   `combination`  a sum of terms c·x^i·y^j with c ∈ F^×, j < m and distinct (i, j) is not zero, and its order is
--                  k·w with w = i·m + j·d the largest weight that occurs.
-- Every element of F[x, y] is such a sum or zero, so W = k·ν with ν the weighted degree: W is determined by k.
-- `Curves.TwoMapInfinity.unique-pole` is the case of monic f and the ring `Curves.TwoMapSuperelliptic.R`.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 6.3.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (¬_)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.SuperellipticFunctionFieldPlace {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  {c ℓ} (A : CommutativeRing c ℓ)
  (ι : Fin (suc N) → CommutativeRing.Carrier A)
  (ι-hom : IsRingHomomorphism (CommutativeRing.rawRing (record { isCommutativeRing = isField }))
             (CommutativeRing.rawRing A) ι)
  (1≉0 : ¬ CommutativeRing._≈_ A (CommutativeRing.1# A) (CommutativeRing.0# A))
  (W : Valuation A)
  where

open import Data.Nat.Base using (zero; _+_; _*_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (divides)
open import Data.Nat.Coprimality using (coprime-divisor)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Polynomial.Base isField using (Poly; coeff; coeffs; at; const; _≈ₚ_; cons-cong)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; leading; unshift; constant-degree)
open import Curves.WeightedBasisValuation using (module Leading)

private
  F : CommutativeRing _ _
  F = record { isCommutativeRing = isField }
  module F = CommutativeRing F
  module ι = IsRingHomomorphism ι-hom

open CommutativeRing A renaming (_+_ to _⊞_; _*_ to _⊠_; refl to ≈-refl) hiding (zero)
open Valuation W renaming (ν to w)
open Leading A W using (sumBy; leading-term)
open import Polynomial.ListEval F A ι ι-hom using (evalφ; evalφ-cong)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)

private
  nz : Carrier → Set ℓ
  nz a = ¬ (a ≈ 0#)

w-one : w 1# ≡ 0
w-one = NP.+-cancelˡ-≡ (w 1#) _ _
  (P.trans (P.trans (P.sym (ν-* 1≉0 1≉0)) (ν-cong (*-identityˡ 1#))) (P.sym (NP.+-identityʳ _)))

private
  unit : ∀ a → a ≢ 𝟘 → nz (ι a) × w (ι a) ≡ 0
  unit a a≢0 = na , NP.m+n≡0⇒m≡0 _ (P.trans (P.sym (ν-* na nb)) (P.trans (ν-cong ab) w-one))
    where
    b = proj₁ (inverse a a≢0)
    ab : ι a ⊠ ι b ≈ 1#
    ab = trans (sym (ι.*-homo a b)) (trans (reflexive (P.cong ι (proj₂ (inverse a a≢0)))) ι.1#-homo)
    na : nz (ι a)
    na h = 1≉0 (trans (sym ab) (trans (*-congʳ h) (zeroˡ _)))
    nb : nz (ι b)
    nb h = 1≉0 (trans (sym ab) (trans (*-congˡ h) (zeroʳ _)))

  pow-nz : ∀ {a} → nz a → ∀ n → nz (a ^ n)
  pow-nz na zero = 1≉0
  pow-nz na (suc n) = *-nonzero na (pow-nz na n)

  w-pow : ∀ {a} → nz a → ∀ n → w (a ^ n) ≡ n * w a
  w-pow na zero = w-one
  w-pow {a} na (suc n) = P.trans (ν-* na (pow-nz na n)) (P.cong (w a +_) (w-pow na n))

module Curve (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f : Poly) (f-degree : Degree f d)
  (x y : Carrier) (x≉0 : ¬ (x ≈ 0#)) (x-pole : 0 < w x) (equation : y ^ suc m′ ≈ evalφ f x)
  where

  private
    m : ℕ
    m = suc m′
  open import Curves.SemigroupMembership m d (s≤s z≤n) cop using (rep-unique)

  -- W (p(x)) = deg p · W x, and p(x) is not zero.
  w-poly : ∀ p n → Degree p n → nz (evalφ p x) × w (evalφ p x) ≡ n * w x
  w-poly [] n D = ⊥-elim (leading D P.refl)
  w-poly (a ∷ p) zero D = (λ h → proj₁ u (trans (sym e) h)) , P.trans (ν-cong e) (proj₂ u)
    where
    u = unit a (leading D)
    e : evalφ (a ∷ p) x ≈ ι a
    e = trans (evalφ-cong {a ∷ p} {a ∷ []} x (cons-cong P.refl (constant-degree D)))
          (trans (+-congˡ (zeroʳ x)) (+-identityʳ (ι a)))
  w-poly (a ∷ p) (suc n) D with w-poly p n (unshift D) | a ≟ 𝟘
  ... | np , wp | yes a≡0 = (λ h → nxp (trans (sym e) h)) , P.trans (ν-cong e) wxp
    where
    nxp : nz (x ⊠ evalφ p x)
    nxp = *-nonzero x≉0 np
    wxp : w (x ⊠ evalφ p x) ≡ suc n * w x
    wxp = P.trans (ν-* x≉0 np) (P.cong (w x +_) wp)
    e : ι a ⊞ x ⊠ evalφ p x ≈ x ⊠ evalφ p x
    e = trans (+-congʳ (trans (reflexive (P.cong ι a≡0)) ι.0#-homo)) (+-identityˡ _)
  ... | np , wp | no a≢0 = proj₁ s , P.trans (proj₂ s) wxp
    where
    u = unit a a≢0
    nxp : nz (x ⊠ evalφ p x)
    nxp = *-nonzero x≉0 np
    wxp : w (x ⊠ evalφ p x) ≡ suc n * w x
    wxp = P.trans (ν-* x≉0 np) (P.cong (w x +_) wp)
    s = +-strict (proj₁ u) nxp (P.subst₂ _<_ (P.sym (proj₂ u)) (P.sym wxp) (NP.<-≤-trans x-pole (NP.m≤m+n (w x) (n * w x))))

  private
    y≉0 : nz y
    y≉0 h = proj₁ (w-poly f d f-degree) (trans (sym equation) (trans (*-congʳ h) (zeroˡ _)))

    relation : m * w y ≡ d * w x
    relation = P.trans (P.sym (w-pow y≉0 m)) (P.trans (ν-cong equation) (proj₂ (w-poly f d f-degree)))

  factor : Σ ℕ λ k → 0 < k × w x ≡ k * m
  factor with coprime-divisor cop (divides (w y) (P.trans (P.sym relation) (NP.*-comm m (w y))))
  ... | divides zero eq = ⊥-elim (NP.<-irrefl (P.sym eq) x-pole)
  ... | divides (suc k) eq = suc k , s≤s z≤n , eq

  k : ℕ
  k = proj₁ factor

  x-order : w x ≡ k * m
  x-order = proj₂ (proj₂ factor)

  y-order : w y ≡ k * d
  y-order = NP.*-cancelʳ-≡ (w y) (k * d) m (P.trans (NP.*-comm (w y) m) (P.trans relation (P.trans (P.cong (d *_) x-order)
    (solve 3 (λ d k m → d :* (k :* m) := (k :* d) :* m) refl d k m))))
    where open +-*-Solver

  orders : Σ ℕ λ k → 0 < k × w x ≡ k * m × w y ≡ k * d
  orders = k , proj₁ (proj₂ factor) , x-order , y-order

  record Term : Set where
    constructor term
    field
      scalar : Fin (suc N)
      i j : ℕ

  val : Term → Carrier
  val (term a i j) = ι a ⊠ (x ^ i ⊠ y ^ j)

  weight : Term → ℕ
  weight (term _ i j) = i * m + j * d

  Admissible : Term → Set
  Admissible (term a i j) = a ≢ 𝟘 × j < m

  Distinct : Term → Term → Set
  Distinct (term _ i j) (term _ i′ j′) = ¬ (i ≡ i′ × j ≡ j′)

  private
    w-term : ∀ t → Admissible t → nz (val t) × w (val t) ≡ k * weight t
    w-term (term a i j) (a≢0 , _) = *-nonzero (proj₁ u) nm , P.trans (ν-* (proj₁ u) nm)
      (P.trans (P.cong (_+ w (x ^ i ⊠ y ^ j)) (proj₂ u)) (P.trans (ν-* (pow-nz x≉0 i) (pow-nz y≉0 j))
      (P.trans (P.cong₂ _+_ (P.trans (w-pow x≉0 i) (P.cong (i *_) x-order)) (P.trans (w-pow y≉0 j) (P.cong (j *_) y-order)))
      (solve 5 (λ i j k m d → i :* (k :* m) :+ j :* (k :* d) := k :* (i :* m :+ j :* d)) refl i j k m d))))
      where
      open +-*-Solver
      u = unit a a≢0
      nm = *-nonzero (pow-nz x≉0 i) (pow-nz y≉0 j)

    different : ∀ s t → Admissible s → Admissible t → Distinct s t → w (val s) ≢ w (val t)
    different s@(term _ i j) t@(term _ i′ j′) as@(_ , j<m) at′@(_ , j′<m) dist eq = dist (proj₂ e , proj₁ e)
      where
      instance
        k≢0 : Data.Nat.Base.NonZero k
        k≢0 = Data.Nat.Base.>-nonZero (proj₁ (proj₂ factor))
      e = rep-unique {i} {i′} {j} {j′} j<m j′<m (NP.*-cancelˡ-≡ _ _ k
            (P.trans (P.sym (proj₂ (w-term s as))) (P.trans eq (proj₂ (w-term t at′)))))

    nz-all : ∀ {ts} → All Admissible ts → All (λ t → nz (val t)) ts
    nz-all [] = []
    nz-all (_∷_ {t} a as) = proj₁ (w-term t a) ∷ nz-all as

    row : ∀ {s ts} → Admissible s → All Admissible ts → All (Distinct s) ts → All (λ t → w (val s) ≢ w (val t)) ts
    row a [] [] = []
    row a (_∷_ {t} b bs) (p ∷ ps) = different _ t a b p ∷ row a bs ps

    pairs : ∀ {ts} → All Admissible ts → AllPairs Distinct ts → AllPairs (λ s t → w (val s) ≢ w (val t)) ts
    pairs [] [] = []
    pairs (a ∷ as) (d′ ∷ ds) = row a as d′ ∷ pairs as ds

    bounds : ∀ {ts T} → All Admissible ts → All (λ t → w (val t) ≤ T) ts → All (λ t → k * weight t ≤ T) ts
    bounds [] [] = []
    bounds (_∷_ {t} a as) (l ∷ ls) = P.subst (_≤ _) (proj₂ (w-term t a)) l ∷ bounds as ls

    attained : ∀ {ts T} → All Admissible ts → Any (λ t → w (val t) ≡ T) ts → Any (λ t → k * weight t ≡ T) ts
    attained (_∷_ {t} a as) (here q) = here (P.trans (P.sym (proj₂ (w-term t a))) q)
    attained (a ∷ as) (there q) = there (attained as q)

  combination : ∀ t ts → All Admissible (t ∷ ts) → AllPairs Distinct (t ∷ ts) →
    let v = sumBy val (t ∷ ts) in
    nz v × All (λ s → k * weight s ≤ w v) (t ∷ ts) × Any (λ s → k * weight s ≡ w v) (t ∷ ts)
  combination t ts adm dist with leading-term val t ts (nz-all adm) (pairs adm dist)
  ... | nzv , le , eq = nzv , bounds adm le , attained adm eq
