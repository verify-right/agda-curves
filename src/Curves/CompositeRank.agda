{-# OPTIONS --safe --without-K #-}
-- A rational matrix with mth power f I has dimension divisible by m.
-- A is its numerator and b its nonzero common denominator.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.CompositeRank {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Data.Fin.Properties using (_≟_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
private module C = CommutativeRing polyRing
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import Curves.OddPlace {n} isField inverse nontrivial as OP
import Curves.PolynomialDegree Ring OP.dom as D1
import Curves.PlaceExistence Ring OP.dom as PE
import Curves.GoodPlaceDeterminant Ring OP.dom as GP
import Curves.NormTransfer polyRing as T
open import Curves.NormMatrix polyRing using (pw)
open import Matrix.Base C.semiring using (Matrix; I; _≋_)
open import Curves.RankDivisibility using (Tests; rank-multiple)
import Data.Nat.Divisibility as D
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as P
open P using (subst; sym)
open import Data.Nat.Primality using (Prime; prime⇒nonTrivial; euclidsLemma)
open import Data.Nat.Base using (nonTrivial⇒n>1)

Primitive : ℕ → Poly → Set
Primitive m f = ∀ l → Prime l → l D.∣ m → ∀ c g → ¬ f ≈ₚ c · pw g l

module _ {r} (k : ℕ) (f u b : Poly) (du : D1.Degree u 0) (nb : ¬ b ≈ₚ C.0#)
         (A : Matrix r r)
         (eq : T.mp A (suc k) ≋ (λ i j → ((f *ₚ u) *ₚ pw b (suc k)) *ₚ I i j)) where

  module Witness where
    test : ∀ l → l D.∣ suc k → OP.Place l f →
      ∃ λ e → l D.∤ e × suc k D.∣ r * e
    test l lm (p , d , Dp , irr , a , na , y , fy , nd) =
      a + suc k * v , (λ le → na (D.∣m+n∣n⇒∣m {m = a} {suc k * v} le (D.∣m⇒∣m*n v lm))) ,
      N.rank-divides {r} A k ((f *ₚ u) *ₚ pw b (suc k)) (a + suc k * v) ex eq
      where
      dp = OP.toD1 Dp
      import Curves.PlaceValuation polyRing D1.polyDomain p (PE.p≉0 p d dp) as V
      eu : ∀ x y → V.Div (x *ₚ y) → V.Div x ⊎ V.Div y
      eu x y (z , h) with IP.euclid Dp (s≤s z≤n) irr x y (divides z h)
      ... | inj₁ (divides w q) = inj₁ (w , q)
      ... | inj₂ (divides w q) = inj₂ (w , q)
      dd : ∀ x → Dec (V.Div x)
      dd x with PDiv.dec∣ p x (PD.degree-nonzero Dp)
      ... | yes (divides z q) = yes (z , q)
      ... | no h = no λ { (z , q) → h (divides z q) }
      val : ∀ x → ¬ x ≈ₚ C.0# → Σ ℕ (λ v → V.Ex v x)
      val x nz with GP.vx p d dp eu dd x
      ... | inj₁ h = ⊥-elim (nz h)
      ... | inj₂ h = h
      module N = T.Place.At D1.polyDomain p (PE.p≉0 p d dp) eu (GP.p∤1 p d dp eu dd) val
      v : ℕ
      v = proj₁ (val b nb)
      ef : V.Ex a f
      ef = y , fy , λ { (z , h) → nd (divides z h) }
      unit : V.Ex 0 u
      unit = u , C.sym (C.*-identityʳ u) , GP.p∤deg0 p d dp eu dd du
      ex : V.Ex (a + suc k * v) ((f *ₚ u) *ₚ pw b (suc k))
      ex = V.Ex-* eu {a} {suc k * v} {f *ₚ u} {pw b (suc k)}
        (change (V.Ex-* eu {0} {a} {u} {f} unit ef))
        (N.power b v (proj₂ (val b nb)) (suc k))
        where
        change : V.Ex a (u *ₚ f) → V.Ex a (f *ₚ u)
        change (z , h , w) = z , C.trans (C.*-comm f u) h , w

  composite-rank : ∀ {d} → D1.Degree f d → Primitive (suc k) f → suc k D.∣ r
  composite-rank {d} df h = rank-multiple k r λ l pr lm →
    Witness.test l lm (OP.place-any l (nonTrivial⇒n>1 l ⦃ prime⇒nonTrivial pr ⦄) d f (OP.fromD1 df) (h l pr lm))

-- A degree-t factor at a prime step over a degree-N field would
-- give a multiplication matrix in dimension N t. One place suffices
-- here, even when the previous degree is divisible by the same prime.
prime-step : ∀ n′ l k t → Prime l → suc k ≡ suc n′ * l →
  ∀ f u b → D1.Degree u 0 → ¬ b ≈ₚ C.0# → OP.Place l f →
  (A : Matrix (suc n′ * t) (suc n′ * t)) →
  T.mp A (suc k) ≋ (λ i j → ((f *ₚ u) *ₚ pw b (suc k)) *ₚ I i j) → l D.∣ t
prime-step n′ l k t pr size f u b du nb place A eq
  = finish (Witness.test {suc n′ * t} k f u b du nb A eq l
      (subst (l D.∣_) (sym size) (D.n∣m*n (suc n′))) place)
  where
  finish : (∃ λ e → l D.∤ e × suc k D.∣ (suc n′ * t) * e) → l D.∣ t
  finish (e , ne , d) with euclidsLemma t e pr
    (D.*-cancelˡ-∣ {l} {t * e} (suc n′)
      (subst ((suc n′ * l) D.∣_) (NP.*-assoc (suc n′) t e)
        (subst (D._∣ ((suc n′ * t) * e)) size d)))
  ... | inj₁ lt = lt
  ... | inj₂ le = ⊥-elim (ne le)

import Curves.NormImage polyRing D1.polyDomain as NI
import Curves.NormMatrix polyRing as NM
import Curves.MonicNonSquare Ring OP.dom as MS
import Polynomial.ListRing Ring as X
open import Matrix.Determinant polyRing using (det)
open import Data.Nat.Divisibility using (∣⇒≤)
open import Data.Fin.Base as Fin using (fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.List.Base using ([])
open import Data.Empty using (⊥)
private module F = CommutativeRing Ring

module _ (k : ℕ) (f : Poly) {d} (df : D1.Degree f d) (prim : Primitive (suc k) f) where
  private
    m = suc k
    exclude : ∀ u → D1.Degree u 0 → ∀ r → 0 < r → r < m → ∀ b → ¬ b ≈ₚ [] →
      (A : Matrix r r) → T.mp A m ≋ (λ i j → ((f *ₚ u) *ₚ NM.pw b m) *ₚ I i j) → ⊥
    exclude u du (suc r) pos lt b nb A eq = NP.<⇒≱ lt
      (∣⇒≤ (composite-rank {suc r} k f u b du nb A eq df prim))

  at-point : ∀ (U : ℕ → Poly) g → g ≢ 𝟘 → ∀ h → h ≈ₚ f →
    det (NM.M {m} U (X.const g) h) ≈ₚ [] → ∀ i → i < m → U i ≈ₚ []
  at-point U g ng h hf sing i lt with D1.decZero (U i) | inverse g ng
  ... | yes z | _ = z
  ... | no nz | u , gu = ⊥-elim (NI.nonsingular k U (X.const g) h (f *ₚ X.const u) ag
    (λ x nx → MS.cancel x _ _ nx) (exclude (X.const u) du)
    (fromℕ< lt) Fin.zero nonzero sing)
    where
    nu : u ≢ 𝟘
    nu e = nontrivial (P.trans (P.sym gu) (P.trans (P.cong (g ⊗_) e) (F.zeroʳ g)))
    du : D1.Degree (X.const u) 0
    du = D1.degree-at nu (λ { (suc n) _ → P.refl })
    inv : (X.const u *ₚ X.const g) ≈ₚ C.1#
    inv = C.trans (X.*-const (X.const u) g) (C.reflexive (P.cong X.const gu))
    ag : (f *ₚ X.const u) *ₚ X.const g ≈ₚ h
    ag = C.trans (C.*-assoc f (X.const u) (X.const g)) (C.trans (C.*-cong (C.refl {f}) inv) (C.trans (C.*-identityʳ f) (C.sym hf)))
    nonzero : ¬ NM.M {m} U (X.const g) h (fromℕ< lt) Fin.zero ≈ₚ []
    nonzero z = D1.integralₚ {U i} {X.const g} nz (λ e → ng (X.at e 0))
      (P.subst (λ t → (U t *ₚ X.const g) ≈ₚ []) (toℕ-fromℕ< lt) z)
