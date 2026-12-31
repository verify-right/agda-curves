{-# OPTIONS --safe --without-K #-}
-- Points of y^m = f(x): a solution (x, y), y^m = f(x), gives the ring map ev : F[x][y]/(y^m − f) → F,
-- v ↦ Σ_j v_j(x)·y^j (`Eval.ev-hom`), with ev ∘ ι = id on the constants (`Eval.ev-ι′`).  Also the embedding
-- ι : F → R (`ι-hom`).  No coprimality of m and d.
--
-- Proof of multiplicativity: ev(y·v) = y·ev v because y^m = f(x) (`ev-mu`); then ev(a·v) = Σ_j a_j(x) y^j ev v.
-- Moved from `Curves.TwoMapSuperellipticBound`, which re-exports it.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _<_; _≤_; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.SuperellipticPoint {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (below)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Data.Nat.Base using (zero; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ<; inject≤; cast; fromℕ; inject₁)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ<; inject≤-injective; any?; suc-injective; toℕ-injective; toℕ-inject≤; toℕ-cast; toℕ-fromℕ; toℕ-inject₁)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injective)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; lookup; filter; allFin; cartesianProduct)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as APP
open import Data.List.Relation.Unary.Any using (here; index)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-lookup)
open import Data.List.Relation.Unary.Any.Properties using (lookup-index)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; degree-cong)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)

private
  m : ℕ
  m = suc m′
  F : CommutativeRing _ _
  F = record { isCommutativeRing = isField }
  module F = CommutativeRing F
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R

open import Algebra.Properties.Ring F.ring using (-‿distribˡ-*)
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.Monoid.Sum R.+-monoid using () renaming (sum to sumR)
open import Algebra.Properties.CommutativeMonoid.Sum F.+-commutativeMonoid using (∑-distrib-+)
open import Algebra.Properties.Semiring.Sum F.semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.Semiring.Exp F.semiring using () renaming (_^_ to _^ᶠ_)
open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)
open import Algebra.Properties.Semiring.Mult R.semiring using () renaming (_×_ to _×ᴿ_)
open import Algebra.Properties.Semiring.Exp R.semiring using () renaming (_^_ to _^ᴿ_)
import Curves.FinSumHom F.+-monoid as SF

------------------------------------------------------------------------
-- The field inside the coordinate ring.

ι : Fin (suc N) → V
ι a = const a • 1v

private
  zeroc : const 𝟘 ≈ₚ []
  zeroc = coeffs λ { zero → refl ; (suc i) → refl }

-- Multiplication by a constant.
act-const : ∀ c v → act (c • 1v) v ≋ c • v
act-const c v j = PR.trans (act-comm (c • 1v) v j)
  (PR.trans (Linear.scale (act-linear v) c 1v j) (*-congʳ c (act-one v j)))

ι-hom : IsRingHomomorphism F.rawRing R.rawRing ι
ι-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ { refl j → PR.refl } }
          ; homo = λ a b j → *-distribʳ (const a) (const b) (1v j) }
        ; ε-homo = λ j → zero-* (1v j) zeroc }
      ; *-homo = λ a b j → PR.sym (PR.trans (act-const (const a) (ι b) j)
          (PR.trans (PR.sym (*-assoc (const a) (const b) (1v j))) (*-congˡ (1v j) (PR.trans (*-comm (const a) (const b))
            (PR.trans (*-const (const b) a) (cons-cong refl PR.refl)))))) }
    ; 1#-homo = λ j → *-identityˡ (1v j) }
  ; -‿homo = λ a j → neg* (const a) (1v j) }
  where
  neg* : ∀ p q → (-ₚ p) *ₚ q ≈ₚ -ₚ (p *ₚ q)
  neg* p q = PR.trans (*-comm (-ₚ p) q) (PR.trans (*-neg q p) (neg-cong (*-comm q p)))

1≉0 : ¬ (1v ≋ 0v)
1≉0 h = nontrivial (at (h zero) 0)

------------------------------------------------------------------------
-- Evaluation at a point.

OnCurve : Fin (suc N) × Fin (suc N) → Set
OnCurve (x , y) = y ^ᶠ m ≡ eval f x

module Eval (x y : Fin (suc N)) (on : OnCurve (x , y)) where
  yp : Fin m → Fin (suc N)
  yp j = y ^ᶠ toℕ j

  ev : V → Fin (suc N)
  ev v = sumF (λ j → eval (v j) x ⊗ yp j)

  ev-cong : ∀ {u v} → u ≋ v → ev u ≡ ev v
  ev-cong {u} {v} h = SF.sum-cong {m} {λ j → eval (u j) x ⊗ yp j} {λ j → eval (v j) x ⊗ yp j}
    (λ j → P.cong (_⊗ yp j) (eval-cong x (h j)))

  ev-+ : ∀ u v → ev (u ⊞ v) ≡ ev u ⊕ ev v
  ev-+ u v = P.trans (SF.sum-cong {m} {λ j → eval ((u ⊞ v) j) x ⊗ yp j} {λ j → (eval (u j) x ⊗ yp j) ⊕ (eval (v j) x ⊗ yp j)}
      (λ j → P.trans (P.cong (_⊗ yp j) (eval-+ (u j) (v j) x)) (F.distribʳ (yp j) (eval (u j) x) (eval (v j) x))))
    (∑-distrib-+ (λ j → eval (u j) x ⊗ yp j) (λ j → eval (v j) x ⊗ yp j))

  ev-scale : ∀ c v → ev (c • v) ≡ eval c x ⊗ ev v
  ev-scale c v = P.trans (SF.sum-cong {m} {λ j → eval ((c • v) j) x ⊗ yp j} {λ j → eval c x ⊗ (eval (v j) x ⊗ yp j)}
      (λ j → P.trans (P.cong (_⊗ yp j) (eval-* c (v j) x)) (F.*-assoc (eval c x) (eval (v j) x) (yp j))))
    (P.sym (*-distribˡ-sum (eval c x) (λ j → eval (v j) x ⊗ yp j)))

  ev-0 : ev 0v ≡ 𝟘
  ev-0 = SF.sum-zero {m} {λ j → eval (0v j) x ⊗ yp j} (λ j → F.zeroˡ (yp j))

  -- Multiplication by y in the ring is multiplication by y at the point, because y^m = f(x).
  ev-mu : ∀ v → ev (mu v) ≡ y ⊗ ev v
  ev-mu v = P.trans (P.cong₂ _⊕_ head tail) (P.sym (P.trans (P.cong (y ⊗_) (sum-last (λ j → eval (v j) x ⊗ yp j)))
    (P.trans (F.distribˡ y _ _) (P.cong (_⊕ (y ⊗ rest)) refl))))
    where
    open import Algebra.Properties.Monoid.Sum F.+-monoid using (sum-init-last)
    L = fromℕ m′
    rest = sumF (λ j → eval (v (inject₁ j)) x ⊗ yp (inject₁ j))
    sum-last : ∀ (h : Fin m → Fin (suc N)) → sumF h ≡ h L ⊕ sumF (λ j → h (inject₁ j))
    sum-last h = P.trans (sum-init-last h) (F.+-comm _ (h L))
    shuffle : ∀ a b → y ⊗ (a ⊗ b) ≡ a ⊗ (y ⊗ b)
    shuffle a b = P.trans (P.sym (F.*-assoc y a b)) (P.trans (P.cong (_⊗ b) (F.*-comm y a)) (F.*-assoc a y b))
    head : eval (f *ₚ v L) x ⊗ yp zero ≡ y ⊗ (eval (v L) x ⊗ yp L)
    head = P.trans (F.*-identityʳ _) (P.trans (eval-* f (v L) x) (P.trans (P.cong (_⊗ eval (v L) x) (P.sym on))
      (P.trans (F.*-comm _ _) (P.sym (P.trans (shuffle (eval (v L) x) (yp L))
        (P.cong (λ n → eval (v L) x ⊗ (y ⊗ (y ^ᶠ n))) (toℕ-fromℕ m′)))))))
    tail : sumF (λ j → eval (v (inject₁ j)) x ⊗ yp (suc j)) ≡ y ⊗ rest
    tail = P.trans (SF.sum-cong {m′} {λ j → eval (v (inject₁ j)) x ⊗ yp (suc j)} {λ j → y ⊗ (eval (v (inject₁ j)) x ⊗ yp (inject₁ j))}
        (λ j → P.trans (P.cong (λ n → eval (v (inject₁ j)) x ⊗ (y ⊗ (y ^ᶠ n))) (P.sym (toℕ-inject₁ j)))
               (P.sym (shuffle (eval (v (inject₁ j)) x) (yp (inject₁ j))))))
      (P.sym (*-distribˡ-sum y (λ j → eval (v (inject₁ j)) x ⊗ yp (inject₁ j))))

  ev-mu^ : ∀ n v → ev (mu^ n v) ≡ (y ^ᶠ n) ⊗ ev v
  ev-mu^ zero v = P.sym (F.*-identityˡ _)
  ev-mu^ (suc n) v = P.trans (ev-mu (mu^ n v)) (P.trans (P.cong (y ⊗_) (ev-mu^ n v)) (P.sym (F.*-assoc _ _ _)))

  ev-Σ : ∀ {n} (h : Fin n → V) → ev (Σv h) ≡ sumF (λ i → ev (h i))
  ev-Σ {zero} h = ev-0
  ev-Σ {suc n} h = P.trans (ev-+ (h zero) (Σv (λ i → h (suc i)))) (P.cong (ev (h zero) ⊕_) (ev-Σ (λ i → h (suc i))))

  ev-act : ∀ a b → ev (act a b) ≡ ev a ⊗ ev b
  ev-act a b = P.trans (ev-Σ (λ j → a j • mu^ (toℕ j) b)) (P.trans
    (SF.sum-cong {m} {λ j → ev (a j • mu^ (toℕ j) b)} {λ j → (eval (a j) x ⊗ yp j) ⊗ ev b}
      (λ j → P.trans (ev-scale (a j) (mu^ (toℕ j) b)) (P.trans (P.cong (eval (a j) x ⊗_) (ev-mu^ (toℕ j) b)) (P.sym (F.*-assoc _ _ _)))))
    (P.sym (*-distribʳ-sum (ev b) (λ j → eval (a j) x ⊗ yp j))))

  ev-1 : ev 1v ≡ 𝟙
  ev-1 = P.trans (P.cong₂ _⊕_ (P.trans (F.*-identityʳ _) (eval-const 𝟙 x))
      (SF.sum-zero {m′} {λ j → eval (1v (suc j)) x ⊗ yp (suc j)} (λ j → F.zeroˡ _))) (F.+-identityʳ _)

  ev-ι : ∀ c → ev (ι c) ≡ c
  ev-ι c = P.trans (ev-scale (const c) 1v) (P.trans (P.cong₂ _⊗_ (eval-const c x) ev-1) (F.*-identityʳ c))

  ev-neg : ∀ v → ev (R.-_ v) ≡ ⊖ (ev v)
  ev-neg v = P.trans (SF.sum-cong {m} {λ j → eval (-ₚ (v j)) x ⊗ yp j} {λ j → ⊖ (eval (v j) x ⊗ yp j)}
      (λ j → P.trans (P.cong (_⊗ yp j) (eval-neg (v j) x)) (P.sym (-‿distribˡ-* _ _))))
    (negate (λ j → eval (v j) x ⊗ yp j))
    where
    open import Algebra.Properties.Ring F.ring using (-‿+-comm; -0#≈0#)
    negate : ∀ {n} (h : Fin n → Fin (suc N)) → sumF (λ i → ⊖ (h i)) ≡ ⊖ (sumF h)
    negate {zero} h = P.sym -0#≈0#
    negate {suc n} h = P.trans (P.cong ((⊖ (h zero)) ⊕_) (negate (λ i → h (suc i)))) (-‿+-comm _ _)

  ev-hom : IsRingHomomorphism R.rawRing F.rawRing ev
  ev-hom = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = ev-cong }
            ; homo = ev-+ }
          ; ε-homo = ev-0 }
        ; *-homo = ev-act }
      ; 1#-homo = ev-1 }
    ; -‿homo = ev-neg
    }

  ev-ι′ : ∀ c → ev (ι c) ≡ c
  ev-ι′ = ev-ι
