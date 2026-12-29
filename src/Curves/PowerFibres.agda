{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.PowerFibres {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Roots isField _≟_ as Roots
import LinearAlgebra.FieldIntegral isField inverse as FI
import Algebra.Polynomial.Degree isField _≟_ as PD
open import Polynomial.ListTaylor Ring using (pow)
open import Polynomial.ListRing Ring using (X-shift)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Data.Nat.Base as ℕ using (_≤_; _<_; z≤n; s≤s)
open import Data.List.Base using (List; []; _∷_; filter; allFin; length)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
private
  module F = CommutativeRing Ring
  module RD = Roots.Domain nontrivial FI.integral

import Curves.RootsOfUnity isField inverse nontrivial as RU
import Curves.SaturatedCover as Cover
import Data.Nat.Properties as N
import Data.Fin.Base as I
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; _×_)
open import Data.List.Base using (map)
open import Data.List.Properties using (length-tabulate; filter-none)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as M
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base using (_*_; _+_)

size : ℕ → Fin q → ℕ
size m a = length (filter (λ y → y ^ m ≟ a) (allFin q))

private
  upper : ∀ m a n → (∀ y → y ^ m ≡ a → y ^ suc n ≡ a) → size m a ≤ suc n
  upper m a n h = RD.roots-bound {(⊖ a) ∷ RU.Z n} {suc n} _
    (PD.degree-at (λ z → nontrivial (trans (sym (RU.Z-lead n)) z))
      (λ { (suc k) (s≤s lt) → RU.Z-above n k lt }))
    (APP.filter⁺ (λ y → y ^ m ≟ a) (UP.allFin⁺ q))
    (All.map (λ {y} e → trans (cong (λ t → (⊖ a) ⊕ t)
      (trans (cong (y ⊗_) (RU.eval-Z n y)) (h y e))) (F.-‿inverseˡ a))
      (AllP.all-filter (λ y → y ^ m ≟ a) (allFin q)))

  nzpow : ∀ y → y ≢ 𝟘 → ∀ m → y ^ m ≢ 𝟘
  nzpow y ne ℕ.zero = nontrivial
  nzpow y ne (suc m) = FI.integral ne (nzpow y ne m)

  unique : ∀ m y → y ^ m ≡ 𝟘 → y ^ 1 ≡ 𝟘
  unique m y e with y ≟ 𝟘
  ... | yes z = trans (F.*-identityʳ y) z
  ... | no ne = ⊥-elim (nzpow y ne m e)

  single : ∀ {k} → k ≡ 1 → (x y : Fin k) → x ≡ y
  single refl I.zero I.zero = refl
  single refl I.zero (I.suc ())
  single refl (I.suc ()) _

  positive : ∀ m E → suc (m * E) ≡ q → 1 ≤ E
  positive m ℕ.zero eq = ⊥-elim (nontrivial (single
    (trans (sym eq) (cong suc (N.*-zeroʳ m))) 𝟙 𝟘))
  positive m (suc E) eq = s≤s z≤n

module Fibres (m E : ℕ) (pos : 1 ≤ m) (eq : suc (m * E) ≡ q)
  (unit : ∀ y → y ≢ 𝟘 → (y ^ m) ^ E ≡ 𝟙) where
  private
    target : Maybe (Fin q) → Fin q
    target nothing = 𝟘
    target (just a) = a

    cap : Maybe (Fin q) → ℕ
    cap nothing = 1
    cap (just _) = m

    module C = Cover (λ b y → y ^ m ≡ target b) (λ b y → y ^ m ≟ target b) cap
    bs = nothing ∷ map just (RU.μ E)
    mem : ∀ a → a ^ E ≡ 𝟙 → just a ∈ bs
    mem a h = there (M.∈-map⁺ just (M.∈-filter⁺ (λ c → c ^ E ≟ 𝟙) (M.∈-allFin a) h))

    zero-pow : ∀ n → 1 ≤ n → 𝟘 ^ n ≡ 𝟘
    zero-pow (suc n) p = F.zeroˡ _

    hit : ∀ y → ∃ λ b → b ∈ bs × y ^ m ≡ target b
    hit y with y ≟ 𝟘
    ... | yes z = nothing , here refl , trans (cong (_^ m) z) (zero-pow m pos)
    ... | no ne = just (y ^ m) , mem _ (unit y ne) , refl

    le : ∀ b → size m (target b) ≤ cap b
    le nothing = upper m 𝟘 0 (unique m)
    le (just a) = bound m pos
      where
      bound : ∀ n → 1 ≤ n → size n a ≤ n
      bound (suc n) p = upper (suc n) a n (λ _ e → e)

    cost : ∀ xs → C.total (map just xs) cap ≡ length xs * m
    cost [] = refl
    cost (x ∷ xs) = cong (m +_) (cost xs)

    budget : C.total bs cap ≤ length (allFin q)
    budget = N.≤-trans (N.≤-reflexive (cong suc (cost (RU.μ E))))
      (N.≤-trans (s≤s (N.*-monoˡ-≤ m (RU.μ-bound E (positive m E eq))))
        (N.≤-reflexive (trans (cong suc (N.*-comm E m))
          (trans eq (sym (length-tabulate (λ x → x)))))))

    sat = C.saturated (allFin q) bs hit le budget

  one : size m 𝟘 ≡ 1
  one = sat nothing (here refl)

  full : ∀ a → a ^ E ≡ 𝟙 → size m a ≡ m
  full a h = sat (just a) (mem a h)

  empty : ∀ a → a ≢ 𝟘 → a ^ E ≢ 𝟙 → size m a ≡ 0
  empty a nz ne = cong length (filter-none (λ y → y ^ m ≟ a) (AllP.tabulate⁺ impossible))
    where
    impossible : ∀ y → y ^ m ≢ a
    impossible y e = ne (trans (cong (_^ E) (sym e)) (unit y
      (λ z → nz (trans (sym e) (trans (cong (_^ m) z) (zero-pow m pos))))))
