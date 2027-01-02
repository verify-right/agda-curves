{-# OPTIONS --safe --without-K #-}
-- Counting solutions of an equation on Fin-pairs is invariant under a bijection of the carrier.
--
-- (1) Lists. Two duplicate-free lists with the same members are permutations of each other
--     (`unique-set⇒↭`, a proof without K); hence `allFin m ↭ map e L` for a bijection e : Fin n → Fin m and a
--     duplicate-free list L containing every element of Fin n (`allFin-↭`).
-- (2) Pairs. The number of solutions of P in xs × ys is the sum over x ∈ xs of the number of y ∈ ys with P (x , y)
--     (`count-product`).
-- (3) Fields. Let K be a field on Fin n and e : Fin n ↔ Fin m. For a decidable P on Fin m × Fin m with
--     P (e x , e y) ⇔ (y·y ≡ f x) over K, the number of solutions of P in Fin m × Fin m is
--     Σ_{x ∈ K} #{y ∈ 0 ∷ K* : y·y = f x} (`Field.count-pairs`), the form in which
--     `LinearAlgebra.FiniteFieldQuadraticSum.affine-count` counts the affine points of y² = f(x);
--     `Field.count-pairs-ℤ` states it with the integer sum `Algebra.Properties.Monoid.Sum.sum`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.ListAction using (sum)
import Data.Nat.ListAction.Properties as SP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length; allFin; tabulate; cartesianProduct; [_])
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; ↭-sym; ↭-trans; ↭⇒↭ₛ)
import Data.List.Relation.Binary.Permutation.Propositional.Properties as PP
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PS
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as MP
open import Data.Product.Base using (∃; ∃₂; Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Function.Base using (_∘_; id; _|>_)
open import Function.Bundles using (_↔_; Inverse; _⇔_; mk⇔; Equivalence)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (does; does-⇔)
open import Relation.Unary using (Pred)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; setoid)
open import NumberTheory.TotientDivisorSum using (ind)
import LinearAlgebra.UniqueListCount as LC
import Algebra.Properties.Monoid.Sum ℤP.+-0-monoid as MS
import Algebra.Polynomial.Base
import LinearAlgebra.FiniteFieldTransport
import LinearAlgebra.FiniteFieldUnitsFin
open import LinearAlgebra.FiniteFieldUnits using (UnitList)

module Curves.AffineCountInvariance where

------------------------------------------------------------------------
-- (1) Duplicate-free lists with the same members are permutations.

module Lists {A : Set} where

  unique-set⇒↭ : ∀ {xs ys : List A} → Unique xs → Unique ys →
    (∀ {z} → z ∈ xs → z ∈ ys) → (∀ {z} → z ∈ ys → z ∈ xs) → xs ↭ ys
  unique-set⇒↭ {[]} {[]} _ _ _ _ = refl
  unique-set⇒↭ {[]} {y ∷ ys} _ _ _ ⊇ with ⊇ (here refl)
  ... | ()
  unique-set⇒↭ {x ∷ xs} {ys} (x∉ ∷ uxs) uys ⊆ ⊇ with MP.∈-∃++ (⊆ (here refl))
  ... | ys₁ , ys₂ , refl = ↭-trans (prep x (unique-set⇒↭ uxs uys′ ⊆′ ⊇′)) (↭-sym sh)
    where
    sh : ys₁ ++ x ∷ ys₂ ↭ x ∷ ys₁ ++ ys₂
    sh = PP.shift x ys₁ ys₂
    ux′ : Unique (x ∷ ys₁ ++ ys₂)
    ux′ = PS.Unique-resp-↭ (setoid A) (↭⇒↭ₛ sh) uys
    x∉′ : All.All (x ≢_) (ys₁ ++ ys₂)
    x∉′ with ux′
    ... | h ∷ _ = h
    uys′ : Unique (ys₁ ++ ys₂)
    uys′ with ux′
    ... | _ ∷ u = u
    ⊆′ : ∀ {z} → z ∈ xs → z ∈ ys₁ ++ ys₂
    ⊆′ z∈ with ∈-resp (⊆ (there z∈))
      where
      ∈-resp = PP.∈-resp-↭ sh
    ... | here refl = ⊥-elim (All.lookup x∉ z∈ refl)
    ... | there z∈′ = z∈′
    ⊇′ : ∀ {z} → z ∈ ys₁ ++ ys₂ → z ∈ xs
    ⊇′ z∈ with ⊇ (PP.∈-resp-↭ (↭-sym sh) (there z∈))
    ... | here refl = ⊥-elim (All.lookup x∉′ z∈ refl)
    ... | there z∈′ = z∈′

  -- A duplicate-free list containing all of Fin n, moved along a bijection e : Fin n ↔ Fin m, is a permutation of allFin m.
module Bij {n m : ℕ} (e : Fin n ↔ Fin m) where
  open Inverse e using () renaming (to to enc; from to dec)

  enc-injective : ∀ {x y} → enc x ≡ enc y → x ≡ y
  enc-injective {x} {y} h = trans (sym (Inverse.strictlyInverseʳ e x)) (trans (cong dec h) (Inverse.strictlyInverseʳ e y))

  allFin-↭ : ∀ {L : List (Fin n)} → Unique L → (∀ x → x ∈ L) → allFin m ↭ map enc L
  allFin-↭ {L} uL all = Lists.unique-set⇒↭ (UP.allFin⁺ m) (UP.map⁺ enc-injective uL) (λ {z} _ → back z)
    (λ {z} _ → MP.∈-allFin z)
    where
    back : ∀ z → z ∈ map enc L
    back z = subst-∈ (MP.∈-map⁺ enc (all (dec z))) (Inverse.strictlyInverseˡ e z)
      where
      subst-∈ : ∀ {a b} {xs : List (Fin m)} → a ∈ xs → a ≡ b → b ∈ xs
      subst-∈ h refl = h

------------------------------------------------------------------------
-- (2) Counting with decidable predicates.

module Count {A : Set} {P : Pred A _} (P? : ∀ x → Dec (P x)) where
  open LC {A} using (count)

  ind-map : A → ℕ
  ind-map x = ind (does (P? x))

  count≡sum : ∀ L → count P? L ≡ sum (map ind-map L)
  count≡sum [] = refl
  count≡sum (x ∷ L) = cong (ind-map x +_) (count≡sum L)

  count-↭ : ∀ {xs ys} → xs ↭ ys → count P? xs ≡ count P? ys
  count-↭ {xs} {ys} p = trans (count≡sum xs) (trans (SP.sum-↭ (PP.map⁺ ind-map p)) (sym (count≡sum ys)))

  count-++ : ∀ xs ys → count P? (xs ++ ys) ≡ count P? xs + count P? ys
  count-++ [] ys = refl
  count-++ (x ∷ xs) ys = trans (cong (ind-map x +_) (count-++ xs ys)) (sym (Data.Nat.Properties.+-assoc (ind-map x) _ _))
    where import Data.Nat.Properties

-- count over a mapped list.
count-map : ∀ {A B : Set} {P : Pred B _} (P? : ∀ x → Dec (P x)) (f : A → B) (L : List A) →
  LC.count {B} P? (map f L) ≡ LC.count {A} (λ x → P? (f x)) L
count-map P? f [] = refl
count-map P? f (x ∷ L) = cong (ind (does (P? (f x))) +_) (count-map P? f L)

-- Equivalent predicates have the same count.
count-cong : ∀ {A : Set} {P Q : Pred A _} (P? : ∀ x → Dec (P x)) (Q? : ∀ x → Dec (Q x)) → (∀ x → P x ⇔ Q x) →
  ∀ L → LC.count {A} P? L ≡ LC.count {A} Q? L
count-cong P? Q? iff [] = refl
count-cong P? Q? iff (x ∷ L) = cong₂ _+_ (cong ind (does-⇔ (iff x) (P? x) (Q? x))) (count-cong P? Q? iff L)

-- length of filter is the count.
length-filter : ∀ {A : Set} {P : A → Set} (P? : ∀ x → Dec (P x)) (L : List A) → length (filter P? L) ≡ LC.count {A} P? L
length-filter P? [] = refl
length-filter {A} {P} P? (x ∷ L) = go (P? x) refl
  where
  go : (d : Dec (P x)) → P? x ≡ d → length (filter P? (x ∷ L)) ≡ LC.count {A} P? (x ∷ L)
  go (yes p) eq = trans (cong length (LP.filter-accept P? {x} {L} p)) (cong suc (length-filter P? L))
    |> λ h → trans h (cong (λ b → ind (does b) + LC.count {A} P? L) (sym eq))
  go (no ¬p) eq = trans (cong length (LP.filter-reject P? {x} {L} ¬p)) (length-filter P? L)
    |> λ h → trans h (cong (λ b → ind (does b) + LC.count {A} P? L) (sym eq))

-- The solutions of P in xs × ys: the sum over x ∈ xs of the solutions with first coordinate x.
count-product : ∀ {A B : Set} {P : Pred (A × B) _} (P? : ∀ z → Dec (P z)) (xs : List A) (ys : List B) →
  LC.count {A × B} P? (cartesianProduct xs ys) ≡ sum (map (λ x → LC.count {B} (λ y → P? (x , y)) ys) xs)
count-product P? [] ys = refl
count-product P? (x ∷ xs) ys = trans (Count.count-++ P? (map (x ,_) ys) (cartesianProduct xs ys))
  (cong₂ _+_ (count-map P? (x ,_) ys) (count-product P? xs ys))

-- The integer sum over Fin n of a natural-number function is the sum over the list allFin n.
sum-allFin : ∀ n (g : Fin n → ℕ) → MS.sum {n} (λ i → ℤ.+ g i) ≡ ℤ.+ sum (map g (allFin n))
sum-allFin n g = trans (go n g) (cong (λ l → ℤ.+ sum l) (sym (LP.map-tabulate id g)))
  where
  go : ∀ n (g : Fin n → ℕ) → MS.sum {n} (λ i → ℤ.+ g i) ≡ ℤ.+ sum (tabulate g)
  go zero g = refl
  go (suc n) g = cong (λ z → ℤ.+ g zero ℤ.+ z) (go n (g ∘ suc))

------------------------------------------------------------------------
-- (3) Fields on Fin n transported along e : Fin n ↔ Fin m.

module Field {n m : ℕ}
  {_⊕_ _⊗_ : Fin n → Fin n → Fin n} {⊖_ : Fin n → Fin n} {𝟘 𝟙 : Fin n}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → Σ (Fin n) λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (e : Fin n ↔ Fin m) where

  open Bij e
  open Inverse e using () renaming (to to enc; from to dec)
  private
    module UK = LinearAlgebra.FiniteFieldUnitsFin isField inverse nontrivial
    module PK = Algebra.Polynomial.Base isField
  open UnitList UK.unitList using (nonzero; unique; complete)

  -- 𝟘 ∷ units lists every element once.
  zero∷units-unique : Unique (𝟘 ∷ UK.units)
  zero∷units-unique = All.map (λ nz e0 → nz (sym e0)) nonzero ∷ unique

  zero∷units-all : ∀ x → x ∈ (𝟘 ∷ UK.units)
  zero∷units-all x with x ≟ 𝟘
  ... | yes refl = here refl
  ... | no x≢0 = there (complete x≢0)

  allFin-unique-all : ∀ x → x ∈ allFin n
  allFin-unique-all = MP.∈-allFin

  -- The number of solutions of P in Fin m × Fin m, for P (e x , e y) ⇔ (y·y = f x).
  module _ {P : Pred (Fin m × Fin m) _} (P? : ∀ z → Dec (P z)) (fK : List (Fin n))
    (hP : ∀ x y → P (enc x , enc y) ⇔ (y ⊗ y ≡ PK.eval fK x)) where

    row : Fin m → ℕ
    row x = LC.count {Fin m} (λ y → P? (x , y)) (allFin m)

    -- Row at e x: y ranges over allFin m ↭ map enc (𝟘 ∷ units).
    row-enc : ∀ x → row (enc x) ≡ LC.count {Fin n} (λ y → (y ⊗ y) ≟ PK.eval fK x) (𝟘 ∷ UK.units)
    row-enc x = trans (Count.count-↭ (λ y → P? (enc x , y)) (allFin-↭ zero∷units-unique zero∷units-all))
      (trans (count-map (λ y → P? (enc x , y)) enc (𝟘 ∷ UK.units))
        (count-cong (λ y → P? (enc x , enc y)) (λ y → (y ⊗ y) ≟ PK.eval fK x) (λ y → hP x y) (𝟘 ∷ UK.units)))

    count-pairs : LC.count {Fin m × Fin m} P? (cartesianProduct (allFin m) (allFin m)) ≡
      sum (map (λ x → LC.count {Fin n} (λ y → (y ⊗ y) ≟ PK.eval fK x) (𝟘 ∷ UK.units)) (allFin n))
    count-pairs = trans (count-product P? (allFin m) (allFin m))
      (trans (SP.sum-↭ (PP.map⁺ row (allFin-↭ (UP.allFin⁺ n) allFin-unique-all)))
        (trans (cong sum (sym (LP.map-∘ {g = row} {f = enc} (allFin n))))
          (cong sum (LP.map-cong row-enc (allFin n)))))

    -- The same, as the integer sum over Fin n used by `LinearAlgebra.FiniteFieldQuadraticSum.affine-count`.
    count-pairs-ℤ : ℤ.+ LC.count {Fin m × Fin m} P? (cartesianProduct (allFin m) (allFin m)) ≡
      MS.sum {n} (λ x → ℤ.+ LC.count {Fin n} (λ y → (y ⊗ y) ≟ PK.eval fK x) (𝟘 ∷ UK.units))
    count-pairs-ℤ = trans (cong ℤ.+_ count-pairs)
      (sym (sum-allFin n (λ x → LC.count {Fin n} (λ y → (y ⊗ y) ≟ PK.eval fK x) (𝟘 ∷ UK.units))))
