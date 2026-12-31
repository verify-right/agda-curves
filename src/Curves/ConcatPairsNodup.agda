{-# OPTIONS --safe --without-K #-}
-- No repetition for lists of pairs (i , b) built by concatenation over a list of first coordinates.
--
-- Statement (`concatMap-nodup`). Let fib : I → List B, and let `is : List I` have no repetition. If each
-- `fib i` has no repetition, then `concatMap (λ i → map (i ,_) (fib i)) is` has no repetition.
--
-- Proof, by induction on `is`. For the head i, the pairs (i, b) with b ∈ fib i are distinct among themselves,
-- since b ↦ (i, b) is injective. Each of them differs from every pair (i′, b′) with i′ ∈ tail: the first
-- coordinates differ, because i ≠ i′ (`AllPairs` of the head). Then `AllPairs.++⁺` joins the two parts.
--
-- Used by `Curves.ClosedPoints` for the list of closed points (p, h), with I = indices of p and B = indices of h.
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map; concatMap)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs as AP using (AllPairs)
import Data.List.Relation.Unary.AllPairs.Properties as APP

module Curves.ConcatPairsNodup {I B : Set} where

-- b ↦ (i , b) keeps a list without repetition free of repetition.
nodup-map : ∀ (i : I) (bs : List B) → AllPairs _≢_ bs → AllPairs _≢_ (map (i ,_) bs)
nodup-map i [] _ = AP.[]
nodup-map i (b ∷ bs) (nb AP.∷ ps) = AllP.map⁺ (All.map (λ {b′} ne eq → ne (cong proj₂ eq)) nb) AP.∷ nodup-map i bs ps

-- A pair (i , b) differs from every pair (i′ , b′) when i ≢ i′.
differ : ∀ {i i′ : I} (ne : i ≢ i′) (b : B) (bs : List B) → All ((i , b) ≢_) (map (i′ ,_) bs)
differ {i} {i′} ne b bs = AllP.map⁺ (All.universal (λ _ eq → ne (cong proj₁ eq)) bs)

-- The pairs (i , b) (b ∈ bs) differ from all pairs in the concatenation over the tail.
cross : ∀ (i : I) (b : B) (is : List I) (fib : I → List B) → All (i ≢_) is →
  All ((i , b) ≢_) (concatMap (λ i′ → map (i′ ,_) (fib i′)) is)
cross i b is fib ne = AllP.concat⁺ (AllP.map⁺ (All.map (λ {i′} ne′ → differ ne′ b (fib i′)) ne))

concatMap-nodup : ∀ (fib : I → List B) (is : List I) → AllPairs _≢_ is → (∀ i → AllPairs _≢_ (fib i)) →
  AllPairs _≢_ (concatMap (λ i → map (i ,_) (fib i)) is)
concatMap-nodup fib [] _ _ = AP.[]
concatMap-nodup fib (i ∷ is) (ne AP.∷ ps) fn = APP.++⁺ (nodup-map i (fib i) (fn i)) (concatMap-nodup fib is ps fn)
  (AllP.map⁺ (All.universal (λ b → cross i b is fib ne) (fib i)))
