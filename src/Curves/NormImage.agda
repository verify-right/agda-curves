{-# OPTIONS --safe --without-K #-}
-- A singular nonzero multiplication matrix gives a smaller representation
-- of Zᵐ = a. Coordinates have common denominator det S.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.NormImage {c ℓ} (R : CommutativeRing c ℓ) (dom : DecDomain R) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as N using (ℕ; suc; _<_; _≤_; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<)
open import Data.Vec.Base using (Vec; lookup; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; I; _≋_; sum; sum-cong-≋)
open import Matrix.Determinant R using (det)
open import Matrix.GramProjector R using (Cancel)
open import Matrix.SkeletonReconstruction R using (minor; scaled-skeleton; coordinates)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Curves.NormMatrix R using (M; pw)
open import Curves.NormTransfer R using (mp)
open import Curves.CyclicAction R using (scalar)
open import Curves.SingularImage R dom using (image)
import Curves.NormShift R as S
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)
open import Data.Empty using (⊥)

module _ (n : ℕ) (U : ℕ → Carrier) (g f a : Carrier) (ag : a * g ≈ f) where
  private
    W = M {suc n} U g f
    E = S.E n U g f a ag
    module Action {r} (p q : Vec (Fin (suc n)) r)
                  (h : ∀ i j → det (minor W (i ∷ p) (j ∷ q)) ≈ 0#) where
      d = det (minor W p q)
      Y : ℕ → Fin r → Carrier
      Y i b = E i (toℕ (lookup q b))
      sh : ∀ j → S.Shift n U g f a ag (toℕ (lookup q j))
      sh j = S.shift n U g f a ag _ (NP.≤-pred (toℕ<n (lookup q j)))
      l : Fin r → Fin (suc n)
      l j = proj₁ (sh j)
      s : Fin r → Carrier
      s j = proj₁ (proj₂ (sh j))
      X = coordinates W p q
      A : Matrix r r
      A b j = s j * X b (l j)

      span : ∀ i → i ≤ n → ∀ k → sum (λ b → Y i b * X b k) ≈ d * E i (toℕ k)
      span i le k = P.subst (λ t → sum (λ b → Y t b * X b k) ≈ d * E t (toℕ k))
        (toℕ-fromℕ< (s≤s le)) (scaled-skeleton W p q h (F.fromℕ< (s≤s le)) k)

      act : ∀ i → i ≤ n → ∀ j → sum (λ b → Y i b * A b j) ≈ d * (s j * E i (toℕ (l j)))
      act i le j = trans (sum-cong-≋ (λ b → swap (Y i b) (s j) (X b (l j))))
        (trans (sym (*-distribˡ-sum (s j) (λ b → Y i b * X b (l j))))
          (trans (*-congˡ (span i le (l j))) (swap (s j) d (E i (toℕ (l j))))))
        where
        swap : ∀ x y z → x * (y * z) ≈ y * (x * z)
        swap = solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl

      power : Cancel d → mp A (suc n) ≋ (λ i j → (a * pw d (suc n)) * I i j)
      power = scalar n d a A Y
        (λ i lt j → trans (act (suc i) lt j) (*-congˡ (proj₁ (proj₂ (proj₂ (sh j))) i lt)))
        (λ j → trans (act 0 N.z≤n j) (trans (*-congˡ (proj₂ (proj₂ (proj₂ (sh j))))) (sym (*-assoc _ _ _))))
        (λ b → toℕ (lookup p b)) (λ b → NP.≤-pred (toℕ<n (lookup p b)))

  nonsingular : (∀ x → ¬ x ≈ 0# → Cancel x) →
    (∀ r → 0 < r → r < suc n → ∀ d → ¬ d ≈ 0# → (A : Matrix r r) →
      mp A (suc n) ≋ (λ i j → (a * pw d (suc n)) * I i j) → ⊥) →
    ∀ i j → ¬ W i j ≈ 0# → ¬ det W ≈ 0#
  nonsingular can exclude i j nz sing with image W sing i j nz
  ... | r , pos , small , p , q , ne , h = exclude r pos small (det (minor W p q)) ne
    (Action.A p q h) (Action.power p q h (can _ ne))
