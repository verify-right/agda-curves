{-# OPTIONS --safe --without-K #-}
-- A scaled cyclic shift on a spanning family of rows determines a
-- scalar matrix power. Only one selected square minor needs cancellation.
open import Algebra.Bundles using (CommutativeRing)
module Curves.CyclicAction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; ·-assoc; ·-cong; ≋-refl; ≋-sym; ≋-trans; delta-right)
open import Matrix.GramProjector R using (Cancel; _⋆_; ⋆-cancel; ·-⋆ˡ; ·-⋆ʳ; scalar-left)
open import Matrix.CoAdjugate R using (left-coadjugate; coadj)
open import Matrix.Determinant R using (det)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
import Relation.Binary.PropositionalEquality as P
open import Curves.NormMatrix R using (pw; pw-+)
open import Curves.NormTransfer R using (mp)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

module _ {r} (n : ℕ) (d a : Carrier) (A : Matrix r r) (Y : ℕ → Fin r → Carrier) where
  run : ℕ → ℕ → Fin r → Carrier
  run i t j = sum (λ b → Y i b * mp A t b j)

  module _ (next : ∀ i → i N.< n → ∀ j → sum (λ b → Y (suc i) b * A b j) ≈ d * Y i j)
           (wrap : ∀ j → sum (λ b → Y 0 b * A b j) ≈ (d * a) * Y n j) where
    private
      step : ∀ i k s → (∀ j → sum (λ b → Y i b * A b j) ≈ s * Y k j) → ∀ t j →
        run i (suc t) j ≈ s * run k t j
      step i k s h t j = trans (sym (·-assoc B A (mp A t) fz j))
        (trans (sum-cong-≋ (λ l → trans (*-congʳ (h l)) (*-assoc s (Y k l) (mp A t l j))))
          (sym (*-distribˡ-sum s (λ l → Y k l * mp A t l j))))
        where
        B : Matrix 1 r
        B _ = Y i

      down : ∀ b i t → b N.+ i ≤ n → ∀ j →
        run (b N.+ i) (b N.+ t) j ≈ pw d b * run i t j
      down zero i t le j = sym (*-identityˡ _)
      down (suc b) i t le j = trans (step (suc (b N.+ i)) (b N.+ i) d (next _ le) (b N.+ t) j)
        (trans (*-congˡ (down b i t (NP.≤-trans (NP.n≤1+n _) le) j)) (sym (*-assoc _ _ _)))

    cycle : ∀ i → i ≤ n → ∀ j → run i (suc n) j ≈ (a * pw d (suc n)) * Y i j
    cycle i le j = trans (reflexive (P.cong₂ (λ x t → run x t j) (P.sym (NP.+-identityʳ i)) (P.sym et)))
      (trans (down i 0 (suc b) (P.subst (_≤ n) (P.sym (NP.+-identityʳ i)) le) j)
        (trans (*-congˡ (step 0 n (d * a) wrap b j))
          (trans (*-congˡ (*-congˡ tail)) combine)))
      where
      b = n ∸ i
      e = NP.m+[n∸m]≡n le
      et = P.trans (NP.+-suc i b) (P.cong suc e)
      tail : run n b j ≈ pw d b * Y i j
      tail = trans (reflexive (P.cong₂ (λ x t → run x t j)
        (P.sym (P.trans (NP.+-comm b i) e)) (P.sym (NP.+-identityʳ b))))
        (trans (down b i 0 (NP.≤-reflexive (P.trans (NP.+-comm b i) e)) j)
          (*-congˡ (delta-right j (Y i))))
      combine : pw d i * ((d * a) * (pw d b * Y i j)) ≈ (a * pw d (suc n)) * Y i j
      combine = trans (solve 5 (λ x y z u v → x :* ((y :* z) :* (u :* v)) := (z :* (y :* (x :* u))) :* v)
        refl (pw d i) d a (pw d b) (Y i j))
        (*-congʳ (*-congˡ (*-congˡ (trans (sym (pw-+ d i b)) (reflexive (P.cong (pw d) e))))))

    scalar : (p : Fin r → ℕ) → (∀ i → p i ≤ n) → Cancel (det (λ i → Y (p i))) →
      mp A (suc n) ≋ ((a * pw d (suc n)) ⋆ I)
    scalar p le can = ⋆-cancel can (≋-trans (≋-sym (cancel-left (mp A (suc n))))
      (≋-trans (·-cong {A = coadj B} ≋-refl same) (cancel-left (s ⋆ I))))
      where
      B : Matrix r r
      B i = Y (p i)
      s = a * pw d (suc n)
      same : B · mp A (suc n) ≋ B · (s ⋆ I)
      same i j = trans (cycle (p i) (le i) j)
        (sym (trans (·-⋆ˡ s B I i j) (*-congˡ (delta-right j (B i)))))
      cancel-left : ∀ (X : Matrix r r) → coadj B · (B · X) ≋ (det B ⋆ X)
      cancel-left X = ≋-trans (≋-sym (·-assoc (coadj B) B X))
        (≋-trans (·-cong (left-coadjugate B) ≋-refl) (scalar-left (det B) X))
