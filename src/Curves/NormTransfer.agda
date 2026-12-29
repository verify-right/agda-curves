{-# OPTIONS --safe --without-K #-}
-- A denominator-cleared norm obstruction. If A^k = x I in rank r,
-- then k divides r v(x). In particular k = r l forces l | v(x).
-- Clearing a denominator multiplies x by a kth power, harmless at every place.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
open import Relation.Nullary using (¬_)
module Curves.NormTransfer {c ℓ} (C : CommutativeRing c ℓ) where

open CommutativeRing C hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility as D using (_∣_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; I; _·_; _≋_)
open import Matrix.Determinant C using (det; det-mul; det-identity; det-row-scale; ∏; det-cong)
open import Curves.NormMatrix C using (pw)
mp : ∀ {r} → Matrix r r → ℕ → Matrix r r
mp A zero = I
mp A (suc k) = A · mp A k

det-mp : ∀ {r} (A : Matrix r r) k → det (mp A k) ≈ pw (det A) k
det-mp {r} A zero = det-identity r
det-mp A (suc k) = trans (det-mul A (mp A k)) (*-congˡ (det-mp A k))

private
  constant : ∀ x r → ∏ {r} (λ _ → x) ≈ pw x r
  constant x zero = refl
  constant x (suc r) = *-congˡ (constant x r)

norm : ∀ {r} (A : Matrix r r) k x → mp A k ≋ (λ i j → x * I i j) →
       pw (det A) k ≈ pw x r
norm {r} A k x h = trans (sym (det-mp A k)) (trans (det-cong {r} {mp A k} {λ i j → x * I {r} i j} h)
  (trans (det-row-scale (λ _ → x) (I {r}))
    (trans (*-cong (constant x r) (det-identity r)) (*-identityʳ _))))

private
  cancel-rank : ∀ n l k e → suc k P.≡ suc n N.* l → suc k ∣ (suc n N.* e) → l ∣ e
  cancel-rank n l k e size (D.divides v eq) = D.divides v (NP.*-cancelˡ-≡ e (v N.* l) (suc n)
    (P.trans eq (P.trans (P.cong (v N.*_) size)
      (P.trans (P.sym (NP.*-assoc v (suc n) l))
        (P.trans (P.cong (N._* l) (NP.*-comm v (suc n))) (NP.*-assoc (suc n) v l))))))

module Place (dom : DecDomain C)
  (p : CommutativeRing.Carrier C) (nz : ¬ CommutativeRing._≈_ C p (CommutativeRing.0# C)) where
  import Curves.PlaceValuation C dom p nz as V
  open V using (Ex; Div)

  module At (eu : ∀ x y → Div (x * y) → Div x ⊎ Div y)
            (unit : ¬ Div 1#)
            (val : ∀ x → ¬ x ≈ 0# → Σ ℕ (λ v → Ex v x)) where
    power : ∀ x v → Ex v x → ∀ k → Ex (k N.* v) (pw x k)
    power x v e zero = 1# , sym (*-identityʳ _) , unit
    power x v e (suc k) = V.Ex-* eu {v} {k N.* v} {x} {pw x k} e (power x v e k)

    private
      strict : ∀ x y a b → Ex a x → Ex b y → x ≈ y → ¬ a N.< b
      strict x y a b u (z , h , _) eq lt = V.Ex-notB eu {a} {x} u
        (V.B-≤ eu {suc a} {b} {x} lt (z , trans eq h))

      unique : ∀ x y a b → Ex a x → Ex b y → x ≈ y → a P.≡ b
      unique x y a b u v eq with NP.<-cmp a b
      ... | tri< lt _ _ = ⊥-elim (strict x y a b u v eq lt)
      ... | tri≈ _ e _ = e
      ... | tri> _ _ gt = ⊥-elim (strict y x b a v u (sym eq) gt)

    rank-divides : ∀ {r} (A : Matrix r r) k x e → Ex e x →
      mp A (suc k) ≋ (λ i j → x * I i j) → suc k ∣ (r N.* e)
    rank-divides {r} A k x e ex h = D.divides v
      (P.trans (unique (pw x r) (pw (det A) (suc k)) (r N.* e) (suc k N.* v)
        u (power (det A) v ev (suc k)) eq) (NP.*-comm (suc k) v))
      where
      u : Ex (r N.* e) (pw x r)
      u = power x e ex r
      eq : pw x r ≈ pw (det A) (suc k)
      eq = sym (norm A (suc k) x h)
      nonzero : ¬ det A ≈ 0#
      nonzero z = V.Ex-notB eu {r N.* e} {pw x r} u
        (V.B-cong eu {suc (r N.* e)} {0#} {pw x r}
          (sym (trans eq (trans (*-congʳ z) (zeroˡ _)))) (V.B-zero eu {suc (r N.* e)}))
      v : ℕ
      v = Data.Product.Base.proj₁ (val (det A) nonzero)
      ev : Ex v (det A)
      ev = Data.Product.Base.proj₂ (val (det A) nonzero)

    transfer : ∀ {n} (A : Matrix (suc n) (suc n)) l k x e →
      suc k P.≡ suc n N.* l → Ex e x →
      mp A (suc k) ≋ (λ i j → x * I i j) → l ∣ e
    transfer {n} A l k x e size ex h = cancel-rank n l k e size (rank-divides {suc n} A k x e ex h)
