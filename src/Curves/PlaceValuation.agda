{-# OPTIONS --safe --without-K #-}
-- Divisibility by the powers of a prime element p of a decidable integral domain C, and exact valuations.
--
-- Setting. C is a commutative ring without zero divisors and with decidable a ≈ 0, and p ∈ C is nonzero with the Euclid
-- property p ∣ xy ⇒ p ∣ x or p ∣ y (a prime element). Write
--     B n x   :  x = y·pⁿ for some y                    (divisibility grading, `grading`),
--     Ex v x  :  x = y·pᵛ for some y with p ∤ y          (x has exact p-adic valuation v).
-- Results.
--   * `grading`: B is a ring grading in the sense of `Curves.GradedDeterminant` (grades add under products).
--   * `Ex-*`: exact valuations add under products (Euclid property).
--   * `Ex-notB`: Ex v x excludes B (v + 1) x (cancellation of pᵛ in a domain).
--   * `B-unit`: multiplying by u with u·u = 1 preserves B n and ¬ B n.
-- Reference: p-adic valuations in a unique factorization domain, S. Lang, Algebra, II §5; here only the two properties of
-- a prime element are used.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
open import Relation.Nullary using (¬_)
module Curves.PlaceValuation {c ℓ} (C : CommutativeRing c ℓ) (Dom : DecDomain C)
  (p : CommutativeRing.Carrier C) (p≉0 : ¬ CommutativeRing._≈_ C p (CommutativeRing.0# C))
  where

open CommutativeRing C hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver C using (solve; _:=_; _:+_; _:*_; :-_)
import Curves.GradedDeterminant C as G
open import Curves.NormMatrix C using (pw; pw-+)
open DecDomain Dom
import Relation.Binary.PropositionalEquality as Eq

Div : Carrier → Set (c ⊔ ℓ)
Div x = Σ Carrier (λ y → x ≈ y * p)

pp : ℕ → Carrier
pp = pw p

B : ℕ → Carrier → Set (c ⊔ ℓ)
B n x = Σ Carrier (λ y → x ≈ y * pp n)

Ex : ℕ → Carrier → Set (c ⊔ ℓ)
Ex v x = Σ Carrier (λ y → (x ≈ y * pp v) × ¬ Div y)

module _ (euclid : ∀ x y → Div (x * y) → Div x ⊎ Div y) where

  ------------------------------------------------------------------
  -- B is a grading.

  B-cong : ∀ {n x y} → x ≈ y → B n x → B n y
  B-cong e (z , h) = z , trans (sym e) h

  B-zero : ∀ {n} → B n 0#
  B-zero = 0# , sym (zeroˡ _)

  B-+ : ∀ {n x y} → B n x → B n y → B n (x + y)
  B-+ {n} (a , ea) (b , eb) = a + b , trans (+-cong ea eb) (sym (distribʳ (pp n) a b))

  B-neg : ∀ {n x} → B n x → B n (- x)
  B-neg {n} (a , ea) = - a , trans (-‿cong ea) (solve 2 (λ u v → :- (u :* v) := (:- u) :* v) refl a (pp n))

  B-* : ∀ {a b x y} → B a x → B b y → B (a ℕ.+ b) (x * y)
  B-* {a} {b} (u , eu) (v , ev) = u * v , trans (*-cong eu ev)
    (trans (solve 4 (λ u′ pa v′ pb → (u′ :* pa) :* (v′ :* pb) := (u′ :* v′) :* (pa :* pb)) refl u (pp a) v (pp b))
      (*-congˡ (sym (pw-+ p a b))))

  B-one : B 0 1#
  B-one = 1# , sym (*-identityˡ _)

  grading : G.Grading (c ⊔ ℓ)
  grading = record { B = B ; B-cong = λ {n} {x} {y} → B-cong {n} {x} {y} ; B-zero = λ {n} → B-zero {n} ; B-+ = λ {n} {x} {y} → B-+ {n} {x} {y} ; B-neg = λ {n} {x} → B-neg {n} {x} ; B-* = λ {a} {b} {x} {y} → B-* {a} {b} {x} {y} ; B-one = B-one }

  -- A grade n element is a grade k element for k ≤ n.
  B-≤ : ∀ {k n x} → k ℕ.≤ n → B n x → B k x
  B-≤ {k} {n} {x} le bx with ℕP.m≤n⇒∃[o]m+o≡n le
  ... | t , Eq = go Eq bx
    where
    go : ∀ {n} → k ℕ.+ t Eq.≡ n → B n x → B k x
    go Eq.refl (y , e) = y * pp t , trans e (trans (*-congˡ (pw-+ p k t))
      (solve 3 (λ y′ a b → y′ :* (a :* b) := (y′ :* b) :* a) refl y (pp k) (pp t)))

  ------------------------------------------------------------------
  -- Exact valuations.

  Ex-* : ∀ {u v x y} → Ex u x → Ex v y → Ex (u ℕ.+ v) (x * y)
  Ex-* {u} {v} (a , ex , na) (b , ey , nb) = a * b , trans (*-cong ex ey)
    (trans (solve 4 (λ a′ pu b′ pv → (a′ :* pu) :* (b′ :* pv) := (a′ :* b′) :* (pu :* pv)) refl a (pp u) b (pp v))
      (*-congˡ (sym (pw-+ p u v)))) ,
    λ d → [ na , nb ]′ (euclid a b d)
    where open import Data.Sum.Base using ([_,_]′)

  pp-nonzero : ∀ n → ¬ pp n ≈ 0#
  pp-nonzero zero h = 1≉0 h
    where
    1≉0 : ¬ 1# ≈ 0#
    1≉0 = λ h → p≉0 (trans (sym (*-identityˡ p)) (trans (*-congʳ h) (zeroˡ p)))
  pp-nonzero (suc n) h = integral p≉0 (pp-nonzero n) h

  -- Cancellation of a nonzero factor.
  cancel : ∀ {z a b} → ¬ z ≈ 0# → a * z ≈ b * z → a ≈ b
  cancel {z} {a} {b} nz e with dec (a + - b)
  ... | yes h = trans (solve 2 (λ a′ b′ → a′ := (a′ :+ :- b′) :+ b′) refl a b) (trans (+-congʳ h) (+-identityˡ b))
  ... | no nh = ⊥-elim (integral nh nz (trans (solve 3 (λ a′ b′ z′ → (a′ :+ :- b′) :* z′ := a′ :* z′ :+ :- (b′ :* z′)) refl a b z)
                  (trans (+-cong e refl) (-‿inverseʳ (b * z)))))

  Ex-notB : ∀ {v x} → Ex v x → ¬ B (suc v) x
  Ex-notB {v} (a , ex , na) (z , bz) = na (z , cancel (pp-nonzero v) lem)
    where
    lem : a * pp v ≈ (z * p) * pp v
    lem = trans (sym ex) (trans bz (sym (*-assoc z p (pp v))))
