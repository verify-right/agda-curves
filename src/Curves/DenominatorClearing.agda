{-# OPTIONS --safe --without-K #-}
-- Clearing a polynomial denominator one prime at a time.
--
-- Setting. A = Fin (suc n) is a finite field, F = A[X], and h = (h_j)_{j<m} ∈ F^m stands for an element
-- Σ_j h_j y^j of the coordinate ring of y^m = f(x). A pair (D, h) with D ∈ F monic stands for the fraction h / D.
-- `Good D h` is any predicate on such pairs (in the intended client: h / D is integral at every affine place) with
--   `good-step`  Good D h and p a monic irreducible factor of D ⇒ p divides every h_j;
--   `good-div`   Good (D₁·p) (h₁·p) ⇒ Good D₁ h₁   (the fraction is unchanged).
-- Result (`clear`). Good D h with D monic ⇒ D divides every h_j, i.e. h / D lies in the coordinate ring.
-- Proof. Strong induction on deg D: split off a monic irreducible p ∣ D (`Curves.MonicDivisor.exists-irr`), divide
-- h by p using `good-step`, and apply the induction hypothesis to (D / p, h / p).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.DenominatorClearing {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (m : ℕ) where

open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import Curves.MonicDivisor isField inverse nontrivial as MD
open import Algebra.Polynomial.MultiplicityBound isField _≟_ nontrivial using (degree-monic)
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
private module PR = CommutativeRing polyRing
open P using (_:=_; _:*_)
open import Data.Nat.Base using (zero; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

-- p is a monic irreducible factor of D of positive degree.
PrimeFactor : Poly → Poly → Set
PrimeFactor p D = Σ ℕ λ d → p ∣ D × PD.Degree p d × coeff p d ≡ 𝟙 × 1 ≤ d × IP.Irr p d

private
  mul-∣ : ∀ {f g c c′ p} → f ≈ₚ g *ₚ p → c ≈ₚ c′ *ₚ p → g ∣ c′ → f ∣ c
  mul-∣ {f} {g} {c} {c′} {p} ef ec (divides a ea) = divides a (≈-trans ec (≈-trans (PR.*-cong ea ≈-refl)
    (≈-trans (P.solve 3 (λ a g p → (a :* g) :* p := a :* (g :* p)) PR.refl a g p) (PR.*-congˡ {a} (≈-sym ef)))))

module Clear (Good : Poly → (Fin m → Poly) → Set)
  (good-step : ∀ {D h p} → Good D h → PrimeFactor p D → ∀ j → p ∣ h j)
  (good-div : ∀ {D h D₁ h₁ p} → Good D h → D ≈ₚ D₁ *ₚ p → (∀ j → h j ≈ₚ h₁ j *ₚ p) → Good D₁ h₁) where

  Goal : ℕ → Set
  Goal k = ∀ D → PD.Degree D k → coeff D k ≡ 𝟙 → ∀ h → Good D h → ∀ j → D ∣ h j

  clear : ∀ k → Goal k
  clear = <-rec Goal step
    where
    step : ∀ k → (∀ {j} → j < k → Goal j) → Goal k
    step zero rec D DD mon h _ j = divides (h j) (≈-sym (≈-trans (PR.*-congˡ {h j} (≈-trans (IP.degree0-const DD) D1))
      (PR.*-identityʳ (h j))))
      where
      D1 : const (coeff D 0) ≈ₚ const 𝟙
      D1 rewrite mon = ≈-refl
    step (suc k′) rec D DD mon h good with MD.exists-irr (suc k′) D DD mon (s≤s z≤n)
    ... | p , d , divides g eg , Dp , monp , 1≤d , irr = go (PD.view g)
      where
      k = suc k′
      pf : PrimeFactor p D
      pf = d , divides g eg , Dp , monp , 1≤d , irr
      go : PD.View g → ∀ j → D ∣ h j
      go (PD.zero-poly z) = ⊥-elim (PD.degree-nonzero DD (≈-trans eg (≈-trans (PR.*-cong z ≈-refl) (PR.zeroˡ p))))
      go (PD.degree e Dg _) j = mul-∣ eg (_∣_.equation (good-step good pf j))
          (rec e<k g Dg mong q (good-div good eg (λ i → _∣_.equation (good-step good pf i))) j)
        where
        q : Fin m → Poly
        q i = _∣_.quotient (good-step good pf i)
        DM = degree-monic p Dg Dp monp
        Dpg : PD.Degree D (d + e)
        Dpg = PD.degree-cong (≈-sym (≈-trans eg (PR.*-comm g p))) (proj₁ DM)
        k≡ : k ≡ d + e
        k≡ = PD.degree-unique DD Dpg
        mong : coeff g e ≡ 𝟙
        mong = trans (sym (proj₂ DM)) (trans (sym (at (≈-trans eg (PR.*-comm g p)) (d + e)))
          (trans (cong (coeff D) (sym k≡)) mon))
        e<k : e < k
        e<k rewrite k≡ = NP.≤-trans (s≤s (NP.m≤n+m e (pred′ d))) (NP.≤-reflexive (cong (_+ e) (suc-pred d 1≤d)))
          where
          pred′ : ℕ → ℕ
          pred′ zero = zero
          pred′ (suc x) = x
          suc-pred : ∀ x → 1 ≤ x → suc (pred′ x) ≡ x
          suc-pred (suc x) _ = refl
