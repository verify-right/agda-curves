{-# OPTIONS --safe --without-K #-}
-- Every monic polynomial of positive degree over a finite field has a monic divisor of positive degree all of whose
-- positive-degree divisors have full degree (an irreducible factor).
--
-- Setting. A = Fin (suc n) is a finite field, F = A[X]. Divisibility by a polynomial is decidable
-- (`Curves.PolynomialDivision.dec∣`) and the monic polynomials of degree k are the finitely many `monic v`, v ∈ A^k.
-- Result (`exists-irr`). f monic of degree n ≥ 1 has a divisor p, monic of degree d ≥ 1, with `Irr p d`.
-- Proof. Strong induction on n. Search for a monic divisor of f of degree k, 1 ≤ k < n (a finite decidable search).
-- If there is one, apply the induction hypothesis to it. If not, f itself works: a divisor of f of positive degree e < n is
-- a unit multiple of a monic divisor of degree e (`Algebra.Polynomial.Euclid.Normal`), which the search excludes.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1 (every polynomial of positive degree has an
-- irreducible factor).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.MonicDivisor {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_; any?)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.Euclid isField _≟_ inverse as E
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
import Curves.IrreduciblePrime isField _≟_ inverse as IP
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
open import Data.Fin.Base using (toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<)
open import Algebra.Polynomial.CoprimeDivisors isField using (∣-refl; ∣-trans)

import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Vec.Base as Vec using (Vec)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
private module F = CommutativeRing Ring

private
  A = Fin (suc n)

-- Decidable search over all vectors of a given length.
decVec : ∀ k (Q : Vec A k → Set) → (∀ v → Dec (Q v)) → Dec (Σ (Vec A k) Q)
decVec zero Q dec with dec Vec.[]
... | yes q = yes (Vec.[] , q)
... | no ¬q = no λ { (Vec.[] , q) → ¬q q }
decVec (suc k) Q dec with any? (λ a → decVec k (λ v → Q (a Vec.∷ v)) (λ v → dec (a Vec.∷ v)))
... | yes (a , v , q) = yes (a Vec.∷ v , q)
... | no ¬q = no λ { (a Vec.∷ v , q) → ¬q (a , v , q) }

-- monic v has degree k and leading coefficient 1.
monic-degree : ∀ {k} (v : Vec A k) → PD.Degree (E.monic v) k
monic-degree Vec.[] = PD.degree-at nontrivial (λ { (suc m) _ → refl })
monic-degree (a Vec.∷ v) = PD.shift (monic-degree v)

monic-top : ∀ {k} (v : Vec A k) → coeff (E.monic v) k ≡ 𝟙
monic-top Vec.[] = refl
monic-top (a Vec.∷ v) = monic-top v

Result : Poly → Set
Result f = Σ Poly λ p → Σ ℕ λ d → p ∣ f × PD.Degree p d × coeff p d ≡ 𝟙 × 1 ≤ d × IP.Irr p d


exists-irr : ∀ k f → PD.Degree f k → coeff f k ≡ 𝟙 → 1 ≤ k → Result f
exists-irr = <-rec (λ k → ∀ f → PD.Degree f k → coeff f k ≡ 𝟙 → 1 ≤ k → Result f) step
  where
  step : ∀ k → (∀ {j} → j < k → ∀ f → PD.Degree f j → coeff f j ≡ 𝟙 → 1 ≤ j → Result f) →
    ∀ f → PD.Degree f k → coeff f k ≡ 𝟙 → 1 ≤ k → Result f
  step k rec f Df mon 1≤k = go (any? search)
    where
    Q : ℕ → Set
    Q j = 1 ≤ j × Σ (Vec A j) (λ v → E.monic v ∣ f)
    search : (j : Fin k) → Dec (Q (toℕ j))
    search j = (1 NP.≤? toℕ j) ×? decVec (toℕ j) (λ v → E.monic v ∣ f)
      (λ v → PDiv.dec∣ (E.monic v) f (PD.degree-nonzero (monic-degree v)))
    go : Dec (Σ (Fin k) (λ j → Q (toℕ j))) → Result f
    go (yes (j , 1≤j , v , dvd)) with rec (toℕ<n j) (E.monic v) (monic-degree v) (monic-top v) 1≤j
    ... | p , d , pd , Dp , mp , 1≤d , irr = p , d , ∣-trans pd dvd , Dp , mp , 1≤d , irr
    go (no ¬q) = f , k , ∣-refl , Df , mon , 1≤k , irr
      where
      irr : IP.Irr f k
      irr g e gdiv Dg 1≤e with NP.<-cmp e k
      ... | tri≈ _ refl _ = NP.≤-refl
      ... | tri> _ _ gt = NP.<⇒≤ gt
      ... | tri< lt _ _ = ⊥-elim (¬q (fromℕ< lt ,
          subst (λ t → Q t) (sym (toℕ-fromℕ< lt)) (1≤e , N.g , monic-dvd)))
        where
        module N = E.Normal Dg
        monic-dvd : E.monic N.g ∣ f
        u = _∣_.quotient gdiv
        eu = _∣_.equation gdiv
        monic-dvd = divides (u *ₚ const N.c) (begin
          f                                  ≈⟨ eu ⟩
          u *ₚ g                             ≈⟨ *-congʳ u N.b≈ ⟩
          u *ₚ (N.c · N.m)                   ≈⟨ *-congʳ u (≈-sym (*-const N.m N.c)) ⟩
          u *ₚ (N.m *ₚ const N.c)            ≈⟨ P.solve 3 (λ u m c → u P.:* (m P.:* c) P.:= (u P.:* c) P.:* m) ≈-refl u N.m (const N.c) ⟩
          (u *ₚ const N.c) *ₚ N.m            ∎)
