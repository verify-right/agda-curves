{-# OPTIONS --safe --without-K #-}
-- Regrouping a factorization by primes: Σ_{q ∈ qs} deg q = Σ_{p ∈ ps} deg p · #{q ∈ qs : p ∣ q}.
--
-- Setting. As in `Curves.PrimeFactorList`: monic primes over a finite field. `count p qs` is the number of
-- entries of qs divisible by p; `hits q ps` the number of entries of ps dividing q.
-- Results.
--   `divisor-degree`  a monic prime p dividing a monic prime q has deg p = deg q;
--   `regroup`         if every q ∈ qs is divided by exactly one p ∈ ps, then
--                     Σ_{p ∈ ps} deg p · count p qs = Σ_{q ∈ qs} deg q  (`degSum`).
-- With qs the prime factors of N(g) and count p qs = v_p(N(g)) (`Curves.PrimeFactorValuation`), the left side is
-- Σ_p deg p · v_p(N g), the degree of the finite part of the norm divisor.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.PrimeFactorCount {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.DegreeBound isField as DB
open DB.Decidable _≟_ using (module Field)
open Field inverse using (integral)
open PD.Domain integral using (degree-*)
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
open import Curves.PrimeFactorList isField inverse nontrivial using (MonicPrime; poly; deg; degree; irr; positive; degSum)
open import Algebra.Bundles using (CommutativeRing)
private module PR = CommutativeRing polyRing
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)

-- 1 if p ∣ q, else 0.
ind : ∀ {P : Set} → Dec P → ℕ
ind (yes _) = 1
ind (no _) = 0

private
  nz : ∀ p → ¬ poly p ≈ₚ []
  nz p = PD.degree-nonzero (degree p)

[_∣_] : MonicPrime → MonicPrime → ℕ
[ p ∣ q ] = ind (PDiv.dec∣ (poly p) (poly q) (nz p))

count : MonicPrime → List MonicPrime → ℕ
count p [] = 0
count p (q ∷ qs) = [ p ∣ q ] + count p qs

hits : MonicPrime → List MonicPrime → ℕ
hits q [] = 0
hits q (p ∷ ps) = [ p ∣ q ] + hits q ps

-- Σ_{p ∈ ps} deg p · L p.
weighted : List MonicPrime → (MonicPrime → ℕ) → ℕ
weighted [] L = 0
weighted (p ∷ ps) L = deg p * L p + weighted ps L

-- A monic prime dividing a monic prime has the same degree.
divisor-degree : ∀ p q → poly p ∣ poly q → deg p ≡ deg q
divisor-degree p q (divides k e) with PD.view k
... | PD.zero-poly z = ⊥-elim (nz q (PR.trans e (PR.trans (PR.*-congʳ z) (PR.zeroˡ (poly p)))))
... | PD.degree j Dk _ = NP.≤-antisym
  (subst (deg p ≤_) (PD.degree-unique (PD.degree-cong (PR.sym e) (degree-* Dk (degree p))) (degree q)) (NP.m≤n+m (deg p) j))
  (irr q (poly p) (deg p) (divides k e) (degree p) (positive p))

private
  -- deg p · [p ∣ q] = deg q · [p ∣ q].
  term : ∀ p q → deg p * [ p ∣ q ] ≡ deg q * [ p ∣ q ]
  term p q = go (PDiv.dec∣ (poly p) (poly q) (nz p))
    where
    go : (d : Dec (poly p ∣ poly q)) → deg p * ind d ≡ deg q * ind d
    go (yes h) = cong (_* 1) (divisor-degree p q h)
    go (no _) = trans (NP.*-zeroʳ (deg p)) (sym (NP.*-zeroʳ (deg q)))

  -- Σ_p deg p·[p ∣ q] = deg q · hits q ps.
  column : ∀ q ps → weighted ps (λ p → [ p ∣ q ]) ≡ deg q * hits q ps
  column q [] = sym (NP.*-zeroʳ (deg q))
  column q (p ∷ ps) = trans (cong₂ _+_ (term p q) (column q ps)) (sym (NP.*-distribˡ-+ (deg q) [ p ∣ q ] (hits q ps)))

  weighted-+ : ∀ ps (L K : MonicPrime → ℕ) → weighted ps (λ p → L p + K p) ≡ weighted ps L + weighted ps K
  weighted-+ [] L K = refl
  weighted-+ (p ∷ ps) L K = trans (cong₂ _+_ (NP.*-distribˡ-+ (deg p) (L p) (K p)) (weighted-+ ps L K))
    (solve (deg p * L p) (deg p * K p) (weighted ps L) (weighted ps K))
    where
    solve : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    solve a b c d = trans (NP.+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (NP.+-assoc b c d))
      (trans (cong (_+ d) (NP.+-comm b c)) (NP.+-assoc c b d)))) (sym (NP.+-assoc a c (b + d))))

regroup : ∀ ps qs → (∀ q → q ∈ qs → hits q ps ≡ 1) → weighted ps (λ p → count p qs) ≡ degSum qs
regroup ps [] h = zeros ps
  where
  zeros : ∀ ps → weighted ps (λ p → 0) ≡ 0
  zeros [] = refl
  zeros (p ∷ ps) = trans (cong (_+ weighted ps (λ p → 0)) (NP.*-zeroʳ (deg p))) (zeros ps)
regroup ps (q ∷ qs) h = trans (weighted-+ ps (λ p → [ p ∣ q ]) (λ p → count p qs))
  (cong₂ _+_ (trans (column q ps) (trans (cong (deg q *_) (h q (here refl))) (NP.*-identityʳ (deg q))))
    (regroup ps qs (λ q′ m → h q′ (there m))))
