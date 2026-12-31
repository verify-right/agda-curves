{-# OPTIONS --safe --without-K #-}
-- A squarefree monic polynomial over a finite field divides every polynomial that all its irreducible factors divide.
--
-- Setting. A = Fin (suc n) is a finite field, F = A[X]. `Irr p d` (`Curves.IrreduciblePrime`) says that every
-- divisor of p of positive degree has degree ≥ d. f is squarefree when g·g ∣ f forces deg g = 0.
-- Result (`squarefree-divides`). f monic of degree k, squarefree, and c ∈ F[X] with p ∣ c for every monic irreducible
-- p ∣ f of positive degree. Then f ∣ c.
-- Proof. Strong induction on k. If k = 0 then f = 1. Otherwise f = g·p with p monic irreducible (`Curves.MonicDivisor`),
-- g monic of degree k − deg p, and c = c′·p. An irreducible q ∣ g divides c′·p; by Euclid (`IrreduciblePrime.euclid`)
-- q ∣ c′, since q ∣ p would give q·q ∣ g·p = f. So g ∣ c′ by induction, and f = g·p ∣ c′·p = c.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter II, §5 (unique factorization in a principal ideal domain).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.SquarefreePrimeDivides {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import Curves.MonicDivisor isField inverse nontrivial as MD
open import Algebra.Polynomial.MultiplicityBound isField _≟_ nontrivial using (degree-monic)
open import Algebra.Polynomial.CoprimeDivisors isField using (∣-refl; ∣-trans; ∣-resp)
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
private module PR = CommutativeRing polyRing
open P using (_:=_; _:*_)
open import Data.Nat.Base using (zero; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

Squarefree : Poly → Set
Squarefree f = ∀ g e → PD.Degree g e → 1 ≤ e → ¬ ((g *ₚ g) ∣ f)

-- Every monic irreducible factor of positive degree divides c.
PrimesDivide : Poly → Poly → Set
PrimesDivide f c = ∀ p d → p ∣ f → PD.Degree p d → coeff p d ≡ 𝟙 → 1 ≤ d → IP.Irr p d → p ∣ c

private
  sq-∣ : ∀ {q g p} → q ∣ g → q ∣ p → (q *ₚ q) ∣ (g *ₚ p)
  sq-∣ {q} (divides a ea) (divides b eb) = divides (a *ₚ b) (≈-trans (PR.*-cong ea eb)
    (P.solve 3 (λ a b q → (a :* q) :* (b :* q) := (a :* b) :* (q :* q)) PR.refl a b q))

  mul-∣ : ∀ {f g c c′ p} → f ≈ₚ g *ₚ p → c ≈ₚ c′ *ₚ p → g ∣ c′ → f ∣ c
  mul-∣ {f} {g} {c} {c′} {p} ef ec (divides a ea) = divides a (≈-trans ec (≈-trans (PR.*-cong ea ≈-refl)
    (≈-trans (P.solve 3 (λ a g p → (a :* g) :* p := a :* (g :* p)) PR.refl a g p) (PR.*-congˡ {a} (≈-sym ef)))))

squarefree-divides : ∀ k f → PD.Degree f k → coeff f k ≡ 𝟙 → Squarefree f → ∀ c → PrimesDivide f c → f ∣ c
squarefree-divides = <-rec (λ k → ∀ f → PD.Degree f k → coeff f k ≡ 𝟙 → Squarefree f → ∀ c → PrimesDivide f c → f ∣ c) step
  where
  step : ∀ k → (∀ {j} → j < k → ∀ f → PD.Degree f j → coeff f j ≡ 𝟙 → Squarefree f → ∀ c → PrimesDivide f c → f ∣ c) →
    ∀ f → PD.Degree f k → coeff f k ≡ 𝟙 → Squarefree f → ∀ c → PrimesDivide f c → f ∣ c
  step zero rec f Df mon sf c pd = divides c (≈-sym (≈-trans (PR.*-congˡ {c} (≈-trans (IP.degree0-const Df) f1))
    (PR.*-identityʳ c)))
    where
    f1 : const (coeff f 0) ≈ₚ const 𝟙
    f1 rewrite mon = ≈-refl
  step (suc k′) rec f Df mon sf c pd with MD.exists-irr (suc k′) f Df mon (s≤s z≤n)
  ... | p , d , divides g eg , Dp , monp , 1≤d , irr = go (PD.view g)
    where
    k = suc k′
    g∣f : g ∣ f
    g∣f = divides p (≈-trans eg (PR.*-comm g p))
    go : PD.View g → f ∣ c
    go (PD.zero-poly z) = ⊥-elim (PD.degree-nonzero Df (≈-trans eg (≈-trans (PR.*-cong z ≈-refl) (PR.zeroˡ p))))
    go (PD.degree e Dg _) = result (pd p d (divides g eg) Dp monp 1≤d irr)
      where
      DM = degree-monic p Dg Dp monp
      Dpg : PD.Degree f (d + e)
      Dpg = PD.degree-cong (≈-sym (≈-trans eg (PR.*-comm g p))) (proj₁ DM)
      k≡ : k ≡ d + e
      k≡ = PD.degree-unique Df Dpg
      mong : coeff g e ≡ 𝟙
      mong = trans (sym (proj₂ DM)) (trans (sym (at (≈-trans eg (PR.*-comm g p)) (d + e)))
        (trans (cong (coeff f) (sym k≡)) mon))
      e<k : e < k
      e<k rewrite k≡ = NP.≤-trans (s≤s (NP.m≤n+m e (pred′ d))) (NP.≤-reflexive (cong (_+ e) (suc-pred d 1≤d)))
        where
        pred′ : ℕ → ℕ
        pred′ zero = zero
        pred′ (suc x) = x
        suc-pred : ∀ x → 1 ≤ x → suc (pred′ x) ≡ x
        suc-pred (suc x) _ = refl
      sfg : Squarefree g
      sfg h e′ Dh 1≤e′ hh = sf h e′ Dh 1≤e′ (∣-trans hh g∣f)
      result : p ∣ c → f ∣ c
      result (divides c′ ec) = mul-∣ eg ec (rec e<k g Dg mong sfg c′ pdg)
        where
        pdg : PrimesDivide g c′
        pdg q d′ q∣g Dq monq 1≤d′ irrq with IP.euclid Dq 1≤d′ irrq c′ p (∣-resp ec (pd q d′ (∣-trans q∣g g∣f) Dq monq 1≤d′ irrq))
        ... | inj₁ q∣c′ = q∣c′
        ... | inj₂ q∣p = ⊥-elim (sf q d′ Dq 1≤d′ (∣-resp (≈-sym eg) (sq-∣ q∣g q∣p)))
