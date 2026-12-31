{-# OPTIONS --safe --without-K #-}
-- Weighted monomial basis x^i y^j, 0 ≤ j < m, in a ring with a pole-order function (`Curves.WeightedBasisValuation`).
--
-- Setting: ν x = m, ν y = d with gcd(m, d) = 1, and coefficients c with ν c = 0 (non-zero constants).
-- Then ν(c·xⁱ·yʲ) = i·m + j·d = the weight of (i, j) (`ν-term`).  By the normal form of ⟨m, d⟩
-- (`Curves.SemigroupMembership.rep-unique`: the residues j·d mod m, 0 ≤ j < m, are distinct) distinct pairs (i, j)
-- with j < m have distinct weights.  Hence (`leading-monomial`) for pairwise distinct pairs (i, j), j < m, and
-- non-zero constant coefficients, the sum Σ cₖ xⁱᵏ yʲᵏ is non-zero, its order is the largest weight, and that
-- weight is attained.  In particular the monomials xⁱ yʲ (j < m) are linearly independent over the constants
-- (`independent`), and the pole space {ν ≤ k} ∩ span has dimension #{(i, j) : im + jd ≤ k} = k + 1 − g
-- (`Curves.SemigroupCount.dim-formula`) if the monomials span it.
--
-- Spanning, i.e. the normal form from monicity of yᵐ − f(x), is in `Curves.WeightedBasisNormalForm`.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.WeightedBasisMonomials {c ℓ} (R : CommutativeRing c ℓ) (V : Valuation R)
  (m d : ℕ) (m>0 : 0 < m) (cop : Coprime m d)
  (x y : CommutativeRing.Carrier R)
  (nontrivial : ¬ (CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)))
  (x≉0 : ¬ (CommutativeRing._≈_ R x (CommutativeRing.0# R)))
  (y≉0 : ¬ (CommutativeRing._≈_ R y (CommutativeRing.0# R)))
  (νx : Valuation.ν V x ≡ m) (νy : Valuation.ν V y ≡ d) where

open CommutativeRing R renaming (_+_ to _⊞_; _*_ to _⊠_)
open Valuation V
open import Curves.WeightedBasisValuation
open Leading R V
open import Curves.SemigroupMembership m d m>0 cop using (rep-unique)

open import Data.Nat.Base using (_+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)

open P using (_≢_)

private
  nz : Carrier → Set ℓ
  nz a = ¬ (a ≈ 0#)

infixr 8 _^_
_^_ : Carrier → ℕ → Carrier
a ^ zero = 1#
a ^ suc n = a ⊠ (a ^ n)

private
  ν1 : ν 1# ≡ 0
  ν1 = NP.+-cancelˡ-≡ (ν 1#) (ν 1#) 0
    (P.trans (P.trans (P.sym (ν-* nontrivial nontrivial)) (ν-cong (*-identityˡ 1#))) (P.sym (NP.+-identityʳ (ν 1#))))

  ^-nz : ∀ a → nz a → ∀ n → nz (a ^ n)
  ^-nz a na zero = nontrivial
  ^-nz a na (suc n) = *-nonzero na (^-nz a na n)

  ν-^ : ∀ a → nz a → ∀ n → ν (a ^ n) ≡ n * ν a
  ν-^ a na zero = ν1
  ν-^ a na (suc n) = P.trans (ν-* na (^-nz a na n)) (P.cong (ν a +_) (ν-^ a na n))

-- A term c·xⁱ·yʲ.
record Term : Set c where
  constructor term
  field
    coeff : Carrier
    i j : ℕ

val : Term → Carrier
val (term c i j) = c ⊠ (x ^ i ⊠ y ^ j)

weight : Term → ℕ
weight (term _ i j) = i * m + j * d

-- A non-zero constant coefficient and an exponent j < m of y.
Admissible : Term → Set ℓ
Admissible (term c i j) = nz c × ν c ≡ 0 × j < m

-- Distinct exponent pairs.
Distinct : Term → Term → Set
Distinct (term _ i j) (term _ i′ j′) = ¬ (i ≡ i′ × j ≡ j′)

private
  monomial-nz : ∀ i j → nz (x ^ i ⊠ y ^ j)
  monomial-nz i j = *-nonzero (^-nz x x≉0 i) (^-nz y y≉0 j)

  ν-monomial : ∀ i j → ν (x ^ i ⊠ y ^ j) ≡ i * m + j * d
  ν-monomial i j = P.trans (ν-* (^-nz x x≉0 i) (^-nz y y≉0 j))
    (P.cong₂ _+_ (P.trans (ν-^ x x≉0 i) (P.cong (i *_) νx)) (P.trans (ν-^ y y≉0 j) (P.cong (j *_) νy)))

-- ν (c·xⁱ·yʲ) = i·m + j·d for admissible terms.
ν-term : ∀ t → Admissible t → nz (val t) × ν (val t) ≡ weight t
ν-term (term c i j) (nc , νc , _) =
  *-nonzero nc (monomial-nz i j) ,
  P.trans (ν-* nc (monomial-nz i j)) (P.trans (P.cong (_+ ν (x ^ i ⊠ y ^ j)) νc) (ν-monomial i j))

private
  distinct-weights : ∀ s u → Admissible s → Admissible u → Distinct s u → ν (val s) ≢ ν (val u)
  distinct-weights s@(term _ i j) u@(term _ i′ j′) as@(_ , _ , j<m) au@(_ , _ , j′<m) dist eq =
    dist (P.sym (proj₂ e) , P.sym (proj₁ e))
    where
    e = rep-unique {i′} {i} {j′} {j} j′<m j<m
          (P.sym (P.trans (P.sym (proj₂ (ν-term s as))) (P.trans eq (proj₂ (ν-term u au)))))

  nz-all : ∀ {xs} → All Admissible xs → All (λ s → nz (val s)) xs
  nz-all [] = []
  nz-all {s ∷ _} (a ∷ as) = proj₁ (ν-term s a) ∷ nz-all as

  row : ∀ {s xs} → Admissible s → All Admissible xs → All (Distinct s) xs → All (λ u → ν (val s) ≢ ν (val u)) xs
  row a [] [] = []
  row {s} a (b ∷ bs) (p ∷ ps) = distinct-weights s _ a b p ∷ row a bs ps

  pairs : ∀ {xs} → All Admissible xs → AllPairs Distinct xs → AllPairs (λ a b → ν (val a) ≢ ν (val b)) xs
  pairs [] [] = []
  pairs (a ∷ as) (d ∷ ds) = row a as d ∷ pairs as ds

  to-weight-≤ : ∀ {xs T} → All Admissible xs → All (λ s → ν (val s) ≤ T) xs → All (λ s → weight s ≤ T) xs
  to-weight-≤ [] [] = []
  to-weight-≤ {s ∷ _} (a ∷ as) (l ∷ ls) = P.subst (_≤ _) (proj₂ (ν-term s a)) l ∷ to-weight-≤ as ls

  to-weight-≡ : ∀ {xs T} → All Admissible xs → Any (λ s → ν (val s) ≡ T) xs → Any (λ s → weight s ≡ T) xs
  to-weight-≡ {s ∷ _} (a ∷ as) (here q) = here (P.trans (P.sym (proj₂ (ν-term s a))) q)
  to-weight-≡ (a ∷ as) (there q) = there (to-weight-≡ as q)

-- No cancellation: the sum of admissible terms with distinct exponent pairs is non-zero, its order is the largest
-- weight, and that weight is attained.
leading-monomial : ∀ t ts → All Admissible (t ∷ ts) → AllPairs Distinct (t ∷ ts) →
  let T = sumBy val (t ∷ ts) in nz T × All (λ s → weight s ≤ ν T) (t ∷ ts) × Any (λ s → weight s ≡ ν T) (t ∷ ts)
leading-monomial t ts adm dist with leading-term val t ts (nz-all adm) (pairs adm dist)
... | nzT , le , eq = nzT , to-weight-≤ adm le , to-weight-≡ adm eq
