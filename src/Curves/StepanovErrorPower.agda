{-# OPTIONS --safe --without-K #-}
-- The point count n = m·N 1 + #roots f of y^m = f(x) over F_q, q = mE + 1, for monic f that is not an l-th power, m = l^k.
--
-- Setting. l is prime, m = l^k, f ∈ F_q[X] is monic of degree d, and f ≠ g^l for every g ∈ F_q[X].
-- Result (`bound-power`). `Error m d (affine f)`: |n − q| ≤ m (C r + d) with r² ≤ q, as in `Curves.StepanovErrorMany.bound`.
-- Proof. `Curves.OddPlace.place` gives a prime p ∈ F_q[Y] at which f has exact valuation a with l ∤ a. Then gcd(m, a) = 1
-- since l is the only prime factor of m, and `Curves.StepanovErrorPlace.bound-place` applies. No condition on gcd(m, d).
--
-- `bound-power-any` drops monicity: f need only not be c·g^l (c constant). This hypothesis is necessary, since for
-- f = c·g^l with c not an l-th power the curve has no points off the roots of f.
--
-- `bound-nonsquare` is the case m = 2 (l = 2, k = 1): f monic and not a square, with d even allowed. It is a second proof of
-- the NonSquare case of `Curves.StepanovError.bound`, with the constant `Curves.StepanovScaleMany.constant 2 d` in place of
-- `Curves.StepanovScale.constant d`; the two results are not literally equivalent. Composite m with
-- several prime factors remains open: a place of multiplicity prime to l can have multiplicity divisible by another prime factor of m.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovErrorPower {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Data.Fin.Properties using (_≟_)
import Curves.OddPlace {Data.Nat.Base._*_ m E} isField inverse nontrivial as OP
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
import Curves.StepanovErrorMany {m} {E} isField inverse nontrivial as SE
import Curves.StepanovErrorPlace {m} {E} isField inverse nontrivial as SP
import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Polynomial.ListRing Ring as X
import Algebra.Polynomial.Degree isField _≟_ as PD
import Polynomial.IntegerSolver polyRing as P
open import Curves.NormMatrix polyRing using (pw)
open import Data.Nat.Base using (_*_; _^_; _≤_; z≤n; s≤s; ℕ; zero)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Nat.Coprimality using (Coprime; 1-coprimeTo; coprime-divisor)
open import Data.Nat.Primality using (Prime; prime⇒irreducible; prime[2])
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)

------------------------------------------------------------------------
-- Coprimality with a prime power.

private
  coprime-* : ∀ {a b c} → Coprime a c → Coprime b c → Coprime (a * b) c
  coprime-* {a} {b} {c} ca cb {d} (d∣ab , d∣c) = cb (d∣b , d∣c)
    where
    cd : Coprime d a
    cd {e} (e∣d , e∣a) = ca (e∣a , ND.∣-trans e∣d d∣c)
    d∣b : d ND.∣ b
    d∣b = coprime-divisor cd d∣ab

  coprime-prime : ∀ {l a} → Prime l → ¬ (l ND.∣ a) → Coprime l a
  coprime-prime {l} {a} pl nl {e} (e∣l , e∣a) with prime⇒irreducible pl e∣l
  ... | inj₁ e≡1 = e≡1
  ... | inj₂ refl = ⊥-elim (nl e∣a)

  coprime-power : ∀ {l a} → Prime l → ¬ (l ND.∣ a) → ∀ k → Coprime (l ^ k) a
  coprime-power pl nl zero = 1-coprimeTo _
  coprime-power {l} pl nl (suc k) = coprime-* (coprime-prime pl nl) (coprime-power pl nl k)

------------------------------------------------------------------------
-- The bound.

module _ (l k : ℕ) (2≤l : 2 ≤ l) (pl : Prime l) (m≡ : m ≡ l ^ k) where

  bound-place-of : ∀ f {d} → D1.Degree f d → OP.Place l f → SE.Error m d (SE.affine f)
  bound-place-of f {d} Df (p , d′ , Dp , irr , a , nl , y , e , nd) =
    SP.bound-place p d′ (OP.toD1 Dp) eu dd a (subst (λ x → Coprime x a) (sym m≡) (coprime-power pl nl k)) f Df (y , e , λ { (z , h) → nd (divides z h) })
      (subst (λ x → 1 ≤ x) (sym m≡) (pos k))
    where
    eu : ∀ x y → Σ Poly (λ z → x *ₚ y ≈ₚ z *ₚ p) → Σ Poly (λ z → x ≈ₚ z *ₚ p) ⊎ Σ Poly (λ z → y ≈ₚ z *ₚ p)
    eu x y (z , h) with IP.euclid Dp (s≤s z≤n) irr x y (divides z h)
    ... | inj₁ (divides u q) = inj₁ (u , q)
    ... | inj₂ (divides u q) = inj₂ (u , q)
    dd : ∀ y → Dec (Σ Poly (λ z → y ≈ₚ z *ₚ p))
    dd y with PDiv.dec∣ p y (PD.degree-nonzero Dp)
    ... | yes (divides z q) = yes (z , q)
    ... | no ¬d = no λ { (z , q) → ¬d (divides z q) }
    pos : ∀ k → 1 ≤ l ^ k
    pos zero = s≤s z≤n
    pos (suc k) = NP.*-mono-≤ (NP.≤-trans (s≤s z≤n) 2≤l) (pos k)

  -- f monic and not an l-th power.
  bound-power : ∀ f {d} → D1.Degree f d → coeff f d ≡ 𝟙 → (∀ g → ¬ f ≈ₚ pw g l) → SE.Error m d (SE.affine f)
  bound-power f {d} Df mon np = bound-place-of f Df (OP.place l 2≤l d f (OP.fromD1 Df) mon np)

  -- f of any leading coefficient that is not a constant times an l-th power.
  bound-power-any : ∀ f {d} → D1.Degree f d → (∀ c g → ¬ f ≈ₚ c · pw g l) → SE.Error m d (SE.affine f)
  bound-power-any f {d} Df np = bound-place-of f Df (OP.place-any l 2≤l d f (OP.fromD1 Df) np)

-- m = 2: f monic and not a square (`Curves.StepanovError.bound`'s hypotheses).
bound-nonsquare : m ≡ 2 → ∀ f {d} → D1.Degree f d → coeff f d ≡ 𝟙 → (∀ g → ¬ f ≈ₚ g *ₚ g) → SE.Error m d (SE.affine f)
bound-nonsquare m≡2 f Df mon ns = bound-power 2 1 (s≤s (s≤s z≤n)) prime[2] m≡2 f Df mon
  (λ g h → ns g (≈-trans h (*-congʳ g (*-identityʳ g))))

-- m = 2: f not a constant times a square.
bound-nonsquare-any : m ≡ 2 → ∀ f {d} → D1.Degree f d → (∀ c g → ¬ f ≈ₚ c · (g *ₚ g)) → SE.Error m d (SE.affine f)
bound-nonsquare-any m≡2 f Df ns = bound-power-any 2 1 (s≤s (s≤s z≤n)) prime[2] m≡2 f Df
  (λ c g h → ns c g (≈-trans h (·-cong refl (*-congʳ g (*-identityʳ g)))))
