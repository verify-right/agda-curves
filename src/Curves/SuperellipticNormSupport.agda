{-# OPTIONS --safe --without-K #-}
-- The zeros of g ∈ R = F[x][y]/(y^m − f) lie over the primes dividing its norm N(g) ∈ F[x].
--
-- Results, for f primitive (`Curves.CompositeRank.Primitive`) and p ∈ F[x] with p ∤ N(g):
--   `Idempotent.support`, `Idempotent.zero-over`  at a place over an irreducible p cut out by an idempotent e ∉ pR
--      (`Curves.IdempotentPlaceOrder.Place`, π = p·1), ν g = 0; equivalently ν g > 0 ⇒ p ∣ N(g);
--   `Ramified.support`, `Ramified.zero-over`  at the totally ramified place over a prime p ∣ f
--      (`Curves.RamifiedPlaceOrder`), ord g = 0; equivalently ord g > 0 ⇒ p ∣ N(g).
-- Proof. g·g* = N(g) (`Curves.SuperellipticDomain.norm-conj`) and p ∤ N(g) makes N(g) a unit at the place: in the
-- idempotent case e·N(g) ∉ πR by Euclid's lemma applied coordinatewise (`Curves.IdempotentPlaceUnit.factor-order`);
-- in the ramified case ord N(g) = m·v_p(N(g)) = 0 (`Ord-scale`), and orders add (`Ord-act`).
-- Divisibility by p is decidable, so both contrapositives are constructive.
-- Reference: J. Neukirch, Algebraic Number Theory, GTM 322, Ch. I, §8 and Ch. III, §1; S. Lang, Algebra, GTM 211,
-- Ch. VI, §5 (norm as determinant of the regular representation).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticNormSupport {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (ι; act-ι; norm-conj) renaming (Norm to Nm)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base as ℕ using (zero)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (decidable-stable)
import Relation.Binary.PropositionalEquality as Eq
open import Curves.DecDomain using (DecDomain)
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.PolynomialDegree Ring OP.dom as D1

private
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R

import Curves.SuperellipticPlaceData isField inverse nontrivial m′ d d>0 f₀ f₀-below as SPD

private
  ∣-respˡ : ∀ {a b x} → a ≈ₚ b → a ∣ x → b ∣ x
  ∣-respˡ e (divides q h) = divides q (PR.trans h (PR.*-congˡ {q} e))

------------------------------------------------------------------------
-- Places cut out by an idempotent modulo an irreducible p.

module Idempotent (p : P) (p≠0 : ¬ p ≈ₚ []) {e′} (I : MF.Irreducible p e′)
  {d′} (df : D1.Degree f d′) (prim : CR.Primitive (suc m′) f) where

  open SPD.At p p≠0 using (π; cancel; D; dv; D⇔; dec-D; dec0)
  open SPD.At.Bound p p≠0 I df prim using (bound)
  open import Curves.IdempotentPlaceOrder R π cancel using (module Place)
  open import Curves.IdempotentPlaceUnit R π cancel using (factor-order)

  private
    scaled : ∀ e q → D 1 (act e (ι q)) → D 1 (q • e)
    scaled e q (dv w h) = dv w (R.trans (R.sym (R.trans (R.*-comm e (ι q)) (act-ι q e))) h)

    -- e·q ∈ πR with p ∤ q gives e ∈ πR, coordinatewise by Euclid's lemma.
    unit-part : ∀ e q → ¬ D 1 e → ¬ p ∣ q → ¬ D 1 (act e (ι q))
    unit-part e q e∉ p∤q dq = e∉ (proj₂ (D⇔ 1 e) λ c → ∣-respˡ (PR.sym (PR.*-identityʳ p))
      ([ (λ pq → ⊥-elim (p∤q pq)) , (λ px → px) ]′
        (MF.euclid-lemma q (e c) I (∣-respˡ (PR.*-identityʳ p) (proj₁ (D⇔ 1 (q • e)) (scaled e q dq) c)))))

  module _ (e : V) (idem : D 1 (e R.* e R.- e))
    (prime : ∀ a b → D 1 (e R.* (a R.* b)) → D 1 (e R.* a) ⊎ D 1 (e R.* b))
    (e∉ : ¬ D 1 e) where

    ν : V → ℕ
    ν = Place.ν e idem prime dec-D dec0 (bound e e∉)

    support : ∀ g → ¬ p ∣ Nm df prim g → ν g ≡ 0
    support g p∤ = factor-order e idem prime dec-D dec0 (bound e e∉) g (proj₁ (norm-conj df prim g))
      (proj₂ (norm-conj df prim g)) (unit-part e (Nm df prim g) e∉ p∤)

    zero-over : ∀ g → 0 < ν g → p ∣ Nm df prim g
    zero-over g pos = decidable-stable (PDiv.dec∣ p (Nm df prim g) p≠0) λ n → NP.<-irrefl (Eq.sym (support g n)) pos

------------------------------------------------------------------------
-- The totally ramified place over a prime p ∣ f.

module Ramified (Dom : DecDomain polyRing) (p : P) (p≉0 : ¬ p PR.≈ PR.0#) where

  open import Curves.RamifiedPlaceOrder isField inverse nontrivial m′ d d>0 f₀ f₀-below Dom p p≉0 using (module At)
  open import Curves.PlaceValuation polyRing Dom p p≉0 using (Div; Ex)

  module _ (euclid : ∀ x y → Div (PR._*_ x y) → Div x ⊎ Div y)
           (u : P) (f≈ : f PR.≈ PR._*_ u p) (u-prime : ¬ Div u)
           (val : ∀ x → ¬ x PR.≈ PR.0# → Σ ℕ λ e → Ex e x)
           {d′} (df : D1.Degree f d′) (prim : CR.Primitive (suc m′) f) where

    open At euclid u f≈ u-prime val using (Ord; Ord-one; Ord-scale; Ord-act; Ord-cong; Ord-unique; Ord-exists; Ord-nonzero)

    unit-ord : ∀ q → ¬ Div q → Ord 0 (ι q)
    unit-ord q nd = Ord-scale {0} (q , PR.sym (PR.*-identityʳ q) , nd) Ord-one

    support : ∀ g {n} → Ord n g → ¬ Div (Nm df prim g) → n ≡ 0
    support g {n} o nd = NP.m+n≡0⇒m≡0 n (Ord-unique (Ord-cong h (Ord-act o (proj₂ ex))) (unit-ord _ nd))
      where
      g* = proj₁ (norm-conj df prim g)
      h = proj₂ (norm-conj df prim g)
      ng* : ¬ g* ≋ 0v
      ng* z = Ord-nonzero (unit-ord _ nd) (R.trans (R.sym h) (R.trans (R.*-congˡ {g} z) (R.zeroʳ g)))
      ex = Ord-exists g* ng*

    zero-over : ∀ g {n} → Ord n g → 0 < n → Div (Nm df prim g)
    zero-over g o pos = to-Div (decidable-stable (PDiv.dec∣ p (Nm df prim g) p≉0)
      λ n → NP.<-irrefl (Eq.sym (support g o λ { (q , e) → n (divides q e) })) pos)
      where
      to-Div : ∀ {x} → p ∣ x → Div x
      to-Div (divides q e) = q , e
