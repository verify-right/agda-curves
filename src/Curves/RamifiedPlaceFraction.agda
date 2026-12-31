{-# OPTIONS --safe --without-K #-}
-- The ramified place P of y^m = f(x) over p ∣ f (f squarefree), as a discrete valuation of the function field.
--
-- `zeroOrder`: ord_P of `Curves.RamifiedPlace.Order` is a `Curves.FractionZeroOrder.ZeroOrder` of
-- R = F[x][y]/(y^m − f) (`Curves.SuperellipticRing.R`). R is a domain here because ord_P(ab) = ord_P a + ord_P b
-- forces ab ≠ 0. `module Field` is `FractionZeroOrder.Fraction` for it: ord_P(a/b) = ord_P a − ord_P b on K = Frac R.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3(b).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; zero; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.RamifiedPlaceFraction {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField using (polyRing; _≈ₚ_; at)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.List.Base using ([])
open import Algebra.Polynomial.Degree isField _≟_ using (view; zero-poly; degree; leading)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.PolynomialDegree (Algebra.Polynomial.Base.Ring isField) OP.dom as D1
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below using (V; _≋_; 0v; 1v; R; f)
open import Curves.RamifiedPlace isField inverse nontrivial m′ d d>0 f₀ f₀-below using (module Order)
open import Curves.FractionZeroOrder using (ZeroOrder; module Fraction)
private module C = CommutativeRing polyRing

dec-zero : (a : V) → Dec (a ≋ 0v)
dec-zero a = all? (λ j → dz (a j))
  where
  dz : (q : Poly isField) → Dec (q ≈ₚ [])
  dz q with view q
  ... | zero-poly z = yes z
  ... | degree n D _ = no λ z → leading D (at z n)

one≉0 : ¬ (1v ≋ 0v)
one≉0 h = nontrivial (at (h Data.Fin.Base.zero) zero)

module _ (p : Poly isField) (e : ℕ) (Dp : PD.Degree p (suc e)) (irr : IP.Irr p (suc e))
         (sqf : ∀ g h → f C.≈ (g C.* g) C.* h → D1.Bound g 0)
         (u : Poly isField) (f≈ : f C.≈ u C.* p) where

  open Order p e Dp irr sqf u f≈ using (Ord; Ord-cong; Ord-unique; Ord-nonzero; Ord-exists; Ord-act; Ord-+)

  ν : V → ℕ
  ν v with dec-zero v
  ... | yes _ = 0
  ... | no nz = proj₁ (Ord-exists v nz)

  ν-Ord : ∀ {v} → ¬ v ≋ 0v → Ord (ν v) v
  ν-Ord {v} nz with dec-zero v
  ... | yes z = ⊥-elim (nz z)
  ... | no nz′ = proj₂ (Ord-exists v nz′)

  private
    ν-cong : ∀ {a b} → a ≋ b → ν a ≡ ν b
    ν-cong {a} {b} a≈b with dec-zero a | dec-zero b
    ... | yes _ | yes _ = refl
    ... | yes za | no nb = ⊥-elim (nb (λ j → C.trans (C.sym (a≈b j)) (za j)))
    ... | no na | yes zb = ⊥-elim (na (λ j → C.trans (a≈b j) (zb j)))
    ... | no na | no nb = Ord-unique (Ord-cong a≈b (proj₂ (Ord-exists a na))) (proj₂ (Ord-exists b nb))

    module R = CommutativeRing R

    *-nonzero : ∀ {a b} → ¬ a ≋ 0v → ¬ b ≋ 0v → ¬ R._*_ a b ≋ 0v
    *-nonzero na nb = Ord-nonzero (Ord-act (ν-Ord na) (ν-Ord nb))

  zeroOrder : ZeroOrder R
  zeroOrder = record
    { ν = ν ; ν-cong = ν-cong ; *-nonzero = *-nonzero
    ; ν-* = λ na nb → Ord-unique (ν-Ord (*-nonzero na nb)) (Ord-act (ν-Ord na) (ν-Ord nb))
    ; +-strict = λ na nb lt → let o = Ord-+ (ν-Ord na) (ν-Ord nb) lt in
        Ord-nonzero o , Ord-unique (ν-Ord (Ord-nonzero o)) o }

  module Field = Fraction R zeroOrder dec-zero one≉0
