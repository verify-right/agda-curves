{-# OPTIONS --safe --without-K #-}
-- Nonsingularity of the affine curve y^m = f(x) over a finite field.
--
-- F(x, y) = y^m − f(x) has ∂F/∂x = −f′(x) and ∂F/∂y = m·y^(m−1).
--
-- Result (`nonsingular`). If f is squarefree (every square divisor has a constant base) and m·1 ≠ 0, then at every
-- point (a, b) with b^m = f(a) the two partial derivatives do not both vanish.
-- `eval-quot`: the quotient of p by X − a takes the value p′(a) at a.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 6.3.1;
-- W. Fulton, Algebraic Curves, §3.1 (simple points).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticRegular {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; module _∣_; _∣_)
open import Algebra.Polynomial.Derivative isField using (_′; deriv-cong; deriv-+; deriv-*)
open import Data.Nat.Base using (zero; _∸_)
open import Data.Nat.Base using (_≤_; z≤n)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary using (¬_; yes; no)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality as P using (refl)
import LinearAlgebra.FieldIntegral isField inverse as FI

private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing

open import Curves.SuperellipticRegularDivision Ring public using (lin; quot; divide)
open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)
open import Algebra.Properties.Semiring.Exp F.semiring using () renaming (_^_ to _^ᶠ_)

private
  eval-lin : ∀ a → eval (lin a) a ≡ 𝟘
  eval-lin a = P.trans (eval-+ X (-ₚ const a) a)
    (P.trans (P.cong₂ _⊕_ eval-X′ (P.trans (eval-neg (const a) a) (P.cong ⊖_ (eval-const a a)))) (F.-‿inverseʳ a))
    where
    eval-X′ : eval X a ≡ a
    eval-X′ = P.trans (F.+-identityˡ _) (P.trans (P.cong (a ⊗_) (P.trans (P.cong (𝟙 ⊕_) (F.zeroʳ a)) (F.+-identityʳ 𝟙))) (F.*-identityʳ a))

  eval-lin′ : ∀ a → eval (lin a ′) a ≡ 𝟙
  eval-lin′ a = P.trans (eval-cong a step) (eval-const 𝟙 a)
    where
    step : lin a ′ ≈ₚ const 𝟙
    step = coeffs λ { zero → F.+-identityʳ 𝟙 ; (suc zero) → refl ; (suc (suc n)) → refl }

  eval-const′ : ∀ c x → eval (const c ′) x ≡ 𝟘
  eval-const′ c x = eval-zero {const c ′} x (coeffs λ { zero → refl ; (suc n) → refl })

eval-quot : ∀ a p → eval (quot a p) a ≡ eval (p ′) a
eval-quot a p = P.sym (begin
  eval (p ′) a                                   ≡⟨ eval-cong a (deriv-cong (divide a p)) ⟩
  eval ((c +ₚ L *ₚ Q) ′) a                       ≡⟨ eval-cong a (deriv-+ c (L *ₚ Q)) ⟩
  eval (c ′ +ₚ (L *ₚ Q) ′) a                     ≡⟨ eval-+ (c ′) ((L *ₚ Q) ′) a ⟩
  eval (c ′) a ⊕ eval ((L *ₚ Q) ′) a             ≡⟨ P.cong₂ _⊕_ (eval-const′ (eval p a) a) (eval-cong a (deriv-* L Q)) ⟩
  𝟘 ⊕ eval (L ′ *ₚ Q +ₚ L *ₚ Q ′) a             ≡⟨ F.+-identityˡ _ ⟩
  eval (L ′ *ₚ Q +ₚ L *ₚ Q ′) a                  ≡⟨ eval-+ (L ′ *ₚ Q) (L *ₚ Q ′) a ⟩
  eval (L ′ *ₚ Q) a ⊕ eval (L *ₚ Q ′) a          ≡⟨ P.cong₂ _⊕_ (eval-* (L ′) Q a) (eval-* L (Q ′) a) ⟩
  (eval (L ′) a ⊗ eval Q a) ⊕ (eval L a ⊗ eval (Q ′) a)
                                                 ≡⟨ P.cong₂ _⊕_ (P.cong (_⊗ eval Q a) (eval-lin′ a))
                                                                (P.cong (_⊗ eval (Q ′) a) (eval-lin a)) ⟩
  (𝟙 ⊗ eval Q a) ⊕ (𝟘 ⊗ eval (Q ′) a)           ≡⟨ P.cong₂ _⊕_ (F.*-identityˡ _) (F.zeroˡ _) ⟩
  eval Q a ⊕ 𝟘                                   ≡⟨ F.+-identityʳ _ ⟩
  eval Q a                                       ∎)
  where
  open P.≡-Reasoning
  c = const (eval p a)
  L = lin a
  Q = quot a p

-- Every square divisor has a constant base.
Squarefree : Poly → Set
Squarefree f = ∀ g h → f ≈ₚ ((g *ₚ g) *ₚ h) → ∀ n → 1 ≤ n → coeff g n ≡ 𝟘

private
  divide-root : ∀ a p → eval p a ≡ 𝟘 → p ≈ₚ lin a *ₚ quot a p
  divide-root a p z = PR.trans (divide a p) (PR.trans (PR.+-congʳ {lin a *ₚ quot a p} zc) (PR.+-identityˡ _))
    where
    zc : const (eval p a) ≈ₚ []
    zc = coeffs λ { zero → z ; (suc n) → refl }

no-double-root : ∀ f → Squarefree f → ∀ a → eval f a ≡ 𝟘 → eval (f ′) a ≡ 𝟘 → ⊥
no-double-root f sf a z z′ = nontrivial (P.trans (P.sym lead) (sf (lin a) r eq 1 (Data.Nat.Base.s≤s z≤n)))
  where
  q = quot a f
  r = quot a q
  zq : eval q a ≡ 𝟘
  zq = P.trans (eval-quot a f) z′
  eq : f ≈ₚ ((lin a *ₚ lin a) *ₚ r)
  eq = PR.trans (divide-root a f z) (PR.trans (PR.*-congˡ {lin a} (divide-root a q zq)) (PR.sym (PR.*-assoc (lin a) (lin a) r)))
  lead : coeff (lin a) 1 ≡ 𝟙
  lead = refl

private
  pow≢0 : ∀ b → b ≢ 𝟘 → ∀ n → b ^ᶠ n ≢ 𝟘
  pow≢0 b nz zero = nontrivial
  pow≢0 b nz (suc n) = FI.integral nz (pow≢0 b nz n)

  pow-zero : ∀ b n → b ^ᶠ n ≡ 𝟘 → b ≡ 𝟘
  pow-zero b n h with b ≟ 𝟘
  ... | yes z = z
  ... | no nz = ⊥-elim (pow≢0 b nz n h)

  factor-zero : ∀ a b → a ≢ 𝟘 → a ⊗ b ≡ 𝟘 → b ≡ 𝟘
  factor-zero a b nz h with b ≟ 𝟘
  ... | yes z = z
  ... | no nb = ⊥-elim (FI.integral nz nb h)

-- The partial derivatives of y^m − f(x) do not vanish together at a point of the curve.
nonsingular : ∀ m′ f → Squarefree f → suc m′ ×ᶠ 𝟙 ≢ 𝟘 → ∀ a b → b ^ᶠ suc m′ ≡ eval f a →
  ¬ (eval (f ′) a ≡ 𝟘 × (suc m′ ×ᶠ 𝟙) ⊗ (b ^ᶠ m′) ≡ 𝟘)
nonsingular zero f sf char a b on (_ , dy) = char (P.trans (P.sym (F.*-identityʳ _)) dy)
nonsingular (suc k) f sf char a b on (dx , dy) = no-double-root f sf a (P.trans (P.sym on) b^m) dx
  where
  b0 : b ≡ 𝟘
  b0 = pow-zero b (suc k) (factor-zero _ _ char dy)
  b^m : b ^ᶠ suc (suc k) ≡ 𝟘
  b^m = P.trans (P.cong (_⊗ (b ^ᶠ suc k)) b0) (F.zeroˡ _)
