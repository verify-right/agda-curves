{-# OPTIONS --safe --without-K #-}
-- Every affine point of a nonsingular y^m = f(x) has a local parameter.
--
-- R = F[x, y]/(y^m − f), f = X^d + f₀ (`Curves.TwoMapSuperelliptic`), ψ : F[X][Y] → R the quotient map
-- (`Curves.SuperellipticQuotientIso`). Let (a, b) be a point: b^m = f(a). `value G` = G(a, b) for G in F[X][Y].
--
-- Results.
--   `relation`  ψ(S)·(y − b) = ψ(Q)·(x − a), with value S = m·b^(m−1) and value Q = f′(a).
--   `parameter` if f is squarefree and m·1 ≠ 0, then there are s, u with value u ≠ 0 such that
--               ψ(u)·(x − a) = ψ(s)·(y − b)   or   ψ(u)·(y − b) = ψ(s)·(x − a).
-- So after inverting a function that does not vanish at (a, b), the maximal ideal (x − a, y − b) is principal:
-- the point is regular.
--
-- Reference: W. Fulton, Algebraic Curves, §3.1–3.2 (simple points and discrete valuation rings);
-- H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 6.3.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticRegularPoint {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField
  using (Ring; polyRing; const; coeff; _≈ₚ_; coeffs; at; eval; eval-cong; eval-+; eval-*; eval-const; *-const)
  renaming (_*ₚ_ to _*ᵖ_)
open import Algebra.Polynomial.Derivative isField using (_′)
open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (V; _≋_; 0v; _⊞_; act; f; R)
open import Curves.SuperellipticQuotientSpan isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (pe)
open import Curves.SuperellipticQuotientIso isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (ψ; module Ψ; ψ-cong; ψ-p₀; p₀; zs; act-yel; mu-cong; mu-zero)
open import Curves.SuperellipticRegular isField inverse nontrivial using (lin; quot; divide; eval-quot; Squarefree; nonsingular)
open import Data.Nat.Base using (zero)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
import Polynomial.ListRing
import Polynomial.IntegerSolver

private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing
  module RR = CommutativeRing R
  module PRL = Polynomial.ListRing polyRing
  module Y = CommutativeRing PRL.polyRing
open Polynomial.IntegerSolver PRL.polyRing using (solve; _:=_; _:+_; _:*_; :-_)
open import Algebra.Properties.Ring PR.ring using (-‿involutive)
open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)
open import Algebra.Properties.Semiring.Exp F.semiring using () renaming (_^_ to _^ᶠ_)

-- c as a constant of F[X][Y].
κ : Poly isField → PRL.Poly
κ p = PRL.const p

private
  κ-* : ∀ b c → κ (const (b ⊗ c)) Y.≈ κ (const b) Y.* κ (const c)
  κ-* b c = Y.sym (Y.trans (PRL.*-const (κ (const b)) (const c))
    (PRL.cons-cong (PR.trans (*-const (const c) b) (coeffs λ { zero → refl ; (suc n) → refl })) PRL.≈-refl))

  -- Y^n.
  ypow : ℕ → PRL.Poly
  ypow n = zs n ++ (const 𝟙 ∷ [])

private
  eval-Y : ∀ w → PRL.eval PRL.X w ≈ₚ w
  eval-Y w = PR.trans (PR.+-identityˡ _) (PR.trans (PR.*-congˡ {w} (PR.trans (PR.+-congˡ {PR.1#} (PR.zeroʳ w)) (PR.+-identityʳ PR.1#)))
    (PR.*-identityʳ w))

module At (a b : Fin (suc N)) (on : b ^ᶠ suc m′ ≡ eval f a) where

  value : PRL.Poly → Fin (suc N)
  value G = eval (PRL.eval G (const b)) a

  -- y − b and x − a.
  y-b x-a : PRL.Poly
  y-b = PRL.X Y.+ (Y.- κ (const b))
  x-a = κ (lin a)

  S : ℕ → PRL.Poly
  S zero = []
  S (suc n) = κ (const (b ^ᶠ n)) Y.+ PRL.X Y.* S n

  private
    ypow-suc : ∀ n → ypow (suc n) Y.≈ PRL.X Y.* ypow n
    ypow-suc n = Y.sym (PRL.X-shift (ypow n))

    power : ∀ n → ypow n Y.≈ κ (const (b ^ᶠ n)) Y.+ y-b Y.* S n
    power zero = Y.sym (Y.trans (Y.+-congˡ {κ (const 𝟙)} (Y.zeroʳ y-b)) (Y.+-identityʳ (κ (const 𝟙))))
    power (suc n) = Y.trans (ypow-suc n) (Y.trans (Y.*-congˡ {PRL.X} (power n)) (Y.trans
      (solve 4 (λ X cn cb s → X :* (cn :+ (X :+ (:- cb)) :* s) := cb :* cn :+ (X :+ (:- cb)) :* (cn :+ X :* s))
        Y.refl PRL.X (κ (const (b ^ᶠ n))) (κ (const b)) (S n))
      (Y.+-congʳ {y-b Y.* S (suc n)} (Y.sym (κ-* b (b ^ᶠ n))))))

    value-S : ∀ n → value (S (suc n)) ≡ (suc n ×ᶠ 𝟙) ⊗ (b ^ᶠ n)
    value-step : ∀ n → value (S (suc n)) ≡ (b ^ᶠ n) ⊕ (b ⊗ value (S n))
    value-step n = P.trans (eval-cong a step) (P.trans (eval-+ (const (b ^ᶠ n)) (const b *ᵖ PRL.eval (S n) (const b)) a)
      (P.cong₂ _⊕_ (eval-const (b ^ᶠ n) a) (P.trans (eval-* (const b) (PRL.eval (S n) (const b)) a)
        (P.cong (_⊗ value (S n)) (eval-const b a)))))
      where
      step : PRL.eval (S (suc n)) (const b) ≈ₚ PR._+_ (const (b ^ᶠ n)) (const b *ᵖ PRL.eval (S n) (const b))
      step = PR.trans (PRL.eval-+ (κ (const (b ^ᶠ n))) (PRL.X Y.* S n) (const b))
        (PR.+-cong (PRL.eval-const (const (b ^ᶠ n)) (const b))
          (PR.trans (PRL.eval-* PRL.X (S n) (const b)) (PR.*-congʳ {PRL.eval (S n) (const b)} (eval-Y (const b)))))

    value-S zero = P.trans (value-step zero) (P.trans (P.cong (𝟙 ⊕_) (F.zeroʳ b))
      (P.sym (F.*-identityʳ (𝟙 ⊕ 𝟘))))
    value-S (suc n) = P.trans (value-step (suc n)) (P.trans (P.cong (λ v → (b ^ᶠ suc n) ⊕ (b ⊗ v)) (value-S n))
      (P.trans (P.cong ((b ^ᶠ suc n) ⊕_) (P.trans (P.sym (F.*-assoc b _ _)) (P.trans (P.cong (_⊗ (b ^ᶠ n)) (F.*-comm b _)) (F.*-assoc _ b _))))
      (P.trans (P.cong (_⊕ ((suc n ×ᶠ 𝟙) ⊗ (b ^ᶠ suc n))) (P.sym (F.*-identityˡ (b ^ᶠ suc n))))
        (P.sym (F.distribʳ (b ^ᶠ suc n) 𝟙 (suc n ×ᶠ 𝟙))))))

  -- The two cofactors.
  cofactorʸ cofactorˣ : PRL.Poly
  cofactorʸ = S (suc m′)
  cofactorˣ = κ (quot a f)

  value-cofactorʸ : value cofactorʸ ≡ (suc m′ ×ᶠ 𝟙) ⊗ (b ^ᶠ m′)
  value-cofactorʸ = value-S m′

  value-cofactorˣ : value cofactorˣ ≡ eval (f ′) a
  value-cofactorˣ = P.trans (eval-cong a (PRL.eval-const (quot a f) (const b))) (eval-quot a f)

  private
    -- (y − b)·S = (x − a)·Q + (Y^m − f) in F[X][Y].
    identity : y-b Y.* cofactorʸ Y.≈ x-a Y.* cofactorˣ Y.+ p₀
    identity = Y.trans (solve 5 (λ t c nf fa xq → t := ((c :+ t) :+ nf) :+ ((:- c) :+ (:- nf)))
        Y.refl (y-b Y.* cofactorʸ) (κ (const (b ^ᶠ suc m′))) (κ (PR.-_ f)) (κ f) (x-a Y.* cofactorˣ))
      (Y.trans (Y.+-cong p₀≈ tail) (Y.+-comm p₀ (x-a Y.* cofactorˣ)))
      where
      p₀≈ : (κ (const (b ^ᶠ suc m′)) Y.+ y-b Y.* cofactorʸ) Y.+ κ (PR.-_ f) Y.≈ p₀
      p₀≈ = Y.trans (Y.+-congʳ {κ (PR.-_ f)} (Y.sym (power (suc m′))))
        (Y.trans (Y.+-comm (ypow (suc m′)) (κ (PR.-_ f)))
          (PRL.cons-cong (PR.+-identityʳ (PR.-_ f)) PRL.≈-refl))
      fsplit : f ≈ₚ PR._+_ (const (b ^ᶠ suc m′)) (lin a *ᵖ quot a f)
      fsplit = P.subst (λ v → f ≈ₚ PR._+_ (const v) (lin a *ᵖ quot a f)) (P.sym on) (divide a f)
      κfsplit : κ f Y.≈ κ (const (b ^ᶠ suc m′)) Y.+ x-a Y.* cofactorˣ
      κfsplit = Y.trans (PRL.cons-cong fsplit PRL.≈-refl)
        (Y.+-congˡ {κ (const (b ^ᶠ suc m′))} (Y.sym (Y.trans (PRL.*-const (κ (lin a)) (quot a f))
          (PRL.cons-cong (PR.*-comm (quot a f) (lin a)) PRL.≈-refl))))
      tail : (Y.- κ (const (b ^ᶠ suc m′))) Y.+ (Y.- κ (PR.-_ f)) Y.≈ x-a Y.* cofactorˣ
      tail = Y.trans (Y.+-congˡ {Y.- κ (const (b ^ᶠ suc m′))} (Y.trans (PRL.cons-cong (-‿involutive f) PRL.≈-refl) κfsplit))
        (solve 2 (λ c t → (:- c) :+ (c :+ t) := t) Y.refl (κ (const (b ^ᶠ suc m′))) (x-a Y.* cofactorˣ))

  -- ψ(S)·(y − b) = ψ(Q)·(x − a) in R.
  relation : act (ψ cofactorʸ) (ψ y-b) ≋ act (ψ cofactorˣ) (ψ x-a)
  relation = RR.trans (RR.*-comm (ψ cofactorʸ) (ψ y-b)) (RR.trans (RR.sym (Ψ.*-homo y-b cofactorʸ))
    (RR.trans (ψ-cong identity) (RR.trans (Ψ.+-homo (x-a Y.* cofactorˣ) p₀)
    (RR.trans (RR.+-cong (Ψ.*-homo x-a cofactorˣ) ψ-p₀)
    (RR.trans (RR.+-identityʳ (act (ψ x-a) (ψ cofactorˣ))) (RR.*-comm (ψ x-a) (ψ cofactorˣ)))))))

  private
    Parameter : PRL.Poly → PRL.Poly → Set
    Parameter t w = Σ PRL.Poly λ u → Σ PRL.Poly λ s → value u ≢ 𝟘 × act (ψ u) (ψ w) ≋ act (ψ s) (ψ t)

  parameter : Squarefree f → suc m′ ×ᶠ 𝟙 ≢ 𝟘 → Parameter y-b x-a ⊎ Parameter x-a y-b
  parameter sf char with eval (f ′) a ≟ 𝟘
  ... | no dx = inj₁ (cofactorˣ , cofactorʸ , (λ h → dx (P.trans (P.sym value-cofactorˣ) h)) , RR.sym relation)
  ... | yes dx = inj₂ (cofactorʸ , cofactorˣ ,
    (λ h → nonsingular m′ f sf char a b on (dx , P.trans (P.sym value-cofactorʸ) h)) , relation)
