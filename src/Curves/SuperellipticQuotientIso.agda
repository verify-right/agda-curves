{-# OPTIONS --safe --without-K #-}
-- The coordinate ring of y^m = f is the quotient of F[X][Y] by Y^m − f.
--
-- Notation as in `Curves.TwoMapSuperelliptic`: P = F[X], V = F[X]^m with y acting by `mu`, and
-- pe a = a·1 (`Curves.SuperellipticQuotientSpan.pe`).  F[X][Y] is `Polynomial.ListRing` over P.
-- p₀ = Y^m − f is `monic h₀` for h₀ = (−f, 0, …, 0) (coefficient list (−f, 0, …, 0, 1)).
-- MI.Mod = F[X][Y]/(p₀) is `Polynomial.ModIdeal`.
--
-- Result (`iso`).  The Horner map ψ(Σ_j a_j Y^j) = Σ_j a_j·y^j is a ring homomorphism F[X][Y] → V
-- (`Polynomial.ListRing.Substitution`) that kills p₀.  It induces a bijection MI.Mod → V with inverse
-- χ(v) = (v_0, …, v_{m−1}), and χ is a ring homomorphism.  So MI.Mod ≅ V as rings.
--
-- Proof outline.  (a) Division by the monic p₀ (`Reduction.UnivariateIdeal.ideal`, `bounded`) writes each F as
-- Q·p₀ + R with deg R < m.  (b) On polynomials of degree < m, ψ is the coefficient map (`ψ-coeff`), because
-- y^j = e_j (`mu^-e`).  (c) Hence ψ F = ψ G forces R_F = R_G and F ≡ G mod p₀.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticQuotientIso {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing; Semiring)
open import Algebra.Morphism.Structures using (IsSemiringHomomorphism)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
open import Curves.SuperellipticQuotientSpan isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (pe; act-pe)
open import Algebra.Polynomial.Base isField using (polyRing; const; coeff; _≈ₚ_; coeffs; at; zero-*; ≈-sym; ≈-trans; ≈-refl; _*ₚ_; _+ₚ_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
import Data.Nat.Properties as NP
import Data.Vec.Base as Vec
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
import Polynomial.ListRing
import Polynomial.ModIdeal
import Polynomial.Elimination
import Polynomial.IntegerSolver
import Reduction.UnivariateIdeal
open import Reduction.MonicSemantics polyRing using (monic)

module PR = CommutativeRing polyRing
module PRL = Polynomial.ListRing polyRing
module RR = CommutativeRing R
module UI = Reduction.UnivariateIdeal polyRing
open Polynomial.Elimination (CommutativeRing.+-monoid polyRing) using (Computes)
open Polynomial.IntegerSolver PRL.polyRing using (solve; _:=_; _:+_; _:*_; :-_)
infixl 6 _+Y_
infixl 7 _*Y_
infix 4 _≈Y_
_+Y_ _*Y_ : PRL.Poly → PRL.Poly → PRL.Poly
_+Y_ = PRL._+ₚ_
_*Y_ = PRL._*ₚ_
-Y_ : PRL.Poly → PRL.Poly
-Y_ = PRL.-ₚ_
_≈Y_ : PRL.Poly → PRL.Poly → Set _
_≈Y_ = PRL._≈ₚ_

------------------------------------------------------------------------
-- Equality helpers.

≡→≈ : ∀ {x y : P} → x ≡ y → x ≈ₚ y
≡→≈ refl = ≈-refl

≋-refl : ∀ {v : V} → v ≋ v
≋-refl _ = ≈-refl

≋-trans : ∀ {u v w : V} → u ≋ v → v ≋ w → u ≋ w
≋-trans e f c = ≈-trans (e c) (f c)

≋-sym : ∀ {u v : V} → u ≋ v → v ≋ u
≋-sym e c = ≈-sym (e c)

------------------------------------------------------------------------
-- Facts on μ and y.

mu-cong : ∀ {u v : V} → u ≋ v → mu u ≋ mu v
mu-cong e Fin.zero = PR.*-cong (≈-refl {f}) (e (Fin.fromℕ m′))
mu-cong e (Fin.suc j) = e (Fin.inject₁ j)

mu^-cong : ∀ k {u v : V} → u ≋ v → mu^ k u ≋ mu^ k v
mu^-cong zero e = e
mu^-cong (suc k) e = mu-cong (mu^-cong k e)

mu-zero : mu 0v ≋ 0v
mu-zero Fin.zero = PR.zeroʳ f
mu-zero (Fin.suc j) = ≈-refl

-- y acts as μ: act y u = μ u.
yel : V
yel = mu 1v

act-yel : ∀ u → act yel u ≋ mu u
act-yel u c = ≈-trans (act-comm yel u c) (≈-trans (act-mu u 1v c) (mu-cong (act-one u) c))

------------------------------------------------------------------------
-- The constants pe a = a·1 in V.

pe-cong : ∀ {a b} → a ≈ₚ b → pe a ≋ pe b
pe-cong e c = PR.*-cong e (≈-refl {1v c})

pe-+ : ∀ a b c → pe (a +ₚ b) c ≈ₚ (pe a ⊞ pe b) c
pe-+ a b c = PR.distribʳ (1v c) a b

pe-* : ∀ a b c → pe (a *ₚ b) c ≈ₚ act (pe a) (pe b) c
pe-* a b c = ≈-trans (PR.*-assoc a b (1v c)) (≈-sym (act-pe a (pe b) c))

pe-1 : ∀ c → pe (const 𝟙) c ≈ₚ 1v c
pe-1 Fin.zero = PR.*-identityˡ (const 𝟙)
pe-1 (Fin.suc _) = PR.zeroʳ (const 𝟙)

pe-hom : IsSemiringHomomorphism (Semiring.rawSemiring (CommutativeRing.semiring polyRing))
  (Semiring.rawSemiring (CommutativeRing.semiring R)) pe
pe-hom = record
  { isNearSemiringHomomorphism = record
    { +-isMonoidHomomorphism = record
      { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = pe-cong } ; homo = pe-+ }
      ; ε-homo = λ c → ≈-refl }
    ; *-homo = pe-* }
  ; 1#-homo = pe-1 }

-- pe(−f) + pe(f) = 0.
pe-cancel : ∀ c → (pe ((PR.-_ f)) ⊞ pe f) c ≈ₚ []
pe-cancel c = ≈-trans (PR.sym (PR.distribʳ (1v c) ((PR.-_ f)) f))
  (≈-trans (PR.*-cong (PR.-‿inverseˡ f) (≈-refl {1v c})) (zero-* (1v c) ≈-refl))

------------------------------------------------------------------------
-- The standard basis: y^j = e_j, where e_j has constant 1 in component j.

e-same : ∀ j → e j j ≡ const 𝟙
e-same j with j FinP.≟ j
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

e-other : ∀ j c → c ≢ j → e j c ≡ []
e-other j c ne with c FinP.≟ j
... | yes q = ⊥-elim (ne q)
... | no _ = refl

e0 : e Fin.zero ≋ 1v
e0 Fin.zero = ≈-refl
e0 (Fin.suc c) = ≈-refl

mu-e : ∀ j → mu (e (Fin.inject₁ j)) ≋ e (Fin.suc j)
mu-e j Fin.zero = P.subst (λ q → f *ₚ q ≈ₚ []) (P.sym (e-other (Fin.inject₁ j) (Fin.fromℕ m′) (FinP.fromℕ≢inject₁ {i = j})))
  (PR.zeroʳ f)
mu-e j (Fin.suc c) with c FinP.≟ j
... | yes refl = ≡→≈ (e-same (Fin.inject₁ c))
... | no ne = ≡→≈ (e-other (Fin.inject₁ j) (Fin.inject₁ c) (λ q → ne (FinP.inject₁-injective q)))

mu^-e : ∀ n j → Fin.toℕ j ≡ n → mu^ n 1v ≋ e j
mu^-e zero Fin.zero _ = ≋-sym e0
mu^-e (suc n) (Fin.suc j) q = ≋-trans (mu-cong (mu^-e n (Fin.inject₁ j) (P.trans (FinP.toℕ-inject₁ j) (NP.suc-injective q))))
  (mu-e j)
mu^-e (suc n) Fin.zero ()

-- y^m = f in V.
mu^m-f : mu^ (suc m′) 1v ≋ pe f
mu^m-f = ≋-trans (mu-cong (mu^-e m′ (Fin.fromℕ m′) (FinP.toℕ-fromℕ m′))) last-case
  where
  last-case : mu (e (Fin.fromℕ m′)) ≋ pe f
  last-case Fin.zero = ≡→≈ (P.cong (f *ₚ_) (e-same (Fin.fromℕ m′)))
  last-case (Fin.suc j) = ≈-trans (≡→≈ (e-other (Fin.fromℕ m′) (Fin.inject₁ j) (λ q → FinP.fromℕ≢inject₁ {i = j} (P.sym q))))
    (≈-sym (PR.zeroʳ f))

------------------------------------------------------------------------
-- The Horner map ψ and its ring-homomorphism properties.

ψ : PRL.Poly → V
ψ [] = 0v
ψ (a ∷ F) = pe a ⊞ act yel (ψ F)

Rsemi : Semiring _ _
Rsemi = CommutativeRing.semiring R

ψ-computes : Computes (Semiring.+-commutativeMonoid Rsemi) pe (act yel) ψ
ψ-computes = record { on-[] = λ c → ≈-refl ; on-∷ = λ a p c → ≈-refl }

module Ψ = PRL.Substitution Rsemi pe-hom yel (λ a → act-comm (pe a) yel) ψ-computes

ψ-cong : ∀ {p q : PRL.Poly} → p ≈Y q → ψ p ≋ ψ q
ψ-cong = Ψ.cong

-- Multiplication by the monic p₀ = Y^m − f.
h₀ : Vec.Vec P (suc m′)
h₀ = (PR.-_ f) Vec.∷ Vec.replicate m′ []

p₀ : PRL.Poly
p₀ = monic h₀

module MI = Polynomial.ModIdeal PRL.polyRing p₀


-- The list of k zero coefficients.
zs : ℕ → PRL.Poly
zs k = Vec.toList (Vec.replicate k [])

ψ-zeros : ∀ k T → ψ (zs k ++ T) ≋ mu^ k (ψ T)
ψ-zeros zero T = ≋-refl
ψ-zeros (suc k) T c = ≈-trans (PR.+-identityˡ (act yel (ψ (zs k ++ T)) c))
  (≈-trans (act-yel (ψ (zs k ++ T)) c) (mu-cong (ψ-zeros k T) c))

ψ-one : ψ (const 𝟙 ∷ []) ≋ 1v
ψ-one c = ≈-trans (PR.+-cong (pe-1 c) (≈-trans (act-yel 0v c) (mu-zero c))) (PR.+-identityʳ (1v c))

ψ-p₀ : ψ p₀ ≋ 0v
ψ-p₀ c = ≈-trans (PR.+-cong ≈-refl (≈-trans (act-yel (ψ T) c)
    (≈-trans (mu-cong (≋-trans (ψ-zeros m′ (const 𝟙 ∷ [])) (mu^-cong m′ ψ-one)) c) (mu^m-f c))))
  (pe-cancel c)
  where
  T : PRL.Poly
  T = zs m′ ++ (const 𝟙 ∷ [])

------------------------------------------------------------------------
-- ψ on polynomials of degree at most m: coefficients.

vecV : PRL.Poly → V
vecV F c = PRL.coeff F (Fin.toℕ c)

coeff-beyond : ∀ (F : PRL.Poly) (n : ℕ) → length F ≤ n → PRL.coeff F n ≈ₚ []
coeff-beyond [] n _ = ≈-refl
coeff-beyond (a ∷ F) zero ()
coeff-beyond (a ∷ F) (suc n) (s≤s le) = coeff-beyond F n le

ψ-coeff : ∀ F → length F ≤ suc m′ → ∀ c → ψ F c ≈ₚ vecV F c
ψ-coeff [] _ c = ≈-refl
ψ-coeff (a ∷ F) (s≤s le) c = go c
  where
  IH : ∀ c → ψ F c ≈ₚ vecV F c
  IH = ψ-coeff F (NP.≤-trans le (NP.n≤1+n m′))

  last-zero : PRL.coeff F (Fin.toℕ (Fin.fromℕ m′)) ≈ₚ []
  last-zero = P.subst (λ t → PRL.coeff F t ≈ₚ []) (P.sym (FinP.toℕ-fromℕ m′)) (coeff-beyond F m′ le)

  go : ∀ c → ψ (a ∷ F) c ≈ₚ vecV (a ∷ F) c
  go Fin.zero = ≈-trans (PR.+-cong (PR.*-identityʳ a)
      (≈-trans (act-yel (ψ F) Fin.zero)
        (≈-trans (PR.*-cong (≈-refl {f}) (≈-trans (IH (Fin.fromℕ m′)) last-zero)) (PR.zeroʳ f))))
    (PR.+-identityʳ a)
  go (Fin.suc j) = ≈-trans (PR.+-cong (PR.zeroʳ a) (act-yel (ψ F) (Fin.suc j)))
    (≈-trans (PR.+-identityˡ _)
      (≈-trans (IH (Fin.inject₁ j)) (≡→≈ (P.cong (PRL.coeff F) (FinP.toℕ-inject₁ j)))))

------------------------------------------------------------------------
-- Inverse of ψ on V: the list (v_0, …, v_{m−1}).

vl : (n : ℕ) → (Fin.Fin n → P) → PRL.Poly
vl zero g = []
vl (suc n) g = g Fin.zero ∷ vl n (λ j → g (Fin.suc j))

vl-length : ∀ n g → length (vl n g) ≡ n
vl-length zero g = refl
vl-length (suc n) g = P.cong suc (vl-length n (λ j → g (Fin.suc j)))

vl-coeff : ∀ n g (j : Fin.Fin n) → PRL.coeff (vl n g) (Fin.toℕ j) ≈ₚ g j
vl-coeff (suc n) g Fin.zero = ≈-refl
vl-coeff (suc n) g (Fin.suc j) = vl-coeff n (λ i → g (Fin.suc i)) j

χ : V → PRL.Poly
χ v = vl (suc m′) (λ j → v j)

ψ-χ : ∀ v → ψ (χ v) ≋ v
ψ-χ v c = ≈-trans (ψ-coeff (χ v) (NP.≤-reflexive (vl-length (suc m′) (λ j → v j))) c)
  (vl-coeff (suc m′) (λ j → v j) c)

------------------------------------------------------------------------
-- Division by p₀ and the kernel of ψ.

ψ-p₀-mul : ∀ Q → ψ (Q *Y p₀) ≋ 0v
ψ-p₀-mul Q = ≋-trans (Ψ.*-homo Q p₀) (≋-trans (act-cong {ψ Q} {ψ Q} {ψ p₀} {0v} (≋-refl {ψ Q}) ψ-p₀) (RR.zeroʳ (ψ Q)))

-- ψ F = ψ (remainder of F): the quotient part is killed by ψ.
ψ-red : ∀ F → ψ F ≋ ψ (UI.reduceₚ h₀ F)
ψ-red F = ≋-trans (ψ-cong (UI.ideal h₀ F))
  (≋-trans (Ψ.+-homo (UI.quotientₚ h₀ F *Y p₀) (UI.reduceₚ h₀ F))
    (≋-trans (RR.+-cong (ψ-p₀-mul (UI.quotientₚ h₀ F)) ≋-refl) (RR.+-identityˡ (ψ (UI.reduceₚ h₀ F)))))

-- Polynomials of degree at most m with equal coefficients are equal.
same-coeff : ∀ A B → length A ≤ suc m′ → length B ≤ suc m′ →
  (∀ c → PRL.coeff A (Fin.toℕ c) ≈ₚ PRL.coeff B (Fin.toℕ c)) → A ≈Y B
same-coeff A B lA lB eq = PRL.coeffs tail
  where
  tail : ∀ t → PRL.coeff A t ≈ₚ PRL.coeff B t
  tail t with t NP.<? suc m′
  ... | yes lt = P.subst (λ s → PRL.coeff A s ≈ₚ PRL.coeff B s) (FinP.toℕ-fromℕ< lt) (eq (Fin.fromℕ< lt))
  ... | no ¬lt = ≈-trans (coeff-beyond A t (NP.≤-trans lA (NP.≮⇒≥ ¬lt)))
      (≈-sym (coeff-beyond B t (NP.≤-trans lB (NP.≮⇒≥ ¬lt))))

-- Division identity in F[X][Y]: (Q_G·p + R_G) + p·(Q_F − Q_G) = R_G + Q_F·p.
cancel-id : ∀ QG RG QF p → (((QG *Y p) +Y RG) +Y (p *Y (QF +Y (-Y QG)))) ≈Y (RG +Y (QF *Y p))
cancel-id QG RG QF p = solve 4 (λ QG RG QF p → ((QG :* p :+ RG) :+ p :* (QF :+ (:- QG))) := (RG :+ QF :* p))
  PRL.≈-refl QG RG QF p

-- ψ identifies F with its remainder modulo p₀.
ψ-inj : ∀ F G → ψ F ≋ ψ G → F MI.≈ᵖ G
ψ-inj F G e = MI.cong-by (QF +Y (-Y QG)) (PRL.≈-trans hF
    (PRL.≈-trans (PRL.+-cong (PRL.≈-refl {QF *Y p₀}) eR)
      (PRL.≈-trans (PRL.+-comm (QF *Y p₀) RG)
        (PRL.≈-trans (PRL.≈-sym (cancel-id QG RG QF p₀))
          (PRL.≈-sym (PRL.+-cong hG (PRL.≈-refl {p₀ *Y (QF +Y (-Y QG))})))))))
  where
  RF = UI.reduceₚ h₀ F
  RG = UI.reduceₚ h₀ G
  QF = UI.quotientₚ h₀ F
  QG = UI.quotientₚ h₀ G
  hF : F ≈Y ((QF *Y p₀) +Y RF)
  hF = UI.ideal h₀ F
  hG : G ≈Y ((QG *Y p₀) +Y RG)
  hG = UI.ideal h₀ G
  lenF : length RF ≤ suc m′
  lenF = NP.≤-reflexive (UI.bounded h₀ F)
  lenG : length RG ≤ suc m′
  lenG = NP.≤-reflexive (UI.bounded h₀ G)
  eRR : ψ RF ≋ ψ RG
  eRR = ≋-trans (≋-sym (ψ-red F)) (≋-trans e (ψ-red G))
  eR : RF ≈Y RG
  eR = same-coeff RF RG lenF lenG (λ c → ≈-trans (≈-sym (ψ-coeff RF lenF c))
    (≈-trans (eRR c) (ψ-coeff RG lenG c)))

-- ψ respects the ideal (p₀): ψ(G + p₀·w) = ψ G.
ψ-p₀-mul' : ∀ w → ψ (p₀ *Y w) ≋ 0v
ψ-p₀-mul' w = ≋-trans (ψ-cong (CommutativeRing.*-comm PRL.polyRing p₀ w)) (ψ-p₀-mul w)

ψ-mod : ∀ {F G} → F MI.≈ᵖ G → ψ F ≋ ψ G
ψ-mod {F} {G} (MI.cong-by w e) = ≋-trans (ψ-cong e)
  (≋-trans (Ψ.+-homo G (p₀ *Y w))
    (≋-trans (RR.+-cong (≋-refl {ψ G}) (ψ-p₀-mul' w)) (RR.+-identityʳ (ψ G))))

-- ψ is injective on MI.Mod.
ψ-mod-inj : ∀ {F G} → ψ F ≋ ψ G → F MI.≈ᵖ G
ψ-mod-inj {F} {G} = ψ-inj F G

-- The inverse χ respects sums and products (by injectivity of ψ).
χ-+ : ∀ v w → χ (v ⊞ w) MI.≈ᵖ (χ v +Y χ w)
χ-+ v w = ψ-inj _ _ (≋-trans (ψ-χ (v ⊞ w))
  (≋-trans (RR.+-cong (≋-sym (ψ-χ v)) (≋-sym (ψ-χ w))) (≋-sym (Ψ.+-homo (χ v) (χ w)))))

χ-* : ∀ v w → χ (act v w) MI.≈ᵖ (χ v *Y χ w)
χ-* v w = ψ-inj _ _ (≋-trans (ψ-χ (act v w))
  (≋-trans (RR.*-cong (≋-sym (ψ-χ v)) (≋-sym (ψ-χ w))) (≋-sym (Ψ.*-homo (χ v) (χ w)))))

-- The ring isomorphism MI.Mod ≅ V.
iso :
  ψ (const 𝟙 ∷ []) ≋ 1v ×
  (∀ A B → ψ (A +Y B) ≋ ψ A ⊞ ψ B) ×
  (∀ A B → ψ (A *Y B) ≋ act (ψ A) (ψ B)) ×
  (∀ {A B} → A MI.≈ᵖ B → ψ A ≋ ψ B) ×
  (∀ {A B} → ψ A ≋ ψ B → A MI.≈ᵖ B) ×
  (∀ v → ψ (χ v) ≋ v) ×
  (∀ A → χ (ψ A) MI.≈ᵖ A) ×
  (∀ v w → χ (v ⊞ w) MI.≈ᵖ (χ v +Y χ w)) ×
  (∀ v w → χ (act v w) MI.≈ᵖ (χ v *Y χ w))
iso = ψ-one , Ψ.+-homo , Ψ.*-homo , ψ-mod , ψ-mod-inj , ψ-χ , χ-ψ , χ-+ , χ-*
  where
  χ-ψ : ∀ A → χ (ψ A) MI.≈ᵖ A
  χ-ψ A = ψ-inj _ _ (ψ-χ (ψ A))
