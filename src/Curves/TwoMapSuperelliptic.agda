{-# OPTIONS --safe --without-K #-}
-- Affine points of y^m = f(x) over F_q, q = s²:   N_affine + 1 ≤ q + (2g+1)·s,   2g = (m−1)(d−1).
--
-- Hypotheses: f = X^d + f₀ monic of degree d > 0, gcd(m, d) = 1, s = p^e with p prime and p = 0 in F,
-- s > (g+1)². No smoothness or squarefreeness: g is the genus of the semigroup ⟨m,d⟩ (the arithmetic genus).
--
-- Construction. The coordinate ring F[x][y]/(y^m − f) is F[x]^m: the vector v stands for Σ_{j<m} v_j y^j, and
-- multiplication by y is μ (`mu`), so a·v = Σ_j a_j μ^j v. A linear map commuting with μ is determined by its
-- value at 1; this gives commutativity and associativity. The pole order ν is the degree of
--     Nm v = Σ_j v_j(t^m) t^(jd) ∈ F[t]                       (x = t^m, y ≈ t^d at infinity).
-- The exponents of different j do not meet (gcd(m, d) = 1), so Nm is injective, and Nm(a·b) − Nm a · Nm b has
-- degree below ν a + ν b because t^(md) − f(t^m) has degree at most m(d−1). Hence ν is a valuation, the
-- monomials x^i y^j with im + jd ≤ k span {ν ≤ k}, and `Curves.TwoMapBound` applies.
--
-- Sources: E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430,
-- https://www.numdam.org/item/SB_1972-1973__15__234_0/ ; W. M. Schmidt, Equations over Finite Fields, LNM 536;
-- the weighted-degree valuation is that of C_{ab} curves (S. Miura; R. Matsumoto, "The C_ab curve", 1998).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _<_; _≤_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.TwoMapSuperelliptic {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (vanish; below; below-+; below-*; below-mono; below-cong)
open import Data.Nat.Base using (zero; _∸_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; inject₁)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ; toℕ-inject₁; toℕ-injective; fromℕ≢inject₁; inject₁-injective; suc-injective; any?)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary using (¬_; yes; no; ¬?)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Curves.SemigroupMembership (suc m′) d (s≤s z≤n) cop using (rep-unique)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above; view; zero-poly; degree; degree-unique; degree-cong; module Domain)
open DB.Decidable _≟_ using (degree-below; below-degree; degree-+; module Field)
open Field inverse using (integral)
open Domain integral using (degree-*)

private
  m : ℕ
  m = suc m′

  F : CommutativeRing _ _
  F = record { isCommutativeRing = isField }
  module F = CommutativeRing F
  module PR = CommutativeRing polyRing

P : Set
P = Poly isField

open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)
open import Algebra.Properties.Monoid.Sum PR.+-monoid using (sum-init-last)
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.CommutativeMonoid.Sum PR.+-commutativeMonoid using (∑-distrib-+; ∑-comm)
open import Algebra.Properties.Semiring.Sum PR.semiring using (*-distribˡ-sum; *-distribʳ-sum)
import Curves.FinSumHom PR.+-monoid as SP
import Curves.FinSumHom F.+-monoid as SF
open SP.Into F.+-monoid using () renaming (sum-hom to sum-coeff)
open import Relation.Binary.Reasoning.Setoid PR.setoid

------------------------------------------------------------------------
-- Sums and powers of X.

sumP-cong : ∀ {n} (g h : Fin n → P) → (∀ i → g i ≈ₚ h i) → sumP g ≈ₚ sumP h
sumP-cong {n} g h e = SP.sum-cong {n} {g} {h} e

sumP-zero : ∀ {n} (g : Fin n → P) → (∀ i → g i ≈ₚ []) → sumP g ≈ₚ []
sumP-zero {n} g e = SP.sum-zero {n} {g} e

sumP-single : ∀ {n} (g : Fin n → P) c → (∀ j → j ≢ c → g j ≈ₚ []) → sumP g ≈ₚ g c
sumP-single {suc n} g zero h = PR.trans (PR.+-congˡ {g zero} (sumP-zero (λ i → g (suc i)) (λ i → h (suc i) (λ ())))) (PR.+-identityʳ (g zero))
sumP-single {suc n} g (suc c) h = PR.trans (PR.+-congʳ {sumP (λ i → g (suc i))} (h zero (λ ())))
  (PR.trans (PR.+-identityˡ _) (sumP-single (λ i → g (suc i)) c (λ j ne → h (suc j) (λ e → ne (suc-injective e)))))

sh : ℕ → P → P
sh zero p = p
sh (suc n) p = 𝟘 ∷ sh n p

sh-cong : ∀ n {p q} → p ≈ₚ q → sh n p ≈ₚ sh n q
sh-cong zero e = e
sh-cong (suc n) e = cons-cong refl (sh-cong n e)

sh-[] : ∀ n → sh n [] ≈ₚ []
sh-[] zero = PR.refl
sh-[] (suc n) = coeffs λ { zero → refl ; (suc i) → at (sh-[] n) i }

sh-+ : ∀ n p q → sh n (p +ₚ q) ≈ₚ sh n p +ₚ sh n q
sh-+ zero p q = PR.refl
sh-+ (suc n) p q = cons-cong (P.sym (F.+-identityˡ 𝟘)) (sh-+ n p q)

sh-sh : ∀ a b p → sh a (sh b p) ≡ sh (a + b) p
sh-sh zero b p = refl
sh-sh (suc a) b p = P.cong (𝟘 ∷_) (sh-sh a b p)

sh-* : ∀ n p q → sh n p *ₚ q ≈ₚ sh n (p *ₚ q)
sh-* zero p q = PR.refl
sh-* (suc n) p q = PR.trans (shift-* (sh n p) q) (cons-cong refl (sh-* n p q))

sh-sum : ∀ n {k} (g : Fin k → P) → sh n (sumP g) ≈ₚ sumP (λ i → sh n (g i))
sh-sum n {zero} g = sh-[] n
sh-sum n {suc k} g = PR.trans (sh-+ n (g zero) _) (PR.+-congˡ {sh n (g zero)} (sh-sum n (λ i → g (suc i))))

sh-coeff : ∀ n p i → coeff (sh n p) (n + i) ≡ coeff p i
sh-coeff zero p i = refl
sh-coeff (suc n) p i = sh-coeff n p i

sh-low : ∀ n p i → i < n → coeff (sh n p) i ≡ 𝟘
sh-low (suc n) p zero _ = refl
sh-low (suc n) p (suc i) (s≤s lt) = sh-low n p i lt

sh-split : ∀ n p i → coeff (sh n p) i ≢ 𝟘 → Σ ℕ λ k → i ≡ n + k × coeff (sh n p) i ≡ coeff p k
sh-split n p i h with i NP.<? n
... | yes lt = ⊥-elim (h (sh-low n p i lt))
... | no ¬lt = i ∸ n , e , P.trans (P.cong (coeff (sh n p)) e) (sh-coeff n p (i ∸ n))
  where e = P.sym (NP.m+[n∸m]≡n (NP.≮⇒≥ ¬lt))

sh-below : ∀ n {p k} → Below isField p k → Below isField (sh n p) (n + k)
sh-below zero B = B
sh-below (suc n) B = below λ { (suc i) (s≤s le) → vanish (sh-below n B) i le }

sh-bounded : ∀ n {p k} → Below isField (sh n p) k → Below isField p (k ∸ n)
sh-bounded n {p} {k} B = below λ i le → P.trans (P.sym (sh-coeff n p i))
  (vanish B (n + i) (NP.≤-trans (NP.m≤n+m∸n k n) (NP.+-monoʳ-≤ n le)))

private
  *l : ∀ x {y z} → y ≈ₚ z → x *ₚ y ≈ₚ x *ₚ z
  *l x e = *-congʳ x e
  *r : ∀ z {x y} → x ≈ₚ y → x *ₚ z ≈ₚ y *ₚ z
  *r z e = *-congˡ z e

f : P
f = sh d (const 𝟙) +ₚ f₀

------------------------------------------------------------------------
-- The substitution X ↦ t^m.

σ : P → P
σ [] = []
σ (a ∷ p) = const a +ₚ sh m (σ p)

private
  zeroc : const 𝟘 ≈ₚ []
  zeroc = coeffs λ { zero → refl ; (suc i) → refl }

  const-* : ∀ a b → const (a ⊗ b) ≈ₚ const a *ₚ const b
  const-* a b = PR.sym (PR.trans (*-const (const a) b) (cons-cong (F.*-comm b a) PR.refl))

  T : P
  T = sh m (const 𝟙)

  T* : ∀ q → T *ₚ q ≈ₚ sh m q
  T* q = PR.trans (sh-* m (const 𝟙) q) (sh-cong m (*-identityˡ q))

  module Sub = Substitution PR.semiring {φ = const}
    (record { isNearSemiringHomomorphism = record
                { +-isMonoidHomomorphism = record
                    { isMagmaHomomorphism = record
                        { isRelHomomorphism = record { cong = λ { refl → PR.refl } }
                        ; homo = λ a b → PR.refl }
                    ; ε-homo = zeroc }
                ; *-homo = const-* }
            ; 1#-homo = PR.refl })
    T (λ a → PR.*-comm (const a) T) {h = σ}
    (record { on-[] = PR.refl ; on-∷ = λ a p → PR.+-congˡ {const a} (PR.sym (T* (σ p))) })

σ-cong : ∀ {p q} → p ≈ₚ q → σ p ≈ₚ σ q
σ-cong = Sub.cong

σ-+ : ∀ p q → σ (p +ₚ q) ≈ₚ σ p +ₚ σ q
σ-+ = Sub.+-homo

σ-* : ∀ p q → σ (p *ₚ q) ≈ₚ σ p *ₚ σ q
σ-* = Sub.*-homo

σ-const : ∀ a → σ (const a) ≈ₚ const a
σ-const = Sub.const-homo

σ-at : ∀ p e → coeff (σ p) (e * m) ≡ coeff p e
σ-at [] e = refl
σ-at (a ∷ p) zero = F.+-identityʳ a
σ-at (a ∷ p) (suc e) = P.trans (coeff-+ (const a) (sh m (σ p)) (m + e * m))
  (P.trans (F.+-identityˡ _) (P.trans (sh-coeff m (σ p) (e * m)) (σ-at p e)))

σ-support : ∀ p n → coeff (σ p) n ≢ 𝟘 → Σ ℕ λ e → n ≡ e * m
σ-support [] n h = ⊥-elim (h refl)
σ-support (a ∷ p) zero h = 0 , refl
σ-support (a ∷ p) (suc n) h with sh-split m (σ p) (suc n) (λ z → h (P.trans (coeff-+ (const a) (sh m (σ p)) (suc n))
                                      (P.trans (F.+-identityˡ _) z)))
... | k , e , v with σ-support p k (λ z → h (P.trans (coeff-+ (const a) (sh m (σ p)) (suc n)) (P.trans (F.+-identityˡ _) (P.trans v z))))
...   | e′ , e″ = suc e′ , P.trans e (P.cong (m +_) e″)

σ-shd : ∀ n p → σ (sh n p) ≈ₚ sh (n * m) (σ p)
σ-shd zero p = PR.refl
σ-shd (suc n) p = PR.trans (PR.+-congʳ {sh m (σ (sh n p))} zeroc) (PR.trans (PR.+-identityˡ _)
  (PR.trans (sh-cong m (σ-shd n p)) (PR.reflexive (sh-sh m (n * m) (σ p)))))

------------------------------------------------------------------------
-- The coordinate ring as F[x]^m.

V : Set
V = Fin m → P

infix 4 _≋_
_≋_ : V → V → Set
a ≋ b = ∀ j → a j ≈ₚ b j

infixl 6 _⊞_
infixr 7 _•_
_⊞_ : V → V → V
(a ⊞ b) j = a j +ₚ b j

_•_ : P → V → V
(c • v) j = c *ₚ v j

0v 1v : V
0v _ = []
1v zero = const 𝟙
1v (suc _) = []

Σv : ∀ {n} → (Fin n → V) → V
Σv g c = sumP (λ j → g j c)

mu : V → V
mu v zero = f *ₚ v (fromℕ m′)
mu v (suc j) = v (inject₁ j)

mu^ : ℕ → V → V
mu^ zero v = v
mu^ (suc n) v = mu (mu^ n v)

act : V → V → V
act a v = Σv (λ j → a j • mu^ (toℕ j) v)

private
  swap : ∀ x y z → x *ₚ (y *ₚ z) ≈ₚ y *ₚ (x *ₚ z)
  swap x y z = PR.trans (PR.sym (PR.*-assoc x y z)) (PR.trans (PR.*-congʳ (PR.*-comm x y)) (PR.*-assoc y x z))

record Linear (T : V → V) : Set where
  field
    cong : ∀ {u v} → u ≋ v → T u ≋ T v
    add : ∀ u v → T (u ⊞ v) ≋ T u ⊞ T v
    scale : ∀ c v → T (c • v) ≋ c • T v

  zeroT : T 0v ≋ 0v
  zeroT j = PR.trans (cong {0v} {[] • 0v} (λ i → PR.refl) j) (scale [] 0v j)

  sum : ∀ {n} (g : Fin n → V) → T (Σv g) ≋ Σv (λ i → T (g i))
  sum {zero} g = zeroT
  sum {suc n} g j = PR.trans (add (g zero) (Σv (λ i → g (suc i))) j) (PR.+-congˡ {T (g zero) j} (sum (λ i → g (suc i)) j))

private
  mu-linear : Linear mu
  mu-linear = record
    { cong = λ { e zero → *l f (e (fromℕ m′)) ; e (suc j) → e (inject₁ j) }
    ; add = λ { u v zero → PR.distribˡ f (u (fromℕ m′)) (v (fromℕ m′)) ; u v (suc j) → PR.refl }
    ; scale = λ { c v zero → swap f c (v (fromℕ m′)) ; c v (suc j) → PR.refl } }

  id-linear : Linear (λ v → v)
  id-linear = record { cong = λ e → e ; add = λ u v j → PR.refl ; scale = λ c v j → PR.refl }

  ∘-linear : ∀ {S T} → Linear S → Linear T → Linear (λ v → S (T v))
  ∘-linear {S} {T} LS LT = record
    { cong = λ e → Linear.cong LS (Linear.cong LT e)
    ; add = λ u v j → PR.trans (Linear.cong LS (Linear.add LT u v) j) (Linear.add LS (T u) (T v) j)
    ; scale = λ c v j → PR.trans (Linear.cong LS (Linear.scale LT c v) j) (Linear.scale LS c (T v) j) }

  mu^-linear : ∀ n → Linear (mu^ n)
  mu^-linear zero = id-linear
  mu^-linear (suc n) = ∘-linear mu-linear (mu^-linear n)

mu^-mu : ∀ n v → mu^ n (mu v) ≋ mu (mu^ n v)
mu^-mu zero v j = PR.refl
mu^-mu (suc n) v = Linear.cong mu-linear (mu^-mu n v)

act-congˡ : ∀ {a b} v → a ≋ b → act a v ≋ act b v
act-congˡ v e c = sumP-cong _ _ (λ j → *r (mu^ (toℕ j) v c) (e j))

act-linear : ∀ a → Linear (act a)
act-linear a = record
  { cong = λ e c → sumP-cong _ _ (λ j → *l (a j) (Linear.cong (mu^-linear (toℕ j)) e c))
  ; add = λ u v c → PR.trans (sumP-cong _ _ (λ j → PR.trans (*l (a j) (Linear.add (mu^-linear (toℕ j)) u v c))
      (PR.distribˡ (a j) (mu^ (toℕ j) u c) (mu^ (toℕ j) v c))))
      (∑-distrib-+ (λ j → a j *ₚ mu^ (toℕ j) u c) (λ j → a j *ₚ mu^ (toℕ j) v c))
  ; scale = λ b v c → PR.trans (sumP-cong _ (λ j → b *ₚ (a j *ₚ mu^ (toℕ j) v c))
      (λ j → PR.trans (*l (a j) (Linear.scale (mu^-linear (toℕ j)) b v c)) (swap (a j) b _)))
      (PR.sym (*-distribˡ-sum b (λ j → a j *ₚ mu^ (toℕ j) v c))) }

act-mu : ∀ a v → act a (mu v) ≋ mu (act a v)
act-mu a v c = PR.trans
  (sumP-cong _ (λ j → (mu (a j • mu^ (toℕ j) v)) c)
    (λ j → PR.trans (*l (a j) (mu^-mu (toℕ j) v c)) (PR.sym (Linear.scale mu-linear (a j) (mu^ (toℕ j) v) c))))
  (PR.sym (Linear.sum mu-linear (λ j → a j • mu^ (toℕ j) v) c))

act-mu^ : ∀ a n v → act a (mu^ n v) ≋ mu^ n (act a v)
act-mu^ a zero v j = PR.refl
act-mu^ a (suc n) v j = PR.trans (act-mu a (mu^ n v) j) (Linear.cong mu-linear (act-mu^ a n v) j)

-- The basis y^j = μ^j 1.
e : Fin m → V
e j c with c ≟ j
... | yes _ = const 𝟙
... | no _ = []

private
  e-same : ∀ j → e j j ≡ const 𝟙
  e-same j with j ≟ j
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  e-other : ∀ j c → c ≢ j → e j c ≡ []
  e-other j c ne with c ≟ j
  ... | yes q = ⊥-elim (ne q)
  ... | no _ = refl

  e0 : e zero ≋ 1v
  e0 zero = PR.refl
  e0 (suc c) = PR.refl

  mu-e : ∀ j → mu (e (inject₁ j)) ≋ e (suc j)
  mu-e j zero = PR.trans (PR.*-congˡ {f} (PR.reflexive (e-other (inject₁ j) (fromℕ m′) fromℕ≢inject₁))) (PR.zeroʳ f)
  mu-e j (suc c) with c ≟ j
  ... | yes refl = PR.reflexive (e-same (inject₁ c))
  ... | no ne = PR.reflexive (e-other (inject₁ j) (inject₁ c) (λ q → ne (inject₁-injective q)))

  mu^-e : ∀ n j → toℕ j ≡ n → mu^ n 1v ≋ e j
  mu^-e zero zero _ c = PR.sym (e0 c)
  mu^-e (suc n) (suc j) q c = PR.trans (Linear.cong mu-linear (mu^-e n (inject₁ j) (P.trans (toℕ-inject₁ j) (NP.suc-injective q))) c) (mu-e j c)

expand : ∀ v → v ≋ Σv (λ j → v j • mu^ (toℕ j) 1v)
expand v c = PR.sym (PR.trans (sumP-cong _ (λ j → v j *ₚ e j c) (λ j → *l (v j) (mu^-e (toℕ j) j refl c)))
  (PR.trans (sumP-single _ c (λ j ne → PR.trans (PR.*-congˡ {v j} (PR.reflexive (e-other j c (λ q → ne (P.sym q))))) (PR.zeroʳ (v j))))
  (PR.trans (PR.*-congˡ {v c} (PR.reflexive (e-same c))) (*-identityʳ (v c)))))

act-one : ∀ v → act v 1v ≋ v
act-one v c = PR.sym (expand v c)

-- A linear map commuting with μ is determined by its value at 1.
determined : ∀ {S T} → Linear S → Linear T → (∀ v → S (mu v) ≋ mu (S v)) → (∀ v → T (mu v) ≋ mu (T v)) →
  S 1v ≋ T 1v → ∀ v → S v ≋ T v
determined {S} {T} LS LT Sμ Tμ one v c = PR.trans (go LS Sμ c) (PR.trans
  (sumP-cong _ _ (λ j → PR.*-congˡ {v j} (Linear.cong (mu^-linear (toℕ j)) one c))) (PR.sym (go LT Tμ c)))
  where
  go : ∀ {U} → Linear U → (∀ v → U (mu v) ≋ mu (U v)) → U v ≋ Σv (λ j → v j • mu^ (toℕ j) (U 1v))
  go {U} LU Uμ c = PR.trans (Linear.cong LU (expand v) c) (PR.trans (Linear.sum LU (λ j → v j • mu^ (toℕ j) 1v) c)
    (sumP-cong _ _ (λ j → PR.trans (Linear.scale LU (v j) (mu^ (toℕ j) 1v) c) (PR.*-congˡ {v j} (pow (toℕ j) c)))))
    where
    pow : ∀ n → U (mu^ n 1v) ≋ mu^ n (U 1v)
    pow zero i = PR.refl
    pow (suc n) i = PR.trans (Uμ (mu^ n 1v) i) (Linear.cong mu-linear (pow n) i)

act-comm : ∀ a b → act a b ≋ act b a
act-comm a b c = PR.trans (Linear.cong (act-linear a) (λ i → PR.sym (act-one b i)) c)
  (PR.trans (determined (∘-linear (act-linear a) (act-linear b)) (∘-linear (act-linear b) (act-linear a))
    (commute a b) (commute b a) swap1 1v c) (Linear.cong (act-linear b) (act-one a) c))
  where
  commute : ∀ a b v → act a (act b (mu v)) ≋ mu (act a (act b v))
  commute a b v i = PR.trans (Linear.cong (act-linear a) (act-mu b v) i) (act-mu a (act b v) i)
  one² : ∀ a b → act a (act b 1v) ≋ act a b
  one² a b = Linear.cong (act-linear a) (act-one b)
  -- a(b 1) = a b and b(a 1) = b a agree because both are Σ_j Σ_k a_j b_k μ^(j+k) 1.
  swap1 : act a (act b 1v) ≋ act b (act a 1v)
  swap1 c = PR.trans (both a b c) (PR.trans (PR.trans (∑-comm (λ j k → a j *ₚ (b k *ₚ mu^ (toℕ j) (mu^ (toℕ k) 1v) c)))
    (sumP-cong _ _ (λ k → sumP-cong _ _ (λ j → PR.trans (swap (a j) (b k) _) (PR.*-congˡ {b k} (PR.*-congˡ {a j} (pows (toℕ j) (toℕ k) c)))))))
    (PR.sym (both b a c)))
    where
    pows : ∀ n k → mu^ n (mu^ k 1v) ≋ mu^ k (mu^ n 1v)
    pows n zero i = PR.refl
    pows n (suc k) i = PR.trans (mu^-mu n (mu^ k 1v) i) (Linear.cong mu-linear (pows n k) i)
    both : ∀ a b → act a (act b 1v) ≋ Σv (λ j → Σv (λ k → a j • (b k • mu^ (toℕ j) (mu^ (toℕ k) 1v))))
    both a b c = sumP-cong _ _ (λ j → PR.trans (PR.*-congˡ {a j} (PR.trans (Linear.sum (mu^-linear (toℕ j)) (λ k → b k • mu^ (toℕ k) 1v) c)
        (sumP-cong _ _ (λ k → Linear.scale (mu^-linear (toℕ j)) (b k) (mu^ (toℕ k) 1v) c))))
      (*-distribˡ-sum (a j) (λ k → b k *ₚ mu^ (toℕ j) (mu^ (toℕ k) 1v) c)))

act-assoc : ∀ a b c → act (act a b) c ≋ act a (act b c)
act-assoc a b = determined (act-linear (act a b)) (∘-linear (act-linear a) (act-linear b)) (act-mu (act a b))
  (λ v i → PR.trans (Linear.cong (act-linear a) (act-mu b v) i) (act-mu a (act b v) i))
  (λ i → PR.trans (act-one (act a b) i) (PR.sym (Linear.cong (act-linear a) (act-one b) i)))

act-cong : ∀ {a b u v} → a ≋ b → u ≋ v → act a u ≋ act b v
act-cong {a} {b} {u} {v} p q i = PR.trans (act-congˡ u p i) (Linear.cong (act-linear b) q i)

act-identityˡ : ∀ v → act 1v v ≋ v
act-identityˡ v i = PR.trans (act-comm 1v v i) (act-one v i)

private
  -v : V → V
  -v a j = -ₚ (a j)

R : CommutativeRing _ _
R = record
  { Carrier = V ; _≈_ = _≋_ ; _+_ = _⊞_ ; _*_ = act ; -_ = -v ; 0# = 0v ; 1# = 1v
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = λ j → PR.refl ; sym = λ p j → PR.sym (p j) ; trans = λ p q j → PR.trans (p j) (q j) }
                ; ∙-cong = λ p q j → PR.+-cong (p j) (q j) }
              ; assoc = λ a b c j → PR.+-assoc (a j) (b j) (c j) }
            ; identity = (λ a j → PR.+-identityˡ (a j)) , (λ a j → PR.+-identityʳ (a j)) }
          ; inverse = (λ a j → PR.-‿inverseˡ (a j)) , (λ a j → PR.-‿inverseʳ (a j))
          ; ⁻¹-cong = λ p j → PR.-‿cong (p j) }
        ; comm = λ a b j → PR.+-comm (a j) (b j) }
      ; *-cong = act-cong
      ; *-assoc = act-assoc
      ; *-identity = act-identityˡ , act-one
      ; distrib = (λ a b c → Linear.add (act-linear a) b c) ,
          (λ a b c i → PR.trans (act-comm (b ⊞ c) a i) (PR.trans (Linear.add (act-linear a) b c i) (PR.+-cong (act-comm a b i) (act-comm a c i))))
      }
    ; *-comm = act-comm }
  }

------------------------------------------------------------------------
-- The norm Nm v = Σ v_j(t^m) t^(jd) and its degree.

term : V → Fin m → P
term v j = sh (toℕ j * d) (σ (v j))

Nm : V → P
Nm v = sumP (term v)

Nm-cong : ∀ {u v} → u ≋ v → Nm u ≈ₚ Nm v
Nm-cong p = sumP-cong _ _ (λ j → sh-cong (toℕ j * d) (σ-cong (p j)))

Nm-+ : ∀ u v → Nm (u ⊞ v) ≈ₚ Nm u +ₚ Nm v
Nm-+ u v = PR.trans (sumP-cong _ (λ j → term u j +ₚ term v j)
    (λ j → PR.trans (sh-cong (toℕ j * d) (σ-+ (u j) (v j))) (sh-+ (toℕ j * d) (σ (u j)) (σ (v j)))))
  (∑-distrib-+ (term u) (term v))

Nm-scale : ∀ c v → Nm (c • v) ≈ₚ σ c *ₚ Nm v
Nm-scale c v = PR.trans (sumP-cong _ (λ j → σ c *ₚ term v j) step) (PR.sym (*-distribˡ-sum (σ c) (term v)))
  where
  step : ∀ j → term (c • v) j ≈ₚ σ c *ₚ term v j
  step j = begin
    sh k (σ (c *ₚ v j))     ≈⟨ sh-cong k (σ-* c (v j)) ⟩
    sh k (σ c *ₚ σ (v j))   ≈⟨ sh-cong k (PR.*-comm (σ c) (σ (v j))) ⟩
    sh k (σ (v j) *ₚ σ c)   ≈⟨ sh-* k (σ (v j)) (σ c) ⟨
    term v j *ₚ σ c         ≈⟨ PR.*-comm (term v j) (σ c) ⟩
    σ c *ₚ term v j         ∎
    where k = toℕ j * d

private
  -- Different j do not meet.
  apart : ∀ (j k : Fin m) a b → toℕ j * d + a * m ≡ toℕ k * d + b * m → k ≡ j
  apart j k a b q = toℕ-injective (P.sym (proj₁ (rep-unique {a} {b} {toℕ j} {toℕ k} (toℕ<n j) (toℕ<n k)
    (P.trans (NP.+-comm (a * m) _) (P.trans q (NP.+-comm _ (b * m)))))))

  term-split : ∀ v j t → coeff (term v j) t ≢ 𝟘 → Σ ℕ λ a → t ≡ toℕ j * d + a * m × coeff (term v j) t ≡ coeff (v j) a
  term-split v j t h with sh-split (toℕ j * d) (σ (v j)) t h
  ... | k , q , val with σ-support (v j) k (λ z → h (P.trans val z))
  ...   | a , r = a , P.trans q (P.cong (toℕ j * d +_) r) , P.trans val (P.trans (P.cong (coeff (σ (v j))) r) (σ-at (v j) a))

  coeff-Nm : ∀ v t → coeff (Nm v) t ≡ sumF (λ j → coeff (term v j) t)
  coeff-Nm v t = sum-coeff (λ p → coeff p t) refl (λ p q → coeff-+ p q t) (term v)

Nm-at : ∀ v j a → coeff (Nm v) (toℕ j * d + a * m) ≡ coeff (v j) a
Nm-at v j a = P.trans (coeff-Nm v t) (P.trans (single (λ k → coeff (term v k) t) j others)
  (P.trans (sh-coeff (toℕ j * d) (σ (v j)) (a * m)) (σ-at (v j) a)))
  where
  t = toℕ j * d + a * m
  single : ∀ {n} (g : Fin n → Fin (suc N)) c → (∀ k → k ≢ c → g k ≡ 𝟘) → sumF g ≡ g c
  single {suc n} g zero h = P.trans (P.cong (g zero ⊕_) (SF.sum-zero {n} {λ i → g (suc i)} (λ i → h (suc i) (λ ())))) (F.+-identityʳ _)
  single {suc n} g (suc c) h = P.trans (P.cong₂ _⊕_ (h zero (λ ())) (single (λ i → g (suc i)) c (λ k ne → h (suc k) (λ q → ne (suc-injective q))))) (F.+-identityˡ _)
  others : ∀ k → k ≢ j → coeff (term v k) t ≡ 𝟘
  others k ne with coeff (term v k) t ≟ 𝟘
  ... | yes z = z
  ... | no nz with term-split v k t nz
  ...   | b , q , _ = ⊥-elim (ne (apart j k a b q))

Nm-support : ∀ v t → coeff (Nm v) t ≢ 𝟘 → Σ (Fin m) λ j → Σ ℕ λ a → t ≡ toℕ j * d + a * m
Nm-support v t h with any? (λ j → ¬? (coeff (term v j) t ≟ 𝟘))
... | yes (j , nz) with term-split v j t nz
...   | a , q , _ = j , a , q
Nm-support v t h | no none = ⊥-elim (h (P.trans (coeff-Nm v t) (SF.sum-zero {m} {λ j → coeff (term v j) t} zs)))
  where
  zs : ∀ j → coeff (term v j) t ≡ 𝟘
  zs j with coeff (term v j) t ≟ 𝟘
  ... | yes z = z
  ... | no nz = ⊥-elim (none (j , nz))

Nm-reflects : ∀ v → Nm v ≈ₚ [] → v ≋ 0v
Nm-reflects v z j = coeffs λ a → P.trans (P.sym (Nm-at v j a)) (at z (toℕ j * d + a * m))

term-below : ∀ v j {k} → Below isField (Nm v) k → Below isField (term v j) k
term-below v j {k} B = below go
  where
  go : ∀ i → k ≤ i → coeff (term v j) i ≡ 𝟘
  go i le with coeff (term v j) i ≟ 𝟘
  ... | yes z = z
  ... | no nz with term-split v j i nz
  ...   | a , q , val = P.trans val (P.trans (P.sym (Nm-at v j a)) (vanish B _ (P.subst (k ≤_) q le)))

------------------------------------------------------------------------
-- Multiplication by y multiplies the leading term by t^d.

private
  σf : σ f ≈ₚ sh (m * d) (const 𝟙) +ₚ σ f₀
  σf = PR.trans (σ-+ (sh d (const 𝟙)) f₀) (PR.+-congʳ {σ f₀}
    (PR.trans (σ-shd d (const 𝟙)) (PR.trans (sh-cong (d * m) (σ-const 𝟙)) (PR.reflexive (P.cong (λ k → sh k (const 𝟙)) (NP.*-comm d m))))))

  σf₀-below : Below isField (σ f₀) (suc (m * (d ∸ 1)))
  σf₀-below = below go
    where
    go : ∀ i → suc (m * (d ∸ 1)) ≤ i → coeff (σ f₀) i ≡ 𝟘
    go i le with coeff (σ f₀) i ≟ 𝟘
    ... | yes z = z
    ... | no nz with σ-support f₀ i nz
    ...   | a , q = P.trans (P.cong (coeff (σ f₀)) q) (P.trans (σ-at f₀ a) (vanish f₀-below a d≤a))
      where
      d≤a : d ≤ a
      d≤a = NP.≮⇒≥ λ a<d → NP.<-irrefl refl (NP.<-≤-trans le (P.subst (_≤ m * (d ∸ 1)) (P.sym q)
              (NP.≤-trans (NP.*-monoˡ-≤ m (NP.∸-monoˡ-≤ 1 a<d)) (NP.≤-reflexive (NP.*-comm (d ∸ 1) m)))))

  last : Fin m
  last = fromℕ m′

  err : V → P
  err v = σ f₀ *ₚ σ (v last)

  Nm-mu : ∀ v → Nm (mu v) ≈ₚ sh d (Nm v) +ₚ err v
  Nm-mu v = begin
    σ (f *ₚ v last) +ₚ rest                  ≈⟨ PR.+-congʳ {rest} head ⟩
    (top +ₚ err v) +ₚ rest                   ≈⟨ PR.+-assoc top (err v) rest ⟩
    top +ₚ (err v +ₚ rest)                   ≈⟨ PR.+-congˡ {top} (PR.+-comm (err v) rest) ⟩
    top +ₚ (rest +ₚ err v)                   ≈⟨ PR.+-assoc top rest (err v) ⟨
    (top +ₚ rest) +ₚ err v                   ≈⟨ PR.+-congʳ {err v} shifted ⟨
    sh d (Nm v) +ₚ err v                     ∎
    where
    rest = sumP (λ j → term (mu v) (suc j))
    top = sh (m * d) (σ (v last))
    head : σ (f *ₚ v last) ≈ₚ top +ₚ err v
    head = begin
      σ (f *ₚ v last)                                   ≈⟨ σ-* f (v last) ⟩
      σ f *ₚ σ (v last)                                 ≈⟨ PR.*-congʳ σf ⟩
      (sh (m * d) (const 𝟙) +ₚ σ f₀) *ₚ σ (v last)     ≈⟨ PR.distribʳ (σ (v last)) (sh (m * d) (const 𝟙)) (σ f₀) ⟩
      sh (m * d) (const 𝟙) *ₚ σ (v last) +ₚ err v      ≈⟨ PR.+-congʳ {err v} (PR.trans (sh-* (m * d) (const 𝟙) (σ (v last))) (sh-cong (m * d) (*-identityˡ (σ (v last))))) ⟩
      top +ₚ err v                                      ∎
    sum-last : ∀ {n} (g : Fin (suc n) → P) → sumP g ≈ₚ g (fromℕ n) +ₚ sumP (λ j → g (inject₁ j))
    sum-last {n} g = PR.trans (sum-init-last g) (PR.+-comm (sumP (λ j → g (inject₁ j))) (g (fromℕ n)))
    shifted : sh d (Nm v) ≈ₚ top +ₚ rest
    shifted = PR.trans (sh-sum d (term v)) (PR.trans (sum-last (λ j → sh d (term v j))) (PR.+-cong at-last (sumP-cong _ _ at-rest)))
      where
      at-last : sh d (term v last) ≈ₚ top
      at-last = PR.reflexive (P.trans (sh-sh d (toℕ last * d) (σ (v last))) (P.cong (λ k → sh (d + k * d) (σ (v last))) (toℕ-fromℕ m′)))
      at-rest : ∀ j → sh d (term v (inject₁ j)) ≈ₚ term (mu v) (suc j)
      at-rest j = PR.reflexive (P.trans (sh-sh d (toℕ (inject₁ j) * d) (σ (v (inject₁ j))))
        (P.cong (λ k → sh (d + k * d) (σ (v (inject₁ j)))) (toℕ-inject₁ j)))

  err-below : ∀ v k → Below isField (Nm v) (suc k) → Below isField (err v) (d + k)
  err-below v k B with m′ * d NP.≤? suc k
  ... | yes le = below-mono bound (below-* σf₀-below low)
    where
    low : Below isField (σ (v last)) (suc k ∸ m′ * d)
    low = P.subst (λ n → Below isField (σ (v last)) (suc k ∸ n * d)) (toℕ-fromℕ m′) (sh-bounded (toℕ last * d) (term-below v last B))
    bound : m * (d ∸ 1) + (suc k ∸ m′ * d) ≤ d + k
    bound = weight-bound d d>0 le
      where
      weight-bound : ∀ d → 0 < d → m′ * d ≤ suc k → m * (d ∸ 1) + (suc k ∸ m′ * d) ≤ d + k
      weight-bound (suc d₁) _ le = NP.≤-trans (NP.+-monoˡ-≤ (suc k ∸ a) (NP.+-monoʳ-≤ d₁ (NP.*-monoʳ-≤ m′ (NP.n≤1+n d₁))))
        (NP.≤-reflexive (P.trans (NP.+-assoc d₁ a (suc k ∸ a)) (P.trans (P.cong (d₁ +_) (NP.m+[n∸m]≡n le)) (NP.+-suc d₁ k))))
        where a = m′ * suc d₁
  ... | no ¬le = below-cong (PR.sym (PR.trans (PR.*-congˡ {σ f₀} zero-last) (PR.zeroʳ (σ f₀)))) (below λ i _ → refl)
    where
    zero-last : σ (v last) ≈ₚ []
    zero-last = coeffs λ i → P.trans (P.sym (sh-coeff (toℕ last * d) (σ (v last)) i))
      (vanish (term-below v last B) _ (NP.≤-trans (NP.<⇒≤ (NP.≰⇒> ¬le)) (NP.≤-trans (NP.≤-reflexive (P.cong (_* d) (P.sym (toℕ-fromℕ m′)))) (NP.m≤m+n _ i))))

-- Nm(y^j v) = t^(jd) Nm v + lower terms.
Nm-mu^ : ∀ v k → Below isField (Nm v) (suc k) → ∀ j →
  Σ P λ r → Nm (mu^ j v) ≈ₚ sh (j * d) (Nm v) +ₚ r × Below isField r (j * d + k)
Nm-mu^ v k B zero = [] , PR.sym (PR.+-identityʳ (Nm v)) , (below λ i _ → refl)
Nm-mu^ v k B (suc j) with Nm-mu^ v k B j
... | r , eq , low = sh d r +ₚ err (mu^ j v) , eq′ , low′
  where
  u = mu^ j v
  Bu : Below isField (Nm u) (suc (j * d + k))
  Bu = below-cong (PR.sym eq) (below-+ (P.subst (Below isField (sh (j * d) (Nm v))) (NP.+-suc (j * d) k) (sh-below (j * d) B))
                                       (below-mono (NP.n≤1+n _) low))
  eq′ : Nm (mu u) ≈ₚ sh (d + j * d) (Nm v) +ₚ (sh d r +ₚ err u)
  eq′ = begin
    Nm (mu u)                                       ≈⟨ Nm-mu u ⟩
    sh d (Nm u) +ₚ err u                            ≈⟨ PR.+-congʳ {err u} (PR.trans (sh-cong d eq) (sh-+ d (sh (j * d) (Nm v)) r)) ⟩
    (sh d (sh (j * d) (Nm v)) +ₚ sh d r) +ₚ err u   ≈⟨ PR.+-assoc (sh d (sh (j * d) (Nm v))) (sh d r) (err u) ⟩
    sh d (sh (j * d) (Nm v)) +ₚ (sh d r +ₚ err u)   ≡⟨ P.cong (_+ₚ (sh d r +ₚ err u)) (sh-sh d (j * d) (Nm v)) ⟩
    sh (d + j * d) (Nm v) +ₚ (sh d r +ₚ err u)      ∎
  low′ : Below isField (sh d r +ₚ err u) (d + j * d + k)
  low′ = P.subst (Below isField (sh d r +ₚ err u)) (P.sym (NP.+-assoc d (j * d) k)) (below-+ (sh-below d low) (err-below u (j * d + k) Bu))

-- Nm(a·b) = Nm a · Nm b + lower terms.
Nm-act : ∀ a b n k → Below isField (Nm a) (suc n) → Below isField (Nm b) (suc k) →
  Σ P λ r → Nm (act a b) ≈ₚ Nm a *ₚ Nm b +ₚ r × Below isField r (n + k)
Nm-act a b n k Ba Bb = sumP rest , equation , sum-below rest low
  where
  powers = λ j → Nm-mu^ b k Bb (toℕ j)
  r = λ j → proj₁ (powers j)
  rest = λ j → σ (a j) *ₚ r j
  sum-below : ∀ {l} (g : Fin l → P) → (∀ i → Below isField (g i) (n + k)) → Below isField (sumP g) (n + k)
  sum-below {zero} g h = below λ i _ → refl
  sum-below {suc l} g h = below-+ (h zero) (sum-below (λ i → g (suc i)) (λ i → h (suc i)))
  part : ∀ j → Nm (a j • mu^ (toℕ j) b) ≈ₚ term a j *ₚ Nm b +ₚ rest j
  part j = begin
    Nm (a j • mu^ (toℕ j) b)                        ≈⟨ Nm-scale (a j) (mu^ (toℕ j) b) ⟩
    σ (a j) *ₚ Nm (mu^ (toℕ j) b)                   ≈⟨ PR.*-congˡ {σ (a j)} (proj₁ (proj₂ (powers j))) ⟩
    σ (a j) *ₚ (sh J (Nm b) +ₚ r j)                 ≈⟨ PR.distribˡ (σ (a j)) (sh J (Nm b)) (r j) ⟩
    σ (a j) *ₚ sh J (Nm b) +ₚ rest j                ≈⟨ PR.+-congʳ {rest j} move ⟩
    term a j *ₚ Nm b +ₚ rest j                      ∎
    where
    J = toℕ j * d
    move : σ (a j) *ₚ sh J (Nm b) ≈ₚ sh J (σ (a j)) *ₚ Nm b
    move = begin
      σ (a j) *ₚ sh J (Nm b)   ≈⟨ PR.*-comm (σ (a j)) (sh J (Nm b)) ⟩
      sh J (Nm b) *ₚ σ (a j)   ≈⟨ sh-* J (Nm b) (σ (a j)) ⟩
      sh J (Nm b *ₚ σ (a j))   ≈⟨ sh-cong J (PR.*-comm (Nm b) (σ (a j))) ⟩
      sh J (σ (a j) *ₚ Nm b)   ≈⟨ sh-* J (σ (a j)) (Nm b) ⟨
      sh J (σ (a j)) *ₚ Nm b   ∎
  total : ∀ {l} (g : Fin l → V) → Nm (Σv g) ≈ₚ sumP (λ i → Nm (g i))
  total {zero} g = sumP-zero (term 0v) (λ j → sh-[] (toℕ j * d))
  total {suc l} g = PR.trans (Nm-+ (g zero) (Σv (λ i → g (suc i)))) (PR.+-congˡ {Nm (g zero)} (total (λ i → g (suc i))))
  equation : Nm (act a b) ≈ₚ Nm a *ₚ Nm b +ₚ sumP rest
  equation = PR.trans (total (λ j → a j • mu^ (toℕ j) b)) (PR.trans (sumP-cong _ (λ j → term a j *ₚ Nm b +ₚ rest j) part)
    (PR.trans (∑-distrib-+ (λ j → term a j *ₚ Nm b) rest) (PR.+-congʳ {sumP rest} (PR.sym (*-distribʳ-sum (Nm b) (term a))))))
  low : ∀ j → Below isField (rest j) (n + k)
  low j with toℕ j * d NP.≤? n
  ... | yes le = below-mono (NP.≤-reflexive (P.trans (P.sym (NP.+-assoc (n ∸ J) J k)) (P.cong (_+ k) (NP.m∸n+n≡m le))))
          (below-* (P.subst (Below isField (σ (a j))) (NP.+-∸-assoc 1 le) (sh-bounded J (term-below a j Ba))) (proj₂ (proj₂ (powers j))))
    where J = toℕ j * d
  ... | no ¬le = below-cong (PR.sym (zero-* {σ (a j)} (r j) zero-a)) (below λ i _ → refl)
    where
    zero-a : σ (a j) ≈ₚ []
    zero-a = coeffs λ i → P.trans (P.sym (sh-coeff (toℕ j * d) (σ (a j)) i))
      (vanish (term-below a j Ba) _ (NP.≤-trans (NP.≰⇒> ¬le) (NP.m≤m+n _ i)))

------------------------------------------------------------------------
-- The pole order.

ν : V → ℕ
ν v with view (Nm v)
... | zero-poly _ = 0
... | degree n _ _ = n

ν-degree : ∀ v {n} → Degree (Nm v) n → ν v ≡ n
ν-degree v D with view (Nm v)
... | zero-poly z = ⊥-elim (leading D (at z _))
... | degree k E _ = degree-unique E D

Nm-degree : ∀ v → ¬ (v ≋ 0v) → Degree (Nm v) (ν v)
Nm-degree v v≉0 with view (Nm v)
... | zero-poly z = ⊥-elim (v≉0 (Nm-reflects v z))
... | degree n E _ = E

ν-cong : ∀ {a b} → a ≋ b → ν a ≡ ν b
ν-cong {a} {b} q with view (Nm b)
... | degree n E _ = ν-degree a (degree-cong (PR.sym (Nm-cong q)) E)
... | zero-poly z with view (Nm a)
...   | zero-poly _ = refl
...   | degree n E _ = ⊥-elim (leading E (P.trans (at (Nm-cong q) n) (at z n)))

private
  nonzero : ∀ v {n} → Degree (Nm v) n → ¬ (v ≋ 0v)
  nonzero v D q = leading D (at (PR.trans (Nm-cong q) (sumP-zero (term 0v) (λ j → sh-[] (toℕ j * d)))) _)

  product : ∀ a b → ¬ (a ≋ 0v) → ¬ (b ≋ 0v) → Degree (Nm (act a b)) (ν a + ν b)
  product a b a≉0 b≉0 with Nm-act a b (ν a) (ν b) (degree-below (Nm-degree a a≉0)) (degree-below (Nm-degree b b≉0))
  ... | r , eq , low = degree-cong (PR.sym eq) (degree-+ (degree-* (Nm-degree a a≉0) (Nm-degree b b≉0)) low)

valuation : Valuation R
valuation = record
  { ν = ν
  ; ν-cong = ν-cong
  ; *-nonzero = λ {a} {b} a≉0 b≉0 → nonzero (act a b) (product a b a≉0 b≉0)
  ; ν-* = λ {a} {b} a≉0 b≉0 → ν-degree (act a b) (product a b a≉0 b≉0)
  ; +-strict = λ {a} {b} a≉0 b≉0 lt → strict a b a≉0 b≉0 lt
  }
  where
  strict : ∀ a b → ¬ (a ≋ 0v) → ¬ (b ≋ 0v) → ν a < ν b → ¬ (a ⊞ b ≋ 0v) × ν (a ⊞ b) ≡ ν b
  strict a b a≉0 b≉0 lt = nonzero (a ⊞ b) D , ν-degree (a ⊞ b) D
    where
    D : Degree (Nm (a ⊞ b)) (ν b)
    D = degree-cong (PR.sym (PR.trans (Nm-+ a b) (PR.+-comm (Nm a) (Nm b))))
          (degree-+ (Nm-degree b b≉0) (below-mono lt (degree-below (Nm-degree a a≉0))))

-- ν v = max over j with v_j ≠ 0 of (j·d + m·deg v_j): every monomial is below ν, and one attains it.
ν-monomial : ∀ v j a → coeff (v j) a ≢ 𝟘 → toℕ j * d + a * m ≤ ν v
ν-monomial v j a h = NP.≮⇒≥ λ lt → nz (above D _ lt)
  where
  nz : coeff (Nm v) (toℕ j * d + a * m) ≢ 𝟘
  nz z = h (P.trans (P.sym (Nm-at v j a)) z)
  D = Nm-degree v (λ q → h (at (q j) a))

ν-attained : ∀ v → ¬ (v ≋ 0v) → Σ (Fin m) λ j → Σ ℕ λ a → coeff (v j) a ≢ 𝟘 × ν v ≡ toℕ j * d + a * m
ν-attained v v≉0 with Nm-degree v v≉0
... | D with Nm-support v (ν v) (leading D)
...   | j , a , q = j , a , (λ z → leading D (P.trans (P.cong (coeff (Nm v)) q) (P.trans (Nm-at v j a) z))) , q
