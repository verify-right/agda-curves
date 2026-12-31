{-# OPTIONS --safe --without-K #-}
-- The coordinate ring F[x][y]/(y^m − f) of y^m = f(x), f = X^d + f₀, as F[x]^m, for any m > 0 and d > 0.
--
-- The vector v stands for Σ_{j<m} v_j y^j, and multiplication by y is μ (`mu`): it shifts v_j to v_{j+1} and
-- sends v_{m−1} to f·v_{m−1} in position 0. The product is a·v = Σ_j a_j μ^j v (`act`). A linear map commuting
-- with μ is determined by its value at 1 (`determined`); this gives commutativity and associativity, and `R` is
-- the commutative ring.  Also: shifts `sh` (multiplication by Xⁿ) and the substitution σ : X ↦ t^m.
-- No coprimality of m and d is assumed; the pole order of `Curves.TwoMapSuperelliptic` needs gcd(m, d) = 1.
--
-- Reference: E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430, https://www.numdam.org/item/SB_1972-1973__15__234_0/
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _<_; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.SuperellipticRing {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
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

