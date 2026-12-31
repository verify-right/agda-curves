{-# OPTIONS --safe --without-K #-}
-- Linear independence of the differentials xⁱ dx / yʲ, 0 ≤ i, 1 ≤ j < m, on y^m = f(x), f monic, gcd(m, deg f) = 1.
--
-- Model. K is the fraction field of F[x][y]/(y^m − f) (`Curves.SuperellipticFunctionField`).  A differential is written
-- g·dx with g ∈ K; g·dx = 0 means g = 0.  Kähler differentials are not constructed.
--
-- Results.  For P : Fin (m − 1) → F[x], with index k standing for j = k + 1,
--   `form`          the coefficient g = Σ_j P_j(x) / y^j of the differential Σ_j P_j(x) dx / y^j;
--   `clear`         g · y^(m−1) = h, where h = Σ_j P_j(x) y^(m−1−j) lies in the coordinate ring;
--   `independent`   g = 0 implies every P_j = 0.
-- Taking P_j = Σ_i c_ij xⁱ, the family xⁱ dx / yʲ is linearly independent over the constant field F, even over F[x].
-- It is not independent over K: all differentials are multiples of dx.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3 and Corollary 4.1.14.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.DifferentialIndependence {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField using (polyRing; const; _≈ₚ_) renaming (_*ₚ_ to _*ᵖ_)
open import Data.Nat.Base using (zero; _+_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ; inject₁; opposite)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-inject₁; inject₁-injective; opposite-prop; opposite-involutive)
open import Data.List.Base using ([])
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (V; _≋_; 0v; 1v; act; R; mu; mu^; e; expand; act-comm; act-mu; act-one; sumP-single; sumP-cong; Linear; act-linear; f)
open import Curves.SuperellipticFunctionField isField inverse nontrivial m′ d d>0 cop f₀ f₀-below

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing
  module RR = CommutativeRing R
  P′ : Set
  P′ = Poly isField

open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)
open import Algebra.Properties.Monoid.Sum RR.+-monoid using () renaming (sum to sumR)
open import Algebra.Properties.Monoid.Sum K.+-monoid using () renaming (sum to sumK)

-- y^n in the coordinate ring and in K.
yᴿ : ℕ → V
yᴿ n = mu^ n 1v

private
  act-ŷ : ∀ w → act (mu 1v) w ≋ mu w
  act-ŷ w c = PR.trans (act-comm (mu 1v) w c) (PR.trans (act-mu w 1v c) (mu-≋ (act-one w) c))
    where
    mu-≋ : ∀ {u v} → u ≋ v → mu u ≋ mu v
    mu-≋ p zero = PR.*-congˡ {f} (p _)
    mu-≋ p (suc i) = p (inject₁ i)

pow-ι : ∀ n → pow y n K.≈ ι (yᴿ n)
pow-ι zero = K.refl
pow-ι (suc n) = K.trans (K.*-congˡ {y} (pow-ι n)) (K.trans (K.sym (ι-* ŷ (yᴿ n))) (ι-cong (act-ŷ (yᴿ n))))

pow-+ : ∀ z a b → pow z (a + b) K.≈ pow z a K.* pow z b
pow-+ z zero b = K.sym (K.*-identityˡ (pow z b))
pow-+ z (suc a) b = K.trans (K.*-congˡ {z} (pow-+ z a b)) (K.sym (K.*-assoc z (pow z a) (pow z b)))

y^ : ℕ → Frac
y^ = pow y

y^≉0 : ∀ n → NonZero (y^ n)
y^≉0 = pow-NonZero {y} y≉0

-- A polynomial in x as an element of the coordinate ring.
con : P′ → V
con p c = p *ᵖ 1v c

-- The coefficient of dx in Σ_j P_j dx / y^j, j = k + 1.
term : (Fin m′ → P′) → Fin m′ → Frac
term p k = ι (con (p k)) K.* inv (y^ (suc (toℕ k))) (y^≉0 (suc (toℕ k)))

form : (Fin m′ → P′) → Frac
form p = sumK (term p)

numerator : (Fin m′ → P′) → V
numerator p = sumR (λ k → act (con (p k)) (yᴿ (toℕ (opposite k))))

private
  split : ∀ (k : Fin m′) → suc (toℕ k) + toℕ (opposite k) ≡ m′
  split k = P.trans (P.cong (suc (toℕ k) +_) (opposite-prop k)) (NP.m+[n∸m]≡n (toℕ<n k))

  clear-term : ∀ p k → term p k K.* y^ m′ K.≈ ι (act (con (p k)) (yᴿ (toℕ (opposite k))))
  clear-term p k = K.trans (K.*-congˡ {term p k} (K.trans (K.reflexive (P.cong y^ (P.sym (split k)))) (pow-+ y (suc (toℕ k)) _)))
    (K.trans (K.*-assoc a b (c K.* o)) (K.trans (K.*-congˡ {a} (K.sym (K.*-assoc b c o)))
    (K.trans (K.*-congˡ {a} (K.*-congʳ {o} (K.trans (K.*-comm b c) (*ᶠ-inverse c (y^≉0 (suc (toℕ k)))))))
    (K.trans (K.*-congˡ {a} (K.*-identityˡ o))
    (K.trans (K.*-congˡ {a} (pow-ι (toℕ (opposite k)))) (K.sym (ι-* (con (p k)) (yᴿ (toℕ (opposite k))))))))))
    where
    a = ι (con (p k))
    c = y^ (suc (toℕ k))
    b = inv c (y^≉0 (suc (toℕ k)))
    o = y^ (toℕ (opposite k))

  clear-sum : ∀ {n} (t : Fin n → Frac) (h : Fin n → V) (z : Frac) → (∀ k → t k K.* z K.≈ ι (h k)) →
    sumK t K.* z K.≈ ι (sumR h)
  clear-sum {zero} t h z eq = K.zeroˡ z
  clear-sum {suc n} t h z eq = K.trans (K.distribʳ z (t zero) (sumK (λ i → t (suc i))))
    (K.trans (K.+-cong (eq zero) (clear-sum (λ i → t (suc i)) (λ i → h (suc i)) z (λ i → eq (suc i))))
      (K.sym (ι-+ (h zero) (sumR (λ i → h (suc i))))))

clear : ∀ p → form p K.* y^ m′ K.≈ ι (numerator p)
clear p = clear-sum (term p) _ (y^ m′) (clear-term p)

private
  act-con : ∀ p w c → act (con p) w c ≈ₚ p *ᵖ w c
  act-con p w c = PR.trans (act-comm (con p) w c)
    (PR.trans (Linear.scale (act-linear w) p 1v c) (PR.*-congˡ {p} (act-one w c)))

  e-same : ∀ j → e j j ≡ const 𝟙
  e-same j with j ≟ j
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  e-other : ∀ j c → c ≢ j → e j c ≡ []
  e-other j c ne with c ≟ j
  ... | yes q = ⊥-elim (ne q)
  ... | no _ = refl

  -- μ^j 1 is the basis vector e_j.
  yᴿ-basis : ∀ j → yᴿ (toℕ j) ≋ e j
  yᴿ-basis j c = PR.sym (PR.trans (expand (e j) c)
    (PR.trans (sumP-single {m} (λ i → e j i *ᵖ mu^ (toℕ i) 1v c) j
        (λ i ne → PR.trans (PR.*-congʳ {mu^ (toℕ i) 1v c} (PR.reflexive (e-other j i ne))) (PR.zeroˡ (mu^ (toℕ i) 1v c))))
      (PR.trans (PR.*-congʳ {mu^ (toℕ j) 1v c} (PR.reflexive (e-same j))) (PR.*-identityˡ (mu^ (toℕ j) 1v c)))))

  sum-coord : ∀ {n} (G : Fin n → V) c → sumR G c ≈ₚ sumP (λ j → G j c)
  sum-coord {zero} G c = PR.refl
  sum-coord {suc n} G c = PR.+-congˡ (sum-coord (λ j → G (suc j)) c)

-- The coordinate of h at y^(m−1−j) is P_j.
coordinate : ∀ p i → numerator p (inject₁ (opposite i)) ≈ₚ p i
coordinate p i = PR.trans (sum-coord (λ k → act (con (p k)) (yᴿ (toℕ (opposite k)))) c)
  (PR.trans (sumP-cong {m′} (λ k → act (con (p k)) (yᴿ (toℕ (opposite k))) c) (λ k → p k *ᵖ e (inject₁ (opposite k)) c) entry)
  (PR.trans (sumP-single {m′} (λ k → p k *ᵖ e (inject₁ (opposite k)) c) i others)
  (PR.trans (PR.*-congˡ {p i} (PR.reflexive (e-same c))) (PR.*-identityʳ (p i)))))
  where
  c = inject₁ (opposite i)
  entry : ∀ k → act (con (p k)) (yᴿ (toℕ (opposite k))) c ≈ₚ p k *ᵖ e (inject₁ (opposite k)) c
  entry k = PR.trans (act-con (p k) _ c) (PR.*-congˡ {p k}
    (PR.trans (PR.reflexive (P.cong (λ n → yᴿ n c) (P.sym (toℕ-inject₁ (opposite k))))) (yᴿ-basis (inject₁ (opposite k)) c)))
  others : ∀ k → k ≢ i → p k *ᵖ e (inject₁ (opposite k)) c ≈ₚ []
  others k ne = PR.trans (PR.*-congˡ {p k} (PR.reflexive (e-other (inject₁ (opposite k)) c
      (λ q → ne (P.trans (P.sym (opposite-involutive k))
        (P.trans (P.cong opposite (P.sym (inject₁-injective q))) (opposite-involutive i)))))))
    (PR.zeroʳ (p k))

independent : ∀ p → form p K.≈ K.0# → ∀ i → p i ≈ₚ []
independent p z i = PR.trans (PR.sym (coordinate p i)) (h≋0 (inject₁ (opposite i)))
  where
  h≋0 : numerator p ≋ 0v
  h≋0 = ι-reflects (K.trans (K.sym (clear p)) (K.trans (K.*-congʳ {y^ m′} z) (K.zeroˡ (y^ m′))))
