{-# OPTIONS --safe --without-K #-}
-- The trace of the coordinate ring R = F[x]^m of `Curves.SuperellipticRing` over F[x].
--
-- `TrR v = Σ_{i<m} (v·yⁱ)ᵢ` is the trace of the F[x]-linear map w ↦ v·w on R, computed in the basis
-- yⁱ = μⁱ 1 (`mu^ i 1v`).  The coefficient function `toEl v` (vᵢ at i < m, 0 above) carries v to the
-- representation of `Curves.SuperellipticTrace` (instantiated at R = F[x], f the curve polynomial).
--
-- Results.
--   `mulYⁱ-toEl`   multiplication by yⁱ commutes with `toEl` (coefficient equality at every index < m);
--   `trace-bridge` TrR v ≈ Tr (toEl v): the abstract trace is the trace of multiplication on R;
--   `trace-R`      TrR v ≈ m × v₀;
--   `trace-+`, `trace-•`  TrR is F[x]-linear.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Def. 3.6.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.SuperellipticTraceRing {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; fromℕ<; inject₁)
open import Data.Fin.Properties using (toℕ<n; fromℕ<-toℕ; toℕ-fromℕ; toℕ-inject₁)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Polynomial.Base isField using (_≈ₚ_; polyRing)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (P; V; sumP-cong; _≋_; _⊞_; _•_; 1v; mu; mu^; act; act-mu^; act-one; f)

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing

open import Algebra.Properties.Monoid.Sum PR.+-monoid using (sum-init-last) renaming (sum to sumP)
open import Algebra.Properties.CommutativeSemigroup PR.+-commutativeSemigroup using (medial)

open import Curves.SuperellipticTrace PR._*_ PR._+_ PR.0# PR.1# m f public
  using (El; mulY; mulYⁱ; sumTo; _×_; Tr; trace-coeff)

------------------------------------------------------------------------
-- From F[x]^m to coefficient functions.

private
  pick : V → (k : ℕ) → Dec (k < m) → P
  pick v k (yes lt) = v (fromℕ< lt)
  pick v k (no _)   = PR.0#

  pick-at : ∀ v (j : Fin m) (q : Dec (toℕ j < m)) → pick v (toℕ j) q ≡ v j
  pick-at v j (yes lt) = P.cong v (fromℕ<-toℕ j lt)
  pick-at v j (no ¬lt) = ⊥-elim (¬lt (toℕ<n j))

toEl : V → El
toEl v k = pick v k (k NP.<? m)

toEl-at : ∀ v (j : Fin m) → toEl v (toℕ j) ≡ v j
toEl-at v j = pick-at v j (toℕ j NP.<? m)

-- Agreement of coefficient functions at the indices below m.
Agree : El → El → Set
Agree z w = ∀ (j : Fin m) → z (toℕ j) ≡ w (toℕ j)

private
  at-top : ∀ {z w} → Agree z w → z m′ ≡ w m′
  at-top {z} {w} a = P.subst (λ k → z k ≡ w k) (toℕ-fromℕ m′) (a (fromℕ m′))

  at-inj : ∀ {z w} → Agree z w → (j : Fin m′) → z (toℕ j) ≡ w (toℕ j)
  at-inj {z} {w} a j = P.subst (λ k → z k ≡ w k) (toℕ-inject₁ j) (a (inject₁ j))

  agree-trans : ∀ {z w u} → Agree z w → Agree w u → Agree z u
  agree-trans a b j = P.trans (a j) (b j)

  mulY-agree : ∀ {z w} → Agree z w → Agree (mulY z) (mulY w)
  mulY-agree {z} {w} a zero    = P.cong (f PR.*_) (at-top {z} {w} a)
  mulY-agree {z} {w} a (suc j) = at-inj {z} {w} a j

  toEl-top : ∀ v → toEl v m′ ≡ v (fromℕ m′)
  toEl-top v = P.subst (λ k → toEl v k ≡ v (fromℕ m′)) (toℕ-fromℕ m′) (toEl-at v (fromℕ m′))

  toEl-inj : ∀ v (j : Fin m′) → toEl v (toℕ j) ≡ v (inject₁ j)
  toEl-inj v j = P.subst (λ k → toEl v k ≡ v (inject₁ j)) (toℕ-inject₁ j) (toEl-at v (inject₁ j))

mulY-toEl : ∀ v → Agree (mulY (toEl v)) (toEl (mu v))
mulY-toEl v zero    = P.trans (P.cong (f PR.*_) (toEl-top v)) (P.sym (toEl-at (mu v) zero))
mulY-toEl v (suc j) = P.trans (toEl-inj v j) (P.sym (toEl-at (mu v) (suc j)))

mulYⁱ-toEl : ∀ n v → Agree (mulYⁱ n (toEl v)) (toEl (mu^ n v))
mulYⁱ-toEl zero    v j = refl
mulYⁱ-toEl (suc n) v = agree-trans {mulY (mulYⁱ n (toEl v))} {mulY (toEl (mu^ n v))} {toEl (mu^ (suc n) v)}
  (mulY-agree {mulYⁱ n (toEl v)} {toEl (mu^ n v)} (mulYⁱ-toEl n v)) (mulY-toEl (mu^ n v))

------------------------------------------------------------------------
-- The trace of multiplication on R.

TrR : V → P
TrR v = sumP (λ (i : Fin m) → act v (mu^ (toℕ i) 1v) i)

private
  mu-cong : ∀ {u v} → u ≋ v → mu u ≋ mu v
  mu-cong e zero    = PR.*-congˡ {f} (e (fromℕ m′))
  mu-cong e (suc j) = e (inject₁ j)

  mu^-cong : ∀ n {u v} → u ≋ v → mu^ n u ≋ mu^ n v
  mu^-cong zero    e = e
  mu^-cong (suc n) e = mu-cong (mu^-cong n e)

  -- The diagonal entry at yⁱ.
  diag : ∀ v (i : Fin m) → act v (mu^ (toℕ i) 1v) i ≈ₚ mulYⁱ (toℕ i) (toEl v) (toℕ i)
  diag v i = PR.trans (act-mu^ v (toℕ i) 1v i) (PR.trans (mu^-cong (toℕ i) (act-one v) i)
    (PR.reflexive (P.sym (P.trans (mulYⁱ-toEl (toℕ i) v i) (toEl-at (mu^ (toℕ i) v) i)))))

-- The Fin-indexed sum and the ℕ-indexed sum `sumTo` agree.
sumP-sumTo : ∀ n (g : ℕ → P) → sumP {n} (λ i → g (toℕ i)) ≈ₚ sumTo n g
sumP-sumTo zero    g = PR.refl
sumP-sumTo (suc n) g = PR.trans (sum-init-last {n} t) (PR.trans (PR.+-cong a b) (PR.+-comm (sumTo n g) (g n)))
  where
  t : Fin (suc n) → P
  t i = g (toℕ i)
  a : sumP {n} (λ i → t (inject₁ i)) ≈ₚ sumTo n g
  a = PR.trans (sumP-cong (λ i → t (inject₁ i)) (λ i → g (toℕ i)) (λ i → PR.reflexive (P.cong g (toℕ-inject₁ i))))
        (sumP-sumTo n g)
  b : t (fromℕ n) ≈ₚ g n
  b = PR.reflexive (P.cong g (toℕ-fromℕ n))

-- The trace of multiplication on R is the abstract trace of `Curves.SuperellipticTrace`.
trace-bridge : ∀ v → TrR v ≈ₚ Tr (toEl v)
trace-bridge v = PR.trans (sumP-cong (λ i → act v (mu^ (toℕ i) 1v) i) (λ i → mulYⁱ (toℕ i) (toEl v) (toℕ i)) (diag v))
  (sumP-sumTo m (λ k → mulYⁱ k (toEl v) k))

trace-R : ∀ v → TrR v ≈ₚ m × v zero
trace-R v = PR.trans (trace-bridge v) (PR.reflexive (P.trans (trace-coeff (toEl v)) (P.cong (m ×_) (toEl-at v zero))))

------------------------------------------------------------------------
-- F[x]-linearity.

private
  ×-+ : ∀ n a b → n × (a PR.+ b) ≈ₚ (n × a) PR.+ (n × b)
  ×-+ zero    a b = PR.sym (PR.+-identityˡ PR.0#)
  ×-+ (suc n) a b = PR.trans (PR.+-congˡ {a PR.+ b} (×-+ n a b)) (medial a b (n × a) (n × b))

  ×-* : ∀ n c a → n × (c PR.* a) ≈ₚ c PR.* (n × a)
  ×-* zero    c a = PR.sym (PR.zeroʳ c)
  ×-* (suc n) c a = PR.trans (PR.+-congˡ {c PR.* a} (×-* n c a)) (PR.sym (PR.distribˡ c a (n × a)))

trace-+ : ∀ u v → TrR (u ⊞ v) ≈ₚ TrR u PR.+ TrR v
trace-+ u v = PR.trans (trace-R (u ⊞ v)) (PR.trans (×-+ m (u zero) (v zero))
  (PR.sym (PR.+-cong (trace-R u) (trace-R v))))

trace-• : ∀ c v → TrR (c • v) ≈ₚ c PR.* TrR v
trace-• c v = PR.trans (trace-R (c • v)) (PR.trans (×-* m c (v zero)) (PR.sym (PR.*-congˡ {c} (trace-R v))))
