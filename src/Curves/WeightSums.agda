{-# OPTIONS --safe --without-K #-}
-- Sums of row weights over a word σ ∈ (Fin m)ᵈ: wsum ω σ = Σᵢ ω i σᵢ, with elementary bounds in ℕ.
--
--   * `wsum-identity`: if m·ω i k + a·r i = W i k + a·k for all i, k then
--         m·wsum ω σ + a·Σ r = wsum W σ + a·(sum of the letters of σ).
--   * `wsum-const`, `wsum-lower`, `wsum-strict`: bounds when every term is at least t, and one term exceeds t.
module Curves.WeightSums where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; allFin)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

-- Sum of the letters.
tsum : ∀ {m d} → Vec (Fin m) d → ℕ
tsum [] = 0
tsum (a ∷ v) = toℕ a + tsum v

fsum : ∀ {d} → (Fin d → ℕ) → ℕ
fsum {zero} r = 0
fsum {suc d} r = r Fin.zero + fsum (λ i → r (Fin.suc i))

wsum : ∀ {m d} → (Fin d → Fin m → ℕ) → Vec (Fin m) d → ℕ
wsum {d = zero} ω [] = 0
wsum {d = suc d} ω (k ∷ σ) = ω Fin.zero k + wsum (λ i → ω (Fin.suc i)) σ

tsum-allFin : ∀ n → tsum (allFin n) ≡ fsum {n} toℕ
tsum-allFin n = go n (λ i → i)
  where
  go : ∀ {m} n (f : Fin n → Fin m) → tsum (tabulate f) ≡ fsum (λ i → toℕ (f i))
  go zero f = P.refl
  go (suc n) f = P.cong (toℕ (f Fin.zero) +_) (go n (λ i → f (Fin.suc i)))

wsum-identity : ∀ {m d} a (ω W : Fin d → Fin m → ℕ) (r : Fin d → ℕ) →
  (∀ i k → m * ω i k + a * r i ≡ W i k + a * toℕ k) → ∀ σ → m * wsum ω σ + a * fsum r ≡ wsum W σ + a * tsum σ
wsum-identity {m} {zero} a ω W r h [] = P.trans (P.cong₂ _+_ (NP.*-zeroʳ m) (NP.*-zeroʳ a)) (P.sym (P.cong₂ _+_ P.refl (NP.*-zeroʳ a)))
wsum-identity {m} {suc d} a ω W r h (k ∷ σ) = P.trans (solve 6 (λ m a x s r R → m :* (x :+ s) :+ a :* (r :+ R) := (m :* x :+ a :* r) :+ (m :* s :+ a :* R)) P.refl m a (ω Fin.zero k) (wsum (λ i → ω (Fin.suc i)) σ) (r Fin.zero) (fsum (λ i → r (Fin.suc i))))
  (P.trans (P.cong₂ _+_ (h Fin.zero k) (wsum-identity a (λ i → ω (Fin.suc i)) (λ i → W (Fin.suc i)) (λ i → r (Fin.suc i)) (λ i → h (Fin.suc i)) σ))
    (solve 5 (λ a w k s t → (w :+ a :* k) :+ (s :+ a :* t) := (w :+ s) :+ a :* (k :+ t)) P.refl a (W Fin.zero k) (toℕ k) (wsum (λ i → W (Fin.suc i)) σ) (tsum σ)))

wsum-const : ∀ {m d} t (W : Fin d → Fin m → ℕ) (σ : Vec (Fin m) d) → (∀ i → W i (lookup σ i) ≡ t) → wsum W σ ≡ d * t
wsum-const {d = zero} t W [] h = P.refl
wsum-const {d = suc d} t W (k ∷ σ) h = P.cong₂ _+_ (h Fin.zero) (wsum-const t (λ i → W (Fin.suc i)) σ (λ i → h (Fin.suc i)))

wsum-lower : ∀ {m d} t (W : Fin d → Fin m → ℕ) (σ : Vec (Fin m) d) → (∀ i → t ≤ W i (lookup σ i)) → d * t ≤ wsum W σ
wsum-lower {d = zero} t W [] h = ℕ.z≤n
wsum-lower {d = suc d} t W (k ∷ σ) h = NP.+-mono-≤ (h Fin.zero) (wsum-lower t (λ i → W (Fin.suc i)) σ (λ i → h (Fin.suc i)))

wsum-strict : ∀ {m d} t (W : Fin d → Fin m → ℕ) (σ : Vec (Fin m) d) → (∀ i → t ≤ W i (lookup σ i)) →
  Σ (Fin d) (λ i → t < W i (lookup σ i)) → d * t < wsum W σ
wsum-strict {d = suc d} t W (k ∷ σ) h (Fin.zero , lt) = NP.+-mono-<-≤ lt (wsum-lower t (λ i → W (Fin.suc i)) σ (λ i → h (Fin.suc i)))
wsum-strict {d = suc d} t W (k ∷ σ) h (Fin.suc i , lt) =
  NP.+-mono-≤-< (h Fin.zero) (wsum-strict t (λ i → W (Fin.suc i)) σ (λ i → h (Fin.suc i)) (i , lt))
