{-# OPTIONS --safe --without-K #-}
-- The uniform constant of the Stepanov point bound for y^m = f(x) with Δ = gcd(m, d):
--
--     2g + Δ = (m − 1)(d − 1) + 1,
--
-- where g is the pole-space genus `Curves.PoleSpaceGenus.g` (T₀ = (m − 1)d, g = T₀ + 1 − Dim T₀).
-- The value depends only on m and d, not on the field, so the constant g + g + Δ in
-- `Curves.SuperellipticStepanovGcd.Stepanov.bound-size` is the same for every field of size s·s.
--
-- Source of the input: `Curves.PoleSpaceGenusExact.genus-exact`, 2g + m + Δ = T₀ + 2
-- (Riemann–Hurwitz value 2g′ = (m−1)(d−1) − Δ + 1 for squarefree f, char ∤ m; here g is the
-- pole-space genus, which can exceed the geometric genus).
-- This module is pure arithmetic on the output of `genus-exact`.
open import Data.Nat.Base using (ℕ; suc; zero; _+_; _*_; _∸_; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

module Curves.PointEstimateConstant (m d Δ q d′ : ℕ) (m>0 : 0 < m) (d>0 : 0 < d) (Δ>0 : 0 < Δ)
  (m≡ : m ≡ Δ * q) (d≡ : d ≡ Δ * d′) (cop : Coprime q d′) where

open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Data.Nat.Properties as NP
open import Curves.PoleSpaceGenus m d Δ q d′ m>0 d>0 Δ>0 m≡ d≡ cop using (g; T₀)
open import Curves.PoleSpaceGenusExact m d Δ q d′ m>0 d>0 Δ>0 m≡ d≡ cop using (genus-exact)

-- suc (k ∸ 1) ≡ k for k > 0.
sucpred : ∀ k → 0 < k → suc (k ∸ 1) ≡ k
sucpred (suc k) _ = refl

ring-a : ∀ G M Δ' → (G + G + Δ') + suc M ≡ (G + G) + (suc M + Δ')
ring-a = solve-∀

ring-b : ∀ M D → M * suc D + 2 ≡ (M * D + 1) + suc M
ring-b = solve-∀

-- Cancel the summand suc M from 2G + (M + 1 + Δ') = T + 2 with T = M(D + 1).
arith : ∀ G M D Δ' T → (G + G) + (suc M + Δ') ≡ T + 2 → T ≡ M * suc D → (G + G) + Δ' ≡ M * D + 1
arith G M D Δ' T E TE = NP.+-cancelʳ-≡ (suc M) _ _
  (trans (ring-a G M Δ') (trans E (trans (cong (_+ 2) TE) (ring-b M D))))

-- 2g + Δ = (m − 1)(d − 1) + 1.
upper-constant : g + g + Δ ≡ (m ∸ 1) * (d ∸ 1) + 1
upper-constant = arith g (m ∸ 1) (d ∸ 1) Δ T₀ E-shift TE
  where
  E-shift : (g + g) + (suc (m ∸ 1) + Δ) ≡ T₀ + 2
  E-shift = trans (cong (λ x → (g + g) + (x + Δ)) (sucpred m m>0)) genus-exact
  TE : T₀ ≡ (m ∸ 1) * suc (d ∸ 1)
  TE = cong ((m ∸ 1) *_) (sym (sucpred d d>0))
