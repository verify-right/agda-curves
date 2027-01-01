{-# OPTIONS --safe --without-K #-}
-- Reconstruction from coordinates: z = Σⱼ coord z j · yʲ in the function field K of y^m = f(x).
--
-- `recon`: for z ∈ K, z ≈ Σ_{j<m} emb (coord z j) · yʲ, with `coord` of `Curves.SuperellipticFunctionFieldCoordinates`
-- and yʲ = ι (μʲ 1).  With `coord-zero` and `coord-ι` this makes coord : K → k(x)^m a bijection, inverse
-- c ↦ Σ emb (c j)·yʲ.
-- Proof: for z = a/b with w = a·b*, each term is (w_j·yʲ)/N b; a sum of fractions with a common denominator is the
-- sum of numerators over it (`common-den`); Σ w_j yʲ = w (`Curves.SuperellipticRing.expand`); w/N b = a/b since
-- b·b* = N b.
--
-- Reference: S. Lang, Algebra, GTM 211, Ch. V, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticFunctionFieldReconstruct {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero)
open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_)
open import Algebra.Polynomial.Base isField using (_≈ₚ_; polyRing)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (V; _≋_; 0v; 1v; _•_; act; act-comm; act-linear; act-one; R; Linear; Σv; mu^; expand)
open import Curves.SuperellipticFunctionField isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (Frac; _/_[_]; num; den; den≉0; _≈ᶠ_; frac-eq; _+ᶠ_; _*ᶠ_; 0ᶠ; K) renaming (ι to ιK)
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (norm; conj; conj-eq) renaming (ι to ιR)
open import Curves.SuperellipticFunctionFieldTrace isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (module Q; emb)
open import Curves.SuperellipticFunctionFieldCoordinates isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (coord)
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module KR = CommutativeRing K

open import Algebra.Properties.Monoid.Sum KR.+-monoid using () renaming (sum to sumK)

private
  act-ι : ∀ c w → act (ιR c) w ≋ c • w
  act-ι c w = R.trans (act-comm (ιR c) w) (R.trans (Linear.scale (act-linear w) c 1v) (λ j → PR.*-congˡ {c} (act-one w j)))

-- Σ pⱼ/q = (Σ pⱼ)/q.
common-den : ∀ {k} (p : Fin k → V) q (nq : ¬ (q ≋ 0v)) → sumK (λ j → p j / q [ nq ]) ≈ᶠ (Σv p / q [ nq ])
common-den {zero} p q nq = frac-eq (R.trans (R.zeroˡ q) (R.sym (R.trans (R.*-identityʳ (Σv p)) (λ c → PR.refl))))
common-den {suc k} p q nq = KR.trans (KR.+-congˡ {p zero / q [ nq ]} (common-den (λ j → p (suc j)) q nq))
  (frac-eq (solve 3 (λ a s q → (a :* q :+ s :* q) :* q := (a :+ s) :* (q :* q)) R.refl (p zero) (Σv (λ j → p (suc j))) q))

recon : ∀ z → z ≈ᶠ sumK (λ j → emb (coord z j) *ᶠ ιK (mu^ (toℕ j) 1v))
recon (a / b [ nb ]) = KR.sym (KR.trans (KR.trans
    (sum-cong (λ j → emb (coord z j) *ᶠ ιK (mu^ (toℕ j) 1v)) (λ j → (w j • mu^ (toℕ j) 1v) / ιR Nb [ nN ])
      (λ j → frac-eq (R.*-cong (act-ι (w j) (mu^ (toℕ j) 1v)) (R.sym (act-one (ιR Nb))))))
    (common-den (λ j → w j • mu^ (toℕ j) 1v) (ιR Nb) nN))
  (frac-eq (R.trans (R.*-congʳ {b} (R.sym (expand w)))
    (R.trans (R.*-assoc a (conj b) b) (R.*-congˡ {a} (R.trans (R.*-comm (conj b) b) (conj-eq b)))))))
  where
  z = a / b [ nb ]
  w = act a (conj b)
  Nb = norm b
  nN : ¬ (ιR Nb ≋ 0v)
  nN = den≉0 (emb (coord z zero))
  sum-cong : ∀ {k} (f g : Fin k → Frac) → (∀ j → f j ≈ᶠ g j) → sumK f ≈ᶠ sumK g
  sum-cong {zero} f g e = KR.refl
  sum-cong {suc k} f g e = KR.+-cong (e zero) (sum-cong (λ j → f (suc j)) (λ j → g (suc j)) (λ j → e (suc j)))
