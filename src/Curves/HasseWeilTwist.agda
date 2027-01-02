{-# OPTIONS --safe --without-K #-}
-- Hasse–Weil bound for y² = a·F(x) with F = X^(2g+1) + f₀(X) monic and a ≠ 0, over an odd prime field F_q.
--
-- Write S_f(n) = #{(x, y) ∈ K_n² : y² = f(x)} over the extension K_n of degree n = r + 1
-- (`FiniteFieldTowerFibreSum.sum` over the tower of `FiniteFieldQuadraticSumCountAll`), and AA g f₀ r = S_F(r + 1)
-- (`Curves.HasseWeilBound.AA`).
--   * `twist-count`: S_{a·F}(n) − qⁿ = χ(a)ⁿ · (S_F(n) − qⁿ) in ℤ, for every a and n
--     (`Curves.QuadraticTwistCount.twist` in each tower field).
--   * `χ-square-one`: χ(a)² = 1 for a ≠ 0.
--   * `hasse-weil-twist`: for a ≠ 0 and deg f₀ ≤ 2g, (N₁ − q − 1)² ≤ (2g)²·q for N₁ = S_{a·F}(1) + 1.
--     Proof: N₁ − q − 1 = χ(a)·(N₁(F) − q − 1) and χ(a)² = 1; apply `Curves.HasseWeilBound.hasse-weil` to F.
-- Squarefreeness of F is not used; neither is the L-series of a·F.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Nat.Primality using (Prime)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃; proj₁; proj₂)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Curves.RingCharacteristic using (rep; module MultRep)
import Matrix.Resultant as Resultant

module Curves.HasseWeilTwist (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (charF : rep _⊕_ 𝟘 (suc Q) 𝟙 ≡ 𝟘)
  (prime : Prime (suc Q))
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙)
  where

open import Algebra.Polynomial.Base isFieldF using (Poly; coeff; _·_; ≈-refl)
open import Algebra.Polynomial.DegreeBound isFieldF using (Below)
open MultRep isFieldF using (mult-rep)
open import Algebra.Polynomial.MonicGauss isFieldF FinP._≟_ inverseF 1≢0F {q = suc Q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (monic-irreducible-exists)
import Algebra.Polynomial.MonicFactor isFieldF FinP._≟_ inverseF 1≢0F as MFac
open MFac.Search (λ x → x) (λ x → x) (λ _ → refl) using (monicAt)
import LinearAlgebra.FiniteFieldTowerFibreSum isFieldF inverseF 1≢0F as TF
import LinearAlgebra.FiniteFieldQuadraticSumCountAll as CountAll
import LinearAlgebra.FiniteFieldOddFacts as OF
import LinearAlgebra.FiniteFieldUnitsFin
import LinearAlgebra.FiniteFieldQuadraticCharacter
import Curves.QuadraticTwistCount as QTC
import Curves.HasseWeilBound as HWB
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeSemiring.Exp
  (CommutativeRing.commutativeSemiring (record { isCommutativeRing = isFieldF })) using () renaming (_^_ to _^F_)

private
  module HB = HWB Q isFieldF inverseF 1≢0F charF prime h h>0 odd-F neg
  module UF = LinearAlgebra.FiniteFieldUnitsFin {suc Q} isFieldF inverseF 1≢0F
  module QF = LinearAlgebra.FiniteFieldQuadraticCharacter isFieldF FinP._≟_ inverseF 1≢0F

  -- The tower field of degree r + 1.
  gT : ℕ → Poly
  gT r = monicAt (suc r) (proj₁ (monic-irreducible-exists r))

  char′ = trans (mult-rep (suc Q)) charF
  card : suc Q ≡ suc Q ^ 1
  card = sym (ℕP.^-identityʳ (suc Q))

  module Odd (r : ℕ) = OF.Facts isFieldF inverseF 1≢0F (gT r) r (proj₂ (monic-irreducible-exists r)) (suc Q) h 1
    (cong suc (sym odd-F)) card char′

  module T (r : ℕ) = QTC isFieldF inverseF 1≢0F (gT r) r (proj₂ (monic-irreducible-exists r)) (suc Q) 1 prime card char′
    h h>0 odd-F neg (proj₁ (Odd.half-K r r)) (proj₁ (proj₂ (Odd.half-K r r))) (proj₂ (proj₂ (Odd.half-K r r)))

  module All (g : ℕ) (f₀ : Poly) =
    CountAll isFieldF inverseF 1≢0F (suc Q) h 1 prime (cong suc (sym odd-F)) card char′ h h>0 odd-F neg (g + g) (coeff f₀) g refl

-- The monic polynomial F = X^(2g+1) + f₀ of `Curves.HasseWeilBound`.
monicF : ℕ → Poly → Poly
monicF g f₀ = Resultant.monic isFieldF (g + g) (coeff f₀)

-- The quadratic character of F_q, and integer powers.
χ : Fin (suc Q) → ℤ
χ = T.χ 0

zpow : ℤ → ℕ → ℤ
zpow = T.zpow 0

-- S_{a·F}(r + 1): the affine points of y² = a·F(x) over the extension of degree r + 1.
AAtw : ℕ → Poly → Fin (suc Q) → ℕ → ℤ
AAtw g f₀ a r = TF.sum (gT r) r (proj₂ (monic-irreducible-exists r)) (a · monicF g f₀)

-- S_{a·F}(n) − qⁿ = χ(a)ⁿ (S_F(n) − qⁿ).
twist-count : ∀ g f₀ a r → AAtw g f₀ a r ℤ.- + (suc Q ^ suc r) ≡ zpow (χ a) (suc r) ℤ.* (+ HB.AA g f₀ r ℤ.- + (suc Q ^ suc r))
twist-count g f₀ a r = trans (T.twist r a (monicF g f₀))
  (cong (λ z → zpow (χ a) (suc r) ℤ.* (z ℤ.- + (suc Q ^ suc r))) (sym (All.via g f₀ r (monicF g f₀) ≈-refl)))

private
  len-F = UF.length-units-odd {h} (cong suc (sym odd-F))

  sq-one : ∀ {a} → a ≢ 𝟘 → Dec (a ^F h ≡ 𝟙) → χ a ℤ.* χ a ≡ + 1
  sq-one a≢0 (yes e) = cong₂ ℤ._*_ (QF.χ-square UF.unitList h h>0 len-F neg a≢0 e) (QF.χ-square UF.unitList h h>0 len-F neg a≢0 e)
  sq-one a≢0 (no n) = cong₂ ℤ._*_ (QF.χ-nonsquare UF.unitList h h>0 len-F neg a≢0 n) (QF.χ-nonsquare UF.unitList h h>0 len-F neg a≢0 n)

-- χ(a)² = 1 for a ≠ 0.
χ-square-one : ∀ a → a ≢ 𝟘 → χ a ℤ.* χ a ≡ + 1
χ-square-one a a≢0 = sq-one a≢0 (FinP._≟_ (a ^F h) 𝟙)

private
  -- (c x)(c x) = x x when c c = 1.
  unit-square : ∀ c x → c ℤ.* c ≡ + 1 → (c ℤ.* x) ℤ.* (c ℤ.* x) ≡ x ℤ.* x
  unit-square c x cc = trans (ℤP.*-assoc c x (c ℤ.* x))
    (trans (cong (c ℤ.*_) (trans (sym (ℤP.*-assoc x c x)) (trans (cong (ℤ._* x) (ℤP.*-comm x c)) (ℤP.*-assoc c x x))))
      (trans (sym (ℤP.*-assoc c c (x ℤ.* x))) (trans (cong (ℤ._* (x ℤ.* x)) cc) (ℤP.*-identityˡ (x ℤ.* x)))))

  -- N₁ − q − 1 as a difference.
  shift : ∀ m → suc m ℤ.⊖ (suc Q + 1) ≡ + m ℤ.- + suc Q
  shift m = trans (cong (suc m ℤ.⊖_) (ℕP.+-comm (suc Q) 1))
    (trans (ℤP.[1+m]⊖[1+n]≡m⊖n m (suc Q)) (sym (ℤP.m-n≡m⊖n m (suc Q))))

-- Hasse–Weil for y² = a·(X^(2g+1) + f₀), a ≠ 0: (N₁ − q − 1)² ≤ (2g)²·q with N₁ = AAtw g f₀ a 0 + 1.
hasse-weil-twist : ∀ g f₀ a → a ≢ 𝟘 → Below f₀ (suc (g + g)) →
  (AAtw g f₀ a 0 ℤ.- + suc Q) ℤ.* (AAtw g f₀ a 0 ℤ.- + suc Q) ℤ.≤ + ((g + g) * (g + g) * suc Q)
hasse-weil-twist g f₀ a a≢0 b = subst (ℤ._≤ + ((g + g) * (g + g) * suc Q)) (sym sq)
  (subst (λ z → z ℤ.* z ℤ.≤ + ((g + g) * (g + g) * suc Q)) (shift (HB.AA g f₀ 0)) (HB.hasse-weil g f₀ b))
  where
  X = + HB.AA g f₀ 0 ℤ.- + suc Q
  tw : AAtw g f₀ a 0 ℤ.- + suc Q ≡ χ a ℤ.* X
  tw = trans (cong (λ n → AAtw g f₀ a 0 ℤ.- + n) (sym (ℕP.*-identityʳ (suc Q))))
    (trans (twist-count g f₀ a 0) (cong₂ ℤ._*_ (ℤP.*-identityʳ (χ a)) (cong (λ n → + HB.AA g f₀ 0 ℤ.- + n) (ℕP.*-identityʳ (suc Q)))))
  sq : (AAtw g f₀ a 0 ℤ.- + suc Q) ℤ.* (AAtw g f₀ a 0 ℤ.- + suc Q) ≡ X ℤ.* X
  sq = trans (cong (λ z → z ℤ.* z) tw) (unit-square (χ a) X (χ-square-one a a≢0))
