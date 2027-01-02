{-# OPTIONS --safe --without-K #-}
-- The exponential of a formal power series without constant term, as a coefficient sequence.
--
-- Let a₀, a₁, … be elements of a commutative ring R and A(T) = Σ_{r≥1} a_{r−1} Tʳ. A sequence z satisfies `IsExp a z` if
--     z₀ = 1   and   (n+1)·z_{n+1} = Σ_{i≤n} aᵢ·z_{n−i},
-- that is, Z(0) = 1 and T·Z′ = A·Z for Z = Σ zₙTⁿ.
--   `isExp-unique`:  if multiplication by each n+1 is injective on R, there is at most one such z.
-- Assume now that each n+1 is invertible in R (`recip n` is its inverse), for example R = ℚ.
--   `expSeries`, `expSeries-isExp`:  the sequence computed by the recursion satisfies `IsExp`;
--   `expSeries-powers`:  for n ≤ M, zₙ is the coefficient of Tⁿ in Σ_{k≤M} Fᵏ/k!, where F = Σ_{1≤r≤M} (a_{r−1}/r)·Tʳ.
-- So expSeries a is exp(Σ_{r≥1} a_{r−1} Tʳ/r). Proof of the last item: with eₖ = Fᵏ/k!, the product rule gives
-- T·e′ₖ₊₁ = eₖ·(T·F′). The partial sum thus satisfies the same equation up to e_M·(T·F′), which has order > M.
-- Reference: R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., 2012, §1.1 (formal power series),
--   https://math.mit.edu/~rstan/ec/ec1.pdf.
open import Algebra.Bundles using (CommutativeRing)
module Curves.FormalExponential {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Monoid.Mult +-monoid using (×-congʳ) renaming (_×_ to _·ℕ_)
open import Algebra.Properties.Semiring.Mult semiring using (×-assoc-*; ×-comm-*)
open import Polynomial.ListRing R using (Poly; coeff; const; _+ₚ_; _*ₚ_; hd; tl; coeffs; at; _≈ₚ_; split; shift-*; coeff-·)
  renaming (_·_ to _·ₚ_)
import Polynomial.ListRing R as L
open import Polynomial.ListTruncated R using (_≈[_]_; agree; low; lift; *-cong′; truncated)
open import Polynomial.BoundedSum R using (sumN; sumN-head)
open import Polynomial.PowerSumRecursion R using (Series; θ; coeff-θ; θ-+; θ-*; θ-·)
open import Polynomial.LogDerivative R using (series; coeff-series; module Truncation)
open import Polynomial.LogDerivativeSeries R using (shiftS; logD-series)

-- Z(0) = 1 and T·Z′ = (Σ_{r≥1} a_{r−1}Tʳ)·Z.
IsExp : Series → Series → Set ℓ
IsExp a z = z 0 ≈ 1# × (∀ n → suc n ·ℕ z (suc n) ≈ sumN (suc n) (λ i → a i * z (n ∸ i)))

-- a_{r−1} in degree r ≥ 1.
up : Series → Series
up a zero = 0#
up a (suc r) = a r

-- `IsExp` on the series truncated after degree M.
isExp-logD : ∀ M {a z} → IsExp a z → Truncation.LogD (suc M) (series (suc M) z) (series (suc M) (shiftS (up a)))
isExp-logD M {a} {z} (_ , rec) = logD-series M z (up a) (λ m _ → rec m)

module TorsionFree (torsion-free : ∀ n x y → suc n ·ℕ x ≈ suc n ·ℕ y → x ≈ y) where

  isExp-unique : ∀ {a y z} → IsExp a y → IsExp a z → ∀ n → y n ≈ z n
  isExp-unique {a} {y} {z} ey ez n =
    trans (sym (coeff-series (suc n) y n NP.≤-refl)) (trans (low same n NP.≤-refl) (coeff-series (suc n) z n NP.≤-refl))
    where
    same : series (suc n) y ≈[ suc n ] series (suc n) z
    same = Truncation.logD-determines (suc n) torsion-free {series (suc n) y} {series (suc n) z} {series (suc n) (shiftS (up a))}
      refl (isExp-logD n {a} {y} ey) (isExp-logD n {a} {z} ez)
      (trans (proj₁ ey) (sym (proj₁ ez)))

module Reciprocals (recip : ℕ → Carrier) (recip-inverse : ∀ n → suc n ·ℕ recip n ≈ 1#) where

  private
    cancel : ∀ n x → suc n ·ℕ (recip n * x) ≈ x
    cancel n x = trans (sym (×-assoc-* (suc n) (recip n) x)) (trans (*-congʳ (recip-inverse n)) (*-identityˡ x))

    cancel′ : ∀ n x → recip n * (suc n ·ℕ x) ≈ x
    cancel′ n x = trans (×-comm-* (suc n) (recip n) x) (cancel n x)

  torsion-free : ∀ n x y → suc n ·ℕ x ≈ suc n ·ℕ y → x ≈ y
  torsion-free n x y e = trans (sym (cancel′ n x)) (trans (*-congˡ e) (cancel′ n y))

  open TorsionFree torsion-free public

  ----------------------------------------------------------------------
  -- The recursion. history a n = zₙ ∷ zₙ₋₁ ∷ … ∷ z₀.

  private
    convolve : Series → List Carrier → Carrier
    convolve a [] = 0#
    convolve a (x ∷ h) = a 0 * x + convolve (λ i → a (suc i)) h

    history : Series → ℕ → List Carrier
    history a zero = 1# ∷ []
    history a (suc n) = recip n * convolve a (history a n) ∷ history a n

  expSeries : Series → Series
  expSeries a n = hd (history a n)

  private
    convolve-sum : ∀ a b n → convolve b (history a n) ≈ sumN (suc n) (λ i → b i * expSeries a (n ∸ i))
    convolve-sum a b zero = sym (sumN-head 0 (λ i → b i * expSeries a (0 ∸ i)))
    convolve-sum a b (suc n) = trans (+-congˡ (convolve-sum a (λ i → b (suc i)) n))
      (sym (sumN-head (suc n) (λ i → b i * expSeries a (suc n ∸ i))))

  expSeries-isExp : ∀ a → IsExp a (expSeries a)
  expSeries-isExp a = refl , λ n → trans (cancel n (convolve a (history a n))) (convolve-sum a a n)

  ----------------------------------------------------------------------
  -- Comparison with Σ Fᵏ/k!.

  -- F = Σ_{1≤r≤M} (a_{r−1}/r)·Tʳ.
  exponent : ℕ → Series → Poly
  exponent M a = series (suc M) (up (λ r → recip r * a r))

  -- Fᵏ/k!.
  dividedPower : Poly → ℕ → Poly
  dividedPower f zero = const 1#
  dividedPower f (suc k) = recip k ·ₚ (f *ₚ dividedPower f k)

  -- Σ_{k≤K} Fᵏ/k!.
  expSum : Poly → ℕ → Poly
  expSum f zero = const 1#
  expSum f (suc k) = expSum f k +ₚ dividedPower f (suc k)

  private
    module P = CommutativeRing L.polyRing

    θ-one : θ (const 1#) ≈ₚ []
    θ-one = coeffs λ { zero → refl ; (suc n) → refl }

    -- T·e′ₖ₊₁ = eₖ·(T·F′).
    θ-divided : ∀ f k → θ (dividedPower f (suc k)) ≈ₚ dividedPower f k *ₚ θ f
    θ-divided f k = P.trans (θ-· (recip k) (f *ₚ e k)) (coeffs λ n →
      trans (coeff-· (recip k) (θ (f *ₚ e k)) n) (trans (*-congˡ (product k n)) (cancel′ k _)))
      where
      e = dividedPower f
      -- T·(F·eₖ)′ = (k+1)·eₖ·(T·F′).
      product : ∀ k n → coeff (θ (f *ₚ e k)) n ≈ suc k ·ℕ coeff (e k *ₚ θ f) n
      product k n = trans (at (θ-* f (e k)) n) (trans (L.coeff-+ (θ f *ₚ e k) (f *ₚ θ (e k)) n)
        (+-cong (at (P.*-comm (θ f) (e k)) n) (rest k)))
        where
        rest : ∀ k → coeff (f *ₚ θ (e k)) n ≈ k ·ℕ coeff (e k *ₚ θ f) n
        rest zero = at (P.trans (P.*-congˡ {f} θ-one) (P.zeroʳ f)) n
        rest (suc j) = trans (at step n) (trans (sym (cancel j _)) (×-congʳ (suc j)
          (sym (trans (at (L.·-* (recip j) (f *ₚ e j) (θ f)) n) (coeff-· (recip j) ((f *ₚ e j) *ₚ θ f) n)))))
          where
          step : f *ₚ θ (e (suc j)) ≈ₚ (f *ₚ e j) *ₚ θ f
          step = P.trans (P.*-congˡ {f} (θ-divided f j)) (P.sym (P.*-assoc f (e j) (θ f)))

    θ-expSum : ∀ f k → θ (expSum f k) +ₚ dividedPower f k *ₚ θ f ≈ₚ expSum f k *ₚ θ f
    θ-expSum f zero = P.trans (P.+-congʳ {const 1# *ₚ θ f} θ-one) (P.+-identityˡ _)
    θ-expSum f (suc k) = P.trans (P.+-congʳ (P.trans (θ-+ (expSum f k) (e (suc k))) (P.+-congˡ (θ-divided f k))))
      (P.trans (P.+-congʳ (θ-expSum f k)) (P.sym (P.distribʳ (θ f) (expSum f k) (e (suc k)))))
      where e = dividedPower f

    -- A factor without constant term raises the order.
    raise : ∀ k p q → hd p ≈ 0# → q ≈[ k ] [] → p *ₚ q ≈[ suc k ] []
    raise k p q p0 q0 = agree λ i i≤k → trans (at (P.trans (P.*-congʳ {q} shape) (shift-* (tl p) q)) i) (tail i i≤k)
      where
      shape : p ≈ₚ 0# ∷ tl p
      shape = P.trans (split p) (coeffs λ { zero → p0 ; (suc n) → refl })
      tail : ∀ i → i < suc k → coeff (0# ∷ tl p *ₚ q) i ≈ 0#
      tail zero _ = refl
      tail (suc i) (s≤s i<k) = trans (low (*-cong′ k {tl p} {tl p} {q} {[]} (agree λ _ _ → refl) q0) i i<k)
        (at (P.zeroʳ (tl p)) i)

    divided-order : ∀ f → hd f ≈ 0# → ∀ k → dividedPower f k ≈[ k ] []
    divided-order f f0 zero = agree λ _ ()
    divided-order f f0 (suc k) = agree λ i i≤k → trans (coeff-· (recip k) (f *ₚ dividedPower f k) i)
      (trans (*-congˡ (low (raise k f (dividedPower f k) f0 (divided-order f f0 k)) i i≤k)) (zeroʳ _))

    expSum-constant : ∀ f → hd f ≈ 0# → ∀ k → coeff (expSum f k) 0 ≈ 1#
    expSum-constant f f0 zero = refl
    expSum-constant f f0 (suc k) = trans (L.coeff-+ (expSum f k) (dividedPower f (suc k)) 0)
      (trans (+-cong (expSum-constant f f0 k) (low (divided-order f f0 (suc k)) 0 (s≤s z≤n))) (+-identityʳ 1#))

  expSeries-powers : ∀ a M n → n ≤ M → expSeries a n ≈ coeff (expSum (exponent M a) M) n
  expSeries-powers a M n n≤M = trans (sym (coeff-series (suc M) (expSeries a) n (s≤s n≤M))) (low same n (s≤s n≤M))
    where
    f = exponent M a
    A = series (suc M) (shiftS (up a))
    open Truncation (suc M) using (LogD; logD-determines)
    module T = CommutativeRing (truncated (suc M))

    θf : θ f ≈[ suc M ] A
    θf = agree λ i i≤M → trans (coeff-θ f i) (trans (×-congʳ i (coeff-series (suc M) (up (λ r → recip r * a r)) i i≤M))
      (trans (value i) (sym (coeff-series (suc M) (shiftS (up a)) i i≤M))))
      where
      value : ∀ i → i ·ℕ up (λ r → recip r * a r) i ≈ shiftS (up a) i
      value zero = refl
      value (suc r) = cancel r (a r)

    rest : dividedPower f M *ₚ θ f ≈[ suc M ] []
    rest = T.trans (lift (P.*-comm (dividedPower f M) (θ f))) (raise M (θ f) (dividedPower f M) refl (divided-order f refl M))

    logD-sum : LogD (expSum f M) A
    logD-sum = T.trans (T.sym (T.trans (T.+-congˡ {θ (expSum f M)} rest) (T.+-identityʳ _)))
      (T.trans (lift (θ-expSum f M)) (T.*-congˡ {expSum f M} θf))

    same : series (suc M) (expSeries a) ≈[ suc M ] expSum f M
    same = logD-determines torsion-free {series (suc M) (expSeries a)} {expSum f M} {A}
      refl (isExp-logD M {a} {expSeries a} (expSeries-isExp a)) logD-sum
      (sym (expSum-constant f refl M))
