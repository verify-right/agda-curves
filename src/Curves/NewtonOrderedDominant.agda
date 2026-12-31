{-# OPTIONS --safe --without-K #-}
-- The dominant-term estimate of Lemma 1.5.1 over an ordered field F
-- (Curves.NewtonOrderedField).  Generic form of Curves.NewtonDominant.
--
-- Let ‖·‖ be a seminorm (Curves.NewtonOrderedBound) that is supermultiplicative,
-- ‖a‖‖b‖ ≤ ‖ab‖, with 1 ≤ ‖1‖.  For a list ys ++ ds with ‖y‖ ≤ ρ′ on ys, ‖d‖ = ρ on ds,
-- k = |ds| ≥ 1, ρ′ < ρ:
--   * e-bound:      ‖e_i(L)‖ ≤ C(|L|, i) ρ^i when every ‖x‖ ≤ ρ;
--   * top-lower:    ρ^k ≤ ‖e_k(ds)‖, since e_k(ds) is the product of ds;
--   * dom-split:    ‖e_k(ds)‖ ≤ ‖e_k(ys ++ ds)‖ + μ ρ^(k-1) ρ′,
--                   μ = tail |ys| k = C(|ys|+k, k) − 1 (tail-bin).
open import Curves.NewtonOrderedField
module Curves.NewtonOrderedDominant (F : OrderedField) where

open OrderedField F
open Lemmas F
open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Properties using (length-++; map-++; length-map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Ring.IntegerSolver commutativeRing using (solve; con; _:=_; _:+_; _:*_; :-_)
open import Curves.NewtonIdentities commutativeRing using (pw; e; p; nat)
open import Curves.NewtonOrderedSeries F
open import Curves.NewtonOrderedBound F using (Seminorm)
open import Curves.NewtonOrderedThreshold F using (qpw-nonneg)

private
  all-map : ∀ {a b} {A : Set a} {P Q : A → Set b} {xs} → (∀ {x} → P x → Q x) → All P xs → All Q xs
  all-map f [] = []
  all-map f (px ∷ pxs) = f px ∷ all-map f pxs

  all-++ : ∀ {a b} {A : Set a} {P : A → Set b} {xs ys} → All P xs → All P ys → All P (xs ++ ys)
  all-++ [] qs = qs
  all-++ (px ∷ ps) qs = px ∷ all-++ ps qs

  all-mapL : ∀ {a b} {A : Set a} {P : A → Set b} {Q : A → Set b} (f : A → A) {xs} →
    (∀ {x} → P x → Q (f x)) → All P xs → All Q (map f xs)
  all-mapL f g [] = []
  all-mapL f g (px ∷ ps) = g px ∷ all-mapL f g ps

-- Binomial coefficients by Pascal's rule, matching the recursion of e.
bin : ℕ → ℕ → Carrier
bin n zero = 1#
bin zero (suc k) = 0#
bin (suc n) (suc k) = bin n (suc k) + bin n k

bin-nonneg : ∀ n k → 0# ≤ bin n k
bin-nonneg n zero = 0≤1
bin-nonneg zero (suc k) = ≤-refl
bin-nonneg (suc n) (suc k) = ≤-trans (≤-reflexive (sym (+-identityʳ 0#)))
  (+-mono-≤ (bin-nonneg n (suc k)) (bin-nonneg n k))

bin-above : ∀ n t → bin n (suc t N.+ n) ≡ 0#
bin-above zero t = refl
bin-above (suc n) t = trans (cong₂ _+_ (trans (cong (λ m → bin n (suc m)) (NP.+-suc t n)) (bin-above n (suc t)))
  (trans (cong (bin n) (NP.+-suc t n)) (bin-above n t))) (+-identityˡ 0#)

bin-diag : ∀ n → bin n n ≡ 1#
bin-diag zero = refl
bin-diag (suc n) = trans (cong₂ _+_ (bin-above n 0) (bin-diag n)) (+-identityˡ 1#)

-- tail m k = μ = C(m + k, k) − 1, built along the m elements of ys.
tail : ℕ → ℕ → Carrier
tail zero k = 0#
tail (suc m) zero = 0#
tail (suc m) (suc j) = tail m (suc j) + bin (m N.+ suc j) j

tail-bin : ∀ m j → tail m (suc j) + 1# ≡ bin (m N.+ suc j) (suc j)
tail-bin zero j = trans (+-identityˡ 1#) (sym (bin-diag (suc j)))
tail-bin (suc m) j = trans (solve 3 (λ t b o → (t :+ b) :+ o := (t :+ o) :+ b) refl (tail m (suc j)) (bin (m N.+ suc j) j) 1#)
  (cong (_+ bin (m N.+ suc j) j) (tail-bin m j))

tail-nonneg : ∀ m k → 0# ≤ tail m k
tail-nonneg zero k = ≤-refl
tail-nonneg (suc m) zero = ≤-refl
tail-nonneg (suc m) (suc j) = ≤-trans (≤-reflexive (sym (+-identityʳ 0#)))
  (+-mono-≤ (tail-nonneg m (suc j)) (bin-nonneg _ j))

-- e_i vanishes above the length of the list.
e-high : ∀ L t → e L (suc t N.+ length L) ≡ 0#
e-high [] t = refl
e-high (x ∷ xs) t = trans (cong₂ _+_ A (trans (cong (x *_) B) (zeroʳ x))) (+-identityʳ 0#)
  where
  A = trans (cong (λ m → e xs (suc m)) (NP.+-suc t (length xs))) (e-high xs (suc t))
  B = trans (cong (e xs) (NP.+-suc t (length xs))) (e-high xs t)

-- Powers of sums and of products.
pw-+ : ∀ x a b → pw x (a N.+ b) ≡ pw x a * pw x b
pw-+ x zero b = sym (*-identityˡ (pw x b))
pw-+ x (suc a) b = trans (cong (x *_) (pw-+ x a b)) (sym (*-assoc x (pw x a) (pw x b)))

pw-* : ∀ x a b → pw (pw x a) b ≡ pw x (a N.* b)
pw-* x a zero = cong (pw x) (sym (NP.*-zeroʳ a))
pw-* x a (suc b) = trans (cong (pw x a *_) (pw-* x a b))
  (trans (sym (pw-+ x a (a N.* b))) (cong (pw x) (sym (NP.*-suc a b))))

-- Power sums of r-th powers: p_i(x^r) = p_(r i)(x).
p-map-pw : ∀ L r i → p (map (λ x → pw x r) L) i ≡ p L (r N.* i)
p-map-pw [] r i = refl
p-map-pw (x ∷ L) r i = cong₂ _+_ (pw-* x r i) (p-map-pw L r i)

nat-two : nat 2 ≡ 1# + 1#
nat-two = cong (λ t → 1# + t) (+-identityʳ 1#)

module _ (Nm : Seminorm) where
  open Seminorm Nm

  zero-norm : ‖ 0# ‖ ≤ 0#
  zero-norm = ≤-trans (≤-reflexive (solve 1 (λ c → c :=  (c :+ c) :+ (:- c)) refl c₀))
    (≤-trans (+-mono-≤ two-le ≤-refl) (≤-reflexive (-‿inverseʳ c₀)))
    where
    c₀ = ‖ 0# ‖
    -- c₀ + c₀ ≤ c₀, since 2 c₀ ≤ ‖2·0‖ = c₀
    two-le : c₀ + c₀ ≤ c₀
    two-le = ≤-trans (≤-reflexive (trans (solve 1 (λ c → c :+ c := (con (+ 1) :+ con (+ 1)) :* c) refl c₀)
        (sym (cong (_* c₀) nat-two))))
      (≤-trans (nat-mul 2 0#) (‖‖-cong (zeroʳ _)))

  rev-triangle : ∀ a b → ‖ a ‖ ≤ ‖ a + b ‖ + ‖ b ‖
  rev-triangle a b = ≤-trans (‖‖-cong (solve 2 (λ a b → a :=  (a :+ b) :+ (:- b)) refl a b))
    (≤-trans (triangle (a + b) (- b)) (+-mono-≤ ≤-refl (neg b)))

  e-bound : ∀ {ρ} → 0# ≤ ρ → ∀ L → All (λ x → ‖ x ‖ ≤ ρ) L → ∀ i → ‖ e L i ‖ ≤ bin (length L) i * qpw ρ i
  e-bound 0≤ρ [] [] zero = ≤-trans one (≤-reflexive (sym (*-identityˡ 1#)))
  e-bound {ρ} 0≤ρ [] [] (suc i) = ≤-trans zero-norm (≤-reflexive (sym (zeroˡ (qpw ρ (suc i)))))
  e-bound 0≤ρ (x ∷ xs) hx zero = ≤-trans one (≤-reflexive (sym (*-identityˡ 1#)))
  e-bound {ρ} 0≤ρ (x ∷ xs) (hx ∷ hxs) (suc i) =
    ≤-trans (triangle (e xs (suc i)) (x * e xs i))
      (≤-trans (+-mono-≤ (e-bound 0≤ρ xs hxs (suc i))
        (≤-trans (submult x (e xs i)) (mul-mono (nonneg x) (mul⁺ (bin-nonneg _ i) (qpw-nonneg 0≤ρ i)) hx (e-bound 0≤ρ xs hxs i))))
        (≤-reflexive (solve 4 (λ a b r P → a :* (r :* P) :+ r :* (b :* P) := (a :+ b) :* (r :* P))
          refl (bin (length xs) (suc i)) (bin (length xs) i) ρ (qpw ρ i))))

  pw-upper : ∀ {β x} → 0# ≤ β → ‖ x ‖ ≤ β → ∀ n → ‖ pw x n ‖ ≤ qpw β n
  pw-upper 0≤β hx zero = one
  pw-upper {β} {x} 0≤β hx (suc n) = ≤-trans (submult x (pw x n))
    (mul-mono (nonneg x) (qpw-nonneg 0≤β n) hx (pw-upper 0≤β hx n))

  -- Lower bounds need supermultiplicativity.
  module _ (supermult : ∀ a b → ‖ a ‖ * ‖ b ‖ ≤ ‖ a * b ‖) (one-lower : 1# ≤ ‖ 1# ‖) where

    pw-lower : ∀ {β x} → 0# ≤ β → β ≤ ‖ x ‖ → ∀ n → qpw β n ≤ ‖ pw x n ‖
    pw-lower 0≤β hx zero = one-lower
    pw-lower {β} {x} 0≤β hx (suc n) = ≤-trans (mul-mono 0≤β (nonneg (pw x n)) hx (pw-lower 0≤β hx n))
      (supermult x (pw x n))

    -- e_|ds|(ds) is the product of ds.
    top-lower : ∀ {ρ} → 0# ≤ ρ → ∀ ds → All (λ d → ρ ≤ ‖ d ‖) ds → qpw ρ (length ds) ≤ ‖ e ds (length ds) ‖
    top-lower 0≤ρ [] [] = one-lower
    top-lower {ρ} 0≤ρ (d ∷ ds) (hd ∷ hds) =
      ≤-trans (mul-mono 0≤ρ (nonneg (e ds (length ds))) hd (top-lower 0≤ρ ds hds))
        (≤-trans (supermult d (e ds (length ds)))
          (‖‖-cong (sym (trans (cong (_+ d * e ds (length ds)) (e-high ds 0)) (+-identityˡ _)))))

  -- One dominant term and μ others.
  dom-split : ∀ {ρ ρ′} → 0# ≤ ρ′ → ρ′ ≤ ρ → ∀ d ds → All (λ x → ‖ x ‖ ≤ ρ) (d ∷ ds) →
    ∀ ys → All (λ y → ‖ y ‖ ≤ ρ′) ys →
    ‖ e (d ∷ ds) (suc (length ds)) ‖ ≤
      ‖ e (ys ++ d ∷ ds) (suc (length ds)) ‖ + tail (length ys) (suc (length ds)) * (qpw ρ (length ds) * ρ′)
  dom-split {ρ} {ρ′} 0≤ρ′ ρ′≤ρ d ds hds [] [] =
    ≤-reflexive (sym (trans (cong (λ t → ‖ e (d ∷ ds) (suc (length ds)) ‖ + t) (zeroˡ _)) (+-identityʳ _)))
  dom-split {ρ} {ρ′} 0≤ρ′ ρ′≤ρ d ds hds (y ∷ zs) (hy ∷ hzs) =
    ≤-trans (dom-split 0≤ρ′ ρ′≤ρ d ds hds zs hzs)
      (≤-trans (+-mono-≤ (rev-triangle (E k) (y * E j)) ≤-refl)
        (≤-trans (+-mono-≤ (+-mono-≤ ≤-refl yE) ≤-refl)
          (≤-reflexive (solve 4 (λ a b t T → (a :+ b :* T) :+ t :* T := a :+ (t :+ b) :* T)
            refl (‖ E k + y * E j ‖) β τ T))))
    where
    j = length ds
    k = suc j
    D = d ∷ ds
    E = e (zs ++ D)
    m = length zs
    τ = tail m k
    β = bin (m N.+ k) j
    T = qpw ρ j * ρ′
    0≤ρ : 0# ≤ ρ
    0≤ρ = ≤-trans 0≤ρ′ ρ′≤ρ
    yE : ‖ y * E j ‖ ≤ β * T
    yE = ≤-trans (submult y (E j))
      (≤-trans (mul-mono (nonneg y) (mul⁺ (bin-nonneg _ j) (qpw-nonneg 0≤ρ j)) hy
        (e-bound 0≤ρ (zs ++ D) (all-++ (all-map (λ h → ≤-trans h ρ′≤ρ) hzs) hds) j))
        (≤-reflexive (trans (cong (λ n → ρ′ * (bin n j * qpw ρ j)) (length-++ zs))
          (solve 3 (λ r b P → r :* (b :* P) := b :* (P :* r)) refl ρ′ β (qpw ρ j)))))

