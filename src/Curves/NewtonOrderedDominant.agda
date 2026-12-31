{-# OPTIONS --safe --without-K #-}
-- The dominant-term estimate of Lemma 1.5.1 over an ordered field F
-- (Curves.NewtonOrderedField).  Curves.NewtonDominant is the instance at F = ℚ.
--
-- Let ‖·‖ be a seminorm (Curves.NewtonOrderedBound) that is supermultiplicative,
-- ‖a‖‖b‖ ≤ ‖ab‖, with 1 ≤ ‖1‖.  For a list ys ++ ds with ‖y‖ ≤ ρ′ on ys, ‖d‖ = ρ on ds,
-- k = |ds| ≥ 1, ρ′ < ρ:
--   * e-bound:      ‖e_i(L)‖ ≤ C(|L|, i) ρ^i when every ‖x‖ ≤ ρ;
--   * top-lower:    ρ^k ≤ ‖e_k(ds)‖, since e_k(ds) is the product of ds;
--   * dom-split:    ‖e_k(ds)‖ ≤ ‖e_k(ys ++ ds)‖ + μ ρ^(k-1) ρ′,
--                   μ = tail |ys| k = C(|ys|+k, k) − 1 (tail-bin).
open import Algebra.Bundles using (CommutativeRing)
open import Curves.NewtonOrderedField
module Curves.NewtonOrderedDominant (F : OrderedField) {c ℓ} (R : CommutativeRing c ℓ) where

open OrderedField F
open Lemmas F
open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; _++_; length; map)

open import Data.List.Properties using (length-++; map-++; length-map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Ring.IntegerSolver commutativeRing using (solve; con; _:=_; _:+_; _:*_; :-_)
open import Curves.NewtonIdentities commutativeRing using (nat)
open import Curves.NewtonIdentities R using (pw; e; p)
import Ring.IntegerSolver R as RS
open CommutativeRing R using () renaming
  (Carrier to A; _≈_ to _≈_; _+_ to _+ᴿ_; _*_ to _*ᴿ_; -_ to -ᴿ_; 0# to 0ᴿ; 1# to 1ᴿ;
   refl to ≈refl; sym to ≈sym; trans to ≈trans; +-cong to +ᴿ-cong; *-cong to *ᴿ-cong;
   +-identityˡ to +ᴿ-identityˡ; +-identityʳ to +ᴿ-identityʳ; zeroʳ to zeroᴿʳ)
open import Curves.NewtonOrderedSeries F
open import Curves.NewtonOrderedBound F R using (Seminorm)
open import Curves.NewtonOrderedThreshold F
  using (qpw-nonneg; qpw-mono; qpw-strict; diff-pos; Archimedean; threshold; threshold-ok; power-gap)
open import Curves.NewtonOrderedCircle F R using (circle-contradiction)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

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
e-high : ∀ L t → e L (suc t N.+ length L) ≈ 0ᴿ
e-high [] t = ≈refl
e-high (x ∷ xs) t = ≈trans (+ᴿ-cong high (≈trans (*ᴿ-cong ≈refl low) (zeroᴿʳ x))) (+ᴿ-identityʳ 0ᴿ)
  where
  high = ≈trans (CommutativeRing.reflexive R (cong (λ m → e xs (suc m)) (NP.+-suc t (length xs)))) (e-high xs (suc t))
  low = ≈trans (CommutativeRing.reflexive R (cong (e xs) (NP.+-suc t (length xs)))) (e-high xs t)

-- Powers of sums and of products.
pw-+ : ∀ x a b → pw x (a N.+ b) ≈ pw x a *ᴿ pw x b
pw-+ x zero b = ≈sym (CommutativeRing.*-identityˡ R (pw x b))
pw-+ x (suc a) b = ≈trans (*ᴿ-cong ≈refl (pw-+ x a b)) (≈sym (CommutativeRing.*-assoc R x (pw x a) (pw x b)))

pw-* : ∀ x a b → pw (pw x a) b ≈ pw x (a N.* b)
pw-* x a zero = CommutativeRing.reflexive R (cong (pw x) (sym (NP.*-zeroʳ a)))
pw-* x a (suc b) = ≈trans (*ᴿ-cong ≈refl (pw-* x a b))
  (≈trans (≈sym (pw-+ x a (a N.* b))) (CommutativeRing.reflexive R (cong (pw x) (sym (NP.*-suc a b)))))

-- Power sums of r-th powers: p_i(x^r) = p_(r i)(x).
p-map-pw : ∀ L r i → p (map (λ x → pw x r) L) i ≈ p L (r N.* i)
p-map-pw [] r i = ≈refl
p-map-pw (x ∷ L) r i = +ᴿ-cong (pw-* x r i) (p-map-pw L r i)

nat-two : nat 2 ≡ 1# + 1#
nat-two = cong (λ t → 1# + t) (+-identityʳ 1#)

module _ (Nm : Seminorm) where
  open Seminorm Nm

  zero-norm : ‖ 0ᴿ ‖ ≤ 0#
  zero-norm = ≤-trans (≤-reflexive (solve 1 (λ c → c :=  (c :+ c) :+ (:- c)) refl c₀))
    (≤-trans (+-mono-≤ two-le ≤-refl) (≤-reflexive (-‿inverseʳ c₀)))
    where
    c₀ = ‖ 0ᴿ ‖
    -- c₀ + c₀ ≤ c₀, since 2 c₀ ≤ ‖2·0‖ = c₀
    two-le : c₀ + c₀ ≤ c₀
    two-le = ≤-trans (≤-reflexive (trans (solve 1 (λ c → c :+ c := (con (+ 1) :+ con (+ 1)) :* c) refl c₀)
        (sym (cong (_* c₀) nat-two))))
      (≤-trans (nat-mul 2 0ᴿ) (‖‖-cong (zeroᴿʳ _)))

  rev-triangle : ∀ a b → ‖ a ‖ ≤ ‖ a +ᴿ b ‖ + ‖ b ‖
  rev-triangle a b = ≤-trans (‖‖-cong (RS.solve 2 (λ a b → a RS.:= (a RS.:+ b) RS.:+ (RS.:- b)) ≈refl a b))
    (≤-trans (triangle (a +ᴿ b) (-ᴿ b)) (+-mono-≤ ≤-refl (neg b)))

  e-bound : ∀ {ρ} → 0# ≤ ρ → ∀ L → All (λ x → ‖ x ‖ ≤ ρ) L → ∀ i → ‖ e L i ‖ ≤ bin (length L) i * qpw ρ i
  e-bound 0≤ρ [] [] zero = ≤-trans one (≤-reflexive (sym (*-identityˡ 1#)))
  e-bound {ρ} 0≤ρ [] [] (suc i) = ≤-trans zero-norm (≤-reflexive (sym (zeroˡ (qpw ρ (suc i)))))
  e-bound 0≤ρ (x ∷ xs) hx zero = ≤-trans one (≤-reflexive (sym (*-identityˡ 1#)))
  e-bound {ρ} 0≤ρ (x ∷ xs) (hx ∷ hxs) (suc i) =
    ≤-trans (triangle (e xs (suc i)) (x *ᴿ e xs i))
      (≤-trans (+-mono-≤ (e-bound 0≤ρ xs hxs (suc i))
        (≤-trans (submult x (e xs i)) (mul-mono (nonneg x) (mul⁺ (bin-nonneg _ i) (qpw-nonneg 0≤ρ i)) hx (e-bound 0≤ρ xs hxs i))))
        (≤-reflexive (solve 4 (λ a b r P → a :* (r :* P) :+ r :* (b :* P) := (a :+ b) :* (r :* P))
          refl (bin (length xs) (suc i)) (bin (length xs) i) ρ (qpw ρ i))))

  pw-upper : ∀ {β x} → 0# ≤ β → ‖ x ‖ ≤ β → ∀ n → ‖ pw x n ‖ ≤ qpw β n
  pw-upper 0≤β hx zero = one
  pw-upper {β} {x} 0≤β hx (suc n) = ≤-trans (submult x (pw x n))
    (mul-mono (nonneg x) (qpw-nonneg 0≤β n) hx (pw-upper 0≤β hx n))

  -- Lower bounds need supermultiplicativity.
  module _ (supermult : ∀ a b → ‖ a ‖ * ‖ b ‖ ≤ ‖ a *ᴿ b ‖) (one-lower : 1# ≤ ‖ 1ᴿ ‖) where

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
          (‖‖-cong (≈sym (≈trans (+ᴿ-cong (e-high ds 0) ≈refl) (+ᴿ-identityˡ _)))))

  -- One dominant term and μ others.
  dom-split : ∀ {ρ ρ′} → 0# ≤ ρ′ → ρ′ ≤ ρ → ∀ d ds → All (λ x → ‖ x ‖ ≤ ρ) (d ∷ ds) →
    ∀ ys → All (λ y → ‖ y ‖ ≤ ρ′) ys →
    ‖ e (d ∷ ds) (suc (length ds)) ‖ ≤
      ‖ e (ys ++ d ∷ ds) (suc (length ds)) ‖ + tail (length ys) (suc (length ds)) * (qpw ρ (length ds) * ρ′)
  dom-split {ρ} {ρ′} 0≤ρ′ ρ′≤ρ d ds hds [] [] =
    ≤-reflexive (sym (trans (cong (λ t → ‖ e (d ∷ ds) (suc (length ds)) ‖ + t) (zeroˡ _)) (+-identityʳ _)))
  dom-split {ρ} {ρ′} 0≤ρ′ ρ′≤ρ d ds hds (y ∷ zs) (hy ∷ hzs) =
    ≤-trans (dom-split 0≤ρ′ ρ′≤ρ d ds hds zs hzs)
      (≤-trans (+-mono-≤ (rev-triangle (E k) (y *ᴿ E j)) ≤-refl)
        (≤-trans (+-mono-≤ (+-mono-≤ ≤-refl yE) ≤-refl)
          (≤-reflexive (solve 4 (λ a b t T → (a :+ b :* T) :+ t :* T := a :+ (t :+ b) :* T)
            refl (‖ E k +ᴿ y *ᴿ E j ‖) β τ T))))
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
    yE : ‖ y *ᴿ E j ‖ ≤ β * T
    yE = ≤-trans (submult y (E j))
      (≤-trans (mul-mono (nonneg y) (mul⁺ (bin-nonneg _ j) (qpw-nonneg 0≤ρ j)) hy
        (e-bound 0≤ρ (zs ++ D) (all-++ (all-map (λ h → ≤-trans h ρ′≤ρ) hzs) hds) j))
        (≤-reflexive (trans (cong (λ n → ρ′ * (bin n j * qpw ρ j)) (length-++ zs))
          (solve 3 (λ r b P → r :* (b :* P) := b :* (P :* r)) refl ρ′ β (qpw ρ j)))))

  module _ (supermult : ∀ a b → ‖ a ‖ * ‖ b ‖ ≤ ‖ a *ᴿ b ‖) (one-lower : 1# ≤ ‖ 1ᴿ ‖) (arch : Archimedean) where

    -- The Newton–Kronecker circle lemma: 0 ≤ B < ρ, 0 ≤ ρ′ < ρ and C bounds the power
    -- sums of ys ++ ds, with ‖d‖ = ρ on ds and ‖y‖ ≤ ρ′ on ys, is contradictory.
    -- The exponent is r = suc (N₂ + N₁) with N₁, N₂ explicit thresholds.
    circle-lemma : ∀ {B C ρ ρ′} → 0# ≤ B → 0# ≤ C → 0# ≤ ρ′ → ρ′ < ρ → B < ρ →
      ∀ ys d ds → All (λ y → ‖ y ‖ ≤ ρ′) ys → All (λ x → ‖ x ‖ ≡ ρ) (d ∷ ds) →
      (∀ m → ‖ p (ys ++ d ∷ ds) (suc m) ‖ ≤ C * qpw B (suc m)) → ⊥
    circle-lemma {B} {C} {ρ} {ρ′} 0≤B 0≤C 0≤ρ′ ρ′<ρ B<ρ ys d ds hys hds hp =
      circle-contradiction Nm {qpw B r} {qpw ρ r} {qpw ρ′ r} {C} {μ}
        (qpw-nonneg 0≤B r) 0≤C (qpw-nonneg 0≤ρ r) Lr j (qpw-nonneg (qpw-nonneg 0≤ρ r) j) hpr small lower gap
      where
      j = length ds
      k = suc j
      μ = tail (length ys) k
      0≤ρ : 0# ≤ ρ
      0≤ρ = ≤-trans 0≤ρ′ (proj₁ ρ′<ρ)
      Bk<ρk : qpw B k < qpw ρ k
      Bk<ρk = qpw-mono 0≤B (proj₁ B<ρ) k , qpw-strict 0≤B (proj₁ B<ρ) (proj₂ B<ρ) j
      g₁ : 0# < ρ + - ρ′
      g₁ = diff-pos ρ′<ρ
      g₂ : 0# < qpw ρ k + - qpw B k
      g₂ = diff-pos Bk<ρk
      δ₁≢0 : ρ + - ρ′ ≢ 0#
      δ₁≢0 e = proj₂ g₁ (sym e)
      δ₂≢0 : qpw ρ k + - qpw B k ≢ 0#
      δ₂≢0 e = proj₂ g₂ (sym e)
      K₁ = (1# + 1#) * μ
      K₂ = (1# + 1#) * M C k
      N₁ = threshold arch K₁ ρ′ (ρ + - ρ′) δ₁≢0
      N₂ = threshold arch K₂ (qpw B k) (qpw ρ k + - qpw B k) δ₂≢0
      n = N₂ N.+ N₁
      r = suc n
      f = λ x → pw x r
      L = ys ++ d ∷ ds
      Lr = map f L
      ysr = map f ys
      dsr = map f ds
      split : Lr ≡ ysr ++ f d ∷ dsr
      split = map-++ f ys (d ∷ ds)
      hpr : ∀ i → ‖ p Lr (suc i) ‖ ≤ C * qpw (qpw B r) (suc i)
      hpr i = ≤-trans (‖‖-cong (p-map-pw L r (suc i)))
        (≤-trans (hp (i N.+ n N.* suc i)) (≤-reflexive (cong (C *_) (sym (qpw-* B r (suc i))))))
      small : (1# + 1#) * (μ * qpw ρ′ r) ≤ qpw ρ r
      small = ≤-trans (≤-reflexive (sym (*-assoc (1# + 1#) μ (qpw ρ′ r))))
        (proj₁ (power-gap 0≤ρ′ (proj₁ ρ′<ρ) (proj₂ ρ′<ρ) n (threshold-ok arch K₁ ρ′ (ρ + - ρ′) (sub-nonneg (proj₁ ρ′<ρ)) δ₁≢0 N₂)))
      gap : (1# + 1#) * (M C k * qpw (qpw B r) k) < qpw (qpw ρ r) k
      gap = subst₂ _<_ (trans (cong (K₂ *_) (swap B)) (*-assoc (1# + 1#) (M C k) (qpw (qpw B r) k)))
        (swap ρ)
        (power-gap {K₂} {qpw B k} {qpw ρ k} (qpw-nonneg 0≤B k) (proj₁ Bk<ρk) (proj₂ Bk<ρk) n
          (subst (λ t → K₂ * qpw B k ≤ nat (suc t) * (qpw ρ k + - qpw B k)) (NP.+-comm N₁ N₂)
            (threshold-ok arch K₂ (qpw B k) (qpw ρ k + - qpw B k) (sub-nonneg (proj₁ Bk<ρk)) δ₂≢0 N₁)))
        where
        swap : ∀ X → qpw (qpw X k) r ≡ qpw (qpw X r) k
        swap X = trans (qpw-* X k r) (trans (cong (qpw X) (NP.*-comm k r)) (sym (qpw-* X r k)))
      hysr : All (λ y → ‖ y ‖ ≤ qpw ρ′ r) ysr
      hysr = all-mapL f (λ h → pw-upper 0≤ρ′ h r) hys
      up : All (λ x → ‖ x ‖ ≤ qpw ρ r) (f d ∷ dsr)
      up = all-mapL f (λ h → pw-upper 0≤ρ (≤-reflexive h) r) hds
      lo : All (λ x → qpw ρ r ≤ ‖ x ‖) (f d ∷ dsr)
      lo = all-mapL f (λ h → pw-lower supermult one-lower 0≤ρ (≤-reflexive (sym h)) r) hds
      lenD : length dsr ≡ j
      lenD = length-map f ds
      lower : qpw (qpw ρ r) k ≤ ‖ e Lr k ‖ + μ * (qpw (qpw ρ r) j * qpw ρ′ r)
      lower = ≤-trans (≤-reflexive (cong (λ t → qpw (qpw ρ r) (suc t)) (sym lenD)))
        (≤-trans (top-lower supermult one-lower (qpw-nonneg 0≤ρ r) (f d ∷ dsr) lo)
          (≤-trans (dom-split (qpw-nonneg 0≤ρ′ r) (qpw-mono 0≤ρ′ (proj₁ ρ′<ρ) r) (f d) dsr up ysr hysr)
            (≤-reflexive (trans (cong₂ (λ L′ t → ‖ e L′ (suc t) ‖ + tail (length ysr) (suc t) * (qpw (qpw ρ r) t * qpw ρ′ r))
                (sym split) lenD)
              (cong (λ m → ‖ e Lr k ‖ + tail m k * (qpw (qpw ρ r) j * qpw ρ′ r)) (length-map f ys))))))

