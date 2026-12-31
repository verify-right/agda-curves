{-# OPTIONS --safe --without-K #-}
-- The dominant-term estimate of Lemma 1.5.1 and the full lemma for a
-- ℚ-valued absolute value.
--
-- Let ‖·‖ be a seminorm (Curves.NewtonBound) that is also supermultiplicative,
-- ‖a‖‖b‖ ≤ ‖ab‖, with 1 ≤ ‖1‖; so ‖·‖ is multiplicative.  For a list ys ++ ds
-- with ‖y‖ ≤ ρ′ on ys, ‖d‖ = ρ on ds, k = |ds| ≥ 1, ρ′ < ρ:
--   * `e-bound`:     ‖e_i(L)‖ ≤ C(|L|, i) ρ^i  when every ‖x‖ ≤ ρ;
--   * `top-lower`:   ρ^k ≤ ‖e_k(ds)‖, since e_k(ds) is the product of ds;
--   * `dom-split`:   ‖e_k(ds)‖ ≤ ‖e_k(ys ++ ds)‖ + μ ρ^(k-1) ρ′,
--                    μ = `tail` |ys| k = C(|ys|+k, k) − 1 (`tail-bin`);
--   * `circle-lemma`: if moreover ‖p_m(ys ++ ds)‖ ≤ C B^m for all m ≥ 1 and
--                    0 ≤ B < ρ, then ⊥.  The exponent r is `circle-r`, explicit.
-- This is the proof in the RH report §1.5 with the real moduli replaced by the
-- values of a ℚ-valued absolute value; the exact equality ‖d‖ = ρ is used.
open import Algebra.Bundles using (CommutativeRing)
module Curves.NewtonDominant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#; +-cong; *-cong; +-identityˡ; +-identityʳ; zeroʳ; reflexive)
  renaming (refl to ≈refl; sym to ≈sym; trans to ≈trans)
open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Properties using (length-++; map-++; length-map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as QB using (ℚ; 0ℚ; 1ℚ)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_; -_ to -ℚ_)
open import Data.Rational.Properties as QP using (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
import Ring.IntegerSolver QP.+-*-commutativeRing as Q
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)
open QP.≤-Reasoning
open import Curves.NewtonSeries
open import Curves.NewtonThreshold
open import Curves.NewtonIdentities R using (pw; e; p)
open import Curves.NewtonBound R using (Seminorm)
open import Curves.NewtonCircle R using (circle-contradiction)

private
  mulˡ : ∀ {r p q} → 0ℚ ≤ℚ r → p ≤ℚ q → r *ℚ p ≤ℚ r *ℚ q
  mulˡ {r} 0≤r = QP.*-monoˡ-≤-nonNeg r {{QB.nonNegative 0≤r}}

  mulʳ : ∀ {r p q} → 0ℚ ≤ℚ r → p ≤ℚ q → p *ℚ r ≤ℚ q *ℚ r
  mulʳ {r} 0≤r = QP.*-monoʳ-≤-nonNeg r {{QB.nonNegative 0≤r}}

  mul-mono : ∀ {x y X Y} → 0ℚ ≤ℚ x → 0ℚ ≤ℚ Y → x ≤ℚ X → y ≤ℚ Y → x *ℚ y ≤ℚ X *ℚ Y
  mul-mono 0≤x 0≤Y x≤X y≤Y = ≤-trans (mulˡ 0≤x y≤Y) (mulʳ 0≤Y x≤X)

  mul-nonneg : ∀ {x y} → 0ℚ ≤ℚ x → 0ℚ ≤ℚ y → 0ℚ ≤ℚ x *ℚ y
  mul-nonneg {x} 0≤x 0≤y = ≤-trans (≤-reflexive (sym (QP.*-zeroʳ x))) (mulˡ 0≤x 0≤y)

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

-- Binomial coefficients in ℚ by Pascal's rule, matching the recursion of e.
bin : ℕ → ℕ → ℚ
bin n zero = 1ℚ
bin zero (suc k) = 0ℚ
bin (suc n) (suc k) = bin n (suc k) +ℚ bin n k

bin-nonneg : ∀ n k → 0ℚ ≤ℚ bin n k
bin-nonneg n zero = QP.nonNegative⁻¹ 1ℚ
bin-nonneg zero (suc k) = ≤-refl
bin-nonneg (suc n) (suc k) = ≤-trans (≤-reflexive (sym (QP.+-identityʳ 0ℚ))) (+-mono-≤ (bin-nonneg n (suc k)) (bin-nonneg n k))

bin-above : ∀ n t → bin n (suc t N.+ n) ≡ 0ℚ
bin-above zero t = refl
bin-above (suc n) t = trans (cong₂ _+ℚ_ (trans (cong (λ m → bin n (suc m)) (NP.+-suc t n)) (bin-above n (suc t)))
  (trans (cong (bin n) (NP.+-suc t n)) (bin-above n t))) (QP.+-identityˡ 0ℚ)

bin-diag : ∀ n → bin n n ≡ 1ℚ
bin-diag zero = refl
bin-diag (suc n) = trans (cong₂ _+ℚ_ (bin-above n 0) (bin-diag n)) (QP.+-identityˡ 1ℚ)

-- μ: the number of k-subsets of ys ++ ds other than ds, built along ys.
tail : ℕ → ℕ → ℚ
tail zero k = 0ℚ
tail (suc m) zero = 0ℚ
tail (suc m) (suc j) = tail m (suc j) +ℚ bin (m N.+ suc j) j

-- μ = C(m + k, k) − 1
tail-bin : ∀ m j → tail m (suc j) +ℚ 1ℚ ≡ bin (m N.+ suc j) (suc j)
tail-bin zero j = trans (QP.+-identityˡ 1ℚ) (sym (bin-diag (suc j)))
tail-bin (suc m) j = trans (Q.solve 3 (λ t b o → (t Q.:+ b) Q.:+ o Q.:= (t Q.:+ o) Q.:+ b) refl (tail m (suc j)) (bin (m N.+ suc j) j) 1ℚ)
  (cong (_+ℚ bin (m N.+ suc j) j) (tail-bin m j))

tail-nonneg : ∀ m k → 0ℚ ≤ℚ tail m k
tail-nonneg zero k = ≤-refl
tail-nonneg (suc m) zero = ≤-refl
tail-nonneg (suc m) (suc j) = ≤-trans (≤-reflexive (sym (QP.+-identityʳ 0ℚ))) (+-mono-≤ (tail-nonneg m (suc j)) (bin-nonneg _ j))

-- e_i vanishes above the length of the list.
e-high : ∀ L t → e L (suc t N.+ length L) ≈ 0#
e-high [] t = ≈refl
e-high (x ∷ xs) t = ≈trans (+-cong A (≈trans (*-cong ≈refl B) (zeroʳ x))) (+-identityʳ 0#)
  where
  A = ≈trans (reflexive (cong (λ m → e xs (suc m)) (NP.+-suc t (length xs)))) (e-high xs (suc t))
  B = ≈trans (reflexive (cong (e xs) (NP.+-suc t (length xs)))) (e-high xs t)

pw-+ : ∀ x a b → pw x (a N.+ b) ≈ pw x a * pw x b
pw-+ x zero b = ≈sym (CommutativeRing.*-identityˡ R (pw x b))
pw-+ x (suc a) b = ≈trans (*-cong ≈refl (pw-+ x a b)) (≈sym (CommutativeRing.*-assoc R x (pw x a) (pw x b)))

pw-* : ∀ x a b → pw (pw x a) b ≈ pw x (a N.* b)
pw-* x a zero = reflexive (cong (pw x) (sym (NP.*-zeroʳ a)))
pw-* x a (suc b) = ≈trans (*-cong ≈refl (pw-* x a b))
  (≈trans (≈sym (pw-+ x a (a N.* b))) (reflexive (cong (pw x) (sym (NP.*-suc a b)))))

-- Power sums of r-th powers: p_i(x^r) = p_(r i)(x).
p-map-pw : ∀ L r i → p (map (λ x → pw x r) L) i ≈ p L (r N.* i)
p-map-pw [] r i = ≈refl
p-map-pw (x ∷ L) r i = +-cong (pw-* x r i) (p-map-pw L r i)

module _ (Nm : Seminorm) where
  open Seminorm Nm

  zero-norm : ‖ 0# ‖ ≤ℚ 0ℚ
  zero-norm = begin
    c₀ ≡⟨ Q.solve 1 (λ c → c Q.:= (c Q.:+ c) Q.:+ Q.:- c) refl c₀ ⟩
    (c₀ +ℚ c₀) +ℚ -ℚ c₀ ≤⟨ QP.+-monoˡ-≤ (-ℚ c₀) two ⟩
    c₀ +ℚ -ℚ c₀ ≡⟨ QP.+-inverseʳ c₀ ⟩
    0ℚ ∎
    where
    c₀ = ‖ 0# ‖
    two : c₀ +ℚ c₀ ≤ℚ c₀
    two = ≤-trans (≤-reflexive (trans (Q.solve 1 (λ c → c Q.:+ c Q.:= (Q.con (+ 1) Q.:+ Q.con (+ 1)) Q.:* c) refl c₀)
      (cong (_*ℚ c₀) (sym (kℚ-suc 1))))) (≤-trans (nat-mul 2 0#) (‖‖-cong (zeroʳ _)))

  -- ‖a‖ ≤ ‖a + b‖ + ‖b‖
  rev-triangle : ∀ a b → ‖ a ‖ ≤ℚ ‖ a + b ‖ +ℚ ‖ b ‖
  rev-triangle a b = ≤-trans (‖‖-cong (solve 2 (λ a b → a := (a :+ b) :+ :- b) ≈refl a b))
    (≤-trans (triangle (a + b) (- b)) (QP.+-monoʳ-≤ ‖ a + b ‖ (neg b)))

  e-bound : ∀ {ρ} → 0ℚ ≤ℚ ρ → ∀ L → All (λ x → ‖ x ‖ ≤ℚ ρ) L → ∀ i → ‖ e L i ‖ ≤ℚ bin (length L) i *ℚ qpw ρ i
  e-bound 0≤ρ [] [] zero = one
  e-bound {ρ} 0≤ρ [] [] (suc i) = ≤-trans zero-norm (≤-reflexive (sym (QP.*-zeroˡ (qpw ρ (suc i)))))
  e-bound 0≤ρ (x ∷ xs) hx zero = one
  e-bound {ρ} 0≤ρ (x ∷ xs) (hx ∷ hxs) (suc i) =
    ≤-trans (triangle (e xs (suc i)) (x * e xs i))
      (≤-trans (+-mono-≤ (e-bound 0≤ρ xs hxs (suc i))
        (≤-trans (submult x (e xs i)) (mul-mono (nonneg x) (mul-nonneg (bin-nonneg _ i) (qpw-nonneg 0≤ρ i)) hx (e-bound 0≤ρ xs hxs i))))
        (≤-reflexive (Q.solve 4 (λ a b r P → a Q.:* (r Q.:* P) Q.:+ r Q.:* (b Q.:* P) Q.:= (a Q.:+ b) Q.:* (r Q.:* P))
          refl (bin (length xs) (suc i)) (bin (length xs) i) ρ (qpw ρ i))))

  pw-upper : ∀ {β x} → 0ℚ ≤ℚ β → ‖ x ‖ ≤ℚ β → ∀ n → ‖ pw x n ‖ ≤ℚ qpw β n
  pw-upper 0≤β hx zero = one
  pw-upper {β} {x} 0≤β hx (suc n) = ≤-trans (submult x (pw x n)) (mul-mono (nonneg x) (qpw-nonneg 0≤β n) hx (pw-upper 0≤β hx n))

  -- Lower bounds need multiplicativity.
  module _ (supermult : ∀ a b → ‖ a ‖ *ℚ ‖ b ‖ ≤ℚ ‖ a * b ‖) (one-lower : 1ℚ ≤ℚ ‖ 1# ‖) where

    pw-lower : ∀ {β x} → 0ℚ ≤ℚ β → β ≤ℚ ‖ x ‖ → ∀ n → qpw β n ≤ℚ ‖ pw x n ‖
    pw-lower 0≤β hx zero = one-lower
    pw-lower {β} {x} 0≤β hx (suc n) = ≤-trans (mul-mono 0≤β (nonneg (pw x n)) hx (pw-lower 0≤β hx n)) (supermult x (pw x n))

    -- e_|ds|(ds) is the product of ds.
    top-lower : ∀ {ρ} → 0ℚ ≤ℚ ρ → ∀ ds → All (λ d → ρ ≤ℚ ‖ d ‖) ds → qpw ρ (length ds) ≤ℚ ‖ e ds (length ds) ‖
    top-lower 0≤ρ [] [] = one-lower
    top-lower {ρ} 0≤ρ (d ∷ ds) (hd ∷ hds) =
      ≤-trans (mul-mono 0≤ρ (nonneg (e ds (length ds))) hd (top-lower 0≤ρ ds hds))
        (≤-trans (supermult d (e ds (length ds)))
          (‖‖-cong (≈sym (≈trans (+-cong (e-high ds 0) ≈refl) (+-identityˡ _)))))

  -- One dominant term and μ others.
  dom-split : ∀ {ρ ρ′} → 0ℚ ≤ℚ ρ′ → ρ′ ≤ℚ ρ → ∀ d ds → All (λ x → ‖ x ‖ ≤ℚ ρ) (d ∷ ds) →
    ∀ ys → All (λ y → ‖ y ‖ ≤ℚ ρ′) ys →
    ‖ e (d ∷ ds) (suc (length ds)) ‖ ≤ℚ
      ‖ e (ys ++ d ∷ ds) (suc (length ds)) ‖ +ℚ tail (length ys) (suc (length ds)) *ℚ (qpw ρ (length ds) *ℚ ρ′)
  dom-split {ρ} {ρ′} 0≤ρ′ ρ′≤ρ d ds hds [] [] = ≤-reflexive (sym (trans (cong (‖ e (d ∷ ds) (suc (length ds)) ‖ +ℚ_) (QP.*-zeroˡ (qpw ρ (length ds) *ℚ ρ′))) (QP.+-identityʳ _)))
  dom-split {ρ} {ρ′} 0≤ρ′ ρ′≤ρ d ds hds (y ∷ zs) (hy ∷ hzs) = begin
    ‖ e D k ‖
      ≤⟨ dom-split 0≤ρ′ ρ′≤ρ d ds hds zs hzs ⟩
    ‖ E k ‖ +ℚ τ *ℚ T
      ≤⟨ QP.+-monoˡ-≤ (τ *ℚ T) (rev-triangle (E k) (y * E j)) ⟩
    (‖ E k + y * E j ‖ +ℚ ‖ y * E j ‖) +ℚ τ *ℚ T
      ≤⟨ QP.+-monoˡ-≤ (τ *ℚ T) (QP.+-monoʳ-≤ ‖ E k + y * E j ‖ yE) ⟩
    (‖ E k + y * E j ‖ +ℚ β *ℚ T) +ℚ τ *ℚ T
      ≡⟨ Q.solve 4 (λ a b t T → (a Q.:+ b Q.:* T) Q.:+ t Q.:* T Q.:= a Q.:+ (t Q.:+ b) Q.:* T) refl ‖ E k + y * E j ‖ β τ T ⟩
    ‖ E k + y * E j ‖ +ℚ (τ +ℚ β) *ℚ T ∎
    where
    j = length ds
    k = suc j
    D = d ∷ ds
    E = e (zs ++ D)
    m = length zs
    τ = tail m k
    β = bin (m N.+ k) j
    T = qpw ρ j *ℚ ρ′
    0≤ρ = ≤-trans 0≤ρ′ ρ′≤ρ
    yE : ‖ y * E j ‖ ≤ℚ β *ℚ T
    yE = ≤-trans (submult y (E j))
      (≤-trans (mul-mono (nonneg y) (mul-nonneg (bin-nonneg _ j) (qpw-nonneg 0≤ρ j)) hy
        (e-bound 0≤ρ (zs ++ D) (all-++ (all-map (λ h → ≤-trans h ρ′≤ρ) hzs) hds) j))
        (≤-reflexive (trans (cong (λ n → ρ′ *ℚ (bin n j *ℚ qpw ρ j)) (length-++ zs))
          (Q.solve 3 (λ r b P → r Q.:* (b Q.:* P) Q.:= b Q.:* (P Q.:* r)) refl ρ′ β (qpw ρ j)))))

  -- The Newton–Kronecker circle lemma for a ℚ-valued absolute value.
  circle-r : (C B ρ ρ′ μ : ℚ) (k : ℕ) → 0ℚ <ℚ ρ +ℚ -ℚ ρ′ → 0ℚ <ℚ qpw ρ k +ℚ -ℚ qpw B k → ℕ
  circle-r C B ρ ρ′ μ k g₁ g₂ =
    suc (threshold ((1ℚ +ℚ 1ℚ) *ℚ M C k) (qpw B k) _ g₂ N.+ threshold ((1ℚ +ℚ 1ℚ) *ℚ μ) ρ′ _ g₁)

  module _ (supermult : ∀ a b → ‖ a ‖ *ℚ ‖ b ‖ ≤ℚ ‖ a * b ‖) (one-lower : 1ℚ ≤ℚ ‖ 1# ‖) where

    circle-lemma : ∀ {B C ρ ρ′ : ℚ} → 0ℚ ≤ℚ B → 0ℚ ≤ℚ C → 0ℚ ≤ℚ ρ′ → ρ′ <ℚ ρ → B <ℚ ρ →
      ∀ ys d ds → All (λ y → ‖ y ‖ ≤ℚ ρ′) ys → All (λ x → ‖ x ‖ ≡ ρ) (d ∷ ds) →
      (∀ m → ‖ p (ys ++ d ∷ ds) (suc m) ‖ ≤ℚ C *ℚ qpw B (suc m)) → ⊥
    circle-lemma {B} {C} {ρ} {ρ′} 0≤B 0≤C 0≤ρ′ ρ′<ρ B<ρ ys d ds hys hds hp =
      circle-contradiction Nm {qpw B r} {qpw ρ r} {qpw ρ′ r} {C} {μ}
        (qpw-nonneg 0≤B r) 0≤C (qpw-nonneg 0≤ρ r) Lr j (qpw-nonneg (qpw-nonneg 0≤ρ r) j) hpr small lower gap
      where
      j = length ds
      k = suc j
      μ = tail (length ys) k
      0≤ρ = ≤-trans 0≤ρ′ (QP.<⇒≤ ρ′<ρ)
      Bk<ρk : qpw B k <ℚ qpw ρ k
      Bk<ρk = qpw-mono-< 0≤B B<ρ j
      diff-pos : ∀ {x y} → x <ℚ y → 0ℚ <ℚ y +ℚ -ℚ x
      diff-pos {x} {y} x<y = QP.≤-<-trans (≤-reflexive (sym (QP.+-inverseʳ x))) (QP.+-monoˡ-< (-ℚ x) x<y)
      g₁ = diff-pos ρ′<ρ
      g₂ = diff-pos Bk<ρk
      K₁ = (1ℚ +ℚ 1ℚ) *ℚ μ
      K₂ = (1ℚ +ℚ 1ℚ) *ℚ M C k
      N₁ = threshold K₁ ρ′ _ g₁
      N₂ = threshold K₂ (qpw B k) _ g₂
      n = N₂ N.+ N₁
      r = circle-r C B ρ ρ′ μ k g₁ g₂   -- ≡ suc n by definition
      f = λ x → pw x r
      L = ys ++ d ∷ ds
      Lr = map f L
      ysr = map f ys
      dsr = map f ds
      split : Lr ≡ ysr ++ f d ∷ dsr
      split = map-++ f ys (d ∷ ds)
      hpr : ∀ i → ‖ p Lr (suc i) ‖ ≤ℚ C *ℚ qpw (qpw B r) (suc i)
      hpr i = ≤-trans (‖‖-cong (p-map-pw L r (suc i)))
        (≤-trans (hp (i N.+ n N.* suc i)) (≤-reflexive (cong (C *ℚ_) (sym (qpw-* B r (suc i))))))
      small : (1ℚ +ℚ 1ℚ) *ℚ (μ *ℚ qpw ρ′ r) ≤ℚ qpw ρ r
      small = ≤-trans (≤-reflexive (sym (QP.*-assoc (1ℚ +ℚ 1ℚ) μ (qpw ρ′ r))))
        (QP.<⇒≤ (power-gap {K₁} {ρ′} {ρ} 0≤ρ′ ρ′<ρ n (threshold-ok K₁ ρ′ _ g₁ N₂)))
      gap : (1ℚ +ℚ 1ℚ) *ℚ (M C k *ℚ qpw (qpw B r) k) <ℚ qpw (qpw ρ r) k
      gap = subst₂ _<ℚ_ (trans (cong (K₂ *ℚ_) (swap B)) (QP.*-assoc (1ℚ +ℚ 1ℚ) (M C k) _)) (swap ρ)
        (power-gap {K₂} {qpw B k} {qpw ρ k} (qpw-nonneg 0≤B k) Bk<ρk n
          (subst (λ t → K₂ *ℚ qpw B k ≤ℚ kℚ (suc t) *ℚ (qpw ρ k +ℚ -ℚ qpw B k)) (NP.+-comm N₁ N₂) (threshold-ok K₂ (qpw B k) _ g₂ N₁)))
        where
        swap : ∀ X → qpw (qpw X k) r ≡ qpw (qpw X r) k
        swap X = trans (qpw-* X k r) (trans (cong (qpw X) (NP.*-comm k r)) (sym (qpw-* X r k)))
      hysr : All (λ y → ‖ y ‖ ≤ℚ qpw ρ′ r) ysr
      hysr = all-mapL f (λ h → pw-upper 0≤ρ′ h r) hys
      up : All (λ x → ‖ x ‖ ≤ℚ qpw ρ r) (f d ∷ dsr)
      up = all-mapL f (λ h → pw-upper 0≤ρ (≤-reflexive h) r) hds
      lo : All (λ x → qpw ρ r ≤ℚ ‖ x ‖) (f d ∷ dsr)
      lo = all-mapL f (λ h → pw-lower supermult one-lower 0≤ρ (≤-reflexive (sym h)) r) hds
      lenD : length dsr ≡ j
      lenD = length-map f ds
      lower : qpw (qpw ρ r) k ≤ℚ ‖ e Lr k ‖ +ℚ μ *ℚ (qpw (qpw ρ r) j *ℚ qpw ρ′ r)
      lower = begin
        qpw (qpw ρ r) k ≡⟨ cong (λ t → qpw (qpw ρ r) (suc t)) (sym lenD) ⟩
        qpw (qpw ρ r) (length (f d ∷ dsr)) ≤⟨ top-lower supermult one-lower (qpw-nonneg 0≤ρ r) (f d ∷ dsr) lo ⟩
        ‖ e (f d ∷ dsr) (suc (length dsr)) ‖
          ≤⟨ dom-split (qpw-nonneg 0≤ρ′ r) (QP.<⇒≤ (qpw-mono-< 0≤ρ′ ρ′<ρ n)) (f d) dsr up ysr hysr ⟩
        ‖ e (ysr ++ f d ∷ dsr) (suc (length dsr)) ‖ +ℚ tail (length ysr) (suc (length dsr)) *ℚ (qpw (qpw ρ r) (length dsr) *ℚ qpw ρ′ r)
          ≡⟨ cong₂ (λ L′ t → ‖ e L′ (suc t) ‖ +ℚ tail (length ysr) (suc t) *ℚ (qpw (qpw ρ r) t *ℚ qpw ρ′ r)) (sym split) lenD ⟩
        ‖ e Lr k ‖ +ℚ tail (length ysr) k *ℚ (qpw (qpw ρ r) j *ℚ qpw ρ′ r)
          ≡⟨ cong (λ m → ‖ e Lr k ‖ +ℚ tail m k *ℚ (qpw (qpw ρ r) j *ℚ qpw ρ′ r)) (length-map f ys) ⟩
        ‖ e Lr k ‖ +ℚ μ *ℚ (qpw (qpw ρ r) j *ℚ qpw ρ′ r) ∎
