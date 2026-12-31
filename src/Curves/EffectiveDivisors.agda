{-# OPTIONS --safe --without-K #-}
-- Effective divisors on finitely many points with given degrees.
--
-- A list `ds` describes the points: an entry δ is a point of degree δ+1, so every degree is positive.
-- `Divisor ds n` is the type of effective divisors of degree n on these points: for each point, `more` adds one copy
-- of it and `skip` passes to the next point.
--   `divisor↔families`: Divisor ds n ↔ the multiplicity families a with Σ a_P·deg P = n;
--   `enumerate`:        Divisor ds n ↔ Fin (size ds n), by induction on the points and on the degree;
--   `size-empty-zero`, `size-empty-suc`, `size-low`, `size-step`: size [] n = [n = 0]; with d = δ+1,
--       size (δ ∷ ds) n = size ds n for n < d, and size (δ ∷ ds) (d+n) = size ds (d+n) + size (δ ∷ ds) n;
--   `points B k`:       B d points of degree d for each d ≤ k;
--   `divisorCount B n`: the number A_n of effective divisors of degree n on `points B n`;
--   `truncation`:       size (points B k) n = A_n for every k ≥ n: points of degree > n do not occur.
-- Reference: M. Mustață, Zeta Functions in Algebraic Geometry, Proposition 2.7,
--   https://public.websites.umich.edu/~mmustata/zeta_book.pdf.
module Curves.EffectiveDivisors where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Fin.Permutation using (↔⇒≡)
open import Data.List.Base using (List; []; _∷_; _++_; replicate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Sum.Function.Propositional using (_⊎-↔_)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Function.Properties.Inverse using (↔-sym; ↔-trans)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

data Divisor : List ℕ → ℕ → Set where
  []   : Divisor [] 0
  skip : ∀ {δ ds n} → Divisor ds n → Divisor (δ ∷ ds) n
  more : ∀ {δ ds n} → Divisor (δ ∷ ds) n → Divisor (δ ∷ ds) (suc δ + n)

------------------------------------------------------------------------
-- Multiplicity families.

Multiplicities : List ℕ → Set
Multiplicities [] = Fin 1
Multiplicities (_ ∷ ds) = ℕ × Multiplicities ds

-- `raise d k m` adds k copies of a point of degree d to a degree m.
raise : ℕ → ℕ → ℕ → ℕ
raise d zero m = m
raise d (suc k) m = d + raise d k m

raise-product : ∀ d k m → raise d k m ≡ k * d + m
raise-product d zero m = refl
raise-product d (suc k) m = trans (cong (d +_) (raise-product d k m)) (sym (NP.+-assoc d (k * d) m))

degree : ∀ ds → Multiplicities ds → ℕ
degree [] _ = 0
degree (δ ∷ ds) (k , a) = raise (suc δ) k (degree ds a)

multiplicities : ∀ {ds n} → Divisor ds n → Multiplicities ds
multiplicities [] = Fin.zero
multiplicities (skip x) = 0 , multiplicities x
multiplicities (more x) = suc (proj₁ (multiplicities x)) , proj₂ (multiplicities x)

degree-multiplicities : ∀ {ds n} (x : Divisor ds n) → degree ds (multiplicities x) ≡ n
degree-multiplicities [] = refl
degree-multiplicities (skip x) = degree-multiplicities x
degree-multiplicities (more {δ} x) = cong (suc δ +_) (degree-multiplicities x)

private
  copies : ∀ {δ ds m} k → Divisor ds m → Divisor (δ ∷ ds) (raise (suc δ) k m)
  copies zero x = skip x
  copies (suc k) x = more (copies k x)

fromMultiplicities : ∀ ds (a : Multiplicities ds) → Divisor ds (degree ds a)
fromMultiplicities [] _ = []
fromMultiplicities (δ ∷ ds) (k , a) = copies k (fromMultiplicities ds a)

private
  multiplicities-copies : ∀ {δ ds m} k (x : Divisor ds m) →
    multiplicities (copies {δ} k x) ≡ (k , multiplicities x)
  multiplicities-copies zero x = refl
  multiplicities-copies (suc k) x = cong (λ b → suc (proj₁ b) , proj₂ b) (multiplicities-copies k x)

  multiplicities-from : ∀ ds a → multiplicities (fromMultiplicities ds a) ≡ a
  multiplicities-from [] Fin.zero = refl
  multiplicities-from (δ ∷ ds) (k , a) =
    trans (multiplicities-copies k (fromMultiplicities ds a)) (cong (k ,_) (multiplicities-from ds a))

  -- The degree index of a divisor is the degree of its multiplicities.
  from-multiplicities : ∀ {ds n} (x : Divisor ds n) →
    subst (Divisor ds) (degree-multiplicities x) (fromMultiplicities ds (multiplicities x)) ≡ x
  from-multiplicities [] = refl
  from-multiplicities (skip x) = trans (natural skip (degree-multiplicities x)) (cong skip (from-multiplicities x))
    where
    natural : ∀ {δ ds m n} (f : ∀ {k} → Divisor ds k → Divisor (δ ∷ ds) k) (e : m ≡ n) {y} →
              subst (Divisor (δ ∷ ds)) e (f y) ≡ f (subst (Divisor ds) e y)
    natural f refl = refl
  from-multiplicities (more x) = trans (natural (degree-multiplicities x)) (cong more (from-multiplicities x))
    where
    natural : ∀ {δ ds m n} (e : m ≡ n) {y} →
              subst (Divisor (δ ∷ ds)) (cong (suc δ +_) e) (more y) ≡ more (subst (Divisor (δ ∷ ds)) e y)
    natural refl = refl

divisor↔families : ∀ ds n → Divisor ds n ↔ Σ (Multiplicities ds) λ a → degree ds a ≡ n
divisor↔families ds n = mk↔ₛ′ to from to-from from-to
  where
  to : Divisor ds n → Σ (Multiplicities ds) λ a → degree ds a ≡ n
  to x = multiplicities x , degree-multiplicities x
  from : (Σ (Multiplicities ds) λ a → degree ds a ≡ n) → Divisor ds n
  from (a , e) = subst (Divisor ds) e (fromMultiplicities ds a)
  pair : ∀ {a b} → a ≡ b → (e : degree ds a ≡ n) (e′ : degree ds b ≡ n) →
         _≡_ {A = Σ (Multiplicities ds) λ a → degree ds a ≡ n} (a , e) (b , e′)
  pair refl e e′ = cong (_ ,_) (NP.≡-irrelevant e e′)
  to-from : ∀ p → to (from p) ≡ p
  to-from (a , refl) = pair (multiplicities-from ds a) _ refl
  from-to : ∀ x → from (to x) ≡ x
  from-to = from-multiplicities

------------------------------------------------------------------------
-- Splitting on the first point.

private
  empty-zero : Fin 1 ↔ Divisor [] 0
  empty-zero = mk↔ₛ′ (λ _ → []) (λ _ → Fin.zero) (λ { [] → refl }) (λ { Fin.zero → refl ; (Fin.suc ()) })

  nothing : ∀ {n} → Divisor [] (suc n) → Fin 0
  nothing ()

  empty-suc : ∀ n → Fin 0 ↔ Divisor [] (suc n)
  empty-suc n = mk↔ₛ′ (λ ()) nothing (λ x → ⊥-elim (FP.¬Fin0 (nothing x))) (λ ())

  View : ℕ → List ℕ → ℕ → Set
  View δ ds m = Divisor ds m ⊎ Σ ℕ λ n → m ≡ suc δ + n × Divisor (δ ∷ ds) n

  view : ∀ {δ ds m} → Divisor (δ ∷ ds) m → View δ ds m
  view (skip x) = inj₁ x
  view (more x) = inj₂ (_ , refl , x)

  unview : ∀ {δ ds m} → View δ ds m → Divisor (δ ∷ ds) m
  unview (inj₁ x) = skip x
  unview (inj₂ (_ , refl , x)) = more x

  unview-view : ∀ {δ ds m} (x : Divisor (δ ∷ ds) m) → unview (view x) ≡ x
  unview-view (skip x) = refl
  unview-view (more x) = refl

  view-unview : ∀ {δ ds m} (v : View δ ds m) → view (unview v) ≡ v
  view-unview (inj₁ x) = refl
  view-unview (inj₂ (_ , refl , x)) = refl

  split↔ : ∀ δ ds m → View δ ds m ↔ Divisor (δ ∷ ds) m
  split↔ δ ds m = mk↔ₛ′ unview view unview-view view-unview

  low↔ : ∀ δ ds n → n < suc δ → Divisor ds n ↔ Divisor (δ ∷ ds) n
  low↔ δ ds n n<d = ↔-trans (mk↔ₛ′ inj₁ only (λ v → inj-only v) (λ _ → refl)) (split↔ δ ds n)
    where
    none : ∀ k → n ≡ suc δ + k → ∀ {a} {A : Set a} → A
    none k e = ⊥-elim (NP.<⇒≱ n<d (subst (suc δ ≤_) (sym e) (NP.m≤m+n (suc δ) k)))
    only : View δ ds n → Divisor ds n
    only (inj₁ x) = x
    only (inj₂ (k , e , _)) = none k e
    inj-only : ∀ v → inj₁ (only v) ≡ v
    inj-only (inj₁ x) = refl
    inj-only (inj₂ (k , e , _)) = none k e

  step↔ : ∀ δ ds n → (Divisor ds (suc δ + n) ⊎ Divisor (δ ∷ ds) n) ↔ Divisor (δ ∷ ds) (suc δ + n)
  step↔ δ ds n = ↔-trans (mk↔ₛ′ to from to-from from-to) (split↔ δ ds (suc δ + n))
    where
    m = suc δ + n
    to : Divisor ds m ⊎ Divisor (δ ∷ ds) n → View δ ds m
    to (inj₁ x) = inj₁ x
    to (inj₂ x) = inj₂ (n , refl , x)
    back : ∀ k → m ≡ suc δ + k → Divisor (δ ∷ ds) k → Divisor (δ ∷ ds) n
    back k e x = subst (Divisor (δ ∷ ds)) (sym (NP.+-cancelˡ-≡ (suc δ) n k e)) x
    from : View δ ds m → Divisor ds m ⊎ Divisor (δ ∷ ds) n
    from (inj₁ x) = inj₁ x
    from (inj₂ (k , e , x)) = inj₂ (back k e x)
    same : ∀ k (e : m ≡ suc δ + k) x → to (inj₂ (back k e x)) ≡ inj₂ (k , e , x)
    same k e x with NP.+-cancelˡ-≡ (suc δ) n k e
    ... | refl = cong (λ e′ → inj₂ (n , e′ , x)) (NP.≡-irrelevant refl e)
    to-from : ∀ v → to (from v) ≡ v
    to-from (inj₁ x) = refl
    to-from (inj₂ (k , e , x)) = same k e x
    from-to : ∀ s → from (to s) ≡ s
    from-to (inj₁ x) = refl
    from-to (inj₂ x) = cong (λ e → inj₂ (subst (Divisor (δ ∷ ds)) (sym e) x))
      (NP.≡-irrelevant (NP.+-cancelˡ-≡ (suc δ) n n refl) refl)

------------------------------------------------------------------------
-- Enumeration.

Finite : Set → Set
Finite A = Σ ℕ λ c → Fin c ↔ A

private
  by-↔ : ∀ {A B : Set} → A ↔ B → Finite A → Finite B
  by-↔ f (c , e) = c , ↔-trans e f

  _⊎ᶠ_ : ∀ {A B : Set} → Finite A → Finite B → Finite (A ⊎ B)
  (a , f) ⊎ᶠ (b , g) = a + b , ↔-trans FP.+↔⊎ (f ⊎-↔ g)

enumerate : ∀ ds n → Finite (Divisor ds n)
enumerate [] zero = 1 , empty-zero
enumerate [] (suc n) = 0 , empty-suc n
enumerate (δ ∷ ds) = <-rec (λ n → Finite (Divisor (δ ∷ ds) n)) by-degree
  where
  by-degree : ∀ n → (∀ {m} → m < n → Finite (Divisor (δ ∷ ds) m)) → Finite (Divisor (δ ∷ ds) n)
  by-degree n rec with n NP.<? suc δ
  ... | yes n<d = by-↔ (low↔ δ ds n n<d) (enumerate ds n)
  ... | no n≮d with NP.m≤n⇒∃[o]m+o≡n (NP.≮⇒≥ n≮d)
  ...   | m , refl = by-↔ (step↔ δ ds m) (enumerate ds (suc δ + m) ⊎ᶠ rec (s≤s (NP.m≤n+m m δ)))

size : List ℕ → ℕ → ℕ
size ds n = proj₁ (enumerate ds n)

private
  unique : ∀ ds n {c} → Fin c ↔ Divisor ds n → size ds n ≡ c
  unique ds n f = ↔⇒≡ (↔-trans (proj₂ (enumerate ds n)) (↔-sym f))

size-empty-zero : size [] 0 ≡ 1
size-empty-zero = refl

size-empty-suc : ∀ n → size [] (suc n) ≡ 0
size-empty-suc n = refl

size-low : ∀ δ ds n → n < suc δ → size (δ ∷ ds) n ≡ size ds n
size-low δ ds n n<d = unique (δ ∷ ds) n (↔-trans (proj₂ (enumerate ds n)) (low↔ δ ds n n<d))

size-step : ∀ δ ds n → size (δ ∷ ds) (suc δ + n) ≡ size ds (suc δ + n) + size (δ ∷ ds) n
size-step δ ds n = unique (δ ∷ ds) (suc δ + n)
  (proj₂ (by-↔ (step↔ δ ds n) (enumerate ds (suc δ + n) ⊎ᶠ enumerate (δ ∷ ds) n)))

------------------------------------------------------------------------
-- B d points of each degree d.

points : (ℕ → ℕ) → ℕ → List ℕ
points B zero = []
points B (suc k) = replicate (B (suc k)) k ++ points B k

divisorCount : (ℕ → ℕ) → ℕ → ℕ
divisorCount B n = size (points B n) n

private
  size-replicate : ∀ b δ ds n → n < suc δ → size (replicate b δ ++ ds) n ≡ size ds n
  size-replicate zero δ ds n _ = refl
  size-replicate (suc b) δ ds n n<d =
    trans (size-low δ (replicate b δ ++ ds) n n<d) (size-replicate b δ ds n n<d)

truncation : ∀ B n k → n ≤ k → size (points B k) n ≡ divisorCount B n
truncation B n k n≤k with NP.m≤n⇒∃[o]m+o≡n n≤k
... | j , refl = extend j
  where
  extend : ∀ j → size (points B (n + j)) n ≡ divisorCount B n
  extend zero = cong (λ k → size (points B k) n) (NP.+-identityʳ n)
  extend (suc j) = trans (cong (λ k → size (points B k) n) (NP.+-suc n j))
    (trans (size-replicate (B (suc (n + j))) (n + j) (points B (n + j)) n (s≤s (NP.m≤m+n n j))) (extend j))
