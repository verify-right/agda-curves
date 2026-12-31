{-# OPTIONS --safe --without-K #-}
-- Newton's identities over a commutative ring, for a finite list of variables:
--
--   (n+1) e_{n+1} = Σ_{i=0..n} (-1)^i e_{n-i} p_{i+1}
--
-- where e_k is the k-th elementary symmetric polynomial and p_r the r-th
-- power sum of the list.  The sum is the convolution `conv`.
-- Reference: Macdonald, Symmetric Functions and Hall Polynomials, I (2.11').
open import Algebra.Bundles using (CommutativeRing)
module Curves.NewtonIdentities {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; con; _:=_; _:+_; _:*_; _:-_; :-_)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_) renaming (refl to ≡-refl)

-- Building blocks -----------------------------------------------------------

pw : Carrier → ℕ → Carrier
pw x zero = 1#
pw x (suc k) = x * pw x k

-- (-1)^i
alt : ℕ → Carrier
alt zero = 1#
alt (suc i) = - alt i

-- the integer n as a ring element
nat : ℕ → Carrier
nat zero = 0#
nat (suc n) = 1# + nat n

-- elementary symmetric polynomials and power sums
e : List Carrier → ℕ → Carrier
e [] zero = 1#
e [] (suc k) = 0#
e (x ∷ xs) zero = 1#
e (x ∷ xs) (suc k) = e xs (suc k) + x * e xs k

p : List Carrier → ℕ → Carrier
p [] r = 0#
p (x ∷ xs) r = pw x r + p xs r

-- signed power sums, g_i = (-1)^i p_{i+1}
g : List Carrier → ℕ → Carrier
g xs i = alt i * p xs (suc i)

-- Convolution: conv f g n = Σ_{i=0..n} f(n-i) g(i) ----------------------------

conv : (ℕ → Carrier) → (ℕ → Carrier) → ℕ → Carrier
conv f h zero = f 0 * h 0
conv f h (suc n) = f 0 * h (suc n) + conv (λ i → f (suc i)) h n

-- shift f: (0, f 0, f 1, …)
sh : (ℕ → Carrier) → ℕ → Carrier
sh f zero = 0#
sh f (suc i) = f i

conv-cong : ∀ {f f′ h h′} → (∀ i → f i ≈ f′ i) → (∀ i → h i ≈ h′ i) → ∀ n → conv f h n ≈ conv f′ h′ n
conv-cong ef eh zero = *-cong (ef 0) (eh 0)
conv-cong ef eh (suc n) = +-cong (*-cong (ef 0) (eh (suc n))) (conv-cong (λ i → ef (suc i)) eh n)

conv-add-l : ∀ f f′ h n → conv (λ i → f i + f′ i) h n ≈ conv f h n + conv f′ h n
conv-add-l f f′ h zero = distribʳ (h 0) (f 0) (f′ 0)
conv-add-l f f′ h (suc n) = begin
  (f 0 + f′ 0) * h (suc n) + conv _ h n
    ≈⟨ +-cong (distribʳ _ _ _) (conv-add-l (λ i → f (suc i)) (λ i → f′ (suc i)) h n) ⟩
  (f 0 * h (suc n) + f′ 0 * h (suc n)) + (conv _ h n + conv _ h n)
    ≈⟨ solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl _ _ _ _ ⟩
  conv f h (suc n) + conv f′ h (suc n) ∎

conv-add-r : ∀ f h h′ n → conv f (λ i → h i + h′ i) n ≈ conv f h n + conv f h′ n
conv-add-r f h h′ zero = distribˡ (f 0) (h 0) (h′ 0)
conv-add-r f h h′ (suc n) = begin
  f 0 * (h (suc n) + h′ (suc n)) + conv _ _ n
    ≈⟨ +-cong (distribˡ _ _ _) (conv-add-r (λ i → f (suc i)) h h′ n) ⟩
  (f 0 * h (suc n) + f 0 * h′ (suc n)) + (conv _ h n + conv _ h′ n)
    ≈⟨ solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl _ _ _ _ ⟩
  conv f h (suc n) + conv f h′ (suc n) ∎

conv-scale-l : ∀ a f h n → conv (λ i → a * f i) h n ≈ a * conv f h n
conv-scale-l a f h zero = *-assoc a (f 0) (h 0)
conv-scale-l a f h (suc n) = begin
  (a * f 0) * h (suc n) + conv _ h n
    ≈⟨ +-cong (*-assoc a _ _) (conv-scale-l a (λ i → f (suc i)) h n) ⟩
  a * (f 0 * h (suc n)) + a * conv _ h n
    ≈⟨ sym (distribˡ a _ _) ⟩
  a * conv f h (suc n) ∎

conv-scale-r : ∀ a f h n → conv f (λ i → a * h i) n ≈ a * conv f h n
conv-scale-r a f h zero = solve 3 (λ a x y → x :* (a :* y) := a :* (x :* y)) refl a (f 0) (h 0)
conv-scale-r a f h (suc n) = begin
  f 0 * (a * h (suc n)) + conv _ _ n
    ≈⟨ +-cong (solve 3 (λ a x y → x :* (a :* y) := a :* (x :* y)) refl a (f 0) (h (suc n)))
              (conv-scale-r a (λ i → f (suc i)) h n) ⟩
  a * (f 0 * h (suc n)) + a * conv _ h n
    ≈⟨ sym (distribˡ a _ _) ⟩
  a * conv f h (suc n) ∎

-- shifting the first factor shifts the index
conv-sh-l : ∀ f h n → conv (sh f) h (suc n) ≈ conv f h n
conv-sh-l f h n = trans (+-congʳ (zeroˡ (h (suc n)))) (+-identityˡ _)

-- geometric weights: gm x i = (-x)^i
gm : Carrier → ℕ → Carrier
gm x zero = 1#
gm x (suc i) = - x * gm x i

-- conv f (gm x) (n+1) = f(n+1) - x conv f (gm x) n
conv-gm : ∀ x f n → conv f (gm x) (suc n) ≈ f (suc n) - x * conv f (gm x) n
conv-gm x f zero =
  solve 3 (λ a b x → a :* (:- x :* con (+ 1)) :+ b :* con (+ 1) := b :- x :* (a :* con (+ 1))) refl (f 0) (f 1) x
conv-gm x f (suc n) = begin
  f 0 * gm x (suc (suc n)) + conv (λ i → f (suc i)) (gm x) (suc n)
    ≈⟨ +-cong refl (conv-gm x (λ i → f (suc i)) n) ⟩
  f 0 * (- x * gm x (suc n)) + (f (suc (suc n)) - x * conv _ (gm x) n)
    ≈⟨ solve 5 (λ a b x u c → a :* (:- x :* u) :+ (b :- x :* c) := b :- x :* (a :* u :+ c)) refl (f 0) (f (suc (suc n))) x (gm x (suc n)) (conv (λ i → f (suc i)) (gm x) n) ⟩
  f (suc (suc n)) - x * conv f (gm x) (suc n) ∎

conv-zero-r : ∀ {f h} → (∀ i → h i ≈ 0#) → ∀ n → conv f h n ≈ 0#
conv-zero-r z zero = trans (*-cong refl (z 0)) (zeroʳ _)
conv-zero-r z (suc n) = trans (+-cong (trans (*-cong refl (z (suc n))) (zeroʳ _)) (conv-zero-r z n)) (+-identityˡ 0#)

-- Adding a variable x ----------------------------------------------------------

e0 : ∀ xs → e xs 0 ≈ 1#
e0 [] = refl
e0 (x ∷ xs) = refl

e-cons : ∀ x xs i → e (x ∷ xs) i ≈ e xs i + x * sh (e xs) i
e-cons x xs zero = sym (trans (+-cong (e0 xs) (zeroʳ x)) (+-identityʳ 1#))
e-cons x xs (suc i) = refl

alt-pw : ∀ x i → alt i * pw x i ≈ gm x i
alt-pw x zero = *-identityˡ 1#
alt-pw x (suc i) = trans (solve 3 (λ a x w → (:- a) :* (x :* w) := :- x :* (a :* w)) refl (alt i) x (pw x i))
                         (*-cong refl (alt-pw x i))

g-cons : ∀ x xs i → g (x ∷ xs) i ≈ g xs i + x * gm x i
g-cons x xs i = begin
  alt i * (x * pw x i + p xs (suc i))
    ≈⟨ solve 4 (λ a x w q → a :* (x :* w :+ q) := a :* q :+ x :* (a :* w)) refl (alt i) x (pw x i) (p xs (suc i)) ⟩
  alt i * p xs (suc i) + x * (alt i * pw x i)
    ≈⟨ +-cong refl (*-cong refl (alt-pw x i)) ⟩
  g xs i + x * gm x i ∎

-- expansion of the convolution of the extended families
split : ∀ x E h n →
  conv (λ i → E i + x * sh E i) (λ i → h i + x * gm x i) n
  ≈ (conv E h n + x * conv (sh E) h n) + (x * conv E (gm x) n + x * (x * conv (sh E) (gm x) n))
split x E h n = begin
  conv (λ i → E i + x * sh E i) (λ i → h i + x * gm x i) n
    ≈⟨ conv-add-r _ h (λ i → x * gm x i) n ⟩
  conv (λ i → E i + x * sh E i) h n + conv (λ i → E i + x * sh E i) (λ i → x * gm x i) n
    ≈⟨ +-cong (A h) (trans (conv-scale-r x _ (gm x) n) (*-cong refl (A (gm x)))) ⟩
  (conv E h n + x * conv (sh E) h n) + x * (conv E (gm x) n + x * conv (sh E) (gm x) n)
    ≈⟨ +-cong refl (distribˡ x _ _) ⟩
  _ ∎
  where
  A : ∀ k → conv (λ i → E i + x * sh E i) k n ≈ conv E k n + x * conv (sh E) k n
  A k = trans (conv-add-l E (λ i → x * sh E i) k n) (+-cong refl (conv-scale-l x (sh E) k n))

-- one step of the induction, in terms of the identity for xs
step : ∀ x xs n → nat (suc n) * e xs (suc n) ≈ conv (e xs) (g xs) n →
  (∀ m → n ≡ suc m → nat (suc m) * e xs (suc m) ≈ conv (e xs) (g xs) m) →
  nat (suc n) * (e xs (suc n) + x * e xs n)
  ≈ (conv (e xs) (g xs) n + x * conv (sh (e xs)) (g xs) n)
    + (x * conv (e xs) (gm x) n + x * (x * conv (sh (e xs)) (gm x) n))
step x xs zero ih _ = begin
  (1# + 0#) * (e xs 1 + x * e xs 0)
    ≈⟨ solve 3 (λ a b x → (con (+ 1) :+ con (+ 0)) :* (a :+ x :* b) := (con (+ 1) :+ con (+ 0)) :* a :+ x :* b) refl (e xs 1) (e xs 0) x ⟩
  (1# + 0#) * e xs 1 + x * e xs 0
    ≈⟨ +-cong ih refl ⟩
  e xs 0 * g xs 0 + x * e xs 0
    ≈⟨ solve 3 (λ a h x → a :* h :+ x :* a := (a :* h :+ x :* (con (+ 0) :* h)) :+ (x :* (a :* con (+ 1)) :+ x :* (x :* (con (+ 0) :* con (+ 1))))) refl (e xs 0) (g xs 0) x ⟩
  _ ∎
step x xs (suc m) ih ih′ = begin
  (1# + nat (suc m)) * (e xs (suc (suc m)) + x * e xs (suc m))
    ≈⟨ solve 5 (λ n a b x c → (con (+ 1) :+ n) :* (a :+ x :* b)
          := (((con (+ 1) :+ n) :* a :+ x :* (n :* b)) :+ (x :* (b :- x :* c) :+ x :* (x :* c))))
         refl (nat (suc m)) (e xs (suc (suc m))) (e xs (suc m)) x (conv (e xs) (gm x) m) ⟩
  ((1# + nat (suc m)) * e xs (suc (suc m)) + x * (nat (suc m) * e xs (suc m)))
    + (x * (e xs (suc m) - x * conv (e xs) (gm x) m) + x * (x * conv (e xs) (gm x) m))
    ≈⟨ +-cong (+-cong ih (*-cong refl (ih′ m ≡-refl)))
              (+-cong (*-cong refl (sym (conv-gm x (e xs) m)))
                      (*-cong refl (*-cong refl (sym (conv-sh-l (e xs) (gm x) m))))) ⟩
  (conv (e xs) (g xs) (suc m) + x * conv (e xs) (g xs) m)
    + (x * conv (e xs) (gm x) (suc m) + x * (x * conv (sh (e xs)) (gm x) (suc m)))
    ≈⟨ +-cong (+-cong refl (*-cong refl (sym (conv-sh-l (e xs) (g xs) m)))) refl ⟩
  _ ∎

-- Newton's identities: (n+1) e_{n+1} = Σ_{i=0..n} (-1)^i e_{n-i} p_{i+1}
newton : ∀ xs n → nat (suc n) * e xs (suc n) ≈ conv (e xs) (g xs) n
newton [] n = trans (zeroʳ (nat (suc n))) (sym (conv-zero-r (λ i → zeroʳ (alt i)) n))
newton (x ∷ xs) n = trans (step x xs n (newton xs n) (λ { m ≡-refl → newton xs m }))
  (sym (trans (conv-cong (e-cons x xs) (g-cons x xs) n) (split x (e xs) (g xs) n)))
