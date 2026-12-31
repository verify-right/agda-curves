{-# OPTIONS --safe --without-K #-}
-- The linear-algebra core of the local multiplicity bound "h ∈ 𝔪_Pˢ, h ∈ Vₜ, h ≠ 0 ⇒ s ≤ t".
--
-- Data, over a field F, as matrices acting on column vectors (`apply`):
--   E : F^D → F^W    (lift the D jet monomials to V_{K+t}),
--   H : F^K → F^W    (multiplication by h on V_K),
--   J : F^W → F^D    (jets at P truncated below total degree s),
--   B : F^S → F^D    (truncated multiples of the curve equation, S = D − s of them),
--   C : F^D → F^S,  F′ : F^K → F^S   (cofactors),
-- with J∘E = I + B∘C, J∘H = B∘F′ and H injective.
--
-- Result.
--   `jet-count`  D + K ≤ W + S.
-- Proof. (v, w) ↦ (Ev + Hw, Cv + F′w) is injective: J applied to the first coordinate minus B applied to the
-- second is v, and then Hw = 0 gives w = 0.  An injective matrix has at least as many rows as columns
-- (`injective-≤`, the contrapositive of `LinearAlgebra.WideKernel.wide-kernel`).
-- With D = s(s+1)/2, S = D − s, K = dim V_K and W = dim V_{K+t} this gives s ≤ dim V_{K+t} − dim V_K ≤ t
-- (`Curves.PoleSpaceDimension.growth`).
--
-- Reference: the dimension count is that of the multiplicity estimate in Stepanov's method, W. M. Schmidt,
-- Equations over Finite Fields, LNM 536 (1976), Chapter I, Lemma 3A; here it is reduced to rank–nullity.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.LocalJetCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_)
import Data.Nat.Properties as NP
import Data.Fin.Base as Fin
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FinP
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; Matrix; dot; Kernel; _≐_; dot-cong)
open import LinearAlgebra.WideKernel isField inverse nontrivial using (wide-kernel)
open CommutativeRing Field hiding (trans; sym; refl)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-replicate-zero)

------------------------------------------------------------------------
-- Matrices as linear maps.

apply : ∀ {r n} → Matrix r n → Row n → Row r
apply M x i = dot (M i) x

injective-≤ : ∀ {r n} (M : Matrix r n) → (∀ x → Kernel M x → x ≐ (λ _ → 0#)) → n ≤ r
injective-≤ {r} {n} M inj with n NP.≤? r
... | yes le = le
... | no gt with wide-kernel M (NP.≰⇒> gt)
...   | x , ker , i , xi = ⊥-elim (xi (inj x ker i))

private
  sum-zero : ∀ {n} (f : Row n) → f ≐ (λ _ → 0#) → sum f ≡ 0#
  sum-zero {n} f z = trans (sum-cong-≋ {n} z) (sum-replicate-zero n)

  sum-split : ∀ a b (f : Row (a ℕ.+ b)) → sum f ≡ sum (λ i → f (i ↑ˡ b)) + sum (λ j → f (a ↑ʳ j))
  sum-split zero b f = sym (+-identityˡ _)
  sum-split (suc a) b f = trans (cong (f Fin.zero +_) (sum-split a b (λ i → f (Fin.suc i)))) (sym (+-assoc _ _ _))

  dot-addʳ : ∀ {n} (r x y : Row n) → dot r (λ i → x i + y i) ≡ dot r x + dot r y
  dot-addʳ {n} r x y = trans (sum-cong-≋ {n} (λ i → distribˡ (r i) (x i) (y i))) (∑-distrib-+ {n} _ _)

  dot-zeroʳ : ∀ {n} (r : Row n) → dot r (λ _ → 0#) ≡ 0#
  dot-zeroʳ r = sum-zero _ (λ i → zeroʳ (r i))

  apply-+ : ∀ {r n} (M : Matrix r n) (x y : Row n) → apply M (λ i → x i + y i) ≐ (λ i → apply M x i + apply M y i)
  apply-+ M x y i = dot-addʳ (M i) x y

  apply-0 : ∀ {r n} (M : Matrix r n) {x : Row n} → x ≐ (λ _ → 0#) → apply M x ≐ (λ _ → 0#)
  apply-0 M z i = trans (dot-cong (M i) z) (dot-zeroʳ (M i))

------------------------------------------------------------------------
-- The jet count.

module _ {D K W S : ℕ}
  (E : Matrix W D) (H : Matrix W K) (J : Matrix D W) (B : Matrix D S) (C : Matrix S D) (F′ : Matrix S K)
  (JE : ∀ v → apply J (apply E v) ≐ (λ i → v i + apply B (apply C v) i))
  (JH : ∀ w → apply J (apply H w) ≐ apply B (apply F′ w))
  (H-inj : ∀ w → apply H w ≐ (λ _ → 0#) → w ≐ (λ _ → 0#))
  where

  -- The block matrix [[E, H], [C, F′]].
  block : Matrix (W ℕ.+ S) (D ℕ.+ K)
  block i k = [ (λ a → [ E a , H a ]′ (splitAt D k)) , (λ c → [ C c , F′ c ]′ (splitAt D k)) ]′ (splitAt W i)

  private
    module _ (x : Row (D ℕ.+ K)) (ker : Kernel block x) where
      v : Row D
      v i = x (i ↑ˡ K)
      w : Row K
      w j = x (D ↑ʳ j)

      dot-block : ∀ (r₁ : Row D) (r₂ : Row K) →
                  dot (λ k → [ r₁ , r₂ ]′ (splitAt D k)) x ≡ dot r₁ v + dot r₂ w
      dot-block r₁ r₂ = trans (sum-split D K _) (cong₂ _+_
        (sum-cong-≋ {D} (λ i → cong (λ z → [ r₁ , r₂ ]′ z * v i) (FinP.splitAt-↑ˡ D i K)))
        (sum-cong-≋ {K} (λ j → cong (λ z → [ r₁ , r₂ ]′ z * w j) (FinP.splitAt-↑ʳ D K j))))

      top : ∀ a → apply E v a + apply H w a ≡ 0#
      top a = trans (sym (dot-block (E a) (H a)))
        (trans (cong (λ z → dot (λ k → [ (λ a′ → [ E a′ , H a′ ]′ (splitAt D k)) , (λ c → [ C c , F′ c ]′ (splitAt D k)) ]′ z) x)
                     (sym (FinP.splitAt-↑ˡ W a S))) (ker (a ↑ˡ S)))

      bottom : ∀ c → apply C v c + apply F′ w c ≡ 0#
      bottom c = trans (sym (dot-block (C c) (F′ c)))
        (trans (cong (λ z → dot (λ k → [ (λ a′ → [ E a′ , H a′ ]′ (splitAt D k)) , (λ c′ → [ C c′ , F′ c′ ]′ (splitAt D k)) ]′ z) x)
                     (sym (FinP.splitAt-↑ʳ W S c))) (ker (W ↑ʳ c)))

      v-zero : v ≐ (λ _ → 0#)
      v-zero i = begin
          v i                                                         ≡⟨ sym (+-identityʳ (v i)) ⟩
          v i + 0#                                                    ≡⟨ cong (v i +_) (sym (apply-0 B bottom i)) ⟩
          v i + apply B (λ c → apply C v c + apply F′ w c) i          ≡⟨ cong (v i +_) (apply-+ B _ _ i) ⟩
          v i + (apply B (apply C v) i + apply B (apply F′ w) i)      ≡⟨ sym (+-assoc _ _ _) ⟩
          (v i + apply B (apply C v) i) + apply B (apply F′ w) i      ≡⟨ cong₂ _+_ (sym (JE v i)) (sym (JH w i)) ⟩
          apply J (apply E v) i + apply J (apply H w) i               ≡⟨ sym (apply-+ J _ _ i) ⟩
          apply J (λ a → apply E v a + apply H w a) i                 ≡⟨ apply-0 J top i ⟩
          0#                                                          ∎
        where open ≡-Reasoning

      w-zero : w ≐ (λ _ → 0#)
      w-zero = H-inj w (λ a → trans (sym (+-identityˡ _))
                 (trans (cong (_+ apply H w a) (sym (apply-0 E v-zero a))) (top a)))

      x-zero : x ≐ (λ _ → 0#)
      x-zero k = go k (splitAt D k) refl
        where
        go : ∀ k → (s : _) → splitAt D k ≡ s → x k ≡ 0#
        go k (inj₁ i) e = trans (cong x (trans (sym (FinP.join-splitAt D K k)) (cong (Fin.join D K) e))) (v-zero i)
        go k (inj₂ j) e = trans (cong x (trans (sym (FinP.join-splitAt D K k)) (cong (Fin.join D K) e))) (w-zero j)

  jet-count : D ℕ.+ K ≤ W ℕ.+ S
  jet-count = injective-≤ block x-zero
