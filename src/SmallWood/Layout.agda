{-# OPTIONS --safe --without-K #-}
-- Laying a vector of length k·s out as k rows of length s. The layout
-- preserves inner products: ⟨chunks a, chunks x⟩ = ⟨a, x⟩
-- (`inner-chunks`).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
-- `ι` only selects the `SmallWood.SVCS` instance whose `dot` is used.
module SmallWood.Layout {ℓ} (K : CommutativeRing 0ℓ ℓ) {A : Set} (ι : A → CommutativeRing.Carrier K) where

import Data.Nat.Base as N
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; lookup; take; drop)
import Data.Vec.Properties as VecP
open import Relation.Binary.PropositionalEquality as P using (_≡_)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import SmallWood.SVCS K ι using (dot; dot-++)
open import SmallWood.RankOne K using (Matrix; inner)

chunks : ∀ k s → Vec Carrier (k N.* s) → Matrix k s
chunks N.zero s _ = []
chunks (suc k) s v = take s v ∷ chunks k s (drop s v)

private
  dot-sum : ∀ {m} (u v : Vec Carrier m) → sum (λ j → lookup u j * lookup v j) ≈ dot u v
  dot-sum [] [] = refl
  dot-sum (a ∷ u) (b ∷ v) = +-cong refl (dot-sum u v)

inner-chunks : ∀ k s (a x : Vec Carrier (k N.* s)) → inner (chunks k s a) (chunks k s x) ≈ dot a x
inner-chunks N.zero s [] [] = refl
inner-chunks (suc k) s a x = begin
  sum (λ j → lookup (take s a) j * lookup (take s x) j) + _
    ≈⟨ +-cong (dot-sum (take s a) (take s x)) (inner-chunks k s (drop s a) (drop s x)) ⟩
  dot (take s a) (take s x) + dot (drop s a) (drop s x)
    ≈⟨ sym (dot-++ (take s a) (drop s a) (take s x) (drop s x)) ⟩
  dot (take s a ++ drop s a) (take s x ++ drop s x)
    ≡⟨ P.cong₂ dot (VecP.take++drop≡id s a) (VecP.take++drop≡id s x) ⟩
  dot a x ∎

dot-subst : ∀ {p q} (e : p ≡ q) (a x : Vec Carrier p) → dot (P.subst (Vec Carrier) e a) (P.subst (Vec Carrier) e x) ≡ dot a x
dot-subst P.refl a x = P.refl

-- The rows of a matrix, concatenated; `chunks` inverts it.
flatten : ∀ {k s} → Matrix k s → Vec Carrier (k N.* s)
flatten [] = []
flatten (r ∷ M) = r ++ flatten M

chunks-flatten : ∀ k s (M : Matrix k s) → chunks k s (flatten M) ≡ M
chunks-flatten N.zero s [] = P.refl
chunks-flatten (suc k) s (r ∷ M) = P.cong₂ _∷_ (VecP.++-injectiveˡ _ r split) (P.trans (P.cong (chunks k s) (VecP.++-injectiveʳ _ r split)) (chunks-flatten k s M))
  where split = VecP.take++drop≡id s (r ++ flatten M)
