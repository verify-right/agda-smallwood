{-# OPTIONS --safe --without-K #-}
-- Masking a two-round transcript over the additive group of F₅ with
-- masks tₖ = k + 1. Messages 2 and 4 become 3 and 6 ≡ 1; challenges stay.
module SmallWood.Examples.Transcript where

open import Data.Nat.Base using (ℕ; suc; _%_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import SmallWood.Examples.F5 using (K)
open import SmallWood.Transcript (CommutativeRing.+-group K) ℕ

masks : ℕ → ℕ
masks k = suc k

transcript : Transcript
transcript = (2 , 0) ∷ (4 , 1) ∷ []

-- Canonical residues of the masked messages, and the unchanged challenges.
masked-messages : map (λ round → proj₁ round % 5) (mask masks 0 transcript) ≡ 3 ∷ 1 ∷ []
masked-messages = refl

masked-challenges : map proj₂ (mask masks 0 transcript) ≡ 0 ∷ 1 ∷ []
masked-challenges = refl

recovered : unmask masks 0 (mask masks 0 transcript) ≋ transcript
recovered = unmask-mask masks 0 transcript
