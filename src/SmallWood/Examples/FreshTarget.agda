{-# OPTIONS --safe --without-K #-}
-- `SmallWood.FreshTarget` on collisions: answers in {0, 1, 2, 3}, a fresh
-- answer hits when it equals a known answer (b(k) = k). The strategy
-- queries 0, then 1, then outputs the known label 0. Exactly the 16 tapes
-- of {0..3}³ with answer(1) = answer(0) hit (`collisions`): probability
-- 1/4 = b(0)/4 + b(1)/4. The general bound (b(0) + b(1) + b(2))·4² = 48
-- also covers a fresh output label (`within-bound`).
module SmallWood.Examples.FreshTarget where

open import Data.Nat.Base using (ℕ; _≡ᵇ_; _≤_; _*_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; false)
open import Data.List.Base using (List; []; _∷_; any)
open import Data.Product.Base using (_×_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

answers : List ℕ
answers = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

-- y is a known answer.
collides : List (ℕ × ℕ) → ℕ → ℕ → Bool
collides K x y = any (λ e → proj₂ e ≡ᵇ y) K

open import SmallWood.FreshTarget NP._≟_ answers collides (λ k → k)
open import Probability.RandomOracle NP._≟_ answers (λ _ _ → false) 0 using (Strategy; done; query)

strategy : Strategy
strategy = query 0 (λ _ → query 1 (λ _ → done 0))

collisions : hits 3 [] strategy ≡ 16
collisions = refl

within-bound : hits 3 [] strategy ≤ budget 0 3 * 16
within-bound = toWitness {a? = hits 3 [] strategy NP.≤? budget 0 3 * 16} _
