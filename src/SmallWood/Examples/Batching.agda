{-# OPTIONS --safe --without-K #-}
-- Merging two claims over F₅ with error vector e = (0, 3). The second
-- coordinate has inverse 2, so 5 of the 25 coefficient pairs γ cancel the
-- error: probability 5/25 = 1/5.
module SmallWood.Examples.Batching where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import SmallWood.Examples.F5 using (K; residues)
import SmallWood.Batching K residues as Batching

errors : Fin 2 → ℕ
errors zero = 0
errors (suc zero) = 3

open Batching.Merge errors (suc zero) 2 refl

cancelling : Fibres.fibre 0 ≡ 5
cancelling = refl

cancelling-proved : Fibres.fibre 0 * 5 ≡ 25
cancelling-proved = cancel-count
