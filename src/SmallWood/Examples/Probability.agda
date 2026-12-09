{-# OPTIONS --safe --without-K #-}
-- Unequal branch sizes. The verifier flips a coin; on true the
-- interaction ends, on false it flips a second coin. Uniform sampling at
-- every node gives the three leaves probabilities 1/2, 1/4, 1/4
-- (`leaf-t`, `leaf-ft`, `leaf-ff`), not 1/3 each as a uniform choice
-- among the three challenge sequences would.
module SmallWood.Examples.Probability where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _/_)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import SmallWood.Interaction
open import SmallWood.Probability

second : Bool → Spec
second true = done
second false = challenge Bool (λ _ → done)

coins : Spec
coins = challenge Bool second

prover : Strategy coins ⊤
prover true = tt
prover false = λ _ → tt

flips : Enum⁺ coins
flips = (true , false ∷ []) , λ { true → tt ; false → (true , false ∷ []) , λ _ → tt }

-- The indicator of a leaf.
is : Transcript coins → Transcript coins → ℚ
is (true , tt) (true , tt) = 1ℚ
is (false , true , tt) (false , true , tt) = 1ℚ
is (false , false , tt) (false , false , tt) = 1ℚ
is _ _ = 0ℚ

Pr-leaf : Transcript coins → ℚ
Pr-leaf leaf = expect coins prover (uniformLaw coins flips) (λ t _ → is leaf t)

leaf-t : Pr-leaf (true , tt) ≡ ½
leaf-t = refl

leaf-ft : Pr-leaf (false , true , tt) ≡ + 1 / 4
leaf-ft = refl

leaf-ff : Pr-leaf (false , false , tt) ≡ + 1 / 4
leaf-ff = refl
