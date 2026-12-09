{-# OPTIONS --safe --without-K #-}
-- Zero-padding a coefficient vector to a longer length keeps its values
-- under Horner evaluation (`eval-pad`).
open import Algebra.Bundles using (CommutativeRing)
module SmallWood.CoefficientPad {c ℓ} (K : CommutativeRing c ℓ) where

open import Data.Nat.Base using (zero; suc; _≤_; z≤n; s≤s)
open import Data.Vec.Base using (Vec; []; _∷_; replicate)

open CommutativeRing K
open import Polynomial.Vector semiring using (eval)

pad : ∀ {w m} → w ≤ m → Vec Carrier w → Vec Carrier m
pad z≤n [] = replicate _ 0#
pad (s≤s le) (x ∷ xs) = x ∷ pad le xs

eval-zeros : ∀ m x → eval (replicate m 0#) x ≈ 0#
eval-zeros zero x = refl
eval-zeros (suc m) x = trans (+-cong refl (trans (*-cong refl (eval-zeros m x)) (zeroʳ x))) (+-identityʳ 0#)

eval-pad : ∀ {w m} (le : w ≤ m) xs x → eval (pad le xs) x ≈ eval xs x
eval-pad {m = m} z≤n [] x = eval-zeros m x
eval-pad (s≤s le) (a ∷ xs) x = +-cong refl (*-cong refl (eval-pad le xs x))
