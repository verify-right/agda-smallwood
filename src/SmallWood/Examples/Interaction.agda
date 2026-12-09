{-# OPTIONS --safe --without-K #-}
-- Executable use of `SmallWood.Interaction`: a two-step reduction.
--
-- Step 1 (`halve`): statement x, witness w with w + w = x. The prover
-- sends w; the next statement is the flag [w + w = x] together with the
-- public challenge-free claim.
-- Step 2 (`echo`): the verifier sends a challenge c ∈ ℕ; the prover
-- returns c; the next statement keeps the flag only if the echo matches.
-- `complete` follows from `compose-complete`; `example-run` executes the
-- composed protocol.
module SmallWood.Examples.Interaction where

open import Data.Nat.Base using (ℕ; _+_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import SmallWood.Interaction

-- n ≡ᵇ n computes to true.
≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
≡ᵇ-refl ℕ.zero = refl
≡ᵇ-refl (ℕ.suc n) = ≡ᵇ-refl n

Halves : ℕ → ℕ → Set
Halves x w = w + w ≡ x

Accepted : Bool → ⊤ → Set
Accepted b _ = b ≡ true

halve : Reduction ℕ ℕ Bool ⊤
halve = record
  { spec = λ _ → send ℕ (λ _ → done)
  ; prover = λ _ w → w , tt
  ; verify = λ { x (m , tt) → (m + m) ≡ᵇ x } }

halve-complete : Complete Halves Accepted halve
halve-complete x w rel (m , tt) tt (refl , refl) = P.subst (λ y → ((w + w) ≡ᵇ y) ≡ true) rel (≡ᵇ-refl (w + w))

echo : Reduction Bool ⊤ Bool ⊤
echo = record
  { spec = λ _ → challenge ℕ (λ _ → send ℕ (λ _ → done))
  ; prover = λ _ _ c → c , tt
  ; verify = λ { b (c , m , tt) → b ∧ (c ≡ᵇ m) } }

echo-complete : Complete Accepted Accepted echo
echo-complete .true tt refl (c , .c , tt) tt (refl , refl) = ≡ᵇ-refl c

complete : Complete Halves Accepted (halve ▹ echo)
complete = compose-complete {R₂ = Accepted} {R₃ = Accepted} halve echo halve-complete echo-complete

-- Run with x = 6, w = 3 and challenge 7: the verifier accepts.
example-run : let r = halve ▹ echo
                  out = run (Reduction.spec r 6) (Reduction.prover r 6 3) (λ _ → 7 , λ _ → tt)
              in Reduction.verify r 6 (Data.Product.Base.proj₁ out) ≡ true
example-run = refl
