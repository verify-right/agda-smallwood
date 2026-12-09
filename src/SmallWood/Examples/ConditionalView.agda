{-# OPTIONS --safe --without-K #-}
-- Nonzero-error regression for `Probability.Distance.good-view-bound`.
--
-- Over F₅ (indices Fin 5, arithmetic mod 5), r and m are uniform and
-- independent. The real view is (r, w + r·m), the simulated view is
-- (r, y) with y uniform. For r ≠ 0 the two conditional laws agree; at
-- r = 0 the real answer is the constant w. The bound gives error at most
-- Pr[r = 0] = 1/5; the test "r = 0 and answer = w" has error exactly
-- 4/25 (= (q − 1)/q²), so the error is genuinely nonzero.
module SmallWood.Examples.ConditionalView where

open import Data.Nat.Base using (ℕ; _+_; _*_; _%_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
open import Data.Fin.Properties using (_≟_)
import Data.Nat.DivMod as DM
open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; _/_; _≤_)
import Data.Integer.Base as ℤ
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational
open import Probability.Distance using (retain; good-view-bound)

F₅ = Fin 5

-- a + b·c mod 5.
affine : F₅ → F₅ → F₅ → F₅
affine a b c = fromℕ< (DM.m%n<n (toℕ a + toℕ b * toℕ c) 5)

challenge : Distribution 5
challenge = uniform 4

real : F₅ → F₅ → Distribution 5
real w r = pushforward (affine w r) (uniform 4)

sim : F₅ → Distribution 5
sim _ = uniform 4

good : F₅ → Bool
good r = not (does (r ≟ zero))

-- For r ≠ 0, r·m is a bijection, so the real answer is uniform.
same : ∀ w r → good r ≡ true → ∀ a → weights (real w r) a ≡ weights (sim r) a
same zero (suc zero) _ zero = refl
same zero (suc zero) _ (suc zero) = refl
same zero (suc zero) _ (suc (suc zero)) = refl
same zero (suc zero) _ (suc (suc (suc zero))) = refl
same zero (suc zero) _ (suc (suc (suc (suc zero)))) = refl
same zero (suc (suc zero)) _ zero = refl
same zero (suc (suc zero)) _ (suc zero) = refl
same zero (suc (suc zero)) _ (suc (suc zero)) = refl
same zero (suc (suc zero)) _ (suc (suc (suc zero))) = refl
same zero (suc (suc zero)) _ (suc (suc (suc (suc zero)))) = refl
same zero (suc (suc (suc zero))) _ zero = refl
same zero (suc (suc (suc zero))) _ (suc zero) = refl
same zero (suc (suc (suc zero))) _ (suc (suc zero)) = refl
same zero (suc (suc (suc zero))) _ (suc (suc (suc zero))) = refl
same zero (suc (suc (suc zero))) _ (suc (suc (suc (suc zero)))) = refl
same zero (suc (suc (suc (suc zero)))) _ zero = refl
same zero (suc (suc (suc (suc zero)))) _ (suc zero) = refl
same zero (suc (suc (suc (suc zero)))) _ (suc (suc zero)) = refl
same zero (suc (suc (suc (suc zero)))) _ (suc (suc (suc zero))) = refl
same zero (suc (suc (suc (suc zero)))) _ (suc (suc (suc (suc zero)))) = refl
same (suc zero) (suc zero) _ zero = refl
same (suc zero) (suc zero) _ (suc zero) = refl
same (suc zero) (suc zero) _ (suc (suc zero)) = refl
same (suc zero) (suc zero) _ (suc (suc (suc zero))) = refl
same (suc zero) (suc zero) _ (suc (suc (suc (suc zero)))) = refl
same (suc zero) (suc (suc zero)) _ zero = refl
same (suc zero) (suc (suc zero)) _ (suc zero) = refl
same (suc zero) (suc (suc zero)) _ (suc (suc zero)) = refl
same (suc zero) (suc (suc zero)) _ (suc (suc (suc zero))) = refl
same (suc zero) (suc (suc zero)) _ (suc (suc (suc (suc zero)))) = refl
same (suc zero) (suc (suc (suc zero))) _ zero = refl
same (suc zero) (suc (suc (suc zero))) _ (suc zero) = refl
same (suc zero) (suc (suc (suc zero))) _ (suc (suc zero)) = refl
same (suc zero) (suc (suc (suc zero))) _ (suc (suc (suc zero))) = refl
same (suc zero) (suc (suc (suc zero))) _ (suc (suc (suc (suc zero)))) = refl
same (suc zero) (suc (suc (suc (suc zero)))) _ zero = refl
same (suc zero) (suc (suc (suc (suc zero)))) _ (suc zero) = refl
same (suc zero) (suc (suc (suc (suc zero)))) _ (suc (suc zero)) = refl
same (suc zero) (suc (suc (suc (suc zero)))) _ (suc (suc (suc zero))) = refl
same (suc zero) (suc (suc (suc (suc zero)))) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc zero)) (suc zero) _ zero = refl
same (suc (suc zero)) (suc zero) _ (suc zero) = refl
same (suc (suc zero)) (suc zero) _ (suc (suc zero)) = refl
same (suc (suc zero)) (suc zero) _ (suc (suc (suc zero))) = refl
same (suc (suc zero)) (suc zero) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc zero)) (suc (suc zero)) _ zero = refl
same (suc (suc zero)) (suc (suc zero)) _ (suc zero) = refl
same (suc (suc zero)) (suc (suc zero)) _ (suc (suc zero)) = refl
same (suc (suc zero)) (suc (suc zero)) _ (suc (suc (suc zero))) = refl
same (suc (suc zero)) (suc (suc zero)) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc zero)) (suc (suc (suc zero))) _ zero = refl
same (suc (suc zero)) (suc (suc (suc zero))) _ (suc zero) = refl
same (suc (suc zero)) (suc (suc (suc zero))) _ (suc (suc zero)) = refl
same (suc (suc zero)) (suc (suc (suc zero))) _ (suc (suc (suc zero))) = refl
same (suc (suc zero)) (suc (suc (suc zero))) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc zero)) (suc (suc (suc (suc zero)))) _ zero = refl
same (suc (suc zero)) (suc (suc (suc (suc zero)))) _ (suc zero) = refl
same (suc (suc zero)) (suc (suc (suc (suc zero)))) _ (suc (suc zero)) = refl
same (suc (suc zero)) (suc (suc (suc (suc zero)))) _ (suc (suc (suc zero))) = refl
same (suc (suc zero)) (suc (suc (suc (suc zero)))) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc (suc zero))) (suc zero) _ zero = refl
same (suc (suc (suc zero))) (suc zero) _ (suc zero) = refl
same (suc (suc (suc zero))) (suc zero) _ (suc (suc zero)) = refl
same (suc (suc (suc zero))) (suc zero) _ (suc (suc (suc zero))) = refl
same (suc (suc (suc zero))) (suc zero) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc (suc zero))) (suc (suc zero)) _ zero = refl
same (suc (suc (suc zero))) (suc (suc zero)) _ (suc zero) = refl
same (suc (suc (suc zero))) (suc (suc zero)) _ (suc (suc zero)) = refl
same (suc (suc (suc zero))) (suc (suc zero)) _ (suc (suc (suc zero))) = refl
same (suc (suc (suc zero))) (suc (suc zero)) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc (suc zero))) (suc (suc (suc zero))) _ zero = refl
same (suc (suc (suc zero))) (suc (suc (suc zero))) _ (suc zero) = refl
same (suc (suc (suc zero))) (suc (suc (suc zero))) _ (suc (suc zero)) = refl
same (suc (suc (suc zero))) (suc (suc (suc zero))) _ (suc (suc (suc zero))) = refl
same (suc (suc (suc zero))) (suc (suc (suc zero))) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) _ zero = refl
same (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) _ (suc zero) = refl
same (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) _ (suc (suc zero)) = refl
same (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) _ (suc (suc (suc zero))) = refl
same (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc (suc (suc zero)))) (suc zero) _ zero = refl
same (suc (suc (suc (suc zero)))) (suc zero) _ (suc zero) = refl
same (suc (suc (suc (suc zero)))) (suc zero) _ (suc (suc zero)) = refl
same (suc (suc (suc (suc zero)))) (suc zero) _ (suc (suc (suc zero))) = refl
same (suc (suc (suc (suc zero)))) (suc zero) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc (suc (suc zero)))) (suc (suc zero)) _ zero = refl
same (suc (suc (suc (suc zero)))) (suc (suc zero)) _ (suc zero) = refl
same (suc (suc (suc (suc zero)))) (suc (suc zero)) _ (suc (suc zero)) = refl
same (suc (suc (suc (suc zero)))) (suc (suc zero)) _ (suc (suc (suc zero))) = refl
same (suc (suc (suc (suc zero)))) (suc (suc zero)) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc zero))) _ zero = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc zero))) _ (suc zero) = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc zero))) _ (suc (suc zero)) = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc zero))) _ (suc (suc (suc zero))) = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc zero))) _ (suc (suc (suc (suc zero)))) = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc (suc zero)))) _ zero = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc (suc zero)))) _ (suc zero) = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc (suc zero)))) _ (suc (suc zero)) = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc (suc zero)))) _ (suc (suc (suc zero))) = refl
same (suc (suc (suc (suc zero)))) (suc (suc (suc (suc zero)))) _ (suc (suc (suc (suc zero)))) = refl

-- The joint error is at most Pr[r = 0] = 1/5, for every witness and test.
bound : ∀ w (T : F₅ → F₅ → Bool) →
  ℚ.∣ E₂ (retain (weights challenge) (λ r → weights (real w r))) (λ i j → indicator (T i j))
    ℚ.- E₂ (retain (weights challenge) (λ r → weights (sim r))) (λ i j → indicator (T i j)) ∣ ≤ ℤ.+ 1 / 5
bound w T = good-view-bound (weights challenge) (λ r → weights (real w r)) (λ r → weights (sim r)) (nonneg challenge)
  (λ r → nonneg (real w r) , normalized (real w r)) (λ r → nonneg (sim r) , normalized (sim r)) good (same w) T

-- The test "r = 0 and answer = w" has error 4/25 at witness w.
test : F₅ → F₅ → F₅ → Bool
test w r a = does (r ≟ zero) ∧ does (a ≟ w)

error : ∀ w → E₂ (retain (weights challenge) (λ r → weights (real w r))) (λ i j → indicator (test w i j))
          ℚ.- E₂ (retain (weights challenge) (λ r → weights (sim r))) (λ i j → indicator (test w i j)) ≡ ℤ.+ 4 / 25
error zero = refl
error (suc zero) = refl
error (suc (suc zero)) = refl
error (suc (suc (suc zero))) = refl
error (suc (suc (suc (suc zero)))) = refl
