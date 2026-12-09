{-# OPTIONS --safe --without-K #-}
-- The linearization round as a round-by-round transition (ePrint
-- 2026/2880, §3.2; Definition 13, condition 4).
--
-- State before the challenge r: doomed iff some multiplication constraint
-- fails (with the quotient q already sent). State after r: alive iff the
-- prover can still pass, i.e. D(r) = 0 (`Linearization.passes`). With r
-- uniform on the challenges outside the nodes, listed as c ∷ cs:
--   Pr[doomed → alive] ≤ (2m − 1) / (|K| − m)        (`transition`),
-- where |K| − m = |cs| + 1 (`challenges`). This is the probability form of
-- `Linearization.allowed-false-accepts`; the rounded 2m/|K| form under
-- 2m² ≤ |K| remains `Linearization.Constraints.rounded`.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_)
open import Probability.Finite using (Finite)
module SmallWood.LinearizationRBR {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#) where

open CommutativeRing K using (Carrier)
open import Data.Nat.Base as N using (ℕ; suc)
import Data.Nat.Properties as NP
import Data.Bool.Base
open import Data.List.Base as List using (List; _∷_; length)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Empty using (⊥)
open import Data.Rational.Base as ℚ using (_≤_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (uniform; weights; Pr; ofℕ)
import Probability.FixedWeight as FW
open import Polynomial.Dense K using (Poly)
import Polynomial.Roots K as Roots
open import SmallWood.Transition using (keep; count-keep; length-keep; inv; uniform-list-bound)
open import SmallWood.Linearization K FK no-zero-divisors using (module Constraints)
open Finite FK using (elements)

module _ {k} (xs : List Carrier) (nodes : length xs ≡ suc k) (distinct : Roots.Distinct xs)
  (p₁ : Poly (suc k)) (p₂ p₃ : Poly k) where
  open Constraints xs nodes distinct p₁ p₂ p₃

  challenges : ∀ {c cs} → c ∷ cs ≡ keep allowed elements → suc (length cs) ≡ FW.count allowed elements
  challenges eq = P.trans (P.cong length eq) (length-keep allowed elements)

  transition : Any (λ x → Holds x → ⊥) xs → ∀ q c cs → c ∷ cs ≡ keep allowed elements →
    Pr (weights (uniform (length cs))) (λ i → passes q (List.lookup (c ∷ cs) i)) ≤ inv (length cs) ℚ.* ofℕ (suc k N.+ k)
  transition bad q c cs eq = uniform-list-bound (passes q) c cs
    (NP.≤-trans (NP.≤-reflexive (P.trans (P.cong (FW.count (passes q)) eq) (count-keep allowed (passes q) elements)))
      (P.subst (λ m → FW.count (λ r → allowed r Data.Bool.Base.∧ passes q r) elements N.≤ m N.+ k) nodes (proj₂ (allowed-false-accepts bad q))))
    where open import Data.Product.Base using (proj₂)
