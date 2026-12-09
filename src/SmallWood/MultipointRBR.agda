{-# OPTIONS --safe --without-K #-}
-- The opening check at a uniform h-subset as a round-by-round transition
-- (ePrint 2025/1085, Theorems 3 and 7; reused in ePrint 2026/2880,
-- Theorems 4–5).
--
-- State before the challenge: doomed iff the discrepancy D (fixed before
-- the challenge) is a nonzero polynomial of degree ≤ d. State after the
-- h-subset E is drawn: alive iff D vanishes on E (`Check.Pass`). With E
-- uniform among the h-subsets of the N points, listed as c ∷ cs,
--   Pr[doomed → alive] ≤ C(d, h) / C(N, h)       (`transition`),
-- where C(N, h) = |cs| + 1 (`challenges`). This is the probability form of
-- `MultipointCheck.Check.passing-bound` (sampling without replacement).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_)
open import Probability.Finite using (Finite)
module SmallWood.MultipointRBR {ℓf} (F : CommutativeRing 0ℓ ℓf) (FF : Finite (CommutativeRing.setoid F))
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ F (CommutativeRing._*_ F a b) (CommutativeRing.0# F) →
    CommutativeRing._≈_ F a (CommutativeRing.0# F) ⊎ CommutativeRing._≈_ F b (CommutativeRing.0# F)) where

open CommutativeRing F using (Carrier)
open import Data.Nat.Base as N using (ℕ; suc; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.List.Base as List using (List; _∷_; length; tabulate)
open import Relation.Nullary.Negation using (¬_)
open import Data.Rational.Base as ℚ using (_≤_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (uniform; weights; Pr; ofℕ)
import Probability.FixedWeight as FW
open import Probability.DistinctCount using (count-∧)
open import Polynomial.Dense F using (Poly)
open import Polynomial.Roots F using (Distinct; Zero)
open import SmallWood.Transition using (keep; count-keep; length-keep; inv; uniform-list-bound)
open import SmallWood.MultipointCheck F FF no-zero-divisors using (module Check)

-- The h-subsets of N points, as Boolean vectors of weight h.
size-h : ∀ {N} → ℕ → FW.Vector N → _
size-h h v = FW.weight v ≡ᵇ h

module _ {d N} (D : Poly d) (nonzero : ¬ Zero D) (S : Fin N → Carrier) (distinct : Distinct (tabulate S)) where
  open Check D nonzero S distinct

  challenges : ∀ h {c cs} → c ∷ cs ≡ keep (size-h h) (FW.vectors N) → suc (length cs) ≡ FW.choose N h
  challenges h eq = P.trans (P.cong length eq) (P.trans (length-keep (size-h h) (FW.vectors N)) (subsets h))

  transition : ∀ h c cs → c ∷ cs ≡ keep (size-h h) (FW.vectors N) →
    Pr (weights (uniform (length cs))) (λ i → Pass h (List.lookup (c ∷ cs) i)) ≤ inv (length cs) ℚ.* ofℕ (FW.choose d h)
  transition h c cs eq = uniform-list-bound (Pass h) c cs
    (NP.≤-trans (NP.≤-reflexive (P.trans (P.cong (FW.count (Pass h)) eq) (count-keep (size-h h) (Pass h) (FW.vectors N))))
      (NP.≤-trans (count-∧ (size-h h) (Pass h) (FW.vectors N)) (passing-bound h)))
