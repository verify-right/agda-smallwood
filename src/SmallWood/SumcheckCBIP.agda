{-# OPTIONS --safe --without-K #-}
-- Soundness of the sum-check SC-IP run in the CBIP paradigm
-- (ePrint 2026/2880, Lemma 3 applied to Fig. 5).
--
-- `cbip-sumcheck-sound`: if Σ w ≠ x, then for every masked prover, every
-- mask μ and every extra trace part r, the SVCS instance produced by the
-- CBIP stage is satisfied by (w, μ ++ r) with probability at most n/|K|,
-- challenges uniform on K. Proof: `SumcheckSoundness.sound` transferred
-- along unmasking by `CBIPSoundness.cbip-sound`.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_)
open import Probability.Finite using (Finite)
module SmallWood.SumcheckCBIP {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (ρ n : ℕ) where

import Data.Nat.Base as N
open import Function.Base using (id)
import Level
open import Data.Unit.Base using (tt)
open import Data.List.Base as List using (List)
open import Data.Vec.Base using (Vec; _++_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (Dec; does; _×-dec_)
import Data.List.Relation.Unary.All as LAll
import Data.Vec.Relation.Unary.All as VAll
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (_≤_)
open import Probability.Rational using (indicator; ofℕ)
open import SmallWood.Interaction using (Strategy; Transcript)
open import SmallWood.Probability using (expect)
open import SmallWood.Transition using (listSampler)
open import SmallWood.Sumcheck K ρ
open Protocol n
open import SmallWood.SVCS K {CommutativeRing.Carrier K} id
open import SmallWood.CBIP K {CommutativeRing.Carrier K} id (size n) ρ
import SmallWood.CBIPSoundness K {CommutativeRing.Carrier K} id (size n) ρ as CS
import SmallWood.SumcheckSoundness K FK no-zero-divisors ρ n as SS

open CommutativeRing K
open Finite FK using (_≟_; elements)

module _ (c : Carrier) (cs : List Carrier) (all : c List.∷ cs ≡ elements) where

  samplers : ∀ k → CS.Samplers (shape k)
  samplers ℕ.zero = Level.lift tt
  samplers (ℕ.suc k) = listSampler c cs , samplers k

  -- The sum-check law is the public-coin law of these samplers.
  law-public : ∀ k → SS.law c cs all k ≡ CS.publicCoin (shape k) (samplers k)
  law-public ℕ.zero = P.refl
  law-public (ℕ.suc k) = P.cong (λ l → λ _ → listSampler c cs , λ _ → l) (law-public k)

  sat? : ∀ x w (μ : Vec Carrier (total (shape n))) r t̄ →
    Dec (Satisfies (size n) (total (shape n) N.+ ρ) (instance′ {sh = shape n} (checks x (coins (shape n) t̄)) (messages (shape n) t̄)) (w , μ ++ r))
  sat? x w μ r t̄ = LAll.all? (λ e → _ ≟ _) _ ×-dec VAll.all? (λ f → _ ≟ _) _

  cbip-sumcheck-sound : ∀ x w → ¬ Sum x w → ∀ μ r {B} (P̄ : Strategy (rounds (shape n)) B) →
    expect (rounds (shape n)) P̄ (CS.publicCoin (shape n) (samplers n)) (λ t̄ _ → indicator (does (sat? x w μ r t̄)))
      ≤ ofℕ n ℚ.* SS.ε c cs all
  cbip-sumcheck-sound x w ¬sum μ r P̄ =
    CS.cbip-sound sumcheck (samplers n) x w (SS.holds? x w) μ r (sat? x w μ r)
      (λ P → P.subst (λ l → expect (rounds (shape n)) P l (λ t _ → indicator (does (SS.holds? x w t))) ≤ ofℕ n ℚ.* SS.ε c cs all) (law-public n)
               (SS.sound c cs all x w ¬sum P)) P̄
