{-# OPTIONS --safe --without-K #-}
-- Soundness of Compiler 1 for the sum-check SC-IP with SmallWood-LCS over
-- the interactive DECS (ePrint 2026/2880, Theorem 2 for Fig. 5).
--
-- `sumcheck-decs-sound`: for every claimed sum x and every prover,
--   Pr[accept ∧ Σ w_ext ≠ x]
--     ≤ (C(N, dP + 2)/|K|^η + ε_H) + (n/|K| + (0 + (1/|K| + C(dQ, h)/C(N, h)))),
-- with challenges uniform on K (sum-check rounds, batching), Γ uniform on
-- (K^(n+2))^η and E uniform among the h-subsets of the N DECS points.
-- Proved: every algebraic stage (DECS degree test, sum-check, CBIP
-- masking, identity linearization, LCS batching and openings) and their
-- composition.
-- Assumed (`DECSDegree.HashTable`): leaf contents recovered from the root,
-- correct outside a hash-bad event of probability ≤ ε_H (cryptographic,
-- random-oracle model in the paper). Specializations: F = K, witness
-- values in K.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Sum.Base using (_⊎_)
open import Data.Product.Base using (Σ; _×_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; _++_)
open import Data.List.Base as List using (List)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
import Polynomial.Newton
import SmallWood.Merkle
module SmallWood.Compiler1SumcheckDECS {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (inverse : let open CommutativeRing K in ∀ x → ¬ x ≈ 0# → Σ Carrier (λ u → x * u ≈ 1#))
  (nontrivial : ¬ CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))
  -- Sum-check: n variables, ρ extra trace entries; K listed as c ∷ cs.
  (ρ nsc : ℕ) (c : CommutativeRing.Carrier K) (cs : List (CommutativeRing.Carrier K)) (all : c List.∷ cs ≡ Finite.elements FK)
  -- LCS and DECS parameters.
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω)
  (η hM : ℕ) (𝔼 : Vec (CommutativeRing.Carrier K) (SmallWood.Merkle.leaves hM))
  {Digest Seed : Set} (_≟ᴰ_ : DecidableEquality Digest) (node : Digest → Digest → Digest)
  (leaf : (Vec (CommutativeRing.Carrier K) n × (CommutativeRing.Carrier K × CommutativeRing.Carrier K)) → Vec (CommutativeRing.Carrier K) η →
          Fin (SmallWood.Merkle.leaves hM) → Seed → Digest) where

import Data.Nat.Base as N
open import Function.Base using (id)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (0ℚ)
import Data.Rational.Properties as QP

open CommutativeRing K using (Carrier)
open Finite FK using (_≟_)

open import SmallWood.Sumcheck K ρ using (size; module Protocol)
open Protocol nsc using (shape; sumcheck; vsum)
open import SmallWood.CBIP K {Carrier} id (size nsc) ρ using (total)
import SmallWood.Compiler1 K _≟_ {Carrier} id (size nsc) ρ as C
import SmallWood.SumcheckSoundness K FK no-zero-divisors ρ nsc as SS
import SmallWood.SumcheckCBIP K FK no-zero-divisors ρ nsc as SC
open import SmallWood.Compiler1Concrete K FK no-zero-divisors nontrivial using (module SumcheckCompiler)
module SCC = SumcheckCompiler ρ nsc c cs all
import SmallWood.Compiler1DECS K FK no-zero-divisors inverse (size nsc) ρ n s₀ s′ Ω Ω′ units units-Ω η hM 𝔼 _≟ᴰ_ node leaf as D
import SmallWood.LCS K _≟_ n s₀ s′ Ω Ω′ units units-Ω as L
import SmallWood.LCSDECSExtraction K FK n s₀ s′ Ω Ω′ units units-Ω η hM 𝔼 _≟ᴰ_ node leaf as LX

module _ (fits : size nsc N.+ (total (shape nsc) N.+ ρ) ≡ n N.* L.s) where
  private
    τ = total (shape nsc) N.+ ρ
    module DP = D.Compiler sumcheck (SC.samplers c cs all nsc) fits (C.linear-only {τ})

  open DP public using (compiler1-decs; ε-P)

  -- Γ uniform: its rows listed as γ₀ ∷ γs; |K|^η = suc qη.
  module _ apart γ₀ γs γ-all qη pos where
    module FD = LX.FromDegree no-zero-divisors inverse apart γ₀ γs γ-all qη pos

    module _ {ε-H} (H : FD.DD.HashTable ε-H) distinct h e es E-listing where
      private
        module DT = DP.Soundness FD.DD.σ {FD.ε-deg ℚ.+ ε-H} (FD.extraction H) distinct h e es E-listing (λ _ → tt)
        module T = DT.Theorem (λ x w → vsum w ≟ x) SS.holds? SCC.ε-ip 0ℚ SCC.0≤ε-ip QP.≤-refl SCC.ip-sound SCC.lin-sound

      open DT public using (ext)
      open T public using (law) renaming (compiler1-decs-sound to sumcheck-decs-sound)
