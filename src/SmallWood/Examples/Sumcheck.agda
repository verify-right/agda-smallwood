{-# OPTIONS --safe --without-K #-}
-- Compiler 1 over the two-variable sum-check, over F₅.
--
-- w = (1, 2, 3, 4) is the table of w̃ on {0,1}², and Σ w = 10 ≡ 0, so the
-- claim is x = 0. The run uses trace masks (1, 2, 3, 4) and challenges
-- r = (2, 3). `accepts-revealing` and `accepts-blind` check the verdict
-- by computation. `sumcheck-accepts` checks that agda-sumcheck's Boolean
-- verifier accepts the unmasked honest run (r = (2, 3)), by computation;
-- `SmallWood.SumcheckVerifier.honest-accepted` proves this for every run.
module SmallWood.Examples.Sumcheck where

import Data.Nat.Properties as NP
open import Function.Base using (id)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (true)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import SmallWood.Examples.F5 using (K; residues)
open import Probability.Finite using (Finite)
open import SmallWood.Interaction
open import SmallWood.Commitment

open CommutativeRing K
open import SmallWood.Sumcheck K 0
open Protocol 2 using (Sum; shape; honest; sumcheck)
open import SmallWood.SVCS K {Carrier} id
open import SmallWood.CBIP K {Carrier} id 4 0 using (messages; coins; rounds)
open import SmallWood.Compiler1 K (Finite._≟_ residues) {Carrier} id 4 0
open import SmallWood.SumcheckVerifier K (Finite._≟_ residues) 0 2 using (oracle; pairs; challenges)
open import Ring.FromRing K (Finite._≟_ residues) id (λ x → refl {x}) using (operations)
open import Ring.Verifier using (verify)

Z = Witness 4 4
Query = Form 4 4 × Carrier

complete : ∀ {Rand} (sc : Scheme Z Rand Query Carrier) → (meaning : ∀ z q → Scheme.answer sc z q ≡ apply 4 4 (proj₁ q) z) →
  Complete (λ x zρ → Sum x (proj₁ (proj₁ zρ))) (λ b _ → b ≡ true) (compiler1 sumcheck sc meaning linear-only linear-only-complete)
complete sc meaning = compiler1-complete sumcheck sc meaning linear-only linear-only-complete

revealing-lcs : Scheme Z ⊤ Query Carrier
revealing-lcs = revealing NP._≟_ (λ z q → apply 4 4 (proj₁ q) z)

blind-lcs : Scheme Z ⊤ Query Carrier
blind-lcs = blind (λ z q → apply 4 4 (proj₁ q) z)

w : Vec Carrier 4
w = 1 ∷ 2 ∷ 3 ∷ 4 ∷ []

private
  verdict : (sc : Scheme Z ⊤ Query Carrier) → (∀ z q → Scheme.answer sc z q ≡ apply 4 4 (proj₁ q) z) → _
  verdict sc meaning =
    let r = compiler1 sumcheck sc meaning linear-only linear-only-complete
    in Reduction.verify r 0 (proj₁ (run (Reduction.spec r 0) (Reduction.prover r 0 ((w , 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) , tt)) (λ _ → λ _ → 2 , λ _ → 3 , λ _ → λ _ → λ _ → tt)))

  honest-run = proj₁ (run (rounds (shape 2)) (honest 2 w) (λ _ → 2 , λ _ → 3 , tt))

accepts-revealing : verdict revealing-lcs (λ _ _ → P.refl) ≡ true
accepts-revealing = P.refl

accepts-blind : verdict blind-lcs (λ _ _ → P.refl) ≡ true
accepts-blind = P.refl

sumcheck-accepts : verify operations (oracle w) 2 0 (pairs 2 (messages (shape 2) honest-run)) (challenges 2 (coins (shape 2) honest-run)) ≡ true
sumcheck-accepts = P.refl

------------------------------------------------------------------------
-- Counting semantics: over all 25 challenge pairs r ∈ F₅², Compiler 1
-- with the blind scheme accepts every run (`SmallWood.Semantics`).

open import SmallWood.Semantics using (Enum; weigh; mass; [_])
open import Data.List.Base using (List; _∷_; [])

F5s : List Carrier
F5s = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []

private
  blind-run = compiler1 sumcheck blind-lcs (λ _ _ → P.refl) linear-only linear-only-complete

  enum : Enum (Reduction.spec blind-run 0)
  enum = λ _ → λ _ → F5s , λ _ → λ _ → F5s , λ _ → λ _ → λ _ → λ _ → tt

accepted-25 : weigh (Reduction.spec blind-run 0) (Reduction.prover blind-run 0 ((w , 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) , tt)) enum
                (λ t _ → [ Reduction.verify blind-run 0 t ]) ≡ 25
accepted-25 = P.refl
