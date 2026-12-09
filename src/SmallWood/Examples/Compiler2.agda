{-# OPTIONS --safe --without-K #-}
-- Compiler 2 end to end over F₅: the two-variable sum-check, SmallWood-MPCS
-- on w and SmallWood-LCS on t, each over the revealing test DECS.
--
-- w = (1, 2, 3, 4) (Σ w = 0 in F₅), laid out as 2 rows of 2 by
-- `SumcheckRankOne.rows 1 1`; the trace t ∈ F₅⁴ (ρ = 0) as 2 rows of 2.
-- Both commitments use Ω = (1, 2), Ω′ = (3). The run uses trace masks
-- (1, 2, 3, 4), sum-check challenges r = (2, 3), MPCS challenges γ = 2
-- and E = (4), LCS challenges γ = (1, 2, 3) and E = (0). The pivot is
-- (0, 0). `accepts` checks the verdict by computation. The revealing DECS
-- is binding but not hiding; it tests completeness only.
module SmallWood.Examples.Compiler2 where

import Data.Nat.Properties as NP
import Data.Nat.Base as N
import Data.Vec.Properties as VecP
import Data.Product.Properties as ProdP
open import Function.Base using (id)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (true)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.List.Base as List using (List)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import SmallWood.Examples.F5 using (K; residues)
open import Probability.Finite using (Finite)
open import SmallWood.Interaction using (Reduction; run)
open import SmallWood.Commitment using (Scheme; revealing)
open import Polynomial.Dense K using (Poly; con; _▹_)
open import SmallWood.Examples.LCS using (Ω; Ω′; units; units-Ω)

open CommutativeRing K
open import SmallWood.Sumcheck K 0 using (module Protocol)
open Protocol 2 using (sumcheck)
open import SmallWood.SumcheckRankOne K 0 1 1 using (rows; rows-inner; ranked)
open import SmallWood.RankOne K using (RankLeOne)
open import SmallWood.Compiler1 K (Finite._≟_ residues) {Carrier} id 4 0 using (linear-only)
open import SmallWood.Compiler2 K (Finite._≟_ residues) {Carrier} id 4 0 using (linear-only-on)
open import SmallWood.LCS K (Finite._≟_ residues) 2 1 1 Ω Ω′ units units-Ω using (DecsData; Evaluations; evaluations)
open import SmallWood.Compiler2SmallWood K (Finite._≟_ residues) {Carrier} id 4 0 2 1 1 Ω Ω′ units units-Ω 2 1 1 Ω Ω′ units units-Ω

decs : Scheme DecsData ⊤ Carrier Evaluations
decs = revealing (ProdP.≡-dec (VecP.≡-dec NP._≟_) NP._≟_) evaluations

pipeline = compiler2-smallwood sumcheck (rows 1 1) (rows-inner 1 1) (λ _ → F.zero , F.zero) ranked P.refl
  id decs (λ _ _ → P.refl) id decs (λ _ _ → P.refl) (linear-only {4}) (linear-only-on sumcheck (λ a → RankLeOne (rows 1 1 a)))

private
  M : Poly 3
  M = 1 ▹ (2 ▹ (0 ▹ con 4))

  verdict =
    let z = (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) , (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
        R = (1 ∷ []) ∷ (2 ∷ []) ∷ []
    in Reduction.verify pipeline 0 (proj₁ (run (Reduction.spec pipeline 0) (Reduction.prover pipeline 0 (z , (R , M , tt) , (R , M , tt)))
         (λ _ → λ _ → 2 , λ _ → 3 , λ _ → λ _ → λ _ →
           λ _ → 2 , λ _ → (4 List.∷ List.[]) , λ _ → λ _ → 2 , λ _ → (4 List.∷ List.[]) , λ _ → λ _ → 2 , λ _ → (4 List.∷ List.[]) , λ _ → (1 ∷ 2 ∷ 3 ∷ []) , λ _ → (0 List.∷ List.[]) , λ _ → tt)))

accepts : verdict ≡ true
accepts = P.refl

------------------------------------------------------------------------
-- The same run with the Merkle DECS of Fig. 4 for both commitments:
-- domain 𝔼 = (0, 1, 2, 3), η = 1, Γ = (1, 2, 3, 4) (for M₁, M₂, P₁,
-- P₂), DECS mask 2 + X², seeds (5, 6, 7, 8), toy hash functions on ℕ
-- (node a b = a + 2b, leaf((v, (x₁, x₂)), m, j, ρ) = x₁ + ρ). The MPCS
-- opens index 3 and the LCS index 0.

𝔼 : Vec Carrier 4
𝔼 = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

open import SmallWood.LCSDECS K (Finite._≟_ residues) 2 1 1 Ω Ω′ units units-Ω 1 2 𝔼
  NP._≟_ (λ a b → a N.+ 2 N.* b) (λ vx _ _ ρ → proj₁ (proj₂ vx) N.+ ρ) using (decs-lcs; meaning)

pipeline-merkle = compiler2-smallwood sumcheck (rows 1 1) (rows-inner 1 1) (λ _ → F.zero , F.zero) ranked P.refl
  (lookup 𝔼) (decs-lcs ((1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ∷ [])) (meaning ((1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ∷ [])) (lookup 𝔼) (decs-lcs ((1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ∷ [])) (meaning ((1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ∷ [])) (linear-only {4}) (linear-only-on sumcheck (λ a → RankLeOne (rows 1 1 a)))

private
  verdict-merkle =
    let z = (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) , (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
        R = (1 ∷ []) ∷ (2 ∷ []) ∷ []
        Md : Poly 2
        Md = 2 ▹ (0 ▹ con 1)
        rd = (Md ∷ []) , (5 ∷ 6 ∷ 7 ∷ 8 ∷ [])
        three = F.suc (F.suc (F.suc F.zero))
    in Reduction.verify pipeline-merkle 0 (proj₁ (run (Reduction.spec pipeline-merkle 0)
         (Reduction.prover pipeline-merkle 0 (z , (R , M , rd) , (R , M , rd)))
         (λ _ → λ _ → 2 , λ _ → 3 , λ _ → λ _ → λ _ →
           λ _ → 2 , λ _ → (three List.∷ List.[]) , λ _ → λ _ → 2 , λ _ → (three List.∷ List.[]) , λ _ →
           λ _ → 2 , λ _ → (three List.∷ List.[]) , λ _ → (1 ∷ 2 ∷ 3 ∷ []) , λ _ → (F.zero List.∷ List.[]) , λ _ → tt)))

accepts-merkle : verdict-merkle ≡ true
accepts-merkle = P.refl
