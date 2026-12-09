{-# OPTIONS --safe --without-K #-}
-- Compiler 1 end to end over F₅: the multiplication SC-IP of
-- `SmallWood.Examples.Linearization`, the linearization stage, and
-- SmallWood-LCS (Fig. 8) over the revealing test DECS.
--
-- The witness (w, t) ∈ F₅^(2+4) is laid out as n = 3 rows of s = 2;
-- Ω = (1, 2), Ω′ = (3) (s′ = 1). The run uses x = 1, w = (2, 3), trace
-- (1, 4, 2, 3), linearization challenge r = 3, LCS challenge
-- γ = (1, 2, 3, 4), mask rows (1, 2, 3), M′ = 1 + 2X + 4X³ and opening
-- points E = (4, 0). `accepts` checks the verdict by computation.
-- The revealing DECS is binding but not hiding; it tests completeness
-- only.
module SmallWood.Examples.LCS where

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
import Polynomial.Newton
open import Polynomial.Dense K using (Poly; con; _▹_)

open CommutativeRing K
open import SmallWood.Examples.Linearization using (module Product; masks; extra; nodes)
open Product K using (product)
open import SmallWood.LinearizationStage K {Carrier} id 2 4 0 2 (1 ∷ []) nodes using (linearize; complete)

Ω : Vec Carrier 2
Ω = 1 ∷ 2 ∷ []

Ω′ : Vec Carrier 1
Ω′ = 3 ∷ []

-- 2 − 1 = 1, 3 − 1 = 2 (inverse 3), 3 − 2 = 1.
units : Polynomial.Newton.Units K (1 ∷ 2 ∷ 3 ∷ [])
units = (λ { F.zero → 1 , P.refl ; (F.suc F.zero) → 3 , P.refl }) , (λ { F.zero → 1 , P.refl }) , (λ ()) , _

units-Ω : Polynomial.Newton.Units K Ω
units-Ω = (λ { F.zero → 1 , P.refl }) , (λ ()) , _

open import SmallWood.LCS K (Finite._≟_ residues) 3 1 1 Ω Ω′ units units-Ω using (DecsData; Evaluations; evaluations)
open import SmallWood.Compiler1LCS K (Finite._≟_ residues) {Carrier} id 2 2 3 1 1 Ω Ω′ units units-Ω

-- The revealing DECS: the commitment is (P, M) itself.
decs : Scheme DecsData ⊤ Carrier Evaluations
decs = revealing (ProdP.≡-dec (VecP.≡-dec NP._≟_) NP._≟_) evaluations

pipeline = compiler1-lcs product P.refl id decs (λ _ _ → P.refl) (linearize masks extra) (complete masks extra)

private
  verdict =
    let z = (2 ∷ 3 ∷ []) , (1 ∷ 4 ∷ 2 ∷ 3 ∷ [])
        R = (1 ∷ []) ∷ (2 ∷ []) ∷ (3 ∷ []) ∷ []
        M′ : Poly 3
        M′ = 1 ▹ (2 ▹ (0 ▹ con 4))
    in Reduction.verify pipeline 1 (proj₁ (run (Reduction.spec pipeline 1) (Reduction.prover pipeline 1 (z , R , M′ , tt))
         (λ _ → λ _ → tt , λ _ → 3 , λ _ → (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) , λ _ → (4 List.∷ 0 List.∷ List.[]) , λ _ → tt)))

accepts : verdict ≡ true
accepts = P.refl

------------------------------------------------------------------------
-- The same run with the Merkle DECS of Fig. 4 (`SmallWood.DECS`).
--
-- Domain 𝔼 = (0, 1, 2, 3) (h = 2), η = 1 with Γ = (1, 2, 3, 4, 5) (one
-- entry for each of M₁, M₂, P₁, P₂, P₃), DECS mask 2 + X², seeds
-- (5, 6, 7, 8). The hash functions are arbitrary toy functions on ℕ (not
-- collision resistant): node a b = a + 2b,
-- leaf((v, (x₁, x₂)), m, j, ρ) = x₁ + ρ. The LCS opens the indices (3, 0).
-- `accepts-merkle` checks the verdict by computation.

𝔼 : Vec Carrier 4
𝔼 = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

open import SmallWood.LCSDECS K (Finite._≟_ residues) 3 1 1 Ω Ω′ units units-Ω 1 2 𝔼
  NP._≟_ (λ a b → a N.+ 2 N.* b) (λ vx _ _ ρ → proj₁ (proj₂ vx) N.+ ρ) using (decs-lcs; meaning)

pipeline-merkle = compiler1-lcs product P.refl (lookup 𝔼) (decs-lcs ((1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ∷ [])) (meaning ((1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ∷ [])) (linearize masks extra) (complete masks extra)

private
  verdict-merkle =
    let z = (2 ∷ 3 ∷ []) , (1 ∷ 4 ∷ 2 ∷ 3 ∷ [])
        R = (1 ∷ []) ∷ (2 ∷ []) ∷ (3 ∷ []) ∷ []
        M′ : Poly 3
        M′ = 1 ▹ (2 ▹ (0 ▹ con 4))
        Md : Poly 2
        Md = 2 ▹ (0 ▹ con 1)
    in Reduction.verify pipeline-merkle 1 (proj₁ (run (Reduction.spec pipeline-merkle 1)
         (Reduction.prover pipeline-merkle 1 (z , R , M′ , (Md ∷ []) , (5 ∷ 6 ∷ 7 ∷ 8 ∷ [])))
         (λ _ → λ _ → tt , λ _ → 3 , λ _ → (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) , λ _ → (F.suc (F.suc (F.suc F.zero)) List.∷ F.zero List.∷ List.[]) , λ _ → tt)))

accepts-merkle : verdict-merkle ≡ true
accepts-merkle = P.refl
