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
import Data.Vec.Properties as VecP
import Data.Product.Properties as ProdP
open import Function.Base using (id)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (true)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base as List using (List)
open import Data.Product.Base using (_×_; _,_; proj₁)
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
