{-# OPTIONS --safe --without-K #-}
-- The DECS of Fig. 4 (`SmallWood.DECS`) as the commitment of
-- SmallWood-LCS and SmallWood-MPCS: the committed polynomials are the mask
-- M and the rows P padded to degree dQ, queried at indices j of the
-- domain 𝔼 (`at = lookup 𝔼`). `meaning` is the law `decs-meaning` of
-- `SmallWood.LCS.Protocol`, so `lcs at decs meaning` and
-- `mpcs at decs meaning` are complete with this DECS.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; _++_)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Definitions using (Decidable; DecidableEquality)
import Polynomial.Newton
import SmallWood.Merkle
open import Data.Product.Base using (_×_)
module SmallWood.LCSDECS {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω)
  (η h : ℕ) (𝔼 : Vec (CommutativeRing.Carrier K) (SmallWood.Merkle.leaves h))
  {Digest Seed : Set} (_≟ᴰ_ : DecidableEquality Digest) (node : Digest → Digest → Digest)
  (leaf : (Vec (CommutativeRing.Carrier K) n × CommutativeRing.Carrier K) → Vec (CommutativeRing.Carrier K) η →
          Fin (SmallWood.Merkle.leaves h) → Seed → Digest) where

import Data.Nat.Properties as NP
open import Data.Vec.Base using (_∷_; map; lookup)
import Data.Vec.Base
import Data.Vec.Properties as VecP
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Commitment using (Scheme)
open import SmallWood.LCS K _≟_ n s₀ s′ Ω Ω′ units units-Ω using (dP; dQ; DecsData; Evaluations; evaluations)

open CommutativeRing K
open import Polynomial.Dense K using (Poly; eval; pad; pad-eval)

open import SmallWood.DECS K _≟_ dQ η (suc n) h 𝔼 _≟ᴰ_ node {DecsData} {Evaluations} leaf using (Rand; decs; Challenge; CommitSpec; commit-prover; commitment; challenge-of)

private
  lift : Poly dP → Poly dQ
  lift = pad (NP.m≤n+m dP s₀)

  lifted : ∀ {m} (Ps : Vec (Poly dP) m) x → Pointwise _≈_ (map (λ p → eval p x) Ps) (map (λ p → eval p x) (map lift Ps))
  lifted Data.Vec.Base.[] x = []
  lifted (p ∷ Ps) x = sym (pad-eval (NP.m≤n+m dP s₀) p x) ∷ lifted Ps x

-- The committed polynomials: the mask M and the lifted rows P.
polys : DecsData → Vec (Poly dQ) (suc n)
polys (Ps , M) = M ∷ map lift Ps

vals : Evaluations → Vec Carrier (suc n)
vals (v , m) = m ∷ v

answer : DecsData → Fin (SmallWood.Merkle.leaves h) → Evaluations
answer d j = evaluations d (lookup 𝔼 j)

vals-answer : ∀ d j → Pointwise _≈_ (vals (answer d j)) (map (λ p → eval p (lookup 𝔼 j)) (polys d))
vals-answer (Ps , M) j = refl ∷ lifted Ps (lookup 𝔼 j)

-- The DECS for the challenge Γ, sampled by the verifier after the root
-- (`DECS.CommitSpec`).
decs-lcs : Challenge polys answer vals vals-answer → Scheme DecsData (Rand polys answer vals vals-answer) (Fin (SmallWood.Merkle.leaves h)) Evaluations
decs-lcs Γ = decs polys answer vals vals-answer Γ

meaning : ∀ Γ d j → Scheme.answer (decs-lcs Γ) d j ≡ evaluations d (lookup 𝔼 j)
meaning Γ d j = P.refl
