{-# OPTIONS --safe --without-K #-}
-- Extraction guarantees of the DECS commitment (ePrint 2026/2880, Fig. 4,
-- Theorem 1; [FR25, FR26]), stated on the 3-pass commitment
-- `DECS.CommitSpec` (root, then Γ, then R) alone.
--
-- `Extractor ε_deg ε_H` is an interface, not a proof. Its fields are:
--   * `ext`: committed data extracted from the Merkle root. The root is
--     sent before Γ, so ext does not depend on Γ.
--   * `degree-bad`: Γ failed to expose committed data that are not
--     evaluations of polynomials of degree ≤ d₀ (degree soundness);
--     `degree-sound`: every committer causes it with probability ≤ ε_deg.
--     This is the algebraic part of Theorem 1. Its row-level bound is
--     `DegreeRowsRBR.row-transition`; deriving `degree-sound` from it is
--     not done here.
--   * `hash-bad`: a hash failure (Merkle collision, extractor miss);
--     `hash-sound`: probability ≤ ε_H. This is the cryptographic
--     assumption (random-oracle model in the paper) and is not proved.
--     It is the event `hash-bad` of `KnowledgeSoundness.RBRKnowledgeBy`;
--     `KnowledgeSoundness.BoundBy.knowledge-budget-ε` turns its bound into
--     the constant ε_H.
--   * `binding`: outside both events, every opening that passes the DECS
--     check carries the values of ext(root).
-- Derived: `extractable`: Pr[¬ok] ≤ ε_deg + ε_H (union bound), and
-- `ok-binding`, the binding property at `ok` transcripts.
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.Definitions using (Decidable; DecidableEquality)
import SmallWood.Merkle
module SmallWood.DECSExtraction {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  (d₀ η k h : ℕ)
  (𝔼 : Vec (CommutativeRing.Carrier K) (SmallWood.Merkle.leaves h))
  {Digest Seed : Set} (_≟ᴰ_ : DecidableEquality Digest) (node : Digest → Digest → Digest)
  {Data Ans : Set}
  (leaf : Ans → Vec (CommutativeRing.Carrier K) η → Fin (SmallWood.Merkle.leaves h) → Seed → Digest)
  where

open import Data.Bool.Base using (Bool; true; false; not; _∨_)
import Data.Bool.Properties as BP
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (lookup; map)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; _≤_)
import Data.Rational.Properties as QP
open import Probability.Rational using (indicator)
open import SmallWood.Interaction using (Spec; Transcript; Strategy)
open import SmallWood.Probability using (Sampler; Law; expect)
open import SmallWood.Statistical using (expect-cong; union-bound)
open import SmallWood.Commitment using (Scheme)
open import SmallWood.DECS K _≟_ d₀ η k h 𝔼 _≟ᴰ_ node {Data = Data} leaf

open CommutativeRing K using (Carrier; _≈_)
open import Polynomial.Dense K using (Poly; eval)

module _ (polys : Data → Vec (Poly d₀) k) (answer : Data → Fin (SmallWood.Merkle.leaves h) → Ans) (vals : Ans → Vec Carrier k)
  (vals-answer : ∀ d j → Pointwise _≈_ (vals (answer d j)) (map (λ p → eval p (lookup 𝔼 j)) (polys d)))
  -- The verifier's sampler for Γ.
  (σ : Sampler (Challenge polys answer vals vals-answer)) where

  private
    Spec′ = CommitSpec polys answer vals vals-answer

  -- The commit law: Γ from σ.
  claw : Law Spec′
  claw = λ rt → σ , λ Γ R → tt

  record Extractor (ε-deg ε-H : ℚ) : Set (Level.suc 0ℓ Level.⊔ ℓ) where
    field
      ext : Digest → Data
      degree-bad hash-bad : Transcript Spec′ → Bool
      degree-sound : ∀ {B} (P : Strategy Spec′ B) → expect Spec′ P claw (λ t _ → indicator (degree-bad t)) ≤ ε-deg
      hash-sound : ∀ {B} (P : Strategy Spec′ B) → expect Spec′ P claw (λ t _ → indicator (hash-bad t)) ≤ ε-H
      binding : ∀ t → degree-bad t ≡ false → hash-bad t ≡ false → ∀ j a π →
        Scheme.check (decs polys answer vals vals-answer (challenge-of polys answer vals vals-answer t))
          (commitment polys answer vals vals-answer t) j a π ≡ true →
        Pointwise _≈_ (vals a) (vals (answer (ext (proj₁ t)) j))

    -- The commitment is extractable.
    ok : Transcript Spec′ → Bool
    ok t = not (degree-bad t ∨ hash-bad t)

    extractable : ∀ {B} (P : Strategy Spec′ B) → expect Spec′ P claw (λ t _ → indicator (not (ok t))) ≤ ε-deg ℚ.+ ε-H
    extractable P = QP.≤-trans (QP.≤-reflexive (expect-cong Spec′ P claw (λ t _ → P.cong indicator (BP.not-involutive (degree-bad t ∨ hash-bad t)))))
      (QP.≤-trans (union-bound Spec′ P claw degree-bad hash-bad) (QP.+-mono-≤ (degree-sound P) (hash-sound P)))

    ok-binding : ∀ t → ok t ≡ true → ∀ j a π →
      Scheme.check (decs polys answer vals vals-answer (challenge-of polys answer vals vals-answer t))
        (commitment polys answer vals vals-answer t) j a π ≡ true →
      Pointwise _≈_ (vals a) (vals (answer (ext (proj₁ t)) j))
    ok-binding t o = binding t (proj₁ (split (degree-bad t) (hash-bad t) o)) (proj₂ (split (degree-bad t) (hash-bad t) o))
      where
      split : ∀ a b → not (a ∨ b) ≡ true → a ≡ false × b ≡ false
      split false false _ = P.refl , P.refl
