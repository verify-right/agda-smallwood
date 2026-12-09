{-# OPTIONS --safe --without-K #-}
-- Completeness of Compiler 1 (ePrint 2026/2880, Fig. 6, Theorem 2).
--
-- Protocol, as a composition of reductions:
--   1. LCS.Commit on (w, t)                       (`commit-stage`)
--   2. the SC-IP in the CBIP paradigm              (`cbip`, carried)
--   3. trace-constraint linearization              (a stage, carried)
--   4. LCS.Prove on the linear constraints         (`prove`)
-- The verifier accepts when every opening checks and every opened value
-- equals its target. `compiler1-complete`: for (x, w) ∈ R_ip, every
-- honest run is accepted.
--
-- Assumptions, all explicit parameters:
--   * `ip`: an SC-IP with Definition 11's completeness;
--   * `sc`: a commitment scheme for linear forms on (w, t) whose answers
--     are the forms' values (`meaning`) and whose honest openings verify
--     (the `Scheme` laws); binding and hiding are not used;
--   * `linearize`: a stage from SVCS instances to instances whose linear
--     constraints the honest witness satisfies.
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.Definitions using (Decidable)
module SmallWood.Compiler1 {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  {A : Set} (ι : A → CommutativeRing.Carrier K) (ω ρ : ℕ) where

import Data.Nat.Base as N
open import Data.Bool.Base using (Bool; true)
open import Data.Unit.Base using (⊤)
open import Data.Vec.Base using (Vec)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import SmallWood.Commitment
open import SmallWood.SVCS K ι
open import SmallWood.CBIP K ι ω ρ

open CommutativeRing K using (Carrier; _≈_)

module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} (ip : SCIP X R sh) where
  private
    τ = total sh N.+ ρ
    Z = Witness ω τ
    Query = Form ω τ × Carrier

  -- The linear constraints of an instance hold.
  LinearHolds : Instance ω τ → Z → Set ℓ
  LinearHolds i z = All (λ fv → apply ω τ (proj₁ fv) z ≈ proj₂ fv) (Instance.linear i)

  module _ {Rand : Set} (sc : Scheme Z Rand Query Carrier)
    (meaning : ∀ z q → Scheme.answer sc z q ≡ apply ω τ (proj₁ q) z)
    (linearize : Stage (Instance ω τ) Z (Instance ω τ))
    (linearize-complete : StageComplete (Satisfies ω τ) LinearHolds linearize) where

    -- An opened value is good when it equals the constraint's target.
    good : Query → Carrier → Bool
    good q v = does (v ≟ proj₂ q)

    compiler1 : Reduction X (Z × Rand) Bool ⊤
    compiler1 = commit-stage sc ▹ (carry (cbip ip) ▹ (carry linearize ▹ prove sc Instance.linear good))

    private
      valid : ∀ {i z} → LinearHolds i z → Valid sc Instance.linear good i z
      valid {i} {z} = All.map (λ {q} h → accept q h)
        where
        accept : ∀ q → apply ω τ (proj₁ q) z ≈ proj₂ q → good q (Scheme.answer sc z q) ≡ true
        accept q h rewrite meaning z q with apply ω τ (proj₁ q) z ≟ proj₂ q
        ... | yes _ = P.refl
        ... | no ne = Data.Empty.⊥-elim (ne h)
          where import Data.Empty

    private
      Accept : Bool → ⊤ → Set
      Accept b _ = b ≡ true
      Linked : ∀ {Y : Set} {l} → (Y → Z → Set l) → Y × Scheme.Com sc → Z × Scheme.State sc → Set (l Level.⊔ 0ℓ)
      Linked Q yc zs = Q (proj₁ yc) (proj₁ zs) × Committed sc (proj₂ yc) (proj₁ zs) (proj₂ zs)

    compiler1-complete : Complete (λ x zρ → R x (proj₁ (proj₁ zρ))) Accept compiler1
    compiler1-complete =
      compose-complete {R₂ = Linked (λ x z → R x (proj₁ z))} {R₃ = Accept} (commit-stage sc) _ (commit-complete sc (λ x z → R x (proj₁ z)))
        (compose-complete {R₂ = Linked (Satisfies ω τ)} {R₃ = Accept} (carry (cbip ip)) _ (carry-complete {R = λ x z → R x (proj₁ z)} {R′ = Satisfies ω τ} (cbip ip) (Committed sc) (cbip-complete ip))
          (compose-complete {R₂ = Linked (Valid sc Instance.linear good)} {R₃ = Accept} (carry linearize) (prove sc Instance.linear good)
            (weaken {R₂ = Linked LinearHolds} {R₂′ = Linked (Valid sc Instance.linear good)} (carry linearize) (λ {x} {w} hc → valid {proj₁ x} {proj₁ w} (proj₁ hc) , proj₂ hc) (carry-complete {R = Satisfies ω τ} {R′ = LinearHolds} linearize (Committed sc) linearize-complete))
            (prove-complete sc Instance.linear good)))

-- A stage that proves only the linear constraints. It is complete for
-- every instance, and it is Compiler 1's linearization exactly when the
-- instance has no multiplication constraints; otherwise it drops checks
-- and is not sound. Used only for executable examples.
linear-only : ∀ {τ} → Stage (Instance ω τ) (Witness ω τ) (Instance ω τ)
linear-only = record { spec = λ _ → done ; prover = λ _ _ → Data.Unit.Base.tt ; verify = λ i _ → i }
  where import Data.Unit.Base

linear-only-complete : ∀ {τ} → StageComplete (Satisfies ω τ) (λ i z → All (λ fv → apply ω τ (proj₁ fv) z ≈ proj₂ fv) (Instance.linear i)) (linear-only {τ})
linear-only-complete i z s _ _ = proj₁ s
