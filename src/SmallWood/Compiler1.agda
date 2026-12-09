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

module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} {m : ℕ} (ip : SCIP X R sh m) where
  private
    τ = total sh N.+ ρ
    Z = Witness ω τ
    Query = Form ω τ × Carrier

  -- Compiler 1 for any commit-and-prove system whose statement relation
  -- follows from the linear constraints.
  module _ {m′ : ℕ} (linearize : Stage (Instance ω τ m) Z (Instance ω τ m′))
    (linearize-complete : StageComplete (Satisfies ω τ) (LinearHolds ω τ {m′}) linearize)
    {Rand : Set} {r} (cp : CommitProve Z Rand (Instance ω τ m′) r)
    (rel : ∀ {i z} → LinearHolds ω τ {m′} i z → CommitProve.Rel cp i z) where
    open CommitProve cp using (commit; Rel) renaming (prove to prove-cp; prove-complete to prove-cp-complete)

    compiler1-cp : Reduction X (Z × Rand) Bool ⊤
    compiler1-cp = commit-stage commit ▹ (carry (cbip ip) ▹ (carry linearize ▹ prove-cp))

    private
      Accept : Bool → ⊤ → Set
      Accept b _ = b ≡ true
      Linked : ∀ {Y : Set} {l} → (Y → Z → Set l) → Y × CommitProve.Com cp → Z × CommitProve.State cp → Set l
      Linked Q yc zs = Q (proj₁ yc) (proj₁ zs) × Opens commit (proj₂ yc) (proj₁ zs) (proj₂ zs)

    compiler1-cp-complete : Complete (λ x zρ → R x (proj₁ (proj₁ zρ))) Accept compiler1-cp
    compiler1-cp-complete =
      compose-complete {R₂ = Linked (λ x z → R x (proj₁ z))} {R₃ = Accept} (commit-stage commit) _ (commit-complete commit (λ x z → R x (proj₁ z)))
        (compose-complete {R₂ = Linked (Satisfies ω τ)} {R₃ = Accept} (carry (cbip ip)) _ (carry-complete {R = λ x z → R x (proj₁ z)} {R′ = Satisfies ω τ} (cbip ip) (Opens commit) (cbip-complete ip))
          (compose-complete {R₂ = Linked Rel} {R₃ = Accept} (carry linearize) prove-cp
            (weaken {R₂ = Linked (LinearHolds ω τ {m′})} {R₂′ = Linked Rel} (carry linearize) (λ hc → rel (proj₁ hc) , proj₂ hc)
              (carry-complete {R = Satisfies ω τ} {R′ = LinearHolds ω τ {m′}} linearize (Opens commit) linearize-complete))
            prove-cp-complete))

  -- Compiler 1 with an LCS given by per-query openings.
  module _ {Rand : Set} (sc : Scheme Z Rand Query Carrier)
    (meaning : ∀ z q → Scheme.answer sc z q ≡ apply ω τ (proj₁ q) z)
    {m′ : ℕ} (linearize : Stage (Instance ω τ m) Z (Instance ω τ m′))
    (linearize-complete : StageComplete (Satisfies ω τ) (LinearHolds ω τ {m′}) linearize) where

    -- An opened value is good when it equals the constraint's target.
    good : Query → Carrier → Bool
    good q v = does (v ≟ proj₂ q)

    private
      valid : ∀ {i z} → LinearHolds ω τ {m′} i z → Valid sc Instance.linear good i z
      valid {i} {z} = All.map (λ {q} h → accept q h)
        where
        accept : ∀ q → apply ω τ (proj₁ q) z ≈ proj₂ q → good q (Scheme.answer sc z q) ≡ true
        accept q h rewrite meaning z q with apply ω τ (proj₁ q) z ≟ proj₂ q
        ... | yes _ = P.refl
        ... | no ne = Data.Empty.⊥-elim (ne h)
          where import Data.Empty

    compiler1 : Reduction X (Z × Rand) Bool ⊤
    compiler1 = compiler1-cp linearize linearize-complete (fromScheme sc Instance.linear good) (λ {i} {z} → valid {i} {z})

    compiler1-complete : Complete (λ x zρ → R x (proj₁ (proj₁ zρ))) (λ b _ → b ≡ true) compiler1
    compiler1-complete = compiler1-cp-complete linearize linearize-complete (fromScheme sc Instance.linear good) (λ {i} {z} → valid {i} {z})

-- With no multiplication constraints, linearization is the identity.
linear-only : ∀ {τ} → Stage (Instance ω τ 0) (Witness ω τ) (Instance ω τ 0)
linear-only = record { spec = λ _ → done ; prover = λ _ _ → Data.Unit.Base.tt ; verify = λ i _ → i }
  where import Data.Unit.Base

linear-only-complete : ∀ {τ} → StageComplete (Satisfies ω τ {0}) (LinearHolds ω τ {0}) (linear-only {τ})
linear-only-complete i z s _ _ = proj₁ s
