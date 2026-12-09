{-# OPTIONS --safe --without-K #-}
-- Completeness of Compiler 2 (ePrint 2026/2880, Fig. 7, Theorem 3).
--
-- The witness w* (w with its hiding-MLE mask, footnote 2) is committed by
-- an MPCS and the trace t by an LCS; together they form the scheme
-- `pair mpcs lcs`. After the SC-IP (CBIP) and linearization, every linear
-- constraint ⟨a, ι(w*)⟩ + ⟨b, t⟩ + c = y is split (`claim-split`): the prover
-- sends v = ⟨a, ι(w*)⟩, the MPCS proves ⟨a, ι(w*)⟩ = v, and the LCS proves
-- ⟨b, t⟩ + (c + v) = y (Fig. 7's "ψ(t) − v"). With a single evaluation
-- constraint and a = χ(r) this is the paper's protocol; v is revealed in
-- clear, which is why the hiding MLE is needed (not used for
-- completeness).
--
-- Assumptions: the SC-IP's completeness, the `Scheme` laws of both
-- schemes, answers given by the linear forms (`meaning₁`, `meaning₂`),
-- and a complete linearization stage. Binding and hiding are not used.
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.Definitions using (Decidable)
module SmallWood.Compiler2 {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  {A : Set} (ι : A → CommutativeRing.Carrier K) (ω ρ : ℕ) where

import Data.Nat.Base as N
open import Data.Bool.Base using (Bool; true)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; map)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import SmallWood.Commitment
open import SmallWood.SVCS K ι
open import SmallWood.CBIP K ι ω ρ

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid

module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} {m : ℕ} (ip : SCIP X R sh m) where
  private
    τ = total sh N.+ ρ
    Z = Witness ω τ

  -- MPCS queries: a linear form on w* with the claimed value.
  -- LCS queries: a form (b, c) on t with its target.
  Q₁ = Vec Carrier ω × Carrier
  Q₂ = (Vec Carrier τ × Carrier) × Carrier
  Query = Q₁ ⊎ Q₂

  good : Query → Carrier → Bool
  good (inj₁ (_ , v)) u = does (u ≟ v)
  good (inj₂ (_ , y)) u = does (u ≟ y)

  -- The split stage: one sent value per linear constraint.
  values : List (Form ω τ × Carrier) → Spec
  values [] = done
  values (_ ∷ cs) = send Carrier (λ _ → values cs)

  claims : Vec A ω → ∀ cs → Strategy (values cs) ⊤
  claims w [] = tt
  claims w ((f , _) ∷ cs) = dot (Form.on-w f) (map ι w) , claims w cs

  queries : ∀ cs → Transcript (values cs) → List Query
  queries [] tt = []
  queries ((f , y) ∷ cs) (v , t) = inj₁ (Form.on-w f , v) ∷ inj₂ ((Form.on-t f , Form.const f + v) , y) ∷ queries cs t

  claim-split : ∀ {m′} → Stage (Instance ω τ m′) Z (List Query)
  claim-split = record
    { spec = λ i → values (Instance.linear i)
    ; prover = λ i z → claims (proj₁ z) (Instance.linear i)
    ; verify = λ i t → queries (Instance.linear i) t }

  module _ {R₁ R₂ : Set} (mpcs : Scheme (Vec A ω) R₁ Q₁ Carrier) (lcs : Scheme (Vec Carrier τ) R₂ Q₂ Carrier)
    (meaning₁ : ∀ w q → Scheme.answer mpcs w q ≡ dot (proj₁ q) (map ι w))
    (meaning₂ : ∀ t q → Scheme.answer lcs t q ≡ dot (proj₁ (proj₁ q)) t + proj₂ (proj₁ q))
    {m′ : ℕ} (linearize : Stage (Instance ω τ m) Z (Instance ω τ m′))
    (linearize-complete : StageComplete (Satisfies ω τ) (LinearHolds ω τ {m′}) linearize) where

    private
      sc = pair mpcs lcs
      Good : List Query → Z → Set
      Good qs z = Valid sc (λ qs → qs) good qs z

      accept : ∀ {u v} → u ≈ v → does (u ≟ v) ≡ true
      accept {u} {v} h with u ≟ v
      ... | yes _ = P.refl
      ... | no ne = Data.Empty.⊥-elim (ne h)
        where import Data.Empty

    claim-complete : StageComplete (LinearHolds ω τ {m′}) Good (claim-split {m′})
    claim-complete i (w , t) holds tr r = go (Instance.linear i) holds tr r
      where
      go : ∀ cs → All (λ fv → apply ω τ (proj₁ fv) (w , t) ≈ proj₂ fv) cs → ∀ tr →
        Run (values cs) (claims w cs) tr tt → Good (queries cs tr) (w , t)
      go [] [] tt _ = []
      go ((form a b c , y) ∷ cs) (h ∷ hs) (.(dot a (map ι w)) , tr) (P.refl , r) =
          P.subst (λ u → does (u ≟ dot a (map ι w)) ≡ true) (P.sym (meaning₁ w (a , dot a (map ι w)))) (accept refl)
        ∷ P.subst (λ u → does (u ≟ y) ≡ true) (P.sym (meaning₂ t ((b , c + dot a (map ι w)) , y))) (accept (begin
            dot b t + (c + W)     ≈⟨ +-cong refl (+-comm c W) ⟩
            dot b t + (W + c)     ≈⟨ sym (+-assoc _ W c) ⟩
            (dot b t + W) + c     ≈⟨ +-cong (+-comm _ W) refl ⟩
            (W + dot b t) + c     ≈⟨ h ⟩
            y ∎))
        ∷ go cs hs tr r
        where W = dot a (map ι w)

    compiler2 : Reduction X (Z × (R₁ × R₂)) Bool ⊤
    compiler2 = commit-stage (Scheme.commit sc) ▹ (carry (cbip ip) ▹ (carry linearize ▹ (carry (claim-split {m′}) ▹ prove sc (λ qs → qs) good)))

    private
      Accept : Bool → ⊤ → Set
      Accept b _ = b ≡ true
      Linked : ∀ {Y : Set} {l} → (Y → Z → Set l) → Y × Scheme.Com sc → Z × Scheme.State sc → Set (l Level.⊔ 0ℓ)
      Linked Q yc zs = Q (proj₁ yc) (proj₁ zs) × Committed sc (proj₂ yc) (proj₁ zs) (proj₂ zs)

    compiler2-complete : Complete (λ x zρ → R x (proj₁ (proj₁ zρ))) Accept compiler2
    compiler2-complete =
      compose-complete {R₂ = Linked (λ x z → R x (proj₁ z))} {R₃ = Accept} (commit-stage (Scheme.commit sc)) _ (commit-complete (Scheme.commit sc) (λ x z → R x (proj₁ z)))
        (compose-complete {R₂ = Linked (Satisfies ω τ)} {R₃ = Accept} (carry (cbip ip)) _
          (carry-complete {R = λ x z → R x (proj₁ z)} {R′ = Satisfies ω τ} (cbip ip) (Committed sc) (cbip-complete ip))
          (compose-complete {R₂ = Linked (LinearHolds ω τ {m′})} {R₃ = Accept} (carry linearize) _
            (carry-complete {R = Satisfies ω τ} {R′ = LinearHolds ω τ {m′}} linearize (Committed sc) linearize-complete)
            (compose-complete {R₂ = Linked Good} {R₃ = Accept} (carry (claim-split {m′})) (prove sc (λ qs → qs) good)
              (carry-complete {R = LinearHolds ω τ {m′}} {R′ = Good} (claim-split {m′}) (Committed sc) claim-complete)
              (prove-complete sc (λ qs → qs) good))))
