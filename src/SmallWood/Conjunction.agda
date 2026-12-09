{-# OPTIONS --safe --without-K #-}
-- Conjunctions of proofs.
--
--   * `both`: run two proofs one after the other and accept when both
--     accept (`both-complete`). The transcript is the concatenation
--     (`_⊕_`); completeness follows from `compose-Run`.
--   * `pairCP`: two commit-and-prove systems on separate data, committed
--     side by side, proving a pair of statements. Compiler 2 uses an MPCS
--     on w* and an LCS on t this way.
--   * `allCP`: one system proving a list of statements about the same
--     commitment, one proof per statement.
module SmallWood.Conjunction where

open import Level using (Level; _⊔_)
open import Data.Bool.Base using (Bool; true; _∧_)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import SmallWood.Commitment using (CommitProve; Opens)

Accept : Bool → ⊤ → Set
Accept b _ = b ≡ true

both : ∀ {X₁ W₁ X₂ W₂ : Set} → Reduction X₁ W₁ Bool ⊤ → Reduction X₂ W₂ Bool ⊤ → Reduction (X₁ × X₂) (W₁ × W₂) Bool ⊤
both r₁ r₂ = record
  { spec = λ x → R₁.spec (proj₁ x) ⊕ (λ _ → R₂.spec (proj₂ x))
  ; prover = λ x w → compose (R₁.spec (proj₁ x)) (λ _ → R₂.spec (proj₂ x)) (R₁.prover (proj₁ x) (proj₁ w)) (λ _ _ → R₂.prover (proj₂ x) (proj₂ w))
  ; verify = λ x t → let u = split (R₁.spec (proj₁ x)) (λ _ → R₂.spec (proj₂ x)) t
                     in R₁.verify (proj₁ x) (proj₁ u) ∧ R₂.verify (proj₂ x) (proj₂ u) }
  where
  module R₁ = Reduction r₁
  module R₂ = Reduction r₂

both-complete : ∀ {a b} {X₁ W₁ X₂ W₂ : Set} {Q₁ : X₁ → W₁ → Set a} {Q₂ : X₂ → W₂ → Set b}
  (r₁ : Reduction X₁ W₁ Bool ⊤) (r₂ : Reduction X₂ W₂ Bool ⊤) →
  Complete Q₁ Accept r₁ → Complete Q₂ Accept r₂ →
  Complete (λ x w → Q₁ (proj₁ x) (proj₁ w) × Q₂ (proj₂ x) (proj₂ w)) Accept (both r₁ r₂)
both-complete r₁ r₂ c₁ c₂ (x₁ , x₂) (w₁ , w₂) (q₁ , q₂) t tt run
  with compose-Run (Reduction.spec r₁ x₁) (λ _ → Reduction.spec r₂ x₂) (Reduction.prover r₁ x₁ w₁) (λ _ _ → Reduction.prover r₂ x₂ w₂) t tt run
... | tt , run₁ , run₂ rewrite c₁ x₁ w₁ q₁ _ tt run₁ | c₂ x₂ w₂ q₂ _ tt run₂ = P.refl

------------------------------------------------------------------------
-- Systems side by side.

module _ {D₁ D₂ R₁ R₂ S₁ S₂ : Set} {r₁ r₂ : Level} (cp₁ : CommitProve D₁ R₁ S₁ r₁) (cp₂ : CommitProve D₂ R₂ S₂ r₂) where
  private
    module C₁ = CommitProve cp₁
    module C₂ = CommitProve cp₂

  pairCP : CommitProve (D₁ × D₂) (R₁ × R₂) (S₁ × S₂) (r₁ ⊔ r₂)
  pairCP = record
    { commit = λ d ρ → let c₁ = C₁.commit (proj₁ d) (proj₁ ρ) ; c₂ = C₂.commit (proj₂ d) (proj₂ ρ)
                       in (proj₁ c₁ , proj₁ c₂) , (proj₂ c₁ , proj₂ c₂)
    ; Rel = λ y d → C₁.Rel (proj₁ y) (proj₁ d) × C₂.Rel (proj₂ y) (proj₂ d)
    ; prove = record
        { spec = λ yc → B.spec (split-st yc)
        ; prover = λ yc ds → B.prover (split-st yc) (split-wt ds)
        ; verify = λ yc t → B.verify (split-st yc) t }
    ; prove-complete = λ yc ds h t w r → complete yc ds h t w r }
    where
    B′ = both C₁.prove C₂.prove
    module B = Reduction B′
    split-st : (S₁ × S₂) × (C₁.Com × C₂.Com) → (S₁ × C₁.Com) × (S₂ × C₂.Com)
    split-st ((y₁ , y₂) , (c₁ , c₂)) = (y₁ , c₁) , (y₂ , c₂)
    split-wt : (D₁ × D₂) × (C₁.State × C₂.State) → (D₁ × C₁.State) × (D₂ × C₂.State)
    split-wt ((d₁ , d₂) , (s₁ , s₂)) = (d₁ , s₁) , (d₂ , s₂)
    complete : ∀ yc ds → _ → ∀ t w → Run (B.spec (split-st yc)) (B.prover (split-st yc) (split-wt ds)) t w → B.verify (split-st yc) t ≡ true
    complete ((y₁ , y₂) , (c₁ , c₂)) ((d₁ , d₂) , (s₁ , s₂)) ((h₁ , h₂) , (ρ₁ , ρ₂) , e) t w r =
      both-complete C₁.prove C₂.prove C₁.prove-complete C₂.prove-complete ((y₁ , c₁) , (y₂ , c₂)) ((d₁ , s₁) , (d₂ , s₂))
        ((h₁ , ρ₁ , opens₁ e) , (h₂ , ρ₂ , opens₂ e)) t w r
      where
      opens₁ : _ → C₁.commit d₁ ρ₁ ≡ (c₁ , s₁)
      opens₁ e = P.cong (λ p → proj₁ (proj₁ p) , proj₁ (proj₂ p)) e
      opens₂ : _ → C₂.commit d₂ ρ₂ ≡ (c₂ , s₂)
      opens₂ e = P.cong (λ p → proj₂ (proj₁ p) , proj₂ (proj₂ p)) e

------------------------------------------------------------------------
-- A list of statements about one commitment.

module _ {D R S : Set} {r : Level} (cp : CommitProve D R S r) where
  private module C = CommitProve cp

  -- The proofs of ys about commitment c, in order.
  proofs : List S → Reduction C.Com (D × C.State) Bool ⊤
  proofs [] = record { spec = λ _ → done ; prover = λ _ _ → tt ; verify = λ _ _ → true }
  proofs (y ∷ ys) = record
    { spec = λ c → B.spec ((y , c) , c)
    ; prover = λ c ds → B.prover ((y , c) , c) (ds , ds)
    ; verify = λ c t → B.verify ((y , c) , c) t }
    where module B = Reduction (both C.prove (proofs ys))

  proofs-complete : ∀ ys → Complete (λ c ds → All (λ y → C.Rel y (proj₁ ds)) ys × Opens C.commit c (proj₁ ds) (proj₂ ds)) Accept (proofs ys)
  proofs-complete [] c ds _ tt tt r = P.refl
  proofs-complete (y ∷ ys) c ds (h ∷ hs , o) t w r =
    both-complete C.prove (proofs ys) C.prove-complete (proofs-complete ys) ((y , c) , c) (ds , ds) ((h , o) , (hs , o)) t w r

  allCP : CommitProve D R (List S) r
  allCP = record
    { commit = C.commit
    ; Rel = λ ys d → All (λ y → C.Rel y d) ys
    ; prove = record
        { spec = λ yc → Reduction.spec (proofs (proj₁ yc)) (proj₂ yc)
        ; prover = λ yc ds → Reduction.prover (proofs (proj₁ yc)) (proj₂ yc) ds
        ; verify = λ yc t → Reduction.verify (proofs (proj₁ yc)) (proj₂ yc) t }
    ; prove-complete = λ yc ds h t w r → proofs-complete (proj₁ yc) (proj₂ yc) ds h t w r }
