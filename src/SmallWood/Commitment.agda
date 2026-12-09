{-# OPTIONS --safe --without-K #-}
-- An abstract commitment interface and its commit / prove reductions.
--
-- A scheme commits to private data with private randomness, giving a
-- public commitment and a private opening state. The prover answers an
-- admissible query from the state alone; the verifier checks a claimed
-- value against the public commitment, the query and the evidence. The
-- only law is honest-opening correctness (`reveal-answer`,
-- `reveal-check`). Binding and hiding are separate properties and are not
-- assumed here.
--
-- In Compiler 1 of SmallWood+ (ePrint 2026/2880, Fig. 6) the scheme is a
-- linear commitment scheme (Definition 5): data (w, t), queries are
-- linear forms. Committed data never enters a transcript: `commit-stage`
-- sends only the commitment, and `prove` sends only values and evidence.
--
-- Executable instances, for completeness testing only:
--   * `revealing`: the commitment is the data. Correct and perfectly
--     binding, not hiding.
--   * `blind`: the commitment is empty and every check passes. Correct and
--     perfectly hiding, not binding.
-- The completeness theorems below hold for every correct scheme, so they
-- do not depend on either instance.
module SmallWood.Commitment where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import Level using (Level; 0ℓ)
import Level

record Scheme (Data Rand Query Value : Set) : Set₁ where
  field
    Com State Proof : Set
    commit : Data → Rand → Com × State
    -- The meaning of a query on the data (specification only).
    answer : Data → Query → Value
    reveal : State → Query → Value × Proof
    check : Com → Query → Value → Proof → Bool
    reveal-answer : ∀ d ρ q → proj₁ (reveal (proj₂ (commit d ρ)) q) ≡ answer d q
    reveal-check : ∀ d ρ q → let cs = commit d ρ ; vp = reveal (proj₂ cs) q in check (proj₁ cs) q (proj₁ vp) (proj₂ vp) ≡ true


------------------------------------------------------------------------
-- Instances for completeness testing.

revealing : ∀ {Data Rand Query Value} → DecidableEquality Value → (Data → Query → Value) → Scheme Data Rand Query Value
revealing _≟_ ans = record
  { Com = _ ; State = _ ; Proof = ⊤
  ; commit = λ d _ → d , d
  ; answer = ans
  ; reveal = λ d q → ans d q , tt
  ; check = λ c q v _ → does (v ≟ ans c q)
  ; reveal-answer = λ d ρ q → P.refl
  ; reveal-check = λ d ρ q → self (ans d q) }
  where
  self : ∀ v → does (v ≟ v) ≡ true
  self v with v ≟ v
  ... | yes _ = P.refl
  ... | no ne = Data.Empty.⊥-elim (ne P.refl)
    where import Data.Empty

blind : ∀ {Data Rand Query Value} → (Data → Query → Value) → Scheme Data Rand Query Value
blind ans = record
  { Com = ⊤ ; State = _ ; Proof = ⊤
  ; commit = λ d _ → tt , d
  ; answer = ans
  ; reveal = λ d q → ans d q , tt
  ; check = λ _ _ _ _ → true
  ; reveal-answer = λ _ _ _ → P.refl
  ; reveal-check = λ _ _ _ → P.refl }

-- Two schemes side by side: data (d₁, d₂), queries to either part.
-- Compiler 2 uses an MPCS on w and an LCS on t this way.
pair : ∀ {D₁ D₂ R₁ R₂ Q₁ Q₂ V} → Scheme D₁ R₁ Q₁ V → Scheme D₂ R₂ Q₂ V → Scheme (D₁ × D₂) (R₁ × R₂) (Q₁ ⊎ Q₂) V
pair s₁ s₂ = record
  { Com = S₁.Com × S₂.Com ; State = S₁.State × S₂.State ; Proof = S₁.Proof ⊎ S₂.Proof
  ; commit = λ d ρ → let c₁ = S₁.commit (proj₁ d) (proj₁ ρ) ; c₂ = S₂.commit (proj₂ d) (proj₂ ρ) in (proj₁ c₁ , proj₁ c₂) , (proj₂ c₁ , proj₂ c₂)
  ; answer = λ { d (inj₁ q) → S₁.answer (proj₁ d) q ; d (inj₂ q) → S₂.answer (proj₂ d) q }
  ; reveal = λ { s (inj₁ q) → let r = S₁.reveal (proj₁ s) q in proj₁ r , inj₁ (proj₂ r)
               ; s (inj₂ q) → let r = S₂.reveal (proj₂ s) q in proj₁ r , inj₂ (proj₂ r) }
  ; check = λ { c (inj₁ q) v (inj₁ π) → S₁.check (proj₁ c) q v π ; c (inj₂ q) v (inj₂ π) → S₂.check (proj₂ c) q v π ; _ _ _ _ → false }
  ; reveal-answer = λ { d ρ (inj₁ q) → S₁.reveal-answer (proj₁ d) (proj₁ ρ) q ; d ρ (inj₂ q) → S₂.reveal-answer (proj₂ d) (proj₂ ρ) q }
  ; reveal-check = λ { d ρ (inj₁ q) → S₁.reveal-check (proj₁ d) (proj₁ ρ) q ; d ρ (inj₂ q) → S₂.reveal-check (proj₂ d) (proj₂ ρ) q } }
  where
  module S₁ = Scheme s₁
  module S₂ = Scheme s₂

------------------------------------------------------------------------
-- Committing.

-- The opening state s was produced, with commitment c, from data d.
Opens : ∀ {Data Rand Com State : Set} → (Data → Rand → Com × State) → Com → Data → State → Set
Opens {Rand = Rand} commit c d s = Σ Rand (λ ρ → commit d ρ ≡ (c , s))

module _ {Data Rand Com State : Set} (commit : Data → Rand → Com × State) where

  -- Commit: the prover sends the commitment and keeps the state.
  commit-stage : ∀ {X : Set} → Reduction X (Data × Rand) (X × Com) (Data × State)
  commit-stage = record
    { spec = λ _ → send Com (λ _ → done)
    ; prover = λ _ dρ → let cs = commit (proj₁ dρ) (proj₂ dρ) in proj₁ cs , (proj₁ dρ , proj₂ cs)
    ; verify = λ x t → x , proj₁ t }

  commit-complete : ∀ {a} {X : Set} (R : X → Data → Set a) →
    Complete (λ x dρ → R x (proj₁ dρ)) (λ xc ds → R (proj₁ xc) (proj₁ ds) × Opens commit (proj₂ xc) (proj₁ ds) (proj₂ ds)) (commit-stage {X})
  commit-complete R x (d , ρ) rel (.(proj₁ (commit d ρ)) , tt) .(d , proj₂ (commit d ρ)) (P.refl , P.refl) = rel , ρ , P.refl

------------------------------------------------------------------------
-- Commit-and-prove systems (ePrint 2026/2880, Definitions 4–5).
--
-- After committing, prover and verifier run an interactive proof of a
-- statement about the committed data. The law is completeness: for data
-- satisfying the statement and an honest commitment, the verifier
-- accepts. Binding, hiding and soundness are separate properties.

record CommitProve (Data Rand Stmt : Set) (r : Level) : Set (Level.suc (r Level.⊔ 0ℓ)) where
  field
    Com State : Set
    commit : Data → Rand → Com × State
    Rel : Stmt → Data → Set r
    prove : Reduction (Stmt × Com) (Data × State) Bool ⊤
    prove-complete : Complete (λ yc ds → Rel (proj₁ yc) (proj₁ ds) × Opens commit (proj₂ yc) (proj₁ ds) (proj₂ ds))
                              (λ b _ → b ≡ true) prove

-- Pull a system back along a data map f and a statement map g: commit to
-- f(d) and prove g(y).
reindex : ∀ {D D′ Rand S S′ : Set} {r} → (D′ → D) → (S′ → S) → CommitProve D Rand S r → CommitProve D′ Rand S′ r
reindex f g cp = record
  { commit = λ d ρ → commit (f d) ρ
  ; Rel = λ y d → Rel (g y) (f d)
  ; prove = record
      { spec = λ yc → Reduction.spec prove (g (proj₁ yc) , proj₂ yc)
      ; prover = λ yc ds → Reduction.prover prove (g (proj₁ yc) , proj₂ yc) (f (proj₁ ds) , proj₂ ds)
      ; verify = λ yc t → Reduction.verify prove (g (proj₁ yc) , proj₂ yc) t }
  ; prove-complete = λ yc ds h t w r → prove-complete (g (proj₁ yc) , proj₂ yc) (f (proj₁ ds) , proj₂ ds) h t w r }
  where open CommitProve cp

------------------------------------------------------------------------
-- Schemes as commit-and-prove systems.

Committed : ∀ {Data Rand Query Value} (sc : Scheme Data Rand Query Value) → Scheme.Com sc → Data → Scheme.State sc → Set
Committed sc = Opens (Scheme.commit sc)

module _ {Data Rand Query Value : Set} (sc : Scheme Data Rand Query Value) where
  open Scheme sc

  -- Prove: open every query of the statement and accept when all
  -- openings check and all values are good.
  openings : List Query → Spec
  openings [] = done
  openings (q ∷ qs) = send (Value × Proof) (λ _ → openings qs)

  respond : State → ∀ qs → Strategy (openings qs) ⊤
  respond s [] = tt
  respond s (q ∷ qs) = reveal s q , respond s qs

  decide : (Query → Value → Bool) → Com → ∀ qs → Transcript (openings qs) → Bool
  decide good c [] tt = true
  decide good c (q ∷ qs) ((v , π) , t) = (check c q v π ∧ good q v) ∧ decide good c qs t

  prove : ∀ {Y : Set} → (Y → List Query) → (Query → Value → Bool) → Reduction (Y × Com) (Data × State) Bool ⊤
  prove targets good = record
    { spec = λ yc → openings (targets (proj₁ yc))
    ; prover = λ yc ds → respond (proj₂ ds) (targets (proj₁ yc))
    ; verify = λ yc t → decide good (proj₂ yc) (targets (proj₁ yc)) t }

  -- Every query of the statement has a good answer on the committed data.
  Valid : ∀ {Y : Set} → (Y → List Query) → (Query → Value → Bool) → Y → Data → Set
  Valid targets good y d = All (λ q → good q (answer d q) ≡ true) (targets y)

  prove-complete : ∀ {Y} (targets : Y → List Query) (good : Query → Value → Bool) →
    Complete (λ yc ds → Valid targets good (proj₁ yc) (proj₁ ds) × Committed sc (proj₂ yc) (proj₁ ds) (proj₂ ds))
             (λ b _ → b ≡ true) (prove targets good)
  prove-complete targets good (y , c) (d , s) (valid , ρ , e) t tt r = go c s e (targets y) valid t r
    where
    go : ∀ c s → commit d ρ ≡ (c , s) → ∀ qs → All (λ q → good q (answer d q) ≡ true) qs → ∀ t →
      Run (openings qs) (respond s qs) t tt → decide good c qs t ≡ true
    go c s e [] [] tt _ = P.refl
    go .(proj₁ (commit d ρ)) .(proj₂ (commit d ρ)) P.refl (q ∷ qs) (g ∷ gs) (.(reveal (proj₂ (commit d ρ)) q) , t) (P.refl , r)
      rewrite reveal-check d ρ q | reveal-answer d ρ q | g = go _ _ P.refl qs gs t r

  -- A scheme with per-query openings is a commit-and-prove system for
  -- "every target query has a good answer".
  fromScheme : ∀ {Y : Set} → (Y → List Query) → (Query → Value → Bool) → CommitProve Data Rand Y 0ℓ
  fromScheme targets good = record
    { commit = commit ; Rel = Valid targets good
    ; prove = prove targets good ; prove-complete = prove-complete targets good }
