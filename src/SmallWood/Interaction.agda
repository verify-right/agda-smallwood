{-# OPTIONS --safe --without-K #-}
-- Public-coin interactive reductions and their sequential composition.
--
-- A specification `Spec` is a tree of rounds: the prover sends M, or the
-- verifier sends a public challenge C; later rounds may depend on earlier
-- values. One specification has several interpretations:
--   * `Transcript s`: complete paths;
--   * `Strategy s A`: honest provers ending with output A (at a challenge
--     round the prover answers every possible challenge);
--   * `Run s p t a`: transcript t with output a is an execution of p for
--     some challenges;
--   * `run`: execution against given challenges.
-- A reduction from R₁ to R₂ maps statement x and transcript to the next
-- statement; verifier checks are carried by the next statement (e.g. a
-- flag), so a run never stops early. `Complete` is perfect completeness:
-- every honest run maps R₁ into R₂. `compose-complete`: sequential
-- composition preserves completeness.
--
-- Design follows ArkLib's sequential composition of oracle reductions
-- (`ArkLib.OracleReduction.Composition.Sequential.Append`,
-- `…Sequential.Completeness`) and z-lean's public-coin interface
-- (`InteractiveProtocol/Src/Protocol.lean`). Probabilistic semantics of
-- challenges is not included.
module SmallWood.Interaction where

open import Level using (Level; suc)
import Level
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

------------------------------------------------------------------------
-- Syntax and its interpretations.

data Spec : Set₁ where
  done : Spec
  send : (M : Set) → (M → Spec) → Spec
  challenge : (C : Set) → (C → Spec) → Spec

Transcript : Spec → Set
Transcript done = ⊤
Transcript (send M k) = Σ M (λ m → Transcript (k m))
Transcript (challenge C k) = Σ C (λ c → Transcript (k c))

Strategy : Spec → Set → Set
Strategy done A = A
Strategy (send M k) A = Σ M (λ m → Strategy (k m) A)
Strategy (challenge C k) A = (c : C) → Strategy (k c) A

-- Challenges along a path, chosen after seeing the prover's messages.
Challenger : Spec → Set
Challenger done = ⊤
Challenger (send M k) = (m : M) → Challenger (k m)
Challenger (challenge C k) = Σ C (λ c → Challenger (k c))

run : ∀ s {A} → Strategy s A → Challenger s → Transcript s × A
run done a _ = tt , a
run (send M k) (m , p) ch = let r = run (k m) p (ch m) in (m , proj₁ r) , proj₂ r
run (challenge C k) p (c , ch) = let r = run (k c) (p c) ch in (c , proj₁ r) , proj₂ r

-- Honest executions, as a relation.
Run : ∀ s {A} → Strategy s A → Transcript s → A → Set
Run done a tt a′ = a ≡ a′
Run (send M k) (m , p) (m′ , t) a = Σ (m ≡ m′) (λ { P.refl → Run (k m) p t a })
Run (challenge C k) p (c , t) a = Run (k c) (p c) t a

run-Run : ∀ s {A} (p : Strategy s A) ch → Run s p (proj₁ (run s p ch)) (proj₂ (run s p ch))
run-Run done a ch = P.refl
run-Run (send M k) (m , p) ch = P.refl , run-Run (k m) p (ch m)
run-Run (challenge C k) p (c , ch) = run-Run (k c) (p c) ch

------------------------------------------------------------------------
-- Dependent append.

_⊕_ : (s : Spec) → (Transcript s → Spec) → Spec
done ⊕ f = f tt
send M k ⊕ f = send M (λ m → k m ⊕ (λ t → f (m , t)))
challenge C k ⊕ f = challenge C (λ c → k c ⊕ (λ t → f (c , t)))

split : ∀ s f → Transcript (s ⊕ f) → Σ (Transcript s) (λ t → Transcript (f t))
split done f t = tt , t
split (send M k) f (m , t) = let r = split (k m) (λ u → f (m , u)) t in (m , proj₁ r) , proj₂ r
split (challenge C k) f (c , t) = let r = split (k c) (λ u → f (c , u)) t in (c , proj₁ r) , proj₂ r

join : ∀ s f (t : Transcript s) → Transcript (f t) → Transcript (s ⊕ f)
join done f tt u = u
join (send M k) f (m , t) u = m , join (k m) (λ v → f (m , v)) t u
join (challenge C k) f (c , t) u = c , join (k c) (λ v → f (c , v)) t u

compose : ∀ s f {A B} → Strategy s A → ((t : Transcript s) → A → Strategy (f t) B) → Strategy (s ⊕ f) B
compose done f a q = q tt a
compose (send M k) f (m , p) q = m , compose (k m) (λ t → f (m , t)) p (λ t → q (m , t))
compose (challenge C k) f p q = λ c → compose (k c) (λ t → f (c , t)) (p c) (λ t → q (c , t))

-- A run of a composed strategy splits into runs of its parts.
compose-Run : ∀ s f {A B} (p : Strategy s A) (q : (t : Transcript s) → A → Strategy (f t) B) t b →
  Run (s ⊕ f) (compose s f p q) t b →
  Σ A (λ a → Run s p (proj₁ (split s f t)) a × Run (f (proj₁ (split s f t))) (q _ a) (proj₂ (split s f t)) b)
compose-Run done f a q t b r = a , P.refl , r
compose-Run (send M k) f (m , p) q (.m , t) b (P.refl , r) =
  let (a , r₁ , r₂) = compose-Run (k m) (λ u → f (m , u)) p (λ u → q (m , u)) t b r in a , (P.refl , r₁) , r₂
compose-Run (challenge C k) f p q (c , t) b r = compose-Run (k c) (λ u → f (c , u)) (p c) (λ u → q (c , u)) t b r

------------------------------------------------------------------------
-- Reductions and perfect completeness.

record Reduction (X₁ W₁ X₂ W₂ : Set) : Set₁ where
  field
    spec : X₁ → Spec
    prover : (x : X₁) → W₁ → Strategy (spec x) W₂
    verify : (x : X₁) → Transcript (spec x) → X₂

Complete : ∀ {a b} {X₁ W₁ X₂ W₂} → (X₁ → W₁ → Set a) → (X₂ → W₂ → Set b) → Reduction X₁ W₁ X₂ W₂ → Set (a Level.⊔ b)
Complete R₁ R₂ r = ∀ x w → R₁ x w → ∀ t w′ → Run (spec x) (prover x w) t w′ → R₂ (verify x t) w′
  where open Reduction r

-- Sequential composition: run r₁, then r₂ on the statement r₁ outputs.
_▹_ : ∀ {X₁ W₁ X₂ W₂ X₃ W₃} → Reduction X₁ W₁ X₂ W₂ → Reduction X₂ W₂ X₃ W₃ → Reduction X₁ W₁ X₃ W₃
r₁ ▹ r₂ = record
  { spec = λ x → R₁.spec x ⊕ (λ t → R₂.spec (R₁.verify x t))
  ; prover = λ x w → compose (R₁.spec x) _ (R₁.prover x w) (λ t w₂ → R₂.prover (R₁.verify x t) w₂)
  ; verify = λ x t → let u = split (R₁.spec x) (λ t → R₂.spec (R₁.verify x t)) t in R₂.verify (R₁.verify x (proj₁ u)) (proj₂ u) }
  where
  module R₁ = Reduction r₁
  module R₂ = Reduction r₂

compose-complete : ∀ {a b c} {X₁ W₁ X₂ W₂ X₃ W₃} {R₁ : X₁ → W₁ → Set a} {R₂ : X₂ → W₂ → Set b} {R₃ : X₃ → W₃ → Set c}
  (r₁ : Reduction X₁ W₁ X₂ W₂) (r₂ : Reduction X₂ W₂ X₃ W₃) →
  Complete R₁ R₂ r₁ → Complete R₂ R₃ r₂ → Complete R₁ R₃ (r₁ ▹ r₂)
compose-complete r₁ r₂ c₁ c₂ x w rel t w₃ r =
  let (w₂ , run₁ , run₂) = compose-Run (R₁.spec x) _ (R₁.prover x w) _ t w₃ r
  in c₂ _ w₂ (c₁ x w rel _ w₂ run₁) _ w₃ run₂
  where
  module R₁ = Reduction r₁

------------------------------------------------------------------------
-- Changing the output of a strategy.

map-output : ∀ s {A B} → (A → B) → Strategy s A → Strategy s B
map-output done f a = f a
map-output (send M k) f (m , p) = m , map-output (k m) f p
map-output (challenge C k) f p = λ c → map-output (k c) f (p c)

map-Run : ∀ s {A B} (f : A → B) (p : Strategy s A) t b → Run s (map-output s f p) t b → Σ A (λ a → Run s p t a × f a ≡ b)
map-Run done f a tt b e = a , P.refl , e
map-Run (send M k) f (m , p) (.m , t) b (P.refl , r) = let (a , r′ , e) = map-Run (k m) f p t b r in a , (P.refl , r′) , e
map-Run (challenge C k) f p (c , t) b r = map-Run (k c) f (p c) t b r

------------------------------------------------------------------------
-- Stages: reductions that keep the witness.
--
-- Most steps of a commit-and-prove protocol only transform the public
-- statement; the committed data and the prover's opening state pass
-- through. `carry` adds a public part C (e.g. a commitment) and a private
-- part S (e.g. an opening state) that the stage does not touch.

record Stage (X W X′ : Set) : Set₁ where
  field
    spec : X → Spec
    prover : (x : X) → W → Strategy (spec x) ⊤
    verify : (x : X) → Transcript (spec x) → X′

StageComplete : ∀ {a b} {X W X′} → (X → W → Set a) → (X′ → W → Set b) → Stage X W X′ → Set (a Level.⊔ b)
StageComplete R R′ st = ∀ x w → R x w → ∀ t → Run (spec x) (prover x w) t tt → R′ (verify x t) w
  where open Stage st

carry : ∀ {X W X′} {C S : Set} → Stage X W X′ → Reduction (X × C) (W × S) (X′ × C) (W × S)
carry st = record
  { spec = λ xc → Stage.spec st (proj₁ xc)
  ; prover = λ xc ws → map-output (Stage.spec st (proj₁ xc)) (λ _ → ws) (Stage.prover st (proj₁ xc) (proj₁ ws))
  ; verify = λ xc t → Stage.verify st (proj₁ xc) t , proj₂ xc }

carry-complete : ∀ {a b l} {X W X′} {C S : Set} {R : X → W → Set a} {R′ : X′ → W → Set b} (st : Stage X W X′)
  (Link : C → W → S → Set l) → StageComplete R R′ st →
  Complete (λ xc ws → R (proj₁ xc) (proj₁ ws) × Link (proj₂ xc) (proj₁ ws) (proj₂ ws))
           (λ xc ws → R′ (proj₁ xc) (proj₁ ws) × Link (proj₂ xc) (proj₁ ws) (proj₂ ws)) (carry st)
carry-complete st Link c (x , k) (w , s) (rel , link) t ws′ r with map-Run (Stage.spec st x) (λ _ → (w , s)) (Stage.prover st x w) t ws′ r
... | tt , r′ , P.refl = c x w rel t r′ , link

-- Completeness is monotone in the output relation.
weaken : ∀ {a b c} {X₁ W₁ X₂ W₂} {R₁ : X₁ → W₁ → Set a} {R₂ : X₂ → W₂ → Set b} {R₂′ : X₂ → W₂ → Set c}
  (r : Reduction X₁ W₁ X₂ W₂) → (∀ {x w} → R₂ x w → R₂′ x w) → Complete R₁ R₂ r → Complete R₁ R₂′ r
weaken r f c x w rel t w′ run = f (c x w rel t w′ run)
