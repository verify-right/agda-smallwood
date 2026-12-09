{-# OPTIONS --safe --without-K #-}
-- Sum-check-based interactive proofs and the CBIP masking stage
-- (ePrint 2026/2880, Definition 11 and §3.1, "From Interactive Proofs to
-- SVCS Instances").
--
-- An SC-IP with a fixed round shape (message length aᵢ, challenge type
-- Cᵢ per round) has prover messages m ∈ K^ν, ν = Σ aᵢ. At the end both
-- parties compute, from the statement and the challenges, residual checks
-- on (w, m):
--   * evaluation checks ⟨a, ι(w)⟩ + c = ⟨φ, m⟩ + φ₀;
--   * multiplication checks α(m)·β(m) = γ(m) with affine α, β, γ.
-- `SCIP.complete` is Definition 11's completeness requirement.
--
-- CBIP: the prover holds a trace t = μ ++ r ∈ K^(ν+ρ) and sends
-- m̄ = m + μ. Substituting m = m̄ − μ turns every check into an SVCS
-- constraint on (w, t) (`instance`). `cbip-complete`: an honest masked
-- run yields an SVCS instance that the honest (w, t) satisfies. The
-- verifier sees only m̄ and the challenges; w and t stay private.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module SmallWood.CBIP {ℓ} (K : CommutativeRing 0ℓ ℓ) {A : Set} (ι : A → CommutativeRing.Carrier K) (ω ρ : ℕ) where

import Data.Nat.Base as N
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; replicate; zipWith)
open import Data.List.Base using (List; []; _∷_)
import Data.List.Base as List
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.Vec.Relation.Unary.All as VAll
import Data.Vec.Relation.Unary.All.Properties as VAllP
import Data.Vec.Base as Vec
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import SmallWood.SVCS K ι

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Round shapes.

Shape : Set₁
Shape = List (ℕ × Set)

total : Shape → ℕ
total [] = 0
total ((a , _) ∷ sh) = a N.+ total sh

rounds : Shape → Spec
rounds [] = done
rounds ((a , C) ∷ sh) = send (Vec Carrier a) (λ _ → challenge C (λ _ → rounds sh))

Coins : Shape → Set
Coins [] = ⊤
Coins ((_ , C) ∷ sh) = C × Coins sh

coins : ∀ sh → Transcript (rounds sh) → Coins sh
coins [] tt = tt
coins ((a , C) ∷ sh) (m , c , t) = c , coins sh t

messages : ∀ sh → Transcript (rounds sh) → Vec Carrier (total sh)
messages [] tt = []
messages ((a , C) ∷ sh) (m , c , t) = m ++ messages sh t

------------------------------------------------------------------------
-- Residual checks.

Affine : ℕ → Set
Affine ν = Vec Carrier ν × Carrier

affine : ∀ {ν} → Affine ν → Vec Carrier ν → Carrier
affine (α , α₀) m = dot α m + α₀

record Checks (ν m : ℕ) : Set where
  field
    evals : List (Vec Carrier ω × Carrier × Affine ν)
    mults : Vec (Affine ν × Affine ν × Affine ν) m

Holds : ∀ {ν m} → Checks ν m → Vec A ω → Vec Carrier ν → Set ℓ
Holds ch w m = All (λ e → dot (proj₁ e) (map ι w) + proj₁ (proj₂ e) ≈ affine (proj₂ (proj₂ e)) m) (Checks.evals ch)
             × VAll.All (λ f → affine (proj₁ f) m * affine (proj₁ (proj₂ f)) m ≈ affine (proj₂ (proj₂ f)) m) (Checks.mults ch)

record SCIP (X : Set) (R : X → Vec A ω → Set ℓ) (sh : Shape) (m : ℕ) : Set (Level.suc 0ℓ Level.⊔ ℓ) where
  field
    prover : X → Vec A ω → Strategy (rounds sh) ⊤
    checks : X → Coins sh → Checks (total sh) m
    complete : ∀ x w → R x w → ∀ t → Run (rounds sh) (prover x w) t tt → Holds (checks x (coins sh t)) w (messages sh t)

------------------------------------------------------------------------
-- Masking.

take : ∀ a {n} → Vec Carrier (a N.+ n) → Vec Carrier a
take N.zero v = []
take (N.suc a) (x ∷ v) = x ∷ take a v

drop : ∀ a {n} → Vec Carrier (a N.+ n) → Vec Carrier n
drop N.zero v = v
drop (N.suc a) (x ∷ v) = drop a v

take-drop : ∀ a {n} (v : Vec Carrier (a N.+ n)) → take a v ++ drop a v ≡ v
take-drop N.zero v = P.refl
take-drop (N.suc a) (x ∷ v) = P.cong (x ∷_) (take-drop a v)

zipWith-++ : ∀ {m n} (a c : Vec Carrier m) (b d : Vec Carrier n) → zipWith _+_ (a ++ b) (c ++ d) ≡ zipWith _+_ a c ++ zipWith _+_ b d
zipWith-++ [] [] b d = P.refl
zipWith-++ (x ∷ a) (y ∷ c) b d = P.cong (x + y ∷_) (zipWith-++ a c b d)

mask : ∀ sh → Vec Carrier (total sh) → Strategy (rounds sh) ⊤ → Strategy (rounds sh) ⊤
mask [] μ p = p
mask ((a , C) ∷ sh) μ (m , p) = zipWith _+_ m (take a μ) , λ c → mask sh (drop a μ) (p c)

-- A masked run is an honest run with masked messages and the same coins.
mask-Run : ∀ sh μ p t → Run (rounds sh) (mask sh μ p) t tt →
  Σ (Transcript (rounds sh)) (λ t₀ → Run (rounds sh) p t₀ tt × coins sh t₀ ≡ coins sh t × messages sh t ≡ zipWith _+_ (messages sh t₀) μ)
mask-Run [] [] p tt r = tt , r , P.refl , P.refl
mask-Run ((a , C) ∷ sh) μ (m , p) (.(zipWith _+_ m (take a μ)) , c , t) (P.refl , r) =
  let (t₀ , r₀ , same-coins , same-messages) = mask-Run sh (drop a μ) (p c) t r
  in (m , c , t₀) , (P.refl , r₀) , P.cong (c ,_) same-coins
   , P.trans (P.cong (zipWith _+_ m (take a μ) ++_) same-messages)
       (P.trans (P.sym (zipWith-++ m (take a μ) (messages sh t₀) (drop a μ)))
         (P.cong (zipWith _+_ (m ++ messages sh t₀)) (take-drop a μ)))

------------------------------------------------------------------------
-- The SVCS instance of a masked transcript.

module _ {sh : Shape} where
  private
    ν = total sh
    τ = ν N.+ ρ

  -- ⟨a, ι(w)⟩ + c = ⟨φ, m̄ − μ⟩ + φ₀  ⇔  ⟨a, ι(w)⟩ + ⟨φ, μ⟩ + c = ⟨φ, m̄⟩ + φ₀.
  evaluation : Vec Carrier ν → Vec Carrier ω × Carrier × Affine ν → Form ω τ × Carrier
  evaluation m̄ (a , c , φ , φ₀) = form a (φ ++ replicate ρ 0#) c , dot φ m̄ + φ₀

  -- α(m̄ − μ) = ⟨−α, μ⟩ + (⟨α, m̄⟩ + α₀).
  shifted : Vec Carrier ν → Affine ν → Form ω τ
  shifted m̄ (α , α₀) = form (replicate ω 0#) (map -_ α ++ replicate ρ 0#) (dot α m̄ + α₀)

  instance′ : ∀ {m} → Checks ν m → Vec Carrier ν → Instance ω τ m
  instance′ ch m̄ = record
    { linear = List.map (evaluation m̄) (Checks.evals ch)
    ; mult = Vec.map (λ f → shifted m̄ (proj₁ f) , shifted m̄ (proj₁ (proj₂ f)) , shifted m̄ (proj₂ (proj₂ f))) (Checks.mults ch) }

  private
    -- ⟨b ++ 0, μ ++ r⟩ = ⟨b, μ⟩.
    padded : ∀ (b μ : Vec Carrier ν) r → dot (b ++ replicate ρ 0#) (μ ++ r) ≈ dot b μ
    padded b μ r = trans (dot-++ b (replicate ρ 0#) μ r) (trans (+-cong refl (dot-zeros r)) (+-identityʳ _))

    evaluation-sound : ∀ w μ r m e → dot (proj₁ e) (map ι w) + proj₁ (proj₂ e) ≈ affine (proj₂ (proj₂ e)) m →
      apply ω τ (proj₁ (evaluation (zipWith _+_ m μ) e)) (w , μ ++ r) ≈ proj₂ (evaluation (zipWith _+_ m μ) e)
    evaluation-sound w μ r m (a , c , φ , φ₀) h = begin
      (dot a (map ι w) + dot (φ ++ replicate ρ 0#) (μ ++ r)) + c  ≈⟨ +-cong (+-cong refl (padded φ μ r)) refl ⟩
      (W + P) + c                                                 ≈⟨ +-assoc W P c ⟩
      W + (P + c)                                                 ≈⟨ +-cong refl (+-comm P c) ⟩
      W + (c + P)                                                 ≈⟨ sym (+-assoc W c P) ⟩
      (W + c) + P                                                 ≈⟨ +-cong h refl ⟩
      (dot φ m + φ₀) + P                                          ≈⟨ +-assoc _ φ₀ P ⟩
      dot φ m + (φ₀ + P)                                          ≈⟨ +-cong refl (+-comm φ₀ P) ⟩
      dot φ m + (P + φ₀)                                          ≈⟨ sym (+-assoc _ P φ₀) ⟩
      (dot φ m + P) + φ₀                                          ≈⟨ +-cong (sym (dot-+ φ m μ)) refl ⟩
      dot φ (zipWith _+_ m μ) + φ₀ ∎
      where
      W = dot a (map ι w)
      P = dot φ μ

    shifted-sound : ∀ w μ r m α → apply ω τ (shifted (zipWith _+_ m μ) α) (w , μ ++ r) ≈ affine α m
    shifted-sound w μ r m (α , α₀) = begin
      (dot (replicate ω 0#) (map ι w) + dot (map -_ α ++ replicate ρ 0#) (μ ++ r)) + (dot α (zipWith _+_ m μ) + α₀)
        ≈⟨ +-cong (trans (+-cong (dot-zeros (map ι w)) (trans (padded (map -_ α) μ r) (dot-neg α μ))) (+-identityˡ _)) (+-cong (dot-+ α m μ) refl) ⟩
      - P + ((M + P) + α₀)            ≈⟨ +-cong refl (trans (+-assoc M P α₀) (trans (+-cong refl (+-comm P α₀)) (sym (+-assoc M α₀ P)))) ⟩
      - P + ((M + α₀) + P)            ≈⟨ +-comm (- P) _ ⟩
      ((M + α₀) + P) + - P            ≈⟨ trans (+-assoc _ P (- P)) (trans (+-cong refl (-‿inverseʳ P)) (+-identityʳ _)) ⟩
      M + α₀ ∎
      where
      M = dot α m
      P = dot α μ

  satisfies : ∀ {k} (ch : Checks ν k) w m μ r → Holds ch w m → Satisfies ω τ (instance′ ch (zipWith _+_ m μ)) (w , μ ++ r)
  satisfies ch w m μ r (evals , mults) =
      AllP.map⁺ (All.map (λ {e} h → evaluation-sound w μ r m e h) evals)
    , VAllP.map⁺ (VAll.map (λ {f} h → trans (*-cong (shifted-sound w μ r m (proj₁ f)) (shifted-sound w μ r m (proj₁ (proj₂ f))))
                                           (trans h (sym (shifted-sound w μ r m (proj₂ (proj₂ f)))))) mults)

------------------------------------------------------------------------
-- The CBIP stage.

cbip : ∀ {X R sh m} → SCIP X R sh m → Stage X (Witness ω (total sh N.+ ρ)) (Instance ω (total sh N.+ ρ) m)
cbip {sh = sh} ip = record
  { spec = λ _ → rounds sh
  ; prover = λ x wt → mask sh (take (total sh) (proj₂ wt)) (SCIP.prover ip x (proj₁ wt))
  ; verify = λ x t → instance′ {sh = sh} (SCIP.checks ip x (coins sh t)) (messages sh t) }

cbip-complete : ∀ {X R sh m} (ip : SCIP X R sh m) →
  StageComplete (λ x wt → R x (proj₁ wt)) (λ i wt → Satisfies ω (total sh N.+ ρ) i wt) (cbip ip)
cbip-complete {sh = sh} ip x (w , t) rel t̄ r
  with mask-Run sh (take (total sh) t) (SCIP.prover ip x w) t̄ r
... | t₀ , r₀ , same-coins , same-messages
  rewrite P.sym same-coins | same-messages =
  P.subst (λ v → Satisfies ω (total sh N.+ ρ) (instance′ {sh = sh} (SCIP.checks ip x (coins sh t₀)) (zipWith _+_ (messages sh t₀) (take (total sh) t))) (w , v)) (take-drop (total sh) t)
    (satisfies {sh = sh} (SCIP.checks ip x (coins sh t₀)) w (messages sh t₀) (take (total sh) t) (drop (total sh) t)
      (SCIP.complete ip x w rel t₀ r₀))
