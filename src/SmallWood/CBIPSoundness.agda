{-# OPTIONS --safe --without-K #-}
-- CBIP preserves round-by-round soundness (ePrint 2026/2880, Appendix D.2,
-- Definition 13 and Lemma 3).
--
-- An SC-IP is round-by-round sound relative to the witness (`SCRBR`) when,
-- for x and w, a state function on the round tree satisfies
--   1. the root is alive iff R x w;
--   2. a complete transcript is alive iff the residual checks hold;
--   3–4. prover messages keep doom, and a challenge leaves doom with
--        probability at most ε (`RoundByRound.Preserves`), for public
--        coins drawn from fixed per-round samplers (`publicCoin`).
-- In the CBIP execution with mask μ the prover sends m̄ = m + μ on the
-- same round tree. Lemma 3 (`Lemma3`): the state function read through
-- the unmasking m = m̄ − μ (`unmaskL`) keeps the root condition
-- (`root-iff`) and doom preservation with the same ε (`cbip-preserves`);
-- a complete masked transcript is alive iff the SVCS instance built from
-- it is satisfied by (w, μ ++ r) (`checks-iff`, from `satisfies-iff`).
-- Coins are public: each round's challenge comes from a fixed sampler
-- (`publicCoin`), so the transition probabilities are unchanged.
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module SmallWood.CBIPSoundness {ℓ} (K : CommutativeRing 0ℓ ℓ) {A : Set} (ι : A → CommutativeRing.Carrier K) (ω ρ : ℕ) where

import Data.Nat.Base as N
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; replicate; zipWith)
import Data.Vec.Base as Vec
import Data.Vec.Functional as DVF
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.Vec.Relation.Unary.All as VAll
import Data.Vec.Relation.Unary.All.Properties as VAllP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; _≤_)
import Data.Rational.Properties as QP
open import Probability.Rational using (Pr; weights; E-cong; indicator)
open import SmallWood.Interaction using (Spec; done; send; challenge; Transcript; Strategy)
open import SmallWood.SVCS K ι
open import SmallWood.CBIP K ι ω ρ
open import SmallWood.Probability using (Sampler; Law; expect)
open import SmallWood.Statistical using (expect-mono)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Data.Empty using (⊥-elim)
open import SmallWood.RoundByRound using (Label; here; final; Preserves)
open import SmallWood.KnowledgeSoundness using (PState; alive; doomed; is-doomed)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Ring ring using (-‿distribʳ-*; -‿+-comm; -0#≈0#)
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (medial)

------------------------------------------------------------------------
-- Vector subtraction.

_⊖_ : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier n
_⊖_ = zipWith _-_

private
  dot-⊖ : ∀ {n} (a x y : Vec Carrier n) → dot a (x ⊖ y) ≈ dot a x - dot a y
  dot-⊖ [] [] [] = sym (trans (+-cong refl -0#≈0#) (+-identityʳ 0#))
  dot-⊖ (a ∷ as) (x ∷ xs) (y ∷ ys) = begin
    a * (x - y) + dot as (xs ⊖ ys)          ≈⟨ +-cong (trans (distribˡ a x (- y)) (+-cong refl (sym (-‿distribʳ-* a y)))) (dot-⊖ as xs ys) ⟩
    (a * x - a * y) + (dot as xs - dot as ys) ≈⟨ medial (a * x) (- (a * y)) (dot as xs) (- dot as ys) ⟩
    (a * x + dot as xs) + (- (a * y) + - dot as ys) ≈⟨ +-cong refl (-‿+-comm (a * y) (dot as ys)) ⟩
    (a * x + dot as xs) - (a * y + dot as ys) ∎

  -- x + P ≈ y  ⇔  x ≈ y − P.
  cancel→ : ∀ x P y → x + P ≈ y → x ≈ y - P
  cancel→ x P y h = begin
    x                 ≈⟨ sym (trans (+-assoc x P (- P)) (trans (+-cong refl (-‿inverseʳ P)) (+-identityʳ x))) ⟩
    (x + P) - P       ≈⟨ +-cong h refl ⟩
    y - P ∎

  cancel← : ∀ x P y → x ≈ y - P → x + P ≈ y
  cancel← x P y h = begin
    x + P             ≈⟨ +-cong h refl ⟩
    (y - P) + P       ≈⟨ trans (+-assoc y (- P) P) (trans (+-cong refl (-‿inverseˡ P)) (+-identityʳ y)) ⟩
    y ∎

  padded : ∀ {ν} (b μ : Vec Carrier ν) r → dot (b ++ replicate ρ 0#) (μ ++ r) ≈ dot b μ
  padded b μ r = trans (dot-++ b (replicate ρ 0#) μ r) (trans (+-cong refl (dot-zeros r)) (+-identityʳ _))

  ⊖-++ : ∀ {m n} (a c : Vec Carrier m) (b d : Vec Carrier n) → (a ++ b) ⊖ (c ++ d) ≡ (a ⊖ c) ++ (b ⊖ d)
  ⊖-++ [] [] b d = P.refl
  ⊖-++ (x ∷ a) (y ∷ c) b d = P.cong (x - y ∷_) (⊖-++ a c b d)

  -- (M + c) − P ≈ (M − P) + c.
  swap : ∀ M c P → (M + c) - P ≈ (M - P) + c
  swap M c P = begin
    (M + c) - P   ≈⟨ +-assoc M c (- P) ⟩
    M + (c - P)   ≈⟨ +-cong refl (+-comm c (- P)) ⟩
    M + (- P + c) ≈⟨ sym (+-assoc M (- P) c) ⟩
    (M - P) + c ∎

  Pr-cong : ∀ {n} (w : DVF.Vector ℚ n) {a b : _ → Bool} → (∀ i → a i ≡ b i) → Pr w a ≡ Pr w b
  Pr-cong w eq = E-cong {w = w} (λ _ → P.refl) (λ i → P.cong indicator (eq i))

------------------------------------------------------------------------
-- The SVCS instance of a masked transcript, read back: it is satisfied by
-- (w, μ ++ r) exactly when the residual checks hold on m̄ − μ.

module _ {sh : Shape} where
  private
    ν = total sh
    τ = ν N.+ ρ

  -- ψ(μ ++ r) = α(m̄ − μ).
  shifted-value : ∀ w (μ : Vec Carrier ν) r m̄ α → apply ω τ (shifted {sh = sh} m̄ α) (w , μ ++ r) ≈ affine α (m̄ ⊖ μ)
  shifted-value w μ r m̄ (α , α₀) = begin
    (dot (replicate ω 0#) (map ι w) + dot (map -_ α ++ replicate ρ 0#) (μ ++ r)) + (dot α m̄ + α₀)
      ≈⟨ +-cong (trans (+-cong (dot-zeros (map ι w)) (trans (padded (map -_ α) μ r) (dot-neg α μ))) (+-identityˡ _)) refl ⟩
    - P + (M + α₀)    ≈⟨ +-comm (- P) _ ⟩
    (M + α₀) - P      ≈⟨ swap M α₀ P ⟩
    (M - P) + α₀      ≈⟨ +-cong (sym (dot-⊖ α m̄ μ)) refl ⟩
    dot α (m̄ ⊖ μ) + α₀ ∎
    where
    M = dot α m̄
    P = dot α μ

  private
    eval-lhs : ∀ w μ r m̄ (e : Vec Carrier ω × Carrier × Affine ν) →
      apply ω τ (proj₁ (evaluation {sh = sh} m̄ e)) (w , μ ++ r) ≈ (dot (proj₁ e) (map ι w) + proj₁ (proj₂ e)) + dot (proj₁ (proj₂ (proj₂ e))) μ
    eval-lhs w μ r m̄ (a , c , φ , φ₀) = begin
      (W + dot (φ ++ replicate ρ 0#) (μ ++ r)) + c ≈⟨ +-cong (+-cong refl (padded φ μ r)) refl ⟩
      (W + P) + c   ≈⟨ +-assoc W P c ⟩
      W + (P + c)   ≈⟨ +-cong refl (+-comm P c) ⟩
      W + (c + P)   ≈⟨ sym (+-assoc W c P) ⟩
      (W + c) + P ∎
      where
      W = dot a (map ι w)
      P = dot φ μ

    eval→ : ∀ w μ r m̄ e → apply ω τ (proj₁ (evaluation {sh = sh} m̄ e)) (w , μ ++ r) ≈ proj₂ (evaluation {sh = sh} m̄ e) →
      dot (proj₁ e) (map ι w) + proj₁ (proj₂ e) ≈ affine (proj₂ (proj₂ e)) (m̄ ⊖ μ)
    eval→ w μ r m̄ e@(a , c , φ , φ₀) h =
      trans (cancel→ _ _ _ (trans (sym (eval-lhs w μ r m̄ e)) h)) (trans (swap (dot φ m̄) φ₀ (dot φ μ)) (+-cong (sym (dot-⊖ φ m̄ μ)) refl))

    eval← : ∀ w μ r m̄ e → dot (proj₁ e) (map ι w) + proj₁ (proj₂ e) ≈ affine (proj₂ (proj₂ e)) (m̄ ⊖ μ) →
      apply ω τ (proj₁ (evaluation {sh = sh} m̄ e)) (w , μ ++ r) ≈ proj₂ (evaluation {sh = sh} m̄ e)
    eval← w μ r m̄ e@(a , c , φ , φ₀) h =
      trans (eval-lhs w μ r m̄ e) (cancel← _ _ _ (trans h (trans (+-cong (dot-⊖ φ m̄ μ) refl) (sym (swap (dot φ m̄) φ₀ (dot φ μ))))))

    mult-iff : ∀ w μ r m̄ (f : Affine ν × Affine ν × Affine ν) →
      let v = λ α → apply ω τ (shifted {sh = sh} m̄ α) (w , μ ++ r) ; u = λ α → affine α (m̄ ⊖ μ) in
      (v (proj₁ f) * v (proj₁ (proj₂ f)) ≈ v (proj₂ (proj₂ f)) → u (proj₁ f) * u (proj₁ (proj₂ f)) ≈ u (proj₂ (proj₂ f))) ×
      (u (proj₁ f) * u (proj₁ (proj₂ f)) ≈ u (proj₂ (proj₂ f)) → v (proj₁ f) * v (proj₁ (proj₂ f)) ≈ v (proj₂ (proj₂ f)))
    mult-iff w μ r m̄ (α , β , γ) =
      (λ h → trans (*-cong (sym (sv α)) (sym (sv β))) (trans h (sv γ))) ,
      (λ h → trans (*-cong (sv α) (sv β)) (trans h (sym (sv γ))))
      where sv = shifted-value w μ r m̄

  satisfies-iff : ∀ {k} (ch : Checks ν k) w (μ : Vec Carrier ν) r m̄ →
    (Satisfies ω τ (instance′ {sh = sh} ch m̄) (w , μ ++ r) → Holds ch w (m̄ ⊖ μ)) ×
    (Holds ch w (m̄ ⊖ μ) → Satisfies ω τ (instance′ {sh = sh} ch m̄) (w , μ ++ r))
  satisfies-iff ch w μ r m̄ =
    (λ (ev , mu) → All.map (λ {e} → eval→ w μ r m̄ e) (AllP.map⁻ {f = evaluation {sh = sh} m̄} ev)
                 , VAll.map (λ {f} → proj₁ (mult-iff w μ r m̄ f)) (VAllP.map⁻ {f = triple} mu)) ,
    (λ (ev , mu) → AllP.map⁺ {f = evaluation {sh = sh} m̄} (All.map (λ {e} → eval← w μ r m̄ e) ev)
                 , VAllP.map⁺ {f = triple} (VAll.map (λ {f} → proj₂ (mult-iff w μ r m̄ f)) mu))
    where
    triple : Affine ν × Affine ν × Affine ν → Form ω τ × Form ω τ × Form ω τ
    triple f = shifted {sh = sh} m̄ (proj₁ f) , shifted {sh = sh} m̄ (proj₁ (proj₂ f)) , shifted {sh = sh} m̄ (proj₂ (proj₂ f))

------------------------------------------------------------------------
-- Public coins and the unmasking bijection on the round tree.

Samplers : Shape → Set₁
Samplers List.[] = Level.Lift _ ⊤
Samplers ((a , C) List.∷ sh) = Sampler C × Samplers sh

-- Public-coin law: round i's challenge is drawn from its fixed sampler,
-- independently of the transcript.
publicCoin : ∀ sh → Samplers sh → Law (rounds sh)
publicCoin List.[] _ = tt
publicCoin ((a , C) List.∷ sh) (s , ss) = λ _ → s , λ _ → publicCoin sh ss

unmaskT : ∀ sh → Vec Carrier (total sh) → Transcript (rounds sh) → Transcript (rounds sh)
unmaskT List.[] μ t = t
unmaskT ((a , C) List.∷ sh) μ (m̄ , c , t) = m̄ ⊖ take a μ , c , unmaskT sh (drop a μ) t

-- The state of a masked partial transcript is the state of its unmasking.
unmaskL : ∀ {S} sh → Vec Carrier (total sh) → Label S (rounds sh) → Label S (rounds sh)
unmaskL List.[] μ σ = σ
unmaskL ((a , C) List.∷ sh) μ (b , σ) =
  b , λ m̄ → proj₁ (σ (m̄ ⊖ take a μ)) , λ c → unmaskL sh (drop a μ) (proj₂ (σ (m̄ ⊖ take a μ)) c)

here-unmask : ∀ {S} sh μ (σ : Label S (rounds sh)) → here (rounds sh) (unmaskL sh μ σ) ≡ here (rounds sh) σ
here-unmask List.[] μ σ = P.refl
here-unmask (_ List.∷ sh) μ σ = P.refl

final-unmask : ∀ {S} sh μ (σ : Label S (rounds sh)) t → final (rounds sh) (unmaskL sh μ σ) t ≡ final (rounds sh) σ (unmaskT sh μ t)
final-unmask List.[] μ σ tt = P.refl
final-unmask ((a , C) List.∷ sh) μ (b , σ) (m̄ , c , t) = final-unmask sh (drop a μ) (proj₂ (σ (m̄ ⊖ take a μ)) c) t

coins-unmask : ∀ sh μ t → coins sh (unmaskT sh μ t) ≡ coins sh t
coins-unmask List.[] μ t = P.refl
coins-unmask ((a , C) List.∷ sh) μ (m̄ , c , t) = P.cong (c ,_) (coins-unmask sh (drop a μ) t)

messages-unmask : ∀ sh μ t → messages sh (unmaskT sh μ t) ≡ messages sh t ⊖ μ
messages-unmask List.[] [] t = P.refl
messages-unmask ((a , C) List.∷ sh) μ (m̄ , c , t) =
  P.trans (P.cong ((m̄ ⊖ take a μ) ++_) (messages-unmask sh (drop a μ) t))
    (P.trans (P.sym (⊖-++ m̄ (take a μ) (messages sh t) (drop a μ)))
      (P.cong ((m̄ ++ messages sh t) ⊖_) (take-drop a μ)))

-- Doom preservation (conditions 3–4) transports along unmasking, with the
-- same error, because the public-coin law does not see the messages.
preserves-unmask : ∀ {S} (bad : S → Bool) ε sh ss μ (σ : Label S (rounds sh)) →
  Preserves bad ε (rounds sh) σ (publicCoin sh ss) → Preserves bad ε (rounds sh) (unmaskL sh μ σ) (publicCoin sh ss)
preserves-unmask bad ε List.[] ss μ σ pr = pr
preserves-unmask bad ε ((a , C) List.∷ sh) ((n , d , pick) , ss) μ (b , σ) (keep , ps) =
  (λ h m̄ → keep h (m̄ ⊖ take a μ)) ,
  λ m̄ → let (esc , qs) = ps (m̄ ⊖ take a μ) in
    (λ h → QP.≤-trans (QP.≤-reflexive (Pr-cong (weights d) (λ i → P.cong (λ x → not (bad x)) (here-unmask sh (drop a μ) (proj₂ (σ (m̄ ⊖ take a μ)) (pick i)))))) (esc h)) ,
    λ c → preserves-unmask bad ε sh ss (drop a μ) (proj₂ (σ (m̄ ⊖ take a μ)) c) (qs c)

------------------------------------------------------------------------
-- Definition 13 and Lemma 3.

module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} {k : ℕ} (ip : SCIP X R sh k) (ss : Samplers sh) (ε : ℚ) where
  private ν = total sh

  record SCRBR (x : X) (w : Vec A ω) : Set (Level.suc 0ℓ Level.⊔ ℓ) where
    field
      state : Label PState (rounds sh)
      root→ : here (rounds sh) state ≡ alive → R x w
      root← : R x w → here (rounds sh) state ≡ alive
      checks→ : ∀ t → final (rounds sh) state t ≡ alive → Holds (SCIP.checks ip x (coins sh t)) w (messages sh t)
      checks← : ∀ t → Holds (SCIP.checks ip x (coins sh t)) w (messages sh t) → final (rounds sh) state t ≡ alive
      preserves : Preserves is-doomed ε (rounds sh) state (publicCoin sh ss)

  -- Lemma 3. The CBIP state function `unmaskL sh μ state`: conditions 1,
  -- 3, 4 as before; condition 2 against the SVCS instance.
  module Lemma3 {x w} (rbr : SCRBR x w) (μ : Vec Carrier ν) (r : Vec Carrier ρ) where
    open SCRBR rbr

    cbip-state : Label PState (rounds sh)
    cbip-state = unmaskL sh μ state

    root-iff : (here (rounds sh) cbip-state ≡ alive → R x w) × (R x w → here (rounds sh) cbip-state ≡ alive)
    root-iff = (λ h → root→ (P.trans (P.sym (here-unmask sh μ state)) h)) , (λ h → P.trans (here-unmask sh μ state) (root← h))

    private
      Inst : Transcript (rounds sh) → Set ℓ
      Inst t̄ = Satisfies ω (ν N.+ ρ) (instance′ {sh = sh} (SCIP.checks ip x (coins sh t̄)) (messages sh t̄)) (w , μ ++ r)

      holds-at : ∀ t̄ → Holds (SCIP.checks ip x (coins sh (unmaskT sh μ t̄))) w (messages sh (unmaskT sh μ t̄)) ≡
                       Holds (SCIP.checks ip x (coins sh t̄)) w (messages sh t̄ ⊖ μ)
      holds-at t̄ = P.cong₂ (λ c m → Holds (SCIP.checks ip x c) w m) (coins-unmask sh μ t̄) (messages-unmask sh μ t̄)

    checks-iff : ∀ t̄ → (final (rounds sh) cbip-state t̄ ≡ alive → Inst t̄) × (Inst t̄ → final (rounds sh) cbip-state t̄ ≡ alive)
    checks-iff t̄ =
      (λ h → proj₂ (satisfies-iff {sh = sh} ch w μ r m̄) (P.subst (λ X → X) (holds-at t̄) (checks→ (unmaskT sh μ t̄) (P.trans (P.sym (final-unmask sh μ state t̄)) h)))) ,
      (λ h → P.trans (final-unmask sh μ state t̄) (checks← (unmaskT sh μ t̄) (P.subst (λ X → X) (P.sym (holds-at t̄)) (proj₁ (satisfies-iff {sh = sh} ch w μ r m̄) h))))
      where
      ch = SCIP.checks ip x (coins sh t̄)
      m̄ = messages sh t̄

    cbip-preserves : Preserves is-doomed ε (rounds sh) cbip-state (publicCoin sh ss)
    cbip-preserves = preserves-unmask is-doomed ε sh ss μ state preserves

------------------------------------------------------------------------
-- Soundness transfer along masking.
--
-- A (malicious) CBIP prover P̄ on the round tree is, after unmasking its
-- messages, an SC-IP prover `unmaskS μ P̄` facing the same public-coin
-- law (`expect-unmask`). If the SVCS instance of a masked transcript is
-- satisfied by (w, μ ++ r), the residual checks hold on the unmasked
-- transcript (`satisfies-iff`). Hence any bound on the probability that
-- the residual checks hold, valid for every SC-IP prover, bounds the
-- probability that the CBIP output instance is satisfied (`cbip-sound`).
-- This is the use of Lemma 3 in the proofs of Theorems 2–3, stated as a
-- probability transfer rather than a transfer of state functions.

unmaskS : ∀ sh → Vec Carrier (total sh) → ∀ {B} → Strategy (rounds sh) B → Strategy (rounds sh) B
unmaskS List.[] μ p = p
unmaskS ((a , C) List.∷ sh) μ (m̄ , p) = m̄ ⊖ take a μ , λ c → unmaskS sh (drop a μ) (p c)

expect-unmask : ∀ sh ss μ {B} (P̄ : Strategy (rounds sh) B) (g : Transcript (rounds sh) → B → ℚ) →
  expect (rounds sh) P̄ (publicCoin sh ss) (λ t b → g (unmaskT sh μ t) b) ≡ expect (rounds sh) (unmaskS sh μ P̄) (publicCoin sh ss) g
expect-unmask List.[] ss μ P̄ g = P.refl
expect-unmask ((a , C) List.∷ sh) ((n , d , pick) , ss) μ (m̄ , p) g =
  E-cong {w = weights d} (λ _ → P.refl)
    (λ i → expect-unmask sh ss (drop a μ) (p (pick i)) (λ t b → g (m̄ ⊖ take a μ , pick i , t) b))

module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} {k : ℕ} (ip : SCIP X R sh k) (ss : Samplers sh) (x : X) (w : Vec A ω)
  (holds? : ∀ t → Dec (Holds (SCIP.checks ip x (coins sh t)) w (messages sh t)))
  (μ : Vec Carrier (total sh)) (r : Vec Carrier ρ)
  (sat? : ∀ t̄ → Dec (Satisfies ω (total sh N.+ ρ) (instance′ {sh = sh} (SCIP.checks ip x (coins sh t̄)) (messages sh t̄)) (w , μ ++ r))) where

  private
    contained : ∀ t̄ → indicator (does (sat? t̄)) ≤ indicator (does (holds? (unmaskT sh μ t̄)))
    contained t̄ = go (sat? t̄) (holds? (unmaskT sh μ t̄))
      where
      go : ∀ (s : Dec _) (h : Dec _) → indicator (does s) ≤ indicator (does h)
      go (no _) h = ind-nn (does h)
        where
        ind-nn : ∀ b → ℚ.0ℚ ≤ indicator b
        ind-nn true = QP.nonNegative⁻¹ ℚ.1ℚ
        ind-nn false = QP.≤-refl
      go (yes _) (yes _) = QP.≤-refl
      go (yes s) (no ¬h) = ⊥-elim (¬h (P.subst (λ X → X)
        (P.sym (P.cong₂ (λ c m → Holds (SCIP.checks ip x c) w m) (coins-unmask sh μ t̄) (messages-unmask sh μ t̄)))
        (proj₁ (satisfies-iff {sh = sh} (SCIP.checks ip x (coins sh t̄)) w μ r (messages sh t̄)) s)))

  cbip-sound : ∀ {ε} → (∀ {B} (P : Strategy (rounds sh) B) → expect (rounds sh) P (publicCoin sh ss) (λ t _ → indicator (does (holds? t))) ≤ ε) →
    ∀ {B} (P̄ : Strategy (rounds sh) B) → expect (rounds sh) P̄ (publicCoin sh ss) (λ t̄ _ → indicator (does (sat? t̄))) ≤ ε
  cbip-sound bound P̄ = QP.≤-trans (expect-mono (rounds sh) P̄ (publicCoin sh ss) (λ t̄ _ → contained t̄))
    (QP.≤-trans (QP.≤-reflexive (expect-unmask sh ss μ P̄ (λ t _ → indicator (does (holds? t))))) (bound (unmaskS sh μ P̄)))
