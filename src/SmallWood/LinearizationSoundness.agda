{-# OPTIONS --safe --without-K #-}
-- Round-by-round soundness of the linearization stage
-- (ePrint 2026/2880, §3.2; the per-stage part of Definition 13).
--
-- Fix the instance i and the committed witness z (in Compiler 1 z is
-- committed before this stage, so it does not depend on the challenge).
-- The stage is: P sends q′, V samples r, P sends v (`LinearizationStage`).
-- For an arbitrary, possibly malicious, q′ the values q′ⱼ − tⱼ(z) define
-- a polynomial q̃ of degree ≤ m − 1 (`q̃`), fixed before r.
--   * `accepts`: if the output constraints hold at z, then
--     p₁(r) = v and v·p₂(r) − p₃(r) − Z(r)·q̃(r) = 0, where p₁, p₂, p₃
--     interpolate the input forms at z. Hence D(r) = 0 for
--     D = p₁p₂ − p₃ − Z·q̃ (`passes`).
--   * State function (`state`): before r, alive iff the input instance is
--     satisfied by z; after r, alive iff the input linear constraints hold
--     and D(r) = 0. Prover messages do not change the state.
--   * `preserves`: with r uniform on K ∖ {x₁, …, x_m}, listed as c ∷ cs,
--     a doomed state becomes alive with probability at most
--     ε = (2m − 1)/(|K| − m) (`LinearizationRBR.transition`).
--   * `sound`: if z does not satisfy the input instance, then for every
--     prover strategy Pr[z satisfies the output instance] ≤ ε.
-- Assumptions: K finite, without zero divisors, 1 ≠ 0; node differences
-- are units (as for completeness). The rounded 2m/|K| form under
-- 2m² ≤ |K| is `Linearization.Constraints.rounded`.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; _∷_)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
import Polynomial.Newton
module SmallWood.LinearizationSoundness {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (nontrivial : ¬ CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))
  {A : Set} (ι : A → CommutativeRing.Carrier K)
  (ω τ k : ℕ) (x₀ : CommutativeRing.Carrier K) (xs : Vec (CommutativeRing.Carrier K) (suc k))
  (units : Polynomial.Newton.Units K (x₀ ∷ xs)) where

import Data.Nat.Base as N
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using ([]; lookup; toList)
import Data.Vec.Properties as VecP
open import Data.List.Base as List using (List; length)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.All as LAll using (All)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.Vec.Relation.Unary.All as VAll
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true; dec-false; _×-dec_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _≤_)
import Data.Rational.Properties as QP
open import Probability.Rational using (Distribution; weights; E; E-cong; E-scale; Pr; indicator; ofℕ; ofℕ-nonneg; uniform)
open import SmallWood.Interaction using (Spec; done; send; challenge; Transcript; Strategy)
open import SmallWood.Probability using (Law; expect)
open import SmallWood.Statistical using (expect-mono)
open import SmallWood.RoundByRound using (Label; final; Within; PreservesBy; doomed-budget)
open import SmallWood.KnowledgeSoundness using (PState; alive; doomed; is-doomed)
open import SmallWood.Transition using (listSampler; keep; inv)
open import SmallWood.SVCS K ι
open import SmallWood.LinearizationStage K ι ω τ k x₀ xs units
import SmallWood.Linearization K FK no-zero-divisors as Lin
import SmallWood.LinearizationRBR K FK no-zero-divisors as LinRBR
open import Polynomial.Dense K using (Poly; eval)
open import Polynomial.DenseLaws K using (fromVec)
open import Polynomial.Newton K using (interpolate; at-nodes)
open import Polynomial.Vanishing K using (vanishing)
open import SmallWood.Lagrange K using (module Weights)
import Polynomial.Roots K as Roots

open CommutativeRing K
open Finite FK using (_≟_; elements)
open import Relation.Binary.Reasoning.Setoid setoid

private
  M = suc k
  units′ = proj₂ units
  module Λ̂ = Weights (x₀ ∷ xs) units
  module Λ = Weights xs units′

  st : Bool → PState
  st true = alive
  st false = doomed

  alive-st : ∀ b → not (is-doomed (st b)) ≡ b
  alive-st true = P.refl
  alive-st false = P.refl

  -- Unit differences and 1 ≠ 0 make the nodes distinct.
  distinct : ∀ {n} (ys : Vec Carrier n) → Polynomial.Newton.Units K ys → Roots.Distinct (toList ys)
  distinct [] _ = AllPairs.[]
  distinct (y ∷ ys) (us , rest) = apart ys (λ i → us i) AllPairs.∷ distinct ys rest
    where
    apart : ∀ {n} (zs : Vec Carrier n) → (∀ i → Σ Carrier (λ u → (lookup zs i - y) * u ≈ 1#)) → All (λ b → y ≈ b → ⊥) (toList zs)
    apart [] _ = LAll.[]
    apart (z ∷ zs) inv = (λ y≈z → let (u , h) = inv F.zero in
        nontrivial (trans (sym h) (trans (*-cong (trans (+-cong (sym y≈z) refl) (-‿inverseʳ y)) refl) (zeroˡ u))))
      LAll.∷ apart zs (λ i → inv (F.suc i))

  any-lookup : ∀ {p} {P′ : Carrier → Set p} {n} (ys : Vec Carrier n) j → P′ (lookup ys j) → Any P′ (toList ys)
  any-lookup (y ∷ ys) F.zero h = here h
  any-lookup (y ∷ ys) (F.suc j) h = there (any-lookup ys j h)

  -- A failing entry of a decidable Vec-All.
  failing : ∀ {p} {X : Set} {P′ : X → Set p} {n} (v : Vec X n) → (∀ x → Dec (P′ x)) → ¬ VAll.All P′ v →
    Σ (Fin n) (λ j → ¬ P′ (lookup v j))
  failing [] d ¬all = ⊥-elim (¬all VAll.[])
  failing (x ∷ v) d ¬all with d x
  ... | no ¬p = F.zero , ¬p
  ... | yes p = let (j , h) = failing v d (λ all → ¬all (p VAll.∷ all)) in F.suc j , h

  Pr-false : ∀ {n} (d : Distribution n) → Pr (weights d) (λ _ → false) ≡ 0ℚ
  Pr-false d = P.trans (E-cong {w = weights d} (λ _ → P.refl) (λ _ → P.sym (QP.*-zeroˡ 0ℚ)))
    (P.trans (E-scale (weights d) 0ℚ (λ _ → 0ℚ)) (QP.*-zeroˡ (E (weights d) (λ _ → 0ℚ))))

  Pr-cong : ∀ {n} (d : Distribution n) {a b : Fin n → Bool} → (∀ i → a i ≡ b i) → Pr (weights d) a ≡ Pr (weights d) b
  Pr-cong d eq = E-cong {w = weights d} (λ _ → P.refl) (λ i → P.cong indicator (eq i))

-- (2m − 1)/(|K| − m), with |K| − m = length cs + 1.
ε-of : List Carrier → ℚ
ε-of cs = inv (length cs) ℚ.* ofℕ (suc k N.+ k)

0≤ε-of : ∀ cs → 0ℚ ≤ ε-of cs
0≤ε-of cs = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (inv (length cs)) {{inv-nn}} (ofℕ (suc k N.+ k)) {{ℚ.nonNegative (ofℕ-nonneg (suc k N.+ k))}}}}
  where
  inv-nn = QP.pos⇒nonNeg (inv (length cs)) {{QP.1/pos⇒pos (ofℕ (suc (length cs))) {{Probability.Rational.ofℕ-suc-positive (length cs)}}}}
    where import Probability.Rational

module _ (masks : Fin M → Form ω τ) (extra : Form ω τ) (i : Instance ω τ M) (z : Witness ω τ) where
  open Honest masks extra i z using (p₁; p₂; p₃)

  -- The linearization of `SmallWood.Linearization` for the polynomials of z.
  module C = Lin.Constraints (toList xs) (VecP.length-toList xs) (distinct xs units′) p₁ p₂ p₃

  -- The quotient determined by an arbitrary first message q′.
  q̃ : Vec Carrier M → Poly k
  q̃ q′ = fromVec (interpolate xs units′ (λ j → apply ω τ (F₄ masks extra i q′ j) z))

  ------------------------------------------------------------------------
  -- Output constraints at z imply the quotient check.

  accepts : ∀ q′ r v → LinearHolds ω τ (output masks extra i (q′ , r , v , tt)) z → C.Accepts (q̃ q′) r v
  accepts q′ r v h = h₁ , h₂
    where
    new = proj₂ (AllP.++⁻ (Instance.linear i) h)
    f₁ = LAll.head new
    f₂ = LAll.head (LAll.tail new)

    Pₖ : ∀ G → apply ω τ (combine ω τ (Λ.weight r) G) z ≈ eval (fromVec (interpolate xs units′ (λ j → apply ω τ (G j) z))) r
    Pₖ G = trans (weighted′ masks extra xs units′ G z r) (sym (eval-fromVec′ (interpolate xs units′ (λ j → apply ω τ (G j) z)) r))

    h₁ : eval p₁ r ≈ v
    h₁ = trans (eval-fromVec′ (interpolate (x₀ ∷ xs) units (λ j → apply ω τ (F₁ masks extra i j) z)) r)
      (trans (sym (weighted′ masks extra (x₀ ∷ xs) units (F₁ masks extra i) z r)) f₁)

    C₂ = combine ω τ (Λ.weight r) (ψ₂ masks extra i)
    C₃ = combine ω τ (Λ.weight r) (ψ₃ masks extra i)
    C₄ = combine ω τ (Λ.weight r) (F₄ masks extra i q′)

    h₂ : v * eval p₂ r - eval p₃ r - eval (vanishing (toList xs)) r * eval (q̃ q′) r ≈ 0#
    h₂ = begin
      v * eval p₂ r - eval p₃ r - vanish′ * eval (q̃ q′) r
        ≈⟨ sym (rearrange′ masks extra v _ _ _ _) ⟩
      (v * eval p₂ r + (- 1#) * eval p₃ r) + (- vanish′) * eval (q̃ q′) r
        ≈⟨ sym (+-cong (+-cong (*-cong refl (Pₖ (ψ₂ masks extra i))) (*-cong refl (Pₖ (ψ₃ masks extra i)))) (*-cong refl (Pₖ (F₄ masks extra i q′)))) ⟩
      (v * apply ω τ C₂ z + (- 1#) * apply ω τ C₃ z) + (- vanish′) * apply ω τ C₄ z
        ≈⟨ sym (trans (apply-⊞ ω τ (_⊞_ ω τ (_⊡_ ω τ v C₂) (_⊡_ ω τ (- 1#) C₃)) (_⊡_ ω τ (- vanish′) C₄) z)
             (+-cong (trans (apply-⊞ ω τ (_⊡_ ω τ v C₂) (_⊡_ ω τ (- 1#) C₃) z) (+-cong (apply-⊡ ω τ v C₂ z) (apply-⊡ ω τ (- 1#) C₃ z)))
                     (apply-⊡ ω τ (- vanish′) C₄ z))) ⟩
      apply ω τ (proj₁ (second masks extra i q′ r v)) z
        ≈⟨ f₂ ⟩
      0# ∎
      where
      vanish′ = eval (vanishing (toList xs)) r

  passes : ∀ q′ r v → LinearHolds ω τ (output masks extra i (q′ , r , v , tt)) z → C.passes (q̃ q′) r ≡ true
  passes q′ r v h = dec-true (eval (C.discrepancy (q̃ q′)) r ≟ 0#) (C.accepts-root (q̃ q′) r v (accepts q′ r v h))

  ------------------------------------------------------------------------
  -- Decisions and the state function.

  lin? : Dec (All (λ fv → apply ω τ (proj₁ fv) z ≈ proj₂ fv) (Instance.linear i))
  lin? = LAll.all? (λ fv → apply ω τ (proj₁ fv) z ≟ proj₂ fv) (Instance.linear i)

  mult-holds : (Form ω τ × Form ω τ × Form ω τ) → Set ℓ
  mult-holds fs = apply ω τ (proj₁ fs) z * apply ω τ (proj₁ (proj₂ fs)) z ≈ apply ω τ (proj₂ (proj₂ fs)) z

  mult? : Dec (VAll.All mult-holds (Instance.mult i))
  mult? = VAll.all? (λ fs → _ ≟ _) (Instance.mult i)

  lin mult : Bool
  lin = does lin?
  mult = does mult?

  -- Before r: the input instance holds; after r: linear constraints and D(r) = 0.
  state : Label PState (spec masks extra i)
  state = st (lin ∧ mult) , λ q′ → st (lin ∧ mult) , λ r → st (lin ∧ C.passes (q̃ q′) r) , λ v → st (lin ∧ C.passes (q̃ q′) r)

  ------------------------------------------------------------------------
  -- The challenge law and the error budget.

  module _ (c : Carrier) (cs : List Carrier) (outside : c List.∷ cs ≡ keep C.allowed elements) where
    law : Law (spec masks extra i)
    law = λ q′ → listSampler c cs , λ r v → tt

    ε : ℚ
    ε = ε-of cs

    0≤ε : 0ℚ ≤ ε
    0≤ε = 0≤ε-of cs

    private
      0≤0 : 0ℚ ≤ ε ℚ.- ε
      0≤0 = QP.≤-reflexive (P.sym (QP.+-inverseʳ ε))

    errors : Label ℚ (spec masks extra i)
    errors = 0ℚ , λ q′ → ε , λ r → 0ℚ , λ v → 0ℚ

    within : Within (spec masks extra i) errors ε
    within = 0≤ε , λ q′ → 0≤ε , λ r → 0≤0 , λ v → 0≤0

    -- A violated multiplication constraint at z fails at a node.
    private
      bad : mult ≡ false → Any (λ x → C.Holds x → ⊥) (toList xs)
      bad m with mult?
      ... | yes _ = case m of λ ()
        where open import Function.Base using (case_of_)
      ... | no ¬all = let (j , h) = failing (Instance.mult i) (λ fs → _ ≟ _) ¬all in
        any-lookup xs j (λ holds → h (trans (sym (*-cong (at₁ j) (at (ψ₂ masks extra i) j))) (trans holds (at (ψ₃ masks extra i) j))))
        where
        at : ∀ (G : Fin M → Form ω τ) j → eval (fromVec (interpolate xs units′ (λ j → apply ω τ (G j) z))) (lookup xs j) ≈ apply ω τ (G j) z
        at G j = trans (eval-fromVec′ (interpolate xs units′ (λ j → apply ω τ (G j) z)) _) (at-nodes xs units′ _ j)
        at₁ : ∀ j → eval p₁ (lookup xs j) ≈ apply ω τ (ψ₁ masks extra i j) z
        at₁ j = trans (eval-fromVec′ (interpolate (x₀ ∷ xs) units (λ j → apply ω τ (F₁ masks extra i j) z)) _)
          (at-nodes (x₀ ∷ xs) units (λ j → apply ω τ (F₁ masks extra i j) z) (F.suc j))

      step : lin ∧ mult ≡ false → ∀ q′ →
        Pr (weights (uniform (length cs))) (λ n → lin ∧ C.passes (q̃ q′) (List.lookup (c List.∷ cs) n)) ≤ ε
      step h q′ with lin | mult in m
      ... | false | _ = QP.≤-trans (QP.≤-reflexive (Pr-false (uniform (length cs)))) 0≤ε
      ... | true | false = LinRBR.transition (toList xs) (VecP.length-toList xs) (distinct xs units′) p₁ p₂ p₃ (bad m) (q̃ q′) c cs outside

    preserves : PreservesBy is-doomed (spec masks extra i) state errors law
    preserves =
      (λ h q′ → h) ,
      λ q′ → (λ h → QP.≤-trans (QP.≤-reflexive (Pr-cong (uniform (length cs)) (λ n → alive-st (lin ∧ C.passes (q̃ q′) (List.lookup (c List.∷ cs) n))))) (step (doomed-false h) q′)) ,
             λ r → (λ h v → h) , λ v → tt
      where
      doomed-false : ∀ {b} → is-doomed (st b) ≡ true → b ≡ false
      doomed-false {false} _ = P.refl

    ------------------------------------------------------------------------
    -- Soundness of the stage.

    out? : Transcript (spec masks extra i) → Bool
    out? t = does (LAll.all? (λ fv → apply ω τ (proj₁ fv) z ≟ proj₂ fv) (Instance.linear (output masks extra i t)))

    private
      leaf : ∀ t → indicator (out? t) ≤ indicator (not (is-doomed (final (spec masks extra i) state t)))
      leaf (q′ , r , v , tt) with LAll.all? (λ fv → apply ω τ (proj₁ fv) z ≟ proj₂ fv) (Instance.linear (output masks extra i (q′ , r , v , tt)))
      ... | no _ = ind-nn (not (is-doomed (final (spec masks extra i) state (q′ , r , v , tt))))
        where
        ind-nn : ∀ b → 0ℚ ≤ indicator b
        ind-nn true = QP.nonNegative⁻¹ ℚ.1ℚ
        ind-nn false = QP.≤-refl
      ... | yes h rewrite alive-st (lin ∧ C.passes (q̃ q′) r) | dec-true lin? (proj₁ (AllP.++⁻ (Instance.linear i) h)) | passes q′ r v h = QP.≤-refl

    -- If z does not satisfy the input instance, every prover makes z
    -- satisfy the output instance with probability at most ε.
    sound : ¬ Satisfies ω τ i z → ∀ {B} (P̃ : Strategy (spec masks extra i) B) →
      expect (spec masks extra i) P̃ law (λ t _ → indicator (out? t)) ≤ ε
    sound ¬sat P̃ = QP.≤-trans (expect-mono (spec masks extra i) P̃ law (λ t _ → leaf t))
      (doomed-budget is-doomed (spec masks extra i) state errors ε law within preserves root P̃)
      where
      root : is-doomed (st (lin ∧ mult)) ≡ true
      root with lin? | mult?
      ... | yes l | yes m = ⊥-elim (¬sat (l , m))
      ... | yes _ | no _ = P.refl
      ... | no _ | _ = P.refl
