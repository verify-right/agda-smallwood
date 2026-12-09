{-# OPTIONS --safe --without-K #-}
-- Trace-constraint linearization as a stage (ePrint 2026/2880, §3.2,
-- pp. 22–23), and its completeness.
--
-- An instance has m = k + 1 multiplication constraints
-- ψ₁⁽ʲ⁾(z)·ψ₂⁽ʲ⁾(z) = ψ₃⁽ʲ⁾(z). The paper's nodes 1, …, m, m + 1 are
-- `xs` and `x₀` here; their differences must be units. The m + 1 extra
-- trace elements are read by the forms `masks` (t₁, …, t_m) and `extra`
-- (t_{m+1}). Protocol:
--   1. P interpolates p₁ (degree ≤ m, p₁(x₀) = t_{m+1}, p₁(xⱼ) = ψ₁⁽ʲ⁾),
--      p₂, p₃ (degree ≤ m − 1) and divides p₁p₂ − p₃ by Z = Πⱼ (X − xⱼ),
--      giving q. P sends q′ⱼ = q(xⱼ) + tⱼ.
--   2. V sends a challenge r.
--   3. P sends v = p₁(r).
--   4. The output instance keeps the linear constraints and replaces the
--      multiplication constraints by
--        Σᵢ λ̂ᵢ(r)·F₁ᵢ = v   and   v·ψ₂ − ψ₃ − Z(r)·ψ₄ = 0,
--      where ψₖ = Σⱼ λⱼ(r)·ψₖ⁽ʲ⁾ and ψ₄ = Σⱼ λⱼ(r)·(q′ⱼ − tⱼ). λ and λ̂
--      are the Lagrange weights of xs and x₀ ∷ xs (`SmallWood.Lagrange`).
--
-- `complete`: a witness of the instance satisfies all output constraints
-- at every challenge. The algebra is `Polynomial.QuotientCheck.Constraints.complete`.
-- Soundness is `SmallWood.Linearization` (r outside the nodes); it is not
-- used here, so this stage accepts every r ∈ K.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; _∷_)
import Polynomial.Newton
module SmallWood.LinearizationStage {ℓ} (K : CommutativeRing 0ℓ ℓ) {A : Set} (ι : A → CommutativeRing.Carrier K)
  (ω τ k : ℕ) (x₀ : CommutativeRing.Carrier K) (xs : Vec (CommutativeRing.Carrier K) (suc k))
  (units : Polynomial.Newton.Units K (x₀ ∷ xs)) where

import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.Unit.Base using (⊤; tt)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using ([]; lookup; tabulate; toList; replicate)
import Data.Vec.Properties as VecP
open import Data.List.Base using (List; _++_; length)
import Data.List.Base as List
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as LAll
import Data.List.Relation.Unary.All.Properties as AllP
import Data.Vec.Relation.Unary.All as VAll
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import SmallWood.SVCS K ι

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Ring ring using (-1*x≈-x; -‿distribˡ-*)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Polynomial.Vector semiring using (eval-cong) renaming (eval to evalᵛ)
open import Polynomial.Newton K using (interpolate; at-nodes; recover)
open import Polynomial.Dense K using (Poly; eval)
open import Polynomial.DenseLaws K using (toVec; fromVec; to-from; eval-toVec)
open import Polynomial.Vanishing K using (vanishing)
import Polynomial.QuotientCheck K as QuotientCheck
open import SmallWood.Lagrange K using (module Weights; divide; divide-roots)

private
  M = suc k
  Z = Witness ω τ
  units′ = proj₂ units
  module Λ̂ = Weights (x₀ ∷ xs) units
  module Λ = Weights xs units′

  -- Z(r).
  vanish : Carrier → Carrier
  vanish = eval (vanishing (toList xs))

  -- The constant form c.
  constant : Carrier → Form ω τ
  constant c = form (replicate ω 0#) (replicate τ 0#) c

  apply-constant : ∀ c z → apply ω τ (constant c) z ≈ c
  apply-constant c (w , t) = trans (+-cong (trans (+-cong (dot-zeros (Data.Vec.Base.map ι w)) (dot-zeros t)) (+-identityˡ 0#)) refl) (+-identityˡ c)
    where import Data.Vec.Base

  index : ∀ {a} {X : Set} {P : X → Set a} {n} {v : Vec X n} → VAll.All P v → ∀ j → P (lookup v j)
  index (p VAll.∷ _) F.zero = p
  index (_ VAll.∷ ps) (F.suc j) = index ps j

  eval-fromVec : ∀ {n} (v : Vec Carrier (suc n)) x → eval (fromVec v) x ≈ evalᵛ v x
  eval-fromVec v x = trans (sym (eval-toVec (fromVec v) x)) (reflexive (P.cong (λ u → evalᵛ u x) (to-from v)))

-- Lemmas reused by `SmallWood.LinearizationSoundness`.
eval-fromVec′ : ∀ {n} (v : Vec Carrier (suc n)) x → eval (fromVec v) x ≈ evalᵛ v x
eval-fromVec′ = eval-fromVec

apply-constant′ : ∀ c z → apply ω τ (constant c) z ≈ c
apply-constant′ = apply-constant

module _ (masks : Fin M → Form ω τ) (extra : Form ω τ) where

  module _ (i : Instance ω τ M) where
    ψ₁ ψ₂ ψ₃ : Fin M → Form ω τ
    ψ₁ j = proj₁ (lookup (Instance.mult i) j)
    ψ₂ j = proj₁ (proj₂ (lookup (Instance.mult i) j))
    ψ₃ j = proj₂ (proj₂ (lookup (Instance.mult i) j))

    -- The forms interpolated by p₁: t_{m+1} at x₀, then ψ₁⁽ʲ⁾.
    F₁ : Fin (suc M) → Form ω τ
    F₁ F.zero = extra
    F₁ (F.suc j) = ψ₁ j

    spec : Spec
    spec = send (Vec Carrier M) λ _ → challenge Carrier λ _ → send Carrier λ _ → done

    -- The two new constraints.
    first : Carrier → Carrier → Form ω τ × Carrier
    first r v = combine ω τ (Λ̂.weight r) F₁ , v

    -- q′ⱼ − tⱼ.
    F₄ : Vec Carrier M → Fin M → Form ω τ
    F₄ q′ j = _⊞_ ω τ (constant (lookup q′ j)) (_⊡_ ω τ (- 1#) (masks j))

    second : Vec Carrier M → Carrier → Carrier → Form ω τ × Carrier
    second q′ r v =
      _⊞_ ω τ (_⊞_ ω τ (_⊡_ ω τ v (combine ω τ (Λ.weight r) ψ₂)) (_⊡_ ω τ (- 1#) (combine ω τ (Λ.weight r) ψ₃)))
              (_⊡_ ω τ (- vanish r) (combine ω τ (Λ.weight r) (F₄ q′)))
      , 0#

    output : Transcript spec → Instance ω τ 0
    output (q′ , r , v , tt) = record
      { linear = Instance.linear i ++ (first r v List.∷ second q′ r v List.∷ List.[])
      ; mult = [] }

    -- The honest prover's polynomials.
    module Honest (z : Z) where
      p₁ : Poly M
      p₁ = fromVec (interpolate (x₀ ∷ xs) units (λ j → apply ω τ (F₁ j) z))

      p₂ p₃ : Poly k
      p₂ = fromVec (interpolate xs units′ (λ j → apply ω τ (ψ₂ j) z))
      p₃ = fromVec (interpolate xs units′ (λ j → apply ω τ (ψ₃ j) z))

      private
        deg₁₂ : M N.+ k N.≤ length (toList xs) N.+ k
        deg₁₂ = NP.≤-reflexive (P.cong (N._+ k) (P.sym (VecP.length-toList xs)))

        deg₃ : k N.≤ length (toList xs) N.+ k
        deg₃ = NP.m≤n+m k (length (toList xs))

      module Q = QuotientCheck.Constraints (toList xs) p₁ p₂ p₃ deg₁₂ deg₃

      q : Poly k
      q = divide xs Q.error

      masked : Vec Carrier M
      masked = tabulate (λ j → eval q (lookup xs j) + apply ω τ (masks j) z)

  linearize : Stage (Instance ω τ M) Z (Instance ω τ 0)
  linearize = record
    { spec = spec
    ; prover = λ i z → let open Honest i z in masked , λ r → eval p₁ r , tt
    ; verify = output }

  ------------------------------------------------------------------------
  -- Completeness.

  private
    -- Σⱼ λⱼ(r)·Fⱼ(z) is the interpolant of the values Fⱼ(z), at r.
    weighted : ∀ {n} (rs : Vec Carrier n) us (G : Fin n → Form ω τ) z r →
      apply ω τ (combine ω τ (Weights.weight rs us r) G) z ≈ evalᵛ (interpolate rs us (λ j → apply ω τ (G j) z)) r
    weighted rs us G z r = trans (apply-combine ω τ (Weights.weight rs us r) G z)
      (trans (sum-cong-≋ (λ j → *-comm (Weights.weight rs us r j) (apply ω τ (G j) z))) (sym (Weights.interpolate-eval rs us (λ j → apply ω τ (G j) z) r)))

    -- The scaled sum computed by `second` is v·a − b − c·d.
    rearrange : ∀ v a b c d → (v * a + (- 1#) * b) + (- c) * d ≈ v * a - b - c * d
    rearrange v a b c d = +-cong (+-cong refl (-1*x≈-x b)) (sym (-‿distribˡ-* c d))

  complete : StageComplete (Satisfies ω τ) (LinearHolds ω τ) linearize
  complete i z (linears , mults) (.(Honest.masked i z) , r , .(eval (Honest.p₁ i z) r) , tt) (P.refl , P.refl , P.refl) =
    AllP.++⁺ linears (h₁ LAll.∷ h₂ LAll.∷ LAll.[])
    where
    open Honest i z

    -- pₖ(r) from the interpolants.
    P₁ : evalᵛ (interpolate (x₀ ∷ xs) units (λ j → apply ω τ (F₁ i j) z)) r ≈ eval p₁ r
    P₁ = sym (eval-fromVec (interpolate (x₀ ∷ xs) units (λ j → apply ω τ (F₁ i j) z)) r)

    h₁ : apply ω τ (proj₁ (first i r (eval p₁ r))) z ≈ eval p₁ r
    h₁ = trans (weighted (x₀ ∷ xs) units (F₁ i) z r) P₁

    -- The multiplication constraints hold at the nodes, so p₁p₂ − p₃
    -- vanishes there.
    at : ∀ (G : Fin M → Form ω τ) j → eval (fromVec (interpolate xs units′ (λ j → apply ω τ (G j) z))) (lookup xs j) ≈ apply ω τ (G j) z
    at G j = trans (eval-fromVec (interpolate xs units′ (λ j → apply ω τ (G j) z)) _) (at-nodes xs units′ _ j)

    at₁ : ∀ j → eval p₁ (lookup xs j) ≈ apply ω τ (ψ₁ i j) z
    at₁ j = trans (eval-fromVec (interpolate (x₀ ∷ xs) units (λ j → apply ω τ (F₁ i j) z)) _) (at-nodes (x₀ ∷ xs) units (λ j → apply ω τ (F₁ i j) z) (F.suc j))

    roots : ∀ j → eval Q.error (lookup xs j) ≈ 0#
    roots j = trans (Q.error-eval _) (trans (+-cong (trans (*-cong (at₁ j) (at (ψ₂ i) j)) (index mults j)) (-‿cong (at (ψ₃ i) j))) (-‿inverseʳ _))

    quotient : Q.Quotient q
    quotient y = trans (sym (Q.error-eval y)) (divide-roots xs units′ Q.error roots y)

    -- ψ₄(z) = q(r): the masks cancel, and q is recovered from its values.
    unmask : ∀ j → apply ω τ (F₄ i masked j) z ≈ eval q (lookup xs j)
    unmask j = begin
      apply ω τ (F₄ i masked j) z
        ≈⟨ apply-⊞ ω τ (constant _) (_⊡_ ω τ (- 1#) (masks j)) z ⟩
      apply ω τ (constant (lookup masked j)) z + apply ω τ (_⊡_ ω τ (- 1#) (masks j)) z
        ≈⟨ +-cong (trans (apply-constant (lookup masked j) z) (reflexive (VecP.lookup∘tabulate (λ j → eval q (lookup xs j) + apply ω τ (masks j) z) j))) (trans (apply-⊡ ω τ (- 1#) (masks j) z) (-1*x≈-x _)) ⟩
      (eval q (lookup xs j) + apply ω τ (masks j) z) - apply ω τ (masks j) z
        ≈⟨ trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseʳ _)) (+-identityʳ _)) ⟩
      eval q (lookup xs j) ∎

    P₄ : apply ω τ (combine ω τ (Λ.weight r) (F₄ i masked)) z ≈ eval q r
    P₄ = begin
      apply ω τ (combine ω τ (Λ.weight r) (F₄ i masked)) z
        ≈⟨ trans (apply-combine ω τ (Λ.weight r) (F₄ i masked) z) (sum-cong-≋ (λ j → *-cong (refl {Λ.weight r j}) (unmask j))) ⟩
      sum (λ j → Λ.weight r j * eval q (lookup xs j))
        ≈⟨ trans (sum-cong-≋ (λ j → *-comm (Λ.weight r j) (eval q (lookup xs j)))) (sym (Λ.interpolate-eval (λ j → eval q (lookup xs j)) r)) ⟩
      evalᵛ (interpolate xs units′ (λ j → eval q (lookup xs j))) r
        ≈⟨ eval-cong (interpolate xs units′ (λ j → eval q (lookup xs j))) (toVec q) (recover xs units′ (λ j → eval q (lookup xs j)) (toVec q) (λ j → sym (eval-toVec q (lookup xs j)))) r ⟩
      evalᵛ (toVec q) r
        ≈⟨ eval-toVec q r ⟩
      eval q r ∎

    Pₖ : ∀ G → apply ω τ (combine ω τ (Λ.weight r) G) z ≈ eval (fromVec (interpolate xs units′ (λ j → apply ω τ (G j) z))) r
    Pₖ G = trans (weighted xs units′ G z r) (sym (eval-fromVec (interpolate xs units′ (λ j → apply ω τ (G j) z)) r))

    h₂ : apply ω τ (proj₁ (second i masked r (eval p₁ r))) z ≈ 0#
    h₂ = begin
      apply ω τ (proj₁ (second i masked r v)) z
        ≈⟨ trans (apply-⊞ ω τ (_⊞_ ω τ (_⊡_ ω τ v C₂) (_⊡_ ω τ (- 1#) C₃)) (_⊡_ ω τ (- vanish r) C₄) z)
             (+-cong (trans (apply-⊞ ω τ (_⊡_ ω τ v C₂) (_⊡_ ω τ (- 1#) C₃) z) (+-cong (apply-⊡ ω τ v C₂ z) (apply-⊡ ω τ (- 1#) C₃ z)))
                     (apply-⊡ ω τ (- vanish r) C₄ z)) ⟩
      (v * apply ω τ C₂ z + (- 1#) * apply ω τ C₃ z) + (- vanish r) * apply ω τ C₄ z
        ≈⟨ +-cong (+-cong (*-cong refl (Pₖ (ψ₂ i))) (*-cong refl (Pₖ (ψ₃ i)))) (*-cong refl P₄) ⟩
      (v * eval p₂ r + (- 1#) * eval p₃ r) + (- vanish r) * eval q r
        ≈⟨ rearrange v _ _ _ _ ⟩
      v * eval p₂ r - eval p₃ r - vanish r * eval q r
        ≈⟨ proj₂ (Q.complete q quotient r) ⟩
      0# ∎
      where
      v = eval p₁ r
      C₂ = combine ω τ (Λ.weight r) (ψ₂ i)
      C₃ = combine ω τ (Λ.weight r) (ψ₃ i)
      C₄ = combine ω τ (Λ.weight r) (F₄ i masked)

  weighted′ : ∀ {n} (rs : Vec Carrier n) us (G : Fin n → Form ω τ) z r →
    apply ω τ (combine ω τ (Weights.weight rs us r) G) z ≈ evalᵛ (interpolate rs us (λ j → apply ω τ (G j) z)) r
  weighted′ = weighted

  rearrange′ : ∀ v a b c d → (v * a + (- 1#) * b) + (- c) * d ≈ v * a - b - c * d
  rearrange′ = rearrange
