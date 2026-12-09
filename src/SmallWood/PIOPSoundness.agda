{-# OPTIONS --safe --without-K #-}
-- Composing the soundness terms of the PACS PIOP (Feneuil–Rivain, ePrint
-- 2025/1085, Fig. 6, Theorem 7), as cross-multiplied counts over ℕ.
--
-- Probabilities are weighted counts: a challenge distribution is a
-- weight w : C → ℕ with total W = Σ w, and Pr[E] = Σ w·[E] / W.
--
--   * `rows-bound`: if each of ρ independent rows passes with probability
--     at most P/Q, all rows pass with probability at most (P/Q)^ρ.
--   * `AffinelyConcentrated P Q`: for every nonzero v and every offset c,
--     Pr_γ[c + ⟨γ, v⟩ = 0] ≤ P/Q. The offset is needed because the oracle
--     masks are not checked to sum to zero over Ω (card 2025-1085-T7).
--     The uniform distribution is affinely concentrated with P/Q = 1/q
--     (`uniform-concentrated`, from `affine-cancel-count`).
--   * `union-bound`: if acceptance implies "the honest batch passes" or
--     "a wrong Q agrees at all opened points", then
--     Pr[accept] ≤ P₁/Q₁ + P₂/Q₂, the shape of Theorem 7.
open import Level using (0ℓ)
open import Relation.Binary.Bundles using (Setoid)
open import Probability.Finite using (Finite)
module SmallWood.PIOPSoundness where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Finite using (vectors; sum-product; product; total-mono; total-scaleʳ)
open import Probability.ListTotals using (total-scale)
open import Probability.FixedWeight using (total-+)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver

private
  -- Π a_r · Q^ρ ≤ P^ρ · W^ρ when every a_r · Q ≤ P · W.
  product-bound : ∀ {ℓ} {C : Setoid 0ℓ ℓ} (FC : Finite C) ρ (a : Fin ρ → ℕ) P Q W →
    (∀ r → a r * Q ≤ P * W) → product FC a * Q ^ ρ ≤ P ^ ρ * W ^ ρ
  product-bound FC zero a P Q W le = NP.≤-refl
  product-bound FC (suc ρ) a P Q W le = begin
    a Fin.zero * Π * (Q * Q ^ ρ)       ≡⟨ arrange (a Fin.zero) Π Q (Q ^ ρ) ⟩
    (a Fin.zero * Q) * (Π * Q ^ ρ)     ≤⟨ NP.*-mono-≤ (le Fin.zero) (product-bound FC ρ (λ r → a (Fin.suc r)) P Q W (λ r → le (Fin.suc r))) ⟩
    (P * W) * (P ^ ρ * W ^ ρ)          ≡⟨ arrange P W (P ^ ρ) (W ^ ρ) ⟩
    (P * P ^ ρ) * (W * W ^ ρ) ∎
    where
    open NP.≤-Reasoning
    Π = product FC (λ r → a (Fin.suc r))
    arrange : ∀ a b c x → a * b * (c * x) ≡ a * c * (b * x)
    arrange = solve 4 (λ a b c x → a :* b :* (c :* x) := a :* c :* (b :* x)) P.refl

-- ρ independent rows with per-row weighted pass counts g_r.
rows-bound : ∀ {ℓ} {C : Setoid 0ℓ ℓ} (FC : Finite C) ρ (g : Fin ρ → Setoid.Carrier C → ℕ) P Q W →
  (∀ r → Finite.sum FC (g r) * Q ≤ P * W) →
  Finite.sum (vectors FC ρ) (λ Γ → product FC (λ r → g r (lookup Γ r))) * Q ^ ρ ≤ P ^ ρ * W ^ ρ
rows-bound FC ρ g P Q W le = P.subst (λ t → t * Q ^ ρ ≤ _) (P.sym (sum-product FC ρ g))
  (product-bound FC ρ (λ r → Finite.sum FC (g r)) P Q W le)

-- Union bound over challenges x (weight w) and openings y (uniform).
union-bound : ∀ {ℓx ℓy} {X : Setoid 0ℓ ℓx} {Y : Setoid 0ℓ ℓy} (FX : Finite X) (FY : Finite Y)
  (w : Setoid.Carrier X → ℕ) (accept wrong : Setoid.Carrier X → Setoid.Carrier Y → ℕ) (pass : Setoid.Carrier X → ℕ)
  (P₁ Q₁ P₂ Q₂ : ℕ) →
  (∀ x y → accept x y ≤ pass x + wrong x y) →
  Finite.sum FX (λ x → w x * pass x) * Q₁ ≤ P₁ * Finite.sum FX w →
  (∀ x → Finite.sum FY (wrong x) * Q₂ ≤ P₂ * Finite.size FY) →
  Finite.sum FX (λ x → w x * Finite.sum FY (accept x)) * (Q₁ * Q₂) ≤ (P₁ * Q₂ + P₂ * Q₁) * Finite.sum FX w * Finite.size FY
union-bound FX FY w accept wrong pass P₁ Q₁ P₂ Q₂ split batch roots = begin
  ΣX (λ x → w x * ΣY (accept x)) * (Q₁ * Q₂)
    ≤⟨ NP.*-monoˡ-≤ (Q₁ * Q₂) (total-mono (λ x → NP.*-monoʳ-≤ (w x) (opened x)) (Finite.elements FX)) ⟩
  ΣX (λ x → w x * (pass x * |Y| + ΣY (wrong x))) * (Q₁ * Q₂)
    ≡⟨ P.cong (_* (Q₁ * Q₂)) (P.trans (Finite.sum-cong FX (λ x → NP.*-distribˡ-+ (w x) _ _)) (total-+ _ _ (Finite.elements FX))) ⟩
  (ΣX (λ x → w x * (pass x * |Y|)) + ΣX (λ x → w x * ΣY (wrong x))) * (Q₁ * Q₂)
    ≡⟨ P.cong (λ t → (t + ΣX (λ x → w x * ΣY (wrong x))) * (Q₁ * Q₂))
         (P.trans (Finite.sum-cong FX (λ x → P.sym (NP.*-assoc (w x) _ |Y|))) (total-scaleʳ |Y| _ (Finite.elements FX))) ⟩
  (ΣX (λ x → w x * pass x) * |Y| + ΣX (λ x → w x * ΣY (wrong x))) * (Q₁ * Q₂)
    ≡⟨ shape (ΣX (λ x → w x * pass x)) |Y| (ΣX (λ x → w x * ΣY (wrong x))) Q₁ Q₂ ⟩
  ΣX (λ x → w x * pass x) * Q₁ * (Q₂ * |Y|) + ΣX (λ x → w x * ΣY (wrong x)) * Q₂ * Q₁
    ≤⟨ NP.+-mono-≤ (NP.*-monoˡ-≤ (Q₂ * |Y|) batch) (NP.*-monoˡ-≤ Q₁ wrongs) ⟩
  P₁ * W * (Q₂ * |Y|) + P₂ * |Y| * W * Q₁
    ≡⟨ total P₁ W Q₂ |Y| P₂ Q₁ ⟩
  (P₁ * Q₂ + P₂ * Q₁) * W * |Y| ∎
  where
  open NP.≤-Reasoning
  ΣX = Finite.sum FX
  ΣY = Finite.sum FY
  |Y| = Finite.size FY
  W = ΣX w
  opened : ∀ x → ΣY (accept x) ≤ pass x * |Y| + ΣY (wrong x)
  opened x = NP.≤-trans (total-mono (split x) (Finite.elements FY))
    (NP.≤-reflexive (P.trans (total-+ (λ _ → pass x) (wrong x) (Finite.elements FY))
      (P.cong (_+ ΣY (wrong x)) (P.trans (Finite.sum-cong FY (λ _ → P.sym (NP.*-identityʳ (pass x))))
        (P.trans (total-scale (pass x) (λ _ → 1) (Finite.elements FY)) (P.cong (pass x *_) (Finite.sum-one FY)))))))
  wrongs : ΣX (λ x → w x * ΣY (wrong x)) * Q₂ ≤ P₂ * |Y| * W
  wrongs = begin
    ΣX (λ x → w x * ΣY (wrong x)) * Q₂    ≡⟨ P.sym (total-scaleʳ Q₂ _ (Finite.elements FX)) ⟩
    ΣX (λ x → w x * ΣY (wrong x) * Q₂)    ≤⟨ total-mono (λ x → NP.≤-trans (NP.≤-reflexive (NP.*-assoc (w x) _ Q₂)) (NP.*-monoʳ-≤ (w x) (roots x))) (Finite.elements FX) ⟩
    ΣX (λ x → w x * (P₂ * |Y|))           ≡⟨ P.trans (Finite.sum-cong FX (λ x → NP.*-comm (w x) _)) (total-scale (P₂ * |Y|) w (Finite.elements FX)) ⟩
    P₂ * |Y| * W ∎
  shape : ∀ a y b q₁ q₂ → (a * y + b) * (q₁ * q₂) ≡ a * q₁ * (q₂ * y) + b * q₂ * q₁
  shape = solve 5 (λ a y b q₁ q₂ → (a :* y :+ b) :* (q₁ :* q₂) := a :* q₁ :* (q₂ :* y) :+ b :* q₂ :* q₁) P.refl
  total : ∀ p₁ w q₂ y p₂ q₁ → p₁ * w * (q₂ * y) + p₂ * y * w * q₁ ≡ (p₁ * q₂ + p₂ * q₁) * w * y
  total = solve 6 (λ p₁ w q₂ y p₂ q₁ → p₁ :* w :* (q₂ :* y) :+ p₂ :* y :* w :* q₁ := (p₁ :* q₂ :+ p₂ :* q₁) :* w :* y) P.refl

------------------------------------------------------------------------
-- The acceptance event splits into the two terms of `union-bound`.

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
import Data.Nat.Base

-- [b] as 0/1.
[_] : Bool → ℕ
[ b ] = if b then 1 else 0

-- The verifier accepts when Q agrees with the honest Q* at the opened
-- points and Σ_Ω Q = 0. If Q = Q*, the second test is Σ_Ω Q* = 0 (the
-- batch passes); otherwise Q ≠ Q* agrees with Q* at every opened point.
accept-split : ∀ same agree z z* → (same ≡ true → z ≡ z*) →
  [ agree ∧ z ] ≤ [ z* ] + [ not same ∧ agree ]
accept-split true agree z z* e with e P.refl
accept-split true false z z* e | _ = Data.Nat.Base.z≤n
accept-split true true z .z e | P.refl = NP.≤-reflexive (P.sym (NP.+-identityʳ [ z ]))
accept-split false false z z* e = Data.Nat.Base.z≤n
accept-split false true false z* e = Data.Nat.Base.z≤n
accept-split false true true z* e = NP.m≤n+m 1 [ z* ]
