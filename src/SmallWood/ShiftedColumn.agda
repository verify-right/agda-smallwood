{-# OPTIONS --safe --without-K #-}
-- The shifted final column of the SmallWood PCS (Feneuil–Rivain, ePrint
-- 2025/1085, §4.2, Eq. (6), Theorem 6), for two columns.
--
-- With offsets a₀ = 0 and a₁ = μ − δ, P = B₀ + X^(μ−δ)·B₁. A uniform
-- scalar mask A (one evaluation of the edge mask) is added as
-- B₀ + X^μ·A and B₁ − X^δ·A; the terms cancel in P. At an opening point
-- e write x = e^δ and y = e^(μ−δ), so e^μ = y·x. The exposed pair is
--   (b₀ + y·x·A, b₁ − x·A),   with b₀ + y·b₁ = P(e).
--
--   * `unit-case`: if x is invertible, the pair is uniform on the line
--     {(P(e) − y·t, t)}, as Theorem 6 states. A ↦ b₁ − x·A is a bijection.
--   * `zero-case`: if x = 0 (e = 0 and δ > 0), the pair is the constant
--     (b₀, b₁): the real law is a point mass, not uniform on the line.
--     The repaired simulator outputs (P(0), 0) at e = 0 (here b₁ = 0,
--     because B₁ has δ leading zero coefficients); this is still computable
--     from P(e), so hiding is unaffected.
-- The general ν-column case solves the edge masks backwards from the
-- last column in the same way; it is not formalized here.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
module SmallWood.ShiftedColumn {ℓf} (F : CommutativeRing 0ℓ ℓf) (FF : Finite (CommutativeRing.setoid F)) where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as N

open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Properties.Ring
import Algebra.Properties.Group
import Probability.Finite

open CommutativeRing F
private
  module FF = Finite FF
  module R = Algebra.Properties.Ring ring
  module G = Algebra.Properties.Group +-group
  open import Relation.Binary.Reasoning.Setoid setoid


module _ (g : Carrier → Carrier → ℕ) (g-cong : ∀ {a a′ b b′} → a ≈ a′ → b ≈ b′ → g a b ≡ g a′ b′)
  (x y b₀ b₁ p : Carrier) (line : b₀ + y * b₁ ≈ p) where

  -- The real exposed pair for mask A.
  real : Carrier → ℕ
  real A = g (b₀ + y * x * A) (b₁ - x * A)

  -- The simulated pair: uniform t on the line Σ = p.
  simulated : Carrier → ℕ
  simulated t = g (p - y * t) t

  unit-case : ∀ x⁻¹ → x * x⁻¹ ≈ 1# → FF.sum real ≡ FF.sum simulated
  unit-case x⁻¹ inverse = P.trans (FF.sum-cong (λ A → g-cong (first A) refl)) (Inj.preserves P.refl simulated (λ e → g-cong (+-cong refl (-‿cong (*-cong refl e))) e))
    where
    f : Carrier → Carrier
    f A = b₁ - x * A
    f-cong : ∀ {A A′} → A ≈ A′ → f A ≈ f A′
    f-cong e = +-cong refl (-‿cong (*-cong refl e))
    injective : ∀ {A A′} → f A ≈ f A′ → A ≈ A′
    injective {A} {A′} e = begin
      A                   ≈⟨ sym (trans (*-cong (*-comm x⁻¹ x) refl) (trans (*-cong inverse refl) (*-identityˡ A))) ⟩
      x⁻¹ * x * A         ≈⟨ *-assoc x⁻¹ x A ⟩
      x⁻¹ * (x * A)       ≈⟨ *-cong refl (R.-‿injective (G.∙-cancelˡ b₁ _ _ e)) ⟩
      x⁻¹ * (x * A′)      ≈⟨ sym (*-assoc x⁻¹ x A′) ⟩
      x⁻¹ * x * A′        ≈⟨ trans (*-cong (*-comm x⁻¹ x) refl) (trans (*-cong inverse refl) (*-identityˡ A′)) ⟩
      A′ ∎
    module Inj = Probability.Finite.Map.Injective FF FF f f-cong injective
    -- b₀ + y·x·A = p − y·(b₁ − x·A).
    first : ∀ A → b₀ + y * x * A ≈ p - y * f A
    first A = sym (begin
      p - y * (b₁ - x * A)                        ≈⟨ +-cong refl (-‿cong (trans (distribˡ y b₁ _) (+-cong refl (sym (R.-‿distribʳ-* y (x * A)))))) ⟩
      p - (y * b₁ - y * (x * A))                  ≈⟨ +-cong refl (trans (sym (R.-‿+-comm (y * b₁) _)) (+-cong refl (R.-‿involutive _))) ⟩
      p + (- (y * b₁) + y * (x * A))              ≈⟨ sym (+-assoc p _ _) ⟩
      (p - y * b₁) + y * (x * A)                  ≈⟨ +-cong cancel (sym (*-assoc y x A)) ⟩
      b₀ + y * x * A ∎)
      where
      cancel : p - y * b₁ ≈ b₀
      cancel = trans (+-cong (sym line) refl) (trans (+-assoc b₀ _ _) (trans (+-cong refl (-‿inverseʳ (y * b₁))) (+-identityʳ b₀)))

  -- x = 0: every mask gives the same pair (b₀, b₁).
  zero-case : x ≈ 0# → ∀ A → real A ≡ g b₀ b₁
  zero-case z A = g-cong (trans (+-cong refl (trans (*-cong (trans (*-cong refl z) (zeroʳ y)) refl) (zeroˡ A))) (+-identityʳ b₀))
    (trans (+-cong refl (trans (-‿cong (trans (*-cong z refl) (zeroˡ A))) R.-0#≈0#)) (+-identityʳ b₁))
