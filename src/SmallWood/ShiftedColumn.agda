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
-- `Columns` treats ν columns; the two-column statements are its n = 1 case.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
module SmallWood.ShiftedColumn {ℓf} (F : CommutativeRing 0ℓ ℓf) (FF : Finite (CommutativeRing.setoid F)) where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as N

open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Product.Base using (_,_)
import Algebra.Properties.Ring
import Algebra.Properties.Group
import Probability.Finite
import Data.Product.Base
import Data.Vec.Base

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

------------------------------------------------------------------------
-- ν columns.
--
-- With n = ν − 1 edge masks A₀, …, A_{n−1} (their values at e), the
-- columns 1, …, n open to t = shift b A:
--   t_j = b_j − A_{j−1} + y·A_j   (1 ≤ j < n),   t_n = b_n − x·A_{n−1},
-- with y = e^μ and x = e^δ, and column 0 opens to b₀ + y·A₀. Column
-- weights w_j = e^(a_j) satisfy `Chain y w`: w_{j+1} = y·w_j along the
-- regular columns and w_n·x = y·w_{n−1} at the shifted one.
--   * `cancel`: ⟨w, shift b A⟩ = ⟨w, b⟩ − y·A₀, so column 0 equals
--     P(e) − ⟨w, t⟩ (the masks cancel in P).
--   * `shift-injective`: for invertible x, A is recovered backwards from
--     t, so t is uniform on F^n and `columns-uniform` holds.
--   * `last-constant`: for x = 0 the last column is b_n for every mask.

module Columns where
  open import Data.Vec.Base using (Vec; []; _∷_; head)
  import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
  open Probability.Finite using (vectors)
  open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)

  dot : ∀ {n} → Vec Carrier n → Vec Carrier n → Carrier
  dot [] [] = 0#
  dot (w ∷ ws) (t ∷ ts) = w * t + dot ws ts

  module _ (x y : Carrier) where
    shift : ∀ {m} → Vec Carrier (N.suc m) → Vec Carrier (N.suc m) → Vec Carrier (N.suc m)
    shift (b ∷ []) (a ∷ []) = b - x * a ∷ []
    shift (b ∷ bs@(_ ∷ _)) (a ∷ as@(a′ ∷ _)) = b - a + y * a′ ∷ shift bs as

    Chain : ∀ {m} → Carrier → Vec Carrier (N.suc m) → Set ℓf
    Chain c (w ∷ []) = w * x ≈ c
    Chain c (w ∷ ws@(_ ∷ _)) = (w ≈ c) Data.Product.Base.× Chain (w * y) ws

    private
      -- u·(b − v) = u·b − u·v
      sub-distrib : ∀ u b v → u * (b - v) ≈ u * b - u * v
      sub-distrib u b v = trans (distribˡ u b (- v)) (+-cong refl (sym (R.-‿distribʳ-* u v)))

    cancel : ∀ {m} c (w b A : Vec Carrier (N.suc m)) → Chain c w → dot w (shift b A) ≈ dot w b - c * head A
    cancel c (w ∷ []) (b ∷ []) (a ∷ []) wx = begin
      w * (b - x * a) + 0#          ≈⟨ +-identityʳ _ ⟩
      w * (b - x * a)               ≈⟨ sub-distrib w b (x * a) ⟩
      w * b - w * (x * a)           ≈⟨ +-cong refl (-‿cong (trans (sym (*-assoc w x a)) (*-cong wx refl))) ⟩
      w * b - c * a                 ≈⟨ +-cong (sym (+-identityʳ (w * b))) refl ⟩
      w * b + 0# - c * a ∎
    cancel c (w ∷ ws@(_ ∷ _)) (b ∷ bs@(_ ∷ _)) (a ∷ as@(a′ ∷ _)) (w≈c , chain) = begin
      w * (b - a + y * a′) + dot ws (shift bs as)
        ≈⟨ +-cong refl (cancel (w * y) ws bs as chain) ⟩
      w * (b - a + y * a′) + (dot ws bs - w * y * a′)
        ≈⟨ +-cong (trans (distribˡ w _ _) (+-cong (sub-distrib w b a) (sym (*-assoc w y a′)))) refl ⟩
      (w * b - w * a + w * y * a′) + (dot ws bs - w * y * a′)
        ≈⟨ shuffle (w * b) (w * a) (w * y * a′) (dot ws bs) ⟩
      w * b + dot ws bs - w * a
        ≈⟨ +-cong refl (-‿cong (*-cong w≈c refl)) ⟩
      w * b + dot ws bs - c * a ∎
      where
      -- (p − q + r) + (s − r) = p + s − q
      shuffle : ∀ p q r s → (p - q + r) + (s - r) ≈ p + s - q
      shuffle p q r s = begin
        (p - q + r) + (s - r)     ≈⟨ +-assoc (p - q) r (s - r) ⟩
        (p - q) + (r + (s - r))   ≈⟨ +-cong refl (trans (+-cong refl (+-comm s (- r))) (trans (sym (+-assoc r (- r) s)) (trans (+-cong (-‿inverseʳ r) refl) (+-identityˡ s)))) ⟩
        (p - q) + s               ≈⟨ +-assoc p (- q) s ⟩
        p + (- q + s)             ≈⟨ +-cong refl (+-comm (- q) s) ⟩
        p + (s - q)               ≈⟨ sym (+-assoc p s (- q)) ⟩
        p + s - q ∎

    shift-cong : ∀ {m} (b : Vec Carrier (N.suc m)) {A A′} → PW.Pointwise _≈_ A A′ → PW.Pointwise _≈_ (shift b A) (shift b A′)
    shift-cong (b ∷ []) (e PW.∷ PW.[]) = +-cong refl (-‿cong (*-cong refl e)) PW.∷ PW.[]
    shift-cong (b ∷ bs@(_ ∷ _)) (e PW.∷ es@(e′ PW.∷ _)) = +-cong (+-cong refl (-‿cong e)) (*-cong refl e′) PW.∷ shift-cong bs es

    module Unit (x⁻¹ : Carrier) (inverse : x * x⁻¹ ≈ 1#) where
      private
        cancel-x : ∀ {a a′} → x * a ≈ x * a′ → a ≈ a′
        cancel-x {a} {a′} e = begin
          a                ≈⟨ sym (trans (sym (*-assoc x⁻¹ x a)) (trans (*-cong (trans (*-comm x⁻¹ x) inverse) refl) (*-identityˡ a))) ⟩
          x⁻¹ * (x * a)    ≈⟨ *-cong refl e ⟩
          x⁻¹ * (x * a′)   ≈⟨ trans (sym (*-assoc x⁻¹ x a′)) (trans (*-cong (trans (*-comm x⁻¹ x) inverse) refl) (*-identityˡ a′)) ⟩
          a′ ∎
        neg-injective : ∀ {u v} → - u ≈ - v → u ≈ v
        neg-injective e = trans (sym (R.-‿involutive _)) (trans (-‿cong e) (R.-‿involutive _))

      shift-injective : ∀ {m} (b : Vec Carrier (N.suc m)) {A A′} → PW.Pointwise _≈_ (shift b A) (shift b A′) → PW.Pointwise _≈_ A A′
      shift-injective (b ∷ []) {a ∷ []} {a′ ∷ []} (e PW.∷ PW.[]) = cancel-x (neg-injective (G.∙-cancelˡ b _ _ e)) PW.∷ PW.[]
      shift-injective (b ∷ bs@(_ ∷ _)) {a ∷ as@(a₁ ∷ _)} {a′ ∷ as′@(a₁′ ∷ _)} (e PW.∷ es) with shift-injective bs es
      ... | rest@(e₁ PW.∷ _) = neg-injective (G.∙-cancelˡ b _ _ (G.∙-cancelʳ (y * a₁) _ _ (trans e (+-cong refl (*-cong refl (sym e₁)))))) PW.∷ rest

      private
        module V {m} = Finite (vectors FF m)

      -- Σ_A g(b₀ + y·A₀, t(A)) = Σ_t g(p − ⟨w, t⟩, t).
      columns-uniform : ∀ {m} (g : Carrier → Vec Carrier (N.suc m) → ℕ) →
        (∀ {u u′ t t′} → u ≈ u′ → PW.Pointwise _≈_ t t′ → g u t ≡ g u′ t′) →
        ∀ (w b : Vec Carrier (N.suc m)) b₀ p → Chain y w → b₀ + dot w b ≈ p →
        V.sum (λ A → g (b₀ + y * head A) (shift b A)) ≡ V.sum (λ t → g (p - dot w t) t)
      columns-uniform {m} g g-cong w b b₀ p chain line = P.trans (V.sum-cong (λ A → g-cong (first A) (PW.refl refl)))
        (Inj.preserves P.refl (λ t → g (p - dot w t) t) (λ e → g-cong (+-cong refl (-‿cong (dot-cong w e))) e))
        where
        module Inj = Probability.Finite.Map.Injective (vectors FF (N.suc m)) (vectors FF (N.suc m)) (shift b) (shift-cong b) (shift-injective b)
        dot-cong : ∀ {k} (w : Vec Carrier k) {t t′} → PW.Pointwise _≈_ t t′ → dot w t ≈ dot w t′
        dot-cong [] PW.[] = refl
        dot-cong (w ∷ ws) (e PW.∷ es) = +-cong (*-cong refl e) (dot-cong ws es)
        -- b₀ + y·A₀ = p − (⟨w, b⟩ − y·A₀).
        first : ∀ A → b₀ + y * head A ≈ p - dot w (shift b A)
        first A = sym (begin
          p - dot w (shift b A)              ≈⟨ +-cong (sym line) (-‿cong (cancel y w b A chain)) ⟩
          (b₀ + dot w b) - (dot w b - y * head A) ≈⟨ +-cong refl (trans (sym (R.-‿+-comm (dot w b) _)) (+-cong refl (R.-‿involutive _))) ⟩
          (b₀ + dot w b) + (- dot w b + y * head A) ≈⟨ +-assoc b₀ _ _ ⟩
          b₀ + (dot w b + (- dot w b + y * head A)) ≈⟨ +-cong refl (trans (sym (+-assoc _ _ _)) (trans (+-cong (-‿inverseʳ _) refl) (+-identityˡ _))) ⟩
          b₀ + y * head A ∎)

    -- x = 0: the last column opens to b_n whatever the masks.
    last-constant : x ≈ 0# → ∀ {m} (b A : Vec Carrier (N.suc m)) → Data.Vec.Base.last (shift b A) ≈ Data.Vec.Base.last b
    last-constant z (b ∷ []) (a ∷ []) = trans (+-cong refl (trans (-‿cong (trans (*-cong z refl) (zeroˡ a))) R.-0#≈0#)) (+-identityʳ b)
    last-constant z (b ∷ bs@(_ ∷ _)) (a ∷ as@(_ ∷ _)) = last-constant z bs as
