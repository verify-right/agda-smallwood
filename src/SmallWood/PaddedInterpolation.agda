{-# OPTIONS --safe --without-K #-}
-- Uniform openings of a padded polynomial.
--
-- Let P = p + Z·R, where p is fixed (it carries the witness), Z is a fixed
-- polynomial (the vanishing polynomial of the witness nodes H), and R is a
-- uniform mask of degree ≤ k. At k + 1 distinct opening nodes u_j with
-- Z(u_j) ≠ 0, the openings (P(u_j))_j are uniform on F^(k+1), whatever p
-- is (`uniform-openings`). The map R ↦ (p(u_j) + Z(u_j)·R(u_j))_j is
-- injective by the root bound (two masks with equal openings differ by a
-- polynomial of degree ≤ k with k + 1 roots), and an injection between
-- sets of size q^(k+1) is a bijection (`Probability.Finite.Map.Injective`).
--
-- Sources: Feneuil–Rivain, ePrint 2025/1085, §4.1, Theorem 4 (LVCS
-- hiding); Feneuil–Provin–Rivain, ePrint 2026/2880, Appendix D.5; the same
-- bijection is ePrint 2025/1015, Lemma 4.4. The section (interpolate
-- R(u) = (a(u) − p(u))/Z(u)) is not needed: counting gives surjectivity.
-- `Fewer` treats fewer openings than mask coefficients.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Data.Sum.Base using (_⊎_)
module SmallWood.PaddedInterpolation {ℓf} (F : CommutativeRing 0ℓ ℓf)
  (FF : Finite (CommutativeRing.setoid F))
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ F (CommutativeRing._*_ F a b) (CommutativeRing.0# F) →
    CommutativeRing._≈_ F a (CommutativeRing.0# F) ⊎ CommutativeRing._≈_ F b (CommutativeRing.0# F))
  where

open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; tabulate; length)
import Data.List.Properties as ListP
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no; _×-dec_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.Dense F using (Poly; con; _▹_; eval)
open import Polynomial.Roots F using (Distinct; Zero; module IntegralDomain)
import Algebra.Properties.Ring
import Algebra.Properties.Group
import SmallWood.MaskSpace
import Probability.Finite
import Data.Nat.Base
import Probability.ListTotals
import Probability.FixedWeight
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does)

open CommutativeRing F
private
  module FF = Finite FF
  module R = Algebra.Properties.Ring ring
  module G = Algebra.Properties.Group +-group
  open IntegralDomain no-zero-divisors using (roots-bound)

------------------------------------------------------------------------
-- Masks as coefficient vectors of degree ≤ k.

Mask : ℕ → Set
Mask k = Fin (suc k) → Carrier

poly : ∀ {k} → Mask k → Poly k
poly {zero} c = con (c Fin.zero)
poly {suc k} c = c Fin.zero ▹ poly (λ i → c (Fin.suc i))

private
  -- eval (c − c′) = eval c − eval c′.
  eval-sub : ∀ {k} (c c′ : Mask k) x → eval (poly (λ i → c i - c′ i)) x ≈ eval (poly c) x - eval (poly c′) x
  eval-sub {zero} c c′ x = refl
  eval-sub {suc k} c c′ x = begin
    (c₀ - c′₀) + x * eval (poly (λ i → c (Fin.suc i) - c′ (Fin.suc i))) x
      ≈⟨ +-cong refl (*-cong refl (eval-sub (λ i → c (Fin.suc i)) (λ i → c′ (Fin.suc i)) x)) ⟩
    (c₀ - c′₀) + x * (e - e′)                ≈⟨ +-cong refl (trans (distribˡ x e (- e′)) (+-cong refl (sym (R.-‿distribʳ-* x e′)))) ⟩
    (c₀ - c′₀) + (x * e - x * e′)            ≈⟨ swap c₀ c′₀ (x * e) (x * e′) ⟩
    (c₀ + x * e) - (c′₀ + x * e′) ∎
    where
    open import Relation.Binary.Reasoning.Setoid setoid
    c₀ = c Fin.zero
    c′₀ = c′ Fin.zero
    e = eval (poly (λ i → c (Fin.suc i))) x
    e′ = eval (poly (λ i → c′ (Fin.suc i))) x
    swap : ∀ a b u v → (a - b) + (u - v) ≈ (a + u) - (b + v)
    swap a b u v = begin
      (a - b) + (u - v)        ≈⟨ +-assoc a (- b) (u - v) ⟩
      a + (- b + (u - v))      ≈⟨ +-cong refl (trans (sym (+-assoc (- b) u (- v))) (trans (+-cong (+-comm (- b) u) refl) (+-assoc u (- b) (- v)))) ⟩
      a + (u + (- b - v))      ≈⟨ sym (+-assoc a u _) ⟩
      (a + u) + (- b - v)      ≈⟨ +-cong refl (R.-‿+-comm b v) ⟩
      (a + u) - (b + v) ∎

------------------------------------------------------------------------
-- Evaluation is additive and respects coefficientwise equality.

eval-add : ∀ {k} (c c′ : Mask k) x → eval (poly (λ i → c i + c′ i)) x ≈ eval (poly c) x + eval (poly c′) x
eval-add {zero} c c′ x = refl
eval-add {suc k} c c′ x = trans (+-cong refl (trans (*-cong refl (eval-add (λ i → c (Fin.suc i)) (λ i → c′ (Fin.suc i)) x)) (distribˡ x _ _)))
  (+-interchange (c Fin.zero) (c′ Fin.zero) _ _)
  where
  open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using () renaming (medial to +-interchange)

eval-cong : ∀ {k} {c c′ : Mask k} → (∀ i → c i ≈ c′ i) → ∀ x → eval (poly c) x ≈ eval (poly c′) x
eval-cong {zero} e x = e Fin.zero
eval-cong {suc k} e x = +-cong (e Fin.zero) (*-cong refl (eval-cong (λ i → e (Fin.suc i)) x))

private

  zero-decidable : ∀ {k} (p : Poly k) → Dec (Zero p)
  zero-decidable (con a) = a FF.≟ 0#
  zero-decidable (a ▹ p) = (a FF.≟ 0#) ×-dec zero-decidable p

  zero-coefficients : ∀ {k} (c : Mask k) → Zero (poly c) → ∀ i → c i ≈ 0#
  zero-coefficients {zero} c z Fin.zero = z
  zero-coefficients {suc k} c (z , _) Fin.zero = z
  zero-coefficients {suc k} c (_ , zs) (Fin.suc i) = zero-coefficients (λ j → c (Fin.suc j)) zs i

  sub-zero : ∀ {a b} → a - b ≈ 0# → a ≈ b
  sub-zero {a} {b} e = G.∙-cancelʳ (- b) a b (trans e (sym (-‿inverseʳ b)))

------------------------------------------------------------------------
-- The opening map.

module Openings {k} (u : Fin (suc k) → Carrier) (distinct : Distinct (tabulate u))
  (base scale : Fin (suc k) → Carrier) (scale-nonzero : ∀ j → ¬ scale j ≈ 0#) where

  -- (p(u_j) + Z(u_j)·R(u_j))_j for p(u_j) = base j and Z(u_j) = scale j.
  opening : Mask k → Mask k
  opening c j = base j + scale j * eval (poly c) (u j)

  private
    module M = SmallWood.MaskSpace.Masks F FF (suc k)
    module Op = Probability.Finite.Map M.finite M.finite opening

    opening-cong : ∀ {c c′} → c M.G.≈ c′ → opening c M.G.≈ opening c′
    opening-cong e j = +-cong refl (*-cong refl (eval-cong e (u j)))

    -- Equal openings force a root of the difference at every u_j.
    root : ∀ {c c′} → opening c M.G.≈ opening c′ → ∀ j → eval (poly (λ i → c i - c′ i)) (u j) ≈ 0#
    root {c} {c′} e j with no-zero-divisors (scale j) (eval (poly c) (u j) - eval (poly c′) (u j)) product
      where
      product : scale j * (eval (poly c) (u j) - eval (poly c′) (u j)) ≈ 0#
      product = trans (distribˡ (scale j) _ _) (trans (+-cong refl (sym (R.-‿distribʳ-* (scale j) _)))
        (trans (+-cong (G.∙-cancelˡ (base j) _ _ (e j)) refl) (-‿inverseʳ _)))
    ... | inj₁ z = ⊥-elim (scale-nonzero j z)
    ... | inj₂ z = trans (eval-sub c c′ (u j)) z

    injective : ∀ {c c′} → opening c M.G.≈ opening c′ → c M.G.≈ c′
    injective {c} {c′} e with zero-decidable (poly (λ i → c i - c′ i))
    ... | yes z = λ i → sub-zero (zero-coefficients (λ i → c i - c′ i) z i)
    ... | no nz = ⊥-elim (NP.<-irrefl P.refl (P.subst (Data.Nat.Base._≤ k) (ListP.length-tabulate u)
          (roots-bound (poly (λ i → c i - c′ i)) nz (tabulate u) distinct (AllP.tabulate⁺ (root e)))))

    module Inj = Op.Injective opening-cong injective

  -- The openings are uniform: Σ_R g(opening R) = Σ_y g(y).
  uniform-openings : ∀ g → Finite.Respects M.finite g → Finite.sum M.finite (λ c → g (opening c)) ≡ Finite.sum M.finite g
  uniform-openings = Inj.preserves P.refl

  -- Every opening vector has exactly one mask.
  one-mask : ∀ y → Op.fibre y ≡ 1
  one-mask = Inj.bijective P.refl

------------------------------------------------------------------------
-- Fewer openings: |U| = r + 1 nodes and a mask of degree ≤ r + b.
--
-- Extend U by b further distinct nodes with Z ≠ 0 (this needs
-- q ≥ |H| + r + b + 1). The full opening map is a bijection
-- (`Openings.uniform-openings`), and the first r + 1 coordinates of a
-- uniform vector are uniform with every prefix occurring q^b times
-- (`Probability.Finite.sum-front`). Hence each opening vector on U has
-- exactly q^b = q^(κ−|U|) masks, with κ = r + b + 1 the mask length
-- (`fibre-size`). The count does not depend on the chosen extension.
module Fewer {r b} (u : Fin (suc r Data.Nat.Base.+ b) → Carrier) (distinct : Distinct (tabulate u))
  (base scale : Fin (suc r Data.Nat.Base.+ b) → Carrier) (scale-nonzero : ∀ j → ¬ scale j ≈ 0#) where

  open import Data.Vec.Base as Vec using (Vec)
  import Data.Vec.Properties as VecP
  import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
  open Probability.Finite using (vectors; front; sum-front)
  open Openings u distinct base scale scale-nonzero public using (opening)
  private
    module O = Openings u distinct base scale scale-nonzero
    module M = SmallWood.MaskSpace.Masks F FF (suc r Data.Nat.Base.+ b)
    module V = Finite (vectors FF (suc r))

  -- The openings at U.
  opening-U : Mask (r Data.Nat.Base.+ b) → Vec Carrier (suc r)
  opening-U c = front FF (suc r) (Vec.tabulate (opening c))

  private
    front-cong : ∀ a {n} {v w : Vec Carrier (a Data.Nat.Base.+ n)} → PW.Pointwise _≈_ v w → PW.Pointwise _≈_ (front FF a v) (front FF a w)
    front-cong zero e = PW.[]
    front-cong (suc a) (x PW.∷ e) = x PW.∷ front-cong a e

  -- Σ_R g(P(U)) = q^b · Σ_y g(y).
  uniform-U : ∀ g → V.Respects g → Finite.sum M.finite (λ c → g (opening-U c)) ≡ FF.size Data.Nat.Base.^ b Data.Nat.Base.* V.sum g
  uniform-U g resp = P.trans (O.uniform-openings (λ m → g (front FF (suc r) (Vec.tabulate m)))
      (λ e → resp (front-cong (suc r) (PW.tabulate⁺ e))))
    (P.trans (Probability.ListTotals.total-map _ Vec.lookup (Finite.elements (vectors FF (suc r Data.Nat.Base.+ b))))
    (P.trans (Finite.sum-cong (vectors FF (suc r Data.Nat.Base.+ b)) (λ v → P.cong (λ w → g (front FF (suc r) w)) (VecP.tabulate∘lookup v)))
      (sum-front FF (suc r) b g)))

  -- Each opening vector on U has q^b masks.
  fibre-size : ∀ y → Finite.sum M.finite (λ c → if does (V._≟_ y (opening-U c)) then 1 else 0) ≡ FF.size Data.Nat.Base.^ b
  fibre-size y = P.trans (uniform-U (λ z → if does (V._≟_ y z) then 1 else 0) (λ {z} {z′} e → P.cong (λ t → if t then 1 else 0) (V.does-congʳ y e)))
    (P.trans (P.cong (FF.size Data.Nat.Base.^ b Data.Nat.Base.*_) (P.trans (P.sym (Probability.FixedWeight.count-total _ (Finite.elements (vectors FF (suc r))))) (V.once y)))
      (NP.*-identityʳ _))
