{-# OPTIONS --safe --without-K #-}
-- Lagrange weights and exact division by a vanishing polynomial, over a
-- commutative ring in which the node differences are units.
--
--   * `interpolate-eval`: the Newton interpolant of a table y, evaluated
--     at r, is Σᵢ yᵢ·λᵢ(r), where λᵢ(r) is the value at r of the
--     interpolant of the indicator table δᵢ (`weight`). So evaluation of
--     the interpolant at a fixed r is a linear form in y.
--   * `divide-roots`: if p has degree ≤ m + n and vanishes at m nodes
--     whose differences are units, then p = Z·q as functions, where
--     Z = Πⱼ (X − xⱼ) and q = `divide` p (m synthetic divisions, deg q ≤ n).
--
-- `Polynomial.Vanishing.IntegralDomain.divide-roots` proves the same
-- factorisation for distinct nodes over a ring without zero divisors; here
-- unit differences replace that assumption, as in `Polynomial.Newton`.
-- Reference: Lang, *Algebra*, 3rd ed., Ch. IV, §1 (factor theorem).
open import Algebra.Bundles using (CommutativeRing)
module SmallWood.Lagrange {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Base as N
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; toList)
open import Data.List.Base using (length)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-replicate-zero)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Vector semiring using (eval-cong; _≈ᵖ_) renaming (eval to evalᵛ)
open import Polynomial.LinearCombination commutativeSemiring using (module Finite)
open Finite using (lincomb; eval-lincomb)
open import Polynomial.Newton R using (Units; interpolate; at-nodes; recover)
open import Polynomial.Dense R using (Poly; eval; quotient)
open import Polynomial.Vanishing R using (vanishing; vanishing-step)
open import Polynomial.Roots R using (factor-at-root)

------------------------------------------------------------------------
-- Lagrange weights.

-- The indicator table: δ i j = 1 if i = j, else 0.
δ : ∀ {n} → Fin n → Fin n → Carrier
δ F.zero F.zero = 1#
δ F.zero (F.suc _) = 0#
δ (F.suc _) F.zero = 0#
δ (F.suc i) (F.suc j) = δ i j

private
  sum-zero : ∀ {n} (y : Fin n → Carrier) → sum (λ i → y i * 0#) ≈ 0#
  sum-zero {n} y = trans (sum-cong-≋ (λ i → zeroʳ (y i))) (sum-replicate-zero n)

-- Σᵢ yᵢ·δ i j = y j.
select : ∀ {n} (y : Fin n → Carrier) j → sum (λ i → y i * δ i j) ≈ y j
select {suc n} y F.zero = begin
  y F.zero * 1# + sum (λ i → y (F.suc i) * 0#)  ≈⟨ +-cong (*-identityʳ _) (sum-zero (λ i → y (F.suc i))) ⟩
  y F.zero + 0#                                  ≈⟨ +-identityʳ _ ⟩
  y F.zero ∎
select {suc n} y (F.suc j) = begin
  y F.zero * 0# + sum (λ i → y (F.suc i) * δ i j)  ≈⟨ +-cong (zeroʳ _) (select (λ i → y (F.suc i)) j) ⟩
  0# + y (F.suc j)                                  ≈⟨ +-identityˡ _ ⟩
  y (F.suc j) ∎

module Weights {n} (rs : Vec Carrier n) (units : Units rs) where

  -- λᵢ(r): the i-th Lagrange basis polynomial at r.
  basis : Fin n → Vec Carrier n
  basis i = interpolate rs units (δ i)

  weight : Carrier → Fin n → Carrier
  weight r i = evalᵛ (basis i) r

  -- The interpolant is the combination Σᵢ yᵢ·Lᵢ of the basis.
  interpolate-lincomb : ∀ y → interpolate rs units y ≈ᵖ lincomb y basis
  interpolate-lincomb y = recover rs units y (lincomb y basis) λ j → sym (begin
    evalᵛ (lincomb y basis) (lookup rs j)         ≈⟨ eval-lincomb y basis (lookup rs j) ⟩
    sum (λ i → y i * weight (lookup rs j) i)     ≈⟨ sum-cong-≋ (λ i → *-cong refl (at-nodes rs units (δ i) j)) ⟩
    sum (λ i → y i * δ i j)                      ≈⟨ select y j ⟩
    y j ∎)

  interpolate-eval : ∀ y r → evalᵛ (interpolate rs units y) r ≈ sum (λ i → y i * weight r i)
  interpolate-eval y r = trans (eval-cong (interpolate rs units y) (lincomb y basis) (interpolate-lincomb y) r) (eval-lincomb y basis r)

------------------------------------------------------------------------
-- Division by the vanishing polynomial.

-- Another node xᵢ is a root of p/(X − x): (xᵢ − x)·q(xᵢ) = p(xᵢ) = 0
-- and xᵢ − x has an inverse.
transfer : ∀ {n} (p : Poly (suc n)) x y → (Σ Carrier λ u → (y - x) * u ≈ 1#) →
  eval p x ≈ 0# → eval p y ≈ 0# → eval (quotient p x) y ≈ 0#
transfer p x y (u , inverse) root-x root-y = begin
  Q                 ≈⟨ sym (*-identityˡ Q) ⟩
  1# * Q            ≈⟨ *-cong (sym (trans (*-comm u d) inverse)) refl ⟩
  (u * d) * Q       ≈⟨ *-assoc u d Q ⟩
  u * (d * Q)       ≈⟨ *-cong refl (sym (factor-at-root p x y root-x)) ⟩
  u * eval p y      ≈⟨ *-cong refl root-y ⟩
  u * 0#            ≈⟨ zeroʳ u ⟩
  0# ∎
  where
  Q = eval (quotient p x) y
  d = y - x

-- Divide by X − x for each node x in turn.
divide : ∀ {m n} (xs : Vec Carrier m) → Poly (length (toList xs) N.+ n) → Poly n
divide [] p = p
divide (x ∷ xs) p = divide xs (quotient p x)

divide-roots : ∀ {m n} (xs : Vec Carrier m) → Units xs → (p : Poly (length (toList xs) N.+ n)) →
  (∀ i → eval p (lookup xs i) ≈ 0#) →
  ∀ y → eval p y ≈ eval (vanishing (toList xs)) y * eval (divide xs p) y
divide-roots [] _ p _ y = sym (*-identityˡ (eval p y))
divide-roots (x ∷ xs) (gaps , units) p roots y = begin
  eval p y                                       ≈⟨ factor-at-root p x y (roots F.zero) ⟩
  (y - x) * eval (quotient p x) y                ≈⟨ *-cong refl (h y) ⟩
  (y - x) * (eval (vanishing (toList xs)) y * eval q y) ≈⟨ sym (*-assoc _ _ _) ⟩
  ((y - x) * eval (vanishing (toList xs)) y) * eval q y ≈⟨ *-cong (sym (vanishing-step x (toList xs) y)) refl ⟩
  eval (vanishing (toList (x ∷ xs))) y * eval q y ∎
  where
  q = divide xs (quotient p x)
  h = divide-roots xs units (quotient p x) (λ i → transfer p x (lookup xs i) (gaps i) (roots F.zero) (roots (F.suc i)))
