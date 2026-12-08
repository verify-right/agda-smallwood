{-# OPTIONS --safe --without-K #-}
-- The prime field F₅ = ℤ/5 with its five residues as a finite setoid.
-- The enumeration follows `Coding.Examples.ShamirPrivacy.residues`
-- (agda-coding-theory) for ℤ/7.
module SmallWood.Examples.F5 where

open import Data.Nat.Base using (ℕ; _%_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m%n<n; m<n⇒m%n≡m)
open import Data.Nat.Primality using (prime?)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
import Modular.Ring 3 as Z
import Prime.Field 3 (from-yes (prime? 5)) as Field
open import Probability.Finite using (Finite; fin; transport)
open Field public using (no-zero-divisors)

K : CommutativeRing _ _
K = Z.commutativeRing

-- ℤ/5 is finite: the residues 0, …, 4 represent every class once.
residues : Finite (CommutativeRing.setoid K)
residues = transport (fin Z.p) (λ x y → Z.normalize x NP.≟ Z.normalize y) toℕ class (λ {x} {y} → to {x} {y}) (λ {x} {y} → from {x} {y})
  where
  class : ℕ → Fin Z.p
  class y = fromℕ< (m%n<n y Z.p)

  small : ∀ (x : Fin Z.p) → toℕ x % Z.p ≡ toℕ x
  small x = m<n⇒m%n≡m (FP.toℕ<n x)

  to : ∀ {x y} → y % Z.p ≡ toℕ x % Z.p → class y ≡ x
  to {x} {y} e = FP.toℕ-injective (trans (FP.toℕ-fromℕ< (m%n<n y Z.p)) (trans e (small x)))

  from : ∀ {x y} → class y ≡ x → y % Z.p ≡ toℕ x % Z.p
  from {x} {y} refl = sym (trans (small (class y)) (FP.toℕ-fromℕ< (m%n<n y Z.p)))

