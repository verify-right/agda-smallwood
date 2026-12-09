{-# OPTIONS --safe --without-K #-}
-- Checking a polynomial identity at a uniform subset of points, sampled
-- without replacement.
--
-- Let D be a nonzero polynomial of degree ≤ d (a discrepancy fixed before
-- the challenge), S = (s₁, …, s_N) distinct points and E a uniform
-- h-subset of S. A false claim passes when D vanishes on all of E. With
-- a = #{i : D(sᵢ) = 0} ≤ d (root bound), the number of passing subsets is
-- C(a, h) ≤ C(d, h), out of C(N, h) (`passing-count`, `passing-bound`,
-- `subsets`), so
--   Pr[pass] = C(a, h)/C(N, h) ≤ C(d, h)/C(N, h).
-- This is not the with-replacement probability (a/N)^h. Subsets are
-- Boolean vectors of weight h and the count is the hypergeometric count
-- `Probability.FixedWeight.hypergeometric` with no non-root point.
--
-- Sources: Feneuil–Rivain, ePrint 2025/1085, Theorems 3 and 7, Eq. (14);
-- reused in ePrint 2026/2880, Theorems 4–5.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Data.Sum.Base using (_⊎_)
module SmallWood.MultipointCheck {ℓf} (F : CommutativeRing 0ℓ ℓf)
  (FF : Finite (CommutativeRing.setoid F))
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ F (CommutativeRing._*_ F a b) (CommutativeRing.0# F) →
    CommutativeRing._≈_ F a (CommutativeRing.0# F) ⊎ CommutativeRing._≈_ F b (CommutativeRing.0# F))
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Base
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; tabulate; filter; length)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.Dense F using (Poly; eval)
open import Polynomial.Roots F using (Distinct; Zero; module IntegralDomain)
import Probability.FixedWeight as FW
open import Probability.FactorialMoments NP.+-*-commutativeSemiring using (choose-mono)

open CommutativeRing F using (Carrier; 0#)
private
  module FF = Finite FF
  open IntegralDomain no-zero-divisors using (roots-bound)

module Check {d N} (D : Poly d) (nonzero : ¬ Zero D) (S : Fin N → Carrier) (distinct : Distinct (tabulate S)) where

  root? = λ x → eval D x FF.≟ 0#

  -- Which points of S are roots of D.
  roots : FW.Vector N
  roots i = does (root? (S i))

  private
    root-list : ∀ {n} (s : Fin n → Carrier) → List Carrier
    root-list s = filter root? (tabulate s)

    length-roots : ∀ {n} (s : Fin n → Carrier) → length (root-list s) ≡ FW.weight (λ i → does (root? (s i)))
    length-roots {zero} s = P.refl
    length-roots {suc n} s with root? (s Fin.zero)
    ... | yes _ = P.cong suc (length-roots (λ i → s (Fin.suc i)))
    ... | no _ = length-roots (λ i → s (Fin.suc i))

  -- At most d points of S are roots.
  root-count : FW.weight roots ≤ d
  root-count = P.subst (_≤ d) (length-roots S)
    (roots-bound D nonzero (root-list S) (AllPairsP.filter⁺ root? distinct) (AllP.all-filter root? (tabulate S)))

  -- E passes: |E| = h and every point of E is a root.
  Pass : ℕ → FW.Vector N → _
  Pass h = FW.Event roots (h + 0) h

  passing-count : ∀ h → FW.count (Pass h) (FW.vectors N) ≡ FW.choose (FW.weight roots) h
  passing-count h = P.trans (FW.hypergeometric roots h 0) (NP.*-identityʳ _)

  passing-bound : ∀ h → FW.count (Pass h) (FW.vectors N) ≤ FW.choose d h
  passing-bound h = P.subst (_≤ FW.choose d h) (P.sym (passing-count h)) (choose-mono h root-count)

  -- There are C(N, h) subsets of size h.
  subsets : ∀ h → FW.count (λ v → FW.weight v Data.Nat.Base.≡ᵇ h) (FW.vectors N) ≡ FW.choose N h
  subsets = FW.fixed-weight-count N
