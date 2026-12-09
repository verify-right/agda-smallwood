{-# OPTIONS --safe --without-K #-}
-- Small checks behind three proof clarifications for ePrint 2025/1085
-- (Feneuil–Rivain, SmallWood), over F₅. None is a protocol attack.
--
--   * Theorem 3 proof (p. 12, after (5)): polynomials agreeing at the
--     witness node can differ (`agree-at-witness`, `differ-at-padding`);
--     only "different values ⇒ different polynomials" is used.
--   * Theorem 4 (LVCS hiding): for P(X) = a·X with uniform a, the opened
--     mask combination a and the opening P(2) = 2a are each uniform but
--     not independent: (0, 1) never occurs (`not-independent`). The
--     simulator must reconstruct one from the other
--     (`SmallWood.PaddedInterpolation`, `SmallWood.MaskingSimulation`).
--   * Theorem 7: a homogeneous collision bound does not give an affine
--     one: with Γ = 1 surely, Γ·v ≠ 0 but u + Γ·v = 0 for v = 1, u = −1
--     (`homogeneous`, `affine`). For uniform Γ the affine count is exact
--     (`SmallWood.Batching.Merge.affine-cancel-count`).
module SmallWood.Examples.ProofRepairs where

open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (from-no)
open import Algebra.Bundles using (CommutativeRing)
open import SmallWood.Examples.F5 using (K; residues)
open import Probability.Finite using (Finite)
open import Polynomial.Dense K using (Poly; con; _▹_; eval)

open CommutativeRing K
private module R = Finite residues

two = 1# + 1#

1≉0 : ¬ 1# ≈ 0#
1≉0 = from-no (1# R.≟ 0#)

-- Theorem 3: P = 0 and Q = X agree at the witness node 0 and differ at 1.
P Q : Poly 1
P = 0# ▹ con 0#
Q = 0# ▹ con 1#

agree-at-witness : eval P 0# ≈ eval Q 0#
agree-at-witness = refl {eval P 0#}

differ-at-padding : ¬ eval P 1# ≈ eval Q 1#
differ-at-padding = from-no (eval P 1# R.≟ eval Q 1#)

-- Theorem 4: (a, 2a) never equals (0, 1).
not-independent : ∀ a → ¬ (a ≈ 0# × two * a ≈ 1#)
not-independent a (a0 , e) = 1≉0 (trans {1#} {two * a} {0#} (sym {two * a} {1#} e)
  (trans {two * a} {two * 0#} {0#} (*-cong {two} {two} {a} {0#} (refl {two}) a0) (zeroʳ two)))

-- Theorem 7: Γ = 1, v = 1, u = −1.
homogeneous : ¬ 1# * 1# ≈ 0#
homogeneous = from-no ((1# * 1#) R.≟ 0#)

affine : (- 1#) + 1# * 1# ≈ 0#
affine = trans {(- 1#) + 1# * 1#} {(- 1#) + 1#} {0#} (+-cong { - 1#} { - 1#} {1# * 1#} {1#} (refl { - 1#}) (*-identityˡ 1#)) (-‿inverseˡ 1#)
