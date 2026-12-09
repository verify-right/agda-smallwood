{-# OPTIONS --safe --without-K #-}
-- One row of the degree/batching test as a round-by-round transition
-- (Feneuil–Rivain, ePrint 2025/1085, Theorem 1; ePrint 2026/2880, Fig. 4).
--
-- State before the row γ ∈ F^n is drawn: doomed iff some committed
-- coefficient e_j is nonzero. After γ: alive iff the row passes,
-- offset + Σ_c γ_c·e_c = 0 (`DegreeRows.Rows.passes`). With γ uniform on
-- F^n, listed as c ∷ cs,
--   Pr[doomed → alive]·q = 1                          (`row-transition`),
-- exactly, from `Batching.Merge.affine-cancel-count`. The η rows are
-- independent challenges; their product q^(−η) is `DegreeRows.rows-count`.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
module SmallWood.DegreeRowsRBR {ℓf} (F : CommutativeRing 0ℓ ℓf) (FF : Finite (CommutativeRing.setoid F))
  (inv : CommutativeRing.Carrier F → CommutativeRing.Carrier F)
  (inverse : ∀ x → ¬ CommutativeRing._≈_ F x (CommutativeRing.0# F) → CommutativeRing._≈_ F (CommutativeRing._*_ F x (inv x)) (CommutativeRing.1# F))
  where

open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.List.Base as List using (_∷_; length)
open import Data.Rational.Base as ℚ using (1ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (uniform; weights; E; ofℕ; ofℕ-suc-positive)
import SmallWood.Batching
open import SmallWood.Probability using (uniform-total; ofℕ-*)

private
  module F = CommutativeRing F
  module FF = Finite FF
  module B = SmallWood.Batching F FF

module _ {n} (e : Fin n → F.Carrier) (offset : F.Carrier) (j : Fin n) (nz : ¬ e j F.≈ F.0#) where
  private
    module M = B.Merge e j (inv (e j)) (inverse (e j) nz)
    q = FF.size

  passes : (Fin n → F.Carrier) → ℕ
  passes γ = M.zero-test (offset F.+ M.L γ)

  row-transition : ∀ c cs → c ∷ cs ≡ Finite.elements M.finite →
    E (weights (uniform (length cs))) (λ i → ofℕ (passes (List.lookup (c ∷ cs) i))) ℚ.* ofℕ q ≡ 1ℚ
  row-transition c cs eq = begin
    X ℚ.* ofℕ q                              ≡⟨ P.sym (QP.*-identityʳ _) ⟩
    (X ℚ.* ofℕ q) ℚ.* 1ℚ                     ≡⟨ P.cong ((X ℚ.* ofℕ q) ℚ.*_) (P.sym (QP.*-inverseʳ Nq {{nzN}})) ⟩
    (X ℚ.* ofℕ q) ℚ.* (Nq ℚ.* u)             ≡⟨ re X (ofℕ q) Nq u ⟩
    ((X ℚ.* Nq) ℚ.* ofℕ q) ℚ.* u             ≡⟨ P.cong (λ z → (z ℚ.* ofℕ q) ℚ.* u) (uniform-total passes c cs) ⟩
    (ofℕ S ℚ.* ofℕ q) ℚ.* u                  ≡⟨ P.cong (ℚ._* u) (P.trans (P.sym (ofℕ-* S q)) (P.cong ofℕ count)) ⟩
    Nq ℚ.* u                                 ≡⟨ QP.*-inverseʳ Nq {{nzN}} ⟩
    1ℚ ∎
    where
    open P.≡-Reasoning
    X = E (weights (uniform (length cs))) (λ i → ofℕ (passes (List.lookup (c ∷ cs) i)))
    Nq = ofℕ (suc (length cs))
    nzN = QP.pos⇒nonZero Nq {{ofℕ-suc-positive (length cs)}}
    u = ℚ.1/_ Nq {{nzN}}
    S = Probability.FixedWeight.total passes (c ∷ cs)
      where import Probability.FixedWeight
    -- Σ passes · q = q^n = |F^n| = |cs| + 1.
    count : S N.* q ≡ suc (length cs)
    count = P.trans (P.cong (λ L → Probability.FixedWeight.total passes L N.* q) eq)
      (P.trans (M.affine-cancel-count offset) (P.trans (P.sym M.size) (P.cong length (P.sym eq))))
      where import Probability.FixedWeight
    re : ∀ a b c d → (a ℚ.* b) ℚ.* (c ℚ.* d) ≡ ((a ℚ.* c) ℚ.* b) ℚ.* d
    re = solve-∀
      where open import Data.Rational.Tactic.RingSolver using (solve-∀)
