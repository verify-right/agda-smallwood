{-# OPTIONS --safe --without-K #-}
-- Matrices of rank at most one, and the reduction of an inner product
-- ⟨A, W⟩ with such an A to a rank-one evaluation ⟨u ⊗ v, W⟩.
--
-- A has rank ≤ 1 when every 2×2 minor vanishes:
-- A[r][j]·A[r′][j′] = A[r][j′]·A[r′][j] (`RankLeOne`). Tensors u ⊗ v have
-- rank ≤ 1 (`tensor-rank`). For any pivot (r₀, j₀),
--   A[r₀][j₀]·⟨A, W⟩ = ⟨A[·][j₀] ⊗ A[r₀][·], W⟩      (`pivot`),
-- so a claim ⟨A, W⟩ = y becomes the rank-one claim with value A[r₀][j₀]·y.
-- Completeness holds for every pivot. Soundness of the derived claim needs
-- A[r₀][j₀] invertible; that is not used here.
-- Reference: rank ≤ 1 via 2×2 minors, e.g. Horn and Johnson, Matrix
-- Analysis, 2nd ed., §0.4.
open import Algebra.Bundles using (CommutativeRing)
module SmallWood.RankOne {k ℓ} (K : CommutativeRing k ℓ) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; lookup; map)
import Data.Vec.Properties as VecP
open import Relation.Binary.PropositionalEquality as P using (_≡_)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)

Matrix : ℕ → ℕ → Set k
Matrix n s = Vec (Vec Carrier s) n

entry : ∀ {n s} → Matrix n s → Fin n → Fin s → Carrier
entry A r j = lookup (lookup A r) j

-- ⟨A, W⟩ = Σᵣ Σⱼ A[r][j]·W[r][j].
inner : ∀ {n s} → Matrix n s → Matrix n s → Carrier
inner A W = sum (λ r → sum (λ j → entry A r j * entry W r j))

-- ⟨u ⊗ v, W⟩ = Σⱼ v[j]·Σᵣ u[r]·W[r][j].
rank-one : ∀ {n s} → Vec Carrier n → Vec Carrier s → Matrix n s → Carrier
rank-one u v W = sum (λ j → lookup v j * sum (λ r → lookup u r * entry W r j))

RankLeOne : ∀ {n s} → Matrix n s → Set ℓ
RankLeOne A = ∀ r j r′ j′ → entry A r j * entry A r′ j′ ≈ entry A r j′ * entry A r′ j

tensor : ∀ {n s} → Vec Carrier n → Vec Carrier s → Matrix n s
tensor u v = map (λ x → map (x *_) v) u

tensor-entry : ∀ {n s} (u : Vec Carrier n) (v : Vec Carrier s) r j → entry (tensor u v) r j ≡ lookup u r * lookup v j
tensor-entry u v r j = P.trans (P.cong (λ row → lookup row j) (VecP.lookup-map r (λ x → map (x *_) v) u))
                                (VecP.lookup-map j (lookup u r *_) v)

tensor-rank : ∀ {n s} (u : Vec Carrier n) (v : Vec Carrier s) → RankLeOne (tensor u v)
tensor-rank u v r j r′ j′ = begin
  entry T r j * entry T r′ j′    ≡⟨ P.cong₂ _*_ (tensor-entry u v r j) (tensor-entry u v r′ j′) ⟩
  (a * b) * (c * d)              ≈⟨ medial a b c d ⟩
  (a * c) * (b * d)              ≈⟨ *-cong refl (*-comm b d) ⟩
  (a * c) * (d * b)              ≈⟨ sym (medial a d c b) ⟩
  (a * d) * (c * b)              ≡⟨ P.sym (P.cong₂ _*_ (tensor-entry u v r j′) (tensor-entry u v r′ j)) ⟩
  entry T r j′ * entry T r′ j ∎
  where
  T = tensor u v
  a = lookup u r
  b = lookup v j
  c = lookup u r′
  d = lookup v j′

column : ∀ {n s} → Matrix n s → Fin s → Vec Carrier n
column A j = map (λ row → lookup row j) A

pivot : ∀ {n s} (A : Matrix n s) → RankLeOne A → ∀ r₀ j₀ W →
  entry A r₀ j₀ * inner A W ≈ rank-one (column A j₀) (lookup A r₀) W
pivot {n} {s} A rk r₀ j₀ W = begin
  p * sum (λ r → sum (λ j → entry A r j * entry W r j))
    ≈⟨ *-distribˡ-sum {n} p _ ⟩
  sum (λ r → p * sum (λ j → entry A r j * entry W r j))
    ≈⟨ sum-cong-≋ {n} (λ r → trans (*-distribˡ-sum {s} p _) (sum-cong-≋ {s} (λ j → step r j))) ⟩
  sum (λ r → sum (λ j → entry A r₀ j * (entry A r j₀ * entry W r j)))
    ≈⟨ ∑-comm {n} {s} _ ⟩
  sum (λ j → sum (λ r → entry A r₀ j * (entry A r j₀ * entry W r j)))
    ≈⟨ sum-cong-≋ {s} (λ j → sym (*-distribˡ-sum {n} (entry A r₀ j) _)) ⟩
  sum (λ j → entry A r₀ j * sum (λ r → entry A r j₀ * entry W r j))
    ≈⟨ sum-cong-≋ {s} (λ j → *-cong refl (sum-cong-≋ {n} (λ r → *-cong (reflexive (P.sym (VecP.lookup-map r (λ row → lookup row j₀) A))) refl))) ⟩
  rank-one (column A j₀) (lookup A r₀) W ∎
  where
  p = entry A r₀ j₀
  -- p·(A[r][j]·W) = A[r₀][j]·(A[r][j₀]·W), by the minor (r, j, r₀, j₀).
  step : ∀ r j → p * (entry A r j * entry W r j) ≈ entry A r₀ j * (entry A r j₀ * entry W r j)
  step r j = begin
    p * (entry A r j * w)          ≈⟨ sym (*-assoc p _ w) ⟩
    (p * entry A r j) * w          ≈⟨ *-cong (trans (*-comm p _) (trans (rk r j r₀ j₀) (*-comm _ _))) refl ⟩
    (entry A r₀ j * entry A r j₀) * w ≈⟨ *-assoc _ _ w ⟩
    entry A r₀ j * (entry A r j₀ * w) ∎
    where w = entry W r j
