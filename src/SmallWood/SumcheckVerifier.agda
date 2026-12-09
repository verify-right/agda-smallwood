{-# OPTIONS --safe --without-K #-}
-- The residual checks of `SmallWood.Sumcheck` are the round checks of the
-- agda-sumcheck verifier (`Ring.Verifier.verify`, `Ring.Correctness`).
--
-- Read the 2n messages as n rounds (y₀, y₁), the coins as the challenge
-- list, and let the oracle be w̃(r) = ⟨χ(r), w⟩. Then
--   * `checks-correspond`: if the SC-IP checks hold, the rounds satisfy
--     `Correctness.Checks` (claim = y₀ + y₁ each round, final claim =
--     oracle), with the round update `lagrange` = (1 − r)y₀ + r·y₁;
--   * `verifier-accepts`: hence agda-sumcheck's Boolean verifier accepts
--     (`Verified.verify-complete`);
--   * `honest-accepted`: in particular it accepts every honest run.
-- agda-sumcheck needs equality in `Set` (level 0); the verifier uses the
-- identity normalization.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.Definitions using (Decidable)
module SmallWood.SumcheckVerifier (K : CommutativeRing 0ℓ 0ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K)) (ρ n : ℕ) where

open import Function.Base using (id; _∘_)
open import Data.Bool.Base using (true)
open import Data.Unit.Base using (⊤; tt)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; replicate; map; _++_)
open import Data.List.Base as List using (List; reverse; length)
import Data.List.Properties as ListP
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction using (Run; Transcript)
open import Ring.Verifier using (Round; MkRound; verify; lagrange)
import Ring.FromRing

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import SmallWood.Sumcheck K ρ
open Protocol n
open import SmallWood.SVCS K {Carrier} id
open import SmallWood.CBIP K {Carrier} id (size n) ρ hiding (Checks)
open Ring.FromRing K _≟_ id (λ _ → refl) using (operations; module Verified)
open Verified using (Checks; final; step; Accepts; accepted; verify-complete)

-- The messages as rounds, the coins as a challenge list.
pairs : ∀ k → Vec Carrier (total (shape k)) → List (Round Carrier)
pairs zero [] = List.[]
pairs (suc k) (y₀ ∷ y₁ ∷ m) = MkRound y₀ y₁ List.∷ pairs k m

challenges : ∀ k → Coins (shape k) → List Carrier
challenges zero tt = List.[]
challenges (suc k) (r , cs) = r List.∷ challenges k cs

-- χ of a challenge list (missing challenges read as 0).
χ-list : ∀ k → List Carrier → Vec Carrier (size k)
χ-list zero _ = 1# ∷ []
χ-list (suc k) List.[] = map ((1# - 0#) *_) (χ-list k List.[]) ++ map (0# *_) (χ-list k List.[])
χ-list (suc k) (r List.∷ rs) = map ((1# - r) *_) (χ-list k rs) ++ map (r *_) (χ-list k rs)

χ-list-coins : ∀ k cs → χ-list k (challenges k cs) ≡ χ k cs
χ-list-coins zero tt = P.refl
χ-list-coins (suc k) (r , cs) = P.cong (λ X → map ((1# - r) *_) X ++ map (r *_) X) (χ-list-coins k cs)

-- w̃(r) = ⟨χ(r), w⟩.
oracle : Vec Carrier (size n) → List Carrier → Carrier
oracle w point = dot (χ-list n point) w

length-pairs : ∀ k m → length (pairs k m) ≡ k
length-pairs zero [] = P.refl
length-pairs (suc k) (y₀ ∷ y₁ ∷ m) = P.cong suc (length-pairs k m)

private
  Checks-cong : ∀ {o seen c c′ rs cs} → c ≈ c′ → Checks o seen c rs cs → Checks o seen c′ rs cs
  Checks-cong e (final h) = final (trans (sym e) h)
  Checks-cong e (step h rest) = step (trans (sym e) h) rest

  -- c₀ = ⟨e₀ + e₁ − φ, M⟩ + 0 gives ⟨φ, M⟩ + c₀ = y₀ + y₁.
  claim-sum : ∀ φ c₀ (e₀ e₁ M : Vec Carrier (total (shape n))) w →
    Check w M (round-check (φ , c₀) e₀ e₁) → affine (φ , c₀) M ≈ dot e₀ M + dot e₁ M
  claim-sum φ c₀ e₀ e₁ M w h = begin
    dot φ M + c₀
      ≈⟨ +-cong refl (trans (sym (trans (+-cong (dot-zeros (map id w)) refl) (+-identityˡ c₀))) h) ⟩
    dot φ M + (dot (Data.Vec.Base.zipWith _+_ (Data.Vec.Base.zipWith _+_ e₀ e₁) (map -_ φ)) M + 0#)
      ≈⟨ +-cong refl (trans (+-identityʳ _) (trans (dot-+ˡ (Data.Vec.Base.zipWith _+_ e₀ e₁) (map -_ φ) M) (+-cong (dot-+ˡ e₀ e₁ M) (dot-neg φ M)))) ⟩
    dot φ M + ((dot e₀ M + dot e₁ M) - dot φ M)
      ≈⟨ trans (+-comm _ _) (trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseˡ _)) (+-identityʳ _))) ⟩
    dot e₀ M + dot e₁ M ∎
    where import Data.Vec.Base

  next-value : ∀ r (e₀ e₁ M : Vec Carrier (total (shape n))) →
    affine (next-claim r e₀ e₁) M ≈ (1# - r) * dot e₀ M + r * dot e₁ M
  next-value r e₀ e₁ M = trans (+-identityʳ _) (trans (dot-+ˡ (map ((1# - r) *_) e₀) (map (r *_) e₁) M)
    (+-cong (dot-scale (1# - r) e₀ M) (dot-scale r e₁ M)))

  correspond : ∀ k (at : Fin (total (shape k)) → Fin (total (shape n))) M c cs (m : Vec Carrier (total (shape k))) w seen →
    (∀ j → lookup M (at j) ≡ lookup m j) →
    All (Check w M) (proj₁ (rounds-checks k at c cs)) →
    affine (proj₂ (rounds-checks k at c cs)) M ≈ oracle w (reverse seen List.++ challenges k cs) →
    Checks (oracle w) seen (affine c M) (pairs k m) (challenges k cs)
  correspond zero at M c tt [] w seen pos _ fin =
    final (trans fin (reflexive (P.cong (oracle w) (ListP.++-identityʳ (reverse seen)))))
  correspond (suc k) at M (φ , c₀) (r , cs) (y₀ ∷ y₁ ∷ m) w seen pos (h All.∷ hs) fin =
    step (trans (claim-sum φ c₀ e₀ e₁ M w h) (+-cong (Y F.zero) (Y (F.suc F.zero))))
      (Checks-cong (trans (next-value r e₀ e₁ M) (+-cong (*-cong refl (Y F.zero)) (*-cong refl (Y (F.suc F.zero)))))
        (correspond k (at ∘ F.suc ∘ F.suc) M (next-claim r e₀ e₁) cs m w (r List.∷ seen) (λ j → pos (F.suc (F.suc j))) hs
          (trans fin (reflexive (P.cong (oracle w) (P.sym moved))))))
    where
    e₀ = unit (at F.zero)
    e₁ = unit (at (F.suc F.zero))
    Y : ∀ j → dot (unit (at j)) M ≈ lookup (y₀ ∷ y₁ ∷ m) j
    Y j = trans (dot-unit (at j) M) (reflexive (pos j))
    moved : reverse (r List.∷ seen) List.++ challenges k cs ≡ reverse seen List.++ (r List.∷ challenges k cs)
    moved = P.trans (P.cong (List._++ challenges k cs) (ListP.unfold-reverse r seen))
                    (ListP.++-assoc (reverse seen) (r List.∷ List.[]) (challenges k cs))

checks-correspond : ∀ x w cs M → Holds (checks x cs) w M →
  Checks (oracle w) List.[] x (pairs n M) (challenges n cs)
checks-correspond x w cs M (evals , _) =
  Checks-cong (trans (+-cong (dot-zeros M) refl) (+-identityˡ x))
    (correspond n id M (replicate _ 0# , x) cs M w List.[] (λ _ → P.refl) (AllP.++⁻ˡ _ evals)
      (trans (sym last) (trans (+-identityʳ _) (reflexive (P.trans (P.cong (dot (χ n cs)) (Data.Vec.Properties.map-id w))
        (P.cong (λ X → dot X w) (P.sym (χ-list-coins n cs))))))))
  where
  import Data.Vec.Properties
  last : dot (χ n cs) (map id w) + 0# ≈ affine (proj₂ (rounds-checks n id (replicate _ 0# , x) cs)) M
  last with AllP.++⁻ʳ (proj₁ (rounds-checks n id (replicate _ 0# , x) cs)) evals
  ... | h All.∷ _ = h

verifier-accepts : ∀ x w cs M → Holds (checks x cs) w M →
  verify operations (oracle w) n x (pairs n M) (challenges n cs) ≡ true
verifier-accepts x w cs M h = verify-complete (oracle w) n x (pairs n M) (challenges n cs)
  (accepted (P.sym (length-pairs n M)) (checks-correspond x w cs M h))

honest-accepted : ∀ x w → Sum x w → ∀ t → Run (rounds (shape n)) (honest n w) t tt →
  verify operations (oracle w) n x (pairs n (messages (shape n) t)) (challenges n (coins (shape n) t)) ≡ true
honest-accepted x w h t run = verifier-accepts x w (coins (shape n) t) (messages (shape n) t) (complete x w h t run)
