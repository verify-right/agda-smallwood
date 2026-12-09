{-# OPTIONS --safe --without-K #-}
-- Merkle trees over 2^h leaves with an arbitrary compression function.
--
-- `root` hashes the two halves recursively; `path` lists the sibling
-- roots from the top; `climb` recomputes the root from a leaf and a path.
-- `climb-path`: the honest path of leaf i climbs to the root. This is
-- functional correctness only; it holds for every `node`, and says
-- nothing about binding (collision resistance) or hiding.
-- Reference: R. C. Merkle, "A Certified Digital Signature", CRYPTO '89,
-- https://doi.org/10.1007/0-387-34805-0_21.
module SmallWood.Merkle where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; take; drop)
import Data.Vec.Properties as VecP
import Data.Sum.Base
open import Relation.Binary.PropositionalEquality as P using (_≡_)

-- 2^h.
leaves : ℕ → ℕ
leaves zero = 1
leaves (suc h) = leaves h + leaves h

module Tree {D : Set} (node : D → D → D) where

  root : ∀ h → Vec D (leaves h) → D
  root zero (x ∷ []) = x
  root (suc h) v = node (root h (take (leaves h) v)) (root h (drop (leaves h) v))

  -- A leaf index of a tree of height h + 1 is in the left or right half.
  Side : ℕ → Set
  Side h = Fin (leaves h) Data.Sum.Base.⊎ Fin (leaves h)

  path : ∀ h → Vec D (leaves h) → Fin (leaves h) → Vec D h
  path′ : ∀ h → Vec D (leaves (suc h)) → Side h → Vec D (suc h)
  path zero v i = []
  path (suc h) v i = path′ h v (Fin.splitAt (leaves h) i)
  path′ h v (inj₁ i′) = root h (drop (leaves h) v) ∷ path h (take (leaves h) v) i′
  path′ h v (inj₂ i′) = root h (take (leaves h) v) ∷ path h (drop (leaves h) v) i′

  climb : ∀ h → Fin (leaves h) → D → Vec D h → D
  climb′ : ∀ h → Side h → D → Vec D (suc h) → D
  climb zero i x [] = x
  climb (suc h) i x p = climb′ h (Fin.splitAt (leaves h) i) x p
  climb′ h (inj₁ i′) x (s ∷ p) = node (climb h i′ x p) s
  climb′ h (inj₂ i′) x (s ∷ p) = node s (climb h i′ x p)

  private
    lookup-halves : ∀ m {n} (v : Vec D (m + n)) i →
      lookup v i ≡ [ lookup (take m v) , lookup (drop m v) ]′ (Fin.splitAt m i)
    lookup-halves m v i = P.trans (P.cong (λ u → lookup u i) (P.sym (VecP.take++drop≡id m v)))
                                  (VecP.lookup-splitAt m (take m v) (drop m v) i)

  climb-path : ∀ h (v : Vec D (leaves h)) i → climb h i (lookup v i) (path h v i) ≡ root h v
  climb-path zero (x ∷ []) Fin.zero = P.refl
  climb-path (suc h) v i with Fin.splitAt (leaves h) i in eq
  ... | inj₁ i′ = P.cong (λ x → node x (root h (drop (leaves h) v)))
        (P.trans (P.cong (λ x → climb h i′ x (path h (take (leaves h) v) i′)) here) (climb-path h (take (leaves h) v) i′))
    where here = P.trans (lookup-halves (leaves h) v i) (P.cong [ lookup (take (leaves h) v) , lookup (drop (leaves h) v) ]′ eq)
  ... | inj₂ i′ = P.cong (node (root h (take (leaves h) v)))
        (P.trans (P.cong (λ x → climb h i′ x (path h (drop (leaves h) v) i′)) here) (climb-path h (drop (leaves h) v) i′))
    where here = P.trans (lookup-halves (leaves h) v i) (P.cong [ lookup (take (leaves h) v) , lookup (drop (leaves h) v) ]′ eq)
