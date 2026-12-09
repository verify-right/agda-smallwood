{-# OPTIONS --safe --without-K #-}
-- Masks: the group F^k under pointwise addition, as a finite setoid of
-- size q^k.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
module SmallWood.MaskSpace {ℓf} (F : CommutativeRing 0ℓ ℓf) (FF : Finite (CommutativeRing.setoid F)) where

open import Data.Nat.Base using (ℕ; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (lookup; tabulate)
import Data.Vec.Properties as VecP
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Data.List.Base using (length)
import Data.List.Properties as ListP
open import Relation.Nullary.Decidable using (Dec; map′)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Construct.Pointwise
open import Probability.Finite using (transport; vectors; vectors-size)

private
  module F = CommutativeRing F
  module FF = Finite FF


module Masks (k : ℕ) where
  group = Algebra.Construct.Pointwise.group (Fin k) F.+-group
  open import Algebra.Bundles using (Group)
  module G = Group group

  finite : Finite G.setoid
  finite = transport (vectors FF k) decide lookup tabulate to from
    where
    decide : ∀ m m′ → Dec (∀ j → m j F.≈ m′ j)
    decide m m′ = map′ PW.tabulate⁻ PW.tabulate⁺ (PW.decidable FF._≟_ (tabulate m) (tabulate m′))

    to : ∀ {v m} → (∀ j → m j F.≈ lookup v j) → PW.Pointwise F._≈_ (tabulate m) v
    to {v} e = P.subst (PW.Pointwise F._≈_ _) (VecP.tabulate∘lookup v) (PW.tabulate⁺ e)

    from : ∀ {v m} → PW.Pointwise F._≈_ (tabulate m) v → ∀ j → m j F.≈ lookup v j
    from {v} e = PW.tabulate⁻ (P.subst (PW.Pointwise F._≈_ _) (P.sym (VecP.tabulate∘lookup v)) e)

  size : Finite.size finite ≡ FF.size ^ k
  size = P.trans (ListP.length-map lookup (Finite.elements (vectors FF k))) (vectors-size FF k)

