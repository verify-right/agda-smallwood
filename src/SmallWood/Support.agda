{-# OPTIONS --safe --without-K #-}
-- The support of a 0/1 vector v of length n as a vector of indices whose
-- length is the weight of v (`support`).
--   * `support-true`: every listed index i has v i = true;
--   * `support-complete`: every i with v i = true is listed;
--   * `support-injective`: no index is listed twice.
-- So a weight-b vector names a b-subset of Fin n together with an
-- enumeration of it; there are C(n, b) of them
-- (`Probability.FixedWeight.fixed-weight-count`).
module SmallWood.Support where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as FinP
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map)
import Data.Vec.Properties as VecP
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.FixedWeight using (Vector; weight; tail)

support : ∀ {n} (v : Vector n) → Vec (Fin n) (weight v)
support {zero} v = []
support {suc n} v with v zero
... | true = zero ∷ map suc (support (tail v))
... | false = map suc (support (tail v))

support-true : ∀ {n} (v : Vector n) i → v (lookup (support v) i) ≡ true
support-true {suc n} v i with v zero in eq
support-true {suc n} v zero | true = eq
support-true {suc n} v (suc i) | true =
  P.trans (P.cong v (VecP.lookup-map i suc (support (tail v)))) (support-true (tail v) i)
... | false = P.trans (P.cong v (VecP.lookup-map i suc (support (tail v)))) (support-true (tail v) i)

support-complete : ∀ {n} (v : Vector n) j → v j ≡ true → Σ (Fin (weight v)) (λ i → lookup (support v) i ≡ j)
support-complete {suc n} v j vj with v zero in eq
support-complete {suc n} v zero vj | true = zero , P.refl
support-complete {suc n} v (suc j) vj | true with support-complete (tail v) j vj
... | i , e = suc i , P.trans (VecP.lookup-map i suc (support (tail v))) (P.cong suc e)
support-complete {suc n} v zero vj | false with () ← P.trans (P.sym eq) vj
support-complete {suc n} v (suc j) vj | false with support-complete (tail v) j vj
... | i , e = i , P.trans (VecP.lookup-map i suc (support (tail v))) (P.cong suc e)

support-injective : ∀ {n} (v : Vector n) i i′ → lookup (support v) i ≡ lookup (support v) i′ → i ≡ i′
support-injective {suc n} v i i′ e with v zero
support-injective {suc n} v zero zero e | true = P.refl
support-injective {suc n} v zero (suc i′) e | true with () ← P.trans e (VecP.lookup-map i′ suc (support (tail v)))
support-injective {suc n} v (suc i) zero e | true with () ← P.trans (P.sym (VecP.lookup-map i suc (support (tail v)))) e
support-injective {suc n} v (suc i) (suc i′) e | true = P.cong suc (inner i i′ e)
  where
  inner : ∀ i i′ → lookup (map suc (support (tail v))) i ≡ lookup (map suc (support (tail v))) i′ → i ≡ i′
  inner i i′ e = support-injective (tail v) i i′ (FinP.suc-injective
    (P.trans (P.sym (VecP.lookup-map i suc (support (tail v)))) (P.trans e (VecP.lookup-map i′ suc (support (tail v))))))
... | false = support-injective (tail v) i i′ (FinP.suc-injective
    (P.trans (P.sym (VecP.lookup-map i suc (support (tail v)))) (P.trans e (VecP.lookup-map i′ suc (support (tail v))))))
