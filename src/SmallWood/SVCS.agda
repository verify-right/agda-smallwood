{-# OPTIONS --safe --without-K #-}
-- Sum-check verification constraint systems (SVCS, ePrint 2026/2880,
-- Definition 10, with the extended evaluation constraints of §3.1).
--
-- The witness is (w, t): w ∈ A^ω (A is the base field F, embedded in K by
-- ι) and a trace t ∈ K^τ. Constraints are stated with linear forms
--   ℓ(w, t) = ⟨a, ι(w)⟩ + ⟨b, t⟩ + c,
-- which are exactly the queries of a linear commitment scheme:
--   * linear constraints ℓ(w, t) = v (the multilinear evaluation
--     constraints p̃(r) = ψ(t), since p̃(r) is linear in w; and, after
--     linearization, the trace constraints);
--   * multiplication constraints ℓ₁(w, t)·ℓ₂(w, t) = ℓ₃(w, t) (the trace
--     constraints of Compiler 1, total degree 2).
-- Constraints are "form = target" so that no subtraction is needed.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module SmallWood.SVCS {ℓ} (K : CommutativeRing 0ℓ ℓ) {A : Set} (ι : A → CommutativeRing.Carrier K) where


open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; replicate; zipWith)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
import Data.Vec.Relation.Unary.All as VAll
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Ring ring using (-‿distribʳ-*; -‿+-comm; -0#≈0#)

------------------------------------------------------------------------
-- Inner products.

dot : ∀ {n} → Vec Carrier n → Vec Carrier n → Carrier
dot [] [] = 0#
dot (a ∷ as) (x ∷ xs) = a * x + dot as xs

dot-zeros : ∀ {n} (x : Vec Carrier n) → dot (replicate n 0#) x ≈ 0#
dot-zeros [] = refl
dot-zeros (x ∷ xs) = trans (+-cong (zeroˡ x) (dot-zeros xs)) (+-identityˡ 0#)

dot-++ : ∀ {m n} (a : Vec Carrier m) (b : Vec Carrier n) x y → dot (a ++ b) (x ++ y) ≈ dot a x + dot b y
dot-++ [] b [] y = sym (+-identityˡ _)
dot-++ (a ∷ as) b (x ∷ xs) y = trans (+-cong refl (dot-++ as b xs y)) (sym (+-assoc _ _ _))

-- (p + q) + (r + s) = (p + r) + (q + s)
private
  medial : ∀ p q r s → (p + q) + (r + s) ≈ (p + r) + (q + s)
  medial p q r s = begin
    (p + q) + (r + s)  ≈⟨ +-assoc p q (r + s) ⟩
    p + (q + (r + s))  ≈⟨ +-cong refl (trans (sym (+-assoc q r s)) (trans (+-cong (+-comm q r) refl) (+-assoc r q s))) ⟩
    p + (r + (q + s))  ≈⟨ sym (+-assoc p r (q + s)) ⟩
    (p + r) + (q + s) ∎

dot-+ : ∀ {n} (a x y : Vec Carrier n) → dot a (zipWith _+_ x y) ≈ dot a x + dot a y
dot-+ [] [] [] = sym (+-identityˡ 0#)
dot-+ (a ∷ as) (x ∷ xs) (y ∷ ys) = trans (+-cong (distribˡ a x y) (dot-+ as xs ys)) (medial _ _ _ _)

dot-neg : ∀ {n} (a x : Vec Carrier n) → dot (map -_ a) x ≈ - dot a x
dot-neg [] [] = sym -0#≈0#
dot-neg (a ∷ as) (x ∷ xs) = trans (+-cong (sym (-‿distribˡ-* a x)) (dot-neg as xs)) (-‿+-comm _ _)
  where open import Algebra.Properties.Ring ring using (-‿distribˡ-*)

------------------------------------------------------------------------
-- Linear forms and instances.

module _ (ω τ : ℕ) where
  Witness : Set
  Witness = Vec A ω × Vec Carrier τ

  record Form : Set where
    constructor form
    field
      on-w : Vec Carrier ω
      on-t : Vec Carrier τ
      const : Carrier

  apply : Form → Witness → Carrier
  apply (form a b c) (w , t) = dot a (map ι w) + dot b t + c

  -- An instance with m multiplication constraints.
  record Instance (m : ℕ) : Set where
    field
      linear : List (Form × Carrier)
      mult : Vec (Form × Form × Form) m

  Satisfies : ∀ {m} → Instance m → Witness → Set ℓ
  Satisfies x z = All (λ fv → apply (proj₁ fv) z ≈ proj₂ fv) (Instance.linear x)
                × VAll.All (λ fs → apply (proj₁ fs) z * apply (proj₁ (proj₂ fs)) z ≈ apply (proj₂ (proj₂ fs)) z) (Instance.mult x)

  -- Only the linear constraints hold (the output of linearization).
  LinearHolds : ∀ {m} → Instance m → Witness → Set ℓ
  LinearHolds x z = All (λ fv → apply (proj₁ fv) z ≈ proj₂ fv) (Instance.linear x)
