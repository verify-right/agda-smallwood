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
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Relation.Unary.All using (All)
import Data.Vec.Relation.Unary.All as VAll
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

open CommutativeRing K
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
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

-- Linearity in the coefficient vector.
dot-+ˡ : ∀ {n} (a b x : Vec Carrier n) → dot (zipWith _+_ a b) x ≈ dot a x + dot b x
dot-+ˡ [] [] [] = sym (+-identityˡ 0#)
dot-+ˡ (a ∷ as) (b ∷ bs) (x ∷ xs) = trans (+-cong (distribʳ x a b) (dot-+ˡ as bs xs)) (medial _ _ _ _)

dot-scale : ∀ {n} k (a x : Vec Carrier n) → dot (map (k *_) a) x ≈ k * dot a x
dot-scale k [] [] = sym (zeroʳ k)
dot-scale k (a ∷ as) (x ∷ xs) = trans (+-cong (*-assoc k a x) (dot-scale k as xs)) (sym (distribˡ k _ _))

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
  -- The linear forms are a K-module; `apply` is linear in the form.
  zero-form : Form
  zero-form = form (replicate ω 0#) (replicate τ 0#) 0#

  _⊞_ : Form → Form → Form
  form a b c ⊞ form a′ b′ c′ = form (zipWith _+_ a a′) (zipWith _+_ b b′) (c + c′)

  _⊡_ : Carrier → Form → Form
  k ⊡ form a b c = form (map (k *_) a) (map (k *_) b) (k * c)

  -- Σᵢ cᵢ·fᵢ.
  combine : ∀ {n} → (Fin n → Carrier) → (Fin n → Form) → Form
  combine {zero} c f = zero-form
  combine {suc n} c f = (c F.zero ⊡ f F.zero) ⊞ combine (λ i → c (F.suc i)) (λ i → f (F.suc i))

  apply-zero : ∀ z → apply zero-form z ≈ 0#
  apply-zero (w , t) = trans (+-cong (trans (+-cong (dot-zeros (map ι w)) (dot-zeros t)) (+-identityˡ 0#)) refl) (+-identityˡ 0#)

  apply-⊞ : ∀ f g z → apply (f ⊞ g) z ≈ apply f z + apply g z
  apply-⊞ (form a b c) (form a′ b′ c′) (w , t) = begin
    (dot (zipWith _+_ a a′) W + dot (zipWith _+_ b b′) t) + (c + c′)
      ≈⟨ +-cong (+-cong (dot-+ˡ a a′ W) (dot-+ˡ b b′ t)) refl ⟩
    ((dot a W + dot a′ W) + (dot b t + dot b′ t)) + (c + c′)
      ≈⟨ +-cong (medial _ _ _ _) refl ⟩
    ((dot a W + dot b t) + (dot a′ W + dot b′ t)) + (c + c′)
      ≈⟨ medial _ _ _ _ ⟩
    ((dot a W + dot b t) + c) + ((dot a′ W + dot b′ t) + c′) ∎
    where W = map ι w

  apply-⊡ : ∀ k f z → apply (k ⊡ f) z ≈ k * apply f z
  apply-⊡ k (form a b c) (w , t) = begin
    (dot (map (k *_) a) W + dot (map (k *_) b) t) + k * c
      ≈⟨ +-cong (+-cong (dot-scale k a W) (dot-scale k b t)) refl ⟩
    (k * dot a W + k * dot b t) + k * c   ≈⟨ +-cong (sym (distribˡ k _ _)) refl ⟩
    k * (dot a W + dot b t) + k * c       ≈⟨ sym (distribˡ k _ _) ⟩
    k * ((dot a W + dot b t) + c) ∎
    where W = map ι w

  apply-combine : ∀ {n} (c : Fin n → Carrier) f z → apply (combine c f) z ≈ sum (λ i → c i * apply (f i) z)
  apply-combine {zero} c f z = apply-zero z
  apply-combine {suc n} c f z = trans (apply-⊞ (c F.zero ⊡ f F.zero) (combine (λ i → c (F.suc i)) (λ i → f (F.suc i))) z) (+-cong (apply-⊡ (c F.zero) (f F.zero) z) (apply-combine (λ i → c (F.suc i)) (λ i → f (F.suc i)) z))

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
