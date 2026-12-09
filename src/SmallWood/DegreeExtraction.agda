{-# OPTIONS --safe --without-K #-}
-- Deterministic core of DECS degree extraction (ePrint 2026/2880,
-- Appendix D.1; Feneuil–Rivain, ePrint 2025/1085, Theorem 1).
--
-- Fix distinct evaluation points 𝔼[0..N) and a table y : Fin N → K (one
-- committed column, as recovered from the hash log). For an injective
-- index vector T of length d + 2, top_T(y) is the top coefficient of the
-- interpolant of y on the points 𝔼[T] (`SmallWood.DegreeTest.Top`).
--   * `top-zero-fits`: top_T(y) = 0 iff y agrees with some polynomial of
--     degree ≤ d on T. The condition does not depend on the order of T.
--   * `anchor-fits`: let A be d + 1 distinct indices and x an index. If
--     top_T(y) = 0 for some T containing A and x, then the interpolant
--     I_A(y) of y on A takes the value y(x) at 𝔼[x].
-- So if every (d + 2)-subset of an index set S that contains A has top 0,
-- the degree-≤ d polynomial I_A(y) fits y on all of S. The probabilistic
-- part (a nonzero top survives the η challenge rows with probability
-- |K|^(−η)) is `SmallWood.DegreeRowsUniform.pass-bound`.
-- Assumptions: K a commutative ring; the points are pairwise apart
-- (differences invertible).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (Σ)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module SmallWood.DegreeExtraction {ℓ} (K : CommutativeRing 0ℓ ℓ)
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  {N : ℕ} (𝔼 : Vec (CommutativeRing.Carrier K) N)
  (apart : let open CommutativeRing K in ∀ i j → ¬ i ≡ j →
    Σ Carrier (λ u → (Data.Vec.Base.lookup 𝔼 i - Data.Vec.Base.lookup 𝔼 j) * u ≈ 1#))
  (d : ℕ) where

open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using ([]; _∷_; lookup; map)
import Data.Vec.Properties as VecP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using ()

open CommutativeRing K hiding (zero)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.Newton K using (Units; interpolate; at-nodes; recover)
open import Polynomial.Vector semiring using (eval; eval-cong)
open import SmallWood.DegreeTest K no-zero-divisors using (module Top; fits-of-top)

-- Index vectors without repetition.
Injective : ∀ {m} → Vec (Fin N) m → Set
Injective T = ∀ i i′ → lookup T i ≡ lookup T i′ → i ≡ i′

nodes : ∀ {m} → Vec (Fin N) m → Vec Carrier m
nodes T = map (lookup 𝔼) T

nodes-units : ∀ {m} (T : Vec (Fin N) m) → Injective T → Units (nodes T)
nodes-units [] inj = _
nodes-units (j ∷ T) inj = gaps , nodes-units T (λ i i′ e → Data.Fin.Properties.suc-injective (inj (suc i) (suc i′) e))
  where
  import Data.Fin.Properties
  gaps : ∀ i → Σ Carrier (λ u → (lookup (nodes T) i - lookup 𝔼 j) * u ≈ 1#)
  gaps i with apart (lookup T i) j (λ e → zero≢suc (inj (suc i) zero e))
    where
    zero≢suc : ∀ {m} {i : Fin m} → ¬ suc i ≡ zero
    zero≢suc ()
  ... | u , inv = u , trans (*-cong (-‿cong-left (reflexive (VecP.lookup-map i (lookup 𝔼) T))) refl) inv
    where
    -‿cong-left : ∀ {a b c} → a ≈ b → a - c ≈ b - c
    -‿cong-left e = +-cong e refl

-- y agrees with p on the points of T.
Fits : ∀ {m} (y : Fin N → Carrier) → Vec (Fin N) m → Vec Carrier (suc d) → Set ℓ
Fits y T p = ∀ i → y (lookup T i) ≈ eval p (lookup 𝔼 (lookup T i))

module _ (T : Vec (Fin N) (suc (suc d))) (inj : Injective T) where
  private
    units = nodes-units T inj

  -- top_T(y).
  top : (Fin N → Carrier) → Carrier
  top y = Top.top (nodes T) units (λ i → y (lookup T i))

  private
    at : ∀ i → lookup (nodes T) i ≡ lookup 𝔼 (lookup T i)
    at i = VecP.lookup-map i (lookup 𝔼) T

  top-zero-fits : ∀ y → top y ≈ 0# → Σ (Vec Carrier (suc d)) (Fits y T)
  top-zero-fits y z with fits-of-top (nodes T) units (λ i → y (lookup T i)) z
  ... | p , fits = p , λ i → trans (fits i) (reflexive (P.cong (eval p) (at i)))

  fits-top-zero : ∀ y p → Fits y T p → top y ≈ 0#
  fits-top-zero y p fits = Top.top-low (nodes T) units (λ i → y (lookup T i)) p
    (λ i → trans (fits i) (reflexive (P.cong (eval p) (P.sym (at i)))))

-- Anchor interpolation.
module Anchor (A : Vec (Fin N) (suc d)) (injA : Injective A) where
  -- I_A(y).
  I : (Fin N → Carrier) → Vec Carrier (suc d)
  I y = interpolate (nodes A) (nodes-units A injA) (λ i → y (lookup A i))

  -- I_A(y) fits y on A.
  fits-anchor : ∀ y → Fits y A (I y)
  fits-anchor y i = sym (trans (reflexive (P.cong (eval (I y)) (P.sym (VecP.lookup-map i (lookup 𝔼) A))))
    (at-nodes (nodes A) (nodes-units A injA) (λ i → y (lookup A i)) i))

  -- A degree-≤ d fit on A is I_A(y).
  unique : ∀ y p → Fits y A p → ∀ x → eval (I y) x ≈ eval p x
  unique y p fits = eval-cong (I y) p (recover (nodes A) (nodes-units A injA) (λ i → y (lookup A i)) p
    (λ i → trans (fits i) (reflexive (P.cong (eval p) (P.sym (VecP.lookup-map i (lookup 𝔼) A))))))

  -- If T contains A and x and top_T(y) = 0, then I_A(y) fits y at x.
  anchor-fits : ∀ (T : Vec (Fin N) (suc (suc d))) (inj : Injective T) →
    (∀ i → Σ (Fin (suc (suc d))) (λ l → lookup T l ≡ lookup A i)) →
    ∀ x → Σ (Fin (suc (suc d))) (λ l → lookup T l ≡ x) →
    ∀ y → top T inj y ≈ 0# → eval (I y) (lookup 𝔼 x) ≈ y x
  anchor-fits T inj covers x (lx , ex) y z with top-zero-fits T inj y z
  ... | p , fits = begin
    eval (I y) (lookup 𝔼 x)   ≈⟨ unique y p on-A (lookup 𝔼 x) ⟩
    eval p (lookup 𝔼 x)       ≈⟨ sym (at-index lx ex) ⟩
    y x ∎
    where
    at-index : ∀ l {j} → lookup T l ≡ j → y j ≈ eval p (lookup 𝔼 j)
    at-index l P.refl = fits l
    on-A : Fits y A p
    on-A i = at-index (proj₁ (covers i)) (proj₂ (covers i))
