{-# OPTIONS --safe --without-K #-}
-- A masked multilinear evaluation over F = K = F₅ (η = 1).
--
-- ℓ = 2 variables, k = 2 masks at the Boolean positions (1,1) and (0,1),
-- evaluation point r = (2, 3). The columns are χ_{(1,1)}(r) = 2·3 = 1 and
-- χ_{(0,1)}(r) = (1 − 2)·3 = 2, so the masking map is
-- L(m) = m₀ + 2m₁ : F₅² → F₅. The basis {1} is spanned by the first column
-- (A = (1, 0)). Hence each value of K has |F|^(k−η) = 5 preimages, and the
-- masked evaluation takes every value equally often, whatever the witness.
module SmallWood.Examples.Hiding where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite; same-does)
open import SmallWood.Examples.F5 using (K; residues)
open CommutativeRing K using (Carrier; _≈_; _+_; _*_; sym; trans; +-identityʳ; *-identityʳ)
open import Polynomial.Multilinear K using (Table; mle; χ)
import SmallWood.Hiding K K residues residues (λ a → a) (λ e → e) (λ _ _ → refl) (λ _ _ → refl) as Hiding

positions : Fin 2 → Vec Bool 2
positions zero = true ∷ true ∷ []
positions (suc zero) = false ∷ true ∷ []

point : Vec ℕ 2
point = 2 ∷ 3 ∷ []

open Hiding using (Basis; Independent)
open Hiding.Evaluation positions point

columns : (χ (positions zero) point ≈ 1) × (χ (positions (suc zero)) point ≈ 2)
columns = refl , refl

-- y·1 + 0 = y.
right-unit : ∀ y → y * 1 + 0 ≈ y
right-unit y = trans {i = y * 1 + 0} {j = y * 1} {k = y} (+-identityʳ (y * 1)) (*-identityʳ y)

basis : Basis 1
basis = record
  { e = λ _ → 1
  ; coord = λ y _ → y
  ; expand = λ y → sym {x = y * 1 + 0} {y = y} (right-unit y) }

spans : Spans basis
spans = record { A = λ _ → λ { zero → 1 ; (suc zero) → 0 } ; span = λ _ → refl }

independent : Independent basis
independent = record
  { coord-cong = λ e _ → e
  ; unique = λ a → λ { zero → right-unit (a zero) } }

open Hidden basis spans
open Sizes basis spans independent

-- |ker L| = 5 = 5^(2−1), computed and proved.
kernel : Fibres.fibre 0 ≡ 5
kernel = refl

kernel-proved : Fibres.fibre 0 Data.Nat.Base.* 5 ≡ 25
kernel-proved = fibre-size
  where import Data.Nat.Base

needed : 1 ≤ 2
needed = masks-needed (s≤s (s≤s z≤n))

-- Two witness tables on the unmasked positions (0,0) and (1,0).
witness₁ witness₂ : Table 2
witness₁ (false ∷ false ∷ []) = 4
witness₁ (true ∷ false ∷ []) = 1
witness₁ _ = 0
witness₂ (false ∷ false ∷ []) = 0
witness₂ (true ∷ false ∷ []) = 3
witness₂ _ = 0

-- How many masks make the evaluation equal to 3.
hits : Carrier → ℕ
hits y = if does (Finite._≟_ residues y 3) then 1 else 0

hits-respects : Finite.Respects residues hits
hits-respects {x} {y} e = cong (λ b → if b then 1 else 0)
  (same-does (λ h → trans {i = y} {j = x} {k = 3} (sym {x = x} {y = y} e) h) (λ h → trans {i = x} {j = y} {k = 3} e h) (Finite._≟_ residues x 3) (Finite._≟_ residues y 3))

counted : (Finite.sum finite (λ m → hits (mle (masked witness₁ m) point)) ≡ 5) ×
          (Finite.sum finite (λ m → hits (mle (masked witness₂ m) point)) ≡ 5)
counted = refl , refl

same-law : Finite.sum finite (λ m → hits (mle (masked witness₁ m) point)) ≡
           Finite.sum finite (λ m → hits (mle (masked witness₂ m) point))
same-law = witness-independent witness₁ witness₂ hits (λ {x} {y} → hits-respects {x} {y})
