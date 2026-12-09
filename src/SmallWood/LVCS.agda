{-# OPTIONS --safe --without-K #-}
-- The joint view of the SmallWood linear vector commitment (LVCS,
-- Feneuil–Rivain, ePrint 2025/1085, §4.1, Fig. 2, Theorem 4).
--
-- Row i of the witness W ∈ F^(n×s) is padded with a uniform mask
-- R_i ∈ F^h and interpolated on Ω ++ T: P_i = I_{Ω,T}(W_i, R_i). For a
-- public matrix C ∈ F^(m×n) the prover reveals the mask combinations
-- V̄ = C·R and the openings U = P(E) at h nodes E disjoint from Ω.
-- V̄ and U are correlated, so they cannot be sampled independently.
--
-- Simulator: sample U uniformly, interpolate Q_j = I_{Ω,E}(V_j, (C·U)_j)
-- from the public claims V = C·W, and output (Q(T), U).
--   * `reconstruction`: Q_j(T) = (C·R)_j, because Σᵢ C_ji·P_i takes the
--     same values on Ω ++ E (`Polynomial.Newton.recover`);
--   * `opening-injective`: R ↦ P(E) is injective (two rows with equal
--     values on Ω ++ E have equal coefficients), hence a bijection;
--   * `joint-law`: Σ_R g(C·R, P(E)) = Σ_U g(Q(T), U) for every test g.
-- No rank condition on C is needed. The simulator ignores W.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as N
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; _++_)
import Polynomial.Newton
import Polynomial.Vector
module SmallWood.LVCS {ℓf} (F : CommutativeRing 0ℓ ℓf) (FF : Finite (CommutativeRing.setoid F))
  {s h n m : ℕ} (Ω : Vec (CommutativeRing.Carrier F) s) (T E : Vec (CommutativeRing.Carrier F) h)
  (unitsT : Polynomial.Newton.Units F (Ω ++ T)) (unitsE : Polynomial.Newton.Units F (Ω ++ E))
  (W : Fin n → Fin s → CommutativeRing.Carrier F) (C : Fin m → Fin n → CommutativeRing.Carrier F)
  where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (splitAt; _↑ˡ_; _↑ʳ_)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.Vec.Base using ([]; _∷_; lookup; tabulate)
import Data.Vec.Properties as VecP
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.Newton F using (interpolate; at-nodes; recover)
open import Polynomial.Vector (CommutativeRing.semiring F) using (eval; eval-cong; _≈ᵖ_)
import Algebra.Properties.CommutativeMonoid.Sum as CMSum
import Algebra.Properties.Semiring.Sum as SSum
import SmallWood.MaskSpace
import Probability.Finite

open CommutativeRing F
open import Relation.Binary.Reasoning.Setoid setoid
private
  module FF = Finite FF
  module Σ+ = CMSum +-commutativeMonoid
  module Σ* = SSum semiring
  sum = Σ+.sum

------------------------------------------------------------------------
-- Rows, openings and the simulator.

-- Values on Ω ++ X: w on Ω, r on X.
table : (Fin s → Carrier) → (Fin h → Carrier) → Fin (s N.+ h) → Carrier
table w r k = [ w , r ]′ (splitAt s k)

row : Fin n → (Fin h → Carrier) → Vec Carrier (s N.+ h)
row i r = interpolate (Ω ++ T) unitsT (table (W i) r)

Masks = Fin n → Fin h → Carrier

opening : Masks → Masks
opening R i e = eval (row i (R i)) (lookup E e)

claims : Fin m → Fin s → Carrier
claims j k = sum (λ i → C j i * W i k)

combinations : Masks → Fin m → Fin h → Carrier
combinations R j t = sum (λ i → C j i * R i t)

simulate : Masks → Fin m → Fin h → Carrier
simulate U j t = eval (interpolate (Ω ++ E) unitsE (table (claims j) (λ e → sum (λ i → C j i * U i e)))) (lookup T t)

------------------------------------------------------------------------
-- Algebra.

private
  -- Σᵢ cᵢ·pᵢ as a coefficient vector.
  lincomb : ∀ {k} → (Fin n → Carrier) → (Fin n → Vec Carrier k) → Vec Carrier k
  lincomb c p = tabulate (λ l → sum (λ i → c i * lookup (p i) l))

  tails : ∀ {k} → (Fin n → Vec Carrier (suc k)) → Fin n → Vec Carrier k
  tails p i = Data.Vec.Base.tail (p i)

  eval-lincomb : ∀ {k} c (p : Fin n → Vec Carrier k) x → eval (lincomb c p) x ≈ sum (λ i → c i * eval (p i) x)
  eval-lincomb {zero} c p x = sym (trans (Σ+.sum-cong-≋ (λ i → *-cong refl (empty (p i)))) (trans (sym (Σ*.*-distribʳ-sum 0# c)) (zeroʳ _)))
    where
    empty : (v : Vec Carrier 0) → eval v x ≈ 0#
    empty [] = refl
  eval-lincomb {suc k} c p x = begin
    sum (λ i → c i * lookup (p i) Fin.zero) + x * eval (tabulate (λ l → sum (λ i → c i * lookup (p i) (Fin.suc l)))) x
      ≈⟨ +-cong refl (*-cong refl (eval-cong (tabulate (λ l → sum (λ i → c i * lookup (p i) (Fin.suc l)))) (lincomb c (tails p)) shift x)) ⟩
    sum (λ i → c i * lookup (p i) Fin.zero) + x * eval (lincomb c (tails p)) x
      ≈⟨ +-cong refl (*-cong refl (eval-lincomb c (tails p) x)) ⟩
    sum (λ i → c i * h₀ i) + x * sum (λ i → c i * eval (tails p i) x)
      ≈⟨ +-cong refl (Σ*.*-distribˡ-sum x (λ i → c i * eval (tails p i) x)) ⟩
    sum (λ i → c i * h₀ i) + sum (λ i → x * (c i * eval (tails p i) x))
      ≈⟨ sym (Σ+.∑-distrib-+ (λ i → c i * h₀ i) (λ i → x * (c i * eval (tails p i) x))) ⟩
    sum (λ i → c i * h₀ i + x * (c i * eval (tails p i) x))
      ≈⟨ Σ+.sum-cong-≋ (λ i → trans (+-cong refl (Mul.x∙yz≈y∙xz x (c i) _)) (sym (distribˡ (c i) _ _))) ⟩
    sum (λ i → c i * (h₀ i + x * eval (tails p i) x))
      ≈⟨ Σ+.sum-cong-≋ (λ i → *-cong refl (sym (head-tail (p i) x))) ⟩
    sum (λ i → c i * eval (p i) x) ∎
    where
    import Algebra.Properties.CommutativeSemigroup
    module Mul = Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup
    h₀ = λ i → lookup (p i) Fin.zero
    head-tail : (v : Vec Carrier (suc k)) (y : Carrier) → eval v y ≈ lookup v Fin.zero + y * eval (Data.Vec.Base.tail v) y
    head-tail (a ∷ v) y = refl
    lookup-tail : (v : Vec Carrier (suc k)) (l : Fin k) → lookup v (Fin.suc l) ≡ lookup (Data.Vec.Base.tail v) l
    lookup-tail (a ∷ v) l = P.refl
    shift : ∀ l → lookup (tabulate (λ l → sum (λ i → c i * lookup (p i) (Fin.suc l)))) l ≈ lookup (lincomb c (tails p)) l
    shift l = reflexive (P.trans (VecP.lookup∘tabulate _ l)
      (P.trans (Σ+.sum-cong-≗ (λ i → P.cong (c i *_) (lookup-tail (p i) l))) (P.sym (VecP.lookup∘tabulate _ l))))

  -- Interpolation respects pointwise equal tables (by uniqueness).
  interpolate-cong : ∀ {k} (rs : Vec Carrier k) units {y y′} → (∀ l → y l ≈ y′ l) →
    ∀ x → eval (interpolate rs units y) x ≈ eval (interpolate rs units y′) x
  interpolate-cong rs units {y} {y′} e = eval-cong (interpolate rs units y) (interpolate rs units y′) (recover rs units y (interpolate rs units y′)
    (λ l → trans (e l) (sym (at-nodes rs units y′ l))))

  -- A polynomial taking values w on Ω and u on X fits table w u on Ω ++ X.
  fits : ∀ (X : Vec Carrier h) w u (p : Vec Carrier (s N.+ h)) → (∀ a → w a ≈ eval p (lookup Ω a)) →
    (∀ e → u e ≈ eval p (lookup X e)) → ∀ k → table w u k ≈ eval p (lookup (Ω ++ X) k)
  fits X w u p on-Ω on-X k = trans (side (splitAt s k)) (reflexive (P.cong (eval p) (P.sym (VecP.lookup-splitAt s Ω X k))))
    where
    side : ∀ z → [ w , u ]′ z ≈ eval p ([ lookup Ω , lookup X ]′ z)
    side (inj₁ a) = on-Ω a
    side (inj₂ e) = on-X e

  -- Row i takes W_i on Ω and r on T.
  row-Ω : ∀ i r a → eval (row i r) (lookup Ω a) ≈ W i a
  row-Ω i r a = trans (reflexive (P.cong (eval (row i r)) (P.sym (VecP.lookup-++ˡ Ω T a))))
    (trans (at-nodes (Ω ++ T) unitsT (table (W i) r) (a ↑ˡ h)) (reflexive (P.cong [ W i , r ]′ (FinP.splitAt-↑ˡ s a h))))

  row-T : ∀ i r t → eval (row i r) (lookup T t) ≈ r t
  row-T i r t = trans (reflexive (P.cong (eval (row i r)) (P.sym (VecP.lookup-++ʳ Ω T t))))
    (trans (at-nodes (Ω ++ T) unitsT (table (W i) r) (s ↑ʳ t)) (reflexive (P.cong [ W i , r ]′ (FinP.splitAt-↑ʳ s h t))))

------------------------------------------------------------------------
-- The simulator reconstructs C·R from C·W and the openings.

reconstruction : ∀ R j t → simulate (opening R) j t ≈ combinations R j t
reconstruction R j t = begin
  simulate (opening R) j t                                 ≈⟨ eval-cong (interpolate (Ω ++ E) unitsE tbl) Q (recover (Ω ++ E) unitsE tbl Q values) (lookup T t) ⟩
  eval Q (lookup T t)                                      ≈⟨ eval-lincomb (C j) rows (lookup T t) ⟩
  sum (λ i → C j i * eval (rows i) (lookup T t))           ≈⟨ Σ+.sum-cong-≋ (λ i → *-cong refl (row-T i (R i) t)) ⟩
  combinations R j t ∎
  where
  rows = λ i → row i (R i)
  Q = lincomb (C j) rows
  tbl = table (claims j) (λ e → sum (λ i → C j i * opening R i e))
  values = fits E (claims j) (λ e → sum (λ i → C j i * opening R i e)) Q
    (λ a → trans (Σ+.sum-cong-≋ (λ i → *-cong refl (sym (row-Ω i (R i) a)))) (sym (eval-lincomb (C j) rows (lookup Ω a))))
    (λ e → sym (eval-lincomb (C j) rows (lookup E e)))

------------------------------------------------------------------------
-- R ↦ P(E) is a bijection, so the joint laws agree.

private
  module MS = SmallWood.MaskSpace F FF
  module Rows = Finite (MS.functions (MS.functions FF h) n)
  Rows-finite = MS.functions (MS.functions FF h) n
  _≋_ : Masks → Masks → Set ℓf
  R ≋ R′ = ∀ i t → R i t ≈ R′ i t

  opening-cong : ∀ {R R′} → R ≋ R′ → opening R ≋ opening R′
  opening-cong e i t = interpolate-cong (Ω ++ T) unitsT (λ k → table-cong k) (lookup E t)
    where
    table-cong : ∀ k → table (W i) _ k ≈ table (W i) _ k
    table-cong k with splitAt s k
    ... | inj₁ a = refl
    ... | inj₂ t′ = e i t′

opening-injective : ∀ {R R′} → opening R ≋ opening R′ → R ≋ R′
opening-injective {R} {R′} e i t = begin
  R i t                                ≈⟨ sym (row-T i (R i) t) ⟩
  eval (row i (R i)) (lookup T t)      ≈⟨ eval-cong (row i (R i)) (row i (R′ i)) (λ l → trans (sym (same i (R i) (λ _ → refl) l)) (same i (R′ i) (λ e′ → e i e′) l)) (lookup T t) ⟩
  eval (row i (R′ i)) (lookup T t)     ≈⟨ row-T i (R′ i) t ⟩
  R′ i t ∎
  where
  -- Both rows are the interpolant of (W_i, P_i(E)) on Ω ++ E.
  same : ∀ i r → (∀ e′ → opening R i e′ ≈ eval (row i r) (lookup E e′)) →
    interpolate (Ω ++ E) unitsE (table (W i) (opening R i)) ≈ᵖ row i r
  same i r on-E = recover (Ω ++ E) unitsE (table (W i) (opening R i)) (row i r) (fits E (W i) (opening R i) (row i r) (λ a → sym (row-Ω i r a)) on-E)

private
  module O = Probability.Finite.Map Rows-finite Rows-finite opening
  module OI = O.Injective (λ e → opening-cong e) opening-injective

-- Σ_R g(C·R, P(E)) = Σ_U g(Q(T), U): the simulator has the real joint law.
joint-law : ∀ (g : (Fin m → Fin h → Carrier) → Masks → ℕ) →
  (∀ {a a′ b b′} → (∀ j t → a j t ≈ a′ j t) → b ≋ b′ → g a b ≡ g a′ b′) →
  Rows.sum (λ R → g (combinations R) (opening R)) ≡ Rows.sum (λ U → g (simulate U) U)
joint-law g resp = P.trans (Rows.sum-cong (λ R → resp (λ j t → sym (reconstruction R j t)) (λ _ _ → refl)))
  (OI.preserves P.refl (λ U → g (simulate U) U) (λ e → resp (λ j t → simulate-cong e j t) e))
  where
  simulate-cong : ∀ {U U′} → U ≋ U′ → ∀ j t → simulate U j t ≈ simulate U′ j t
  simulate-cong e j t = interpolate-cong (Ω ++ E) unitsE (λ k → cong-table k) (lookup T t)
    where
    cong-table : ∀ k → table (claims j) _ k ≈ table (claims j) _ k
    cong-table k with splitAt s k
    ... | inj₁ a = refl
    ... | inj₂ e′ = Σ+.sum-cong-≋ (λ i → *-cong refl (e i e′))
