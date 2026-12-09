{-# OPTIONS --safe --without-K #-}
-- Soundness of the SmallWood-LCS prove stage relative to extracted
-- polynomials (ePrint 2026/2880, Fig. 8; the algebraic part of Theorem 4).
--
-- Extraction interface (`Extraction`): a map `ext` from DECS commitments
-- to data (P, M) ∈ K[X]_{≤dP}^n × K[X]_{≤dQ}, and binding: every opening
-- that passes the DECS check carries the evaluations of ext(com). The
-- degree bounds are part of the type of the extracted data. The extracted
-- witness is W_ext[r][j] = P_r(Ω_j) (`witness`). How the DECS achieves this
-- (Merkle binding, the degree test, the hash-failure event) is the DECS
-- part of Theorem 4 and is not proved here.
--
-- Challenges: γ uniform on K^m (m = number of constraints), E uniform
-- among the h-subsets of the N points S (`law`).
--
-- `lcs-sound`: if W_ext violates the statement, every prover is accepted
-- with probability at most
--   ε_P = 1/|K| + C(dQ, h)/C(N, h).
-- Proof, through `Statistical.sound-⊕`:
--   * γ stage (`batch-bound`): the batched discrepancy
--     Σ_Ω M + Σᵢ γᵢ(⟨Aᵢ, W_ext⟩ − bᵢ) is an affine form in γ with a
--     nonzero, hence invertible, coefficient; it vanishes for exactly a
--     1/|K| fraction of γ (`Batching.Merge.affine-cancel-count`).
--   * E stage (`open-bound`): if it does not vanish, the honest
--     Q* = M + Σᵢ γᵢ⟨Aᵢ, P⟩ has Σ_Ω Q* ≠ Σᵢ γᵢbᵢ (`LCS.sum-identity-at`), so
--     a Q passing the sum check differs from Q*; D = Q − Q* is a nonzero
--     polynomial of degree ≤ dQ. Accepted openings force D(e) = 0 at every
--     opened e (binding, `LCS.batched-eval`), which happens with
--     probability at most C(dQ, h)/C(N, h) (`MultipointRBR`).
-- Assumptions: K is a finite field (`inverse`), the points S are distinct.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Sum.Base using (_⊎_)
open import Data.Vec.Base using (Vec; _++_)
open import Data.Product.Base using (Σ)
open import Data.Fin.Base using (Fin)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
import Polynomial.Newton
module SmallWood.LCSSoundness {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (inverse : let open CommutativeRing K in ∀ x → ¬ x ≈ 0# → Σ Carrier (λ u → x * u ≈ 1#))
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω)
  {N : ℕ} (S : Fin N → CommutativeRing.Carrier K) where

import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
import Data.Fin.Base as F
open import Data.Vec.Base using ([]; _∷_; lookup; tabulate; fromList)
import Data.Vec.Properties as VecP
open import Data.List.Base as List using (List; length)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any as Any using (Any)
import Data.List.Relation.Unary.Any.Properties as AnyP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as QP
open import Probability.Rational using (Pr; weights; uniform; indicator; ofℕ; ofℕ-nonneg)
import Probability.FixedWeight as FW
open import Probability.IncidenceSelection using (count-mono)
open import Probability.Finite using (vectors; vectors-size)
open import SmallWood.Interaction
open import SmallWood.Commitment using (Scheme)
open import SmallWood.Probability using (Law; expect)
open import SmallWood.Statistical using (sound-⊕; E-const)
import Probability.Rational
open import SmallWood.Transition using (listSampler; keep; count-keep; length-keep; inv; inv-scale; uniform-list-bound)
open import SmallWood.LCS K (Finite._≟_ FK) n s₀ s′ Ω Ω′ units units-Ω
open import SmallWood.RankOne K using (inner)
open import Polynomial.Dense K using (Poly; eval; addP; scale)
open import Polynomial.DenseLaws K using (add-eval; scale-eval)
open import Polynomial.Roots K using (Distinct; Zero; zero-evaluates)
import SmallWood.Batching K FK as Batching
import SmallWood.MultipointCheck K FK no-zero-divisors as MC
import SmallWood.MultipointRBR K FK no-zero-divisors as MR

open CommutativeRing K
open Finite FK using (_≟_; elements)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -1*x≈-x)

------------------------------------------------------------------------
-- Subsets as index lists.

-- The indices i with v i = true, in increasing order.
support : ∀ {k} → FW.Vector k → List (Fin k)
support {N.zero} v = List.[]
support {suc k} v = if v F.zero then F.zero List.∷ rest else rest
  where rest = List.map F.suc (support (λ i → v (F.suc i)))

-- If A holds on the support of v, then v ∧ A has the weight of v.
common-support : ∀ {k} (A v : FW.Vector k) → All (λ i → A i ≡ true) (support v) → FW.common A v ≡ FW.weight v
common-support {N.zero} A v _ = P.refl
common-support {suc k} A v h with v F.zero
... | true with h
...   | a All.∷ rest rewrite a =
  P.cong suc (common-support (λ i → A (F.suc i)) (λ i → v (F.suc i)) (AllP.map⁻ rest))
common-support {suc k} A v h | false rewrite BP.∧-zeroʳ (A F.zero) =
  common-support (λ i → A (F.suc i)) (λ i → v (F.suc i)) (AllP.map⁻ h)

------------------------------------------------------------------------
-- Pointwise lemmas on K.

private
  sub-≈ : ∀ {a b} → a ≈ b → a - b ≈ 0#
  sub-≈ {a} {b} e = trans (+-cong e refl) (-‿inverseʳ b)

  -- (a − b) + b = a and (a + b) − b = a.
  cancel : ∀ a b → (a - b) + b ≈ a
  cancel a b = trans (+-assoc a (- b) b) (trans (+-cong refl (-‿inverseˡ b)) (+-identityʳ a))

  cancel′ : ∀ a b → (a + b) - b ≈ a
  cancel′ a b = trans (+-assoc a b (- b)) (trans (+-cong refl (-‿inverseʳ b)) (+-identityʳ a))

  sub-zero : ∀ {a b} → a - b ≈ 0# → a ≈ b
  sub-zero {a} {b} z = trans (sym (cancel a b)) (trans (+-cong z refl) (+-identityˡ b))

  true-of : ∀ {p} {Y : Set p} (d : Dec Y) → Y → does d ≡ true
  true-of (yes _) _ = P.refl
  true-of (no ¬y) y = ⊥-elim (¬y y)

  ≉-sub : ∀ {a b} → ¬ a ≈ b → ¬ a - b ≈ 0#
  ≉-sub ne z = ne (sub-zero z)

  -- Σ γᵢ(aᵢ − bᵢ) = Σ γᵢaᵢ − Σ γᵢbᵢ.
  sum-sub : ∀ {m} (γ a b : Fin m → Carrier) →
    sum (λ i → γ i * (a i - b i)) ≈ sum (λ i → γ i * a i) - sum (λ i → γ i * b i)
  sum-sub {N.zero} γ a b = sym (trans (+-cong refl (-0#≈0#′)) (+-identityʳ 0#))
    where -0#≈0#′ = Algebra.Properties.Ring.-0#≈0# ring
            where import Algebra.Properties.Ring
  sum-sub {suc m} γ a b = trans (+-cong (trans (distribˡ (γ F.zero) _ _) (+-cong refl (sym (-‿distribʳ-*′ (γ F.zero) (b F.zero)))))
      (sum-sub (λ i → γ (F.suc i)) (λ i → a (F.suc i)) (λ i → b (F.suc i))))
    (medial-sub _ _ _ _)
    where
    -‿distribʳ-*′ = Algebra.Properties.Ring.-‿distribʳ-* ring
      where import Algebra.Properties.Ring
    medial-sub : ∀ x y u v → (x + - y) + (u - v) ≈ (x + u) - (y + v)
    medial-sub x y u v = begin
      (x + - y) + (u + - v)   ≈⟨ medial x (- y) u (- v) ⟩
      (x + u) + (- y + - v)   ≈⟨ +-cong refl (-‿+-comm y v) ⟩
      (x + u) - (y + v) ∎
      where
      open import Relation.Binary.Reasoning.Setoid setoid
      open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (medial)
      open import Algebra.Properties.Ring ring using (-‿+-comm)

  ∧-true : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
  ∧-true {true} {true} _ = P.refl , P.refl

  T→≡ : ∀ {b} → Data.Bool.Base.T b → b ≡ true
  T→≡ {true} _ = P.refl

  ≡→T : ∀ {b} → b ≡ true → Data.Bool.Base.T b
  ≡→T P.refl = _

  holds : ∀ {a b} (d : Dec (a ≈ b)) → does d ≡ true → a ≈ b
  holds (yes p) _ = p

  ind-nn : ∀ b → 0ℚ ≤ indicator b
  ind-nn true = QP.nonNegative⁻¹ 1ℚ
  ind-nn false = QP.≤-refl

  lookup-fromList : ∀ {A : Set} (xs : List A) i → lookup (fromList xs) i ≡ List.lookup xs i
  lookup-fromList (x List.∷ xs) F.zero = P.refl
  lookup-fromList (x List.∷ xs) (F.suc i) = lookup-fromList xs i

  total-map : ∀ {A B : Set} (g : B → ℕ) (f : A → B) xs → FW.total g (List.map f xs) ≡ FW.total (λ x → g (f x)) xs
  total-map g f List.[] = P.refl
  total-map g f (x List.∷ xs) = P.cong (g (f x) N.+_) (total-map g f xs)

-- |K| ≥ 1, since 0# ∈ K.
size-suc : Σ ℕ (λ q → Finite.size FK ≡ suc q)
size-suc with elements | Finite.once FK 0#
... | List.[] | ()
... | x List.∷ xs | _ = length xs , P.refl

private
  q′ = proj₁ size-suc

-- 1/|K|.
ε-batch : ℚ
ε-batch = inv q′

-- The batching step: if eⱼ ≠ 0, then for γ uniform on K^m the affine form
-- c₀ + Σₖ γₖeₖ vanishes with probability exactly 1/|K|; here, at most.
batch-bound : ∀ m (err : Fin m → Carrier) c₀ j → ¬ err j ≈ 0# → ∀ g gs → g List.∷ gs ≡ Finite.elements (vectors FK m) →
  Pr (weights (uniform (length gs))) (λ i → does ((c₀ + sum (λ k → lookup (List.lookup (g List.∷ gs) i) k * err k)) ≟ 0#)) ≤ ε-batch
batch-bound (suc m′) err c₀ j ne g gs listing =
  P.subst (Pr (weights (uniform (length gs))) (λ i → good (List.lookup (g List.∷ gs) i)) ≤_) (inv-scale (length gs) q′ (Finite.size FK ^ m′) len)
    (uniform-list-bound good g gs (NP.≤-reflexive cnt))
  where
  open Data.Nat.Base using (_^_)
  u = proj₁ (inverse (err j) ne)
  module B = Batching.Merge err j u (proj₂ (inverse (err j) ne))
  good : Vec Carrier (suc m′) → Bool
  good γ = does ((c₀ + sum (λ k → lookup γ k * err k)) ≟ 0#)
  Vs = Finite.elements (vectors FK (suc m′))
  -- #{γ : good γ}·|K| = |K|^m.
  scaled : FW.count good Vs N.* Finite.size FK ≡ Finite.size FK ^ suc m′
  scaled = P.trans (P.cong (N._* Finite.size FK) (P.trans (FW.count-total good Vs) (P.sym (total-map (λ γ → B.zero-test (c₀ + B.L γ)) lookup Vs))))
    (B.affine-cancel-count c₀)
  size≡ : Finite.size FK ≡ suc q′
  size≡ = proj₂ size-suc
  cnt : FW.count good (g List.∷ gs) ≡ Finite.size FK ^ m′
  cnt = NP.*-cancelʳ-≡ _ _ (suc q′) (P.subst (λ q → FW.count good (g List.∷ gs) N.* q ≡ Finite.size FK ^ m′ N.* q) size≡
    (P.trans (P.cong (λ L → FW.count good L N.* Finite.size FK) listing) (P.trans scaled (NP.*-comm (Finite.size FK) _))))
  len : suc (length gs) ≡ suc q′ N.* Finite.size FK ^ m′
  len = P.trans (P.cong length listing) (P.trans (vectors-size FK (suc m′)) (P.cong (N._* Finite.size FK ^ m′) size≡))

------------------------------------------------------------------------
-- The protocol and its challenge law.

-- K^m listed as g ∷ gs; the list is nonempty since |K|^m ≥ 1.
γ-listing : ∀ m → Σ (Vec Carrier m) (λ g → Σ (List (Vec Carrier m)) (λ gs → g List.∷ gs ≡ Finite.elements (vectors FK m)))
γ-listing m = uncons (Finite.elements (vectors FK m))
  (P.subst (0 N.<_) (P.sym (P.trans (vectors-size FK m) (P.cong (N._^ m) (proj₂ size-suc)))) (NP.m^n>0 (suc q′) m))
  where
  uncons : ∀ {A : Set} (xs : List A) → 0 N.< length xs → Σ A (λ g → Σ (List A) (λ gs → g List.∷ gs ≡ xs))
  uncons (x List.∷ xs) _ = x , xs , P.refl

witness : DecsData → Matrix s
witness (Ps , M) = tabulate (λ r → tabulate (λ j → eval (lookup Ps r) (lookup Ω j)))

module _ (distinct : Distinct (List.tabulate S)) (h : ℕ)
  {RandD : Set} (decs : Scheme DecsData RandD (Fin N) Evaluations)
  (decs-meaning : ∀ d e → Scheme.answer decs d e ≡ evaluations d (S e))
  -- A listing of the h-subsets of S.
  (e : List (Fin N)) (es : List (List (Fin N)))
  (E-listing : e List.∷ es ≡ List.map support (keep (MR.size-h h) (FW.vectors N))) where

  private
    module D = Scheme decs
    module PR = Protocol S decs decs-meaning

  law : ∀ y → Law (PR.spec y)
  law (cs , c) = listSampler (proj₁ (γ-listing (length cs))) (proj₁ (proj₂ (γ-listing (length cs)))) ,
    λ γ Q → listSampler e es , λ E os → tt

  -- C(dQ, h)/C(N, h), with C(N, h) = |es| + 1 (`subsets`).
  ε-open : ℚ
  ε-open = inv (length es) ℚ.* ofℕ (FW.choose dQ h)

  0≤ε-open : 0ℚ ≤ ε-open
  0≤ε-open = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (inv (length es)) {{inv-nn}} (ofℕ (FW.choose dQ h)) {{ℚ.nonNegative (ofℕ-nonneg (FW.choose dQ h))}}}}
    where
    inv-nn = QP.pos⇒nonNeg (inv (length es)) {{QP.1/pos⇒pos (ofℕ (suc (length es))) {{Probability.Rational.ofℕ-suc-positive (length es)}}}}

  subsets : suc (length es) ≡ FW.choose N h
  subsets = P.trans (P.cong length E-listing) (P.trans (ListP.length-map support (keep (MR.size-h h) (FW.vectors N)))
    (P.trans (length-keep (MR.size-h h) (FW.vectors N)) (FW.fixed-weight-count N h)))
    where import Data.List.Properties as ListP

  -- Extraction interface: binding of DECS openings to ext(com).
  record Extraction : Set (Level.suc 0ℓ Level.⊔ ℓ) where
    field
      ext : D.Com → DecsData
      binding : ∀ c e a π → D.check c e a π ≡ true →
        (∀ r → lookup (proj₁ a) r ≈ eval (lookup (proj₁ (ext c)) r) (S e)) × (proj₂ a ≈ eval (proj₂ (ext c)) (S e))

  private
    -- D(sᵢ) = 0, as a Boolean.
    root : ∀ {d} → Poly d → Fin N → Bool
    root D i = does (eval D (S i) ≟ 0#)

    all-true : ∀ {A : Set} (p : A → Bool) xs → List.all p xs ≡ true → All (λ x → p x ≡ true) xs
    all-true p List.[] _ = All.[]
    all-true p (x List.∷ xs) t = proj₁ (∧-true t) All.∷ all-true p xs (proj₂ (∧-true t))

  -- The opening step: for a nonzero D of degree ≤ dQ and E uniform among
  -- the h-subsets, Pr[D vanishes on E] ≤ C(dQ, h)/C(N, h).
  open-bound : (D : Poly dQ) → ¬ Zero D →
    Pr (weights (uniform (length es))) (λ i → List.all (root D) (List.lookup (e List.∷ es) i)) ≤ ε-open
  open-bound D nz = uniform-list-bound (List.all (root D)) e es count
    where
    open MC.Check D nz S distinct using (Pass; passing-bound)
    sz = MR.size-h h
    pass : ∀ v → sz v ∧ List.all (root D) (support v) ≡ true → Pass h v ≡ true
    pass v t = P.cong₂ _∧_ (T→≡ (NP.≡⇒≡ᵇ _ _ (P.trans w (P.sym (NP.+-identityʳ h))))) (T→≡ (NP.≡⇒≡ᵇ _ _ (P.trans c w)))
      where
      w = NP.≡ᵇ⇒≡ _ _ (≡→T (proj₁ (∧-true t)))
      c = common-support (root D) v (all-true (root D) (support v) (proj₂ (∧-true t)))
    count : FW.count (List.all (root D)) (e List.∷ es) N.≤ FW.choose dQ h
    count = P.subst (λ L → FW.count (List.all (root D)) L N.≤ FW.choose dQ h) (P.sym E-listing)
      (P.subst (N._≤ FW.choose dQ h) (P.sym (FW.count-map (List.all (root D)) support (keep sz (FW.vectors N))))
        (P.subst (N._≤ FW.choose dQ h) (P.sym (count-keep sz (λ v → List.all (root D) (support v)) (FW.vectors N)))
          (NP.≤-trans (count-mono _ (Pass h) (FW.vectors N) pass) (passing-bound h))))

  ------------------------------------------------------------------------
  -- Soundness relative to an extraction.

  module Sound (X : Extraction) where
    open Extraction X

    module _ (cs : Stmt) (c : D.Com) where
      private
        m = length cs
        Ps = proj₁ (ext c)
        M = proj₂ (ext c)
        W = witness (ext c)
        A : Fin m → Matrix s
        A i = proj₁ (lookup (fromList cs) i)
        b : Fin m → Carrier
        b i = proj₂ (lookup (fromList cs) i)
        err : Fin m → Carrier
        err i = inner (A i) W - b i
        c₀ = onΩ (eval M)
        target : Vec Carrier m → Carrier
        target γ = sum (λ i → lookup γ i * b i)
        disc : Vec Carrier m → Carrier
        disc γ = c₀ + sum (λ i → lookup γ i * err i)
        Q* : Vec Carrier m → Poly dQ
        Q* γ = batched (fromList cs) γ M Ps
        Dp : Poly dQ → Vec Carrier m → Poly dQ
        Dp Q γ = addP Q (scale (- 1#) (Q* γ))

        good : Vec Carrier m → Bool
        good γ = does (disc γ ≟ 0#)

        values : ∀ r j → eval (lookup Ps r) (lookup Ω j) ≈ lookup (lookup W r) j
        values r j = reflexive (P.sym (P.trans (P.cong (λ row → lookup row j) (VecP.lookup∘tabulate (λ r → tabulate (λ j → eval (lookup Ps r) (lookup Ω j))) r))
          (VecP.lookup∘tabulate (λ j → eval (lookup Ps r) (lookup Ω j)) j)))

        -- Σ_Ω Q* = disc(γ) + Σᵢ γᵢbᵢ.
        sum-Q* : ∀ γ → onΩ (eval (Q* γ)) ≈ disc γ + target γ
        sum-Q* γ = trans (PR.sum-identity-at (fromList cs) γ M Ps W values)
          (sym (trans (+-assoc c₀ _ (target γ)) (+-cong refl (trans (+-cong (sum-sub (lookup γ) (λ i → inner (A i) W) b) refl) (cancel _ (target γ))))))

        eval-Dp : ∀ Q γ x → eval (Dp Q γ) x ≈ eval Q x - eval (Q* γ) x
        eval-Dp Q γ x = trans (add-eval Q (scale (- 1#) (Q* γ)) x) (+-cong refl (trans (scale-eval (- 1#) (Q* γ) x) (-1*x≈-x _)))

        false→¬ : ∀ {p} {Y : Set p} (d : Dec Y) → does d ≡ false → ¬ Y
        false→¬ (no ¬y) _ = ¬y

        -- A Q that passes the sum check at a bad γ differs from Q*.
        nonzero : ∀ γ Q → good γ ≡ false → onΩ (eval Q) ≈ target γ → ¬ Zero (Dp Q γ)
        nonzero γ Q g sc z = false→¬ (disc γ ≟ 0#) g (begin
          disc γ                          ≈⟨ sym (cancel′ (disc γ) (target γ)) ⟩
          (disc γ + target γ) - target γ  ≈⟨ +-cong (sym (sum-Q* γ)) refl ⟩
          onΩ (eval (Q* γ)) - target γ    ≈⟨ +-cong (sum-cong-≋ (λ j → sym (sub-zero (trans (sym (eval-Dp Q γ (lookup Ω j))) (zero-evaluates (Dp Q γ) z (lookup Ω j)))))) refl ⟩
          onΩ (eval Q) - target γ         ≈⟨ sub-≈ sc ⟩
          0# ∎)
          where open import Relation.Binary.Reasoning.Setoid setoid

        -- An accepted opening at e is a root of Q − Q*.
        opened-root : ∀ γ Q e o → PR.opened (fromList cs) γ Q c e o ≡ true → root (Dp Q γ) e ≡ true
        opened-root γ Q e o t = true-of (eval (Dp Q γ) (S e) ≟ 0#) (trans (eval-Dp Q γ (S e)) (sub-≈ (begin
          eval Q x
            ≈⟨ holds (eval Q x ≟ _) (proj₂ (∧-true t)) ⟩
          proj₂ a + sum (λ i → lookup γ i * paired-at (A i) (proj₁ a) x)
            ≈⟨ +-cong (proj₂ bnd) (sum-cong-≋ (λ i → *-cong refl (at (A i)))) ⟩
          eval M x + sum (λ i → lookup γ i * eval (paired (A i) Ps) x)
            ≈⟨ sym (PR.batched-eval (fromList cs) γ M Ps x) ⟩
          eval (Q* γ) x ∎)))
          where
          open import Relation.Binary.Reasoning.Setoid setoid
          x = S e
          a = proj₁ o
          bnd = binding c e a (proj₂ o) (proj₁ (∧-true t))
          at : ∀ B → paired-at B (proj₁ a) x ≈ eval (paired B Ps) x
          at B = trans (sum-cong-≋ (λ r → *-cong refl (proj₁ bnd r))) (sym (PR.paired-eval B Ps x))

        openings-roots : ∀ γ Q E os → PR.openings (fromList cs) γ Q c E os ≡ true → List.all (root (Dp Q γ)) E ≡ true
        openings-roots γ Q List.[] List.[] _ = P.refl
        openings-roots γ Q (e List.∷ E) (o List.∷ os) t =
          P.cong₂ _∧_ (opened-root γ Q e o (proj₁ (∧-true t))) (openings-roots γ Q E os (proj₂ (∧-true t)))

        imp : ∀ {x y} → (x ≡ true → y ≡ true) → indicator x ≤ indicator y
        imp {false} {y} _ = ind-nn y
        imp {true} f rewrite f P.refl = QP.≤-refl

        -- After a bad γ, every prover is accepted with probability ≤ ε_open.
        stage₂ : ∀ γ → good γ ≡ false → ∀ Q (os : List (Fin N) → List (Evaluations × D.Proof))
          (d : Dec (onΩ (eval Q) ≈ target γ)) →
          Probability.Rational.E (weights (uniform (length es)))
            (λ i → indicator (does d ∧ PR.openings (fromList cs) γ Q c (List.lookup (e List.∷ es) i) (os (List.lookup (e List.∷ es) i))))
            ≤ ε-open
        stage₂ γ g Q os (no _) = QP.≤-trans (QP.≤-reflexive (E-const (uniform (length es)) 0ℚ)) (0≤ε-open)
        stage₂ γ g Q os (yes sc) = QP.≤-trans
          (Probability.Rational.E-mono (Probability.Rational.nonneg (uniform (length es)))
            (λ i → imp (openings-roots γ Q (List.lookup (e List.∷ es) i) (os (List.lookup (e List.∷ es) i)))))
          (open-bound (Dp Q γ) (nonzero γ Q g sc))

      -- If the extracted witness violates the statement, every prover is
      -- accepted with probability at most 1/|K| + C(dQ, h)/C(N, h).
      lcs-sound : ¬ Rel cs W → ∀ {B} (P̃ : Strategy (PR.spec (cs , c)) B) →
        expect (PR.spec (cs , c)) P̃ (law (cs , c)) (λ t _ → indicator (PR.verify (cs , c) t)) ≤ ε-batch ℚ.+ ε-open
      lcs-sound ¬rel P̃ =
        sound-⊕ (challenge (Vec Carrier m) (λ _ → done)) (λ _ → rest) (listSampler g gs , λ _ → tt) (λ _ → λ Q → listSampler e es , λ E os → tt)
          (λ t → good (proj₁ t)) (PR.verify (cs , c)) ε-batch ε-open 0≤ε-open
          (λ P → batch-bound m err c₀ j (≉-sub bad) g gs listing)
          (λ { (γ , tt) gγ (Q , os) → stage₂ γ gγ Q (λ E → proj₁ (os E)) (onΩ (eval Q) ≟ target γ) })
          P̃
        where
        rest = send (Poly dQ) λ _ → challenge (List (Fin N)) λ _ → send (List (Evaluations × D.Proof)) λ _ → done
        g = proj₁ (γ-listing m)
        gs = proj₁ (proj₂ (γ-listing m))
        listing = proj₂ (proj₂ (γ-listing m))
        -- A violated constraint j.
        violated = AllP.¬All⇒Any¬ (λ ab → inner (proj₁ ab) W ≟ proj₂ ab) cs ¬rel
        j = Any.index violated
        bad : ¬ inner (A j) W ≈ b j
        bad = P.subst (λ ab → ¬ inner (proj₁ ab) W ≈ proj₂ ab) (P.sym (lookup-fromList cs j)) (AnyP.lookup-index violated)
