import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic
import Mathlib.Data.Fintype.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Setoid.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Securities, trading restrictions, and attainable transfers

Kreps I, Definitions 16.6(e) and 16.7, pp. 404–406. Holdings are measured after
trading; dividends accrue to inherited holdings. `none` is the predecessor of the root.
The linear results apply to every finite tree and every pattern of trading restrictions.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- The financial market data of §16.4: predecessor, trading times, prices and dividends. -/
structure Securities (N S : Type*) where
  predecessor : N → Option N
  trades : N → S → Prop
  price : N → S → ℝ
  dividend : N → S → ℝ

/-- Holdings carried into a node; there are no initial security endowments. -/
def inherited (A : Securities N S) (y : N → S → ℝ) (n : N) (s : S) : ℝ :=
  (A.predecessor n).elim 0 (fun m => y m s)

/-- Definition 16.6(e): holdings can change only where the security trades. -/
def Legitimate (A : Securities N S) (y : N → S → ℝ) : Prop :=
  ∀ n s, ¬ A.trades n s → y n s = inherited A y n s

/-- Zero holdings respect every trading restriction. -/
theorem legitimate_zero (A : Securities N S) : Legitimate A 0 := by
  intro n s _
  unfold inherited
  cases A.predecessor n <;> rfl

/-- Trading restrictions are preserved by portfolio addition. -/
theorem legitimate_add (A : Securities N S) {y z : N → S → ℝ}
    (hy : Legitimate A y) (hz : Legitimate A z) : Legitimate A (y + z) := by
  intro n s h
  simp only [Pi.add_apply, hy n s h, hz n s h, inherited]
  cases A.predecessor n <;> simp

/-- Trading restrictions are preserved by arbitrary scalar multiplication. -/
theorem legitimate_smul (A : Securities N S) (a : ℝ) {y : N → S → ℝ}
    (hy : Legitimate A y) : Legitimate A (a • y) := by
  intro n s h
  simp only [Pi.smul_apply, smul_eq_mul, hy n s h, inherited]
  cases A.predecessor n <;> simp

/-- The linear space of legitimate trading plans. -/
def tradingSpace (A : Securities N S) : Submodule ℝ (N → S → ℝ) where
  carrier := {y | Legitimate A y}
  zero_mem' := legitimate_zero A
  add_mem' := legitimate_add A
  smul_mem' := legitimate_smul A

variable [Fintype S]

/-- Definition 16.7(a): cash released by net sales and inherited dividends. -/
def transfer (A : Securities N S) (y : N → S → ℝ) (n : N) : ℝ :=
  ∑ s, (A.price n s * (inherited A y n s - y n s) +
    inherited A y n s * A.dividend n s)

/-- The cash-flow operator is linear, including at the root. -/
def transferLinear (A : Securities N S) : (N → S → ℝ) →ₗ[ℝ] (N → ℝ) where
  toFun := transfer A
  map_add' y z := by
    funext n
    simp only [transfer, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [inherited]
    cases A.predecessor n <;> simp <;> ring
  map_smul' a y := by
    funext n
    simp only [transfer, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [inherited]
    cases A.predecessor n <;> simp <;> ring

/-- **Proposition 16.8(a):** feasible wealth transfers form a linear subspace. -/
def transferSpace (A : Securities N S) : Submodule ℝ (N → ℝ) :=
  (tradingSpace A).map (transferLinear A)

/-- The subspace construction has exactly Definition 16.7(a)'s portfolio interpretation. -/
theorem mem_transferSpace (A : Securities N S) (x : N → ℝ) :
    x ∈ transferSpace A ↔ ∃ y, Legitimate A y ∧ transfer A y = x := Iff.rfl

/-- **Proposition 16.8(a)** in the book's explicit linear-combination form. -/
theorem proposition_16_8a (A : Securities N S) {x z : N → ℝ}
    (hx : x ∈ transferSpace A) (hz : z ∈ transferSpace A) (a b : ℝ) :
    a • x + b • z ∈ transferSpace A :=
  (transferSpace A).add_mem ((transferSpace A).smul_mem a hx)
    ((transferSpace A).smul_mem b hz)

/-- Definition 16.7(b): the only nonnegative attainable wealth transfer is zero. -/
def NoArbitrage (M : Submodule ℝ (N → ℝ)) : Prop :=
  ∀ x ∈ M, (∀ n, 0 ≤ x n) → x = 0

variable [Fintype N]

/-- The strictly positive state-price functionals annihilating the transfer space. -/
def PricingVectors (M : Submodule ℝ (N → ℝ)) : Set (N → ℝ) :=
  {π | (∀ n, 0 < π n) ∧ ∀ x ∈ M, π ⬝ᵥ x = 0}

/-- A strictly positive pricing vector rules out every arbitrage opportunity. -/
theorem noArbitrage_of_pricing {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) : NoArbitrage M := by
  intro x hx hnonneg
  have hz := hπ.2 x hx
  funext n
  have hterm : π n * x n = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hπ.1 i).le (hnonneg i))).mp hz
      n (Finset.mem_univ n)
  exact (mul_eq_zero.mp hterm).resolve_left (hπ.1 n).ne'

/-- Positive linear combinations of pricing vectors remain pricing vectors, Proposition 16.8(c). -/
theorem pricing_cone {M : Submodule ℝ (N → ℝ)} {π ρ : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hρ : ρ ∈ PricingVectors M) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : a • π + b • ρ ∈ PricingVectors M := by
  refine ⟨fun n => add_pos (mul_pos ha (hπ.1 n)) (mul_pos hb (hρ.1 n)), ?_⟩
  intro x hx
  simp [add_dotProduct, smul_dotProduct, hπ.2 x hx, hρ.2 x hx]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dates, information and contingencies

Kreps I, §16.1, pp. 386–388. A finite information partition is represented by its
indistinguishability equivalence relation. Contingencies retain their date tag, even
when no new information arrives. Refinement defines a unique ancestor at any earlier date.
-/

namespace Kreps.TimeAndUncertainty

variable {Ω : Type*} {T : ℕ}

/-- The three primitive information assumptions of §16.1. -/
structure InformationStructure (Ω : Type*) (T : ℕ) where
  information : Fin (T + 1) → Setoid Ω
  initial : ∀ ω ν, (information 0).r ω ν
  terminal : ∀ ω ν, (information (Fin.last T)).r ω ν ↔ ω = ν
  refines : ∀ s t, s ≤ t → ∀ ω ν, (information t).r ω ν → (information s).r ω ν

/-- A time-stamped contingency, as required by the convention on p. 388. -/
abbrev Contingency (I : InformationStructure Ω T) :=
  (t : Fin (T + 1)) × Quotient (I.information t)

/-- The earlier contingency containing a given later contingency. -/
def ancestor (I : InformationStructure Ω T) {s t : Fin (T + 1)} (hst : s ≤ t) :
    Quotient (I.information t) → Quotient (I.information s) :=
  Quotient.map id (fun ω ν h => I.refines s t hst ω ν h)

/-- Passing to an earlier date sends a state's cell to the earlier cell of that same state. -/
theorem ancestor_mk (I : InformationStructure Ω T) {s t : Fin (T + 1)} (hst : s ≤ t)
    (ω : Ω) : ancestor I hst (Quotient.mk _ ω) = Quotient.mk _ ω := rfl

/-- The ancestor operation composes, so agents never forget information. -/
theorem ancestor_trans (I : InformationStructure Ω T) {r s t : Fin (T + 1)}
    (hrs : r ≤ s) (hst : s ≤ t) (q : Quotient (I.information t)) :
    ancestor I hrs (ancestor I hst q) = ancestor I (hrs.trans hst) q := by
  induction q using Quotient.inductionOn
  rfl

/-- There is only one initial information cell. -/
theorem initial_unique (I : InformationStructure Ω T)
    (x y : Quotient (I.information 0)) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound (I.initial _ _)

/-- Terminal contingencies distinguish precisely the states of nature. -/
def terminalEquiv (I : InformationStructure Ω T) :
    Quotient (I.information (Fin.last T)) ≃ Ω where
  toFun := Quotient.lift id (fun ω ν h => (I.terminal ω ν).mp h)
  invFun := Quotient.mk _
  left_inv q := by induction q using Quotient.inductionOn; rfl
  right_inv _ := rfl

/-- Date tagging prevents an unchanged information cell from merging different dates. -/
theorem contingency_dates_distinct (I : InformationStructure Ω T) {s t : Fin (T + 1)}
    (h : s ≠ t) (x : Quotient (I.information s)) (y : Quotient (I.information t)) :
    (⟨s, x⟩ : Contingency I) ≠ ⟨t, y⟩ := fun he => h (congrArg Sigma.fst he)

/-- The containing cell at an earlier date is unique; the formulation does not choose
representative states as extra economic data. -/
theorem ancestor_unique (I : InformationStructure Ω T) {s t : Fin (T + 1)}
    (hst : s ≤ t) (q : Quotient (I.information t)) :
    ∃! c : Quotient (I.information s),
      ∀ ω, Quotient.mk (I.information t) ω = q → Quotient.mk (I.information s) ω = c := by
  refine ⟨ancestor I hst q, ?_, ?_⟩
  · intro ω hω
    rw [← hω]
    rfl
  · intro c hc
    induction q using Quotient.inductionOn with
    | _ ω => exact (hc ω rfl).symm

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# No arbitrage and strictly positive state prices

Kreps I, Proposition 16.8(b), pp. 406–407. The proof separates the entire transfer
subspace from the compact simplex, so the resulting vector is strictly positive.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N : Type*} [Fintype N]

/-- The nonnegative unit simplex used in the no-arbitrage separation argument. -/
def unitSimplex : Set (N → ℝ) := {x | (∀ n, 0 ≤ x n) ∧ ∑ n, x n = 1}

/-- The simplex is convex. -/
theorem unitSimplex_convex : Convex ℝ (unitSimplex (N := N)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun n => add_nonneg (mul_nonneg ha (hx.1 n)) (mul_nonneg hb (hy.1 n)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- The simplex is compact in the ordinary finite-dimensional topology. -/
theorem unitSimplex_compact : IsCompact (unitSimplex (N := N)) := by
  have hc : IsClosed (unitSimplex (N := N)) := by
    have h1 : IsClosed {x : N → ℝ | ∀ n, 0 ≤ x n} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun n => isClosed_le continuous_const (continuous_apply n)
    exact h1.inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun n _ => continuous_apply n)
        continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : N → ℝ) 1)) hc
  intro x hx
  refine ⟨hx.1, fun n => ?_⟩
  have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hx.1 i) (Finset.mem_univ n)
  simpa [hx.2] using this

/-- The coordinate unit vectors belong to the simplex. -/
theorem single_mem_unitSimplex [DecidableEq N] (n : N) : Pi.single n (1 : ℝ) ∈ unitSimplex := by
  classical
  refine ⟨fun m => ?_, by simp⟩
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

/-- A real linear functional on a finite coordinate space is a dot product. -/
theorem linear_eq_dot [DecidableEq N] (f : (N → ℝ) →ₗ[ℝ] ℝ) (x : N → ℝ) :
    f x = (fun n => f (Pi.single n 1)) ⬝ᵥ x := by
  classical
  have he : x = ∑ n, x n • Pi.single n (1 : ℝ) := by
    funext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ _

/-- **Proposition 16.8(b), separation direction:** absence of arbitrage produces
strictly positive state prices, for every finite transfer subspace. -/
theorem pricing_exists_of_noArbitrage (M : Submodule ℝ (N → ℝ)) (h : NoArbitrage M) :
    (PricingVectors M).Nonempty := by
  classical
  have hd : Disjoint (M : Set (N → ℝ)) unitSimplex := by
    rw [Set.disjoint_left]
    intro x hx hs
    have he := h x hx hs.1
    have := hs.2
    simp [he] at this
  obtain ⟨f, a, b, hM, hab, hs⟩ := geometric_hahn_banach_closed_compact M.convex
    M.closed_of_finiteDimensional unitSimplex_convex unitSimplex_compact hd
  have ha : 0 < a := by simpa using hM 0 M.zero_mem
  have hf : ∀ x ∈ M, f x = 0 := by
    intro x hx
    by_contra hn
    have he : f (((a + 1) / f x) • x) = a + 1 := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
    have hb := hM (((a + 1) / f x) • x) (M.smul_mem _ hx)
    linarith
  refine ⟨fun n => f (Pi.single n 1), fun n => ?_, fun x hx => ?_⟩
  · exact ha.trans (hab.trans (hs _ (single_mem_unitSimplex n)))
  · exact (linear_eq_dot f.toLinearMap x).symm.trans (hf x hx)

/-- **Proposition 16.8(b), financial equivalence:** no arbitrage if and only if
there is a strictly positive functional that annihilates all attainable transfers. -/
theorem proposition_16_8b_noArbitrage (M : Submodule ℝ (N → ℝ)) :
    NoArbitrage M ↔ (PricingVectors M).Nonempty :=
  ⟨pricing_exists_of_noArbitrage M, fun ⟨_, hπ⟩ => noArbitrage_of_pricing hπ⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complete markets and the consolidated budget

Kreps I, Proposition 16.8(c), Proposition 16.9(a), and Lemma 16.10, pp. 406–411.
Completeness is the book's dimension condition, not an assumption of budget equivalence.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

variable {N : Type*} [Fintype N]

/-- The state-price valuation as a linear functional. -/
def dotLinear (π : N → ℝ) : (N → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun x => π ⬝ᵥ x
  map_add' := dotProduct_add π
  map_smul' a x := by simp [dotProduct_smul]

/-- A nonzero coordinate makes the state-price functional surjective. -/
theorem dotLinear_surjective {π : N → ℝ} (n : N) (hn : π n ≠ 0) :
    Function.Surjective (dotLinear π) := by
  classical
  intro a
  refine ⟨Pi.single n (a / π n), ?_⟩
  simp [dotLinear, dotProduct_single, mul_div_cancel₀ _ hn]

/-- The hyperplane orthogonal to a nonzero state-price vector has codimension one. -/
theorem pricing_kernel_dimension {π : N → ℝ} (n : N) (hn : π n ≠ 0) :
    finrank ℝ (LinearMap.ker (dotLinear π)) + 1 = Fintype.card N := by
  have h := (dotLinear π).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (dotLinear_surjective n hn), finrank_top,
    Module.finrank_self, Module.finrank_pi] at h
  omega

/-- **Proposition 16.8(c), complete case:** with dimension `N-1`, a transfer is
attainable precisely when its value is zero at any strictly positive state-price vector. -/
theorem complete_mem_iff [Nonempty N] {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hd : finrank ℝ M = Fintype.card N - 1) (x : N → ℝ) :
    x ∈ M ↔ π ⬝ᵥ x = 0 := by
  obtain ⟨n⟩ := ‹Nonempty N›
  have he : M = LinearMap.ker (dotLinear π) := by
    apply Submodule.eq_of_le_of_finrank_eq (fun y hy => hπ.2 y hy)
    have hk := pricing_kernel_dimension n (hπ.1 n).ne'
    omega
  rw [he]
  rfl

/-- **Proposition 16.9(a):** contingency-by-contingency financing is equivalent
to the single state-price budget under the primitive dimension condition. Here `c n`
is the spot-market value of net consumption in contingency `n`. -/
theorem proposition_16_9a [Nonempty N] {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hd : finrank ℝ M = Fintype.card N - 1) (c : N → ℝ) :
    (∃ m ∈ M, ∀ n, c n ≤ m n) ↔ π ⬝ᵥ c ≤ 0 := by
  classical
  constructor
  · rintro ⟨m, hm, hc⟩
    calc
      π ⬝ᵥ c ≤ π ⬝ᵥ m :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hc n) (hπ.1 n).le
      _ = 0 := hπ.2 m hm
  · intro hc
    obtain ⟨n⟩ := ‹Nonempty N›
    let a := -(π ⬝ᵥ c) / π n
    have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hc) (hπ.1 n).le
    refine ⟨c + Pi.single n a, (complete_mem_iff hπ hd _).mpr ?_, fun j => ?_⟩
    · simp only [dotProduct_add, dotProduct_single]
      dsimp [a]
      rw [mul_div_cancel₀ _ (hπ.1 n).ne']
      ring
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith

/-- A unit transfer from the root to another contingency, with its uniquely priced cost. -/
noncomputable def arrowTransfer [DecidableEq N] (π : N → ℝ) (root n : N) : N → ℝ :=
  Pi.single n 1 - (π n / π root) • Pi.single root 1

omit [Fintype N] in
/-- The root cost in Lemma 16.10 is strictly negative. -/
theorem arrowTransfer_root [DecidableEq N] {π : N → ℝ} (hπ : ∀ n, 0 < π n)
    {root n : N} (hn : n ≠ root) : arrowTransfer π root n root < 0 := by
  simp [arrowTransfer, Ne.symm hn, div_pos (hπ n) (hπ root)]

/-- **Lemma 16.10, necessity:** completeness supplies every required root-to-node claim. -/
theorem lemma_16_10_necessary [DecidableEq N] {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hd : finrank ℝ M = Fintype.card N - 1)
    (root n : N) : arrowTransfer π root n ∈ M := by
  let : Nonempty N := ⟨root⟩
  apply (complete_mem_iff hπ hd _).mpr
  simp [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    div_mul_cancel₀ _ (hπ.1 root).ne']

/-- Every zero-value transfer is a linear combination of root-to-node claims. -/
theorem arrowTransfer_spans [DecidableEq N] {π : N → ℝ} {root : N}
    {x : N → ℝ} (hx : π ⬝ᵥ x = 0) :
    ∑ n, x n • arrowTransfer π root n = x := by
  have hs : ∑ n, x n * (π n / π root) = 0 := by
    calc
      ∑ n, x n * (π n / π root) = (π ⬝ᵥ x) / π root := by
        simp only [dotProduct, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = 0 := by rw [hx, zero_div]
  funext j
  simp only [arrowTransfer, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ n, x n * (Pi.single n (1 : ℝ) : N → ℝ) j = x j := by
    simp [Pi.single_apply]
  rw [h1]
  have h2 : ∑ n, x n * (π n / π root * (Pi.single root (1 : ℝ) : N → ℝ) j) = 0 := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hs, zero_mul]
  rw [h2, sub_zero]

/-- **Lemma 16.10, sufficiency:** all root-to-node claims force the transfer space
to be the state-price hyperplane; the root claim is automatically zero. -/
theorem lemma_16_10_sufficient [DecidableEq N] {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (root : N)
    (hclaim : ∀ n, n ≠ root → arrowTransfer π root n ∈ M) :
    finrank ℝ M = Fintype.card N - 1 := by
  have he : M = LinearMap.ker (dotLinear π) := by
    apply le_antisymm (fun x hx => hπ.2 x hx)
    intro x hx
    have hx' : π ⬝ᵥ x = 0 := hx
    rw [← arrowTransfer_spans (root := root) hx']
    apply M.sum_mem
    intro n _
    apply M.smul_mem
    by_cases hn : n = root
    · subst n
      simp [arrowTransfer, div_self (hπ.1 root).ne']
    · exact hclaim n hn
  have hk := pricing_kernel_dimension root (hπ.1 root).ne'
  rw [he]
  omega

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The dimension and separating power of strictly positive state prices

Kreps I, Proposition 16.8(c), pp.407–408. The dimension of a cone means the dimension
of its linear span. A positive pricing vector allows any annihilating functional to be
shifted into the positive cone, proving that the positive part spans the whole annihilator.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

variable {N : Type*} [Fintype N]

/-- The dot-product annihilator of a transfer subspace. -/
def dotAnnihilator (M : Submodule ℝ (N → ℝ)) : Submodule ℝ (N → ℝ) where
  carrier := {ρ | ∀ x ∈ M, ρ ⬝ᵥ x = 0}
  zero_mem' := by simp
  add_mem' := by intro ρ σ hρ hσ x hx; simp [add_dotProduct, hρ x hx, hσ x hx]
  smul_mem' := by intro a ρ hρ x hx; simp [smul_dotProduct, hρ x hx]

/-- Any annihilating vector can be shifted into the strictly positive pricing cone. -/
theorem pricing_shift {M : Submodule ℝ (N → ℝ)} {π ρ : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hρ : ρ ∈ dotAnnihilator M) :
    ∃ a : ℝ, a • π + ρ ∈ PricingVectors M := by
  let a := 1 + ∑ n, |ρ n / π n|
  refine ⟨a, fun n => ?_, fun x hx => ?_⟩
  · have hb : |ρ n / π n| ≤ ∑ j, |ρ j / π j| :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (ρ j / π j))
        (Finset.mem_univ n)
    have hr : -ρ n / π n < a := by
      have hh := neg_le_abs (ρ n / π n)
      rw [← neg_div] at hh
      dsimp [a]
      linarith
    have := (div_lt_iff₀ (hπ.1 n)).mp hr
    change 0 < a * π n + ρ n
    linarith
  · simp [add_dotProduct, smul_dotProduct, hπ.2 x hx, hρ x hx]

/-- The strictly positive state prices span the full annihilator. -/
theorem pricing_span_eq {M : Submodule ℝ (N → ℝ)}
    (hne : (PricingVectors M).Nonempty) :
    Submodule.span ℝ (PricingVectors M) = dotAnnihilator M := by
  obtain ⟨π, hπ⟩ := hne
  apply le_antisymm
  · exact Submodule.span_le.mpr fun ρ hρ => hρ.2
  · intro ρ hρ
    obtain ⟨a, ha⟩ := pricing_shift hπ hρ
    have hs := (Submodule.span ℝ (PricingVectors M)).sub_mem (Submodule.subset_span ha)
      ((Submodule.span ℝ (PricingVectors M)).smul_mem a (Submodule.subset_span hπ))
    simpa using hs

/-- Coordinate dot-product annihilators agree linearly with Mathlib's dual annihilator. -/
noncomputable def dotAnnihilatorEquiv (M : Submodule ℝ (N → ℝ)) :
    dotAnnihilator M ≃ₗ[ℝ] M.dualAnnihilator := by
  classical
  exact
    { toFun := fun ρ => ⟨dotLinear ρ, (M.mem_dualAnnihilator _).mpr ρ.property⟩
      invFun := fun f => ⟨fun n => f.val (Pi.single n 1), by
        intro x hx
        exact (linear_eq_dot f.val x).symm.trans
          ((M.mem_dualAnnihilator _).mp f.property x hx)⟩
      left_inv := by
        intro ρ
        apply Subtype.ext
        funext n
        simp [dotLinear, dotProduct_single]
      right_inv := by
        intro f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact (linear_eq_dot f.val x).symm
      map_add' := by
        intro ρ σ
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact add_dotProduct _ _ _
      map_smul' := by
        intro a ρ
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact smul_dotProduct _ _ _ }

/-- **Proposition 16.8(c), dimension:** the positive cone has dimension `N−dim M`. -/
theorem proposition_16_8c_dimension {M : Submodule ℝ (N → ℝ)}
    (hne : (PricingVectors M).Nonempty) :
    finrank ℝ (Submodule.span ℝ (PricingVectors M)) = Fintype.card N - finrank ℝ M := by
  rw [pricing_span_eq hne, (dotAnnihilatorEquiv M).finrank_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq M
  rw [Module.finrank_pi] at h
  omega

/-- **Proposition 16.8(c), transfer characterization:** positive pricing vectors alone
separate every unattainable wealth transfer, not only those of positive value. -/
theorem proposition_16_8c_membership {M : Submodule ℝ (N → ℝ)}
    (hne : (PricingVectors M).Nonempty) (x : N → ℝ) :
    x ∈ M ↔ ∀ π ∈ PricingVectors M, π ⬝ᵥ x = 0 := by
  classical
  constructor
  · intro hx π hπ
    exact hπ.2 x hx
  · intro hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff M x).mp
    intro f hf
    let ρ : N → ℝ := fun n => f (Pi.single n 1)
    have hρ : ρ ∈ dotAnnihilator M := by
      intro y hy
      exact (linear_eq_dot f y).symm.trans ((M.mem_dualAnnihilator f).mp hf y hy)
    obtain ⟨π, hπ⟩ := hne
    obtain ⟨a, ha⟩ := pricing_shift hπ hρ
    have hax := hx _ ha
    have hpx := hx _ hπ
    rw [add_dotProduct, smul_dotProduct, hpx, smul_zero, zero_add] at hax
    exact (linear_eq_dot f x).trans hax

/-- Under viability, a one-dimensional pricing cone is equivalent to complete markets. -/
theorem pricing_dimension_one_iff {M : Submodule ℝ (N → ℝ)}
    (hne : (PricingVectors M).Nonempty) (hN : 0 < Fintype.card N) :
    finrank ℝ (Submodule.span ℝ (PricingVectors M)) = 1 ↔
      finrank ℝ M = Fintype.card N - 1 := by
  rw [proposition_16_8c_dimension hne]
  have hbound : finrank ℝ M ≤ Fintype.card N := by
    simpa using Submodule.finrank_le M
  omega

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Incomplete markets conducted all at once

Kreps I, Definition 16.14 and Proposition 16.15, pp. 422–423; Problem 16.13.
Net trades lie in a fixed subspace. Prices are a linear functional on that subspace.
The welfare proof uses only constrained local insatiability and nonnegative prices.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N H : Type*} [Fintype N]

/-- Net trades feasible given an endowment and the subspace of tradable commodities. -/
def netTradeSet (M : Submodule ℝ (N → ℝ)) (e : N → ℝ) : Set M :=
  {z | ∀ n, 0 ≤ e n + (z : N → ℝ) n}

/-- Definition 16.14(c): local insatiability relative to the feasible subspace. -/
def ConstrainedLNS {M : Submodule ℝ (N → ℝ)} (X : Set M) (u : M → ℝ) : Prop :=
  ∀ x ∈ X, ∀ ε > 0, ∃ z ∈ X, dist z x < ε ∧ u x < u z

/-- Using a strict radius or a weak radius gives the same constrained local insatiability. -/
theorem constrainedLNS_iff_le {M : Submodule ℝ (N → ℝ)} (X : Set M) (u : M → ℝ) :
    ConstrainedLNS X u ↔ ∀ x ∈ X, ∀ ε > 0, ∃ z ∈ X, dist z x ≤ ε ∧ u x < u z := by
  constructor
  · intro h x hx ε hε
    obtain ⟨z, hz, hd, hu⟩ := h x hx ε hε
    exact ⟨z, hz, hd.le, hu⟩
  · intro h x hx ε hε
    obtain ⟨z, hz, hd, hu⟩ := h x hx (ε / 2) (half_pos hε)
    exact ⟨z, hz, hd.trans_lt (by linarith), hu⟩

/-- Definition 16.14(b): a nonnegative linear price on the tradable subspace. -/
def NonnegativePrice {M : Submodule ℝ (N → ℝ)} (p : M →ₗ[ℝ] ℝ) : Prop :=
  ∀ m : M, (∀ n, 0 ≤ (m : N → ℝ) n) → 0 ≤ p m

variable [Fintype H]

variable (M : Submodule ℝ (N → ℝ)) (e : H → N → ℝ)
    (u : H → M → ℝ) (p : M →ₗ[ℝ] ℝ) (z : H → M)

/-- Definition 16.14(a), with utilities evaluated on net trades in the subspace. -/
structure ConstrainedEquilibrium : Prop where
  feasible : ∀ h, z h ∈ netTradeSet M (e h)
  budget : ∀ h, p (z h) ≤ 0
  optimal : ∀ h x, x ∈ netTradeSet M (e h) → p x ≤ 0 → u h x ≤ u h (z h)
  clearing : ∀ n, (∑ h, ((z h : M) : N → ℝ) n) ≤ 0

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N H : Type*} [Fintype N] [Fintype H]

/-- At an optimum, every feasible weak improvement has nonnegative cost.
A strictly negative cost would leave room for a nearby strict improvement. -/
theorem weak_improvement_nonnegative {M : Submodule ℝ (N → ℝ)} {X : Set M}
    {u : M → ℝ} {p : M →ₗ[ℝ] ℝ} {z : M}
    (hl : ConstrainedLNS X u) (ho : ∀ x ∈ X, p x ≤ 0 → u x ≤ u z)
    {x : M} (hx : x ∈ X) (hu : u z ≤ u x) : 0 ≤ p x := by
  by_contra hn
  have hn' : p x < 0 := lt_of_not_ge hn
  have hopen : IsOpen {v : M | p v < 0} :=
    isOpen_lt p.continuous_of_finiteDimensional continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hn'
  obtain ⟨v, hv, hdist, huv⟩ := hl x hx ε hε
  have hpv : p v < 0 := hball hdist
  exact (not_lt_of_ge (ho v hv hpv.le)) (hu.trans_lt huv)

/-- **Proposition 16.15** and **Problem 16.13:** no feasible collection of constrained
net trades Pareto dominates an equilibrium. The subspace need not contain every good. -/
theorem proposition_16_15 {M : Submodule ℝ (N → ℝ)} {e : H → N → ℝ}
    {u : H → M → ℝ} {p : M →ₗ[ℝ] ℝ} {z : H → M}
    (he : ConstrainedEquilibrium M e u p z) (hp : NonnegativePrice p)
    (hl : ∀ h, ConstrainedLNS (netTradeSet M (e h)) (u h))
    {w : H → M} (hw : ∀ h, w h ∈ netTradeSet M (e h))
    (hc : ∀ n, (∑ h, ((w h : M) : N → ℝ) n) ≤ 0) :
    ¬ ((∀ h, u h (z h) ≤ u h (w h)) ∧ ∃ h, u h (z h) < u h (w h)) := by
  rintro ⟨hweak, j, hstrict⟩
  have hn : ∀ h, 0 ≤ p (w h) := fun h =>
    weak_improvement_nonnegative (hl h) (he.optimal h) (hw h) (hweak h)
  have hj : 0 < p (w j) := by
    by_contra h
    exact (not_lt_of_ge (he.optimal j (w j) (hw j) (le_of_not_gt h))) hstrict
  have hs : 0 < ∑ h, p (w h) :=
    Finset.sum_pos' (fun h _ => hn h) ⟨j, Finset.mem_univ j, hj⟩
  have hm : ∀ n, 0 ≤ ((-(∑ h, w h) : M) : N → ℝ) n := by
    intro n
    simpa using neg_nonneg.mpr (hc n)
  have hprice := hp (-(∑ h, w h)) hm
  simp only [map_neg, map_sum] at hprice
  linarith

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dynamic exchange economies and equilibrium

Kreps I, Definition 16.6, pp. 404–405, and Proposition 16.8(b), pp. 406–407.
The model retains each consumer's trading plan and every contingency budget.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

variable {N S K H : Type*} [Fintype S] [Fintype K]

/-- A nonnegative contingent consumption bundle. -/
def NonnegativeBundle (x : N → K → ℝ) : Prop := ∀ n k, 0 ≤ x n k

/-- Assumption 16.1': utility can improve by changing consumption only at contingency `n`. -/
def ContingencyInsatiable (u : (N → K → ℝ) → ℝ) (n : N) : Prop :=
  ∀ x, NonnegativeBundle x → ∃ z, NonnegativeBundle z ∧
    (∀ m, m ≠ n → z m = x m) ∧ u x < u z

/-- Definition 16.6(e–f): legitimate holdings and the exact local budget inequalities. -/
def FeasiblePlan (A : Securities N S) (r : N → K → ℝ) (e x : N → K → ℝ)
    (y : N → S → ℝ) : Prop :=
  Legitimate A y ∧ NonnegativeBundle x ∧
    ∀ n, r n ⬝ᵥ x n ≤ r n ⬝ᵥ e n + transfer A y n

variable [Fintype H]

variable (A : Securities N S) (u : H → (N → K → ℝ) → ℝ)
    (e : H → N → K → ℝ) (r : N → K → ℝ)
    (x : H → N → K → ℝ) (y : H → N → S → ℝ)

/-- Definition 16.6: equilibrium of plans, spot/security prices, and price expectations. -/
structure EPPPE : Prop where
  spot_nonnegative : ∀ n k, 0 ≤ r n k
  feasible : ∀ h, FeasiblePlan A r (e h) (x h) (y h)
  optimal : ∀ h z v, FeasiblePlan A r (e h) z v → u h z ≤ u h (x h)
  goods_clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k
  securities_clearing : ∀ n s, ∑ h, y h n s = 0

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

open Module

variable {N S K H : Type*} [Fintype S] [Fintype K] [Fintype H]

/-- **Proposition 16.8(b), equilibrium direction:** an arbitrage could finance a strict
improvement at a node where some consumer is globally insatiable, contradicting optimality. -/
theorem epppe_noArbitrage {A : Securities N S} {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {r : N → K → ℝ} {y : H → N → S → ℝ}
    (he : EPPPE A u e r x y) (hi : ∀ n, ∃ h, ContingencyInsatiable (u h) n) :
    NoArbitrage (transferSpace A) := by
  classical
  intro ξ hξ hnonneg
  by_contra hn
  have hex : ∃ n, 0 < ξ n := by
    by_contra h
    push Not at h
    exact hn (funext fun n => le_antisymm (h n) (hnonneg n))
  obtain ⟨n, hnpos⟩ := hex
  obtain ⟨h, hh⟩ := hi n
  obtain ⟨z, hz, hsame, hbetter⟩ := hh (x h) (he.feasible h).2.1
  obtain ⟨v, hv, hvξ⟩ := (mem_transferSpace A ξ).mp hξ
  let a := max (r n ⬝ᵥ z n - r n ⬝ᵥ x h n) 0 / ξ n
  have ha : 0 ≤ a := div_nonneg (le_max_right _ _) hnpos.le
  have hgain : r n ⬝ᵥ z n - r n ⬝ᵥ x h n ≤ a * ξ n := by
    dsimp [a]
    rw [div_mul_cancel₀ _ hnpos.ne']
    exact le_max_left _ _
  have htrans : ∀ m, transfer A (y h + a • v) m = transfer A (y h) m + a * ξ m := by
    intro m
    have hl := congrFun ((transferLinear A).map_add (y h) (a • v)) m
    simpa only [map_smul, transferLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvξ] using hl
  have hf : FeasiblePlan A r (e h) z (y h + a • v) := by
    refine ⟨legitimate_add A (he.feasible h).1 (legitimate_smul A a hv), hz, fun m => ?_⟩
    rw [htrans]
    have hb := (he.feasible h).2.2 m
    by_cases hm : m = n
    · subst m
      linarith
    · rw [hsame m hm]
      linarith [mul_nonneg ha (hnonneg m)]
  exact (not_lt_of_ge (he.optimal h z (y h + a • v) hf)) hbetter

variable [Fintype N]

/-- Under completeness, every consumer's budget is precisely the consolidated budget. -/
theorem feasiblePlan_iff_consolidated [Nonempty N] {A : Securities N S}
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) :
    (∃ y, FeasiblePlan A r e x y) ↔
      NonnegativeBundle x ∧ π ⬝ᵥ (fun n => r n ⬝ᵥ (x n - e n)) ≤ 0 := by
  constructor
  · rintro ⟨y, hy, hx, hb⟩
    refine ⟨hx, (proposition_16_9a hπ hd _).mp ?_⟩
    refine ⟨transfer A y, (mem_transferSpace A _).mpr ⟨y, hy, rfl⟩, fun n => ?_⟩
    rw [dotProduct_sub]
    linarith [hb n]
  · rintro ⟨hx, hb⟩
    obtain ⟨m, hm, hbound⟩ := (proposition_16_9a hπ hd _).mpr hb
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace A m).mp hm
    refine ⟨y, hy, hx, fun n => ?_⟩
    have := hbound n
    rw [dotProduct_sub] at this
    linarith

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Viability and the one-consumer supporting economy

Kreps I, Definition 16.7(c) and Proposition 16.8(b), pp. 406–407.
The witness has one consumer, one good at each contingency, endowment one,
spot price one, and strictly positive linear utility. No equilibrium is assumed.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*} [Fintype N] [Fintype S]

/-- Local insatiability on the nonnegative contingent-consumption domain. -/
def BundleLNS {K : Type*} [Fintype K] (u : (N → K → ℝ) → ℝ) : Prop :=
  ∀ x, NonnegativeBundle x → ∀ ε > 0, ∃ z, NonnegativeBundle z ∧
    dist z x < ε ∧ u x < u z

/-- The strict-radius convention is equivalent to the book's weak-radius convention. -/
theorem bundleLNS_iff_le {K : Type*} [Fintype K] (u : (N → K → ℝ) → ℝ) :
    BundleLNS u ↔ ∀ x, NonnegativeBundle x → ∀ ε > 0, ∃ z, NonnegativeBundle z ∧
      dist z x ≤ ε ∧ u x < u z := by
  constructor
  · intro h x hx ε hε
    obtain ⟨z, hz, hd, hu⟩ := h x hx ε hε
    exact ⟨z, hz, hd.le, hu⟩
  · intro h x hx ε hε
    obtain ⟨z, hz, hd, hu⟩ := h x hx (ε / 2) (half_pos hε)
    exact ⟨z, hz, hd.trans_lt (by linarith), hu⟩

/-- Assumption 16.1' (p.399), retained throughout financial-securities §16.4. -/
def RegularConsumers {H K : Type*} [Fintype K]
    (u : H → (N → K → ℝ) → ℝ) : Prop :=
  (∀ h, ContinuousOn (u h) {x | NonnegativeBundle x} ∧
    MonotoneOn (u h) {x | NonnegativeBundle x} ∧ BundleLNS (u h)) ∧
  ∀ n, ∃ h, ContingencyInsatiable (u h) n

/-- Definition 16.7(c): the securities occur in some full pure-exchange equilibrium. -/
def Viable (A : Securities N S) : Prop :=
  ∃ (H K : ℕ), 0 < H ∧ 0 < K ∧
    ∃ (u : Fin H → (N → Fin K → ℝ) → ℝ) (e : Fin H → N → Fin K → ℝ)
      (r : N → Fin K → ℝ) (x : Fin H → N → Fin K → ℝ) (y : Fin H → N → S → ℝ),
      (∀ h, NonnegativeBundle (e h)) ∧ RegularConsumers u ∧ EPPPE A u e r x y

/-- The linear utility of the supporting one-good economy. -/
def pricingUtility (π : N → ℝ) (x : N → Fin 1 → ℝ) : ℝ :=
  ∑ n, π n * x n 0

/-- The supporting utility is continuous on the whole coordinate space. -/
theorem pricingUtility_continuous (π : N → ℝ) : Continuous (pricingUtility π) := by
  unfold pricingUtility
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul ((continuous_apply 0).comp (continuous_apply n))

/-- Positive linear utility is nondecreasing. -/
theorem pricingUtility_monotone {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    Monotone (pricingUtility π) := by
  intro x z hxz
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hxz n 0) (hπ n).le

/-- Adding the same small amount in every contingency strictly improves utility. -/
theorem pricingUtility_lns [Nonempty N] {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    BundleLNS (pricingUtility π) := by
  intro x hx ε hε
  let z : N → Fin 1 → ℝ := fun n k => x n k + ε / 2
  refine ⟨z, fun n k => add_nonneg (hx n k) (by linarith), ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro n
    apply (dist_pi_lt_iff hε).mpr
    intro k
    simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · unfold pricingUtility
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty
    · intro n _
      exact mul_lt_mul_of_pos_left (by dsimp [z]; linarith) (hπ n)

/-- The supporting consumer is globally insatiable separately in each contingency. -/
theorem pricingUtility_contingency {π : N → ℝ} (hπ : ∀ n, 0 < π n) (n : N) :
    ContingencyInsatiable (pricingUtility π) n := by
  classical
  intro x hx
  let z : N → Fin 1 → ℝ := fun m k => x m k + if m = n then 1 else 0
  refine ⟨z, fun m k => ?_, fun m hm => ?_, ?_⟩
  · dsimp [z]
    split_ifs <;> linarith [hx m k]
  · funext k
    simp [z, hm]
  · have he : pricingUtility π z = pricingUtility π x + π n := by
      simp [pricingUtility, z, mul_add, Finset.sum_add_distrib]
    rw [he]
    linarith [hπ n]

/-- **Proposition 16.8(b), supporting economy:** positive state prices construct an
actual equilibrium satisfying all the consumer assumptions in the book. -/
theorem viable_of_pricing [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) : Viable A := by
  refine ⟨1, 1, by decide, by decide, (fun _ => pricingUtility π), (fun _ _ _ => 1),
    (fun _ _ => 1), (fun _ _ _ => 1), (fun _ => 0), ?_, ?_, ?_⟩
  · intro _ _ _
    norm_num
  · refine ⟨fun _ => ⟨(pricingUtility_continuous π).continuousOn,
        (pricingUtility_monotone hπ.1).monotoneOn _, pricingUtility_lns hπ.1⟩,
      fun n => ⟨0, pricingUtility_contingency hπ.1 n⟩⟩
  · refine ⟨fun _ _ => by norm_num, fun _ => ?_, fun _ z v hv => ?_,
      fun _ _ => le_rfl, fun _ _ => by simp⟩
    · refine ⟨legitimate_zero A, fun _ _ => by norm_num, fun n => ?_⟩
      have hz := congrFun (transferLinear A).map_zero n
      change transfer A 0 n = 0 at hz
      rw [hz, add_zero]
    · have hval : π ⬝ᵥ transfer A v = 0 :=
        hπ.2 _ ((mem_transferSpace A _).mpr ⟨v, hv.1, rfl⟩)
      have hb : ∀ n, z n 0 ≤ 1 + transfer A v n := by
        intro n
        simpa [dotProduct, Fin.sum_univ_one] using hv.2.2 n
      calc
        pricingUtility π z ≤ ∑ n, π n * (1 + transfer A v n) :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hb n) (hπ.1 n).le
        _ = pricingUtility π (fun _ _ => 1) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, pricingUtility]
          change (∑ n, π n) + π ⬝ᵥ transfer A v = ∑ n, π n
          rw [hval, add_zero]

/-- Viability rules out arbitrage through the full equilibrium definition. -/
theorem noArbitrage_of_viable {A : Securities N S} (h : Viable A) :
    NoArbitrage (transferSpace A) := by
  obtain ⟨H, K, _, _, u, e, r, x, y, _, hu, he⟩ := h
  exact epppe_noArbitrage he hu.2

/-- **Proposition 16.8(b):** viability, no arbitrage and strictly positive state prices
are equivalent, for an arbitrary finite collection of contingencies and securities. -/
theorem proposition_16_8b [Nonempty N] (A : Securities N S) :
    (Viable A ↔ NoArbitrage (transferSpace A)) ∧
      (NoArbitrage (transferSpace A) ↔ (PricingVectors (transferSpace A)).Nonempty) := by
  refine ⟨⟨noArbitrage_of_viable, fun h => ?_⟩, proposition_16_8b_noArbitrage _⟩
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ h
  exact viable_of_pricing hπ

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium under complete markets

Kreps I, Proposition 16.9(b) and Lemma 16.10, pp. 408–411.
The state-price vector is obtained from equilibrium; the single budget is then derived
from the dimension of attainable transfers.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

variable {N S K H : Type*} [Fintype N] [Fintype S] [Fintype K] [Fintype H]

/-- The value of a full contingent commodity bundle. -/
def contingentValue (p x : N → K → ℝ) : ℝ := ∑ n, p n ⬝ᵥ x n

variable (u : H → (N → K → ℝ) → ℝ) (e : H → N → K → ℝ)
    (p : N → K → ℝ) (x : H → N → K → ℝ)

/-- Pure-exchange Walrasian equilibrium for the all-markets-at-once commodity space. -/
structure WalrasianExchange : Prop where
  price_nonnegative : ∀ n k, 0 ≤ p n k
  consumption_nonnegative : ∀ h, NonnegativeBundle (x h)
  budget : ∀ h, contingentValue p (x h) ≤ contingentValue p (e h)
  optimal : ∀ h z, NonnegativeBundle z →
    contingentValue p z ≤ contingentValue p (e h) → u h z ≤ u h (x h)
  clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

open Module

variable {N S K H : Type*} [Fintype N] [Fintype S] [Fintype K] [Fintype H]

/-- Combining state prices and spot prices gives the value of all net trades. -/
theorem contingentValue_sub (π : N → ℝ) (r x e : N → K → ℝ) :
    contingentValue (fun n k => π n * r n k) x -
      contingentValue (fun n k => π n * r n k) e =
      π ⬝ᵥ (fun n => r n ⬝ᵥ (x n - e n)) := by
  simp only [contingentValue, dotProduct, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- **Proposition 16.9(b):** every complete-markets EPPPE is a Walrasian allocation
at prices `p(n,k)=π(n)r(n,k)`. No state-price vector is assumed as extra economic data. -/
theorem proposition_16_9b [Nonempty N] {A : Securities N S}
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ}
    {r : N → K → ℝ} {y : H → N → S → ℝ}
    (he : EPPPE A u e r x y) (hi : ∀ n, ∃ h, ContingencyInsatiable (u h) n)
    (hd : finrank ℝ (transferSpace A) = Fintype.card N - 1) :
    ∃ π ∈ PricingVectors (transferSpace A),
      WalrasianExchange u e (fun n k => π n * r n k) x := by
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (epppe_noArbitrage he hi)
  refine ⟨π, hπ, fun n k => mul_nonneg (hπ.1 n).le (he.spot_nonnegative n k),
    fun h => (he.feasible h).2.1, fun h => ?_, fun h z hz hb => ?_, he.goods_clearing⟩
  · have hb := ((feasiblePlan_iff_consolidated hπ hd r (e h) (x h)).mp
      ⟨y h, he.feasible h⟩).2
    rw [← contingentValue_sub] at hb
    linarith
  · have hv : π ⬝ᵥ (fun n => r n ⬝ᵥ (z n - e h n)) ≤ 0 := by
      rw [← contingentValue_sub]
      linarith
    obtain ⟨v, hfeas⟩ := (feasiblePlan_iff_consolidated hπ hd r (e h) z).mpr ⟨hz, hv⟩
    exact he.optimal h z v hfeas

/-- **Lemma 16.10**, exactly in the source's form with an unspecified negative root
payment: viability and attainability of each unit claim characterize dimension `N−1`. -/
theorem lemma_16_10 [DecidableEq N] {A : Securities N S} (hv : Viable A) (root : N) :
    finrank ℝ (transferSpace A) = Fintype.card N - 1 ↔
      ∀ n, n ≠ root → ∃ a : ℝ, a < 0 ∧
        Pi.single root a + Pi.single n 1 ∈ transferSpace A := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  constructor
  · intro hd n hn
    refine ⟨-(π n / π root), neg_neg_of_pos (div_pos (hπ.1 n) (hπ.1 root)), ?_⟩
    have he : Pi.single root (-(π n / π root)) + Pi.single n (1 : ℝ) =
        arrowTransfer π root n := by
      funext j
      simp only [arrowTransfer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      split_ifs <;> ring
    rw [he]
    exact lemma_16_10_necessary hπ hd root n
  · intro hclaims
    apply lemma_16_10_sufficient hπ root
    intro n hn
    obtain ⟨a, _, ha⟩ := hclaims n hn
    have he := hπ.2 _ ha
    simp only [dotProduct_add, dotProduct_single] at he
    have heq : a = -(π n / π root) := by
      apply (eq_neg_iff_add_eq_zero).mpr
      apply (mul_left_cancel₀ (hπ.1 root).ne')
      rw [mul_add, mul_zero, mul_div_cancel₀ _ (hπ.1 root).ne']
      simpa only [mul_one] using he
    have he : Pi.single root a + Pi.single n (1 : ℝ) = arrowTransfer π root n := by
      rw [heq]
      funext j
      simp only [arrowTransfer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      split_ifs <;> ring
    rwa [he] at ha

omit [Fintype N] [Fintype K] in
/-- §16.5: normalizing wheat spot prices recovers the original contingent prices. -/
theorem wheat_price_normalization (p : N → K → ℝ) (wheat : K)
    (hp : ∀ n, 0 < p n wheat) :
    (∀ n, p n wheat / p n wheat = 1) ∧
      ∀ n k, p n wheat * (p n k / p n wheat) = p n k :=
  ⟨fun n => div_self (hp n).ne', fun n _ => mul_div_cancel₀ _ (hp n).ne'⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Slack contingency budgets

Kreps I, Problem 16.4, p.433. With two consumers, two dates, one state and no securities,
Alice does not value terminal consumption and discards her terminal endowment. Bob values
both dates. All of Assumption 16.1' holds, but Alice's terminal budget is strict.
-/

namespace Kreps.TimeAndUncertainty

/-- The two-date, one-state financial structure without securities. -/
def slackSecurities : Securities (Fin 2) (Fin 0) where
  predecessor n := if n = 0 then none else some 0
  trades _ _ := False
  price _ _ := 0
  dividend _ _ := 0

/-- Alice values date0 only; Bob values both dates. -/
def slackUtility (h : Fin 2) (x : Fin 2 → Fin 1 → ℝ) : ℝ :=
  x 0 0 + if h = 0 then 0 else x 1 0

/-- Alice has one unit at each date; Bob has one unit only at date0. -/
def slackEndowment (h n : Fin 2) (_ : Fin 1) : ℝ := if n = 0 ∨ h = 0 then 1 else 0

/-- Both consumers choose one unit at date0 and zero at date1. -/
def slackConsumption (_ n : Fin 2) (_ : Fin 1) : ℝ := if n = 0 then 1 else 0

/-- Every consumer in the counterexample has continuous, nondecreasing utility. -/
theorem slackUtility_regular (h : Fin 2) :
    Continuous (slackUtility h) ∧ Monotone (slackUtility h) := by
  constructor
  · unfold slackUtility
    split_ifs <;> fun_prop
  · intro x z hxz
    unfold slackUtility
    split_ifs
    · exact add_le_add (hxz 0 0) le_rfl
    · exact add_le_add (hxz 0 0) (hxz 1 0)

/-- Both consumers are locally insatiable on the full nonnegative consumption space. -/
theorem slackUtility_lns (h : Fin 2) : BundleLNS (slackUtility h) := by
  intro x hx ε hε
  let z : Fin 2 → Fin 1 → ℝ := fun n k => x n k + ε / 2
  refine ⟨z, fun n k => add_nonneg (hx n k) (by linarith), ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro n
    apply (dist_pi_lt_iff hε).mpr
    intro k
    simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · dsimp [slackUtility, z]
    split_ifs <;> linarith

/-- Bob alone witnesses global insatiability separately at each contingency. -/
theorem slackUtility_contingency (n : Fin 2) : ContingencyInsatiable (slackUtility 1) n := by
  intro x hx
  let z : Fin 2 → Fin 1 → ℝ := fun m k => x m k + if m = n then 1 else 0
  refine ⟨z, fun m k => ?_, fun m hm => ?_, ?_⟩
  · dsimp [z]
    split_ifs <;> linarith [hx m k]
  · funext k
    simp [z, hm]
  · fin_cases n <;> simp [slackUtility, z]

/-- The counterexample satisfies precisely the consumer assumptions maintained in §16.4. -/
theorem slack_regularConsumers : RegularConsumers slackUtility :=
  ⟨fun h => ⟨(slackUtility_regular h).1.continuousOn,
    (slackUtility_regular h).2.monotoneOn _, slackUtility_lns h⟩,
    fun n => ⟨1, slackUtility_contingency n⟩⟩

/-- The displayed consumption and zero trading plans form an actual EPPPE. -/
theorem slack_epppe : EPPPE slackSecurities slackUtility slackEndowment
    (fun _ _ => 1) slackConsumption (fun _ => 0) := by
  refine ⟨fun _ _ => by norm_num, fun h => ?_, fun h z v hv => ?_,
    fun n k => ?_, fun _ s => Fin.elim0 s⟩
  · refine ⟨legitimate_zero slackSecurities, fun n k => ?_, fun n => ?_⟩
    · simp [slackConsumption]
      split_ifs <;> norm_num
    · fin_cases h <;> fin_cases n <;>
        simp [slackConsumption, slackEndowment, dotProduct, transfer]
  · have h0 := hv.2.2 0
    have h1 := hv.2.2 1
    fin_cases h <;>
      simp [slackUtility, slackConsumption, slackEndowment, dotProduct,
        transfer] at h0 h1 ⊢ <;> linarith
  · fin_cases n <;> simp [slackConsumption, slackEndowment]

/-- **Problem 16.4, counterexample:** Alice's date1 budget is strict despite equilibrium
and all maintained consumer assumptions. -/
theorem problem_16_4_counterexample :
    RegularConsumers slackUtility ∧
      EPPPE slackSecurities slackUtility slackEndowment (fun _ _ => 1)
        slackConsumption (fun _ => 0) ∧
      (∑ k : Fin 1, (1 : ℝ) * slackConsumption 0 1 k) <
        (∑ k : Fin 1, (1 : ℝ) * slackEndowment 0 1 k) + transfer slackSecurities 0 1 := by
  refine ⟨slack_regularConsumers, slack_epppe, ?_⟩
  norm_num [slackConsumption, slackEndowment, transfer, Fin.sum_univ_one]

variable {N S K H : Type*} [Fintype K] [Fintype S] [Fintype H]

/-- A sufficient refinement: local insatiability using consumption at this node alone. -/
def ContingencyLNS (u : (N → K → ℝ) → ℝ) (n : N) : Prop :=
  ∀ x, NonnegativeBundle x → ∀ ε > 0, ∃ z, NonnegativeBundle z ∧
    (∀ m, m ≠ n → z m = x m) ∧ dist (z n) (x n) < ε ∧ u x < u z

/-- **Problem 16.4, sufficient condition:** node-specific local insatiability forces
that node's budget to bind, with the original portfolio unchanged. -/
theorem problem_16_4_budget_binds {A : Securities N S}
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ}
    {r : N → K → ℝ} {y : H → N → S → ℝ} (he : EPPPE A u e r x y)
    (h : H) (n : N) (hl : ContingencyLNS (u h) n) :
    r n ⬝ᵥ x h n = r n ⬝ᵥ e h n + transfer A (y h) n := by
  have hle := (he.feasible h).2.2 n
  by_contra hn
  have hlt := lt_of_le_of_ne hle hn
  have hop : IsOpen {v : K → ℝ | r n ⬝ᵥ v < r n ⬝ᵥ e h n + transfer A (y h) n} :=
    isOpen_lt (dotLinear (r n)).continuous_of_finiteDimensional continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hop (x h n) hlt
  obtain ⟨z, hz, hsame, hdist, hu⟩ := hl (x h) (he.feasible h).2.1 ε hε
  have hf : FeasiblePlan A r (e h) z (y h) := by
    refine ⟨(he.feasible h).1, hz, fun m => ?_⟩
    by_cases hm : m = n
    · subst m
      exact (hb hdist).le
    · rw [hsame m hm]
      exact (he.feasible h).2.2 m
  exact (not_lt_of_ge (he.optimal h z (y h) hf)) hu

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite event trees and ancestral holdings

Kreps I, §16.1 and Lemma 16.11, pp. 386–388 and 411–412. The primitive tree data
consist of the root, immediate predecessor, and a decreasing date rank. Acyclicity and
ancestral decompositions are proved from these data, not assumed as pricing identities.
-/

namespace Kreps.TimeAndUncertainty

variable {N : Type*}

/-- The immediate-predecessor representation of a finite information tree. -/
structure EventTree (N : Type*) where
  root : N
  predecessor : N → Option N
  date : N → ℕ
  root_predecessor : predecessor root = none
  root_unique : ∀ n, predecessor n = none → n = root
  earlier : ∀ n p, predecessor n = some p → date p < date n

/-- A node's ancestry, ordered from that node back to the root. -/
def ancestry (T : EventTree N) (n : N) : List N :=
  n :: (match _h : T.predecessor n with
    | none => []
    | some p => ancestry T p)
termination_by T.date n
decreasing_by exact T.earlier n p _h

/-- At the root, the ancestry consists solely of the root. -/
theorem ancestry_root (T : EventTree N) : ancestry T T.root = [T.root] := by
  rw [ancestry, T.root_predecessor]

/-- At a nonroot node, ancestry consists of that node and its predecessor's ancestry. -/
theorem ancestry_step (T : EventTree N) {n p : N} (h : T.predecessor n = some p) :
    ancestry T n = n :: ancestry T p := by
  rw [ancestry, h]

/-- Every ancestor has date no later than its descendant. -/
theorem ancestor_date_le (T : EventTree N) {n m : N} (h : m ∈ ancestry T n) :
    T.date m ≤ T.date n := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    cases hp : T.predecessor n with
    | none =>
      have hn := T.root_unique n hp
      subst n
      have hm : m = T.root := by simpa [ancestry_root] using h
      rw [hm]
    | some p =>
      rw [ancestry_step T hp, List.mem_cons] at h
      rcases h with he | hm
      · subst m
        exact le_rfl
      · exact (ih p (T.earlier n p hp) hm).trans (T.earlier n p hp).le

/-- No node can occur in its predecessor's ancestry. -/
theorem not_mem_predecessor_ancestry (T : EventTree N) {n p : N}
    (h : T.predecessor n = some p) : n ∉ ancestry T p := by
  intro hn
  exact (not_le_of_gt (T.earlier n p h)) (ancestor_date_le T hn)

/-- A node's ancestry never repeats a contingency. -/
theorem ancestry_nodup (T : EventTree N) (n : N) : (ancestry T n).Nodup := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    rw [ancestry]
    cases hp : T.predecessor n with
    | none => simp
    | some p =>
      exact List.nodup_cons.mpr ⟨not_mem_predecessor_ancestry T hp, ih p (T.earlier n p hp)⟩

/-- Every node is in its own ancestry. -/
theorem self_mem_ancestry (T : EventTree N) (n : N) : n ∈ ancestry T n := by
  rw [ancestry]
  exact List.mem_cons_self

/-- Strict descendants are the successor contingencies appearing in formula (16.4). -/
def StrictDescendant (T : EventTree N) (n m : N) : Prop := n ∈ ancestry T m ∧ n ≠ m

/-- Strict ancestry at a node is precisely ancestry at its immediate predecessor. -/
theorem strictDescendant_step (T : EventTree N) {m p : N}
    (h : T.predecessor m = some p) (n : N) :
    StrictDescendant T n m ↔ n ∈ ancestry T p := by
  rw [StrictDescendant, ancestry_step T h, List.mem_cons]
  constructor
  · rintro ⟨he | hm, hn⟩
    · exact (hn he).elim
    · exact hm
  · intro hn
    refine ⟨Or.inr hn, ?_⟩
    rintro rfl
    exact not_mem_predecessor_ancestry T h hn

/-- There are no strict ancestors of a root. -/
theorem not_strictDescendant_root (T : EventTree N) (n : N) :
    ¬ StrictDescendant T n T.root := by
  simp [StrictDescendant, ancestry_root]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# From information partitions to a predecessor tree

Kreps I, §16.1, pp. 386–388. The tree used in the security-pricing proofs is built
from the primitive refining information partitions. No descendant or pricing identities
are imposed as extra axioms on the information structure.
-/

namespace Kreps.TimeAndUncertainty

variable {Ω : Type*} {T : ℕ}

/-- The preceding date, available for each positive date. -/
def precedingDate (t : Fin (T + 1)) : Fin (T + 1) :=
  ⟨t.val - 1, (Nat.sub_le _ _).trans_lt t.isLt⟩

/-- The preceding date is weakly earlier, including the convention at date0. -/
theorem precedingDate_le (t : Fin (T + 1)) : precedingDate t ≤ t := Nat.sub_le _ _

/-- At a positive date, the preceding date is strictly earlier. -/
theorem precedingDate_lt {t : Fin (T + 1)} (h : 0 < t.val) : precedingDate t < t := by
  change t.val - 1 < t.val
  omega

/-- The unique immediate predecessor obtained by passing to the preceding information cell. -/
def informationPredecessor (I : InformationStructure Ω T) (f : Contingency I) :
    Option (Contingency I) :=
  if 0 < f.1.val then
    some ⟨precedingDate f.1, ancestor I (precedingDate_le f.1) f.2⟩
  else none

/-- A date0 contingency has no predecessor. -/
theorem informationPredecessor_root (I : InformationStructure Ω T) (ω : Ω) :
    informationPredecessor I ⟨0, Quotient.mk _ ω⟩ = none := by
  simp [informationPredecessor]

/-- Every contingency with no predecessor is the unique initial information cell. -/
theorem informationPredecessor_none (I : InformationStructure Ω T) (ω : Ω)
    (f : Contingency I) (h : informationPredecessor I f = none) :
    f = ⟨0, Quotient.mk _ ω⟩ := by
  rcases f with ⟨t, q⟩
  have ht : t = 0 := by
    by_contra ht
    have hp : 0 < t.val := by
      have : t.val ≠ 0 := fun he => ht (Fin.ext he)
      omega
    simp [informationPredecessor, hp] at h
  subst t
  congr 1
  exact initial_unique I q (Quotient.mk _ ω)

/-- The predecessor constructed from information partitions has strictly smaller date. -/
theorem informationPredecessor_earlier (I : InformationStructure Ω T)
    (f g : Contingency I) (h : informationPredecessor I f = some g) : g.1.val < f.1.val := by
  unfold informationPredecessor at h
  split_ifs at h with hp
  · have he := Option.some.inj h
    rw [← he]
    exact precedingDate_lt hp

/-- The book's information partitions produce the exact event-tree primitives used in
Lemma 16.11. The arbitrary state chooses a representative of the unique root cell only. -/
def informationEventTree (I : InformationStructure Ω T) (ω : Ω) : EventTree (Contingency I) where
  root := ⟨0, Quotient.mk _ ω⟩
  predecessor := informationPredecessor I
  date := fun f => f.1.val
  root_predecessor := informationPredecessor_root I ω
  root_unique := informationPredecessor_none I ω
  earlier := informationPredecessor_earlier I

/-- The root information contingency does not depend on which state represents its cell. -/
theorem informationEventTree_root_independent (I : InformationStructure Ω T) (ω ν : Ω) :
    (informationEventTree I ω).root = (informationEventTree I ν).root := by
  change (⟨0, Quotient.mk _ ω⟩ : Contingency I) = ⟨0, Quotient.mk _ ν⟩
  congr 1
  exact initial_unique I _ _

/-- Finite states and a finite time horizon yield a finite contingent-commodity index set. -/
theorem contingency_finite [Finite Ω] (I : InformationStructure Ω T) : Finite (Contingency I) := by
  infer_instance

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Summing cash flows on an event tree

Kreps I, Lemma 16.11 and Problem 16.5, pp. 411–412 and 433. Holdings telescope into
past changes. Exchanging the finite sums then expresses the value of all cash flows
in terms of each trading increment and the strictly future dividends of that security.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- The change in holdings at a node, after paying inherited dividends. -/
def positionChange (A : Securities N S) (y : N → S → ℝ) (n : N) (s : S) : ℝ :=
  y n s - inherited A y n s

/-- A legitimate plan has zero position change where a security cannot trade. -/
theorem positionChange_zero {A : Securities N S} {y : N → S → ℝ}
    (hy : Legitimate A y) {n : N} {s : S} (h : ¬ A.trades n s) :
    positionChange A y n s = 0 := by
  simp [positionChange, hy n s h]

/-- Holdings telescope into changes along the actual ancestral chain. -/
theorem positionChange_sum_ancestry [DecidableEq N] (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (y : N → S → ℝ) (n : N) (s : S) :
    ∑ m ∈ (ancestry T n).toFinset, positionChange A y m s = y n s := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    cases hp : T.predecessor n with
    | none =>
      have hn := T.root_unique n hp
      subst n
      simp [ancestry_root, positionChange, inherited, ht, T.root_predecessor]
    | some p =>
      have hn : n ∉ (ancestry T p).toFinset := by
        simpa using not_mem_predecessor_ancestry T hp
      rw [ancestry_step T hp, List.toFinset_cons, Finset.sum_insert hn,
        ih p (T.earlier n p hp)]
      simp [positionChange, inherited, ht, hp]

variable [Fintype N]

open Classical in
/-- Inherited holdings sum precisely the changes at strict predecessor contingencies. -/
theorem inherited_eq_sum (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (y : N → S → ℝ) (n : N) (s : S) :
    inherited A y n s = ∑ m, if StrictDescendant T m n then positionChange A y m s else 0 := by
  classical
  cases hp : T.predecessor n with
  | none =>
    have hn := T.root_unique n hp
    subst n
    simp [inherited, ht, T.root_predecessor, not_strictDescendant_root]
  | some p =>
    simp only [inherited, ht, hp, Option.elim_some, strictDescendant_step T hp]
    rw [← positionChange_sum_ancestry T A ht y p s]
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp

/-- The undiscounted state-price value of strictly future dividends. -/
noncomputable def futureDividendValue (T : EventTree N) (A : Securities N S)
    (π : N → ℝ) (n : N) (s : S) : ℝ := by
  classical
  exact ∑ m, if StrictDescendant T n m then π m * A.dividend m s else 0

/-- Formula (16.4): divide future dividend value by the current contingency price. -/
noncomputable def presentValuePrice (T : EventTree N) (A : Securities N S)
    (π : N → ℝ) (n : N) (s : S) : ℝ := futureDividendValue T A π n s / π n

/-- Reordering dividend payments by the trades that created the inherited positions. -/
theorem weighted_inherited_dividends (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (π : N → ℝ) (y : N → S → ℝ) (s : S) :
    (∑ n, π n * (inherited A y n s * A.dividend n s)) =
      ∑ m, positionChange A y m s * futureDividendValue T A π m s := by
  classical
  simp only [inherited_eq_sum T A ht, futureDividendValue, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> ring

variable [Fintype S]

/-- The finite-tree telescoping identity behind Lemma 16.11 and Problem 16.5. -/
theorem transfer_presentValue_identity (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (π : N → ℝ) (y : N → S → ℝ) :
    π ⬝ᵥ transfer A y = ∑ n, ∑ s, positionChange A y n s *
      (futureDividendValue T A π n s - π n * A.price n s) := by
  classical
  calc
    π ⬝ᵥ transfer A y = ∑ s, ((∑ n, π n * (inherited A y n s * A.dividend n s)) -
        ∑ n, π n * A.price n s * positionChange A y n s) := by
      simp only [dotProduct, transfer, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro n _
      unfold positionChange
      ring
    _ = ∑ s, ∑ n, positionChange A y n s *
        (futureDividendValue T A π n s - π n * A.price n s) := by
      simp only [weighted_inherited_dividends T A ht, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := Finset.sum_comm

/-- **Lemma 16.11(b), orthogonality:** the source's present-value formula prices every
legitimate portfolio at zero, even when securities trade only at selected contingencies. -/
theorem presentValue_pricing (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n)
    (hq : ∀ n s, A.trades n s → A.price n s = presentValuePrice T A π n s) :
    π ∈ PricingVectors (transferSpace A) := by
  refine ⟨hπ, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_transferSpace A x).mp hx
  rw [transfer_presentValue_identity T A ht]
  apply Finset.sum_eq_zero
  intro n _
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : A.trades n s
  · rw [hq n s h, presentValuePrice, mul_div_cancel₀ _ (hπ n).ne', sub_self, mul_zero]
  · rw [positionChange_zero hy h, zero_mul]

/-- **Lemma 16.11(b):** the present-value construction gives an economically viable market. -/
theorem lemma_16_11b (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n)
    (hq : ∀ n s, A.trades n s → A.price n s = presentValuePrice T A π n s) :
    Viable A ∧ π ∈ PricingVectors (transferSpace A) := by
  let : Nonempty N := ⟨T.root⟩
  have hp := presentValue_pricing T A ht hπ hq
  exact ⟨viable_of_pricing hp, hp⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Viable security prices equal the present value of future dividends

Kreps I, Lemma 16.11(a) and Problem 16.5, pp. 411–412 and 433. Buying one unit
at a trading contingency and holding it through every successor is a legitimate plan.
Its state-price value gives formula (16.4), including zero-value defunct securities.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

open Classical in
/-- Buy one unit of a security at `n`, then retain it throughout that node's subtree. -/
noncomputable def buyAndHold (T : EventTree N) (n : N) (s : S) (m : N) (t : S) : ℝ :=
  if t = s ∧ n ∈ ancestry T m then 1 else 0

open Classical in
/-- The buy-and-hold plan changes its position exactly once. -/
theorem buyAndHold_change (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (s t : S) :
    positionChange A (buyAndHold T n s) m t = if m = n ∧ t = s then 1 else 0 := by
  by_cases hs : t = s
  · subst t
    cases hp : T.predecessor m with
    | none =>
      have hm := T.root_unique m hp
      subst m
      simp [positionChange, inherited, ht, T.root_predecessor, buyAndHold, ancestry_root,
        eq_comm]
    | some p =>
      by_cases hm : n = m
      · subst n
        have hn := not_mem_predecessor_ancestry T hp
        simp [positionChange, inherited, ht, hp, buyAndHold, self_mem_ancestry, hn]
      · simp [positionChange, inherited, ht, hp, buyAndHold, ancestry_step T hp,
          hm, Ne.symm hm]
  · unfold positionChange inherited
    rw [ht]
    cases T.predecessor m <;> simp [buyAndHold, hs]

/-- Buying at a permitted trading contingency and never changing the position is legitimate. -/
theorem buyAndHold_legitimate (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {n : N} {s : S} (h : A.trades n s) :
    Legitimate A (buyAndHold T n s) := by
  classical
  intro m t hmt
  apply sub_eq_zero.mp
  change positionChange A (buyAndHold T n s) m t = 0
  rw [buyAndHold_change T A ht]
  split_ifs with he
  · rcases he with ⟨rfl, rfl⟩
    exact (hmt h).elim
  · rfl

variable [Fintype N] [Fintype S]

/-- **Lemma 16.11(a), formula (16.4):** every positive pricing vector gives the same
present-value price for each security at every contingency where it trades. -/
theorem lemma_16_11a_formula (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) {n : N} {s : S} (h : A.trades n s) :
    A.price n s = presentValuePrice T A π n s := by
  classical
  have hy := buyAndHold_legitimate T A ht h
  have he := hπ.2 _ ((mem_transferSpace A _).mpr ⟨buyAndHold T n s, hy, rfl⟩)
  rw [transfer_presentValue_identity T A ht] at he
  simp [buyAndHold_change T A ht, ite_and, Finset.sum_ite_irrel] at he
  unfold presentValuePrice
  apply (eq_div_iff (hπ.1 n).ne').mpr
  linarith

omit [Fintype S] in
/-- A nonnegative dividend stream has positive future value exactly when some strict
successor pays a positive dividend; no positive payout is required at the current node. -/
theorem futureDividendValue_pos_iff (T : EventTree N) (A : Securities N S)
    {π : N → ℝ} (hπ : ∀ n, 0 < π n) (hd : ∀ n s, 0 ≤ A.dividend n s) (n : N) (s : S) :
    0 < futureDividendValue T A π n s ↔
      ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s := by
  classical
  have hn : ∀ m ∈ (Finset.univ : Finset N),
      0 ≤ if StrictDescendant T n m then π m * A.dividend m s else 0 := by
    intro m _
    split_ifs
    · exact mul_nonneg (hπ m).le (hd m s)
    · exact le_rfl
  rw [futureDividendValue, Finset.sum_pos_iff_of_nonneg hn]
  constructor
  · rintro ⟨m, _, hm⟩
    by_cases h : StrictDescendant T n m
    · refine ⟨m, h, ?_⟩
      simp only [h, ite_true] at hm
      exact (mul_pos_iff_of_pos_left (hπ m)).mp hm
    · simp [h] at hm
  · rintro ⟨m, hm, hdpos⟩
    exact ⟨m, Finset.mem_univ m, by simp [hm, mul_pos (hπ m) hdpos]⟩

/-- **Lemma 16.11(a), positivity:** a viable security has positive price precisely
when it pays at some strict successor. Defunct securities have zero value. -/
theorem lemma_16_11a_positive (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hv : Viable A)
    (hd : ∀ n s, 0 ≤ A.dividend n s) {n : N} {s : S} (h : A.trades n s) :
    0 < A.price n s ↔ ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s := by
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  rw [lemma_16_11a_formula T A ht hπ h, presentValuePrice,
    div_pos_iff_of_pos_right (hπ.1 n)]
  exact futureDividendValue_pos_iff T A hπ.1 hd n s

/-- Formula (16.4) implies nonnegative prices at all trading contingencies. -/
theorem viable_security_price_nonnegative (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hv : Viable A)
    (hd : ∀ n s, 0 ≤ A.dividend n s) {n : N} {s : S} (h : A.trades n s) :
    0 ≤ A.price n s := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  rw [lemma_16_11a_formula T A ht hπ h, presentValuePrice]
  apply div_nonneg _ (hπ.1 n).le
  apply Finset.sum_nonneg
  intro m _
  split_ifs
  · exact mul_nonneg (hπ.1 m).le (hd m s)
  · exact le_rfl

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Constructing equilibrium portfolios under complete markets

Kreps I, Proposition 16.12, pp. 412–413. Local insatiability gives Walras' law.
The required wealth transfers then sum to zero. A portfolio correction assigned to
one consumer clears every security market while retaining every consumer's transfers.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

/-- Preimages of a zero-sum family can themselves be chosen to sum to zero. -/
theorem zeroSum_preimages {H V W : Type*} [Fintype H] [Nonempty H]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (x : H → W) (hx : ∀ h, x h ∈ LinearMap.range L)
    (hs : ∑ h, x h = 0) : ∃ y : H → V, (∀ h, L (y h) = x h) ∧ ∑ h, y h = 0 := by
  classical
  choose v hv using hx
  obtain ⟨h₀⟩ := ‹Nonempty H›
  let total := ∑ h, v h
  have ht : L total = 0 := by simp [total, map_sum, hv, hs]
  let y : H → V := fun h => v h - if h = h₀ then total else 0
  refine ⟨y, fun h => ?_, ?_⟩
  · dsimp [y]
    rw [map_sub]
    split_ifs <;> simp [hv, ht]
  · simp [y, Finset.sum_sub_distrib, total]

variable {N K H S : Type*} [Fintype N] [Fintype K] [Fintype H] [Fintype S]

/-- Contingent-bundle valuation is continuous. -/
theorem contingentValue_continuous (p : N → K → ℝ) : Continuous (contingentValue p) := by
  unfold contingentValue
  apply continuous_finsetSum
  intro n _
  exact (dotLinear (p n)).continuous_of_finiteDimensional.comp (continuous_apply n)

/-- The full contingent-commodity budget binds under ordinary local insatiability. -/
theorem walrasian_budget_equality {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {p : N → K → ℝ} (he : WalrasianExchange u e p x)
    (hl : ∀ h, BundleLNS (u h)) (h : H) :
    contingentValue p (x h) = contingentValue p (e h) := by
  by_contra hn
  have hlt := lt_of_le_of_ne (he.budget h) hn
  have hop : IsOpen {z | contingentValue p z < contingentValue p (e h)} :=
    isOpen_lt (contingentValue_continuous p) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hop (x h) hlt
  obtain ⟨z, hz, hd, hu⟩ := hl h (x h) (he.consumption_nonnegative h) ε hε
  exact (not_lt_of_ge (he.optimal h z hz (hb hd).le)) hu

/-- Nonpositive contingency excess expenditures with zero positive weighted sum each vanish. -/
theorem weighted_zero_of_nonpositive {π c : N → ℝ} (hπ : ∀ n, 0 < π n)
    (hc : ∀ n, c n ≤ 0) (hs : π ⬝ᵥ c = 0) : c = 0 := by
  funext n
  have hn := (Finset.sum_eq_zero_iff_of_nonpos
    (fun m (_ : m ∈ Finset.univ) => mul_nonpos_of_nonneg_of_nonpos (hπ m).le (hc m))).mp hs
      n (Finset.mem_univ n)
  exact (mul_eq_zero.mp hn).resolve_left (hπ n).ne'

/-- Required spot-market transfers sum to zero when Walrasian budgets bind. -/
theorem required_transfers_sum_zero {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {r : N → K → ℝ} {π : N → ℝ}
    (hπ : ∀ n, 0 < π n) (hr : ∀ n k, 0 ≤ r n k)
    (he : WalrasianExchange u e (fun n k => π n * r n k) x)
    (hl : ∀ h, BundleLNS (u h)) :
    (∑ h, fun n => r n ⬝ᵥ (x h n - e h n)) = 0 := by
  apply weighted_zero_of_nonpositive hπ
  · intro n
    simp only [Finset.sum_apply, dotProduct, Pi.sub_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro k _
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (he.clearing n k) (hr n k))
  · rw [dotProduct_sum]
    apply Finset.sum_eq_zero
    intro h _
    rw [← contingentValue_sub, walrasian_budget_equality he hl h, sub_self]

/-- Construct an EPPPE at any fixed viable complete security market and its positive
state prices, from the corresponding Walrasian allocation. -/
theorem walrasian_to_epppe [Nonempty N] [Nonempty H] {A : Securities N S}
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : finrank ℝ (transferSpace A) = Fintype.card N - 1)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {r : N → K → ℝ}
    (hr : ∀ n k, 0 ≤ r n k)
    (he : WalrasianExchange u e (fun n k => π n * r n k) x)
    (hl : ∀ h, BundleLNS (u h)) : ∃ y, EPPPE A u e r x y := by
  classical
  let m : H → N → ℝ := fun h n => r n ⬝ᵥ (x h n - e h n)
  let L : tradingSpace A →ₗ[ℝ] (N → ℝ) :=
    (transferLinear A).comp (tradingSpace A).subtype
  have hm : ∀ h, m h ∈ LinearMap.range L := by
    intro h
    have hv : π ⬝ᵥ m h = 0 := by
      change π ⬝ᵥ (fun n => r n ⬝ᵥ (x h n - e h n)) = 0
      rw [← contingentValue_sub, walrasian_budget_equality he hl h, sub_self]
    have hmem := (complete_mem_iff hπ hd (m h)).mpr hv
    obtain ⟨v, hv, hvm⟩ := (mem_transferSpace A (m h)).mp hmem
    exact ⟨⟨v, hv⟩, hvm⟩
  obtain ⟨v, hv, hsum⟩ := zeroSum_preimages L m hm
    (required_transfers_sum_zero hπ.1 hr he hl)
  let y : H → N → S → ℝ := fun h => (v h).val
  have htrans : ∀ h, transfer A (y h) = m h := hv
  refine ⟨y, hr, fun h => ?_, fun h z w hw => ?_, he.clearing, fun n s => ?_⟩
  · refine ⟨(v h).property, he.consumption_nonnegative h, fun n => ?_⟩
    rw [htrans]
    dsimp [m]
    rw [dotProduct_sub]
    linarith
  · have hb := ((feasiblePlan_iff_consolidated hπ hd r (e h) z).mp ⟨w, hw⟩).2
    rw [← contingentValue_sub] at hb
    exact he.optimal h z hw.2.1 (by linarith)
  · have hs := congrArg (fun z : tradingSpace A => (z.val n s)) hsum
    simpa [y] using hs

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The complete-markets equilibrium equivalence

Kreps I, Proposition 16.12, pp. 412–413. Security prices are constructed from strictly
positive state prices by Lemma 16.11, and market-clearing portfolios are constructed
from Walrasian allocations. Completeness is required at every viable price system,
exactly as in the book.
-/

namespace Kreps.TimeAndUncertainty

open Module

variable {N S : Type*}

/-- Change security prices while holding dividends, trading opportunities and the tree fixed. -/
def reprice (A : Securities N S) (q : N → S → ℝ) : Securities N S := {A with price := q}

variable [Fintype N] [Fintype S]

omit [Fintype S] in
/-- Changing quoted prices leaves the present value of the specified dividends unchanged. -/
theorem futureDividendValue_reprice (T : EventTree N) (A : Securities N S)
    (q : N → S → ℝ) (π : N → ℝ) (n : N) (s : S) :
    futureDividendValue T (reprice A q) π n s = futureDividendValue T A π n s := rfl

/-- The present-value construction supplies viable prices for every financial security structure. -/
theorem presentValue_market (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    Viable (reprice A (presentValuePrice T A π)) ∧
      π ∈ PricingVectors (transferSpace (reprice A (presentValuePrice T A π))) := by
  apply lemma_16_11b T (reprice A (presentValuePrice T A π)) ht hπ
  intro n s _
  rfl

/-- The hypothesis of Proposition 16.12: the security structure is complete at every
viable price system, not just at a presupposed equilibrium. -/
def UniversallyComplete (A : Securities N S) : Prop :=
  ∀ q : N → S → ℝ, Viable (reprice A q) →
    finrank ℝ (transferSpace (reprice A q)) = Fintype.card N - 1

variable {K H : Type*} [Fintype K] [Fintype H] [Nonempty H]

/-- **Proposition 16.12:** the sets of EPPPE consumption allocations and Walrasian
consumption allocations coincide when every viable price system gives complete markets. -/
theorem proposition_16_12 (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hcomplete : UniversallyComplete A)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ}
    (hu : RegularConsumers u) :
    (∃ (q : N → S → ℝ) (r : N → K → ℝ) (y : H → N → S → ℝ),
      EPPPE (reprice A q) u e r x y) ↔
    ∃ p : N → K → ℝ, WalrasianExchange u e p x := by
  let : Nonempty N := ⟨T.root⟩
  constructor
  · rintro ⟨q, r, y, he⟩
    have hv := (proposition_16_8b (reprice A q)).1.mpr (epppe_noArbitrage he hu.2)
    obtain ⟨π, _, hp⟩ := proposition_16_9b he hu.2 (hcomplete q hv)
    exact ⟨fun n k => π n * r n k, hp⟩
  · rintro ⟨p, hp⟩
    let π : N → ℝ := fun _ => 1
    let q := presentValuePrice T A π
    have hπ : ∀ n, 0 < π n := fun _ => zero_lt_one
    obtain ⟨hv, hprices⟩ := presentValue_market T A ht hπ
    have hwal : WalrasianExchange u e (fun n k => π n * p n k) x := by
      simpa only [π, one_mul] using hp
    obtain ⟨y, hy⟩ := walrasian_to_epppe hprices (hcomplete q hv)
      hp.price_nonnegative hwal (fun h => (hu.1 h).2.2)
    exact ⟨q, p, y, hy⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Literal contingent wheat-futures budgets

Kreps I, Definition 16.3 and Proposition 16.4, pp. 393–398. `none` is the initial
contingency and `some n` ranges over arbitrary finitely many future contingencies.
The positions have unrestricted signs. The exact two lines of (16.1) are equivalent
to the all-at-once budget at the book's rescaled prices. The constructive reverse
implication gives the literal net-expenditure divided by wheat-price portfolio.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K] [Fintype H]

/-- Definition 16.3(e): root purchases plus futures costs, and every future spot budget. -/
def FuturesBudget (w : K) (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) (y : N → ℝ) : Prop :=
  NonnegativeBundle x ∧
    r none ⬝ᵥ x none + q ⬝ᵥ y ≤ r none ⬝ᵥ e none ∧
      ∀ n, r (some n) ⬝ᵥ x (some n) ≤
        r (some n) ⬝ᵥ e (some n) + r (some n) w * y n

/-- Proposition 16.4: future spot prices multiplied by the futures-to-wheat-price ratio. -/
noncomputable def FuturesPrices (w : K) (r : Option N → K → ℝ) (q : N → ℝ) : Option N → K → ℝ
  | none => r none
  | some n => (q n / r (some n) w) • r (some n)

/-- Proposition 16.4: the literal net-expenditure divided by wheat-price position. -/
noncomputable def FuturesPosition (w : K) (r : Option N → K → ℝ)
    (e x : Option N → K → ℝ) (n : N) : ℝ :=
  (r (some n) ⬝ᵥ (x (some n) - e (some n))) / r (some n) w

/-- Split the all-at-once bundle value into its root and future-contingency terms. -/
theorem futures_value (w : K) (r : Option N → K → ℝ) (q : N → ℝ)
    (x : Option N → K → ℝ) :
    contingentValue (FuturesPrices w r q) x =
      r none ⬝ᵥ x none + ∑ n, q n / r (some n) w * (r (some n) ⬝ᵥ x (some n)) := by
  simp [contingentValue, Fintype.sum_option, FuturesPrices, smul_dotProduct]

/-- The canonical futures portfolio accounts for exactly the present value of net trades. -/
theorem futures_net_value (w : K) (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) :
    contingentValue (FuturesPrices w r q) x - contingentValue (FuturesPrices w r q) e =
      r none ⬝ᵥ x none - r none ⬝ᵥ e none + q ⬝ᵥ FuturesPosition w r e x := by
  rw [futures_value, futures_value]
  have hd : q ⬝ᵥ FuturesPosition w r e x =
      ∑ n, q n / r (some n) w *
        (r (some n) ⬝ᵥ x (some n) - r (some n) ⬝ᵥ e (some n)) := by
    apply Finset.sum_congr rfl
    intro n _
    dsimp [FuturesPosition]
    rw [dotProduct_sub]
    ring
  rw [hd]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

/-- Every feasible futures plan satisfies the associated all-at-once budget. -/
theorem futures_budget_implies_consolidated {w : K} {r : Option N → K → ℝ} {q : N → ℝ}
    (hw : ∀ n, 0 < r (some n) w) (hq : ∀ n, 0 ≤ q n)
    {e x : Option N → K → ℝ} {y : N → ℝ} (hb : FuturesBudget w r q e x y) :
    contingentValue (FuturesPrices w r q) x ≤ contingentValue (FuturesPrices w r q) e := by
  have hy : ∀ n, FuturesPosition w r e x n ≤ y n := by
    intro n
    rw [FuturesPosition, div_le_iff₀ (hw n), dotProduct_sub]
    linarith [hb.2.2 n]
  have hsum : q ⬝ᵥ FuturesPosition w r e x ≤ q ⬝ᵥ y :=
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hy n) (hq n)
  have hn := futures_net_value w r q e x
  linarith [hb.2.1]

/-- The canonical position finances every all-at-once affordable bundle. -/
theorem futures_position_feasible {w : K} {r : Option N → K → ℝ} {q : N → ℝ}
    (hw : ∀ n, 0 < r (some n) w) {e x : Option N → K → ℝ}
    (hx : NonnegativeBundle x)
    (hb : contingentValue (FuturesPrices w r q) x ≤ contingentValue (FuturesPrices w r q) e) :
    FuturesBudget w r q e x (FuturesPosition w r e x) := by
  refine ⟨hx, ?_, fun n => ?_⟩
  · linarith [futures_net_value w r q e x]
  · simp only [FuturesPosition, dotProduct_sub]
    rw [mul_div_cancel₀ _ (hw n).ne']
    linarith

/-- Both budget descriptions have exactly the same affordable consumption plans. -/
theorem futures_budget_iff {w : K} {r : Option N → K → ℝ} {q : N → ℝ}
    (hw : ∀ n, 0 < r (some n) w) (hq : ∀ n, 0 ≤ q n)
    (e x : Option N → K → ℝ) :
    (∃ y, FuturesBudget w r q e x y) ↔ NonnegativeBundle x ∧
      contingentValue (FuturesPrices w r q) x ≤ contingentValue (FuturesPrices w r q) e := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨hy.1, futures_budget_implies_consolidated hw hq hy⟩
  · rintro ⟨hx, hb⟩
    exact ⟨_, futures_position_feasible hw hx hb⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium correspondence for contingent wheat futures

Kreps I, Proposition 16.4, pp. 395–398, and Problem 16.1(c), p. 432. Both directions
use the exact price and portfolio formulas. Positive wheat and futures prices are
derived from the primitive contingency-wheat insatiability assumption. Walras' law
and market clearing prove exact zero-supply futures clearing. Independent positive
rescaling of future spot markets preserves budgets, prices and equilibrium allocations.
`WheatRegularConsumers` is the utility formulation of Assumption 16.1; its implication
to Assumption 16.1' is explicit. No arbitrary-commodity positivity is added.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K] [Fintype H]

/-- Assumption 16.1: improve utility by changing only wheat at the specified contingency. -/
def WheatInsatiable (u : (Option N → K → ℝ) → ℝ) (w : K) (n : Option N) : Prop :=
  ∀ x, NonnegativeBundle x → ∃ z, NonnegativeBundle z ∧
    (∀ m, m ≠ n → z m = x m) ∧ (∀ i, i ≠ w → z n i = x n i) ∧ u x < u z

variable (w : K) (u : H → (Option N → K → ℝ) → ℝ)
    (e : H → Option N → K → ℝ) (r : Option N → K → ℝ) (q : N → ℝ)
    (x : H → Option N → K → ℝ) (y : H → N → ℝ)

/-- Definition 16.3: nonnegative prices, optimal feasible plans and exact futures clearing. -/
structure FuturesEquilibrium : Prop where
  spot_nonnegative : ∀ n k, 0 ≤ r n k
  futures_nonnegative : ∀ n, 0 ≤ q n
  feasible : ∀ h, FuturesBudget w r q (e h) (x h) (y h)
  optimal : ∀ h z v, FuturesBudget w r q (e h) z v → u h z ≤ u h (x h)
  goods_clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k
  futures_clearing : ∀ n, ∑ h, y h n = 0

/-- Changing only a zero-priced coordinate leaves total spot expenditure unchanged. -/
theorem dot_eq_of_zero_price {p x z : K → ℝ} {w : K} (hp : p w = 0)
    (hz : ∀ i, i ≠ w → z i = x i) : p ⬝ᵥ z = p ⬝ᵥ x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = w
  · subst i; simp [hp]
  · rw [hz i hi]

/-- Problem 16.1(c): insatiability in contingency wheat excludes a zero spot price. -/
theorem futures_wheat_positive {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : FuturesEquilibrium w u e r q x y)
    (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n) (n : Option N) : 0 < r n w := by
  by_contra hn
  have hz0 : r n w = 0 := le_antisymm (le_of_not_gt hn) (he.spot_nonnegative n w)
  obtain ⟨h, hh⟩ := hi n
  obtain ⟨z, hz, hsame, hw, hbetter⟩ := hh (x h) (he.feasible h).1
  have hv : ∀ m, r m ⬝ᵥ z m = r m ⬝ᵥ x h m := by
    intro m
    by_cases hm : m = n
    · subst m; exact dot_eq_of_zero_price hz0 hw
    · rw [hsame m hm]
  have hf : FuturesBudget w r q (e h) z (y h) := by
    refine ⟨hz, ?_, fun m => ?_⟩
    · rw [hv]; exact (he.feasible h).2.1
    · rw [hv]; exact (he.feasible h).2.2 m
  exact (not_lt_of_ge (he.optimal h z (y h) hf)) hbetter

/-- Proposition 16.2, exchange case: every contingency wheat price is strictly positive. -/
theorem walrasian_wheat_positive {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (he : WalrasianExchange u e p x) (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n)
    (n : Option N) : 0 < p n w := by
  by_contra hn
  have hz0 : p n w = 0 := le_antisymm (le_of_not_gt hn) (he.price_nonnegative n w)
  obtain ⟨h, hh⟩ := hi n
  obtain ⟨z, hz, hsame, hw, hbetter⟩ := hh (x h) (he.consumption_nonnegative h)
  have hv : contingentValue p z = contingentValue p (x h) := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m = n
    · subst m; exact dot_eq_of_zero_price hz0 hw
    · rw [hsame m hm]
  exact (not_lt_of_ge (he.optimal h z hz (hv ▸ he.budget h))) hbetter

/-- Proposition 16.4, reverse direction, under only the needed insatiability hypotheses. -/
theorem futures_to_walrasian {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : FuturesEquilibrium w u e r q x y)
    (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n) :
    WalrasianExchange u e (FuturesPrices w r q) x := by
  have hw : ∀ n, 0 < r (some n) w := fun n => futures_wheat_positive he hi (some n)
  refine ⟨?_, fun h => (he.feasible h).1,
    fun h => futures_budget_implies_consolidated hw he.futures_nonnegative (he.feasible h),
    ?_, he.goods_clearing⟩
  · intro n k
    cases n with
    | none => exact he.spot_nonnegative none k
    | some n =>
      exact mul_nonneg (div_nonneg (he.futures_nonnegative n) (hw n).le)
        (he.spot_nonnegative (some n) k)
  · intro h z hz hb
    exact he.optimal h z _ (futures_position_feasible hw hz hb)

omit [Fintype N] [Fintype K] in
/-- The forward conversion recovers the original all-at-once price vector exactly. -/
theorem futuresPrices_of_wheat {w : K} {p : Option N → K → ℝ}
    (hp : ∀ n, 0 < p (some n) w) : FuturesPrices w p (fun n => p (some n) w) = p := by
  funext n
  cases n with
  | none => rfl
  | some n => simp [FuturesPrices, (hp n).ne']

/-- Proposition 16.4: construct the exact market-clearing futures positions. -/
theorem walrasian_to_futures {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h))
    (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n) :
    FuturesEquilibrium w u e p (fun n => p (some n) w) x
      (fun h => FuturesPosition w p (e h) (x h)) := by
  have hw : ∀ n, 0 < p (some n) w := fun n => walrasian_wheat_positive he hi (some n)
  have hp := futuresPrices_of_wheat hw
  refine ⟨he.price_nonnegative, fun n => (hw n).le, ?_, ?_, he.clearing, ?_⟩
  · intro h
    apply futures_position_feasible hw (he.consumption_nonnegative h)
    rw [hp]; exact he.budget h
  · intro h z v hv
    apply he.optimal h z hv.1
    have hb := futures_budget_implies_consolidated hw (fun n => (hw n).le) hv
    rwa [hp] at hb
  · intro n
    have hz : (∑ h, fun m => p m ⬝ᵥ (x h m - e h m)) = 0 := by
      apply required_transfers_sum_zero (π := fun _ => 1) (fun _ => one_pos)
        he.price_nonnegative
      · simpa only [one_mul] using he
      · exact hl
    have hz' := congrFun hz (some n)
    simp only [Finset.sum_apply, Pi.zero_apply] at hz'
    simp only [FuturesPosition, ← Finset.sum_div, hz', zero_div]


/-- Problem 16.1(c): a free futures contract would finance a strict improvement. -/
theorem futures_price_positive {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : FuturesEquilibrium w u e r q x y)
    (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n) (n : N) : 0 < q n := by
  classical
  by_contra hn
  have hq0 : q n = 0 := le_antisymm (le_of_not_gt hn) (he.futures_nonnegative n)
  have hrw := futures_wheat_positive he hi (some n)
  obtain ⟨h, hh⟩ := hi (some n)
  obtain ⟨z, hz, hsame, _, hbetter⟩ := hh (x h) (he.feasible h).1
  let d := (r (some n) ⬝ᵥ z (some n) - r (some n) ⬝ᵥ x h (some n)) / r (some n) w
  let v : N → ℝ := fun m => y h m + if m = n then d else 0
  have hcost : q ⬝ᵥ v = q ⬝ᵥ y h := by
    simp [dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, hq0]
  have hf : FuturesBudget w r q (e h) z v := by
    refine ⟨hz, ?_, fun m => ?_⟩
    · rw [hsame none (by simp), hcost]
      exact (he.feasible h).2.1
    · by_cases hm : m = n
      · subst m
        have hd : r (some n) w * d =
            r (some n) ⬝ᵥ z (some n) - r (some n) ⬝ᵥ x h (some n) := by
          dsimp [d]
          rw [mul_div_cancel₀ _ hrw.ne']
        dsimp [v]
        rw [ite_eq_left rfl, mul_add, hd]
        linarith [(he.feasible h).2.2 n]
      · rw [hsame (some m) (by simpa using hm)]
        simpa [v, hm] using (he.feasible h).2.2 m
  exact (not_lt_of_ge (he.optimal h z v hf)) hbetter

/-- Assumption 16.1 in the continuous-utility vocabulary used throughout this chapter. -/
def WheatRegularConsumers (w : K) (u : H → (Option N → K → ℝ) → ℝ) : Prop :=
  (∀ h, ContinuousOn (u h) {x | NonnegativeBundle x} ∧
    MonotoneOn (u h) {x | NonnegativeBundle x} ∧ BundleLNS (u h)) ∧
    ∀ n, ∃ h, WheatInsatiable (u h) w n

omit [Fintype H] in
/-- Problem 16.2(a): Assumption 16.1 implies the weaker Assumption 16.1'. -/
theorem wheatRegularConsumers_regular {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    (h : WheatRegularConsumers w u) : RegularConsumers u := by
  refine ⟨h.1, fun n => ?_⟩
  obtain ⟨i, hi⟩ := h.2 n
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨z, hz, hm, _, hu⟩ := hi x hx
  exact ⟨z, hz, hm, hu⟩

/-- Proposition 16.4: the primitive-assumption Walrasian-to-futures construction. -/
theorem proposition_16_4_forward {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (hu : WheatRegularConsumers w u) (he : WalrasianExchange u e p x) :
    FuturesEquilibrium w u e p (fun n => p (some n) w) x
      (fun h => FuturesPosition w p (e h) (x h)) :=
  walrasian_to_futures he (fun h => (hu.1 h).2.2) hu.2

/-- Proposition 16.4: positivity and the exact futures-to-Walrasian conversion. -/
theorem proposition_16_4_reverse {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (hu : WheatRegularConsumers w u)
    (he : FuturesEquilibrium w u e r q x y) :
    (∀ n, 0 < r n w) ∧ (∀ n, 0 < q n) ∧
      WalrasianExchange u e (FuturesPrices w r q) x :=
  ⟨futures_wheat_positive he hu.2, futures_price_positive he hu.2, futures_to_walrasian he hu.2⟩


/-- Rescale each future spot market independently while retaining root prices. -/
def RescaledFutureSpot (r : Option N → K → ℝ) (a : N → ℝ) : Option N → K → ℝ
  | none => r none
  | some n => a n • r (some n)

/-- Positive future spot rescaling leaves the precise wheat-futures budgets unchanged. -/
theorem futures_budget_rescale {w : K} (r : Option N → K → ℝ) (q : N → ℝ)
    (a : N → ℝ) (ha : ∀ n, 0 < a n) (e x : Option N → K → ℝ) (y : N → ℝ) :
    FuturesBudget w (RescaledFutureSpot r a) q e x y ↔ FuturesBudget w r q e x y := by
  simp only [FuturesBudget, RescaledFutureSpot, smul_dotProduct, smul_eq_mul, Pi.smul_apply]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  rw [mul_assoc, ← mul_add, mul_le_mul_iff_right₀ (ha n)]

omit [Fintype N] [Fintype K] in
/-- The all-at-once price vector is invariant under future spot-market rescaling. -/
theorem futures_prices_rescale {w : K} (r : Option N → K → ℝ) (q : N → ℝ)
    (a : N → ℝ) (ha : ∀ n, 0 < a n) :
    FuturesPrices w (RescaledFutureSpot r a) q = FuturesPrices w r q := by
  funext n k
  cases n with
  | none => rfl
  | some n =>
    dsimp [FuturesPrices, RescaledFutureSpot]
    by_cases hw : r (some n) w = 0
    · simp [hw]
    · field_simp [(ha n).ne', hw]

/-- All plans and futures prices remain an equilibrium after future spot rescaling. -/
theorem futures_equilibrium_rescale {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : FuturesEquilibrium w u e r q x y)
    (a : N → ℝ) (ha : ∀ n, 0 < a n) :
    FuturesEquilibrium w u e (RescaledFutureSpot r a) q x y := by
  refine ⟨?_, he.futures_nonnegative, ?_, ?_, he.goods_clearing, he.futures_clearing⟩
  · intro n k
    cases n with
    | none => exact he.spot_nonnegative none k
    | some n => exact mul_nonneg (ha n).le (he.spot_nonnegative (some n) k)
  · intro h
    exact (futures_budget_rescale r q a ha (e h) (x h) (y h)).mpr (he.feasible h)
  · intro h z v hv
    exact he.optimal h z v ((futures_budget_rescale r q a ha (e h) z v).mp hv)

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Contingent claims denominated in money

Kreps I, pp. 398–400 and Problem 16.2(b,c), p. 432. A claim pays one unit of the
future spot-market currency. The budget equivalence, both equilibrium conversions,
exact clearing portfolios and strictly positive claim prices are proved. The weaker
Assumption 16.1' suffices: no designated commodity price needs to be positive.
Forward conversion uses spot prices equal to all-at-once prices and claim prices one.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K] [Fintype H]

/-- The financial-claims version of (16.1), with unit monetary future payoff. -/
def CashClaimsBudget (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) (y : N → ℝ) : Prop :=
  NonnegativeBundle x ∧
    r none ⬝ᵥ x none + q ⬝ᵥ y ≤ r none ⬝ᵥ e none ∧
      ∀ n, r (some n) ⬝ᵥ x (some n) ≤ r (some n) ⬝ᵥ e (some n) + y n

/-- All-at-once future prices are claim prices times future spot prices. -/
def CashClaimsPrices (r : Option N → K → ℝ) (q : N → ℝ) : Option N → K → ℝ
  | none => r none
  | some n => q n • r (some n)

/-- The monetary claim position equals future net spot expenditure. -/
def CashClaimsPosition (r : Option N → K → ℝ)
    (e x : Option N → K → ℝ) (n : N) : ℝ := r (some n) ⬝ᵥ (x (some n) - e (some n))

/-- Monetary claim costs equal the present value of future net expenditures. -/
theorem cashClaims_net_value (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) :
    contingentValue (CashClaimsPrices r q) x - contingentValue (CashClaimsPrices r q) e =
      r none ⬝ᵥ x none - r none ⬝ᵥ e none + q ⬝ᵥ CashClaimsPosition r e x := by
  simp only [contingentValue, Fintype.sum_option, CashClaimsPrices, smul_dotProduct,
    smul_eq_mul]
  have hd : q ⬝ᵥ CashClaimsPosition r e x =
      ∑ n, q n * (r (some n) ⬝ᵥ x (some n) - r (some n) ⬝ᵥ e (some n)) := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [CashClaimsPosition, dotProduct_sub]
  rw [hd]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

/-- Every financial-claims budget implies the all-at-once budget. -/
theorem cashClaims_budget_implies_consolidated {r : Option N → K → ℝ} {q : N → ℝ}
    (hq : ∀ n, 0 ≤ q n) {e x : Option N → K → ℝ} {y : N → ℝ}
    (hb : CashClaimsBudget r q e x y) :
    contingentValue (CashClaimsPrices r q) x ≤ contingentValue (CashClaimsPrices r q) e := by
  have hy : ∀ n, CashClaimsPosition r e x n ≤ y n := by
    intro n
    dsimp [CashClaimsPosition]
    rw [dotProduct_sub]
    linarith [hb.2.2 n]
  have hsum : q ⬝ᵥ CashClaimsPosition r e x ≤ q ⬝ᵥ y :=
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hy n) (hq n)
  linarith [cashClaims_net_value r q e x, hb.2.1]

/-- The net-expenditure claim position finances every affordable contingent plan. -/
theorem cashClaims_position_feasible {r : Option N → K → ℝ} {q : N → ℝ}
    {e x : Option N → K → ℝ} (hx : NonnegativeBundle x)
    (hb : contingentValue (CashClaimsPrices r q) x ≤ contingentValue (CashClaimsPrices r q) e) :
    CashClaimsBudget r q e x (CashClaimsPosition r e x) := by
  refine ⟨hx, ?_, fun n => ?_⟩
  · linarith [cashClaims_net_value r q e x]
  · simp [CashClaimsPosition, dotProduct_sub]

/-- The exact financial-claims and all-at-once affordable sets coincide. -/
theorem cashClaims_budget_iff {r : Option N → K → ℝ} {q : N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (e x : Option N → K → ℝ) :
    (∃ y, CashClaimsBudget r q e x y) ↔ NonnegativeBundle x ∧
      contingentValue (CashClaimsPrices r q) x ≤ contingentValue (CashClaimsPrices r q) e := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨hy.1, cashClaims_budget_implies_consolidated hq hy⟩
  · rintro ⟨hx, hb⟩
    exact ⟨_, cashClaims_position_feasible hx hb⟩

variable (u : H → (Option N → K → ℝ) → ℝ)
    (e : H → Option N → K → ℝ) (r : Option N → K → ℝ) (q : N → ℝ)
    (x : H → Option N → K → ℝ) (y : H → N → ℝ)

/-- Equilibrium with unit monetary contingent claims and exact zero claim supply. -/
structure CashClaimsEquilibrium : Prop where
  spot_nonnegative : ∀ n k, 0 ≤ r n k
  claims_nonnegative : ∀ n, 0 ≤ q n
  feasible : ∀ h, CashClaimsBudget r q (e h) (x h) (y h)
  optimal : ∀ h z v, CashClaimsBudget r q (e h) z v → u h z ≤ u h (x h)
  goods_clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k
  claims_clearing : ∀ n, ∑ h, y h n = 0

/-- Problem 16.2(b,c): every financial-claims equilibrium gives a Walrasian allocation. -/
theorem cashClaims_to_walrasian {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : CashClaimsEquilibrium u e r q x y) :
    WalrasianExchange u e (CashClaimsPrices r q) x := by
  refine ⟨?_, fun h => (he.feasible h).1,
    fun h => cashClaims_budget_implies_consolidated he.claims_nonnegative (he.feasible h),
    ?_, he.goods_clearing⟩
  · intro n k
    cases n with
    | none => exact he.spot_nonnegative none k
    | some n => exact mul_nonneg (he.claims_nonnegative n) (he.spot_nonnegative (some n) k)
  · intro h z hz hb
    exact he.optimal h z _ (cashClaims_position_feasible hz hb)

omit [Fintype N] [Fintype K] in
/-- With unit claim prices the all-at-once and spot price vectors coincide. -/
theorem cashClaimsPrices_one (r : Option N → K → ℝ) : CashClaimsPrices r (fun _ => 1) = r := by
  funext n
  cases n <;> simp [CashClaimsPrices]

/-- Problem 16.2(b,c): construct exactly clearing monetary positions from net trades. -/
theorem walrasian_to_cashClaims {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h)) :
    CashClaimsEquilibrium u e p (fun _ => 1) x (fun h => CashClaimsPosition p (e h) (x h)) := by
  have hp := cashClaimsPrices_one p
  refine ⟨he.price_nonnegative, fun _ => zero_le_one, ?_, ?_, he.clearing, ?_⟩
  · intro h
    apply cashClaims_position_feasible (he.consumption_nonnegative h)
    rw [hp]; exact he.budget h
  · intro h z v hv
    apply he.optimal h z hv.1
    have hb := cashClaims_budget_implies_consolidated (fun _ => zero_le_one) hv
    rwa [hp] at hb
  · intro n
    have hz : (∑ h, fun m => p m ⬝ᵥ (x h m - e h m)) = 0 := by
      apply required_transfers_sum_zero (π := fun _ => 1) (fun _ => one_pos)
        he.price_nonnegative
      · simpa only [one_mul] using he
      · exact hl
    have hz' := congrFun hz (some n)
    simpa only [Finset.sum_apply, Pi.zero_apply, CashClaimsPosition] using hz'

/-- Contingency-specific insatiability excludes zero monetary claim prices. -/
theorem cashClaims_price_positive {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : CashClaimsEquilibrium u e r q x y)
    (hi : ∀ n, ∃ h, ContingencyInsatiable (u h) n) (n : N) : 0 < q n := by
  classical
  by_contra hn
  have hq0 : q n = 0 := le_antisymm (le_of_not_gt hn) (he.claims_nonnegative n)
  obtain ⟨h, hh⟩ := hi (some n)
  obtain ⟨z, hz, hsame, hbetter⟩ := hh (x h) (he.feasible h).1
  let d := r (some n) ⬝ᵥ z (some n) - r (some n) ⬝ᵥ x h (some n)
  let v : N → ℝ := fun m => y h m + if m = n then d else 0
  have hcost : q ⬝ᵥ v = q ⬝ᵥ y h := by
    simp [dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, hq0]
  have hf : CashClaimsBudget r q (e h) z v := by
    refine ⟨hz, ?_, fun m => ?_⟩
    · rw [hsame none (by simp), hcost]
      exact (he.feasible h).2.1
    · by_cases hm : m = n
      · subst m
        dsimp [v]
        rw [ite_eq_left rfl]
        dsimp [d]
        linarith [(he.feasible h).2.2 n]
      · rw [hsame (some m) (by simpa using hm)]
        simpa [v, hm] using (he.feasible h).2.2 m
  exact (not_lt_of_ge (he.optimal h z v hf)) hbetter

/-- The financial-claims forward construction needs only Assumption 16.1'. -/
theorem problem_16_2bc_forward {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (hu : RegularConsumers u) (he : WalrasianExchange u e p x) :
    CashClaimsEquilibrium u e p (fun _ => 1) x (fun h => CashClaimsPosition p (e h) (x h)) :=
  walrasian_to_cashClaims he (fun h => (hu.1 h).2.2)

/-- Assumption 16.1' gives strict claim prices and the reverse Walrasian conversion. -/
theorem problem_16_2bc_reverse {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (hu : RegularConsumers u) (he : CashClaimsEquilibrium u e r q x y) :
    (∀ n, 0 < q n) ∧ WalrasianExchange u e (CashClaimsPrices r q) x :=
  ⟨cashClaims_price_positive he hu.2, cashClaims_to_walrasian he⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Securities paying wheat and normalized complete-market equilibria

Kreps I, §16.5, pp. 418–420. Real dividends are valued at the current wheat price.
Normalizing that price to one recovers the financial budget exactly. The reverse
equilibrium construction uses the contingent wheat prices as state prices, as required
on p. 419; it does not retain the financial proof's arbitrary unit state prices.
-/

namespace Kreps.TimeAndUncertainty

variable {N S K H : Type*}

/-- Cash value of wheat dividends at the spot prices, keeping all other security data. -/
def realDividendMarket (A : Securities N S) (r : N → K → ℝ) (w : K) : Securities N S :=
  { A with dividend := fun n s => r n w * A.dividend n s }

/-- At unit wheat prices the real-dividend budget is exactly the financial budget. -/
theorem realDividendMarket_normalized (A : Securities N S) {r : N → K → ℝ} {w : K}
    (hr : ∀ n, r n w = 1) : realDividendMarket A r w = A := by
  cases A
  simp only [realDividendMarket, hr, one_mul]

variable [Fintype S] [Fintype K] [Fintype H]

/-- Section 16.5's EPPPE: wheat dividends valued in spot markets, with wheat as numeraire. -/
def RealEPPPE (A : Securities N S) (w : K) (u : H → (N → K → ℝ) → ℝ)
    (e : H → N → K → ℝ) (r : N → K → ℝ) (x : H → N → K → ℝ)
    (y : H → N → S → ℝ) : Prop :=
  (∀ n, r n w = 1) ∧ EPPPE (realDividendMarket A r w) u e r x y

/-- Normalization preserves every feasibility, optimality and clearing clause. -/
theorem realEPPPE_iff (A : Securities N S) (w : K) (u : H → (N → K → ℝ) → ℝ)
    (e : H → N → K → ℝ) (r : N → K → ℝ) (x : H → N → K → ℝ)
    (y : H → N → S → ℝ) :
    RealEPPPE A w u e r x y ↔ (∀ n, r n w = 1) ∧ EPPPE A u e r x y := by
  constructor
  · rintro ⟨hr, he⟩
    exact ⟨hr, (realDividendMarket_normalized A hr) ▸ he⟩
  · rintro ⟨hr, he⟩
    exact ⟨hr, (realDividendMarket_normalized A hr).symm ▸ he⟩

variable [Fintype N]

omit [Fintype K] [Fintype N] in
/-- Under normalized spot prices the all-at-once wheat price equals its state price. -/
theorem real_contingent_wheat_price (π : N → ℝ) {r : N → K → ℝ} {w : K}
    (hr : ∀ n, r n w = 1) (n : N) : π n * r n w = π n := by
  rw [hr n, mul_one]

/-- The specific repair of Proposition 16.12 on p. 419: state prices are contingent
wheat prices, spot prices are their ratios, and security prices are present values. -/
theorem walrasian_to_realEPPPE [Nonempty H] (T : EventTree (Option N))
    (A : Securities (Option N) S) (ht : A.predecessor = T.predecessor)
    (hc : UniversallyComplete A) {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (hu : WheatRegularConsumers w u) (he : WalrasianExchange u e p x) :
    ∃ y, RealEPPPE (reprice A (presentValuePrice T A (fun n => p n w))) w u e
      (fun n k => p n k / p n w) x y := by
  have hw : ∀ n, 0 < p n w := walrasian_wheat_positive he hu.2
  obtain ⟨hv, hπ⟩ := presentValue_market T A ht hw
  have hp : (fun n k => p n w * (p n k / p n w)) = p := by
    funext n k
    field_simp [(hw n).ne']
  have hwal : WalrasianExchange u e (fun n k => p n w * (p n k / p n w)) x := by
    rw [hp]
    exact he
  obtain ⟨y, hy⟩ := walrasian_to_epppe hπ (hc _ hv)
    (fun n k => div_nonneg (he.price_nonnegative n k) (hw n).le)
    hwal (fun h => (hu.1 h).2.2)
  refine ⟨y, (realEPPPE_iff _ _ _ _ _ _ _).mpr ⟨?_, hy⟩⟩
  intro n
  exact div_self (hw n).ne'

/-- Proposition 16.12 remains valid for real dividends under Assumption 16.1,
including the required unit-wheat normalization of every contingency spot market. -/
theorem real_complete_equivalence [Nonempty H] (T : EventTree (Option N))
    (A : Securities (Option N) S) (ht : A.predecessor = T.predecessor)
    (hc : UniversallyComplete A) {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} (hu : WheatRegularConsumers w u) :
    (∃ (q : Option N → S → ℝ) (r : Option N → K → ℝ) (y : H → Option N → S → ℝ),
      RealEPPPE (reprice A q) w u e r x y) ↔
      ∃ p : Option N → K → ℝ, WalrasianExchange u e p x := by
  constructor
  · rintro ⟨q, r, y, he⟩
    exact (proposition_16_12 T A ht hc (wheatRegularConsumers_regular hu)).mp
      ⟨q, r, y, ((realEPPPE_iff _ _ _ _ _ _ _).mp he).2⟩
  · rintro ⟨p, hp⟩
    obtain ⟨y, hy⟩ := walrasian_to_realEPPPE T A ht hc hu hp
    exact ⟨_, _, y, hy⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The strict distinction between the two insatiability assumptions

Kreps I, Problem 16.2(a), p. 432. A consumer who values corn at every contingency
and ignores wheat satisfies Assumption 16.1' but not Assumption 16.1. Continuity,
monotonicity, local insatiability and all contingency improvements are proved here.
The converse implication was proved in `wheatRegularConsumers_regular`.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N : Type*} [Fintype N]

/-- Utility counts corn (commodity one) and ignores wheat (commodity zero). -/
def cornUtility (x : N → Fin 2 → ℝ) : ℝ := ∑ n, x n 1

/-- The corn-only utility is continuous, including at the boundary of the orthant. -/
theorem cornUtility_continuous : Continuous (cornUtility (N := N)) := by
  exact continuous_finsetSum _ fun _ _ =>
    (continuous_apply 1).comp (continuous_apply _)

/-- Ignoring wheat still gives nondecreasing preferences over all commodities. -/
theorem cornUtility_monotone : Monotone (cornUtility (N := N)) := by
  intro x z hxz
  exact Finset.sum_le_sum fun n _ => hxz n 1

/-- Arbitrarily small positive additions of corn strictly improve the bundle. -/
theorem cornUtility_lns [Nonempty N] : BundleLNS (cornUtility (N := N)) := by
  intro x hx ε hε
  let z : N → Fin 2 → ℝ := fun n k => x n k + ε / 2
  refine ⟨z, fun n k => add_nonneg (hx n k) (half_pos hε).le, ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro n
    apply (dist_pi_lt_iff hε).mpr
    intro k
    simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro n _
    dsimp [z]
    linarith

/-- An extra unit of corn at one contingency witnesses its global insatiability. -/
theorem cornUtility_contingency (n : N) : ContingencyInsatiable cornUtility n := by
  classical
  intro x hx
  let z : N → Fin 2 → ℝ := fun m k => x m k + if m = n then 1 else 0
  refine ⟨z, fun m k => ?_, fun m hm => ?_, ?_⟩
  · dsimp [z]
    split_ifs <;> linarith [hx m k]
  · funext k
    simp [z, hm]
  · have he : cornUtility z = cornUtility x + 1 := by
      simp [cornUtility, z, Finset.sum_add_distrib]
    rw [he]
    linarith

/-- **Problem 16.2(a), counterexample:** Assumption 16.1' does not imply 16.1,
even for one consumer and two commodities on any finite contingency set with a root. -/
theorem problem_16_2a_counterexample :
    RegularConsumers (fun _ : Fin 1 => cornUtility (N := Option N)) ∧
      ¬ WheatRegularConsumers 0 (fun _ : Fin 1 => cornUtility (N := Option N)) := by
  refine ⟨⟨fun _ => ⟨cornUtility_continuous.continuousOn,
    cornUtility_monotone.monotoneOn _, cornUtility_lns⟩,
    fun n => ⟨0, cornUtility_contingency n⟩⟩, ?_⟩
  intro hw
  obtain ⟨h, hh⟩ := hw.2 none
  obtain ⟨z, _, hs, hc, hu⟩ := hh 0 (fun _ _ => le_rfl)
  have hz : cornUtility z = cornUtility (0 : Option N → Fin 2 → ℝ) := by
    apply Finset.sum_congr rfl
    intro n _
    cases n with
    | none => exact hc 1 (by decide)
    | some n => exact congrFun (hs (some n) (by simp)) 1
  exact (ne_of_gt hu) hz

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal information tree of Figure 16.1

Kreps I, Figure 16.1, p. 388. States are indexed from zero here, so index three is
the printed state ω₄. Every row specifies the least state index in each information
cell. The five rows retain dates even when the cells do not change.
-/

namespace Kreps.TimeAndUncertainty

/-- Figure 16.1's five information partitions, read from the sixteen ordered leaves. -/
def figure16Cell : Fin 5 → Fin 16 → Fin 16 :=
  ![fun _ => 0,
    ![0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 11, 11, 11, 11, 11],
    ![0, 0, 0, 3, 3, 5, 5, 5, 8, 8, 8, 11, 11, 11, 11, 11],
    ![0, 0, 0, 3, 3, 5, 6, 6, 8, 8, 8, 11, 12, 13, 13, 13],
    id]

/-- The literal partitions satisfy initial ignorance, terminal revelation and no forgetting. -/
def figure16Information : InformationStructure (Fin 16) 4 where
  information t := Setoid.ker (figure16Cell t)
  initial := fun _ _ => rfl
  terminal := fun _ _ => Iff.rfl
  refines := by
    change ∀ (s t : Fin 5), s ≤ t → ∀ ω ν,
      figure16Cell t ω = figure16Cell t ν → figure16Cell s ω = figure16Cell s ν
    decide

/-- Decidable membership in the literal finite information cells. -/
@[instance_reducible, instance]
def figure16_decidable (t : Fin 5) : DecidableRel (figure16Information.information t).r :=
  fun ω ν => inferInstanceAs (Decidable (figure16Cell t ω = figure16Cell t ν))

/-- The drawing is an instance of the same event-tree primitives as the general pricing proof. -/
def figure16Tree : EventTree (Contingency figure16Information) :=
  informationEventTree figure16Information 0

/-- The five dates contain exactly 1, 3, 5, 8 and 16 contingencies. -/
theorem figure16_cell_counts (t : Fin 5) :
    Fintype.card (Quotient (figure16Information.information t)) = ![1, 3, 5, 8, 16] t := by
  trans Fintype.card (Set.range (figure16Cell t))
  · exact Fintype.card_congr (Setoid.quotientKerEquivRange (figure16Cell t))
  · fin_cases t <;> decide

/-- The source's total of thirty-three nodes counts the actual date-tagged quotient cells. -/
theorem figure16_node_count : Fintype.card (Contingency figure16Information) = 33 := by
  rw [Fintype.card_sigma]
  simp_rw [figure16_cell_counts]
  decide

/-- The printed ω₄ history: no new information between dates two and three. -/
theorem figure16_omega4_history :
    (fun t => figure16Cell t 3) = ![0, 0, 3, 3, 3] ∧
      (∀ ω, figure16Cell 2 ω = figure16Cell 2 3 ↔ ω = 3 ∨ ω = 4) ∧
      (∀ ω, figure16Cell 3 ω = figure16Cell 3 3 ↔ ω = 3 ∨ ω = 4) := by
  decide

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Literal market counts in Table 16.1

Kreps I, Table 16.1 and its counting conventions, p. 415. Counts are calculated
from the actual information partitions of Figure 16.1. A state claim trades only
while its terminal state remains possible; rolling claims trade once for each
immediate successor. Maxima range over the sixteen realized state histories.
These counting results do not assert the separate completeness results for the
three security structures, which remain separate source obligations.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The still-possible terminal states in a realized contingency of Figure 16.1. -/
def figure16PossibleStates (t : Fin 5) (ω : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter fun ν => figure16Cell t ν = figure16Cell t ω

/-- Immediate successors, represented by the next date's distinct canonical cells. -/
def figure16Successors (t : Fin 4) (ω : Fin 16) : Finset (Fin 16) :=
  (figure16PossibleStates t.castSucc ω).image (figure16Cell t.succ)

/-- Total state-claim markets actually opened along one realized history. -/
def figure16StateMarkets (ω : Fin 16) : ℕ :=
  ∑ t : Fin 4, (figure16PossibleStates t.castSucc ω).card

/-- Rolling claims are distinct at successive dates, and are counted once at issue. -/
def figure16RollingMarkets (ω : Fin 16) : ℕ :=
  ∑ t : Fin 4, (figure16Successors t ω).card

/-- The most state-claim trading venues on any history is twenty-nine. -/
theorem figure16_state_markets_max :
    Finset.univ.sup figure16StateMarkets = 29 := by decide

/-- At most ten rolling claims are issued along any history. -/
theorem figure16_rolling_markets_max :
    Finset.univ.sup figure16RollingMarkets = 10 := by decide

/-- At most three rolling claims trade simultaneously, calculated from all successor sets. -/
theorem figure16_rolling_simultaneous_max :
    Finset.univ.sup (fun t : Fin 4 =>
      Finset.univ.sup (fun ω : Fin 16 => (figure16Successors t ω).card)) = 3 := by decide

/-- At most sixteen state claims trade simultaneously; none is traded after maturity. -/
theorem figure16_state_simultaneous_max :
    Finset.univ.sup (fun t : Fin 4 =>
      Finset.univ.sup (fun ω : Fin 16 => (figure16PossibleStates t.castSucc ω).card)) =
      16 := by decide

/-- The full set of future contingent claims has one claim for each noninitial node. -/
def figure16FullClaims : ℕ :=
  (∑ t : Fin 5, (Finset.univ.image (figure16Cell t)).card) - 1

/-- There are thirty-two noninitial contingencies in the literal tree. -/
theorem figure16_full_claims_count : figure16FullClaims = 32 := by decide

/-- Table 16.1, computed from the tree. Rows follow the printed order; columns are
all-at-once, full contingent claims, state claims and rolling claims, respectively. -/
def figure16MarketTable : Fin 5 → Fin 4 → ℕ :=
  let full := figure16FullClaims
  let stateTotal := Finset.univ.sup figure16StateMarkets
  let rollingTotal := Finset.univ.sup figure16RollingMarkets
  let stateNow := Finset.univ.sup fun t : Fin 4 =>
    Finset.univ.sup fun ω : Fin 16 => (figure16PossibleStates t.castSucc ω).card
  let rollingNow := Finset.univ.sup fun t : Fin 4 =>
    Finset.univ.sup fun ω : Fin 16 => (figure16Successors t ω).card
  ![![10, 5 * 10, 5 * 10, 5 * 10],
    ![10 * full, full, 16, rollingTotal],
    ![10 * full, full, stateTotal, rollingTotal],
    ![10 * full, full, stateNow, rollingNow],
    ![10 + 10 * full, 10 + full, 10 + stateNow, 10 + rollingNow]]

/-- Every entry of the printed Table 16.1 follows from the literal information tree. -/
theorem table_16_1 : figure16MarketTable =
    ![![10, 50, 50, 50], ![320, 32, 16, 10], ![320, 32, 29, 10],
      ![320, 32, 16, 3], ![330, 42, 26, 13]] := by decide

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Primitive price signs and welfare in the contingent exchange economy

Kreps I, Proposition 16.2 and Problem 16.1(a,b), pp. 391 and 432, pure-exchange case.
Prices initially have unrestricted sign. Nondecreasing and locally insatiable
preferences rule out a negative price; welfare follows from local insatiability.
The production-economy wrapper is a separate remaining source obligation.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K]

/-- A negative price would let the consumer finance any improvement by accepting
enough of that good. Nondecreasing preferences preserve the improvement. -/
theorem optimal_price_nonnegative {u : (N → K → ℝ) → ℝ} {x p : N → K → ℝ}
    {W : ℝ} (hx : NonnegativeBundle x)
    (hm : MonotoneOn u {z | NonnegativeBundle z}) (hl : BundleLNS u)
    (ho : ∀ z, NonnegativeBundle z → contingentValue p z ≤ W → u z ≤ u x) :
    ∀ n k, 0 ≤ p n k := by
  classical
  intro n k
  by_contra hneg
  have hp : p n k < 0 := lt_of_not_ge hneg
  obtain ⟨z, hz, _, hu⟩ := hl x hx 1 zero_lt_one
  let a := max 0 ((W - contingentValue p z) / p n k)
  have ha : 0 ≤ a := le_max_left _ _
  let v : N → K → ℝ := fun m j => z m j + if m = n ∧ j = k then a else 0
  have hzv : z ≤ v := by
    intro m j
    dsimp [v]
    split_ifs <;> linarith
  have hv : NonnegativeBundle v := fun m j => (hz m j).trans (hzv m j)
  have hval : contingentValue p v = contingentValue p z + p n k * a := by
    simp [contingentValue, dotProduct, v, mul_add, Finset.sum_add_distrib,
      ite_and, mul_ite]
  have hcost : p n k * a ≤ W - contingentValue p z := by
    have hmul := mul_le_mul_of_nonpos_left (le_max_right 0
      ((W - contingentValue p z) / p n k)) hp.le
    simpa [a, mul_div_cancel₀ _ hp.ne] using hmul
  have hbetter : u x < u v := hu.trans_le (hm hz hv hzv)
  exact (not_lt_of_ge (ho v hv (by rw [hval]; linarith))) hbetter

variable [Fintype H]
variable (u : H → (N → K → ℝ) → ℝ) (e : H → N → K → ℝ)
    (p : N → K → ℝ) (x : H → N → K → ℝ)

/-- Exchange equilibrium before deriving the sign of its announced commodity prices. -/
structure UnrestrictedWalrasianExchange : Prop where
  consumption_nonnegative : ∀ h, NonnegativeBundle (x h)
  budget : ∀ h, contingentValue p (x h) ≤ contingentValue p (e h)
  optimal : ∀ h z, NonnegativeBundle z →
    contingentValue p z ≤ contingentValue p (e h) → u h z ≤ u h (x h)
  clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K] [Fintype H]

/-- Nonnegative prices are a consequence, rather than a premise, of unrestricted equilibrium. -/
theorem unrestricted_to_walrasian [Nonempty H] {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {p : N → K → ℝ}
    (he : UnrestrictedWalrasianExchange u e p x) (hu : RegularConsumers u) :
    WalrasianExchange u e p x := by
  obtain ⟨h⟩ := ‹Nonempty H›
  exact ⟨optimal_price_nonnegative (he.consumption_nonnegative h) (hu.1 h).2.1
    (hu.1 h).2.2 (he.optimal h), he.consumption_nonnegative, he.budget,
    he.optimal, he.clearing⟩

/-- A weakly preferred bundle cannot cost less than the consumer's wealth. -/
theorem weakly_preferred_expenditure_ge {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {p : N → K → ℝ} (he : WalrasianExchange u e p x)
    {h : H} (hl : BundleLNS (u h)) {z : N → K → ℝ} (hz : NonnegativeBundle z)
    (hu : u h (x h) ≤ u h z) : contingentValue p (e h) ≤ contingentValue p z := by
  by_contra hn
  have hlt : contingentValue p z < contingentValue p (e h) := lt_of_not_ge hn
  have hop : IsOpen {v | contingentValue p v < contingentValue p (e h)} :=
    isOpen_lt (contingentValue_continuous p) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hop z hlt
  obtain ⟨v, hv, hd, huv⟩ := hl z hz ε hε
  exact (not_lt_of_ge (he.optimal h v hv (hb hd).le)) (hu.trans_lt huv)

/-- Pure-exchange Pareto efficiency follows from individual local insatiability. -/
theorem walrasian_exchange_pareto {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {p : N → K → ℝ} (he : WalrasianExchange u e p x)
    (hl : ∀ h, BundleLNS (u h)) :
    ¬ ∃ z : H → N → K → ℝ, (∀ h, NonnegativeBundle (z h)) ∧
      (∀ n k, (∑ h, z h n k) ≤ ∑ h, e h n k) ∧
      (∀ h, u h (x h) ≤ u h (z h)) ∧ ∃ h, u h (x h) < u h (z h) := by
  rintro ⟨z, hz, hf, hw, h, hh⟩
  have hge : ∀ i, contingentValue p (e i) ≤ contingentValue p (z i) :=
    fun i => weakly_preferred_expenditure_ge he (hl i) (hz i) (hw i)
  have hgt : contingentValue p (e h) < contingentValue p (z h) := by
    by_contra hn
    exact (not_lt_of_ge (he.optimal h (z h) (hz h) (le_of_not_gt hn))) hh
  have hs : (∑ i, contingentValue p (e i)) < ∑ i, contingentValue p (z i) :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨h, Finset.mem_univ h, hgt⟩
  have hv : (∑ i, contingentValue p (z i)) ≤ ∑ i, contingentValue p (e i) := by
    simp only [contingentValue, dotProduct]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i n => ∑ k, p n k * e i n k)]
    apply Finset.sum_le_sum
    intro n _
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => p n k * e i n k)]
    apply Finset.sum_le_sum
    intro k _
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf n k) (he.price_nonnegative n k)
  exact (not_lt_of_ge hv) hs

/-- Proposition 16.2 in pure exchange, starting with unrestricted prices: signs,
strict wheat prices, budget exhaustion and Pareto efficiency all follow. -/
theorem proposition_16_2_exchange [Nonempty H] {w : K}
    {u : H → (Option N → K → ℝ) → ℝ} {e x : H → Option N → K → ℝ}
    {p : Option N → K → ℝ} (he : UnrestrictedWalrasianExchange u e p x)
    (hu : WheatRegularConsumers w u) :
    WalrasianExchange u e p x ∧ (∀ n, 0 < p n w) ∧
      (∀ h, contingentValue p (x h) = contingentValue p (e h)) ∧
      ¬ ∃ z : H → Option N → K → ℝ, (∀ h, NonnegativeBundle (z h)) ∧
        (∀ n k, (∑ h, z h n k) ≤ ∑ h, e h n k) ∧
        (∀ h, u h (x h) ≤ u h (z h)) ∧ ∃ h, u h (x h) < u h (z h) := by
  have hw := unrestricted_to_walrasian he (wheatRegularConsumers_regular hu)
  exact ⟨hw, walrasian_wheat_positive hw hu.2,
    walrasian_budget_equality hw (fun h => (hu.1 h).2.2),
    walrasian_exchange_pareto hw (fun h => (hu.1 h).2.2)⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Arbitrary positive prices for full contingent financial claims

Kreps I, the italicized claim on p. 417 and Problem 16.12, p. 436. Starting with an
equilibrium, every strictly positive vector of claim prices supports the same
consumption allocation. Future spot prices are rescaled and new clearing positions
are explicitly constructed from net expenditures. The nominal units, not the real
allocation or preferences, change.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*}

/-- Spot prices implementing a prescribed positive claim-price vector. -/
noncomputable def claimAdjustedSpot (p : Option N → K → ℝ) (q : N → ℝ) : Option N → K → ℝ
  | none => p none
  | some n => fun k => p (some n) k / q n

/-- Adjusting future spot units exactly offsets the chosen monetary claim prices. -/
theorem claimAdjustedSpot_prices (p : Option N → K → ℝ) {q : N → ℝ}
    (hq : ∀ n, 0 < q n) : CashClaimsPrices (claimAdjustedSpot p q) q = p := by
  funext n k
  cases n with
  | none => rfl
  | some n =>
    simp only [CashClaimsPrices, claimAdjustedSpot, Pi.smul_apply, smul_eq_mul]
    field_simp [(hq n).ne']

variable [Fintype N] [Fintype K] [Fintype H]

/-- Any prescribed positive claim prices support a Walrasian allocation, with explicit
spot prices and exactly clearing portfolios. No separate equilibrium existence is assumed. -/
theorem walrasian_to_cashClaims_at_prices {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ} {q : N → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h))
    (hq : ∀ n, 0 < q n) :
    CashClaimsEquilibrium u e (claimAdjustedSpot p q) q x
      (fun h => CashClaimsPosition (claimAdjustedSpot p q) (e h) (x h)) := by
  let r := claimAdjustedSpot p q
  have hr : ∀ n k, 0 ≤ r n k := by
    intro n k
    cases n with
    | none => exact he.price_nonnegative none k
    | some n => exact div_nonneg (he.price_nonnegative (some n) k) (hq n).le
  have hp := claimAdjustedSpot_prices p hq
  refine ⟨hr, fun n => (hq n).le, ?_, ?_, he.clearing, ?_⟩
  · intro h
    apply cashClaims_position_feasible (he.consumption_nonnegative h)
    rw [hp]
    exact he.budget h
  · intro h z v hv
    apply he.optimal h z hv.1
    have hb := cashClaims_budget_implies_consolidated (fun n => (hq n).le) hv
    rwa [hp] at hb
  · intro n
    let π : Option N → ℝ := Option.elim' 1 q
    have hπ : ∀ m, 0 < π m := by
      intro m
      cases m with
      | none => exact zero_lt_one
      | some m => exact hq m
    have hfactor : (fun m k => π m * r m k) = CashClaimsPrices r q := by
      funext m k
      cases m <;> simp [π, CashClaimsPrices]
    have hwal : WalrasianExchange u e (fun m k => π m * r m k) x := by
      rw [hfactor]
      change WalrasianExchange u e (CashClaimsPrices (claimAdjustedSpot p q) q) x
      rw [hp]
      exact he
    have hz := congrFun (required_transfers_sum_zero hπ hr hwal hl) (some n)
    simpa only [Finset.sum_apply, Pi.zero_apply, CashClaimsPosition] using hz

/-- **Problem 16.12:** full contingent financial claims can have any strictly positive
prices in an equilibrium with exactly the original consumption allocation. -/
theorem problem_16_12 {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q q' : N → ℝ}
    {y : H → N → ℝ} (he : CashClaimsEquilibrium u e r q x y)
    (hu : RegularConsumers u) (hq' : ∀ n, 0 < q' n) :
    CashClaimsEquilibrium u e (claimAdjustedSpot (CashClaimsPrices r q) q') q' x
      (fun h => CashClaimsPosition (claimAdjustedSpot (CashClaimsPrices r q) q') (e h) (x h)) :=
  walrasian_to_cashClaims_at_prices (cashClaims_to_walrasian he)
    (fun h => (hu.1 h).2.2) hq'

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Full contingent claims as securities on the actual event tree

Kreps I, pp. 404 and 413, and Problem 16.12, p. 436. One security per noninitial
contingency trades only at the root and pays one unit at its named contingency.
Legitimate holdings are constant along the tree. This gives an explicit bridge
between the general `Securities`/`EPPPE` model and the literal monetary-claims budgets.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N : Type*}

/-- Full financial contingent claims, with root trading and a single unit payout. -/
noncomputable def fullClaims (T : EventTree (Option N)) (q : N → ℝ) :
    Securities (Option N) N := by
  classical
  exact ⟨T.predecessor, fun n _ => n = none, fun n s => if n = none then q s else 0,
    fun n s => if n = some s then 1 else 0⟩

/-- On a tree rooted at `none`, every other contingency has an immediate predecessor. -/
theorem fullClaims_predecessor (T : EventTree (Option N)) (hr : T.root = none) (n : N) :
    ∃ p, T.predecessor (some n) = some p := by
  cases hp : T.predecessor (some n) with
  | none =>
    have he := (T.root_unique (some n) hp).trans hr
    cases he
  | some p => exact ⟨p, rfl⟩

/-- An initially chosen contingent-claim position can be carried unchanged through the tree. -/
theorem fullClaims_constant_legitimate (T : EventTree (Option N)) (hr : T.root = none)
    (q v : N → ℝ) : Legitimate (fullClaims T q) (fun _ => v) := by
  intro n s hn
  cases n with
  | none => exact (hn rfl).elim
  | some n =>
    obtain ⟨p, hp⟩ := fullClaims_predecessor T hr n
    simp [inherited, fullClaims, hp]

/-- Since all trading occurs initially, every legitimate claim holding equals its root holding. -/
theorem fullClaims_holdings (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} {y : Option N → N → ℝ} (hy : Legitimate (fullClaims T q) y)
    (n : Option N) (s : N) : y n s = y none s := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    cases hp : T.predecessor n with
    | none =>
      rw [(T.root_unique n hp).trans hr]
    | some p =>
      have hn : n ≠ none := by
        intro he
        have hroot : T.predecessor none = none := hr ▸ T.root_predecessor
        rw [he, hroot] at hp
        cases hp
      have he := hy n s hn
      change y n s = (T.predecessor n).elim 0 (fun m => y m s) at he
      rw [he]
      simp only [hp, Option.elim_some]
      exact ih p (T.earlier n p hp)

variable [Fintype N]

/-- The root pays the sum of claim purchase costs; each later contingency receives its claim. -/
theorem fullClaims_transfer (T : EventTree (Option N)) (hr : T.root = none)
    (q v : N → ℝ) (n : Option N) :
    transfer (fullClaims T q) (fun _ => v) n = n.elim (-(q ⬝ᵥ v)) v := by
  classical
  cases n with
  | none =>
    have hp : T.predecessor none = none := hr ▸ T.root_predecessor
    simp [transfer, fullClaims, inherited, hp, dotProduct, Finset.sum_neg_distrib]
  | some n =>
    obtain ⟨p, hp⟩ := fullClaims_predecessor T hr n
    simp [transfer, fullClaims, inherited, hp]

/-- General dynamic-security budgets specialize to exactly the two financial-claims budgets. -/
theorem fullClaims_feasible_iff {K : Type*} [Fintype K]
    (T : EventTree (Option N)) (hr : T.root = none) (q : N → ℝ)
    (r e x : Option N → K → ℝ) (v : N → ℝ) :
    FeasiblePlan (fullClaims T q) r e x (fun _ => v) ↔ CashClaimsBudget r q e x v := by
  constructor
  · rintro ⟨_, hx, hb⟩
    refine ⟨hx, ?_, fun n => ?_⟩
    · have h := hb none
      rw [fullClaims_transfer T hr] at h
      dsimp at h
      linarith
    · simpa only [fullClaims_transfer T hr, Option.elim_some] using hb (some n)
  · rintro ⟨hx, hb, hf⟩
    refine ⟨fullClaims_constant_legitimate T hr q v, hx, fun n => ?_⟩
    rw [fullClaims_transfer T hr]
    cases n with
    | none => dsimp; linarith
    | some n => exact hf n

/-- One unit of a named claim gives its exact negative root cost and unit future payoff. -/
theorem fullClaims_unit_transfer [DecidableEq N] (T : EventTree (Option N))
    (hr : T.root = none) (q : N → ℝ) (s : N) :
    transfer (fullClaims T q) (fun _ => Pi.single s 1) =
      Pi.single none (-q s) + Pi.single (some s) 1 := by
  funext n
  cases n <;> simp [fullClaims_transfer T hr, dotProduct, Pi.single_apply, eq_comm]

/-- Positive claim quotes give a strictly positive pricing vector with root coordinate one. -/
theorem fullClaims_pricing (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hq : ∀ s, 0 < q s) :
    (Option.elim' 1 q) ∈ PricingVectors (transferSpace (fullClaims T q)) := by
  constructor
  · intro n
    cases n with
    | none => exact zero_lt_one
    | some n => exact hq n
  · intro ξ hξ
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace _ _).mp hξ
    have he : y = fun _ => y none := by
      funext n s
      exact fullClaims_holdings T hr hy n s
    rw [he]
    simp [dotProduct, Fintype.sum_option, fullClaims_transfer T hr]

/-- Viability forces every full contingent-claim quote to be strictly positive. -/
theorem fullClaims_price_positive (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hv : Viable (fullClaims T q)) (s : N) : 0 < q s := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  have hm : Pi.single none (-q s) + Pi.single (some s) 1 ∈
      transferSpace (fullClaims T q) := by
    exact (mem_transferSpace _ _).mpr ⟨fun _ => Pi.single s 1,
      fullClaims_constant_legitimate T hr q _, fullClaims_unit_transfer T hr q s⟩
  have hz := hπ.2 _ hm
  simp [dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply] at hz
  nlinarith [hπ.1 none, hπ.1 (some s)]

/-- Full contingent claims are viable exactly at strictly positive root prices. -/
theorem fullClaims_viable_iff (T : EventTree (Option N)) (hr : T.root = none) (q : N → ℝ) :
    Viable (fullClaims T q) ↔ ∀ s, 0 < q s := by
  exact ⟨fun hv => fullClaims_price_positive T hr hv,
    fun hq => viable_of_pricing (fullClaims_pricing T hr hq)⟩

/-- The full contingent-claim structure on p. 413 is complete at every viable price vector. -/
theorem fullClaims_complete (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hv : Viable (fullClaims T q)) :
    Module.finrank ℝ (transferSpace (fullClaims T q)) = Fintype.card (Option N) - 1 := by
  classical
  apply (lemma_16_10 hv none).mpr
  intro n hn
  cases n with
  | none => exact (hn rfl).elim
  | some s =>
    refine ⟨-q s, neg_neg_of_pos (fullClaims_price_positive T hr hv s), ?_⟩
    exact (mem_transferSpace _ _).mpr ⟨fun _ => Pi.single s 1,
      fullClaims_constant_legitimate T hr q _, fullClaims_unit_transfer T hr q s⟩

variable {K H : Type*} [Fintype K] [Fintype H]

/-- A general EPPPE in full contingent claims is exactly a monetary-claims equilibrium
after recording each consumer's root holdings. -/
theorem fullClaims_to_cashClaims (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ}
    {y : H → Option N → N → ℝ} (he : EPPPE (fullClaims T q) u e r x y)
    (hq : ∀ s, 0 ≤ q s) : CashClaimsEquilibrium u e r q x (fun h => y h none) := by
  refine ⟨he.spot_nonnegative, hq, ?_, ?_, he.goods_clearing,
    fun s => he.securities_clearing none s⟩
  · intro h
    apply (fullClaims_feasible_iff T hr q r (e h) (x h) (y h none)).mp
    have hy : y h = fun _ => y h none := by
      funext n s
      exact fullClaims_holdings T hr (he.feasible h).1 n s
    rw [← hy]
    exact he.feasible h
  · intro h z v hv
    exact he.optimal h z (fun _ => v) ((fullClaims_feasible_iff T hr q r (e h) z v).mpr hv)

/-- A monetary-claims equilibrium gives a full EPPPE by carrying the root portfolios unchanged. -/
theorem cashClaims_to_fullClaims (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {y : H → N → ℝ}
    (he : CashClaimsEquilibrium u e r q x y) :
    EPPPE (fullClaims T q) u e r x (fun h _ => y h) := by
  refine ⟨he.spot_nonnegative, fun h => (fullClaims_feasible_iff T hr q r _ _ _).mpr
    (he.feasible h), ?_, he.goods_clearing, fun _ s => he.claims_clearing s⟩
  intro h z v hv
  have hy : v = fun _ => v none := by
    funext n s
    exact fullClaims_holdings T hr hv.1 n s
  rw [hy] at hv
  exact he.optimal h z (v none) ((fullClaims_feasible_iff T hr q r (e h) z _).mp hv)

/-- **Problem 16.12, EPPPE formulation:** arbitrary positive claim prices preserve the
consumption allocation in the full general-security model on the original event tree. -/
theorem problem_16_12_epppe (T : EventTree (Option N)) (hr : T.root = none)
    {q q' : N → ℝ} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ}
    {y : H → Option N → N → ℝ} (he : EPPPE (fullClaims T q) u e r x y)
    (hu : RegularConsumers u) (hq' : ∀ s, 0 < q' s) :
    ∃ (r' : Option N → K → ℝ) (y' : H → Option N → N → ℝ),
      EPPPE (fullClaims T q') u e r' x y' := by
  have hv := (proposition_16_8b (fullClaims T q)).1.mpr (epppe_noArbitrage he hu.2)
  have hq := fullClaims_price_positive T hr hv
  have hc := fullClaims_to_cashClaims T hr he (fun s => (hq s).le)
  exact ⟨_, _, cashClaims_to_fullClaims T hr (problem_16_12 hc hu hq')⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Transfers along the edges of an event tree

Kreps I, complete contingent-claim constructions, pp. 413–414 and Problem 16.6,
p. 433. Local unit transfers can be chained into root-to-node claims. The cash
flows of a buy-and-hold plan are also recorded directly, including its initial cost.
-/

namespace Kreps.TimeAndUncertainty

variable {N S : Type*}

/-- Every contingency descends from the unique initial contingency. -/
theorem root_mem_ancestry (T : EventTree N) (n : N) : T.root ∈ ancestry T n := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    cases hp : T.predecessor n with
    | none =>
      rw [T.root_unique n hp]
      exact self_mem_ancestry T T.root
    | some p =>
      rw [ancestry_step T hp]
      exact List.mem_cons_of_mem _ (ih p (T.earlier n p hp))

open Classical in
/-- A buy-and-hold portfolio is inherited exactly at strict successor contingencies. -/
theorem buyAndHold_inherited (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (s t : S) :
    inherited A (buyAndHold T n s) m t =
      if t = s ∧ StrictDescendant T n m then 1 else 0 := by
  cases hp : T.predecessor m with
  | none =>
    have hm := T.root_unique m hp
    subst m
    simp [inherited, ht, T.root_predecessor, not_strictDescendant_root]
  | some p =>
    simp [inherited, ht, hp, buyAndHold, strictDescendant_step T hp]

variable [Fintype S]

open Classical in
/-- The plan pays its purchase price once and receives its strict-future dividends. -/
theorem buyAndHold_transfer (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (s : S) :
    transfer A (buyAndHold T n s) m =
      (if m = n then -A.price m s else 0) +
        (if StrictDescendant T n m then A.dividend m s else 0) := by
  classical
  have he : ∀ t, A.price m t *
      (inherited A (buyAndHold T n s) m t - buyAndHold T n s m t) =
      -A.price m t * positionChange A (buyAndHold T n s) m t := by
    intro t
    unfold positionChange
    ring
  unfold transfer
  simp_rw [he, buyAndHold_change T A ht, buyAndHold_inherited T A ht]
  by_cases hm : m = n <;> by_cases hd : StrictDescendant T n m <;>
    simp [hm, hd, Finset.sum_add_distrib, ite_and, mul_ite, ite_mul]

/-- Negative-cost unit transfers along every edge generate all negative-cost root claims. -/
theorem root_claims_of_edge_claims [DecidableEq N] (T : EventTree N)
    (M : Submodule ℝ (N → ℝ))
    (he : ∀ n p, T.predecessor n = some p →
      ∃ a : ℝ, a < 0 ∧ Pi.single p a + Pi.single n 1 ∈ M) :
    ∀ n, n ≠ T.root → ∃ a : ℝ, a < 0 ∧ Pi.single T.root a + Pi.single n 1 ∈ M := by
  intro n
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    intro hn
    cases hp : T.predecessor n with
    | none => exact (hn (T.root_unique n hp)).elim
    | some p =>
      obtain ⟨a, ha, ham⟩ := he n p hp
      by_cases hpr : p = T.root
      · exact ⟨a, ha, hpr ▸ ham⟩
      · obtain ⟨b, hb, hbm⟩ := ih p (T.earlier n p hp) hpr
        refine ⟨(-a) * b, mul_neg_of_pos_of_neg (neg_pos.mpr ha) hb, ?_⟩
        have hm := M.add_mem (M.smul_mem (-a) hbm) ham
        have hid : (-a) • ((Pi.single T.root b : N → ℝ) + Pi.single p 1) +
            (Pi.single p a + Pi.single n 1) =
            Pi.single T.root ((-a) * b) + Pi.single n 1 := by
          funext m
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs <;> ring
        rwa [hid] at hm

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rolling contingent claims

Kreps I, pp. 404 and 413–414, and Problem 16.6, p. 433. Each nonroot node has a
unit claim traded only at its immediate predecessor. Its actual transfer is the
purchase cost at that predecessor followed by one unit at its named node. Viability
forces each quote to be positive, and chaining these edge transfers proves completeness.
-/

namespace Kreps.TimeAndUncertainty

variable {N : Type*}

/-- A unit claim for every noninitial contingency, traded only at its immediate predecessor. -/
noncomputable def rollingClaims (T : EventTree (Option N)) (q : N → ℝ) :
    Securities (Option N) N := by
  classical
  exact ⟨T.predecessor, fun n s => T.predecessor (some s) = some n,
    fun n s => if T.predecessor (some s) = some n then q s else 0,
    fun n s => if n = some s then 1 else 0⟩

variable [Fintype N]

open Classical in
/-- A rolling claim's entire future dividend value is its single named payout. -/
theorem rollingClaims_future_value (T : EventTree (Option N)) (q : N → ℝ)
    (π : Option N → ℝ) (n : Option N) (s : N) :
    futureDividendValue T (rollingClaims T q) π n s =
      if StrictDescendant T n (some s) then π (some s) else 0 := by
  classical
  simp [futureDividendValue, rollingClaims, mul_ite, ← ite_and, and_comm]
  simp [ite_and]

/-- Unit quotes give an explicit viable rolling-claim market on every finite event tree. -/
theorem rollingClaims_one_viable (T : EventTree (Option N)) :
    Viable (rollingClaims T (fun _ => 1)) := by
  apply (lemma_16_11b T (rollingClaims T (fun _ => 1)) rfl
    (fun _ => zero_lt_one) ?_).1
  intro n s hn
  change T.predecessor (some s) = some n at hn
  have hd : StrictDescendant T n (some s) :=
    (strictDescendant_step T hn n).mpr (self_mem_ancestry T n)
  rw [presentValuePrice, rollingClaims_future_value]
  simp [rollingClaims, hn, hd]

open Classical in
/-- Buying one rolling claim releases its precise local unit-transfer vector. -/
theorem rollingClaims_unit_transfer (T : EventTree (Option N)) (q : N → ℝ)
    {s : N} {p : Option N} (hp : T.predecessor (some s) = some p) :
    transfer (rollingClaims T q) (buyAndHold T p s) =
      Pi.single p (-q s) + Pi.single (some s) 1 := by
  classical
  have hps : p ≠ some s := by
    intro he
    have h := T.earlier (some s) p hp
    rw [he] at h
    exact (lt_irrefl _ h)
  funext m
  rw [buyAndHold_transfer T (rollingClaims T q) rfl]
  by_cases hm : m = p
  · subst m
    simp [rollingClaims, hp, StrictDescendant, hps]
  · by_cases hs : m = some s
    · subst m
      have hd : StrictDescendant T p (some s) :=
        (strictDescendant_step T hp p).mpr (self_mem_ancestry T p)
      simp [rollingClaims, hm, hd]
    · simp [rollingClaims, hm, hs]

open Classical in
/-- Each rolling unit-transfer vector is attained by a legitimate buy-and-hold plan. -/
theorem rollingClaims_edge_mem (T : EventTree (Option N)) (q : N → ℝ)
    {s : N} {p : Option N} (hp : T.predecessor (some s) = some p) :
    Pi.single p (-q s) + Pi.single (some s) 1 ∈ transferSpace (rollingClaims T q) := by
  classical
  exact (mem_transferSpace _ _).mpr ⟨buyAndHold T p s,
    buyAndHold_legitimate T (rollingClaims T q) rfl hp,
    rollingClaims_unit_transfer T q hp⟩

/-- The quote of a viable rolling claim equals the positive ratio of its two node prices. -/
theorem rollingClaims_price_ratio (T : EventTree (Option N)) {q : N → ℝ}
    {π : Option N → ℝ} (hπ : π ∈ PricingVectors (transferSpace (rollingClaims T q)))
    {s : N} {p : Option N} (hp : T.predecessor (some s) = some p) :
    q s = π (some s) / π p := by
  classical
  have hz := hπ.2 _ (rollingClaims_edge_mem T q hp)
  rw [dotProduct_add, dotProduct_single, dotProduct_single] at hz
  apply (eq_div_iff (hπ.1 p).ne').mpr
  linarith

/-- Every rolling-claim quote is strictly positive in a viable market. -/
theorem rollingClaims_price_positive (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hv : Viable (rollingClaims T q)) (s : N) : 0 < q s := by
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  obtain ⟨p, hp⟩ := fullClaims_predecessor T hr s
  rw [rollingClaims_price_ratio T hπ hp]
  exact div_pos (hπ.1 (some s)) (hπ.1 p)

/-- **Problem 16.6, rolling claims:** the literal predecessor-to-node securities
give complete markets at every viable vector of quotes. -/
theorem problem_16_6_rolling (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hv : Viable (rollingClaims T q)) :
    Module.finrank ℝ (transferSpace (rollingClaims T q)) = Fintype.card (Option N) - 1 := by
  classical
  apply (lemma_16_10 hv T.root).mpr
  apply root_claims_of_edge_claims T
  intro n p hp
  cases n with
  | none =>
    have he : T.predecessor none = none := hr ▸ T.root_predecessor
    rw [he] at hp
    cases hp
  | some s =>
    exact ⟨-q s, neg_neg_of_pos (rollingClaims_price_positive T hr hv s),
      rollingClaims_edge_mem T q hp⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Assumption 16.5 and concrete claim structures

Kreps I, Assumption 16.5 and the contingent-claim examples, pp. 403–404. The
ex-dividend convention is already part of `transfer`. The remaining restrictions
are nonnegative dividends, no trading at terminal contingencies and earlier trading
before every nonzero payout. Terminal means having no strict future contingency;
on the book's finite information trees these are exactly the final-date nodes.
-/

namespace Kreps.TimeAndUncertainty

variable {N S : Type*}

/-- Assumption 16.5 on an event tree, retaining the already implemented ex-dividend convention. -/
def BookSecurities (T : EventTree N) (A : Securities N S) : Prop :=
  A.predecessor = T.predecessor ∧ (∀ n s, 0 ≤ A.dividend n s) ∧
    (∀ n s, A.trades n s → ∃ m, StrictDescendant T n m) ∧
    (∀ n s, A.dividend n s ≠ 0 → ∃ m, StrictDescendant T m n ∧ A.trades m s)

/-- A nonzero root dividend is excluded by the required earlier trading opportunity. -/
theorem bookSecurities_root_dividend {T : EventTree N} {A : Securities N S}
    (h : BookSecurities T A) (s : S) : A.dividend T.root s = 0 := by
  by_contra hn
  obtain ⟨m, hm, _⟩ := h.2.2.2 T.root s hn
  exact not_strictDescendant_root T m hm

/-- Full contingent claims satisfy every restriction in Assumption 16.5. -/
theorem fullClaims_bookSecurities (T : EventTree (Option N)) (hr : T.root = none)
    (q : N → ℝ) : BookSecurities T (fullClaims T q) := by
  classical
  have hs : ∀ s : N, StrictDescendant T none (some s) := by
    intro s
    exact ⟨hr ▸ root_mem_ancestry T (some s), by simp⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [fullClaims]
    split_ifs <;> norm_num
  · intro n s hn
    change n = none at hn
    subst n
    exact ⟨some s, hs s⟩
  · intro n s hn
    have he : n = some s := by
      by_contra he
      simp [fullClaims, he] at hn
    subst n
    exact ⟨none, hs s, rfl⟩

/-- Rolling claims satisfy every restriction in Assumption 16.5. -/
theorem rollingClaims_bookSecurities (T : EventTree (Option N)) (hr : T.root = none)
    (q : N → ℝ) : BookSecurities T (rollingClaims T q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [rollingClaims]
    split_ifs <;> norm_num
  · intro n s hn
    change T.predecessor (some s) = some n at hn
    exact ⟨some s, (strictDescendant_step T hn n).mpr (self_mem_ancestry T n)⟩
  · intro n s hn
    have he : n = some s := by
      by_contra he
      simp [rollingClaims, he] at hn
    subst n
    obtain ⟨p, hp⟩ := fullClaims_predecessor T hr s
    exact ⟨p, (strictDescendant_step T hp p).mpr (self_mem_ancestry T p), hp⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cash-flow values within an event subtree

Kreps I, Proposition 16.13, pp. 414–416. Extending trading at present-value prices
preserves every originally legitimate plan's cash flows. A portfolio restricted to
one successor subtree has zero total state-price value, giving the liquidation
identity used in the successor-rank argument.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- An ancestor of an ancestor is an ancestor on the primitive predecessor tree. -/
theorem ancestry_trans (T : EventTree N) {a b c : N}
    (hab : a ∈ ancestry T b) (hbc : b ∈ ancestry T c) : a ∈ ancestry T c := by
  induction c using (measure T.date).wf.induction with
  | h c ih =>
    cases hp : T.predecessor c with
    | none =>
      have hc := T.root_unique c hp
      subst c
      have hb : b = T.root := by simpa [ancestry_root] using hbc
      exact hb ▸ hab
    | some p =>
      rw [ancestry_step T hp, List.mem_cons] at hbc ⊢
      rcases hbc with rfl | hb
      · exact (List.mem_cons.mp (ancestry_step T hp ▸ hab))
      · exact Or.inr (ih p (T.earlier c p hp) hb)

/-- Strict ancestral order strictly increases the date rank. -/
theorem strictDescendant_date_lt (T : EventTree N) {n m : N}
    (h : StrictDescendant T n m) : T.date n < T.date m := by
  cases hp : T.predecessor m with
  | none =>
    have hm := T.root_unique m hp
    subst m
    exact (not_strictDescendant_root T n h).elim
  | some p =>
    exact (ancestor_date_le T ((strictDescendant_step T hp n).mp h)).trans_lt
      (T.earlier m p hp)

/-- Distinct immediate successors cannot lie in each other's subtrees. -/
theorem siblings_ancestry_iff (T : EventTree N) {n m p : N}
    (hn : T.predecessor n = some p) (hm : T.predecessor m = some p) :
    n ∈ ancestry T m ↔ n = m := by
  rw [ancestry_step T hm, List.mem_cons]
  exact ⟨fun h => h.resolve_right (not_mem_predecessor_ancestry T hn), Or.inl⟩

open Classical in
/-- Keep a portfolio only in the selected subtree, including its initial node. -/
noncomputable def cutPortfolio (T : EventTree N) (n : N) (y : N → S → ℝ)
    (m : N) (s : S) : ℝ := if n ∈ ancestry T m then y m s else 0

open Classical in
/-- Cutting a portfolio removes precisely the holdings entering the subtree's first node. -/
theorem inherited_cutPortfolio (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (y : N → S → ℝ) (s : S) :
    inherited A (cutPortfolio T n y) m s =
      if StrictDescendant T n m then inherited A y m s else 0 := by
  cases hp : T.predecessor m with
  | none => simp [inherited, ht, hp]
  | some p => simp [inherited, ht, hp, cutPortfolio, strictDescendant_step T hp]

variable [Fintype S]

/-- The value of inherited securities, including the dividend just paid at that node. -/
def inheritedValue (A : Securities N S) (y : N → S → ℝ) (n : N) : ℝ :=
  ∑ s, inherited A y n s * (A.price n s + A.dividend n s)

open Classical in
/-- Cutting removes the subtree-entry liquidation value and otherwise preserves its cash flows. -/
theorem cutPortfolio_transfer (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (y : N → S → ℝ) :
    transfer A (cutPortfolio T n y) m =
      (if n ∈ ancestry T m then transfer A y m else 0) -
        (if m = n then inheritedValue A y m else 0) := by
  classical
  by_cases hm : m = n
  · subst m
    simp only [transfer, inherited_cutPortfolio T A ht, StrictDescendant,
      ne_eq, not_true_eq_false, and_false, ite_false, cutPortfolio, self_mem_ancestry,
      ite_true, inheritedValue]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · by_cases hn : n ∈ ancestry T m
    · simp [transfer, inherited_cutPortfolio T A ht, cutPortfolio, StrictDescendant,
        hn, hm, Ne.symm hm]
    · simp [transfer, inherited_cutPortfolio T A ht, cutPortfolio, StrictDescendant, hn, hm]

variable [Fintype N]

/-- Extend every trading opportunity, quoting the present value of the original dividends. -/
noncomputable def tradingExtension (T : EventTree N) (A : Securities N S) (π : N → ℝ) :
    Securities N S := { A with trades := fun _ _ => True, price := presentValuePrice T A π }

/-- The chosen positive state-price vector prices every portfolio in the extended market. -/
theorem tradingExtension_pricing (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    π ∈ PricingVectors (transferSpace (tradingExtension T A π)) := by
  apply presentValue_pricing T (tradingExtension T A π) ht hπ
  intro n s _
  rfl

/-- Extended prices agree wherever trades occur, so every original legitimate plan has
exactly the same cash flows after trading opportunities are extended. -/
theorem tradingExtension_transfer (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) {y : N → S → ℝ} (hy : Legitimate A y) :
    transfer (tradingExtension T A π) y = transfer A y := by
  funext n
  apply Finset.sum_congr rfl
  intro s _
  change presentValuePrice T A π n s * (inherited A y n s - y n s) +
      inherited A y n s * A.dividend n s =
    A.price n s * (inherited A y n s - y n s) + inherited A y n s * A.dividend n s
  by_cases hs : A.trades n s
  · rw [lemma_16_11a_formula T A ht hπ hs]
  · rw [hy n s hs]
    simp

/-- Extending trading opportunities at the derived prices cannot remove an attainable transfer. -/
theorem tradingExtension_space_le (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) :
    transferSpace A ≤ transferSpace (tradingExtension T A π) := by
  intro ξ hξ
  obtain ⟨y, hy, he⟩ := (mem_transferSpace _ _).mp hξ
  exact (mem_transferSpace _ _).mpr ⟨y, fun _ _ h => (h trivial).elim,
    (tradingExtension_transfer T A ht hπ hy).trans he⟩

/-- In a complete market the trading extension leaves the entire attainable space unchanged. -/
theorem tradingExtension_space_eq (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) :
    transferSpace (tradingExtension T A π) = transferSpace A := by
  let : Nonempty N := ⟨T.root⟩
  apply le_antisymm ?_ (tradingExtension_space_le T A ht hπ)
  intro ξ hξ
  exact (complete_mem_iff hπ hd ξ).mpr ((tradingExtension_pricing T A ht hπ.1).2 ξ hξ)

open Classical in
/-- The state-price value of all cash flows in a node's subtree, including that node. -/
noncomputable def subtreeValue (T : EventTree N) (π ξ : N → ℝ) (n : N) : ℝ :=
  ∑ m, if n ∈ ancestry T m then π m * ξ m else 0

/-- Subtree valuation is additive in the transfer stream. -/
theorem subtreeValue_add (T : EventTree N) (π ξ η : N → ℝ) (n : N) :
    subtreeValue T π (ξ + η) n = subtreeValue T π ξ n + subtreeValue T π η n := by
  classical
  simp only [subtreeValue, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp

open Classical in
/-- A single payment contributes exactly when its node lies in the selected subtree. -/
theorem subtreeValue_single (T : EventTree N) (π : N → ℝ) (n m : N) (a : ℝ) :
    subtreeValue T π (Pi.single m a) n =
      if n ∈ ancestry T m then π m * a else 0 := by
  classical
  unfold subtreeValue
  have he : ∀ k, (if n ∈ ancestry T k then π k * (Pi.single m a : N → ℝ) k else 0) =
      if k = m then (if n ∈ ancestry T k then π k * a else 0) else 0 := by
    intro k
    by_cases hk : k = m <;> simp [hk]
  simp_rw [he]
  simp

open Classical in
/-- A root-financed unit claim affects exactly its own immediate-successor subtree. -/
theorem subtreeValue_root_claim (T : EventTree N) (π : N → ℝ) (a : ℝ) {n m p : N}
    (hn : T.predecessor n = some p) (hm : T.predecessor m = some p) :
    subtreeValue T π (Pi.single T.root a + Pi.single m 1) n =
      if n = m then π m else 0 := by
  have hnr : n ≠ T.root := by
    intro he
    rw [he, T.root_predecessor] at hn
    cases hn
  rw [subtreeValue_add, subtreeValue_single, subtreeValue_single]
  simp [ancestry_root, hnr, siblings_ancestry_iff T hn hm]

/-- The subtree's cash-flow value equals the value of the securities entering its first node.
This derives the liquidation identity from the primitive cash-flow and present-value formulas. -/
theorem subtree_value_eq_inherited (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n)
    (y : N → S → ℝ) (n : N) :
    subtreeValue T π (transfer (tradingExtension T A π) y) n =
      π n * inheritedValue (tradingExtension T A π) y n := by
  classical
  have hp := tradingExtension_pricing T A ht hπ
  have hl : Legitimate (tradingExtension T A π) (cutPortfolio T n y) :=
    fun _ _ h => (h trivial).elim
  have hz := hp.2 _ ((mem_transferSpace _ _).mpr ⟨cutPortfolio T n y, hl, rfl⟩)
  simp only [dotProduct, cutPortfolio_transfer T (tradingExtension T A π) ht,
    mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib] at hz
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
  exact sub_eq_zero.mp hz

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The lower bound on nondefunct securities

Kreps I, Proposition 16.13, pp. 414–416. Completeness supplies root-financed claims
for each immediate successor. The subtree cash-flow identity derives their liquidation
values from inherited portfolios. Defunct securities have zero successor payoff,
so the successor payoff map restricted to nondefunct securities must be surjective.
The dimension bound then gives the source's necessary number of securities.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- The immediate successor contingencies of a node. -/
abbrev ImmediateSuccessor (T : EventTree N) (n : N) := {m : N // T.predecessor m = some n}

/-- A nondefunct security has a nonzero dividend at some strict future contingency. -/
def Nondefunct (T : EventTree N) (A : Securities N S) (n : N) (s : S) : Prop :=
  ∃ m, StrictDescendant T n m ∧ A.dividend m s ≠ 0

/-- The finite security index remaining after the defunct securities are removed. -/
abbrev LiveSecurity (T : EventTree N) (A : Securities N S) (n : N) :=
  {s : S // Nondefunct T A n s}

/-- A successor of a strict successor is a strict successor of the original node. -/
theorem strictDescendant_trans (T : EventTree N) {a b c : N}
    (hab : StrictDescendant T a b) (hbc : StrictDescendant T b c) :
    StrictDescendant T a c := by
  refine ⟨ancestry_trans T hab.1 hbc.1, ?_⟩
  intro he
  have h := (strictDescendant_date_lt T hab).trans (strictDescendant_date_lt T hbc)
  rw [he] at h
  exact lt_irrefl _ h

variable [Fintype N] [Fintype S]

omit [Fintype S] in
/-- Defunct securities have neither a dividend nor continuation value at an immediate successor. -/
theorem defunct_successor_payoff_zero (T : EventTree N) (A : Securities N S) (π : N → ℝ)
    {n : N} {s : S} (hs : ¬ Nondefunct T A n s) (m : ImmediateSuccessor T n) :
    presentValuePrice T A π m.val s + A.dividend m.val s = 0 := by
  classical
  have hz : ∀ k, StrictDescendant T n k → A.dividend k s = 0 := by
    intro k hk
    by_contra he
    exact hs ⟨k, hk, he⟩
  have hnm : StrictDescendant T n m.val :=
    (strictDescendant_step T m.property n).mpr (self_mem_ancestry T n)
  have hv : futureDividendValue T A π m.val s = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : StrictDescendant T m.val k
    · simp [hk, hz k (strictDescendant_trans T hnm hk)]
    · simp [hk]
  simp [presentValuePrice, hv, hz m.val hnm]

open Classical in
/-- Sum the inherited portfolio's successor payoffs using only nondefunct securities. -/
theorem live_successor_payoff_sum (T : EventTree N) (A : Securities N S) (π : N → ℝ)
    (n : N) (v : S → ℝ) (m : ImmediateSuccessor T n) :
    (∑ s, v s * (presentValuePrice T A π m.val s + A.dividend m.val s)) =
      ∑ s : LiveSecurity T A n,
        v s.val * (presentValuePrice T A π m.val s.val + A.dividend m.val s.val) := by
  classical
  apply Finset.sum_congr_set {s | Nondefunct T A n s}
  · intro s hs
    rfl
  · intro s hs
    rw [defunct_successor_payoff_zero T A π hs m, mul_zero]

/-- State-price-weighted immediate-successor payoff of an inherited nondefunct portfolio. -/
noncomputable def successorPayoff (T : EventTree N) (A : Securities N S) (π : N → ℝ)
    (n : N) : (LiveSecurity T A n → ℝ) →ₗ[ℝ] (ImmediateSuccessor T n → ℝ) := by
  classical
  exact
    { toFun := fun v m => π m.val * ∑ s : LiveSecurity T A n,
        v s * (presentValuePrice T A π m.val s.val + A.dividend m.val s.val)
      map_add' := by
        intro v w
        funext m
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
        ring
      map_smul' := by
        intro a v
        funext m
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum]
        ring }

/-- Completeness forces the local payoff map to reach every successor contingent value. -/
theorem successorPayoff_surjective (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (n : N) :
    Function.Surjective (successorPayoff T A π n) := by
  classical
  let : Nonempty N := ⟨T.root⟩
  have hv : Viable A := viable_of_pricing hπ
  let L := successorPayoff T A π n
  have hunit : ∀ j : ImmediateSuccessor T n, ∃ v, L v = Pi.single j 1 := by
    intro j
    have hj : j.val ≠ T.root := by
      intro he
      have hp := j.property
      rw [he, T.root_predecessor] at hp
      cases hp
    obtain ⟨a, _, hm⟩ := (lemma_16_10 hv T.root).mp hd j.val hj
    obtain ⟨y, hy, he⟩ := (mem_transferSpace _ _).mp hm
    let v : LiveSecurity T A n → ℝ := fun s => y n s.val
    have hL : L v = Pi.single j (π j.val) := by
      funext i
      have hz := subtree_value_eq_inherited T A ht hπ.1 y i.val
      rw [tradingExtension_transfer T A ht hπ hy, he,
        subtreeValue_root_claim T π a i.property j.property] at hz
      have hpay : π i.val * inheritedValue (tradingExtension T A π) y i.val = L v i := by
        change π i.val * (∑ s, (A.predecessor i.val).elim 0 (fun m => y m s) *
          (presentValuePrice T A π i.val s + A.dividend i.val s)) = _
        rw [ht, i.property]
        simp only [Option.elim_some]
        rw [live_successor_payoff_sum T A π n (y n) i]
        rfl
      rw [hpay] at hz
      simpa only [Pi.single_apply, Subtype.ext_iff] using hz.symm
    refine ⟨(π j.val)⁻¹ • v, ?_⟩
    rw [map_smul, hL]
    funext i
    by_cases hi : i = j <;> simp [hi, (hπ.1 j.val).ne']
  choose v hv using hunit
  intro z
  refine ⟨∑ j, z j • v j, ?_⟩
  change L (∑ j, z j • v j) = z
  rw [map_sum]
  simp_rw [map_smul, hv]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

open Classical in
/-- Every viable complete market has at least as many nondefunct securities as
immediate successors, even without imposing nonnegativity on the dividend streams. -/
theorem nondefunct_security_bound (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hv : Viable A)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (n : N) :
    Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card (LiveSecurity T A n) := by
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  have h := LinearMap.finrank_le_finrank_of_surjective
    (successorPayoff_surjective T A ht hπ hd n)
  simpa using h

omit [Fintype N] [Fintype S] in
/-- Under Assumption 16.5 a nonzero future dividend is exactly a strictly positive one. -/
theorem nondefunct_iff_positive (T : EventTree N) (A : Securities N S)
    (hd : ∀ n s, 0 ≤ A.dividend n s) (n : N) (s : S) :
    Nondefunct T A n s ↔ ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s := by
  constructor
  · rintro ⟨m, hm, hs⟩
    exact ⟨m, hm, lt_of_le_of_ne (hd m s) (Ne.symm hs)⟩
  · rintro ⟨m, hm, hs⟩
    exact ⟨m, hm, hs.ne'⟩

open Classical in
/-- **Proposition 16.13, literal statement:** a viable complete market has at least
as many securities with a strictly positive future dividend as immediate successors. -/
theorem proposition_16_13 (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hdiv : ∀ n s, 0 ≤ A.dividend n s)
    (hv : Viable A) (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (n : N) :
    Fintype.card (ImmediateSuccessor T n) ≤
      Fintype.card {s : S // ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s} := by
  have hc : Fintype.card (LiveSecurity T A n) =
      Fintype.card {s : S // ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (nondefunct_iff_positive T A hdiv n))
  rw [← hc]
  exact nondefunct_security_bound T A ht hv hd n

end Kreps.TimeAndUncertainty

set_option linter.style.longLine false
#print axioms Kreps.TimeAndUncertainty.Securities
#print axioms Kreps.TimeAndUncertainty.Securities.mk
#print axioms Kreps.TimeAndUncertainty.Securities.predecessor
#print axioms Kreps.TimeAndUncertainty.Securities.trades
#print axioms Kreps.TimeAndUncertainty.Securities.price
#print axioms Kreps.TimeAndUncertainty.Securities.dividend
#print axioms Kreps.TimeAndUncertainty.inherited
#print axioms Kreps.TimeAndUncertainty.Legitimate
#print axioms Kreps.TimeAndUncertainty.legitimate_zero
#print axioms Kreps.TimeAndUncertainty.legitimate_add
#print axioms Kreps.TimeAndUncertainty.legitimate_smul
#print axioms Kreps.TimeAndUncertainty.tradingSpace
#print axioms Kreps.TimeAndUncertainty.transfer
#print axioms Kreps.TimeAndUncertainty.transferLinear
#print axioms Kreps.TimeAndUncertainty.transferSpace
#print axioms Kreps.TimeAndUncertainty.mem_transferSpace
#print axioms Kreps.TimeAndUncertainty.proposition_16_8a
#print axioms Kreps.TimeAndUncertainty.NoArbitrage
#print axioms Kreps.TimeAndUncertainty.PricingVectors
#print axioms Kreps.TimeAndUncertainty.noArbitrage_of_pricing
#print axioms Kreps.TimeAndUncertainty.pricing_cone
#print axioms Kreps.TimeAndUncertainty.InformationStructure
#print axioms Kreps.TimeAndUncertainty.InformationStructure.mk
#print axioms Kreps.TimeAndUncertainty.InformationStructure.information
#print axioms Kreps.TimeAndUncertainty.InformationStructure.initial
#print axioms Kreps.TimeAndUncertainty.InformationStructure.terminal
#print axioms Kreps.TimeAndUncertainty.InformationStructure.refines
#print axioms Kreps.TimeAndUncertainty.Contingency
#print axioms Kreps.TimeAndUncertainty.ancestor
#print axioms Kreps.TimeAndUncertainty.ancestor_mk
#print axioms Kreps.TimeAndUncertainty.ancestor_trans
#print axioms Kreps.TimeAndUncertainty.initial_unique
#print axioms Kreps.TimeAndUncertainty.terminalEquiv
#print axioms Kreps.TimeAndUncertainty.contingency_dates_distinct
#print axioms Kreps.TimeAndUncertainty.ancestor_unique
#print axioms Kreps.TimeAndUncertainty.unitSimplex
#print axioms Kreps.TimeAndUncertainty.unitSimplex_convex
#print axioms Kreps.TimeAndUncertainty.unitSimplex_compact
#print axioms Kreps.TimeAndUncertainty.single_mem_unitSimplex
#print axioms Kreps.TimeAndUncertainty.linear_eq_dot
#print axioms Kreps.TimeAndUncertainty.pricing_exists_of_noArbitrage
#print axioms Kreps.TimeAndUncertainty.proposition_16_8b_noArbitrage
#print axioms Kreps.TimeAndUncertainty.dotLinear
#print axioms Kreps.TimeAndUncertainty.dotLinear_surjective
#print axioms Kreps.TimeAndUncertainty.pricing_kernel_dimension
#print axioms Kreps.TimeAndUncertainty.complete_mem_iff
#print axioms Kreps.TimeAndUncertainty.proposition_16_9a
#print axioms Kreps.TimeAndUncertainty.arrowTransfer
#print axioms Kreps.TimeAndUncertainty.arrowTransfer_root
#print axioms Kreps.TimeAndUncertainty.lemma_16_10_necessary
#print axioms Kreps.TimeAndUncertainty.arrowTransfer_spans
#print axioms Kreps.TimeAndUncertainty.lemma_16_10_sufficient
#print axioms Kreps.TimeAndUncertainty.dotAnnihilator
#print axioms Kreps.TimeAndUncertainty.pricing_shift
#print axioms Kreps.TimeAndUncertainty.pricing_span_eq
#print axioms Kreps.TimeAndUncertainty.dotAnnihilatorEquiv
#print axioms Kreps.TimeAndUncertainty.proposition_16_8c_dimension
#print axioms Kreps.TimeAndUncertainty.proposition_16_8c_membership
#print axioms Kreps.TimeAndUncertainty.pricing_dimension_one_iff
#print axioms Kreps.TimeAndUncertainty.netTradeSet
#print axioms Kreps.TimeAndUncertainty.ConstrainedLNS
#print axioms Kreps.TimeAndUncertainty.constrainedLNS_iff_le
#print axioms Kreps.TimeAndUncertainty.NonnegativePrice
#print axioms Kreps.TimeAndUncertainty.ConstrainedEquilibrium
#print axioms Kreps.TimeAndUncertainty.ConstrainedEquilibrium.mk
#print axioms Kreps.TimeAndUncertainty.ConstrainedEquilibrium.feasible
#print axioms Kreps.TimeAndUncertainty.ConstrainedEquilibrium.budget
#print axioms Kreps.TimeAndUncertainty.ConstrainedEquilibrium.optimal
#print axioms Kreps.TimeAndUncertainty.ConstrainedEquilibrium.clearing
#print axioms Kreps.TimeAndUncertainty.weak_improvement_nonnegative
#print axioms Kreps.TimeAndUncertainty.proposition_16_15
#print axioms Kreps.TimeAndUncertainty.NonnegativeBundle
#print axioms Kreps.TimeAndUncertainty.ContingencyInsatiable
#print axioms Kreps.TimeAndUncertainty.FeasiblePlan
#print axioms Kreps.TimeAndUncertainty.EPPPE
#print axioms Kreps.TimeAndUncertainty.EPPPE.mk
#print axioms Kreps.TimeAndUncertainty.EPPPE.spot_nonnegative
#print axioms Kreps.TimeAndUncertainty.EPPPE.feasible
#print axioms Kreps.TimeAndUncertainty.EPPPE.optimal
#print axioms Kreps.TimeAndUncertainty.EPPPE.goods_clearing
#print axioms Kreps.TimeAndUncertainty.EPPPE.securities_clearing
#print axioms Kreps.TimeAndUncertainty.epppe_noArbitrage
#print axioms Kreps.TimeAndUncertainty.feasiblePlan_iff_consolidated
#print axioms Kreps.TimeAndUncertainty.BundleLNS
#print axioms Kreps.TimeAndUncertainty.bundleLNS_iff_le
#print axioms Kreps.TimeAndUncertainty.RegularConsumers
#print axioms Kreps.TimeAndUncertainty.Viable
#print axioms Kreps.TimeAndUncertainty.pricingUtility
#print axioms Kreps.TimeAndUncertainty.pricingUtility_continuous
#print axioms Kreps.TimeAndUncertainty.pricingUtility_monotone
#print axioms Kreps.TimeAndUncertainty.pricingUtility_lns
#print axioms Kreps.TimeAndUncertainty.pricingUtility_contingency
#print axioms Kreps.TimeAndUncertainty.viable_of_pricing
#print axioms Kreps.TimeAndUncertainty.noArbitrage_of_viable
#print axioms Kreps.TimeAndUncertainty.proposition_16_8b
#print axioms Kreps.TimeAndUncertainty.contingentValue
#print axioms Kreps.TimeAndUncertainty.WalrasianExchange
#print axioms Kreps.TimeAndUncertainty.WalrasianExchange.mk
#print axioms Kreps.TimeAndUncertainty.WalrasianExchange.price_nonnegative
#print axioms Kreps.TimeAndUncertainty.WalrasianExchange.consumption_nonnegative
#print axioms Kreps.TimeAndUncertainty.WalrasianExchange.budget
#print axioms Kreps.TimeAndUncertainty.WalrasianExchange.optimal
#print axioms Kreps.TimeAndUncertainty.WalrasianExchange.clearing
#print axioms Kreps.TimeAndUncertainty.contingentValue_sub
#print axioms Kreps.TimeAndUncertainty.proposition_16_9b
#print axioms Kreps.TimeAndUncertainty.lemma_16_10
#print axioms Kreps.TimeAndUncertainty.wheat_price_normalization
#print axioms Kreps.TimeAndUncertainty.slackSecurities
#print axioms Kreps.TimeAndUncertainty.slackUtility
#print axioms Kreps.TimeAndUncertainty.slackEndowment
#print axioms Kreps.TimeAndUncertainty.slackConsumption
#print axioms Kreps.TimeAndUncertainty.slackUtility_regular
#print axioms Kreps.TimeAndUncertainty.slackUtility_lns
#print axioms Kreps.TimeAndUncertainty.slackUtility_contingency
#print axioms Kreps.TimeAndUncertainty.slack_regularConsumers
#print axioms Kreps.TimeAndUncertainty.slack_epppe
#print axioms Kreps.TimeAndUncertainty.problem_16_4_counterexample
#print axioms Kreps.TimeAndUncertainty.ContingencyLNS
#print axioms Kreps.TimeAndUncertainty.problem_16_4_budget_binds
#print axioms Kreps.TimeAndUncertainty.EventTree
#print axioms Kreps.TimeAndUncertainty.EventTree.mk
#print axioms Kreps.TimeAndUncertainty.EventTree.root
#print axioms Kreps.TimeAndUncertainty.EventTree.predecessor
#print axioms Kreps.TimeAndUncertainty.EventTree.date
#print axioms Kreps.TimeAndUncertainty.EventTree.root_predecessor
#print axioms Kreps.TimeAndUncertainty.EventTree.root_unique
#print axioms Kreps.TimeAndUncertainty.EventTree.earlier
#print axioms Kreps.TimeAndUncertainty.ancestry
#print axioms Kreps.TimeAndUncertainty.ancestry_root
#print axioms Kreps.TimeAndUncertainty.ancestry_step
#print axioms Kreps.TimeAndUncertainty.ancestor_date_le
#print axioms Kreps.TimeAndUncertainty.not_mem_predecessor_ancestry
#print axioms Kreps.TimeAndUncertainty.ancestry_nodup
#print axioms Kreps.TimeAndUncertainty.self_mem_ancestry
#print axioms Kreps.TimeAndUncertainty.StrictDescendant
#print axioms Kreps.TimeAndUncertainty.strictDescendant_step
#print axioms Kreps.TimeAndUncertainty.not_strictDescendant_root
#print axioms Kreps.TimeAndUncertainty.precedingDate
#print axioms Kreps.TimeAndUncertainty.precedingDate_le
#print axioms Kreps.TimeAndUncertainty.precedingDate_lt
#print axioms Kreps.TimeAndUncertainty.informationPredecessor
#print axioms Kreps.TimeAndUncertainty.informationPredecessor_root
#print axioms Kreps.TimeAndUncertainty.informationPredecessor_none
#print axioms Kreps.TimeAndUncertainty.informationPredecessor_earlier
#print axioms Kreps.TimeAndUncertainty.informationEventTree
#print axioms Kreps.TimeAndUncertainty.informationEventTree_root_independent
#print axioms Kreps.TimeAndUncertainty.contingency_finite
#print axioms Kreps.TimeAndUncertainty.positionChange
#print axioms Kreps.TimeAndUncertainty.positionChange_zero
#print axioms Kreps.TimeAndUncertainty.positionChange_sum_ancestry
#print axioms Kreps.TimeAndUncertainty.inherited_eq_sum
#print axioms Kreps.TimeAndUncertainty.futureDividendValue
#print axioms Kreps.TimeAndUncertainty.presentValuePrice
#print axioms Kreps.TimeAndUncertainty.weighted_inherited_dividends
#print axioms Kreps.TimeAndUncertainty.transfer_presentValue_identity
#print axioms Kreps.TimeAndUncertainty.presentValue_pricing
#print axioms Kreps.TimeAndUncertainty.lemma_16_11b
#print axioms Kreps.TimeAndUncertainty.buyAndHold
#print axioms Kreps.TimeAndUncertainty.buyAndHold_change
#print axioms Kreps.TimeAndUncertainty.buyAndHold_legitimate
#print axioms Kreps.TimeAndUncertainty.lemma_16_11a_formula
#print axioms Kreps.TimeAndUncertainty.futureDividendValue_pos_iff
#print axioms Kreps.TimeAndUncertainty.lemma_16_11a_positive
#print axioms Kreps.TimeAndUncertainty.viable_security_price_nonnegative
#print axioms Kreps.TimeAndUncertainty.zeroSum_preimages
#print axioms Kreps.TimeAndUncertainty.contingentValue_continuous
#print axioms Kreps.TimeAndUncertainty.walrasian_budget_equality
#print axioms Kreps.TimeAndUncertainty.weighted_zero_of_nonpositive
#print axioms Kreps.TimeAndUncertainty.required_transfers_sum_zero
#print axioms Kreps.TimeAndUncertainty.walrasian_to_epppe
#print axioms Kreps.TimeAndUncertainty.reprice
#print axioms Kreps.TimeAndUncertainty.futureDividendValue_reprice
#print axioms Kreps.TimeAndUncertainty.presentValue_market
#print axioms Kreps.TimeAndUncertainty.UniversallyComplete
#print axioms Kreps.TimeAndUncertainty.proposition_16_12
#print axioms Kreps.TimeAndUncertainty.FuturesBudget
#print axioms Kreps.TimeAndUncertainty.FuturesPrices
#print axioms Kreps.TimeAndUncertainty.FuturesPosition
#print axioms Kreps.TimeAndUncertainty.futures_value
#print axioms Kreps.TimeAndUncertainty.futures_net_value
#print axioms Kreps.TimeAndUncertainty.futures_budget_implies_consolidated
#print axioms Kreps.TimeAndUncertainty.futures_position_feasible
#print axioms Kreps.TimeAndUncertainty.futures_budget_iff
#print axioms Kreps.TimeAndUncertainty.WheatInsatiable
#print axioms Kreps.TimeAndUncertainty.FuturesEquilibrium
#print axioms Kreps.TimeAndUncertainty.FuturesEquilibrium.mk
#print axioms Kreps.TimeAndUncertainty.FuturesEquilibrium.spot_nonnegative
#print axioms Kreps.TimeAndUncertainty.FuturesEquilibrium.futures_nonnegative
#print axioms Kreps.TimeAndUncertainty.FuturesEquilibrium.feasible
#print axioms Kreps.TimeAndUncertainty.FuturesEquilibrium.optimal
#print axioms Kreps.TimeAndUncertainty.FuturesEquilibrium.goods_clearing
#print axioms Kreps.TimeAndUncertainty.FuturesEquilibrium.futures_clearing
#print axioms Kreps.TimeAndUncertainty.dot_eq_of_zero_price
#print axioms Kreps.TimeAndUncertainty.futures_wheat_positive
#print axioms Kreps.TimeAndUncertainty.walrasian_wheat_positive
#print axioms Kreps.TimeAndUncertainty.futures_to_walrasian
#print axioms Kreps.TimeAndUncertainty.futuresPrices_of_wheat
#print axioms Kreps.TimeAndUncertainty.walrasian_to_futures
#print axioms Kreps.TimeAndUncertainty.futures_price_positive
#print axioms Kreps.TimeAndUncertainty.WheatRegularConsumers
#print axioms Kreps.TimeAndUncertainty.wheatRegularConsumers_regular
#print axioms Kreps.TimeAndUncertainty.proposition_16_4_forward
#print axioms Kreps.TimeAndUncertainty.proposition_16_4_reverse
#print axioms Kreps.TimeAndUncertainty.RescaledFutureSpot
#print axioms Kreps.TimeAndUncertainty.futures_budget_rescale
#print axioms Kreps.TimeAndUncertainty.futures_prices_rescale
#print axioms Kreps.TimeAndUncertainty.futures_equilibrium_rescale
#print axioms Kreps.TimeAndUncertainty.CashClaimsBudget
#print axioms Kreps.TimeAndUncertainty.CashClaimsPrices
#print axioms Kreps.TimeAndUncertainty.CashClaimsPosition
#print axioms Kreps.TimeAndUncertainty.cashClaims_net_value
#print axioms Kreps.TimeAndUncertainty.cashClaims_budget_implies_consolidated
#print axioms Kreps.TimeAndUncertainty.cashClaims_position_feasible
#print axioms Kreps.TimeAndUncertainty.cashClaims_budget_iff
#print axioms Kreps.TimeAndUncertainty.CashClaimsEquilibrium
#print axioms Kreps.TimeAndUncertainty.CashClaimsEquilibrium.mk
#print axioms Kreps.TimeAndUncertainty.CashClaimsEquilibrium.spot_nonnegative
#print axioms Kreps.TimeAndUncertainty.CashClaimsEquilibrium.claims_nonnegative
#print axioms Kreps.TimeAndUncertainty.CashClaimsEquilibrium.feasible
#print axioms Kreps.TimeAndUncertainty.CashClaimsEquilibrium.optimal
#print axioms Kreps.TimeAndUncertainty.CashClaimsEquilibrium.goods_clearing
#print axioms Kreps.TimeAndUncertainty.CashClaimsEquilibrium.claims_clearing
#print axioms Kreps.TimeAndUncertainty.cashClaims_to_walrasian
#print axioms Kreps.TimeAndUncertainty.cashClaimsPrices_one
#print axioms Kreps.TimeAndUncertainty.walrasian_to_cashClaims
#print axioms Kreps.TimeAndUncertainty.cashClaims_price_positive
#print axioms Kreps.TimeAndUncertainty.problem_16_2bc_forward
#print axioms Kreps.TimeAndUncertainty.problem_16_2bc_reverse
#print axioms Kreps.TimeAndUncertainty.realDividendMarket
#print axioms Kreps.TimeAndUncertainty.realDividendMarket_normalized
#print axioms Kreps.TimeAndUncertainty.RealEPPPE
#print axioms Kreps.TimeAndUncertainty.realEPPPE_iff
#print axioms Kreps.TimeAndUncertainty.real_contingent_wheat_price
#print axioms Kreps.TimeAndUncertainty.walrasian_to_realEPPPE
#print axioms Kreps.TimeAndUncertainty.real_complete_equivalence
#print axioms Kreps.TimeAndUncertainty.cornUtility
#print axioms Kreps.TimeAndUncertainty.cornUtility_continuous
#print axioms Kreps.TimeAndUncertainty.cornUtility_monotone
#print axioms Kreps.TimeAndUncertainty.cornUtility_lns
#print axioms Kreps.TimeAndUncertainty.cornUtility_contingency
#print axioms Kreps.TimeAndUncertainty.problem_16_2a_counterexample
#print axioms Kreps.TimeAndUncertainty.figure16Cell
#print axioms Kreps.TimeAndUncertainty.figure16Information
#print axioms Kreps.TimeAndUncertainty.figure16_decidable
#print axioms Kreps.TimeAndUncertainty.figure16Tree
#print axioms Kreps.TimeAndUncertainty.figure16_cell_counts
#print axioms Kreps.TimeAndUncertainty.figure16_node_count
#print axioms Kreps.TimeAndUncertainty.figure16_omega4_history
#print axioms Kreps.TimeAndUncertainty.figure16PossibleStates
#print axioms Kreps.TimeAndUncertainty.figure16Successors
#print axioms Kreps.TimeAndUncertainty.figure16StateMarkets
#print axioms Kreps.TimeAndUncertainty.figure16RollingMarkets
#print axioms Kreps.TimeAndUncertainty.figure16_state_markets_max
#print axioms Kreps.TimeAndUncertainty.figure16_rolling_markets_max
#print axioms Kreps.TimeAndUncertainty.figure16_rolling_simultaneous_max
#print axioms Kreps.TimeAndUncertainty.figure16_state_simultaneous_max
#print axioms Kreps.TimeAndUncertainty.figure16FullClaims
#print axioms Kreps.TimeAndUncertainty.figure16_full_claims_count
#print axioms Kreps.TimeAndUncertainty.figure16MarketTable
#print axioms Kreps.TimeAndUncertainty.table_16_1
#print axioms Kreps.TimeAndUncertainty.optimal_price_nonnegative
#print axioms Kreps.TimeAndUncertainty.UnrestrictedWalrasianExchange
#print axioms Kreps.TimeAndUncertainty.UnrestrictedWalrasianExchange.mk
#print axioms Kreps.TimeAndUncertainty.UnrestrictedWalrasianExchange.consumption_nonnegative
#print axioms Kreps.TimeAndUncertainty.UnrestrictedWalrasianExchange.budget
#print axioms Kreps.TimeAndUncertainty.UnrestrictedWalrasianExchange.optimal
#print axioms Kreps.TimeAndUncertainty.UnrestrictedWalrasianExchange.clearing
#print axioms Kreps.TimeAndUncertainty.unrestricted_to_walrasian
#print axioms Kreps.TimeAndUncertainty.weakly_preferred_expenditure_ge
#print axioms Kreps.TimeAndUncertainty.walrasian_exchange_pareto
#print axioms Kreps.TimeAndUncertainty.proposition_16_2_exchange
#print axioms Kreps.TimeAndUncertainty.claimAdjustedSpot
#print axioms Kreps.TimeAndUncertainty.claimAdjustedSpot_prices
#print axioms Kreps.TimeAndUncertainty.walrasian_to_cashClaims_at_prices
#print axioms Kreps.TimeAndUncertainty.problem_16_12
#print axioms Kreps.TimeAndUncertainty.fullClaims
#print axioms Kreps.TimeAndUncertainty.fullClaims_predecessor
#print axioms Kreps.TimeAndUncertainty.fullClaims_constant_legitimate
#print axioms Kreps.TimeAndUncertainty.fullClaims_holdings
#print axioms Kreps.TimeAndUncertainty.fullClaims_transfer
#print axioms Kreps.TimeAndUncertainty.fullClaims_feasible_iff
#print axioms Kreps.TimeAndUncertainty.fullClaims_unit_transfer
#print axioms Kreps.TimeAndUncertainty.fullClaims_pricing
#print axioms Kreps.TimeAndUncertainty.fullClaims_price_positive
#print axioms Kreps.TimeAndUncertainty.fullClaims_viable_iff
#print axioms Kreps.TimeAndUncertainty.fullClaims_complete
#print axioms Kreps.TimeAndUncertainty.fullClaims_to_cashClaims
#print axioms Kreps.TimeAndUncertainty.cashClaims_to_fullClaims
#print axioms Kreps.TimeAndUncertainty.problem_16_12_epppe
#print axioms Kreps.TimeAndUncertainty.root_mem_ancestry
#print axioms Kreps.TimeAndUncertainty.buyAndHold_inherited
#print axioms Kreps.TimeAndUncertainty.buyAndHold_transfer
#print axioms Kreps.TimeAndUncertainty.root_claims_of_edge_claims
#print axioms Kreps.TimeAndUncertainty.rollingClaims
#print axioms Kreps.TimeAndUncertainty.rollingClaims_future_value
#print axioms Kreps.TimeAndUncertainty.rollingClaims_one_viable
#print axioms Kreps.TimeAndUncertainty.rollingClaims_unit_transfer
#print axioms Kreps.TimeAndUncertainty.rollingClaims_edge_mem
#print axioms Kreps.TimeAndUncertainty.rollingClaims_price_ratio
#print axioms Kreps.TimeAndUncertainty.rollingClaims_price_positive
#print axioms Kreps.TimeAndUncertainty.problem_16_6_rolling
#print axioms Kreps.TimeAndUncertainty.BookSecurities
#print axioms Kreps.TimeAndUncertainty.bookSecurities_root_dividend
#print axioms Kreps.TimeAndUncertainty.fullClaims_bookSecurities
#print axioms Kreps.TimeAndUncertainty.rollingClaims_bookSecurities
#print axioms Kreps.TimeAndUncertainty.ancestry_trans
#print axioms Kreps.TimeAndUncertainty.strictDescendant_date_lt
#print axioms Kreps.TimeAndUncertainty.siblings_ancestry_iff
#print axioms Kreps.TimeAndUncertainty.cutPortfolio
#print axioms Kreps.TimeAndUncertainty.inherited_cutPortfolio
#print axioms Kreps.TimeAndUncertainty.inheritedValue
#print axioms Kreps.TimeAndUncertainty.cutPortfolio_transfer
#print axioms Kreps.TimeAndUncertainty.tradingExtension
#print axioms Kreps.TimeAndUncertainty.tradingExtension_pricing
#print axioms Kreps.TimeAndUncertainty.tradingExtension_transfer
#print axioms Kreps.TimeAndUncertainty.tradingExtension_space_le
#print axioms Kreps.TimeAndUncertainty.tradingExtension_space_eq
#print axioms Kreps.TimeAndUncertainty.subtreeValue
#print axioms Kreps.TimeAndUncertainty.subtreeValue_add
#print axioms Kreps.TimeAndUncertainty.subtreeValue_single
#print axioms Kreps.TimeAndUncertainty.subtreeValue_root_claim
#print axioms Kreps.TimeAndUncertainty.subtree_value_eq_inherited
#print axioms Kreps.TimeAndUncertainty.ImmediateSuccessor
#print axioms Kreps.TimeAndUncertainty.Nondefunct
#print axioms Kreps.TimeAndUncertainty.LiveSecurity
#print axioms Kreps.TimeAndUncertainty.strictDescendant_trans
#print axioms Kreps.TimeAndUncertainty.defunct_successor_payoff_zero
#print axioms Kreps.TimeAndUncertainty.live_successor_payoff_sum
#print axioms Kreps.TimeAndUncertainty.successorPayoff
#print axioms Kreps.TimeAndUncertainty.successorPayoff_surjective
#print axioms Kreps.TimeAndUncertainty.nondefunct_security_bound
#print axioms Kreps.TimeAndUncertainty.nondefunct_iff_positive
#print axioms Kreps.TimeAndUncertainty.proposition_16_13
