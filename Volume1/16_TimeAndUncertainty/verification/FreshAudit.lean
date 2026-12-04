import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic
import Mathlib.Data.Fintype.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Setoid.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Sort
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed whole-file copy of Volume1/14_GeneralEquilibrium/GeneralEquilibrium/Basic.lean
at repository commit `e95204fd561029e4aaabf3cdb3360ef1af226b77`.

# Economies and Walrasian equilibrium

Kreps I, Definitions 14.2–14.3 and Proposition 14.4, pp. 329–334.
Prices are unrestricted real vectors. Market clearing and social feasibility permit disposal.
Consumption spaces are arbitrary sets; the orthant assumption is explicit where needed.
-/

namespace Kreps.TimeAndUncertainty.GeneralEquilibrium

open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- The primitives of a finite private-ownership economy, pp. 329–330. -/
structure Economy (H F : Type*) [Fintype H] [Fintype F] (k : ℕ) where
  /-- Consumption spaces. -/
  consumption : H → Set (Fin k → ℝ)
  /-- Utility functions, restricted to the consumption spaces. -/
  utility : H → (Fin k → ℝ) → ℝ
  /-- Consumers' commodity endowments. -/
  endowment : H → Fin k → ℝ
  /-- Each consumer owns a bundle in her consumption space. -/
  endowment_mem : ∀ h, endowment h ∈ consumption h
  /-- Firms' production possibility sets. -/
  production : F → Set (Fin k → ℝ)
  /-- A firm has some available production plan. -/
  production_nonempty : ∀ f, (production f).Nonempty
  /-- Consumer ownership shares of firms. -/
  share : H → F → ℝ
  /-- Shares are nonnegative. -/
  share_nonneg : ∀ h f, 0 ≤ share h f
  /-- Consumers jointly own each entire firm. -/
  share_sum : ∀ f, ∑ h, share h f = 1

/-- Endogenous wealth from endowment and distributed profits, p. 331. -/
noncomputable def wealth (E : Economy H F k) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) : ℝ :=
  p ⬝ᵥ E.endowment h + ∑ f, E.share h f * (p ⬝ᵥ z f)

variable (E : Economy H F k) (p : Fin k → ℝ)
  (x : H → Fin k → ℝ) (z : F → Fin k → ℝ)

/-- Definition 14.2: consumer optimality, firm optimality, and market clearing with disposal. -/
structure WalrasianEquilibrium : Prop where
  /-- Consumption feasibility. -/
  consumption_mem : ∀ h, x h ∈ E.consumption h
  /-- Endogenous budget constraints. -/
  budget : ∀ h, p ⬝ᵥ x h ≤ wealth E p z h
  /-- Consumers maximize utility subject to their budgets. -/
  consumer_optimal : ∀ h y, y ∈ E.consumption h →
    p ⬝ᵥ y ≤ wealth E p z h → E.utility h y ≤ E.utility h (x h)
  /-- Production feasibility. -/
  production_mem : ∀ f, z f ∈ E.production f
  /-- Firms maximize profit at the same prices. -/
  firm_optimal : ∀ f y, y ∈ E.production f → p ⬝ᵥ y ≤ p ⬝ᵥ z f
  /-- Free disposal of aggregate excess supply. -/
  clearing : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

/-- Definition 14.3: an allocation is socially feasible if some production plans support it. -/
def SociallyFeasible (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  (∀ h, x h ∈ E.consumption h) ∧ ∃ z : F → Fin k → ℝ,
    (∀ f, z f ∈ E.production f) ∧
      ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

/-- Every equilibrium allocation is socially feasible. -/
theorem WalrasianEquilibrium.sociallyFeasible {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) : SociallyFeasible E x :=
  ⟨he.consumption_mem, z, he.production_mem, he.clearing⟩

/-- Endogenous wealth scales linearly with prices. -/
theorem wealth_scale (E : Economy H F k) (a : ℝ) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) : wealth E (a • p) z h = a * wealth E p z h := by
  simp only [wealth, smul_dotProduct, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- Proposition 14.4(a): multiplying equilibrium prices by a positive scalar preserves it. -/
theorem proposition_14_4a {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {a : ℝ} (ha : 0 < a) :
    WalrasianEquilibrium E (a • p) x z := by
  refine ⟨he.consumption_mem, ?_, ?_, he.production_mem, ?_, he.clearing⟩
  · intro h
    simpa only [smul_dotProduct, smul_eq_mul, wealth_scale] using
      mul_le_mul_of_nonneg_left (he.budget h) ha.le
  · intro h y hy hb
    apply he.consumer_optimal h y hy
    simpa only [smul_dotProduct, smul_eq_mul, wealth_scale, mul_le_mul_iff_right₀ ha] using hb
  · intro f y hy
    simpa only [smul_dotProduct, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (he.firm_optimal f y hy) ha.le

/-- Local insatiability on a consumption space, with the ambient metric. -/
def LocallyInsatiableOn (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ ε > 0, ∃ y ∈ X, dist y x < ε ∧ u x < u y

/-- Global insatiability on a consumption space. -/
def GloballyInsatiableOn (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∃ y ∈ X, u x < u y

/-- Local insatiability implies global insatiability. -/
theorem LocallyInsatiableOn.globally {X : Set (Fin k → ℝ)} {u}
    (hu : LocallyInsatiableOn X u) : GloballyInsatiableOn X u := by
  intro x hx
  obtain ⟨y, hy, _, hbetter⟩ := hu x hx 1 zero_lt_one
  exact ⟨y, hy, hbetter⟩

/-- Proposition 14.4(b): a locally insatiable consumer exhausts endogenous wealth.
The neighborhood argument of Proposition 3.1(d) works for arbitrary real prices. -/
theorem proposition_14_4b {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    p ⬝ᵥ x h = wealth E p z h := by
  apply le_antisymm (he.budget h)
  by_contra hn
  have hslack : p ⬝ᵥ x h < wealth E p z h := lt_of_not_ge hn
  have hc : Continuous (fun y : Fin k → ℝ => p ⬝ᵥ y) := by fun_prop
  have hopen : IsOpen {y : Fin k → ℝ | p ⬝ᵥ y < wealth E p z h} :=
    isOpen_lt hc continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen (x h) hslack
  obtain ⟨y, hy, hd, hu'⟩ := hu (x h) (he.consumption_mem h) ε hε
  exact (not_lt_of_ge (he.consumer_optimal h y hy (hb hd).le)) hu'

/-- Proposition 14.4(c): global insatiability excludes the zero price vector. -/
theorem proposition_14_4c {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : GloballyInsatiableOn (E.consumption h) (E.utility h)) : p ≠ 0 := by
  intro hp
  obtain ⟨y, hy, hbetter⟩ := hu (x h) (he.consumption_mem h)
  have hb : p ⬝ᵥ y ≤ wealth E p z h := by simp [hp, wealth]
  exact (not_lt_of_ge (he.consumer_optimal h y hy hb)) hbetter

/-- Profit maximizers earn nonnegative profits when doing nothing is feasible. -/
theorem equilibrium_profit_nonneg {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} (h0 : 0 ∈ E.production f) :
    0 ≤ p ⬝ᵥ z f := by simpa using he.firm_optimal f 0 h0

/-- Nonnegative profits make a consumer's initial endowment affordable, p. 331. -/
theorem endowment_affordable {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (h0 : ∀ f, 0 ∈ E.production f) (h : H) :
    p ⬝ᵥ E.endowment h ≤ wealth E p z h := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun f _ =>
    mul_nonneg (E.share_nonneg h f) (equilibrium_profit_nonneg he (h0 f)))

/-- Aggregate wealth is aggregate endowment value plus aggregate profit. -/
theorem aggregate_wealth (E : Economy H F k) (p : Fin k → ℝ) (z : F → Fin k → ℝ) :
    ∑ h, wealth E p z h = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  simp only [wealth, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_mul, E.share_sum, one_mul]

/-- Proposition 14.4(e), aggregate Walras' law. -/
theorem proposition_14_4e_walras {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    (∑ h, p ⬝ᵥ x h) = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  calc (∑ h, p ⬝ᵥ x h) = ∑ h, wealth E p z h :=
      Finset.sum_congr rfl fun h _ => proposition_14_4b he (hu h)
    _ = _ := aggregate_wealth E p z

end Kreps.TimeAndUncertainty.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed whole-file copy of Volume1/14_GeneralEquilibrium/GeneralEquilibrium/PriceProperties.lean
at repository commit `e95204fd561029e4aaabf3cdb3360ef1af226b77`.

# Equilibrium prices

Kreps I, Proposition 14.4(d–e) and Proposition 14.5, pp. 333–335.
The statements isolate the one-commodity conditions used in the printed proofs.
-/

namespace Kreps.TimeAndUncertainty.GeneralEquilibrium

open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Aggregate excess supply of a commodity. -/
noncomputable def excessSupply (E : Economy H F k) (x : H → Fin k → ℝ)
    (z : F → Fin k → ℝ) (i : Fin k) : ℝ :=
  (∑ h, E.endowment h i) + (∑ f, z f i) - ∑ h, x h i

/-- Market clearing means nonnegative aggregate excess supply. -/
theorem excessSupply_nonneg {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (i : Fin k) : 0 ≤ excessSupply E x z i :=
  sub_nonneg.mpr (he.clearing i)

/-- The value of aggregate excess supply, expanding the finite sums. -/
theorem value_excessSupply (E : Economy H F k) (p : Fin k → ℝ)
    (x : H → Fin k → ℝ) (z : F → Fin k → ℝ) :
    p ⬝ᵥ excessSupply E x z =
      (∑ h, p ⬝ᵥ E.endowment h) + (∑ f, p ⬝ᵥ z f) - ∑ h, p ⬝ᵥ x h := by
  simp only [dotProduct, excessSupply, mul_sub, mul_add, Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i f => p i * z f i),
    Finset.sum_comm (f := fun i h => p i * x h i)]

/-- Each component's price times excess supply is zero under aggregate Walras' law. -/
theorem equilibrium_complementarity {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (i : Fin k) :
    p i * excessSupply E x z i = 0 := by
  have hw : p ⬝ᵥ excessSupply E x z = 0 := by
    rw [value_excessSupply, proposition_14_4e_walras he hu, sub_self]
  have hnon : ∀ j ∈ Finset.univ, 0 ≤ p j * excessSupply E x z j :=
    fun j _ => mul_nonneg (hp j) (excessSupply_nonneg he j)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hw i (Finset.mem_univ i)

/-- Proposition 14.4(e): a good in strict excess supply has zero price. -/
theorem proposition_14_4e_free_good {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) {i : Fin k}
    (hs : 0 < excessSupply E x z i) : p i = 0 :=
  (mul_eq_zero.mp (equilibrium_complementarity he hp hu i)).resolve_right hs.ne'

/-- Strictly positive prices imply exact clearing under local insatiability. -/
theorem positive_prices_exact_clearing {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 < p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (i : Fin k) :
    (∑ h, x h i) = (∑ h, E.endowment h i) + ∑ f, z f i := by
  have hcomp := equilibrium_complementarity he (fun j => (hp j).le) hu i
  have hz := (mul_eq_zero.mp hcomp).resolve_left (hp i).ne'
  exact (sub_eq_zero.mp hz).symm

/-- A firm can freely dispose of a particular commodity. -/
def FreeDisposalGood (Z : Set (Fin k → ℝ)) (i : Fin k) : Prop :=
  ∀ y ∈ Z, ∀ t : ℝ, 0 ≤ t → y - t • Pi.single i 1 ∈ Z

/-- Proposition 14.4(d), firm case: free disposal of a good excludes a negative price. -/
theorem proposition_14_4d_firm {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} {i : Fin k}
    (hfd : FreeDisposalGood (E.production f) i) : 0 ≤ p i := by
  have h := he.firm_optimal f (z f - Pi.single i 1)
    (by simpa using hfd (z f) (he.production_mem f) 1 zero_le_one)
  simp only [dotProduct_sub, dotProduct_single, mul_one] at h
  linarith

/-- Proposition 14.4(d), consumer case: nondecreasing globally insatiable utility on the
nonnegative orthant excludes negative prices. -/
theorem proposition_14_4d_consumer {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hX : E.consumption h = Set.Ici 0)
    (hu : GloballyInsatiableOn (E.consumption h) (E.utility h))
    (hmono : MonotoneOn (E.utility h) (E.consumption h)) (i : Fin k) : 0 ≤ p i := by
  classical
  by_contra hn
  have hpi : p i < 0 := lt_of_not_ge hn
  obtain ⟨y, hy, hbetter⟩ := hu (x h) (he.consumption_mem h)
  let t : ℝ := (|p ⬝ᵥ y - wealth E p z h| + 1) / (-p i)
  have ht : 0 ≤ t := div_nonneg (by positivity) (neg_nonneg.mpr hpi.le)
  have hnew : y + t • Pi.single i 1 ∈ E.consumption h := by
    rw [hX] at hy ⊢
    intro j
    change 0 ≤ y j + t * (Pi.single i (1 : ℝ) : Fin k → ℝ) j
    exact add_nonneg (hy j) (mul_nonneg ht (by by_cases hji : j = i <;> simp [hji]))
  have hle : y ≤ y + t • Pi.single i 1 := by
    intro j
    change y j ≤ y j + t * (Pi.single i (1 : ℝ) : Fin k → ℝ) j
    exact le_add_of_nonneg_right (mul_nonneg ht (by by_cases hji : j = i <;> simp [hji]))
  have htp : t * p i = -(|p ⬝ᵥ y - wealth E p z h| + 1) := by
    dsimp [t]
    field_simp [hpi.ne]
  have hb : p ⬝ᵥ (y + t • Pi.single i 1) ≤ wealth E p z h := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_single]
    simp only [smul_eq_mul, mul_one, htp]
    linarith [le_abs_self (p ⬝ᵥ y - wealth E p z h)]
  have hopt := he.consumer_optimal h _ hnew hb
  exact not_lt_of_ge hopt (hbetter.trans_le (hmono hy hnew hle))

/-- Strict desirability of a good: increasing it alone strictly increases utility. -/
def StrictlyDesirableGood (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ)
    (i : Fin k) : Prop :=
  ∀ y ∈ X, ∀ t : ℝ, 0 < t → y + t • Pi.single i 1 ∈ X ∧ u y < u (y + t • Pi.single i 1)

/-- Proposition 14.5, part 1: a strictly desirable commodity has strictly positive price. -/
theorem proposition_14_5_part1 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H} {i : Fin k}
    (hi : StrictlyDesirableGood (E.consumption h) (E.utility h) i) : 0 < p i := by
  by_contra hn
  have hn' : p i ≤ 0 := le_of_not_gt hn
  obtain ⟨hy, hbetter⟩ := hi (x h) (he.consumption_mem h) 1 zero_lt_one
  have hb : p ⬝ᵥ (x h + (1 : ℝ) • Pi.single i 1) ≤ wealth E p z h := by
    simp only [one_smul, dotProduct_add, dotProduct_single, mul_one]
    linarith [he.budget h]
  exact (not_lt_of_ge (he.consumer_optimal h _ hy hb)) hbetter

/-- Proposition 14.5, part 2: an incremental input to a positively priced output also has
positive price. The hypothesis is required at every feasible production plan as in the book. -/
theorem proposition_14_5_part2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} {i j : Fin k} (hij : i ≠ j)
    (hi : 0 < p i)
    (htech : ∀ y ∈ E.production f, ∃ y' ∈ E.production f,
      0 < y' i - y i ∧ y' j - y j < 0 ∧ ∀ l, l ≠ i → l ≠ j → y' l = y l) :
    0 < p j := by
  classical
  by_contra hn
  have hj : p j ≤ 0 := le_of_not_gt hn
  obtain ⟨y, hy, hdi, hdj, hrest⟩ := htech (z f) (he.production_mem f)
  have hvec : y - z f = (y i - z f i) • Pi.single i 1 +
      (y j - z f j) • Pi.single j 1 := by
    ext l
    by_cases hli : l = i
    · subst l; simp [hij]
    by_cases hlj : l = j
    · subst l; simp [hij.symm]
    simp [hli, hlj, hrest l hli hlj]
  have hval : p ⬝ᵥ y - p ⬝ᵥ z f =
      (y i - z f i) * p i + (y j - z f j) * p j := by
    rw [← dotProduct_sub, hvec, dotProduct_add]
    simp only [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
  have hfirst : 0 < (y i - z f i) * p i := mul_pos hdi hi
  have hsecond : 0 ≤ (y j - z f j) * p j := mul_nonneg_of_nonpos_of_nonpos hdj.le hj
  linarith [he.firm_optimal f y hy]

end Kreps.TimeAndUncertainty.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The production-economy first welfare theorem

Selected definitions and proofs from Chapter 15 `EfficiencyAndCore/Welfare.lean`,
at repository commit `e95204fd561029e4aaabf3cdb3360ef1af226b77`.
The selection runs from `ParetoDominates` through `proposition_15_2` unchanged.
It uses the same attributed Chapter 14 economy, wealth and equilibrium definitions.
Kreps I, Proposition 15.2 and equations (15.1)–(15.2), pp. 360–362.
-/

namespace Kreps.TimeAndUncertainty.ProductionWelfare

open Kreps.TimeAndUncertainty.GeneralEquilibrium
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- A strict Pareto improvement: everyone weakly gains and someone strictly gains. -/
def ParetoDominates (E : Economy H F k) (y x : H → Fin k → ℝ) : Prop :=
  (∀ h, E.utility h (x h) ≤ E.utility h (y h)) ∧
    ∃ h, E.utility h (x h) < E.utility h (y h)

/-- Pareto efficiency within the socially feasible allocations, p. 360. -/
def ParetoEfficient (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ y, SociallyFeasible E y → ¬ ParetoDominates E y x

/-- The aggregate production-feasibility set permits negative coordinates, p. 359. -/
def AggregateFeasible (E : Economy H F k) : Set (Fin k → ℝ) :=
  {y | ∃ z : F → Fin k → ℝ, (∀ f, z f ∈ E.production f) ∧
    ∀ i, y i ≤ (∑ h, E.endowment h i) + ∑ f, z f i}

/-- The aggregate bundle of a feasible consumption allocation is technologically feasible. -/
theorem sociallyFeasible_sum {E : Economy H F k} {x} (hx : SociallyFeasible E x) :
    (∑ h, x h) ∈ AggregateFeasible E := by
  obtain ⟨_, z, hz, hc⟩ := hx
  exact ⟨z, hz, by simpa using hc⟩

/-- Local insatiability supplies a better bundle without crossing a strict budget bound. -/
theorem better_cheaper {X : Set (Fin k → ℝ)} {u : (Fin k → ℝ) → ℝ}
    (hu : LocallyInsatiableOn X u) {p x : Fin k → ℝ} {w : ℝ}
    (hx : x ∈ X) (hw : p ⬝ᵥ x < w) :
    ∃ y ∈ X, p ⬝ᵥ y < w ∧ u x < u y := by
  have ho : IsOpen {y : Fin k → ℝ | p ⬝ᵥ y < w} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho x hw
  obtain ⟨y, hy, hd, hu'⟩ := hu x hx ε hε
  exact ⟨y, hy, hb hd, hu'⟩

/-- A weakly preferred bundle cannot cost less than equilibrium wealth, p. 361. -/
theorem weakly_preferred_cost {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) {y : Fin k → ℝ}
    (hy : y ∈ E.consumption h) (hbetter : E.utility h (x h) ≤ E.utility h y) :
    wealth E p z h ≤ p ⬝ᵥ y := by
  by_contra hn
  obtain ⟨y', hy', hb, hs⟩ := better_cheaper hu hy (lt_of_not_ge hn)
  exact (not_lt_of_ge (he.consumer_optimal h y' hy' hb.le)) (hbetter.trans_lt hs)

/-- A strictly preferred bundle costs strictly more than equilibrium wealth, p. 361. -/
theorem strictly_preferred_cost {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H} {y : Fin k → ℝ}
    (hy : y ∈ E.consumption h) (hbetter : E.utility h (x h) < E.utility h y) :
    wealth E p z h < p ⬝ᵥ y := by
  by_contra hn
  exact (not_lt_of_ge (he.consumer_optimal h y hy (le_of_not_gt hn))) hbetter

/-- Nonnegative prices preserve the coordinatewise feasibility order. -/
theorem dot_mono {p a b : Fin k → ℝ} (hp : 0 ≤ p) (hab : a ≤ b) :
    p ⬝ᵥ a ≤ p ⬝ᵥ b :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (hp i)

/-- **Equation (15.1):** aggregate feasible goods cannot exceed aggregate equilibrium wealth. -/
theorem equation_15_1 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p) {y : Fin k → ℝ}
    (hy : y ∈ AggregateFeasible E) : p ⬝ᵥ y ≤ ∑ h, wealth E p z h := by
  obtain ⟨z', hz', hc⟩ := hy
  have hbound : y ≤ (∑ h, E.endowment h) + ∑ f, z' f := by
    intro i
    simpa using hc i
  calc p ⬝ᵥ y ≤ p ⬝ᵥ ((∑ h, E.endowment h) + ∑ f, z' f) := dot_mono hp hbound
    _ = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z' f := by
      rw [dotProduct_add, dotProduct_sum, dotProduct_sum]
    _ ≤ (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f :=
      add_le_add le_rfl (Finset.sum_le_sum fun f _ => he.firm_optimal f _ (hz' f))
    _ = _ := (aggregate_wealth E p z).symm

/-- **Equation (15.2):** any Pareto-improving allocation costs more than total wealth. -/
theorem equation_15_2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) {y}
    (hy : ∀ h, y h ∈ E.consumption h) (hd : ParetoDominates E y x) :
    (∑ h, wealth E p z h) < p ⬝ᵥ (∑ h, y h) := by
  rw [dotProduct_sum]
  obtain ⟨hw, h, hh⟩ := hd
  exact Finset.sum_lt_sum (fun h _ => weakly_preferred_cost he (hu h) (hy h) (hw h))
    ⟨h, Finset.mem_univ h, strictly_preferred_cost he (hy h) hh⟩

/-- **Proposition 15.2:** every nonnegative-price equilibrium with locally insatiable
consumers is Pareto efficient. No convexity or strict positivity of prices is needed. -/
theorem proposition_15_2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    ParetoEfficient E x := by
  refine ⟨he.sociallyFeasible, fun y hy hd => ?_⟩
  exact (not_lt_of_ge (equation_15_1 he hp (sociallyFeasible_sum hy)))
    (equation_15_2 he hu hy.1 hd)

end Kreps.TimeAndUncertainty.ProductionWelfare

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Contingency-stamped production economies

Kreps I, §16.2, Proposition 16.2 and Problem 16.1(a), pp. 389–391 and 432.
An explicit coordinate bijection relabels contingency × commodity as the finite
commodity space of Chapters 14–15. The production economy, ownership, endogenous
wealth, profit maximization and feasibility notions are the attributed copies of
those chapters. The four conclusions of Proposition 16.2 follow from primitive
Assumption 16.1, starting with unrestricted prices.
-/

namespace Kreps.TimeAndUncertainty

open _root_.Kreps.TimeAndUncertainty.GeneralEquilibrium
open scoped BigOperators

variable {N K : Type*} [Fintype N] [Fintype K]

/-- Enumerate every contingency-stamped commodity exactly once. -/
noncomputable def stampedCommodity (N K : Type*) [Fintype N] [Fintype K] :
    (N × K) ≃ Fin (Fintype.card (N × K)) := Fintype.equivFin (N × K)

/-- The designated wheat commodity in each contingency has its own coordinate. -/
noncomputable def stampedWheat (w : K) (n : N) : Fin (Fintype.card (N × K)) :=
  stampedCommodity N K (n, w)

/-- Distinct contingencies have distinct wheat coordinates. -/
theorem stampedWheat_injective (w : K) : Function.Injective (stampedWheat (N := N) w) := by
  intro n m h
  exact congrArg Prod.fst ((stampedCommodity N K).injective h)

/-- The stamped commodity space has exactly the source's product dimension. -/
theorem stamped_commodity_dimension : Fintype.card (N × K) = Fintype.card N * Fintype.card K :=
  Fintype.card_prod N K

/-- The curried contingency bundles and the Chapter 14 commodity vectors are equivalent. -/
noncomputable def relabelConsumption : (N → K → ℝ) ≃ (Fin (Fintype.card (N × K)) → ℝ) where
  toFun x i := x ((stampedCommodity N K).symm i).1 ((stampedCommodity N K).symm i).2
  invFun x n k := x (stampedCommodity N K (n, k))
  left_inv x := by funext n k; simp
  right_inv x := by funext i; simp

/-- Relabeling preserves the full nonnegative consumption space. -/
theorem relabelConsumption_nonnegative (x : N → K → ℝ) :
    0 ≤ relabelConsumption x ↔ NonnegativeBundle x := by
  constructor
  · intro hx n k
    have h := hx (stampedCommodity N K (n, k))
    simpa [relabelConsumption] using h
  · intro hx i
    exact hx _ _

/-- Relabeling preserves every price-times-quantity sum, hence all individual budget values. -/
theorem contingentValue_relabel (p x : N → K → ℝ) :
    relabelConsumption p ⬝ᵥ relabelConsumption x = contingentValue p x := by
  change (∑ i, p ((stampedCommodity N K).symm i).1 ((stampedCommodity N K).symm i).2 *
      x ((stampedCommodity N K).symm i).1 ((stampedCommodity N K).symm i).2) = _
  rw [(stampedCommodity N K).symm.sum_comp (fun a : N × K => p a.1 a.2 * x a.1 a.2)]
  exact Fintype.sum_prod_type _

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Global insatiability in one coordinate, without changing any other commodity. -/
def CommodityInsatiable (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) (i : Fin k) : Prop :=
  ∀ x ∈ X, ∃ z ∈ X, (∀ j, j ≠ i → z j = x j) ∧ u x < u z

/-- Assumption 16.1 for the Chapter 14 production economy with designated wheat coordinates. -/
def ProductionRegularConsumers (E : Economy H F k) (wheat : N → Fin k) : Prop :=
  (∀ h, E.consumption h = Set.Ici 0 ∧
    ContinuousOn (E.utility h) (E.consumption h) ∧
    MonotoneOn (E.utility h) (E.consumption h) ∧
    LocallyInsatiableOn (E.consumption h) (E.utility h)) ∧
    ∀ n, ∃ h, CommodityInsatiable (E.consumption h) (E.utility h) (wheat n)

omit [Fintype N] [Fintype K] in
/-- Global insatiability in wheat forces its price to be positive, with firms and profit income. -/
theorem production_wheat_price_positive {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 ≤ p i) {h : H} {i : Fin k}
    (hi : CommodityInsatiable (E.consumption h) (E.utility h) i) : 0 < p i := by
  by_contra hn
  have hz : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
  obtain ⟨v, hv, hs, hu⟩ := hi (x h) (he.consumption_mem h)
  have hc : p ⬝ᵥ v = p ⬝ᵥ x h := dot_eq_of_zero_price hz hs
  exact (not_lt_of_ge (he.consumer_optimal h v hv (hc ▸ he.budget h))) hu

omit [Fintype N] [Fintype K] in
/-- The four conclusions of Proposition 16.2 for any enumeration of wheat coordinates. -/
theorem production_equilibrium_consequences [Nonempty H] {E : Economy H F k} {p x z}
    {wheat : N → Fin k} (he : WalrasianEquilibrium E p x z)
    (hu : ProductionRegularConsumers E wheat) :
    (∀ i, 0 ≤ p i) ∧ (∀ n, 0 < p (wheat n)) ∧
      (∀ h, p ⬝ᵥ x h = wealth E p z h) ∧ ProductionWelfare.ParetoEfficient E x := by
  obtain ⟨h⟩ := ‹Nonempty H›
  have hl : ∀ i, LocallyInsatiableOn (E.consumption i) (E.utility i) :=
    fun i => (hu.1 i).2.2.2
  have hp : ∀ i, 0 ≤ p i := proposition_14_4d_consumer he (hu.1 h).1
    (hl h).globally (hu.1 h).2.2.1
  refine ⟨hp, ?_, fun i => proposition_14_4b he (hl i),
    ProductionWelfare.proposition_15_2 he hp hl⟩
  intro n
  obtain ⟨i, hi⟩ := hu.2 n
  exact production_wheat_price_positive he hp hi

/-- **Proposition 16.2; Problem 16.1(a):** the full production-economy result,
on the literal finite contingency × commodity space, with unrestricted initial prices. -/
theorem proposition_16_2 [Nonempty H]
    {E : Economy H F (Fintype.card (N × K))} {p x z} {w : K}
    (he : WalrasianEquilibrium E p x z)
    (hu : ProductionRegularConsumers E (stampedWheat (N := N) w)) :
    (∀ i, 0 ≤ p i) ∧ (∀ n, 0 < p (stampedWheat w n)) ∧
      (∀ h, p ⬝ᵥ x h = wealth E p z h) ∧ ProductionWelfare.ParetoEfficient E x :=
  production_equilibrium_consequences he hu

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Spot-price signs from primitive consumer optimality

Kreps I, Problem 16.1(b,c), p. 432. The local argument allows any fixed vector
of available wealth: negative prices finance an improvement in the same contingency,
and zero wheat prices make a wheat improvement free. It therefore applies with
financial transfers and firm income held fixed. The general-security EPPPE wrappers
derive nonnegative prices and strict wheat prices explicitly.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K : Type*} [Fintype K]

/-- A negative spot price can finance any same-contingency improvement by accepting
enough of that good, contradicting nondecreasing preferences and optimality. -/
theorem spot_price_nonnegative {u : (N → K → ℝ) → ℝ} {x r : N → K → ℝ}
    {W : N → ℝ} (hx : NonnegativeBundle x) (hb : ∀ n, r n ⬝ᵥ x n ≤ W n)
    (hm : MonotoneOn u {z | NonnegativeBundle z}) {n : N}
    (hi : ContingencyInsatiable u n)
    (ho : ∀ z, NonnegativeBundle z → (∀ m, r m ⬝ᵥ z m ≤ W m) → u z ≤ u x)
    (k : K) : 0 ≤ r n k := by
  classical
  by_contra hn
  have hp : r n k < 0 := lt_of_not_ge hn
  obtain ⟨z, hz, hs, hu⟩ := hi x hx
  let a := max 0 ((W n - r n ⬝ᵥ z n) / r n k)
  have ha : 0 ≤ a := le_max_left _ _
  let v : N → K → ℝ := fun m j => z m j + if m = n ∧ j = k then a else 0
  have hzv : z ≤ v := by
    intro m j
    dsimp [v]
    split_ifs <;> linarith
  have hv : NonnegativeBundle v := fun m j => (hz m j).trans (hzv m j)
  have hcost : r n k * a ≤ W n - r n ⬝ᵥ z n := by
    have hmul := mul_le_mul_of_nonpos_left
      (le_max_right 0 ((W n - r n ⬝ᵥ z n) / r n k)) hp.le
    simpa [a, mul_div_cancel₀ _ hp.ne] using hmul
  have hbudget : ∀ m, r m ⬝ᵥ v m ≤ W m := by
    intro m
    by_cases hmn : m = n
    · subst m
      have he : r n ⬝ᵥ v n = r n ⬝ᵥ z n + r n k * a := by
        simp [dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite]
      rw [he]
      linarith
    · have he : v m = x m := by
        funext j
        simp [v, hmn, hs m hmn]
      rw [he]
      exact hb m
  exact (not_lt_of_ge (ho v hv hbudget)) (hu.trans_le (hm hz hv hzv))

/-- At nonnegative prices, same-contingency wheat insatiability rules out a zero wheat price. -/
theorem spot_wheat_positive {u : (Option N → K → ℝ) → ℝ}
    {x r : Option N → K → ℝ} {W : Option N → ℝ} {w : K} {n : Option N}
    (hx : NonnegativeBundle x) (hb : ∀ m, r m ⬝ᵥ x m ≤ W m)
    (hp : 0 ≤ r n w) (hi : WheatInsatiable u w n)
    (ho : ∀ z, NonnegativeBundle z → (∀ m, r m ⬝ᵥ z m ≤ W m) → u z ≤ u x) :
    0 < r n w := by
  by_contra hn
  have hr : r n w = 0 := le_antisymm (le_of_not_gt hn) hp
  obtain ⟨z, hz, hs, hw, hu⟩ := hi x hx
  have hbudget : ∀ m, r m ⬝ᵥ z m ≤ W m := by
    intro m
    by_cases hm : m = n
    · subst m
      rw [dot_eq_of_zero_price hr hw]
      exact hb n
    · rw [hs m hm]
      exact hb m
  exact (not_lt_of_ge (ho z hz hbudget)) hu

variable {S H : Type*} [Fintype S] [Fintype H]
variable (A : Securities N S) (u : H → (N → K → ℝ) → ℝ)
    (e : H → N → K → ℝ) (r : N → K → ℝ) (x : H → N → K → ℝ)
    (y : H → N → S → ℝ)

/-- Definition 16.6 before imposing the spot-price sign restriction in Problem 16.1(b). -/
structure UnrestrictedEPPPE : Prop where
  feasible : ∀ h, FeasiblePlan A r (e h) (x h) (y h)
  optimal : ∀ h z v, FeasiblePlan A r (e h) z v → u h z ≤ u h (x h)
  goods_clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k
  securities_clearing : ∀ n s, ∑ h, y h n s = 0

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

variable {N S K H : Type*} [Fintype N] [Fintype S] [Fintype K] [Fintype H]

/-- **Problem 16.1(b):** the omitted spot-price restriction follows from Assumption 16.1'. -/
theorem problem_16_1b {A : Securities N S} {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {r : N → K → ℝ} {y : H → N → S → ℝ}
    (he : UnrestrictedEPPPE A u e r x y) (hu : RegularConsumers u) : EPPPE A u e r x y := by
  refine ⟨?_, he.feasible, he.optimal, he.goods_clearing, he.securities_clearing⟩
  intro n k
  obtain ⟨h, hi⟩ := hu.2 n
  exact spot_price_nonnegative (he.feasible h).2.1 (he.feasible h).2.2 (hu.1 h).2.1 hi
    (fun z hz hb => he.optimal h z (y h) ⟨(he.feasible h).1, hz, hb⟩) k

/-- **Problem 16.1(c), arbitrary securities:** wheat is strictly positively priced at every
contingency under Assumption 16.1; the futures-price conclusion is in `FuturesEquilibria`. -/
theorem problem_16_1c {A : Securities (Option N) S} {w : K}
    {u : H → (Option N → K → ℝ) → ℝ} {e x : H → Option N → K → ℝ}
    {r : Option N → K → ℝ} {y : H → Option N → S → ℝ}
    (he : EPPPE A u e r x y) (hu : WheatRegularConsumers w u) (n : Option N) : 0 < r n w := by
  obtain ⟨h, hi⟩ := hu.2 n
  exact spot_wheat_positive (he.feasible h).2.1 (he.feasible h).2.2
    (he.spot_nonnegative n w) hi
    (fun z hz hb => he.optimal h z (y h) ⟨(he.feasible h).1, hz, hb⟩)

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent monetary units at every contingency

Kreps I, pp. 398–400 and 417–418. Rescaling each contingency's monetary unit
rescales spot prices and nominal claim holdings at that contingency. Root claim
prices adjust by the ratio of the two units. All budgets and equilibrium allocations
are preserved, and all-at-once prices change only by the root's common scalar.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K : Type*}

/-- Spot prices in the independently chosen contingency monetary units. -/
def scaledMoneySpot (r : Option N → K → ℝ) (a : Option N → ℝ) : Option N → K → ℝ :=
  fun n k => a n * r n k

/-- A claim's root price converts between the root and payoff monetary units. -/
noncomputable def scaledMoneyClaims (q : N → ℝ) (a : Option N → ℝ) : N → ℝ :=
  fun n => a none * q n / a (some n)

/-- The nominal payoff position scales with the monetary unit at the payoff contingency. -/
def scaledMoneyPosition (y : N → ℝ) (a : Option N → ℝ) : N → ℝ :=
  fun n => a (some n) * y n

variable [Fintype N] [Fintype K]

/-- Root expenditure on claims scales with the root's monetary unit. -/
theorem scaledMoney_claim_cost (q y : N → ℝ) {a : Option N → ℝ}
    (ha : ∀ n, 0 < a n) :
    scaledMoneyClaims q a ⬝ᵥ scaledMoneyPosition y a = a none * (q ⬝ᵥ y) := by
  simp only [dotProduct, scaledMoneyClaims, scaledMoneyPosition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  field_simp [(ha (some n)).ne']

omit [Fintype N] in
/-- Spot expenditure scales at exactly the corresponding contingency's factor. -/
theorem scaledMoney_spot_value (r x : Option N → K → ℝ) (a : Option N → ℝ)
    (n : Option N) : scaledMoneySpot r a n ⬝ᵥ x n = a n * (r n ⬝ᵥ x n) := by
  simp [scaledMoneySpot, dotProduct, Finset.mul_sum, mul_assoc]

/-- The literal monetary-claims budget is invariant under independent changes of units. -/
theorem cashClaims_budget_rescale (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) (y : N → ℝ) {a : Option N → ℝ}
    (ha : ∀ n, 0 < a n) :
    CashClaimsBudget (scaledMoneySpot r a) (scaledMoneyClaims q a) e x
      (scaledMoneyPosition y a) ↔ CashClaimsBudget r q e x y := by
  simp only [CashClaimsBudget, scaledMoney_spot_value, scaledMoney_claim_cost q y ha,
    scaledMoneyPosition, ← mul_add, mul_le_mul_iff_right₀ (ha none),
    mul_le_mul_iff_right₀ (ha (some _))]

omit [Fintype N] [Fintype K] in
/-- The associated all-at-once commodity prices change by the root scalar alone. -/
theorem cashClaims_prices_rescale (r : Option N → K → ℝ) (q : N → ℝ)
    {a : Option N → ℝ} (ha : ∀ n, 0 < a n) :
    CashClaimsPrices (scaledMoneySpot r a) (scaledMoneyClaims q a) =
      fun n k => a none * CashClaimsPrices r q n k := by
  funext n k
  cases n with
  | none => rfl
  | some n =>
    simp only [CashClaimsPrices, scaledMoneyClaims, scaledMoneySpot,
      Pi.smul_apply, smul_eq_mul]
    field_simp [(ha (some n)).ne']

variable {H : Type*} [Fintype H]

/-- Equilibrium, including exact claim clearing, is preserved by the explicit monetary rescaling. -/
theorem cashClaims_equilibrium_rescale {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : CashClaimsEquilibrium u e r q x y)
    {a : Option N → ℝ} (ha : ∀ n, 0 < a n) :
    CashClaimsEquilibrium u e (scaledMoneySpot r a) (scaledMoneyClaims q a) x
      (fun h => scaledMoneyPosition (y h) a) := by
  refine ⟨fun n k => mul_nonneg (ha n).le (he.spot_nonnegative n k),
    fun n => div_nonneg (mul_nonneg (ha none).le (he.claims_nonnegative n)) (ha (some n)).le,
    fun h => (cashClaims_budget_rescale r q (e h) (x h) (y h) ha).mpr (he.feasible h),
    ?_, he.goods_clearing, ?_⟩
  · intro h z v hv
    let v' : N → ℝ := fun n => v n / a (some n)
    have heq : scaledMoneyPosition v' a = v := by
      funext n
      dsimp [scaledMoneyPosition, v']
      field_simp [(ha (some n)).ne']
    apply he.optimal h z v'
    apply (cashClaims_budget_rescale r q (e h) z v' ha).mp
    rw [heq]
    exact hv
  · intro n
    simp [scaledMoneyPosition, ← Finset.mul_sum, he.claims_clearing n]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subjective expected utility on the information tree

Kreps I, Problem 16.3, p. 433. Utility evaluates each realized time path and sums
against finite subjective probabilities. A contingency's probability is the total
probability of its information cell. Updating one contingent bundle updates exactly
one date in the paths of states in that cell, and changes no other state path.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {Ω K : Type*} {T : ℕ}

/-- The date-tagged information contingency reached by a state at a given date. -/
def stateContingency (I : InformationStructure Ω T) (ω : Ω) (t : Fin (T + 1)) :
    Contingency I := ⟨t, Quotient.mk _ ω⟩

/-- A state belongs to a contingency precisely when its date-tagged cell is that contingency. -/
def InCell (I : InformationStructure Ω T) (n : Contingency I) (ω : Ω) : Prop :=
  stateContingency I ω n.1 = n

/-- Realized consumption through time in one state of nature. -/
def statePath (I : InformationStructure Ω T) (x : Contingency I → K → ℝ) (ω : Ω) :
    Fin (T + 1) → K → ℝ := fun t => x (stateContingency I ω t)

/-- A noncontingent time path, consumed identically in all states of nature. -/
def commonHistory (I : InformationStructure Ω T) (b : Fin (T + 1) → K → ℝ) :
    Contingency I → K → ℝ := fun n => b n.1

/-- Every state realizes the given common time path. -/
theorem statePath_commonHistory (I : InformationStructure Ω T)
    (b : Fin (T + 1) → K → ℝ) (ω : Ω) : statePath I (commonHistory I b) ω = b := rfl

open Classical in
/-- Replace consumption at one date-tagged information contingency. -/
noncomputable def replaceContingency (I : InformationStructure Ω T)
    (x : Contingency I → K → ℝ) (n : Contingency I) (v : K → ℝ) :
    Contingency I → K → ℝ := Function.update x n v

open Classical in
/-- A replacement changes the corresponding date in precisely its information cell's states. -/
theorem statePath_replaceContingency (I : InformationStructure Ω T)
    (x : Contingency I → K → ℝ) (n : Contingency I) (v : K → ℝ) (ω : Ω) :
    statePath I (replaceContingency I x n v) ω =
      if InCell I n ω then Function.update (statePath I x ω) n.1 v else statePath I x ω := by
  classical
  funext t
  by_cases ht : t = n.1
  · subst t
    by_cases hc : InCell I n ω
    · simp only [hc, ite_true, Function.update_self]
      change Function.update x n v (stateContingency I ω n.1) = v
      rw [show stateContingency I ω n.1 = n from hc]
      simp
    · simp only [hc, ite_false]
      exact Function.update_of_ne hc v x
  · have hn : stateContingency I ω t ≠ n := by
      intro he
      exact ht (congrArg Sigma.fst he)
    by_cases hc : InCell I n ω <;>
      simp [statePath, replaceContingency, hc, hn, ht]

/-- Agreement away from a contingency identifies a plan as that contingency's replacement. -/
theorem eq_replaceContingency (I : InformationStructure Ω T)
    {x z : Contingency I → K → ℝ} {n : Contingency I}
    (hs : ∀ m, m ≠ n → z m = x m) : z = replaceContingency I x n (z n) := by
  classical
  funext m
  by_cases hm : m = n
  · subst m
    simp [replaceContingency]
  · simp [replaceContingency, hm, hs m hm]

variable [Fintype Ω]

/-- The source's subjective expected utility of a full contingent-consumption plan. -/
def expectedUtility (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (x : Contingency I → K → ℝ) : ℝ :=
  ∑ ω, p ω * U (statePath I x ω)

open Classical in
/-- Total subjective probability of the information cell at this contingency. -/
noncomputable def cellProbability (I : InformationStructure Ω T) (p : Ω → ℝ)
    (n : Contingency I) : ℝ := ∑ ω, if InCell I n ω then p ω else 0

/-- Nonnegative state probabilities give nonnegative contingency probabilities. -/
theorem cellProbability_nonnegative (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (n : Contingency I) : 0 ≤ cellProbability I p n := by
  classical
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact hp ω
  · exact le_rfl

/-- A positive cell probability supplies a state in that cell with strictly positive probability. -/
theorem positive_state_in_cell (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {n : Contingency I} (hn : 0 < cellProbability I p n) :
    ∃ ω, InCell I n ω ∧ 0 < p ω := by
  classical
  by_contra he
  push Not at he
  have hz : cellProbability I p n = 0 := by
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hc : InCell I n ω
    · have hpz : p ω = 0 := le_antisymm (he ω hc) (hp ω)
      simp [hc, hpz]
    · simp [hc]
  linarith

open Classical in
/-- For a common baseline path, the gain from one contingent replacement is its
cell probability times the gain in the corresponding time path. -/
theorem expectedUtility_common_replacement (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (b : Fin (T + 1) → K → ℝ)
    (n : Contingency I) (v : K → ℝ) :
    expectedUtility I p U (replaceContingency I (commonHistory I b) n v) -
      expectedUtility I p U (commonHistory I b) =
      cellProbability I p n * (U (Function.update b n.1 v) - U b) := by
  classical
  simp only [expectedUtility, statePath_replaceContingency, statePath_commonHistory,
    cellProbability, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : InCell I n ω <;> simp [hc, mul_sub]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exact expected-utility insatiability conditions

Kreps I, Problem 16.3, p. 433. For nondecreasing path utility and nonnegative
subjective probabilities, contingency-specific insatiability is equivalent to positive
probability of that information cell and date-specific insatiability of path utility.
With a nonempty finite state space, insatiability at every contingency is equivalent
to full support of probabilities and insatiability at every date of the common path utility.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {Ω K : Type*} [Fintype Ω] {T : ℕ}

open Classical in
/-- Testing a common path extracts a strictly improving date replacement weighted by cell mass. -/
theorem expected_common_improvement (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) {n : Contingency I}
    (hi : ContingencyInsatiable (expectedUtility I p U) n)
    (b : Fin (T + 1) → K → ℝ) (hb : NonnegativeBundle b) :
    ∃ v : K → ℝ, (∀ k, 0 ≤ v k) ∧
      0 < cellProbability I p n * (U (Function.update b n.1 v) - U b) := by
  classical
  obtain ⟨z, hz, hs, hu⟩ := hi (commonHistory I b) (fun m k => hb m.1 k)
  have he := eq_replaceContingency I hs
  refine ⟨z n, hz n, ?_⟩
  rw [← expectedUtility_common_replacement I p U b n (z n), ← he]
  exact sub_pos.mpr hu

/-- Insatiability at a contingency requires positive cell probability and date insatiability. -/
theorem expected_insatiability_necessary (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (U : (Fin (T + 1) → K → ℝ) → ℝ) {n : Contingency I}
    (hi : ContingencyInsatiable (expectedUtility I p U) n) :
    0 < cellProbability I p n ∧ ContingencyInsatiable U n.1 := by
  classical
  obtain ⟨v, _, hv⟩ := expected_common_improvement I p U hi 0 (fun _ _ => le_rfl)
  have hm : 0 < cellProbability I p n := by
    by_contra hn
    have hz : cellProbability I p n = 0 :=
      le_antisymm (le_of_not_gt hn) (cellProbability_nonnegative I hp n)
    rw [hz, zero_mul] at hv
    exact lt_irrefl _ hv
  refine ⟨hm, fun b hb => ?_⟩
  obtain ⟨v, hv, hbetter⟩ := expected_common_improvement I p U hi b hb
  refine ⟨Function.update b n.1 v, ?_, fun t ht => Function.update_of_ne ht v b, ?_⟩
  · intro t k
    by_cases ht : t = n.1
    · subst t
      simpa using hv k
    · simpa [Function.update_of_ne ht] using hb t k
  · exact sub_pos.mp ((mul_pos_iff_of_pos_left hm).mp hbetter)

/-- Positive cell probability and date-specific path insatiability suffice. Monotonicity
allows the improvement in a positive-probability state to weakly improve all other states. -/
theorem expected_insatiability_sufficient (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {U : (Fin (T + 1) → K → ℝ) → ℝ}
    (hm : MonotoneOn U {b | NonnegativeBundle b}) {n : Contingency I}
    (hn : 0 < cellProbability I p n) (hi : ContingencyInsatiable U n.1) :
    ContingencyInsatiable (expectedUtility I p U) n := by
  classical
  intro x hx
  obtain ⟨ω, hc, hpω⟩ := positive_state_in_cell I hp hn
  obtain ⟨b, hb, hs, hu⟩ := hi (statePath I x ω) (fun t k => hx _ k)
  let v : K → ℝ := fun k => max (x n k) (b n.1 k)
  let z := replaceContingency I x n v
  have hxz : x ≤ z := by
    intro m k
    by_cases hmn : m = n
    · subst m
      change x n k ≤ Function.update x n v n k
      simpa only [Function.update_self] using le_max_left (x n k) (b n.1 k)
    · simp [z, replaceContingency, hmn]
  have hz : NonnegativeBundle z := fun m k => (hx m k).trans (hxz m k)
  have hzpath : statePath I z ω = Function.update (statePath I x ω) n.1 v := by
    simpa only [z, hc, ite_true] using statePath_replaceContingency I x n v ω
  have hble : b ≤ statePath I z ω := by
    rw [hzpath]
    intro t k
    by_cases ht : t = n.1
    · subst t
      simpa only [Function.update_self] using le_max_right (x n k) (b n.1 k)
    · rw [Function.update_of_ne ht, hs t ht]
  have hstrict : U (statePath I x ω) < U (statePath I z ω) :=
    hu.trans_le (hm hb (fun t k => hz _ k) hble)
  refine ⟨z, hz, fun m hmn => by simp [z, replaceContingency, hmn], ?_⟩
  apply Finset.sum_lt_sum
  · intro ν _
    exact mul_le_mul_of_nonneg_left
      (hm (fun t k => hx _ k) (fun t k => hz _ k) (fun t k => hxz _ k)) (hp ν)
  · exact ⟨ω, Finset.mem_univ ω, mul_lt_mul_of_pos_left hstrict hpω⟩

/-- The exact one-contingency expected-utility criterion. Probability normalization is
unnecessary for this stronger statement, which in particular covers the source's beliefs. -/
theorem expected_insatiability_iff (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {U : (Fin (T + 1) → K → ℝ) → ℝ}
    (hm : MonotoneOn U {b | NonnegativeBundle b}) (n : Contingency I) :
    ContingencyInsatiable (expectedUtility I p U) n ↔
      0 < cellProbability I p n ∧ ContingencyInsatiable U n.1 :=
  ⟨expected_insatiability_necessary I hp U,
    fun h => expected_insatiability_sufficient I hp hm h.1 h.2⟩

omit [Fintype Ω] in
/-- Every date-tagged information cell contains a state. -/
theorem state_in_cell (I : InformationStructure Ω T) (n : Contingency I) :
    ∃ ω, InCell I n ω := by
  rcases n with ⟨t, c⟩
  induction c using Quotient.inductionOn with
  | h ω => exact ⟨ω, rfl⟩

/-- Full support gives positive probability to every information cell. -/
theorem cellProbability_positive_of_fullSupport (I : InformationStructure Ω T)
    {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (n : Contingency I) : 0 < cellProbability I p n := by
  classical
  obtain ⟨ω, hc⟩ := state_in_cell I n
  have hle : (if InCell I n ω then p ω else 0) ≤ cellProbability I p n := by
    unfold cellProbability
    apply Finset.single_le_sum (s := Finset.univ)
      (f := fun ν => if InCell I n ν then p ν else 0) (a := ω)
    · intro ν _
      split_ifs
      · exact (hp ν).le
      · exact le_rfl
    · exact Finset.mem_univ ω
  simp only [hc, ite_true] at hle
  exact (hp ω).trans_le hle

/-- Terminal information reveals the state, so its cell probability is its state probability. -/
theorem terminal_cellProbability (I : InformationStructure Ω T) (p : Ω → ℝ) (ω : Ω) :
    cellProbability I p (stateContingency I ω (Fin.last T)) = p ω := by
  classical
  have hc : ∀ ν, InCell I (stateContingency I ω (Fin.last T)) ν ↔ ν = ω := by
    intro ν
    constructor
    · intro he
      change (⟨Fin.last T, Quotient.mk _ ν⟩ : Contingency I) =
        ⟨Fin.last T, Quotient.mk _ ω⟩ at he
      have hq : Quotient.mk (I.information (Fin.last T)) ν = Quotient.mk _ ω :=
        eq_of_heq (Sigma.mk.inj he).2
      exact (I.terminal ν ω).mp (Quotient.exact hq)
    · rintro rfl
      rfl
  simp [cellProbability, hc]

/-- **Problem 16.3:** for nondecreasing path utility, insatiability at every contingency
holds exactly when subjective probabilities have full support and path utility is
globally insatiable separately at every date. -/
theorem problem_16_3 [Nonempty Ω] (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {U : (Fin (T + 1) → K → ℝ) → ℝ}
    (hm : MonotoneOn U {b | NonnegativeBundle b}) :
    (∀ n, ContingencyInsatiable (expectedUtility I p U) n) ↔
      (∀ ω, 0 < p ω) ∧ ∀ t, ContingencyInsatiable U t := by
  constructor
  · intro hi
    refine ⟨fun ω => ?_, fun t => ?_⟩
    · have h := (expected_insatiability_iff I hp hm _).mp
        (hi (stateContingency I ω (Fin.last T)))
      simpa only [terminal_cellProbability] using h.1
    · obtain ⟨ω⟩ := ‹Nonempty Ω›
      exact ((expected_insatiability_iff I hp hm _).mp (hi (stateContingency I ω t))).2
  · rintro ⟨hpos, hu⟩ n
    exact (expected_insatiability_iff I hp hm n).mpr
      ⟨cellProbability_positive_of_fullSupport I hpos n, hu n.1⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent one-period dividend patterns

Kreps I, Problem 16.7, p. 433. There are as many securities trading at a node as
immediate successors, their next-period dividend vectors are linearly independent,
and they pay nowhere else. These primitive assumptions give a dividend basis.
Actual buy-and-hold portfolios then generate each edge claim; positive state prices
determine its negative initial cost, and chaining the claims proves completeness.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- The securities traded at a specified contingency. -/
abbrev TradedSecurity (A : Securities N S) (n : N) := {s : S // A.trades n s}

variable [Fintype N] [Fintype S]

open Classical in
/-- Independent, correctly numerous local dividend vectors replicate any immediate-successor unit
claim by a legitimate portfolio; its negative purchase cost follows from positive state prices. -/
theorem local_dividend_unit_claim (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) (n : N)
    (hs : ∀ s, A.trades n s → ∀ m, A.dividend m s ≠ 0 → T.predecessor m = some n)
    (hc : Fintype.card (TradedSecurity A n) = Fintype.card (ImmediateSuccessor T n))
    (hi : LinearIndependent ℝ (fun s : TradedSecurity A n =>
      fun m : ImmediateSuccessor T n => A.dividend m.val s.val))
    (j : ImmediateSuccessor T n) :
    ∃ a : ℝ, a < 0 ∧ Pi.single n a + Pi.single j.val 1 ∈ transferSpace A := by
  classical
  let b := basisOfLinearIndependentOfCardEqFinrank'
    (fun s : TradedSecurity A n => fun m : ImmediateSuccessor T n => A.dividend m.val s.val)
    hi (by simpa using hc)
  have hcoe : ∀ s : TradedSecurity A n,
      b s = (fun m : ImmediateSuccessor T n => A.dividend m.val s.val) := by
    intro s
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hi (by simpa using hc)) s
  let c : TradedSecurity A n → ℝ := fun s => b.repr (Pi.single j 1) s
  have hrep : ∀ i : ImmediateSuccessor T n,
      (∑ s : TradedSecurity A n, c s * A.dividend i.val s.val) =
        (Pi.single j 1 : ImmediateSuccessor T n → ℝ) i := by
    intro i
    have h := congrFun (b.sum_repr (Pi.single j 1)) i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoe] using h
  let ξ : N → ℝ := ∑ s : TradedSecurity A n,
    c s • transfer A (buyAndHold T n s.val)
  let a := -(∑ s : TradedSecurity A n, c s * A.price n s.val)
  have hξ : ξ ∈ transferSpace A := by
    apply Submodule.sum_mem
    intro s _
    apply Submodule.smul_mem
    exact (mem_transferSpace _ _).mpr ⟨buyAndHold T n s.val,
      buyAndHold_legitimate T A ht s.property, rfl⟩
  have hjn : j.val ≠ n := by
    intro he
    have h := T.earlier j.val n j.property
    rw [he] at h
    exact lt_irrefl _ h
  have hξeq : ξ = Pi.single n a + Pi.single j.val 1 := by
    funext m
    by_cases hm : m = n
    · subst m
      simp [ξ, a, Finset.sum_apply, buyAndHold_transfer T A ht, StrictDescendant,
        Ne.symm hjn, Finset.sum_neg_distrib]
    · by_cases hp : T.predecessor m = some n
      · let i : ImmediateSuccessor T n := ⟨m, hp⟩
        have hd : StrictDescendant T n m :=
          (strictDescendant_step T hp n).mpr (self_mem_ancestry T n)
        simpa [ξ, Finset.sum_apply, buyAndHold_transfer T A ht, hm, hd,
          Pi.single_apply, Subtype.ext_iff, i] using hrep i
      · have hz : ∀ s : TradedSecurity A n, A.dividend m s.val = 0 := by
          intro s
          by_contra he
          exact hp (hs s.val s.property m he)
        have hmj : m ≠ j.val := by
          intro he
          exact hp (he ▸ j.property)
        simp [ξ, Finset.sum_apply, buyAndHold_transfer T A ht, hm, hmj, hz]
  have hvalue := hπ.2 ξ hξ
  rw [hξeq, dotProduct_add, dotProduct_single, dotProduct_single] at hvalue
  refine ⟨a, ?_, hξeq ▸ hξ⟩
  nlinarith [hπ.1 n, hπ.1 j.val]

open Classical in
/-- **Problem 16.7:** local linear independence, the exact number of dividend patterns,
and immediate-successor payout support give complete markets at every viable price system. -/
theorem problem_16_7 (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hv : Viable A)
    (hs : ∀ n s, A.trades n s → ∀ m, A.dividend m s ≠ 0 → T.predecessor m = some n)
    (hc : ∀ n, (∃ m, T.predecessor m = some n) →
      Fintype.card (TradedSecurity A n) = Fintype.card (ImmediateSuccessor T n))
    (hi : ∀ n, (∃ m, T.predecessor m = some n) →
      LinearIndependent ℝ (fun s : TradedSecurity A n =>
        fun m : ImmediateSuccessor T n => A.dividend m.val s.val)) :
    Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  apply (lemma_16_10 hv T.root).mpr
  apply root_claims_of_edge_claims T
  intro m n hm
  exact local_dividend_unit_claim T A ht hπ n (hs n) (hc n ⟨m, hm⟩)
    (hi n ⟨m, hm⟩) ⟨m, hm⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# State-based financial contingent claims

Kreps I, pp. 413–414 and Problem 16.6, p. 433. Each terminal state has a security
paying one there and zero elsewhere, traded precisely at its strict ancestors.
The present-value formula forces all positive pricing vectors to be proportional.
The previously proved annihilator characterization then proves completeness.
-/

namespace Kreps.TimeAndUncertainty

variable {N : Type*}

/-- A terminal contingency has no strictly later descendant. -/
def Terminal (T : EventTree N) (n : N) : Prop := ∀ m, ¬ StrictDescendant T n m

/-- Securities in the state-based family are indexed by terminal contingencies. -/
abbrev TerminalState (T : EventTree N) := {n : N // Terminal T n}

/-- Every contingency in a finite event tree lies on a terminal state's history. -/
theorem terminal_descendant [Finite N] (T : EventTree N) (n : N) :
    ∃ s : TerminalState T, n ∈ ancestry T s.val := by
  classical
  let := Fintype.ofFinite N
  let D := Finset.univ.filter (fun m => n ∈ ancestry T m)
  have hn : n ∈ D := by simp [D, self_mem_ancestry]
  obtain ⟨s, hs, hmax⟩ := D.exists_max_image T.date ⟨n, hn⟩
  have hns : n ∈ ancestry T s := (Finset.mem_filter.mp hs).2
  refine ⟨⟨s, ?_⟩, hns⟩
  intro m hm
  have hnm := ancestry_trans T hns hm.1
  have hle := hmax m (by simp [D, hnm])
  exact (not_lt_of_ge hle) (strictDescendant_date_lt T hm)

open Classical in
/-- The literal state-based claims: trade on the strict history and pay one at its terminal node. -/
noncomputable def stateClaims (T : EventTree N) (q : N → TerminalState T → ℝ) :
    Securities N (TerminalState T) where
  predecessor := T.predecessor
  trades := fun n s => StrictDescendant T n s.val
  price := q
  dividend := fun n s => if n = s.val then 1 else 0

/-- On a nontrivial horizon, the state-based family satisfies Assumption 16.5. -/
theorem stateClaims_bookSecurities (T : EventTree N) (q : N → TerminalState T → ℝ)
    (hr : ¬ Terminal T T.root) : BookSecurities T (stateClaims T q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [stateClaims]
    split_ifs <;> norm_num
  · intro n s hn
    exact ⟨s.val, hn⟩
  · intro n s hn
    have he : n = s.val := by
      by_contra he
      simp [stateClaims, he] at hn
    subst n
    have hs : T.root ≠ s.val := fun h => hr (h ▸ s.property)
    exact ⟨T.root, ⟨root_mem_ancestry T s.val, hs⟩,
      ⟨root_mem_ancestry T s.val, hs⟩⟩

variable [Fintype N]

open Classical in
/-- A terminal unit claim has state-price value equal to its one possible future payout. -/
theorem stateClaims_future_value (T : EventTree N) (q : N → TerminalState T → ℝ)
    (π : N → ℝ) (n : N) (s : TerminalState T) :
    futureDividendValue T (stateClaims T q) π n s =
      if StrictDescendant T n s.val then π s.val else 0 := by
  classical
  unfold futureDividendValue
  rw [Finset.sum_eq_single s.val]
  · simp [stateClaims]
  · intro m _ hm
    simp [stateClaims, hm]
  · simp

open Classical in
/-- Every traded state-based claim costs the ratio of terminal and current state prices. -/
theorem stateClaims_price_ratio (T : EventTree N) (q : N → TerminalState T → ℝ)
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace (stateClaims T q)))
    {n : N} {s : TerminalState T} (h : StrictDescendant T n s.val) :
    q n s = π s.val / π n := by
  have he := lemma_16_11a_formula T (stateClaims T q) rfl hπ h
  change q n s = presentValuePrice T (stateClaims T q) π n s at he
  simpa only [presentValuePrice, stateClaims_future_value, h, ite_true] using he

open Classical in
/-- Present-value quotes explicitly witness viability of the state-based security structure. -/
theorem stateClaims_viable (T : EventTree N) {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    Viable (stateClaims T (fun n s =>
      if StrictDescendant T n s.val then π s.val / π n else 0)) := by
  classical
  apply (lemma_16_11b T _ rfl hπ ?_).1
  intro n s hs
  change StrictDescendant T n s.val at hs
  change (if StrictDescendant T n s.val then π s.val / π n else 0) = _
  simp only [presentValuePrice, stateClaims_future_value, hs, ite_true]

open Classical in
/-- All positive pricing vectors of state-based claims have the same normalized node prices. -/
theorem stateClaims_pricing_proportional (T : EventTree N)
    (q : N → TerminalState T → ℝ) {π σ : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace (stateClaims T q)))
    (hσ : σ ∈ PricingVectors (transferSpace (stateClaims T q))) :
    σ = (σ T.root / π T.root) • π := by
  classical
  funext n
  change σ n = (σ T.root / π T.root) * π n
  by_cases hn : n = T.root
  · subst n
    exact (div_mul_cancel₀ _ (hπ.1 T.root).ne').symm
  obtain ⟨s, hs⟩ := terminal_descendant T n
  have hsr : T.root ≠ s.val := by
    intro he
    rw [← he, ancestry_root] at hs
    exact hn (by simpa using hs)
  have hroot : StrictDescendant T T.root s.val := ⟨root_mem_ancestry T _, hsr⟩
  have hrπ := stateClaims_price_ratio T q hπ hroot
  have hrσ := stateClaims_price_ratio T q hσ hroot
  have hleaf : σ s.val = (σ T.root / π T.root) * π s.val := by
    have he := (div_eq_div_iff (hπ.1 T.root).ne' (hσ.1 T.root).ne').mp
      (hrπ.symm.trans hrσ)
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (hπ.1 T.root).ne').mpr
    nlinarith
  by_cases he : n = s.val
  · simpa [he] using hleaf
  have hd : StrictDescendant T n s.val := ⟨hs, he⟩
  have hnπ := (eq_div_iff (hπ.1 n).ne').mp (stateClaims_price_ratio T q hπ hd)
  have hnσ := (eq_div_iff (hσ.1 n).ne').mp (stateClaims_price_ratio T q hσ hd)
  have hq : q n s ≠ 0 := by
    rw [stateClaims_price_ratio T q hπ hd]
    exact (div_pos (hπ.1 s.val) (hπ.1 n)).ne'
  apply mul_left_cancel₀ hq
  calc
    q n s * σ n = σ s.val := hnσ
    _ = (σ T.root / π T.root) * π s.val := hleaf
    _ = q n s * ((σ T.root / π T.root) * π n) := by rw [← hnπ]; ring

open Classical in
/-- **Problem 16.6, state-based claims:** every viable quote vector gives complete markets. -/
theorem problem_16_6_state (T : EventTree N) (q : N → TerminalState T → ℝ)
    (hv : Viable (stateClaims T q)) :
    Module.finrank ℝ (transferSpace (stateClaims T q)) = Fintype.card N - 1 := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  apply lemma_16_10_sufficient hπ T.root
  intro n _
  apply (proposition_16_8c_membership ⟨π, hπ⟩ _).mpr
  intro σ hσ
  rw [stateClaims_pricing_proportional T q hπ hσ]
  simp only [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hπ.1 T.root).ne']
  ring

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# State-based claims on the primitive information partitions

Kreps I, p. 413 and Problem 16.6. Terminal nodes are exactly the final-date
singleton information cells. The terminal-state indexing of `stateClaims` is
therefore equivalent to the original states of nature, and its trading predicate
means exactly that the contingency contains the state and precedes the final date.
-/

namespace Kreps.TimeAndUncertainty

variable {Ω : Type*} {T : ℕ}

/-- Every earlier realized information cell lies on the state's ancestral path. -/
theorem stateContingency_ancestor (I : InformationStructure Ω T) (ω₀ ω : Ω)
    {s t : Fin (T + 1)} (hst : s ≤ t) :
    stateContingency I ω s ∈ ancestry (informationEventTree I ω₀)
      (stateContingency I ω t) := by
  induction t using (measure Fin.val).wf.induction with
  | h t ih =>
    by_cases he : s = t
    · subst s
      exact self_mem_ancestry _ _
    have hp : 0 < t.val := by
      have hs := s.isLt
      have hne : s.val ≠ t.val := fun h => he (Fin.ext h)
      change s.val ≤ t.val at hst
      omega
    have hpred : (informationEventTree I ω₀).predecessor (stateContingency I ω t) =
        some (stateContingency I ω (precedingDate t)) := by
      simp [informationEventTree, informationPredecessor, stateContingency, hp, ancestor_mk]
    rw [ancestry_step _ hpred]
    apply List.mem_cons_of_mem
    apply ih (precedingDate t) (precedingDate_lt hp)
    change s.val ≤ t.val - 1
    have hne : s.val ≠ t.val := fun h => he (Fin.ext h)
    change s.val ≤ t.val at hst
    omega

/-- Every contingency on a realized ancestral path contains its realized state. -/
theorem inCell_of_state_ancestor (I : InformationStructure Ω T) (ω₀ ω : Ω)
    {n : Contingency I} {t : Fin (T + 1)}
    (hn : n ∈ ancestry (informationEventTree I ω₀) (stateContingency I ω t)) :
    InCell I n ω := by
  induction t using (measure Fin.val).wf.induction with
  | h t ih =>
    by_cases hp : 0 < t.val
    · have hpred : (informationEventTree I ω₀).predecessor (stateContingency I ω t) =
          some (stateContingency I ω (precedingDate t)) := by
        simp [informationEventTree, informationPredecessor, stateContingency, hp, ancestor_mk]
      rw [ancestry_step _ hpred, List.mem_cons] at hn
      rcases hn with rfl | hn
      · rfl
      · exact ih (precedingDate t) (precedingDate_lt hp) hn
    · have hpred : (informationEventTree I ω₀).predecessor (stateContingency I ω t) =
          none := by simp [informationEventTree, informationPredecessor, stateContingency, hp]
      have hr := (informationEventTree I ω₀).root_unique _ hpred
      rw [hr, ancestry_root, List.mem_singleton] at hn
      have he : n = stateContingency I ω t := hn.trans hr.symm
      rw [he]
      rfl

/-- Final-date contingencies, and only those, are terminal nodes of the information tree. -/
theorem information_terminal_iff (I : InformationStructure Ω T) (ω₀ : Ω)
    (n : Contingency I) : Terminal (informationEventTree I ω₀) n ↔ n.1 = Fin.last T := by
  constructor
  · intro hn
    obtain ⟨ω, hω⟩ := Quotient.exists_rep n.2
    have he : stateContingency I ω n.1 = n := by
      cases n
      simpa [stateContingency] using congrArg (Sigma.mk _) hω
    by_contra ht
    have hmem := stateContingency_ancestor I ω₀ ω (Fin.le_last n.1)
    rw [he] at hmem
    apply hn (stateContingency I ω (Fin.last T))
    exact ⟨hmem, fun h => ht (congrArg Sigma.fst h)⟩
  · intro ht m hm
    have hd := strictDescendant_date_lt (informationEventTree I ω₀) hm
    change n.1.val < m.1.val at hd
    rw [ht] at hd
    have := m.1.isLt
    simp only [Fin.val_last] at hd
    omega

/-- The state-based securities are indexed by exactly the original states of nature. -/
noncomputable def terminalStateEquiv (I : InformationStructure Ω T) (ω₀ : Ω) :
    TerminalState (informationEventTree I ω₀) ≃ Ω where
  toFun := fun n => terminalEquiv I
    ((information_terminal_iff I ω₀ n.val).mp n.property ▸ n.val.2)
  invFun := fun ω => ⟨stateContingency I ω (Fin.last T),
    (information_terminal_iff I ω₀ _).mpr rfl⟩
  left_inv := by
    intro n
    apply Subtype.ext
    rcases n with ⟨⟨t, q⟩, hn⟩
    have ht := (information_terminal_iff I ω₀ ⟨t, q⟩).mp hn
    dsimp at ht
    subst t
    change (⟨Fin.last T, (terminalEquiv I).symm (terminalEquiv I q)⟩ : Contingency I) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by intro ω; rfl

/-- Literal trading condition: the state belongs to the current cell, before the final date. -/
theorem stateClaims_information_trades (I : InformationStructure Ω T) (ω₀ ω : Ω)
    (q : Contingency I → TerminalState (informationEventTree I ω₀) → ℝ)
    (n : Contingency I) :
    (stateClaims (informationEventTree I ω₀) q).trades n
      ((terminalStateEquiv I ω₀).symm ω) ↔ n.1 < Fin.last T ∧ InCell I n ω := by
  change StrictDescendant (informationEventTree I ω₀) n
    (stateContingency I ω (Fin.last T)) ↔ _
  constructor
  · intro hn
    exact ⟨strictDescendant_date_lt _ hn, inCell_of_state_ancestor I ω₀ ω hn.1⟩
  · rintro ⟨ht, hn⟩
    have hmem := stateContingency_ancestor I ω₀ ω ht.le
    rw [show stateContingency I ω n.1 = n from hn] at hmem
    exact ⟨hmem, fun he => (ne_of_lt ht) (congrArg Sigma.fst he)⟩

open Classical in
/-- The state-based claim pays exactly one in its state's final contingency. -/
theorem stateClaims_information_dividend (I : InformationStructure Ω T) (ω₀ ω : Ω)
    (q : Contingency I → TerminalState (informationEventTree I ω₀) → ℝ)
    (n : Contingency I) :
    (stateClaims (informationEventTree I ω₀) q).dividend n
      ((terminalStateEquiv I ω₀).symm ω) =
      if n = stateContingency I ω (Fin.last T) then 1 else 0 := by
  have he : ((terminalStateEquiv I ω₀).symm ω).val =
      stateContingency I ω (Fin.last T) := rfl
  simp only [stateClaims, he]

open Classical in
/-- The literal state-based claims on any finite information structure are complete when viable. -/
theorem problem_16_6_information [Fintype Ω] (I : InformationStructure Ω T) (ω₀ : Ω)
    (q : Contingency I → TerminalState (informationEventTree I ω₀) → ℝ)
    (hv : Viable (stateClaims (informationEventTree I ω₀) q)) :
    Module.finrank ℝ (transferSpace (stateClaims (informationEventTree I ω₀) q)) =
      Fintype.card (Contingency I) - 1 :=
  problem_16_6_state _ q hv

/-- The book's positive-horizon state-based family obeys all primitive security restrictions. -/
theorem information_stateClaims_bookSecurities (I : InformationStructure Ω T) (ω₀ : Ω)
    (q : Contingency I → TerminalState (informationEventTree I ω₀) → ℝ) (hT : 0 < T) :
    BookSecurities (informationEventTree I ω₀) (stateClaims (informationEventTree I ω₀) q) := by
  apply stateClaims_bookSecurities
  intro ht
  have he := (information_terminal_iff I ω₀ _).mp ht
  have hv := congrArg Fin.val he
  change 0 = T at hv
  omega

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fixed-date debt examples

Kreps I, p. 404. A date-to-date debt pays one in every maturity-date contingency.
It can trade only at issue, or throughout the intervening dates. A third variant
opens in one particular contingency and trades only in its subtree before maturity.
Each literal construction is checked against every clause of Assumption 16.5.
-/

namespace Kreps.TimeAndUncertainty

variable {Ω : Type*} {T : ℕ}

/-- Every information contingency contains a state, without a representative as extra data. -/
theorem contingency_has_state (I : InformationStructure Ω T) (n : Contingency I) :
    ∃ ω, stateContingency I ω n.1 = n := by
  rcases n with ⟨t, q⟩
  induction q using Quotient.inductionOn with
  | _ ω => exact ⟨ω, rfl⟩

open Classical in
/-- A debt paying one at maturity, trading only on its issue date or throughout its life. -/
noncomputable def datedDebt (I : InformationStructure Ω T) (ω₀ : Ω)
    (issue maturity : Fin (T + 1)) (retrade : Bool) (q : Contingency I → Unit → ℝ) :
    Securities (Contingency I) Unit where
  predecessor := (informationEventTree I ω₀).predecessor
  trades := fun n _ => if retrade then issue ≤ n.1 ∧ n.1 < maturity else n.1 = issue
  price := q
  dividend := fun n _ => if n.1 = maturity then 1 else 0

/-- Fixed-date debt, with either printed trading convention, satisfies Assumption 16.5. -/
theorem datedDebt_bookSecurities (I : InformationStructure Ω T) (ω₀ : Ω)
    {issue maturity : Fin (T + 1)} (him : issue < maturity) (retrade : Bool)
    (q : Contingency I → Unit → ℝ) :
    BookSecurities (informationEventTree I ω₀) (datedDebt I ω₀ issue maturity retrade q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [datedDebt]
    split_ifs <;> norm_num
  · intro n s hn
    have ht : n.1 < maturity := by
      cases retrade <;> simp only [datedDebt, Bool.false_eq_true, ite_false,
        ite_true] at hn
      · exact hn ▸ him
      · exact hn.2
    have hnt : ¬ Terminal (informationEventTree I ω₀) n := by
      intro h
      have he := (information_terminal_iff I ω₀ n).mp h
      rw [he] at ht
      exact (not_lt_of_ge (Fin.le_last maturity)) ht
    unfold Terminal at hnt
    push Not at hnt
    exact hnt
  · intro n s hn
    have hm : n.1 = maturity := by
      by_contra hm
      simp [datedDebt, hm] at hn
    obtain ⟨ω, hω⟩ := contingency_has_state I n
    have ht : issue < n.1 := hm ▸ him
    have hmem := stateContingency_ancestor I ω₀ ω ht.le
    rw [hω] at hmem
    refine ⟨stateContingency I ω issue, ⟨hmem, ?_⟩, ?_⟩
    · intro he
      exact (ne_of_lt ht) (congrArg Sigma.fst he)
    · cases retrade <;> simp [datedDebt, stateContingency, him]

open Classical in
/-- A debt issued in one information cell, traded in its subtree and paid at the maturity date. -/
noncomputable def subtreeDebt (I : InformationStructure Ω T) (ω₀ : Ω)
    (issue : Contingency I) (maturity : Fin (T + 1)) (q : Contingency I → Unit → ℝ) :
    Securities (Contingency I) Unit where
  predecessor := (informationEventTree I ω₀).predecessor
  trades := fun n _ => issue ∈ ancestry (informationEventTree I ω₀) n ∧ n.1 < maturity
  price := q
  dividend := fun n _ =>
    if issue ∈ ancestry (informationEventTree I ω₀) n ∧ n.1 = maturity then 1 else 0

/-- The debt confined to its issuing contingency's subtree satisfies Assumption 16.5. -/
theorem subtreeDebt_bookSecurities (I : InformationStructure Ω T) (ω₀ : Ω)
    (issue : Contingency I) {maturity : Fin (T + 1)} (him : issue.1 < maturity)
    (q : Contingency I → Unit → ℝ) :
    BookSecurities (informationEventTree I ω₀) (subtreeDebt I ω₀ issue maturity q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [subtreeDebt]
    split_ifs <;> norm_num
  · intro n s hn
    have ht : n.1 < maturity := hn.2
    have hnt : ¬ Terminal (informationEventTree I ω₀) n := by
      intro h
      rw [(information_terminal_iff I ω₀ n).mp h] at ht
      exact (not_lt_of_ge (Fin.le_last maturity)) ht
    unfold Terminal at hnt
    push Not at hnt
    exact hnt
  · intro n s hn
    have hm : issue ∈ ancestry (informationEventTree I ω₀) n ∧ n.1 = maturity := by
      by_contra hm
      simp [subtreeDebt, hm] at hn
    refine ⟨issue, ⟨hm.1, ?_⟩, self_mem_ancestry _ _, him⟩
    intro he
    have hd := congrArg Sigma.fst he
    rw [hd, hm.2] at him
    exact lt_irrefl _ him

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Preferences depending on a hypothetical consumption plan

Kreps I, pp. 401–402. Coordinates are exactly `(c₀,w₀,c₁₁,w₁₁,c₁₂,w₁₂)`.
The literal utility is continuous and increasing, but the marginal utility of corn
in the realized state depends on planned corn consumption in the unrealized state.
The derivative formulas retain the necessary positive-corn boundary condition.
-/

namespace Kreps.TimeAndUncertainty

/-- The weighted corn aggregate in the literal six-coordinate utility on p. 401. -/
noncomputable def hypotheticalCorn (x : Fin 6 → ℝ) : ℝ := x 0 + x 2 / 2 + x 4 / 2

/-- The weighted wheat aggregate in the literal six-coordinate utility on p. 401. -/
noncomputable def hypotheticalWheat (x : Fin 6 → ℝ) : ℝ := x 1 + x 3 / 2 + x 5 / 2

/-- The book's exact nonseparable preference example. -/
noncomputable def hypotheticalUtility (x : Fin 6 → ℝ) : ℝ :=
  Real.sqrt (hypotheticalCorn x) + hypotheticalWheat x

/-- The literal utility is continuous, including at the zero-corn boundary. -/
theorem hypotheticalUtility_continuous : Continuous hypotheticalUtility := by
  unfold hypotheticalUtility hypotheticalCorn hypotheticalWheat
  fun_prop

/-- Increasing any consumption coordinate cannot reduce the literal utility. -/
theorem hypotheticalUtility_monotone : Monotone hypotheticalUtility := by
  intro x y hxy
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    dsimp [hypotheticalCorn]
    linarith [hxy 0, hxy 2, hxy 4]
  · dsimp [hypotheticalWheat]
    linarith [hxy 1, hxy 3, hxy 5]

/-- The literal utility is strictly increasing on its nonnegative consumption domain. -/
theorem hypotheticalUtility_strictMono : StrictMonoOn hypotheticalUtility (Set.Ici 0) := by
  intro x hx y _ hxy
  have hC : hypotheticalCorn x ≤ hypotheticalCorn y := by
    dsimp [hypotheticalCorn]
    linarith [hxy.le 0, hxy.le 2, hxy.le 4]
  have hW : hypotheticalWheat x ≤ hypotheticalWheat y := by
    dsimp [hypotheticalWheat]
    linarith [hxy.le 1, hxy.le 3, hxy.le 5]
  have hxpos : ∀ i, 0 ≤ x i := hx
  have hxC : 0 ≤ hypotheticalCorn x := by
    dsimp [hypotheticalCorn]
    linarith [hxpos 0, hxpos 2, hxpos 4]
  rcases hC.lt_or_eq with hC | hC
  · exact add_lt_add_of_lt_of_le (Real.sqrt_lt_sqrt hxC hC) hW
  · have hW' : hypotheticalWheat x < hypotheticalWheat y := by
      apply lt_of_le_of_ne hW
      intro he
      have heq : x = y := by
        funext i
        dsimp [hypotheticalCorn] at hC
        dsimp [hypotheticalWheat] at he
        have h0 := hxy.le 0
        have h1 := hxy.le 1
        have h2 := hxy.le 2
        have h3 := hxy.le 3
        have h4 := hxy.le 4
        have h5 := hxy.le 5
        fin_cases i <;> dsimp at * <;> linarith
      exact (ne_of_lt hxy) heq
    unfold hypotheticalUtility
    rw [hC]
    exact add_lt_add_right hW' _

/-- The literal utility is concave on the nonnegative six-good consumption space. -/
theorem hypotheticalUtility_concave : ConcaveOn ℝ (Set.Ici 0) hypotheticalUtility := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxpos : ∀ i, 0 ≤ x i := hx
  have hypos : ∀ i, 0 ≤ y i := hy
  have hxC : 0 ≤ hypotheticalCorn x := by
    dsimp [hypotheticalCorn]
    linarith [hxpos 0, hxpos 2, hxpos 4]
  have hyC : 0 ≤ hypotheticalCorn y := by
    dsimp [hypotheticalCorn]
    linarith [hypos 0, hypos 2, hypos 4]
  have hs := Real.strictConcaveOn_sqrt.concaveOn.2 hxC hyC ha hb hab
  have hC : hypotheticalCorn (a • x + b • y) =
      a * hypotheticalCorn x + b * hypotheticalCorn y := by
    simp only [hypotheticalCorn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hW : hypotheticalWheat (a • x + b • y) =
      a * hypotheticalWheat x + b * hypotheticalWheat y := by
    simp only [hypotheticalWheat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hypotheticalUtility, hC, hW, smul_eq_mul]
  simp only [smul_eq_mul] at hs
  nlinarith

/-- Marginal utility of realized-state corn is the printed inverse-square-root expression. -/
theorem hypothetical_corn_derivative (c₀ w₀ c₁₁ w₁₁ c₁₂ w₁₂ : ℝ)
    (hc : 0 < c₀ + c₁₁ / 2 + c₁₂ / 2) :
    HasDerivAt (fun c => hypotheticalUtility ![c₀, w₀, c, w₁₁, c₁₂, w₁₂])
      (1 / (4 * Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2))) c₁₁ := by
  have hl : HasDerivAt (fun c => c₀ + c / 2 + c₁₂ / 2) (1 / 2) c₁₁ :=
    (((hasDerivAt_id c₁₁).div_const 2).const_add c₀).add_const (c₁₂ / 2)
  have hs := HasDerivAt.sqrt hl hc.ne'
  have hf : HasDerivAt
      (fun c => Real.sqrt (c₀ + c / 2 + c₁₂ / 2) + (w₀ + w₁₁ / 2 + w₁₂ / 2))
      ((1 / 2) / (2 * Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2))) c₁₁ :=
    hs.add_const _
  have he : (1 / (4 * Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2))) =
      ((1 / 2) / (2 * Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2))) := by ring
  rw [he]
  simpa [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat] using hf

/-- Marginal utility of realized-state wheat is the constant one half. -/
theorem hypothetical_wheat_derivative (c₀ w₀ c₁₁ w₁₁ c₁₂ w₁₂ : ℝ) :
    HasDerivAt (fun w => hypotheticalUtility ![c₀, w₀, c₁₁, w, c₁₂, w₁₂])
      (1 / 2) w₁₁ := by
  have hf : HasDerivAt
      (fun w => Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2) + w₀ + w / 2 + w₁₂ / 2)
      (1 / 2) w₁₁ :=
    (((hasDerivAt_id w₁₁).div_const 2).const_add
      (Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2) + w₀)).add_const (w₁₂ / 2)
  have he : (fun w => hypotheticalUtility ![c₀, w₀, c₁₁, w, c₁₂, w₁₂]) =
      (fun w => Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2) + w₀ + w / 2 + w₁₂ / 2) := by
    funext w
    simp [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat, add_assoc]
  rw [he]
  exact hf

/-- Raising unrealized-state corn strictly lowers the realized-state corn marginal utility. -/
theorem hypothetical_corn_marginal_decreases (c₀ c₁₁ a b : ℝ) (hab : a < b)
    (ha : 0 < c₀ + c₁₁ / 2 + a / 2) :
    1 / (4 * Real.sqrt (c₀ + c₁₁ / 2 + b / 2)) <
      1 / (4 * Real.sqrt (c₀ + c₁₁ / 2 + a / 2)) := by
  apply one_div_lt_one_div_of_lt
  · positivity
  · apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact Real.sqrt_lt_sqrt ha.le (by linarith)

/-- A concrete conditional preference reversal caused only by the unrealized corn plan.
Both alternatives cost two at realized-state prices `(1,2)`; the comparison is exact. -/
theorem hypothetical_preference_reversal :
    hypotheticalUtility ![0, 0, 0, 1, 0, 0] < hypotheticalUtility ![0, 0, 2, 0, 0, 0] ∧
    hypotheticalUtility ![0, 0, 2, 0, 8, 0] < hypotheticalUtility ![0, 0, 0, 1, 8, 0] := by
  constructor
  · norm_num [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat]
  · norm_num [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conditional corn demand and unrealized consumption

Kreps I, pp. 401–402. At fixed positive spot prices and resources, conditional
optimization reduces to the compact interval of affordable corn quantities. A
maximizer exists, gives an actual optimal corn/wheat bundle, and its corn component
weakly decreases when the hypothetical corn plan increases. Weak comparison keeps
corner solutions, where demand need not change strictly.
-/

namespace Kreps.TimeAndUncertainty

/-- Conditional utility after using the remaining spot wealth to buy wheat. -/
noncomputable def hypotheticalSpotUtility (base cornPrice wheatPrice wealth corn : ℝ) : ℝ :=
  Real.sqrt (base + corn / 2) + (wealth - cornPrice * corn) / (2 * wheatPrice)

/-- A corn choice maximizes the literal conditional utility over its affordable interval. -/
def HypotheticalCornOptimal (base cornPrice wheatPrice wealth corn : ℝ) : Prop :=
  corn ∈ Set.Icc 0 (wealth / cornPrice) ∧
    ∀ c ∈ Set.Icc 0 (wealth / cornPrice),
      hypotheticalSpotUtility base cornPrice wheatPrice wealth c ≤
        hypotheticalSpotUtility base cornPrice wheatPrice wealth corn

/-- Conditional corn demand exists for positive prices and nonnegative spot wealth. -/
theorem hypotheticalCornOptimal_exists (base cornPrice wheatPrice wealth : ℝ)
    (hc : 0 < cornPrice) (hB : 0 ≤ wealth) :
    ∃ corn, HypotheticalCornOptimal base cornPrice wheatPrice wealth corn := by
  have hne : (Set.Icc (0 : ℝ) (wealth / cornPrice)).Nonempty :=
    ⟨0, le_rfl, div_nonneg hB hc.le⟩
  have hcont : Continuous (hypotheticalSpotUtility base cornPrice wheatPrice wealth) := by
    unfold hypotheticalSpotUtility
    fun_prop
  exact isCompact_Icc.exists_isMaxOn hne hcont.continuousOn

/-- Maximizing over corn and spending the remaining wealth gives an actual optimal spot bundle. -/
theorem hypotheticalCornOptimal_spot (base cornPrice wheatPrice wealth corn : ℝ)
    (hc : 0 < cornPrice) (hw : 0 < wheatPrice)
    (ho : HypotheticalCornOptimal base cornPrice wheatPrice wealth corn) :
    0 ≤ corn ∧ 0 ≤ (wealth - cornPrice * corn) / wheatPrice ∧
      cornPrice * corn + wheatPrice * ((wealth - cornPrice * corn) / wheatPrice) = wealth ∧
      ∀ c w : ℝ, 0 ≤ c → 0 ≤ w → cornPrice * c + wheatPrice * w ≤ wealth →
        Real.sqrt (base + c / 2) + w / 2 ≤
          hypotheticalSpotUtility base cornPrice wheatPrice wealth corn := by
  have hcap := (le_div_iff₀ hc).mp ho.1.2
  refine ⟨ho.1.1, div_nonneg (by nlinarith) hw.le, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hw.ne']
    ring
  · intro c w hc0 hw0 hb
    have hcc : c ≤ wealth / cornPrice := by
      apply (le_div_iff₀ hc).mpr
      nlinarith
    have hwle : w ≤ (wealth - cornPrice * c) / wheatPrice := by
      apply (le_div_iff₀ hw).mpr
      nlinarith
    have hu := ho.2 c ⟨hc0, hcc⟩
    unfold hypotheticalSpotUtility at hu
    have hhalf : w / 2 ≤ (wealth - cornPrice * c) / (2 * wheatPrice) := by
      convert div_le_div_of_nonneg_right hwle (by norm_num : (0 : ℝ) ≤ 2) using 1; ring
    unfold hypotheticalSpotUtility
    linarith

/-- The reduced spot objective is exactly the literal utility, up to fixed wheat consumption. -/
theorem hypotheticalSpotUtility_literal (c₀ w₀ c₁₂ w₁₂ cornPrice wheatPrice wealth corn : ℝ) :
    hypotheticalUtility
      ![c₀, w₀, corn, (wealth - cornPrice * corn) / wheatPrice, c₁₂, w₁₂] =
      hypotheticalSpotUtility (c₀ + c₁₂ / 2) cornPrice wheatPrice wealth corn + w₀ + w₁₂ / 2 := by
  simp [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat, hypotheticalSpotUtility,
    add_assoc, add_comm, add_left_comm, div_div]
  ring

/-- At zero wealth both hypothetical plans demand zero corn, so the comparative claim is weak. -/
theorem hypotheticalCornOptimal_zero_wealth (base cornPrice wheatPrice : ℝ) :
    HypotheticalCornOptimal base cornPrice wheatPrice 0 0 ∧
      ∀ c, HypotheticalCornOptimal base cornPrice wheatPrice 0 c → c = 0 := by
  constructor
  · simp [HypotheticalCornOptimal]
  · intro c hc
    have he := hc.1
    simp only [zero_div, Set.mem_Icc] at he
    exact le_antisymm he.2 he.1

/-- Square-root utility has strictly decreasing increments as the existing corn total increases. -/
theorem sqrt_increment_strictly_decreases {x y d : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hd : 0 < d) :
    Real.sqrt (y + d) - Real.sqrt (x + d) < Real.sqrt y - Real.sqrt x := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have hxd : 0 ≤ x + d := by linarith
  have hyd : 0 ≤ y + d := by linarith
  have hp := Real.sqrt_lt_sqrt hx hxy
  have hpd := Real.sqrt_lt_sqrt hxd (by linarith : x + d < y + d)
  have hxs := Real.sq_sqrt hx
  have hys := Real.sq_sqrt hy
  have hxds := Real.sq_sqrt hxd
  have hyds := Real.sq_sqrt hyd
  have hden : Real.sqrt y + Real.sqrt x < Real.sqrt (y + d) + Real.sqrt (x + d) := by
    exact add_lt_add (Real.sqrt_lt_sqrt hy (by linarith))
      (Real.sqrt_lt_sqrt hx (by linarith))
  have he : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    nlinarith
  have hed : (Real.sqrt (y + d) - Real.sqrt (x + d)) *
      (Real.sqrt (y + d) + Real.sqrt (x + d)) = y - x := by nlinarith
  have hden0 : 0 < Real.sqrt y + Real.sqrt x := by
    nlinarith [Real.sqrt_nonneg x]
  have hstrict := mul_pos (sub_pos.mpr hpd) (sub_pos.mpr hden)
  by_contra hn
  have hcompare := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hden0.le
  nlinarith

/-- A larger unrealized corn plan weakly lowers every optimal realized-state corn choice. -/
theorem hypotheticalCornOptimal_decreasing {a b cornPrice wheatPrice wealth ca cb : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hca : HypotheticalCornOptimal a cornPrice wheatPrice wealth ca)
    (hcb : HypotheticalCornOptimal b cornPrice wheatPrice wealth cb) : cb ≤ ca := by
  by_contra hn
  have hlt : ca < cb := lt_of_not_ge hn
  have hx : 0 ≤ a + ca / 2 := by linarith [hca.1.1]
  have hinc := sqrt_increment_strictly_decreases hx
    (by linarith : a + ca / 2 < a + cb / 2) (sub_pos.mpr hab)
  have h1 : a + cb / 2 + (b - a) = b + cb / 2 := by ring
  have h2 : a + ca / 2 + (b - a) = b + ca / 2 := by ring
  rw [h1, h2] at hinc
  have haopt := hca.2 cb hcb.1
  have hbopt := hcb.2 ca hca.1
  unfold hypotheticalSpotUtility at haopt hbopt
  linarith

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Realized-state choice under expected utility

Kreps I, p. 402. At a terminal contingency, changing its consumption changes
expected utility only through that state's realized path. Unrealized consumption
cannot reverse the conditional ranking. The literal square-root example violates
this property, even allowing distinct arbitrary path utilities for its two states.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {Ω K : Type*} {T : ℕ}

/-- The information cell at the last date contains just its realized state. -/
theorem terminal_inCell_iff (I : InformationStructure Ω T) (ω ν : Ω) :
    InCell I (stateContingency I ω (Fin.last T)) ν ↔ ν = ω := by
  constructor
  · intro he
    change (⟨Fin.last T, Quotient.mk _ ν⟩ : Contingency I) =
      ⟨Fin.last T, Quotient.mk _ ω⟩ at he
    have hq : Quotient.mk (I.information (Fin.last T)) ν = Quotient.mk _ ω :=
      eq_of_heq (Sigma.mk.inj he).2
    exact (I.terminal ν ω).mp (Quotient.exact hq)
  · rintro rfl
    rfl

variable [Fintype Ω]

/-- A terminal consumption replacement changes only the realized state's expected-utility term. -/
theorem expected_terminal_replacement (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (x : Contingency I → K → ℝ)
    (ω : Ω) (v : K → ℝ) :
    expectedUtility I p U (replaceContingency I x (stateContingency I ω (Fin.last T)) v) -
      expectedUtility I p U x =
      p ω * (U (Function.update (statePath I x ω) (Fin.last T) v) - U (statePath I x ω)) := by
  classical
  simp only [expectedUtility, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single ω]
  · have hc : InCell I (stateContingency I ω (Fin.last T)) ω := rfl
    simp only [statePath_replaceContingency, hc, ite_true]
    change p ω * U (Function.update (statePath I x ω) (Fin.last T) v) -
      p ω * U (statePath I x ω) = _
    ring
  · intro ν _ hν
    simp [statePath_replaceContingency, terminal_inCell_iff, hν]
  · simp

/-- With positive state probability, conditional ranking is exactly realized path ranking. -/
theorem expected_terminal_ranking (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (x : Contingency I → K → ℝ)
    (ω : Ω) (v : K → ℝ) (hp : 0 < p ω) :
    expectedUtility I p U x <
      expectedUtility I p U (replaceContingency I x (stateContingency I ω (Fin.last T)) v) ↔
      U (statePath I x ω) < U (Function.update (statePath I x ω) (Fin.last T) v) := by
  rw [← sub_pos, expected_terminal_replacement, mul_pos_iff_of_pos_left hp, sub_pos]

/-- In expected utility, changing unrealized parts of a plan cannot change the realized gain. -/
theorem expected_terminal_gain_independent (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (x y : Contingency I → K → ℝ)
    (ω : Ω) (v : K → ℝ) (hxy : statePath I x ω = statePath I y ω) :
    expectedUtility I p U (replaceContingency I x (stateContingency I ω (Fin.last T)) v) -
      expectedUtility I p U x =
      expectedUtility I p U (replaceContingency I y (stateContingency I ω (Fin.last T)) v) -
        expectedUtility I p U y := by
  rw [expected_terminal_replacement, expected_terminal_replacement, hxy]

/-- Additive state-path utilities, permitting arbitrary distinct utilities in the two states. -/
noncomputable def additivePathUtility (F G : (Fin 4 → ℝ) → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  F ![x 0, x 1, x 2, x 3] + G ![x 0, x 1, x 4, x 5]

/-- The literal hypothetical-preference ranking has no additive state-path representation,
even after an arbitrary increasing transformation of utility. Expected utility is a special case. -/
theorem hypothetical_not_additive_paths :
    ¬ ∃ F G : (Fin 4 → ℝ) → ℝ,
      ∀ x y : Fin 6 → ℝ, x ∈ Set.Ici 0 → y ∈ Set.Ici 0 →
        (hypotheticalUtility x ≤ hypotheticalUtility y ↔
          additivePathUtility F G x ≤ additivePathUtility F G y) := by
  rintro ⟨F, G, h⟩
  have hn : ∀ a : ℝ, 0 ≤ a → (![0, 0, 0, 1, a, 0] : Fin 6 → ℝ) ∈ Set.Ici 0 ∧
      (![0, 0, 2, 0, a, 0] : Fin 6 → ℝ) ∈ Set.Ici 0 := by
    intro a ha
    constructor <;> intro i <;> fin_cases i <;> simp [ha]
  have h1 : additivePathUtility F G ![0, 0, 0, 1, 0, 0] <
      additivePathUtility F G ![0, 0, 2, 0, 0, 0] := by
    apply lt_of_not_ge
    intro he
    exact (not_le_of_gt hypothetical_preference_reversal.1)
      ((h _ _ (hn 0 le_rfl).2 (hn 0 le_rfl).1).mpr he)
  have h2 : additivePathUtility F G ![0, 0, 2, 0, 8, 0] <
      additivePathUtility F G ![0, 0, 0, 1, 8, 0] := by
    apply lt_of_not_ge
    intro he
    exact (not_le_of_gt hypothetical_preference_reversal.2)
      ((h _ _ (hn 8 (by norm_num)).1 (hn 8 (by norm_num)).2).mpr he)
  simp [additivePathUtility] at h1 h2
  linarith

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Delayed production, storage, and fulfillment

Kreps I, pp. 389–391. An activity takes inputs at its initiating contingency and
delivers possibly state-dependent outputs at descendants a prescribed number of
dates later. Three-period wheat storage includes a storage input and spoilage.
Actual delivery along a realized path is kept distinct from the contracted plan;
no breach is a modeling assumption, not a purported theorem about enforcement.
-/

namespace Kreps.TimeAndUncertainty

variable {N K : Type*}

open Classical in
/-- Inputs now and contingency-dependent outputs after the stated delay. -/
noncomputable def delayedActivity (T : EventTree N) (n : N) (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (m : N) (k : K) : ℝ :=
  (if m = n then -input k else 0) +
    if StrictDescendant T n m ∧ T.date m = T.date n + delay then output m k else 0

/-- The initiating contingency uses exactly the designated inputs. -/
theorem delayedActivity_input (T : EventTree N) (n : N) (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (k : K) :
    delayedActivity T n delay input output n k = -input k := by
  simp [delayedActivity, StrictDescendant]

/-- A successor at the prescribed date receives exactly its own output vector. -/
theorem delayedActivity_output (T : EventTree N) {n m : N} (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (k : K)
    (hm : StrictDescendant T n m) (hd : T.date m = T.date n + delay) :
    delayedActivity T n delay input output m k = output m k := by
  simp [delayedActivity, hm, hd, Ne.symm hm.2]

/-- No inputs or outputs occur away from the initiating node and the prescribed successors. -/
theorem delayedActivity_elsewhere (T : EventTree N) {n m : N} (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (k : K) (hm : m ≠ n)
    (hd : ¬ (StrictDescendant T n m ∧ T.date m = T.date n + delay)) :
    delayedActivity T n delay input output m k = 0 := by
  simp [delayedActivity, hm, hd]

/-- Nonnegative inputs cannot produce a positive output before the prescribed delay has elapsed. -/
theorem delayedActivity_no_early_output (T : EventTree N) (n m : N) (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (hi : ∀ k, 0 ≤ input k)
    (hd : T.date m < T.date n + delay) (k : K) :
    delayedActivity T n delay input output m k ≤ 0 := by
  have he : T.date m ≠ T.date n + delay := ne_of_lt hd
  simp only [delayedActivity, he, and_false, ite_false, add_zero]
  split_ifs
  · exact neg_nonpos.mpr (hi k)
  · exact le_rfl

/-- A scalable single production activity with free disposal in the stamped commodity space. -/
def activityTechnology (a : N → K → ℝ) : Set (N → K → ℝ) :=
  {z | ∃ α : ℝ, 0 ≤ α ∧ ∀ n k, z n k ≤ α * a n k}

/-- Shutdown belongs to the activity technology. -/
theorem activityTechnology_zero (a : N → K → ℝ) : 0 ∈ activityTechnology a := by
  exact ⟨0, le_rfl, by simp⟩

/-- Each nonnegative operating scale gives a feasible production plan. -/
theorem activityTechnology_scale (a : N → K → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    α • a ∈ activityTechnology a := by
  exact ⟨α, hα, fun _ _ => le_rfl⟩

/-- Discarding any amount of any stamped commodity preserves feasibility. -/
theorem activityTechnology_disposal {a z v : N → K → ℝ}
    (hz : z ∈ activityTechnology a) (hv : v ≤ z) : v ∈ activityTechnology a := by
  obtain ⟨α, hα, hz⟩ := hz
  exact ⟨α, hα, fun n k => (hv n k).trans (hz n k)⟩

/-- Adding independently operated activity plans preserves feasibility. -/
theorem activityTechnology_add {a z v : N → K → ℝ}
    (hz : z ∈ activityTechnology a) (hv : v ∈ activityTechnology a) :
    z + v ∈ activityTechnology a := by
  obtain ⟨α, hα, hz⟩ := hz
  obtain ⟨μ, hμ, hv⟩ := hv
  refine ⟨α + μ, add_nonneg hα hμ, fun n k => ?_⟩
  change z n k + v n k ≤ (α + μ) * a n k
  nlinarith [hz n k, hv n k]

open Classical in
/-- Three-period wheat storage with a designated storage-cost input and spoilage rate. -/
noncomputable def wheatStorage (T : EventTree N) (n : N) (w costGood : K)
    (cost spoilage : ℝ) : N → K → ℝ :=
  delayedActivity T n 3
    (fun k => (if k = w then 1 else 0) + (if k = costGood then cost else 0))
    (fun _ k => if k = w then 1 - spoilage else 0)

/-- Storing one unit uses one unit of current wheat. -/
theorem wheatStorage_input (T : EventTree N) (n : N) {w costGood : K}
    (hw : w ≠ costGood) (cost spoilage : ℝ) :
    wheatStorage T n w costGood cost spoilage n w = -1 := by
  simp [wheatStorage, delayedActivity_input, hw]

/-- The additional storage input is paid at the initiating contingency. -/
theorem wheatStorage_cost (T : EventTree N) (n : N) {w costGood : K}
    (hw : w ≠ costGood) (cost spoilage : ℝ) :
    wheatStorage T n w costGood cost spoilage n costGood = -cost := by
  simp [wheatStorage, delayedActivity_input, Ne.symm hw]

/-- At scale `x`, surviving wheat is exactly `(1 − spoilage) x`, three dates later. -/
theorem wheatStorage_survival (T : EventTree N) {n m : N} (w costGood : K)
    (cost spoilage x : ℝ) (hm : StrictDescendant T n m)
    (hd : T.date m = T.date n + 3) :
    (x • wheatStorage T n w costGood cost spoilage) m w = (1 - spoilage) * x := by
  simp only [Pi.smul_apply, smul_eq_mul, wheatStorage,
    delayedActivity_output T 3 _ _ w hm hd]
  simp [mul_comm]

/-- Physical spoilage leaves a nonnegative amount no greater than the original storage input. -/
theorem wheatStorage_loss_bounds (T : EventTree N) {n m : N} (w costGood : K)
    (cost spoilage x : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ spoilage) (ha' : spoilage ≤ 1)
    (hm : StrictDescendant T n m) (hd : T.date m = T.date n + 3) :
    0 ≤ (x • wheatStorage T n w costGood cost spoilage) m w ∧
      (x • wheatStorage T n w costGood cost spoilage) m w ≤ x := by
  rw [wheatStorage_survival T w costGood cost spoilage x hm hd]
  constructor <;> nlinarith

variable {Ω : Type*} {H : ℕ}

/-- The no-breach assumption: realized deliveries equal the original plan on every state path. -/
def FulfilledPlan (I : InformationStructure Ω H) (plan : Contingency I → K → ℝ)
    (actual : Ω → Fin (H + 1) → K → ℝ) : Prop :=
  ∀ ω t, actual ω t = statePath I plan ω t

/-- Fulfillment makes actual delivery depend only on the information available at that date. -/
theorem fulfilledPlan_common_information (I : InformationStructure Ω H)
    {plan : Contingency I → K → ℝ} {actual : Ω → Fin (H + 1) → K → ℝ}
    (hf : FulfilledPlan I plan actual) {ω ν : Ω} (t : Fin (H + 1))
    (he : (I.information t).r ω ν) : actual ω t = actual ν t := by
  rw [hf ω t, hf ν t]
  unfold statePath stateContingency
  congr 2
  exact Quotient.sound he

/-- Fulfillment on every possible path checks every contingency-stamped promise. -/
theorem fulfilledPlan_unique (I : InformationStructure Ω H)
    {p q : Contingency I → K → ℝ} {actual : Ω → Fin (H + 1) → K → ℝ}
    (hp : FulfilledPlan I p actual) (hq : FulfilledPlan I q actual) : p = q := by
  funext n
  obtain ⟨ω, hω⟩ := contingency_has_state I n
  have he := (hp ω n.1).symm.trans (hq ω n.1)
  change p (stateContingency I ω n.1) = q (stateContingency I ω n.1) at he
  rwa [hω] at he

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Shifted logarithmic utility and exact optimality certificates

Kreps I, Alice–Bob example, pp. 427–430. Positive shifts make the logarithmic
utility continuous on the full nonnegative consumption orthant, including zero
consumption. The logarithm tangent inequality proves global budget optimality;
first-order conditions are not assumed to be sufficient without proof.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N : Type*} [Fintype N]

/-- Weighted logarithmic utility, with an explicit positive shift for boundary consumption. -/
noncomputable def shiftedLogUtility (β : N → ℝ) (shift : ℝ) (x : N → ℝ) : ℝ :=
  ∑ n, β n * Real.log (x n + shift)

/-- The supporting price vector of the shifted logarithmic utility at a bundle. -/
noncomputable def shiftedLogGradient (β : N → ℝ) (shift : ℝ) (x : N → ℝ) : N → ℝ :=
  fun n => β n / (x n + shift)

/-- The scalar logarithm lies below its tangent at every positive reference value. -/
theorem log_tangent_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have he : x / y - 1 = (x - y) / y := by field_simp
  rwa [he] at h

/-- The finite weighted sum satisfies the exact supporting-hyperplane inequality. -/
theorem shiftedLogUtility_tangent {β : N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    {shift : ℝ} {x y : N → ℝ} (hx : ∀ n, 0 < x n + shift)
    (hy : ∀ n, 0 < y n + shift) :
    shiftedLogUtility β shift x - shiftedLogUtility β shift y ≤
      shiftedLogGradient β shift y ⬝ᵥ (x - y) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun n _ =>
    mul_le_mul_of_nonneg_left (log_tangent_bound (hx n) (hy n)) (hβ n))
  calc
    shiftedLogUtility β shift x - shiftedLogUtility β shift y =
        ∑ n, β n * (Real.log (x n + shift) - Real.log (y n + shift)) := by
      simp [shiftedLogUtility, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ n, β n * ((x n + shift - (y n + shift)) / (y n + shift)) := h
    _ = shiftedLogGradient β shift y ⬝ᵥ (x - y) := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [shiftedLogGradient, Pi.sub_apply]
      ring

/-- Affordability at the supporting prices implies global utility optimality. -/
theorem shiftedLogUtility_optimal {β : N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    {shift : ℝ} {x y : N → ℝ} (hx : ∀ n, 0 < x n + shift)
    (hy : ∀ n, 0 < y n + shift)
    (hb : shiftedLogGradient β shift y ⬝ᵥ x ≤ shiftedLogGradient β shift y ⬝ᵥ y) :
    shiftedLogUtility β shift x ≤ shiftedLogUtility β shift y := by
  have ht := shiftedLogUtility_tangent hβ hx hy
  rw [dotProduct_sub] at ht
  linarith

/-- Strictly positive shifts make the utility continuous on the whole nonnegative orthant. -/
theorem shiftedLogUtility_continuous {β : N → ℝ} {shift : ℝ} (hs : 0 < shift) :
    ContinuousOn (shiftedLogUtility β shift) (Set.Ici 0) := by
  apply continuousOn_finsetSum
  intro n _
  apply ContinuousOn.const_mul
  apply ContinuousOn.log
  · exact (continuous_apply n).continuousOn.add continuousOn_const
  · intro x hx
    have hx0 : 0 ≤ x n := hx n
    exact (by linarith : 0 < x n + shift).ne'

/-- Nonnegative weights give nondecreasing utility on positive shifted consumption. -/
theorem shiftedLogUtility_monotone {β : N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    {shift : ℝ} (hs : 0 < shift) :
    MonotoneOn (shiftedLogUtility β shift) (Set.Ici 0) := by
  intro x hx y _ hxy
  apply Finset.sum_le_sum
  intro n _
  apply mul_le_mul_of_nonneg_left _ (hβ n)
  apply Real.log_le_log
  · have hx0 : 0 ≤ x n := hx n
    linarith
  · linarith [hxy n]

/-- Positive weights make any coordinatewise increase with one strict coordinate improve utility. -/
theorem shiftedLogUtility_strict {β : N → ℝ} (hβ : ∀ n, 0 < β n)
    {shift : ℝ} (hs : 0 < shift) {x y : N → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hxy : x ≤ y) {j : N} (hj : x j < y j) :
    shiftedLogUtility β shift x < shiftedLogUtility β shift y := by
  apply Finset.sum_lt_sum
  · intro n _
    apply mul_le_mul_of_nonneg_left _ (hβ n).le
    exact Real.log_le_log (by linarith [hx n]) (by linarith [hxy n])
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ (hβ j)
    exact Real.log_lt_log (by linarith [hx j]) (by linarith)

omit [Fintype N] in
/-- Supporting prices are strictly positive when the utility weights and shifted bundle are. -/
theorem shiftedLogGradient_positive {β : N → ℝ} (hβ : ∀ n, 0 < β n)
    {shift : ℝ} {x : N → ℝ} (hx : ∀ n, 0 < x n + shift) :
    ∀ n, 0 < shiftedLogGradient β shift x n := fun n => div_pos (hβ n) (hx n)

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two-date savings and equity market

Kreps I, Alice–Bob example, pp. 428–429. The sole firm's prescribed output equals
its terminal dividend, possibly a shareholder levy. Consumers initially own half
a share each. Savings have zero total supply; equity has total supply one. These
are conditional equilibria for the specified firm plan, as in the example, not
an assumption that the destructive plan maximizes profit.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The common log weights in the literal Alice–Bob economy. -/
noncomputable def aliceBobWeights : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]

/-- The exact common utility, well-defined and continuous at zero consumption. -/
noncomputable def aliceBobUtility : (Fin 3 → ℝ) → ℝ := shiftedLogUtility aliceBobWeights 1

/-- Holdings purchase at date zero and pay the savings dividend and equity dividend at date one. -/
noncomputable def equityConsumption (e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (q equityPrice saving equity : ℝ) : Fin 3 → ℝ :=
  ![e 0 - saving * q - (equity - 1 / 2) * equityPrice,
    e 1 + saving + equity * d 0, e 2 + saving + equity * d 1]

/-- Literal consumer feasibility permits disposal as well as unrestricted long/short positions. -/
def EquityFeasible (e : Fin 3 → ℝ) (d : Fin 2 → ℝ) (q equityPrice : ℝ)
    (x : Fin 3 → ℝ) (saving equity : ℝ) : Prop :=
  (∀ n, 0 ≤ x n) ∧ x ≤ equityConsumption e d q equityPrice saving equity

variable (e : Fin 2 → Fin 3 → ℝ) (d : Fin 2 → ℝ) (q equityPrice : ℝ)
  (x : Fin 2 → Fin 3 → ℝ) (saving equity : Fin 2 → ℝ)

/-- Conditional EPPPE for the firm's specified output/dividend plan and unit spot prices. -/
structure EquityExchangeEquilibrium : Prop where
  feasible : ∀ h, EquityFeasible (e h) d q equityPrice (x h) (saving h) (equity h)
  optimal : ∀ h z a b, EquityFeasible (e h) d q equityPrice z a b →
    aliceBobUtility z ≤ aliceBobUtility (x h)
  goods_clearing : ∀ n, (∑ h, x h n) = (∑ h, e h n) + (![0, d 0, d 1] : Fin 3 → ℝ) n
  savings_clearing : ∑ h, saving h = 0
  equity_clearing : ∑ h, equity h = 1

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The exact printed utility formula follows from its finite weighted-sum implementation. -/
theorem aliceBobUtility_formula (x : Fin 3 → ℝ) :
    aliceBobUtility x = Real.log (x 0 + 1) + Real.log (x 1 + 1) / 2 +
      Real.log (x 2 + 1) / 2 := by
  simp [aliceBobUtility, shiftedLogUtility, aliceBobWeights, Fin.sum_univ_succ]
  ring

/-- Both consumers' three utility weights are strictly positive. -/
theorem aliceBobWeights_positive : ∀ n, 0 < aliceBobWeights n := by
  intro n
  fin_cases n <;> norm_num [aliceBobWeights]

/-- Discounted value of a portfolio includes the half share owned before date-zero trade. -/
theorem equityConsumption_value (p e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (q equityPrice saving equity : ℝ)
    (hq : p 0 * q = p 1 + p 2)
    (he : p 0 * equityPrice = p 1 * d 0 + p 2 * d 1) :
    p ⬝ᵥ equityConsumption e d q equityPrice saving equity =
      p ⬝ᵥ e + p 0 * equityPrice / 2 := by
  simp only [dotProduct, Fin.sum_univ_succ]
  simp [equityConsumption]
  linear_combination -saving * hq - equity * he

/-- Exact supporting-price identities certify global utility maximization for a portfolio. -/
theorem equityConsumption_optimal (e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (q equityPrice saving equity : ℝ)
    (hx : ∀ n, 0 ≤ equityConsumption e d q equityPrice saving equity n)
    (hq : shiftedLogGradient aliceBobWeights 1
      (equityConsumption e d q equityPrice saving equity) 0 * q =
      shiftedLogGradient aliceBobWeights 1 (equityConsumption e d q equityPrice saving equity) 1 +
        shiftedLogGradient aliceBobWeights 1 (equityConsumption e d q equityPrice saving equity) 2)
    (he : shiftedLogGradient aliceBobWeights 1
      (equityConsumption e d q equityPrice saving equity) 0 * equityPrice =
      shiftedLogGradient aliceBobWeights 1 (equityConsumption e d q equityPrice saving equity) 1 *
        d 0 + shiftedLogGradient aliceBobWeights 1
          (equityConsumption e d q equityPrice saving equity) 2 * d 1)
    (z : Fin 3 → ℝ) (a b : ℝ) (hz : EquityFeasible e d q equityPrice z a b) :
    aliceBobUtility z ≤ aliceBobUtility (equityConsumption e d q equityPrice saving equity) := by
  let p := shiftedLogGradient aliceBobWeights 1 (equityConsumption e d q equityPrice saving equity)
  have hp : ∀ n, 0 < p n :=
    shiftedLogGradient_positive aliceBobWeights_positive (fun n => by linarith [hx n])
  apply shiftedLogUtility_optimal (fun n => (aliceBobWeights_positive n).le)
    (fun n => by linarith [hz.1 n]) (fun n => by linarith [hx n])
  change p ⬝ᵥ z ≤ p ⬝ᵥ equityConsumption e d q equityPrice saving equity
  calc
    p ⬝ᵥ z ≤ p ⬝ᵥ equityConsumption e d q equityPrice a b := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (hz.2 n) (hp n).le
    _ = p ⬝ᵥ e + p 0 * equityPrice / 2 :=
      equityConsumption_value p e d q equityPrice a b hq he
    _ = p ⬝ᵥ equityConsumption e d q equityPrice saving equity :=
      (equityConsumption_value p e d q equityPrice saving equity hq he).symm

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exact Alice–Bob equilibria

Kreps I, pp. 427–430 and Table 16.2. The shutdown and destructive-output plans
have fully checked equilibria. All prices, holdings and consumption quantities are
exact rationals. Consumer optimality follows from the global logarithm inequality,
not solely the displayed first-order conditions or numerical optimization.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- Alice owns `(10,20,0)` and Bob owns `(10,0,20)`, as printed. -/
def aliceBobEndowment : Fin 2 → Fin 3 → ℝ := ![![10, 20, 0], ![10, 0, 20]]

/-- Destructive output and shareholder levy: one hundredth of the good in state one. -/
noncomputable def destructionDividend : Fin 2 → ℝ := ![-1 / 100, 0]

/-- Exact savings price corresponding to the decimal in Table 16.2. -/
noncomputable def destructionSavingsPrice : ℝ := 4399 / 4398

/-- Exact negative equity price corresponding to the decimal in Table 16.2. -/
noncomputable def destructionEquityPrice : ℝ := -11 / 2199

/-- Exact savings holdings; Alice lends and Bob borrows. -/
noncomputable def destructionSavings : Fin 2 → ℝ := ![43985 / 4398, -43985 / 4398]

/-- Exact equity holdings, with initial holdings one half each and final total holdings one. -/
noncomputable def destructionEquity : Fin 2 → ℝ := ![193560383 / 96756, -193463627 / 96756]

/-- Actual consumption generated by the exact portfolios and quoted security prices. -/
noncomputable def destructionConsumption (h : Fin 2) : Fin 3 → ℝ :=
  equityConsumption (aliceBobEndowment h) destructionDividend
    destructionSavingsPrice destructionEquityPrice (destructionSavings h) (destructionEquity h)

/-- The exact consumption values underlying Table 16.2. -/
theorem destructionConsumption_formula :
    destructionConsumption =
      ![![43985 / 4398, 43983 / 4400, 43985 / 4398],
        ![43975 / 4398, 43973 / 4400, 43975 / 4398]] := by
  funext h n
  fin_cases h <;> fin_cases n <;>
    norm_num [destructionConsumption, equityConsumption, aliceBobEndowment, destructionDividend,
      destructionSavingsPrice, destructionEquityPrice, destructionSavings, destructionEquity]

/-- With shutdown, the literal savings price is `121/21`, and both consumers consume endowments. -/
theorem aliceBob_shutdown_equilibrium :
    EquityExchangeEquilibrium aliceBobEndowment 0 (121 / 21) 0 aliceBobEndowment
      0 (fun _ => 1 / 2) := by
  have he : ∀ h, equityConsumption (aliceBobEndowment h) 0 (121 / 21) 0 0 (1 / 2) =
      aliceBobEndowment h := by
    intro h
    funext n
    fin_cases n <;> simp [equityConsumption]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    constructor
    · intro n
      fin_cases h <;> fin_cases n <;> norm_num [aliceBobEndowment]
    · change aliceBobEndowment h ≤
        equityConsumption (aliceBobEndowment h) 0 (121 / 21) 0 0 (1 / 2)
      rw [he]
  · intro h z a b hz
    rw [← he h]
    apply equityConsumption_optimal (aliceBobEndowment h) 0 (121 / 21) 0 0 (1 / 2)
      ?_ ?_ ?_ z a b hz
    · rw [he]
      intro n
      fin_cases h <;> fin_cases n <;> norm_num [aliceBobEndowment]
    · fin_cases h <;>
        norm_num [shiftedLogGradient, aliceBobWeights, equityConsumption, aliceBobEndowment]
    · simp [shiftedLogGradient, equityConsumption]
  · intro n
    fin_cases n <;> simp
  · simp
  · norm_num [Fin.sum_univ_succ]

/-- The exact destructive-output equilibrium, with all budget, optimality and clearing clauses. -/
theorem aliceBob_destruction_equilibrium :
    EquityExchangeEquilibrium aliceBobEndowment destructionDividend
      destructionSavingsPrice destructionEquityPrice destructionConsumption
        destructionSavings destructionEquity := by
  have hx : ∀ h n, 0 ≤ destructionConsumption h n := by
    rw [destructionConsumption_formula]
    intro h n
    fin_cases h <;> fin_cases n <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨hx h, le_rfl⟩
  · intro h z a b hz
    apply equityConsumption_optimal (aliceBobEndowment h) destructionDividend
      destructionSavingsPrice destructionEquityPrice (destructionSavings h) (destructionEquity h)
      (hx h) ?_ ?_ z a b hz
    · fin_cases h <;>
        norm_num [shiftedLogGradient, aliceBobWeights, equityConsumption, aliceBobEndowment,
          destructionDividend, destructionSavingsPrice, destructionEquityPrice,
          destructionSavings, destructionEquity]
    · fin_cases h <;>
        norm_num [shiftedLogGradient, aliceBobWeights, equityConsumption, aliceBobEndowment,
          destructionDividend, destructionSavingsPrice, destructionEquityPrice,
          destructionSavings, destructionEquity]
  · rw [destructionConsumption_formula]
    intro n
    fin_cases n <;>
      norm_num [Fin.sum_univ_succ, aliceBobEndowment, destructionDividend]
  · norm_num [Fin.sum_univ_succ, destructionSavings]
  · norm_num [Fin.sum_univ_succ, destructionEquity]

/-- Destruction makes equity strictly negative in value and savings slightly dearer than one. -/
theorem destruction_price_signs : destructionEquityPrice < 0 ∧ 1 < destructionSavingsPrice := by
  norm_num [destructionEquityPrice, destructionSavingsPrice]

/-- Both consumers remain strictly above nine units of every commodity despite the destruction. -/
theorem destructionConsumption_above_nine : ∀ h n, 9 < destructionConsumption h n := by
  rw [destructionConsumption_formula]
  intro h n
  fin_cases h <;> fin_cases n <;> norm_num

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Welfare and shareholder incentives in the Alice–Bob example

Kreps I, pp. 428–430. Both original shareholders strictly prefer the destructive
plan's equilibrium to shutdown, despite negative equity value. After trade, Alice
prefers cancellation of the levy at her fixed position. Bob's resulting negative
state-one resources are checked, so this is not misrepresented as a second feasible
equilibrium without breach.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The shutdown/no-trade utility is the same for Alice and Bob. -/
theorem aliceBob_noTradeUtility (h : Fin 2) :
    aliceBobUtility (aliceBobEndowment h) = Real.log 11 + Real.log 21 / 2 := by
  rw [aliceBobUtility_formula]
  fin_cases h <;> norm_num [aliceBobEndowment]

/-- The complete-market consumption bundle gives exactly twice the logarithm of eleven. -/
theorem aliceBob_completeUtility : aliceBobUtility (fun _ => 10) = 2 * Real.log 11 := by
  rw [aliceBobUtility_formula]
  norm_num
  ring

/-- Nine in all three contingencies already improves strictly on the no-trade outcome. -/
theorem aliceBob_nine_improves (h : Fin 2) :
    aliceBobUtility (aliceBobEndowment h) < aliceBobUtility (fun _ => 9) := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 11 ^ 2 * 21)
    (by norm_num : (11 : ℝ) ^ 2 * 21 < 10 ^ 4)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hl
  rw [aliceBob_noTradeUtility, aliceBobUtility_formula]
  norm_num at hl ⊢
  linarith

/-- Both original shareholders strictly prefer the destructive-plan equilibrium to shutdown. -/
theorem aliceBob_destruction_unanimous (h : Fin 2) :
    aliceBobUtility (aliceBobEndowment h) < aliceBobUtility (destructionConsumption h) := by
  have hx := destructionConsumption_above_nine h
  have hu := shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
    (x := fun _ : Fin 3 => (9 : ℝ)) (y := destructionConsumption h)
    (fun _ => by norm_num) (fun n => (hx n).le) (hx 0)
  exact (aliceBob_nine_improves h).trans hu

/-- At fixed post-trade holdings, cancelling the levy gives Alice strictly more in state one. -/
theorem alice_postTrade_cancellation :
    aliceBobUtility (destructionConsumption 0) <
      aliceBobUtility (equityConsumption (aliceBobEndowment 0) 0
        destructionSavingsPrice destructionEquityPrice (destructionSavings 0)
          (destructionEquity 0)) := by
  apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
    (j := 1)
  · intro n
    exact (destructionConsumption_above_nine 0 n).le.trans' (by norm_num)
  · intro n
    fin_cases n <;>
      norm_num [destructionConsumption, equityConsumption, aliceBobEndowment, destructionDividend,
        destructionSavingsPrice, destructionEquityPrice, destructionSavings, destructionEquity]
  · norm_num [destructionConsumption, equityConsumption, aliceBobEndowment, destructionDividend,
      destructionSavingsPrice, destructionEquityPrice, destructionSavings, destructionEquity]

/-- Cancelling the levy at unchanged portfolios leaves Bob unable to deliver his state-one debt. -/
theorem bob_postTrade_cancellation_infeasible :
    equityConsumption (aliceBobEndowment 1) 0 destructionSavingsPrice destructionEquityPrice
      (destructionSavings 1) (destructionEquity 1) 1 < 0 := by
  norm_num [equityConsumption, aliceBobEndowment, destructionSavings]

/-- Negative equity value is nevertheless strictly preferred ex ante by both original owners. -/
theorem aliceBob_negative_value_preferred :
    destructionEquityPrice < 0 ∧
      ∀ h, aliceBobUtility (aliceBobEndowment h) < aliceBobUtility (destructionConsumption h) :=
  ⟨destruction_price_signs.1, aliceBob_destruction_unanimous⟩

/-- The all-markets-at-once benchmark has prices `(1,1/2,1/2)` and consumption ten each. -/
theorem aliceBob_complete_equilibrium :
    WalrasianExchange (fun _ : Fin 2 => fun x : Fin 3 → Unit → ℝ =>
      aliceBobUtility (fun n => x n ())) (fun h n _ => aliceBobEndowment h n)
      (fun n _ => (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) n) (fun _ _ _ => 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n _
    fin_cases n <;> norm_num
  · intro _ _ _
    norm_num
  · intro h
    fin_cases h <;> norm_num [contingentValue, dotProduct, Fin.sum_univ_succ, aliceBobEndowment]
  · intro h z hz hb
    apply shiftedLogUtility_optimal (fun n => (aliceBobWeights_positive n).le)
      (fun n => by linarith [hz n ()]) (fun _ => by norm_num)
    fin_cases h <;>
      norm_num [contingentValue, dotProduct, Fin.sum_univ_succ, aliceBobEndowment] at hb <;>
      norm_num [shiftedLogGradient, aliceBobWeights, dotProduct, Fin.sum_univ_succ] <;> linarith
  · intro n _
    fin_cases n <;> norm_num [Fin.sum_univ_succ, aliceBobEndowment]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rational certificates for logarithmic numerical values

Kreps I, Table 16.2, p. 429. Mathlib's rigorous logarithm series bounds reduce each
numerical enclosure to finite rational arithmetic checked by Lean. No floating-point
computation or unchecked numerical decision procedure is used in the certificates.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- Lower and upper rational series certificates enclose the corresponding logarithm. -/
theorem logarithm_series_bounds (x y lo hi : ℝ) (n : ℕ) (hx : 0 ≤ x) (hx' : x < 1)
    (hy : y = (1 + x) / (1 - x))
    (hl : lo ≤ 2 * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1))
    (hu : 2 * ((∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) +
      x ^ (2 * n + 1) / (1 - x ^ 2)) ≤ hi) : lo ≤ Real.log y ∧ Real.log y ≤ hi := by
  have hlow := Real.sum_range_le_log_div hx hx' n
  have hupp := Real.log_div_le_sum_range_add hx hx' n
  rw [← hy] at hlow hupp
  constructor <;> linarith

/-- A twelve-decimal enclosure of log two, proved from fourteen rational series terms. -/
theorem log_two_rational_bounds :
    (693147180559 : ℝ) / 10 ^ 12 ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180560 : ℝ) / 10 ^ 12 := by
  apply logarithm_series_bounds (1 / 3) 2 _ _ 14 <;>
    norm_num [Finset.sum_range_succ]

/-- Range reduction by a power of two preserves exact logarithmic values. -/
theorem log_binary_reduction (y : ℝ) (hy : 0 < y) (k : ℕ) :
    Real.log (y * 2 ^ k) = Real.log y + k * Real.log 2 := by
  rw [Real.log_mul hy.ne' (by positivity), Real.log_pow]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Certified numerical entries of Table 16.2

Kreps I, p. 429. Exact rational prices, portfolios and consumptions are compared
with the printed decimal entries. Utility enclosures use the rigorous logarithm
series remainder and exact finite rational arithmetic, after binary range reduction.
The decimal tolerance is stated explicitly rather than treating rounded values as exact.
-/

namespace Kreps.TimeAndUncertainty

/-- A rational enclosure of the logarithm used in the `eleven` table entry. -/
theorem tableLog_eleven :
    (23978952727 : ℝ) / 10 ^ 10 ≤ Real.log ((11 : ℝ) / 1) ∧
      Real.log ((11 : ℝ) / 1) ≤ (23978952728 : ℝ) / 10 ^ 10 := by
  have hy : (318453731118 : ℝ) / 10 ^ 12 ≤ Real.log ((11 : ℝ) / 8) ∧
      Real.log ((11 : ℝ) / 8) ≤ (318453731119 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((3 : ℝ) / 19) ((11 : ℝ) / 8) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((11 : ℝ) / 8) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `twentyOne` table entry. -/
theorem tableLog_twentyOne :
    (30445224377 : ℝ) / 10 ^ 10 ≤ Real.log ((21 : ℝ) / 1) ∧
      Real.log ((21 : ℝ) / 1) ≤ (30445224378 : ℝ) / 10 ^ 10 := by
  have hy : (271933715483 : ℝ) / 10 ^ 12 ≤ Real.log ((21 : ℝ) / 16) ∧
      Real.log ((21 : ℝ) / 16) ≤ (271933715484 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((5 : ℝ) / 37) ((21 : ℝ) / 16) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((21 : ℝ) / 16) (by norm_num) 4
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `aliceRoot` table entry. -/
theorem tableLog_aliceRoot :
    (23979986202 : ℝ) / 10 ^ 10 ≤ Real.log ((48383 : ℝ) / 4398) ∧
      Real.log ((48383 : ℝ) / 4398) ≤ (23979986203 : ℝ) / 10 ^ 10 := by
  have hy : (318557078541 : ℝ) / 10 ^ 12 ≤ Real.log ((48383 : ℝ) / 35184) ∧
      Real.log ((48383 : ℝ) / 35184) ≤ (318557078542 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((13199 : ℝ) / 83567) ((48383 : ℝ) / 35184) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((48383 : ℝ) / 35184) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `aliceState` table entry. -/
theorem tableLog_aliceState :
    (23975439714 : ℝ) / 10 ^ 10 ≤ Real.log ((48383 : ℝ) / 4400) ∧
      Real.log ((48383 : ℝ) / 4400) ≤ (23975439715 : ℝ) / 10 ^ 10 := by
  have hy : (318102429750 : ℝ) / 10 ^ 12 ≤ Real.log ((48383 : ℝ) / 35200) ∧
      Real.log ((48383 : ℝ) / 35200) ≤ (318102429751 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((13183 : ℝ) / 83583) ((48383 : ℝ) / 35200) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((48383 : ℝ) / 35200) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `bobRoot` table entry. -/
theorem tableLog_bobRoot :
    (23977919146 : ℝ) / 10 ^ 10 ≤ Real.log ((48373 : ℝ) / 4398) ∧
      Real.log ((48373 : ℝ) / 4398) ≤ (23977919147 : ℝ) / 10 ^ 10 := by
  have hy : (318350373013 : ℝ) / 10 ^ 12 ≤ Real.log ((48373 : ℝ) / 35184) ∧
      Real.log ((48373 : ℝ) / 35184) ≤ (318350373014 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((13189 : ℝ) / 83557) ((48373 : ℝ) / 35184) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((48373 : ℝ) / 35184) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- A rational enclosure of the logarithm used in the `bobState` table entry. -/
theorem tableLog_bobState :
    (23973372658 : ℝ) / 10 ^ 10 ≤ Real.log ((48373 : ℝ) / 4400) ∧
      Real.log ((48373 : ℝ) / 4400) ≤ (23973372660 : ℝ) / 10 ^ 10 := by
  have hy : (317895724221 : ℝ) / 10 ^ 12 ≤ Real.log ((48373 : ℝ) / 35200) ∧
      Real.log ((48373 : ℝ) / 35200) ≤ (317895724222 : ℝ) / 10 ^ 12 := by
    apply logarithm_series_bounds ((13173 : ℝ) / 83573) ((48373 : ℝ) / 35200) _ _ 9 <;>
      norm_num [Finset.sum_range_succ]
  have he := log_binary_reduction ((48373 : ℝ) / 35200) (by norm_num) 3
  norm_num at he
  have htwo := log_two_rational_bounds
  constructor <;> linarith [hy.1, hy.2, htwo.1, htwo.2]

/-- The printed no-trade utility is accurate within one hundred-millionth. -/
theorem table_noTrade_utility : ∀ h,
    |aliceBobUtility (aliceBobEndowment h) - 3.92015649| ≤ 1 / 10 ^ 8 := by
  intro h
  rw [aliceBob_noTradeUtility]
  have h1 := tableLog_eleven
  have h2 := tableLog_twentyOne
  norm_num at h1 h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The printed complete-market utility is accurate within one hundred-millionth. -/
theorem table_complete_utility :
    |aliceBobUtility (fun _ => 10) - 4.79579055| ≤ 1 / 10 ^ 8 := by
  rw [aliceBob_completeUtility]
  have h := tableLog_eleven
  norm_num at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- Alice's printed destructive-equilibrium utility is accurate within one hundred-millionth. -/
theorem table_alice_utility :
    |aliceBobUtility (destructionConsumption 0) - 4.79576992| ≤ 1 / 10 ^ 8 := by
  rw [aliceBobUtility_formula, destructionConsumption_formula]
  norm_num
  have h1 := tableLog_aliceRoot
  have h2 := tableLog_aliceState
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Bob's printed destructive-equilibrium utility is accurate within one hundred-millionth. -/
theorem table_bob_utility :
    |aliceBobUtility (destructionConsumption 1) - 4.7953565| ≤ 1 / 10 ^ 8 := by
  rw [aliceBobUtility_formula, destructionConsumption_formula]
  norm_num
  have h1 := tableLog_bobRoot
  have h2 := tableLog_bobState
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- All six prices/portfolios printed in the table have the stated uniform decimal accuracy. -/
theorem table_security_numbers :
    |destructionSavingsPrice - 1.000227376| ≤ 1 / 10 ^ 8 ∧
    |destructionEquityPrice - (-0.005002274)| ≤ 1 / 10 ^ 8 ∧
    |destructionSavings 0 - 10.00113688| ≤ 1 / 10 ^ 8 ∧
    |destructionSavings 1 - (-10.00113688)| ≤ 1 / 10 ^ 8 ∧
    |destructionEquity 0 - 2000.500052| ≤ 1 / 10 ^ 6 ∧
    |destructionEquity 1 - (-1999.500052)| ≤ 1 / 10 ^ 6 := by
  norm_num [destructionSavingsPrice, destructionEquityPrice, destructionSavings, destructionEquity]

/-- All six printed consumption quantities agree with the exact equilibrium within `10⁻⁸`. -/
theorem table_consumption_numbers :
    ∀ h n, |destructionConsumption h n -
      (![![10.00113688, 9.99613636, 10.00113688],
         ![9.998863121, 9.99386364, 9.998863121]] : Fin 2 → Fin 3 → ℝ) h n| ≤ 1 / 10 ^ 8 := by
  rw [destructionConsumption_formula]
  intro h n
  fin_cases h <;> fin_cases n <;> norm_num

/-- The shutdown savings price printed on p. 428 has the stated decimal accuracy. -/
theorem shutdown_price_approximation : |(121 : ℝ) / 21 - 5.76190476| ≤ 1 / 10 ^ 8 := by
  norm_num

/-- The destructive outcome falls less than one thousandth below the complete-market utility. -/
theorem destruction_complete_utility_gap (h : Fin 2) :
    0 < aliceBobUtility (fun _ => 10) - aliceBobUtility (destructionConsumption h) ∧
      aliceBobUtility (fun _ => 10) - aliceBobUtility (destructionConsumption h) < 1 / 1000 := by
  have hc := table_complete_utility
  have ha := table_alice_utility
  have hb := table_bob_utility
  rw [abs_le] at hc ha hb
  fin_cases h <;> norm_num at * <;>
    constructor <;> linarith [hc.1, hc.2, ha.1, ha.2, hb.1, hb.2]

/-- Alice's destruction-equilibrium utility is slightly larger than Bob's, as stated on p. 430. -/
theorem destruction_alice_ahead :
    aliceBobUtility (destructionConsumption 1) < aliceBobUtility (destructionConsumption 0) := by
  have ha := table_alice_utility
  have hb := table_bob_utility
  rw [abs_le] at ha hb
  linarith [ha.1, hb.2]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consumer assumptions and the useless firm's technology

Kreps I, pp. 427–430. The exact utility satisfies all maintained consumer
assumptions, including at the boundary. The sole firm's technology is the negative
orthant: shutdown maximizes profit at positive prices, and the proposed destruction
is strictly worse for profit, despite the separately proved shareholder welfare gain.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The literal utility in the common one-good contingent-bundle convention. -/
noncomputable def aliceBobBundleUtility (x : Fin 3 → Unit → ℝ) : ℝ :=
  aliceBobUtility (fun n => x n ())

/-- The literal consumer's preferences are continuous on all nonnegative contingent bundles. -/
theorem aliceBobBundle_continuous :
    ContinuousOn aliceBobBundleUtility {x | NonnegativeBundle x} := by
  have hc : Continuous (fun x : Fin 3 → Unit → ℝ => fun n => x n ()) := by fun_prop
  exact (shiftedLogUtility_continuous (β := aliceBobWeights) (by norm_num : (0 : ℝ) < 1)).comp
    hc.continuousOn (fun x hx n => hx n ())

/-- The literal consumer is nondecreasing in every contingent commodity. -/
theorem aliceBobBundle_monotone :
    MonotoneOn aliceBobBundleUtility {x | NonnegativeBundle x} := by
  intro x hx y hy hxy
  exact shiftedLogUtility_monotone (fun n => (aliceBobWeights_positive n).le)
    (by norm_num : (0 : ℝ) < 1) (fun n => hx n ()) (fun n => hy n ()) (fun n => hxy n ())

/-- Arbitrarily small positive commodity additions improve the literal consumer's utility. -/
theorem aliceBobBundle_lns : BundleLNS aliceBobBundleUtility := by
  intro x hx ε hε
  let z : Fin 3 → Unit → ℝ := fun n k => x n k + ε / 2
  refine ⟨z, fun n k => by dsimp [z]; linarith [hx n k], ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro n
    apply (dist_pi_lt_iff hε).mpr
    intro k
    simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · change shiftedLogUtility aliceBobWeights 1 (fun m => x m ()) <
      shiftedLogUtility aliceBobWeights 1 (fun m => z m ())
    apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
      (fun n => hx n ()) (j := 0)
    · intro n
      dsimp [z]
      linarith
    · dsimp [z]
      linarith

/-- One extra unit in any contingency proves global insatiability there. -/
theorem aliceBobBundle_contingency (n : Fin 3) : ContingencyInsatiable aliceBobBundleUtility n := by
  classical
  intro x hx
  let z : Fin 3 → Unit → ℝ := fun m k => x m k + if m = n then 1 else 0
  refine ⟨z, ?_, ?_, ?_⟩
  · intro m k
    dsimp [z]
    split_ifs <;> linarith [hx m k]
  · intro m hm
    funext k
    simp [z, hm]
  · change shiftedLogUtility aliceBobWeights 1 (fun m => x m ()) <
      shiftedLogUtility aliceBobWeights 1 (fun m => z m ())
    apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
      (fun m => hx m ()) (j := n)
    · intro m
      dsimp [z]
      split_ifs <;> linarith
    · simp [z]

/-- Both consumers satisfy all maintained regularity and contingency-insatiability assumptions. -/
theorem aliceBob_regular : RegularConsumers (fun _ : Fin 2 => aliceBobBundleUtility) :=
  ⟨fun _ => ⟨aliceBobBundle_continuous, aliceBobBundle_monotone, aliceBobBundle_lns⟩,
    fun n => ⟨0, aliceBobBundle_contingency n⟩⟩

/-- The sole firm's literal production set permits only destruction or shutdown. -/
def aliceBobTechnology : Set (Fin 3 → ℝ) := Set.Iic 0

/-- Nonnegative prices make shutdown weakly more profitable than every feasible production plan. -/
theorem aliceBob_shutdown_profit {p z : Fin 3 → ℝ} (hp : ∀ n, 0 ≤ p n)
    (hz : z ∈ aliceBobTechnology) : p ⬝ᵥ z ≤ p ⬝ᵥ 0 := by
  simp only [dotProduct_zero]
  apply Finset.sum_nonpos
  intro n _
  exact mul_nonpos_of_nonneg_of_nonpos (hp n) (hz n)

/-- The proposed plan is feasible destruction and has strictly negative discounted profit. -/
theorem aliceBob_destruction_profit :
    (![0, -1 / 100, 0] : Fin 3 → ℝ) ∈ aliceBobTechnology ∧
      (![1, 1100 / 2199, 1 / 2] : Fin 3 → ℝ) ⬝ᵥ ![0, -1 / 100, 0] =
        destructionEquityPrice ∧ destructionEquityPrice < 0 := by
  refine ⟨?_, ?_, destruction_price_signs.1⟩
  · intro n
    fin_cases n <;> norm_num
  · norm_num [dotProduct, Fin.sum_univ_succ, destructionEquityPrice]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent equity payouts complete the two-state market

Kreps I, pp. 428–430. Distinct equity dividends in the two terminal states make
savings and equity span all terminal transfers. The portfolio is constructed from
the desired consumption vector. Its date-zero budget is exactly the state-price
budget, including initial half-share ownership. Identical payouts at shutdown
cannot move wealth between the two terminal states.
-/

namespace Kreps.TimeAndUncertainty

/-- Savings and distinct equity dividends replicate any desired terminal transfer vector. -/
theorem terminal_equity_replication (d : Fin 2 → ℝ) (hd : d 0 ≠ d 1) (v : Fin 2 → ℝ) :
    ∃ saving equity : ℝ, ∀ n, saving + equity * d n = v n := by
  let equity := (v 0 - v 1) / (d 0 - d 1)
  refine ⟨v 1 - equity * d 1, equity, ?_⟩
  intro n
  fin_cases n
  · dsimp [equity]
    field_simp [sub_ne_zero.mpr hd]
    ring
  · change v 1 - equity * d 1 + equity * d 1 = v 1
    ring

/-- Distinct dividends give the exact consolidated budget, with actual portfolios constructed. -/
theorem equityFeasible_iff_consolidated (e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (hd : d 0 ≠ d 1) (p₁ p₂ : ℝ) (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) (x : Fin 3 → ℝ) :
    (∃ saving equity : ℝ,
      EquityFeasible e d (p₁ + p₂) (p₁ * d 0 + p₂ * d 1) x saving equity) ↔
      (∀ n, 0 ≤ x n) ∧
        x 0 + p₁ * x 1 + p₂ * x 2 ≤
          e 0 + p₁ * e 1 + p₂ * e 2 + (p₁ * d 0 + p₂ * d 1) / 2 := by
  constructor
  · rintro ⟨saving, equity, hx, hb⟩
    refine ⟨hx, ?_⟩
    have hb0 := hb 0
    have hb1 := mul_le_mul_of_nonneg_left (hb 1) h₁
    have hb2 := mul_le_mul_of_nonneg_left (hb 2) h₂
    norm_num [equityConsumption] at hb0 hb1 hb2
    nlinarith
  · rintro ⟨hx, hb⟩
    obtain ⟨saving, equity, hp⟩ := terminal_equity_replication d hd
      ![x 1 - e 1, x 2 - e 2]
    have hp0 := hp 0
    have hp1 := hp 1
    norm_num at hp0 hp1
    refine ⟨saving, equity, hx, ?_⟩
    intro n
    fin_cases n
    · norm_num [equityConsumption]
      nlinarith [congrArg (fun z => p₁ * z) hp0, congrArg (fun z => p₂ * z) hp1]
    · norm_num [equityConsumption]
      linarith
    · norm_num [equityConsumption]
      linarith

/-- At shutdown, every portfolio leaves the terminal consumption difference unchanged. -/
theorem shutdown_terminal_difference (e : Fin 3 → ℝ) (q equityPrice saving equity : ℝ) :
    equityConsumption e 0 q equityPrice saving equity 1 -
      equityConsumption e 0 q equityPrice saving equity 2 = e 1 - e 2 := by
  simp [equityConsumption]

/-- Alice cannot attain the desired equal terminal quantities using only the shutdown securities. -/
theorem shutdown_cannot_equalize :
    ¬ ∃ saving equity : ℝ,
      equityConsumption (aliceBobEndowment 0) 0 (121 / 21) 0 saving equity 1 = 10 ∧
      equityConsumption (aliceBobEndowment 0) 0 (121 / 21) 0 saving equity 2 = 10 := by
  rintro ⟨saving, equity, h1, h2⟩
  have he := shutdown_terminal_difference (aliceBobEndowment 0) (121 / 21) 0 saving equity
  rw [h1, h2] at he
  norm_num [aliceBobEndowment] at he

/-- The destructive equity payout has the distinct dividends needed for completeness. -/
theorem destruction_completes :
    ∀ x : Fin 3 → ℝ,
      (∃ saving equity : ℝ,
        EquityFeasible (aliceBobEndowment 0) destructionDividend
          destructionSavingsPrice destructionEquityPrice x saving equity) ↔
        (∀ n, 0 ≤ x n) ∧
          x 0 + (1100 / 2199) * x 1 + (1 / 2) * x 2 ≤
            10 + (1100 / 2199) * 20 + destructionEquityPrice / 2 := by
  intro x
  convert equityFeasible_iff_consolidated (aliceBobEndowment 0) destructionDividend
    (by norm_num [destructionDividend]) (1100 / 2199) (1 / 2)
    (by norm_num) (by norm_num) x using 1 <;>
    norm_num [aliceBobEndowment, destructionDividend,
      destructionSavingsPrice, destructionEquityPrice]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Terminal replication implies dynamic completeness

Kreps I, Problem 16.10, p. 435. Portfolios replicating terminal unit claims
are priced at the corresponding state-price ratios at every strict ancestor.
The existing state-based-claim theorem then implies proportional pricing vectors
and transfer-space dimension N−1. This uses actual securities, legitimate
trading and the original viability definition on the whole event tree.
-/

namespace Kreps.TimeAndUncertainty

open Classical in
/-- A portfolio paying one at one terminal node has the corresponding state-price-ratio quote at
every strict ancestor. -/
theorem replicated_terminal_price {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (htrade : ∀ n, ¬ Terminal T n → ∀ s, A.trades n s)
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (s : TerminalState T) (a : S → ℝ)
    (ha : ∀ m, (∑ i, a i * A.dividend m i) = if m = s.val then 1 else 0)
    {n : N} (hn : StrictDescendant T n s.val) :
    (∑ i, a i * A.price n i) = π s.val / π n := by
  classical
  have hnt : ¬ Terminal T n := fun h => h s.val hn
  have he : ∀ i, A.price n i * π n = futureDividendValue T A π n i := by
    intro i
    exact (eq_div_iff (hπ.1 n).ne').mp
      (lemma_16_11a_formula T A ht hπ (htrade n hnt i))
  apply (eq_div_iff (hπ.1 n).ne').mpr
  calc
    (∑ i, a i * A.price n i) * π n = ∑ i, a i * futureDividendValue T A π n i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, he]
    _ = ∑ m, if StrictDescendant T n m then π m * (∑ i, a i * A.dividend m i) else 0 := by
      simp only [futureDividendValue, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs with hm
      · apply Finset.sum_congr rfl
        intro i _
        ring
      · simp
    _ = π s.val := by
      simp only [ha]
      rw [Finset.sum_eq_single s.val]
      · simp [hn]
      · intro m _ hm
        simp [hm]
      · simp

open Classical in
/-- Terminal replication and trading at all nonterminal nodes force all positive pricing vectors
to be proportional, using the existing state-claim theorem. -/
theorem terminal_spanning_pricing_proportional {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (htrade : ∀ n, ¬ Terminal T n → ∀ s, A.trades n s)
    (hspan : ∀ s : TerminalState T, ∃ a : S → ℝ,
      ∀ m, (∑ i, a i * A.dividend m i) = if m = s.val then 1 else 0)
    {π σ : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hσ : σ ∈ PricingVectors (transferSpace A)) :
    σ = (σ T.root / π T.root) • π := by
  classical
  choose a ha using hspan
  let q : N → TerminalState T → ℝ := fun n s => ∑ i, a s i * A.price n i
  have hp : ∀ ρ ∈ PricingVectors (transferSpace A),
      ρ ∈ PricingVectors (transferSpace (stateClaims T q)) := by
    intro ρ hρ
    apply presentValue_pricing T (stateClaims T q) rfl hρ.1
    intro n s hn
    change q n s = presentValuePrice T (stateClaims T q) ρ n s
    change StrictDescendant T n s.val at hn
    rw [presentValuePrice, stateClaims_future_value, ite_eq_left hn]
    exact replicated_terminal_price T A ht htrade hρ s (a s) (ha s) hn
  exact stateClaims_pricing_proportional T q (hp π hπ) (hp σ hσ)

open Classical in
/-- A viable market with full terminal replication and trading at every nonterminal node has
transfer dimension equal to the number of nodes minus one. -/
theorem terminal_spanning_complete {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (htrade : ∀ n, ¬ Terminal T n → ∀ s, A.trades n s)
    (hspan : ∀ s : TerminalState T, ∃ a : S → ℝ,
      ∀ m, (∑ i, a i * A.dividend m i) = if m = s.val then 1 else 0)
    (hv : Viable A) : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  apply lemma_16_10_sufficient hπ T.root
  intro n _
  apply (proposition_16_8c_membership ⟨π, hπ⟩ _).mpr
  intro σ hσ
  rw [terminal_spanning_pricing_proportional T A ht htrade hspan hπ hσ]
  simp only [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hπ.1 T.root).ne']
  ring

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Primary securities and European calls

Kreps I, Problem 16.10, p. 435. The exact call payoffs are
max(d(realized state) − d(strike state), 0). An increasing enumeration gives
a lower triangular payoff matrix with positive diagonal. Nonsingularity proves
terminal replication; TerminalSpanning gives dynamic completeness. The final
source wrapper derives the enumeration from injectivity and accepts the book's
arbitrary labels with the maximal dividend distinguished.

The primary security's positive payment at every terminal node is explicit.
Assumption 16.5 alone only requires nonnegative dividends. If a zero payment is
allowed, the constructed two-terminal-node example is viable and satisfies
16.5, but its transfer space is incomplete. Thus this boundary cannot silently
be included in the positive-payment theorem. The concrete call family also has
explicit viable quotes and satisfies 16.5 on a nontrivial horizon.
-/

namespace Kreps.TimeAndUncertainty

/-- The literal primary security and calls, after increasing enumeration of terminal dividends. -/
noncomputable def callPayoffMatrix {n : ℕ} (d : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i => Fin.cases (d i) (fun j => max (d i - d j.castSucc) 0)

/-- Calls with strikes above the realized primary dividend have zero payoffs, making the ordered
matrix lower triangular. -/
theorem callPayoffMatrix_lower {n : ℕ} {d : Fin (n + 1) → ℝ} (hd : StrictMono d) :
    (callPayoffMatrix d).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  revert hij
  refine Fin.cases ?_ (fun j => ?_) j
  · intro h
    exact (not_lt_of_ge (Fin.zero_le i) h).elim
  · intro h
    change max (d i - d j.castSucc) 0 = 0
    apply max_eq_right
    apply sub_nonpos.mpr
    apply hd.monotone
    change i.val ≤ j.val
    change i.val < j.val + 1 at h
    omega

/-- A positive lowest primary dividend and distinct successive dividends give positive diagonal
entries. -/
theorem callPayoffMatrix_diagonal_pos {n : ℕ} {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) : ∀ i, 0 < callPayoffMatrix d i i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h0
  · change 0 < max (d j.succ - d j.castSucc) 0
    exact (sub_pos.mpr (hd j.castSucc_lt_succ)).trans_le (le_max_left _ _)

/-- The determinant is nonzero by the triangular formula and positive diagonal. -/
theorem callPayoffMatrix_det_ne_zero {n : ℕ} {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) : (callPayoffMatrix d).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (callPayoffMatrix_lower hd)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (callPayoffMatrix_diagonal_pos hd h0 i).ne'

/-- The exact primary-plus-call payoff matrix replicates every terminal payoff vector. -/
theorem call_options_span {n : ℕ} {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) (v : Fin (n + 1) → ℝ) :
    ∃ a : Fin (n + 1) → ℝ, (callPayoffMatrix d).mulVec a = v := by
  apply (Matrix.mulVec_surjective_iff_isUnit.mpr ?_) v
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (callPayoffMatrix_det_ne_zero hd h0))

/-- A concrete primary/call market on any finite event tree, trading before terminal nodes and
paying only at those nodes. -/
noncomputable def callOptionMarket {N : Type*} {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) (d : Fin (n + 1) → ℝ)
    (q : N → Fin (n + 1) → ℝ) : Securities N (Fin (n + 1)) := by
  classical
  exact ⟨T.predecessor, fun m _ => ¬ Terminal T m, q,
    fun m i => if hm : Terminal T m then callPayoffMatrix d (e.symm ⟨m, hm⟩) i else 0⟩

open Classical in
/-- Every terminal unit claim is replicated by an explicit portfolio obtained from the
nonsingular payoff matrix. -/
theorem callOptionMarket_spans {N : Type*} {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) (q : N → Fin (n + 1) → ℝ) :
    ∀ s : TerminalState T, ∃ a : Fin (n + 1) → ℝ, ∀ m,
      (∑ i, a i * (callOptionMarket T e d q).dividend m i) = if m = s.val then 1 else 0 := by
  classical
  intro s
  obtain ⟨a, ha⟩ := call_options_span hd h0 (Pi.single (e.symm s) 1)
  refine ⟨a, fun m => ?_⟩
  by_cases hm : Terminal T m
  · have hh := congrFun ha (e.symm ⟨m, hm⟩)
    have he : e.symm ⟨m, hm⟩ = e.symm s ↔ m = s.val := by
      rw [e.symm.injective.eq_iff]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simpa only [callOptionMarket, dite_eq_left hm, Matrix.mulVec, dotProduct,
      mul_comm, Pi.single_apply, he] using hh
  · have hms : m ≠ s.val := fun h => hm (h.symm ▸ s.property)
    simp [callOptionMarket, hm, hms]

/-- Problem 16.10 for an increasingly enumerated dividend vector, including the full event-tree
completeness conclusion. -/
theorem problem_16_10_sorted {N : Type*} [Fintype N] {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) (q : N → Fin (n + 1) → ℝ)
    (hv : Viable (callOptionMarket T e d q)) :
    Module.finrank ℝ (transferSpace (callOptionMarket T e d q)) = Fintype.card N - 1 :=
  terminal_spanning_complete T _ rfl (fun _ hn _ => hn)
    (callOptionMarket_spans T e hd h0 q) hv

/-- Distinct real values on an arbitrary finite type admit an increasing enumeration; sorted
labels are derived. -/
theorem increasing_enumeration {X : Type*} [Fintype X] {n : ℕ}
    (hc : Fintype.card X = n) {d : X → ℝ} (hd : Function.Injective d) :
    ∃ e : Fin n ≃ X, StrictMono (d ∘ e) := by
  let : LinearOrder X := LinearOrder.lift' d hd
  let e := monoEquivOfFin X hc
  exact ⟨e.toEquiv, fun _ _ h => e.strictMono h⟩

open Classical in
/-- Collecting coefficients by security index preserves the total payoff, even when selected
indices repeat. -/
theorem collect_portfolio_weights {I S : Type*} [Fintype I] [Fintype S]
    (f : I → S) (a : I → ℝ) (v : S → ℝ) :
    (∑ s, (∑ i, if f i = s then a i else 0) * v s) = ∑ i, a i * v (f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

open Classical in
/-- Problem 16.10 in the printed indexing: a primary security with distinct positive terminal
dividends and one call at each nonmaximal strike gives complete markets under viability. No
sorted-label, spanning or pricing-uniqueness premise is assumed. -/
theorem problem_16_10 {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (htrade : ∀ m, ¬ Terminal T m → ∀ i, A.trades m i)
    (hoff : ∀ m, ¬ Terminal T m → ∀ i, A.dividend m i = 0)
    (s0 : S) (d : TerminalState T → ℝ) (hd : Function.Injective d)
    (hpos : ∀ s, 0 < d s) (hprimary : ∀ s : TerminalState T, A.dividend s.val s0 = d s)
    (smax : TerminalState T) (hmax : ∀ s, s ≠ smax → d s < d smax)
    (hcall : ∀ s : TerminalState T, s ≠ smax → ∃ i : S,
      ∀ t : TerminalState T, A.dividend t.val i = max (d t - d s) 0)
    (hv : Viable A) : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 := by
  classical
  let : Nonempty (TerminalState T) := ⟨smax⟩
  obtain ⟨n, hc⟩ := Nat.exists_eq_succ_of_ne_zero
    (ne_of_gt (Fintype.card_pos (α := TerminalState T)))
  obtain ⟨e, he⟩ := increasing_enumeration hc hd
  have hlast : e (Fin.last n) = smax := by
    by_contra hn
    have hlt := hmax _ hn
    obtain ⟨j, hj⟩ := e.surjective smax
    have hle := he.monotone (Fin.le_last j)
    change d (e j) ≤ d (e (Fin.last n)) at hle
    rw [hj] at hle
    linarith
  have hstrikes : ∀ j : Fin n, e j.castSucc ≠ smax := by
    intro j h
    have heq : j.castSucc = Fin.last n := e.injective (h.trans hlast.symm)
    exact (ne_of_lt j.castSucc_lt_last) heq
  choose f hf using fun j : Fin n => hcall (e j.castSucc) (hstrikes j)
  let index : Fin (n + 1) → S := Fin.cases s0 f
  have hpay : ∀ (t : TerminalState T) i,
      A.dividend t.val (index i) = callPayoffMatrix (d ∘ e) (e.symm t) i := by
    intro t i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [index, callPayoffMatrix, Fin.cases_zero, Function.comp_apply,
        e.apply_symm_apply] using hprimary t
    · simpa only [index, callPayoffMatrix, Fin.cases_succ, Function.comp_apply,
        e.apply_symm_apply] using hf j t
  apply terminal_spanning_complete T A ht htrade ?_ hv
  intro s
  obtain ⟨a, ha⟩ := call_options_span he (hpos (e 0)) (Pi.single (e.symm s) 1)
  refine ⟨fun i => ∑ j, if index j = i then a j else 0, fun m => ?_⟩
  rw [collect_portfolio_weights]
  by_cases hm : Terminal T m
  · have hh := congrFun ha (e.symm ⟨m, hm⟩)
    have hei : e.symm ⟨m, hm⟩ = e.symm s ↔ m = s.val := by
      rw [e.symm.injective.eq_iff]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, hei] at hh
    calc
      (∑ i, a i * A.dividend m (index i)) =
          ∑ i, callPayoffMatrix (d ∘ e) (e.symm ⟨m, hm⟩) i * a i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hpay ⟨m, hm⟩ i, mul_comm]
      _ = _ := hh
  · have hms : m ≠ s.val := fun h => hm (h.symm ▸ s.property)
    simp [hoff m hm, hms]

/-- Present-value quotes supply a concrete viable price system for the primary/call family. -/
theorem callOptionMarket_viable_quotes {N : Type*} [Fintype N] {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) (d : Fin (n + 1) → ℝ) :
    ∃ q, Viable (callOptionMarket T e d q) := by
  let q := presentValuePrice T (callOptionMarket T e d 0) (fun _ => 1)
  refine ⟨q, (lemma_16_11b T _ rfl (fun _ => zero_lt_one) ?_).1⟩
  intro m s _
  rfl

/-- The concrete family satisfies Assumption 16.5 on a nontrivial horizon with nonnegative
dividends. -/
theorem callOptionMarket_bookSecurities {N : Type*} {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) {d : Fin (n + 1) → ℝ}
    (hd : ∀ i, 0 ≤ d i) (q : N → Fin (n + 1) → ℝ)
    (hr : ¬ Terminal T T.root) : BookSecurities T (callOptionMarket T e d q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro m i
    by_cases hm : Terminal T m
    · change 0 ≤ dite (Terminal T m) _ _
      rw [dite_eq_left hm]
      refine Fin.cases (hd _) (fun _ => le_max_right _ _) i
    · simp [callOptionMarket, hm]
  · intro m i hm
    change ¬ Terminal T m at hm
    simpa only [Terminal, not_forall, Classical.not_not] using hm
  · intro m i hm
    have hterm : Terminal T m := by
      by_contra hn
      simp [callOptionMarket, hn] at hm
    have hne : T.root ≠ m := fun he => hr (he.symm ▸ hterm)
    exact ⟨T.root, ⟨root_mem_ancestry T m, hne⟩, hr⟩

/-- The two-date tree with one initial and two terminal contingencies. -/
def twoTerminalTree : EventTree (Fin 3) where
  root := 0
  predecessor := fun m => if m = 0 then none else some 0
  date := fun m => if m = 0 then 0 else 1
  root_predecessor := by simp
  root_unique := by intro m hm; simpa using hm
  earlier := by
    intro m p hm
    by_cases hz : m = 0
    · simp [hz] at hm
    · simp only [hz, ite_false, Option.some.injEq] at hm
      subst p
      simp [hz]

/-- A primary payoff vector (0,1) and the call struck at zero have identical payoffs and unit
initial prices. -/
def zeroLowestDividendMarket : Securities (Fin 3) (Fin 2) where
  predecessor := fun m => if m = 0 then none else some 0
  trades := fun m _ => m = 0
  price := fun m _ => if m = 0 then 1 else 0
  dividend := fun m _ => if m = 2 then 1 else 0

/-- The two assets are exactly the primary security and its zero-strike call, with distinct
primary dividends. -/
theorem zeroLowestDividendMarket_payoffs :
    zeroLowestDividendMarket.dividend 1 0 = 0 ∧
    zeroLowestDividendMarket.dividend 2 0 = 1 ∧
    (∀ m : Fin 3, zeroLowestDividendMarket.dividend m 1 =
      max (zeroLowestDividendMarket.dividend m 0 - 0) 0) := by
  norm_num [zeroLowestDividendMarket]
  intro m
  fin_cases m <;> norm_num

/-- The zero-dividend state receives no transfer from any portfolio; only the other state can be
financed. -/
theorem zeroLowestDividendMarket_transfer (y : Fin 3 → Fin 2 → ℝ) :
    transfer zeroLowestDividendMarket y = ![-(y 0 0 + y 0 1), 0, y 0 0 + y 0 1] := by
  funext m
  fin_cases m
  · simp [transfer, inherited, zeroLowestDividendMarket, Fin.sum_univ_two]
  · simp [transfer, inherited, zeroLowestDividendMarket]
  · simp [transfer, inherited, zeroLowestDividendMarket, Fin.sum_univ_two]

/-- Strictly positive unit state prices annihilate every attainable transfer in the boundary
example. -/
theorem zeroLowestDividendMarket_pricing :
    (fun _ : Fin 3 => (1 : ℝ)) ∈ PricingVectors (transferSpace zeroLowestDividendMarket) := by
  refine ⟨fun _ => zero_lt_one, ?_⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := (mem_transferSpace _ _).mp hx
  rw [zeroLowestDividendMarket_transfer y]
  simp [dotProduct, Fin.sum_univ_succ]

/-- The zero-lowest-dividend example is economically viable under the chapter's original
definition. -/
theorem zeroLowestDividendMarket_viable : Viable zeroLowestDividendMarket :=
  viable_of_pricing zeroLowestDividendMarket_pricing

/-- The boundary example satisfies every general security restriction in Assumption 16.5. -/
theorem zeroLowestDividendMarket_bookSecurities :
    BookSecurities twoTerminalTree zeroLowestDividendMarket := by
  have hdesc (m : Fin 3) (hm : m ≠ 0) : StrictDescendant twoTerminalTree 0 m :=
    ⟨root_mem_ancestry twoTerminalTree m, Ne.symm hm⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro m s
    simp only [zeroLowestDividendMarket]
    split_ifs <;> norm_num
  · intro m s hm
    change m = 0 at hm
    subst m
    exact ⟨1, hdesc 1 (by decide)⟩
  · intro m s hm
    have he : m = 2 := by
      by_contra hn
      simp [zeroLowestDividendMarket, hn] at hm
    subst m
    exact ⟨0, hdesc 2 (by decide), rfl⟩

/-- Allowing a zero lowest primary dividend invalidates completeness, despite viability and
distinct terminal dividends. -/
theorem zeroLowestDividendMarket_incomplete :
    Module.finrank ℝ (transferSpace zeroLowestDividendMarket) ≠ Fintype.card (Fin 3) - 1 := by
  intro hd
  have ha := lemma_16_10_necessary zeroLowestDividendMarket_pricing hd 0 1
  obtain ⟨y, _, he⟩ := (mem_transferSpace _ _).mp ha
  rw [zeroLowestDividendMarket_transfer y] at he
  have hz := congrFun he 1
  norm_num [arrowTransfer, Pi.single_apply] at hz

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conditional sums on a finite event tree

Kreps I, Problem 16.11, pp. 435–436. Successor subtrees partition terminal
states. Backward induction proves that one-step conditional means equal terminal
conditional values. Positivity comes from full support, not an assumed positive
mass for each information cell. These are finite conditional-expectation formulas.
-/

namespace Kreps.TimeAndUncertainty

/-- Each strict descendant lies below exactly one immediate successor of its ancestor. -/
theorem first_successor_unique {N : Type*} (T : EventTree N) {n m : N}
    (hn : StrictDescendant T n m) :
    ∃! q : N, T.predecessor q = some n ∧ q ∈ ancestry T m := by
  induction m using (measure T.date).wf.induction with
  | h m ih =>
    cases hp : T.predecessor m with
    | none =>
      have hm := T.root_unique m hp
      subst m
      exact (not_strictDescendant_root T n hn).elim
    | some p =>
      have hnp := (strictDescendant_step T hp n).mp hn
      by_cases he : n = p
      · subst p
        refine ⟨m, ⟨hp, self_mem_ancestry T m⟩, ?_⟩
        intro q hq
        rw [ancestry_step T hp, List.mem_cons] at hq
        rcases hq.2 with he | hmem
        · exact he
        · exact (not_mem_predecessor_ancestry T hq.1 hmem).elim
      · obtain ⟨q, hq, hu⟩ := ih p (T.earlier m p hp) ⟨hnp, he⟩
        refine ⟨q, ⟨hq.1, ?_⟩, ?_⟩
        · rw [ancestry_step T hp]
          exact List.mem_cons_of_mem _ hq.2
        · intro r hr
          rw [ancestry_step T hp, List.mem_cons] at hr
          rcases hr.2 with heq | hmem
          · subst r
            have heq := Option.some.inj (hr.1.symm.trans hp)
            exact (he heq).elim
          · exact hu r ⟨hr.1, hmem⟩

/-- Sum terminal-state weights over the subtree rooted at a node. -/
noncomputable def terminalSum {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) (n : N) : ℝ := by
  classical
  exact ∑ s : TerminalState T, if n ∈ ancestry T s.val then f s else 0

/-- A terminal subtree contains exactly its own terminal state. -/
theorem terminalSum_at_terminal {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) (s : TerminalState T) : terminalSum T f s.val = f s := by
  classical
  unfold terminalSum
  rw [Finset.sum_eq_single s]
  · simp [self_mem_ancestry]
  · intro t _ hts
    have hn : s.val ∉ ancestry T t.val := by
      intro ha
      exact s.property t.val ⟨ha, fun he => hts (Subtype.ext he.symm)⟩
    simp [hn]
  · simp

open Classical in
/-- The initial subtree contains every terminal state. -/
theorem terminalSum_at_root {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) : terminalSum T f T.root = ∑ s, f s := by
  classical
  simp [terminalSum, root_mem_ancestry]

/-- Full support gives every contingency strictly positive mass. -/
theorem terminalSum_positive {N : Type*} [Fintype N] (T : EventTree N)
    {f : TerminalState T → ℝ} (hf : ∀ s, 0 < f s) (n : N) : 0 < terminalSum T f n := by
  classical
  obtain ⟨s, hs⟩ := terminal_descendant T n
  apply Finset.sum_pos' (fun t _ => ite_nonneg (hf t).le le_rfl)
  exact ⟨s, Finset.mem_univ _, by simpa [hs] using hf s⟩

open Classical in
/-- Successor subtrees partition the terminal states below a nonterminal node. -/
theorem terminalSum_successors {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) {n : N} (hn : ¬ Terminal T n) :
    (∑ q : ImmediateSuccessor T n, terminalSum T f q.val) = terminalSum T f n := by
  classical
  unfold terminalSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases ha : n ∈ ancestry T s.val
  · have hne : n ≠ s.val := fun he => hn (he.symm ▸ s.property)
    obtain ⟨q, hq, hu⟩ := first_successor_unique T ⟨ha, hne⟩
    let c : ImmediateSuccessor T n := ⟨q, hq.1⟩
    rw [Finset.sum_eq_single c]
    · simp [c, hq.2, ha]
    · intro t _ htc
      have ht : t.val ∉ ancestry T s.val := by
        intro hm
        exact htc (Subtype.ext (hu t.val ⟨t.property, hm⟩))
      simp [ht]
    · simp
  · have hnq : ∀ q : ImmediateSuccessor T n, q.val ∉ ancestry T s.val := by
      intro q hq
      exact ha (ancestry_trans T
        ((strictDescendant_step T q.property n).mpr (self_mem_ancestry T n)).1 hq)
    simp [ha, hnq]

open Classical in
/-- Terminal values and the one-step additive recursion uniquely determine subtree totals. -/
theorem terminalSum_unique {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) (F : N → ℝ)
    (hterminal : ∀ s : TerminalState T, F s.val = f s)
    (hstep : ∀ m, ¬ Terminal T m → F m = ∑ q : ImmediateSuccessor T m, F q.val) :
    ∀ m, F m = terminalSum T f m := by
  classical
  let B := Finset.univ.sup T.date
  have hB (m : N) : T.date m ≤ B := Finset.le_sup (Finset.mem_univ m)
  intro m
  induction m using (measure fun m => B - T.date m).wf.induction with
  | h m ih =>
    by_cases hm : Terminal T m
    · exact (hterminal ⟨m, hm⟩).trans (terminalSum_at_terminal T f ⟨m, hm⟩).symm
    · rw [hstep m hm, ← terminalSum_successors T f hm]
      apply Finset.sum_congr rfl
      intro q _
      apply ih q.val
      have hlt := T.earlier q.val m q.property
      have hb := hB q.val
      change B - T.date q.val < B - T.date m
      omega

/-- Subtree summation commutes with real scaling. -/
theorem terminalSum_smul {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) (a : ℝ) (n : N) :
    terminalSum T (fun s => a * f s) n = a * terminalSum T f n := by
  classical
  simp [terminalSum, Finset.mul_sum, mul_ite]

/-- When dividends occur only at terminal nodes, future value is the terminal subtree sum. -/
theorem futureDividendValue_terminal {N S : Type*} [Fintype N] (T : EventTree N)
    (A : Securities N S) (hoff : ∀ m, ¬ Terminal T m → ∀ s, A.dividend m s = 0)
    (π : N → ℝ) {n : N} (hn : ¬ Terminal T n) (s : S) :
    futureDividendValue T A π n s = terminalSum T (fun t => π t.val * A.dividend t.val s) n := by
  classical
  unfold terminalSum
  dsimp only
  rw [← Finset.sum_subtype (Finset.univ.filter (Terminal T)) (by simp)
    (fun m => if n ∈ ancestry T m then π m * A.dividend m s else 0)]
  rw [Finset.sum_filter]
  unfold futureDividendValue
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : Terminal T m
  · have hne : n ≠ m := fun he => hn (he.symm ▸ hm)
    simp [hm, StrictDescendant, hne]
  · simp [hm, hoff m hm s]

open Classical in
/-- With full support, one-step conditional means are equivalent to terminal conditional values. -/
theorem harmonic_iff_terminal_conditional {N : Type*} [Fintype N] (T : EventTree N)
    {μ : TerminalState T → ℝ} (hμ : ∀ s, 0 < μ s) (X : N → ℝ) :
    (∀ n, ¬ Terminal T n → X n =
      (∑ q : ImmediateSuccessor T n, terminalSum T μ q.val * X q.val) / terminalSum T μ n) ↔
    (∀ n, X n = terminalSum T (fun s => μ s * X s.val) n / terminalSum T μ n) := by
  constructor
  · intro hm
    have he := terminalSum_unique T (fun s => μ s * X s.val)
      (fun n => terminalSum T μ n * X n) ?_ ?_
    · intro n
      apply (eq_div_iff (terminalSum_positive T hμ n).ne').mpr
      simpa only [mul_comm] using he n
    · intro s
      rw [terminalSum_at_terminal]
    · intro n hn
      have h := (eq_div_iff (terminalSum_positive T hμ n).ne').mp (hm n hn)
      simpa only [mul_comm] using h
  · intro hm n hn
    have he : ∀ m, terminalSum T μ m * X m =
        terminalSum T (fun s => μ s * X s.val) m := by
      intro m
      have h := (eq_div_iff (terminalSum_positive T hμ m).ne').mp (hm m)
      simpa only [mul_comm] using h
    apply (eq_div_iff (terminalSum_positive T hμ n).ne').mpr
    rw [mul_comm, he, ← terminalSum_successors T _ hn]
    exact Finset.sum_congr rfl (fun q _ => (he q.val).symm)

/-- Subtree summation commutes with division by a constant. -/
theorem terminalSum_div {X : Type*} [Fintype X] (T : EventTree X)
    (f : TerminalState T → ℝ) (a : ℝ) (n : X) :
    terminalSum T (fun s => f s / a) n = terminalSum T f n / a := by
  simpa only [div_eq_mul_inv, mul_comm] using terminalSum_smul T f a⁻¹ n

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equivalent martingale probabilities and completeness

Kreps I, Problem 16.11, pp. 435–436. Positive state prices normalize to a
probability distribution; the unit bond identifies each node's state price with
its terminal subtree mass. Conversely, the one-step martingale equations imply
the present-value pricing identities and hence economic viability. Uniqueness is
equivalent to the existing transfer-space dimension condition under viability.

Full support is explicit, as required by the term equivalent martingale measure.
All securities trade before maturity, matching the exercise's use of their quotes
at every nonterminal contingency. The horizon is nontrivial. The Mathlib PMF
bridge proves total mass one and equality of all real weights. No probability,
spanning, or completeness conclusion is assumed in the primitive wrappers.
-/

namespace Kreps.TimeAndUncertainty

variable {N S : Type*}

/-- Problem 16.11 primitives: a nontrivial finite horizon, trading at all nonterminal nodes,
terminal-only dividends, and a unit-price unit-payoff bond. -/
structure UnitBondMarket (T : EventTree N) (A : Securities N S) (bond : S) : Prop where
  predecessor : A.predecessor = T.predecessor
  nontrivial : ¬ Terminal T T.root
  trades : ∀ n s, A.trades n s ↔ ¬ Terminal T n
  dividends : ∀ n, ¬ Terminal T n → ∀ s, A.dividend n s = 0
  bond_dividend : ∀ s : TerminalState T, A.dividend s.val bond = 1
  bond_price : ∀ n, ¬ Terminal T n → A.price n bond = 1

open Classical in
/-- The security value process is its quote before maturity and its dividend at maturity. -/
noncomputable def securityProcess (T : EventTree N) (A : Securities N S) (s : S) (n : N) : ℝ :=
  if Terminal T n then A.dividend n s else A.price n s

open Classical in
/-- A full-support probability vector whose security processes satisfy the exact one-step
conditional-mean equations. -/
def MartingaleDistribution [Fintype N] (T : EventTree N) (A : Securities N S)
    (μ : TerminalState T → ℝ) : Prop :=
  (∀ s, 0 < μ s) ∧ (∑ s, μ s) = 1 ∧
    ∀ n, ¬ Terminal T n → ∀ s, securityProcess T A s n =
      (∑ q : ImmediateSuccessor T n, terminalSum T μ q.val * securityProcess T A s q.val) /
        terminalSum T μ n

variable [Fintype N] [Fintype S]

/-- The unit bond forces every node state price to equal the total terminal state prices below
it. -/
theorem unitBond_pricing_mass (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) (n : N) :
    π n = terminalSum T (fun s => π s.val) n := by
  classical
  by_cases hn : Terminal T n
  · exact (terminalSum_at_terminal T (fun s => π s.val) ⟨n, hn⟩).symm
  · have he := lemma_16_11a_formula T A hA.predecessor hπ ((hA.trades n bond).mpr hn)
    rw [hA.bond_price n hn, presentValuePrice,
      futureDividendValue_terminal T A hA.dividends π hn bond] at he
    simp only [hA.bond_dividend, mul_one] at he
    simpa only [one_mul] using (eq_div_iff (hπ.1 n).ne').mp he

/-- Normalize positive state prices by their root value to obtain a full-support martingale
distribution. -/
theorem pricing_martingaleDistribution (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) :
    MartingaleDistribution T A (fun s => π s.val / π T.root) := by
  classical
  let μ : TerminalState T → ℝ := fun s => π s.val / π T.root
  have hp : ∀ s, 0 < μ s := fun s => div_pos (hπ.1 s.val) (hπ.1 T.root)
  have hmass (n : N) : terminalSum T μ n = π n / π T.root := by
    rw [terminalSum_div, ← unitBond_pricing_mass T A hA hπ]
  refine ⟨hp, ?_, ?_⟩
  · rw [← terminalSum_at_root T μ, hmass, div_self (hπ.1 T.root).ne']
  · intro n hn s
    apply (harmonic_iff_terminal_conditional T hp (securityProcess T A s)).mpr ?_ n hn
    intro m
    by_cases hm : Terminal T m
    · rw [terminalSum_at_terminal T _ ⟨m, hm⟩, terminalSum_at_terminal T _ ⟨m, hm⟩]
      exact (mul_div_cancel_left₀ _ (hp ⟨m, hm⟩).ne').symm
    · have he := lemma_16_11a_formula T A hA.predecessor hπ ((hA.trades m s).mpr hm)
      rw [presentValuePrice, futureDividendValue_terminal T A hA.dividends π hm s] at he
      have hsum : terminalSum T (fun t => μ t * securityProcess T A s t.val) m =
          terminalSum T (fun t => π t.val * A.dividend t.val s) m / π T.root := by
        rw [← terminalSum_div]
        congr 1
        funext t
        simp only [μ, securityProcess, ite_eq_left t.property]
        ring
      rw [hsum, hmass, div_div_div_cancel_right₀ (hπ.1 T.root).ne']
      simpa only [securityProcess, ite_eq_right hm] using he

/-- Conditional masses from a martingale distribution are positive state prices annihilating all
legitimate transfers. -/
theorem martingaleDistribution_pricing (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) {μ : TerminalState T → ℝ}
    (hμ : MartingaleDistribution T A μ) :
    (fun n => terminalSum T μ n) ∈ PricingVectors (transferSpace A) := by
  classical
  apply presentValue_pricing T A hA.predecessor (terminalSum_positive T hμ.1)
  intro n s hn
  have hnt := (hA.trades n s).mp hn
  have he := (harmonic_iff_terminal_conditional T hμ.1 (securityProcess T A s)).mp
    (fun m hm => hμ.2.2 m hm s) n
  rw [presentValuePrice, futureDividendValue_terminal T A hA.dividends _ hnt s]
  have hsum : terminalSum T (fun t => terminalSum T μ t.val * A.dividend t.val s) n =
      terminalSum T (fun t => μ t * securityProcess T A s t.val) n := by
    congr 1
    funext t
    rw [terminalSum_at_terminal]
    simp [securityProcess, t.property]
  rw [hsum]
  simpa only [securityProcess, ite_eq_right hnt] using he

/-- Problem 16.11, first assertion (pp. 435–436): economic viability is equivalent to a full-
support martingale distribution. -/
theorem problem_16_11_viability (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) :
    Viable A ↔ ∃ μ : TerminalState T → ℝ, MartingaleDistribution T A μ := by
  constructor
  · intro hv
    obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
    exact ⟨_, pricing_martingaleDistribution T A hA hπ⟩
  · rintro ⟨μ, hμ⟩
    let : Nonempty N := ⟨T.root⟩
    exact viable_of_pricing (martingaleDistribution_pricing T A hA hμ)

omit [Fintype S] in
/-- Complete markets force any two positive pricing vectors to be proportional, by attainable
Arrow transfers. -/
theorem complete_pricing_proportional {M : Submodule ℝ (N → ℝ)} {π σ : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hσ : σ ∈ PricingVectors M)
    (hd : Module.finrank ℝ M = Fintype.card N - 1) (root : N) :
    σ = (σ root / π root) • π := by
  classical
  funext n
  have he := hσ.2 _ (lemma_16_10_necessary hπ hd root n)
  simp only [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    mul_one] at he
  change σ n = (σ root / π root) * π n
  rw [sub_eq_zero] at he
  rw [he]
  ring

omit [Fintype S] in
/-- Proportionality of all positive pricing vectors implies the original transfer-space
completeness condition. -/
theorem complete_of_pricing_proportional {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (root : N)
    (hprop : ∀ σ ∈ PricingVectors M, σ = (σ root / π root) • π) :
    Module.finrank ℝ M = Fintype.card N - 1 := by
  classical
  apply lemma_16_10_sufficient hπ root
  intro n _
  apply (proposition_16_8c_membership ⟨π, hπ⟩ _).mpr
  intro σ hσ
  rw [hprop σ hσ]
  simp only [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hπ.1 root).ne']
  ring

/-- In complete markets, normalization removes the sole degree of freedom in positive state
prices. -/
theorem complete_martingaleDistribution_unique (T : EventTree N) (A : Securities N S)
    {bond : S} (hA : UnitBondMarket T A bond)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    {μ ν : TerminalState T → ℝ}
    (hμ : MartingaleDistribution T A μ) (hν : MartingaleDistribution T A ν) : μ = ν := by
  classical
  have he := complete_pricing_proportional (martingaleDistribution_pricing T A hA hμ)
    (martingaleDistribution_pricing T A hA hν) hd T.root
  have hm : terminalSum T μ T.root = 1 := (terminalSum_at_root T μ).trans hμ.2.1
  have hn : terminalSum T ν T.root = 1 := (terminalSum_at_root T ν).trans hν.2.1
  rw [hm, hn, div_self one_ne_zero, one_smul] at he
  funext s
  have hs := congrFun he s.val
  simpa only [terminalSum_at_terminal] using hs.symm

/-- Problem 16.11, second assertion: a unique full-support martingale distribution implies
complete markets; viability follows from its existence. -/
theorem unique_martingaleDistribution_complete (T : EventTree N) (A : Securities N S)
    {bond : S} (hA : UnitBondMarket T A bond)
    (hu : ∃! μ : TerminalState T → ℝ, MartingaleDistribution T A μ) :
    Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 := by
  classical
  obtain ⟨μ, hμ, hu⟩ := hu
  let π := fun n => terminalSum T μ n
  have hp := martingaleDistribution_pricing T A hA hμ
  have hroot : π T.root = 1 := (terminalSum_at_root T μ).trans hμ.2.1
  apply complete_of_pricing_proportional hp T.root
  intro σ hσ
  have he := hu _ (pricing_martingaleDistribution T A hA hσ)
  funext n
  have hmass := congrArg (fun f => terminalSum T f n) he
  rw [terminalSum_div, ← unitBond_pricing_mass T A hA hσ] at hmass
  change σ n = (σ T.root / π T.root) * π n
  rw [hroot, div_one]
  change σ n = σ T.root * terminalSum T μ n
  rw [← hmass]
  exact (mul_div_cancel₀ _ (hσ.1 T.root).ne').symm

/-- Under viability, completeness is equivalent to uniqueness of the full-support martingale
distribution. -/
theorem problem_16_11_completeness (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) (hv : Viable A) :
    Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 ↔
      ∃! μ : TerminalState T → ℝ, MartingaleDistribution T A μ := by
  constructor
  · intro hd
    obtain ⟨μ, hμ⟩ := (problem_16_11_viability T A hA).mp hv
    exact ⟨μ, hμ, fun ν hν => complete_martingaleDistribution_unique T A hA hd hν hμ⟩
  · exact unique_martingaleDistribution_complete T A hA

open Classical in
/-- The real probability vector as a Mathlib probability mass function, with total mass one
proved. -/
noncomputable def martingalePMF (T : EventTree N) (A : Securities N S)
    {μ : TerminalState T → ℝ} (hμ : MartingaleDistribution T A μ) : PMF (TerminalState T) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (μ s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => (hμ.1 s).le), hμ.2.1]
    exact ENNReal.ofReal_one)

omit [Fintype S] in
/-- The Mathlib PMF preserves every real probability exactly. -/
theorem martingalePMF_real (T : EventTree N) (A : Securities N S)
    {μ : TerminalState T → ℝ} (hμ : MartingaleDistribution T A μ) (s : TerminalState T) :
    (martingalePMF T A hμ s).toReal = μ s :=
  ENNReal.toReal_ofReal (hμ.1 s).le

omit [Fintype S] in
/-- Every terminal state belongs to the Mathlib PMF support. -/
theorem martingalePMF_full_support (T : EventTree N) (A : Securities N S)
    {μ : TerminalState T → ℝ} (hμ : MartingaleDistribution T A μ) :
    (martingalePMF T A hμ).support = Set.univ := by
  ext s
  simp [martingalePMF, ne_of_gt (ENNReal.ofReal_pos.mpr (hμ.1 s))]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Martingale probabilities on the original information structure

Kreps I, Problem 16.11, pp. 435–436. The terminal-state equivalence from
InformationStateClaims transports probabilities back to the original states of
nature. Subtree mass is proved equal to cellProbability, and immediate successors
are proved to occur at exactly the next date. The conditional expectation is the
finite sum of next-cell values weighted by their conditional probabilities.
The final theorems use the original information partitions and market definitions.
-/

namespace Kreps.TimeAndUncertainty

variable {N S : Type*} [Fintype N] [Fintype S]

omit [Fintype N] [Fintype S] in
/-- An original state belongs to a contingency exactly when that contingency is ancestral to its
terminal node. -/
theorem information_ancestry_iff_cell {Ω : Type*} {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ ω : Ω) (n : Contingency I) :
    n ∈ ancestry (informationEventTree I ω₀) (stateContingency I ω (Fin.last t)) ↔
      InCell I n ω := by
  constructor
  · exact inCell_of_state_ancestor I ω₀ ω
  · intro hn
    have h := stateContingency_ancestor I ω₀ ω (Fin.le_last n.1)
    rw [show stateContingency I ω n.1 = n from hn] at h
    exact h

omit [Fintype N] [Fintype S] in
open Classical in
/-- The abstract tree mass is exactly the original information-cell probability. -/
theorem terminalSum_information_cell {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (p : Ω → ℝ) (n : Contingency I) :
    terminalSum (informationEventTree I ω₀) (fun s => p (terminalStateEquiv I ω₀ s)) n =
      cellProbability I p n := by
  classical
  unfold terminalSum cellProbability
  rw [← (terminalStateEquiv I ω₀).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Equiv.apply_symm_apply]
  change (if n ∈ ancestry _ (stateContingency I s (Fin.last t)) then p s else 0) = _
  simp only [information_ancestry_iff_cell]

omit [Fintype N] [Fintype S] in
/-- An immediate successor in the information tree occurs at exactly the next date. -/
theorem information_successor_date {Ω : Type*} {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (n : Contingency I)
    (q : ImmediateSuccessor (informationEventTree I ω₀) n) : q.val.1.val = n.1.val + 1 := by
  have h := q.property
  change informationPredecessor I q.val = some n at h
  unfold informationPredecessor at h
  split_ifs at h with hp
  have he := congrArg (fun c : Contingency I => c.1.val) (Option.some.inj h)
  change q.val.1.val - 1 = n.1.val at he
  omega

open Classical in
/-- The book's conditional-mean equations on original states and next-date information cells,
with full support. -/
def StateMartingaleDistribution {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (A : Securities (Contingency I) S)
    (p : Ω → ℝ) : Prop :=
  (∀ ω, 0 < p ω) ∧ (∑ ω, p ω) = 1 ∧
    ∀ n : Contingency I, n.1 ≠ Fin.last t → ∀ s,
      securityProcess (informationEventTree I ω₀) A s n =
        (∑ q : ImmediateSuccessor (informationEventTree I ω₀) n,
          cellProbability I p q.val * securityProcess (informationEventTree I ω₀) A s q.val) /
            cellProbability I p n

omit [Fintype N] [Fintype S] in
open Classical in
/-- Relabeling original states as terminal contingencies preserves the full martingale
characterization. -/
theorem stateMartingaleDistribution_iff {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (A : Securities (Contingency I) S) (p : Ω → ℝ) :
    StateMartingaleDistribution I ω₀ A p ↔
      MartingaleDistribution (informationEventTree I ω₀) A
        (fun s => p (terminalStateEquiv I ω₀ s)) := by
  classical
  have hpos : (∀ s, 0 < p (terminalStateEquiv I ω₀ s)) ↔ ∀ ω, 0 < p ω := by
    constructor
    · intro h ω
      simpa only [Equiv.apply_symm_apply] using h ((terminalStateEquiv I ω₀).symm ω)
    · intro h s
      exact h _
  simp only [StateMartingaleDistribution, MartingaleDistribution, hpos,
    (terminalStateEquiv I ω₀).sum_comp, terminalSum_information_cell, information_terminal_iff]
  congr! 8
  ext
  simp

omit [Fintype N] in
open Classical in
/-- The viability characterization on the book's primitive states and refining information
partitions. -/
theorem problem_16_11_states_viability {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (A : Securities (Contingency I) S) {bond : S}
    (hA : UnitBondMarket (informationEventTree I ω₀) A bond) :
    Viable A ↔ ∃ p : Ω → ℝ, StateMartingaleDistribution I ω₀ A p := by
  rw [problem_16_11_viability (informationEventTree I ω₀) A hA]
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨fun ω => μ ((terminalStateEquiv I ω₀).symm ω), ?_⟩
    apply (stateMartingaleDistribution_iff I ω₀ A _).mpr
    simpa only [Equiv.symm_apply_apply] using hμ
  · rintro ⟨p, hp⟩
    exact ⟨_, (stateMartingaleDistribution_iff I ω₀ A p).mp hp⟩

omit [Fintype N] in
open Classical in
/-- The uniqueness/completeness equivalence on original states of nature, preserving the
original transfer dimension. -/
theorem problem_16_11_states_completeness {Ω : Type*} [Fintype Ω] {t : ℕ}
    (I : InformationStructure Ω t) (ω₀ : Ω) (A : Securities (Contingency I) S) {bond : S}
    (hA : UnitBondMarket (informationEventTree I ω₀) A bond) (hv : Viable A) :
    Module.finrank ℝ (transferSpace A) = Fintype.card (Contingency I) - 1 ↔
      ∃! p : Ω → ℝ, StateMartingaleDistribution I ω₀ A p := by
  constructor
  · intro hd
    obtain ⟨p, hp⟩ := (problem_16_11_states_viability I ω₀ A hA).mp hv
    refine ⟨p, hp, ?_⟩
    intro q hq
    have he := complete_martingaleDistribution_unique _ A hA hd
      ((stateMartingaleDistribution_iff I ω₀ A q).mp hq)
      ((stateMartingaleDistribution_iff I ω₀ A p).mp hp)
    funext ω
    simpa only [Equiv.apply_symm_apply] using congrFun he ((terminalStateEquiv I ω₀).symm ω)
  · rintro ⟨p, hp, hu⟩
    apply unique_martingaleDistribution_complete (informationEventTree I ω₀) A hA
    refine ⟨_, (stateMartingaleDistribution_iff I ω₀ A p).mp hp, ?_⟩
    intro μ hμ
    have hq : StateMartingaleDistribution I ω₀ A
        (fun ω => μ ((terminalStateEquiv I ω₀).symm ω)) := by
      apply (stateMartingaleDistribution_iff I ω₀ A _).mpr
      simpa only [Equiv.symm_apply_apply] using hμ
    have he := hu _ hq
    funext s
    simpa only [Equiv.symm_apply_apply] using congrFun he (terminalStateEquiv I ω₀ s)

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Martingale examples and the full-support boundary

Kreps I, Problem 16.11, pp. 435–436. A viable bond-only market is incomplete
and admits many distributions. Adding an Arrow claim at price a in (0,1) gives
complete markets and the unique probabilities (a,1−a). All primitives, legitimate
portfolios, cash flows and completeness are proved for these concrete markets.

At a=0 the same claim is a free positive payoff, so viability fails. Nevertheless
the probability vector (0,1) satisfies every martingale equation. Thus merely
nonnegative probabilities cannot replace full support in the source assertion.
The boundary market still satisfies every security restriction of Assumption 16.5.
-/

namespace Kreps.TimeAndUncertainty

open Classical in
/-- A unit-price bond paying one at every terminal node of a finite event tree. -/
noncomputable def bondOnlyMarket {N : Type*} (T : EventTree N) : Securities N Unit where
  predecessor := T.predecessor
  trades := fun n _ => ¬ Terminal T n
  price := fun _ _ => 1
  dividend := fun n _ => if Terminal T n then 1 else 0

/-- The bond-only market satisfies every Problem 16.11 market hypothesis on a nontrivial
horizon. -/
theorem bondOnlyMarket_unitBond {N : Type*} (T : EventTree N)
    (hr : ¬ Terminal T T.root) : UnitBondMarket T (bondOnlyMarket T) () := by
  refine ⟨rfl, hr, fun _ _ => Iff.rfl, ?_, ?_, fun _ _ => rfl⟩
  · intro n hn s
    simp [bondOnlyMarket, hn]
  · intro s
    simp [bondOnlyMarket, s.property]

/-- The bond's quote/dividend process is constantly one. -/
theorem bondOnlyMarket_process {N : Type*} (T : EventTree N) (n : N) (s : Unit) :
    securityProcess T (bondOnlyMarket T) s n = 1 := by
  classical
  by_cases hn : Terminal T n <;> simp [securityProcess, bondOnlyMarket, hn]

open Classical in
/-- Every full-support terminal distribution makes the bond process a martingale. -/
theorem bondOnlyMarket_martingale {N : Type*} [Fintype N] (T : EventTree N)
    {μ : TerminalState T → ℝ} (hp : ∀ s, 0 < μ s) (hm : ∑ s, μ s = 1) :
    MartingaleDistribution T (bondOnlyMarket T) μ := by
  refine ⟨hp, hm, ?_⟩
  intro n hn s
  simp only [bondOnlyMarket_process, mul_one]
  rw [terminalSum_successors T μ hn, div_self (terminalSum_positive T hp n).ne']

/-- The two noninitial nodes of the example are exactly its terminal states. -/
theorem twoTerminalTree_terminal (n : Fin 3) : Terminal twoTerminalTree n ↔ n ≠ 0 := by
  constructor
  · intro hn he
    subst n
    exact hn 1 ⟨root_mem_ancestry twoTerminalTree 1, by decide⟩
  · intro hn m hm
    have hd := strictDescendant_date_lt twoTerminalTree hm
    change (if n = 0 then 0 else 1) < (if m = 0 then 0 else 1) at hd
    rw [ite_eq_right hn] at hd
    split_ifs at hd <;> omega

/-- The literal two-state weight vector (a, 1−a), indexed by terminal contingencies. -/
def twoStateWeight (a : ℝ) (s : TerminalState twoTerminalTree) : ℝ :=
  if s.val = 1 then a else 1 - a

open Classical in
/-- The two terminal weights sum exactly to one. -/
theorem twoStateWeight_total (a : ℝ) : ∑ s : TerminalState twoTerminalTree,
    twoStateWeight a s = 1 := by
  unfold twoStateWeight
  rw [← Finset.sum_subtype (Finset.univ.filter (Terminal twoTerminalTree)) (by simp)
    (fun m => if m = 1 then a else 1 - a), Finset.sum_filter]
  simp [twoTerminalTree_terminal, Fin.sum_univ_succ]

/-- Every interior probability parameter gives a bond-only martingale distribution. -/
theorem twoStateWeight_martingale {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    MartingaleDistribution twoTerminalTree (bondOnlyMarket twoTerminalTree) (twoStateWeight a) := by
  apply bondOnlyMarket_martingale twoTerminalTree _ (twoStateWeight_total a)
  intro s
  unfold twoStateWeight
  split_ifs
  · exact ha
  · linarith

/-- A concrete two-state bond-only market is economically viable. -/
theorem bondOnlyMarket_twoStates_viable : Viable (bondOnlyMarket twoTerminalTree) := by
  apply (problem_16_11_viability twoTerminalTree _
    (bondOnlyMarket_unitBond _ (by
      change ¬ Terminal twoTerminalTree 0
      simp [twoTerminalTree_terminal]))).mpr
  exact ⟨_, twoStateWeight_martingale (a := 1 / 2) (by norm_num) (by norm_num)⟩

/-- The viable bond-only market is incomplete, witnessed by two distinct full-support
distributions. -/
theorem bondOnlyMarket_twoStates_incomplete :
    Module.finrank ℝ (transferSpace (bondOnlyMarket twoTerminalTree)) ≠
      Fintype.card (Fin 3) - 1 := by
  intro hd
  have he := complete_martingaleDistribution_unique twoTerminalTree _
    (bondOnlyMarket_unitBond _ (by
      change ¬ Terminal twoTerminalTree 0
      simp [twoTerminalTree_terminal])) hd
    (twoStateWeight_martingale (a := 1 / 3) (by norm_num) (by norm_num))
    (twoStateWeight_martingale (a := 2 / 3) (by norm_num) (by norm_num))
  have hs := congrFun he ⟨1, (twoTerminalTree_terminal 1).mpr (by decide)⟩
  norm_num [twoStateWeight] at hs

/-- A unit bond and a claim paying one in the first terminal state only, quoted at a initially. -/
def twoStateBondArrow (a : ℝ) : Securities (Fin 3) (Fin 2) where
  predecessor := twoTerminalTree.predecessor
  trades := fun n _ => n = 0
  price := fun n s => if n = 0 then if s = 0 then 1 else a else 0
  dividend := fun n s => if n = 0 then 0 else if s = 0 then 1 else if n = 1 then 1 else 0

/-- The bond-plus-state-claim family satisfies all Problem 16.11 market hypotheses. -/
theorem twoStateBondArrow_unitBond (a : ℝ) :
    UnitBondMarket twoTerminalTree (twoStateBondArrow a) 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ Terminal twoTerminalTree 0
    simp [twoTerminalTree_terminal]
  · intro n s
    simp [twoStateBondArrow, twoTerminalTree_terminal]
  · intro n hn s
    have he : n = 0 := by simpa [twoTerminalTree_terminal] using hn
    simp [twoStateBondArrow, he]
  · intro s
    have hs := (twoTerminalTree_terminal s.val).mp s.property
    simp [twoStateBondArrow, hs]
  · intro n hn
    have he : n = 0 := by simpa [twoTerminalTree_terminal] using hn
    simp [twoStateBondArrow, he]

/-- Every portfolio has the displayed root cost and two terminal cash flows. -/
theorem twoStateBondArrow_transfer (a : ℝ) (y : Fin 3 → Fin 2 → ℝ) :
    transfer (twoStateBondArrow a) y = ![-y 0 0 - a * y 0 1, y 0 0 + y 0 1, y 0 0] := by
  funext n
  fin_cases n <;> simp [transfer, inherited, twoStateBondArrow, twoTerminalTree,
    Fin.sum_univ_two]
  ring

/-- For 0<a<1, (1,a,1−a) are positive prices annihilating the attainable transfers. -/
theorem twoStateBondArrow_pricing {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ![1, a, 1 - a] ∈ PricingVectors (transferSpace (twoStateBondArrow a)) := by
  refine ⟨?_, ?_⟩
  · intro n
    fin_cases n <;> simp <;> linarith
  · intro x hx
    obtain ⟨y, _, rfl⟩ := (mem_transferSpace _ _).mp hx
    rw [twoStateBondArrow_transfer]
    simp [dotProduct, Fin.sum_univ_succ]
    ring

/-- Keeping each initial holding through maturity respects all trading restrictions. -/
theorem twoStateBondArrow_constant_legitimate (a : ℝ) (v : Fin 2 → ℝ) :
    Legitimate (twoStateBondArrow a) (fun _ => v) := by
  intro n s hn
  have he : n ≠ 0 := hn
  simp [inherited, twoStateBondArrow, twoTerminalTree, he]

/-- Explicit portfolios replicate both root-financed terminal claims, proving completeness. -/
theorem twoStateBondArrow_complete {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    Module.finrank ℝ (transferSpace (twoStateBondArrow a)) = Fintype.card (Fin 3) - 1 := by
  apply lemma_16_10_sufficient (twoStateBondArrow_pricing ha hb) 0
  intro n hn
  fin_cases n
  · exact (hn rfl).elim
  · apply (mem_transferSpace _ _).mpr
    refine ⟨fun _ => ![0, 1], twoStateBondArrow_constant_legitimate a _, ?_⟩
    rw [twoStateBondArrow_transfer]
    funext m
    fin_cases m <;> simp [arrowTransfer]
  · apply (mem_transferSpace _ _).mpr
    refine ⟨fun _ => ![1, -1], twoStateBondArrow_constant_legitimate a _, ?_⟩
    rw [twoStateBondArrow_transfer]
    funext m
    fin_cases m <;> simp [arrowTransfer]
    ring

/-- A complete viable concrete market has exactly one full-support martingale distribution. -/
theorem twoStateBondArrow_unique_martingale {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃! μ, MartingaleDistribution twoTerminalTree (twoStateBondArrow a) μ :=
  (problem_16_11_completeness _ _ (twoStateBondArrow_unitBond a)
    (viable_of_pricing (twoStateBondArrow_pricing ha hb))).mp
      (twoStateBondArrow_complete ha hb)

/-- At price zero the first-state claim is an explicit arbitrage, so the market is not viable. -/
theorem twoStateBondArrow_zero_not_viable : ¬ Viable (twoStateBondArrow 0) := by
  intro hv
  have hno := noArbitrage_of_viable hv
  have hx : ![0, 1, 0] ∈ transferSpace (twoStateBondArrow 0) := by
    apply (mem_transferSpace _ _).mpr
    refine ⟨fun _ => ![0, 1], twoStateBondArrow_constant_legitimate 0 _, ?_⟩
    rw [twoStateBondArrow_transfer]
    norm_num
  have he := hno _ hx (by intro n; fin_cases n <;> norm_num)
  have h := congrFun he 1
  norm_num at h

open Classical in
/-- The two immediate successor cells at the root are exactly nodes one and two. -/
theorem twoTerminalTree_successor_sum (f : Fin 3 → ℝ) :
    (∑ q : ImmediateSuccessor twoTerminalTree 0, f q.val) = f 1 + f 2 := by
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun m => twoTerminalTree.predecessor m = some 0)) (by simp) f]
  simp [Finset.sum_filter, twoTerminalTree, Fin.sum_univ_succ]

open Classical in
/-- The conditional-mean equations hold with weights (a,1−a), including the zero-probability
boundary. -/
theorem twoStateBondArrow_martingale_equations (a : ℝ) :
    ∀ n, ¬ Terminal twoTerminalTree n → ∀ s,
      securityProcess twoTerminalTree (twoStateBondArrow a) s n =
        (∑ q : ImmediateSuccessor twoTerminalTree n,
          terminalSum twoTerminalTree (twoStateWeight a) q.val *
            securityProcess twoTerminalTree (twoStateBondArrow a) s q.val) /
          terminalSum twoTerminalTree (twoStateWeight a) n := by
  intro n hn s
  have he : n = 0 := by simpa [twoTerminalTree_terminal] using hn
  subst n
  have hroot : terminalSum twoTerminalTree (twoStateWeight a) 0 = 1 :=
    (terminalSum_at_root twoTerminalTree _).trans (twoStateWeight_total a)
  have h1 := (twoTerminalTree_terminal 1).mpr (by decide)
  have h2 := (twoTerminalTree_terminal 2).mpr (by decide)
  rw [twoTerminalTree_successor_sum (fun m => terminalSum twoTerminalTree (twoStateWeight a) m *
    securityProcess twoTerminalTree (twoStateBondArrow a) s m), hroot,
    terminalSum_at_terminal twoTerminalTree _ ⟨1, h1⟩,
    terminalSum_at_terminal twoTerminalTree _ ⟨2, h2⟩]
  fin_cases s <;> simp [securityProcess, twoTerminalTree_terminal, twoStateBondArrow,
    twoStateWeight]

open Classical in
/-- At a=0 the weights form a probability distribution but assign zero to the first possible
state. -/
theorem twoStateBondArrow_zero_probability :
    (∀ s : TerminalState twoTerminalTree, 0 ≤ twoStateWeight 0 s) ∧
      (∑ s : TerminalState twoTerminalTree, twoStateWeight 0 s) = 1 ∧
      twoStateWeight 0 ⟨1, (twoTerminalTree_terminal 1).mpr (by decide)⟩ = 0 := by
  refine ⟨?_, twoStateWeight_total 0, by norm_num [twoStateWeight]⟩
  intro s
  unfold twoStateWeight
  split_ifs <;> norm_num

/-- For an interior price the explicit weights are a full-support martingale distribution. -/
theorem twoStateBondArrow_distribution {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    MartingaleDistribution twoTerminalTree (twoStateBondArrow a) (twoStateWeight a) := by
  refine ⟨(twoStateWeight_martingale ha hb).1, twoStateWeight_total a, ?_⟩
  intro n hn s
  convert twoStateBondArrow_martingale_equations a n hn s using 1
  congr! 3

/-- The unique martingale probabilities are exactly the state claim's price and its complement. -/
theorem twoStateBondArrow_unique_exact {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (μ : TerminalState twoTerminalTree → ℝ) :
    MartingaleDistribution twoTerminalTree (twoStateBondArrow a) μ ↔ μ = twoStateWeight a := by
  constructor
  · intro hμ
    exact complete_martingaleDistribution_unique _ _ (twoStateBondArrow_unitBond a)
      (twoStateBondArrow_complete ha hb) hμ (twoStateBondArrow_distribution ha hb)
  · rintro rfl
    exact twoStateBondArrow_distribution ha hb

/-- The family, including its nonviable zero-price boundary, satisfies Assumption 16.5. -/
theorem twoStateBondArrow_bookSecurities (a : ℝ) :
    BookSecurities twoTerminalTree (twoStateBondArrow a) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [twoStateBondArrow]
  · intro n s hn
    change n = 0 at hn
    subst n
    exact ⟨1, root_mem_ancestry twoTerminalTree 1, by decide⟩
  · intro n s hn
    have hne : n ≠ 0 := by
      intro he
      simp [twoStateBondArrow, he] at hn
    exact ⟨0, ⟨root_mem_ancestry twoTerminalTree n, Ne.symm hne⟩, rfl⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Investment financed through the savings market

Kreps I, footnotes 11–12 on pp. 428, 430 and Problem 16.16, p. 436.
The firm borrows k/q savings units to buy investment k at date zero. At each
terminal node it repays k/q and pays its remaining output to shareholders.
No initial or terminal shareholder levy is imposed. Consumer portfolios are
transported from the equivalent unlevered formulation by adding b*k/q to savings
for an equity holding b; equity loses the investment cost k in present value.
The proof preserves arbitrary feasible alternatives, not only the optimum.
-/

namespace Kreps.TimeAndUncertainty

/-- Deduct each initial half-owner's share of investment for the equivalent unlevered budget. -/
noncomputable def capitalAdjustedEndowment (e : Fin 3 → ℝ) (k : ℝ) : Fin 3 → ℝ :=
  ![e 0 - k / 2, e 1, e 2]

/-- Output remaining after repayment of the firm's savings debt. -/
noncomputable def financedDividend (d : Fin 2 → ℝ) (k q : ℝ) : Fin 2 → ℝ :=
  fun j => d j - k / q

/-- Borrowing the investment and adjusting each shareholder's savings replicates the unlevered
consumption exactly. -/
theorem equityConsumption_financing (e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (k q Q a b : ℝ) (hq : q ≠ 0) :
    equityConsumption e (financedDividend d k q) q (Q - k) (a + b * (k / q)) b =
      equityConsumption (capitalAdjustedEndowment e k) d q Q a b := by
  funext n
  fin_cases n <;> simp [equityConsumption, capitalAdjustedEndowment, financedDividend]
  · field_simp
    ring
  · ring
  · ring

variable (e : Fin 2 → Fin 3 → ℝ) (d : Fin 2 → ℝ) (k q Q : ℝ)
  (x : Fin 2 → Fin 3 → ℝ) (saving equity : Fin 2 → ℝ)

/-- Conditional equilibrium with the firm financing investment by borrowing: savings clear
including the firm, equity supply is one, and goods include actual input and output. -/
structure FinancedEquityEquilibrium : Prop where
  feasible : ∀ h, EquityFeasible (e h) (financedDividend d k q) q Q (x h) (saving h) (equity h)
  optimal : ∀ h z a b, EquityFeasible (e h) (financedDividend d k q) q Q z a b →
    aliceBobUtility z ≤ aliceBobUtility (x h)
  goods_clearing : ∀ n, (∑ h, x h n) = (∑ h, e h n) + (![-k, d 0, d 1] : Fin 3 → ℝ) n
  savings_clearing : (∑ h, saving h) - k / q = 0
  equity_clearing : ∑ h, equity h = 1

/-- Transport full consumer optimality and market clearing to debt financing using the explicit
portfolio correspondence. -/
theorem financedEquityEquilibrium_of_exchange (e : Fin 2 → Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (k q Q : ℝ) (x : Fin 2 → Fin 3 → ℝ) (saving equity : Fin 2 → ℝ) (hq : q ≠ 0)
    (hE : EquityExchangeEquilibrium (fun h => capitalAdjustedEndowment (e h) k)
      d q Q x saving equity) :
    FinancedEquityEquilibrium e d k q (Q - k) x
      (fun h => saving h + equity h * (k / q)) equity := by
  refine ⟨?_, ?_, ?_, ?_, hE.equity_clearing⟩
  · intro h
    have hf := hE.feasible h
    change (∀ n, 0 ≤ x h n) ∧ x h ≤ _
    rw [equityConsumption_financing _ _ _ _ _ _ _ hq]
    exact hf
  · intro h z a b hz
    apply hE.optimal h z (a - b * (k / q)) b
    have he := equityConsumption_financing (e h) d k q Q (a - b * (k / q)) b hq
    rw [sub_add_cancel] at he
    change (∀ n, 0 ≤ z n) ∧ z ≤ _ at hz ⊢
    rw [he] at hz
    exact hz
  · intro n
    have hc := hE.goods_clearing n
    fin_cases n <;> simp [Fin.sum_univ_two, capitalAdjustedEndowment] at hc ⊢ <;> linarith
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, hE.savings_clearing, hE.equity_clearing]
    ring

/-- Debt proceeds pay the exact initial input; output repays debt and the remainder is paid as
dividends. -/
theorem financed_firm_clears_books (d : Fin 2 → ℝ) (k q : ℝ) (hq : q ≠ 0) :
    q * (k / q) = k ∧ ∀ j, d j - k / q - financedDividend d k q j = 0 := by
  constructor
  · exact mul_div_cancel₀ k hq
  · intro j
    simp [financedDividend]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Productive Alice–Bob equilibria with no shareholder levies

Kreps I, footnotes 11–12 on pp. 428, 430 and Problem 16.16, p. 436.
The requested endowments are (10.5,18,0) and (10.5,0,18). Unit investment
produces two in each terminal state; the alternative plan discards 0.01 only
in state one. The firm borrows its unit input and pays debt before dividends.

The unlevered calculations are intermediate certificates. FinancedEquity
transports all budgets, feasible alternatives and global utility maximization
to the actual financed equilibria. Savings clear including the firm's debt;
equity has supply one with initial half ownership. Exact rational prices and
portfolios are used throughout. Both equity prices and every net dividend are
strictly positive. These are equilibria conditional on the firm's announced plan,
as in the source; disposal is not claimed to maximize profit.
-/

namespace Kreps.TimeAndUncertainty

/-- The exact Problem 16.16 endowments: Alice (10.5,18,0), Bob (10.5,0,18). -/
noncomputable def productiveEndowment : Fin 2 → Fin 3 → ℝ :=
  ![![21 / 2, 18, 0], ![21 / 2, 0, 18]]

/-- Equivalent unlevered endowments after each initial half-owner contributes half of the unit
investment. -/
noncomputable def productiveAdjusted : Fin 2 → Fin 3 → ℝ :=
  fun h => capitalAdjustedEndowment (productiveEndowment h) 1

/-- The adjusted date-zero endowment is exactly ten for both consumers. -/
theorem productiveAdjusted_formula : productiveAdjusted = ![![10, 18, 0], ![10, 0, 18]] := by
  funext h n
  fin_cases h <;> fin_cases n <;>
    norm_num [productiveAdjusted, productiveEndowment, capitalAdjustedEndowment]

/-- Without disposal the two consumers consume (10,19,1) and (10,1,19). -/
noncomputable def productiveBaselineConsumption : Fin 2 → Fin 3 → ℝ :=
  ![![10, 19, 1], ![10, 1, 19]]

/-- Full consumer optimality and clearing in the equivalent unlevered no-disposal market. -/
theorem productive_baseline_exchange :
    EquityExchangeEquilibrium productiveAdjusted (fun _ => 2) (121 / 40) (121 / 20)
      productiveBaselineConsumption 0 (fun _ => 1 / 2) := by
  have he : ∀ h, equityConsumption (productiveAdjusted h) (fun _ => 2)
      (121 / 40) (121 / 20) 0 (1 / 2) = productiveBaselineConsumption h := by
    rw [productiveAdjusted_formula]
    intro h
    funext n
    fin_cases h <;> fin_cases n <;> norm_num [equityConsumption, productiveBaselineConsumption]
  have hx : ∀ h n, 0 ≤ productiveBaselineConsumption h n := by
    intro h n
    fin_cases h <;> fin_cases n <;> norm_num [productiveBaselineConsumption]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨hx h, (he h).symm.le⟩
  · intro h z a b hz
    rw [← he h]
    apply equityConsumption_optimal _ _ _ _ _ _ ?_ ?_ ?_ z a b hz
    · rw [he]
      exact hx h
    · rw [he]
      fin_cases h <;> norm_num [shiftedLogGradient, aliceBobWeights, productiveBaselineConsumption]
    · rw [he]
      fin_cases h <;> norm_num [shiftedLogGradient, aliceBobWeights, productiveBaselineConsumption]
  · rw [productiveAdjusted_formula]
    intro n
    fin_cases n <;> norm_num [Fin.sum_univ_two, productiveBaselineConsumption]
  · simp
  · norm_num [Fin.sum_univ_two]

/-- The literal no-disposal equilibrium with debt-financed investment, equity price 101/20 and
positive firm dividends. -/
theorem productive_baseline_equilibrium :
    FinancedEquityEquilibrium productiveEndowment (fun _ => 2) 1 (121 / 40) (101 / 20)
      productiveBaselineConsumption (fun _ => 20 / 121) (fun _ => 1 / 2) := by
  convert financedEquityEquilibrium_of_exchange productiveEndowment (fun _ => 2)
    1 (121 / 40) (121 / 20) productiveBaselineConsumption 0 (fun _ => 1 / 2)
    (by norm_num) productive_baseline_exchange using 1 <;> norm_num

/-- The firm discards 0.01 of its first-state output, leaving gross outputs (1.99,2). -/
noncomputable def productiveDestructionDividend : Fin 2 → ℝ := ![199 / 100, 2]

/-- Exact unlevered savings positions, before transporting the investment financing. -/
noncomputable def productiveDestructionSavings : Fin 2 → ℝ :=
  ![-57908451 / 16126, 57908451 / 16126]

/-- Exact equity positions; they sum to one and include a large short position for Bob. -/
noncomputable def productiveDestructionEquity : Fin 2 → ℝ :=
  ![116139455 / 64504, -116074951 / 64504]

/-- Exact consumption supported by the destructive plan, computed from portfolios and budgets. -/
noncomputable def productiveDestructionConsumption (h : Fin 2) : Fin 3 → ℝ :=
  equityConsumption (productiveAdjusted h) productiveDestructionDividend
    (4399 / 4398) (4388 / 2199) (productiveDestructionSavings h) (productiveDestructionEquity h)

/-- All six consumption coordinates are exact rational numbers. -/
theorem productiveDestructionConsumption_formula : productiveDestructionConsumption =
    ![![29323 / 2932, 17593 / 1760, 29323 / 2932],
      ![29317 / 2932, 87947 / 8800, 29317 / 2932]] := by
  funext h n
  fin_cases h <;> fin_cases n <;>
    norm_num [productiveDestructionConsumption, equityConsumption, productiveAdjusted_formula,
      productiveDestructionDividend, productiveDestructionSavings, productiveDestructionEquity]

/-- The unlevered destructive equilibrium, including global optimality over all feasible
portfolios. -/
theorem productive_destruction_exchange :
    EquityExchangeEquilibrium productiveAdjusted productiveDestructionDividend
      (4399 / 4398) (4388 / 2199) productiveDestructionConsumption
        productiveDestructionSavings productiveDestructionEquity := by
  have hx : ∀ h n, 0 ≤ productiveDestructionConsumption h n := by
    rw [productiveDestructionConsumption_formula]
    intro h n
    fin_cases h <;> fin_cases n <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨hx h, le_rfl⟩
  · intro h z a b hz
    apply equityConsumption_optimal _ _ _ _ _ _ (hx h) ?_ ?_ z a b hz
    · fin_cases h <;>
        norm_num [shiftedLogGradient, aliceBobWeights, equityConsumption,
          productiveAdjusted_formula, productiveDestructionDividend,
          productiveDestructionSavings, productiveDestructionEquity]
    · fin_cases h <;>
        norm_num [shiftedLogGradient, aliceBobWeights, equityConsumption,
          productiveAdjusted_formula, productiveDestructionDividend,
          productiveDestructionSavings, productiveDestructionEquity]
  · rw [productiveDestructionConsumption_formula, productiveAdjusted_formula]
    intro n
    fin_cases n <;> norm_num [Fin.sum_univ_two, productiveDestructionDividend]
  · norm_num [Fin.sum_univ_two, productiveDestructionSavings]
  · norm_num [Fin.sum_univ_two, productiveDestructionEquity]

/-- Actual household savings after the firm borrows to fund its investment. -/
noncomputable def productiveFinancedSavings : Fin 2 → ℝ :=
  fun h => productiveDestructionSavings h + productiveDestructionEquity h * (4398 / 4399)

/-- The literal destructive equilibrium with positive equity price 2189/2199 and no shareholder
levy. -/
theorem productive_destruction_equilibrium :
    FinancedEquityEquilibrium productiveEndowment productiveDestructionDividend
      1 (4399 / 4398) (2189 / 2199) productiveDestructionConsumption
        productiveFinancedSavings productiveDestructionEquity := by
  convert financedEquityEquilibrium_of_exchange productiveEndowment productiveDestructionDividend
    1 (4399 / 4398) (4388 / 2199) productiveDestructionConsumption productiveDestructionSavings
    productiveDestructionEquity (by norm_num) productive_destruction_exchange using 1 <;>
    norm_num [productiveFinancedSavings]
  rfl

/-- Both equilibria have strictly positive equity prices and strictly positive net dividends in
each state. -/
theorem productive_positive_equity_dividends :
    (0 : ℝ) < 101 / 20 ∧ (0 : ℝ) < 2189 / 2199 ∧
      (∀ j, 0 < financedDividend (fun _ => 2) 1 (121 / 40) j) ∧
      (∀ j, 0 < financedDividend productiveDestructionDividend 1 (4399 / 4398) j) := by
  norm_num [financedDividend, productiveDestructionDividend, Fin.forall_fin_two]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Welfare, production and later incentives without levies

Kreps I, Problem 16.16, p. 436, rewriting the example on pp. 427–430.
Both initial owners strictly prefer disposal despite lower equity value. The
literal productive technology and full private-ownership economy use the existing
Chapter 14 definitions; the complete-market benchmark is proved a Walrasian
equilibrium. Exact log tangent inequalities bound both utility gaps by 0.001.

The firm clears its books without initial or terminal shareholder levies. Bob's
short equity still carries ordinary delivery obligations. At fixed portfolios,
Alice prefers cancelling disposal and Bob then cannot fulfill his promises;
this counterfactual is not asserted to be another feasible equilibrium.
The general firms meta-proposition and Problem 16.15 remain separate obligations.
-/

namespace Kreps.TimeAndUncertainty

/-- The no-disposal equilibrium gives both consumers log(11)+log(40)/2. -/
theorem productive_baseline_utility (h : Fin 2) :
    aliceBobUtility (productiveBaselineConsumption h) = Real.log 11 + Real.log 40 / 2 := by
  rw [aliceBobUtility_formula]
  have hl : Real.log 40 = Real.log 20 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  fin_cases h <;> norm_num [productiveBaselineConsumption] <;> linarith

/-- Nine units at every contingency already improve strictly on the no-disposal outcome. -/
theorem productive_nine_improves (h : Fin 2) :
    aliceBobUtility (productiveBaselineConsumption h) < aliceBobUtility (fun _ => 9) := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 11 ^ 2 * 40)
    (by norm_num : (11 : ℝ) ^ 2 * 40 < 10 ^ 4)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hl
  rw [productive_baseline_utility, aliceBobUtility_formula]
  norm_num at hl ⊢
  linarith

/-- Every destructive-equilibrium consumption coordinate exceeds nine. -/
theorem productive_destruction_above_nine : ∀ h n, 9 < productiveDestructionConsumption h n := by
  rw [productiveDestructionConsumption_formula]
  intro h n
  fin_cases h <;> fin_cases n <;> norm_num

/-- Both initial shareholders strictly prefer the destructive-plan equilibrium. -/
theorem productive_destruction_unanimous (h : Fin 2) :
    aliceBobUtility (productiveBaselineConsumption h) <
      aliceBobUtility (productiveDestructionConsumption h) := by
  apply (productive_nine_improves h).trans
  exact shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
    (x := fun _ => 9) (y := productiveDestructionConsumption h)
    (fun _ => by norm_num) (fun n => (productive_destruction_above_nine h n).le)
    (productive_destruction_above_nine h 0)

/-- Both initial owners prefer the outcome with a strictly lower, still positive, equity price. -/
theorem productive_lower_equity_preferred :
    (2189 : ℝ) / 2199 < 101 / 20 ∧ ∀ h,
      aliceBobUtility (productiveBaselineConsumption h) <
        aliceBobUtility (productiveDestructionConsumption h) :=
  ⟨by norm_num, productive_destruction_unanimous⟩

/-- After trade Alice strictly prefers cancellation of disposal at fixed prices, debt and
portfolios. -/
theorem productive_alice_cancellation :
    aliceBobUtility (productiveDestructionConsumption 0) <
      aliceBobUtility (equityConsumption (productiveEndowment 0)
        (financedDividend (fun _ => 2) 1 (4399 / 4398)) (4399 / 4398) (2189 / 2199)
        (productiveFinancedSavings 0) (productiveDestructionEquity 0)) := by
  apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1) (j := 1)
  · intro n
    exact (by norm_num : (0 : ℝ) ≤ 9).trans (productive_destruction_above_nine 0 n).le
  · intro n
    rw [productiveDestructionConsumption_formula]
    fin_cases n <;>
      norm_num [equityConsumption, productiveEndowment, financedDividend,
        productiveFinancedSavings, productiveDestructionSavings, productiveDestructionEquity]
  · rw [productiveDestructionConsumption_formula]
    norm_num [equityConsumption, productiveEndowment, financedDividend,
      productiveFinancedSavings, productiveDestructionSavings, productiveDestructionEquity]

/-- At unchanged portfolios cancelling disposal leaves Bob unable to deliver his first-state
promises. -/
theorem productive_bob_cancellation_infeasible :
    equityConsumption (productiveEndowment 1) (financedDividend (fun _ => 2) 1 (4399 / 4398))
      (4399 / 4398) (2189 / 2199) (productiveFinancedSavings 1)
        (productiveDestructionEquity 1) 1 < 0 := by
  norm_num [equityConsumption, productiveEndowment, financedDividend,
    productiveFinancedSavings, productiveDestructionSavings, productiveDestructionEquity]

/-- The footnote's technology: invest at most one at date zero, obtain twice the investment in
each state, with free disposal. -/
def productiveTechnology : Set (Fin 3 → ℝ) :=
  {z | ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ z 0 ≤ -k ∧ z 1 ≤ 2 * k ∧ z 2 ≤ 2 * k}

/-- Both full-output and proposed destructive production plans belong to the literal technology. -/
theorem productive_plans_feasible :
    (![-1, 2, 2] : Fin 3 → ℝ) ∈ productiveTechnology ∧
      (![-1, 199 / 100, 2] : Fin 3 → ℝ) ∈ productiveTechnology := by
  constructor
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩

/-- At nonnegative prices with a nonnegative investment return, unit investment without disposal
maximizes profit globally. -/
theorem productive_profit_maximum (p : Fin 3 → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hret : p 0 ≤ 2 * p 1 + 2 * p 2) {z : Fin 3 → ℝ} (hz : z ∈ productiveTechnology) :
    p ⬝ᵥ z ≤ p ⬝ᵥ ![-1, 2, 2] := by
  obtain ⟨k, _, hk, h0, h1, h2⟩ := hz
  have h0' := mul_le_mul_of_nonneg_left h0 (hp 0)
  have h1' := mul_le_mul_of_nonneg_left h1 (hp 1)
  have h2' := mul_le_mul_of_nonneg_left h2 (hp 2)
  have hb := mul_le_mul_of_nonneg_right hk (show 0 ≤ -p 0 + 2 * p 1 + 2 * p 2 by linarith)
  simp [dotProduct, Fin.sum_univ_succ]
  nlinarith

/-- Positive first-state prices make the destructive plan strictly worse for discounted profit. -/
theorem productive_disposal_profit_loss (p : Fin 3 → ℝ) (hp : 0 < p 1) :
    p ⬝ᵥ (![-1, 199 / 100, 2] : Fin 3 → ℝ) < p ⬝ᵥ ![-1, 2, 2] := by
  simp [dotProduct, Fin.sum_univ_succ]
  linarith

/-- The full Chapter 14 private-ownership economy with literal endowments, half shares, log
utilities and productive technology. -/
noncomputable def productiveEconomy : GeneralEquilibrium.Economy (Fin 2) Unit 3 where
  consumption := fun _ => {x | ∀ n, 0 ≤ x n}
  utility := fun _ => aliceBobUtility
  endowment := productiveEndowment
  endowment_mem := by
    intro h n
    fin_cases h <;> fin_cases n <;> norm_num [productiveEndowment]
  production := fun _ => productiveTechnology
  production_nonempty := fun _ => ⟨_, productive_plans_feasible.1⟩
  share := fun _ _ => 1 / 2
  share_nonneg := by intros; norm_num
  share_sum := by intro f; norm_num [Fin.sum_univ_two]

/-- The all-markets-at-once benchmark is an actual Walrasian equilibrium: consumption ten each
and production (−1,2,2). -/
theorem productive_complete_equilibrium :
    GeneralEquilibrium.WalrasianEquilibrium productiveEconomy ![1, 1 / 2, 1 / 2]
      (fun _ _ => 10) (fun _ => ![-1, 2, 2]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h n
    norm_num
  · intro h
    fin_cases h <;> norm_num [GeneralEquilibrium.wealth, productiveEconomy,
      productiveEndowment, dotProduct, Fin.sum_univ_succ]
  · intro h y hy hb
    change (∀ n, 0 ≤ y n) at hy
    change aliceBobUtility y ≤ aliceBobUtility (fun _ => 10)
    apply shiftedLogUtility_optimal (fun n => (aliceBobWeights_positive n).le)
      (fun n => by linarith [hy n]) (fun _ => by norm_num)
    fin_cases h <;>
      norm_num [GeneralEquilibrium.wealth, productiveEconomy, productiveEndowment,
        dotProduct, Fin.sum_univ_succ] at hb <;>
      norm_num [shiftedLogGradient, aliceBobWeights, dotProduct, Fin.sum_univ_succ] <;> linarith
  · intro f
    exact productive_plans_feasible.1
  · intro f z hz
    apply productive_profit_maximum _ ?_ (by norm_num) hz
    intro n
    fin_cases n <;> norm_num
  · intro n
    fin_cases n <;> norm_num [productiveEconomy, productiveEndowment, Fin.sum_univ_two]

/-- Every destructive consumption coordinate is within one hundredth of the complete-market
benchmark. -/
theorem productive_consumption_close : ∀ h n,
    |productiveDestructionConsumption h n - 10| < 1 / 100 := by
  rw [productiveDestructionConsumption_formula]
  intro h n
  fin_cases h <;> fin_cases n <;> norm_num

/-- Alice has slightly higher utility than Bob in the destructive equilibrium. -/
theorem productive_alice_ahead :
    aliceBobUtility (productiveDestructionConsumption 1) <
      aliceBobUtility (productiveDestructionConsumption 0) := by
  apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1) (j := 0)
  · intro n
    exact (by norm_num : (0 : ℝ) ≤ 9).trans (productive_destruction_above_nine 1 n).le
  · rw [productiveDestructionConsumption_formula]
    intro n
    fin_cases n <;> norm_num
  · rw [productiveDestructionConsumption_formula]
    norm_num

/-- Identical no-disposal dividends cannot equalize either consumer's terminal consumption. -/
theorem productive_baseline_cannot_equalize (h : Fin 2) (a b : ℝ) :
    equityConsumption (productiveEndowment h) (financedDividend (fun _ => 2) 1 (121 / 40))
      (121 / 40) (101 / 20) a b 1 ≠
        equityConsumption (productiveEndowment h) (financedDividend (fun _ => 2) 1 (121 / 40))
          (121 / 40) (101 / 20) a b 2 := by
  fin_cases h <;> norm_num [equityConsumption, productiveEndowment, financedDividend]

/-- Distinct positive net dividends replicate every terminal transfer with savings and equity. -/
theorem productive_destructive_spanning : ∀ v : Fin 2 → ℝ, ∃ a b : ℝ, ∀ j,
    a + b * financedDividend productiveDestructionDividend 1 (4399 / 4398) j = v j := by
  intro v
  apply terminal_equity_replication _ ?_ v
  norm_num [financedDividend, productiveDestructionDividend]

/-- Each consumer's utility loss from the complete-market benchmark is strictly between zero and
one thousandth, by exact tangent bounds. -/
theorem productive_complete_utility_gap (h : Fin 2) :
    0 < aliceBobUtility (fun _ => 10) - aliceBobUtility (productiveDestructionConsumption h) ∧
      aliceBobUtility (fun _ => 10) - aliceBobUtility (productiveDestructionConsumption h) <
        1 / 1000 := by
  have hx : ∀ n, 0 < productiveDestructionConsumption h n + 1 := by
    intro n
    linarith [productive_destruction_above_nine h n]
  have hβ : ∀ n, 0 ≤ aliceBobWeights n := fun n => (aliceBobWeights_positive n).le
  have h1 := shiftedLogUtility_tangent hβ hx
    (fun _ => by norm_num : ∀ _ : Fin 3, 0 < (10 : ℝ) + 1)
  have h2 := shiftedLogUtility_tangent hβ
    (fun _ => by norm_num : ∀ _ : Fin 3, 0 < (10 : ℝ) + 1) hx
  have hneg : shiftedLogGradient aliceBobWeights 1 (fun _ => 10) ⬝ᵥ
      (productiveDestructionConsumption h - (fun _ => 10)) < 0 := by
    rw [productiveDestructionConsumption_formula]
    fin_cases h <;> norm_num [shiftedLogGradient, aliceBobWeights, dotProduct, Fin.sum_univ_succ]
  have hsmall : shiftedLogGradient aliceBobWeights 1 (productiveDestructionConsumption h) ⬝ᵥ
      ((fun _ => 10) - productiveDestructionConsumption h) < 1 / 1000 := by
    rw [productiveDestructionConsumption_formula]
    fin_cases h <;> norm_num [shiftedLogGradient, aliceBobWeights, dotProduct, Fin.sum_univ_succ]
  change aliceBobUtility (productiveDestructionConsumption h) - aliceBobUtility (fun _ => 10) ≤
    _ at h1
  change aliceBobUtility (fun _ => 10) - aliceBobUtility (productiveDestructionConsumption h) ≤
    _ at h2
  exact ⟨by linarith, h2.trans_lt hsmall⟩

/-- Firm borrowing pays the unit input exactly; gross output repays debt and pays the residual
dividend in each state. -/
theorem productive_financing_accounts :
    (121 : ℝ) / 40 * (40 / 121) = 1 ∧
      (4399 : ℝ) / 4398 * (4398 / 4399) = 1 ∧
      (∀ j, (2 : ℝ) - 40 / 121 - financedDividend (fun _ => 2) 1 (121 / 40) j = 0) ∧
      (∀ j, productiveDestructionDividend j - 4398 / 4399 -
        financedDividend productiveDestructionDividend 1 (4399 / 4398) j = 0) := by
  norm_num [financedDividend]

/-- At either equilibrium's savings price, every compatible nonnegative state-price vector makes
unit investment without disposal profit-maximizing. -/
theorem productive_profit_price_systems (p : Fin 3 → ℝ) (hp : ∀ n, 0 ≤ p n)
    (h0 : p 0 = 1) (hq : p 1 + p 2 = 121 / 40 ∨ p 1 + p 2 = 4399 / 4398) :
    ∀ z ∈ productiveTechnology, p ⬝ᵥ z ≤ p ⬝ᵥ ![-1, 2, 2] := by
  intro z hz
  apply productive_profit_maximum p hp ?_ hz
  rcases hq with hq | hq <;> linarith

/-- Exact actual savings portfolios and strictly positive residual dividends for the destructive
plan. -/
theorem productive_financed_values :
    productiveFinancedSavings = ![-23098899123 / 12897868, 23111794059 / 12897868] ∧
      financedDividend productiveDestructionDividend 1 (4399 / 4398) =
        ![435601 / 439900, 4400 / 4399] := by
  constructor
  · funext h
    fin_cases h <;>
      norm_num [productiveFinancedSavings, productiveDestructionSavings,
        productiveDestructionEquity]
  · funext j
    fin_cases j <;> norm_num [financedDividend, productiveDestructionDividend]

/-- Problem 16.16 (p. 436): both fully financed equilibria have positive equity prices and
dividends, while both initial owners prefer disposal. -/
theorem problem_16_16 :
    FinancedEquityEquilibrium productiveEndowment (fun _ => 2) 1 (121 / 40) (101 / 20)
      productiveBaselineConsumption (fun _ => 20 / 121) (fun _ => 1 / 2) ∧
    FinancedEquityEquilibrium productiveEndowment productiveDestructionDividend
      1 (4399 / 4398) (2189 / 2199) productiveDestructionConsumption
        productiveFinancedSavings productiveDestructionEquity ∧
    (0 : ℝ) < 101 / 20 ∧ (0 : ℝ) < 2189 / 2199 ∧
    (∀ j, 0 < financedDividend (fun _ => 2) 1 (121 / 40) j) ∧
    (∀ j, 0 < financedDividend productiveDestructionDividend 1 (4399 / 4398) j) ∧
    ∀ h, aliceBobUtility (productiveBaselineConsumption h) <
      aliceBobUtility (productiveDestructionConsumption h) :=
  ⟨productive_baseline_equilibrium, productive_destruction_equilibrium,
    productive_positive_equity_dividends.1, productive_positive_equity_dividends.2.1,
    productive_positive_equity_dividends.2.2.1, productive_positive_equity_dividends.2.2.2,
    productive_destruction_unanimous⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed whole-file copy of
Volume1/14_GeneralEquilibrium/GeneralEquilibrium/LogExchangeDemand.lean
at repository commit `da61bce18850eb36f97079feef283b1570dfd0da`.

# Logarithmic demands for the literal exchange exercises

Kreps I, Problem 14.2, p. 355. Logarithms are evaluated on the strictly positive
consumption domain. The elementary tangent inequalities adapt the four lemmas in
Chapter 15's `LogSupport.lean`, revision `6bc0e45b7758f02d56449ad9ebf6c6b8572b4ddd`.
The expenditure-share calculation agrees with Chapter 3's positive logarithmic
demand formula; here it is expressed in the ambient coordinates of `Economy`.
-/

namespace Kreps.TimeAndUncertainty.GeneralEquilibrium

variable {k : ℕ}

/-- The domain of the ordinary unshifted logarithmic utility in the exercise. -/
def positiveLogDomain (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ i, 0 < x i}

/-- A weighted sum of ordinary logarithms, restricted to `positiveLogDomain`. -/
noncomputable def logExchangeUtility (a x : Fin k → ℝ) : ℝ :=
  ∑ i, a i * Real.log (x i)

/-- A positive logarithm lies below its tangent line. -/
theorem logExchange_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- The logarithmic tangent bound is strict away from its contact point. -/
theorem logExchange_tangent_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    Real.log b - Real.log a < (b - a) / a := by
  have hdiv : b / a ≠ 1 := fun he => hne ((div_eq_one_iff_eq ha.ne').mp he)
  have hh := Real.log_lt_sub_one_of_pos (div_pos hb ha) hdiv
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- Weighted supporting inequalities prove global logarithmic optimality. -/
theorem logExchange_support {a x y : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    (hx : x ∈ positiveLogDomain k) (hy : y ∈ positiveLogDomain k)
    (hb : ∑ i, (a i / x i) * (y i - x i) ≤ 0) :
    logExchangeUtility a y ≤ logExchangeUtility a x := by
  have hh : ∑ i, a i * (Real.log (y i) - Real.log (x i)) ≤
      ∑ i, (a i / x i) * (y i - x i) := by
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (logExchange_tangent (hx i) (hy i)) (ha i).le using 1
    ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hh hb
  exact hh.trans hb |> sub_nonpos.mp

/-- The support is strict whenever a positive-weight coordinate differs. -/
theorem logExchange_support_strict {a x y : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    (hx : x ∈ positiveLogDomain k) (hy : y ∈ positiveLogDomain k)
    (hb : ∑ i, (a i / x i) * (y i - x i) ≤ 0) (hne : y ≠ x) :
    logExchangeUtility a y < logExchangeUtility a x := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ x j := Function.ne_iff.mp hne
  have hh : ∑ i, a i * (Real.log (y i) - Real.log (x i)) <
      ∑ i, (a i / x i) * (y i - x i) := by
    apply Finset.sum_lt_sum
    · intro i _
      convert mul_le_mul_of_nonneg_left (logExchange_tangent (hx i) (hy i)) (ha i).le using 1
      ring
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      convert mul_lt_mul_of_pos_left (logExchange_tangent_strict (hx j) (hy j) hj)
        (ha j) using 1
      ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hh hb
  exact sub_neg.mp (hh.trans_le hb)

/-- Raising any positive-weight good raises logarithmic utility. -/
theorem logExchange_desirable {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (j : Fin k) :
    StrictlyDesirableGood (positiveLogDomain k) (logExchangeUtility a) j := by
  intro y hy t ht
  refine ⟨?_, ?_⟩
  · intro i
    change 0 < y i + t * (Pi.single j (1 : ℝ) : Fin k → ℝ) i
    exact add_pos_of_pos_of_nonneg (hy i)
      (mul_nonneg ht.le (by by_cases hi : i = j <;> simp [hi]))
  · apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = j
      · subst i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (hy j) (le_add_of_nonneg_right ht.le)) (ha j).le
      · simp [hi]
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (hy j) (lt_add_of_pos_right _ ht)) (ha j)

/-- The normalized expenditure-share bundle. -/
noncomputable def logShareBundle (a p : Fin k → ℝ) (w : ℝ) : Fin k → ℝ :=
  fun i => a i * w / p i

/-- Positive weights, wealth and prices put the share bundle in the logarithmic domain. -/
theorem logShareBundle_positive {a p : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w) :
    logShareBundle a p w ∈ positiveLogDomain k :=
  fun i => div_pos (mul_pos (ha i) hw) (hp i)

/-- Each coordinate receives exactly its utility weight's share of wealth. -/
theorem logShareBundle_value {a p : Fin k → ℝ} {w : ℝ} (hp : ∀ i, 0 < p i) (i : Fin k) :
    p i * logShareBundle a p w i = a i * w := by
  exact mul_div_cancel₀ _ (hp i).ne'

/-- Weights summing to one make the share bundle exhaust wealth. -/
theorem logShareBundle_budget {a p : Fin k → ℝ} {w : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, a i = 1) : p ⬝ᵥ logShareBundle a p w = w := by
  simp only [dotProduct, logShareBundle_value hp, ← Finset.sum_mul, hs, one_mul]

/-- The gradient at the share bundle is price divided by wealth. -/
theorem logShareBundle_gradient {a p : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w) (i : Fin k) :
    a i / logShareBundle a p w i = p i / w := by
  dsimp [logShareBundle]
  field_simp [(ha i).ne', (hp i).ne', hw.ne']

/-- Any affordable positive bundle lies below the share bundle's supporting hyperplane. -/
theorem logShareBundle_support {a p y : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hb : p ⬝ᵥ y ≤ w) :
    ∑ i, (a i / logShareBundle a p w i) * (y i - logShareBundle a p w i) ≤ 0 := by
  simp only [logShareBundle_gradient ha hp hw]
  have he : (∑ i, (p i / w) * (y i - logShareBundle a p w i)) =
      (p ⬝ᵥ y - p ⬝ᵥ logShareBundle a p w) / w := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, logShareBundle_budget hp hs]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hw.le

/-- The share bundle maximizes utility over the complete positive budget. -/
theorem logShareBundle_optimal {a p y : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hy : y ∈ positiveLogDomain k) (hb : p ⬝ᵥ y ≤ w) :
    logExchangeUtility a y ≤ logExchangeUtility a (logShareBundle a p w) :=
  logExchange_support ha (logShareBundle_positive ha hp hw) hy
    (logShareBundle_support ha hp hw hs hb)

/-- Every global optimizer is the explicit share bundle; no first-order condition is assumed. -/
theorem logShareBundle_unique {a p x : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hx : x ∈ positiveLogDomain k) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y ∈ positiveLogDomain k, p ⬝ᵥ y ≤ w →
      logExchangeUtility a y ≤ logExchangeUtility a x) : x = logShareBundle a p w := by
  by_contra hn
  have hstrict := logExchange_support_strict ha (logShareBundle_positive ha hp hw) hx
    (logShareBundle_support ha hp hw hs hb) hn
  exact not_lt_of_ge
    (ho _ (logShareBundle_positive ha hp hw) (logShareBundle_budget hp hs).le) hstrict

end Kreps.TimeAndUncertainty.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The seven-contingency logarithmic exchange economy

Kreps I, Problem 16.9(a), pp. 434–435. The exact states, probabilities and
endowments give the displayed expenditure shares. The actual Chapter 14 economy
has strictly positive consumption, since ordinary logarithms are defined there.
Its equilibrium prices are derived to be positive and unique up to a common
positive scale; consumption is unique. The source's uniqueness claim therefore
requires a price normalization. No demand or clearing formula is assumed.

For the existing EPPPE model on the nonnegative orthant, sevenOrdinalUtility
provides the continuous product representation. Its log is exactly four times
source expected utility at positive bundles; every boundary bundle has utility
zero and every interior bundle has positive utility. Supporting inequalities cover
all nonnegative feasible alternatives without using Mathlib's log(0) convention
as economic utility. The positive-domain logarithmic theorem remains explicit.
-/

namespace Kreps.TimeAndUncertainty

open Kreps.TimeAndUncertainty.GeneralEquilibrium

/-- The normalized expenditure shares from the four equiprobable log-utility paths. -/
noncomputable def sevenShares : Fin 7 → ℝ :=
  ![1 / 3, 1 / 6, 1 / 6, 1 / 12, 1 / 12, 1 / 12, 1 / 12]

/-- The literal two consumers' seven contingent endowments in Problem 16.9. -/
def sevenEndowment : Fin 2 → Fin 7 → ℝ :=
  ![![1, 2, 6, 9, 9, 9, 9], ![1, 6, 2, 9, 9, 9, 9]]

/-- The Walrasian prices normalized to one at the initial contingency. -/
noncomputable def sevenPrices : Fin 7 → ℝ :=
  ![1, 1 / 8, 1 / 8, 1 / 36, 1 / 36, 1 / 36, 1 / 36]

/-- The unique Walrasian consumption vector for each consumer. -/
def sevenConsumption : Fin 7 → ℝ := ![1, 4, 4, 9, 9, 9, 9]

/-- One third of the book's expected log utility, used only on positive consumption. -/
noncomputable def sevenUtility : (Fin 7 → ℝ) → ℝ := logExchangeUtility sevenShares

/-- Every contingent good has strictly positive utility weight. -/
theorem sevenShares_positive : ∀ i, 0 < sevenShares i := by
  intro i
  fin_cases i <;> norm_num [sevenShares]

/-- The normalized expenditure shares sum to one. -/
theorem sevenShares_total : ∑ i, sevenShares i = 1 := by
  norm_num [sevenShares, Fin.sum_univ_succ]

/-- Every endowment coordinate is strictly positive. -/
theorem sevenEndowment_positive : ∀ h i, 0 < sevenEndowment h i := by
  intro h i
  fin_cases h <;> fin_cases i <;> norm_num [sevenEndowment]

/-- Every normalized equilibrium price is strictly positive. -/
theorem sevenPrices_positive : ∀ i, 0 < sevenPrices i := by
  intro i
  fin_cases i <;> norm_num [sevenPrices]

/-- Every equilibrium consumption coordinate lies in the true logarithmic domain. -/
theorem sevenConsumption_positive : ∀ i, 0 < sevenConsumption i := by
  intro i
  fin_cases i <;> norm_num [sevenConsumption]

/-- The literal exchange economy in the existing Chapter 14 model, with the strictly positive
domain required for ordinary logarithms. -/
noncomputable def sevenEconomy : Economy (Fin 2) Empty 7 where
  consumption := fun _ => positiveLogDomain 7
  utility := fun _ => sevenUtility
  endowment := sevenEndowment
  endowment_mem := sevenEndowment_positive
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- Each consumer has wealth three at the normalized equilibrium prices. -/
theorem sevenWealth_formula (h : Fin 2) :
    wealth sevenEconomy sevenPrices (fun f => nomatch f) h = 3 := by
  fin_cases h <;> norm_num [wealth, sevenEconomy, sevenEndowment, sevenPrices,
    dotProduct, Fin.sum_univ_succ]

/-- The proposed allocation is exactly the existing expenditure-share demand. -/
theorem sevenConsumption_share : sevenConsumption = logShareBundle sevenShares sevenPrices 3 := by
  funext i
  fin_cases i <;> norm_num [sevenConsumption, logShareBundle, sevenShares, sevenPrices]

/-- Problem 16.9(a), p. 434: the proposed price/allocation pair is an actual Walrasian
equilibrium. -/
theorem problem_16_9a_existence :
    WalrasianEquilibrium sevenEconomy sevenPrices (fun _ => sevenConsumption)
      (fun f => nomatch f) := by
  refine ⟨fun _ => sevenConsumption_positive, ?_, ?_, (fun f => nomatch f),
    (fun f => nomatch f), ?_⟩
  · intro h
    rw [sevenWealth_formula, sevenConsumption_share,
      logShareBundle_budget sevenPrices_positive sevenShares_total]
  · intro h y hy hb
    rw [sevenWealth_formula] at hb
    change logExchangeUtility sevenShares y ≤ logExchangeUtility sevenShares sevenConsumption
    rw [sevenConsumption_share]
    exact logShareBundle_optimal sevenShares_positive sevenPrices_positive (by norm_num)
      sevenShares_total hy hb
  · intro i
    fin_cases i <;> norm_num [sevenEconomy, sevenEndowment, sevenConsumption, Fin.sum_univ_two]

/-- Positive weighted logarithms are locally insatiable on their true domain. -/
theorem sevenUtility_lns : LocallyInsatiableOn (positiveLogDomain 7) sevenUtility := by
  intro x hx ε hε
  obtain ⟨hy, hu⟩ := logExchange_desirable sevenShares_positive 0 x hx (ε / 2) (half_pos hε)
  refine ⟨_, hy, ?_, hu⟩
  apply (dist_pi_lt_iff hε).mpr
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · simpa [hi] using hε

/-- Strict desirability derives positive prices in every equilibrium, without assuming them. -/
theorem seven_walras_prices_positive {p : Fin 7 → ℝ} {x : Fin 2 → Fin 7 → ℝ}
    (he : WalrasianEquilibrium sevenEconomy p x (fun f => nomatch f)) : ∀ i, 0 < p i := by
  intro i
  exact proposition_14_5_part1 (h := 0) he (logExchange_desirable sevenShares_positive i)

/-- Every equilibrium consumer chooses the existing unique logarithmic share bundle. -/
theorem seven_walras_demand {p : Fin 7 → ℝ} {x : Fin 2 → Fin 7 → ℝ}
    (he : WalrasianEquilibrium sevenEconomy p x (fun f => nomatch f)) (h : Fin 2) :
    x h = logShareBundle sevenShares p (p ⬝ᵥ sevenEndowment h) := by
  have hp := seven_walras_prices_positive he
  have hw : 0 < p ⬝ᵥ sevenEndowment h :=
    Finset.sum_pos (fun i _ => mul_pos (hp i) (sevenEndowment_positive h i)) Finset.univ_nonempty
  apply logShareBundle_unique sevenShares_positive hp hw sevenShares_total (he.consumption_mem h)
  · simpa [wealth, sevenEconomy] using he.budget h
  · intro y hy hb
    apply he.consumer_optimal h y hy
    simpa [wealth, sevenEconomy] using hb

/-- Exact clearing identifies each good's share of total wealth. -/
theorem seven_walras_aggregate {p : Fin 7 → ℝ} {x : Fin 2 → Fin 7 → ℝ}
    (he : WalrasianEquilibrium sevenEconomy p x (fun f => nomatch f)) (i : Fin 7) :
    p i * (sevenEndowment 0 i + sevenEndowment 1 i) =
      sevenShares i * (p ⬝ᵥ sevenEndowment 0 + p ⬝ᵥ sevenEndowment 1) := by
  have hp := seven_walras_prices_positive he
  have hc := positive_prices_exact_clearing he hp (fun _ => sevenUtility_lns) i
  simp only [Fin.sum_univ_two, Fintype.sum_empty, add_zero, sevenEconomy] at hc
  rw [← hc, mul_add, seven_walras_demand he 0, seven_walras_demand he 1,
    logShareBundle_value hp, logShareBundle_value hp, mul_add]

/-- The Walrasian allocation is unique and prices are unique up to their positive root
normalization. -/
theorem problem_16_9a_unique {p : Fin 7 → ℝ} {x : Fin 2 → Fin 7 → ℝ}
    (he : WalrasianEquilibrium sevenEconomy p x (fun f => nomatch f)) :
    p = p 0 • sevenPrices ∧ x = fun _ => sevenConsumption := by
  have hp := seven_walras_prices_positive he
  have hroot := seven_walras_aggregate he 0
  norm_num [sevenEndowment, sevenShares] at hroot
  have hprice : p = p 0 • sevenPrices := by
    funext i
    have hi := seven_walras_aggregate he i
    fin_cases i <;> norm_num [sevenEndowment, sevenShares, sevenPrices] at hi ⊢ <;> linarith
  refine ⟨hprice, ?_⟩
  funext h i
  rw [seven_walras_demand he h]
  have hw : p ⬝ᵥ sevenEndowment h = 3 * p 0 := by
    rw [hprice, smul_dotProduct]
    fin_cases h <;> norm_num [dotProduct, sevenPrices, sevenEndowment, Fin.sum_univ_succ]
    <;> ring
  rw [show (logShareBundle sevenShares p (p ⬝ᵥ sevenEndowment h)) i =
    sevenShares i * (p ⬝ᵥ sevenEndowment h) / p i from rfl, hw]
  rw [show p i = p 0 * sevenPrices i from congrFun hprice i]
  fin_cases i <;> norm_num [sevenShares, sevenPrices, sevenConsumption]
  all_goals field_simp [(hp 0).ne'] <;> ring

/-- Integer exponents obtained by multiplying the normalized log weights by twelve. -/
def sevenPowers : Fin 7 → ℕ := ![4, 2, 2, 1, 1, 1, 1]

/-- The continuous nonnegative-orthant ordinal extension: a product of positive integer powers. -/
noncomputable def sevenOrdinalUtility (x : Fin 7 → ℝ) : ℝ := ∏ i, x i ^ sevenPowers i

/-- Every factor has a positive integer exponent. -/
theorem sevenPowers_positive (i : Fin 7) : 0 < sevenPowers i := by
  fin_cases i <;> decide

/-- The ordinal utility is strictly positive at every positive bundle. -/
theorem sevenOrdinalUtility_positive {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i) :
    0 < sevenOrdinalUtility x :=
  Finset.prod_pos (fun i _ => pow_pos (hx i) _)

/-- Any zero consumption coordinate gives the boundary utility zero. -/
theorem sevenOrdinalUtility_zero {x : Fin 7 → ℝ} {i : Fin 7} (hx : x i = 0) :
    sevenOrdinalUtility x = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hx, (sevenPowers_positive i).ne']

/-- On the positive domain, the logarithm of the ordinal utility is twelve times the normalized
log utility. -/
theorem sevenOrdinalUtility_log {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (sevenOrdinalUtility x) = 12 * sevenUtility x := by
  rw [sevenOrdinalUtility, Real.log_prod (fun i _ => (pow_pos (hx i) _).ne')]
  simp only [Real.log_pow, sevenUtility, logExchangeUtility, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> norm_num [sevenPowers, sevenShares] <;> ring

/-- The log supporting inequality proves global ordinal optimality including all nonnegative
boundary alternatives. -/
theorem sevenOrdinalUtility_support {x y : Fin 7 → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 ≤ y i)
    (hb : ∑ i, (sevenShares i / x i) * (y i - x i) ≤ 0) :
    sevenOrdinalUtility y ≤ sevenOrdinalUtility x := by
  by_cases hyp : ∀ i, 0 < y i
  · apply (Real.log_le_log_iff (sevenOrdinalUtility_positive hyp)
      (sevenOrdinalUtility_positive hx)).mp
    rw [sevenOrdinalUtility_log hyp, sevenOrdinalUtility_log hx]
    exact mul_le_mul_of_nonneg_left (logExchange_support sevenShares_positive hx hyp hb)
      (by norm_num)
  · push Not at hyp
    obtain ⟨i, hi⟩ := hyp
    rw [sevenOrdinalUtility_zero (le_antisymm hi (hy i))]
    exact (sevenOrdinalUtility_positive hx).le

/-- The literal equal-probability sum over the four three-date state paths is three times the
normalized log utility. -/
theorem seven_expected_utility (x : Fin 7 → ℝ) :
    (Real.log (x 0) + Real.log (x 1) + Real.log (x 3)) / 4 +
      (Real.log (x 0) + Real.log (x 1) + Real.log (x 4)) / 4 +
      (Real.log (x 0) + Real.log (x 2) + Real.log (x 5)) / 4 +
      (Real.log (x 0) + Real.log (x 2) + Real.log (x 6)) / 4 = 3 * sevenUtility x := by
  simp [sevenUtility, logExchangeUtility, sevenShares, Fin.sum_univ_succ]
  ring

/-- The product and logarithmic utilities have exactly the same weak preferences on the
positive domain, preserving the book's expected-utility comparisons. -/
theorem sevenOrdinalUtility_order {x y : Fin 7 → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    sevenOrdinalUtility x ≤ sevenOrdinalUtility y ↔ sevenUtility x ≤ sevenUtility y := by
  rw [← Real.log_le_log_iff (sevenOrdinalUtility_positive hx) (sevenOrdinalUtility_positive hy),
    sevenOrdinalUtility_log hx, sevenOrdinalUtility_log hy]
  constructor <;> intro h <;> linarith

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal seven-node security market

Kreps I, Problem 16.9(b–d), pp. 434–435. Node order is root, first and second
date-one information cells, then states one through four at maturity. Both
securities trade before maturity and have exactly the printed dividend vectors.
All three quote systems satisfy the existing present-value identities and are
economically viable. The first is complete. In the last, distinct positive
pricing vectors prove incompleteness after the date-one quote rows coincide.
-/

namespace Kreps.TimeAndUncertainty

/-- The literal root, two date-one cells and four terminal states, indexed in that order. -/
def sevenPredecessor : Fin 7 → Option (Fin 7) :=
  ![none, some 0, some 0, some 1, some 1, some 2, some 2]

/-- The exact three-date event tree in Problem 16.9, with acyclicity verified. -/
def sevenTree : EventTree (Fin 7) where
  root := 0
  predecessor := sevenPredecessor
  date := ![0, 1, 1, 2, 2, 2, 2]
  root_predecessor := rfl
  root_unique := by
    intro n hn
    fin_cases n <;> norm_num [sevenPredecessor] at *
  earlier := by
    intro n p hn
    fin_cases n <;> fin_cases p <;> norm_num [sevenPredecessor] at *

/-- Every contingency has exactly the printed path of predecessor information cells. -/
theorem seven_ancestry (n : Fin 7) : ancestry sevenTree n =
    (![ [0], [1, 0], [2, 0], [3, 1, 0], [4, 1, 0], [5, 2, 0], [6, 2, 0] ] :
      Fin 7 → List (Fin 7)) n := by
  fin_cases n <;> simp [ancestry, sevenTree, sevenPredecessor]

/-- The two literal terminal payoff vectors (2,7,3,5) and (12,2,4,4). -/
def sevenDividends : Fin 7 → Fin 2 → ℝ :=
  ![![0, 0], ![0, 0], ![0, 0], ![2, 12], ![7, 2], ![3, 4], ![5, 4]]

/-- Both financial securities trade at each of the three preterminal contingencies and pay only
at maturity. -/
def sevenMarket (q : Fin 7 → Fin 2 → ℝ) : Securities (Fin 7) (Fin 2) where
  predecessor := sevenPredecessor
  trades := fun n _ => n.val < 3
  price := q
  dividend := sevenDividends

/-- The exact security quotes when all node state prices are one. -/
def sevenQuotesB : Fin 7 → Fin 2 → ℝ :=
  ![![17, 22], ![9, 14], ![8, 8], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

/-- The exact quotes when only the first terminal state price is halved; both date-one quote
rows coincide. -/
def sevenQuotesD : Fin 7 → Fin 2 → ℝ :=
  ![![16, 16], ![8, 8], ![8, 8], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

/-- The real-dividend quotes at unit spot prices, using the all-at-once commodity prices as
state prices. -/
noncomputable def sevenQuotesC : Fin 7 → Fin 2 → ℝ :=
  ![![17 / 36, 22 / 36], ![2, 28 / 9], ![16 / 9, 16 / 9],
    ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

/-- The literal state-price vector specified in part (d). -/
noncomputable def sevenStatePricesD : Fin 7 → ℝ := ![1, 1, 1, 1 / 2, 1, 1, 1]

/-- The existing present-value theorem certifies state prices for the literal market. -/
theorem seven_market_pricing (q : Fin 7 → Fin 2 → ℝ) (π : Fin 7 → ℝ)
    (hp : ∀ n, 0 < π n)
    (hquote : ∀ n s, n.val < 3 → q n s = presentValuePrice sevenTree (sevenMarket q) π n s) :
    π ∈ PricingVectors (transferSpace (sevenMarket q)) :=
  presentValue_pricing sevenTree (sevenMarket q) rfl hp hquote

/-- The part-(b) quotes are priced by the all-ones vector. -/
theorem seven_quotesB_pricing :
    (fun _ => (1 : ℝ)) ∈ PricingVectors (transferSpace (sevenMarket sevenQuotesB)) := by
  apply seven_market_pricing _ _ (fun _ => zero_lt_one)
  intro n s hn
  fin_cases n <;> fin_cases s <;>
    norm_num [sevenQuotesB, presentValuePrice, futureDividendValue, sevenMarket,
      sevenDividends, StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at *

/-- The real-dividend quotes are priced by the normalized contingent-commodity vector. -/
theorem seven_quotesC_pricing :
    sevenPrices ∈ PricingVectors (transferSpace (sevenMarket sevenQuotesC)) := by
  apply seven_market_pricing _ _ sevenPrices_positive
  intro n s hn
  fin_cases n <;> fin_cases s <;>
    norm_num [sevenQuotesC, sevenPrices, presentValuePrice, futureDividendValue, sevenMarket,
      sevenDividends, StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at *

/-- The part-(d) quotes are priced by its prescribed half-weight terminal vector. -/
theorem seven_quotesD_pricing :
    sevenStatePricesD ∈ PricingVectors (transferSpace (sevenMarket sevenQuotesD)) := by
  refine seven_market_pricing _ _ ?_ ?_
  · intro n
    fin_cases n <;> norm_num [sevenStatePricesD]
  · intro n s hn
    fin_cases n <;> fin_cases s <;>
      norm_num [sevenQuotesD, sevenStatePricesD, presentValuePrice, futureDividendValue,
        sevenMarket, sevenDividends, StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at *

/-- The two consumers' distinct positive supporting pricing vectors in the incomplete market. -/
noncomputable def sevenPersonalPricesD : Fin 2 → Fin 7 → ℝ :=
  ![![1, 5 / 4, 3 / 4, 5 / 8, 5 / 4, 3 / 4, 3 / 4],
    ![1, 3 / 4, 5 / 4, 3 / 8, 3 / 4, 5 / 4, 5 / 4]]

/-- Each consumer's supporting vector annihilates every legitimate transfer at the same security
quotes. -/
theorem seven_personalD_pricing (h : Fin 2) :
    sevenPersonalPricesD h ∈ PricingVectors (transferSpace (sevenMarket sevenQuotesD)) := by
  refine seven_market_pricing _ _ ?_ ?_
  · intro n
    fin_cases h <;> fin_cases n <;> norm_num [sevenPersonalPricesD]
  · intro n s hn
    fin_cases h <;> fin_cases n <;> fin_cases s <;>
      norm_num [sevenQuotesD, sevenPersonalPricesD, presentValuePrice, futureDividendValue,
        sevenMarket, sevenDividends, StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at *

/-- Two nonproportional positive pricing vectors prove that part (d) has incomplete markets. -/
theorem seven_quotesD_incomplete :
    Module.finrank ℝ (transferSpace (sevenMarket sevenQuotesD)) ≠ Fintype.card (Fin 7) - 1 := by
  intro hd
  have he := complete_pricing_proportional (seven_personalD_pricing 0) (seven_personalD_pricing 1)
    hd 0
  have hn := congrFun he 1
  norm_num [sevenPersonalPricesD] at hn

/-- The literal tree, trading dates and dividend vectors satisfy Assumption 16.5. -/
theorem seven_market_bookSecurities (q : Fin 7 → Fin 2 → ℝ) :
    BookSecurities sevenTree (sevenMarket q) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [sevenMarket, sevenDividends]
  · intro n s hn
    refine ⟨if n = 0 then 1 else if n = 1 then 3 else 5, ?_⟩
    fin_cases n <;>
      norm_num [sevenMarket, StrictDescendant, seven_ancestry] at *
  · intro n s hn
    have hne : n ≠ 0 := by
      rintro rfl
      fin_cases s <;> norm_num [sevenMarket, sevenDividends] at hn
    exact ⟨0, ⟨root_mem_ancestry sevenTree n, Ne.symm hne⟩, by norm_num [sevenMarket]⟩

/-- The six pricing equations force all state prices to be proportional, proving actual
transfer-space completeness in part (b). -/
theorem seven_quotesB_complete :
    Module.finrank ℝ (transferSpace (sevenMarket sevenQuotesB)) = Fintype.card (Fin 7) - 1 := by
  apply complete_of_pricing_proportional seven_quotesB_pricing 0
  intro σ hσ
  have hform (n : Fin 7) (s : Fin 2) (hn : n.val < 3) :
      σ n * sevenQuotesB n s = futureDividendValue sevenTree (sevenMarket sevenQuotesB) σ n s := by
    have hh := lemma_16_11a_formula sevenTree (sevenMarket sevenQuotesB) rfl hσ (s := s) hn
    change sevenQuotesB n s =
      futureDividendValue sevenTree (sevenMarket sevenQuotesB) σ n s / σ n at hh
    simpa only [mul_comm] using (eq_div_iff (hσ.1 n).ne').mp hh
  have h00 := hform 0 0 (by decide)
  have h01 := hform 0 1 (by decide)
  have h10 := hform 1 0 (by decide)
  have h11 := hform 1 1 (by decide)
  have h20 := hform 2 0 (by decide)
  have h21 := hform 2 1 (by decide)
  norm_num [sevenQuotesB, futureDividendValue, sevenMarket, sevenDividends,
    StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at h00 h01 h10 h11 h20 h21
  funext n
  change σ n = (σ 0 / 1) * 1
  simp only [div_one, mul_one]
  fin_cases n <;> norm_num <;> linarith only [h00, h01, h10, h11, h20, h21]

/-- All three quoted markets are economically viable under the chapter's original definition. -/
theorem seven_all_markets_viable :
    Viable (sevenMarket sevenQuotesB) ∧ Viable (sevenMarket sevenQuotesC) ∧
      Viable (sevenMarket sevenQuotesD) :=
  ⟨viable_of_pricing seven_quotesB_pricing, viable_of_pricing seven_quotesC_pricing,
    viable_of_pricing seven_quotesD_pricing⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exact financial and real-dividend equilibria for Problem 16.9

Kreps I, pp. 434–435. Parts (b), (c) and (d) have full certificates in the
existing EPPPE and RealEPPPE definitions. Every portfolio, contingency budget,
consumer optimum and market-clearing identity is proved. The two financial
systems have the source's prescribed state prices; part (c) values real dividends
at unit spot prices through the existing realDividendMarket bridge.

The incomplete-market case (d) uses distinct positive supporting pricing vectors
for the two consumers, not a complete-market allocation theorem. Its explicit
allocation differs from the unique Walrasian allocation. Optimality is global,
using the log supporting inequality and zero value of every legitimate transfer.
The ordinal utility representation covers the nonnegative boundary and the final
bridge proves optimality for the book's expected-log preferences on their true
positive domain. No fictitious economic interpretation of log(0) is used.
-/

namespace Kreps.TimeAndUncertainty

/-- Positive pricing vectors and exact marginal-value identities prove global consumer
optimality and full EPPPE from explicit clearing portfolios. -/
theorem seven_epppe_certificate (q : Fin 7 → Fin 2 → ℝ) (r : Fin 7 → ℝ)
    (x : Fin 2 → Fin 7 → ℝ) (y : Fin 2 → Fin 7 → Fin 2 → ℝ)
    (σ : Fin 2 → Fin 7 → ℝ) (hr : ∀ n, 0 ≤ r n) (hx : ∀ h n, 0 < x h n)
    (hy : ∀ h, Legitimate (sevenMarket q) (y h))
    (hb : ∀ h n, r n * x h n = r n * sevenEndowment h n + transfer (sevenMarket q) (y h) n)
    (hσ : ∀ h, σ h ∈ PricingVectors (transferSpace (sevenMarket q)))
    (hg : ∀ h n, sevenShares n / x h n = σ h n * r n / 3)
    (hc : ∀ n, ∑ h, x h n = ∑ h, sevenEndowment h n)
    (hs : ∀ n s, ∑ h, y h n s = 0) :
    EPPPE (sevenMarket q) (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun n _ => r n) (fun h n _ => x h n) y := by
  refine ⟨fun n _ => hr n, ?_, ?_, ?_, hs⟩
  · intro h
    refine ⟨hy h, fun n _ => (hx h n).le, ?_⟩
    intro n
    simpa [dotProduct] using (hb h n).le
  · intro h z v hv
    apply sevenOrdinalUtility_support (hx h) (fun n => hv.2.1 n ())
    have hval : ∑ n, σ h n * (r n * (z n () - x h n)) ≤ 0 := by
      calc
        _ ≤ ∑ n, σ h n * (transfer (sevenMarket q) v n - transfer (sevenMarket q) (y h) n) := by
          apply Finset.sum_le_sum
          intro n _
          apply mul_le_mul_of_nonneg_left _ ((hσ h).1 n).le
          have hz := hv.2.2 n
          simp only [dotProduct, Fintype.sum_unique] at hz
          rw [mul_sub]
          linarith [hb h n]
        _ = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          change σ h ⬝ᵥ transfer (sevenMarket q) v - σ h ⬝ᵥ transfer (sevenMarket q) (y h) = 0
          rw [(hσ h).2 _ ((mem_transferSpace _ _).mpr ⟨v, hv.1, rfl⟩),
            (hσ h).2 _ ((mem_transferSpace _ _).mpr ⟨y h, hy h, rfl⟩), sub_self]
    have he : (∑ n, (sevenShares n / x h n) * (z n () - x h n)) =
        (∑ n, σ h n * (r n * (z n () - x h n))) / 3 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n _
      rw [hg]
      ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg hval (by norm_num)
  · intro n _
    exact (hc n).le

/-- The exact root portfolios financing the Walrasian allocation in part (b), closed at date
one. -/
noncomputable def sevenHoldingsB : Fin 2 → Fin 7 → Fin 2 → ℝ :=
  fun h n s => if h = 0 then if n = 0 then (![-11 / 80, 17 / 160] : Fin 2 → ℝ) s else 0
    else if n = 0 then (![11 / 80, -17 / 160] : Fin 2 → ℝ) s else 0

/-- The real-dividend portfolios, scaled to unit commodity spot prices. -/
noncomputable def sevenHoldingsC : Fin 2 → Fin 7 → Fin 2 → ℝ :=
  fun h n s => 36 * sevenHoldingsB h n s

/-- Exact spot prices for the incomplete-market equilibrium in part (d). -/
noncomputable def sevenSpotsD : Fin 7 → ℝ :=
  ![1, 2 / 15, 2 / 15, 8 / 135, 4 / 135, 4 / 135, 4 / 135]

/-- The explicit different consumption allocation for the two consumers in part (d). -/
noncomputable def sevenConsumptionD : Fin 2 → Fin 7 → ℝ :=
  ![![1, 3, 5, 27 / 4, 27 / 4, 45 / 4, 45 / 4],
    ![1, 5, 3, 45 / 4, 45 / 4, 27 / 4, 27 / 4]]

/-- The clearing portfolios in part (d): no root trade, date-one positions carried through
maturity. -/
noncomputable def sevenHoldingsD : Fin 2 → Fin 7 → Fin 2 → ℝ :=
  fun h n s =>
    (if h = 0 then 1 else -1) *
      (![![0, 0], ![-1 / 150, -1 / 100], ![0, 1 / 60], ![-1 / 150, -1 / 100],
        ![-1 / 150, -1 / 100], ![0, 1 / 60], ![0, 1 / 60]] : Fin 7 → Fin 2 → ℝ) n s

/-- Problem 16.9(b), pp. 434–435: a full financial EPPPE at all-ones state prices, with explicit
trading plans. -/
theorem problem_16_9b :
    EPPPE (sevenMarket sevenQuotesB) (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun n _ => sevenPrices n)
      (fun _ n _ => sevenConsumption n) sevenHoldingsB := by
  apply seven_epppe_certificate sevenQuotesB sevenPrices (fun _ => sevenConsumption)
    sevenHoldingsB (fun _ _ => 1)
  · exact fun n => (sevenPrices_positive n).le
  · exact fun _ => sevenConsumption_positive
  · intro h n s hn
    fin_cases h <;> fin_cases n <;> fin_cases s <;>
      norm_num [sevenMarket, sevenHoldingsB, inherited, sevenPredecessor] at *
  · intro h n
    fin_cases h <;> fin_cases n <;>
      norm_num [transfer, inherited, sevenMarket, sevenQuotesB, sevenHoldingsB,
        sevenPredecessor, sevenDividends, sevenPrices, sevenConsumption, sevenEndowment,
        Fin.sum_univ_two]
  · exact fun _ => seven_quotesB_pricing
  · intro h n
    fin_cases n <;> norm_num [sevenShares, sevenPrices, sevenConsumption]
  · intro n
    fin_cases n <;> norm_num [sevenEndowment, sevenConsumption, Fin.sum_univ_two]
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [sevenHoldingsB, Fin.sum_univ_two]

/-- The unit-spot financial budget certificate used for the real-dividend equilibrium. -/
theorem seven_real_financial_equilibrium :
    EPPPE (sevenMarket sevenQuotesC) (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun _ _ => 1)
      (fun _ n _ => sevenConsumption n) sevenHoldingsC := by
  apply seven_epppe_certificate sevenQuotesC (fun _ => 1) (fun _ => sevenConsumption)
    sevenHoldingsC (fun _ => sevenPrices)
  · exact fun _ => zero_le_one
  · exact fun _ => sevenConsumption_positive
  · intro h n s hn
    fin_cases h <;> fin_cases n <;> fin_cases s <;>
      norm_num [sevenMarket, sevenHoldingsC, sevenHoldingsB, inherited, sevenPredecessor] at *
  · intro h n
    fin_cases h <;> fin_cases n <;>
      norm_num [transfer, inherited, sevenMarket, sevenQuotesC, sevenHoldingsC, sevenHoldingsB,
        sevenPredecessor, sevenDividends, sevenConsumption, sevenEndowment, Fin.sum_univ_two]
  · exact fun _ => seven_quotesC_pricing
  · intro h n
    fin_cases n <;> norm_num [sevenShares, sevenPrices, sevenConsumption]
  · intro n
    fin_cases n <;> norm_num [sevenEndowment, sevenConsumption, Fin.sum_univ_two]
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [sevenHoldingsC, sevenHoldingsB, Fin.sum_univ_two]

/-- Problem 16.9(d), p. 435: the specified state-price vector has an explicit incomplete-market
EPPPE with a different allocation. -/
theorem problem_16_9d :
    EPPPE (sevenMarket sevenQuotesD) (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun n _ => sevenSpotsD n)
      (fun h n _ => sevenConsumptionD h n) sevenHoldingsD := by
  apply seven_epppe_certificate sevenQuotesD sevenSpotsD sevenConsumptionD
    sevenHoldingsD sevenPersonalPricesD
  · intro n
    fin_cases n <;> norm_num [sevenSpotsD]
  · intro h n
    fin_cases h <;> fin_cases n <;> norm_num [sevenConsumptionD]
  · intro h n s hn
    fin_cases h <;> fin_cases n <;> fin_cases s <;>
      norm_num [sevenMarket, sevenHoldingsD, inherited, sevenPredecessor] at *
  · intro h n
    fin_cases h <;> fin_cases n <;>
      norm_num [transfer, inherited, sevenMarket, sevenQuotesD, sevenHoldingsD,
        sevenPredecessor, sevenDividends, sevenSpotsD, sevenConsumptionD, sevenEndowment,
        Fin.sum_univ_two]
  · exact seven_personalD_pricing
  · intro h n
    fin_cases h <;> fin_cases n <;>
      norm_num [sevenShares, sevenPersonalPricesD, sevenSpotsD, sevenConsumptionD]
  · intro n
    fin_cases n <;> norm_num [sevenEndowment, sevenConsumptionD, Fin.sum_univ_two]
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [sevenHoldingsD, Fin.sum_univ_two]

/-- Problem 16.9(c), p. 435: the Walrasian allocation is an equilibrium for real dividends in
the existing RealEPPPE model. -/
theorem problem_16_9c :
    RealEPPPE (sevenMarket sevenQuotesC) ()
      (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun _ _ => 1)
      (fun _ n _ => sevenConsumption n) sevenHoldingsC :=
  (realEPPPE_iff _ _ _ _ _ _ _).mpr ⟨fun _ => rfl, seven_real_financial_equilibrium⟩

/-- The incomplete-market equilibrium allocation differs from the unique Walrasian allocation. -/
theorem seven_different_allocation : sevenConsumptionD 0 ≠ sevenConsumption := by
  intro he
  have h := congrFun he 1
  norm_num [sevenConsumptionD, sevenConsumption] at h

/-- The full-orthant EPPPE certificate also maximizes the book's expected-log preferences over
every strictly positive feasible alternative. -/
theorem seven_epppe_log_optimal {S : Type*} [Fintype S] (A : Securities (Fin 7) S)
    {r : Fin 7 → Unit → ℝ} {x : Fin 2 → Fin 7 → Unit → ℝ}
    {y : Fin 2 → Fin 7 → S → ℝ}
    (he : EPPPE A (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) r x y)
    (hx : ∀ h n, 0 < x h n ()) (h : Fin 2) (z : Fin 7 → Unit → ℝ) (v : Fin 7 → S → ℝ)
    (hz : FeasiblePlan A r (fun n _ => sevenEndowment h n) z v)
    (hzp : ∀ n, 0 < z n ()) :
    sevenUtility (fun n => z n ()) ≤ sevenUtility (fun n => x h n ()) :=
  (sevenOrdinalUtility_order hzp (hx h)).mp (he.optimal h z v hz)

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Polynomial zero sets under independent real draws

Kreps I, Problem 16.8, pp. 433–434. The book permits assuming generic rank;
this module proves its probability foundation. A nonzero polynomial is nonzero
almost surely under a finite product of sigma-finite real laws with null singletons.
Induction uses finite univariate roots, a nonzero coefficient polynomial, Fubini,
and the measure-preserving split of a finite product. Reindexing handles arbitrary
finite labels. Coordinate scaling supplies the real-dividend specialization.
No density, genericity, rank conclusion or additional axiom is assumed.
-/

namespace Kreps.TimeAndUncertainty

open MeasureTheory MeasureTheory.Measure

/-- A nonzero real polynomial vanishes only on a null set for any measure with null singletons. -/
theorem polynomial_ae_ne_zero (μ : Measure ℝ) [NullSingletonClass μ]
    (p : Polynomial ℝ) (hp : p ≠ 0) : ∀ᵐ x ∂μ, p.eval x ≠ 0 := by
  exact (Polynomial.finite_setOfPred_isRoot hp).countable.ae_notMem μ

/-- Induction in the number of variables proves almost-sure nonvanishing under independent
sigma-finite laws with null singletons. -/
theorem mvPolynomial_fin_ae_ne_zero (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, MvPolynomial.eval x p ≠ 0 := by
  induction n with
  | zero =>
    apply Filter.Eventually.of_forall
    intro x hx
    have he : p = MvPolynomial.C ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)) p) := by
      exact ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm_apply_apply p).symm
    apply hp
    rw [he] at hx ⊢
    simpa using hx
  | succ n ih =>
    obtain ⟨j, hj⟩ := MvPolynomial.nonempty_support_finSuccEquiv hp
    have hc : ((MvPolynomial.finSuccEquiv ℝ n) p).coeff j ≠ 0 :=
      Polynomial.mem_support_iff.mp hj
    have hrest := ih (fun i => μ i.succ) _ hc
    have hiter : ∀ᵐ y ∂Measure.pi (fun i : Fin n => μ i.succ),
        ∀ᵐ z ∂μ 0, MvPolynomial.eval (Fin.cons z y) p ≠ 0 := by
      filter_upwards [hrest] with y hy
      have hmap : Polynomial.map (MvPolynomial.eval y)
          ((MvPolynomial.finSuccEquiv ℝ n) p) ≠ 0 := by
        intro hz
        apply hy
        have := congrArg (fun q : Polynomial ℝ => q.coeff j) hz
        simpa using this
      simpa only [MvPolynomial.eval_eq_eval_mv_eval'] using
        polynomial_ae_ne_zero (μ 0) _ hmap
    have hm : MeasurableSet {w : ℝ × (Fin n → ℝ) |
        MvPolynomial.eval (Fin.cons w.1 w.2) p ≠ 0} := by
      apply MeasurableSet.compl
      apply measurableSet_eq_fun _ measurable_const
      apply p.continuous_eval.measurable.comp
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    have hprod := (ae_prod_iff_ae_ae hm).mpr ((ae_ae_comm hm).mpr hiter)
    have hpres := measurePreserving_piFinSuccAbove μ 0
    have hback := hpres.quasiMeasurePreserving.ae hprod
    simpa [MeasurableEquiv.piFinSuccAbove] using hback

/-- The polynomial null-set theorem for an arbitrary finite coordinate type, via measure-
preserving reindexing. -/
theorem mvPolynomial_ae_ne_zero {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, MvPolynomial.eval x p ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  have hr : MvPolynomial.rename e p ≠ 0 := by
    exact fun h => hp ((MvPolynomial.renameEquiv ℝ e).injective (by simpa using h))
  have h := mvPolynomial_fin_ae_ne_zero _ (fun j => μ (e.symm j)) _ hr
  have ht := (measurePreserving_piCongrLeft μ e.symm).symm.quasiMeasurePreserving.ae h
  simpa [MvPolynomial.eval_rename, Function.comp_def, MeasurableEquiv.piCongrLeft] using ht

/-- Independent nonzero coordinate scaling preserves every property valid for all finite laws
with null singletons; neither identical laws nor densities are required. -/
theorem scaled_draws_ae {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (a : ι → ℝ) (ha : ∀ i, a i ≠ 0) {P : (ι → ℝ) → Prop}
    (hP : ∀ ν : ι → Measure ℝ, (∀ i, IsFiniteMeasure (ν i)) →
      (∀ i, NullSingletonClass (ν i)) → ∀ᵐ d ∂Measure.pi ν, P d) :
    ∀ᵐ d ∂Measure.pi μ, P (fun i => a i * d i) := by
  let ν := fun i => (μ i).map (fun z => a i * z)
  have hfinite (i : ι) : IsFiniteMeasure (ν i) := Measure.isFiniteMeasure_map _ _
  have hnull (i : ι) : NullSingletonClass (ν i) := by
    constructor
    intro z
    rw [show ν i = (μ i).map (fun x => a i * x) from rfl,
      Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
    apply measure_mono_null (t := {z / a i}) _ (measure_singleton _)
    intro x hx
    change x = z / a i
    change a i * x = z at hx
    exact (eq_div_iff (ha i)).mpr (by simpa only [mul_comm] using hx)
  have h := hP ν hfinite hnull
  rw [← pi_map_pi (fun i => (show Measurable (fun z : ℝ => a i * z) by
    fun_prop).aemeasurable)] at h
  exact ae_of_ae_map (measurable_pi_iff.mpr
    (fun i => measurable_const.mul (measurable_pi_apply i))).aemeasurable h

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Generic full rank of block-sum matrices

Kreps I, Problem 16.8, pp. 433–434. Matrix entries are independently drawn;
columns are grouped in nonempty disjoint fibers. Each minor determinant is a
nonzero polynomial: assign one entry in each selected fiber to obtain the identity.
The polynomial null-set theorem and a countable intersection prove simultaneously
that every square minor has full Mathlib rank. The selected-fiber theorem also
allows an unused outside block, needed for subtrees that omit some terminal states.
-/

namespace Kreps.TimeAndUncertainty

open MeasureTheory MeasureTheory.Measure

open Classical in
/-- The determinant polynomial of a selected minor after summing original matrix columns in
prescribed blocks. -/
noncomputable def blockMinorPolynomial {M N K J : Type*}
    [Fintype N] [Fintype J] [DecidableEq J] (b : N → K) (r : J → M) (c : J → K) :
    MvPolynomial (M × N) ℝ :=
  Matrix.det (fun i j => ∑ k : N, if b k = c j then MvPolynomial.X (r i, k) else 0)

open Classical in
/-- Evaluating the determinant polynomial gives exactly the selected block-sum minor. -/
theorem blockMinorPolynomial_eval {M N K J : Type*} [Fintype N] [Fintype J] [DecidableEq J]
    (b : N → K) (r : J → M) (c : J → K) (x : M × N → ℝ) :
    MvPolynomial.eval x (blockMinorPolynomial b r c) =
      Matrix.det (fun i j => ∑ k : N, if b k = c j then x (r i, k) else 0) := by
  refine ((MvPolynomial.eval x).map_det
    (fun i j => ∑ k : N, if b k = c j then MvPolynomial.X (r i, k) else 0)).trans ?_
  apply congrArg Matrix.det
  ext i j
  change MvPolynomial.eval x (∑ k : N,
    if b k = c j then MvPolynomial.X (r i, k) else 0) = _
  rw [_root_.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

open Classical in
/-- One representative from each selected nonempty block yields an explicit identity-matrix
evaluation, proving the determinant polynomial is nonzero. -/
theorem blockMinorPolynomial_ne_zero {M N K J : Type*} [Fintype N] [Fintype J] [DecidableEq J]
    (b : N → K) (r : J → M) (hr : Function.Injective r)
    (c : J → K) (hc : Function.Injective c)
    (hb : ∀ j, ∃ k, b k = c j) : blockMinorPolynomial b r c ≠ 0 := by
  choose q hq using hb
  let x : M × N → ℝ := fun w =>
    if h : ∃ i, r i = w.1 then if w.2 = q h.choose then 1 else 0 else 0
  have hx (i : J) (k : N) : x (r i, k) = if k = q i then 1 else 0 := by
    have hi : ∃ j, r j = r i := ⟨i, rfl⟩
    have he : hi.choose = i := hr hi.choose_spec
    simp [x, hi, he]
  have hm : (fun i j => ∑ k : N, if b k = c j then x (r i, k) else 0) =
      (1 : Matrix J J ℝ) := by
    ext i j
    rw [Finset.sum_eq_single (q i)]
    · simp [hx, hq, hc.eq_iff, Matrix.one_apply]
    · intro k _ hk
      simp [hx, hk]
    · simp
  intro hp
  have hz := congrArg (MvPolynomial.eval x) hp
  rw [blockMinorPolynomial_eval, hm, Matrix.det_one, map_zero] at hz
  exact one_ne_zero hz

open Classical in
/-- Every specified block-sum minor has nonzero determinant almost surely under independent laws
with null singletons. -/
theorem block_minor_ae_nonsingular {M N K J : Type*}
    [Fintype M] [Fintype N] [Fintype J] [DecidableEq J]
    (μ : M × N → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)]
    (b : N → K) (r : J → M) (hr : Function.Injective r)
    (c : J → K) (hc : Function.Injective c) (hb : ∀ j, ∃ k, b k = c j) :
    ∀ᵐ x ∂Measure.pi μ,
      Matrix.det (fun i j => ∑ k : N, if b k = c j then x (r i, k) else 0) ≠ 0 := by
  simpa only [blockMinorPolynomial_eval] using
    mvPolynomial_ae_ne_zero μ _ (blockMinorPolynomial_ne_zero b r hr c hc hb)

open Classical in
/-- Problem 16.8 mathematical fact, pp. 433–434: all square submatrices have full Mathlib matrix
rank simultaneously almost surely, including arbitrary finite labels and nonempty blocks. -/
theorem block_minors_ae_full_rank {M N K : Type*}
    [Fintype M] [Fintype N] [Finite K]
    (μ : M × N → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] (b : N → K) (hb : Function.Surjective b) :
    ∀ᵐ x ∂Measure.pi μ, ∀ j : ℕ, ∀ r : Fin j ↪ M, ∀ c : Fin j ↪ K,
      Matrix.rank (fun i l => ∑ k : N, if b k = c l then x (r i, k) else 0) = j := by
  classical
  let := Fintype.ofFinite K
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro c
  filter_upwards [block_minor_ae_nonsingular μ b r r.injective c c.injective
    (fun l => hb (c l))] with x hx
  simpa using Matrix.rank_of_det_ne_zero hx

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Local rank and dynamic completeness for terminal dividends

Kreps I, Problem 16.8, p. 434. Securities trade at every nonterminal node and
pay only at maturity. Unweighted subtree sums give viable quotes at unit state
prices. Nonsingular selected successor matrices force equal pricing weights
between every parent and child. Tree induction and the existing annihilator
criterion prove full dynamic completeness, even with fewer securities than
terminal states. The security restrictions and the necessary count bound from
Proposition 16.13 are checked against the existing definitions.
-/

namespace Kreps.TimeAndUncertainty

open Matrix

open Classical in
/-- All securities trade before maturity, pay the given terminal dividends, and have quotes
equal to unweighted sums of descendant terminal dividends. -/
noncomputable def terminalDividendMarket {N S : Type*} [Fintype N]
    (T : EventTree N) (d : S × TerminalState T → ℝ) : Securities N S where
  predecessor := T.predecessor
  trades n _ := ¬ Terminal T n
  dividend n s := if h : Terminal T n then d (s, ⟨n, h⟩) else 0
  price n s := if Terminal T n then 0 else terminalSum T (fun t => d (s, t)) n

/-- The all-ones vector prices every legitimate transfer of the constructed market. -/
theorem terminalDividendMarket_pricing {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (d : S × TerminalState T → ℝ) :
    (fun _ => (1 : ℝ)) ∈ PricingVectors (transferSpace (terminalDividendMarket T d)) := by
  classical
  apply presentValue_pricing T _ rfl (fun _ => zero_lt_one)
  intro n s hn
  change ¬ Terminal T n at hn
  rw [presentValuePrice, futureDividendValue_terminal T _
    (fun m hm s => by simp [terminalDividendMarket, hm]) _ hn s]
  simp only [terminalDividendMarket, ite_eq_right hn, one_mul, div_one]
  congr 1
  funext t
  simp [t.property]

/-- Every pricing vector equates each quoted subtree value to its state-price-weighted terminal
dividends. -/
theorem terminalDividendMarket_weighted_value {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (d : S × TerminalState T → ℝ) {σ : N → ℝ}
    (hσ : σ ∈ PricingVectors (transferSpace (terminalDividendMarket T d))) (n : N) (s : S) :
    σ n * terminalSum T (fun t => d (s, t)) n =
      terminalSum T (fun t => σ t.val * d (s, t)) n := by
  classical
  by_cases hn : Terminal T n
  · rw [terminalSum_at_terminal T _ ⟨n, hn⟩, terminalSum_at_terminal T _ ⟨n, hn⟩]
  · have he := lemma_16_11a_formula T (terminalDividendMarket T d) rfl hσ
      (s := s) hn
    rw [presentValuePrice, futureDividendValue_terminal T _
      (fun m hm s => by simp [terminalDividendMarket, hm]) _ hn s] at he
    have he' := (eq_div_iff (hσ.1 n).ne').mp he
    have hd (t : TerminalState T) : (terminalDividendMarket T d).dividend t.val s =
        d (s, t) := by simp [terminalDividendMarket, t.property]
    simp only [hd] at he'
    simpa only [terminalDividendMarket, ite_eq_right hn, mul_comm] using he'

open Classical in
/-- Nonsingular selected successor-payoff matrices force all pricing vectors to be proportional
and therefore give full transfer-space completeness. -/
theorem terminalDividendMarket_complete {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (d : S × TerminalState T → ℝ)
    (hrank : ∀ n, ¬ Terminal T n → ∃ r : ImmediateSuccessor T n ↪ S,
      Matrix.det (fun i j => terminalSum T (fun t => d (r i, t)) j.val) ≠ 0) :
    Module.finrank ℝ (transferSpace (terminalDividendMarket T d)) = Fintype.card N - 1 := by
  classical
  apply complete_of_pricing_proportional (terminalDividendMarket_pricing T d) T.root
  intro σ hσ
  have hstep {n : N} (hn : ¬ Terminal T n) (j : ImmediateSuccessor T n) : σ j.val = σ n := by
    obtain ⟨r, hr⟩ := hrank n hn
    let M : Matrix (ImmediateSuccessor T n) (ImmediateSuccessor T n) ℝ :=
      fun i j => terminalSum T (fun t => d (r i, t)) j.val
    have hz : M *ᵥ (fun j => σ j.val - σ n) = 0 := by
      funext i
      have he := terminalSum_successors T (fun t => σ t.val * d (r i, t)) hn
      simp_rw [← terminalDividendMarket_weighted_value T d hσ] at he
      rw [← terminalSum_successors T (fun t => d (r i, t)) hn, Finset.mul_sum] at he
      change (∑ j, M i j * (σ j.val - σ n)) = 0
      simp only [mul_sub, Finset.sum_sub_distrib]
      have he' : (∑ j, M i j * σ j.val) = ∑ j, M i j * σ n := by
        simpa [M, mul_comm] using he
      exact sub_eq_zero.mpr he'
    have hinj := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (isUnit_iff_ne_zero.mpr hr))
    have hv : (fun j : ImmediateSuccessor T n => σ j.val - σ n) = 0 :=
      hinj (hz.trans (Matrix.mulVec_zero M).symm)
    exact sub_eq_zero.mp (congrFun hv j)
  have he (n : N) : σ n = σ T.root := by
    induction n using (measure T.date).wf.induction with
    | h n ih =>
      cases hp : T.predecessor n with
      | none => rw [T.root_unique n hp]
      | some p =>
        have hnt : ¬ Terminal T p := fun h => h n
          ((strictDescendant_step T hp p).mpr (self_mem_ancestry T p))
        exact (hstep hnt ⟨n, hp⟩).trans (ih p (T.earlier n p hp))
  funext n
  simpa using he n

/-- Nonnegative terminal dividends satisfy Assumption 16.5 on a nontrivial horizon, with earlier
trading before each nonzero payout. -/
theorem terminalDividendMarket_bookSecurities {N S : Type*} [Fintype N]
    (T : EventTree N) (d : S × TerminalState T → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hr : ¬ Terminal T T.root) :
    BookSecurities T (terminalDividendMarket T d) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    by_cases hn : Terminal T n <;> simp [terminalDividendMarket, hn, hd]
  · intro n s hn
    change ¬ Terminal T n at hn
    simpa only [Terminal, not_forall, Classical.not_not] using hn
  · intro n s hn
    have ht : Terminal T n := by
      by_contra ht
      simp [terminalDividendMarket, ht] at hn
    exact ⟨T.root, ⟨root_mem_ancestry T n, fun he => hr (he.symm ▸ ht)⟩, hr⟩

open Classical in
/-- The source security-count condition at preterminal contingencies extends automatically to
terminal nodes, whose successor type is empty. -/
theorem successor_count_bound_of_nonterminal {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N)
    (h : ∀ n, ¬ Terminal T n → Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S) :
    ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S := by
  intro n
  by_cases hn : Terminal T n
  · have : IsEmpty (ImmediateSuccessor T n) := ⟨fun j => hn j.val
      ((strictDescendant_step T j.property n).mpr (self_mem_ancestry T n))⟩
    simp
  · exact h n hn

open Classical in
/-- Proposition 16.13 implies the necessary total-security bound, showing that the bound in
Problem 16.8 is sharp for generic sufficiency. -/
theorem complete_market_security_count {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (hv : Viable A) (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (n : N) :
    Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S := by
  exact (nondefunct_security_bound T A ht hv hd n).trans
    (Fintype.card_le_of_injective _ Subtype.val_injective)

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Generic financial-market implementation of Walrasian allocations

Kreps I, Problem 16.8, pp. 433–434. Terminal states are partitioned by immediate
successor subtrees, with an explicit outside block. All selected successor
matrices have full rank simultaneously almost surely when the number of securities
meets the source bound. Completeness and unit state prices feed directly into
the existing Walrasian-to-EPPPE theorem, proving global optimality and clearing.

Product measures express independence. General laws need not be identical or
absolutely continuous; the literal i.i.d. absolutely continuous nonnegative law
and uniform-[0,1] wrappers are supplied. Strictly positive dividends are derived
almost surely, including exclusion of the uniform law's zero endpoint.
-/

namespace Kreps.TimeAndUncertainty

open MeasureTheory MeasureTheory.Measure

open Classical in
/-- Assign a terminal state to its unique immediate-successor subtree, or to the outside block
when it is not below the node. -/
noncomputable def terminalBranch {N : Type*} (T : EventTree N) (n : N)
    (t : TerminalState T) : Option (ImmediateSuccessor T n) :=
  if h : StrictDescendant T n t.val then
    some ⟨(first_successor_unique T h).choose, (first_successor_unique T h).choose_spec.1.1⟩
  else none

/-- A terminal state is in a successor block exactly when that successor is its ancestor. -/
theorem terminalBranch_eq_some {N : Type*} (T : EventTree N) (n : N)
    (t : TerminalState T) (j : ImmediateSuccessor T n) :
    terminalBranch T n t = some j ↔ j.val ∈ ancestry T t.val := by
  classical
  by_cases hn : StrictDescendant T n t.val
  · have hq := (first_successor_unique T hn).choose_spec
    simp only [terminalBranch, dite_eq_left hn, Option.some.injEq, Subtype.ext_iff]
    constructor
    · intro he
      simpa only [← he] using hq.1.2
    · intro hj
      exact (hq.2 j.val ⟨j.property, hj⟩).symm
  · simp only [terminalBranch, dite_eq_right hn, reduceCtorEq, false_iff]
    intro hj
    apply hn
    refine ⟨ancestry_trans T
      ((strictDescendant_step T j.property n).mpr (self_mem_ancestry T n)).1 hj, ?_⟩
    intro he
    rw [← he] at hj
    exact not_mem_predecessor_ancestry T j.property hj

/-- Every immediate-successor block contains at least one terminal state. -/
theorem terminalBranch_nonempty {N : Type*} [Finite N] (T : EventTree N) (n : N)
    (j : ImmediateSuccessor T n) : ∃ t, terminalBranch T n t = some j := by
  let := Fintype.ofFinite N
  obtain ⟨t, ht⟩ := terminal_descendant T j.val
  exact ⟨t, (terminalBranch_eq_some T n t j).mpr ht⟩

open Classical in
/-- Independent random terminal dividends give nonsingular selected successor matrices at every
node simultaneously almost surely. -/
theorem terminalDividendMarket_ae_rank {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (μ : S × TerminalState T → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S) :
    ∀ᵐ d ∂Measure.pi μ, ∀ n, ∃ r : ImmediateSuccessor T n ↪ S,
      Matrix.det (fun i j => terminalSum T (fun t => d (r i, t)) j.val) ≠ 0 := by
  classical
  apply ae_all_iff.mpr
  intro n
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (hc n)
  have h := block_minor_ae_nonsingular μ (terminalBranch T n) r r.injective
    (fun j => some j) (Option.some_injective _) (terminalBranch_nonempty T n)
  filter_upwards [h] with d hd
  refine ⟨r, ?_⟩
  simpa only [terminalSum, terminalBranch_eq_some] using hd

open Classical in
/-- The source count bound implies actual dynamic transfer-space completeness almost surely;
full terminal spanning is not assumed. -/
theorem terminalDividendMarket_ae_complete {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (μ : S × TerminalState T → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S) :
    ∀ᵐ d ∂Measure.pi μ,
      Module.finrank ℝ (transferSpace (terminalDividendMarket T d)) = Fintype.card N - 1 := by
  filter_upwards [terminalDividendMarket_ae_rank T μ hc] with d hd
  exact terminalDividendMarket_complete T d (fun n _ => hd n)

open Classical in
/-- Problem 16.8, p. 434: construct a financial EPPPE implementing the specified Walrasian
allocation almost surely, using the existing global-optimality and clearing theorem. -/
theorem problem_16_8_financial {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree N) (μ : S × TerminalState T → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {p : N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h)) :
    ∀ᵐ d ∂Measure.pi μ, ∃ y, EPPPE (terminalDividendMarket T d) u e p x y := by
  let : Nonempty N := ⟨T.root⟩
  filter_upwards [terminalDividendMarket_ae_complete T μ hc] with d hd
  apply walrasian_to_epppe (terminalDividendMarket_pricing T d) hd he.price_nonnegative
    (by simpa only [one_mul] using he) hl

/-- Independent nonnegative draws with null singletons are simultaneously strictly positive
almost surely. -/
theorem independent_draws_ae_positive {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x) : ∀ᵐ d ∂Measure.pi μ, ∀ i, 0 < d i := by
  apply ae_all_iff.mpr
  intro i
  apply tendsto_eval_ae_ae.eventually
  filter_upwards [hμ i, (μ i).ae_ne 0] with x hx hne
  exact lt_of_le_of_ne hx (Ne.symm hne)

open Classical in
/-- Problem 16.8 with the literal i.i.d. absolutely continuous law on nonnegative dividends:
positivity, Assumption 16.5 and full equilibrium implementation all hold almost surely. -/
theorem problem_16_8_iid {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree N) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hac : ν ≪ volume) (hν : ∀ᵐ z ∂ν, 0 ≤ z) (ht : ¬ Terminal T T.root)
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {p : N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h)) :
    ∀ᵐ d ∂Measure.pi (fun _ : S × TerminalState T => ν),
      (∀ i, 0 < d i) ∧ BookSecurities T (terminalDividendMarket T d) ∧
      ∃ y, EPPPE (terminalDividendMarket T d) u e p x y := by
  have : NullSingletonClass ν := ⟨fun z => hac (measure_singleton z)⟩
  filter_upwards [independent_draws_ae_positive (fun _ : S × TerminalState T => ν)
    (fun _ => hν), problem_16_8_financial T (fun _ => ν) hc he hl] with d hd hE
  exact ⟨hd, terminalDividendMarket_bookSecurities T d (fun i => (hd i).le) ht, hE⟩

open Classical in
/-- The literal independent uniform-[0,1] specialization, with total probability one and the
zero endpoint handled explicitly. -/
theorem problem_16_8_uniform {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree N) (ht : ¬ Terminal T T.root)
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {p : N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h)) :
    ∀ᵐ d ∂Measure.pi (fun _ : S × TerminalState T =>
      volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ i, 0 < d i) ∧ BookSecurities T (terminalDividendMarket T d) ∧
      ∃ y, EPPPE (terminalDividendMarket T d) u e p x y := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  exact problem_16_8_iid T _ (Measure.restrict_le_self.absolutelyContinuous)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hz => hz.1) ht hc he hl

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Changing the monetary unit at each contingency

Kreps I, Problem 16.8, p. 434, and the normalization discussion on p. 419.
Dividing quotes and dividends by positive node factors divides actual transfers
by those factors and transforms pricing vectors reciprocally. The existing
proportional-pricing criterion proves completeness is preserved. These identities
retain the original securities, legitimate portfolios and transfer-space model.
-/

namespace Kreps.TimeAndUncertainty

open Matrix

/-- Change the monetary unit at each node by dividing both quotes and dividends by the same
factor. -/
noncomputable def securityCurrencyChange {N S : Type*} (A : Securities N S) (a : N → ℝ) :
    Securities N S :=
  { A with price := fun n s => A.price n s / a n,
           dividend := fun n s => A.dividend n s / a n }

/-- A currency change divides each actual portfolio cash flow by that node's factor. -/
theorem securityCurrencyChange_transfer {N S : Type*} [Fintype S]
    (A : Securities N S) (a : N → ℝ) (y : N → S → ℝ) (n : N) :
    transfer (securityCurrencyChange A a) y n = transfer A y n / a n := by
  simp only [transfer, securityCurrencyChange, inherited, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Positive currency changes transform pricing vectors by the exact reciprocal factors. -/
theorem securityCurrencyChange_pricing {N S : Type*} [Fintype N] [Fintype S]
    (A : Securities N S) (a : N → ℝ) (ha : ∀ n, 0 < a n) (σ : N → ℝ) :
    σ ∈ PricingVectors (transferSpace (securityCurrencyChange A a)) ↔
      (fun n => σ n / a n) ∈ PricingVectors (transferSpace A) := by
  have hpos : (∀ n, 0 < σ n) ↔ ∀ n, 0 < σ n / a n := by
    simp only [div_pos_iff_of_pos_right (ha _)]
  have hdot (y : N → S → ℝ) :
      σ ⬝ᵥ transfer (securityCurrencyChange A a) y =
        (fun n => σ n / a n) ⬝ᵥ transfer A y := by
    simp only [dotProduct, securityCurrencyChange_transfer]
    apply Finset.sum_congr rfl
    intro n _
    ring
  constructor
  · intro h
    refine ⟨hpos.mp h.1, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace A z).mp hz
    rw [← hdot]
    exact h.2 _ ((mem_transferSpace _ _).mpr ⟨y, hy, rfl⟩)
  · intro h
    refine ⟨hpos.mpr h.1, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace _ z).mp hz
    rw [hdot]
    exact h.2 _ ((mem_transferSpace _ _).mpr ⟨y, hy, rfl⟩)

/-- A positive currency change preserves completeness and replaces unit state prices by the
given positive factors. -/
theorem securityCurrencyChange_complete {N S : Type*} [Fintype N] [Fintype S]
    (A : Securities N S) (a : N → ℝ) (ha : ∀ n, 0 < a n)
    (hπ : (fun _ => (1 : ℝ)) ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (root : N) :
    a ∈ PricingVectors (transferSpace (securityCurrencyChange A a)) ∧
    Module.finrank ℝ (transferSpace (securityCurrencyChange A a)) = Fintype.card N - 1 := by
  have hpa : a ∈ PricingVectors (transferSpace (securityCurrencyChange A a)) := by
    apply (securityCurrencyChange_pricing A a ha a).mpr
    simpa only [div_self (ha _).ne'] using hπ
  refine ⟨hpa, complete_of_pricing_proportional hpa root ?_⟩
  intro σ hσ
  have he := complete_pricing_proportional hπ
    ((securityCurrencyChange_pricing A a ha σ).mp hσ) hd root
  funext n
  have hn := congrFun he n
  simp only [Pi.smul_apply, smul_eq_mul, div_one, mul_one] at hn
  exact (div_eq_iff (ha n).ne').mp hn

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Generic implementation with real dividends

Kreps I, Problem 16.8, p. 434. For each fixed Walrasian equilibrium, positive
contingent wheat prices weight the random terminal dividends. Independence and
null singletons survive this scaling. A currency change gives the original real
dividends and the correct state prices; spot wheat prices are normalized to one.
The existing RealEPPPE bridge supplies all budgets, global optima and clearing.

The exceptional null set may depend on the fixed equilibrium prices. There is
no interchange of an uncountable price quantifier with almost-sure validity and
no assertion of completeness at every viable quote vector. The primitive wheat
consumer wrapper derives positive prices rather than assuming them.
-/

namespace Kreps.TimeAndUncertainty

open MeasureTheory MeasureTheory.Measure

open Classical in
/-- Problem 16.8 real-dividend question: each fixed Walrasian equilibrium with positive
contingent wheat prices is implemented almost surely at unit wheat spot prices, using
weighted terminal draws and a currency change. -/
theorem problem_16_8_real {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree N) (μ : S × TerminalState T → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {p : N → K → ℝ} (w : K)
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h))
    (hw : ∀ n, 0 < p n w) :
    ∀ᵐ d ∂Measure.pi μ, ∃ q y, RealEPPPE (reprice (terminalDividendMarket T d) q)
      w u e (fun n k => p n k / p n w) x y := by
  classical
  let : Nonempty N := ⟨T.root⟩
  have hgeneric := scaled_draws_ae μ (fun i => p i.2.val w) (fun i => (hw i.2.val).ne')
    (fun ν hf hn => terminalDividendMarket_ae_complete T ν hc)
  filter_upwards [hgeneric] with d hd
  let A := terminalDividendMarket T (fun i => p i.2.val w * d i)
  let B := securityCurrencyChange A (fun n => p n w)
  have hB := securityCurrencyChange_complete A (fun n => p n w) hw
    (terminalDividendMarket_pricing T _) hd T.root
  have hp : (fun n k => p n w * (p n k / p n w)) = p := by
    funext n k
    exact mul_div_cancel₀ _ (hw n).ne'
  obtain ⟨y, hy⟩ := walrasian_to_epppe hB.1 hB.2
    (fun n k => div_nonneg (he.price_nonnegative n k) (hw n).le)
    (by rw [hp]; exact he) hl
  have hmarket : B = reprice (terminalDividendMarket T d) B.price := by
    dsimp [B, A, securityCurrencyChange, reprice, terminalDividendMarket]
    congr 1
    funext n s
    by_cases hn : Terminal T n
    · simp [hn, (hw n).ne']
    · simp [hn]
  refine ⟨B.price, y, (realEPPPE_iff _ _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro n
    exact div_self (hw n).ne'
  · rw [← hmarket]
    exact hy

open Classical in
/-- The i.i.d. absolutely continuous real-dividend wrapper derives positive wheat prices from
the existing primitive consumer assumptions. -/
theorem problem_16_8_real_iid {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree (Option N)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hac : ν ≪ volume)
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (Option N → K → ℝ) → ℝ} {e x : H → Option N → K → ℝ}
    {p : Option N → K → ℝ} (w : K) (hu : WheatRegularConsumers w u)
    (he : WalrasianExchange u e p x) :
    ∀ᵐ d ∂Measure.pi (fun _ : S × TerminalState T => ν), ∃ q y,
      RealEPPPE (reprice (terminalDividendMarket T d) q) w u e
        (fun n k => p n k / p n w) x y := by
  have : NullSingletonClass ν := ⟨fun z => hac (measure_singleton z)⟩
  apply problem_16_8_real T (fun _ => ν) ?_ w he (fun h => (hu.1 h).2.2)
    (walrasian_wheat_positive he hu.2)
  intro n
  convert hc n using 1
  congr! 8

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The constrained welfare theorem with firms

Kreps I, Problem 16.13, p. 436, extending Definition 16.14 and Proposition 16.15,
pp. 422–423. The underlying economy is the attributed Chapter 14 Economy, with
its original consumption and production sets, endowments and ownership shares.
Net trades and firm plans belong to one fixed subspace. Prices are a linear
functional there; firms maximize profit and consumers receive their ownership
shares of those profits. Aggregate clearing permits free disposal.

The welfare proof requires constrained local insatiability and nonnegative
subspace prices, but no convexity or positive commodity-price assumption. The
full-subspace model is proved equivalent to the existing Chapter 14 equilibrium.
With no firms it is equivalent to the existing constrained exchange model. This
is an all-markets-at-once result; dynamic financing and the firms meta-proposition
in Problem 16.15 remain separate obligations.
-/

namespace Kreps.TimeAndUncertainty

open Kreps.TimeAndUncertainty.GeneralEquilibrium

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Feasible subspace net trades in the existing Chapter 14 consumption space, after adding the
original endowment. -/
def constrainedConsumptionSet (E : Economy H F k) (M : Submodule ℝ (Fin k → ℝ))
    (h : H) : Set M := {m | E.endowment h + (m : Fin k → ℝ) ∈ E.consumption h}

/-- The original consumer utility evaluated at endowment plus a subspace net trade. -/
def constrainedNetUtility (E : Economy H F k) (M : Submodule ℝ (Fin k → ℝ))
    (h : H) (m : M) : ℝ := E.utility h (E.endowment h + (m : Fin k → ℝ))

/-- Endogenous profit income using exactly the original economy's ownership shares. -/
noncomputable def constrainedProfitIncome (E : Economy H F k)
    {M : Submodule ℝ (Fin k → ℝ)} (p : M →ₗ[ℝ] ℝ) (z : F → M) (h : H) : ℝ :=
  ∑ f, E.share h f * p (z f)

variable (E : Economy H F k) (M : Submodule ℝ (Fin k → ℝ))
  (p : M →ₗ[ℝ] ℝ) (m : H → M) (z : F → M)

/-- Problem 16.13 production extension: consumers and firms trade in the same fixed subspace,
maximize at the same linear price, distribute profits by original shares, and clear with
free disposal. -/
structure ConstrainedProductionEquilibrium : Prop where
  consumption_mem : ∀ h, m h ∈ constrainedConsumptionSet E M h
  budget : ∀ h, p (m h) ≤ constrainedProfitIncome E p z h
  consumer_optimal : ∀ h v, v ∈ constrainedConsumptionSet E M h →
    p v ≤ constrainedProfitIncome E p z h →
    constrainedNetUtility E M h v ≤ constrainedNetUtility E M h (m h)
  production_mem : ∀ f, (z f : Fin k → ℝ) ∈ E.production f
  firm_optimal : ∀ f (v : M), (v : Fin k → ℝ) ∈ E.production f → p v ≤ p (z f)
  clearing : ∀ i, ∑ h, (m h : Fin k → ℝ) i ≤ ∑ f, (z f : Fin k → ℝ) i

/-- Full ownership of each firm makes total profit income equal aggregate firm profit. -/
theorem constrained_profit_income_sum :
    (∑ h, constrainedProfitIncome E p z h) = ∑ f, p (z f) := by
  simp only [constrainedProfitIncome]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, E.share_sum, one_mul]

/-- Constrained local insatiability forces every feasible weak improvement to cost at least the
consumer's full profit income. -/
theorem constrained_weak_improvement_cost {N : Type*} [Fintype N]
    {M : Submodule ℝ (N → ℝ)} {X : Set M} {u : M → ℝ} {p : M →ₗ[ℝ] ℝ}
    {m x : M} {income : ℝ} (hl : ConstrainedLNS X u)
    (ho : ∀ v ∈ X, p v ≤ income → u v ≤ u m) (hx : x ∈ X) (hu : u m ≤ u x) :
    income ≤ p x := by
  by_contra hn
  have ho' : IsOpen {v : M | p v < income} :=
    isOpen_lt p.continuous_of_finiteDimensional continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho' x (lt_of_not_ge hn)
  obtain ⟨v, hv, hd, hu'⟩ := hl x hx ε hε
  exact (not_lt_of_ge (ho v hv (hb hd).le)) (hu.trans_lt hu')

/-- Problem 16.13, p. 436: the first constrained welfare theorem with firms, arbitrary
production sets and original private ownership. No feasible constrained
production/allocation Pareto dominates equilibrium. -/
theorem problem_16_13_production (he : ConstrainedProductionEquilibrium E M p m z)
    (hp : NonnegativePrice p)
    (hl : ∀ h, ConstrainedLNS (constrainedConsumptionSet E M h) (constrainedNetUtility E M h))
    {v : H → M} {w : F → M} (hv : ∀ h, v h ∈ constrainedConsumptionSet E M h)
    (hw : ∀ f, (w f : Fin k → ℝ) ∈ E.production f)
    (hc : ∀ i, ∑ h, (v h : Fin k → ℝ) i ≤ ∑ f, (w f : Fin k → ℝ) i) :
    ¬ ((∀ h, constrainedNetUtility E M h (m h) ≤ constrainedNetUtility E M h (v h)) ∧
      ∃ h, constrainedNetUtility E M h (m h) < constrainedNetUtility E M h (v h)) := by
  rintro ⟨hweak, j, hj⟩
  have hcost (h : H) : constrainedProfitIncome E p z h ≤ p (v h) :=
    constrained_weak_improvement_cost (hl h) (he.consumer_optimal h) (hv h) (hweak h)
  have hstrict : constrainedProfitIncome E p z j < p (v j) := by
    by_contra hn
    exact (not_lt_of_ge (he.consumer_optimal j (v j) (hv j) (le_of_not_gt hn))) hj
  have htotal : (∑ f, p (z f)) < ∑ h, p (v h) := by
    rw [← constrained_profit_income_sum E M p z]
    exact Finset.sum_lt_sum (fun h _ => hcost h) ⟨j, Finset.mem_univ _, hstrict⟩
  have hmono : (∑ h, p (v h)) ≤ ∑ f, p (w f) := by
    have hpos : ∀ i, 0 ≤ (((∑ f, w f) - ∑ h, v h : M) : Fin k → ℝ) i := by
      intro i
      simpa using sub_nonneg.mpr (hc i)
    have h := hp ((∑ f, w f) - ∑ h, v h) hpos
    simpa only [map_sub, map_sum, sub_nonneg] using h
  have hprofit : (∑ f, p (w f)) ≤ ∑ f, p (z f) :=
    Finset.sum_le_sum (fun f _ => he.firm_optimal f (w f) (hw f))
  exact (not_lt_of_ge (hmono.trans hprofit)) htotal

/-- Restrict an ordinary commodity-price vector to a linear functional on the tradable subspace. -/
noncomputable def commoditySubspacePrice (q : Fin k → ℝ) : M →ₗ[ℝ] ℝ where
  toFun v := q ⬝ᵥ (v : Fin k → ℝ)
  map_add' v w := by simp [dotProduct_add]
  map_smul' a v := by simp [dotProduct_smul]

/-- Nonnegative commodity prices induce a nonnegative linear price on every subspace. -/
theorem commoditySubspacePrice_nonnegative {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) :
    NonnegativePrice (commoditySubspacePrice M q) := by
  intro v hv
  change 0 ≤ ∑ i, q i * (v : Fin k → ℝ) i
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hv i))

/-- Every Chapter 14 equilibrium whose net trades and production lie in the subspace is an
equilibrium of the constrained production model. -/
theorem walrasian_to_constrainedProduction {q : Fin k → ℝ}
    (he : WalrasianEquilibrium E q
      (fun h => E.endowment h + (m h : Fin k → ℝ)) (fun f => (z f : Fin k → ℝ))) :
    ConstrainedProductionEquilibrium E M (commoditySubspacePrice M q) m z := by
  refine ⟨he.consumption_mem, ?_, ?_, he.production_mem,
    (fun f v hv => he.firm_optimal f v hv), ?_⟩
  · intro h
    have hb := he.budget h
    change q ⬝ᵥ (m h : Fin k → ℝ) ≤ ∑ f, E.share h f * (q ⬝ᵥ (z f : Fin k → ℝ))
    simpa only [wealth, dotProduct_add, add_le_add_iff_left] using hb
  · intro h v hv hb
    apply he.consumer_optimal h _ hv
    simp only [dotProduct_add, wealth, add_le_add_iff_left]
    exact hb
  · intro i
    have hi := he.clearing i
    simpa only [Pi.add_apply, Finset.sum_add_distrib, add_le_add_iff_left] using hi

/-- With every commodity tradable, a constrained production equilibrium is an actual Chapter 14
Walrasian equilibrium. -/
theorem constrainedProduction_top_to_walrasian {q : Fin k → ℝ}
    {m : H → (⊤ : Submodule ℝ (Fin k → ℝ))} {z : F → (⊤ : Submodule ℝ (Fin k → ℝ))}
    (he : ConstrainedProductionEquilibrium E ⊤ (commoditySubspacePrice ⊤ q) m z) :
    WalrasianEquilibrium E q
      (fun h => E.endowment h + (m h : Fin k → ℝ)) (fun f => (z f : Fin k → ℝ)) := by
  refine ⟨he.consumption_mem, ?_, ?_, he.production_mem, ?_, ?_⟩
  · intro h
    have hb := he.budget h
    change q ⬝ᵥ (m h : Fin k → ℝ) ≤ ∑ f, E.share h f * (q ⬝ᵥ (z f : Fin k → ℝ)) at hb
    simpa only [wealth, dotProduct_add, add_le_add_iff_left] using hb
  · intro h y hy hb
    let v : (⊤ : Submodule ℝ (Fin k → ℝ)) := ⟨y - E.endowment h, Submodule.mem_top⟩
    have hv : E.endowment h + (v : Fin k → ℝ) = y := by dsimp [v]; abel
    have hc : v ∈ constrainedConsumptionSet E ⊤ h := by
      change E.endowment h + (v : Fin k → ℝ) ∈ E.consumption h
      rw [hv]
      exact hy
    have hbudget : commoditySubspacePrice ⊤ q v ≤ constrainedProfitIncome E
        (commoditySubspacePrice ⊤ q) z h := by
      change q ⬝ᵥ (y - E.endowment h) ≤ ∑ f, E.share h f * (q ⬝ᵥ (z f : Fin k → ℝ))
      rw [dotProduct_sub]
      exact sub_le_iff_le_add.mpr (by simpa only [wealth, add_comm] using hb)
    have hh := he.consumer_optimal h v hc hbudget
    simpa only [constrainedNetUtility, hv] using hh
  · intro f y hy
    exact he.firm_optimal f ⟨y, Submodule.mem_top⟩ hy
  · intro i
    simpa only [Pi.add_apply, Finset.sum_add_distrib, add_le_add_iff_left] using he.clearing i

/-- The full-subspace model is equivalent to the existing Chapter 14 equilibrium definition,
with the exact original budgets, ownership, production and clearing. -/
theorem constrainedProduction_top_iff {q : Fin k → ℝ}
    {m : H → (⊤ : Submodule ℝ (Fin k → ℝ))} {z : F → (⊤ : Submodule ℝ (Fin k → ℝ))} :
    ConstrainedProductionEquilibrium E ⊤ (commoditySubspacePrice ⊤ q) m z ↔
      WalrasianEquilibrium E q
        (fun h => E.endowment h + (m h : Fin k → ℝ)) (fun f => (z f : Fin k → ℝ)) :=
  ⟨constrainedProduction_top_to_walrasian E, walrasian_to_constrainedProduction E ⊤ m z⟩

/-- Ordinary local insatiability transports to endowment-relative net trades in the full
subspace. -/
theorem constrainedLNS_top_of_local_insatiability (h : H)
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    ConstrainedLNS (constrainedConsumptionSet E ⊤ h) (constrainedNetUtility E ⊤ h) := by
  intro v hv ε hε
  obtain ⟨y, hy, hd, hu'⟩ := hu (E.endowment h + (v : Fin k → ℝ)) hv ε hε
  let w : (⊤ : Submodule ℝ (Fin k → ℝ)) := ⟨y - E.endowment h, Submodule.mem_top⟩
  have hw : E.endowment h + (w : Fin k → ℝ) = y := by dsimp [w]; abel
  refine ⟨w, ?_, ?_, ?_⟩
  · change E.endowment h + (w : Fin k → ℝ) ∈ E.consumption h
    rwa [hw]
  · change ‖y - E.endowment h - (v : Fin k → ℝ)‖ < ε
    rw [dist_eq_norm] at hd
    convert hd using 1
    congr 1
    abel
  · change E.utility h (E.endowment h + (v : Fin k → ℝ)) <
      E.utility h (E.endowment h + (w : Fin k → ℝ))
    rwa [hw]

/-- With no firms and orthant consumption spaces, the production model is equivalent to the
existing Definition 16.14 constrained exchange model. -/
theorem constrainedProduction_no_firms (E : Economy H Empty k)
    (M : Submodule ℝ (Fin k → ℝ)) (p : M →ₗ[ℝ] ℝ) (m : H → M) (z : Empty → M)
    (hX : ∀ h, E.consumption h = {x | ∀ i, 0 ≤ x i}) :
    ConstrainedProductionEquilibrium E M p m z ↔
      ConstrainedEquilibrium M E.endowment (constrainedNetUtility E M) p m := by
  have hfeas (h : H) (v : M) :
      v ∈ constrainedConsumptionSet E M h ↔ v ∈ netTradeSet M (E.endowment h) := by
    simp only [constrainedConsumptionSet, hX, Set.mem_ofPred, Pi.add_apply, netTradeSet]
  constructor
  · intro he
    refine ⟨fun h => (hfeas h _).mp (he.consumption_mem h), ?_, ?_, ?_⟩
    · intro h
      simpa [constrainedProfitIncome] using he.budget h
    · intro h v hv hb
      exact he.consumer_optimal h v ((hfeas h v).mpr hv)
        (by simpa [constrainedProfitIncome] using hb)
    · simpa using he.clearing
  · intro he
    refine ⟨fun h => (hfeas h _).mpr (he.feasible h), ?_, ?_,
      (fun f => nomatch f), (fun f => nomatch f), ?_⟩
    · intro h
      simpa [constrainedProfitIncome] using he.budget h
    · intro h v hv hb
      exact he.optimal h v ((hfeas h v).mp hv)
        (by simpa [constrainedProfitIncome] using hb)
    · simpa using he.clearing

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A productive equilibrium in a proper commodity subspace

Kreps I, Problem 16.13, p. 436. A concrete witness verifies that the production
extension applies beyond exchange economies or complete commodity markets.
There are two goods, one consumer and one firm. Only the first good trades.
The firm produces one unit, the consumer owns the firm and consumes (2,1) from
endowment (1,1). The market subspace is nonzero and proper. Equilibrium,
nonnegative prices and constrained local insatiability are proved explicitly.
-/

namespace Kreps.TimeAndUncertainty

open Kreps.TimeAndUncertainty.GeneralEquilibrium

/-- A nonzero proper market subspace: only the first of two commodities can be traded or
produced. -/
def constrainedExampleSubspace : Submodule ℝ (Fin 2 → ℝ) where
  carrier := {v | v 1 = 0}
  zero_mem' := rfl
  add_mem' hv hw := by simp_all
  smul_mem' a v hv := by simp_all

/-- One consumer, one firm, endowment (1,1), increasing linear utility, full ownership, and
production up to one unit of the first good. -/
def constrainedExampleEconomy : Economy Unit Unit 2 where
  consumption _ := {x | ∀ i, 0 ≤ x i}
  utility _ x := x 0 + x 1
  endowment _ := ![1, 1]
  endowment_mem _ i := by fin_cases i <;> norm_num
  production _ := {v | 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = 0}
  production_nonempty _ := ⟨0, by norm_num⟩
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

/-- The equilibrium net trade and production plan (1,0) in the restricted market. -/
def constrainedExamplePlan : constrainedExampleSubspace := ⟨![1, 0], rfl⟩

/-- The example has genuinely incomplete nontrivial markets: its subspace is neither full nor
zero. -/
theorem constrainedExampleSubspace_proper :
    constrainedExampleSubspace ≠ ⊤ ∧ constrainedExampleSubspace ≠ ⊥ := by
  constructor
  · intro he
    have h : (![0, 1] : Fin 2 → ℝ) ∈ constrainedExampleSubspace := by rw [he]; trivial
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  · intro he
    have h := constrainedExamplePlan.property
    change (![1, 0] : Fin 2 → ℝ) ∈ constrainedExampleSubspace at h
    rw [he, Submodule.mem_bot] at h
    have h0 := congrFun h 0
    norm_num [constrainedExamplePlan] at h0

/-- Exact constrained equilibrium with production (1,0), consumption (2,1), profit one and
original ownership income one. -/
theorem constrainedExample_equilibrium :
    ConstrainedProductionEquilibrium constrainedExampleEconomy constrainedExampleSubspace
      (commoditySubspacePrice constrainedExampleSubspace ![1, 0])
      (fun _ => constrainedExamplePlan) (fun _ => constrainedExamplePlan) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h i
    fin_cases i <;> norm_num [constrainedConsumptionSet, constrainedExampleEconomy,
      constrainedExamplePlan]
  · intro h
    norm_num [commoditySubspacePrice, constrainedExamplePlan, constrainedProfitIncome,
      constrainedExampleEconomy, dotProduct, Fin.sum_univ_two]
  · intro h v _ hb
    have hv : (v : Fin 2 → ℝ) 1 = 0 := v.property
    norm_num [commoditySubspacePrice, constrainedExamplePlan, constrainedProfitIncome,
      constrainedExampleEconomy, dotProduct, Fin.sum_univ_two] at hb
    norm_num [constrainedNetUtility, constrainedExampleEconomy, constrainedExamplePlan, hv]
    change 1 + (v : Fin 2 → ℝ) 0 + (1 + (v : Fin 2 → ℝ) 1) ≤ 3
    rw [hv]
    linarith
  · intro f
    norm_num [constrainedExampleEconomy, constrainedExamplePlan]
  · intro f v hv
    change 0 ≤ (v : Fin 2 → ℝ) 0 ∧ (v : Fin 2 → ℝ) 0 ≤ 1 ∧ _ at hv
    simpa [commoditySubspacePrice, constrainedExamplePlan, dotProduct, Fin.sum_univ_two]
      using hv.2.1
  · intro i
    simp

/-- At every feasible net trade, an arbitrarily small purchase of the traded good strictly
improves utility while respecting the subspace. -/
theorem constrainedExample_lns (h : Unit) :
    ConstrainedLNS
      (constrainedConsumptionSet constrainedExampleEconomy constrainedExampleSubspace h)
      (constrainedNetUtility constrainedExampleEconomy constrainedExampleSubspace h) := by
  intro v hv ε hε
  let w := v + (ε / 2) • constrainedExamplePlan
  have hw0 : (w : Fin 2 → ℝ) 0 = (v : Fin 2 → ℝ) 0 + ε / 2 := by
    simp [w, constrainedExamplePlan]
  have hw1 : (w : Fin 2 → ℝ) 1 = (v : Fin 2 → ℝ) 1 := by
    simp [w, constrainedExamplePlan]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    have hi := hv i
    fin_cases i
    · change 0 ≤ 1 + (w : Fin 2 → ℝ) 0
      change 0 ≤ 1 + (v : Fin 2 → ℝ) 0 at hi
      rw [hw0]
      linarith
    · change 0 ≤ 1 + (w : Fin 2 → ℝ) 1
      rw [hw1]
      exact hi
  · have hn : ‖(w : Fin 2 → ℝ) - (v : Fin 2 → ℝ)‖ ≤ ε / 2 := by
      apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
      intro i
      fin_cases i
      · change |(w : Fin 2 → ℝ) 0 - (v : Fin 2 → ℝ) 0| ≤ ε / 2
        rw [hw0, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      · change |(w : Fin 2 → ℝ) 1 - (v : Fin 2 → ℝ) 1| ≤ ε / 2
        rw [hw1, sub_self, abs_zero]
        exact (half_pos hε).le
    change ‖(w : Fin 2 → ℝ) - (v : Fin 2 → ℝ)‖ < ε
    exact hn.trans_lt (by linarith)
  · change 1 + (v : Fin 2 → ℝ) 0 + (1 + (v : Fin 2 → ℝ) 1) <
      1 + (w : Fin 2 → ℝ) 0 + (1 + (w : Fin 2 → ℝ) 1)
    rw [hw0, hw1]
    linarith

/-- A complete witness for the production welfare hypotheses: equilibrium, nonnegative prices,
constrained local insatiability and a nonzero proper market subspace. -/
theorem constrainedExample_certificate :
    ConstrainedProductionEquilibrium constrainedExampleEconomy constrainedExampleSubspace
      (commoditySubspacePrice constrainedExampleSubspace ![1, 0])
      (fun _ => constrainedExamplePlan) (fun _ => constrainedExamplePlan) ∧
    NonnegativePrice (commoditySubspacePrice constrainedExampleSubspace ![1, 0]) ∧
    (∀ h, ConstrainedLNS
      (constrainedConsumptionSet constrainedExampleEconomy constrainedExampleSubspace h)
      (constrainedNetUtility constrainedExampleEconomy constrainedExampleSubspace h)) ∧
    constrainedExampleSubspace ≠ ⊤ ∧ constrainedExampleSubspace ≠ ⊥ := by
  refine ⟨constrainedExample_equilibrium, ?_, constrainedExample_lns,
    constrainedExampleSubspace_proper⟩
  apply commoditySubspacePrice_nonnegative
  intro i
  fin_cases i <;> norm_num

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Firms' financing and dividend plans

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436. A firm chooses an
operating cash flow, a legitimate portfolio in the exogenous securities, and
nonnegative dividends. Its books must clear at every contingency. Complete
markets finance exactly the dividend schedules with the same present value;
one may distribute all value at any chosen terminal node. The fixed-price
Modigliani–Miller cash-flow identity and fixed-shareholder budget independence
are proved, using the existing transfer space and consolidated-budget results.

These building blocks are assembled into the dynamic production equilibrium
correspondence and general-equilibrium financing invariance in
`ProductionEquilibriumCorrespondence`.
`SubsequentOwners` proves the separate technology qualification.
-/

namespace Kreps.TimeAndUncertainty

variable {N S K : Type*} [Fintype N] [Fintype S] [Fintype K]

/-- A firm trades legitimately, distributes nonnegative dividends, and clears its operating and
financing cash flows exactly at every contingency. -/
def FirmBooksClear (A : Securities N S) (cash dividend : N → ℝ)
    (finance : N → S → ℝ) : Prop :=
  Legitimate A finance ∧ (∀ n, 0 ≤ dividend n) ∧
    ∀ n, cash n + transfer A finance n = dividend n

/-- Cleared books imply that the dividend stream and operating cash flow have the same state-
price value. -/
theorem firmBooksClear_value {A : Securities N S} {π cash dividend : N → ℝ}
    {finance : N → S → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hf : FirmBooksClear A cash dividend finance) : π ⬝ᵥ dividend = π ⬝ᵥ cash := by
  have hzero := hπ.2 _ ((mem_transferSpace A _).mpr ⟨finance, hf.1, rfl⟩)
  have he : dividend = cash + transfer A finance := funext (fun n => (hf.2.2 n).symm)
  rw [he, dotProduct_add, hzero, add_zero]

/-- A nonnegative dividend schedule financed without an external injection requires nonnegative
operating present value. -/
theorem firmBooksClear_nonnegative_value {A : Securities N S} {π cash dividend : N → ℝ}
    {finance : N → S → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hf : FirmBooksClear A cash dividend finance) : 0 ≤ π ⬝ᵥ cash := by
  rw [← firmBooksClear_value hπ hf]
  exact Finset.sum_nonneg (fun n _ => mul_nonneg (hπ.1 n).le (hf.2.1 n))

/-- Complete exogenous markets finance exactly the nonnegative dividend schedules with the same
present value as operating cash flow. -/
theorem firmBooksClear_iff [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (cash dividend : N → ℝ) :
    (∃ finance, FirmBooksClear A cash dividend finance) ↔
      (∀ n, 0 ≤ dividend n) ∧ π ⬝ᵥ dividend = π ⬝ᵥ cash := by
  constructor
  · rintro ⟨finance, hf⟩
    exact ⟨hf.2.1, firmBooksClear_value hπ hf⟩
  · rintro ⟨hnonneg, hvalue⟩
    have hmem : dividend - cash ∈ transferSpace A := by
      apply (complete_mem_iff hπ hd _).mpr
      rw [dotProduct_sub, hvalue, sub_self]
    obtain ⟨finance, hfinance, he⟩ := (mem_transferSpace A _).mp hmem
    refine ⟨finance, hfinance, hnonneg, ?_⟩
    intro n
    rw [he]
    simp

open Classical in
/-- Any nonnegative-value operating plan can be financed with its whole dividend paid at any
designated node, including a terminal contingency. -/
theorem firmBooksClear_single_payout {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (cash : N → ℝ) (hcash : 0 ≤ π ⬝ᵥ cash) (payout : N) :
    ∃ finance, FirmBooksClear A cash (Pi.single payout ((π ⬝ᵥ cash) / π payout)) finance := by
  classical
  let : Nonempty N := ⟨payout⟩
  apply (firmBooksClear_iff hπ hd _ _).mpr
  refine ⟨?_, ?_⟩
  · intro n
    by_cases hn : n = payout <;>
      simp [hn, div_nonneg hcash (hπ.1 payout).le]
  · simp [dotProduct_single, mul_div_cancel₀ _ (hπ.1 payout).ne']

/-- A production cash flow admits legitimate financing and nonnegative dividends exactly when
its state-price value is nonnegative. -/
theorem firmBooksClear_exists_iff [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (cash : N → ℝ) :
    (∃ dividend finance, FirmBooksClear A cash dividend finance) ↔ 0 ≤ π ⬝ᵥ cash := by
  constructor
  · rintro ⟨dividend, finance, hf⟩
    exact firmBooksClear_nonnegative_value hπ hf
  · intro hc
    obtain ⟨n⟩ := ‹Nonempty N›
    obtain ⟨finance, hf⟩ := firmBooksClear_single_payout hπ hd cash hc n
    exact ⟨_, finance, hf⟩

/-- The cash-flow part of Modigliani–Miller, pp. 426–427: at fixed prices, every
financing/dividend plan clearing the same operating books has the same present value. -/
theorem firmBooksClear_modigliani_miller {A : Securities N S}
    {π cash d₁ d₂ : N → ℝ} {f₁ f₂ : N → S → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (h₁ : FirmBooksClear A cash d₁ f₁) (h₂ : FirmBooksClear A cash d₂ f₂) :
    π ⬝ᵥ d₁ = π ⬝ᵥ d₂ := (firmBooksClear_value hπ h₁).trans (firmBooksClear_value hπ h₂).symm

/-- Spot-market cash flow from a contingency-stamped production plan. -/
noncomputable def firmOperatingCash (r : N → K → ℝ) (z : N → K → ℝ) : N → ℝ :=
  fun n => r n ⬝ᵥ z n

/-- Valuing operating cash flow at state prices equals the existing all-at-once contingent-
commodity valuation. -/
theorem firmOperatingCash_contingentValue (π : N → ℝ) (r z : N → K → ℝ) :
    π ⬝ᵥ firmOperatingCash r z = contingentValue (fun n k => π n * r n k) z := by
  simp only [firmOperatingCash, contingentValue, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The existing individual dynamic budget augmented by an exogenous contingency income stream,
with legitimate trading and nonnegative consumption. -/
def IncomeFeasiblePlan (A : Securities N S) (r : N → K → ℝ) (e x : N → K → ℝ)
    (income : N → ℝ) (y : N → S → ℝ) : Prop :=
  Legitimate A y ∧ NonnegativeBundle x ∧
    ∀ n, r n ⬝ᵥ x n ≤ r n ⬝ᵥ e n + income n + transfer A y n

/-- Complete exogenous markets consolidate every income-augmented household budget into the
exact present-value inequality. -/
theorem incomeFeasiblePlan_iff [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) (income : N → ℝ) :
    (∃ y, IncomeFeasiblePlan A r e x income y) ↔ NonnegativeBundle x ∧
      contingentValue (fun n k => π n * r n k) x ≤
        contingentValue (fun n k => π n * r n k) e + π ⬝ᵥ income := by
  have hvalue : π ⬝ᵥ (fun n => r n ⬝ᵥ x n - r n ⬝ᵥ e n - income n) =
      contingentValue (fun n k => π n * r n k) x -
        contingentValue (fun n k => π n * r n k) e - π ⬝ᵥ income := by
    change π ⬝ᵥ (firmOperatingCash r x - firmOperatingCash r e - income) = _
    rw [dotProduct_sub, dotProduct_sub, firmOperatingCash_contingentValue,
      firmOperatingCash_contingentValue]
  constructor
  · rintro ⟨y, hy, hx, hb⟩
    refine ⟨hx, ?_⟩
    have hv := (proposition_16_9a hπ hd
      (fun n => r n ⬝ᵥ x n - r n ⬝ᵥ e n - income n)).mp
      ⟨transfer A y, (mem_transferSpace _ _).mpr ⟨y, hy, rfl⟩,
        fun n => by linarith [hb n]⟩
    rw [hvalue] at hv
    linarith
  · rintro ⟨hx, hb⟩
    have hv : π ⬝ᵥ (fun n => r n ⬝ᵥ x n - r n ⬝ᵥ e n - income n) ≤ 0 := by
      rw [hvalue]
      linarith
    obtain ⟨m, hm, hbound⟩ := (proposition_16_9a hπ hd _).mpr hv
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace A m).mp hm
    exact ⟨y, hy, hx, fun n => by linarith [hbound n]⟩

/-- Higher income present value expands the set of consumption bundles attainable through
legitimate trading. -/
theorem incomeFeasiblePlan_monotone [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) {a b : N → ℝ}
    (hab : π ⬝ᵥ a ≤ π ⬝ᵥ b) :
    (∃ y, IncomeFeasiblePlan A r e x a y) → ∃ y, IncomeFeasiblePlan A r e x b y := by
  rw [incomeFeasiblePlan_iff hπ hd, incomeFeasiblePlan_iff hπ hd]
  exact fun h => ⟨h.1, h.2.trans (add_le_add le_rfl hab)⟩

/-- A fixed shareholder's attainable consumption set is unchanged by replacing one cleared
financing/dividend plan by another for the same operating cash flow. -/
theorem financed_shareholder_budget_independent [Nonempty N] {A : Securities N S}
    {π cash d₁ d₂ : N → ℝ} {f₁ f₂ : N → S → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (h₁ : FirmBooksClear A cash d₁ f₁) (h₂ : FirmBooksClear A cash d₂ f₂)
    (r : N → K → ℝ) (e x : N → K → ℝ) (share : ℝ) :
    (∃ y, IncomeFeasiblePlan A r e x (share • d₁) y) ↔
      ∃ y, IncomeFeasiblePlan A r e x (share • d₂) y := by
  rw [incomeFeasiblePlan_iff hπ hd, incomeFeasiblePlan_iff hπ hd]
  rw [dotProduct_smul, dotProduct_smul, firmBooksClear_modigliani_miller hπ h₁ h₂]

/-- Nonnegative initial shareholders can finance every old attainable bundle when operating
present value increases, regardless of either cleared financing plan. -/
theorem financed_shareholder_budget_monotone [Nonempty N] {A : Securities N S}
    {π c₁ c₂ d₁ d₂ : N → ℝ} {f₁ f₂ : N → S → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (h₁ : FirmBooksClear A c₁ d₁ f₁) (h₂ : FirmBooksClear A c₂ d₂ f₂)
    (hprofit : π ⬝ᵥ c₁ ≤ π ⬝ᵥ c₂) (r : N → K → ℝ) (e x : N → K → ℝ)
    {share : ℝ} (hshare : 0 ≤ share) :
    (∃ y, IncomeFeasiblePlan A r e x (share • d₁) y) →
      ∃ y, IncomeFeasiblePlan A r e x (share • d₂) y := by
  apply incomeFeasiblePlan_monotone hπ hd r e x
  rw [dotProduct_smul, dotProduct_smul, firmBooksClear_value hπ h₁,
    firmBooksClear_value hπ h₂]
  exact mul_le_mul_of_nonneg_left hprofit hshare

/-- Profit in initial-contingency units, exactly the normalized objective on pp. 426–427. -/
noncomputable def firmNetPresentProfit (π : N → ℝ) (r z : N → K → ℝ) (root : N) : ℝ :=
  (π ⬝ᵥ firmOperatingCash r z) / π root

/-- Normalization at a positive root state price preserves the exact ordering of production
profits in the Chapter 14 contingent-commodity valuation. -/
theorem firmNetPresentProfit_order (π : N → ℝ) (r z w : N → K → ℝ) (root : N)
    (hroot : 0 < π root) :
    firmNetPresentProfit π r z root ≤ firmNetPresentProfit π r w root ↔
      contingentValue (fun n k => π n * r n k) z ≤
        contingentValue (fun n k => π n * r n k) w := by
  simp only [firmNetPresentProfit, div_le_div_iff_of_pos_right hroot,
    firmOperatingCash_contingentValue]

/-- Multiplying all state prices by the same positive factor leaves the firm's normalized
profit exactly unchanged. -/
theorem firmNetPresentProfit_scale (π : N → ℝ) (r z : N → K → ℝ) (root : N)
    {a : ℝ} (ha : 0 < a) : firmNetPresentProfit (a • π) r z root =
      firmNetPresentProfit π r z root := by
  simp only [firmNetPresentProfit, smul_dotProduct, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ha.ne'

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Initial ownership, actual equity trades and redundant securities

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436. Equity differs from
zero-supply securities: initial shares are inherited at the root and actual
holdings sum to one. Subtracting the initial ownership baseline converts actual
legitimate equity trades into the existing transfer model. Actual cash receipts
split into baseline dividends and zero-value trading transfers. The full value
of legitimate equity receipts is therefore the value of initial ownership.

A separate construction adjoins fairly priced securities to an exogenous
complete market and proves exact equality of transfer spaces. No completeness
assumption about the enlarged market is introduced. These identities support,
but do not by themselves complete, the general dynamic firms theorem.
-/

namespace Kreps.TimeAndUncertainty

variable {N S F H : Type*} [Fintype N] [Fintype S] [Fintype F] [Fintype H]

/-- Combine the exogenous market and an additional security family on the same predecessor
structure. -/
def adjoinSecurities (A : Securities N S) (B : Securities N F) : Securities N (S ⊕ F) where
  predecessor := A.predecessor
  trades n := Sum.elim (A.trades n) (B.trades n)
  price n := Sum.elim (A.price n) (B.price n)
  dividend n := Sum.elim (A.dividend n) (B.dividend n)

omit [Fintype N] [Fintype S] [Fintype F] in
/-- A joint portfolio is legitimate exactly when both component portfolios are legitimate. -/
theorem adjoinSecurities_legitimate (A : Securities N S) (B : Securities N F)
    (ht : B.predecessor = A.predecessor) (y : N → S ⊕ F → ℝ) :
    Legitimate (adjoinSecurities A B) y ↔
      Legitimate A (fun n s => y n (.inl s)) ∧ Legitimate B (fun n f => y n (.inr f)) := by
  simp only [Legitimate, adjoinSecurities, inherited, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    forall_and, ht]

omit [Fintype N] in
/-- Actual cash transfers split additively across the two security families. -/
theorem adjoinSecurities_transfer (A : Securities N S) (B : Securities N F)
    (ht : B.predecessor = A.predecessor) (y : N → S ⊕ F → ℝ) :
    transfer (adjoinSecurities A B) y =
      transfer A (fun n s => y n (.inl s)) + transfer B (fun n f => y n (.inr f)) := by
  funext n
  simp [transfer, adjoinSecurities, inherited, ht, Fintype.sum_sum_type]

/-- One state-price vector pricing both families prices every legitimate combined portfolio. -/
theorem adjoinSecurities_pricing (A : Securities N S) (B : Securities N F)
    (ht : B.predecessor = A.predecessor) {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B)) :
    π ∈ PricingVectors (transferSpace (adjoinSecurities A B)) := by
  refine ⟨hA.1, ?_⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := (mem_transferSpace _ _).mp hz
  have hleg := (adjoinSecurities_legitimate A B ht y).mp hy
  rw [adjoinSecurities_transfer A B ht, dotProduct_add]
  rw [hA.2 _ ((mem_transferSpace _ _).mpr ⟨_, hleg.1, rfl⟩),
    hB.2 _ ((mem_transferSpace _ _).mpr ⟨_, hleg.2, rfl⟩), add_zero]

/-- Adding fairly priced securities to an already complete exogenous market preserves its
transfer space exactly. -/
theorem adjoinSecurities_complete [Nonempty N] (A : Securities N S) (B : Securities N F)
    (ht : B.predecessor = A.predecessor) {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) :
    transferSpace (adjoinSecurities A B) = transferSpace A := by
  apply le_antisymm
  · intro z hz
    exact (complete_mem_iff hA hd z).mpr ((adjoinSecurities_pricing A B ht hA hB).2 z hz)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace _ _).mp hz
    let v : N → S ⊕ F → ℝ := fun n => Sum.elim (y n) 0
    refine (mem_transferSpace _ _).mpr ⟨v, ?_, ?_⟩
    · apply (adjoinSecurities_legitimate A B ht v).mpr
      exact ⟨hy, legitimate_zero B⟩
    · rw [adjoinSecurities_transfer A B ht]
      change transfer A y + transfer B 0 = transfer A y
      have hz : transfer B 0 = 0 := (transferLinear B).map_zero
      rw [hz, add_zero]

/-- Shares held at the start of a contingency, using initial ownership when there is no
predecessor. -/
def initialEquityInherited (B : Securities N F) (initial : F → ℝ)
    (y : N → F → ℝ) (n : N) (f : F) : ℝ :=
  (B.predecessor n).elim (initial f) (fun m => y m f)

/-- Actual equity holdings can change only when the firm's shares trade, with initial ownership
included. -/
def LegitimateEquity (B : Securities N F) (initial : F → ℝ) (y : N → F → ℝ) : Prop :=
  ∀ n f, ¬ B.trades n f → y n f = initialEquityInherited B initial y n f

/-- Actual equity cash receipts: inherited shares collect dividends and liquidation proceeds,
and final holdings are purchased at the current quote. -/
noncomputable def initialEquityCash (B : Securities N F) (initial : F → ℝ)
    (y : N → F → ℝ) (n : N) : ℝ :=
  ∑ f, (initialEquityInherited B initial y n f * (B.price n f + B.dividend n f) -
    y n f * B.price n f)

omit [Fintype N] [Fintype F] in
/-- Subtracting the initial ownership baseline gives exactly the existing zero-endowment
legitimate-portfolio condition. -/
theorem legitimateEquity_iff (B : Securities N F) (initial : F → ℝ) (y : N → F → ℝ) :
    LegitimateEquity B initial y ↔ Legitimate B (fun n f => y n f - initial f) := by
  constructor
  · intro h n f hn
    have he := h n f hn
    dsimp [initialEquityInherited] at he
    dsimp [inherited]
    cases hp : B.predecessor n <;> simp only [hp, Option.elim_none, Option.elim_some] at he ⊢ <;>
      linarith
  · intro h n f hn
    have he := h n f hn
    dsimp [inherited] at he
    dsimp [initialEquityInherited]
    cases hp : B.predecessor n <;> simp only [hp, Option.elim_none, Option.elim_some] at he ⊢ <;>
      linarith

omit [Fintype N] in
/-- Equity cash receipts equal baseline initial-share dividends plus the cash transfer from
deviations in holdings. -/
theorem initialEquityCash_decomposition (B : Securities N F) (initial : F → ℝ)
    (y : N → F → ℝ) (n : N) :
    initialEquityCash B initial y n = (∑ f, initial f * B.dividend n f) +
      transfer B (fun m f => y m f - initial f) n := by
  simp only [initialEquityCash, transfer, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  dsimp [initialEquityInherited, inherited]
  cases B.predecessor n <;> simp only [Option.elim_none, Option.elim_some] <;> ring

/-- At fair prices, the present value of any legitimate equity trading plan equals the dividend
value of initial ownership. -/
theorem initialEquityCash_value (B : Securities N F) (initial : F → ℝ)
    (y : N → F → ℝ) {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace B))
    (hy : LegitimateEquity B initial y) :
    π ⬝ᵥ initialEquityCash B initial y = ∑ f, initial f * (π ⬝ᵥ (fun n => B.dividend n f)) := by
  have htrans := hπ.2 _ ((mem_transferSpace B _).mpr
    ⟨_, (legitimateEquity_iff B initial y).mp hy, rfl⟩)
  have he : initialEquityCash B initial y = (fun n => ∑ f, initial f * B.dividend n f) +
      transfer B (fun m f => y m f - initial f) :=
    funext (initialEquityCash_decomposition B initial y)
  rw [he, dotProduct_add, htrans, add_zero]
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro n _
  ring

omit [Fintype N] [Fintype F] in
/-- When initial owners hold the entire firm, actual equity supply one is equivalent to zero-sum
deviations from their initial positions. -/
theorem equity_supply_one_iff (initial : H → F → ℝ) (hinit : ∀ f, ∑ h, initial h f = 1)
    (y : H → N → F → ℝ) :
    (∀ n f, ∑ h, y h n f = 1) ↔ ∀ n f, ∑ h, (y h n f - initial h f) = 0 := by
  simp only [Finset.sum_sub_distrib, hinit, sub_eq_zero]

omit [Fintype N] [Fintype F] in
/-- Keeping the initial ownership shares at all contingencies is a legitimate equity strategy. -/
theorem initialEquity_constant_legitimate (B : Securities N F) (initial : F → ℝ) :
    LegitimateEquity B initial (fun _ => initial) := by
  apply (legitimateEquity_iff B initial _).mpr
  simp only [sub_self]
  change Legitimate B 0
  exact legitimate_zero B

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two exact financing and equity plans for one productive firm

Kreps I, pp. 426–427 and Problem 16.15, p. 436. A concrete witness uses the
already verified two-state bond/Arrow market with state prices (1,1/2,1/2).
The operating cash flow is (-1,2,2). Borrowing one bond produces dividends
(0,1,1); borrowing two bonds and buying two Arrow claims instead produces
(0,2,0). Both plans are legitimate and clear all firm books, have nonnegative
dividends and present value one. Both corresponding equities have fair initial
quote one, and adjoining either preserves the original market's completeness.
`ProductionEquilibriumExample` extends both financing plans to full EPPPEs.
-/

namespace Kreps.TimeAndUncertainty

/-- Borrow one unit in the existing complete bond/Arrow market to finance input one and output
two in each terminal state; shareholders receive one in each state. -/
theorem borrowing_finances_production :
    FirmBooksClear (twoStateBondArrow (1 / 2)) ![-1, 2, 2] ![0, 1, 1]
      (fun _ => ![-1, 0]) := by
  refine ⟨twoStateBondArrow_constant_legitimate _ _, ?_, ?_⟩
  · intro n
    fin_cases n <;> norm_num
  · intro n
    rw [twoStateBondArrow_transfer]
    fin_cases n <;> norm_num

/-- Borrow two bonds and buy two Arrow claims for the same production; shareholders instead
receive two only in the first terminal state. -/
theorem state_debt_finances_production :
    FirmBooksClear (twoStateBondArrow (1 / 2)) ![-1, 2, 2] ![0, 2, 0]
      (fun _ => ![-2, 2]) := by
  refine ⟨twoStateBondArrow_constant_legitimate _ _, ?_, ?_⟩
  · intro n
    fin_cases n <;> norm_num
  · intro n
    rw [twoStateBondArrow_transfer]
    fin_cases n <;> norm_num

/-- Actual firm equity trades initially, is quoted at one, and pays the specified terminal
dividends. -/
def financedExampleEquity (d : Fin 3 → ℝ) : Securities (Fin 3) Unit where
  predecessor := twoTerminalTree.predecessor
  trades n _ := n = 0
  price n _ := if n = 0 then 1 else 0
  dividend n _ := d n

/-- Either example dividend pattern is priced at one by the same positive state-price vector
(1,1/2,1/2). -/
theorem financedExampleEquity_pricing (d : Fin 3 → ℝ) (hd : d 1 + d 2 = 2) :
    ![1, (1 / 2 : ℝ), 1 / 2] ∈ PricingVectors (transferSpace (financedExampleEquity d)) := by
  apply presentValue_pricing twoTerminalTree _ rfl (by
    intro n
    fin_cases n <;> norm_num)
  intro n s hn
  change n = 0 at hn
  subst n
  have hr (m : Fin 3) : 0 ∈ ancestry twoTerminalTree m := root_mem_ancestry _ _
  norm_num [financedExampleEquity, presentValuePrice, futureDividendValue,
    StrictDescendant, hr, Fin.sum_univ_succ]
  linarith

/-- Adding either endogenous equity payout to the existing complete exogenous market preserves
transfer dimension two. -/
theorem financedExampleEquity_complete (d : Fin 3 → ℝ) (hd : d 1 + d 2 = 2) :
    Module.finrank ℝ (transferSpace
      (adjoinSecurities (twoStateBondArrow (1 / 2)) (financedExampleEquity d))) = 2 := by
  have hA : ![1, (1 / 2 : ℝ), 1 / 2] ∈ PricingVectors
      (transferSpace (twoStateBondArrow (1 / 2))) := by
    convert twoStateBondArrow_pricing (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  have hc := twoStateBondArrow_complete (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [adjoinSecurities_complete (twoStateBondArrow (1 / 2)) (financedExampleEquity d)
    rfl hA (financedExampleEquity_pricing d hd) hc]
  simpa using hc

/-- Both explicit financing plans and the common operating cash flow have exact present value
one. -/
theorem financedExample_dividend_values :
    ![1, (1 / 2 : ℝ), 1 / 2] ⬝ᵥ ![-1, 2, 2] = 1 ∧
    ![1, (1 / 2 : ℝ), 1 / 2] ⬝ᵥ ![0, 1, 1] = 1 ∧
    ![1, (1 / 2 : ℝ), 1 / 2] ⬝ᵥ ![0, 2, 0] = 1 := by
  norm_num [dotProduct, Fin.sum_univ_succ]

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Full household budgets with initial equity

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436.

Exact household-budget equivalence uses the existing Chapter 14 economy and its ownership and
wealth definitions.
-/

namespace Kreps.TimeAndUncertainty

variable {N S F K H : Type*} [Fintype N] [Fintype S] [Fintype F] [Fintype K] [Fintype H]

/-- A household trades exogenous securities and actual firm shares, including its initial
ownership in each local consumption budget. -/
def FirmConsumerPlan (A : Securities N S) (B : Securities N F) (r : N → K → ℝ)
    (e x : N → K → ℝ) (initial : F → ℝ) (y : N → S → ℝ) (stock : N → F → ℝ) : Prop :=
  LegitimateEquity B initial stock ∧
    IncomeFeasiblePlan A r e x (initialEquityCash B initial stock) y

/-- Complete exogenous markets consolidate the full household budget, including arbitrary
legitimate equity trading, into endowment and initial dividend wealth. -/
theorem firmConsumerPlan_iff [Nonempty N] {A : Securities N S} {B : Securities N F}
    {π : N → ℝ} (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) (initial : F → ℝ) :
    (∃ y stock, FirmConsumerPlan A B r e x initial y stock) ↔ NonnegativeBundle x ∧
      contingentValue (fun n k => π n * r n k) x ≤
        contingentValue (fun n k => π n * r n k) e +
          ∑ f, initial f * (π ⬝ᵥ (fun n => B.dividend n f)) := by
  constructor
  · rintro ⟨y, stock, hstock, hy⟩
    have h := (incomeFeasiblePlan_iff hA hd r e x _).mp ⟨y, hy⟩
    rw [initialEquityCash_value B initial stock hB hstock] at h
    exact h
  · rintro ⟨hx, hbudget⟩
    have hstock := initialEquity_constant_legitimate B initial
    have hbudget' : NonnegativeBundle x ∧
        contingentValue (fun n k => π n * r n k) x ≤
          contingentValue (fun n k => π n * r n k) e +
            π ⬝ᵥ initialEquityCash B initial (fun _ => initial) := by
      rw [initialEquityCash_value B initial _ hB hstock]
      exact ⟨hx, hbudget⟩
    obtain ⟨y, hy⟩ := (incomeFeasiblePlan_iff hA hd r e x _).mpr hbudget'
    exact ⟨y, (fun _ => initial), hstock, hy⟩

/-- Cleared firm books replace dividend wealth by the present value of actual production. -/
theorem firmConsumerPlan_production_iff [Nonempty N] {A : Securities N S}
    {B : Securities N F} {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) (initial : F → ℝ)
    (z : F → N → K → ℝ) (finance : F → N → S → ℝ)
    (hf : ∀ f, FirmBooksClear A (firmOperatingCash r (z f)) (fun n => B.dividend n f)
      (finance f)) :
    (∃ y stock, FirmConsumerPlan A B r e x initial y stock) ↔ NonnegativeBundle x ∧
      contingentValue (fun n k => π n * r n k) x ≤
        contingentValue (fun n k => π n * r n k) e +
          ∑ f, initial f * contingentValue (fun n k => π n * r n k) (z f) := by
  rw [firmConsumerPlan_iff hA hB hd]
  simp_rw [firmBooksClear_value hA (hf _), firmOperatingCash_contingentValue]

open Kreps.TimeAndUncertainty.GeneralEquilibrium

/-- The dynamic household budget is exactly the attributed Chapter 14 budget, with the original
economy, ownership shares and endogenous profit income. -/
theorem firmConsumerPlan_walrasian_budget [Nonempty N] (E : Economy H F (Fintype.card (N × K)))
    {A : Securities N S} {B : Securities N F} {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hX : ∀ h, E.consumption h = Set.Ici 0) (r : N → K → ℝ)
    (z : F → Fin (Fintype.card (N × K)) → ℝ) (finance : F → N → S → ℝ)
    (hf : ∀ f, FirmBooksClear A (firmOperatingCash r (relabelConsumption.symm (z f)))
      (fun n => B.dividend n f) (finance f))
    (h : H) (x : Fin (Fintype.card (N × K)) → ℝ) :
    (∃ y stock, FirmConsumerPlan A B r (relabelConsumption.symm (E.endowment h))
      (relabelConsumption.symm x) (E.share h) y stock) ↔
    x ∈ E.consumption h ∧ relabelConsumption (fun n k => π n * r n k) ⬝ᵥ x ≤
      wealth E (relabelConsumption (fun n k => π n * r n k)) z h := by
  rw [firmConsumerPlan_production_iff hA hB hd r _ _ _ _ finance hf]
  have hv (v : Fin (Fintype.card (N × K)) → ℝ) :
      contingentValue (fun n k => π n * r n k) (relabelConsumption.symm v) =
        relabelConsumption (fun n k => π n * r n k) ⬝ᵥ v := by
    rw [← contingentValue_relabel, Equiv.apply_symm_apply]
  have hn : NonnegativeBundle (relabelConsumption.symm x) ↔ x ∈ E.consumption h := by
    rw [← relabelConsumption_nonnegative, Equiv.apply_symm_apply, hX]
    rfl
  simp only [hn, hv, wealth]


/-- Increasing every firm's operating present value weakly expands every initial owner's
attainable consumption set, for any cleared financing plans and fairly priced equity. -/
theorem initial_shareholder_profit_monotone [Nonempty N]
    (E : Economy H F (Fintype.card (N × K))) {A : Securities N S}
    {B₁ B₂ : Securities N F} {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB₁ : π ∈ PricingVectors (transferSpace B₁))
    (hB₂ : π ∈ PricingVectors (transferSpace B₂))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (z₁ z₂ : F → N → K → ℝ)
    (finance₁ finance₂ : F → N → S → ℝ)
    (hf₁ : ∀ f, FirmBooksClear A (firmOperatingCash r (z₁ f))
      (fun n => B₁.dividend n f) (finance₁ f))
    (hf₂ : ∀ f, FirmBooksClear A (firmOperatingCash r (z₂ f))
      (fun n => B₂.dividend n f) (finance₂ f))
    (hz : ∀ f, contingentValue (fun n k => π n * r n k) (z₁ f) ≤
      contingentValue (fun n k => π n * r n k) (z₂ f)) (h : H) (v : N → K → ℝ) :
    (∃ y stock, FirmConsumerPlan A B₁ r (relabelConsumption.symm (E.endowment h))
      v (E.share h) y stock) →
    ∃ y stock, FirmConsumerPlan A B₂ r (relabelConsumption.symm (E.endowment h))
      v (E.share h) y stock := by
  rw [firmConsumerPlan_production_iff hA hB₁ hd r _ _ _ z₁ finance₁ hf₁,
    firmConsumerPlan_production_iff hA hB₂ hd r _ _ _ z₂ finance₂ hf₂]
  rintro ⟨hv, hb⟩
  refine ⟨hv, hb.trans (add_le_add (le_refl _) ?_)⟩
  exact Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hz f) (E.share_nonneg h f)

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dynamic production equilibrium

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436.

Firms clear their books contingency by contingency. Actual equity holdings have supply one;
exogenous financial positions clear jointly across firms and consumers. The forward
correspondence uses the original Chapter 14 equilibrium definition.
-/

namespace Kreps.TimeAndUncertainty

variable {N S F K H : Type*} [Fintype N] [Fintype S] [Fintype F] [Fintype K] [Fintype H]

open Kreps.TimeAndUncertainty.GeneralEquilibrium

variable (E : Economy H F (Fintype.card (N × K))) (T : EventTree N)
  (A : Securities N S) (B : Securities N F) (π : N → ℝ) (r : N → K → ℝ)
  (x : H → Fin (Fintype.card (N × K)) → ℝ) (z : F → Fin (Fintype.card (N × K)) → ℝ)
  (finance : F → N → S → ℝ) (consumerFinance : H → N → S → ℝ)
  (stock : H → N → F → ℝ)

/-- The production EPPPE of pp. 426–427: legitimate financing with balanced books, endogenous
fairly priced equity, initial ownership, global optimization, goods clearing, joint
financial clearing, and equity supply one. -/
structure ProductionEPPPE : Prop where
  financial_predecessor : A.predecessor = T.predecessor
  equity_predecessor : B.predecessor = T.predecessor
  equity_trades : ∀ n f, B.trades n f ↔ ¬ Terminal T n
  spot_nonnegative : ∀ n k, 0 ≤ r n k
  financial_pricing : π ∈ PricingVectors (transferSpace A)
  equity_pricing : π ∈ PricingVectors (transferSpace B)
  firm_feasible : ∀ f, z f ∈ E.production f
  firm_financed : ∀ f, FirmBooksClear A (firmOperatingCash r (relabelConsumption.symm (z f)))
    (fun n => B.dividend n f) (finance f)
  firm_optimal : ∀ f v, v ∈ E.production f →
    firmNetPresentProfit π r (relabelConsumption.symm v) T.root ≤
      firmNetPresentProfit π r (relabelConsumption.symm (z f)) T.root
  consumer_feasible : ∀ h, FirmConsumerPlan A B r (relabelConsumption.symm (E.endowment h))
    (relabelConsumption.symm (x h)) (E.share h) (consumerFinance h) (stock h)
  consumer_optimal : ∀ h v y shares,
    FirmConsumerPlan A B r (relabelConsumption.symm (E.endowment h))
      (relabelConsumption.symm v) (E.share h) y shares → E.utility h v ≤ E.utility h (x h)
  goods_clearing : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i
  financial_clearing : ∀ n s, (∑ h, consumerFinance h n s) + (∑ f, finance f n s) = 0
  equity_clearing : ∀ n f, ∑ h, stock h n f = 1

/-- Every complete-market production EPPPE is a Walrasian equilibrium of the original Chapter 14
economy at state-price-weighted spot prices. -/
theorem productionEPPPE_to_walrasian
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hX : ∀ h, E.consumption h = Set.Ici 0) :
    WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z := by
  let : Nonempty N := ⟨T.root⟩
  have hb (h : H) (v : Fin (Fintype.card (N × K)) → ℝ) :=
    firmConsumerPlan_walrasian_budget E he.financial_pricing he.equity_pricing hd hX r z finance
      he.firm_financed h v
  have hfeas (h : H) := (hb h (x h)).mp
    ⟨consumerFinance h, stock h, he.consumer_feasible h⟩
  refine ⟨fun h => (hfeas h).1, fun h => (hfeas h).2, ?_, he.firm_feasible, ?_,
    he.goods_clearing⟩
  · intro h v hv hbudget
    obtain ⟨y, shares, hy⟩ := (hb h v).mpr ⟨hv, hbudget⟩
    exact he.consumer_optimal h v y shares hy
  · intro f v hv
    have h := (firmNetPresentProfit_order π r _ _ T.root
      (he.financial_pricing.1 T.root)).mp (he.firm_optimal f v hv)
    simpa only [← contingentValue_relabel, Equiv.apply_symm_apply] using h

/-- In a production EPPPE, each traded equity quote is the present value of its future
dividends, as required on p. 427. -/
theorem productionEPPPE_equity_quotes
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock) (n : N)
    (hn : ¬ Terminal T n) (f : F) : B.price n f = presentValuePrice T B π n f :=
  lemma_16_11a_formula T B he.equity_predecessor he.equity_pricing
    ((he.equity_trades n f).mpr hn)

/-- Local insatiability and complementary slackness give exact spot-value clearing at every
contingency, even when zero-price goods may be freely disposed of. -/
theorem production_spot_value_clearing
    (he : WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z)
    (hπ : ∀ n, 0 < π n) (hr : ∀ n k, 0 ≤ r n k)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (n : N) :
    (∑ h, firmOperatingCash r (relabelConsumption.symm (x h)) n) =
      (∑ h, firmOperatingCash r (relabelConsumption.symm (E.endowment h)) n) +
        ∑ f, firmOperatingCash r (relabelConsumption.symm (z f)) n := by
  have hp : ∀ i, 0 ≤ relabelConsumption (fun n k => π n * r n k) i := by
    intro i
    exact mul_nonneg (hπ _).le (hr _ _)
  have hk (k : K) : r n k *
      ((∑ h, E.endowment h (stampedCommodity N K (n, k))) +
        (∑ f, z f (stampedCommodity N K (n, k))) -
          ∑ h, x h (stampedCommodity N K (n, k))) = 0 := by
    have hc := equilibrium_complementarity he hp hu (stampedCommodity N K (n, k))
    simp only [relabelConsumption, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      excessSupply] at hc
    apply (mul_eq_zero.mp (show π n * (r n k * _) = 0 by
      simpa only [mul_assoc] using hc)).resolve_left (hπ n).ne'
  simp only [firmOperatingCash, dotProduct, relabelConsumption, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun h k => r n k * _),
    Finset.sum_comm (f := fun f k => r n k * _), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hh := hk k
  simp only [mul_sub, mul_add, Finset.mul_sum] at hh
  linarith

open Classical in
/-- Equities trade at every nonterminal node and quote the present value of future dividends. -/
noncomputable def firmEquityMarket (dividend : F → N → ℝ) : Securities N F where
  predecessor := T.predecessor
  trades n _ := ¬ Terminal T n
  dividend n f := dividend f n
  price n f := (∑ m, if StrictDescendant T n m then π m * dividend f m else 0) / π n

/-- Present-value equity quotes share the exogenous market's positive state prices. -/
theorem firmEquityMarket_pricing (dividend : F → N → ℝ) (hp : ∀ n, 0 < π n) :
    π ∈ PricingVectors (transferSpace (firmEquityMarket T π dividend)) := by
  apply presentValue_pricing T _ rfl hp
  intro n f _
  rfl

omit [Fintype N] in
/-- Retaining initial ownership yields exactly initial-share-weighted dividends at each node. -/
theorem initialEquityCash_constant (B : Securities N F) (initial : F → ℝ) (n : N) :
    initialEquityCash B initial (fun _ => initial) n = ∑ f, initial f * B.dividend n f := by
  rw [initialEquityCash_decomposition]
  have hz : (fun (_ : N) (f : F) => initial f - initial f) = 0 := by ext; simp
  rw [hz]
  have ht : transfer B 0 = 0 := (transferLinear B).map_zero
  rw [ht, Pi.zero_apply, add_zero]



end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Production equilibrium correspondence and financing invariance

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436.

The reverse direction constructs jointly clearing portfolios for consumers and firms. Arbitrary
nonnegative dividends of the right present value are supported. Any specified financing plan
can then be retained by moving a zero-transfer portfolio to a household. This proves allocation
equivalence and financing/dividend invariance; `SubsequentOwners` proves the separate
technology qualification.
-/

namespace Kreps.TimeAndUncertainty

variable {N S F K H : Type*} [Fintype N] [Fintype S] [Fintype F] [Fintype K] [Fintype H]

open Kreps.TimeAndUncertainty.GeneralEquilibrium

variable (E : Economy H F (Fintype.card (N × K))) (T : EventTree N)
  (A : Securities N S) (B : Securities N F) (π : N → ℝ) (r : N → K → ℝ)
  (x : H → Fin (Fintype.card (N × K)) → ℝ) (z : F → Fin (Fintype.card (N × K)) → ℝ)
  (finance : F → N → S → ℝ) (consumerFinance : H → N → S → ℝ)
  (stock : H → N → F → ℝ)

/-- Any nonnegative dividend schedules with the correct production value implement a Walrasian
allocation as a production EPPPE. Consumer and firm portfolios are chosen jointly to clear
every financial market. -/
theorem walrasian_to_productionEPPPE [Nonempty H]
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hr : ∀ n k, 0 ≤ r n k) (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (he : WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z)
    (dividend : F → N → ℝ) (hδ : ∀ f n, 0 ≤ dividend f n)
    (hvalue : ∀ f, π ⬝ᵥ dividend f =
      π ⬝ᵥ firmOperatingCash r (relabelConsumption.symm (z f))) :
    ∃ finance consumerFinance, ProductionEPPPE E T A (firmEquityMarket T π dividend)
      π r x z finance consumerFinance (fun h _ => E.share h) := by
  classical
  let : Nonempty N := ⟨T.root⟩
  let cash (v : Fin (Fintype.card (N × K)) → ℝ) :=
    firmOperatingCash r (relabelConsumption.symm v)
  have hv (v : Fin (Fintype.card (N × K)) → ℝ) :
      π ⬝ᵥ cash v = relabelConsumption (fun n k => π n * r n k) ⬝ᵥ v := by
    rw [firmOperatingCash_contingentValue, ← contingentValue_relabel, Equiv.apply_symm_apply]
  let income : H → N → ℝ := fun h n => ∑ f, E.share h f * dividend f n
  have hinc (h : H) : π ⬝ᵥ income h =
      ∑ f, E.share h f * (π ⬝ᵥ cash (z f)) := by
    simp only [income, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    calc
      _ = E.share h f * (π ⬝ᵥ dividend f) := by
        simp only [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = _ := by rw [hvalue]; simp only [dotProduct, Finset.mul_sum, cash]
  let m : H ⊕ F → N → ℝ := Sum.elim
    (fun h => cash (x h) - cash (E.endowment h) - income h)
    (fun f => dividend f - cash (z f))
  let L : tradingSpace A →ₗ[ℝ] (N → ℝ) :=
    (transferLinear A).comp (tradingSpace A).subtype
  have hm : ∀ i, m i ∈ LinearMap.range L := by
    intro i
    have hz : π ⬝ᵥ m i = 0 := by
      cases i with
      | inl h =>
        change π ⬝ᵥ (cash (x h) - cash (E.endowment h) - income h) = 0
        rw [dotProduct_sub, dotProduct_sub, hinc]
        simp_rw [hv]
        have hb := proposition_14_4b he (hu h)
        dsimp [wealth] at hb
        linarith
      | inr f =>
        change π ⬝ᵥ (dividend f - cash (z f)) = 0
        rw [dotProduct_sub, hvalue, sub_self]
    obtain ⟨v, hleg, htrans⟩ := (mem_transferSpace A _).mp
      ((complete_mem_iff hA hd _).mpr hz)
    exact ⟨⟨v, hleg⟩, htrans⟩
  have hsum : ∑ i, m i = 0 := by
    funext n
    have hi : ∑ h, income h n = ∑ f, dividend f n := by
      dsimp [income]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_mul, E.share_sum, one_mul]
    have hc := production_spot_value_clearing E π r x z he hA.1 hr hu n
    simp only [Fintype.sum_sum_type, Finset.sum_apply, m, Sum.elim_inl, Sum.elim_inr,
      Pi.sub_apply, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [hi]
    change ((∑ h, cash (x h) n) - (∑ h, cash (E.endowment h) n) -
      (∑ f, dividend f n)) + ((∑ f, dividend f n) - ∑ f, cash (z f) n) = 0
    linarith
  obtain ⟨v, htrans, hclear⟩ := zeroSum_preimages L m hm hsum
  let finance : F → N → S → ℝ := fun f => (v (Sum.inr f)).val
  let cons : H → N → S → ℝ := fun h => (v (Sum.inl h)).val
  have hf : ∀ f, FirmBooksClear A (cash (z f)) (dividend f) (finance f) := by
    intro f
    refine ⟨(v (Sum.inr f)).property, hδ f, ?_⟩
    intro n
    have ht : transfer A (finance f) = dividend f - cash (z f) := htrans (Sum.inr f)
    rw [ht, Pi.sub_apply]
    ring
  have hB := firmEquityMarket_pricing T π dividend hA.1
  refine ⟨finance, cons, hp, rfl, fun _ _ => Iff.rfl, hr, hA, hB,
    he.production_mem, hf, ?_, ?_, ?_, he.clearing, ?_, ?_⟩
  · intro f w hw
    apply (firmNetPresentProfit_order π r _ _ T.root (hA.1 T.root)).mpr
    simpa only [← contingentValue_relabel, Equiv.apply_symm_apply] using he.firm_optimal f w hw
  · intro h
    refine ⟨initialEquity_constant_legitimate _ _, (v (Sum.inl h)).property, ?_, ?_⟩
    · rw [← relabelConsumption_nonnegative, Equiv.apply_symm_apply]
      simpa only [hX, Set.mem_Ici] using he.consumption_mem h
    · intro n
      rw [initialEquityCash_constant]
      have ht : transfer A (cons h) = cash (x h) - cash (E.endowment h) - income h :=
        htrans (Sum.inl h)
      rw [ht]
      change cash (x h) n ≤ cash (E.endowment h) n + income h n +
        (cash (x h) n - cash (E.endowment h) n - income h n)
      linarith
  · intro h w y shares hw
    have hb := (firmConsumerPlan_walrasian_budget E hA hB hd hX r z finance hf h w).mp
      ⟨y, shares, hw⟩
    exact he.consumer_optimal h w hb.1 hb.2
  · intro n s
    have hc := congrArg (fun w : tradingSpace A => w.val n s) hclear
    simpa only [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum,
      Finset.sum_apply, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply] using hc
  · intro n f
    exact E.share_sum f



open Classical in
/-- When zero production is feasible, the entire firm value can be distributed at any selected
contingency, in particular a terminal node. -/
theorem productionEPPPE_single_payout [Nonempty H]
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hr : ∀ n k, 0 ≤ r n k) (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (he : WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z)
    (h0 : ∀ f, 0 ∈ E.production f) (payout : N) :
    ∃ finance consumerFinance, ProductionEPPPE E T A
      (firmEquityMarket T π (fun f => Pi.single payout
        ((π ⬝ᵥ firmOperatingCash r (relabelConsumption.symm (z f))) / π payout)))
      π r x z finance consumerFinance (fun h _ => E.share h) := by
  apply walrasian_to_productionEPPPE E T A π r x z hp hA hd hr hX hu he
  · intro f n
    have hv : 0 ≤ π ⬝ᵥ firmOperatingCash r (relabelConsumption.symm (z f)) := by
      rw [firmOperatingCash_contingentValue, ← contingentValue_relabel, Equiv.apply_symm_apply]
      exact equilibrium_profit_nonneg he (h0 f)
    by_cases hn : n = payout <;> simp [hn, div_nonneg hv (hA.1 payout).le]
  · intro f
    simp [dotProduct_single, mul_div_cancel₀ _ (hA.1 payout).ne']

/-- At fixed complete exogenous security prices and nonnegative spot prices, production EPPPE
allocations are exactly the original Walrasian allocations. -/
theorem productionEPPPE_allocation_iff [Nonempty H]
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hr : ∀ n k, 0 ≤ r n k) (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f) :
    (∃ B finance consumerFinance stock,
      ProductionEPPPE E T A B π r x z finance consumerFinance stock) ↔
    WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z := by
  constructor
  · rintro ⟨B, finance, cons, stock, he⟩
    exact productionEPPPE_to_walrasian E T A B π r x z finance cons stock he hd hX
  · intro he
    obtain ⟨payout, _⟩ := terminal_descendant T T.root
    obtain ⟨finance, cons, hf⟩ :=
      productionEPPPE_single_payout E T A π r x z hp hA hd hr hX hu he h0 payout.val
    exact ⟨_, finance, cons, _, hf⟩

/-- Changing dividend timing or contingency while preserving present value preserves the
equilibrium consumption and production allocation at fixed spot and exogenous security
prices. -/
theorem productionEPPPE_dividend_invariance [Nonempty H]
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (dividend : F → N → ℝ) (hδ : ∀ f n, 0 ≤ dividend f n)
    (hv : ∀ f, π ⬝ᵥ dividend f = π ⬝ᵥ (fun n => B.dividend n f)) :
    ∃ finance' cons', ProductionEPPPE E T A (firmEquityMarket T π dividend)
      π r x z finance' cons' (fun h _ => E.share h) := by
  apply walrasian_to_productionEPPPE E T A π r x z he.financial_predecessor
    he.financial_pricing hd he.spot_nonnegative hX hu
    (productionEPPPE_to_walrasian E T A B π r x z finance consumerFinance stock he hd hX)
    dividend hδ
  intro f
  exact (hv f).trans (firmBooksClear_value he.financial_pricing (he.firm_financed f))

/-- **Problem 16.15, p. 436 (allocation correspondence):** primitive Assumption 16.1 derives
nonnegative spot prices and implements every original Walrasian allocation in the dynamic
firms model. -/
theorem problem_16_15_allocations [Nonempty H]
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (h0 : ∀ f, 0 ∈ E.production f) {w : K}
    (hu : ProductionRegularConsumers E (stampedWheat (N := N) w))
    (p : Fin (Fintype.card (N × K)) → ℝ)
    (he : WalrasianEquilibrium E p x z) :
    ∃ r B finance consumerFinance stock,
      ProductionEPPPE E T A B π r x z finance consumerFinance stock ∧
        relabelConsumption (fun n k => π n * r n k) = p := by
  classical
  let r : N → K → ℝ := fun n k => p (stampedCommodity N K (n, k)) / π n
  have hprice : relabelConsumption (fun n k => π n * r n k) = p := by
    funext i
    simp [relabelConsumption, r, mul_div_cancel₀ _ (hA.1 _).ne']
  have hpnonneg := (production_equilibrium_consequences he hu).1
  have hr : ∀ n k, 0 ≤ r n k := fun n k => div_nonneg (hpnonneg _) (hA.1 n).le
  obtain ⟨B, finance, cons, stock, hf⟩ :=
    (productionEPPPE_allocation_iff E T A π r x z hp hA hd hr
      (fun h => (hu.1 h).1) (fun h => (hu.1 h).2.2.2) h0).mpr (hprice.symm ▸ he)
  exact ⟨r, B, finance, cons, stock, hf, hprice⟩



/-- Any specified financing portfolio clearing the same firm books can be retained in
equilibrium by reallocating a zero-transfer portfolio to a household; equity holdings and
real allocations are unchanged. -/
theorem productionEPPPE_replace_finance [Nonempty H]
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock)
    (finance' : F → N → S → ℝ)
    (hf : ∀ f, FirmBooksClear A (firmOperatingCash r (relabelConsumption.symm (z f)))
      (fun n => B.dividend n f) (finance' f)) :
    ∃ cons', ProductionEPPPE E T A B π r x z finance' cons' stock := by
  classical
  obtain ⟨h₀⟩ := ‹Nonempty H›
  let d : N → S → ℝ := ∑ f, (finance f - finance' f)
  have hd : Legitimate A d := (tradingSpace A).sum_mem fun f _ =>
    (tradingSpace A).sub_mem (he.firm_financed f).1 (hf f).1
  have ht : transfer A d = 0 := by
    change transferLinear A (∑ f, (finance f - finance' f)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro f _
    rw [map_sub]
    funext n
    change transfer A (finance f) n - transfer A (finance' f) n = 0
    linarith [(he.firm_financed f).2.2 n, (hf f).2.2 n]
  let cons' : H → N → S → ℝ := fun h => consumerFinance h + if h = h₀ then d else 0
  have hc : ∀ h, FirmConsumerPlan A B r (relabelConsumption.symm (E.endowment h))
      (relabelConsumption.symm (x h)) (E.share h) (cons' h) (stock h) := by
    intro h
    have ho := he.consumer_feasible h
    refine ⟨ho.1, ?_, ho.2.2.1, ?_⟩
    · apply (tradingSpace A).add_mem ho.2.1
      split_ifs
      · exact hd
      · exact (tradingSpace A).zero_mem
    · have htrans : transfer A (cons' h) = transfer A (consumerFinance h) := by
        change transferLinear A (consumerFinance h + _) = _
        rw [map_add]
        by_cases hh : h = h₀
        · rw [ite_eq_left hh]
          change transfer A (consumerFinance h) + transfer A d = _
          rw [ht, add_zero]
        · rw [ite_eq_right hh, map_zero, add_zero]
          rfl
      intro n
      rw [htrans]
      exact ho.2.2.2 n
  refine ⟨cons', he.financial_predecessor, he.equity_predecessor, he.equity_trades,
    he.spot_nonnegative, he.financial_pricing, he.equity_pricing, he.firm_feasible,
    hf, he.firm_optimal, hc, he.consumer_optimal, he.goods_clearing, ?_, he.equity_clearing⟩
  intro n s
  have hsum : ∑ h, cons' h = (∑ h, consumerFinance h) + d := by
    simp [cons', Finset.sum_add_distrib]
  have hs := congrArg (fun y : N → S → ℝ => y n s) hsum
  simp only [Finset.sum_apply, Pi.add_apply, d, Pi.sub_apply] at hs
  rw [Finset.sum_sub_distrib] at hs
  linarith [he.financial_clearing n s]

/-- **General-equilibrium Modigliani–Miller, p. 427:** any specified book-clearing financing and
dividend plans support the same real allocation at fixed spot and exogenous security prices,
with equity repriced by present value. -/
theorem productionEPPPE_modigliani_miller [Nonempty H]
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (dividend : F → N → ℝ) (finance' : F → N → S → ℝ)
    (hf : ∀ f, FirmBooksClear A (firmOperatingCash r (relabelConsumption.symm (z f)))
      (dividend f) (finance' f)) :
    ∃ cons', ProductionEPPPE E T A (firmEquityMarket T π dividend)
      π r x z finance' cons' (fun h _ => E.share h) := by
  obtain ⟨fin, cons, hnew⟩ := productionEPPPE_dividend_invariance E T A B π r x z
    finance consumerFinance stock he hd hX hu dividend (fun f => (hf f).2.1)
    (fun f => (firmBooksClear_value he.financial_pricing (hf f)).trans
      (firmBooksClear_value he.financial_pricing (he.firm_financed f)).symm)
  exact productionEPPPE_replace_finance E T A _ π r x z fin cons _ hnew finance' hf

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two financed production equilibria

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436. A concrete witness
extends the existing firm-financing examples to full production equilibria.
The same firm output (-1,2,2) and consumption (1,4,4) are supported by both
financing/dividend plans. This exercises the reverse equilibrium construction,
joint clearing, initial ownership, and retention of specified firm portfolios.
-/

namespace Kreps.TimeAndUncertainty
open Kreps.TimeAndUncertainty.GeneralEquilibrium

/-- State-price-weighted spot prices (1,1/2,1/2), in the existing stamped-commodity enumeration. -/
noncomputable def financingExamplePrice : Fin (Fintype.card (Fin 3 × Unit)) → ℝ :=
  relabelConsumption (fun n (_ : Unit) => ![1, (1 / 2 : ℝ), 1 / 2] n)

/-- The productive plan uses one unit initially and delivers two units in each terminal state. -/
noncomputable def financingExampleOutput : Fin (Fintype.card (Fin 3 × Unit)) → ℝ :=
  relabelConsumption (fun n (_ : Unit) => ![-1, (2 : ℝ), 2] n)

/-- One consumer owns one firm, has endowment two at each node, linear strictly increasing
utility, and technology consisting of inactivity or the specified productive plan. -/
noncomputable def financingExampleEconomy : Economy Unit Unit (Fintype.card (Fin 3 × Unit)) where
  consumption _ := Set.Ici 0
  utility _ v := financingExamplePrice ⬝ᵥ v
  endowment _ _ := 2
  endowment_mem _ := by intro i; norm_num
  production _ := {0, financingExampleOutput}
  production_nonempty _ := ⟨0, by simp⟩
  share _ _ := 1
  share_nonneg _ _ := by norm_num
  share_sum _ := by simp

/-- The productive plan earns present-value profit one. -/
theorem financingExample_profit : financingExamplePrice ⬝ᵥ financingExampleOutput = 1 := by
  rw [financingExamplePrice, financingExampleOutput, contingentValue_relabel]
  norm_num [contingentValue, dotProduct, Fin.sum_univ_succ]

/-- The original Chapter 14 equilibrium has production (-1,2,2), consumption (1,4,4), and prices
(1,1/2,1/2). -/
theorem financingExample_walrasian : WalrasianEquilibrium financingExampleEconomy
    financingExamplePrice (fun _ => (fun _ => 2) + financingExampleOutput)
    (fun _ => financingExampleOutput) := by
  have hw : wealth financingExampleEconomy financingExamplePrice
      (fun _ => financingExampleOutput) () =
        financingExamplePrice ⬝ᵥ ((fun _ => 2) + financingExampleOutput) := by
    simp [wealth, financingExampleEconomy, dotProduct_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h i
    change 0 ≤ 2 + ![-1, (2 : ℝ), 2] (((stampedCommodity (Fin 3) Unit).symm i).1)
    generalize ((stampedCommodity (Fin 3) Unit).symm i).1 = n
    fin_cases n <;> norm_num
  · intro h
    cases h
    exact hw.ge
  · intro h v _ hb
    cases h
    change financingExamplePrice ⬝ᵥ v ≤ _
    rw [hw] at hb
    exact hb
  · intro f
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro f v hv
    change v ∈ ({0, financingExampleOutput} : Set _) at hv
    rcases hv with rfl | hv
    · simpa only [dotProduct_zero, financingExample_profit] using (by norm_num : (0 : ℝ) ≤ 1)
    · exact le_of_eq (congrArg (fun w => financingExamplePrice ⬝ᵥ w)
        (Set.mem_singleton_iff.mp hv))
  · intro i
    simp [financingExampleEconomy]

/-- The example satisfies local insatiability on the full nonnegative consumption orthant. -/
theorem financingExample_lns (h : Unit) :
    LocallyInsatiableOn (financingExampleEconomy.consumption h)
      (financingExampleEconomy.utility h) := by
  intro v hv ε hε
  let w := v + (fun _ => ε / 2)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    exact add_nonneg (hv i) (by positivity)
  · rw [dist_eq_norm]
    have he : w - v = fun _ => ε / 2 := by ext; simp [w]
    rw [he, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  · change financingExamplePrice ⬝ᵥ v < financingExamplePrice ⬝ᵥ w
    rw [show w = v + (fun _ => ε / 2) from rfl, dotProduct_add]
    apply lt_add_of_pos_right
    have hp : ∀ i, 0 < financingExamplePrice i := by
      intro i
      change 0 < ![1, (1 / 2 : ℝ), 1 / 2] (((stampedCommodity (Fin 3) Unit).symm i).1)
      generalize ((stampedCommodity (Fin 3) Unit).symm i).1 = n
      fin_cases n <;> norm_num
    exact Finset.sum_pos (fun i _ => mul_pos (hp i) (by positivity)) Finset.univ_nonempty

/-- Every specified book-clearing financing plan for the productive cash flow supports an actual
production EPPPE, with jointly clearing household portfolios and equity supply one. -/
theorem financingExample_equilibrium (d : Fin 3 → ℝ) (finance : Fin 3 → Fin 2 → ℝ)
    (hf : FirmBooksClear (twoStateBondArrow (1 / 2)) ![-1, 2, 2] d finance) :
    ∃ cons, ProductionEPPPE financingExampleEconomy twoTerminalTree
      (twoStateBondArrow (1 / 2)) (firmEquityMarket twoTerminalTree ![1, 1 / 2, 1 / 2]
        (fun (_ : Unit) => d)) ![1, 1 / 2, 1 / 2] (fun _ (_ : Unit) => 1)
      (fun _ => (fun _ => 2) + financingExampleOutput) (fun _ => financingExampleOutput)
      (fun _ => finance) cons (fun _ _ _ => 1) := by
  have hA : ![1, (1 / 2 : ℝ), 1 / 2] ∈ PricingVectors
      (transferSpace (twoStateBondArrow (1 / 2))) := by
    convert twoStateBondArrow_pricing (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  have hcash : firmOperatingCash (fun _ (_ : Unit) => (1 : ℝ))
      (relabelConsumption.symm financingExampleOutput) = ![-1, 2, 2] := by
    funext n
    simp [financingExampleOutput, firmOperatingCash, dotProduct]
  have he : WalrasianEquilibrium financingExampleEconomy
      (relabelConsumption (fun n (_ : Unit) => ![1, (1 / 2 : ℝ), 1 / 2] n * 1))
      (fun _ => (fun _ => 2) + financingExampleOutput) (fun _ => financingExampleOutput) := by
    simpa only [mul_one, financingExamplePrice] using financingExample_walrasian
  obtain ⟨fin, cons, hnew⟩ := walrasian_to_productionEPPPE financingExampleEconomy
    twoTerminalTree (twoStateBondArrow (1 / 2)) ![1, 1 / 2, 1 / 2] (fun _ (_ : Unit) => 1)
    _ _ rfl hA (twoStateBondArrow_complete (by norm_num) (by norm_num))
    (by intros; norm_num) (fun _ => rfl) financingExample_lns he (fun _ => d)
    (fun _ => hf.2.1) (fun _ => by rw [hcash]; exact firmBooksClear_value hA hf)
  exact productionEPPPE_replace_finance financingExampleEconomy twoTerminalTree
    (twoStateBondArrow (1 / 2)) _ _ _ _ _ fin cons _ hnew (fun _ => finance)
    (fun _ => by rw [hcash]; exact hf)

/-- Both literal financing witnesses support the same production and consumption allocation:
borrowing one bond pays dividends (0,1,1), while borrowing two bonds and buying two Arrow
claims pays (0,2,0). -/
theorem financingExample_two_equilibria :
    (∃ cons, ProductionEPPPE financingExampleEconomy twoTerminalTree
      (twoStateBondArrow (1 / 2)) (firmEquityMarket twoTerminalTree ![1, 1 / 2, 1 / 2]
        (fun (_ : Unit) => ![0, 1, 1])) ![1, 1 / 2, 1 / 2] (fun _ (_ : Unit) => 1)
      (fun _ => (fun _ => 2) + financingExampleOutput) (fun _ => financingExampleOutput)
      (fun _ _ => ![-1, 0]) cons (fun _ _ _ => 1)) ∧
    (∃ cons, ProductionEPPPE financingExampleEconomy twoTerminalTree
      (twoStateBondArrow (1 / 2)) (firmEquityMarket twoTerminalTree ![1, 1 / 2, 1 / 2]
        (fun (_ : Unit) => ![0, 2, 0])) ![1, 1 / 2, 1 / 2] (fun _ (_ : Unit) => 1)
      (fun _ => (fun _ => 2) + financingExampleOutput) (fun _ => financingExampleOutput)
      (fun _ _ => ![-2, 2]) cons (fun _ _ _ => 1)) :=
  ⟨financingExample_equilibrium _ _ borrowing_finances_production,
    financingExample_equilibrium _ _ state_debt_finances_production⟩

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subsequent owners and the technology qualification

Kreps I, pp. 425–427, Problem 16.15, p. 436, and Student’s Guide SG-16.16–18.
A precise subtree-splicing condition rules out dependence on unrealized branches.
Past production and inherited financing are held fixed. The resulting operating
and equity-value comparisons support nonnegative current stakes through budget
inclusion. The initial equity objective is also linked exactly to operating NPV.

Source: https://pup-assets.s3.amazonaws.com/public/resources/9780691155838/
microeconomic-foundations-1-chap16guide.pdf
-/

namespace Kreps.TimeAndUncertainty

variable {N K S : Type*} [Fintype N] [Fintype K] [Fintype S]

open Classical in
/-- Retain the original plan off the selected subtree and use the proposed continuation inside
it. -/
noncomputable def spliceProduction (T : EventTree N) (n : N)
    (z w : N → K → ℝ) : N → K → ℝ :=
  fun m => if n ∈ ancestry T m then w m else z m

/-- The proposed plan preserves every production action strictly before the current node on its
realized history. -/
def SameProductionPast (T : EventTree N) (n : N) (z w : N → K → ℝ) : Prop :=
  ∀ m, StrictDescendant T m n → w m = z m

/-- A precise sufficient technology condition for the caveat on SG-16.18: feasible continuations
sharing the realized past can be spliced into the original plan without changing any
unrealized branch. -/
def StateSeparableTechnology (T : EventTree N) (Z : Set (N → K → ℝ)) : Prop :=
  ∀ n, ∀ z ∈ Z, ∀ w ∈ Z, SameProductionPast T n z w → spliceProduction T n z w ∈ Z

/-- Splicing changes total operating value by exactly the difference in subtree operating
values. -/
theorem spliceProduction_value (T : EventTree N) (π : N → ℝ) (r z w : N → K → ℝ)
    (n : N) :
    contingentValue (fun m k => π m * r m k) (spliceProduction T n z w) =
      contingentValue (fun m k => π m * r m k) z +
        subtreeValue T π (firmOperatingCash r w) n -
          subtreeValue T π (firmOperatingCash r z) n := by
  classical
  simp only [← firmOperatingCash_contingentValue, dotProduct, subtreeValue,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : n ∈ ancestry T m <;> simp [spliceProduction, firmOperatingCash, hm]

/-- A globally value-maximizing plan also maximizes continuation value among feasible revisions
preserving the realized past, under the stated technology condition. -/
theorem stateSeparable_continuation_optimal (T : EventTree N)
    {Z : Set (N → K → ℝ)} (hZ : StateSeparableTechnology T Z)
    (π : N → ℝ) (r : N → K → ℝ) {z : N → K → ℝ} (hz : z ∈ Z)
    (hmax : ∀ w ∈ Z, contingentValue (fun m k => π m * r m k) w ≤
      contingentValue (fun m k => π m * r m k) z)
    (n : N) {w : N → K → ℝ} (hw : w ∈ Z) (hpast : SameProductionPast T n z w) :
    subtreeValue T π (firmOperatingCash r w) n ≤
      subtreeValue T π (firmOperatingCash r z) n := by
  have h := hmax _ (hZ n z hz w hw hpast)
  rw [spliceProduction_value] at h
  linarith

omit [Fintype N] [Fintype K] in
/-- Independent node-by-node production possibilities satisfy the technology condition. -/
theorem stateSeparable_product (T : EventTree N) (Z : N → Set (K → ℝ)) :
    StateSeparableTechnology T {z | ∀ n, z n ∈ Z n} := by
  classical
  intro n z hz w hw _ m
  dsimp [spliceProduction]
  split_ifs
  · exact hw m
  · exact hz m

/-- Dividend value in the realized subtree equals operating value plus the inherited financing
portfolio's liquidation value, using the existing subtree transfer identity. -/
theorem firmBooksClear_subtree_value (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π cash dividend : N → ℝ}
    {finance : N → S → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hf : FirmBooksClear A cash dividend finance) (n : N) :
    subtreeValue T π dividend n = subtreeValue T π cash n +
      π n * inheritedValue (tradingExtension T A π) finance n := by
  have he : dividend = cash + transfer A finance := funext (fun n => (hf.2.2 n).symm)
  rw [he, subtreeValue_add, ← tradingExtension_transfer T A ht hπ hf.1,
    subtree_value_eq_inherited T A ht hπ.1]

omit [Fintype N] in
/-- Preserving past financial positions preserves the financing portfolio entering the current
node. -/
theorem inheritedValue_samePast (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n : N) (y w : N → S → ℝ)
    (hpast : ∀ m, StrictDescendant T m n → w m = y m) :
    inheritedValue A w n = inheritedValue A y n := by
  cases hp : T.predecessor n with
  | none => simp [inheritedValue, inherited, ht, hp]
  | some p =>
    have hpn : StrictDescendant T p n :=
      (strictDescendant_step T hp p).mpr (self_mem_ancestry T p)
    simp [inheritedValue, inherited, ht, hp, hpast p hpn]

/-- A share's current dividend plus its ex-dividend present-value quote equals normalized
subtree dividend value, including at a terminal node. -/
theorem firmEquityMarket_current_value (T : EventTree N) (π : N → ℝ)
    (dividend : N → ℝ) (n : N) (hπ : 0 < π n) :
    dividend n + (firmEquityMarket T π (fun (_ : Unit) => dividend)).price n () =
      subtreeValue T π dividend n / π n := by
  classical
  have he : subtreeValue T π dividend n = π n * dividend n +
      ∑ m, if StrictDescendant T n m then π m * dividend m else 0 := by
    have hs : π n * dividend n = ∑ m, if m = n then π m * dividend m else 0 := by simp
    rw [subtreeValue, hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m = n
    · subst m
      simp [StrictDescendant, self_mem_ancestry]
    · simp [StrictDescendant, hm, Ne.symm hm]
  rw [he, add_div, mul_div_cancel_left₀ _ hπ.ne']
  rfl

/-- Under the technology condition, a feasible revision preserving past production and financing
cannot improve the current dividend-plus-equity value. -/
theorem subsequent_owner_equity_value (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    {Z : Set (N → K → ℝ)} (hZ : StateSeparableTechnology T Z)
    (r : N → K → ℝ) {z w : N → K → ℝ} (hz : z ∈ Z) (hw : w ∈ Z)
    (hmax : ∀ v ∈ Z, contingentValue (fun m k => π m * r m k) v ≤
      contingentValue (fun m k => π m * r m k) z)
    {d e : N → ℝ} {y v : N → S → ℝ}
    (hf : FirmBooksClear A (firmOperatingCash r z) d y)
    (hg : FirmBooksClear A (firmOperatingCash r w) e v) (n : N)
    (hpast : SameProductionPast T n z w)
    (hfinance : ∀ m, StrictDescendant T m n → v m = y m) :
    e n + (firmEquityMarket T π (fun (_ : Unit) => e)).price n () ≤
      d n + (firmEquityMarket T π (fun (_ : Unit) => d)).price n () := by
  rw [firmEquityMarket_current_value T π e n (hπ.1 n),
    firmEquityMarket_current_value T π d n (hπ.1 n)]
  apply (div_le_div_iff_of_pos_right (hπ.1 n)).mpr
  rw [firmBooksClear_subtree_value T A ht hπ hg,
    firmBooksClear_subtree_value T A ht hπ hf,
    inheritedValue_samePast T (tradingExtension T A π) ht n y v hfinance]
  exact add_le_add (stateSeparable_continuation_optimal T hZ π r hz hmax n hw hpast)
    (le_refl _)



/-- The initial dividend plus equity price equals root-normalized operating profit, including
when a firm pays a dividend at the root. -/
theorem firmEquityMarket_root_profit (T : EventTree N) (A : Securities N S)
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (r z : N → K → ℝ) {d : N → ℝ} {y : N → S → ℝ}
    (hf : FirmBooksClear A (firmOperatingCash r z) d y) :
    d T.root + (firmEquityMarket T π (fun (_ : Unit) => d)).price T.root () =
      firmNetPresentProfit π r z T.root := by
  rw [firmEquityMarket_current_value T π d T.root (hπ.1 T.root)]
  have he : subtreeValue T π d T.root = π ⬝ᵥ d := by
    simp [subtreeValue, root_mem_ancestry, dotProduct]
  rw [he, firmBooksClear_value hπ hf]
  rfl

/-- Maximizing initial equity value over feasible nonnegative-dividend financing plans is
equivalent to maximizing operating NPV. Negative-value alternatives are dominated by any
cleared firm plan. -/
theorem financed_equity_maximization_iff (T : EventTree N) (A : Securities N S)
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (Z : Set (N → K → ℝ)) {z : N → K → ℝ}
    {d : N → ℝ} {y : N → S → ℝ}
    (hf : FirmBooksClear A (firmOperatingCash r z) d y) :
    (∀ w ∈ Z, ∀ e v, FirmBooksClear A (firmOperatingCash r w) e v →
      e T.root + (firmEquityMarket T π (fun (_ : Unit) => e)).price T.root () ≤
        d T.root + (firmEquityMarket T π (fun (_ : Unit) => d)).price T.root ()) ↔
    ∀ w ∈ Z, firmNetPresentProfit π r w T.root ≤ firmNetPresentProfit π r z T.root := by
  let : Nonempty N := ⟨T.root⟩
  constructor
  · intro hm w hw
    by_cases hval : 0 ≤ π ⬝ᵥ firmOperatingCash r w
    · obtain ⟨e, v, hv⟩ := (firmBooksClear_exists_iff hπ hd _).mpr hval
      simpa only [firmEquityMarket_root_profit T A hπ r w hv,
        firmEquityMarket_root_profit T A hπ r z hf] using hm w hw e v hv
    · apply (firmNetPresentProfit_order π r w z T.root (hπ.1 T.root)).mpr
      rw [← firmOperatingCash_contingentValue, ← firmOperatingCash_contingentValue]
      exact (le_of_not_ge hval).trans (firmBooksClear_nonnegative_value hπ hf)
  · intro hm w hw e v hv
    rw [firmEquityMarket_root_profit T A hπ r w hv,
      firmEquityMarket_root_profit T A hπ r z hf]
    exact hm w hw

/-- For a nonnegative current stake and unchanged other wealth, a larger current equity value
weakly expands the consolidated continuation consumption budget. -/
theorem subsequent_owner_budget_inclusion {π : N → ℝ} (T : EventTree N)
    (r : N → K → ℝ) (n : N) (oldValue newValue θ otherWealth : ℝ)
    (hvalue : newValue ≤ oldValue) (hθ : 0 ≤ θ) (x : N → K → ℝ) :
    subtreeValue T π (firmOperatingCash r x) n / π n ≤ otherWealth + θ * newValue →
    subtreeValue T π (firmOperatingCash r x) n / π n ≤ otherWealth + θ * oldValue := by
  intro hx
  exact hx.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hvalue hθ))




/-- The subsequent-owner value comparison applies to each firm in the actual production EPPPE,
with its original technology, inherited financing and traded equity quote. -/
theorem productionEPPPE_subsequent_owner {H F : Type*} [Fintype H] [Fintype F]
    (E : GeneralEquilibrium.Economy H F (Fintype.card (N × K))) (T : EventTree N)
    (A : Securities N S) (B : Securities N F) (π : N → ℝ) (r : N → K → ℝ)
    (x : H → Fin (Fintype.card (N × K)) → ℝ) (z : F → Fin (Fintype.card (N × K)) → ℝ)
    (finance : F → N → S → ℝ) (cons : H → N → S → ℝ) (stock : H → N → F → ℝ)
    (he : ProductionEPPPE E T A B π r x z finance cons stock) (f : F)
    (hZ : StateSeparableTechnology T {v | relabelConsumption v ∈ E.production f})
    (n : N) (hn : ¬ Terminal T n) (w : N → K → ℝ)
    (hw : relabelConsumption w ∈ E.production f) (e : N → ℝ) (v : N → S → ℝ)
    (hg : FirmBooksClear A (firmOperatingCash r w) e v)
    (hpast : SameProductionPast T n (relabelConsumption.symm (z f)) w)
    (hfinance : ∀ m, StrictDescendant T m n → v m = finance f m) :
    e n + (firmEquityMarket T π (fun (_ : Unit) => e)).price n () ≤
      B.dividend n f + B.price n f := by
  have hz : relabelConsumption (relabelConsumption.symm (z f)) ∈ E.production f := by
    simpa only [Equiv.apply_symm_apply] using he.firm_feasible f
  have hm : ∀ v, relabelConsumption v ∈ E.production f →
      contingentValue (fun m k => π m * r m k) v ≤
        contingentValue (fun m k => π m * r m k) (relabelConsumption.symm (z f)) := by
    intro v hv
    have h := he.firm_optimal f (relabelConsumption v) hv
    rw [Equiv.symm_apply_apply] at h
    exact (firmNetPresentProfit_order π r _ _ T.root
      (he.financial_pricing.1 T.root)).mp h
  have h := subsequent_owner_equity_value T A he.financial_predecessor he.financial_pricing
    hZ r hz hw hm (he.firm_financed f) hg n hpast hfinance
  have hquote := productionEPPPE_equity_quotes E T A B π r x z finance cons stock he n hn f
  change B.price n f =
    (firmEquityMarket T π (fun (_ : Unit) m => B.dividend m f)).price n () at hquote
  rw [← hquote] at h
  exact h

end Kreps.TimeAndUncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why the subsequent-owner qualification is needed

Kreps I, p. 426 and Problem 16.15, p. 436; Student’s Guide SG-16.18.
This supplementary finite example proves that a globally optimal production plan
can lose continuation optimality when technology couples unrealized branches.
Both candidate plans preserve the realized past and need no financial borrowing.

Source: https://pup-assets.s3.amazonaws.com/public/resources/9780691155838/
microeconomic-foundations-1-chap16guide.pdf
-/

namespace Kreps.TimeAndUncertainty

variable {S : Type*} [Fintype S]

/-- The initially preferred plan produces zero initially and outputs one and two in the two
terminal states. -/
def coupledOutput : Fin 3 → Unit → ℝ := fun n _ => ![0, 1, 2] n

/-- A revision preserves initial production and shifts output toward the first terminal state. -/
def coupledRevision : Fin 3 → Unit → ℝ := fun n _ => ![0, 2, 0] n

/-- A finite closed technology containing inactivity and the two coupled production plans. -/
def coupledTechnology : Set (Fin 3 → Unit → ℝ) := {0, coupledOutput, coupledRevision}

/-- The original plan maximizes total operating value at unit contingent prices. -/
theorem coupledTechnology_maximum : ∀ w ∈ coupledTechnology,
    contingentValue (fun (_ : Fin 3) (_ : Unit) => 1) w ≤
      contingentValue (fun (_ : Fin 3) (_ : Unit) => 1) coupledOutput := by
  intro w hw
  rcases hw with rfl | hw
  · norm_num [contingentValue, dotProduct, coupledOutput, Fin.sum_univ_succ]
  · rcases hw with rfl | hw
    · exact le_refl _
    · rw [Set.mem_singleton_iff.mp hw]
      norm_num [contingentValue, dotProduct, coupledOutput, coupledRevision, Fin.sum_univ_succ]

/-- At the first terminal state, both plans have exactly the same realized production past. -/
theorem coupledTechnology_same_past :
    SameProductionPast twoTerminalTree 1 coupledOutput coupledRevision := by
  intro m hm
  have hd := strictDescendant_date_lt twoTerminalTree hm
  fin_cases m
  · rfl
  · norm_num [twoTerminalTree] at hd
  · norm_num [twoTerminalTree] at hd

/-- After the first state is realized, the alternative doubles current output despite its lower
total value. -/
theorem coupledTechnology_improvement :
    subtreeValue twoTerminalTree (fun _ => 1)
      (firmOperatingCash (fun _ (_ : Unit) => 1) coupledOutput) 1 = 1 ∧
    subtreeValue twoTerminalTree (fun _ => 1)
      (firmOperatingCash (fun _ (_ : Unit) => 1) coupledRevision) 1 = 2 := by
  have hn (m : Fin 3) : 1 ∈ ancestry twoTerminalTree m ↔ m = 1 := by
    constructor
    · intro hm
      by_contra hne
      exact (twoTerminalTree_terminal 1).mpr (by decide) m ⟨hm, Ne.symm hne⟩
    · rintro rfl
      exact self_mem_ancestry _ _
  simp [subtreeValue, hn, firmOperatingCash, dotProduct, coupledOutput, coupledRevision]

/-- The coupled technology violates the explicit state-separability condition; omitting it would
make continuation optimality false. -/
theorem coupledTechnology_not_stateSeparable :
    ¬ StateSeparableTechnology twoTerminalTree coupledTechnology := by
  intro hZ
  have h := stateSeparable_continuation_optimal twoTerminalTree hZ (fun _ => 1)
    (fun _ (_ : Unit) => 1) (by simp [coupledTechnology] : coupledOutput ∈ coupledTechnology)
    (by simpa only [one_mul] using coupledTechnology_maximum) 1
    (by simp [coupledTechnology] : coupledRevision ∈ coupledTechnology)
    coupledTechnology_same_past
  have hv := coupledTechnology_improvement
  rw [hv.1, hv.2] at h
  norm_num at h



/-- Both plans can pay their nonnegative operating cash as dividends with zero financing, so the
comparison does not rely on negative payouts or changing past debt. -/
theorem coupledTechnology_books (A : Securities (Fin 3) S) :
    FirmBooksClear A ![0, 1, 2] ![0, 1, 2] 0 ∧
      FirmBooksClear A ![0, 2, 0] ![0, 2, 0] 0 := by
  have hz : transfer A 0 = 0 := (transferLinear A).map_zero
  constructor
  · refine ⟨(tradingSpace A).zero_mem, ?_, ?_⟩
    · intro n
      fin_cases n <;> norm_num
    · intro n
      rw [hz, Pi.zero_apply, add_zero]
  · refine ⟨(tradingSpace A).zero_mem, ?_, ?_⟩
    · intro n
      fin_cases n <;> norm_num
    · intro n
      rw [hz, Pi.zero_apply, add_zero]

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
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.mk
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.consumption
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.utility
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.endowment
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.endowment_mem
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.production
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.production_nonempty
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.share
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.share_nonneg
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.Economy.share_sum
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.wealth
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium.mk
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium.consumption_mem
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium.budget
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium.consumer_optimal
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium.production_mem
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium.firm_optimal
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium.clearing
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.SociallyFeasible
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium.sociallyFeasible
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.wealth_scale
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_4a
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.LocallyInsatiableOn
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.GloballyInsatiableOn
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.LocallyInsatiableOn.globally
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_4b
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_4c
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.equilibrium_profit_nonneg
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.endowment_affordable
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.aggregate_wealth
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_4e_walras
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.excessSupply
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.excessSupply_nonneg
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.value_excessSupply
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.equilibrium_complementarity
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_4e_free_good
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.positive_prices_exact_clearing
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.FreeDisposalGood
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_4d_firm
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_4d_consumer
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.StrictlyDesirableGood
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_5_part1
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.proposition_14_5_part2
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.ParetoDominates
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.ParetoEfficient
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.AggregateFeasible
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.sociallyFeasible_sum
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.better_cheaper
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.weakly_preferred_cost
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.strictly_preferred_cost
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.dot_mono
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.equation_15_1
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.equation_15_2
#print axioms Kreps.TimeAndUncertainty.ProductionWelfare.proposition_15_2
#print axioms Kreps.TimeAndUncertainty.stampedCommodity
#print axioms Kreps.TimeAndUncertainty.stampedWheat
#print axioms Kreps.TimeAndUncertainty.stampedWheat_injective
#print axioms Kreps.TimeAndUncertainty.stamped_commodity_dimension
#print axioms Kreps.TimeAndUncertainty.relabelConsumption
#print axioms Kreps.TimeAndUncertainty.relabelConsumption_nonnegative
#print axioms Kreps.TimeAndUncertainty.contingentValue_relabel
#print axioms Kreps.TimeAndUncertainty.CommodityInsatiable
#print axioms Kreps.TimeAndUncertainty.ProductionRegularConsumers
#print axioms Kreps.TimeAndUncertainty.production_wheat_price_positive
#print axioms Kreps.TimeAndUncertainty.production_equilibrium_consequences
#print axioms Kreps.TimeAndUncertainty.proposition_16_2
#print axioms Kreps.TimeAndUncertainty.spot_price_nonnegative
#print axioms Kreps.TimeAndUncertainty.spot_wheat_positive
#print axioms Kreps.TimeAndUncertainty.UnrestrictedEPPPE
#print axioms Kreps.TimeAndUncertainty.UnrestrictedEPPPE.mk
#print axioms Kreps.TimeAndUncertainty.UnrestrictedEPPPE.feasible
#print axioms Kreps.TimeAndUncertainty.UnrestrictedEPPPE.optimal
#print axioms Kreps.TimeAndUncertainty.UnrestrictedEPPPE.goods_clearing
#print axioms Kreps.TimeAndUncertainty.UnrestrictedEPPPE.securities_clearing
#print axioms Kreps.TimeAndUncertainty.problem_16_1b
#print axioms Kreps.TimeAndUncertainty.problem_16_1c
#print axioms Kreps.TimeAndUncertainty.scaledMoneySpot
#print axioms Kreps.TimeAndUncertainty.scaledMoneyClaims
#print axioms Kreps.TimeAndUncertainty.scaledMoneyPosition
#print axioms Kreps.TimeAndUncertainty.scaledMoney_claim_cost
#print axioms Kreps.TimeAndUncertainty.scaledMoney_spot_value
#print axioms Kreps.TimeAndUncertainty.cashClaims_budget_rescale
#print axioms Kreps.TimeAndUncertainty.cashClaims_prices_rescale
#print axioms Kreps.TimeAndUncertainty.cashClaims_equilibrium_rescale
#print axioms Kreps.TimeAndUncertainty.stateContingency
#print axioms Kreps.TimeAndUncertainty.InCell
#print axioms Kreps.TimeAndUncertainty.statePath
#print axioms Kreps.TimeAndUncertainty.commonHistory
#print axioms Kreps.TimeAndUncertainty.statePath_commonHistory
#print axioms Kreps.TimeAndUncertainty.replaceContingency
#print axioms Kreps.TimeAndUncertainty.statePath_replaceContingency
#print axioms Kreps.TimeAndUncertainty.eq_replaceContingency
#print axioms Kreps.TimeAndUncertainty.expectedUtility
#print axioms Kreps.TimeAndUncertainty.cellProbability
#print axioms Kreps.TimeAndUncertainty.cellProbability_nonnegative
#print axioms Kreps.TimeAndUncertainty.positive_state_in_cell
#print axioms Kreps.TimeAndUncertainty.expectedUtility_common_replacement
#print axioms Kreps.TimeAndUncertainty.expected_common_improvement
#print axioms Kreps.TimeAndUncertainty.expected_insatiability_necessary
#print axioms Kreps.TimeAndUncertainty.expected_insatiability_sufficient
#print axioms Kreps.TimeAndUncertainty.expected_insatiability_iff
#print axioms Kreps.TimeAndUncertainty.state_in_cell
#print axioms Kreps.TimeAndUncertainty.cellProbability_positive_of_fullSupport
#print axioms Kreps.TimeAndUncertainty.terminal_cellProbability
#print axioms Kreps.TimeAndUncertainty.problem_16_3
#print axioms Kreps.TimeAndUncertainty.TradedSecurity
#print axioms Kreps.TimeAndUncertainty.local_dividend_unit_claim
#print axioms Kreps.TimeAndUncertainty.problem_16_7
#print axioms Kreps.TimeAndUncertainty.Terminal
#print axioms Kreps.TimeAndUncertainty.TerminalState
#print axioms Kreps.TimeAndUncertainty.terminal_descendant
#print axioms Kreps.TimeAndUncertainty.stateClaims
#print axioms Kreps.TimeAndUncertainty.stateClaims_bookSecurities
#print axioms Kreps.TimeAndUncertainty.stateClaims_future_value
#print axioms Kreps.TimeAndUncertainty.stateClaims_price_ratio
#print axioms Kreps.TimeAndUncertainty.stateClaims_viable
#print axioms Kreps.TimeAndUncertainty.stateClaims_pricing_proportional
#print axioms Kreps.TimeAndUncertainty.problem_16_6_state
#print axioms Kreps.TimeAndUncertainty.stateContingency_ancestor
#print axioms Kreps.TimeAndUncertainty.inCell_of_state_ancestor
#print axioms Kreps.TimeAndUncertainty.information_terminal_iff
#print axioms Kreps.TimeAndUncertainty.terminalStateEquiv
#print axioms Kreps.TimeAndUncertainty.stateClaims_information_trades
#print axioms Kreps.TimeAndUncertainty.stateClaims_information_dividend
#print axioms Kreps.TimeAndUncertainty.problem_16_6_information
#print axioms Kreps.TimeAndUncertainty.information_stateClaims_bookSecurities
#print axioms Kreps.TimeAndUncertainty.contingency_has_state
#print axioms Kreps.TimeAndUncertainty.datedDebt
#print axioms Kreps.TimeAndUncertainty.datedDebt_bookSecurities
#print axioms Kreps.TimeAndUncertainty.subtreeDebt
#print axioms Kreps.TimeAndUncertainty.subtreeDebt_bookSecurities
#print axioms Kreps.TimeAndUncertainty.hypotheticalCorn
#print axioms Kreps.TimeAndUncertainty.hypotheticalWheat
#print axioms Kreps.TimeAndUncertainty.hypotheticalUtility
#print axioms Kreps.TimeAndUncertainty.hypotheticalUtility_continuous
#print axioms Kreps.TimeAndUncertainty.hypotheticalUtility_monotone
#print axioms Kreps.TimeAndUncertainty.hypotheticalUtility_strictMono
#print axioms Kreps.TimeAndUncertainty.hypotheticalUtility_concave
#print axioms Kreps.TimeAndUncertainty.hypothetical_corn_derivative
#print axioms Kreps.TimeAndUncertainty.hypothetical_wheat_derivative
#print axioms Kreps.TimeAndUncertainty.hypothetical_corn_marginal_decreases
#print axioms Kreps.TimeAndUncertainty.hypothetical_preference_reversal
#print axioms Kreps.TimeAndUncertainty.hypotheticalSpotUtility
#print axioms Kreps.TimeAndUncertainty.HypotheticalCornOptimal
#print axioms Kreps.TimeAndUncertainty.hypotheticalCornOptimal_exists
#print axioms Kreps.TimeAndUncertainty.hypotheticalCornOptimal_spot
#print axioms Kreps.TimeAndUncertainty.hypotheticalSpotUtility_literal
#print axioms Kreps.TimeAndUncertainty.hypotheticalCornOptimal_zero_wealth
#print axioms Kreps.TimeAndUncertainty.sqrt_increment_strictly_decreases
#print axioms Kreps.TimeAndUncertainty.hypotheticalCornOptimal_decreasing
#print axioms Kreps.TimeAndUncertainty.terminal_inCell_iff
#print axioms Kreps.TimeAndUncertainty.expected_terminal_replacement
#print axioms Kreps.TimeAndUncertainty.expected_terminal_ranking
#print axioms Kreps.TimeAndUncertainty.expected_terminal_gain_independent
#print axioms Kreps.TimeAndUncertainty.additivePathUtility
#print axioms Kreps.TimeAndUncertainty.hypothetical_not_additive_paths
#print axioms Kreps.TimeAndUncertainty.delayedActivity
#print axioms Kreps.TimeAndUncertainty.delayedActivity_input
#print axioms Kreps.TimeAndUncertainty.delayedActivity_output
#print axioms Kreps.TimeAndUncertainty.delayedActivity_elsewhere
#print axioms Kreps.TimeAndUncertainty.delayedActivity_no_early_output
#print axioms Kreps.TimeAndUncertainty.activityTechnology
#print axioms Kreps.TimeAndUncertainty.activityTechnology_zero
#print axioms Kreps.TimeAndUncertainty.activityTechnology_scale
#print axioms Kreps.TimeAndUncertainty.activityTechnology_disposal
#print axioms Kreps.TimeAndUncertainty.activityTechnology_add
#print axioms Kreps.TimeAndUncertainty.wheatStorage
#print axioms Kreps.TimeAndUncertainty.wheatStorage_input
#print axioms Kreps.TimeAndUncertainty.wheatStorage_cost
#print axioms Kreps.TimeAndUncertainty.wheatStorage_survival
#print axioms Kreps.TimeAndUncertainty.wheatStorage_loss_bounds
#print axioms Kreps.TimeAndUncertainty.FulfilledPlan
#print axioms Kreps.TimeAndUncertainty.fulfilledPlan_common_information
#print axioms Kreps.TimeAndUncertainty.fulfilledPlan_unique
#print axioms Kreps.TimeAndUncertainty.shiftedLogUtility
#print axioms Kreps.TimeAndUncertainty.shiftedLogGradient
#print axioms Kreps.TimeAndUncertainty.log_tangent_bound
#print axioms Kreps.TimeAndUncertainty.shiftedLogUtility_tangent
#print axioms Kreps.TimeAndUncertainty.shiftedLogUtility_optimal
#print axioms Kreps.TimeAndUncertainty.shiftedLogUtility_continuous
#print axioms Kreps.TimeAndUncertainty.shiftedLogUtility_monotone
#print axioms Kreps.TimeAndUncertainty.shiftedLogUtility_strict
#print axioms Kreps.TimeAndUncertainty.shiftedLogGradient_positive
#print axioms Kreps.TimeAndUncertainty.aliceBobWeights
#print axioms Kreps.TimeAndUncertainty.aliceBobUtility
#print axioms Kreps.TimeAndUncertainty.equityConsumption
#print axioms Kreps.TimeAndUncertainty.EquityFeasible
#print axioms Kreps.TimeAndUncertainty.EquityExchangeEquilibrium
#print axioms Kreps.TimeAndUncertainty.EquityExchangeEquilibrium.mk
#print axioms Kreps.TimeAndUncertainty.EquityExchangeEquilibrium.feasible
#print axioms Kreps.TimeAndUncertainty.EquityExchangeEquilibrium.optimal
#print axioms Kreps.TimeAndUncertainty.EquityExchangeEquilibrium.goods_clearing
#print axioms Kreps.TimeAndUncertainty.EquityExchangeEquilibrium.savings_clearing
#print axioms Kreps.TimeAndUncertainty.EquityExchangeEquilibrium.equity_clearing
#print axioms Kreps.TimeAndUncertainty.aliceBobUtility_formula
#print axioms Kreps.TimeAndUncertainty.aliceBobWeights_positive
#print axioms Kreps.TimeAndUncertainty.equityConsumption_value
#print axioms Kreps.TimeAndUncertainty.equityConsumption_optimal
#print axioms Kreps.TimeAndUncertainty.aliceBobEndowment
#print axioms Kreps.TimeAndUncertainty.destructionDividend
#print axioms Kreps.TimeAndUncertainty.destructionSavingsPrice
#print axioms Kreps.TimeAndUncertainty.destructionEquityPrice
#print axioms Kreps.TimeAndUncertainty.destructionSavings
#print axioms Kreps.TimeAndUncertainty.destructionEquity
#print axioms Kreps.TimeAndUncertainty.destructionConsumption
#print axioms Kreps.TimeAndUncertainty.destructionConsumption_formula
#print axioms Kreps.TimeAndUncertainty.aliceBob_shutdown_equilibrium
#print axioms Kreps.TimeAndUncertainty.aliceBob_destruction_equilibrium
#print axioms Kreps.TimeAndUncertainty.destruction_price_signs
#print axioms Kreps.TimeAndUncertainty.destructionConsumption_above_nine
#print axioms Kreps.TimeAndUncertainty.aliceBob_noTradeUtility
#print axioms Kreps.TimeAndUncertainty.aliceBob_completeUtility
#print axioms Kreps.TimeAndUncertainty.aliceBob_nine_improves
#print axioms Kreps.TimeAndUncertainty.aliceBob_destruction_unanimous
#print axioms Kreps.TimeAndUncertainty.alice_postTrade_cancellation
#print axioms Kreps.TimeAndUncertainty.bob_postTrade_cancellation_infeasible
#print axioms Kreps.TimeAndUncertainty.aliceBob_negative_value_preferred
#print axioms Kreps.TimeAndUncertainty.aliceBob_complete_equilibrium
#print axioms Kreps.TimeAndUncertainty.logarithm_series_bounds
#print axioms Kreps.TimeAndUncertainty.log_two_rational_bounds
#print axioms Kreps.TimeAndUncertainty.log_binary_reduction
#print axioms Kreps.TimeAndUncertainty.tableLog_eleven
#print axioms Kreps.TimeAndUncertainty.tableLog_twentyOne
#print axioms Kreps.TimeAndUncertainty.tableLog_aliceRoot
#print axioms Kreps.TimeAndUncertainty.tableLog_aliceState
#print axioms Kreps.TimeAndUncertainty.tableLog_bobRoot
#print axioms Kreps.TimeAndUncertainty.tableLog_bobState
#print axioms Kreps.TimeAndUncertainty.table_noTrade_utility
#print axioms Kreps.TimeAndUncertainty.table_complete_utility
#print axioms Kreps.TimeAndUncertainty.table_alice_utility
#print axioms Kreps.TimeAndUncertainty.table_bob_utility
#print axioms Kreps.TimeAndUncertainty.table_security_numbers
#print axioms Kreps.TimeAndUncertainty.table_consumption_numbers
#print axioms Kreps.TimeAndUncertainty.shutdown_price_approximation
#print axioms Kreps.TimeAndUncertainty.destruction_complete_utility_gap
#print axioms Kreps.TimeAndUncertainty.destruction_alice_ahead
#print axioms Kreps.TimeAndUncertainty.aliceBobBundleUtility
#print axioms Kreps.TimeAndUncertainty.aliceBobBundle_continuous
#print axioms Kreps.TimeAndUncertainty.aliceBobBundle_monotone
#print axioms Kreps.TimeAndUncertainty.aliceBobBundle_lns
#print axioms Kreps.TimeAndUncertainty.aliceBobBundle_contingency
#print axioms Kreps.TimeAndUncertainty.aliceBob_regular
#print axioms Kreps.TimeAndUncertainty.aliceBobTechnology
#print axioms Kreps.TimeAndUncertainty.aliceBob_shutdown_profit
#print axioms Kreps.TimeAndUncertainty.aliceBob_destruction_profit
#print axioms Kreps.TimeAndUncertainty.terminal_equity_replication
#print axioms Kreps.TimeAndUncertainty.equityFeasible_iff_consolidated
#print axioms Kreps.TimeAndUncertainty.shutdown_terminal_difference
#print axioms Kreps.TimeAndUncertainty.shutdown_cannot_equalize
#print axioms Kreps.TimeAndUncertainty.destruction_completes
#print axioms Kreps.TimeAndUncertainty.replicated_terminal_price
#print axioms Kreps.TimeAndUncertainty.terminal_spanning_pricing_proportional
#print axioms Kreps.TimeAndUncertainty.terminal_spanning_complete
#print axioms Kreps.TimeAndUncertainty.callPayoffMatrix
#print axioms Kreps.TimeAndUncertainty.callPayoffMatrix_lower
#print axioms Kreps.TimeAndUncertainty.callPayoffMatrix_diagonal_pos
#print axioms Kreps.TimeAndUncertainty.callPayoffMatrix_det_ne_zero
#print axioms Kreps.TimeAndUncertainty.call_options_span
#print axioms Kreps.TimeAndUncertainty.callOptionMarket
#print axioms Kreps.TimeAndUncertainty.callOptionMarket_spans
#print axioms Kreps.TimeAndUncertainty.problem_16_10_sorted
#print axioms Kreps.TimeAndUncertainty.increasing_enumeration
#print axioms Kreps.TimeAndUncertainty.collect_portfolio_weights
#print axioms Kreps.TimeAndUncertainty.problem_16_10
#print axioms Kreps.TimeAndUncertainty.callOptionMarket_viable_quotes
#print axioms Kreps.TimeAndUncertainty.callOptionMarket_bookSecurities
#print axioms Kreps.TimeAndUncertainty.twoTerminalTree
#print axioms Kreps.TimeAndUncertainty.zeroLowestDividendMarket
#print axioms Kreps.TimeAndUncertainty.zeroLowestDividendMarket_payoffs
#print axioms Kreps.TimeAndUncertainty.zeroLowestDividendMarket_transfer
#print axioms Kreps.TimeAndUncertainty.zeroLowestDividendMarket_pricing
#print axioms Kreps.TimeAndUncertainty.zeroLowestDividendMarket_viable
#print axioms Kreps.TimeAndUncertainty.zeroLowestDividendMarket_bookSecurities
#print axioms Kreps.TimeAndUncertainty.zeroLowestDividendMarket_incomplete
#print axioms Kreps.TimeAndUncertainty.first_successor_unique
#print axioms Kreps.TimeAndUncertainty.terminalSum
#print axioms Kreps.TimeAndUncertainty.terminalSum_at_terminal
#print axioms Kreps.TimeAndUncertainty.terminalSum_at_root
#print axioms Kreps.TimeAndUncertainty.terminalSum_positive
#print axioms Kreps.TimeAndUncertainty.terminalSum_successors
#print axioms Kreps.TimeAndUncertainty.terminalSum_unique
#print axioms Kreps.TimeAndUncertainty.terminalSum_smul
#print axioms Kreps.TimeAndUncertainty.futureDividendValue_terminal
#print axioms Kreps.TimeAndUncertainty.harmonic_iff_terminal_conditional
#print axioms Kreps.TimeAndUncertainty.terminalSum_div
#print axioms Kreps.TimeAndUncertainty.UnitBondMarket
#print axioms Kreps.TimeAndUncertainty.UnitBondMarket.mk
#print axioms Kreps.TimeAndUncertainty.UnitBondMarket.predecessor
#print axioms Kreps.TimeAndUncertainty.UnitBondMarket.nontrivial
#print axioms Kreps.TimeAndUncertainty.UnitBondMarket.trades
#print axioms Kreps.TimeAndUncertainty.UnitBondMarket.dividends
#print axioms Kreps.TimeAndUncertainty.UnitBondMarket.bond_dividend
#print axioms Kreps.TimeAndUncertainty.UnitBondMarket.bond_price
#print axioms Kreps.TimeAndUncertainty.securityProcess
#print axioms Kreps.TimeAndUncertainty.MartingaleDistribution
#print axioms Kreps.TimeAndUncertainty.unitBond_pricing_mass
#print axioms Kreps.TimeAndUncertainty.pricing_martingaleDistribution
#print axioms Kreps.TimeAndUncertainty.martingaleDistribution_pricing
#print axioms Kreps.TimeAndUncertainty.problem_16_11_viability
#print axioms Kreps.TimeAndUncertainty.complete_pricing_proportional
#print axioms Kreps.TimeAndUncertainty.complete_of_pricing_proportional
#print axioms Kreps.TimeAndUncertainty.complete_martingaleDistribution_unique
#print axioms Kreps.TimeAndUncertainty.unique_martingaleDistribution_complete
#print axioms Kreps.TimeAndUncertainty.problem_16_11_completeness
#print axioms Kreps.TimeAndUncertainty.martingalePMF
#print axioms Kreps.TimeAndUncertainty.martingalePMF_real
#print axioms Kreps.TimeAndUncertainty.martingalePMF_full_support
#print axioms Kreps.TimeAndUncertainty.information_ancestry_iff_cell
#print axioms Kreps.TimeAndUncertainty.terminalSum_information_cell
#print axioms Kreps.TimeAndUncertainty.information_successor_date
#print axioms Kreps.TimeAndUncertainty.StateMartingaleDistribution
#print axioms Kreps.TimeAndUncertainty.stateMartingaleDistribution_iff
#print axioms Kreps.TimeAndUncertainty.problem_16_11_states_viability
#print axioms Kreps.TimeAndUncertainty.problem_16_11_states_completeness
#print axioms Kreps.TimeAndUncertainty.bondOnlyMarket
#print axioms Kreps.TimeAndUncertainty.bondOnlyMarket_unitBond
#print axioms Kreps.TimeAndUncertainty.bondOnlyMarket_process
#print axioms Kreps.TimeAndUncertainty.bondOnlyMarket_martingale
#print axioms Kreps.TimeAndUncertainty.twoTerminalTree_terminal
#print axioms Kreps.TimeAndUncertainty.twoStateWeight
#print axioms Kreps.TimeAndUncertainty.twoStateWeight_total
#print axioms Kreps.TimeAndUncertainty.twoStateWeight_martingale
#print axioms Kreps.TimeAndUncertainty.bondOnlyMarket_twoStates_viable
#print axioms Kreps.TimeAndUncertainty.bondOnlyMarket_twoStates_incomplete
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_unitBond
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_transfer
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_pricing
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_constant_legitimate
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_complete
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_unique_martingale
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_zero_not_viable
#print axioms Kreps.TimeAndUncertainty.twoTerminalTree_successor_sum
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_martingale_equations
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_zero_probability
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_distribution
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_unique_exact
#print axioms Kreps.TimeAndUncertainty.twoStateBondArrow_bookSecurities
#print axioms Kreps.TimeAndUncertainty.capitalAdjustedEndowment
#print axioms Kreps.TimeAndUncertainty.financedDividend
#print axioms Kreps.TimeAndUncertainty.equityConsumption_financing
#print axioms Kreps.TimeAndUncertainty.FinancedEquityEquilibrium
#print axioms Kreps.TimeAndUncertainty.FinancedEquityEquilibrium.mk
#print axioms Kreps.TimeAndUncertainty.FinancedEquityEquilibrium.feasible
#print axioms Kreps.TimeAndUncertainty.FinancedEquityEquilibrium.optimal
#print axioms Kreps.TimeAndUncertainty.FinancedEquityEquilibrium.goods_clearing
#print axioms Kreps.TimeAndUncertainty.FinancedEquityEquilibrium.savings_clearing
#print axioms Kreps.TimeAndUncertainty.FinancedEquityEquilibrium.equity_clearing
#print axioms Kreps.TimeAndUncertainty.financedEquityEquilibrium_of_exchange
#print axioms Kreps.TimeAndUncertainty.financed_firm_clears_books
#print axioms Kreps.TimeAndUncertainty.productiveEndowment
#print axioms Kreps.TimeAndUncertainty.productiveAdjusted
#print axioms Kreps.TimeAndUncertainty.productiveAdjusted_formula
#print axioms Kreps.TimeAndUncertainty.productiveBaselineConsumption
#print axioms Kreps.TimeAndUncertainty.productive_baseline_exchange
#print axioms Kreps.TimeAndUncertainty.productive_baseline_equilibrium
#print axioms Kreps.TimeAndUncertainty.productiveDestructionDividend
#print axioms Kreps.TimeAndUncertainty.productiveDestructionSavings
#print axioms Kreps.TimeAndUncertainty.productiveDestructionEquity
#print axioms Kreps.TimeAndUncertainty.productiveDestructionConsumption
#print axioms Kreps.TimeAndUncertainty.productiveDestructionConsumption_formula
#print axioms Kreps.TimeAndUncertainty.productive_destruction_exchange
#print axioms Kreps.TimeAndUncertainty.productiveFinancedSavings
#print axioms Kreps.TimeAndUncertainty.productive_destruction_equilibrium
#print axioms Kreps.TimeAndUncertainty.productive_positive_equity_dividends
#print axioms Kreps.TimeAndUncertainty.productive_baseline_utility
#print axioms Kreps.TimeAndUncertainty.productive_nine_improves
#print axioms Kreps.TimeAndUncertainty.productive_destruction_above_nine
#print axioms Kreps.TimeAndUncertainty.productive_destruction_unanimous
#print axioms Kreps.TimeAndUncertainty.productive_lower_equity_preferred
#print axioms Kreps.TimeAndUncertainty.productive_alice_cancellation
#print axioms Kreps.TimeAndUncertainty.productive_bob_cancellation_infeasible
#print axioms Kreps.TimeAndUncertainty.productiveTechnology
#print axioms Kreps.TimeAndUncertainty.productive_plans_feasible
#print axioms Kreps.TimeAndUncertainty.productive_profit_maximum
#print axioms Kreps.TimeAndUncertainty.productive_disposal_profit_loss
#print axioms Kreps.TimeAndUncertainty.productiveEconomy
#print axioms Kreps.TimeAndUncertainty.productive_complete_equilibrium
#print axioms Kreps.TimeAndUncertainty.productive_consumption_close
#print axioms Kreps.TimeAndUncertainty.productive_alice_ahead
#print axioms Kreps.TimeAndUncertainty.productive_baseline_cannot_equalize
#print axioms Kreps.TimeAndUncertainty.productive_destructive_spanning
#print axioms Kreps.TimeAndUncertainty.productive_complete_utility_gap
#print axioms Kreps.TimeAndUncertainty.productive_financing_accounts
#print axioms Kreps.TimeAndUncertainty.productive_profit_price_systems
#print axioms Kreps.TimeAndUncertainty.productive_financed_values
#print axioms Kreps.TimeAndUncertainty.problem_16_16
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.positiveLogDomain
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logExchangeUtility
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logExchange_tangent
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logExchange_tangent_strict
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logExchange_support
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logExchange_support_strict
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logExchange_desirable
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logShareBundle
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logShareBundle_positive
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logShareBundle_value
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logShareBundle_budget
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logShareBundle_gradient
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logShareBundle_support
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logShareBundle_optimal
#print axioms Kreps.TimeAndUncertainty.GeneralEquilibrium.logShareBundle_unique
#print axioms Kreps.TimeAndUncertainty.sevenShares
#print axioms Kreps.TimeAndUncertainty.sevenEndowment
#print axioms Kreps.TimeAndUncertainty.sevenPrices
#print axioms Kreps.TimeAndUncertainty.sevenConsumption
#print axioms Kreps.TimeAndUncertainty.sevenUtility
#print axioms Kreps.TimeAndUncertainty.sevenShares_positive
#print axioms Kreps.TimeAndUncertainty.sevenShares_total
#print axioms Kreps.TimeAndUncertainty.sevenEndowment_positive
#print axioms Kreps.TimeAndUncertainty.sevenPrices_positive
#print axioms Kreps.TimeAndUncertainty.sevenConsumption_positive
#print axioms Kreps.TimeAndUncertainty.sevenEconomy
#print axioms Kreps.TimeAndUncertainty.sevenWealth_formula
#print axioms Kreps.TimeAndUncertainty.sevenConsumption_share
#print axioms Kreps.TimeAndUncertainty.problem_16_9a_existence
#print axioms Kreps.TimeAndUncertainty.sevenUtility_lns
#print axioms Kreps.TimeAndUncertainty.seven_walras_prices_positive
#print axioms Kreps.TimeAndUncertainty.seven_walras_demand
#print axioms Kreps.TimeAndUncertainty.seven_walras_aggregate
#print axioms Kreps.TimeAndUncertainty.problem_16_9a_unique
#print axioms Kreps.TimeAndUncertainty.sevenPowers
#print axioms Kreps.TimeAndUncertainty.sevenOrdinalUtility
#print axioms Kreps.TimeAndUncertainty.sevenPowers_positive
#print axioms Kreps.TimeAndUncertainty.sevenOrdinalUtility_positive
#print axioms Kreps.TimeAndUncertainty.sevenOrdinalUtility_zero
#print axioms Kreps.TimeAndUncertainty.sevenOrdinalUtility_log
#print axioms Kreps.TimeAndUncertainty.sevenOrdinalUtility_support
#print axioms Kreps.TimeAndUncertainty.seven_expected_utility
#print axioms Kreps.TimeAndUncertainty.sevenOrdinalUtility_order
#print axioms Kreps.TimeAndUncertainty.sevenPredecessor
#print axioms Kreps.TimeAndUncertainty.sevenTree
#print axioms Kreps.TimeAndUncertainty.seven_ancestry
#print axioms Kreps.TimeAndUncertainty.sevenDividends
#print axioms Kreps.TimeAndUncertainty.sevenMarket
#print axioms Kreps.TimeAndUncertainty.sevenQuotesB
#print axioms Kreps.TimeAndUncertainty.sevenQuotesD
#print axioms Kreps.TimeAndUncertainty.sevenQuotesC
#print axioms Kreps.TimeAndUncertainty.sevenStatePricesD
#print axioms Kreps.TimeAndUncertainty.seven_market_pricing
#print axioms Kreps.TimeAndUncertainty.seven_quotesB_pricing
#print axioms Kreps.TimeAndUncertainty.seven_quotesC_pricing
#print axioms Kreps.TimeAndUncertainty.seven_quotesD_pricing
#print axioms Kreps.TimeAndUncertainty.sevenPersonalPricesD
#print axioms Kreps.TimeAndUncertainty.seven_personalD_pricing
#print axioms Kreps.TimeAndUncertainty.seven_quotesD_incomplete
#print axioms Kreps.TimeAndUncertainty.seven_market_bookSecurities
#print axioms Kreps.TimeAndUncertainty.seven_quotesB_complete
#print axioms Kreps.TimeAndUncertainty.seven_all_markets_viable
#print axioms Kreps.TimeAndUncertainty.seven_epppe_certificate
#print axioms Kreps.TimeAndUncertainty.sevenHoldingsB
#print axioms Kreps.TimeAndUncertainty.sevenHoldingsC
#print axioms Kreps.TimeAndUncertainty.sevenSpotsD
#print axioms Kreps.TimeAndUncertainty.sevenConsumptionD
#print axioms Kreps.TimeAndUncertainty.sevenHoldingsD
#print axioms Kreps.TimeAndUncertainty.problem_16_9b
#print axioms Kreps.TimeAndUncertainty.seven_real_financial_equilibrium
#print axioms Kreps.TimeAndUncertainty.problem_16_9d
#print axioms Kreps.TimeAndUncertainty.problem_16_9c
#print axioms Kreps.TimeAndUncertainty.seven_different_allocation
#print axioms Kreps.TimeAndUncertainty.seven_epppe_log_optimal
#print axioms Kreps.TimeAndUncertainty.polynomial_ae_ne_zero
#print axioms Kreps.TimeAndUncertainty.mvPolynomial_fin_ae_ne_zero
#print axioms Kreps.TimeAndUncertainty.mvPolynomial_ae_ne_zero
#print axioms Kreps.TimeAndUncertainty.scaled_draws_ae
#print axioms Kreps.TimeAndUncertainty.blockMinorPolynomial
#print axioms Kreps.TimeAndUncertainty.blockMinorPolynomial_eval
#print axioms Kreps.TimeAndUncertainty.blockMinorPolynomial_ne_zero
#print axioms Kreps.TimeAndUncertainty.block_minor_ae_nonsingular
#print axioms Kreps.TimeAndUncertainty.block_minors_ae_full_rank
#print axioms Kreps.TimeAndUncertainty.terminalDividendMarket
#print axioms Kreps.TimeAndUncertainty.terminalDividendMarket_pricing
#print axioms Kreps.TimeAndUncertainty.terminalDividendMarket_weighted_value
#print axioms Kreps.TimeAndUncertainty.terminalDividendMarket_complete
#print axioms Kreps.TimeAndUncertainty.terminalDividendMarket_bookSecurities
#print axioms Kreps.TimeAndUncertainty.successor_count_bound_of_nonterminal
#print axioms Kreps.TimeAndUncertainty.complete_market_security_count
#print axioms Kreps.TimeAndUncertainty.terminalBranch
#print axioms Kreps.TimeAndUncertainty.terminalBranch_eq_some
#print axioms Kreps.TimeAndUncertainty.terminalBranch_nonempty
#print axioms Kreps.TimeAndUncertainty.terminalDividendMarket_ae_rank
#print axioms Kreps.TimeAndUncertainty.terminalDividendMarket_ae_complete
#print axioms Kreps.TimeAndUncertainty.problem_16_8_financial
#print axioms Kreps.TimeAndUncertainty.independent_draws_ae_positive
#print axioms Kreps.TimeAndUncertainty.problem_16_8_iid
#print axioms Kreps.TimeAndUncertainty.problem_16_8_uniform
#print axioms Kreps.TimeAndUncertainty.securityCurrencyChange
#print axioms Kreps.TimeAndUncertainty.securityCurrencyChange_transfer
#print axioms Kreps.TimeAndUncertainty.securityCurrencyChange_pricing
#print axioms Kreps.TimeAndUncertainty.securityCurrencyChange_complete
#print axioms Kreps.TimeAndUncertainty.problem_16_8_real
#print axioms Kreps.TimeAndUncertainty.problem_16_8_real_iid
#print axioms Kreps.TimeAndUncertainty.constrainedConsumptionSet
#print axioms Kreps.TimeAndUncertainty.constrainedNetUtility
#print axioms Kreps.TimeAndUncertainty.constrainedProfitIncome
#print axioms Kreps.TimeAndUncertainty.ConstrainedProductionEquilibrium
#print axioms Kreps.TimeAndUncertainty.ConstrainedProductionEquilibrium.mk
#print axioms Kreps.TimeAndUncertainty.ConstrainedProductionEquilibrium.consumption_mem
#print axioms Kreps.TimeAndUncertainty.ConstrainedProductionEquilibrium.budget
#print axioms Kreps.TimeAndUncertainty.ConstrainedProductionEquilibrium.consumer_optimal
#print axioms Kreps.TimeAndUncertainty.ConstrainedProductionEquilibrium.production_mem
#print axioms Kreps.TimeAndUncertainty.ConstrainedProductionEquilibrium.firm_optimal
#print axioms Kreps.TimeAndUncertainty.ConstrainedProductionEquilibrium.clearing
#print axioms Kreps.TimeAndUncertainty.constrained_profit_income_sum
#print axioms Kreps.TimeAndUncertainty.constrained_weak_improvement_cost
#print axioms Kreps.TimeAndUncertainty.problem_16_13_production
#print axioms Kreps.TimeAndUncertainty.commoditySubspacePrice
#print axioms Kreps.TimeAndUncertainty.commoditySubspacePrice_nonnegative
#print axioms Kreps.TimeAndUncertainty.walrasian_to_constrainedProduction
#print axioms Kreps.TimeAndUncertainty.constrainedProduction_top_to_walrasian
#print axioms Kreps.TimeAndUncertainty.constrainedProduction_top_iff
#print axioms Kreps.TimeAndUncertainty.constrainedLNS_top_of_local_insatiability
#print axioms Kreps.TimeAndUncertainty.constrainedProduction_no_firms
#print axioms Kreps.TimeAndUncertainty.constrainedExampleSubspace
#print axioms Kreps.TimeAndUncertainty.constrainedExampleEconomy
#print axioms Kreps.TimeAndUncertainty.constrainedExamplePlan
#print axioms Kreps.TimeAndUncertainty.constrainedExampleSubspace_proper
#print axioms Kreps.TimeAndUncertainty.constrainedExample_equilibrium
#print axioms Kreps.TimeAndUncertainty.constrainedExample_lns
#print axioms Kreps.TimeAndUncertainty.constrainedExample_certificate
#print axioms Kreps.TimeAndUncertainty.FirmBooksClear
#print axioms Kreps.TimeAndUncertainty.firmBooksClear_value
#print axioms Kreps.TimeAndUncertainty.firmBooksClear_nonnegative_value
#print axioms Kreps.TimeAndUncertainty.firmBooksClear_iff
#print axioms Kreps.TimeAndUncertainty.firmBooksClear_single_payout
#print axioms Kreps.TimeAndUncertainty.firmBooksClear_exists_iff
#print axioms Kreps.TimeAndUncertainty.firmBooksClear_modigliani_miller
#print axioms Kreps.TimeAndUncertainty.firmOperatingCash
#print axioms Kreps.TimeAndUncertainty.firmOperatingCash_contingentValue
#print axioms Kreps.TimeAndUncertainty.IncomeFeasiblePlan
#print axioms Kreps.TimeAndUncertainty.incomeFeasiblePlan_iff
#print axioms Kreps.TimeAndUncertainty.incomeFeasiblePlan_monotone
#print axioms Kreps.TimeAndUncertainty.financed_shareholder_budget_independent
#print axioms Kreps.TimeAndUncertainty.financed_shareholder_budget_monotone
#print axioms Kreps.TimeAndUncertainty.firmNetPresentProfit
#print axioms Kreps.TimeAndUncertainty.firmNetPresentProfit_order
#print axioms Kreps.TimeAndUncertainty.firmNetPresentProfit_scale
#print axioms Kreps.TimeAndUncertainty.adjoinSecurities
#print axioms Kreps.TimeAndUncertainty.adjoinSecurities_legitimate
#print axioms Kreps.TimeAndUncertainty.adjoinSecurities_transfer
#print axioms Kreps.TimeAndUncertainty.adjoinSecurities_pricing
#print axioms Kreps.TimeAndUncertainty.adjoinSecurities_complete
#print axioms Kreps.TimeAndUncertainty.initialEquityInherited
#print axioms Kreps.TimeAndUncertainty.LegitimateEquity
#print axioms Kreps.TimeAndUncertainty.initialEquityCash
#print axioms Kreps.TimeAndUncertainty.legitimateEquity_iff
#print axioms Kreps.TimeAndUncertainty.initialEquityCash_decomposition
#print axioms Kreps.TimeAndUncertainty.initialEquityCash_value
#print axioms Kreps.TimeAndUncertainty.equity_supply_one_iff
#print axioms Kreps.TimeAndUncertainty.initialEquity_constant_legitimate
#print axioms Kreps.TimeAndUncertainty.borrowing_finances_production
#print axioms Kreps.TimeAndUncertainty.state_debt_finances_production
#print axioms Kreps.TimeAndUncertainty.financedExampleEquity
#print axioms Kreps.TimeAndUncertainty.financedExampleEquity_pricing
#print axioms Kreps.TimeAndUncertainty.financedExampleEquity_complete
#print axioms Kreps.TimeAndUncertainty.financedExample_dividend_values
#print axioms Kreps.TimeAndUncertainty.FirmConsumerPlan
#print axioms Kreps.TimeAndUncertainty.firmConsumerPlan_iff
#print axioms Kreps.TimeAndUncertainty.firmConsumerPlan_production_iff
#print axioms Kreps.TimeAndUncertainty.firmConsumerPlan_walrasian_budget
#print axioms Kreps.TimeAndUncertainty.initial_shareholder_profit_monotone
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.mk
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.financial_predecessor
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.equity_predecessor
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.equity_trades
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.spot_nonnegative
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.financial_pricing
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.equity_pricing
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.firm_feasible
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.firm_financed
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.firm_optimal
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.consumer_feasible
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.consumer_optimal
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.goods_clearing
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.financial_clearing
#print axioms Kreps.TimeAndUncertainty.ProductionEPPPE.equity_clearing
#print axioms Kreps.TimeAndUncertainty.productionEPPPE_to_walrasian
#print axioms Kreps.TimeAndUncertainty.productionEPPPE_equity_quotes
#print axioms Kreps.TimeAndUncertainty.production_spot_value_clearing
#print axioms Kreps.TimeAndUncertainty.firmEquityMarket
#print axioms Kreps.TimeAndUncertainty.firmEquityMarket_pricing
#print axioms Kreps.TimeAndUncertainty.initialEquityCash_constant
#print axioms Kreps.TimeAndUncertainty.walrasian_to_productionEPPPE
#print axioms Kreps.TimeAndUncertainty.productionEPPPE_single_payout
#print axioms Kreps.TimeAndUncertainty.productionEPPPE_allocation_iff
#print axioms Kreps.TimeAndUncertainty.productionEPPPE_dividend_invariance
#print axioms Kreps.TimeAndUncertainty.problem_16_15_allocations
#print axioms Kreps.TimeAndUncertainty.productionEPPPE_replace_finance
#print axioms Kreps.TimeAndUncertainty.productionEPPPE_modigliani_miller
#print axioms Kreps.TimeAndUncertainty.financingExamplePrice
#print axioms Kreps.TimeAndUncertainty.financingExampleOutput
#print axioms Kreps.TimeAndUncertainty.financingExampleEconomy
#print axioms Kreps.TimeAndUncertainty.financingExample_profit
#print axioms Kreps.TimeAndUncertainty.financingExample_walrasian
#print axioms Kreps.TimeAndUncertainty.financingExample_lns
#print axioms Kreps.TimeAndUncertainty.financingExample_equilibrium
#print axioms Kreps.TimeAndUncertainty.financingExample_two_equilibria
#print axioms Kreps.TimeAndUncertainty.spliceProduction
#print axioms Kreps.TimeAndUncertainty.SameProductionPast
#print axioms Kreps.TimeAndUncertainty.StateSeparableTechnology
#print axioms Kreps.TimeAndUncertainty.spliceProduction_value
#print axioms Kreps.TimeAndUncertainty.stateSeparable_continuation_optimal
#print axioms Kreps.TimeAndUncertainty.stateSeparable_product
#print axioms Kreps.TimeAndUncertainty.firmBooksClear_subtree_value
#print axioms Kreps.TimeAndUncertainty.inheritedValue_samePast
#print axioms Kreps.TimeAndUncertainty.firmEquityMarket_current_value
#print axioms Kreps.TimeAndUncertainty.subsequent_owner_equity_value
#print axioms Kreps.TimeAndUncertainty.firmEquityMarket_root_profit
#print axioms Kreps.TimeAndUncertainty.financed_equity_maximization_iff
#print axioms Kreps.TimeAndUncertainty.subsequent_owner_budget_inclusion
#print axioms Kreps.TimeAndUncertainty.productionEPPPE_subsequent_owner
#print axioms Kreps.TimeAndUncertainty.coupledOutput
#print axioms Kreps.TimeAndUncertainty.coupledRevision
#print axioms Kreps.TimeAndUncertainty.coupledTechnology
#print axioms Kreps.TimeAndUncertainty.coupledTechnology_maximum
#print axioms Kreps.TimeAndUncertainty.coupledTechnology_same_past
#print axioms Kreps.TimeAndUncertainty.coupledTechnology_improvement
#print axioms Kreps.TimeAndUncertainty.coupledTechnology_not_stateSeparable
#print axioms Kreps.TimeAndUncertainty.coupledTechnology_books
