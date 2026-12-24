/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.TwoTypeProgram
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation

/-!
# More than two goods

Laffont and Martimort, Section 2.11.3 (pp. 63-64), (2.56)-(2.59). The agent produces a vector
`q : ι → ℝ` with nonnegative components, at cost `CL(q)` or `CH(q)`; `Φ = CH - CL ≥ 0`.

* `claim_2_multi_optimal_iff`: the optimal menus are exactly those with `qe` maximising `S - CL`,
  `qi` maximising `(1 - ν)(S - CH) - ν Φ`, and rents `Φ(qi)`, `0`. In particular the neglected
  incentive constraint always holds, whether or not the outputs are ordered component by component.
* `claim_2_multi_exists`, `claim_2_multi_unique`: existence under a coercivity condition, uniqueness
  under strict concavity.
* `equation_2_56`, `equation_2_57`, `equation_2_58`: the first-order conditions, component by
  component, for positive components.
* `equation_2_59`, `claim_2_multi_monotone`: implementability.
* `claim_2_multi_example`: two goods for which one component of the second-best output is distorted
  upwards, and exceeds the efficient type's, although the contract is optimal.
-/

namespace Incentives.RentExtraction

variable {ι : Type*}

/-- Output vectors with nonnegative components. -/
def orthant (ι : Type*) : Set (ι → ℝ) := {q | ∀ i, 0 ≤ q i}

/-- Optimality among all incentive feasible menus with nonnegative output vectors, for a surplus `S`
and cost functions `CL`, `CH`. -/
def MultiOptimal (S CL CH : (ι → ℝ) → ℝ) (ν : ℝ) (m : Menu (ι → ℝ)) : Prop :=
  m.IsOptimal (orthant ι) S S CL CH ν (exPost 0 0)

/-- The reduced objective of the inefficient type's output, `(1 - ν)(S - CH) - ν (CH - CL)`. -/
def multiVirt (S CL CH : (ι → ℝ) → ℝ) (ν : ℝ) (q : ι → ℝ) : ℝ :=
  (1 - ν) * (S q - CH q) - ν * (CH q - CL q)

/-- **Section 2.11.3** (Laffont-Martimort, p. 63), complete form. With several outputs, a menu is
optimal among all incentive feasible menus iff the efficient type's output vector maximises
`S - CL`, the inefficient type's maximises `(1 - ν)(S - CH) - ν Φ`, `te = CL(qe) + Φ(qi)` and
`ti = CH(qi)`. -/
theorem claim_2_multi_optimal_iff {S CL CH : (ι → ℝ) → ℝ} {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hC : ∀ q ∈ orthant ι, CL q ≤ CH q) {m : Menu (ι → ℝ)} : MultiOptimal S CL CH ν m ↔
      (m.qe ∈ orthant ι ∧ ∀ q ∈ orthant ι, S q - CL q ≤ S m.qe - CL m.qe) ∧
      (m.qi ∈ orthant ι ∧ ∀ q ∈ orthant ι, multiVirt S CL CH ν q ≤ multiVirt S CL CH ν m.qi) ∧
      m.te = CL m.qe + (CH m.qi - CL m.qi) ∧ m.ti = CH m.qi := by
  have h := Program.optimal_iff (P := Menu.program (orthant ι) S S CL CH ν) (k := 1) (ue := 0)
    (ui := 0) h0 h1 ⟨zero_le_one, fun q _ => by simp only [Menu.program]; ring⟩
    (fun q hq => by rw [zero_add]; exact sub_nonneg.2 (hC q hq)) (K := m.toRent CL CH)
  rw [MultiOptimal, Menu.isOptimal_iff, h]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [Menu.toRent, Menu.program]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- Existence of a maximiser over nonnegative output vectors: `J` continuous, and no better than at
`0` outside some ball. -/
theorem claim_2_multi_exists [Fintype ι] {J : (ι → ℝ) → ℝ} (hJ : ContinuousOn J (orthant ι)) {R : ℝ}
    (hR : ∀ q ∈ orthant ι, R < ‖q‖ → J q ≤ J 0) :
    ∃ q ∈ orthant ι, ∀ x ∈ orthant ι, J x ≤ J q := by
  have hcl : IsClosed (orthant ι) := by
    rw [show orthant ι = ⋂ i, {q | 0 ≤ q i} by ext; simp [orthant]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h0 : (0 : ι → ℝ) ∈ orthant ι := fun _ => le_rfl
  obtain ⟨q, ⟨hq, -⟩, hmax⟩ := ((isCompact_closedBall (0 : ι → ℝ) |R|).inter_left
    hcl).exists_isMaxOn ⟨0, h0, by simp⟩ (hJ.mono Set.inter_subset_left)
  refine ⟨q, hq, fun x hx => ?_⟩
  by_cases hxR : ‖x‖ ≤ |R|
  · exact hmax ⟨hx, by simpa using hxR⟩
  · exact (hR x hx ((le_abs_self R).trans_lt (not_le.1 hxR))).trans (hmax ⟨h0, by simp⟩)

/-- Uniqueness of a maximiser under strict concavity. -/
theorem claim_2_multi_unique {J : (ι → ℝ) → ℝ} (hJ : StrictConcaveOn ℝ (orthant ι) J)
    {x y : ι → ℝ} (hx : x ∈ orthant ι ∧ ∀ q ∈ orthant ι, J q ≤ J x)
    (hy : y ∈ orthant ι ∧ ∀ q ∈ orthant ι, J q ≤ J y) : x = y := by
  by_contra hne
  have hm := hJ.2 hx.1 hy.1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have h1 := hx.2 _ (hJ.1 hx.1 hy.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h2 := hy.2 x hx.1
  simp only [smul_eq_mul] at hm
  linarith

/-- The first-order condition in component `i`: at a maximiser over the orthant with `q i > 0`, the
partial derivative in direction `i` vanishes. -/
theorem multi_foc [DecidableEq ι] {J : (ι → ℝ) → ℝ} {q : ι → ℝ} (hq : q ∈ orthant ι)
    (hmax : ∀ x ∈ orthant ι, J x ≤ J q) {i : ι} (hi : 0 < q i) {d : ℝ}
    (hd : HasDerivAt (fun t => J (Function.update q i t)) d (q i)) : d = 0 := by
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset (Ici_mem_nhds hi) fun t ht => ?_) hd
  change J (Function.update q i t) ≤ J (Function.update q i (q i))
  rw [Function.update_eq_self]
  refine hmax _ fun j => ?_
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self]; exact ht
  · rw [Function.update_of_ne hne]; exact hq j

/-- **(2.56)** (Laffont-Martimort, p. 63). At an optimal menu, for each component with `qe i > 0`,
marginal value equals marginal cost of the efficient type. The partial derivatives are `Si`,
`Ci`. -/
theorem equation_2_56 [DecidableEq ι] {S CL CH : (ι → ℝ) → ℝ} {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hC : ∀ q ∈ orthant ι, CL q ≤ CH q) {m : Menu (ι → ℝ)} (hm : MultiOptimal S CL CH ν m)
    {i : ι} (hi : 0 < m.qe i) {Si Ci : ℝ}
    (hS : HasDerivAt (fun t => S (Function.update m.qe i t)) Si (m.qe i))
    (hCL : HasDerivAt (fun t => CL (Function.update m.qe i t)) Ci (m.qe i)) : Si = Ci := by
  obtain ⟨⟨a, b⟩, -⟩ := (claim_2_multi_optimal_iff h0 h1 hC).1 hm
  exact sub_eq_zero.1 (multi_foc (J := fun q => S q - CL q) a b hi (hS.sub hCL))

/-- **(2.57)** (Laffont-Martimort, p. 63). At an optimal menu, for each component with `qi i > 0`,
marginal value equals the inefficient type's marginal cost plus `ν/(1 - ν)` times the marginal rent
`Φ_i = CHi - CLi`. -/
theorem equation_2_57 [DecidableEq ι] {S CL CH : (ι → ℝ) → ℝ} {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hC : ∀ q ∈ orthant ι, CL q ≤ CH q) {m : Menu (ι → ℝ)} (hm : MultiOptimal S CL CH ν m)
    {i : ι} (hi : 0 < m.qi i) {Si CLi CHi : ℝ}
    (hS : HasDerivAt (fun t => S (Function.update m.qi i t)) Si (m.qi i))
    (hCL : HasDerivAt (fun t => CL (Function.update m.qi i t)) CLi (m.qi i))
    (hCH : HasDerivAt (fun t => CH (Function.update m.qi i t)) CHi (m.qi i)) :
    Si = CHi + ν / (1 - ν) * (CHi - CLi) := by
  obtain ⟨-, ⟨a, b⟩, -⟩ := (claim_2_multi_optimal_iff h0 h1 hC).1 hm
  have h := multi_foc (J := multiVirt S CL CH ν) a b hi
    (((hS.sub hCH).const_mul (1 - ν)).sub ((hCH.sub hCL).const_mul ν))
  have := (sub_pos.2 h1).ne'
  field_simp; linarith

/-- **(2.58)** (Laffont-Martimort, p. 63). The first-best output vector of a type with cost `C`: for
each positive component, marginal value equals marginal cost. -/
theorem equation_2_58 [DecidableEq ι] {S C : (ι → ℝ) → ℝ} {q : ι → ℝ} (hq : q ∈ orthant ι)
    (hmax : ∀ x ∈ orthant ι, S x - C x ≤ S q - C q) {i : ι} (hi : 0 < q i) {Si Ci : ℝ}
    (hS : HasDerivAt (fun t => S (Function.update q i t)) Si (q i))
    (hC : HasDerivAt (fun t => C (Function.update q i t)) Ci (q i)) : Si = Ci :=
  sub_eq_zero.1 (multi_foc (J := fun q => S q - C q) hq hmax hi (hS.sub hC))

/-- **(2.59)** (Laffont-Martimort, p. 64). A pair of output vectors is part of an incentive
compatible menu iff `CH(qe) - CH(qi) ≥ CL(qe) - CL(qi)`. -/
theorem equation_2_59 {CL CH : (ι → ℝ) → ℝ} {qe qi : ι → ℝ} :
    (∃ te ti, Menu.IncentiveCompatible CL CH ⟨te, qe, ti, qi⟩) ↔
      CH qe - CH qi ≥ CL qe - CL qi := by
  constructor
  · rintro ⟨te, ti, h1, h2⟩
    simp only at h1 h2; linarith
  · intro h
    exact ⟨CL qe + (CH qi - CL qi), CH qi, by simp only; linarith, by simp only; linarith⟩

/-- **p. 64** (Laffont-Martimort). If all partial derivatives of `Φ = CH - CL` are nonnegative
(which follows from `C_{q_i θ} > 0` for all `i`), then (2.59) holds for all output vectors with
`qi ≤ qe` component by component. -/
theorem claim_2_multi_monotone [Finite ι] [DecidableEq ι] {CL CH : (ι → ℝ) → ℝ}
    {D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ q ∈ orthant ι, HasFDerivAt (fun q => CH q - CL q) (D q) q)
    (hp : ∀ q ∈ orthant ι, ∀ i, 0 ≤ D q (Pi.single i 1)) {qe qi : ι → ℝ} (h0 : qi ∈ orthant ι)
    (hle : ∀ i, qi i ≤ qe i) : CH qe - CH qi ≥ CL qe - CL qi := by
  have := Fintype.ofFinite ι
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, qi + t • (qe - qi) ∈ orthant ι := fun t ht i => by
    have := mul_nonneg ht.1 (sub_nonneg.2 (hle i))
    simpa using add_nonneg (h0 i) this
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => CH (qi + t • (qe - qi)) - CL (qi + t • (qe - qi)))
      (D (qi + t • (qe - qi)) (qe - qi)) t := fun t ht => by
    have hline : HasDerivAt (fun t : ℝ => qi + t • (qe - qi)) (qe - qi) t := by
      simpa using ((hasDerivAt_id t).smul_const (qe - qi)).const_add qi
    exact (hd _ (hmem t ht)).comp_hasDerivAt t hline
  have hnn : ∀ q ∈ orthant ι, 0 ≤ D q (qe - qi) := fun q hq => by
    have e : qe - qi = ∑ i, (qe i - qi i) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (sub_nonneg.2 (hle i)) (hp q hq i)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hg t (interior_subset ht)).deriv]; exact hnn _ (hmem t (interior_subset ht)))
  have := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at this
  linarith

/-- Surplus of the two-good example: `13 (q₀ + q₁) - (q₀² + q₀ q₁ + q₁²)/2`. -/
noncomputable def twoGoodS (q : Fin 2 → ℝ) : ℝ :=
  13 * (q 0 + q 1) - (q 0 ^ 2 + q 0 * q 1 + q 1 ^ 2) / 2

/-- Cost of the efficient type in the two-good example. -/
noncomputable def twoGoodCL (q : Fin 2 → ℝ) : ℝ :=
  q 0 + q 1 + (q 0 ^ 2 + q 0 * q 1 + q 1 ^ 2) / 2

/-- Cost of the inefficient type in the two-good example: `Φ(q) = 3 q₀ + q₁`. -/
noncomputable def twoGoodCH (q : Fin 2 → ℝ) : ℝ := twoGoodCL q + 3 * q 0 + q 1

/-- **p. 64** (Laffont-Martimort). An example with two goods, substitutes in the surplus and in the
strictly convex costs, with `ν = 1/2` and marginal costs increasing in the type for both goods. The
first-best outputs are `qs = (4, 4)` and `qbs = (7/3, 13/3)`; the optimal menu has outputs `(4, 4)`
and `(2/3, 14/3)`. The second good is distorted **upwards** (`14/3 > 13/3`), and the inefficient
type produces more of it than the efficient type (`14/3 > 4`), while (2.59) holds. -/
theorem claim_2_multi_example :
    (∀ q ∈ orthant (Fin 2), twoGoodS q - twoGoodCL q ≤
      twoGoodS ![4, 4] - twoGoodCL ![4, 4]) ∧
    (∀ q ∈ orthant (Fin 2), twoGoodS q - twoGoodCH q ≤
      twoGoodS ![7 / 3, 13 / 3] - twoGoodCH ![7 / 3, 13 / 3]) ∧
    MultiOptimal twoGoodS twoGoodCL twoGoodCH (1 / 2)
      ⟨twoGoodCL ![4, 4] + (twoGoodCH ![2 / 3, 14 / 3] - twoGoodCL ![2 / 3, 14 / 3]), ![4, 4],
        twoGoodCH ![2 / 3, 14 / 3], ![2 / 3, 14 / 3]⟩ ∧
    (![2 / 3, 14 / 3] : Fin 2 → ℝ) 1 > (![7 / 3, 13 / 3] : Fin 2 → ℝ) 1 ∧
    (![2 / 3, 14 / 3] : Fin 2 → ℝ) 1 > (![4, 4] : Fin 2 → ℝ) 1 ∧
    twoGoodCH ![4, 4] - twoGoodCH ![2 / 3, 14 / 3] ≥
      twoGoodCL ![4, 4] - twoGoodCL ![2 / 3, 14 / 3] := by
  have hq : ∀ a b : ℝ, 0 ≤ a ^ 2 + a * b + b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have hL : ∀ q ∈ orthant (Fin 2), twoGoodS q - twoGoodCL q ≤
      twoGoodS ![4, 4] - twoGoodCL ![4, 4] := fun q _ => by
    have := hq (q 0 - 4) (q 1 - 4)
    simp only [twoGoodS, twoGoodCL, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  refine ⟨hL, fun q _ => ?_, ?_, ?_, ?_, ?_⟩
  · have := hq (q 0 - 7 / 3) (q 1 - 13 / 3)
    simp only [twoGoodS, twoGoodCH, twoGoodCL, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · refine (claim_2_multi_optimal_iff (by norm_num) (by norm_num) fun q hq' => ?_).2
      ⟨⟨fun i => ?_, hL⟩, ⟨fun i => ?_, fun q _ => ?_⟩, rfl, rfl⟩
    · have h0 := hq' 0
      have h1 := hq' 1
      unfold twoGoodCH; linarith
    · fin_cases i <;> simp
    · fin_cases i <;> simp <;> norm_num
    · have := hq (q 0 - 2 / 3) (q 1 - 14 / 3)
      simp only [multiVirt, twoGoodS, twoGoodCH, twoGoodCL, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith
  · simp; norm_num
  · simp; norm_num
  · simp only [twoGoodCH, twoGoodCL, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Incentives.RentExtraction
