import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix
import KrishnaFoundations.IncompleteInformation
import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Matrices with dominant averages

Krishna, *Auction Theory*, Appendix E, pp. 289-293.

* `DominantAverage`: conditions (E.1) and (E.2); `DominantWeightedAverage`: the version with
  positive weights.
* `lemma_E_1`: `A x = e` has a unique strictly positive solution. It has no other solution either,
  and `A` is nonsingular (`lemma_E_1_det`, `lemma_E_1_unique`). The weighted versions, which the
  book asserts, are `lemma_E_1_weighted` and its companions.
* `claim_E_delete`: deleting a row and the column with the same index preserves the condition.
* `claim_E_dominant_diagonal` (dominance within rows) and `claim_E_dominant_diagonal_column`: a
  matrix with a positive dominant diagonal and nonpositive entries off the diagonal has dominant
  weighted averages. The diagonal must be positive: `claim_E_dominant_diagonal_printed_false`.

The proof of Lemma E.1 differs from the book's induction. Everything rests on one comparison,
`averaging`: split the indices into those with `d_i > 0` and those with `d_i ≤ 0`. In each column
the average over the group that contains the diagonal entry exceeds the average over the other
group, so the average of `M d` over the first group exceeds its average over the second. The same
comparison is used in Chapter 9 in place of the uniqueness theorem for differential equations.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*}

/-- **The averaging comparison.** Let `M` have dominant (weighted) averages on the index set `S`,
and let `d` have a positive entry. It is impossible that `(M d)_i ≤ t` wherever `d_i > 0` and
`(M d)_i ≥ t` wherever `d_i ≤ 0`, if `t ≤ 0` or if some `d_i ≤ 0`. -/
theorem averaging {S : Finset ι} {w : ι → ℝ} {M : ι → ι → ℝ} {d : ι → ℝ} {t : ℝ}
    (hw : ∀ i ∈ S, 0 < w i)
    (h1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → M i j * ∑ k ∈ S, w k < ∑ k ∈ S, w k * M k j)
    (h2 : ∀ j ∈ S, 0 < ∑ k ∈ S, w k * M k j)
    (hP : ∃ i ∈ S, 0 < d i)
    (hup : ∀ i ∈ S, 0 < d i → ∑ j ∈ S, M i j * d j ≤ t)
    (hlo : ∀ i ∈ S, d i ≤ 0 → t ≤ ∑ j ∈ S, M i j * d j)
    (ht : t ≤ 0 ∨ ∃ i ∈ S, d i ≤ 0) : False := by
  classical
  obtain ⟨i₀, hi₀, hdi₀⟩ := hP
  by_cases hQ : ∃ i ∈ S, d i ≤ 0
  · obtain ⟨k₀, hk₀, hdk₀⟩ := hQ
    set P := S.filter (fun i => 0 < d i) with hPdef
    set Q := S.filter (fun i => ¬ 0 < d i) with hQdef
    have hPm : ∀ i ∈ P, i ∈ S ∧ 0 < d i := fun i hi => Finset.mem_filter.1 hi
    have hQm : ∀ i ∈ Q, i ∈ S ∧ d i ≤ 0 := fun i hi =>
      ⟨(Finset.mem_filter.1 hi).1, not_lt.1 (Finset.mem_filter.1 hi).2⟩
    have hsplit : ∀ f : ι → ℝ, ∑ i ∈ P, f i + ∑ i ∈ Q, f i = ∑ i ∈ S, f i := fun f =>
      Finset.sum_filter_add_sum_filter_not S _ f
    set wP := ∑ i ∈ P, w i
    set wQ := ∑ i ∈ Q, w i
    have hP0 : 0 < wP := Finset.sum_pos (fun i hi => hw i (hPm i hi).1)
      ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hdi₀⟩⟩
    have hQ0 : 0 < wQ := Finset.sum_pos (fun i hi => hw i (hQm i hi).1)
      ⟨k₀, Finset.mem_filter.2 ⟨hk₀, not_lt.2 hdk₀⟩⟩
    have hW : wP + wQ = ∑ k ∈ S, w k := hsplit w
    -- the weighted column sums over the two groups
    have hcol : ∀ j ∈ S, 0 ≤ (wQ * ∑ i ∈ P, w i * M i j - wP * ∑ i ∈ Q, w i * M i j) * d j ∧
        (0 < d j → 0 < (wQ * ∑ i ∈ P, w i * M i j - wP * ∑ i ∈ Q, w i * M i j) * d j) := by
      intro j hj
      have hs := hsplit (fun i => w i * M i j)
      by_cases hd : 0 < d j
      · have hlt : (∑ i ∈ Q, w i * M i j) * (wP + wQ) < wQ * ∑ k ∈ S, w k * M k j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_lt_sum_of_nonempty ⟨k₀, Finset.mem_filter.2 ⟨hk₀, not_lt.2 hdk₀⟩⟩ ?_
          intro i hi
          have hij : i ≠ j := by rintro rfl; exact absurd (hQm i hi).2 (not_le.2 hd)
          have := h1 i (hQm i hi).1 j hj hij
          rw [hW, mul_assoc]
          exact mul_lt_mul_of_pos_left this (hw i (hQm i hi).1)
        have : 0 < (wQ * ∑ i ∈ P, w i * M i j - wP * ∑ i ∈ Q, w i * M i j) * d j := by
          refine mul_pos ?_ hd
          rw [← hs] at hlt
          nlinarith
        exact ⟨this.le, fun _ => this⟩
      · refine ⟨?_, fun h => absurd h hd⟩
        have hlt : (∑ i ∈ P, w i * M i j) * (wP + wQ) < wP * ∑ k ∈ S, w k * M k j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_lt_sum_of_nonempty ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hdi₀⟩⟩ ?_
          intro i hi
          have hij : i ≠ j := by rintro rfl; exact hd (hPm i hi).2
          have := h1 i (hPm i hi).1 j hj hij
          rw [hW, mul_assoc]
          exact mul_lt_mul_of_pos_left this (hw i (hPm i hi).1)
        refine mul_nonneg_of_nonpos_of_nonpos ?_ (not_lt.1 hd)
        rw [← hs] at hlt
        nlinarith
    have hsum : 0 < ∑ j ∈ S, (wQ * ∑ i ∈ P, w i * M i j - wP * ∑ i ∈ Q, w i * M i j) * d j :=
      Finset.sum_pos' (fun j hj => (hcol j hj).1) ⟨i₀, hi₀, (hcol i₀ hi₀).2 hdi₀⟩
    have hex : ∀ R : Finset ι, ∑ i ∈ R, w i * ∑ j ∈ S, M i j * d j =
        ∑ j ∈ S, (∑ i ∈ R, w i * M i j) * d j := by
      intro R
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have heq : ∑ j ∈ S, (wQ * ∑ i ∈ P, w i * M i j - wP * ∑ i ∈ Q, w i * M i j) * d j =
        wQ * ∑ i ∈ P, w i * ∑ j ∈ S, M i j * d j - wP * ∑ i ∈ Q, w i * ∑ j ∈ S, M i j * d j := by
      rw [hex, hex, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hle1 : ∑ i ∈ P, w i * ∑ j ∈ S, M i j * d j ≤ wP * t := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hup i (hPm i hi).1 (hPm i hi).2) (hw i (hPm i hi).1).le
    have hle2 : wQ * t ≤ ∑ i ∈ Q, w i * ∑ j ∈ S, M i j * d j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hlo i (hQm i hi).1 (hQm i hi).2) (hw i (hQm i hi).1).le
    have h3 := mul_le_mul_of_nonneg_left hle1 hQ0.le
    have h4 := mul_le_mul_of_nonneg_left hle2 hP0.le
    rw [heq] at hsum
    linarith [mul_left_comm wQ wP t]
  · have hall : ∀ i ∈ S, 0 < d i := fun i hi => not_le.1 fun h => hQ ⟨i, hi, h⟩
    have ht0 : t ≤ 0 := ht.resolve_right hQ
    have h3 : ∑ i ∈ S, w i * ∑ j ∈ S, M i j * d j ≤ 0 := Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hw i hi).le ((hup i hi (hall i hi)).trans ht0)
    have h4 : ∑ i ∈ S, w i * ∑ j ∈ S, M i j * d j = ∑ j ∈ S, (∑ i ∈ S, w i * M i j) * d j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h5 : 0 < ∑ j ∈ S, (∑ i ∈ S, w i * M i j) * d j :=
      Finset.sum_pos (fun j hj => mul_pos (h2 j hj) (hall j hj)) ⟨i₀, hi₀⟩
    linarith

variable [Fintype ι]

/-- **Dominant average condition** (Krishna, (E.1) and (E.2), p. 289): in every column the
off-diagonal terms are less than the average of the column, and the average is positive. -/
def DominantAverage (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, i ≠ j → A i j < 1 / (Fintype.card ι : ℝ) * ∑ k, A k j) ∧
    ∀ j, 0 < 1 / (Fintype.card ι : ℝ) * ∑ k, A k j

/-- **Dominant weighted average condition** (Krishna, p. 292): the same with the averages taken
with some positive weights that add up to one. -/
def DominantWeightedAverage (A : Matrix ι ι ℝ) : Prop :=
  ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
    (∀ i j, i ≠ j → A i j < ∑ k, w k * A k j) ∧ ∀ j, 0 < ∑ k, w k * A k j

/-- Krishna, p. 292: the weighted condition is weaker (for matrices with at least one row). -/
theorem DominantAverage.weighted [Nonempty ι] {A : Matrix ι ι ℝ} (h : DominantAverage A) :
    DominantWeightedAverage A := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => 1 / (Fintype.card ι : ℝ), fun _ => by positivity, ?_, ?_, ?_⟩
  · simp [hn.ne']
  · intro i j hij
    rw [← Finset.mul_sum]
    exact h.1 i j hij
  · intro j
    rw [← Finset.mul_sum]
    exact h.2 j

/-- The averaging comparison for a matrix with dominant weighted averages. -/
theorem DominantWeightedAverage.averaging {A : Matrix ι ι ℝ} (h : DominantWeightedAverage A)
    {d : ι → ℝ} {t : ℝ} (hP : ∃ i, 0 < d i) (hup : ∀ i, 0 < d i → A.mulVec d i ≤ t)
    (hlo : ∀ i, d i ≤ 0 → t ≤ A.mulVec d i) (ht : t ≤ 0 ∨ ∃ i, d i ≤ 0) : False := by
  obtain ⟨w, hw, hw1, h1, h2⟩ := h
  refine EnglishEfficiency.averaging (S := Finset.univ) (w := w) (M := A) (d := d) (t := t)
    (fun i _ => hw i) ?_ (fun j _ => h2 j) ?_ (fun i _ hi => hup i hi) (fun i _ hi => hlo i hi) ?_
  · intro i _ j _ hij
    rw [hw1, mul_one]
    exact h1 i j hij
  · exact hP.imp fun i hi => ⟨Finset.mem_univ i, hi⟩
  · exact ht.imp id fun h => h.imp fun i hi => ⟨Finset.mem_univ i, hi⟩

/-- A matrix with dominant weighted averages has a trivial kernel. -/
theorem DominantWeightedAverage.eq_zero {A : Matrix ι ι ℝ} (h : DominantWeightedAverage A)
    {d : ι → ℝ} (hd : A.mulVec d = 0) : d = 0 := by
  have key : ∀ e : ι → ℝ, A.mulVec e = 0 → ∀ i, e i ≤ 0 := by
    intro e he i
    by_contra hi
    refine h.averaging (d := e) (t := 0) ⟨i, not_le.1 hi⟩ ?_ ?_ (Or.inl le_rfl)
    · intro k _; rw [he]; rfl
    · intro k _; rw [he]; rfl
  funext i
  refine le_antisymm (key d hd i) ?_
  have := key (-d) (by rw [Matrix.mulVec_neg, hd, neg_zero]) i
  simpa using this

/-- A solution of `A x = e` is strictly positive. -/
theorem DominantWeightedAverage.pos_of_mulVec_eq_one {A : Matrix ι ι ℝ}
    (h : DominantWeightedAverage A) {x : ι → ℝ} (hx : A.mulVec x = 1) (i : ι) : 0 < x i := by
  by_contra hi
  by_cases hP : ∃ k, 0 < x k
  · refine h.averaging (d := x) (t := 1) hP ?_ ?_ (Or.inr ⟨i, not_lt.1 hi⟩)
    · intro k _; rw [hx]; rfl
    · intro k _; rw [hx]; rfl
  · obtain ⟨w, hw, hw1, -, h2⟩ := h
    have h3 : ∑ k, w k * A.mulVec x k = 1 := by simp [hx, hw1]
    have h4 : ∑ k, w k * A.mulVec x k = ∑ j, (∑ k, w k * A k j) * x j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h5 : ∑ j, (∑ k, w k * A k j) * x j ≤ 0 := Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (h2 j).le (not_lt.1 fun hj => hP ⟨j, hj⟩)
    linarith

variable [DecidableEq ι]

/-- **Lemma E.1, weighted version: nonsingularity** (Krishna, p. 293). -/
theorem lemma_E_1_weighted_det {A : Matrix ι ι ℝ} (h : DominantWeightedAverage A) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  exact hv (h.eq_zero hAv)

omit [DecidableEq ι] in
/-- **Lemma E.1, weighted version** (Krishna, p. 293; asserted there without proof). If `A` has
dominant weighted averages, then `A x = e` has a unique strictly positive solution. -/
theorem lemma_E_1_weighted {A : Matrix ι ι ℝ} (h : DominantWeightedAverage A) :
    ∃! x : ι → ℝ, (∀ i, 0 < x i) ∧ A.mulVec x = 1 := by
  classical
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 (lemma_E_1_weighted_det h)
  have hsol : A.mulVec (A⁻¹.mulVec 1) = 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  refine ⟨A⁻¹.mulVec 1, ⟨h.pos_of_mulVec_eq_one hsol, hsol⟩, ?_⟩
  rintro y ⟨-, hy⟩
  have : y - A⁻¹.mulVec 1 = 0 := h.eq_zero (by rw [Matrix.mulVec_sub, hy, hsol, sub_self])
  exact sub_eq_zero.1 this

omit [DecidableEq ι] in
/-- **Lemma E.1, weighted version: uniqueness among all vectors** (Krishna, p. 293). -/
theorem lemma_E_1_weighted_unique {A : Matrix ι ι ℝ} (h : DominantWeightedAverage A)
    {x y : ι → ℝ} (hx : A.mulVec x = 1) (hy : A.mulVec y = 1) : x = y :=
  sub_eq_zero.1 (h.eq_zero (by rw [Matrix.mulVec_sub, hx, hy, sub_self]))

/-- **Lemma E.1, Step 4** (Krishna, pp. 291-292): a matrix with dominant averages is
nonsingular. -/
theorem lemma_E_1_det {A : Matrix ι ι ℝ} (h : DominantAverage A) : A.det ≠ 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact lemma_E_1_weighted_det h.weighted

omit [DecidableEq ι] in
/-- **Lemma E.1** (Krishna, p. 289). If `A` satisfies the dominant average condition, there is a
unique `x ≫ 0` with `A x = e` (E.3). -/
theorem lemma_E_1 {A : Matrix ι ι ℝ} (h : DominantAverage A) :
    ∃! x : ι → ℝ, (∀ i, 0 < x i) ∧ A.mulVec x = 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, ⟨fun i => isEmptyElim i, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  · exact lemma_E_1_weighted h.weighted

omit [DecidableEq ι] in
/-- **Lemma E.1, uniqueness** (Krishna, pp. 291-292): `A x = e` has no other solution, positive or
not. -/
theorem lemma_E_1_unique {A : Matrix ι ι ℝ} (h : DominantAverage A) {x y : ι → ℝ}
    (hx : A.mulVec x = 1) (hy : A.mulVec y = 1) : x = y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  · exact lemma_E_1_weighted_unique h.weighted hx hy

/-! ### Deleting a row and a column -/

/-- Krishna, p. 289: if an entry less than the average of its column is deleted, the average of the
remaining entries is higher. -/
theorem claim_E_delete_average {A : Matrix ι ι ℝ} (h : DominantAverage A) {i j : ι} (hij : i ≠ j) :
    1 / (Fintype.card ι : ℝ) * ∑ k, A k j <
      1 / (Fintype.card {k // k ≠ i} : ℝ) * ∑ k : {k // k ≠ i}, A k j := by
  have hc : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
  have hcard : (Fintype.card {k // k ≠ i} : ℝ) = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.cast_sub hc.le, Nat.cast_one]
  have hsum : ∑ k : {k // k ≠ i}, A k j = ∑ k, A k j - A i j := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ≠ i) (fun k => A k j)]
    have : ∑ k : {k // ¬ k ≠ i}, A k j = A i j := by
      have hu : Unique {k // ¬ k ≠ i} :=
        ⟨⟨⟨i, fun h => h rfl⟩⟩, fun k => Subtype.ext (not_not.1 k.2)⟩
      rw [Fintype.sum_unique]
      exact congrArg (fun k => A k j) (not_not.1 (default : {k // ¬ k ≠ i}).2)
    rw [this]; ring
  have h1 := h.1 i j hij
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hc
  rw [hcard, hsum]
  rw [one_div, one_div, inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ (by linarith) (by linarith)]
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by linarith)] at h1
  nlinarith

/-- **Deletion** (Krishna, p. 289): if `A` satisfies the dominant average condition, so does the
matrix obtained by deleting the `i`th row and the `i`th column. -/
theorem claim_E_delete {A : Matrix ι ι ℝ} (h : DominantAverage A) (i : ι) :
    DominantAverage (A.submatrix (Subtype.val : {k // k ≠ i} → ι) Subtype.val) := by
  refine ⟨fun k j hkj => ?_, fun j => ?_⟩
  · exact (h.1 k j fun h' => hkj (Subtype.ext h')).trans (claim_E_delete_average h j.2.symm)
  · exact (h.2 j).trans (claim_E_delete_average h j.2.symm)

/-! ### The bounds in the book's proof -/

omit [DecidableEq ι] in
/-- **Step 2 of the proof of Lemma E.1** (Krishna, (E.4), (E.5), p. 290). Let `y ≥ 0` have `y_i = 0`
as its only zero entry and solve all equations of `A y = e` except the `i`th. Then
`c = (A y)_i` satisfies `(n - 1) + c > 0` and `c < 1`. -/
theorem equation_E_5 {A : Matrix ι ι ℝ} (h : DominantAverage A) (hn : 1 < Fintype.card ι) {i : ι}
    {y : ι → ℝ} (hyi : y i = 0) (hy : ∀ k, k ≠ i → 0 < y k)
    (hAy : ∀ k, k ≠ i → A.mulVec y k = 1) :
    0 < ((Fintype.card ι : ℝ) - 1) + A.mulVec y i ∧ A.mulVec y i < 1 := by
  classical
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hn i
  constructor
  · have h1 : ∑ k, A.mulVec y k = ((Fintype.card ι : ℝ) - 1) + A.mulVec y i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        Finset.sum_congr rfl fun k hk => hAy k (Finset.ne_of_mem_erase hk)]
      simp [Finset.card_erase_of_mem, Nat.cast_sub hn.le]
    have h2 : ∑ k, A.mulVec y k = ∑ l, (∑ k, A k l) * y l := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm
    have hpos : ∀ l, 0 < ∑ k, A k l := fun l =>
      pos_of_mul_pos_right (h.2 l) (by positivity)
    rw [← h1, h2]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ j, mul_pos (hpos j) (hy j hj)⟩
    by_cases hl : l = i
    · rw [hl, hyi, mul_zero]
    · exact (mul_pos (hpos l) (hy l hl)).le
  · by_contra hc
    refine h.weighted.averaging (d := y) (t := 1) ⟨j, hy j hj⟩ ?_ ?_ (Or.inr ⟨i, hyi.le⟩)
    · intro k hk
      exact (hAy k (by rintro rfl; exact hk.ne' hyi)).le
    · intro k hk
      by_cases hki : k = i
      · rw [hki]; exact not_lt.1 hc
      · exact absurd (hy k hki) (not_lt.2 hk)

omit [DecidableEq ι] in
/-- **(E.6)** (Krishna, p. 290): with `c_i` as in (E.5) for every `i`, `∑ 1 / (1 - c_i) > 1`. -/
theorem equation_E_6 {A : Matrix ι ι ℝ} (h : DominantAverage A) (hn : 1 < Fintype.card ι)
    {y : ι → ι → ℝ} (hyi : ∀ i, y i i = 0) (hy : ∀ i k, k ≠ i → 0 < y i k)
    (hAy : ∀ i k, k ≠ i → A.mulVec (y i) k = 1) :
    1 < ∑ i, 1 / (1 - A.mulVec (y i) i) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ i, 1 / (Fintype.card ι : ℝ) < 1 / (1 - A.mulVec (y i) i) := by
    intro i
    have := equation_E_5 h hn (hyi i) (hy i) (hAy i)
    exact one_div_lt_one_div_of_lt (by linarith [this.2]) (by linarith [this.1])
  calc (1 : ℝ) = ∑ _i : ι, 1 / (Fintype.card ι : ℝ) := by simp [hn0.ne']
    _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h1 i

/-! ### Dominant diagonals -/

/-- Dominant diagonal within rows, with weights `r` for the columns:
`r_i |a_ii| > ∑_{j ≠ i} r_j |a_ij|`. With `r = 1` this is the usual definition. -/
def RowDominantDiagonal (r : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| * r j < |A i i| * r i

/-- Dominant diagonal within columns, with weights `r` for the rows. -/
def ColDominantDiagonal (r : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  RowDominantDiagonal r A.transpose

/-- With a dominant positive diagonal and nonpositive entries elsewhere, the weighted row sums are
positive. -/
theorem RowDominantDiagonal.sum_pos {r : ι → ℝ} {A : Matrix ι ι ℝ} (h : RowDominantDiagonal r A)
    (hdiag : ∀ i, 0 < A i i) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (i : ι) :
    0 < ∑ j, A i j * r j := by
  have h1 := h i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [abs_of_pos (hdiag i)] at h1
  have h2 : ∑ j ∈ Finset.univ.erase i, |A i j| * r j = -∑ j ∈ Finset.univ.erase i, A i j * r j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [abs_of_nonpos (hoff i j (Finset.ne_of_mem_erase hj).symm)]
    ring
  linarith

omit [DecidableEq ι] in
/-- Weights that make all column averages positive can be rescaled to add up to one. -/
theorem dominantWeightedAverage_of_pos [Nonempty ι] {A : Matrix ι ι ℝ} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (h : ∀ j, 0 < ∑ k, w k * A k j) :
    DominantWeightedAverage A := by
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have h1 : ∀ j, 0 < ∑ k, w k / (∑ i, w i) * A k j := by
    intro j
    have : ∑ k, w k / (∑ i, w i) * A k j = (∑ k, w k * A k j) / ∑ i, w i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact div_pos (h j) hW
  exact ⟨fun k => w k / ∑ i, w i, fun i => div_pos (hw i) hW,
    by simp only [← Finset.sum_div, div_self hW.ne'],
    fun i j hij => (hoff i j hij).trans_lt (h1 j), h1⟩

/-- **Dominant diagonal, within columns** (Krishna, p. 293). If `A` has a positive dominant diagonal
within columns, and `a_ij ≤ 0` for `i ≠ j`, it has dominant weighted averages. -/
theorem claim_E_dominant_diagonal_column [Nonempty ι] {A : Matrix ι ι ℝ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (h : ColDominantDiagonal r A) (hdiag : ∀ i, 0 < A i i)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) : DominantWeightedAverage A := by
  refine dominantWeightedAverage_of_pos hr hoff fun j => ?_
  have := h.sum_pos hdiag (fun i k hik => hoff k i hik.symm) j
  simpa only [Matrix.transpose_apply, mul_comm] using this

/-- **Dominant diagonal, within rows** (Krishna, p. 293). If `A` has a positive dominant diagonal
within rows, and `a_ij ≤ 0` for `i ≠ j`, it has dominant weighted averages. The weights come from
Lemma E.1, applied to the transpose. -/
theorem claim_E_dominant_diagonal [Nonempty ι] {A : Matrix ι ι ℝ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (h : RowDominantDiagonal r A) (hdiag : ∀ i, 0 < A i i)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) : DominantWeightedAverage A := by
  have hB : DominantWeightedAverage (Matrix.of fun j i => A i j * r j) := by
    refine dominantWeightedAverage_of_pos (w := fun _ => 1) (fun _ => one_pos) ?_ ?_
    · intro j i hij
      exact mul_nonpos_of_nonpos_of_nonneg (hoff i j hij.symm) (hr j).le
    · intro i
      simpa using h.sum_pos hdiag hoff i
  obtain ⟨w, ⟨hw, hBw⟩, -⟩ := lemma_E_1_weighted hB
  refine dominantWeightedAverage_of_pos hw hoff fun j => ?_
  have h1 := congrFun hBw j
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply] at h1
  have h2 : (∑ k, w k * A k j) * r j = 1 := by
    rw [← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact pos_of_mul_pos_left (h2 ▸ one_pos) (hr j).le

/-- **The last claim of Appendix E is false without a sign on the diagonal** (Krishna, p. 293). The
matrix `-I` has a dominant diagonal, within rows and within columns, and its other entries are
zero, but its weighted column averages are negative. -/
theorem claim_E_dominant_diagonal_printed_false :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, RowDominantDiagonal 1 A ∧ ColDominantDiagonal 1 A ∧
      (∀ i j, i ≠ j → A i j ≤ 0) ∧ ¬ DominantWeightedAverage A := by
  have hrow : RowDominantDiagonal 1 (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro i
    rw [Finset.sum_eq_zero fun j hj => ?_]
    · simp
    · simp [(Finset.ne_of_mem_erase hj).symm]
  refine ⟨-1, hrow, ?_, ?_, ?_⟩
  · rw [ColDominantDiagonal, Matrix.transpose_neg, Matrix.transpose_one]
    exact hrow
  · intro i j hij
    simp [hij]
  · rintro ⟨w, hw, -, -, h2⟩
    have := h2 0
    simp [Matrix.one_apply] at this
    linarith [hw 0]

/-- The conditions of this file are satisfiable: a matrix with positive entries off the diagonal
and dominant averages (the matrix of Example 9.2). -/
theorem dominantAverage_instance :
    DominantAverage !![1, 0, 1/3; 1/3, 1, 0; 0, 1/3, (1 : ℝ)] := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three] <;> norm_num
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Interdependent valuations and crossing conditions

Krishna, *Auction Theory*, Sections 9.1 and 9.3, pp. 130-136, and Problem 9.2, p. 144.

* `Valuations ι`: the standing assumptions of Chapter 9. Signals lie in the box `∏ [0, ω_i]`; each
  value `v_i` is continuously differentiable there, with one-sided derivatives at the boundary;
  `v_i(0) = 0`, `∂v_i/∂x_j ≥ 0` and `∂v_i/∂x_i > 0`. The partial derivatives are the field `dv`,
  and `equation_9_2` identifies them with derivatives in one variable.
* `SingleCrossing` (9.1) and `AverageCrossing` (9.4), and their versions for arbitrary functions,
  `SingleCrossingOn` and `AverageCrossingOn`.
* `equation_9_5`, `averageCrossing_singleCrossing`, `averageCrossing_iff_singleCrossing`.
* `singleCrossing_raise`: if `j` has a maximal value, then after an increase of `x_j` alone he has
  the only maximal value. This is how the condition is used (Figure 9.1).
* Separable and private values satisfy the average crossing condition; pure common values violate
  the single crossing condition.
* `Valuations.linear`: linear valuations, which supply instances and examples.
* `problem_9_2`: ordinality. "Increasing" must mean a positive derivative
  (`problem_9_2_printed_false`).
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*}

/-- The value of bidder `l` is maximal at the signals `x`. -/
def IsMaximal (v : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (l : ι) : Prop := ∀ k, v k x ≤ v l x

/-- **Single crossing condition** (Krishna, (9.1), p. 130) for functions `v` with partial
derivatives `dv i j = ∂v_i/∂x_j` on a set `B` of signals: `∂v_j/∂x_j > ∂v_i/∂x_j` wherever the
values of `i` and `j` are equal and maximal. -/
def SingleCrossingOn (B : Set (ι → ℝ)) (v : ι → (ι → ℝ) → ℝ) (dv : ι → ι → (ι → ℝ) → ℝ) :
    Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ B, IsMaximal v x i → IsMaximal v x j → dv i j x < dv j j x

/-- The average over the bidders in `A` (Krishna, p. 134). It is used for values and for partial
derivatives. -/
noncomputable def average (A : Finset ι) (f : ι → ℝ) : ℝ := 1 / (A.card : ℝ) * ∑ i ∈ A, f i

/-- **Average crossing condition** (Krishna, (9.4), p. 134) for functions `v` with partial
derivatives `dv` on a set `B`: for every set `A` of bidders and `i ≠ j` in `A`, the influence of
`x_j` on `v_i` is less than its influence on the average of the values in `A`, wherever the values
of all bidders in `A` are maximal. -/
def AverageCrossingOn (B : Set (ι → ℝ)) (v : ι → (ι → ℝ) → ℝ) (dv : ι → ι → (ι → ℝ) → ℝ) :
    Prop :=
  ∀ A : Finset ι, ∀ x ∈ B, (∀ l ∈ A, IsMaximal v x l) →
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → dv i j x < average A fun k => dv k j x

/-- The inequality of the average crossing condition, multiplied by the number of bidders. -/
theorem lt_average_iff {A : Finset ι} (hA : A.Nonempty) {f : ι → ℝ} {t : ℝ} :
    t < average A f ↔ t * (A.card : ℝ) < ∑ k ∈ A, f k := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [average, one_div, inv_mul_eq_div, lt_div_iff₀ hc]

/-- Krishna, p. 134: not all influences can be below average, so the influence of `x_j` on `v_j`
is above average. -/
theorem average_lt_of_others_lt {A : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ A)
    (h2 : ∃ i ∈ A, i ≠ j) (h : ∀ i ∈ A, i ≠ j → f i < average A f) : average A f < f j := by
  classical
  by_contra hc
  obtain ⟨i, hi, hij⟩ := h2
  have hA : A.Nonempty := ⟨j, hj⟩
  have hc0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h1 : ∑ k ∈ A, f k < ∑ _k ∈ A, average A f := by
    refine Finset.sum_lt_sum (fun k hk => ?_) ⟨i, hi, h i hi hij⟩
    by_cases hkj : k = j
    · rw [hkj]; exact not_lt.1 hc
    · exact (h k hk hkj).le
  rw [Finset.sum_const, nsmul_eq_mul, average, ← mul_assoc, mul_one_div_cancel hc0.ne',
    one_mul] at h1
  exact lt_irrefl _ h1

/-- **(9.5)** (Krishna, p. 134): under the average crossing condition
`∂v_j/∂x_j > ∂v̄_A/∂x_j > ∂v_i/∂x_j` for `i ≠ j` in `A`, wherever the values in `A` are
maximal. -/
theorem equation_9_5 {B : Set (ι → ℝ)} {v : ι → (ι → ℝ) → ℝ} {dv : ι → ι → (ι → ℝ) → ℝ}
    (h : AverageCrossingOn B v dv) {A : Finset ι} {x : ι → ℝ} (hx : x ∈ B)
    (hA : ∀ l ∈ A, IsMaximal v x l) {i j : ι} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    (average A fun k => dv k j x) < dv j j x ∧ dv i j x < average A fun k => dv k j x :=
  ⟨average_lt_of_others_lt (f := fun k => dv k j x) hj ⟨i, hi, hij⟩
    fun k hk hkj => h A x hx hA k hk j hj hkj, h A x hx hA i hi j hj hij⟩

/-- **Average crossing implies single crossing** (Krishna, p. 134). -/
theorem averageCrossing_singleCrossing {B : Set (ι → ℝ)} {v : ι → (ι → ℝ) → ℝ}
    {dv : ι → ι → (ι → ℝ) → ℝ} (h : AverageCrossingOn B v dv) : SingleCrossingOn B v dv := by
  classical
  intro i j hij x hx hi hj
  have := equation_9_5 h (A := {i, j}) hx (by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hi
    · rw [Finset.mem_singleton.1 hl]; exact hj)
    (Finset.mem_insert_self i _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hij
  exact this.2.trans this.1

/-- **With two bidders the conditions are equivalent** (Krishna, p. 134). -/
theorem averageCrossing_iff_singleCrossing [Fintype ι] (h2 : Fintype.card ι = 2)
    {B : Set (ι → ℝ)} {v : ι → (ι → ℝ) → ℝ} {dv : ι → ι → (ι → ℝ) → ℝ} :
    AverageCrossingOn B v dv ↔ SingleCrossingOn B v dv := by
  classical
  refine ⟨averageCrossing_singleCrossing, fun h A x hx hA i hi j hj hij => ?_⟩
  have hAeq : A = {i, j} := by
    have hsub : ({i, j} : Finset ι) ⊆ A := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hi
      · rwa [Finset.mem_singleton.1 hk]
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair hij, ← h2]
    exact Finset.card_le_univ A
  rw [lt_average_iff ⟨i, hi⟩, hAeq, Finset.sum_pair hij, Finset.card_pair hij]
  have := h i j hij x hx (hA i hi) (hA j hj)
  push_cast
  linarith

/-- **Interdependent valuations** (Krishna, p. 130). Bidder `i`'s signal lies in `[0, ω_i]`, and
his value `v_i(x)` is a continuously differentiable function of all signals on the closed box, with
partial derivatives `dv i j = ∂v_i/∂x_j`. Moreover `v_i(0) = 0`, `∂v_i/∂x_j ≥ 0`, and
`∂v_i/∂x_i > 0`. -/
structure Valuations (ι : Type*) [Fintype ι] where
  ω : ι → ℝ
  ω_pos : ∀ i, 0 < ω i
  v : ι → (ι → ℝ) → ℝ
  dv : ι → ι → (ι → ℝ) → ℝ
  hasFDeriv : ∀ i, ∀ x ∈ Set.Icc 0 ω, HasFDerivWithinAt (v i)
    (∑ j, dv i j x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) (Set.Icc 0 ω) x
  dv_cont : ∀ i j, ContinuousOn (dv i j) (Set.Icc 0 ω)
  v_zero : ∀ i, v i 0 = 0
  dv_nonneg : ∀ i j, ∀ x ∈ Set.Icc 0 ω, 0 ≤ dv i j x
  dv_own_pos : ∀ i, ∀ x ∈ Set.Icc 0 ω, 0 < dv i i x

variable [Fintype ι]

namespace Valuations

variable (V : Valuations ι)

/-- The set of signal profiles, `∏_i [0, ω_i]`. -/
abbrev box : Set (ι → ℝ) := Set.Icc 0 V.ω

/-- The zero profile is a signal profile. -/
theorem zero_mem : (0 : ι → ℝ) ∈ V.box := ⟨le_rfl, fun i => (V.ω_pos i).le⟩

/-- The highest signals form a signal profile. -/
theorem omega_mem : V.ω ∈ V.box := ⟨fun i => (V.ω_pos i).le, le_rfl⟩

/-- The set of signal profiles is convex. -/
theorem convex_box : Convex ℝ V.box := convex_Icc 0 V.ω

/-- Values are continuous. -/
theorem v_cont (i : ι) : ContinuousOn (V.v i) V.box := fun x hx =>
  (V.hasFDeriv i x hx).continuousWithinAt

/-- **Single crossing condition** (Krishna, (9.1), p. 130). -/
def SingleCrossing : Prop := SingleCrossingOn V.box V.v V.dv

/-- **Average crossing condition** (Krishna, (9.4), p. 134). -/
def AverageCrossing : Prop := AverageCrossingOn V.box V.v V.dv

/-- A mean value theorem for each value function. -/
theorem mean_value (i : ι) {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) :
    ∃ z ∈ segment ℝ x y, V.v i y - V.v i x = ∑ j, V.dv i j z * (y j - x j) := by
  obtain ⟨z, hz, h⟩ := domain_mvt (V.hasFDeriv i) V.convex_box hx hy
  refine ⟨z, hz, h.trans ?_⟩
  simp

/-- Values are nondecreasing in all signals. -/
theorem v_mono (i : ι) {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) (hxy : x ≤ y) :
    V.v i x ≤ V.v i y := by
  obtain ⟨z, hz, h⟩ := V.mean_value i hx hy
  have hzb := V.convex_box.segment_subset hx hy hz
  have : 0 ≤ ∑ j, V.dv i j z * (y j - x j) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (V.dv_nonneg i j z hzb) (sub_nonneg.2 (hxy j))
  linarith

/-- Values are strictly increasing in the bidder's own signal. -/
theorem v_strict (i : ι) {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) (hxy : x ≤ y)
    (hi : x i < y i) : V.v i x < V.v i y := by
  obtain ⟨z, hz, h⟩ := V.mean_value i hx hy
  have hzb := V.convex_box.segment_subset hx hy hz
  have : 0 < ∑ j, V.dv i j z * (y j - x j) := Finset.sum_pos'
    (fun j _ => mul_nonneg (V.dv_nonneg i j z hzb) (sub_nonneg.2 (hxy j)))
    ⟨i, Finset.mem_univ i, mul_pos (V.dv_own_pos i z hzb) (sub_pos.2 hi)⟩
  linarith

/-- Values are nonnegative. -/
theorem v_nonneg (i : ι) {x : ι → ℝ} (hx : x ∈ V.box) : 0 ≤ V.v i x := by
  rw [← V.v_zero i]
  exact V.v_mono i V.zero_mem hx hx.1

variable [DecidableEq ι]

omit [Fintype ι] in
/-- Changing one signal within its range. -/
theorem update_mem_Icc {ω x : ι → ℝ} (hx : x ∈ Set.Icc 0 ω) {j : ι} {t : ℝ}
    (ht : t ∈ Set.Icc 0 (ω j)) : Function.update x j t ∈ Set.Icc 0 ω := by
  constructor
  · intro k
    by_cases h : k = j
    · subst h; simpa using ht.1
    · simpa [h] using hx.1 k
  · intro k
    by_cases h : k = j
    · subst h; simpa using ht.2
    · simpa [h] using hx.2 k

/-- **(9.2)** (Krishna, p. 131): `v'_ij(x)` is the derivative of `v_i` with respect to `x_j`, the
other signals being fixed (one-sided at the ends of `[0, ω_j]`). -/
theorem equation_9_2 (i j : ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    HasDerivWithinAt (fun t => V.v i (Function.update x j t)) (V.dv i j x) (Set.Icc 0 (V.ω j))
      (x j) := by
  have h1 : HasDerivWithinAt (Function.update x j) (Pi.single j 1) (Set.Icc 0 (V.ω j)) (x j) :=
    (hasDerivAt_update x j (x j)).hasDerivWithinAt
  have h2 := V.hasFDeriv i x hx
  rw [← Function.update_eq_self j x] at h2
  have h3 := h2.comp_hasDerivWithinAt (x j) h1 (fun t ht => update_mem_Icc hx ht)
  have h4 : (∑ k, V.dv i k (Function.update x j (x j)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k) (Pi.single j 1) = V.dv i j x := by
    simp [Pi.single_apply]
  rw [h4] at h3
  exact h3

/-- The derivative within `[0, ω_j]` is unique. -/
theorem dv_unique {i j : ι} {x : ι → ℝ} (hx : x ∈ V.box) {d : ℝ}
    (h : HasDerivWithinAt (fun t => V.v i (Function.update x j t)) d (Set.Icc 0 (V.ω j)) (x j)) :
    V.dv i j x = d :=
  (uniqueDiffOn_Icc (V.ω_pos j) (x j) ⟨hx.1 j, hx.2 j⟩).eq_deriv _ (V.equation_9_2 i j hx) h

/-- The average of the influences of `x_j` is its influence on the average value `v̄_A`
(Krishna, p. 134). -/
theorem hasDeriv_average (A : Finset ι) (j : ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    HasDerivWithinAt (fun t => average A fun i => V.v i (Function.update x j t))
      (average A fun i => V.dv i j x) (Set.Icc 0 (V.ω j)) (x j) := by
  unfold average
  exact (HasDerivWithinAt.fun_sum fun i _ => V.equation_9_2 (x := x) i j hx).const_mul _

/-! ### Using the single crossing condition -/

variable {V}

omit [DecidableEq ι] in
/-- Near a point where `i` and `j` both have maximal values, an increase of `x_j` alone raises
`v_j` by more than `v_i`. -/
theorem SingleCrossing.local_gain (h : V.SingleCrossing) {i j : ι} (hij : i ≠ j) {x : ι → ℝ}
    (hx : x ∈ V.box) (hi : IsMaximal V.v x i) (hj : IsMaximal V.v x j) :
    ∃ ε > 0, ∀ y ∈ V.box, ∀ z ∈ V.box, dist y x < ε → dist z x < ε → (∀ k, k ≠ j → y k = z k) →
      y j < z j → V.v i z - V.v i y < V.v j z - V.v j y := by
  have hlt := h i j hij x hx hi hj
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  have h1 := (V.dv_cont i j x hx).eventually_lt continuousWithinAt_const hm1
  have h2 := continuousWithinAt_const.eventually_lt (V.dv_cont j j x hx) hm2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
  refine ⟨ε, hε, fun y hy z hz hyx hzx hoff hyz => ?_⟩
  have hseg : segment ℝ y z ⊆ Metric.ball x ε ∩ V.box := fun u hu =>
    ⟨(convex_ball x ε).segment_subset hyx hzx hu, V.convex_box.segment_subset hy hz hu⟩
  have hsum : ∀ (l : ι) (u : ι → ℝ), ∑ k, V.dv l k u * (z k - y k) = V.dv l j u * (z j - y j) :=
    fun l u => Finset.sum_eq_single j (fun k _ hk => by rw [hoff k hk, sub_self, mul_zero])
      fun hj => absurd (Finset.mem_univ j) hj
  obtain ⟨u, hu, hu'⟩ := V.mean_value i hy hz
  obtain ⟨w, hw, hw'⟩ := V.mean_value j hy hz
  rw [hu', hw', hsum, hsum]
  exact mul_lt_mul_of_pos_right ((hball (hseg hu)).1.trans (hball (hseg hw)).2) (sub_pos.2 hyz)

/-- **How single crossing is used** (Krishna, Figure 9.1, pp. 131-132): if the value of `j` is
maximal at `x` and `x_j` alone increases, the value of `j` becomes strictly higher than all
others. In particular `v_j` and `v_i`, as functions of `x_j`, cross at most once at the top. -/
theorem singleCrossing_raise (h : V.SingleCrossing) {j : ι} {x : ι → ℝ} (hx : x ∈ V.box)
    (hj : IsMaximal V.v x j) {t : ℝ} (ht : x j < t) (ht' : t ≤ V.ω j) {i : ι} (hij : i ≠ j) :
    V.v i (Function.update x j t) < V.v j (Function.update x j t) := by
  have hmem : ∀ s ∈ Set.Icc (x j) t, Function.update x j s ∈ V.box := fun s hs =>
    update_mem_Icc hx ⟨(hx.1 j).trans hs.1, hs.2.trans ht'⟩
  have hupd : Continuous (Function.update x j) := continuous_const.update j continuous_id
  have hcont : ∀ k, ContinuousOn (fun s => V.v k (Function.update x j s)) (Set.Icc (x j) t) :=
    fun k => (V.v_cont k).comp hupd.continuousOn hmem
  -- local comparison along the path
  have hloc : ∀ s ∈ Set.Icc (x j) t, IsMaximal V.v (Function.update x j s) j → ∀ k, k ≠ j →
      V.v k (Function.update x j s) = V.v j (Function.update x j s) → ∃ δ > 0,
        ∀ r ∈ Set.Icc (x j) t, ∀ r' ∈ Set.Icc (x j) t, |r - s| < δ → |r' - s| < δ → r < r' →
          V.v k (Function.update x j r') - V.v k (Function.update x j r) <
            V.v j (Function.update x j r') - V.v j (Function.update x j r) := by
    intro s hs hmax k hk heq
    obtain ⟨ε, hε, hg⟩ := h.local_gain hk (hmem s hs) (fun l => heq ▸ hmax l) hmax
    obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hupd s ε hε
    refine ⟨δ, hδ, fun r hr r' hr' hrs hrs' hlt => ?_⟩
    refine hg _ (hmem r hr) _ (hmem r' hr') (hd r hrs) (hd r' hrs') (fun l hl => ?_) (by simpa)
    simp [hl]
  have hweak : Set.Icc (x j) t ⊆ {s | IsMaximal V.v (Function.update x j s) j} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simpa using hj) ?_
    · have : {s | IsMaximal V.v (Function.update x j s) j} ∩ Set.Icc (x j) t =
          Set.Icc (x j) t ∩ ⋂ k, {s ∈ Set.Icc (x j) t |
            V.v k (Function.update x j s) ≤ V.v j (Function.update x j s)} := by
        ext s
        exact ⟨fun h => ⟨h.2, Set.mem_iInter.2 fun k => ⟨h.2, h.1 k⟩⟩,
          fun h => ⟨fun k => (Set.mem_iInter.1 h.2 k).2, h.1⟩⟩
      rw [this]
      exact isClosed_Icc.inter (isClosed_iInter fun k =>
        isClosed_Icc.isClosed_le (hcont k) (hcont j))
    · rintro s ⟨hs, hs'⟩
      have hsI : s ∈ Set.Icc (x j) t := Set.Ico_subset_Icc_self hs'
      have hIoc : ∀ᶠ r in nhdsWithin s (Set.Ioi s), r ∈ Set.Ioc s t := Ioc_mem_nhdsGT hs'.2
      have : ∀ᶠ r in nhdsWithin s (Set.Ioi s), ∀ k,
          V.v k (Function.update x j r) ≤ V.v j (Function.update x j r) := by
        rw [Filter.eventually_all]
        intro k
        by_cases hk : k = j
        · exact Filter.Eventually.of_forall fun r => by rw [hk]
        rcases (hs k).lt_or_eq with hlt | heq
        · have h1 := (hcont k s hsI).eventually_lt (hcont j s hsI) hlt
          have hle : nhdsWithin s (Set.Ioi s) ≤ nhdsWithin s (Set.Icc (x j) t) := by
            refine nhdsWithin_le_of_mem ?_
            filter_upwards [hIoc] with r hr
            exact ⟨hs'.1.trans hr.1.le, hr.2⟩
          exact (h1.filter_mono hle).mono fun r hr => hr.le
        · obtain ⟨δ, hδ, hd⟩ := hloc s hsI hs k hk heq
          have hball : ∀ᶠ r in nhdsWithin s (Set.Ioi s), |r - s| < δ :=
            nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ)
          filter_upwards [hIoc, hball] with r hr hrδ
          have := hd s hsI r ⟨hs'.1.trans hr.1.le, hr.2⟩ (by simpa using hδ) hrδ hr.1
          linarith
      exact this
  have hend : t ∈ Set.Icc (x j) t := ⟨ht.le, le_rfl⟩
  refine lt_of_le_of_ne (hweak hend i) fun heq => ?_
  obtain ⟨δ, hδ, hd⟩ := hloc t hend (hweak hend) i hij heq
  have hr : max (x j) (t - δ / 2) ∈ Set.Icc (x j) t := ⟨le_max_left _ _, max_le ht.le (by linarith)⟩
  have hrt : max (x j) (t - δ / 2) < t := max_lt ht (by linarith)
  have hrd : |max (x j) (t - δ / 2) - t| < δ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hrt)]
    linarith [le_max_right (x j) (t - δ / 2)]
  have h1 := hd _ hr t hend hrd (by simpa using hδ) hrt
  have h2 := hweak hr i
  linarith

end Valuations

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Classes of valuations

Krishna, *Auction Theory*, Sections 9.3 and 9.4, pp. 134-136, and Problem 9.2, p. 144.

* `separable_averageCrossing`: `v_i(x) = u_i(x_i) + w(x)` with `u_i' > 0` satisfies the average
  crossing condition; private values are the case `w = 0`. Pure common values violate the single
  crossing condition (footnote 1), but are the limit of separable values (`common_limit`).
* `Valuations.linear`: linear valuations, and a criterion for the average crossing condition.
* `Valuations.compose` and `problem_9_2`: ordinality.
* `figure_9_3_single`, `figure_9_3_average`: the regions of Figure 9.3.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-! ### Separable, private and common values -/

/-- With separable values, the influence of `x_j` on `v_j` exceeds its influence on any other value
by `u_j'(x_j)`. -/
theorem separable_dv (V : Valuations ι) {u u' : ι → ℝ → ℝ} {w : (ι → ℝ) → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i) + w x)
    (hu : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), HasDerivWithinAt (u i) (u' i t) (Set.Icc 0 (V.ω i)) t)
    {i j : ι} (hij : i ≠ j) {x : ι → ℝ} (hx : x ∈ V.box) :
    V.dv j j x = V.dv i j x + u' j (x j) := by
  classical
  refine V.dv_unique hx ?_
  have h1 := (V.equation_9_2 i j hx).add (hu j (x j) ⟨hx.1 j, hx.2 j⟩)
  have h2 := h1.sub_const (u i (x i))
  refine h2.congr (fun t ht => ?_) ?_
  · have hm := Valuations.update_mem_Icc hx ht
    simp only [Pi.add_apply]
    rw [hv j _ hm, hv i _ hm]
    simp [hij]
    ring
  · simp only [Pi.add_apply]
    rw [Function.update_eq_self, hv j x hx, hv i x hx]
    ring

/-- **Separable values** (Krishna, p. 136): if `v_i(x) = u_i(x_i) + w(x)` with `u_i' > 0`, the
average crossing condition holds (at every `x`, whether or not the values are maximal). -/
theorem separable_averageCrossing (V : Valuations ι) {u u' : ι → ℝ → ℝ} {w : (ι → ℝ) → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i) + w x)
    (hu : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), HasDerivWithinAt (u i) (u' i t) (Set.Icc 0 (V.ω i)) t)
    (hpos : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), 0 < u' i t) : V.AverageCrossing := by
  classical
  intro A x hx _ i hi j hj hij
  have h0 := hpos j (x j) ⟨hx.1 j, hx.2 j⟩
  rw [lt_average_iff ⟨i, hi⟩]
  have h1 : ∀ k ∈ A, V.dv k j x = V.dv i j x + if k = j then u' j (x j) else 0 := by
    intro k _
    have h2 := separable_dv V hv hu hij hx
    by_cases hk : k = j
    · simp only [hk, ↓reduceIte, h2]
    · have h3 := separable_dv V hv hu hk hx
      simp only [hk, ↓reduceIte, add_zero]
      linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq' A j]
  simp only [hj, ↓reduceIte]
  linarith [mul_comm (V.dv i j x) (A.card : ℝ)]

/-- **Private values** (Krishna, p. 135): `v_i(x) = u_i(x_i)` satisfies the average crossing
condition. The derivative of `u_i` is positive because `∂v_i/∂x_i > 0`. -/
theorem private_averageCrossing (V : Valuations ι) {u : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) : V.AverageCrossing := by
  classical
  -- the profile in which only `x_i = t` is nonzero
  have hmem : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), Function.update (0 : ι → ℝ) i t ∈ V.box :=
    fun i t ht => Valuations.update_mem_Icc V.zero_mem ht
  refine separable_averageCrossing V (u := u)
    (u' := fun i t => V.dv i i (Function.update 0 i t)) (w := fun _ => 0)
    (fun i x hx => by rw [hv i x hx, add_zero]) (fun i t ht => ?_)
    fun i t ht => V.dv_own_pos i _ (hmem i t ht)
  have h := V.equation_9_2 i i (hmem i t ht)
  simp only [Function.update_self, Function.update_idem] at h
  refine h.congr (fun s hs => ?_) ?_
  · rw [hv i _ (hmem i s hs), Function.update_self]
  · rw [hv i _ (hmem i t ht), Function.update_self]

/-- **Pure common values are ruled out** (Krishna, footnote 1, p. 135): if all bidders have the same
value function and there are at least two of them, the single crossing condition fails. -/
theorem common_not_singleCrossing (V : Valuations ι) {w : (ι → ℝ) → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = w x) (h2 : 1 < Fintype.card ι) : ¬ V.SingleCrossing := by
  classical
  intro h
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 h2
  have hmax : ∀ l, IsMaximal V.v 0 l := fun l k => by rw [V.v_zero, V.v_zero]
  refine (h i j hij 0 V.zero_mem (hmax i) (hmax j)).ne ?_
  refine V.dv_unique V.zero_mem ((V.equation_9_2 j j V.zero_mem).congr (fun t ht => ?_) ?_)
  · have hm := Valuations.update_mem_Icc V.zero_mem ht
    rw [hv i _ hm, hv j _ hm]
  · rw [Function.update_eq_self, V.v_zero, V.v_zero]

/-! ### Linear valuations -/

/-- Linear valuations `v_i(x) = ∑_j a_ij x_j` with `a_ij ≥ 0` and `a_ii > 0`. -/
def Valuations.linear (a : ι → ι → ℝ) (ω : ι → ℝ) (hω : ∀ i, 0 < ω i) (h0 : ∀ i j, 0 ≤ a i j)
    (h1 : ∀ i, 0 < a i i) : Valuations ι where
  ω := ω
  ω_pos := hω
  v i x := ∑ j, a i j * x j
  dv i j _ := a i j
  hasFDeriv i x _ := by
    have h : HasFDerivAt (fun x : ι → ℝ => ∑ j, a i j * x j)
        (∑ j, a i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) x :=
      HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).const_mul (a i j)
    exact h.hasFDerivWithinAt
  dv_cont _ _ := continuousOn_const
  v_zero i := by simp
  dv_nonneg i j _ _ := h0 i j
  dv_own_pos i _ _ := h1 i

/-- Linear valuations satisfy the average crossing condition if for every set `A` of bidders each
off-diagonal coefficient of the submatrix is below its column average. -/
theorem linear_averageCrossing {a : ι → ι → ℝ} {ω : ι → ℝ} {hω : ∀ i, 0 < ω i}
    {h0 : ∀ i j, 0 ≤ a i j} {h1 : ∀ i, 0 < a i i}
    (h : ∀ A : Finset ι, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → a i j * (A.card : ℝ) < ∑ k ∈ A, a k j) :
    (Valuations.linear a ω hω h0 h1).AverageCrossing := by
  intro A x _ _ i hi j hj hij
  exact (lt_average_iff ⟨i, hi⟩).2 (h A i hi j hj hij)

/-- **Pure common values as a limiting case** (Krishna, p. 135): with `w(x) = ∑_j a_j x_j` and any
`ε > 0`, the valuations `ε x_i + w(x)` satisfy the average crossing condition; as `ε → 0` they
tend to the common value `w`. -/
theorem common_limit [DecidableEq ι] (a ω : ι → ℝ) (hω : ∀ i, 0 < ω i) (ha : ∀ i, 0 ≤ a i) :
    (∀ ε : ℝ, ∀ hε : 0 < ε, (Valuations.linear (fun i j => (if i = j then ε else 0) + a j) ω hω
      (fun i j => add_nonneg (by split_ifs <;> linarith) (ha j))
      (fun i => by simpa using add_pos_of_pos_of_nonneg hε (ha i))).AverageCrossing) ∧
    ∀ (i : ι) (x : ι → ℝ), Filter.Tendsto
      (fun ε : ℝ => ∑ j, ((if i = j then ε else 0) + a j) * x j) (nhds 0)
      (nhds (∑ j, a j * x j)) := by
  constructor
  · intro ε hε
    refine linear_averageCrossing fun A i hi j hj hij => ?_
    simp only [hij, ↓reduceIte, zero_add, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_const, nsmul_eq_mul, hj]
    linarith [mul_comm (a j) (A.card : ℝ)]
  · intro i x
    have hc : Continuous fun ε : ℝ => ∑ j, ((if i = j then ε else 0) + a j) * x j := by
      refine continuous_finsetSum _ fun j _ => ?_
      by_cases h : i = j
      · simp only [h, ↓reduceIte]; fun_prop
      · simp only [h, ↓reduceIte]; fun_prop
    have := hc.tendsto 0
    simpa using this

/-! ### Ordinality -/

/-- The valuations `w_i = Φ ∘ v_i` for a continuously differentiable `Φ` on `[0, ∞)` with
`Φ(0) = 0` and `Φ' > 0`. -/
noncomputable def Valuations.compose (V : Valuations ι) (Φ Φ' : ℝ → ℝ) (h0 : Φ 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Φ' t) (Set.Ici 0) t) (hc : ContinuousOn Φ' (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < Φ' t) : Valuations ι where
  ω := V.ω
  ω_pos := V.ω_pos
  v i x := Φ (V.v i x)
  dv i j x := Φ' (V.v i x) * V.dv i j x
  hasFDeriv i x hx := by
    have h := (hd _ (V.v_nonneg i hx)).comp_hasFDerivWithinAt x (V.hasFDeriv i x hx)
      fun y hy => V.v_nonneg i hy
    rw [Finset.smul_sum] at h
    refine HasFDerivWithinAt.congr_fderiv h (Finset.sum_congr rfl fun j _ => ?_)
    exact (mul_smul _ _ _).symm
  dv_cont i j := (hc.comp (V.v_cont i) fun _ hx => V.v_nonneg i hx).mul (V.dv_cont i j)
  v_zero i := by rw [V.v_zero, h0]
  dv_nonneg i j x hx := mul_nonneg (hpos _ (V.v_nonneg i hx)).le (V.dv_nonneg i j x hx)
  dv_own_pos i x hx := mul_pos (hpos _ (V.v_nonneg i hx)) (V.dv_own_pos i x hx)

/-- **Problem 9.2** (Krishna, p. 144), for any `Φ` with a positive derivative, continuous or not:
if `v` satisfies the average crossing condition, so do the functions `w_i = Φ ∘ v_i`, whose
partial derivatives are `Φ'(v_i) ∂v_i/∂x_j`. -/
theorem problem_9_2_on (V : Valuations ι) (hV : V.AverageCrossing) {Φ Φ' : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Φ' t) (Set.Ici 0) t) (hpos : ∀ t, 0 ≤ t → 0 < Φ' t) :
    AverageCrossingOn V.box (fun i x => Φ (V.v i x)) fun i j x => Φ' (V.v i x) * V.dv i j x := by
  have hmono : StrictMonoOn Φ (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt) (f' := Φ') (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht ⊢
      exact (hd t (le_of_lt ht)).mono Set.Ioi_subset_Ici_self
    · rw [interior_Ici] at ht
      exact hpos t (le_of_lt ht)
  intro A x hx hA i hi j hj hij
  have hmax : ∀ l ∈ A, IsMaximal V.v x l := fun l hl k =>
    (hmono.le_iff_le (V.v_nonneg k hx) (V.v_nonneg l hx)).1 (hA l hl k)
  have heq : ∀ k ∈ A, V.v k x = V.v i x := fun k hk =>
    le_antisymm (hmax i hi k) (hmax k hk i)
  have h := (lt_average_iff ⟨i, hi⟩).1 (hV A x hx hmax i hi j hj hij)
  refine (lt_average_iff ⟨i, hi⟩).2 ?_
  have hsum : ∑ k ∈ A, Φ' (V.v k x) * V.dv k j x = Φ' (V.v i x) * ∑ k ∈ A, V.dv k j x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [heq k hk]
  rw [hsum, mul_assoc]
  exact mul_lt_mul_of_pos_left h (hpos _ (V.v_nonneg i hx))

/-- **Problem 9.2** (Krishna, p. 144): the average crossing condition is ordinal. If `Φ(0) = 0` and
`Φ` is continuously differentiable with `Φ' > 0`, then `w_i = Φ ∘ v_i` are again valuations in the
sense of the chapter, and satisfy the average crossing condition if `v` does. -/
theorem problem_9_2 (V : Valuations ι) (hV : V.AverageCrossing) (Φ Φ' : ℝ → ℝ) (h0 : Φ 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Φ' t) (Set.Ici 0) t) (hc : ContinuousOn Φ' (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < Φ' t) : (V.compose Φ Φ' h0 hd hc hpos).AverageCrossing :=
  problem_9_2_on V hV hd hpos

/-- Two bidders with private values `v_i = x_i` and signals in `[0, 1]`. -/
def twoPrivate : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then 1 else 0) (fun _ => 1) (fun _ => one_pos)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp)

/-- The two private values satisfy the average crossing condition. -/
theorem twoPrivate_averageCrossing : twoPrivate.AverageCrossing :=
  private_averageCrossing twoPrivate (u := fun _ t => t) fun i x _ => by
    simp [twoPrivate, Valuations.linear]

/-- **Problem 9.2 is false as printed** (Krishna, p. 144): "increasing and differentiable" is not
enough. `Φ(t) = t ^ 3` is strictly increasing, differentiable and `Φ(0) = 0`; the private values
`v_i = x_i` satisfy the average crossing condition; but for `w_i = Φ ∘ v_i` it fails for every
choice of partial derivatives, because they all vanish at `x = 0`. -/
theorem problem_9_2_printed_false :
    ∃ (V : Valuations (Fin 2)) (Φ : ℝ → ℝ), V.AverageCrossing ∧ StrictMono Φ ∧
      Differentiable ℝ Φ ∧ Φ 0 = 0 ∧ ∀ dw : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ,
        (∀ i j, ∀ x ∈ V.box, HasDerivWithinAt (fun t => Φ (V.v i (Function.update x j t)))
          (dw i j x) (Set.Icc 0 (V.ω j)) (x j)) →
        ¬ AverageCrossingOn V.box (fun i x => Φ (V.v i x)) dw := by
  refine ⟨twoPrivate, fun t => t ^ 3, twoPrivate_averageCrossing,
    Odd.strictMono_pow (by decide), differentiable_pow 3, by norm_num, fun dw hdw h => ?_⟩
  have hz : ∀ i j, dw i j 0 = 0 := by
    intro i j
    have h1 := hdw i j 0 twoPrivate.zero_mem
    have h2 := (twoPrivate.equation_9_2 i j twoPrivate.zero_mem).pow 3
    refine (uniqueDiffOn_Icc (twoPrivate.ω_pos j) _
      ⟨le_rfl, (twoPrivate.ω_pos j).le⟩).eq_deriv _ h1 (h2.congr_deriv ?_)
    simp [twoPrivate.v_zero]
  have h1 := h Finset.univ 0 twoPrivate.zero_mem
    (fun l _ k => by simp [twoPrivate.v_zero]) 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    (by decide)
  simp [average, hz] at h1

/-! ### Figure 9.3 -/

/-- **Figure 9.3, left panel** (Krishna, pp. 135-136): rescaling the influences `g_i = v'_ij ≥ 0` of
bidder `j`'s signal to add up to one does not affect the single crossing inequalities, so they say
that the rescaled vector lies in `S_j = {t ∈ Δ : t_i < t_j for i ≠ j}`. -/
theorem figure_9_3_single {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) {j : Fin 3} (hj : 0 < g j) :
    ((∀ i, 0 ≤ g i / ∑ k, g k) ∧ ∑ i, g i / ∑ k, g k = 1) ∧
      ((∀ i, i ≠ j → g i < g j) ↔ ∀ i, i ≠ j → g i / ∑ k, g k < g j / ∑ k, g k) := by
  have hs : 0 < ∑ k, g k := Finset.sum_pos' (fun k _ => hg k) ⟨j, Finset.mem_univ j, hj⟩
  refine ⟨⟨fun i => div_nonneg (hg i) hs.le, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, div_self hs.ne']
  · exact forall₂_congr fun i _ => (div_lt_div_iff_of_pos_right hs).symm

/-- **Figure 9.3, right panel** (Krishna, pp. 135-136): the average of the rescaled influences is
`1/3`, so the average crossing inequalities for all three bidders say that the rescaled vector lies
in `A_j = {t ∈ Δ : t_i < 1/3 for i ≠ j}`. This region is contained in `S_j`, and so implies the
inequalities for pairs of bidders. -/
theorem figure_9_3_average {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) {j : Fin 3} (hj : 0 < g j) :
    ((∀ i, i ≠ j → g i < average Finset.univ g) ↔ ∀ i, i ≠ j → g i / ∑ k, g k < 1 / 3) ∧
      ∀ t : Fin 3 → ℝ, ∑ i, t i = 1 → (∀ i, i ≠ j → t i < 1 / 3) → ∀ i, i ≠ j → t i < t j := by
  have hs : 0 < ∑ k, g k := Finset.sum_pos' (fun k _ => hg k) ⟨j, Finset.mem_univ j, hj⟩
  constructor
  · refine forall₂_congr fun i _ => ?_
    rw [div_lt_iff₀ hs]
    simp [average]
  · rintro t ht h i hi
    have h1 : average Finset.univ t = 1 / 3 := by simp [average, ht]
    have h2 := average_lt_of_others_lt (f := t) (Finset.mem_univ j) ⟨i, Finset.mem_univ i, hi⟩
      fun k _ hk => h1 ▸ h k hk
    rw [h1] at h2
    exact (h i hi).trans h2

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Break-even conditions: local analysis

Krishna, *Auction Theory*, Section 9.5, pp. 137-140.

The break-even conditions (9.6) are stated in the book for prices at which no active bidder has
reached his highest signal. `BreakEvenAt V c p z` extends them to all prices. The vector `c` lists
the signals at which bidders stop: `c_i = x_i` for a bidder who has dropped out with signal `x_i`,
and `c_i = ω_i` for an active one. At the price `p` the vector `z ≤ c` satisfies the conditions if
no value `v_i(z)` exceeds `p`, and `v_i(z) = p` for every `i` with `z_i < c_i`.

At such a point the bidders with `v_i(z) = p` have maximal values, so the average crossing
condition applies to them. This gives two results near a solution:

* `CrossingNear.le` and `CrossingNear.lt`: solutions are ordered by the price, and so unique. This
  replaces the appeal to the uniqueness theorem for differential equations, which does not apply
  directly: `v` is only `C¹`, so the right-hand side of the equation need not be Lipschitz.
* `breakEven_extend`: a solution at `p₀` extends to prices slightly above `p₀`. Lemma E.1 gives the
  direction of motion. The construction stays inside the box, so no extension of `v` beyond the
  highest or lowest signals is needed.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-- **Break-even conditions** (Krishna, (9.6), p. 137), for all prices. Signals stop at the caps
`c`: no value exceeds the price `p`, and all bidders below their caps have the value `p`. -/
def BreakEvenAt (V : Valuations ι) (c : ι → ℝ) (p : ℝ) (z : ι → ℝ) : Prop :=
  0 ≤ z ∧ z ≤ c ∧ ∀ i, V.v i z ≤ p ∧ (z i < c i → V.v i z = p)

/-- A solution of the break-even conditions is a signal profile. -/
theorem BreakEvenAt.mem_box {V : Valuations ι} {c : ι → ℝ} (hc : c ∈ V.box) {p : ℝ} {z : ι → ℝ}
    (h : BreakEvenAt V c p z) : z ∈ V.box := ⟨h.1, h.2.1.trans hc.2⟩

/-- The inequalities of the average crossing condition persist within distance `ε` of `x₀`, for
every group `S` of bidders with value `p₀` at `x₀`; each row of the matrix of partial derivatives
may be evaluated at a different point. -/
def CrossingNear (V : Valuations ι) (x₀ : ι → ℝ) (p₀ ε : ℝ) : Prop :=
  ∀ ξ : ι → ι → ℝ, (∀ i, ξ i ∈ V.box ∧ dist (ξ i) x₀ < ε) → ∀ S : Finset ι,
    (∀ i ∈ S, V.v i x₀ = p₀) → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      V.dv i j (ξ i) * (S.card : ℝ) < ∑ k ∈ S, V.dv k j (ξ k)

/-- If no value at `x₀` exceeds `p₀`, the average crossing inequalities persist near `x₀`. -/
theorem crossingNear {V : Valuations ι} (hV : V.AverageCrossing) {x₀ : ι → ℝ} (hx : x₀ ∈ V.box)
    {p₀ : ℝ} (hp : ∀ i, V.v i x₀ ≤ p₀) : ∃ ε > 0, CrossingNear V x₀ p₀ ε := by
  classical
  have hev : ∀ᶠ ξ : ι → ι → ℝ in nhdsWithin (fun _ => x₀) (Set.univ.pi fun _ => V.box),
      ∀ S : Finset ι, ∀ i j : ι, (∀ i ∈ S, V.v i x₀ = p₀) → i ∈ S → j ∈ S → i ≠ j →
        V.dv i j (ξ i) * (S.card : ℝ) < ∑ k ∈ S, V.dv k j (ξ k) := by
    rw [Filter.eventually_all]; intro S
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases h : (∀ i ∈ S, V.v i x₀ = p₀) ∧ i ∈ S ∧ j ∈ S ∧ i ≠ j
    · obtain ⟨hS, hi, hj, hij⟩ := h
      have ht : ∀ k, Filter.Tendsto (fun ξ : ι → ι → ℝ => V.dv k j (ξ k))
          (nhdsWithin (fun _ => x₀) (Set.univ.pi fun _ => V.box)) (nhds (V.dv k j x₀)) := by
        intro k
        refine (V.dv_cont k j x₀ hx).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (continuous_apply k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · exact eventually_mem_nhdsWithin.mono fun ξ hξ => hξ k (Set.mem_univ k)
      have h0 := (lt_average_iff ⟨i, hi⟩).1
        (hV S x₀ hx (fun l hl k => (hp k).trans_eq (hS l hl).symm) i hi j hj hij)
      exact (((ht i).mul_const _).eventually_lt (tendsto_finsetSum S fun k _ => ht k) h0).mono
        fun _ h _ _ _ _ => h
    · exact Filter.Eventually.of_forall fun ξ hS hi hj hij => absurd ⟨hS, hi, hj, hij⟩ h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨ε, hε, fun ξ hξ S hS i hi j hj hij => ?_⟩
  exact hball ⟨Metric.mem_ball.2 ((dist_pi_lt_iff hε).2 fun i => (hξ i).2),
    fun i _ => (hξ i).1⟩ S i j hS hi hj hij

/-- The mean value theorem for all bidders at once, between two points near `x₀`. -/
theorem exists_rows {V : Valuations ι} {x₀ : ι → ℝ} {ε : ℝ} {y z : ι → ℝ} (hy : y ∈ V.box)
    (hz : z ∈ V.box) (hyε : dist y x₀ < ε) (hzε : dist z x₀ < ε) :
    ∃ ξ : ι → ι → ℝ, (∀ i, ξ i ∈ V.box ∧ dist (ξ i) x₀ < ε) ∧
      ∀ i, V.v i y - V.v i z = ∑ j, V.dv i j (ξ i) * (y j - z j) := by
  choose ξ hξ h using fun i => V.mean_value i hz hy
  exact ⟨ξ, fun i => ⟨V.convex_box.segment_subset hz hy (hξ i),
    (convex_ball x₀ ε).segment_subset hzε hyε (hξ i)⟩, h⟩

/-- The averaging comparison for the matrix of partial derivatives near `x₀`. -/
theorem CrossingNear.averaging {V : Valuations ι} {x₀ : ι → ℝ} {p₀ ε : ℝ}
    (hN : CrossingNear V x₀ p₀ ε) {y z : ι → ℝ} (hy : y ∈ V.box) (hz : z ∈ V.box)
    (hyε : dist y x₀ < ε) (hzε : dist z x₀ < ε) {S : Finset ι} (hS : ∀ i ∈ S, V.v i x₀ = p₀)
    (hoff : ∀ i, i ∉ S → y i = z i) {t : ℝ} (hP : ∃ i ∈ S, z i < y i)
    (hup : ∀ i ∈ S, z i < y i → V.v i y - V.v i z ≤ t)
    (hlo : ∀ i ∈ S, y i ≤ z i → t ≤ V.v i y - V.v i z) (ht : t ≤ 0 ∨ ∃ i ∈ S, y i ≤ z i) :
    False := by
  classical
  obtain ⟨ξ, hξ, hrow⟩ := exists_rows hy hz hyε hzε
  have hsum : ∀ i, V.v i y - V.v i z = ∑ j ∈ S, V.dv i j (ξ i) * (y j - z j) := by
    intro i
    rw [hrow i]
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    rw [hoff j hj, sub_self, mul_zero]
  refine EnglishEfficiency.averaging (S := S) (w := fun _ => 1) (M := fun i j => V.dv i j (ξ i))
    (d := fun j => y j - z j) (t := t) (fun _ _ => one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi j hj hij
    simpa using hN ξ hξ S hS i hi j hj hij
  · intro j hj
    simp only [one_mul]
    exact Finset.sum_pos' (fun k _ => V.dv_nonneg k j _ (hξ k).1)
      ⟨j, hj, V.dv_own_pos j _ (hξ j).1⟩
  · exact hP.imp fun i hi => ⟨hi.1, sub_pos.2 hi.2⟩
  · intro i hi hd
    rw [← hsum i]
    exact hup i hi (sub_pos.1 hd)
  · intro i hi hd
    rw [← hsum i]
    exact hlo i hi (sub_nonpos.1 hd)
  · exact ht.imp id fun h => h.imp fun i hi => ⟨hi.1, sub_nonpos.2 hi.2⟩

/-- **Local monotonicity.** Near `x₀`, let `y` satisfy the break-even conditions at the price `p`
and `z` at a price `q ≥ p`, for the coordinates in which they differ. Then `y ≤ z`. The two points
may have different caps. -/
theorem CrossingNear.le {V : Valuations ι} {x₀ : ι → ℝ} {p₀ ε : ℝ} (hN : CrossingNear V x₀ p₀ ε)
    {y z : ι → ℝ} (hy : y ∈ V.box) (hz : z ∈ V.box) (hyε : dist y x₀ < ε) (hzε : dist z x₀ < ε)
    {p q : ℝ} (hpq : p ≤ q) (h1 : ∀ i, z i < y i → V.v i z = q ∧ V.v i y ≤ p ∧ V.v i x₀ = p₀)
    (h2 : ∀ i, y i < z i → V.v i y = p ∧ V.v i z ≤ q ∧ V.v i x₀ = p₀) : y ≤ z := by
  classical
  by_contra hc
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hc
  refine hN.averaging hy hz hyε hzε (S := Finset.univ.filter fun i => y i ≠ z i) (t := p - q)
    ?_ ?_ ?_ ?_ ?_ (Or.inl (by linarith))
  · intro i hi
    rcases lt_or_gt_of_ne (Finset.mem_filter.1 hi).2 with h | h
    · exact (h2 i h).2.2
    · exact (h1 i h).2.2
  · intro i hi
    by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  · exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 hi₀).ne'⟩, not_le.1 hi₀⟩
  · intro i _ hi
    linarith [(h1 i hi).1, (h1 i hi).2.1]
  · intro i hi hle
    have := h2 i (lt_of_le_of_ne hle (Finset.mem_filter.1 hi).2)
    linarith [this.1, this.2.1]

/-- **Strictness.** Near `x₀`, let `y ≤ z` satisfy the break-even conditions at prices `p < q`. A
bidder whose coordinate does not move has a value strictly below `q` at `z`. -/
theorem CrossingNear.lt {V : Valuations ι} {x₀ : ι → ℝ} {p₀ ε : ℝ} (hN : CrossingNear V x₀ p₀ ε)
    {y z : ι → ℝ} (hy : y ∈ V.box) (hz : z ∈ V.box) (hyε : dist y x₀ < ε) (hzε : dist z x₀ < ε)
    {p q : ℝ} (hpq : p < q) (hyz : y ≤ z)
    (h1 : ∀ i, y i < z i → V.v i y = p ∧ V.v i z ≤ q ∧ V.v i x₀ = p₀) {i : ι} (hi : y i = z i)
    (hi₀ : V.v i x₀ = p₀) (hip : V.v i y ≤ p) : V.v i z < q := by
  classical
  by_contra hc
  by_cases hP : ∃ j, y j < z j
  · obtain ⟨j, hj⟩ := hP
    refine hN.averaging hz hy hzε hyε (S := insert i (Finset.univ.filter fun i => y i ≠ z i))
      (t := q - p) ?_ ?_ ⟨j, ?_, hj⟩ ?_ ?_ (Or.inr ⟨i, Finset.mem_insert_self _ _, hi.ge⟩)
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hi₀
      · exact (h1 k (lt_of_le_of_ne (hyz k) (Finset.mem_filter.1 hk).2)).2.2
    · intro k hk
      by_contra h
      exact hk (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ k, fun h' => h h'.symm⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj.ne⟩)
    · intro k _ hk
      linarith [(h1 k hk).1, (h1 k hk).2.1]
    · intro k hk hle
      rcases Finset.mem_insert.1 hk with rfl | hk
      · linarith [not_lt.1 hc]
      · exact absurd (le_antisymm (hyz k) hle) (Finset.mem_filter.1 hk).2
  · have : y = z := funext fun j => le_antisymm (hyz j) (not_lt.1 fun h => hP ⟨j, h⟩)
    rw [← this] at hc
    linarith [not_lt.1 hc]

/-! ### Extending a solution to higher prices -/

/-- The signal profile with the coordinates `u` for the bidders in `A` and `x₀` for the others. -/
def extendBy (A : Finset ι) [DecidablePred (· ∈ A)] (x₀ : ι → ℝ) (u : A → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ A then u ⟨i, h⟩ else x₀ i

omit [Fintype ι] in
/-- Coordinates in `A`. -/
theorem extendBy_mem {A : Finset ι} [DecidablePred (· ∈ A)] {x₀ : ι → ℝ} {u : A → ℝ} (i : A) :
    extendBy A x₀ u i = u i := by simp [extendBy]

omit [Fintype ι] in
/-- Coordinates outside `A`. -/
theorem extendBy_notMem {A : Finset ι} [DecidablePred (· ∈ A)] {x₀ : ι → ℝ} {u : A → ℝ} {i : ι}
    (hi : i ∉ A) : extendBy A x₀ u i = x₀ i := by simp [extendBy, hi]

/-- `extendBy` does not increase distances. -/
theorem dist_extendBy_le (A : Finset ι) [DecidablePred (· ∈ A)] (x₀ : ι → ℝ) (u v : A → ℝ) :
    dist (extendBy A x₀ u) (extendBy A x₀ v) ≤ dist u v := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases hi : i ∈ A
  · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem, extendBy_mem]
    exact dist_le_pi_dist u v ⟨i, hi⟩
  · rw [extendBy_notMem hi, extendBy_notMem hi, dist_self]
    exact dist_nonneg

/-- The matrix of partial derivatives of the bidders in `A`, all of whom have maximal values, has
dominant averages (Krishna, pp. 139-140). -/
theorem dominantAverage_of_crossing {V : Valuations ι} (hV : V.AverageCrossing) {x : ι → ℝ}
    (hx : x ∈ V.box) {A : Finset ι} (hA : ∀ l ∈ A, IsMaximal V.v x l) :
    DominantAverage (Matrix.of fun i j : A => V.dv i j x) := by
  have hs : ∀ j : ι, ∑ k : A, V.dv k j x = ∑ k ∈ A, V.dv k j x := fun j =>
    Finset.sum_coe_sort A fun k => V.dv k j x
  constructor
  · intro i j hij
    have := hV A x hx hA i i.2 j j.2 fun h => hij (Subtype.ext h)
    simpa only [average, Fintype.card_coe, Matrix.of_apply, hs] using this
  · intro j
    have hc : (0 : ℝ) < A.card := by exact_mod_cast (Finset.card_pos (s := A)).2 ⟨j, j.2⟩
    simp only [Fintype.card_coe, Matrix.of_apply, hs]
    exact mul_pos (one_div_pos.2 hc) (Finset.sum_pos' (fun k _ => V.dv_nonneg k j x hx)
      ⟨j, j.2, V.dv_own_pos j x hx⟩)

/-- **Local existence** (Krishna, pp. 139-140). A solution of the break-even conditions at the price
`p₀` extends to a continuous family of solutions at the prices in `[p₀, p₀ + δ]`. -/
theorem breakEven_extend {V : Valuations ι} (hV : V.AverageCrossing) {c : ι → ℝ} (hc : c ∈ V.box)
    {p₀ : ℝ} {x₀ : ι → ℝ} (h₀ : BreakEvenAt V c p₀ x₀) :
    ∃ δ > 0, ∃ ζ : ℝ → ι → ℝ, ζ p₀ = x₀ ∧ ContinuousOn ζ (Set.Icc p₀ (p₀ + δ)) ∧
      ∀ p ∈ Set.Icc p₀ (p₀ + δ), BreakEvenAt V c p (ζ p) := by
  classical
  have hx : x₀ ∈ V.box := h₀.mem_box hc
  set A : Finset ι := Finset.univ.filter fun i => x₀ i < c i with hAdef
  have hAm : ∀ i, i ∈ A ↔ x₀ i < c i := fun i => by simp [hAdef]
  rcases A.eq_empty_or_nonempty with hA | hA
  · refine ⟨1, one_pos, fun _ => x₀, rfl, continuousOn_const, fun p hp => ⟨h₀.1, h₀.2.1, ?_⟩⟩
    intro i
    refine ⟨(h₀.2.2 i).1.trans hp.1, fun hi => ?_⟩
    rw [← hAm, hA] at hi
    exact absurd hi (Finset.notMem_empty i)
  obtain ⟨a₀, ha₀⟩ := hA
  have : Nonempty A := ⟨⟨a₀, ha₀⟩⟩
  have hval : ∀ i ∈ A, V.v i x₀ = p₀ := fun i hi => (h₀.2.2 i).2 ((hAm i).1 hi)
  have hmax : ∀ l ∈ A, IsMaximal V.v x₀ l := fun l hl k =>
    (h₀.2.2 k).1.trans_eq (hval l hl).symm
  obtain ⟨ε₁, hε₁, hN⟩ := crossingNear hV hx fun i => (h₀.2.2 i).1
  -- the linear map and the direction of motion
  set B : Matrix A A ℝ := Matrix.of fun i j : A => V.dv i j x₀ with hB
  have hDA : DominantAverage B := dominantAverage_of_crossing hV hx hmax
  obtain ⟨w, ⟨hw, hBw⟩, -⟩ := lemma_E_1 hDA
  have hinj : Function.Injective B.mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    exact hDA.weighted.eq_zero hu
  set L : (A → ℝ) ≃L[ℝ] (A → ℝ) :=
    (LinearEquiv.ofInjectiveEndo B.mulVecLin hinj).toContinuousLinearEquiv with hL
  have hLa : ∀ u, L u = B.mulVec u := fun u => rfl
  set N : ℝ := ((‖(L.symm : (A → ℝ) →L[ℝ] (A → ℝ))‖₊ : NNReal) : ℝ) with hNdef
  have hNpos : 0 < N := by
    rcases L.subsingleton_or_nnnorm_symm_pos with h | h
    · exact absurd (h.elim w 0) fun h0 => (hw ⟨a₀, ha₀⟩).ne' (congrFun h0 _)
    · exact_mod_cast h
  obtain ⟨m, hm0, hmw⟩ : ∃ m > 0, ∀ i, m < w i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    exact ⟨w i / 2, by linarith [hw i], fun k => by
      linarith [hi k (Finset.mem_univ k), hw i]⟩
  set W : ℝ := ‖w‖ + 1 with hWdef
  have hW : 0 < W := by positivity
  -- the constant of the linear approximation
  set κ : ℝ := min (N⁻¹ / 2) (N⁻¹ / 2 * m / W) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ N⁻¹ / 2 := min_le_left _ _
  have hκ2 : κ * W ≤ N⁻¹ / 2 * m := by
    rw [← le_div_iff₀ hW]; exact min_le_right _ _
  obtain ⟨κ', hκ'⟩ : ∃ k : NNReal, (k : ℝ) = κ := ⟨⟨κ, hκ0.le⟩, rfl⟩
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  -- a neighbourhood in which everything holds
  have hev : ∀ᶠ u in nhdsWithin x₀ V.box, (∀ i j, |V.dv i j u - V.dv i j x₀| <
      κ / Fintype.card A) ∧ ∀ k, V.v k x₀ < p₀ → V.v k u < p₀ := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all]; intro j
      have := (V.dv_cont i j x₀ hx).tendsto.eventually
        (Metric.ball_mem_nhds (V.dv i j x₀) (div_pos hκ0 hcard))
      exact this
    · rw [Filter.eventually_all]; intro k
      by_cases hk : V.v k x₀ < p₀
      · exact ((V.v_cont k x₀ hx).eventually_lt continuousWithinAt_const hk).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  set s : Set (A → ℝ) := {u | extendBy A x₀ u ∈ V.box ∧ dist (extendBy A x₀ u) x₀ < ε} with hs
  set f : (A → ℝ) → (A → ℝ) := fun u i => V.v i (extendBy A x₀ u) with hf
  have happ : ApproximatesLinearOn f (L : (A → ℝ) →L[ℝ] (A → ℝ)) s κ' := by
    intro u hu v hv
    rw [hκ']
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hκ0.le (norm_nonneg _))).2 fun i => ?_
    obtain ⟨ξ, hξ, hrow⟩ := exists_rows hu.1 hv.1 hu.2 hv.2
    have h1 : f u i - f v i = ∑ j : A, V.dv i j (ξ i) * (u j - v j) := by
      rw [show f u i - f v i = V.v i (extendBy A x₀ u) - V.v i (extendBy A x₀ v) from rfl,
        hrow i, ← Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by
          rw [extendBy_notMem hj, extendBy_notMem hj, sub_self, mul_zero],
        ← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun j _ => by rw [extendBy_mem, extendBy_mem]
    have h2 : (L : (A → ℝ) →L[ℝ] (A → ℝ)) (u - v) i = ∑ j : A, V.dv i j x₀ * (u j - v j) := rfl
    have h3 : (f u - f v - (L : (A → ℝ) →L[ℝ] (A → ℝ)) (u - v)) i =
        ∑ j : A, (V.dv i j (ξ i) - V.dv i j x₀) * (u j - v j) := by
      rw [Pi.sub_apply, Pi.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h3]
    have hξb := hball ⟨Metric.mem_ball.2 ((hξ i).2.trans_le (min_le_right _ _)), (hξ i).1⟩
    calc ‖∑ j : A, (V.dv i j (ξ i) - V.dv i j x₀) * (u j - v j)‖
        ≤ ∑ _j : A, κ / Fintype.card A * ‖u - v‖ := by
          refine norm_sum_le_of_le _ fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hξb.1 i j).le (norm_le_pi_norm (u - v) j) (norm_nonneg _)
            (by positivity)
      _ = κ * ‖u - v‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  -- the length of the extension
  obtain ⟨g, hg0, hg⟩ : ∃ g > 0, ∀ i ∈ A, x₀ i + g ≤ c i := by
    obtain ⟨i, hi, hmin⟩ := A.exists_min_image (fun i => c i - x₀ i) ⟨a₀, ha₀⟩
    exact ⟨c i - x₀ i, sub_pos.2 ((hAm i).1 hi), fun k hk => by linarith [hmin k hk]⟩
  set δ := min g (ε / 2) / (W + m) with hδ
  have hWm : 0 < W + m := by positivity
  have hδ0 : 0 < δ := div_pos (lt_min hg0 (by positivity)) hWm
  have hδg : δ * (W + m) ≤ g := by
    rw [hδ, div_mul_cancel₀ _ hWm.ne']; exact min_le_left _ _
  have hδε : δ * (W + m) < ε := by
    rw [hδ, div_mul_cancel₀ _ hWm.ne']; exact (min_le_right _ _).trans_lt (by linarith)
  set u₀ : A → ℝ := fun i => x₀ i with hu₀
  have hext₀ : extendBy A x₀ u₀ = x₀ := by
    funext i
    by_cases hi : i ∈ A
    · simp [extendBy, hu₀]
    · exact extendBy_notMem hi
  have hu₀s : u₀ ∈ s := by
    refine ⟨?_, ?_⟩
    · rw [hext₀]; exact hx
    · rw [hext₀, dist_self]; exact hε0
  have hwW : ∀ i, w i ≤ W := fun i =>
    ((le_abs_self _).trans (norm_le_pi_norm w i)).trans (by simp [hWdef])
  -- the ball around the first-order prediction
  have hbox : ∀ r ∈ Set.Icc 0 δ, ∀ u ∈ Metric.closedBall (u₀ + r • w) (m * r),
      (∀ i : A, x₀ i ≤ u i ∧ u i ≤ c i) ∧ dist u u₀ < ε := by
    intro r hr u hu
    have hui : ∀ i : A, |u i - (x₀ i + r * w i)| ≤ m * r := fun i =>
      (dist_le_pi_dist u (u₀ + r • w) i).trans (Metric.mem_closedBall.1 hu)
    have hrW : r * (W + m) ≤ δ * (W + m) := mul_le_mul_of_nonneg_right hr.2 hWm.le
    have h1 : ∀ i : A, x₀ i ≤ u i ∧ u i ≤ x₀ i + r * (W + m) := by
      intro i
      have h2 := abs_le.1 (hui i)
      have h3 := mul_le_mul_of_nonneg_left (hmw i).le hr.1
      have h4 := mul_le_mul_of_nonneg_left (hwW i) hr.1
      constructor <;> linarith
    refine ⟨fun i => ⟨(h1 i).1, (h1 i).2.trans ?_⟩, ?_⟩
    · linarith [hg i i.2]
    · refine lt_of_le_of_lt ((dist_pi_le_iff (mul_nonneg hr.1 hWm.le)).2 fun i => ?_)
        (hrW.trans_lt hδε)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (h1 i).1)]
      linarith [(h1 i).2]
  have hsub : ∀ r ∈ Set.Icc 0 δ, Metric.closedBall (u₀ + r • w) (m * r) ⊆ s := by
    intro r hr u hu
    obtain ⟨h1, h2⟩ := hbox r hr u hu
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · by_cases hi : i ∈ A
      · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem]
        exact (hx.1 i).trans (h1 ⟨i, hi⟩).1
      · rw [extendBy_notMem hi]; exact hx.1 i
    · by_cases hi : i ∈ A
      · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem]
        exact (h1 ⟨i, hi⟩).2.trans (hc.2 i)
      · rw [extendBy_notMem hi]; exact hx.2 i
    · have h3 := dist_extendBy_le A x₀ u u₀
      rw [hext₀] at h3
      exact h3.trans_lt h2
  have hf₀ : f u₀ = fun _ => p₀ := by
    funext i
    rw [show f u₀ i = V.v i (extendBy A x₀ u₀) from rfl, hext₀]
    exact hval i i.2
  -- the target price is in the image of the ball
  have hsurj : ∀ r ∈ Set.Icc 0 δ, ∃ u ∈ Metric.closedBall (u₀ + r • w) (m * r),
      f u = fun _ => p₀ + r := by
    intro r hr
    have h1 := happ.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse
      (mul_nonneg hm0.le hr.1) (hsub r hr)
    refine h1 (Metric.mem_closedBall.2 ?_)
    rw [hκ', show ((L.toNonlinearRightInverse.nnnorm : NNReal) : ℝ) = N from rfl]
    have hb : u₀ + r • w ∈ s := hsub r hr (Metric.mem_closedBall_self (mul_nonneg hm0.le hr.1))
    have h2 := happ _ hb _ hu₀s
    rw [hκ', add_sub_cancel_left, hf₀] at h2
    have h3 : (L : (A → ℝ) →L[ℝ] (A → ℝ)) (r • w) = fun _ => r := by
      rw [show (L : (A → ℝ) →L[ℝ] (A → ℝ)) (r • w) = B.mulVec (r • w) from rfl,
        Matrix.mulVec_smul, hBw]
      funext i; simp
    rw [h3] at h2
    have h4 : dist (fun _ : A => p₀ + r) (f (u₀ + r • w)) ≤ κ * ‖r • w‖ := by
      rw [dist_comm, dist_eq_norm]
      refine le_trans (le_of_eq (congrArg _ ?_)) h2
      funext i
      simp only [Pi.sub_apply]
      ring
    refine h4.trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    have h5 : κ * (r * ‖w‖) ≤ N⁻¹ / 2 * m * r := by
      calc κ * (r * ‖w‖) = κ * ‖w‖ * r := by ring
        _ ≤ κ * W * r := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ0.le) hr.1
          simp [hWdef]
        _ ≤ _ := mul_le_mul_of_nonneg_right hκ2 hr.1
    refine h5.trans ?_
    have h6 : N⁻¹ / 2 ≤ N⁻¹ - κ := by linarith
    calc N⁻¹ / 2 * m * r = N⁻¹ / 2 * (m * r) := by ring
      _ ≤ (N⁻¹ - κ) * (m * r) := mul_le_mul_of_nonneg_right h6 (mul_nonneg hm0.le hr.1)
  choose! u hu hfu using hsurj
  have hanti : AntilipschitzWith (‖(L.symm : (A → ℝ) →L[ℝ] (A → ℝ))‖₊⁻¹ - κ')⁻¹
      (s.domRestrict f) := by
    refine happ.antilipschitz (Or.inr ?_)
    rw [← NNReal.coe_lt_coe]
    rw [hκ', NNReal.coe_inv, ← hNdef]
    have : 0 < N⁻¹ := inv_pos.2 hNpos
    linarith
  set K : ℝ := (((‖(L.symm : (A → ℝ) →L[ℝ] (A → ℝ))‖₊⁻¹ - κ')⁻¹ : NNReal) : ℝ) with hK
  have hdist : ∀ r ∈ Set.Icc 0 δ, ∀ r' ∈ Set.Icc 0 δ, dist (u r) (u r') ≤ K * dist r r' := by
    intro r hr r' hr'
    have h1 := hanti.le_mul_dist ⟨u r, hsub r hr (hu r hr)⟩ ⟨u r', hsub r' hr' (hu r' hr')⟩
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    change dist (f (u r)) (f (u r')) ≤ _
    rw [hfu r hr, hfu r' hr']
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    simp
  have hmemI : ∀ p ∈ Set.Icc p₀ (p₀ + δ), p - p₀ ∈ Set.Icc 0 δ := fun p hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h00 : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, hδ0.le⟩
  have hzero : extendBy A x₀ (u 0) = x₀ := by
    have := hu 0 h00
    simp only [zero_smul, add_zero, mul_zero, Metric.closedBall_zero, Set.mem_singleton_iff] at this
    rw [this, hext₀]
  refine ⟨δ, hδ0, fun p => extendBy A x₀ (u (p - p₀)), ?_, ?_, ?_⟩
  · simp only [sub_self]; exact hzero
  · refine Metric.continuousOn_iff.2 fun p hp e he => ⟨e / (K + 1), by positivity, ?_⟩
    intro q hq hqp
    have hK0 : 0 ≤ K := NNReal.coe_nonneg _
    have h1 := (dist_extendBy_le A x₀ (u (q - p₀)) (u (p - p₀))).trans
      (hdist _ (hmemI q hq) _ (hmemI p hp))
    rw [show dist (q - p₀) (p - p₀) = dist q p by simp [Real.dist_eq]] at h1
    refine h1.trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hqp
    nlinarith [dist_nonneg (x := q) (y := p)]
  · intro p hp
    have hr := hmemI p hp
    have hus := hsub _ hr (hu _ hr)
    have hb := (hbox _ hr _ (hu _ hr)).1
    have hA' : ∀ i ∈ A, V.v i (extendBy A x₀ (u (p - p₀))) = p := by
      intro i hi
      have := congrFun (hfu _ hr) ⟨i, hi⟩
      rw [show f (u (p - p₀)) ⟨i, hi⟩ = V.v i (extendBy A x₀ (u (p - p₀))) from rfl] at this
      rw [this]; ring
    have hle : x₀ ≤ extendBy A x₀ (u (p - p₀)) := by
      intro i
      by_cases hi : i ∈ A
      · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem]
        exact (hb ⟨i, hi⟩).1
      · rw [extendBy_notMem hi]
    refine ⟨hus.1.1, fun i => ?_, fun i => ?_⟩
    · beta_reduce
      by_cases hi : i ∈ A
      · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem]
        exact (hb ⟨i, hi⟩).2
      · rw [extendBy_notMem hi]; exact h₀.2.1 i
    · by_cases hi : i ∈ A
      · exact ⟨(hA' i hi).le, fun _ => hA' i hi⟩
      · refine ⟨?_, fun h => absurd ((hAm i).2 ?_) hi⟩
        · rcases hp.1.eq_or_lt with hpe | hplt
          · simp only [← hpe, sub_self]
            rw [hzero]; exact (h₀.2.2 i).1
          · rcases (h₀.2.2 i).1.lt_or_eq with hlt | heq
            · have := hball ⟨Metric.mem_ball.2 (hus.2.trans_le (min_le_right _ _)), hus.1⟩
              exact (this.2 i hlt).le.trans hp.1
            · refine (hN.lt hx hus.1 (by rw [dist_self]; exact hε₁)
                (hus.2.trans_le (min_le_left _ _)) hplt hle (fun j hj => ?_)
                (extendBy_notMem hi).symm heq heq.le).le
              have hjA : j ∈ A := by
                by_contra hjA
                rw [extendBy_notMem hjA] at hj
                exact lt_irrefl _ hj
              exact ⟨hval j hjA, (hA' j hjA).le, hval j hjA⟩
        · beta_reduce at h
          rwa [extendBy_notMem hi] at h

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Break-even paths

Krishna, *Auction Theory*, Section 9.5, pp. 137-140.

`IsBreakEvenPath V c T z`: the curve `z` is continuous on `[0, T]` and satisfies the break-even
conditions with caps `c` at every price in `[0, T]`.

* `averageCrossing_hasBreakEvenPaths`: under the average crossing condition there is exactly one
  such curve for all caps `c` and all `T`, and it is nondecreasing (`HasBreakEvenPaths`).
* `breakEvenPath V c`: this curve, defined for all prices `p ≥ 0`. A bidder's coordinate increases
  strictly until it reaches his cap (`breakEvenPath_strict`); after that his value stays strictly
  below the price (`IsBreakEvenPath.lt_of_eq`).
* `breakEven_unique`: a stronger form of uniqueness. At each price there is only one point that
  satisfies the break-even conditions, whether or not it is reached along a curve. This is the
  inference that the book makes after (9.7) on p. 138.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-- A continuous curve of solutions of the break-even conditions for the prices in `[0, T]`. -/
def IsBreakEvenPath (V : Valuations ι) (c : ι → ℝ) (T : ℝ) (z : ℝ → ι → ℝ) : Prop :=
  ContinuousOn z (Set.Icc 0 T) ∧ ∀ p ∈ Set.Icc 0 T, BreakEvenAt V c p (z p)

/-- **Existence and uniqueness of increasing break-even paths** (Krishna, the hypothesis of
Lemma 9.1, p. 137), for all caps `c`: the signals of the bidders who have dropped out, and the
highest signals of the active ones. -/
def HasBreakEvenPaths (V : Valuations ι) : Prop :=
  ∀ c ∈ V.box, ∀ T, 0 ≤ T →
    (∃ z, IsBreakEvenPath V c T z ∧ MonotoneOn z (Set.Icc 0 T)) ∧
      ∀ z z', IsBreakEvenPath V c T z → MonotoneOn z (Set.Icc 0 T) →
        IsBreakEvenPath V c T z' → MonotoneOn z' (Set.Icc 0 T) → Set.EqOn z z' (Set.Icc 0 T)

variable {V : Valuations ι} {c : ι → ℝ}

/-- A shorter piece of a path is a path. -/
theorem IsBreakEvenPath.restrict {T T' : ℝ} {z : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z)
    (hT : T' ≤ T) : IsBreakEvenPath V c T' z :=
  ⟨h.1.mono (Set.Icc_subset_Icc_right hT), fun p hp => h.2 p ⟨hp.1, hp.2.trans hT⟩⟩

/-- At the price zero the only solution is the zero profile. -/
theorem breakEvenAt_zero (hc : c ∈ V.box) {z : ι → ℝ} : BreakEvenAt V c 0 z ↔ z = 0 := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hz := h.mem_box hc
    have h1 := V.v_strict i V.zero_mem hz hz.1 (lt_of_le_of_ne (hz.1 i) (Ne.symm hi))
    rw [V.v_zero] at h1
    exact absurd h1 (not_lt.2 (h.2.2 i).1)
  · rintro rfl
    exact ⟨le_rfl, hc.1, fun i => ⟨(V.v_zero i).le, fun _ => V.v_zero i⟩⟩

/-- The break-even conditions are preserved in limits. -/
theorem breakEvenAt_of_tendsto (hc : c ∈ V.box) {α : Type*} {l : Filter α} [l.NeBot] {p : α → ℝ}
    {z : α → ι → ℝ} {p₀ : ℝ} {z₀ : ι → ℝ} (hp : Filter.Tendsto p l (nhds p₀))
    (hz : Filter.Tendsto z l (nhds z₀)) (h : ∀ᶠ a in l, BreakEvenAt V c (p a) (z a)) :
    BreakEvenAt V c p₀ z₀ := by
  have h0 : 0 ≤ z₀ := ge_of_tendsto hz (h.mono fun a ha => ha.1)
  have h1 : z₀ ≤ c := le_of_tendsto hz (h.mono fun a ha => ha.2.1)
  have hbox : z₀ ∈ V.box := ⟨h0, h1.trans hc.2⟩
  have hv : ∀ i, Filter.Tendsto (fun a => V.v i (z a)) l (nhds (V.v i z₀)) := fun i =>
    (V.v_cont i z₀ hbox).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hz, h.mono fun a ha => ha.mem_box hc⟩)
  refine ⟨h0, h1, fun i => ⟨le_of_tendsto_of_tendsto (hv i) hp
    (h.mono fun a ha => (ha.2.2 i).1), fun hi => ?_⟩⟩
  refine tendsto_nhds_unique (hv i) (hp.congr' ?_)
  filter_upwards [h, (tendsto_pi_nhds.1 hz i).eventually_lt_const hi] with a ha hai
  exact ((ha.2.2 i).2 hai).symm

/-- Near a solution at the price `p₀`, solutions are nondecreasing in the price, and a bidder whose
coordinate does not move between the prices `p < q` has a value below `q`. -/
theorem breakEven_local (hV : V.AverageCrossing) (hc : c ∈ V.box) {p₀ : ℝ} {x₀ : ι → ℝ}
    (h₀ : BreakEvenAt V c p₀ x₀) : ∃ δ > 0, ∀ p q : ℝ, ∀ y z : ι → ℝ, |p - p₀| < δ → p ≤ q →
      dist y x₀ < δ → dist z x₀ < δ → BreakEvenAt V c p y → BreakEvenAt V c q z →
        y ≤ z ∧ ∀ i, p < q → y i = z i → V.v i z < q := by
  have hx := h₀.mem_box hc
  obtain ⟨ε, hε, hN⟩ := crossingNear hV hx fun i => (h₀.2.2 i).1
  have hev : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ k, V.v k x₀ < p₀ →
      ∀ u ∈ V.box, dist u x₀ < e → V.v k u < p₀ - e := by
    rw [Filter.eventually_all]; intro k
    by_cases hk : V.v k x₀ < p₀
    · obtain ⟨m, hm1, hm2⟩ := exists_between hk
      obtain ⟨e, he, hb⟩ := Metric.mem_nhdsWithin_iff.1
        ((V.v_cont k x₀ hx).eventually_lt continuousWithinAt_const hm1)
      have h1 : ∀ᶠ e' : ℝ in nhdsWithin 0 (Set.Ioi 0), e' < min e (p₀ - m) :=
        nhdsWithin_le_nhds (eventually_lt_nhds (lt_min he (sub_pos.2 hm2)))
      filter_upwards [h1] with e' he' _ u hu hd
      have h2 : V.v k u < m := hb ⟨hd.trans (he'.trans_le (min_le_left _ _)), hu⟩
      linarith [he'.trans_le (min_le_right _ _)]
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  obtain ⟨δ, ⟨hδv, hδε⟩, hδ0⟩ := ((hev.and (nhdsWithin_le_nhds (eventually_lt_nhds hε))).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, fun p q y z hp hpq hy hz hby hbz => ?_⟩
  have hyb := hby.mem_box hc
  have hzb := hbz.mem_box hc
  have hp' := (abs_lt.1 hp).1
  have hval : ∀ i, ∀ u ∈ V.box, dist u x₀ < δ → p ≤ V.v i u → V.v i x₀ = p₀ := by
    intro i u hu hd hle
    by_contra hne
    have := hδv i (lt_of_le_of_ne (h₀.2.2 i).1 hne) u hu hd
    linarith
  have h1 : ∀ i, y i < z i → V.v i y = p ∧ V.v i z ≤ q ∧ V.v i x₀ = p₀ := fun i hi => by
    have h := (hby.2.2 i).2 (hi.trans_le (hbz.2.1 i))
    exact ⟨h, (hbz.2.2 i).1, hval i y hyb hy h.ge⟩
  have hyz : y ≤ z := by
    refine hN.le hyb hzb (hy.trans hδε) (hz.trans hδε) hpq (fun i hi => ?_) h1
    have h := (hbz.2.2 i).2 (hi.trans_le (hby.2.1 i))
    exact ⟨h, (hby.2.2 i).1, hval i z hzb hz (hpq.trans h.ge)⟩
  refine ⟨hyz, fun i hlt hi => ?_⟩
  by_cases hi₀ : V.v i x₀ = p₀
  · exact hN.lt hyb hzb (hy.trans hδε) (hz.trans hδε) hlt hyz h1 hi hi₀ (hby.2.2 i).1
  · have := hδv i (lt_of_le_of_ne (h₀.2.2 i).1 hi₀) z hzb hz
    linarith

/-- Near each price, a break-even path stays close to its value at that price. -/
theorem IsBreakEvenPath.near {T : ℝ} {z : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z) {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, η ≤ δ ∧ ∀ p ∈ Set.Icc 0 T, |p - p₀| < η → dist (z p) (z p₀) < δ := by
  obtain ⟨η, hη, hd⟩ := Metric.continuousOn_iff.1 h.1 p₀ hp₀ δ hδ
  exact ⟨min η δ, lt_min hη hδ, min_le_right _ _, fun p hp hpp =>
    hd p hp (hpp.trans_le (min_le_left _ _))⟩

/-- **Break-even paths are nondecreasing.** -/
theorem IsBreakEvenPath.monotoneOn (hV : V.AverageCrossing) (hc : c ∈ V.box) {T : ℝ}
    {z : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z) : MonotoneOn z (Set.Icc 0 T) := by
  intro p hp q hq hpq
  have hsub : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp.1 hq.2
  have key : Set.Icc p q ⊆ {r | z p ≤ z r} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (le_refl (z p)) ?_
    · rw [Set.inter_comm]
      exact (h.1.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    · rintro r ⟨hr, hr'⟩
      have hrT := hsub (Set.Ico_subset_Icc_self hr')
      obtain ⟨δ, hδ, hloc⟩ := breakEven_local hV hc (h.2 r hrT)
      obtain ⟨η, hη, hηδ, hnear⟩ := h.near hrT hδ
      have h1 : ∀ᶠ s in nhdsWithin r (Set.Ioi r), s ∈ Set.Ioc r q := Ioc_mem_nhdsGT hr'.2
      have h2 : ∀ᶠ s in nhdsWithin r (Set.Ioi r), |s - r| < η :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds r hη)
      filter_upwards [h1, h2] with s hs hsη
      have hsT : s ∈ Set.Icc 0 T := hsub ⟨hr'.1.trans hs.1.le, hs.2⟩
      exact le_trans hr (hloc r s (z r) (z s) (by simpa using hδ) hs.1.le (by simpa using hδ)
        (hnear s hsT hsη) (h.2 r hrT) (h.2 s hsT)).1
  exact key ⟨hpq, le_rfl⟩

/-- **Break-even paths are unique.** -/
theorem IsBreakEvenPath.eqOn (hV : V.AverageCrossing) (hc : c ∈ V.box) {T : ℝ}
    {z z' : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z) (h' : IsBreakEvenPath V c T z') :
    Set.EqOn z z' (Set.Icc 0 T) := by
  intro q hq
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hq.1.trans hq.2⟩
  have key : Set.Icc 0 T ⊆ {r | z r = z' r} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have : {r | z r = z' r} ∩ Set.Icc 0 T =
          Set.Icc 0 T ∩ (fun r => (z r, z' r)) ⁻¹' {x | x.1 = x.2} := by
        rw [Set.inter_comm]; rfl
      rw [this]
      exact (h.1.prodMk h'.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    · exact ((breakEvenAt_zero hc).1 (h.2 0 h0)).trans
        ((breakEvenAt_zero hc).1 (h'.2 0 h0)).symm
    · rintro r ⟨hr, hr'⟩
      have hrT := Set.Ico_subset_Icc_self hr'
      obtain ⟨δ, hδ, hloc⟩ := breakEven_local hV hc (h.2 r hrT)
      obtain ⟨η, hη, hηδ, hnear⟩ := h.near hrT hδ
      obtain ⟨η', hη', -, hnear'⟩ := h'.near hrT hδ
      rw [← show z r = z' r from hr] at hnear'
      have h1 : ∀ᶠ s in nhdsWithin r (Set.Ioi r), s ∈ Set.Ioc r T := Ioc_mem_nhdsGT hr'.2
      have h2 : ∀ᶠ s in nhdsWithin r (Set.Ioi r), |s - r| < min η η' :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds r (lt_min hη hη'))
      filter_upwards [h1, h2] with s hs hsη
      have hsT : s ∈ Set.Icc 0 T := ⟨hr'.1.trans hs.1.le, hs.2⟩
      have hs1 := hsη.trans_le (min_le_left _ _)
      have hs2 := hsη.trans_le (min_le_right _ _)
      exact le_antisymm
        (hloc s s _ _ (hs1.trans_le hηδ) le_rfl (hnear s hsT hs1) (hnear' s hsT hs2)
          (h.2 s hsT) (h'.2 s hsT)).1
        (hloc s s _ _ (hs1.trans_le hηδ) le_rfl (hnear' s hsT hs2) (hnear s hsT hs1)
          (h'.2 s hsT) (h.2 s hsT)).1
  exact key hq

/-- **Strictness along a path.** If the coordinate of bidder `i` is the same at two prices `p < q`,
then his value at the price `q` is below `q`. -/
theorem IsBreakEvenPath.lt_of_eq (hV : V.AverageCrossing) (hc : c ∈ V.box) {T : ℝ}
    {z : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) {i : ι} (hi : z p i = z q i) : V.v i (z q) < q := by
  have hmono := h.monotoneOn hV hc
  have hqT : q ∈ Set.Icc 0 T := ⟨hp.trans hpq.le, hq⟩
  obtain ⟨δ, hδ, hloc⟩ := breakEven_local hV hc (h.2 q hqT)
  obtain ⟨η, hη, hηδ, hnear⟩ := h.near hqT hδ
  have hr1 : max p (q - η / 2) < q := max_lt hpq (by linarith)
  have hrT : max p (q - η / 2) ∈ Set.Icc 0 T :=
    ⟨hp.trans (le_max_left _ _), hr1.le.trans hq⟩
  have hrd : |max p (q - η / 2) - q| < η := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hr1)]
    linarith [le_max_right p (q - η / 2)]
  refine (hloc _ q _ _ (hrd.trans_le hηδ) hr1.le (hnear _ hrT hrd) (by simpa using hδ)
    (h.2 _ hrT) (h.2 q hqT)).2 i hr1 (le_antisymm (hmono hrT hqT hr1.le i) ?_)
  rw [← hi]
  exact hmono ⟨hp, hpq.le.trans hq⟩ hrT (le_max_left _ _) i

/-- **Existence of break-even paths** (Krishna, Lemma 9.2, pp. 139-140). Under the average crossing
condition there is a break-even path up to every price `T`. -/
theorem exists_breakEvenPath (hV : V.AverageCrossing) (hc : c ∈ V.box) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z, IsBreakEvenPath V c T z := by
  classical
  set S : Set ℝ := {t | t ∈ Set.Icc 0 T ∧ ∃ z, IsBreakEvenPath V c t z} with hS
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT⟩, fun _ => 0, continuousOn_const, fun p hp => ?_⟩
    rw [le_antisymm hp.2 hp.1]
    exact (breakEvenAt_zero hc).2 rfl
  have hbdd : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
  set b := sSup S with hb
  have hb0 : 0 ≤ b := le_csSup hbdd h0S
  have hbT : b ≤ T := csSup_le ⟨0, h0S⟩ fun t ht => ht.1.2
  -- paths exist below the supremum
  have hlt : ∀ t, 0 ≤ t → t < b → ∃ z, IsBreakEvenPath V c t z := by
    intro t ht0 htb
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ htb
    obtain ⟨z, hz⟩ := hs.2
    exact ⟨z, hz.restrict hts.le⟩
  -- and at the supremum
  have hbS : ∃ z, IsBreakEvenPath V c b z := by
    rcases hb0.eq_or_lt with hb0' | hb0'
    · rw [← hb0']; exact h0S.2
    choose! Z hZ using hlt
    have hZeq : ∀ t s, 0 ≤ t → t ≤ s → s < b → Z s t = Z t t := fun t s ht hts hsb =>
      ((hZ s (ht.trans hts) hsb).restrict hts).eqOn hV hc (hZ t ht (hts.trans_lt hsb))
        ⟨ht, le_rfl⟩
    have hmono : ∀ i, MonotoneOn (fun t => Z t t i) (Set.Ioo 0 b) := by
      intro i t ht s hs hts
      change Z t t i ≤ Z s s i
      rw [← hZeq t s ht.1.le hts hs.2]
      exact (hZ s hs.1.le hs.2).monotoneOn hV hc ⟨ht.1.le, hts⟩ ⟨hs.1.le, le_rfl⟩ hts i
    have hbd : ∀ i, BddAbove ((fun t => Z t t i) '' Set.Ioo 0 b) := by
      rintro i
      refine ⟨c i, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact ((hZ t ht.1.le ht.2).2 t ⟨ht.1.le, le_rfl⟩).2.1 i
    set L : ι → ℝ := fun i => sSup ((fun t => Z t t i) '' Set.Ioo 0 b) with hL
    have hlim : Filter.Tendsto (fun t => Z t t) (nhdsWithin b (Set.Iio b)) (nhds L) :=
      tendsto_pi_nhds.2 fun i => (hmono i).tendsto_nhdsWithin_Ioo_left
        (Set.nonempty_Ioo.2 hb0') (hbd i)
    have hLb : BreakEvenAt V c b L := by
      have : (nhdsWithin b (Set.Iio b)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hb0'⟩
      refine breakEvenAt_of_tendsto hc (p := fun t => t)
        (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) hlim ?_
      have : ∀ᶠ t in nhdsWithin b (Set.Iio b), t ∈ Set.Ioo 0 b := Ioo_mem_nhdsLT hb0'
      filter_upwards [this] with t ht
      exact (hZ t ht.1.le ht.2).2 t ⟨ht.1.le, le_rfl⟩
    refine ⟨Function.update (fun t => Z t t) b L, fun t ht => ?_, fun t ht => ?_⟩
    · rcases ht.2.lt_or_eq with htb | rfl
      · obtain ⟨s, hts, hsb⟩ := exists_between htb
        have hs0 := ht.1.trans hts.le
        have h1 := (hZ s hs0 hsb).1 t ⟨ht.1, hts.le⟩
        have h2 : nhdsWithin t (Set.Icc 0 b) ≤ nhdsWithin t (Set.Icc 0 s) := by
          refine nhdsWithin_le_of_mem ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hts)] with r hr hr'
          exact ⟨hr.1, le_of_lt hr'⟩
        have h3 : ContinuousWithinAt (Z s) (Set.Icc 0 b) t := h1.mono_left h2
        refine h3.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hts)] with r hr hr'
          rw [Function.update_of_ne (ne_of_lt (lt_trans hr' hsb))]
          exact (hZeq r s hr.1 (le_of_lt hr') hsb).symm
        · rw [Function.update_of_ne htb.ne]
          exact (hZeq t s ht.1 hts.le hsb).symm
      · rw [continuousWithinAt_update_same]
        refine hlim.mono_left (nhdsWithin_mono _ fun r hr => ?_)
        exact lt_of_le_of_ne hr.1.2 hr.2
    · rcases ht.2.lt_or_eq with htb | rfl
      · rw [Function.update_of_ne htb.ne]
        exact (hZ t ht.1 htb).2 t ⟨ht.1, le_rfl⟩
      · rw [Function.update_self]; exact hLb
  rcases hbT.eq_or_lt with hbT' | hbT'
  · rw [← hbT']; exact hbS
  -- otherwise the path could be extended
  exfalso
  obtain ⟨z, hz⟩ := hbS
  obtain ⟨δ, hδ, ζ, hζ0, hζc, hζ⟩ := breakEven_extend hV hc (hz.2 b ⟨hb0, le_rfl⟩)
  have hglue : IsBreakEvenPath V c (b + δ) (fun t => if t ≤ b then z t else ζ t) := by
    have h1 : Set.EqOn (fun t => if t ≤ b then z t else ζ t) z (Set.Icc 0 b) := fun t ht => by
      simp only [ht.2, ↓reduceIte]
    have h2 : Set.EqOn (fun t => if t ≤ b then z t else ζ t) ζ (Set.Icc b (b + δ)) := by
      intro t ht
      rcases ht.1.eq_or_lt with h | h
      · simp only [← h, le_refl, ↓reduceIte, hζ0]
      · simp only [not_le.2 h, ↓reduceIte]
    constructor
    · rw [← Set.Icc_union_Icc_eq_Icc hb0 (by linarith : b ≤ b + δ)]
      exact (hz.1.congr h1).union_of_isClosed (hζc.congr h2) isClosed_Icc isClosed_Icc
    · intro t ht
      by_cases htb : t ≤ b
      · simp only [htb, ↓reduceIte]; exact hz.2 t ⟨ht.1, htb⟩
      · simp only [htb, ↓reduceIte]; exact hζ t ⟨(not_le.1 htb).le, ht.2⟩
  have hmem : min (b + δ) T ∈ S :=
    ⟨⟨le_min (by linarith) hT, min_le_right _ _⟩, _, hglue.restrict (min_le_left _ _)⟩
  have := le_csSup hbdd hmem
  rw [← hb] at this
  exact absurd this (not_le.2 (lt_min (by linarith) hbT'))

/-- **Lemma 9.2, for all prices and all caps** (Krishna, p. 139): under the average crossing
condition the break-even conditions have exactly one continuous solution, and it is
nondecreasing. -/
theorem averageCrossing_hasBreakEvenPaths (hV : V.AverageCrossing) : HasBreakEvenPaths V := by
  intro c hc T hT
  obtain ⟨z, hz⟩ := exists_breakEvenPath hV hc hT
  exact ⟨⟨z, hz, hz.monotoneOn hV hc⟩, fun z z' h _ h' _ => h.eqOn hV hc h'⟩

/-! ### The break-even path for all prices -/

open Classical in
/-- The break-even path with caps `c`, as a function of the price `p ≥ 0`. For the subauction
`Γ(A, x_{N∖A})` the caps are `c_i = ω_i` for `i ∈ A` and `c_i = x_i` for `i ∉ A`; the coordinates in
`A` are then the inverse bidding strategies `φ_i` of the book. -/
noncomputable def breakEvenPath (V : Valuations ι) (c : ι → ℝ) (p : ℝ) : ι → ℝ :=
  if h : ∃ z, IsBreakEvenPath V c p z ∧ MonotoneOn z (Set.Icc 0 p) then h.choose p else 0

/-- `breakEvenPath` agrees with every nondecreasing break-even path. -/
theorem breakEvenPath_eq (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {T : ℝ} {z : ℝ → ι → ℝ}
    (hz : IsBreakEvenPath V c T z) (hm : MonotoneOn z (Set.Icc 0 T)) {p : ℝ}
    (hp : p ∈ Set.Icc 0 T) : breakEvenPath V c p = z p := by
  have h := (H c hc p hp.1).1
  simp only [breakEvenPath, h, ↓reduceDIte]
  exact (H c hc p hp.1).2 _ _ h.choose_spec.1 h.choose_spec.2 (hz.restrict hp.2)
    (hm.mono (Set.Icc_subset_Icc_right hp.2)) ⟨hp.1, le_rfl⟩

/-- `breakEvenPath` is a break-even path. -/
theorem breakEvenPath_isPath (H : HasBreakEvenPaths V) (hc : c ∈ V.box) (T : ℝ) :
    IsBreakEvenPath V c T (breakEvenPath V c) ∧ MonotoneOn (breakEvenPath V c) (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [IsBreakEvenPath, Set.Icc_eq_empty (not_le.2 hT)]
    exact ⟨⟨continuousOn_empty _, fun p hp => absurd hp (Set.notMem_empty p)⟩,
      fun p hp => absurd hp (Set.notMem_empty p)⟩
  obtain ⟨z, hz, hm⟩ := (H c hc T hT).1
  have heq : Set.EqOn (breakEvenPath V c) z (Set.Icc 0 T) := fun p hp =>
    breakEvenPath_eq H hc hz hm hp
  exact ⟨⟨hz.1.congr heq, fun p hp => by rw [heq hp]; exact hz.2 p hp⟩, hm.congr heq.symm⟩

/-- The break-even conditions hold along the path. -/
theorem breakEvenPath_spec (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {p : ℝ} (hp : 0 ≤ p) :
    BreakEvenAt V c p (breakEvenPath V c p) :=
  (breakEvenPath_isPath H hc p).1.2 p ⟨hp, le_rfl⟩

/-- The path consists of signal profiles. -/
theorem breakEvenPath_mem (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {p : ℝ} (hp : 0 ≤ p) :
    breakEvenPath V c p ∈ V.box := (breakEvenPath_spec H hc hp).mem_box hc

/-- The path starts at the zero profile (Krishna, p. 139). -/
theorem breakEvenPath_zero (H : HasBreakEvenPaths V) (hc : c ∈ V.box) :
    breakEvenPath V c 0 = 0 := (breakEvenAt_zero hc).1 (breakEvenPath_spec H hc le_rfl)

/-- The path is nondecreasing. -/
theorem breakEvenPath_mono (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) : breakEvenPath V c p ≤ breakEvenPath V c q :=
  (breakEvenPath_isPath H hc q).2 ⟨hp, hpq⟩ ⟨hp.trans hpq, le_rfl⟩ hpq

/-- The path is continuous in the price. -/
theorem breakEvenPath_cont (H : HasBreakEvenPaths V) (hc : c ∈ V.box) :
    ContinuousOn (breakEvenPath V c) (Set.Ici 0) := by
  intro p hp
  have h := (breakEvenPath_isPath H hc (p + 1)).1.1 p ⟨hp, by linarith⟩
  refine h.mono_of_mem_nhdsWithin ?_
  have hI : ∀ᶠ r in nhdsWithin p (Set.Ici 0), r < p + 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one p))
  filter_upwards [self_mem_nhdsWithin, hI] with r hr hr'
  exact ⟨hr, le_of_lt hr'⟩

/-- A bidder has reached his cap once the price exceeds his value at the caps. -/
theorem breakEvenPath_eq_cap (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {p : ℝ} {i : ι}
    (hp : V.v i c < p) : breakEvenPath V c p i = c i := by
  have hp0 : 0 ≤ p := (V.v_nonneg i hc).trans hp.le
  have h := breakEvenPath_spec H hc hp0
  by_contra hne
  have h1 := (h.2.2 i).2 (lt_of_le_of_ne (h.2.1 i) hne)
  have h2 := V.v_mono i (h.mem_box hc) hc h.2.1
  linarith

/-- **Paths with different caps agree** as long as both leave room: if the path with caps `c` stays
below both caps in every coordinate in which `c` and `c'` differ, at all prices below `T`, then
the two paths are the same up to `T`. This is why the strategies in successive subauctions fit
together (Krishna, (9.8), p. 139). -/
theorem breakEvenPath_agree (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {c' : ι → ℝ}
    (hc' : c' ∈ V.box) {T : ℝ} (hroom : ∀ p, 0 ≤ p → p < T → ∀ i, c i ≠ c' i →
      breakEvenPath V c p i < c i ∧ breakEvenPath V c p i < c' i) {p : ℝ} (hp : p ∈ Set.Icc 0 T) :
    breakEvenPath V c' p = breakEvenPath V c p := by
  have hpath := breakEvenPath_isPath H hc T
  have hlt : ∀ q, 0 ≤ q → q < T → BreakEvenAt V c' q (breakEvenPath V c q) := by
    intro q hq hqT
    have h := breakEvenPath_spec H hc hq
    refine ⟨h.1, fun i => ?_, fun i => ⟨(h.2.2 i).1, fun hi => ?_⟩⟩
    · by_cases hi : c i = c' i
      · rw [← hi]; exact h.2.1 i
      · exact (hroom q hq hqT i hi).2.le
    · by_cases hi' : c i = c' i
      · exact (h.2.2 i).2 (hi' ▸ hi)
      · exact (h.2.2 i).2 (hroom q hq hqT i hi').1
  refine breakEvenPath_eq H hc' (z := breakEvenPath V c) ⟨hpath.1.1, fun q hq => ?_⟩ hpath.2 hp
  rcases hq.2.lt_or_eq with hqT | rfl
  · exact hlt q hq.1 hqT
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [← h0, breakEvenPath_zero H hc]; exact (breakEvenAt_zero hc').2 rfl
  have : (nhdsWithin q (Set.Iio q)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hI : ∀ᶠ t in nhdsWithin q (Set.Iio q), t ∈ Set.Ioo 0 q := Ioo_mem_nhdsLT h0
  refine breakEvenAt_of_tendsto hc' (p := fun t => t) (l := nhdsWithin q (Set.Iio q))
    (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) ?_ (hI.mono fun t ht => hlt t ht.1.le ht.2)
  refine (hpath.1.1 q hq).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
  exact hI.mono fun t ht => ⟨ht.1.le, ht.2.le⟩

/-! ### Exit prices -/

/-- The price at which coordinate `i` of the path with caps `c` reaches the signal `t`: the inverse
of the strategy `φ_i` (Krishna, p. 137). -/
noncomputable def exitTime (V : Valuations ι) (c : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  sInf {p | 0 ≤ p ∧ t ≤ breakEvenPath V c p i}

/-- The set of prices in the definition of `exitTime` is nonempty. -/
theorem exitTime_nonempty (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ}
    (ht : t ≤ c i) : {p | 0 ≤ p ∧ t ≤ breakEvenPath V c p i}.Nonempty :=
  ⟨V.v i c + 1, by linarith [V.v_nonneg i hc], by
    rw [breakEvenPath_eq_cap H hc (lt_add_one _)]; exact ht⟩

/-- Exit prices are nonnegative. -/
theorem exitTime_nonneg (i : ι) (t : ℝ) : 0 ≤ exitTime V c i t :=
  Real.sInf_nonneg fun _ hp => hp.1

/-- `φ_i(p) ≥ t` exactly for the prices `p` from the exit price of the signal `t` on. -/
theorem exitTime_le_iff (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ} (ht : t ≤ c i)
    {p : ℝ} (hp : 0 ≤ p) : exitTime V c i t ≤ p ↔ t ≤ breakEvenPath V c p i := by
  have hbdd : BddBelow {p | 0 ≤ p ∧ t ≤ breakEvenPath V c p i} := ⟨0, fun _ h => h.1⟩
  refine ⟨fun h => ?_, fun h => csInf_le hbdd ⟨hp, h⟩⟩
  have hclosed : IsClosed {p | 0 ≤ p ∧ t ≤ breakEvenPath V c p i} :=
    ((continuous_apply i).comp_continuousOn (breakEvenPath_cont H hc)).preimage_isClosed_of_isClosed
      isClosed_Ici (isClosed_Ici (a := t))
  have hmem := hclosed.csInf_mem (exitTime_nonempty H hc ht) hbdd
  exact hmem.2.trans (breakEvenPath_mono H hc hmem.1 h i)

/-- Before the exit price of `t` the path is below `t`. -/
theorem lt_exitTime_iff (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ} (ht : t ≤ c i)
    {p : ℝ} (hp : 0 ≤ p) : p < exitTime V c i t ↔ breakEvenPath V c p i < t := by
  rw [← not_le, exitTime_le_iff H hc ht hp, not_le]

/-- At a positive exit price, limits from the left can be taken along the path. -/
theorem tendsto_left (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {q : ℝ} (hq : 0 < q) :
    (nhdsWithin q (Set.Iio q)).NeBot ∧ (∀ᶠ t in nhdsWithin q (Set.Iio q), t ∈ Set.Ioo 0 q) ∧
      Filter.Tendsto (breakEvenPath V c) (nhdsWithin q (Set.Iio q))
        (nhds (breakEvenPath V c q)) := by
  have hI : ∀ᶠ t in nhdsWithin q (Set.Iio q), t ∈ Set.Ioo 0 q := Ioo_mem_nhdsLT hq
  exact ⟨nhdsLT_neBot_of_exists_lt ⟨0, hq⟩, hI, (breakEvenPath_cont H hc q hq.le).tendsto.mono_left
    (nhdsWithin_le_of_mem (hI.mono fun t ht => ht.1.le))⟩

/-- At the exit price of the signal `t` the path is at `t`. -/
theorem breakEvenPath_exitTime (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ c i) : breakEvenPath V c (exitTime V c i t) i = t := by
  have h0 := exitTime_nonneg (V := V) (c := c) i t
  refine le_antisymm ?_ ((exitTime_le_iff H hc ht h0).1 le_rfl)
  rcases h0.eq_or_lt with h | h
  · rw [← h, breakEvenPath_zero H hc]; exact ht0
  · obtain ⟨hne, hI, hlim⟩ := tendsto_left H hc h
    exact le_of_tendsto (tendsto_pi_nhds.1 hlim i)
      (hI.mono fun p hp => ((lt_exitTime_iff H hc ht hp.1.le).1 hp.2).le)

/-- **Break-even at the exit price** (Krishna, p. 132): when the price reaches the exit price of his
signal, bidder `i`'s value at the signals `φ(p)` equals the price. -/
theorem v_exitTime (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ} (ht : t ≤ c i) :
    V.v i (breakEvenPath V c (exitTime V c i t)) = exitTime V c i t := by
  have h0 := exitTime_nonneg (V := V) (c := c) i t
  rcases h0.eq_or_lt with h | h
  · rw [← h, breakEvenPath_zero H hc, V.v_zero]
  · obtain ⟨hne, hI, hlim⟩ := tendsto_left H hc h
    have h1 : Filter.Tendsto (fun p => V.v i (breakEvenPath V c p))
        (nhdsWithin (exitTime V c i t) (Set.Iio (exitTime V c i t)))
        (nhds (V.v i (breakEvenPath V c (exitTime V c i t)))) :=
      (V.v_cont i _ (breakEvenPath_mem H hc h0)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, hI.mono fun p hp => breakEvenPath_mem H hc hp.1.le⟩)
    refine tendsto_nhds_unique h1
      ((Filter.tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hI] with p hp
    exact (((breakEvenPath_spec H hc hp.1.le).2.2 i).2
      (((lt_exitTime_iff H hc ht hp.1.le).1 hp.2).trans_le ht)).symm

/-- Up to the exit price of a signal of bidder `i`, his value equals the price. -/
theorem v_eq_of_le_exitTime (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ}
    (ht : t ≤ c i) {p : ℝ} (hp : 0 ≤ p) (hpt : p ≤ exitTime V c i t) :
    V.v i (breakEvenPath V c p) = p := by
  rcases hpt.eq_or_lt with rfl | h
  · exact v_exitTime H hc ht
  · exact ((breakEvenPath_spec H hc hp).2.2 i).2 (((lt_exitTime_iff H hc ht hp).1 h).trans_le ht)

/-! ### Strict monotonicity and pointwise uniqueness -/

/-- A coordinate below its cap increases strictly with the price. -/
theorem breakEvenPath_strict (hV : V.AverageCrossing) (hc : c ∈ V.box) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p < q) {i : ι} (hi : breakEvenPath V c p i < c i) :
    breakEvenPath V c p i < breakEvenPath V c q i := by
  have H := averageCrossing_hasBreakEvenPaths hV
  refine lt_of_le_of_ne (breakEvenPath_mono H hc hp hpq.le i) fun heq => ?_
  have h1 := (breakEvenPath_isPath H hc q).1.lt_of_eq hV hc hp hpq le_rfl heq
  have h2 := ((breakEvenPath_spec H hc (hp.trans hpq.le)).2.2 i).2 (heq ▸ hi)
  linarith

/-- **Pointwise uniqueness.** At every price `p ≥ 0` the break-even conditions with caps `c` have
exactly one solution, namely the point of the break-even path. The book uses this on p. 138 to
conclude that the inverse strategies of consecutive subauctions agree at the price where a bidder
drops out. -/
theorem breakEven_unique (hV : V.AverageCrossing) (hc : c ∈ V.box) {p : ℝ} (hp : 0 ≤ p)
    {z : ι → ℝ} (hz : BreakEvenAt V c p z) : z = breakEvenPath V c p := by
  have H := averageCrossing_hasBreakEvenPaths hV
  have hzb := hz.mem_box hc
  -- the path with caps `z` has reached `z` at the price `p`
  have h1 : breakEvenPath V z p = z := by
    have h := breakEvenPath_spec H hzb hp
    funext i
    by_contra hne
    have hlt := lt_of_le_of_ne (h.2.1 i) hne
    have h2 := V.v_strict i (h.mem_box hzb) hzb h.2.1 hlt
    linarith [(h.2.2 i).2 hlt, (hz.2.2 i).1]
  -- a bidder below his cap `c_i` does not reach `z_i` earlier
  have h2 := breakEvenPath_agree H hzb hc (T := p) (fun q hq hqp i hi => ?_)
    (p := p) ⟨hp, le_rfl⟩
  · rw [h2, h1]
  · have hzc : z i < c i := lt_of_le_of_ne (hz.2.1 i) hi
    have hlt : breakEvenPath V z q i < z i := by
      refine lt_of_le_of_ne ((breakEvenPath_spec H hzb hq).2.1 i) fun heq => ?_
      have h3 := (breakEvenPath_isPath H hzb p).1.lt_of_eq hV hzb hq hqp le_rfl
        (i := i) (by rw [heq, h1])
      rw [h1] at h3
      linarith [(hz.2.2 i).2 hzc]
    exact ⟨hlt, hlt.trans hzc⟩

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lemma 9.2

Krishna, *Auction Theory*, Lemma 9.2, pp. 139-140, and Figure 9.1, p. 131.

* `lemma_9_2`: from any profile at which the bidders in `A` have the value `p₀` and nobody has a
  higher one, the break-even conditions (9.9) for `A` have a unique continuous solution, up to the
  price at which some bidder in `A` reaches his highest signal. It is differentiable, with positive
  derivatives given by `Dv_A φ' = e`. `lemma_9_2_all` is the case `A = N`, where the starting
  point is `φ(0) = 0`.
* `equation_9_10_iff`: the break-even conditions (9.10) are equivalent to the differential equation.
* `figure_9_1`: with two bidders, two iso-value curves for the same value cross at most once.

The book states Lemma 9.2 for all signals `x_{N∖A}` of the bidders who have dropped out, and all
prices from zero on. That is false (`lemma_9_2_printed_false`, in the module `LinearExamples`): the
initial condition is needed.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-- Matrix inversion is continuous at nonsingular matrices. -/
theorem tendsto_matrix_inv {n α : Type*} [Fintype n] [DecidableEq n] {l : Filter α}
    {M : α → Matrix n n ℝ} {B : Matrix n n ℝ} (hB : B.det ≠ 0)
    (hM : Filter.Tendsto M l (nhds B)) : Filter.Tendsto (fun a => (M a)⁻¹) l (nhds B⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : Filter.Tendsto (fun a => (M a).det) l (nhds B.det) :=
    ((continuous_id.matrix_det).tendsto B).comp hM
  have h2 : Filter.Tendsto (fun a => (M a).adjugate) l (nhds B.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto B).comp hM
  exact (h1.inv₀ hB).smul h2

/-- **The derivative of a break-even solution** (Krishna, pp. 139-140). Let `φ` be continuous on an
interval and satisfy the break-even conditions for the bidders in `A`, the other coordinates being
constant. Where the values in `A` are maximal, `φ` is differentiable, `Dv_A φ' = e` and
`φ'_A ≫ 0`. -/
theorem breakEven_hasDeriv {V : Valuations ι} (hV : V.AverageCrossing) {A : Finset ι} {S : Set ℝ}
    {φ : ℝ → ι → ℝ} (hφ : ContinuousOn φ S) (hbox : ∀ p ∈ S, φ p ∈ V.box) {x : ι → ℝ}
    (hoff : ∀ p ∈ S, ∀ k, k ∉ A → φ p k = x k) (hbe : ∀ p ∈ S, ∀ i ∈ A, V.v i (φ p) = p) {p : ℝ}
    (hp : p ∈ S) (hmax : ∀ k, V.v k (φ p) ≤ p) :
    ∃ w : ι → ℝ, (∀ i ∈ A, 0 < w i) ∧ (∀ i ∈ A, ∑ j ∈ A, V.dv i j (φ p) * w j = 1) ∧
      HasDerivWithinAt φ w S p := by
  classical
  have hDA : DominantAverage (Matrix.of fun i j : A => V.dv i j (φ p)) :=
    dominantAverage_of_crossing hV (hbox p hp) fun l hl k => (hmax k).trans_eq (hbe p hp l hl).symm
  set B : Matrix A A ℝ := Matrix.of fun i j : A => V.dv i j (φ p) with hB
  have hdet : B.det ≠ 0 := lemma_E_1_det hDA
  obtain ⟨w, ⟨hw, hBw⟩, -⟩ := lemma_E_1 hDA
  have hwinv : w = B⁻¹.mulVec 1 := by
    rw [← hBw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  -- the matrix of partial derivatives between `p` and `q`
  have hrows : ∀ q ∈ S, ∃ ξ : ι → ι → ℝ, (∀ i, ξ i ∈ segment ℝ (φ p) (φ q)) ∧
      ∀ i, V.v i (φ q) - V.v i (φ p) = ∑ j, V.dv i j (ξ i) * (φ q j - φ p j) := by
    intro q hq
    choose ξ hξ h using fun i => V.mean_value i (hbox p hp) (hbox q hq)
    exact ⟨ξ, hξ, h⟩
  choose! ξ hξ hrow using hrows
  set M : ℝ → Matrix A A ℝ := fun q => Matrix.of fun i j : A => V.dv i j (ξ q i) with hM
  have hMlim : Filter.Tendsto M (nhdsWithin p S) (nhds B) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine (V.dv_cont i j (φ p) (hbox p hp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · refine Metric.tendsto_nhds.2 fun e he => ?_
      have h1 := (hφ p hp).eventually (Metric.ball_mem_nhds (φ p) he)
      filter_upwards [h1, self_mem_nhdsWithin] with q hq hqS
      exact (convex_ball (φ p) e).segment_subset (Metric.mem_ball_self he) hq (hξ q hqS i)
    · filter_upwards [self_mem_nhdsWithin] with q hqS
      exact V.convex_box.segment_subset (hbox p hp) (hbox q hqS) (hξ q hqS i)
  have hdetev : ∀ᶠ q in nhdsWithin p S, (M q).det ≠ 0 :=
    (((continuous_id.matrix_det).tendsto B).comp hMlim).eventually_ne hdet
  have hinv : Filter.Tendsto (fun q => (M q)⁻¹.mulVec 1) (nhdsWithin p S) (nhds w) := by
    rw [hwinv]
    have h1 := tendsto_matrix_inv hdet hMlim
    exact ((continuous_id.matrix_mulVec continuous_const).tendsto B⁻¹).comp h1
  refine ⟨fun i => if h : i ∈ A then w ⟨i, h⟩ else 0, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [hi, ↓reduceDIte]; exact hw _
  · have h1 := congrFun hBw ⟨i, hi⟩
    rw [← Finset.sum_coe_sort A]
    simpa [Matrix.mulVec, dotProduct, hB] using h1
  · refine hasDerivWithinAt_pi.2 fun i => ?_
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceDIte]
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have h1 := (tendsto_pi_nhds.1 hinv ⟨i, hi⟩).mono_left
        (nhdsWithin_mono p (Set.sdiff_subset : S \ {p} ⊆ S))
      refine h1.congr' ?_
      have h2 := hdetev.filter_mono (nhdsWithin_mono p (Set.sdiff_subset : S \ {p} ⊆ S))
      filter_upwards [h2, self_mem_nhdsWithin] with q hq hqS
      have hqp : q - p ≠ 0 := sub_ne_zero.2 hqS.2
      have h3 : (M q).mulVec (fun j : A => slope (fun r => φ r j) p q) = 1 := by
        funext k
        have h4 := hrow q hqS.1 k
        rw [hbe q hqS.1 k k.2, hbe p hp k k.2,
          ← Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by
            rw [hoff q hqS.1 j hj, hoff p hp j hj, sub_self, mul_zero],
          ← Finset.sum_coe_sort A] at h4
        simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, slope_def_field, Pi.one_apply]
        rw [← div_self hqp]
        nth_rewrite 2 [h4]
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [← h3, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hq),
        Matrix.one_mulVec]
    · simp only [hi, ↓reduceDIte]
      refine (hasDerivWithinAt_const p S (x i)).congr (fun q hq => hoff q hq i hi) (hoff p hp i hi)

/-- **Lemma 9.2** (Krishna, p. 139), with its initial condition made explicit (cf. p. 140). Suppose
the average crossing condition holds, and at the profile `x` all bidders in `A` have the value
`p₀`, are below their highest signals, and no bidder has a higher value. Then there are a price
`P > p₀` and functions `φ_i`, constant for `i ∉ A`, with `φ(p₀) = x` and
`v_j(φ_A(p), x_{N∖A}) = p` for all `j ∈ A` and `p ∈ [p₀, P]`, such that some bidder in `A` reaches
his highest signal at `P`. For `i ∈ A` they are strictly increasing and differentiable with
`Dv_A φ_A' = e` and `φ_A' ≫ 0`. No other continuous functions have these properties. -/
theorem lemma_9_2 {V : Valuations ι} (hV : V.AverageCrossing) {A : Finset ι} (hA : A.Nonempty)
    {p₀ : ℝ} {x : ι → ℝ} (hx : x ∈ V.box) (h1 : ∀ i ∈ A, x i < V.ω i ∧ V.v i x = p₀)
    (h2 : ∀ k, V.v k x ≤ p₀) :
    ∃ P, p₀ < P ∧ ∃ φ : ℝ → ι → ℝ, φ p₀ = x ∧
      (∀ p ∈ Set.Icc p₀ P, φ p ∈ V.box ∧ (∀ k, k ∉ A → φ p k = x k) ∧
        (∀ i ∈ A, V.v i (φ p) = p) ∧ ∀ k, V.v k (φ p) ≤ p) ∧
      (∃ i ∈ A, φ P i = V.ω i) ∧
      (∀ i ∈ A, StrictMonoOn (fun p => φ p i) (Set.Icc p₀ P)) ∧
      (∀ p ∈ Set.Icc p₀ P, ∃ w : ι → ℝ, (∀ i ∈ A, 0 < w i) ∧
        (∀ i ∈ A, ∑ j ∈ A, V.dv i j (φ p) * w j = 1) ∧
        HasDerivWithinAt φ w (Set.Icc p₀ P) p) ∧
      ∀ ψ : ℝ → ι → ℝ, ContinuousOn ψ (Set.Icc p₀ P) → ψ p₀ = x →
        (∀ p ∈ Set.Icc p₀ P, ψ p ∈ V.box ∧ (∀ k, k ∉ A → ψ p k = x k) ∧
          ∀ i ∈ A, V.v i (ψ p) = p) → Set.EqOn ψ φ (Set.Icc p₀ P) := by
  classical
  have H := averageCrossing_hasBreakEvenPaths hV
  obtain ⟨a, ha⟩ := id hA
  have hp₀ : 0 ≤ p₀ := (h1 a ha).2 ▸ V.v_nonneg a hx
  set c : ι → ℝ := fun i => if i ∈ A then V.ω i else x i with hcdef
  have hcA : ∀ i ∈ A, c i = V.ω i := fun i hi => by simp [hcdef, hi]
  have hcN : ∀ i, i ∉ A → c i = x i := fun i hi => by simp [hcdef, hi]
  have hc : c ∈ V.box := by
    constructor
    · intro i
      by_cases hi : i ∈ A
      · rw [hcA i hi]; exact (V.ω_pos i).le
      · rw [hcN i hi]; exact hx.1 i
    · intro i
      by_cases hi : i ∈ A
      · rw [hcA i hi]
      · rw [hcN i hi]; exact hx.2 i
  have hstart : x = breakEvenPath V c p₀ := by
    refine breakEven_unique hV hc hp₀ ⟨hx.1, fun i => ?_, fun i => ⟨h2 i, fun hi => ?_⟩⟩
    · by_cases hi : i ∈ A
      · rw [hcA i hi]; exact hx.2 i
      · rw [hcN i hi]
    · by_cases hiA : i ∈ A
      · exact (h1 i hiA).2
      · rw [hcN i hiA] at hi; exact absurd hi (lt_irrefl _)
  obtain ⟨m, hm, hmin⟩ := A.exists_min_image (fun i => exitTime V c i (V.ω i)) hA
  set P := exitTime V c m (V.ω m) with hP
  have hp₀P : p₀ < P := by
    rw [hP, lt_exitTime_iff H hc (hcA m hm).ge hp₀, ← hstart]
    exact (h1 m hm).1
  have hbe : ∀ p ∈ Set.Icc p₀ P, ∀ i ∈ A, V.v i (breakEvenPath V c p) = p := fun p hp i hi =>
    v_eq_of_le_exitTime H hc (hcA i hi).ge (hp₀.trans hp.1) (hp.2.trans (hmin i hi))
  have hoff : ∀ p ∈ Set.Icc p₀ P, ∀ k, k ∉ A → breakEvenPath V c p k = x k := by
    intro p hp k hk
    refine le_antisymm ?_ ?_
    · rw [← hcN k hk]; exact (breakEvenPath_spec H hc (hp₀.trans hp.1)).2.1 k
    · conv_lhs => rw [hstart]
      exact breakEvenPath_mono H hc hp₀ hp.1 k
  have hbox : ∀ p ∈ Set.Icc p₀ P, breakEvenPath V c p ∈ V.box := fun p hp =>
    breakEvenPath_mem H hc (hp₀.trans hp.1)
  have hle : ∀ p ∈ Set.Icc p₀ P, ∀ k, V.v k (breakEvenPath V c p) ≤ p := fun p hp k =>
    ((breakEvenPath_spec H hc (hp₀.trans hp.1)).2.2 k).1
  have hcont : ContinuousOn (breakEvenPath V c) (Set.Icc p₀ P) :=
    (breakEvenPath_cont H hc).mono fun p hp => hp₀.trans hp.1
  refine ⟨P, hp₀P, breakEvenPath V c, hstart.symm,
    fun p hp => ⟨hbox p hp, hoff p hp, hbe p hp, hle p hp⟩, ⟨m, hm, ?_⟩, ?_, ?_, ?_⟩
  · exact breakEvenPath_exitTime H hc (V.ω_pos m).le (hcA m hm).ge
  · intro i hi p hp q hq hpq
    refine breakEvenPath_strict hV hc (hp₀.trans hp.1) hpq ?_
    rw [hcA i hi, ← lt_exitTime_iff H hc (hcA i hi).ge (hp₀.trans hp.1)]
    exact hpq.trans_le (hq.2.trans (hmin i hi))
  · exact fun p hp => breakEven_hasDeriv hV hcont hbox hoff hbe hp (hle p hp)
  · intro ψ hψ hψ0 hψs
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      (s := {r | ψ r = breakEvenPath V c r}) ?_ (hψ0.trans hstart) ?_
    · have : {r | ψ r = breakEvenPath V c r} ∩ Set.Icc p₀ P =
          Set.Icc p₀ P ∩ (fun r => (ψ r, breakEvenPath V c r)) ⁻¹' {x | x.1 = x.2} := by
        rw [Set.inter_comm]; rfl
      rw [this]
      exact (hψ.prodMk hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    · rintro r ⟨hr, hr'⟩
      have hrI := Set.Ico_subset_Icc_self hr'
      obtain ⟨ε, hε, hN⟩ := crossingNear hV (hbox r hrI) (hle r hrI)
      have e1 := (hψ r hrI).eventually (Metric.ball_mem_nhds _ hε)
      have e2 := (hcont r hrI).eventually (Metric.ball_mem_nhds _ hε)
      rw [show ψ r = breakEvenPath V c r from hr] at e1
      have hle' : nhdsWithin r (Set.Ioi r) ≤ nhdsWithin r (Set.Icc p₀ P) :=
        nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioc_mem_nhdsGT hr'.2) fun s hs =>
          ⟨hr'.1.trans hs.1.le, hs.2⟩)
      filter_upwards [e1.filter_mono hle', e2.filter_mono hle',
        hle' self_mem_nhdsWithin] with s h3 h4 hs
      have hiA : ∀ i, ψ s i ≠ breakEvenPath V c s i → i ∈ A := by
        intro i hne
        by_contra hi
        exact hne (((hψs s hs).2.1 i hi).trans (hoff s hs i hi).symm)
      refine le_antisymm (hN.le (hψs s hs).1 (hbox s hs) h3 h4 (p := s) (q := s) le_rfl ?_ ?_)
        (hN.le (hbox s hs) (hψs s hs).1 h4 h3 (p := s) (q := s) le_rfl ?_ ?_)
      · intro i hi
        exact ⟨hbe s hs i (hiA i hi.ne'), ((hψs s hs).2.2 i (hiA i hi.ne')).le,
          hbe r hrI i (hiA i hi.ne')⟩
      · intro i hi
        exact ⟨(hψs s hs).2.2 i (hiA i hi.ne), (hbe s hs i (hiA i hi.ne)).le,
          hbe r hrI i (hiA i hi.ne)⟩
      · intro i hi
        exact ⟨(hψs s hs).2.2 i (hiA i hi.ne), (hbe s hs i (hiA i hi.ne)).le,
          hbe r hrI i (hiA i hi.ne)⟩
      · intro i hi
        exact ⟨hbe s hs i (hiA i hi.ne'), ((hψs s hs).2.2 i (hiA i hi.ne')).le,
          hbe r hrI i (hiA i hi.ne')⟩

/-- **Lemma 9.2 when all bidders are active** (Krishna, (9.10), p. 139). There is a price `P > 0` at
which some bidder reaches his highest signal, and unique continuous functions `φ` with
`v(φ(p)) = p e` for `p ∈ [0, P]`. They start at `φ(0) = 0`, and are differentiable and strictly
increasing. -/
theorem lemma_9_2_all [Nonempty ι] {V : Valuations ι} (hV : V.AverageCrossing) :
    ∃ P, 0 < P ∧ ∃ φ : ℝ → ι → ℝ, φ 0 = 0 ∧
      (∀ p ∈ Set.Icc 0 P, φ p ∈ V.box ∧ ∀ i, V.v i (φ p) = p) ∧ (∃ i, φ P i = V.ω i) ∧
      (∀ i, StrictMonoOn (fun p => φ p i) (Set.Icc 0 P)) ∧
      (∀ p ∈ Set.Icc 0 P, ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
        (∀ i, ∑ j, V.dv i j (φ p) * w j = 1) ∧ HasDerivWithinAt φ w (Set.Icc 0 P) p) ∧
      ∀ ψ : ℝ → ι → ℝ, ContinuousOn ψ (Set.Icc 0 P) →
        (∀ p ∈ Set.Icc 0 P, ψ p ∈ V.box ∧ ∀ i, V.v i (ψ p) = p) →
          Set.EqOn ψ φ (Set.Icc 0 P) := by
  obtain ⟨P, hP, φ, h0, h1, ⟨i, -, hi⟩, h2, h3, h4⟩ := lemma_9_2 hV
    (Finset.univ_nonempty (α := ι)) V.zero_mem (fun i _ => ⟨V.ω_pos i, V.v_zero i⟩)
    fun k => (V.v_zero k).le
  refine ⟨P, hP, φ, h0, fun p hp => ⟨(h1 p hp).1, fun i => (h1 p hp).2.2.1 i (Finset.mem_univ i)⟩,
    ⟨i, hi⟩, fun i => h2 i (Finset.mem_univ i), fun p hp => ?_, fun ψ hψ hψs => ?_⟩
  · obtain ⟨w, hw, hw1, hw2⟩ := h3 p hp
    exact ⟨w, fun i => hw i (Finset.mem_univ i), fun i => hw1 i (Finset.mem_univ i), hw2⟩
  · refine h4 ψ hψ ?_ fun p hp => ⟨(hψs p hp).1, fun k hk => absurd (Finset.mem_univ k) hk,
      fun i _ => (hψs p hp).2 i⟩
    have h00 := hψs 0 ⟨le_rfl, hP.le⟩
    exact (breakEvenAt_zero V.omega_mem).1 ⟨h00.1.1, h00.1.2,
      fun i => ⟨(h00.2 i).le, fun _ => h00.2 i⟩⟩

/-- **The differential equation** (Krishna, p. 140). A differentiable curve `φ` of signal profiles
on `[0, P]` satisfies the break-even conditions (9.10), `v(φ(p)) = p e`, if and only if
`Dv(φ) φ' = e` and `φ(0) = 0`. -/
theorem equation_9_10_iff {V : Valuations ι} {P : ℝ} (hP : 0 < P) {φ φ' : ℝ → ι → ℝ}
    (hbox : ∀ p ∈ Set.Icc 0 P, φ p ∈ V.box)
    (hφ : ∀ p ∈ Set.Icc 0 P, HasDerivWithinAt φ (φ' p) (Set.Icc 0 P) p) :
    (∀ p ∈ Set.Icc 0 P, ∀ i, V.v i (φ p) = p) ↔
      φ 0 = 0 ∧ ∀ p ∈ Set.Icc 0 P, ∀ i, ∑ j, V.dv i j (φ p) * φ' p j = 1 := by
  have h00 : (0 : ℝ) ∈ Set.Icc 0 P := ⟨le_rfl, hP.le⟩
  have hchain : ∀ p ∈ Set.Icc 0 P, ∀ i, HasDerivWithinAt (fun q => V.v i (φ q))
      (∑ j, V.dv i j (φ p) * φ' p j) (Set.Icc 0 P) p := by
    intro p hp i
    have h := (V.hasFDeriv i (φ p) (hbox p hp)).comp_hasDerivWithinAt p (hφ p hp) hbox
    refine h.congr_deriv ?_
    simp
  constructor
  · intro h
    refine ⟨(breakEvenAt_zero V.omega_mem).1 ⟨(hbox 0 h00).1, (hbox 0 h00).2,
      fun i => ⟨(h 0 h00 i).le, fun _ => h 0 h00 i⟩⟩, fun p hp i => ?_⟩
    refine (uniqueDiffOn_Icc hP p hp).eq_deriv _ (hchain p hp i) ?_
    exact (hasDerivWithinAt_id p _).congr (fun q hq => h q hq i) (h p hp i)
  · rintro ⟨h0, h⟩ p hp i
    have hd : ∀ q ∈ Set.Icc 0 P, HasDerivWithinAt (fun q => V.v i (φ q) - q) 0 (Set.Icc 0 P) q :=
      fun q hq => ((hchain q hq i).sub (hasDerivWithinAt_id q _)).congr_deriv (by
        rw [h q hq i, sub_self])
    have := constant_of_has_deriv_right_zero (fun q hq => (hd q hq).continuousWithinAt)
      (fun q hq => (hd q (Set.Ico_subset_Icc_self hq)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hq)) p hp
    rw [h0, V.v_zero, sub_zero] at this
    linarith

/-- **Iso-value curves cross at most once** (Krishna, Figure 9.1, p. 131). With two bidders and the
single crossing condition, the curves `v_1 = p` and `v_2 = p` have at most one common point. -/
theorem figure_9_1 {V : Valuations ι} (h2 : Fintype.card ι = 2) (hV : V.SingleCrossing) {p : ℝ}
    {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) (hxp : ∀ i, V.v i x = p)
    (hyp : ∀ i, V.v i y = p) : x = y := by
  have hV' : V.AverageCrossing := (averageCrossing_iff_singleCrossing h2).2 hV
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  have hp : 0 ≤ p := hxp i ▸ V.v_nonneg i hx
  rw [breakEven_unique hV' V.omega_mem hp ⟨hx.1, hx.2, fun i => ⟨(hxp i).le, fun _ => hxp i⟩⟩,
    breakEven_unique hV' V.omega_mem hp ⟨hy.1, hy.2, fun i => ⟨(hyp i).le, fun _ => hyp i⟩⟩]

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The English auction as a game

Krishna, *Auction Theory*, Section 9.5, pp. 136-137, and Section 9.6, p. 141.

The price rises from zero. A *plan* of a bidder names the price at which he drops out, given the
set `A` of active bidders and the prices `p_{N∖A}` at which the others dropped out (`ExitPlan`). A
strategy maps his signal to a plan; this is the book's collection of functions
`β_i^A(x_i, p_{N∖A})`.
One round of the auction goes as follows. The active bidders with the lowest planned price leave at
that price (at the current price if they planned a lower one). The others see who left and at what
price, and continue with the plans for the smaller set of active bidders.

*Simultaneous exits*, which the book sets aside (p. 137 and footnote 3), are part of the rules. If
some but not all active bidders leave at the same time, they are all out. If all remaining bidders
leave at the same time, the object goes to one of them, with equal probabilities, at that price.
If one bidder remains he wins, at the price at which the last of the others left.

* `englishPayoff`, `IsExPostEquilibrium` (no bidder can gain by *any* other plan, at any profile of
  signals), `IsEfficient`.
* `isExPostEquilibrium_iff_noRegret`: the link with the games of incomplete information of
  Appendix F.
* `RegularPlans.winners`, `RegularPlans.price`, `RegularPlans.wins`: the outcome when bidders,
  possibly all but one, behave as if each had a fixed exit price.
* `claim_9_6_efficient_iff`: the bidder with the highest value wins if and only if he never leaves.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*}

/-- A contingent plan in the English auction: the price at which the bidder drops out, given the set
of active bidders and the exit prices of the others. (Exit prices of active bidders are reported
as `0`.) -/
abbrev ExitPlan (ι : Type*) := Finset ι → (ι → ℝ) → ℝ

/-- The public state of an English auction: the active bidders, the exit prices of the others, and
the current price. -/
structure ClockState (ι : Type*) where
  active : Finset ι
  exits : ι → ℝ
  clock : ℝ

/-- The price at which bidder `i` intends to leave. It cannot be below the current price. -/
def plannedExit (s : ι → ExitPlan ι) (σ : ClockState ι) (i : ι) : ℝ :=
  max (s i σ.active σ.exits) σ.clock

/-- The next price at which some active bidder leaves. -/
noncomputable def nextExit (s : ι → ExitPlan ι) (σ : ClockState ι) : ℝ :=
  if h : σ.active.Nonempty then σ.active.inf' h (plannedExit s σ) else σ.clock

/-- The bidders who leave at the next exit price. -/
noncomputable def leavers (s : ι → ExitPlan ι) (σ : ClockState ι) : Finset ι :=
  σ.active.filter fun i => plannedExit s σ i = nextExit s σ

/-- The auction is over if at most one bidder is active, or if all active bidders leave at once. -/
def IsOver (s : ι → ExitPlan ι) (σ : ClockState ι) : Prop :=
  σ.active.card ≤ 1 ∨ leavers s σ = σ.active

/-- Leavers are active bidders. -/
theorem leavers_subset (s : ι → ExitPlan ι) (σ : ClockState ι) : leavers s σ ⊆ σ.active :=
  Finset.filter_subset _ _

/-- No active bidder plans to leave before the next exit price. -/
theorem nextExit_le (s : ι → ExitPlan ι) {σ : ClockState ι} {i : ι} (hi : i ∈ σ.active) :
    nextExit s σ ≤ plannedExit s σ i := by
  have h : σ.active.Nonempty := ⟨i, hi⟩
  simp only [nextExit, h, ↓reduceDIte]
  exact Finset.inf'_le _ hi

/-- Somebody leaves at the next exit price. -/
theorem leavers_nonempty (s : ι → ExitPlan ι) {σ : ClockState ι} (h : σ.active.Nonempty) :
    (leavers s σ).Nonempty := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' h (plannedExit s σ)
  exact ⟨i, Finset.mem_filter.2 ⟨hi, by simp only [nextExit, h, ↓reduceDIte, heq]⟩⟩

/-- The next exit price is not below the current price. -/
theorem clock_le_nextExit (s : ι → ExitPlan ι) (σ : ClockState ι) : σ.clock ≤ nextExit s σ := by
  by_cases h : σ.active.Nonempty
  · obtain ⟨i, hi⟩ := leavers_nonempty s h
    rw [← (Finset.mem_filter.1 hi).2]
    exact le_max_right _ _
  · simp only [nextExit, h, ↓reduceDIte, le_refl]

variable [DecidableEq ι]

open Classical in
/-- One round of the English auction. -/
noncomputable def clockStep (s : ι → ExitPlan ι) (σ : ClockState ι) : ClockState ι :=
  if IsOver s σ then σ else
    ⟨σ.active \ leavers s σ, fun i => if i ∈ leavers s σ then nextExit s σ else σ.exits i,
      nextExit s σ⟩

/-- A finished auction does not change. -/
theorem clockStep_over {s : ι → ExitPlan ι} {σ : ClockState ι} (h : IsOver s σ) :
    clockStep s σ = σ := by simp only [clockStep, h, ↓reduceIte]

/-- A round of an unfinished auction. -/
theorem clockStep_not_over {s : ι → ExitPlan ι} {σ : ClockState ι} (h : ¬ IsOver s σ) :
    clockStep s σ = ⟨σ.active \ leavers s σ,
      fun i => if i ∈ leavers s σ then nextExit s σ else σ.exits i, nextExit s σ⟩ := by
  simp only [clockStep, h, ↓reduceIte]

/-- Nobody returns to the auction. -/
theorem clockStep_active_subset (s : ι → ExitPlan ι) (σ : ClockState ι) :
    (clockStep s σ).active ⊆ σ.active := by
  by_cases h : IsOver s σ
  · rw [clockStep_over h]
  · rw [clockStep_not_over h]; exact Finset.sdiff_subset

variable [Fintype ι]

variable (ι) in
/-- The start of the auction: everybody is active and the price is zero. -/
def clockInit : ClockState ι := ⟨Finset.univ, 0, 0⟩

/-- The state after `n` rounds. -/
noncomputable def clockStage (s : ι → ExitPlan ι) (n : ℕ) : ClockState ι :=
  (clockStep s)^[n] (clockInit ι)

/-- The state at the end. Every round removes a bidder, so there are at most as many rounds as
bidders. -/
noncomputable def clockFinal (s : ι → ExitPlan ι) : ClockState ι := clockStage s (Fintype.card ι)

/-- The bidders among whom the object is allotted at random; a single one unless the last bidders
left simultaneously. -/
noncomputable def winners (s : ι → ExitPlan ι) : Finset ι := (clockFinal s).active

/-- The price: the current price if one bidder remains, and the common exit price if the last
bidders left simultaneously. -/
noncomputable def salePrice (s : ι → ExitPlan ι) : ℝ :=
  if (clockFinal s).active.card ≤ 1 then (clockFinal s).clock else nextExit s (clockFinal s)

/-- The next stage. -/
theorem clockStage_succ (s : ι → ExitPlan ι) (n : ℕ) :
    clockStage s (n + 1) = clockStep s (clockStage s n) :=
  Function.iterate_succ_apply' _ _ _

/-- The first stage. -/
theorem clockStage_zero (s : ι → ExitPlan ι) : clockStage s 0 = clockInit ι := rfl

/-- The set of active bidders shrinks. -/
theorem clockStage_antitone (s : ι → ExitPlan ι) {m n : ℕ} (h : m ≤ n) :
    (clockStage s n).active ⊆ (clockStage s m).active := by
  induction n, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n _ ih =>
    rw [clockStage_succ]
    exact (clockStep_active_subset s _).trans ih

/-- Once the auction is over, the state is final. -/
theorem clockStage_eq_of_over {s : ι → ExitPlan ι} {m n : ℕ} (h : m ≤ n)
    (ho : IsOver s (clockStage s m)) : clockStage s n = clockStage s m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [clockStage_succ, ih, clockStep_over ho]

/-- While the auction lasts, at least one bidder leaves in each round. -/
theorem clockStage_card (s : ι → ExitPlan ι) (n : ℕ) :
    IsOver s (clockStage s n) ∨ (clockStage s n).active.card + n ≤ Fintype.card ι := by
  induction n with
  | zero => exact Or.inr (by simp [clockStage_zero, clockInit])
  | succ n ih =>
    by_cases ho : IsOver s (clockStage s n)
    · rw [clockStage_succ, clockStep_over ho]; exact Or.inl ho
    · right
      have h1 := ih.resolve_left ho
      have hne : (clockStage s n).active.Nonempty := by
        rw [← Finset.card_pos]
        have : ¬ (clockStage s n).active.card ≤ 1 := fun h => ho (Or.inl h)
        omega
      rw [clockStage_succ, clockStep_not_over ho]
      have h2 := Finset.card_sdiff_of_subset (leavers_subset s (clockStage s n))
      have h3 := (leavers_nonempty s hne).card_pos
      have h4 := Finset.card_le_card (leavers_subset s (clockStage s n))
      simp only at h2 ⊢
      omega

/-- The final state is indeed final. -/
theorem clockFinal_over (s : ι → ExitPlan ι) : IsOver s (clockFinal s) := by
  rcases clockStage_card s (Fintype.card ι) with h | h
  · exact h
  · exact Or.inl (by rw [clockFinal]; omega)

/-- Somebody is always active. -/
theorem clockStage_nonempty [Nonempty ι] (s : ι → ExitPlan ι) (n : ℕ) :
    (clockStage s n).active.Nonempty := by
  induction n with
  | zero => exact Finset.univ_nonempty
  | succ n ih =>
    rw [clockStage_succ]
    by_cases ho : IsOver s (clockStage s n)
    · rw [clockStep_over ho]; exact ih
    · rw [clockStep_not_over ho]
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact ho (Or.inr (Finset.Subset.antisymm (leavers_subset s _) h))

/-- The object is always sold. -/
theorem winners_nonempty [Nonempty ι] (s : ι → ExitPlan ι) : (winners s).Nonempty :=
  clockStage_nonempty s _

/-- A bidder who leaves while others stay does not win. -/
theorem notMem_winners {s : ι → ExitPlan ι} {n : ℕ} {i : ι}
    (hi : i ∈ leavers s (clockStage s n)) (ho : ¬ IsOver s (clockStage s n)) :
    i ∉ winners s := by
  intro hw
  have h1 : i ∉ (clockStage s (n + 1)).active := by
    rw [clockStage_succ, clockStep_not_over ho]
    exact fun h => (Finset.mem_sdiff.1 h).2 hi
  rcases le_total (n + 1) (Fintype.card ι) with h | h
  · exact h1 (clockStage_antitone s h hw)
  · rw [clockStage_eq_of_over h (clockFinal_over s)] at h1
    exact h1 hw

/-- If all remaining bidders leave simultaneously, all of them have the same chance to win. -/
theorem winners_eq_of_over {s : ι → ExitPlan ι} {n : ℕ} (ho : IsOver s (clockStage s n)) :
    winners s = (clockStage s n).active := by
  rcases le_total n (Fintype.card ι) with h | h
  · rw [winners, clockFinal, clockStage_eq_of_over h ho]
  · rw [winners, clockFinal, clockStage_eq_of_over h (clockFinal_over s)]

/-- **An equilibrium is efficient if and only if the bidder with the highest value never drops out**
(Krishna, p. 141). At a given profile let `w` be the bidder with the highest value. He wins for
sure if and only if, at every stage with at least two active bidders, he is not among those who
leave. -/
theorem claim_9_6_efficient_iff (s : ι → ExitPlan ι) (w : ι) :
    winners s = {w} ↔
      ∀ n, 2 ≤ (clockStage s n).active.card → w ∉ leavers s (clockStage s n) := by
  constructor
  · intro hw n hn hmem
    by_cases ho : IsOver s (clockStage s n)
    · rw [winners_eq_of_over ho] at hw
      rw [hw, Finset.card_singleton] at hn
      omega
    · exact notMem_winners hmem ho (by rw [hw]; exact Finset.mem_singleton_self w)
  · intro h
    have : Nonempty ι := ⟨w⟩
    have hact : ∀ n, w ∈ (clockStage s n).active := by
      intro n
      induction n with
      | zero => exact Finset.mem_univ w
      | succ n ih =>
        rw [clockStage_succ]
        by_cases ho : IsOver s (clockStage s n)
        · rw [clockStep_over ho]; exact ih
        · rw [clockStep_not_over ho]
          refine Finset.mem_sdiff.2 ⟨ih, h n ?_⟩
          by_contra hc
          exact ho (Or.inl (by omega))
    have hf := hact (Fintype.card ι)
    have hcard : (clockFinal s).active.card ≤ 1 := by
      by_contra hc
      rcases clockFinal_over s with ho | ho
      · exact hc ho
      · refine h (Fintype.card ι) (by rw [← clockFinal]; omega) ?_
        rw [← clockFinal, ho]; exact hf
    exact (Finset.card_le_one_iff_subset_singleton.1 hcard).elim fun a ha => by
      have h1 : w = a := Finset.mem_singleton.1 (ha hf)
      rw [h1] at hf ⊢
      exact Finset.Subset.antisymm ha (Finset.singleton_subset_iff.2 hf)

/-! ### Payoffs, equilibrium and efficiency -/

/-- The payoff of bidder `i` at the signals `x` if the plans `s` are carried out: his chance of
getting the object, times his value less the price. -/
noncomputable def englishPayoff (V : Valuations ι) (x : ι → ℝ) (s : ι → ExitPlan ι) (i : ι) : ℝ :=
  if i ∈ winners s then (V.v i x - salePrice s) / ((winners s).card : ℝ) else 0

/-- The plans carried out at the signals `x` under the strategies `β`. The strategy `β i` maps the
signal of bidder `i` to his plan. -/
def plansAt (β : ι → ℝ → ExitPlan ι) (x : ι → ℝ) : ι → ExitPlan ι := fun i => β i (x i)

/-- **Ex post equilibrium** of the English auction (Krishna, pp. 131, 137): at every signal profile,
even if all signals were known, no bidder gains by following any other plan while the others follow
their strategies. -/
def IsExPostEquilibrium (V : Valuations ι) (β : ι → ℝ → ExitPlan ι) : Prop :=
  ∀ x ∈ V.box, ∀ i, ∀ d : ExitPlan ι,
    englishPayoff V x (Function.update (plansAt β x) i d) i ≤ englishPayoff V x (plansAt β x) i

/-- **Efficiency**: at every signal profile the object goes to a bidder with a maximal value,
whatever the outcome of a random draw. -/
def IsEfficient (V : Valuations ι) (β : ι → ℝ → ExitPlan ι) : Prop :=
  ∀ x ∈ V.box, ∀ i ∈ winners (plansAt β x), IsMaximal V.v x i

open Krishna.Foundations in
/-- The English auction as a game of incomplete information in the sense of Appendix F: actions are
plans, and signals lie in `[0, ω_i]`, with any distribution `S`. -/
noncomputable def englishGame (V : Valuations ι)
    (S : SignalStructure fun i => Set.Icc (0 : ℝ) (V.ω i)) :
    IncompleteGame (fun _ : ι => ExitPlan ι) fun i => Set.Icc (0 : ℝ) (V.ω i) where
  signals := S
  payoff i a x := englishPayoff V (fun j => (x j : ℝ)) a i

open Krishna.Foundations in
/-- **Equilibrium does not depend on the distribution of signals** (Krishna, pp. 130, 143). For
every distribution of the signals, `β` is an ex post equilibrium in the sense above if and only if
it has the no-regret property of Appendix F. -/
theorem isExPostEquilibrium_iff_noRegret (V : Valuations ι) (β : ι → ℝ → ExitPlan ι)
    (S : SignalStructure fun i => Set.Icc (0 : ℝ) (V.ω i)) :
    IsExPostEquilibrium V β ↔ (englishGame V S).NoRegret fun i t => β i t := by
  constructor
  · intro h i x d
    exact h (fun j => (x j : ℝ)) ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩ i d
  · intro h x hx i d
    exact h i (fun j => ⟨x j, hx.1 j, hx.2 j⟩) d

open Krishna.Foundations in
/-- An ex post equilibrium is a Bayesian-Nash equilibrium without regret for every distribution of
signals, provided the interim payoffs of all plans exist. -/
theorem IsExPostEquilibrium.isExPost {V : Valuations ι} {β : ι → ℝ → ExitPlan ι}
    (h : IsExPostEquilibrium V β) (S : SignalStructure fun i => Set.Icc (0 : ℝ) (V.ω i))
    (hint : (englishGame V S).InterimIntegrable fun i t => β i t) :
    (englishGame V S).IsExPost fun i t => β i t :=
  ((isExPostEquilibrium_iff_noRegret V β S).1 h).isExPost hint

/-! ### Bidders with fixed exit prices -/

/-- The plans `s` of all bidders outside `J` are *regular* with exit prices `τ`. While the bidders
in `J` are active and the others have left at the prices `τ` in increasing order, the bidders with
the lowest `τ_i` plan to leave at `τ_i`, and those with a higher `τ_i` plan to stay longer. What
they plan exactly may depend on the history. -/
def RegularPlans (J : Finset ι) (τ : ι → ℝ) (s : ι → ExitPlan ι) : Prop :=
  ∀ (A : Finset ι) (q : ι → ℝ), 2 ≤ A.card → J ⊆ A → (∀ k, k ∉ A → q k = τ k) →
    (∀ k ∈ A, q k = 0) → (∀ k, k ∉ A → ∀ i ∈ A \ J, τ k < τ i) →
    ∀ t, (∀ i ∈ A \ J, t ≤ τ i) → (∃ i ∈ A \ J, t = τ i) →
      ∀ i ∈ A \ J, (τ i = t → s i A q = t) ∧ (t < τ i → t < s i A q)

/-- The states that can be reached with regular plans while the bidders in `J` are active. -/
structure RegularState (J : Finset ι) (τ : ι → ℝ) (σ : ClockState ι) : Prop where
  subset : J ⊆ σ.active
  exits_out : ∀ k, k ∉ σ.active → σ.exits k = τ k
  exits_in : ∀ k ∈ σ.active, σ.exits k = 0
  order : ∀ k, k ∉ σ.active → ∀ i ∈ σ.active \ J, τ k < τ i
  clock_le : ∀ i ∈ σ.active \ J, σ.clock ≤ τ i
  le_clock : ∀ k, k ∉ σ.active → τ k ≤ σ.clock
  clock_eq : (σ.active = Finset.univ ∧ σ.clock = 0) ∨ ∃ k, k ∉ σ.active ∧ σ.clock = τ k

variable {J : Finset ι} {τ : ι → ℝ} {s : ι → ExitPlan ι}

/-- One round with regular plans: the bidders outside `J` with the lowest exit price `t` plan to
leave at `t`, the others later. -/
theorem RegularPlans.round (hs : RegularPlans J τ s) {σ : ClockState ι} (hσ : RegularState J τ σ)
    (hc : 2 ≤ σ.active.card) (hJ : J.card ≤ 1) :
    ∃ t, (∃ i ∈ σ.active \ J, t = τ i) ∧ (∀ i ∈ σ.active \ J, t ≤ τ i) ∧ nextExit s σ ≤ t ∧
      ∀ i ∈ σ.active \ J, (τ i = t → plannedExit s σ i = t) ∧
        (t < τ i → t < plannedExit s σ i) := by
  have hne : (σ.active \ J).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hσ.subset]
    omega
  obtain ⟨i₀, hi₀, hmin⟩ := (σ.active \ J).exists_min_image τ hne
  have hreg := hs σ.active σ.exits hc hσ.subset hσ.exits_out hσ.exits_in hσ.order (τ i₀) hmin
    ⟨i₀, hi₀, rfl⟩
  have hplan : ∀ i ∈ σ.active \ J, (τ i = τ i₀ → plannedExit s σ i = τ i₀) ∧
      (τ i₀ < τ i → τ i₀ < plannedExit s σ i) := by
    intro i hi
    refine ⟨fun h => ?_, fun h => ((hreg i hi).2 h).trans_le (le_max_left _ _)⟩
    rw [plannedExit, (hreg i hi).1 h]
    exact max_eq_left (hσ.clock_le i₀ hi₀)
  refine ⟨τ i₀, ⟨i₀, hi₀, rfl⟩, hmin, ?_, hplan⟩
  rw [← (hplan i₀ hi₀).1 rfl]
  exact nextExit_le s (Finset.mem_sdiff.1 hi₀).1

/-- If no bidder in `J` leaves, those outside `J` with the lowest exit price `t` leave at `t`. -/
theorem RegularPlans.leavers (hs : RegularPlans J τ s) {σ : ClockState ι}
    (hσ : RegularState J τ σ) (hc : 2 ≤ σ.active.card) (hJ : J.card ≤ 1)
    (hstay : ∀ i ∈ leavers s σ, i ∉ J) :
    (∀ i ∈ σ.active \ J, nextExit s σ ≤ τ i) ∧
      ∀ i, i ∈ leavers s σ ↔ i ∈ σ.active \ J ∧ τ i = nextExit s σ := by
  obtain ⟨t, -, hmin, hle, hplan⟩ := hs.round hσ hc hJ
  have hlv : ∀ i ∈ EnglishEfficiency.leavers s σ, i ∈ σ.active \ J ∧
      plannedExit s σ i = nextExit s σ := fun i hi =>
    ⟨Finset.mem_sdiff.2 ⟨leavers_subset s σ hi, hstay i hi⟩, (Finset.mem_filter.1 hi).2⟩
  have hkey : ∀ i ∈ EnglishEfficiency.leavers s σ, τ i = t ∧ nextExit s σ = t := by
    intro i hi
    obtain ⟨h1, h2⟩ := hlv i hi
    rcases (hmin i h1).eq_or_lt with h | h
    · exact ⟨h.symm, by rw [← h2, (hplan i h1).1 h.symm]⟩
    · have := (hplan i h1).2 h
      linarith
  obtain ⟨i₁, hi₁⟩ := leavers_nonempty s (σ := σ) (Finset.card_pos.1 (by omega))
  have ht := (hkey i₁ hi₁).2
  refine ⟨fun i hi => ht ▸ hmin i hi, fun i => ⟨fun hi => ⟨(hlv i hi).1, ?_⟩, fun hi => ?_⟩⟩
  · rw [(hkey i hi).1, ht]
  · refine Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi.1).1, ?_⟩
    rw [(hplan i hi.1).1 (hi.2.trans ht), ht]

/-- With regular plans every stage is regular until a bidder in `J` leaves. -/
theorem RegularPlans.stage (hs : RegularPlans J τ s) (hτ : ∀ i, 0 ≤ τ i) (hJ : J.card ≤ 1)
    (n : ℕ) : RegularState J τ (clockStage s n) ∨ ¬ J ⊆ (clockStage s n).active := by
  induction n with
  | zero =>
    refine Or.inl ⟨Finset.subset_univ J, fun k hk => absurd (Finset.mem_univ k) hk,
      fun _ _ => rfl, fun k hk => absurd (Finset.mem_univ k) hk, fun i _ => hτ i,
      fun k hk => absurd (Finset.mem_univ k) hk, Or.inl ⟨rfl, rfl⟩⟩
  | succ n ih =>
    rcases ih with hσ | hn
    · rw [clockStage_succ]
      set σ := clockStage s n with hσdef
      by_cases ho : IsOver s σ
      · rw [clockStep_over ho]; exact Or.inl hσ
      · have hc : 2 ≤ σ.active.card := by
          by_contra h
          exact ho (Or.inl (by omega))
        rw [clockStep_not_over ho]
        by_cases hstay : ∀ i ∈ EnglishEfficiency.leavers s σ, i ∉ J
        · left
          obtain ⟨hmin, hiff⟩ := hs.leavers hσ hc hJ hstay
          have hout : ∀ k, k ∉ σ.active \ EnglishEfficiency.leavers s σ →
              k ∉ σ.active ∨ k ∈ EnglishEfficiency.leavers s σ := by
            intro k hk
            by_contra h
            rw [not_or, not_not] at h
            exact hk (Finset.mem_sdiff.2 h)
          have hτle : ∀ k, k ∉ σ.active \ EnglishEfficiency.leavers s σ → τ k ≤ nextExit s σ := by
            intro k hk
            rcases hout k hk with h | h
            · exact (hσ.le_clock k h).trans (clock_le_nextExit s σ)
            · exact ((hiff k).1 h).2.le
          have hin : ∀ i ∈ (σ.active \ EnglishEfficiency.leavers s σ) \ J, nextExit s σ < τ i := by
            intro i hi
            obtain ⟨hi1, hiJ⟩ := Finset.mem_sdiff.1 hi
            obtain ⟨hiA, hil⟩ := Finset.mem_sdiff.1 hi1
            have hiAJ := Finset.mem_sdiff.2 ⟨hiA, hiJ⟩
            exact lt_of_le_of_ne (hmin i hiAJ) fun h => hil ((hiff i).2 ⟨hiAJ, h.symm⟩)
          refine ⟨fun i hi => Finset.mem_sdiff.2 ⟨hσ.subset hi, fun h => hstay i h hi⟩, ?_, ?_, ?_,
            fun i hi => (hin i hi).le, hτle, ?_⟩
          · intro k hk
            by_cases hkl : k ∈ EnglishEfficiency.leavers s σ
            · simp only [hkl, ↓reduceIte]; exact ((hiff k).1 hkl).2.symm
            · simp only [hkl, ↓reduceIte]
              exact hσ.exits_out k ((hout k hk).resolve_right hkl)
          · intro k hk
            obtain ⟨hkA, hkl⟩ := Finset.mem_sdiff.1 hk
            simp only [hkl, ↓reduceIte]
            exact hσ.exits_in k hkA
          · exact fun k hk i hi => (hτle k hk).trans_lt (hin i hi)
          · right
            obtain ⟨k, hk⟩ := leavers_nonempty s (σ := σ) (Finset.card_pos.1 (by omega))
            exact ⟨k, fun h => (Finset.mem_sdiff.1 h).2 hk, ((hiff k).1 hk).2.symm⟩
        · right
          push Not at hstay
          obtain ⟨i, hi, hiJ⟩ := hstay
          exact fun h => (Finset.mem_sdiff.1 (h hiJ)).2 hi
    · exact Or.inr fun h => hn (h.trans (clockStage_antitone s n.le_succ))

/-- **Outcome with regular plans for all bidders**: the bidders with the highest exit price win, and
the price does not exceed it. -/
theorem RegularPlans.winners (hs : RegularPlans ∅ τ s) (hτ : ∀ i, 0 ≤ τ i) {i : ι}
    (hi : i ∈ EnglishEfficiency.winners s) : (∀ k, τ k ≤ τ i) ∧ salePrice s ≤ τ i := by
  have hσ : RegularState ∅ τ (clockFinal s) :=
    (hs.stage hτ (by simp) (Fintype.card ι)).resolve_right fun h => h (Finset.empty_subset _)
  have hi' : i ∈ (clockFinal s).active \ ∅ :=
    Finset.mem_sdiff.2 ⟨hi, Finset.notMem_empty i⟩
  by_cases hc : (clockFinal s).active.card ≤ 1
  · refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k ∈ (clockFinal s).active
      · rw [Finset.card_le_one.1 hc k hk i hi]
      · exact (hσ.order k hk i hi').le
    · simp only [salePrice, hc, ↓reduceIte]
      exact hσ.clock_le i hi'
  · have ho := (clockFinal_over s).resolve_left hc
    obtain ⟨-, hiff⟩ := hs.leavers hσ (by omega) (by simp) fun i _ => Finset.notMem_empty i
    have hall : ∀ k ∈ (clockFinal s).active, τ k = nextExit s (clockFinal s) := fun k hk =>
      ((hiff k).1 (ho.symm ▸ hk)).2
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k ∈ (clockFinal s).active
      · rw [hall k hk, hall i hi]
      · exact (hσ.order k hk i hi').le
    · simp only [salePrice, hc, ↓reduceIte]
      exact (hall i hi).ge

/-- With regular plans for all bidders, all those with the highest exit price win. -/
theorem RegularPlans.mem_winners (hs : RegularPlans ∅ τ s) (hτ : ∀ i, 0 ≤ τ i) {i : ι}
    (hi : ∀ k, τ k ≤ τ i) : i ∈ EnglishEfficiency.winners s := by
  have : Nonempty ι := ⟨i⟩
  have hσ : RegularState ∅ τ (clockFinal s) :=
    (hs.stage hτ (by simp) (Fintype.card ι)).resolve_right fun h => h (Finset.empty_subset _)
  by_contra hne
  obtain ⟨k, hk⟩ := winners_nonempty s
  exact absurd (hσ.order i hne k (Finset.mem_sdiff.2 ⟨hk, Finset.notMem_empty k⟩)) (not_lt.2 (hi k))

/-- **The price paid by a deviating bidder**: if the plans of all others are regular and `j` wins,
whatever his plan, the price is the highest of the others' exit prices. -/
theorem RegularPlans.price {j : ι} (hs : RegularPlans {j} τ s) (hτ : ∀ i, 0 ≤ τ i)
    (h2 : 1 < Fintype.card ι) (hj : j ∈ EnglishEfficiency.winners s) :
    (∀ k, k ≠ j → τ k ≤ salePrice s) ∧ ∃ k, k ≠ j ∧ salePrice s = τ k := by
  have hσ : RegularState {j} τ (clockFinal s) :=
    (hs.stage hτ (by simp) (Fintype.card ι)).resolve_right fun h =>
      h (Finset.singleton_subset_iff.2 hj)
  by_cases hc : (clockFinal s).active.card ≤ 1
  · have hout : ∀ k, k ≠ j → k ∉ (clockFinal s).active := fun k hk h =>
      hk (Finset.card_le_one.1 hc k h j hj)
    simp only [salePrice, hc, ↓reduceIte]
    refine ⟨fun k hk => hσ.le_clock k (hout k hk), ?_⟩
    rcases hσ.clock_eq with h | ⟨k, hk, h⟩
    · rw [h.1, Finset.card_univ] at hc; omega
    · exact ⟨k, fun h' => hk (h' ▸ hj), h⟩
  · have ho := (clockFinal_over s).resolve_left hc
    obtain ⟨t, ⟨i₀, hi₀, ht⟩, hmin, hle, hplan⟩ := hs.round hσ (by omega) (by simp)
    have hall : ∀ i ∈ (clockFinal s).active, plannedExit s (clockFinal s) i =
        nextExit s (clockFinal s) := fun i hi =>
      (Finset.mem_filter.1 (show i ∈ EnglishEfficiency.leavers s (clockFinal s) from
        ho.symm ▸ hi)).2
    have hnt : nextExit s (clockFinal s) = t := by
      rw [← hall i₀ (Finset.mem_sdiff.1 hi₀).1, (hplan i₀ hi₀).1 ht.symm]
    simp only [salePrice, hc, ↓reduceIte]
    rw [hnt]
    refine ⟨fun k hk => ?_, i₀, fun h => (Finset.mem_sdiff.1 hi₀).2 (by simp [h]), ht⟩
    by_cases hkA : k ∈ (clockFinal s).active
    · by_contra hlt
      have := (hplan k (Finset.mem_sdiff.2 ⟨hkA, by simpa using hk⟩)).2 (not_le.1 hlt)
      rw [hall k hkA, hnt] at this
      exact lt_irrefl _ this
    · exact ht ▸ (hσ.order k hkA i₀ hi₀).le

/-- **A bidder who always stays longer than the next exit wins alone.** -/
theorem RegularPlans.wins {j : ι} (hs : RegularPlans {j} τ s) (hτ : ∀ i, 0 ≤ τ i)
    (hj : ∀ (A : Finset ι) (q : ι → ℝ), 2 ≤ A.card → j ∈ A → (∀ k, k ∉ A → q k = τ k) →
      (∀ k ∈ A, q k = 0) → (∀ k, k ∉ A → ∀ i ∈ A \ {j}, τ k < τ i) →
      ∀ t, (∀ i ∈ A \ {j}, t ≤ τ i) → (∃ i ∈ A \ {j}, t = τ i) → t < s j A q) :
    EnglishEfficiency.winners s = {j} := by
  rw [claim_9_6_efficient_iff]
  have key : ∀ n, RegularState {j} τ (clockStage s n) →
      2 ≤ (clockStage s n).active.card → j ∉ EnglishEfficiency.leavers s (clockStage s n) := by
    intro n hσ hc hmem
    obtain ⟨t, ht, hmin, hle, -⟩ := hs.round hσ hc (by simp)
    have h1 := hj _ _ hc (Finset.singleton_subset_iff.1 hσ.subset) hσ.exits_out hσ.exits_in
      hσ.order t hmin ht
    have h2 := (Finset.mem_filter.1 hmem).2
    have h3 : t < plannedExit s (clockStage s n) j := h1.trans_le (le_max_left _ _)
    linarith
  have hreg : ∀ n, RegularState {j} τ (clockStage s n) := by
    intro n
    induction n with
    | zero => exact (hs.stage hτ (by simp) 0).resolve_right fun h => h (Finset.subset_univ _)
    | succ n ih =>
      refine (hs.stage hτ (by simp) (n + 1)).resolve_right fun h => h ?_
      rw [Finset.singleton_subset_iff, clockStage_succ]
      have hjA := Finset.singleton_subset_iff.1 ih.subset
      by_cases ho : IsOver s (clockStage s n)
      · rw [clockStep_over ho]; exact hjA
      · rw [clockStep_not_over ho]
        refine Finset.mem_sdiff.2 ⟨hjA, key n ih ?_⟩
        by_contra h
        exact ho (Or.inl (by omega))
  exact fun n => key n (hreg n)

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The second-price auction with interdependent values

Krishna, *Auction Theory*, pp. 133, 136 and 143.

Each bidder submits a bid that depends on his own signal only. The highest bidder wins, with ties
broken uniformly at random, and pays the highest bid of the others. With two bidders the English
auction and the second-price auction are strategically equivalent (`twoBidder_payoff`,
`twoBidder_equilibrium`, `twoBidder_efficient`): the plan of a bidder is used only while both are
active, so it reduces to one number.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The highest bidders. -/
noncomputable def highBidders (b : ι → ℝ) : Finset ι := Finset.univ.filter fun i => ∀ k, b k ≤ b i

/-- The highest bid of the others (`0` if there are none). -/
noncomputable def rivalBid (b : ι → ℝ) (i : ι) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then (Finset.univ.erase i).sup' h b else 0

/-- The payoff of bidder `i` in the second-price auction at the signals `x` with bids `b`. -/
noncomputable def secondPricePayoff (V : Valuations ι) (x : ι → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ highBidders b then (V.v i x - rivalBid b i) / ((highBidders b).card : ℝ) else 0

/-- **Ex post equilibrium of the second-price auction**: at every signal profile no bidder gains by
another nonnegative bid. The bidding strategy `B i` maps signals to bids. -/
def IsSecondPriceEquilibrium (V : Valuations ι) (B : ι → ℝ → ℝ) : Prop :=
  ∀ x ∈ V.box, ∀ i, ∀ d : ℝ, 0 ≤ d →
    secondPricePayoff V x (Function.update (fun k => B k (x k)) i d) i ≤
      secondPricePayoff V x (fun k => B k (x k)) i

/-- **Efficiency of the second-price auction**: the object always goes to a bidder with a maximal
value. -/
def IsSecondPriceEfficient (V : Valuations ι) (B : ι → ℝ → ℝ) : Prop :=
  ∀ x ∈ V.box, ∀ i ∈ highBidders (fun k => B k (x k)), IsMaximal V.v x i

omit [DecidableEq ι] in
/-- Membership in the set of highest bidders. -/
theorem mem_highBidders {b : ι → ℝ} {i : ι} : i ∈ highBidders b ↔ ∀ k, b k ≤ b i := by
  simp [highBidders]

/-- With two bidders, each has one rival. -/
theorem rivalBid_two (h2 : Fintype.card ι = 2) (b : ι → ℝ) {i j : ι} (hij : j ≠ i) :
    rivalBid b i = b j := by
  have h : Finset.univ.erase i = {j} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2
      (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩)) ?_).symm
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, h2, Finset.card_singleton]
  have hne : (Finset.univ.erase i).Nonempty := by rw [h]; exact Finset.singleton_nonempty j
  simp only [rivalBid, hne, ↓reduceDIte]
  simp [h]

/-- The bid that corresponds to a plan when there are two bidders: the exit price while both are
active. -/
def planBid (s : ι → ExitPlan ι) (i : ι) : ℝ := max (s i Finset.univ 0) 0

/-- **Outcomes coincide with two bidders** (Krishna, pp. 133, 136): the winners of the English
auction are the highest bidders, and a winner pays the bid of the other. -/
theorem twoBidder_outcome (h2 : Fintype.card ι = 2) (s : ι → ExitPlan ι) :
    winners s = highBidders (planBid s) ∧
      ∀ i ∈ winners s, salePrice s = rivalBid (planBid s) i := by
  have hpl : ∀ i, plannedExit s (clockStage s 0) i = planBid s i := fun i => rfl
  have hact : (clockStage s 0).active = Finset.univ := rfl
  have hcard : (clockStage s 0).active.card = 2 := by rw [hact, Finset.card_univ, h2]
  have hle : ∀ i, nextExit s (clockStage s 0) ≤ planBid s i := fun i =>
    nextExit_le s (Finset.mem_univ i)
  have hlv : ∀ i, i ∈ leavers s (clockStage s 0) ↔ planBid s i = nextExit s (clockStage s 0) := by
    intro i
    rw [leavers, Finset.mem_filter, hpl]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have hother : ∀ i : ι, ∃ j, j ≠ i := fun i =>
    Fintype.exists_ne_of_one_lt_card (by omega) i
  by_cases ho : IsOver s (clockStage s 0)
  · have hall : ∀ i, planBid s i = nextExit s (clockStage s 0) := fun i =>
      (hlv i).1 (by rw [ho.resolve_left (by omega)]; exact Finset.mem_univ i)
    have hfin : clockFinal s = clockStage s 0 := clockStage_eq_of_over (Nat.zero_le _) ho
    constructor
    · rw [winners, hfin, hact]
      ext i
      simp only [Finset.mem_univ, mem_highBidders, true_iff]
      exact fun k => by rw [hall k, hall i]
    · intro i _
      obtain ⟨j, hj⟩ := hother i
      rw [rivalBid_two h2 _ hj, hall j]
      simp only [salePrice, hfin, hcard]
      norm_num
  · -- one bidder leaves first, and the other wins
    obtain ⟨k, hk⟩ := leavers_nonempty s (σ := clockStage s 0) (Finset.card_pos.1 (by omega))
    obtain ⟨l, hl⟩ : ∃ l, l ∉ leavers s (clockStage s 0) := by
      by_contra h
      push Not at h
      exact ho (Or.inr (Finset.Subset.antisymm (leavers_subset s _) fun i _ => h i))
    have hkl : k ≠ l := fun h => hl (h ▸ hk)
    have huniv : ∀ i, i = k ∨ i = l := by
      intro i
      by_contra h
      rw [not_or] at h
      have h3 : ({i, k, l} : Finset ι).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hkl]
      have := Finset.card_le_univ ({i, k, l} : Finset ι)
      omega
    have hs1 : clockStage s 1 = ⟨(clockStage s 0).active \ leavers s (clockStage s 0),
        fun i => if i ∈ leavers s (clockStage s 0) then nextExit s (clockStage s 0) else
          (clockStage s 0).exits i, nextExit s (clockStage s 0)⟩ := by
      rw [clockStage_succ, clockStep_not_over ho]
    have hact1 : (clockStage s 1).active = {l} := by
      rw [hs1]
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        exact (huniv i).resolve_left fun h' => h (h' ▸ hk)
      · rintro rfl
        exact ⟨Finset.mem_univ _, hl⟩
    have ho1 : IsOver s (clockStage s 1) := Or.inl (by rw [hact1, Finset.card_singleton])
    have hfin : clockFinal s = clockStage s 1 := clockStage_eq_of_over (by omega) ho1
    have hw : winners s = {l} := by rw [winners, hfin, hact1]
    have hbk := (hlv k).1 hk
    have hlt : planBid s k < planBid s l := by
      rw [hbk]
      exact lt_of_le_of_ne (hle l) fun h => hl ((hlv l).2 h.symm)
    constructor
    · rw [hw]
      ext i
      rw [Finset.mem_singleton, mem_highBidders]
      constructor
      · rintro rfl m
        rcases huniv m with rfl | rfl
        · exact hlt.le
        · exact le_rfl
      · intro h
        exact (huniv i).resolve_left fun h' => absurd (h l) (not_le.2 (h' ▸ hlt))
    · intro i hi
      rw [hw, Finset.mem_singleton] at hi
      rw [hi, rivalBid_two h2 _ hkl, hbk]
      simp only [salePrice, hfin, hact1, Finset.card_singleton, le_refl, ↓reduceIte]
      rw [hs1]

/-- **Strategic equivalence with two bidders: payoffs** (Krishna, pp. 133, 136). -/
theorem twoBidder_payoff (h2 : Fintype.card ι = 2) (V : Valuations ι) (x : ι → ℝ)
    (s : ι → ExitPlan ι) (i : ι) :
    englishPayoff V x s i = secondPricePayoff V x (planBid s) i := by
  obtain ⟨h, h'⟩ := twoBidder_outcome h2 s
  rw [englishPayoff, secondPricePayoff, ← h]
  by_cases hi : i ∈ winners s
  · simp only [hi, ↓reduceIte, h' i hi]
  · simp only [hi, ↓reduceIte]

/-- **Strategic equivalence with two bidders: equilibria** (Krishna, pp. 133, 136). A strategy
profile is an ex post equilibrium of the English auction if and only if the corresponding bids are
one in the second-price auction. -/
theorem twoBidder_equilibrium (h2 : Fintype.card ι = 2) (V : Valuations ι)
    (β : ι → ℝ → ExitPlan ι) : IsExPostEquilibrium V β ↔
      IsSecondPriceEquilibrium V fun i t => max (β i t Finset.univ 0) 0 := by
  have hupd : ∀ (s : ι → ExitPlan ι) (i : ι) (d : ExitPlan ι),
      planBid (Function.update s i d) =
        Function.update (planBid s) i (max (d Finset.univ 0) 0) := by
    intro s i d
    funext k
    by_cases hk : k = i
    · subst hk; simp [planBid]
    · simp [planBid, hk]
  constructor
  · intro h x hx i d hd
    have := h x hx i fun _ _ => d
    rw [twoBidder_payoff h2, twoBidder_payoff h2, hupd, max_eq_left hd] at this
    exact this
  · intro h x hx i d
    rw [twoBidder_payoff h2, twoBidder_payoff h2, hupd]
    exact h x hx i _ (le_max_right _ _)

/-- **Strategic equivalence with two bidders: efficiency** (Krishna, pp. 133, 136). -/
theorem twoBidder_efficient (h2 : Fintype.card ι = 2) (V : Valuations ι)
    (β : ι → ℝ → ExitPlan ι) : IsEfficient V β ↔
      IsSecondPriceEfficient V fun i t => max (β i t Finset.univ 0) 0 := by
  refine forall₂_congr fun x _ => ?_
  rw [(twoBidder_outcome h2 (plansAt β x)).1]
  rfl

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bidders who know their values

Krishna, *Auction Theory*, p. 129 (private values) and Example 9.3, p. 142.

* `stay_until_value_optimal`: in the English auction, a bidder who knows his value `a` cannot do
  better than to stay until the price reaches `a`, whatever plans the others follow.
* `claim_9_private_english`, `claim_9_private_second_price`: with private values, dropping out at
  (or bidding) one's value is an efficient ex post equilibrium of the English and of the
  second-price auction.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The price, read off at any stage at which the auction is over. -/
theorem salePrice_eq_of_over {s : ι → ExitPlan ι} {n : ℕ} (ho : IsOver s (clockStage s n)) :
    salePrice s = if (clockStage s n).active.card ≤ 1 then (clockStage s n).clock else
      nextExit s (clockStage s n) := by
  have h : clockFinal s = clockStage s n := by
    rcases le_total n (Fintype.card ι) with h | h
    · exact clockStage_eq_of_over h ho
    · exact (clockStage_eq_of_over h (clockFinal_over s)).symm
  rw [salePrice, h]

/-- The current price never falls. -/
theorem clockStage_clock_mono (s : ι → ExitPlan ι) {m n : ℕ} (h : m ≤ n) :
    (clockStage s m).clock ≤ (clockStage s n).clock := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    rw [clockStage_succ]
    by_cases ho : IsOver s (clockStage s n)
    · rw [clockStep_over ho]
    · rw [clockStep_not_over ho]; exact clock_le_nextExit s _

/-- The final price is at least the current price at every stage. -/
theorem clock_le_salePrice (s : ι → ExitPlan ι) (n : ℕ) : (clockStage s n).clock ≤ salePrice s := by
  have h : (clockStage s n).clock ≤ (clockFinal s).clock := by
    rcases le_total n (Fintype.card ι) with h | h
    · exact clockStage_clock_mono s h
    · rw [clockStage_eq_of_over h (clockFinal_over s)]; rfl
  refine h.trans ?_
  by_cases hc : (clockFinal s).active.card ≤ 1
  · simp only [salePrice, hc, ↓reduceIte, le_refl]
  · simp only [salePrice, hc, ↓reduceIte]; exact clock_le_nextExit s _

/-- A bidder who stays until the price reaches `a ≥ 0` never pays more than `a`. -/
theorem salePrice_le_of_stay {s : ι → ExitPlan ι} {k : ι} {a : ℝ} (ha : 0 ≤ a)
    (hk : s k = fun _ _ => a) (hw : k ∈ winners s) : salePrice s ≤ a := by
  have hcl : ∀ n, k ∈ (clockStage s n).active → (clockStage s n).clock ≤ a := by
    intro n
    induction n with
    | zero => exact fun _ => ha
    | succ n ih =>
      intro h
      have h1 := clockStage_antitone s n.le_succ h
      rw [clockStage_succ]
      by_cases ho : IsOver s (clockStage s n)
      · rw [clockStep_over ho]; exact ih h1
      · rw [clockStep_not_over ho]
        refine (nextExit_le s h1).trans ?_
        rw [plannedExit, hk]
        exact max_le le_rfl (ih h1)
  have h1 := hcl (Fintype.card ι) hw
  by_cases hc : (clockFinal s).active.card ≤ 1
  · simp only [salePrice, hc, ↓reduceIte]; exact h1
  · simp only [salePrice, hc, ↓reduceIte]
    refine (nextExit_le s hw).trans ?_
    rw [plannedExit, hk]
    exact max_le le_rfl h1

/-- **Staying until one's value is optimal.** If the value of bidder `k` at the signals `x` is `a`,
then dropping out when the price reaches `a`, whatever has happened, is at least as good for him as
any other plan `d`, against all plans of the others. -/
theorem stay_until_value_optimal (V : Valuations ι) {x : ι → ℝ} {s : ι → ExitPlan ι} {k : ι} {a : ℝ}
    (ha : 0 ≤ a) (hv : V.v k x = a) (hk : s k = fun _ _ => a) (d : ExitPlan ι) :
    englishPayoff V x (Function.update s k d) k ≤ englishPayoff V x s k := by
  classical
  have h0 : 0 ≤ englishPayoff V x s k := by
    by_cases hw : k ∈ winners s
    · simp only [englishPayoff, hw, ↓reduceIte]
      exact div_nonneg (by linarith [salePrice_le_of_stay ha hk hw]) (Nat.cast_nonneg _)
    · simp only [englishPayoff, hw, ↓reduceIte, le_refl]
  set s' := Function.update s k d with hs'
  by_cases hw : k ∈ winners s'
  swap
  · refine le_trans (le_of_eq ?_) h0
    simp only [englishPayoff, hw, ↓reduceIte]
  by_cases hp : a ≤ salePrice s'
  · refine le_trans ?_ h0
    simp only [englishPayoff, hw, ↓reduceIte]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [not_le] at hp
  have hact : ∀ n, k ∈ (clockStage s' n).active := by
    intro n
    rcases le_total n (Fintype.card ι) with h | h
    · exact clockStage_antitone s' h hw
    · rw [clockStage_eq_of_over h (clockFinal_over s')]; exact hw
  have hplan : ∀ σ, ∀ i, i ≠ k → plannedExit s σ i = plannedExit s' σ i := by
    intro σ i hi
    rw [plannedExit, plannedExit, hs', Function.update_of_ne hi]
  have hplank : ∀ σ, a ≤ plannedExit s σ k := by
    intro σ
    rw [plannedExit, hk]
    exact le_max_left _ _
  -- as long as the next exit price is below `a`, the two plans make no difference
  have hstage : ∀ n, (∀ m < n, ¬ IsOver s' (clockStage s' m)) →
      clockStage s n = clockStage s' n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hno
      have heq := ih fun m hm => hno m (hm.trans n.lt_succ_self)
      have ho := hno n n.lt_succ_self
      set σ := clockStage s' n with hσ
      have hlt : nextExit s' σ < a := by
        have := clock_le_salePrice s' (n + 1)
        rw [clockStage_succ, clockStep_not_over ho] at this
        exact lt_of_le_of_lt this hp
      have hkl : k ∉ leavers s' σ := fun h => notMem_winners h ho hw
      obtain ⟨i, hi⟩ := leavers_nonempty s' (σ := σ) ⟨k, hact n⟩
      have hik : i ≠ k := fun h => hkl (h ▸ hi)
      have hi' := Finset.mem_filter.1 hi
      have hnext : nextExit s σ = nextExit s' σ := by
        refine le_antisymm ?_ ?_
        · rw [← hi'.2, ← hplan σ i hik]; exact nextExit_le s hi'.1
        · obtain ⟨j, hj⟩ := leavers_nonempty s (σ := σ) ⟨k, hact n⟩
          rw [← (Finset.mem_filter.1 hj).2]
          by_cases hjk : j = k
          · rw [hjk]; exact hlt.le.trans (hplank σ)
          · rw [hplan σ j hjk]; exact nextExit_le s' (Finset.mem_filter.1 hj).1
      have hleave : leavers s σ = leavers s' σ := by
        ext j
        rw [leavers, leavers, Finset.mem_filter, Finset.mem_filter, hnext]
        by_cases hjk : j = k
        · subst hjk
          refine ⟨fun h => absurd h.2 (ne_of_gt (hlt.trans_le (hplank σ))), fun h => ?_⟩
          exact absurd (Finset.mem_filter.2 h) hkl
        · rw [hplan σ j hjk]
      have ho' : ¬ IsOver s σ := by rw [IsOver, hleave]; exact ho
      rw [clockStage_succ, clockStage_succ, heq, clockStep_not_over ho', clockStep_not_over ho,
        hleave, hnext]
  -- the first stage at which the auction with the plan `d` is over
  have hex : ∃ n, IsOver s' (clockStage s' n) := ⟨_, clockFinal_over s'⟩
  set N := Nat.find hex with hN
  have hoN : IsOver s' (clockStage s' N) := Nat.find_spec hex
  have heq := hstage N fun m hm => Nat.find_min hex hm
  have hw' := winners_eq_of_over hoN
  have hp' := salePrice_eq_of_over hoN
  set σ := clockStage s' N with hσ
  by_cases hc : σ.active.card ≤ 1
  · have ho : IsOver s (clockStage s N) := by rw [heq]; exact Or.inl hc
    have h1 := winners_eq_of_over ho
    have h2 := salePrice_eq_of_over ho
    rw [heq] at h1 h2
    simp only [hc, ↓reduceIte] at h2 hp'
    rw [englishPayoff, englishPayoff, h1, h2, hw', hp']
  · have hall := hoN.resolve_left hc
    simp only [hc, ↓reduceIte] at hp'
    have hpl : ∀ i ∈ σ.active, plannedExit s' σ i = salePrice s' := fun i hi => by
      rw [hp']
      exact (Finset.mem_filter.1 (show i ∈ leavers s' σ from hall.symm ▸ hi)).2
    obtain ⟨i, hi, hik⟩ : ∃ i ∈ σ.active, i ≠ k :=
      Finset.exists_mem_ne (by omega) k
    have hnext : nextExit s σ = salePrice s' := by
      refine le_antisymm ?_ ?_
      · rw [← hpl i hi, ← hplan σ i hik]; exact nextExit_le s hi
      · obtain ⟨j, hj⟩ := leavers_nonempty s (σ := σ) ⟨k, hact N⟩
        rw [← (Finset.mem_filter.1 hj).2]
        by_cases hjk : j = k
        · rw [hjk]; exact hp.le.trans (hplank σ)
        · rw [hplan σ j hjk, hpl j (Finset.mem_filter.1 hj).1]
    have hleave : leavers s σ = σ.active.erase k := by
      ext j
      rw [leavers, Finset.mem_filter, hnext, Finset.mem_erase]
      by_cases hjk : j = k
      · subst hjk
        exact ⟨fun h => absurd h.2 (ne_of_gt (hp.trans_le (hplank σ))), fun h => absurd rfl h.1⟩
      · exact ⟨fun h => ⟨hjk, h.1⟩, fun h => ⟨h.2, by rw [hplan σ j hjk, hpl j h.2]⟩⟩
    have ho : ¬ IsOver s σ := by
      rintro (h | h)
      · exact hc h
      · have : k ∈ σ.active.erase k := by rw [← hleave, h]; exact hact N
        exact Finset.notMem_erase k _ this
    have hstep : clockStage s (N + 1) = clockStep s σ := by rw [clockStage_succ, heq]
    rw [clockStep_not_over ho] at hstep
    have hact1 : (clockStage s (N + 1)).active = {k} := by
      rw [hstep]
      ext j
      simp only [Finset.mem_sdiff, hleave, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, h⟩
        by_contra hjk
        exact h ⟨hjk, hj⟩
      · rintro rfl
        exact ⟨hact N, fun h => h.1 rfl⟩
    have ho1 : IsOver s (clockStage s (N + 1)) :=
      Or.inl (by rw [hact1, Finset.card_singleton])
    have h1 : winners s = {k} := by rw [winners_eq_of_over ho1, hact1]
    have h2 : salePrice s = salePrice s' := by
      rw [salePrice_eq_of_over ho1, hact1, Finset.card_singleton]
      simp only [le_refl, ↓reduceIte]
      rw [hstep, hnext]
    have hk1 : k ∈ winners s := by rw [h1]; exact Finset.mem_singleton_self k
    simp only [englishPayoff, hw, hk1, ↓reduceIte]
    rw [h2, h1, Finset.card_singleton, Nat.cast_one, div_one, hv]
    refine div_le_self (sub_nonneg.2 hp.le) ?_
    exact_mod_cast Finset.card_pos.2 ⟨k, hw⟩

omit [Fintype ι] in
/-- Constant plans are regular, with the constants as exit prices. -/
theorem regularPlans_const {J : Finset ι} {τ : ι → ℝ} {s : ι → ExitPlan ι}
    (hs : ∀ i, i ∉ J → s i = fun _ _ => τ i) : RegularPlans J τ s := by
  intro A q _ _ _ _ _ t _ _ i hi
  rw [hs i (Finset.mem_sdiff.1 hi).2]
  exact ⟨id, id⟩

/-- **Private values: the English auction** (Krishna, p. 129). If `v_i(x) = u_i(x_i)`, dropping out
when the price reaches one's value is an ex post equilibrium, and it is efficient. -/
theorem claim_9_private_english (V : Valuations ι) {u : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) :
    IsExPostEquilibrium V (fun i t _ _ => u i t) ∧ IsEfficient V (fun i t _ _ => u i t) := by
  constructor
  · intro x hx i d
    exact stay_until_value_optimal V (a := u i (x i)) (hv i x hx ▸ V.v_nonneg i hx) (hv i x hx)
      rfl d
  · intro x hx i hi k
    have hreg : RegularPlans ∅ (fun i => u i (x i)) (plansAt (fun i t _ _ => u i t) x) :=
      regularPlans_const fun i _ => rfl
    rw [hv k x hx, hv i x hx]
    exact (hreg.winners (fun i => hv i x hx ▸ V.v_nonneg i hx) hi).1 k

/-- A bidder's rival bid does not depend on his own bid. -/
theorem rivalBid_update (b : ι → ℝ) (i : ι) (d : ℝ) :
    rivalBid (Function.update b i d) i = rivalBid b i := by
  by_cases h : (Finset.univ.erase i).Nonempty
  · simp only [rivalBid, h, ↓reduceDIte]
    exact Finset.sup'_congr h rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  · simp only [rivalBid, h, ↓reduceDIte]

/-- Bids below the rival bid do not win. -/
theorem rivalBid_le_of_mem {b : ι → ℝ} (hb : ∀ k, 0 ≤ b k) {i : ι} (hi : i ∈ highBidders b) :
    rivalBid b i ≤ b i := by
  by_cases h : (Finset.univ.erase i).Nonempty
  · simp only [rivalBid, h, ↓reduceDIte]
    exact Finset.sup'_le h _ fun k _ => mem_highBidders.1 hi k
  · simp only [rivalBid, h, ↓reduceDIte]; exact hb i

/-- A bid above the rival bid wins alone. -/
theorem highBidders_eq_singleton {b : ι → ℝ} {i : ι} (h : rivalBid b i < b i) :
    highBidders b = {i} := by
  have hlt : ∀ k, k ≠ i → b k < b i := by
    intro k hk
    have hk' : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
    have hne : (Finset.univ.erase i).Nonempty := ⟨k, hk'⟩
    refine lt_of_le_of_lt ?_ h
    simp only [rivalBid, hne, ↓reduceDIte]
    exact Finset.le_sup' b hk'
  ext k
  rw [mem_highBidders, Finset.mem_singleton]
  constructor
  · intro hk
    by_contra hki
    exact absurd (hk i) (not_le.2 (hlt k hki))
  · rintro rfl j
    by_cases hj : j = k
    · rw [hj]
    · exact (hlt j hj).le

/-- **Private values: the second-price auction** (Krishna, p. 129). Bidding one's value is an ex
post equilibrium, and it is efficient. -/
theorem claim_9_private_second_price (V : Valuations ι) {u : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) :
    IsSecondPriceEquilibrium V u ∧ IsSecondPriceEfficient V u := by
  constructor
  · intro x hx i d hd
    set b : ι → ℝ := fun k => u k (x k) with hb
    have hb0 : ∀ k, 0 ≤ b k := fun k => (V.v_nonneg k hx).trans_eq (hv k x hx)
    have hvi : V.v i x = b i := hv i x hx
    have h0 : 0 ≤ secondPricePayoff V x b i := by
      by_cases hi : i ∈ highBidders b
      · simp only [secondPricePayoff, hi, ↓reduceIte]
        exact div_nonneg (by linarith [rivalBid_le_of_mem hb0 hi]) (Nat.cast_nonneg _)
      · simp only [secondPricePayoff, hi, ↓reduceIte, le_refl]
    by_cases hi : i ∈ highBidders (Function.update b i d)
    · by_cases hr : rivalBid b i < b i
      · have h1 := highBidders_eq_singleton hr
        have h2 : i ∈ highBidders b := by rw [h1]; exact Finset.mem_singleton_self i
        simp only [secondPricePayoff, hi, h2, ↓reduceIte]
        rw [rivalBid_update, h1, Finset.card_singleton, Nat.cast_one, div_one]
        refine div_le_self (by linarith) ?_
        exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
      · refine le_trans ?_ h0
        simp only [secondPricePayoff, hi, ↓reduceIte]
        rw [rivalBid_update]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hr]) (Nat.cast_nonneg _)
    · refine le_trans (le_of_eq ?_) h0
      simp only [secondPricePayoff, hi, ↓reduceIte]
  · intro x hx i hi k
    rw [hv k x hx, hv i x hx]
    exact mem_highBidders.1 hi k

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficient equilibria of the English auction

Krishna, *Auction Theory*, Sections 9.2, 9.4 and 9.5, pp. 131-141.

`breakEvenStrategy V` is the profile of strategies `β_i^A` of Lemma 9.1. Given the exit prices of
the bidders outside `A`, a bidder infers their signals (`inferredCaps`), and stays until the
break-even path of the subauction reaches his own signal.

* `lemma_9_1`: this is an ex post equilibrium, against *every* plan of a deviating bidder and at
  *every* profile of signals, including those at which several bidders leave simultaneously.
* `lemma_9_3`: a profile that follows the break-even conditions in every subauction, up to the
  price at which some active bidder reaches his highest signal, is efficient.
* `proposition_9_1` and `proposition_9_2`: existence of an efficient ex post equilibrium under the
  single crossing condition for two bidders, and under the average crossing condition in general.

Lemma 9.1 is false if the functions `φ_i` are only required to satisfy the break-even conditions
up to `min_i φ_i⁻¹(ω_i)`, as in the book: see `lemma_9_1_printed_false` in the module
`BreakEvenCounterexample`. Here the conditions continue after that price for the bidders who have
not reached their highest signals.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-! ### Inference -/

/-- If two break-even paths agree up to the price `t`, so do exit prices up to `t`. -/
theorem exitTime_congr {V : Valuations ι} (H : HasBreakEvenPaths V) {c c' : ι → ℝ}
    (hc : c ∈ V.box) (hc' : c' ∈ V.box) {t : ℝ} (ht : 0 ≤ t)
    (heq : ∀ p ∈ Set.Icc 0 t, breakEvenPath V c' p = breakEvenPath V c p) {i : ι} {y : ℝ}
    (hy : y ≤ c i) (hy' : y ≤ c' i) :
    (exitTime V c i y ≤ t → exitTime V c' i y = exitTime V c i y) ∧
      (t < exitTime V c i y → t < exitTime V c' i y) := by
  constructor
  · intro h
    have h0 := exitTime_nonneg (V := V) (c := c) i y
    refine le_antisymm ?_ ?_
    · rw [exitTime_le_iff H hc' hy' h0, heq _ ⟨h0, h⟩]
      exact (exitTime_le_iff H hc hy h0).1 le_rfl
    · by_contra hlt
      rw [not_le] at hlt
      have h0' := exitTime_nonneg (V := V) (c := c') i y
      have h1 := (exitTime_le_iff H hc' hy' h0').1 le_rfl
      rw [heq _ ⟨h0', hlt.le.trans h⟩, ← exitTime_le_iff H hc hy h0'] at h1
      exact absurd h1 (not_le.2 hlt)
  · intro h
    rw [lt_exitTime_iff H hc' hy' ht, heq _ ⟨ht, le_rfl⟩, ← lt_exitTime_iff H hc hy ht]
    exact h

/-- Higher signals leave at higher prices (Krishna, p. 137: the strategies are increasing). -/
theorem exitTime_strictMono {V : Valuations ι} (H : HasBreakEvenPaths V) {c : ι → ℝ}
    (hc : c ∈ V.box) (i : ι) : StrictMonoOn (exitTime V c i) (Set.Icc 0 (c i)) := by
  intro t ht t' ht' htt
  rw [lt_exitTime_iff H hc ht'.2 (exitTime_nonneg i t), breakEvenPath_exitTime H hc ht.1 ht.2]
  exact htt

/-- **The signals of the bidders who have left can be inferred** (Krishna, p. 137). If they left at
the prices `q` according to the break-even conditions, then `q` determines their signals. -/
theorem inference_unique {V : Valuations ι} (H : HasBreakEvenPaths V) {A : Finset ι} {q : ι → ℝ}
    {c c' : ι → ℝ} (hc : c ∈ V.box) (hc' : c' ∈ V.box) (hA : ∀ i ∈ A, c i = V.ω i)
    (hA' : ∀ i ∈ A, c' i = V.ω i) (hq : ∀ k, k ∉ A → exitTime V c k (c k) = q k)
    (hq' : ∀ k, k ∉ A → exitTime V c' k (c' k) = q k) : c = c' := by
  classical
  by_contra hne
  have hD : (Finset.univ.filter fun k => c k ≠ c' k).Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image _ q hD
  have hDA : ∀ k, c k ≠ c' k → k ∉ A := fun k hk hkA => hk ((hA k hkA).trans (hA' k hkA).symm)
  have hk₀' := (Finset.mem_filter.1 hk₀).2
  have hT0 : 0 ≤ q k₀ := hq k₀ (hDA k₀ hk₀') ▸ exitTime_nonneg k₀ _
  -- both paths agree up to `q k₀` with the path on which the doubtful caps are removed
  set e : ι → ℝ := fun k => if c k = c' k then c k else V.ω k with he
  have hebox : e ∈ V.box := by
    constructor
    · intro k
      by_cases h : c k = c' k
      · simp only [he, h, ↓reduceIte]; exact hc'.1 k
      · simp only [he, h, ↓reduceIte]; exact (V.ω_pos k).le
    · intro k
      by_cases h : c k = c' k
      · simp only [he, h, ↓reduceIte]; exact hc'.2 k
      · simp only [he, h, ↓reduceIte, le_refl]
  have key : ∀ d ∈ V.box, (∀ k, k ∉ A → exitTime V d k (d k) = q k) →
      (∀ k, d k ≠ e k → c k ≠ c' k) → breakEvenPath V e (q k₀) = breakEvenPath V d (q k₀) := by
    intro d hd hdq hde
    refine breakEvenPath_agree H hd hebox (T := q k₀) (fun p hp hpT k hk => ?_) ⟨hT0, le_rfl⟩
    have hkD := hde k hk
    have h1 : breakEvenPath V d p k < d k := by
      rw [← lt_exitTime_iff H hd le_rfl hp, hdq k (hDA k hkD)]
      exact hpT.trans_le (hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hkD⟩))
    refine ⟨h1, h1.trans_le ?_⟩
    simp only [he, hkD, ↓reduceIte]
    exact hd.2 k
  have h1 := key c hc hq fun k hk h => hk (by simp only [he, h, ↓reduceIte])
  have h2 := key c' hc' hq' fun k hk h => hk (by simp only [he, h, ↓reduceIte])
  have h3 := breakEvenPath_exitTime H hc (hc.1 k₀) le_rfl
  have h4 := breakEvenPath_exitTime H hc' (hc'.1 k₀) le_rfl
  rw [hq k₀ (hDA k₀ hk₀'), ← h1, h2] at h3
  rw [hq' k₀ (hDA k₀ hk₀')] at h4
  exact hk₀' (h3.symm.trans h4)

open Classical in
/-- The caps of the subauction with active bidders `A`, inferred from the exit prices `q` of the
others: the highest signal for each `i ∈ A`, and for each `k ∉ A` the signal at which he would
leave at `q k`. (If no signals explain the prices, all caps are the highest signals.) -/
noncomputable def inferredCaps (V : Valuations ι) (A : Finset ι) (q : ι → ℝ) : ι → ℝ :=
  if h : ∃ c ∈ V.box, (∀ i ∈ A, c i = V.ω i) ∧ ∀ k, k ∉ A → exitTime V c k (c k) = q k then
    h.choose else V.ω

/-- **The strategies of Lemma 9.1** (Krishna, p. 137): `β_i^A(x_i, x_{N∖A}) = φ_i⁻¹(x_i)`, with
`x_{N∖A}` inferred from the exit prices. -/
noncomputable def breakEvenStrategy (V : Valuations ι) (i : ι) (t : ℝ) : ExitPlan ι := fun A q =>
  exitTime V (inferredCaps V A q) i t

/-- Correct inference. -/
theorem inferredCaps_eq {V : Valuations ι} (H : HasBreakEvenPaths V) {A : Finset ι} {q : ι → ℝ}
    {c : ι → ℝ} (hc : c ∈ V.box) (hA : ∀ i ∈ A, c i = V.ω i)
    (hq : ∀ k, k ∉ A → exitTime V c k (c k) = q k) : inferredCaps V A q = c := by
  have h : ∃ c ∈ V.box, (∀ i ∈ A, c i = V.ω i) ∧ ∀ k, k ∉ A → exitTime V c k (c k) = q k :=
    ⟨c, hc, hA, hq⟩
  simp only [inferredCaps, h, ↓reduceDIte]
  exact inference_unique H h.choose_spec.1 hc h.choose_spec.2.1 hA h.choose_spec.2.2 hq

/-- **(9.8)** (Krishna, pp. 138-139). In the subauction with caps `c` let bidder `j` leave at the
price `p`, revealing the signal `t ≤ c_j`. The inverse strategies of the next subauction, with
caps `c'`, agree with those of the present one at `p`, and so `φ'_i(p') ≥ φ_i(p)` for `p' ≥ p`. -/
theorem equation_9_8 [DecidableEq ι] {V : Valuations ι} (H : HasBreakEvenPaths V) {c : ι → ℝ}
    (hc : c ∈ V.box) {j : ι} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ c j) :
    breakEvenPath V (Function.update c j t) (exitTime V c j t) =
        breakEvenPath V c (exitTime V c j t) ∧
      ∀ p', exitTime V c j t ≤ p' →
        breakEvenPath V c (exitTime V c j t) ≤ breakEvenPath V (Function.update c j t) p' := by
  have h0 := exitTime_nonneg (V := V) (c := c) j t
  have hc' : Function.update c j t ∈ V.box :=
    Valuations.update_mem_Icc hc ⟨ht0, ht.trans (hc.2 j)⟩
  have h1 : breakEvenPath V (Function.update c j t) (exitTime V c j t) =
      breakEvenPath V c (exitTime V c j t) := by
    refine breakEvenPath_agree H hc hc' (T := exitTime V c j t) (fun p hp hpT i hi => ?_)
      ⟨h0, le_rfl⟩
    have hij : i = j := by
      by_contra h
      exact hi (by rw [Function.update_of_ne h])
    subst hij
    have h2 := (lt_exitTime_iff H hc ht hp).1 hpT
    exact ⟨h2.trans_le ht, by rwa [Function.update_self]⟩
  exact ⟨h1, fun p' hp' => h1 ▸ breakEvenPath_mono H hc' h0 hp'⟩

/-! ### Break-even strategies produce regular plans -/

variable [DecidableEq ι]

/-- The caps when the bidders outside `J` have the signals `x` and those in `J` stay in the auction
as if they had their highest signals. -/
def capsWith (V : Valuations ι) (J : Finset ι) (x : ι → ℝ) : ι → ℝ := fun i =>
  if i ∈ J then V.ω i else x i

/-- These caps are a signal profile. -/
theorem capsWith_mem {V : Valuations ι} (J : Finset ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    capsWith V J x ∈ V.box := by
  constructor
  · intro i
    by_cases h : i ∈ J
    · simp only [capsWith, h, ↓reduceIte]; exact (V.ω_pos i).le
    · simp only [capsWith, h, ↓reduceIte]; exact hx.1 i
  · intro i
    by_cases h : i ∈ J
    · simp only [capsWith, h, ↓reduceIte, le_refl]
    · simp only [capsWith, h, ↓reduceIte]; exact hx.2 i

/-- The caps exceed the signals. -/
theorem le_capsWith {V : Valuations ι} (J : Finset ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    x ≤ capsWith V J x := by
  intro i
  by_cases h : i ∈ J
  · simp only [capsWith, h, ↓reduceIte]; exact hx.2 i
  · simp only [capsWith, h, ↓reduceIte, le_refl]

/-- **The subauctions fit together.** Suppose the bidders outside `A ⊇ J` have left at their exit
prices on the path with caps `capsWith V J x`, before the exit prices of the bidders in `A ∖ J`, of
which the lowest is `t`. Then the path of the subauction with active bidders `A` agrees with the
former path up to `t`, and gives the same exit prices to those who have left. -/
theorem subauction_agree {V : Valuations ι} (H : HasBreakEvenPaths V) {J A : Finset ι} (hJ : J ⊆ A)
    {x : ι → ℝ} (hx : x ∈ V.box) {q : ι → ℝ} {t : ℝ}
    (hq : ∀ k, k ∉ A → q k = exitTime V (capsWith V J x) k (x k))
    (hord : ∀ k, k ∉ A → ∀ i ∈ A \ J,
      exitTime V (capsWith V J x) k (x k) < exitTime V (capsWith V J x) i (x i))
    (hmin : ∀ i ∈ A \ J, t ≤ exitTime V (capsWith V J x) i (x i))
    (hex : ∃ i ∈ A \ J, t = exitTime V (capsWith V J x) i (x i)) :
    0 ≤ t ∧ (∀ p ∈ Set.Icc 0 t, breakEvenPath V (capsWith V A x) p =
      breakEvenPath V (capsWith V J x) p) ∧ inferredCaps V A q = capsWith V A x ∧
      ∀ k, k ∉ A → exitTime V (capsWith V A x) k (x k) = q k := by
  have hcJ := capsWith_mem J hx
  have hcA := capsWith_mem A hx
  obtain ⟨i₀, hi₀, ht⟩ := hex
  have ht0 : 0 ≤ t := ht ▸ exitTime_nonneg i₀ _
  have hagree : ∀ p ∈ Set.Icc 0 t, breakEvenPath V (capsWith V A x) p =
      breakEvenPath V (capsWith V J x) p := by
    intro p hp
    refine breakEvenPath_agree H hcJ hcA (T := t) (fun r hr hrt i hi => ?_) hp
    have hiA : i ∈ A \ J := by
      rw [Finset.mem_sdiff]
      by_contra h
      by_cases hiJ : i ∈ J
      · exact hi (by simp only [capsWith, hiJ, hJ hiJ, ↓reduceIte])
      · have : i ∉ A := fun h' => h ⟨h', hiJ⟩
        exact hi (by simp only [capsWith, hiJ, this, ↓reduceIte])
    have h1 := (lt_exitTime_iff H hcJ (le_capsWith J hx i) hr).1 (hrt.trans_le (hmin i hiA))
    exact ⟨h1.trans_le (le_capsWith J hx i), h1.trans_le (le_capsWith A hx i)⟩
  have hexit : ∀ k, k ∉ A → exitTime V (capsWith V A x) k (x k) = q k := by
    intro k hk
    rw [hq k hk]
    refine (exitTime_congr H hcJ hcA ht0 hagree (le_capsWith J hx k) (le_capsWith A hx k)).1 ?_
    exact ht ▸ (hord k hk i₀ hi₀).le
  refine ⟨ht0, hagree, inferredCaps_eq H hcA (fun i hi => by simp only [capsWith, hi, ↓reduceIte])
    fun k hk => ?_, hexit⟩
  rw [show capsWith V A x k = x k by simp only [capsWith, hk, ↓reduceIte]]
  exact hexit k hk

/-- When all bidders outside `J` follow the break-even strategies, their plans are regular. Their
exit prices are those on the path with caps `capsWith V J x`. -/
theorem breakEvenStrategy_regular {V : Valuations ι} (H : HasBreakEvenPaths V) {J : Finset ι}
    {x : ι → ℝ} (hx : x ∈ V.box) {s : ι → ExitPlan ι}
    (hs : ∀ i, i ∉ J → s i = breakEvenStrategy V i (x i)) :
    RegularPlans J (fun i => exitTime V (capsWith V J x) i (x i)) s := by
  intro A q _ hJ hq _ hord t hmin hex i hi
  obtain ⟨ht0, hagree, hinf, -⟩ := subauction_agree H hJ hx hq hord hmin hex
  have h := exitTime_congr H (capsWith_mem J hx) (capsWith_mem A hx) ht0 hagree
    (le_capsWith J hx i) (le_capsWith A hx i)
  rw [hs i (Finset.mem_sdiff.1 hi).2, breakEvenStrategy, hinf]
  exact ⟨fun h1 => (h.1 h1.le).trans h1, h.2⟩

omit [DecidableEq ι] in
/-- If the exit price of bidder `i` is the highest at the signals `x`, then at that price the
break-even path with caps `x` has reached `x`, his value equals the price, and it is maximal. -/
theorem maximal_of_last {V : Valuations ι} (H : HasBreakEvenPaths V) {x : ι → ℝ} (hx : x ∈ V.box)
    {i : ι} (hi : ∀ k, exitTime V x k (x k) ≤ exitTime V x i (x i)) :
    V.v i x = exitTime V x i (x i) ∧ IsMaximal V.v x i := by
  have h0 := exitTime_nonneg (V := V) (c := x) i (x i)
  have h1 : breakEvenPath V x (exitTime V x i (x i)) = x := by
    funext k
    exact le_antisymm ((breakEvenPath_spec H hx h0).2.1 k)
      ((exitTime_le_iff H hx le_rfl h0).1 (hi k))
  have h2 := v_exitTime H hx (i := i) (t := x i) le_rfl
  rw [h1] at h2
  refine ⟨h2, fun k => ?_⟩
  have h3 := ((breakEvenPath_spec H hx h0).2.2 k).1
  rwa [h1, ← h2] at h3

omit [DecidableEq ι] in
/-- With no bidder set aside, the caps are the signals. -/
theorem capsWith_empty [DecidableEq ι] (V : Valuations ι) (x : ι → ℝ) : capsWith V ∅ x = x := by
  funext i; simp [capsWith]

/-- With one bidder the outcome does not depend on his plan. -/
theorem payoff_single {V : Valuations ι} (h1 : Fintype.card ι ≤ 1) (x : ι → ℝ)
    (s s' : ι → ExitPlan ι) (i : ι) : englishPayoff V x s i = englishPayoff V x s' i := by
  have h : ∀ s : ι → ExitPlan ι, clockFinal s = clockInit ι := fun s =>
    clockStage_eq_of_over (Nat.zero_le _) (Or.inl (by
      rw [clockStage_zero, clockInit, Finset.card_univ]; exact h1))
  have hc : (clockInit ι).active.card ≤ 1 := by rw [clockInit, Finset.card_univ]; exact h1
  simp only [englishPayoff, winners, salePrice, h, hc, ↓reduceIte]

/-! ### Lemma 9.1 -/

/-- **Lemma 9.1** (Krishna, p. 137). Suppose that for all caps the break-even conditions have a
unique continuous nondecreasing solution. Then the strategies `β_i^A = φ_i⁻¹` form an ex post
equilibrium of the English auction. No crossing condition is assumed. Deviating bidders may use any
plan, and no signal profile is excluded. -/
theorem lemma_9_1 {V : Valuations ι} (H : HasBreakEvenPaths V) :
    IsExPostEquilibrium V (breakEvenStrategy V) := by
  intro x hx j d
  rcases Nat.lt_or_ge 1 (Fintype.card ι) with hn | hn
  swap
  · exact (payoff_single hn x _ _ j).le
  set s := plansAt (breakEvenStrategy V) x with hs
  set c := capsWith V {j} x with hc
  have hcb : c ∈ V.box := capsWith_mem {j} hx
  have hck : ∀ k, k ≠ j → c k = x k := fun k hk => by
    simp only [hc, capsWith, Finset.mem_singleton, hk, ↓reduceIte]
  have hxc : x ≤ c := le_capsWith {j} hx
  set τ : ι → ℝ := fun i => exitTime V c i (x i) with hτ
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => exitTime_nonneg i _
  -- the highest exit price of the others
  have hne : (Finset.univ.erase j).Nonempty := by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card hn j
    exact ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image _ τ hne
  have hk₀j := Finset.ne_of_mem_erase hk₀
  have hmax' : ∀ k, k ≠ j → τ k ≤ τ k₀ := fun k hk =>
    hmax k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  set P := τ k₀ with hP
  have hP0 : 0 ≤ P := hτ0 k₀
  have hprice : ∀ s' : ι → ExitPlan ι, (∀ i, i ≠ j → s' i = s i) → j ∈ winners s' →
      salePrice s' = P := by
    intro s' hs' hj
    have hreg : RegularPlans {j} τ s' := breakEvenStrategy_regular H hx fun i hi =>
      hs' i (by simpa using hi)
    obtain ⟨h1, k, hk, h2⟩ := hreg.price hτ0 hn hj
    exact le_antisymm (h2 ▸ hmax' k hk) (h1 k₀ hk₀j)
  -- the point at which the last of the others leaves
  set z := breakEvenPath V c P with hz
  have hzb : z ∈ V.box := breakEvenPath_mem H hcb hP0
  have hzk : ∀ k, k ≠ j → z k = x k := by
    intro k hk
    refine le_antisymm ?_ ((exitTime_le_iff H hcb (hxc k) hP0).1 (hmax' k hk))
    rw [← hck k hk]
    exact (breakEvenPath_spec H hcb hP0).2.1 k
  have hzv : V.v j z ≤ P := ((breakEvenPath_spec H hcb hP0).2.2 j).1
  -- the payoff from any plan
  have hdev : ∀ s' : ι → ExitPlan ι, (∀ i, i ≠ j → s' i = s i) →
      englishPayoff V x s' j ≤ max (V.v j x - P) 0 := by
    intro s' hs'
    by_cases hj : j ∈ winners s'
    · simp only [englishPayoff, hj, ↓reduceIte]
      rw [hprice s' hs' hj]
      have hc1 : (1 : ℝ) ≤ (winners s').card := by exact_mod_cast Finset.card_pos.2 ⟨j, hj⟩
      rw [div_le_iff₀ (by linarith)]
      have h1 := le_max_left (V.v j x - P) 0
      have h2 := le_max_right (V.v j x - P) 0
      nlinarith
    · simp only [englishPayoff, hj, ↓reduceIte]
      exact le_max_right _ _
  refine (hdev _ fun i hi => Function.update_of_ne hi _ _).trans (max_le ?_ ?_)
  · -- if winning is profitable, `j` wins
    by_cases hpos : V.v j x ≤ P
    · refine (sub_nonpos.2 hpos).trans ?_
      by_cases hj : j ∈ winners s
      · have hreg : RegularPlans ∅ (fun i => exitTime V x i (x i)) s := by
          have := breakEvenStrategy_regular H (J := ∅) hx (s := s) fun i _ => rfl
          rwa [capsWith_empty] at this
        have h1 := hreg.winners (fun i => exitTime_nonneg i _) hj
        have h2 := (maximal_of_last H hx h1.1).1
        simp only [englishPayoff, hj, ↓reduceIte]
        exact div_nonneg (by linarith [h1.2]) (Nat.cast_nonneg _)
      · simp only [englishPayoff, hj, ↓reduceIte, le_refl]
    · have hzx : z j < x j := by
        by_contra hle
        have : x ≤ z := fun k => by
          by_cases hk : k = j
          · rw [hk]; exact not_lt.1 hle
          · exact (hzk k hk).ge
        exact hpos ((V.v_mono j hx hzb this).trans hzv)
      have hreg : RegularPlans {j} τ s := breakEvenStrategy_regular H hx fun i _ => rfl
      have hwin : winners s = {j} := by
        refine hreg.wins hτ0 fun A q _ hjA hq _ hord t hmin hex => ?_
        obtain ⟨ht0, hagree, hinf, -⟩ := subauction_agree H (Finset.singleton_subset_iff.2 hjA) hx
          hq hord hmin hex
        have htP : t ≤ P := by
          obtain ⟨i, hi, rfl⟩ := hex
          exact hmax' i (by simpa using (Finset.mem_sdiff.1 hi).2)
        rw [show s j A q = exitTime V (inferredCaps V A q) j (x j) from rfl, hinf,
          lt_exitTime_iff H (capsWith_mem A hx) (le_capsWith A hx j) ht0,
          hagree t ⟨ht0, le_rfl⟩]
        exact (breakEvenPath_mono H hcb ht0 htP j).trans_lt hzx
      have hj : j ∈ winners s := by rw [hwin]; exact Finset.mem_singleton_self j
      simp only [englishPayoff, hj, ↓reduceIte]
      rw [hprice s (fun _ _ => rfl) hj, hwin, Finset.card_singleton, Nat.cast_one, div_one]
  · -- the equilibrium payoff is nonnegative
    by_cases hj : j ∈ winners s
    · have hreg : RegularPlans ∅ (fun i => exitTime V x i (x i)) s := by
        have := breakEvenStrategy_regular H (J := ∅) hx (s := s) fun i _ => rfl
        rwa [capsWith_empty] at this
      have h1 := hreg.winners (fun i => exitTime_nonneg i _) hj
      have h2 := (maximal_of_last H hx h1.1).1
      simp only [englishPayoff, hj, ↓reduceIte]
      exact div_nonneg (by linarith [h1.2]) (Nat.cast_nonneg _)
    · simp only [englishPayoff, hj, ↓reduceIte, le_refl]

/-! ### Lemma 9.3 -/

/-- **Strategies whose inverses satisfy the break-even conditions (9.6)** (Krishna, pp. 137, 140).
Consider a subauction with active bidders `A`, in which the others left at the exit prices `q` of
their signals `c_k`; let `P` be the price at which the first bidder in `A` reaches his highest
signal on the break-even path. A bidder in `A` whose signal the path reaches by the price `P` leaves
when it is reached. For higher signals the strategy only has to exceed `P`; the conditions (9.6) say
nothing more. Signals that would have left before are not restricted. -/
def FollowsBreakEven (V : Valuations ι) (β : ι → ℝ → ExitPlan ι) : Prop :=
  ∀ A : Finset ι, 2 ≤ A.card → ∀ c ∈ V.box, (∀ i ∈ A, c i = V.ω i) → ∀ q : ι → ℝ,
    (∀ k, k ∉ A → q k = exitTime V c k (c k)) → (∀ k ∈ A, q k = 0) →
      ∀ P, (∀ i ∈ A, P ≤ exitTime V c i (V.ω i)) → (∃ i ∈ A, P = exitTime V c i (V.ω i)) →
        ∀ i ∈ A, ∀ t ∈ Set.Icc 0 (V.ω i), (∀ k, k ∉ A → q k < exitTime V c i t) →
          (t ≤ breakEvenPath V c P i → β i t A q = exitTime V c i t) ∧
            (breakEvenPath V c P i < t → P < β i t A q)

omit [DecidableEq ι] in
/-- The strategies of Lemma 9.1 satisfy the break-even conditions. -/
theorem breakEvenStrategy_follows {V : Valuations ι} (H : HasBreakEvenPaths V) :
    FollowsBreakEven V (breakEvenStrategy V) := by
  intro A _ c hc hA q hq _ P _ hex i hi t ht _
  have hP : 0 ≤ P := by obtain ⟨k, -, rfl⟩ := hex; exact exitTime_nonneg k _
  rw [breakEvenStrategy, inferredCaps_eq H hc hA fun k hk => (hq k hk).symm]
  exact ⟨fun _ => rfl, fun h => (lt_exitTime_iff H hc (hA i hi ▸ ht.2) hP).2 h⟩

/-- Efficiency of strategies that follow the break-even conditions, whenever these have unique
solutions. -/
theorem FollowsBreakEven.isEfficient {V : Valuations ι} (H : HasBreakEvenPaths V)
    {β : ι → ℝ → ExitPlan ι} (hβ : FollowsBreakEven V β) : IsEfficient V β := by
  intro x hx i hi
  have hreg : RegularPlans ∅ (fun i => exitTime V (capsWith V ∅ x) i (x i)) (plansAt β x) := by
    intro A q hA hJ hq hq0 hord t hmin hex i hi
    obtain ⟨ht0, hagree, -, hexit⟩ := subauction_agree H hJ hx hq hord hmin hex
    have hcA := capsWith_mem A hx
    have hAω : ∀ i ∈ A, capsWith V A x i = V.ω i := fun i hi => by
      simp only [capsWith, hi, ↓reduceIte]
    have hAx : ∀ k, k ∉ A → capsWith V A x k = x k := fun k hk => by
      simp only [capsWith, hk, ↓reduceIte]
    have hiA := (Finset.mem_sdiff.1 hi).1
    have hcongr : ∀ i, _ := fun i => exitTime_congr H (capsWith_mem ∅ hx) hcA ht0 hagree
      (le_capsWith ∅ hx i) (le_capsWith A hx i)
    have hge : ∀ i ∈ A, t ≤ exitTime V (capsWith V A x) i (x i) := by
      intro i hi
      rcases (hmin i (by simpa using hi)).eq_or_lt with h | h
      · rw [(hcongr i).1 h.ge]; exact h.le
      · exact ((hcongr i).2 h).le
    obtain ⟨m, hm, hPmin⟩ := A.exists_min_image
      (fun i => exitTime V (capsWith V A x) i (V.ω i)) (Finset.card_pos.1 (by omega))
    have htP : t ≤ exitTime V (capsWith V A x) m (V.ω m) := by
      refine (hge m hm).trans ?_
      exact (exitTime_strictMono H hcA m).monotoneOn ⟨hx.1 m, le_capsWith A hx m⟩
        ⟨(V.ω_pos m).le, (hAω m hm).ge⟩ (hx.2 m)
    have hP0 := exitTime_nonneg (V := V) (c := capsWith V A x) m (V.ω m)
    have hord' : ∀ k, k ∉ A → q k < exitTime V (capsWith V A x) i (x i) := by
      intro k hk
      obtain ⟨i₀, hi₀, ht⟩ := hex
      refine lt_of_lt_of_le ?_ (hge i hiA)
      rw [hq k hk, ht]
      exact hord k hk i₀ hi₀
    have hβi := hβ A hA (capsWith V A x) hcA hAω q
      (fun k hk => by rw [hAx k hk]; exact (hexit k hk).symm) hq0 _ hPmin ⟨m, hm, rfl⟩ i hiA (x i)
      ⟨hx.1 i, hx.2 i⟩ hord'
    have hiff := exitTime_le_iff H hcA (le_capsWith A hx i) hP0
    constructor
    · intro h
      have h1 := (hcongr i).1 (le_of_eq h)
      change β i (x i) A q = t
      rw [hβi.1 (hiff.1 (by rw [h1]; exact (le_of_eq h).trans htP)), h1]
      exact h
    · intro h
      change t < β i (x i) A q
      by_cases h2 : x i ≤ breakEvenPath V (capsWith V A x)
          (exitTime V (capsWith V A x) m (V.ω m)) i
      · rw [hβi.1 h2]; exact (hcongr i).2 h
      · exact htP.trans_lt (hβi.2 (not_le.1 h2))
  rw [capsWith_empty] at hreg
  exact (maximal_of_last H hx (hreg.winners (fun i => exitTime_nonneg i _) hi).1).2

/-- **Lemma 9.3** (Krishna, p. 140). Under the average crossing condition, strategies whose inverses
satisfy the break-even conditions (9.6) are efficient, however they are defined above the price at
which some active bidder reaches his highest signal. (They need not form an equilibrium.) -/
theorem lemma_9_3 {V : Valuations ι} (hV : V.AverageCrossing) {β : ι → ℝ → ExitPlan ι}
    (hβ : FollowsBreakEven V β) : IsEfficient V β :=
  hβ.isEfficient (averageCrossing_hasBreakEvenPaths hV)

/-! ### Propositions 9.1 and 9.2 -/

/-- The break-even strategies form an efficient ex post equilibrium under the average crossing
condition. -/
theorem proposition_9_2_strategy {V : Valuations ι} (hV : V.AverageCrossing) :
    IsExPostEquilibrium V (breakEvenStrategy V) ∧ IsEfficient V (breakEvenStrategy V) :=
  have H := averageCrossing_hasBreakEvenPaths hV
  ⟨lemma_9_1 H, lemma_9_3 hV (breakEvenStrategy_follows H)⟩

/-- **Proposition 9.2** (Krishna, p. 135). If the valuations satisfy the average crossing condition,
the English auction has an ex post equilibrium that is efficient. -/
theorem proposition_9_2 {V : Valuations ι} (hV : V.AverageCrossing) :
    ∃ β : ι → ℝ → ExitPlan ι, IsExPostEquilibrium V β ∧ IsEfficient V β :=
  ⟨breakEvenStrategy V, proposition_9_2_strategy hV⟩

/-- **Proposition 9.1** (Krishna, p. 131). If there are two bidders and the valuations satisfy the
single crossing condition, the English auction has an ex post equilibrium that is efficient. -/
theorem proposition_9_1 {V : Valuations ι} (h2 : Fintype.card ι = 2) (hV : V.SingleCrossing) :
    ∃ β : ι → ℝ → ExitPlan ι, IsExPostEquilibrium V β ∧ IsEfficient V β :=
  proposition_9_2 ((averageCrossing_iff_singleCrossing h2).2 hV)

/-- **Proposition 9.1 for the second-price auction** (Krishna, p. 133). -/
theorem proposition_9_1_second_price {V : Valuations ι} (h2 : Fintype.card ι = 2)
    (hV : V.SingleCrossing) :
    ∃ B : ι → ℝ → ℝ, IsSecondPriceEquilibrium V B ∧ IsSecondPriceEfficient V B := by
  obtain ⟨β, h, h'⟩ := proposition_9_1 h2 hV
  exact ⟨_, (twoBidder_equilibrium h2 V β).1 h, (twoBidder_efficient h2 V β).1 h'⟩

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lemma 9.1 as printed

Krishna, *Auction Theory*, pp. 131 and 137.

Both the argument for Proposition 9.1 and Lemma 9.1 ask for functions `φ_i` that satisfy the
break-even conditions at the prices `p ≤ min_i φ_i⁻¹(ω_i)`, and claim that their inverses form an
equilibrium. Above this price nothing is assumed, and the claim fails
(`lemma_9_1_printed_false`): a bidder with the highest signal can stay on and win against
opponents who leave too early. In the corrected `lemma_9_1` the conditions continue to hold, above
that price, for the bidders who have not reached their highest signals.
-/

namespace Krishna.EnglishEfficiency

/-- Two bidders with `v_1 = x_1 + x_2 / 2`, `v_2 = x_1 / 2 + x_2`, `ω_1 = 1` and `ω_2 = 2`. -/
noncomputable def unevenValuations : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then 1 else 1/2) ![1, 2]
    (fun i => by fin_cases i <;> simp) (fun i j => by split_ifs <;> norm_num) (fun i => by simp)

/-- The formulas for these valuations. -/
theorem unevenValuations_v (x : Fin 2 → ℝ) :
    unevenValuations.v 0 x = x 0 + 1/2 * x 1 ∧ unevenValuations.v 1 x = 1/2 * x 0 + x 1 := by
  constructor <;> simp [unevenValuations, Valuations.linear, Fin.sum_univ_two]

/-- The average crossing condition holds. -/
theorem unevenValuations_averageCrossing : unevenValuations.AverageCrossing := by
  refine (averageCrossing_iff_singleCrossing (Fintype.card_fin 2)).2 fun i j hij x _ _ _ => ?_
  simp only [unevenValuations, Valuations.linear, hij, ↓reduceIte]
  norm_num

/-- Functions `φ_1`, `φ_2` that satisfy the break-even conditions up to the price `3/2`, at which
`φ_1` reaches `ω_1 = 1`; from then on `φ_2` rises steeply to `ω_2 = 2`. -/
noncomputable def steepPath (p : ℝ) : Fin 2 → ℝ :=
  ![min (2/3 * p) 1, min (max (2/3 * p) (10 * p - 14)) 2]

/-- **Lemma 9.1 is false as printed** (Krishna, pp. 131-132, 137). There are valuations that satisfy
the average crossing condition and functions `φ_i` that are continuous, start at `0`, increase
strictly until they reach `ω_i`, and satisfy the break-even conditions at all prices up to
`min_i φ_i⁻¹(ω_i)`, whose inverses `β_i` do not form an ex post equilibrium of the two-bidder
English auction. -/
theorem lemma_9_1_printed_false :
    ∃ (V : Valuations (Fin 2)) (φ : ℝ → Fin 2 → ℝ), V.AverageCrossing ∧ Continuous φ ∧ φ 0 = 0 ∧
      (∀ p, 0 ≤ p → φ p ∈ V.box) ∧
      (∀ i p q, 0 ≤ p → p < q → φ p i < V.ω i → φ p i < φ q i) ∧
      (∀ p, 0 ≤ p → (∀ q, 0 ≤ q → q < p → ∀ i, φ q i < V.ω i) → ∀ j, V.v j (φ p) = p) ∧
      (∃ β : Fin 2 → ℝ → ℝ, ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), 0 ≤ β i t ∧ φ (β i t) i = t ∧
        ∀ p, 0 ≤ p → p < β i t → φ p i < t) ∧
      ∀ β : Fin 2 → ℝ → ℝ, (∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), 0 ≤ β i t ∧ φ (β i t) i = t ∧
        ∀ p, 0 ≤ p → p < β i t → φ p i < t) →
          ¬ IsExPostEquilibrium V fun i t _ _ => β i t := by
  have h0 : ∀ p, steepPath p 0 = min (2/3 * p) 1 := fun p => rfl
  have h1 : ∀ p, steepPath p 1 = min (max (2/3 * p) (10 * p - 14)) 2 := fun p => rfl
  have w0 : unevenValuations.ω 0 = 1 := rfl
  have w1 : unevenValuations.ω 1 = 2 := rfl
  refine ⟨unevenValuations, steepPath, unevenValuations_averageCrossing, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun p : ℝ => min (2/3 * p) 1
      fun_prop
    · change Continuous fun p : ℝ => min (max (2/3 * p) (10 * p - 14)) 2
      fun_prop
  · funext i
    fin_cases i
    · change min (2/3 * (0 : ℝ)) 1 = 0
      norm_num
    · change min (max (2/3 * (0 : ℝ)) (10 * 0 - 14)) 2 = 0
      norm_num
  · intro p hp
    constructor
    · intro i
      fin_cases i
      · change (0 : ℝ) ≤ min (2/3 * p) 1
        exact le_min (by linarith) zero_le_one
      · change (0 : ℝ) ≤ min (max (2/3 * p) (10 * p - 14)) 2
        exact le_min (le_max_of_le_left (by linarith)) zero_le_two
    · intro i
      fin_cases i
      · exact min_le_right _ _
      · exact min_le_right _ _
  · intro i p q hp hpq hlt
    fin_cases i
    · change steepPath p 0 < steepPath q 0
      change steepPath p 0 < 1 at hlt
      rw [h0] at hlt ⊢
      rw [h0]
      rcases min_lt_iff.1 hlt with h | h
      · rw [min_eq_left h.le]
        exact lt_min (by linarith) h
      · exact absurd h (lt_irrefl _)
    · change steepPath p 1 < steepPath q 1
      change steepPath p 1 < 2 at hlt
      rw [h1] at hlt ⊢
      rw [h1]
      rcases min_lt_iff.1 hlt with h | h
      · rw [min_eq_left h.le]
        exact lt_min (max_lt_max (by linarith) (by linarith)) h
      · exact absurd h (lt_irrefl _)
  · intro p hp hq j
    have hp32 : p ≤ 3/2 := by
      by_contra hlt
      have := hq (3/2) (by norm_num) (not_le.1 hlt) 0
      rw [h0, w0] at this
      norm_num at this
    have e0 : steepPath p 0 = 2/3 * p := by rw [h0]; exact min_eq_left (by linarith)
    have e1 : steepPath p 1 = 2/3 * p := by
      rw [h1, max_eq_left (by linarith)]; exact min_eq_left (by linarith)
    obtain ⟨v0, v1⟩ := unevenValuations_v (steepPath p)
    rw [e0, e1] at v0 v1
    fin_cases j
    · exact v0.trans (by ring)
    · exact v1.trans (by ring)
  · refine ⟨fun i t => if i = 0 then 3/2 * t else if t ≤ 1 then 3/2 * t else (t + 14) / 10,
      fun i t ht => ?_⟩
    fin_cases i
    · have ht1 : t ≤ 1 := ht.2
      simp only [Fin.zero_eta, ↓reduceIte]
      refine ⟨by linarith [ht.1], ?_, fun p hp hpt => ?_⟩
      · rw [h0, min_eq_left (by linarith)]; ring
      · rw [h0]; exact min_lt_of_left_lt (by linarith)
    · have ht2 : t ≤ 2 := ht.2
      simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      by_cases ht1 : t ≤ 1
      · simp only [ht1, ↓reduceIte]
        refine ⟨by linarith [ht.1], ?_, fun p hp hpt => ?_⟩
        · rw [h1, max_eq_left (by linarith), min_eq_left (by linarith)]; ring
        · rw [h1]; exact min_lt_of_left_lt (max_lt (by linarith) (by linarith))
      · simp only [ht1, ↓reduceIte]
        rw [not_le] at ht1
        refine ⟨by linarith, ?_, fun p hp hpt => ?_⟩
        · rw [h1, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
        · rw [h1]; exact min_lt_of_left_lt (max_lt (by linarith) (by linarith))
  · intro β hβ heq
    rw [twoBidder_equilibrium (Fintype.card_fin 2)] at heq
    -- the bids at the signals `(1, 2)` are `3/2` and `8/5`
    have b0 : β 0 1 = 3/2 := by
      obtain ⟨g0, g1, g2⟩ := hβ 0 1 ⟨zero_le_one, le_of_eq w0.symm⟩
      refine le_antisymm ?_ ?_
      · by_contra hlt
        have := g2 (3/2) (by norm_num) (not_le.1 hlt)
        rw [h0] at this
        norm_num at this
      · rw [h0] at g1
        have := g1 ▸ min_le_left (2/3 * β 0 1) 1
        linarith
    have b1 : β 1 2 = 8/5 := by
      obtain ⟨g0, g1, g2⟩ := hβ 1 2 ⟨zero_le_two, le_of_eq w1.symm⟩
      have hle : β 1 2 ≤ 8/5 := by
        by_contra hlt
        have := g2 (8/5) (by norm_num) (not_le.1 hlt)
        rw [h1] at this
        norm_num at this
      refine le_antisymm hle ?_
      rw [h1] at g1
      have := g1 ▸ min_le_left (max (2/3 * β 1 2) (10 * β 1 2 - 14)) 2
      rcases le_max_iff.1 this with h | h <;> linarith
    have hx : ![1, 2] ∈ unevenValuations.box := by
      constructor
      · intro i; fin_cases i
        · exact zero_le_one
        · exact zero_le_two
      · exact le_refl _
    have hdev := heq ![1, 2] hx 0 2 zero_le_two
    set b : Fin 2 → ℝ := fun k => max (β k (![1, 2] k)) 0 with hb
    have hb0 : b 0 = 3/2 := by
      change max (β 0 1) 0 = 3/2
      rw [b0]; norm_num
    have hb1 : b 1 = 8/5 := by
      change max (β 1 2) 0 = 8/5
      rw [b1]; norm_num
    have hr : rivalBid b 0 = 8/5 := by
      rw [rivalBid_two (Fintype.card_fin 2) b (j := 1) (by decide), hb1]
    have hr' : rivalBid (Function.update b 0 2) 0 = 8/5 := by
      rw [rivalBid_two (Fintype.card_fin 2) _ (j := 1) (by decide),
        Function.update_of_ne (by decide), hb1]
    have hn : (0 : Fin 2) ∉ highBidders b := by
      rw [mem_highBidders]
      intro h
      have := h 1
      rw [hb0, hb1] at this
      norm_num at this
    have hw : (0 : Fin 2) ∈ highBidders (Function.update b 0 2) := by
      rw [mem_highBidders]
      intro k
      fin_cases k
      · exact le_rfl
      · change Function.update b 0 2 1 ≤ Function.update b 0 2 0
        rw [Function.update_of_ne (by decide), Function.update_self, hb1]
        norm_num
    simp only [secondPricePayoff, hn, hw, ↓reduceIte] at hdev
    rw [hr', (unevenValuations_v _).1] at hdev
    have hpos : (0 : ℝ) < (highBidders (Function.update b 0 2)).card := by
      exact_mod_cast Finset.card_pos.2 ⟨0, hw⟩
    rw [div_le_iff₀ hpos] at hdev
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdev
    norm_num at hdev

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples 9.2 and 9.4, and Problem 9.1 (a)

Krishna, *Auction Theory*, pp. 141-143. Bidders are numbered from `0`.

* `example_9_2`: the bidder who drops out first need not have the lowest value.
* `example_9_4`: the second-price auction has no efficient equilibrium, although the English auction
  has one.
* `problem_9_1_a`: with `v_1 = (2/3) x_1 + (1/3) x_2` and `v_2 = (1/3) x_1 + (2/3) x_2`, bidding
  one's signal is an efficient ex post equilibrium.
* `lemma_9_2_printed_false`: the break-even conditions need not have a solution at all prices
  `p ≥ 0` in a subauction.
-/

namespace Krishna.EnglishEfficiency

/-! ### Linear break-even paths -/

/-- If the break-even point at each price `p ≤ r t` is `p / r` in coordinate `i`, the exit price of
the signal `t` is `r t`. -/
theorem exitTime_linear {ι : Type*} [Fintype ι] {V : Valuations ι} (H : HasBreakEvenPaths V)
    {c : ι → ℝ} (hc : c ∈ V.box) {i : ι} {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ c i)
    (hz : ∀ p ∈ Set.Icc 0 (r * t), breakEvenPath V c p i = p / r) :
    exitTime V c i t = r * t := by
  have h0 : 0 ≤ r * t := mul_nonneg hr.le ht0
  have h1 : exitTime V c i t ≤ r * t := by
    rw [exitTime_le_iff H hc ht h0, hz _ ⟨h0, le_rfl⟩, mul_div_cancel_left₀ _ hr.ne']
  have h2 := breakEvenPath_exitTime H hc ht0 ht
  rw [hz _ ⟨exitTime_nonneg i t, h1⟩, div_eq_iff hr.ne'] at h2
  linarith

/-! ### Example 9.2 -/

/-- The coefficients of Examples 9.2 and 9.4: `v_1 = x_1 + x_3 / 3`, `v_2 = x_1 / 3 + x_2`,
`v_3 = x_2 / 3 + x_3`. -/
noncomputable def cyclicCoeff : Fin 3 → Fin 3 → ℝ := ![![1, 0, 1/3], ![1/3, 1, 0], ![0, 1/3, 1]]

/-- The valuations of Examples 9.2 and 9.4 (Krishna, pp. 142-143), with signals in `[0, 1]`. -/
noncomputable def cyclicValuations : Valuations (Fin 3) :=
  Valuations.linear cyclicCoeff (fun _ => 1) (fun _ => one_pos)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [cyclicCoeff])
    (fun i => by fin_cases i <;> simp [cyclicCoeff])

/-- The formulas of Example 9.2. -/
theorem cyclicValuations_v (x : Fin 3 → ℝ) :
    cyclicValuations.v 0 x = x 0 + 1/3 * x 2 ∧ cyclicValuations.v 1 x = 1/3 * x 0 + x 1 ∧
      cyclicValuations.v 2 x = 1/3 * x 1 + x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cyclicValuations, Valuations.linear, cyclicCoeff, Fin.sum_univ_three]

/-- **Example 9.2: the average crossing condition holds** (Krishna, p. 142). -/
theorem cyclicValuations_averageCrossing : cyclicValuations.AverageCrossing := by
  refine linear_averageCrossing fun A i hi j hj hij => ?_
  have h1 : cyclicCoeff i j ≤ 1/3 := by
    fin_cases i <;> fin_cases j <;> simp_all [cyclicCoeff]
  have h2 : cyclicCoeff j j = 1 := by fin_cases j <;> simp [cyclicCoeff]
  have h0 : ∀ k l, 0 ≤ cyclicCoeff k l := fun k l => by
    fin_cases k <;> fin_cases l <;> simp [cyclicCoeff]
  have h3 : (A.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ A
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h4 : cyclicCoeff i j + cyclicCoeff j j ≤ ∑ k ∈ A, cyclicCoeff k j := by
    rw [← Finset.sum_pair (f := fun k => cyclicCoeff k j) hij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => h0 k j
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hi
    · rwa [Finset.mem_singleton.1 hk]
  nlinarith [h0 i j]

/-- **Example 9.2: the equilibrium when all bidders are active** (Krishna, p. 142):
`β_i^N(x_i) = (4/3) x_i`. -/
theorem example_9_2_strategy (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    breakEvenStrategy cyclicValuations i t Finset.univ 0 = 4/3 * t := by
  have hV := cyclicValuations_averageCrossing
  have H := averageCrossing_hasBreakEvenPaths hV
  have hω := cyclicValuations.omega_mem
  rw [breakEvenStrategy, inferredCaps_eq H hω (fun _ _ => rfl)
    fun k hk => absurd (Finset.mem_univ k) hk]
  refine exitTime_linear H hω (by norm_num) ht.1 ht.2 fun p hp => ?_
  have h1 : (fun _ : Fin 3 => p / (4/3)) = breakEvenPath cyclicValuations cyclicValuations.ω p := by
    refine breakEven_unique hV hω hp.1 ⟨fun _ => ?_, fun _ => ?_, fun k => ?_⟩
    · exact div_nonneg hp.1 (by norm_num)
    · change p / (4/3) ≤ 1
      rw [div_le_iff₀ (by norm_num)]
      linarith [hp.2, ht.2]
    · obtain ⟨h1, h2, h3⟩ := cyclicValuations_v fun _ => p / (4/3)
      have : cyclicValuations.v k (fun _ => p / (4/3)) = p := by
        fin_cases k
        · exact h1.trans (by ring)
        · exact h2.trans (by ring)
        · exact h3.trans (by ring)
      exact ⟨this.le, fun _ => this⟩
  rw [← h1]

/-- **Example 9.2** (Krishna, pp. 141-142). The break-even strategies form an efficient ex post
equilibrium. At the signals `(ε², ε, 1 - ε)` with `0 < ε < 1/2` bidder 1 is the first to drop out,
alone; but if `ε` is small (`2ε² - 4ε + 1 > 0`, that is, `ε < 1 - √2/2`) then
`v_2 < v_1 < v_3`, so he does not have the lowest value. -/
theorem example_9_2 :
    IsExPostEquilibrium cyclicValuations (breakEvenStrategy cyclicValuations) ∧
      IsEfficient cyclicValuations (breakEvenStrategy cyclicValuations) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/2 →
        ![ε ^ 2, ε, 1 - ε] ∈ cyclicValuations.box ∧
        leavers (plansAt (breakEvenStrategy cyclicValuations) ![ε ^ 2, ε, 1 - ε])
          (clockInit (Fin 3)) = {0} ∧
        (0 < 2 * ε ^ 2 - 4 * ε + 1 →
          cyclicValuations.v 1 ![ε ^ 2, ε, 1 - ε] < cyclicValuations.v 0 ![ε ^ 2, ε, 1 - ε] ∧
          cyclicValuations.v 0 ![ε ^ 2, ε, 1 - ε] < cyclicValuations.v 2 ![ε ^ 2, ε, 1 - ε]) := by
  obtain ⟨h1, h2⟩ := proposition_9_2_strategy cyclicValuations_averageCrossing
  refine ⟨h1, h2, fun ε h0 h12 => ?_⟩
  have hmem : ![ε ^ 2, ε, 1 - ε] ∈ cyclicValuations.box := by
    constructor
    · intro i; fin_cases i
      · exact sq_nonneg ε
      · exact h0.le
      · change (0 : ℝ) ≤ 1 - ε; linarith
    · intro i; fin_cases i
      · change ε ^ 2 ≤ 1; nlinarith
      · change ε ≤ 1; linarith
      · change 1 - ε ≤ 1; linarith
  refine ⟨hmem, ?_, fun hε => ?_⟩
  · set s := plansAt (breakEvenStrategy cyclicValuations) ![ε ^ 2, ε, 1 - ε] with hs
    have hpl : ∀ i, plannedExit s (clockInit (Fin 3)) i = 4/3 * ![ε ^ 2, ε, 1 - ε] i := by
      intro i
      rw [show plannedExit s (clockInit (Fin 3)) i =
        max (breakEvenStrategy cyclicValuations i (![ε ^ 2, ε, 1 - ε] i) Finset.univ 0) 0 from rfl,
        example_9_2_strategy i ⟨hmem.1 i, hmem.2 i⟩]
      exact max_eq_left (mul_nonneg (by norm_num) (hmem.1 i))
    have p0 : plannedExit s (clockInit (Fin 3)) 0 = 4/3 * ε ^ 2 := hpl 0
    have p1 : plannedExit s (clockInit (Fin 3)) 1 = 4/3 * ε := hpl 1
    have p2 : plannedExit s (clockInit (Fin 3)) 2 = 4/3 * (1 - ε) := hpl 2
    have hle := nextExit_le s (σ := clockInit (Fin 3)) (Finset.mem_univ 0)
    have h01 : ε ^ 2 < ε := by nlinarith
    have hlt : ∀ i ∈ leavers s (clockInit (Fin 3)), i = 0 := by
      intro i hi
      have := (Finset.mem_filter.1 hi).2
      fin_cases i
      · rfl
      · exact absurd this (ne_of_gt (hle.trans_lt (by rw [p0]; exact p1 ▸ by linarith)))
      · exact absurd this (ne_of_gt (hle.trans_lt (by rw [p0]; exact p2 ▸ by linarith)))
    obtain ⟨i, hi⟩ := leavers_nonempty s (σ := clockInit (Fin 3)) Finset.univ_nonempty
    ext k
    rw [Finset.mem_singleton]
    exact ⟨hlt k, fun h => by rw [h, ← hlt i hi]; exact hi⟩
  · obtain ⟨e1, e2, e3⟩ := cyclicValuations_v ![ε ^ 2, ε, 1 - ε]
    rw [e1, e2, e3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> nlinarith

/-- The condition on `ε` in Example 9.2 can be satisfied. -/
theorem example_9_2_small : (0 : ℝ) < 2 * (1/4) ^ 2 - 4 * (1/4) + 1 := by norm_num

/-! ### Example 9.4 -/

/-- **Example 9.4** (Krishna, p. 143). With the valuations of Example 9.2 no profile of bidding
strategies whatever makes the second-price auction efficient, so it has no efficient equilibrium.
The English auction has one. -/
theorem example_9_4 :
    (∀ B : Fin 3 → ℝ → ℝ, ¬ IsSecondPriceEfficient cyclicValuations B) ∧
      ∃ β : Fin 3 → ℝ → ExitPlan (Fin 3),
        IsExPostEquilibrium cyclicValuations β ∧ IsEfficient cyclicValuations β := by
  refine ⟨fun B hB => ?_, proposition_9_2 cyclicValuations_averageCrossing⟩
  have hbox : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ![1/2, 5/12, t] ∈ cyclicValuations.box := by
    intro t h0 h1
    constructor
    · intro i; fin_cases i
      · change (0 : ℝ) ≤ 1/2; norm_num
      · change (0 : ℝ) ≤ 5/12; norm_num
      · exact h0
    · intro i; fin_cases i
      · change (1/2 : ℝ) ≤ 1; norm_num
      · change (5/12 : ℝ) ≤ 1; norm_num
      · exact h1
  -- the winner when bidder 3 has the signal `t`
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i : Fin 3,
      (∀ k, k ≠ i → cyclicValuations.v k ![1/2, 5/12, t] < cyclicValuations.v i ![1/2, 5/12, t]) →
        ∀ k, k ≠ i → B k (![1/2, 5/12, t] k) < B i (![1/2, 5/12, t] i) := by
    intro t h0 h1 i hi k hk
    by_contra hle
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun k => B k (![1/2, 5/12, t] k))
      Finset.univ_nonempty
    have hwin : ∀ l, l ∈ highBidders (fun k => B k (![1/2, 5/12, t] k)) → l = i := by
      intro l hl
      by_contra hli
      exact absurd (hB _ (hbox t h0 h1) l hl i) (not_le.2 (hi l hli))
    have hmi := hwin m (mem_highBidders.2 fun k => hm k (Finset.mem_univ k))
    subst hmi
    refine hk (hwin k (mem_highBidders.2 fun l => ?_))
    exact (hm l (Finset.mem_univ l)).trans (not_lt.1 hle)
  have h1 := key (1/3) (by norm_num) (by norm_num) 0 (fun k hk => by
    obtain ⟨e1, e2, e3⟩ := cyclicValuations_v ![1/2, 5/12, 1/3]
    fin_cases k
    · exact absurd rfl hk
    · refine e2.trans_lt (lt_of_lt_of_eq ?_ e1.symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · refine e3.trans_lt (lt_of_lt_of_eq ?_ e1.symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num) 1
    (by decide)
  have h2 := key (1/6) (by norm_num) (by norm_num) 1 (fun k hk => by
    obtain ⟨e1, e2, e3⟩ := cyclicValuations_v ![1/2, 5/12, 1/6]
    fin_cases k
    · refine e1.trans_lt (lt_of_lt_of_eq ?_ e2.symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · exact absurd rfl hk
    · refine e3.trans_lt (lt_of_lt_of_eq ?_ e2.symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num) 0
    (by decide)
  exact lt_asymm h1 h2

/-- **Example 9.4, the point of indifference** (Krishna, p. 143): at `x = (1/2, 5/12, 1/4)`,
`v_1 = v_2 > v_3`. -/
theorem example_9_4_values :
    cyclicValuations.v 0 ![1/2, 5/12, 1/4] = cyclicValuations.v 1 ![1/2, 5/12, 1/4] ∧
      cyclicValuations.v 2 ![1/2, 5/12, 1/4] < cyclicValuations.v 1 ![1/2, 5/12, 1/4] := by
  obtain ⟨e1, e2, e3⟩ := cyclicValuations_v ![1/2, 5/12, 1/4]
  rw [e1, e2, e3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-! ### Lemma 9.2 as printed -/

/-- **Lemma 9.2 is false as printed** (Krishna, p. 139), which asserts a solution of (9.9) for *all*
signals `x_{N∖A}` and *all* prices `p ≤ min_i φ_i⁻¹(ω_i)`. In Example 9.2 let bidder 3 have dropped
out with the signal `1`. Then `v_1 ≥ 1/3` whatever `x_1` and `x_2`, so there is no solution at the
price `0`. The price from which a solution exists is the initial condition in `lemma_9_2`. -/
theorem lemma_9_2_printed_false : ∃ V : Valuations (Fin 3), V.AverageCrossing ∧
    ∃ (A : Finset (Fin 3)) (x : Fin 3 → ℝ), 2 ≤ A.card ∧ x ∈ V.box ∧
      ¬ ∃ φ : ℝ → Fin 3 → ℝ, (∀ p, 0 ≤ p → φ p ∈ V.box ∧ ∀ k, k ∉ A → φ p k = x k) ∧
        ∀ p, 0 ≤ p → (∀ q, 0 ≤ q → q < p → ∀ i ∈ A, φ q i < V.ω i) →
          ∀ j ∈ A, V.v j (φ p) = p := by
  refine ⟨cyclicValuations, cyclicValuations_averageCrossing, {0, 1}, cyclicValuations.ω,
    by decide, cyclicValuations.omega_mem, ?_⟩
  rintro ⟨φ, h1, h2⟩
  have h3 := h2 0 le_rfl (fun q hq hq' => absurd hq (not_le.2 hq')) 0 (by decide)
  have h4 := (h1 0 le_rfl).1.1 0
  have h5 : φ 0 2 = 1 := (h1 0 le_rfl).2 2 (by decide)
  rw [(cyclicValuations_v (φ 0)).1, h5] at h3
  simp only [Pi.zero_apply] at h4
  linarith

/-! ### Problem 9.1 (a) -/

/-- The valuations of Problem 9.1 (Krishna, p. 143). -/
noncomputable def problemValuations : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then 2/3 else 1/3) (fun _ => 1) (fun _ => one_pos)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp)

/-- The formulas of Problem 9.1. -/
theorem problemValuations_v (x : Fin 2 → ℝ) :
    problemValuations.v 0 x = 2/3 * x 0 + 1/3 * x 1 ∧
      problemValuations.v 1 x = 1/3 * x 0 + 2/3 * x 1 := by
  constructor <;> simp [problemValuations, Valuations.linear, Fin.sum_univ_two]

/-- The single crossing condition holds in Problem 9.1. -/
theorem problemValuations_singleCrossing : problemValuations.SingleCrossing := by
  intro i j hij x _ _ _
  simp only [problemValuations, Valuations.linear, hij, ↓reduceIte]
  norm_num

/-- **Problem 9.1 (a), the break-even conditions** (Krishna, p. 143): `φ_1(p) = φ_2(p) = p` is their
only solution, so `β_i(x_i) = x_i` while both bidders are active. -/
theorem problem_9_1_a_strategy :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ problemValuations.box,
      (∀ i, problemValuations.v i z = p) ↔ z = fun _ => p) ∧
    ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      breakEvenStrategy problemValuations i t Finset.univ 0 = t := by
  have hV : problemValuations.AverageCrossing :=
    (averageCrossing_iff_singleCrossing (Fintype.card_fin 2)).2 problemValuations_singleCrossing
  have H := averageCrossing_hasBreakEvenPaths hV
  have hω := problemValuations.omega_mem
  have hdiag : ∀ p : ℝ, ∀ i, problemValuations.v i (fun _ => p) = p := by
    intro p i
    obtain ⟨h1, h2⟩ := problemValuations_v fun _ => p
    fin_cases i
    · exact h1.trans (by ring)
    · exact h2.trans (by ring)
  have hmem : ∀ p ∈ Set.Icc (0 : ℝ) 1, (fun _ => p) ∈ problemValuations.box := fun p hp =>
    ⟨fun _ => hp.1, fun _ => hp.2⟩
  constructor
  · intro p hp z hz
    refine ⟨fun h => ?_, fun h => h ▸ hdiag p⟩
    exact figure_9_1 (Fintype.card_fin 2) problemValuations_singleCrossing hz (hmem p hp) h
      (hdiag p)
  · intro i t ht
    rw [breakEvenStrategy, inferredCaps_eq H hω (fun _ _ => rfl)
      fun k hk => absurd (Finset.mem_univ k) hk]
    conv_rhs => rw [← one_mul t]
    refine exitTime_linear H hω one_pos ht.1 ht.2 fun p hp => ?_
    have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by linarith [ht.2])⟩
    rw [← breakEven_unique hV hω hp.1 ⟨(hmem p hp').1, (hmem p hp').2, fun i =>
      ⟨(hdiag p i).le, fun _ => hdiag p i⟩⟩, div_one]

/-- **Problem 9.1 (a)** (Krishna, p. 143): bidding one's signal is an efficient ex post equilibrium
of the English auction and of the second-price auction. -/
theorem problem_9_1_a :
    IsExPostEquilibrium problemValuations (fun _ t _ _ => t) ∧
      IsEfficient problemValuations (fun _ t _ _ => t) ∧
      IsSecondPriceEquilibrium problemValuations (fun _ t => t) ∧
      IsSecondPriceEfficient problemValuations (fun _ t => t) := by
  have h2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hV : problemValuations.AverageCrossing :=
    (averageCrossing_iff_singleCrossing h2).2 problemValuations_singleCrossing
  obtain ⟨h, h'⟩ := proposition_9_2_strategy hV
  rw [twoBidder_equilibrium h2] at h
  rw [twoBidder_efficient h2] at h'
  have hbid : ∀ x ∈ problemValuations.box, (fun k => max (breakEvenStrategy problemValuations k
      (x k) Finset.univ 0) 0) = fun k => x k := by
    intro x hx
    funext k
    rw [problem_9_1_a_strategy.2 k (x k) ⟨hx.1 k, hx.2 k⟩]
    exact max_eq_left (hx.1 k)
  have h3 : IsSecondPriceEquilibrium problemValuations (fun _ t => t) := by
    intro x hx i d hd
    have := h x hx i d hd
    rwa [hbid x hx] at this
  have h4 : IsSecondPriceEfficient problemValuations (fun _ t => t) := by
    intro x hx i hi
    exact h' x hx i (by rw [hbid x hx]; exact hi)
  refine ⟨(twoBidder_equilibrium h2 _ _).2 ?_, (twoBidder_efficient h2 _ _).2 ?_, h3, h4⟩
  · intro x hx i d hd
    have hb : (fun k => max (x k) 0) = fun k => x k := funext fun k => max_eq_left (hx.1 k)
    rw [hb]
    exact h3 x hx i d hd
  · intro x hx i hi
    have hb : (fun k => max (x k) 0) = fun k => x k := funext fun k => max_eq_left (hx.1 k)
    rw [hb] at hi
    exact h4 x hx i hi

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 9.3: an efficient equilibrium without break-even conditions

Krishna, *Auction Theory*, p. 142. Bidders are numbered from `0`. The values are
`v_1 = x_1 + (2/3) x_2 + (2/3) x_3`, `v_2 = x_2` and `v_3 = x_3`, with signals in `[0, 1]`.

* `example_9_3_no_break_even`: the average crossing condition fails, and the break-even conditions
  have no solution at any price `p > 0`.
* `example_9_3`: the wait-and-see strategy of bidder 1, with bidders 2 and 3 dropping out at their
  values, is an efficient ex post equilibrium. While all are active, bidder 1 stays until the price
  `2`; after an exit at `p` he stays until `3 x_1 + 2 p`.
* `example_9_3_printed`, `example_9_3_printed_false`: the book lets bidder 1 leave at the price `1`
  while all are active, and caps the second price at `1`. This works if `x_2, x_3 < 1`, but it is
  neither efficient nor an equilibrium at the signals `(1, 1, 1)`.
-/

namespace Krishna.EnglishEfficiency

/-! ### One round with a single leaver -/

/-- If one active bidder plans to leave before all other active bidders, he is the only one to
leave. -/
theorem leavers_eq_singleton {ι : Type*} {s : ι → ExitPlan ι} {σ : ClockState ι} {l : ι}
    (hl : l ∈ σ.active) (h : ∀ i ∈ σ.active, i ≠ l → plannedExit s σ l < plannedExit s σ i) :
    leavers s σ = {l} ∧ nextExit s σ = plannedExit s σ l := by
  obtain ⟨m, hm⟩ := leavers_nonempty s (σ := σ) ⟨l, hl⟩
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
  have hle := nextExit_le s hl
  have hml : m = l := by
    by_contra hne
    linarith [h m hm1 hne]
  rw [hml] at hm2
  refine ⟨?_, hm2.symm⟩
  ext i
  rw [leavers, Finset.mem_filter, Finset.mem_singleton, ← hm2]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact absurd h2 (h i h1 hne).ne'
  · rintro rfl
    exact ⟨hl, rfl⟩

/-! ### The valuations -/

/-- The valuations of Example 9.3 (Krishna, p. 142). -/
noncomputable def waitValuations : Valuations (Fin 3) :=
  Valuations.linear ![![1, 2/3, 2/3], ![0, 1, 0], ![0, 0, 1]] (fun _ => 1) (fun _ => one_pos)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp <;> norm_num)
    (fun i => by fin_cases i <;> simp)

/-- The formulas of Example 9.3. -/
theorem waitValuations_v (x : Fin 3 → ℝ) :
    waitValuations.v 0 x = x 0 + 2/3 * x 1 + 2/3 * x 2 ∧ waitValuations.v 1 x = x 1 ∧
      waitValuations.v 2 x = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [waitValuations, Valuations.linear, Fin.sum_univ_three]

/-- The values in terms of the names `k`, `l` of bidders 2 and 3 in either order. -/
theorem waitValuations_v' (x : Fin 3 → ℝ) {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) :
    waitValuations.v 0 x = x 0 + 2/3 * x k + 2/3 * x l ∧ waitValuations.v k x = x k := by
  obtain ⟨h1, h2, h3⟩ := waitValuations_v x
  fin_cases k <;> fin_cases l <;> simp_all
  ring

/-- **Example 9.3, the break-even conditions** (Krishna, p. 142). The average crossing condition is
violated. There is no solution of the break-even conditions at any price `p > 0`: equal values
require `x_1 = -p / 3`. -/
theorem example_9_3_no_break_even :
    ¬ waitValuations.AverageCrossing ∧
      ∀ p : ℝ, 0 < p → ¬ ∃ z ∈ waitValuations.box, ∀ i, waitValuations.v i z = p := by
  constructor
  · intro h
    have := h Finset.univ 0 waitValuations.zero_mem
      (fun l _ k => by rw [waitValuations.v_zero, waitValuations.v_zero]) 0 (Finset.mem_univ 0) 1
      (Finset.mem_univ 1) (by decide)
    rw [lt_average_iff Finset.univ_nonempty, Fin.sum_univ_three] at this
    simp only [waitValuations, Valuations.linear, Finset.card_univ, Fintype.card_fin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    norm_num at this
  · rintro p hp ⟨z, hz, h⟩
    obtain ⟨h1, h2, h3⟩ := waitValuations_v z
    rw [h] at h1 h2 h3
    have := hz.1 0
    simp only [Pi.zero_apply] at this
    linarith

/-! ### Wait-and-see plans -/

/-- The plans of Example 9.3 at the signals `x`. Bidders 2 and 3 leave at their values. Bidder 1
plans to leave at `K`, which exceeds these values, while all are active. When only bidder `k` is
left with him and `l` has left at `x_l`, his plan compares with `x_k` as `3 x_1 + 2 x_l` does. -/
structure WaitPlans (x : Fin 3 → ℝ) (s : Fin 3 → ExitPlan (Fin 3)) : Prop where
  private_plan : ∀ k, k ≠ 0 → s k = fun _ _ => x k
  wait : ∀ k, k ≠ 0 → x k < s 0 Finset.univ 0
  see : ∀ k l, k ≠ 0 → l ≠ 0 → k ≠ l → ∀ q : Fin 3 → ℝ, q l = x l → q 0 = 0 → q k = 0 →
    (x k < s 0 {0, k} q ↔ x k < 3 * x 0 + 2 * x l) ∧
      (s 0 {0, k} q < x k ↔ 3 * x 0 + 2 * x l < x k)

/-- Among bidders 2 and 3 the one with the lower value does not win. -/
theorem WaitPlans.lower_loses {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : 0 ≤ x) {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) (hlt : x l < x k) :
    leavers s (clockInit (Fin 3)) = {l} ∧ nextExit s (clockInit (Fin 3)) = x l ∧
      ¬ IsOver s (clockInit (Fin 3)) := by
  have hkl : k ≠ l := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hpl : ∀ i, i ≠ 0 → plannedExit s (clockInit (Fin 3)) i = x i := fun i hi => by
    rw [plannedExit, hs.private_plan i hi]; exact max_eq_left (hx i)
  have hp0 : x l < plannedExit s (clockInit (Fin 3)) 0 :=
    (hs.wait l hl).trans_le (le_max_left _ _)
  have h := leavers_eq_singleton (s := s) (σ := clockInit (Fin 3)) (Finset.mem_univ l)
    fun i _ hi => by
      rw [hpl l hl]
      by_cases hi0 : i = 0
      · rw [hi0]; exact hp0
      · rw [hpl i hi0]
        have : i = k := by omega
        rw [this]; exact hlt
  refine ⟨h.1, h.2.trans (hpl l hl), ?_⟩
  rintro (h1 | h1)
  · have : (clockInit (Fin 3)).active.card = 3 := rfl
    omega
  · rw [h.1] at h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton] at h2
    exact absurd h2 (by decide)

/-- Bidder 1 does not win when his value is below that of bidder 2 or bidder 3. -/
theorem WaitPlans.zero_loses {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : 0 ≤ x) {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) (hle : x l ≤ x k)
    (hv : waitValuations.v 0 x < x k) : 0 ∉ winners s := by
  rw [(waitValuations_v' x hk hl hkl).1] at hv
  have h0 := hx 0
  have h1 := hx k
  simp only [Pi.zero_apply] at h0 h1
  have hlt : x l < x k := by linarith
  obtain ⟨e1, e2, e3⟩ := hs.lower_loses hx hk hl hlt
  have hst : clockStage s 1 = clockStep s (clockInit (Fin 3)) := clockStage_succ s 0
  rw [clockStep_not_over e3, e1, e2] at hst
  have hact : (Finset.univ : Finset (Fin 3)) \ {l} = {0, k} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_insert]
    omega
  set σ := clockStage s 1 with hσ
  have hA : σ.active = {0, k} := by rw [hst]; exact hact
  have hq : ∀ i, σ.exits i = if i = l then x l else 0 := by
    intro i; rw [hst]; simp [clockInit]
  have hcl : σ.clock = x l := by rw [hst]
  have hpk : plannedExit s σ k = x k := by
    rw [plannedExit, hs.private_plan k hk, hcl]; exact max_eq_left hle
  have hp0 : plannedExit s σ 0 < x k := by
    rw [plannedExit, hcl, hA]
    refine max_lt (((hs.see k l hk hl hkl σ.exits ?_ ?_ ?_).2).2 (by linarith)) hlt
    · rw [hq]; simp
    · rw [hq]; simp [hl.symm]
    · rw [hq]; simp [hkl]
  have h := leavers_eq_singleton (s := s) (σ := σ) (l := 0) (by rw [hA]; simp) fun i hi hi0 => by
    rw [hA] at hi
    have : i = k := by simpa [hi0] using hi
    rw [this, hpk]; exact hp0
  refine notMem_winners (n := 1) (by rw [← hσ, h.1]; simp) ?_
  rw [← hσ]
  have hcard : σ.active.card = 2 := by rw [hA]; exact Finset.card_pair hk.symm
  rintro (h1 | h1)
  · omega
  · rw [h.1] at h1
    rw [← h1] at hcard
    simp at hcard

/-- Bidder 1 wins alone when his value exceeds the others'. -/
theorem WaitPlans.zero_wins {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : 0 ≤ x) (hv : ∀ k, k ≠ 0 → x k < waitValuations.v 0 x) : winners s = {0} := by
  have hreg : RegularPlans {0} x s :=
    regularPlans_const fun i hi => hs.private_plan i (by simpa using hi)
  refine hreg.wins hx fun A q hA h0 hq hq0 _ t _ hex => ?_
  obtain ⟨k, hk, rfl⟩ := hex
  obtain ⟨hkA, hk0⟩ := Finset.mem_sdiff.1 hk
  have hk0 : k ≠ 0 := by simpa using hk0
  by_cases hun : A = Finset.univ
  · have : q = 0 := by
      funext i; exact hq0 i (hun ▸ Finset.mem_univ i)
    rw [hun, this]
    exact hs.wait k hk0
  · obtain ⟨l, hl⟩ : ∃ l, l ∉ A := by
      by_contra h
      push Not at h
      exact hun (Finset.eq_univ_iff_forall.2 h)
    have hl0 : l ≠ 0 := fun h => hl (h ▸ h0)
    have hkl : k ≠ l := fun h => hl (h ▸ hkA)
    have hA2 : A = {0, k} := by
      ext i
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        have : i ≠ l := fun h => hl (h ▸ hi)
        omega
      · rintro (rfl | rfl)
        · exact h0
        · exact hkA
    rw [hA2]
    refine ((hs.see k l hk0 hl0 hkl q (hq l hl) (hq0 0 h0) (hq0 k hkA)).1).2 ?_
    have := hv k hk0
    rw [(waitValuations_v' x hk0 hl0 hkl).1] at this
    linarith

/-- Wait-and-see plans allot the object to a bidder with a maximal value. -/
theorem WaitPlans.maximal {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : 0 ≤ x) {i : Fin 3} (hi : i ∈ winners s) : IsMaximal waitValuations.v x i := by
  have hval : ∀ k, k ≠ 0 → waitValuations.v k x = x k := by
    intro k hk
    obtain ⟨-, h2, h3⟩ := waitValuations_v x
    fin_cases k
    · exact absurd rfl hk
    · exact h2
    · exact h3
  by_cases hi0 : i = 0
  · subst hi0
    intro k
    by_cases hk : k = 0
    · rw [hk]
    rw [hval k hk]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨l, hl, hkl⟩ : ∃ l : Fin 3, l ≠ 0 ∧ k ≠ l := by
      fin_cases k
      · exact absurd rfl hk
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    rcases le_total (x l) (x k) with h | h
    · exact hs.zero_loses hx hk hl hkl h hlt hi
    · exact hs.zero_loses hx hl hk hkl.symm h (hlt.trans_le h) hi
  · intro k
    rw [hval i hi0]
    have hother : ∀ l, l ≠ 0 → x l ≤ x i := by
      intro l hl
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨e1, -, e3⟩ := hs.lower_loses hx hl hi0 hlt
      exact notMem_winners (n := 0) (by rw [clockStage_zero, e1]; simp)
        (by rw [clockStage_zero]; exact e3) hi
    by_cases hk : k = 0
    · subst hk
      by_contra hlt
      rw [not_le] at hlt
      have := hs.zero_wins hx fun l hl => (hother l hl).trans_lt hlt
      rw [this] at hi
      exact hi0 (by simpa using hi)
    · rw [hval k hk]; exact hother k hk

/-- No plan is better for bidder 1 than to wait and see. -/
theorem WaitPlans.optimal {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : x ∈ waitValuations.box) (i : Fin 3) (d : ExitPlan (Fin 3)) :
    englishPayoff waitValuations x (Function.update s i d) i ≤ englishPayoff waitValuations x s i
      := by
  have hx0 : (0 : Fin 3 → ℝ) ≤ x := hx.1
  by_cases hi0 : i = 0
  swap
  · have hv : waitValuations.v i x = x i := by
      obtain ⟨-, h2, h3⟩ := waitValuations_v x
      fin_cases i
      · exact absurd rfl hi0
      · exact h2
      · exact h3
    exact stay_until_value_optimal waitValuations (hx0 i) hv (hs.private_plan i hi0) d
  subst hi0
  obtain ⟨k, l, hk, hl, hkl, hle⟩ : ∃ k l : Fin 3, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ x l ≤ x k := by
    rcases le_total (x 1) (x 2) with h | h
    · exact ⟨2, 1, by decide, by decide, by decide, h⟩
    · exact ⟨1, 2, by decide, by decide, by decide, h⟩
  have hprice : ∀ s' : Fin 3 → ExitPlan (Fin 3), (∀ i, i ≠ 0 → s' i = s i) → 0 ∈ winners s' →
      salePrice s' = x k := by
    intro s' hs' hw
    have hreg : RegularPlans {0} x s' := regularPlans_const fun i hi => by
      have hi' : i ≠ 0 := by simpa using hi
      rw [hs' i hi', hs.private_plan i hi']
    obtain ⟨h1, m, hm, h2⟩ := hreg.price hx0 (by simp) hw
    refine le_antisymm ?_ (h1 k hk)
    rw [h2]
    have : m = k ∨ m = l := by omega
    rcases this with rfl | rfl
    · exact le_rfl
    · exact hle
  have hnn : 0 ≤ englishPayoff waitValuations x s 0 := by
    by_cases hw : 0 ∈ winners s
    · simp only [englishPayoff, hw, ↓reduceIte]
      rw [hprice s (fun _ _ => rfl) hw]
      refine div_nonneg (sub_nonneg.2 ?_) (Nat.cast_nonneg _)
      by_contra hlt
      exact hs.zero_loses hx0 hk hl hkl hle (not_le.1 hlt) hw
    · simp only [englishPayoff, hw, ↓reduceIte, le_refl]
  by_cases hw : 0 ∈ winners (Function.update s 0 d)
  swap
  · refine le_trans (le_of_eq ?_) hnn
    simp only [englishPayoff, hw, ↓reduceIte]
  have hp' := hprice _ (fun i hi => Function.update_of_ne hi d s) hw
  by_cases hv : waitValuations.v 0 x ≤ x k
  · refine le_trans ?_ hnn
    simp only [englishPayoff, hw, ↓reduceIte]
    rw [hp']
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  · rw [not_le] at hv
    have hwin := hs.zero_wins hx0 fun m hm => by
      have : m = k ∨ m = l := by omega
      rcases this with rfl | rfl
      · exact hv
      · exact hle.trans_lt hv
    have hw0 : 0 ∈ winners s := by rw [hwin]; simp
    simp only [englishPayoff, hw, hw0, ↓reduceIte]
    rw [hp', hprice s (fun _ _ => rfl) hw0, hwin, Finset.card_singleton, Nat.cast_one, div_one]
    refine div_le_self (by linarith) ?_
    exact_mod_cast Finset.card_pos.2 ⟨0, hw⟩

/-! ### Example 9.3 -/

/-- The wait-and-see equilibrium of Example 9.3 (Krishna, p. 142). Bidders 2 and 3 leave at their
values. Bidder 1 stays until the price `2`, which is never reached, while all are active; after an
exit at the price `p` he stays until `3 x_1 + 2 p`. (The exit prices of active bidders are recorded
as `0`.) -/
noncomputable def waitAndSee (i : Fin 3) (t : ℝ) : ExitPlan (Fin 3) := fun A q =>
  if i = 0 then if A = Finset.univ then 2 else 3 * t + 2 * (q 1 + q 2) else t

/-- The strategies as printed: bidder 1 stays until the price `1` while all are active, and then
until `min {3 x_1 + 2 p, 1}`. -/
noncomputable def waitAndSeePrinted (i : Fin 3) (t : ℝ) : ExitPlan (Fin 3) := fun A q =>
  if i = 0 then if A = Finset.univ then 1 else min (3 * t + 2 * (q 1 + q 2)) 1 else t

/-- The two active bidders `0` and `k` are not all bidders. -/
theorem pair_ne_univ (k : Fin 3) : ({0, k} : Finset (Fin 3)) ≠ Finset.univ := by
  revert k; decide

/-- The recorded exit prices add up to that of the bidder who left. -/
theorem exits_add {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) {q : Fin 3 → ℝ} {y : ℝ}
    (h1 : q l = y) (h2 : q k = 0) : q 1 + q 2 = y := by
  fin_cases k <;> fin_cases l <;> simp_all

/-- **Example 9.3** (Krishna, p. 142). The wait-and-see strategies form an efficient ex post
equilibrium of the English auction, although the break-even conditions have no solution
(`example_9_3_no_break_even`). -/
theorem example_9_3 :
    IsExPostEquilibrium waitValuations waitAndSee ∧ IsEfficient waitValuations waitAndSee := by
  have key : ∀ x ∈ waitValuations.box, WaitPlans x (plansAt waitAndSee x) := by
    intro x hx
    refine ⟨fun k hk => ?_, fun k _ => ?_, fun k l hk hl hkl q h1 _ h3 => ?_⟩
    · funext A q; simp only [plansAt, waitAndSee, hk, ↓reduceIte]
    · have : x k ≤ 1 := hx.2 k
      simp only [plansAt, waitAndSee, ↓reduceIte]
      linarith
    · simp only [plansAt, waitAndSee, pair_ne_univ, ↓reduceIte]
      rw [exits_add hk hl hkl h1 h3]
      exact ⟨Iff.rfl, Iff.rfl⟩
  exact ⟨fun x hx i d => (key x hx).optimal hx i d, fun x hx i hi => (key x hx).maximal hx.1 hi⟩

/-- **Example 9.3 with the printed strategies** (Krishna, p. 142). They are optimal against each
other, and the outcome is efficient, at all signals with `x_2 < 1` and `x_3 < 1`. -/
theorem example_9_3_printed {x : Fin 3 → ℝ} (hx : x ∈ waitValuations.box) (h1 : x 1 < 1)
    (h2 : x 2 < 1) :
    (∀ i d, englishPayoff waitValuations x (Function.update (plansAt waitAndSeePrinted x) i d) i ≤
      englishPayoff waitValuations x (plansAt waitAndSeePrinted x) i) ∧
      ∀ i ∈ winners (plansAt waitAndSeePrinted x), IsMaximal waitValuations.v x i := by
  have hlt : ∀ k : Fin 3, k ≠ 0 → x k < 1 := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · exact h1
    · exact h2
  have key : WaitPlans x (plansAt waitAndSeePrinted x) := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k l hk hl hkl q h1 _ h3 => ?_⟩
    · funext A q; simp only [plansAt, waitAndSeePrinted, hk, ↓reduceIte]
    · simp only [plansAt, waitAndSeePrinted, ↓reduceIte]
      exact hlt k hk
    · simp only [plansAt, waitAndSeePrinted, pair_ne_univ, ↓reduceIte]
      rw [exits_add hk hl hkl h1 h3]
      exact ⟨⟨fun h => (lt_min_iff.1 h).1, fun h => lt_min h (hlt k hk)⟩,
        ⟨fun h => (min_lt_iff.1 h).resolve_right (not_lt.2 (hlt k hk).le),
          fun h => min_lt_of_left_lt h⟩⟩
  exact ⟨fun i d => key.optimal hx i d, fun i hi => key.maximal hx.1 hi⟩

/-- **Example 9.3 is false as printed at the highest signals** (Krishna, p. 142). At `(1, 1, 1)` the
printed strategies let all three bidders leave at the price `1`. The object may go to bidder 2,
whose value is `1`, although bidder 1 has the value `7/3`; and bidder 1 would gain by staying. -/
theorem example_9_3_printed_false :
    ¬ IsEfficient waitValuations waitAndSeePrinted ∧
      ¬ IsExPostEquilibrium waitValuations waitAndSeePrinted := by
  set x : Fin 3 → ℝ := fun _ => 1 with hxdef
  have hx : x ∈ waitValuations.box := ⟨fun _ => zero_le_one, fun _ => le_rfl⟩
  set s := plansAt waitAndSeePrinted x with hs
  have hpl : ∀ i, plannedExit s (clockInit (Fin 3)) i = 1 := by
    intro i
    have : s i Finset.univ 0 = 1 := by simp [hs, plansAt, waitAndSeePrinted, hxdef]
    change max (s i Finset.univ 0) 0 = 1
    rw [this]; exact max_eq_left zero_le_one
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  have hnext : nextExit s (clockInit (Fin 3)) = 1 := by
    obtain ⟨m, hm⟩ := leavers_nonempty s (σ := clockInit (Fin 3)) hne
    rw [← (Finset.mem_filter.1 hm).2, hpl]
  have hlv : leavers s (clockInit (Fin 3)) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => (hpl i).trans hnext.symm
  have ho : IsOver s (clockStage s 0) := Or.inr hlv
  have hw : winners s = Finset.univ := winners_eq_of_over ho
  have hcard : ¬ (clockStage s 0).active.card ≤ 1 := by
    change ¬ (Finset.univ : Finset (Fin 3)).card ≤ 1; decide
  have hp : salePrice s = 1 := by
    rw [salePrice_eq_of_over ho]
    simp only [hcard, ↓reduceIte]
    exact hnext
  have hv0 : waitValuations.v 0 x = 7/3 := by
    rw [(waitValuations_v x).1]; norm_num [hxdef]
  have hv1 : waitValuations.v 1 x = 1 := (waitValuations_v x).2.1
  constructor
  · intro h
    have := h x hx 1 (by rw [← hs, hw]; exact Finset.mem_univ 1) 0
    rw [hv0, hv1] at this
    norm_num at this
  · intro h
    have h1 := h x hx 0 fun _ _ => 2
    rw [← hs] at h1
    set s' := Function.update s 0 fun _ _ => (2 : ℝ) with hs'
    have hreg : RegularPlans {0} x s' := regularPlans_const fun i hi => by
      have hi' : i ≠ 0 := by simpa using hi
      rw [hs', Function.update_of_ne hi']
      funext A q
      simp only [hs, plansAt, waitAndSeePrinted, hi', ↓reduceIte]
    have hwin : winners s' = {0} := hreg.wins (fun _ => zero_le_one) fun A q _ _ _ _ _ t _ hex => by
      obtain ⟨i, -, rfl⟩ := hex
      rw [hs', Function.update_self]
      exact one_lt_two
    have h0 : (0 : Fin 3) ∈ winners s' := by rw [hwin]; simp
    obtain ⟨-, k, -, hk⟩ := hreg.price (fun _ => zero_le_one) (by simp) h0
    have h0' : (0 : Fin 3) ∈ winners s := by rw [hw]; exact Finset.mem_univ 0
    simp only [englishPayoff, h0, h0', ↓reduceIte] at h1
    rw [hk, hwin, hp, hw, hv0] at h1
    simp only [hxdef, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    norm_num at h1

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The order in which bidders drop out

Krishna, *Auction Theory*, Section 9.6, p. 141. In general the bidder who drops out first need not
have the lowest value (Example 9.2). He does have the lowest value among the active bidders, at
every stage of the break-even equilibrium,

* if values are separable into private and common components (`claim_9_6_separable`), and
* in the symmetric model (`claim_9_6_symmetric`): `v_i(x)` depends on `x_i` and symmetrically on the
  signals of the others, and a signal affects its owner more than the others, at every profile.
  Such valuations satisfy the average crossing condition (`symmetric_averageCrossing`).
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At every stage of the break-even equilibrium, those who leave are the active bidders with the
lowest exit prices on the break-even path that ends at the signals `x`. -/
theorem leavers_lowest_exit {V : Valuations ι} (H : HasBreakEvenPaths V) {x : ι → ℝ}
    (hx : x ∈ V.box) (n : ℕ) {i k : ι}
    (hi : i ∈ leavers (plansAt (breakEvenStrategy V) x)
      (clockStage (plansAt (breakEvenStrategy V) x) n))
    (hk : k ∈ (clockStage (plansAt (breakEvenStrategy V) x) n).active) :
    exitTime V x i (x i) ≤ exitTime V x k (x k) := by
  have hreg : RegularPlans ∅ (fun i => exitTime V x i (x i)) (plansAt (breakEvenStrategy V) x) := by
    have := breakEvenStrategy_regular H (J := ∅) hx
      (s := plansAt (breakEvenStrategy V) x) fun i _ => rfl
    rwa [capsWith_empty] at this
  have hσ := (hreg.stage (fun i => exitTime_nonneg i _) (by simp) n).resolve_right
    fun h => h (Finset.empty_subset _)
  by_cases hc : 2 ≤ (clockStage (plansAt (breakEvenStrategy V) x) n).active.card
  · obtain ⟨hmin, hiff⟩ := hreg.leavers hσ hc (by simp) fun i _ => Finset.notMem_empty i
    exact ((hiff i).1 hi).2.trans_le (hmin k (Finset.mem_sdiff.2 ⟨hk, Finset.notMem_empty k⟩))
  · rw [Finset.card_le_one.1 (by omega) i (leavers_subset _ _ hi) k hk]

omit [DecidableEq ι] in
/-- When the path with caps `x` reaches the exit price `p` of bidder `i`, the values of `i` and of
every bidder `k` with a later exit equal `p`, and `i` has reached his signal. -/
theorem values_at_exit {V : Valuations ι} (H : HasBreakEvenPaths V) {x : ι → ℝ} (hx : x ∈ V.box)
    {i k : ι} (h : exitTime V x i (x i) ≤ exitTime V x k (x k)) :
    ∃ z ∈ V.box, z ≤ x ∧ z i = x i ∧ V.v i z = exitTime V x i (x i) ∧
      V.v k z = exitTime V x i (x i) ∧ ∀ l, V.v l z ≤ exitTime V x i (x i) := by
  have h0 := exitTime_nonneg (V := V) (c := x) i (x i)
  have hs := breakEvenPath_spec H hx h0
  refine ⟨_, breakEvenPath_mem H hx h0, hs.2.1, breakEvenPath_exitTime H hx (hx.1 i) le_rfl,
    v_exitTime H hx le_rfl, ?_, fun l => (hs.2.2 l).1⟩
  rcases h.lt_or_eq with hlt | heq
  · exact (hs.2.2 k).2 ((lt_exitTime_iff H hx le_rfl h0).1 hlt)
  · rw [heq]; exact v_exitTime H hx le_rfl

/-! ### Separable values -/

/-- **Separable values: bidders drop out in the order of their values** (Krishna, p. 141). -/
theorem claim_9_6_separable (V : Valuations ι) {u u' : ι → ℝ → ℝ} {w : (ι → ℝ) → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i) + w x)
    (hu : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), HasDerivWithinAt (u i) (u' i t) (Set.Icc 0 (V.ω i)) t)
    (hpos : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), 0 < u' i t) {x : ι → ℝ} (hx : x ∈ V.box) (n : ℕ)
    {i k : ι}
    (hi : i ∈ leavers (plansAt (breakEvenStrategy V) x)
      (clockStage (plansAt (breakEvenStrategy V) x) n))
    (hk : k ∈ (clockStage (plansAt (breakEvenStrategy V) x) n).active) :
    V.v i x ≤ V.v k x := by
  have H := averageCrossing_hasBreakEvenPaths (separable_averageCrossing V hv hu hpos)
  obtain ⟨z, hz, hzx, hzi, h1, h2, -⟩ := values_at_exit H hx (leavers_lowest_exit H hx n hi hk)
  have hmono : MonotoneOn (u k) (Set.Icc 0 (V.ω k)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := u' k) (convex_Icc _ _)
      (fun t ht => (hu k t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · exact (hu k t (interior_subset ht)).mono interior_subset
    · exact (hpos k t (interior_subset ht)).le
  have h3 := hmono ⟨hz.1 k, hz.2 k⟩ ⟨hx.1 k, hx.2 k⟩ (hzx k)
  rw [hv i z hz, hzi] at h1
  rw [hv k z hz] at h2
  rw [hv i x hx, hv k x hx]
  linarith

/-! ### The symmetric model -/

/-- **Symmetric valuations** (Krishna, p. 141): signals have the same range, and renaming the
bidders renames the values: `v_{e(i)}(x) = v_i(x ∘ e)` for every permutation `e`. Equivalently,
`v_i(x) = u(x_i, x_{-i})` with the same `u` for all, symmetric in `x_{-i}`. -/
def IsSymmetric (V : Valuations ι) : Prop :=
  (∀ i j, V.ω i = V.ω j) ∧
    ∀ (e : Equiv.Perm ι) (i : ι), ∀ x ∈ V.box, V.v (e i) x = V.v i (x ∘ e)

/-- Strict single crossing at all signal profiles, not only where the values are maximal. -/
def CrossingEverywhere (V : Valuations ι) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ V.box, V.dv i j x < V.dv j j x

omit [Fintype ι] in
/-- Exchanging two equal coordinates changes nothing. -/
theorem comp_swap_eq {x : ι → ℝ} {i k : ι} (h : x i = x k) : x ∘ Equiv.swap i k = x := by
  funext l
  rw [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

omit [DecidableEq ι] in
/-- Equal signals give equal values. -/
theorem IsSymmetric.eq_of_eq {V : Valuations ι} (hS : IsSymmetric V) {x : ι → ℝ} (hx : x ∈ V.box)
    {i k : ι} (h : x i = x k) : V.v k x = V.v i x := by
  classical
  have := hS.2 (Equiv.swap i k) i x hx
  rwa [Equiv.swap_apply_left, comp_swap_eq h] at this

omit [DecidableEq ι] in
/-- The bidder with the higher signal has the higher value. -/
theorem IsSymmetric.lt_of_lt {V : Valuations ι} (hS : IsSymmetric V) (hC : CrossingEverywhere V)
    {x : ι → ℝ} (hx : x ∈ V.box) {i k : ι} (h : x i < x k) : V.v i x < V.v k x := by
  classical
  have hik : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
  have hmem : ∀ t ∈ Set.Icc (x i) (x k), t ∈ Set.Icc 0 (V.ω k) := fun t ht =>
    ⟨(hx.1 i).trans ht.1, ht.2.trans (hx.2 k)⟩
  have hbox : ∀ t ∈ Set.Icc (x i) (x k), Function.update x k t ∈ V.box := fun t ht =>
    Valuations.update_mem_Icc hx (hmem t ht)
  have hder : ∀ l, ∀ t ∈ Set.Icc (x i) (x k), HasDerivWithinAt
      (fun t => V.v l (Function.update x k t)) (V.dv l k (Function.update x k t))
      (Set.Icc 0 (V.ω k)) t := by
    intro l t ht
    have := V.equation_9_2 l k (hbox t ht)
    simpa using this
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope
    (fun t => V.v k (Function.update x k t) - V.v i (Function.update x k t))
    (fun t => V.dv k k (Function.update x k t) - V.dv i k (Function.update x k t)) h
    (fun t ht => ((hder k t ht).sub (hder i t ht)).continuousWithinAt.mono hmem) fun t ht => by
      have ht' := Set.Ioo_subset_Icc_self ht
      refine ((hder k t ht').sub (hder i t ht')).hasDerivAt (Icc_mem_nhds ?_ ?_)
      · exact (hx.1 i).trans_lt ht.1
      · exact ht.2.trans_le (hx.2 k)
  have hpos := sub_pos.2 (hC i k hik _ (hbox c (Set.Ioo_subset_Icc_self hc)))
  rw [hc', lt_div_iff₀ (sub_pos.2 h), zero_mul] at hpos
  have heq := hS.eq_of_eq (hbox (x i) ⟨le_rfl, h.le⟩) (i := i) (k := k) (by
    rw [Function.update_of_ne hik, Function.update_self])
  rw [Function.update_eq_self] at hpos
  linarith

omit [DecidableEq ι] in
/-- **The symmetric model satisfies the average crossing condition**, provided a signal always
affects its owner more than the others. -/
theorem symmetric_averageCrossing {V : Valuations ι} (hS : IsSymmetric V)
    (hC : CrossingEverywhere V) : V.AverageCrossing := by
  classical
  intro A x hx hA i hi j hj hij
  rw [lt_average_iff ⟨i, hi⟩, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  have hsig : ∀ k ∈ A, x i = x k := by
    intro k hk
    rcases lt_trichotomy (x i) (x k) with h | h | h
    · exact absurd (hA i hi k) (not_le.2 (hS.lt_of_lt hC hx h))
    · exact h
    · exact absurd (hA k hk i) (not_le.2 (hS.lt_of_lt hC hx h))
  refine Finset.sum_lt_sum (fun k hk => ?_) ⟨j, hj, hC i j hij x hx⟩
  by_cases hkj : k = j
  · rw [hkj]; exact (hC i j hij x hx).le
  refine le_of_eq (V.dv_unique hx ?_)
  refine (V.equation_9_2 k j hx).congr (fun t ht => ?_) ?_
  · refine (hS.eq_of_eq (Valuations.update_mem_Icc hx ht) ?_).symm
    rw [Function.update_of_ne hij, Function.update_of_ne hkj, hsig k hk]
  · rw [Function.update_eq_self]
    exact (hS.eq_of_eq hx (hsig k hk)).symm

/-- **The symmetric model: bidders drop out in the order of their values** (Krishna, p. 141). -/
theorem claim_9_6_symmetric {V : Valuations ι} (hS : IsSymmetric V) (hC : CrossingEverywhere V)
    {x : ι → ℝ} (hx : x ∈ V.box) (n : ℕ) {i k : ι}
    (hi : i ∈ leavers (plansAt (breakEvenStrategy V) x)
      (clockStage (plansAt (breakEvenStrategy V) x) n))
    (hk : k ∈ (clockStage (plansAt (breakEvenStrategy V) x) n).active) :
    V.v i x ≤ V.v k x := by
  have hV := symmetric_averageCrossing hS hC
  have H := averageCrossing_hasBreakEvenPaths hV
  obtain ⟨z, hz, hzx, hzi, h1, h2, -⟩ := values_at_exit H hx (leavers_lowest_exit H hx n hi hk)
  have hzk : z i = z k := by
    rcases lt_trichotomy (z i) (z k) with h | h | h
    · exact absurd (h1.trans h2.symm) (hS.lt_of_lt hC hz h).ne
    · exact h
    · exact absurd (h2.trans h1.symm) (hS.lt_of_lt hC hz h).ne
  rcases (hzi ▸ hzk ▸ hzx k : x i ≤ x k).lt_or_eq with h | h
  · exact (hS.lt_of_lt hC hx h).le
  · exact (hS.eq_of_eq hx h).ge

/-- Three bidders with `v_i(x) = x_i + (1/3) (x_1 + x_2 + x_3)`: a symmetric model with
interdependent values. -/
noncomputable def symmetricValuations : Valuations (Fin 3) :=
  Valuations.linear (fun i j => (if i = j then 1 else 0) + 1/3) (fun _ => 1) (fun _ => one_pos)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp; norm_num)

/-- The hypotheses of `claim_9_6_symmetric` can be satisfied. -/
theorem symmetricValuations_symmetric :
    IsSymmetric symmetricValuations ∧ CrossingEverywhere symmetricValuations := by
  refine ⟨⟨fun _ _ => rfl, fun e i x _ => ?_⟩, fun i j hij x _ => ?_⟩
  · simp only [symmetricValuations, Valuations.linear, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    rw [Equiv.sum_comp e fun j => 1/3 * x j]
  · simp only [symmetricValuations, Valuations.linear, hij, ↓reduceIte]
    norm_num

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 9.1: single crossing is not sufficient with three bidders

Krishna, *Auction Theory*, pp. 133-134. Bidders are numbered from `0`. The values are
`v_1 = x_1 + 2 x_2 x_3 + α (x_2 + x_3)`, `v_2 = x_1 / 2 + x_2` and `v_3 = x_3`, with signals in
`[0, 1]`.

* `example_9_1_singleCrossing`: the single crossing condition holds for `0 < α < 1/18`.
* `example_9_1`: then no profile of strategies whatever, monotone or not, equilibrium or not, is
  efficient. The proof uses only the plans while all bidders are active.
* `example_9_1_printed_false`: the book asks only for `α < 1/18`; for `α = 0` the single crossing
  condition fails. (For `α < 0` the values are not nondecreasing in the signals.)
* `example_9_1_average`: the average crossing condition fails.
-/

namespace Krishna.EnglishEfficiency

/-- The valuations of Example 9.1 (Krishna, p. 133). -/
noncomputable def productValuations (α : ℝ) (hα : 0 ≤ α) : Valuations (Fin 3) where
  ω _ := 1
  ω_pos _ := one_pos
  v := ![fun x => x 0 + 2 * (x 1 * x 2) + α * (x 1 + x 2), fun x => 1/2 * x 0 + x 1, fun x => x 2]
  dv := ![![fun _ => 1, fun x => 2 * x 2 + α, fun x => 2 * x 1 + α],
    ![fun _ => 1/2, fun _ => 1, fun _ => 0], ![fun _ => 0, fun _ => 0, fun _ => 1]]
  hasFDeriv i x _ := by
    have h : ∀ j : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ => x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x :=
      fun j => hasFDerivAt_apply j x
    refine HasFDerivAt.hasFDerivWithinAt ?_
    fin_cases i
    · refine (((h 0).add (((h 1).mul (h 2)).const_mul 2)).add
        (((h 1).add (h 2)).const_mul α)).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
      ring
    · refine (((h 0).const_mul (1/2)).add (h 1)).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
    · refine (h 2).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
  dv_cont i j := by
    refine Continuous.continuousOn ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · change Continuous fun x : Fin 3 → ℝ => 2 * x 2 + α
      fun_prop
    · change Continuous fun x : Fin 3 → ℝ => 2 * x 1 + α
      fun_prop
    all_goals exact continuous_const
  v_zero i := by fin_cases i <;> simp
  dv_nonneg i j x hx := by
    have h1 := hx.1 1
    have h2 := hx.1 2
    simp only [Pi.zero_apply] at h1 h2
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  dv_own_pos i x _ := by fin_cases i <;> simp

/-- The formulas of Example 9.1. -/
theorem productValuations_v {α : ℝ} (hα : 0 ≤ α) (x : Fin 3 → ℝ) :
    (productValuations α hα).v 0 x = x 0 + 2 * (x 1 * x 2) + α * (x 1 + x 2) ∧
      (productValuations α hα).v 1 x = 1/2 * x 0 + x 1 ∧ (productValuations α hα).v 2 x = x 2 :=
  ⟨rfl, rfl, rfl⟩

/-- **Example 9.1: the single crossing condition holds** if `0 < α < 1` (Krishna, p. 133, where
`α < 1/18`). -/
theorem example_9_1_singleCrossing {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (productValuations α h0.le).SingleCrossing := by
  intro i j hij x hx hi hj
  have p0 := hx.1 0
  have p1 := hx.1 1
  have p2 := hx.1 2
  simp only [Pi.zero_apply] at p0 p1 p2
  obtain ⟨e0, e1, e2⟩ := productValuations_v h0.le x
  -- the comparisons of `v_1` with `v_2` and with `v_3`
  have c1 : (productValuations α h0.le).v 0 x = (productValuations α h0.le).v 1 x →
      2 * x 2 + α < 1 := by
    intro h
    rw [e0, e1] at h
    by_contra hge
    rw [not_lt] at hge
    have h3 : 0 ≤ (2 * x 2 + α - 1) * x 1 := mul_nonneg (by linarith) p1
    have h4 : 0 ≤ α * x 2 := mul_nonneg h0.le p2
    have h5 : α * x 2 = 0 := by nlinarith
    have h6 : x 2 = 0 := (mul_eq_zero.1 h5).resolve_left h0.ne'
    linarith
  have c2 : (productValuations α h0.le).v 0 x = (productValuations α h0.le).v 2 x →
      2 * x 1 + α < 1 := by
    intro h
    rw [e0, e2] at h
    by_contra hge
    rw [not_lt] at hge
    have h3 : 0 ≤ (2 * x 1 + α - 1) * x 2 := mul_nonneg (by linarith) p2
    have h4 : 0 ≤ α * x 1 := mul_nonneg h0.le p1
    have h5 : α * x 1 = 0 := by nlinarith
    have h6 : x 1 = 0 := (mul_eq_zero.1 h5).resolve_left h0.ne'
    linarith
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact c1 (le_antisymm (hj 0) (hi 1))
  · exact c2 (le_antisymm (hj 0) (hi 2))
  · change (1/2 : ℝ) < 1; norm_num
  · exact absurd rfl hij
  · exact zero_lt_one
  · exact zero_lt_one
  · exact zero_lt_one
  · exact absurd rfl hij

/-- **Example 9.1 is false as printed for `α = 0`** (Krishna, p. 133): at the signals
`(0, 1/2, 1/2)` all values are `1/2`, while `∂v_1/∂x_2 = 1 = ∂v_2/∂x_2`. -/
theorem example_9_1_printed_false : ¬ (productValuations 0 le_rfl).SingleCrossing := by
  intro h
  obtain ⟨e0, e1, e2⟩ := productValuations_v le_rfl ![0, 1/2, 1/2]
  have e0' : (productValuations 0 le_rfl).v 0 ![0, 1/2, 1/2] = 1/2 := by
    rw [e0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have e1' : (productValuations 0 le_rfl).v 1 ![0, 1/2, 1/2] = 1/2 := by
    rw [e1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have e2' : (productValuations 0 le_rfl).v 2 ![0, 1/2, 1/2] = 1/2 := by
    rw [e2]; simp
  have hall : ∀ k, (productValuations 0 le_rfl).v k ![0, 1/2, 1/2] = 1/2 := by
    intro k
    fin_cases k
    · exact e0'
    · exact e1'
    · exact e2'
  have hx : ![0, 1/2, 1/2] ∈ (productValuations 0 le_rfl).box := by
    constructor <;> intro i <;> fin_cases i
    · exact le_rfl
    · change (0 : ℝ) ≤ 1/2; norm_num
    · change (0 : ℝ) ≤ 1/2; norm_num
    · exact zero_le_one
    · change (1/2 : ℝ) ≤ 1; norm_num
    · change (1/2 : ℝ) ≤ 1; norm_num
  have := h 0 1 (by decide) _ hx (fun k => by rw [hall, hall]) fun k => by rw [hall, hall]
  change (2 * (1/2) + 0 : ℝ) < 1 at this
  norm_num at this

/-- If a bidder has the strictly highest value, an efficient profile lets some other bidder leave
before him when all are active. -/
theorem IsEfficient.exists_earlier {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Valuations ι}
    {β : ι → ℝ → ExitPlan ι} (hβ : IsEfficient V β) (hn : 2 ≤ Fintype.card ι) {x : ι → ℝ}
    (hx : x ∈ V.box) {w : ι} (hw : ∀ i, i ≠ w → V.v i x < V.v w x) :
    ∃ i, i ≠ w ∧ max (β i (x i) Finset.univ 0) 0 < max (β w (x w) Finset.univ 0) 0 := by
  have : Nonempty ι := ⟨w⟩
  have hwin : winners (plansAt β x) = {w} := by
    refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨winners_nonempty _, fun i hi => ?_⟩
    by_contra hiw
    exact absurd (hβ x hx i hi w) (not_le.2 (hw i hiw))
  have hnot := (claim_9_6_efficient_iff _ _).1 hwin 0 (by
    rw [clockStage_zero, clockInit, Finset.card_univ]; exact hn)
  rw [clockStage_zero] at hnot
  obtain ⟨i, hi⟩ := leavers_nonempty (plansAt β x) (σ := clockInit ι) Finset.univ_nonempty
  refine ⟨i, fun h => hnot (h ▸ hi), ?_⟩
  have h1 : plannedExit (plansAt β x) (clockInit ι) i ≤ plannedExit (plansAt β x) (clockInit ι) w :=
    (Finset.mem_filter.1 hi).2.trans_le (nextExit_le _ (Finset.mem_univ w))
  refine lt_of_le_of_ne h1 fun h => hnot ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_univ w, h.symm.trans (Finset.mem_filter.1 hi).2⟩

/-- **Example 9.1** (Krishna, pp. 133-134). For `0 ≤ α < 1/18` no strategies whatever in the English
auction are efficient at all signals. In particular there is no efficient equilibrium, although the
single crossing condition holds for `0 < α < 1/18`. -/
theorem example_9_1 {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1 / 18) (β : Fin 3 → ℝ → ExitPlan (Fin 3)) :
    ¬ IsEfficient (productValuations α h0) β := by
  intro hβ
  set b : Fin 3 → ℝ → ℝ := fun i t => max (β i t Finset.univ 0) 0 with hb
  have hbox : ∀ r s t : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      ![r, s, t] ∈ (productValuations α h0).box := by
    intro r s t hr hs ht
    constructor <;> intro i <;> fin_cases i
    · exact hr.1
    · exact hs.1
    · exact ht.1
    · exact hr.2
    · exact hs.2
    · exact ht.2
  have hv : ∀ r s t : ℝ, (productValuations α h0).v 0 ![r, s, t] = r + 2 * (s * t) + α * (s + t) ∧
      (productValuations α h0).v 1 ![r, s, t] = 1/2 * r + s ∧
      (productValuations α h0).v 2 ![r, s, t] = t := fun r s t => productValuations_v h0 _
  -- who must leave later than somebody else, according to who has the highest value
  have k0 : ∀ r s t : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      1/2 * r + s < r + 2 * (s * t) + α * (s + t) → t < r + 2 * (s * t) + α * (s + t) →
      b 1 s < b 0 r ∨ b 2 t < b 0 r := by
    intro r s t hr hs ht g1 g2
    obtain ⟨e0, e1, e2⟩ := hv r s t
    obtain ⟨i, hi, hlt⟩ := hβ.exists_earlier (by simp) (hbox r s t hr hs ht) (w := 0) (by
      intro i hi
      fin_cases i
      · exact absurd rfl hi
      · exact (e1.trans_lt g1).trans_eq e0.symm
      · exact (e2.trans_lt g2).trans_eq e0.symm)
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl hlt
    · exact Or.inr hlt
  have k1 : ∀ r s t : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      r + 2 * (s * t) + α * (s + t) < 1/2 * r + s → t < 1/2 * r + s →
      b 0 r < b 1 s ∨ b 2 t < b 1 s := by
    intro r s t hr hs ht g1 g2
    obtain ⟨e0, e1, e2⟩ := hv r s t
    obtain ⟨i, hi, hlt⟩ := hβ.exists_earlier (by simp) (hbox r s t hr hs ht) (w := 1) (by
      intro i hi
      fin_cases i
      · exact (e0.trans_lt g1).trans_eq e1.symm
      · exact absurd rfl hi
      · exact (e2.trans_lt g2).trans_eq e1.symm)
    fin_cases i
    · exact Or.inl hlt
    · exact absurd rfl hi
    · exact Or.inr hlt
  have k2 : ∀ r s t : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      r + 2 * (s * t) + α * (s + t) < t → 1/2 * r + s < t → b 0 r < b 2 t ∨ b 1 s < b 2 t := by
    intro r s t hr hs ht g1 g2
    obtain ⟨e0, e1, e2⟩ := hv r s t
    obtain ⟨i, hi, hlt⟩ := hβ.exists_earlier (by simp) (hbox r s t hr hs ht) (w := 2) (by
      intro i hi
      fin_cases i
      · exact (e0.trans_lt g1).trans_eq e2.symm
      · exact (e1.trans_lt g2).trans_eq e2.symm
      · exact absurd rfl hi)
    fin_cases i
    · exact Or.inl hlt
    · exact Or.inr hlt
    · exact absurd rfl hi
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m2 : (1/4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have m3 : (5/16 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  -- a signal of bidder 1 with which he leaves before both `1/4` and `5/16`
  have hr : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 5/32 ∧ b 0 r < b 1 (1/4) ∧ b 0 r < b 2 (5/16) := by
    set ε := (1 - 18 * α) / 32 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hε1 : ε ≤ 1/32 := by rw [hε]; linarith
    rcases le_or_gt (b 1 (1/4)) (b 2 (5/16)) with h | h
    · have := (k1 (1/8 + ε) (1/4) (5/16) ⟨by linarith, by linarith⟩ m2 m3
        (by rw [hε]; linarith) (by linarith)).resolve_right (not_lt.2 h)
      exact ⟨_, by linarith, by linarith, this, this.trans_le h⟩
    · have := (k2 (1/8 - ε) (1/4) (5/16) ⟨by linarith, by linarith⟩ m2 m3
        (by rw [hε]; linarith) (by linarith)).resolve_right (not_lt.2 h.le)
      exact ⟨_, by linarith, by linarith, this.trans h, this⟩
  obtain ⟨r, r0, r1, l1, l2⟩ := hr
  have mr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨r0, by linarith⟩
  rcases k0 r 1 1 mr m1 m1 (by linarith) (by linarith) with h | h
  · rcases k1 r 1 (5/16) mr m1 m3 (by linarith) (by linarith) with h' | h' <;> linarith
  · rcases k2 r (1/4) 1 mr m2 m1 (by linarith) (by linarith) with h' | h' <;> linarith

/-- The parameter range of Example 9.1 is not empty, and there the single crossing condition holds
while the average crossing condition does not. -/
theorem example_9_1_average {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 18) :
    (productValuations α h0.le).SingleCrossing ∧ ¬ (productValuations α h0.le).AverageCrossing :=
  ⟨example_9_1_singleCrossing h0 (by linarith), fun h => by
    obtain ⟨β, -, hβ⟩ := proposition_9_2 h
    exact example_9_1 h0.le h1 β hβ⟩

end Krishna.EnglishEfficiency

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 9.1 (b): iterated elimination of weakly dominated strategies

Krishna, *Auction Theory*, pp. 143-144. Two bidders have the values `v_1 = (2/3) x_1 + (1/3) x_2`
and `v_2 = (1/3) x_1 + (2/3) x_2`, with signals in `[0, 1]`.

A strategy is a function from signals to nonnegative bids in the second-price auction, or
equivalently the price at which to leave the two-bidder English auction (`twoBidder_payoff`).
`survivors n i` is the set of strategies of bidder `i` left after `n` steps. In every step all
strategies are discarded that are weakly dominated in the reduced game: another remaining strategy
is at least as good at all signals against all remaining strategies of the opponent, and sometimes
better. So the notion does not refer to a distribution of signals.

* `survivors_succ`: after `n + 1` steps exactly the strategies in a strip around the diagonal are
  left. Its width is halved in every step.
* `problem_9_1_b`: bidding one's signal survives all steps, and it is the only strategy to do so.
* `problem_9_1_b_rounds`: no finite number of steps is enough.
-/

namespace Krishna.EnglishEfficiency

/-! ### The payoff -/

/-- The payoff of a bidder with the signal `x` and the bid `b` against an opponent with the signal
`y` and the bid `c`. -/
noncomputable def bidPayoff (x y b c : ℝ) : ℝ :=
  if c < b then 2/3 * x + 1/3 * y - c else if b = c then (2/3 * x + 1/3 * y - c) / 2 else 0

/-- This is the payoff in the second-price auction with the values of Problem 9.1. -/
theorem secondPricePayoff_problem (x b : Fin 2 → ℝ) {i j : Fin 2} (hij : j ≠ i) :
    secondPricePayoff problemValuations x b i = bidPayoff (x i) (x j) (b i) (b j) := by
  have hv : problemValuations.v i x = 2/3 * x i + 1/3 * x j := by
    obtain ⟨h1, h2⟩ := problemValuations_v x
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h1
    · exact h2.trans (add_comm _ _)
    · exact absurd rfl hij
  have hr : rivalBid b i = b j := rivalBid_two (Fintype.card_fin 2) b hij
  have hall : ∀ k : Fin 2, k = i ∨ k = j := fun k => by omega
  unfold secondPricePayoff bidPayoff
  rw [hv, hr]
  rcases lt_trichotomy (b j) (b i) with h | h | h
  · have h1 := highBidders_eq_singleton (b := b) (i := i) (by rw [hr]; exact h)
    have h2 : i ∈ highBidders b := by rw [h1]; exact Finset.mem_singleton_self i
    simp only [h2, h, ↓reduceIte]
    rw [h1, Finset.card_singleton, Nat.cast_one, div_one]
  · have h1 : highBidders b = Finset.univ := by
      refine Finset.eq_univ_iff_forall.2 fun k => mem_highBidders.2 fun l => ?_
      rcases hall k with rfl | rfl <;> rcases hall l with rfl | rfl <;> simp [h]
    have h2 : i ∈ highBidders b := by rw [h1]; exact Finset.mem_univ i
    simp only [h2, h, lt_irrefl, ↓reduceIte]
    rw [h1, Finset.card_univ, Fintype.card_fin, Nat.cast_two]
  · have h2 : i ∉ highBidders b := fun h' => absurd (mem_highBidders.1 h' j) (not_le.2 h)
    simp only [h2, not_lt.2 h.le, h.ne, ↓reduceIte]

/-! ### Elimination -/

/-- The bids at the signals `x` when bidder `i` uses the strategy `f` and his opponent `h`. -/
def bidsOf (x : Fin 2 → Set.Icc (0 : ℝ) 1) (i : Fin 2) (f h : Set.Icc (0 : ℝ) 1 → ℝ) :
    Fin 2 → ℝ := fun k => if k = i then f (x k) else h (x k)

/-- The strategy `f` of bidder `i` is **weakly dominated** in the reduced game in which bidder `k`
may use the strategies in `S k`: some `g ∈ S i` is at least as good at all signals and against all
remaining strategies of the opponent, and better in some case. -/
def IsWeaklyDominated (S : Fin 2 → Set (Set.Icc (0 : ℝ) 1 → ℝ)) (i : Fin 2)
    (f : Set.Icc (0 : ℝ) 1 → ℝ) : Prop :=
  ∃ g ∈ S i,
    (∀ x : Fin 2 → Set.Icc (0 : ℝ) 1, ∀ h ∈ S (i + 1),
      secondPricePayoff problemValuations (fun k => x k) (bidsOf x i f h) i ≤
        secondPricePayoff problemValuations (fun k => x k) (bidsOf x i g h) i) ∧
    ∃ x : Fin 2 → Set.Icc (0 : ℝ) 1, ∃ h ∈ S (i + 1),
      secondPricePayoff problemValuations (fun k => x k) (bidsOf x i f h) i <
        secondPricePayoff problemValuations (fun k => x k) (bidsOf x i g h) i

/-- **Iterated elimination of weakly dominated strategies** (Krishna, p. 144). At the start all
functions from signals to nonnegative bids are allowed. In each step all strategies that are weakly
dominated in the current reduced game are discarded for both bidders. -/
def survivors : ℕ → Fin 2 → Set (Set.Icc (0 : ℝ) 1 → ℝ)
  | 0 => fun _ => {f | ∀ t, 0 ≤ f t}
  | n + 1 => fun i => {f ∈ survivors n i | ¬ IsWeaklyDominated (survivors n) i f}

/-- Weak dominance in terms of `bidPayoff`, when both bidders have the same remaining strategies. -/
theorem isWeaklyDominated_iff {S : Set (Set.Icc (0 : ℝ) 1 → ℝ)} {i : Fin 2}
    {f : Set.Icc (0 : ℝ) 1 → ℝ} : IsWeaklyDominated (fun _ => S) i f ↔ ∃ g ∈ S,
      (∀ x y : Set.Icc (0 : ℝ) 1, ∀ h ∈ S, bidPayoff x y (f x) (h y) ≤ bidPayoff x y (g x) (h y)) ∧
        ∃ x y : Set.Icc (0 : ℝ) 1, ∃ h ∈ S,
          bidPayoff x y (f x) (h y) < bidPayoff x y (g x) (h y) := by
  have hne : i + 1 ≠ i := by revert i; decide
  have key : ∀ (x : Fin 2 → Set.Icc (0 : ℝ) 1) (f h : Set.Icc (0 : ℝ) 1 → ℝ),
      secondPricePayoff problemValuations (fun k => x k) (bidsOf x i f h) i =
        bidPayoff (x i) (x (i + 1)) (f (x i)) (h (x (i + 1))) := by
    intro x f h
    rw [secondPricePayoff_problem _ _ hne]
    simp only [bidsOf, hne, ↓reduceIte]
  simp only [IsWeaklyDominated, key]
  constructor
  · rintro ⟨g, hg, h1, x, h, hh, h2⟩
    refine ⟨g, hg, fun s t h hh => ?_, x i, x (i + 1), h, hh, h2⟩
    have := h1 (fun k => if k = i then s else t) h hh
    simpa [hne] using this
  · rintro ⟨g, hg, h1, s, t, h, hh, h2⟩
    refine ⟨g, hg, fun x h hh => h1 _ _ h hh, fun k => if k = i then s else t, h, hh, ?_⟩
    simpa [hne] using h2

/-- **One step of the elimination.** Suppose the remaining strategies are those with
`R x (f x)` for all signals `x`, where `R` contains the diagonal. Suppose winning at a price
`c ≤ lo x` never hurts a bidder with the signal `x`, while winning at some prices just above `lo x`
may; and that winning at a price `c ≥ hi x` never helps, while winning just below `hi x` may. Then
the step leaves exactly the strategies with `lo ≤ f ≤ hi`. -/
theorem elimination_step {R : Set.Icc (0 : ℝ) 1 → ℝ → Prop} {lo hi : Set.Icc (0 : ℝ) 1 → ℝ}
    (diag : ∀ x : Set.Icc (0 : ℝ) 1, R x x) (hlohi : ∀ x, lo x ≤ hi x)
    (sub : ∀ x b, lo x ≤ b → b ≤ hi x → R x b)
    (low : ∀ x y : Set.Icc (0 : ℝ) 1, ∀ c, R y c → c ≤ lo x → c ≤ 2/3 * (x : ℝ) + 1/3 * y)
    (high : ∀ x y : Set.Icc (0 : ℝ) 1, ∀ c, R y c → hi x ≤ c → 2/3 * (x : ℝ) + 1/3 * y ≤ c)
    (low_strict : ∀ x b, R x b → b < lo x → ∃ c, b < c ∧ c < lo x ∧ ∃ y : Set.Icc (0 : ℝ) 1,
      R y c ∧ c < 2/3 * (x : ℝ) + 1/3 * y)
    (high_strict : ∀ x b, R x b → hi x < b → ∃ c, hi x < c ∧ c < b ∧ ∃ y : Set.Icc (0 : ℝ) 1,
      R y c ∧ 2/3 * (x : ℝ) + 1/3 * y < c)
    (low_sharp : ∀ x b b', R x b' → lo x ≤ b → b < b' → ∃ c, b < c ∧ c < b' ∧
      ∃ y : Set.Icc (0 : ℝ) 1, R y c ∧ 2/3 * (x : ℝ) + 1/3 * y < c)
    (high_sharp : ∀ x b b', R x b' → b ≤ hi x → b' < b → ∃ c, b' < c ∧ c < b ∧
      ∃ y : Set.Icc (0 : ℝ) 1, R y c ∧ c < 2/3 * (x : ℝ) + 1/3 * y) (i : Fin 2) :
    {f | (∀ x, R x (f x)) ∧ ¬ IsWeaklyDominated (fun _ => {f | ∀ x, R x (f x)}) i f} =
      {f | ∀ x, lo x ≤ f x ∧ f x ≤ hi x} := by
  classical
  -- every point of `R` lies on a remaining strategy
  have through : ∀ (y : Set.Icc (0 : ℝ) 1) c, R y c → ∃ h : Set.Icc (0 : ℝ) 1 → ℝ,
      (∀ x, R x (h x)) ∧ h y = c := by
    intro y c hyc
    refine ⟨Function.update (fun t => (t : ℝ)) y c, fun x => ?_, Function.update_self _ _ _⟩
    by_cases h : x = y
    · subst h; rw [Function.update_self]; exact hyc
    · rw [Function.update_of_ne h]; exact diag x
  ext f
  simp only [Set.mem_ofPred_eq, isWeaklyDominated_iff]
  constructor
  · rintro ⟨hfR, hnd⟩
    by_contra hout
    push Not at hout
    refine hnd ⟨fun x => max (lo x) (min (f x) (hi x)), fun x => ?_, fun x y h hh => ?_, ?_⟩
    · exact sub x _ (le_max_left _ _) (max_le (hlohi x) (min_le_right _ _))
    · have h1 := low x y (h y) (hh y)
      have h2 := high x y (h y) (hh y)
      change bidPayoff x y (f x) (h y) ≤ bidPayoff x y (max (lo x) (min (f x) (hi x))) (h y)
      rcases lt_or_ge (f x) (lo x) with hf | hf
      · rw [show max (lo x) (min (f x) (hi x)) = lo x from
          max_eq_left ((min_le_left _ _).trans hf.le)]
        unfold bidPayoff
        split_ifs <;> first | exact le_rfl | (have := h1 (by linarith); linarith)
      · rcases le_or_gt (f x) (hi x) with hf' | hf'
        · rw [min_eq_left hf', max_eq_right hf]
        · rw [min_eq_right hf'.le, max_eq_right (hlohi x)]
          unfold bidPayoff
          split_ifs <;> first | exact le_rfl | (have := h2 (by linarith); linarith)
    · obtain ⟨x, hx⟩ := hout
      rcases lt_or_ge (f x) (lo x) with hf | hf
      · obtain ⟨c, hc1, hc2, y, hyc, hlt⟩ := low_strict x _ (hfR x) hf
        obtain ⟨h, hh, rfl⟩ := through y c hyc
        refine ⟨x, y, h, hh, ?_⟩
        change bidPayoff x y (f x) (h y) < bidPayoff x y (max (lo x) (min (f x) (hi x))) (h y)
        rw [show max (lo x) (min (f x) (hi x)) = lo x from
          max_eq_left ((min_le_left _ _).trans hf.le)]
        simp only [bidPayoff, not_lt.2 hc1.le, hc1.ne, hc2, ↓reduceIte]
        linarith
      · obtain ⟨c, hc1, hc2, y, hyc, hlt⟩ := high_strict x _ (hfR x) (hx hf)
        obtain ⟨h, hh, rfl⟩ := through y c hyc
        refine ⟨x, y, h, hh, ?_⟩
        change bidPayoff x y (f x) (h y) < bidPayoff x y (max (lo x) (min (f x) (hi x))) (h y)
        rw [min_eq_right (hx hf).le, max_eq_right (hlohi x)]
        simp only [bidPayoff, not_lt.2 hc1.le, hc1.ne, hc2, ↓reduceIte]
        linarith
  · intro hf
    refine ⟨fun x => sub x _ (hf x).1 (hf x).2, ?_⟩
    rintro ⟨g, hg, hle, x, y₀, h₀, -, hlt⟩
    have hne : f x ≠ g x := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    rcases lt_or_gt_of_ne hne with hfg | hfg
    · obtain ⟨c, hc1, hc2, y, hyc, hneg⟩ := low_sharp x _ _ (hg x) (hf x).1 hfg
      obtain ⟨h, hh, rfl⟩ := through y c hyc
      have := hle x y h hh
      simp only [bidPayoff, not_lt.2 hc1.le, hc1.ne, hc2, ↓reduceIte] at this
      linarith
    · obtain ⟨c, hc1, hc2, y, hyc, hpos⟩ := high_sharp x _ _ (hg x) (hf x).2 hfg
      obtain ⟨h, hh, rfl⟩ := through y c hyc
      have := hle x y h hh
      simp only [bidPayoff, not_lt.2 hc1.le, hc1.ne, hc2, ↓reduceIte] at this
      linarith

/-! ### The strips -/

/-- The strip around the diagonal with the parameters `d` and `e`: the bid `b` of the signal `x`
satisfies `x - b ≤ d b`, `x - b ≤ e (1 - b)`, `b - x ≤ d (1 - b)` and `b - x ≤ e b`. -/
def Strip (d e : ℝ) (x : Set.Icc (0 : ℝ) 1) (b : ℝ) : Prop :=
  (x - b ≤ d * b ∧ x - b ≤ e * (1 - b)) ∧ b - x ≤ d * (1 - b) ∧ b - x ≤ e * b

/-- The diagonal lies in every strip. -/
theorem strip_diag {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (x : Set.Icc (0 : ℝ) 1) : Strip d e x x := by
  have h1 := x.2.1
  have h2 := sub_nonneg.2 x.2.2
  unfold Strip
  rw [sub_self]
  exact ⟨⟨mul_nonneg hd h1, mul_nonneg he h2⟩, mul_nonneg hd h2, mul_nonneg he h1⟩

/-- Bids in a strip lie between `0` and `1`. -/
theorem Strip.mem {d e : ℝ} (hd : 0 ≤ d) {x : Set.Icc (0 : ℝ) 1} {b : ℝ} (h : Strip d e x b) :
    0 ≤ b ∧ b ≤ 1 := by
  have h1 := x.2.1
  have h2 := x.2.2
  obtain ⟨⟨h3, -⟩, h4, -⟩ := h
  constructor
  · by_contra hb
    rw [not_le] at hb
    nlinarith [mul_nonneg hd (neg_nonneg.2 hb.le)]
  · by_contra hb
    rw [not_le] at hb
    nlinarith [mul_nonneg hd (sub_nonneg.2 hb.le)]

/-- **The first step** leaves the bids between `(2/3) x` and `(2/3) x + 1/3`, the lowest and the
highest possible value. -/
theorem first_step (i : Fin 2) :
    {f : Set.Icc (0 : ℝ) 1 → ℝ | (∀ x, 0 ≤ f x) ∧
      ¬ IsWeaklyDominated (fun _ => {f | ∀ x, 0 ≤ f x}) i f} =
      {f | ∀ x, Strip (1/2) 1 x (f x)} := by
  have h0 : ∀ x : Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ x := fun x => x.2.1
  have h1 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ 1 := fun x => x.2.2
  rw [elimination_step (R := fun _ b => 0 ≤ b) (lo := fun x => 2/3 * (x : ℝ))
    (hi := fun x => 2/3 * (x : ℝ) + 1/3)]
  · ext f
    refine forall_congr' fun x => ?_
    have := h0 x
    have := h1 x
    unfold Strip
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h, -⟩, h', -⟩
      constructor <;> linarith
  · exact h0
  · intro x; linarith
  · intro x b h _; linarith [h0 x]
  · intro x y c _ h; linarith [h0 y]
  · intro x y c _ h; linarith [h1 y]
  · intro x b hb h
    refine ⟨(b + 2/3 * x) / 2, by linarith, by linarith, ⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · have := h0 x
      have hb' : 0 ≤ b := hb
      change 0 ≤ _
      linarith
    · linarith
  · intro x b hb h
    refine ⟨(b + (2/3 * x + 1/3)) / 2, by linarith, by linarith, ⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · have := h0 x
      have hb' : 0 ≤ b := hb
      change 0 ≤ _
      linarith
    · linarith [h0 x]
  · intro x b b' _ h h'
    refine ⟨(b + b') / 2, by linarith, by linarith, ⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · have := h0 x
      change 0 ≤ _
      linarith
    · linarith
  · intro x b b' hb' h h'
    refine ⟨(b + b') / 2, by linarith, by linarith, ⟨1, zero_le_one, le_rfl⟩, ?_, ?_⟩
    · have hb'' : 0 ≤ b' := hb'
      change 0 ≤ _
      linarith
    · linarith

/-- **Every further step** turns the strip with parameters `d, e` into the strip with parameters
`e / 2, d / 2`, provided `d ≤ 2 e` and `e ≤ 2 d`. -/
theorem later_step {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hd1 : d ≤ 1) (he1 : e ≤ 1)
    (hde : d ≤ 2 * e) (hed : e ≤ 2 * d) (i : Fin 2) :
    {f : Set.Icc (0 : ℝ) 1 → ℝ | (∀ x, Strip d e x (f x)) ∧
      ¬ IsWeaklyDominated (fun _ => {f | ∀ x, Strip d e x (f x)}) i f} =
      {f | ∀ x, Strip (e / 2) (d / 2) x (f x)} := by
  have h0 : ∀ x : Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ x := fun x => x.2.1
  have h1 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ 1 := fun x => x.2.2
  have pe : (0 : ℝ) < 1 + e / 2 := by linarith
  have pd : (0 : ℝ) < 1 - d / 2 := by linarith
  set lo : Set.Icc (0 : ℝ) 1 → ℝ := fun x =>
    max (x / (1 + e / 2)) ((x - d / 2) / (1 - d / 2))
  set hi : Set.Icc (0 : ℝ) 1 → ℝ := fun x =>
    min ((x + e / 2) / (1 + e / 2)) (x / (1 - d / 2))
  -- the bounds in linear form
  have lo_le : ∀ x c, lo x ≤ c ↔ (x : ℝ) - c ≤ e / 2 * c ∧ (x : ℝ) - c ≤ d / 2 * (1 - c) := by
    intro x c
    change max _ _ ≤ c ↔ _
    rw [max_le_iff, div_le_iff₀ pe, div_le_iff₀ pd]
    constructor <;> rintro ⟨g1, g2⟩ <;> constructor <;> linarith
  have le_hi : ∀ x c, c ≤ hi x ↔ c - (x : ℝ) ≤ e / 2 * (1 - c) ∧ c - (x : ℝ) ≤ d / 2 * c := by
    intro x c
    change c ≤ min _ _ ↔ _
    rw [le_min_iff, le_div_iff₀ pe, le_div_iff₀ pd]
    constructor <;> rintro ⟨g1, g2⟩ <;> constructor <;> linarith
  have le_lo : ∀ x c, c ≤ lo x ↔ e / 2 * c ≤ (x : ℝ) - c ∨ d / 2 * (1 - c) ≤ (x : ℝ) - c := by
    intro x c
    change c ≤ max _ _ ↔ _
    rw [le_max_iff, le_div_iff₀ pe, le_div_iff₀ pd]
    constructor <;> rintro (g | g) <;> [left; right; left; right] <;> linarith
  have hi_le : ∀ x c, hi x ≤ c ↔ e / 2 * (1 - c) ≤ c - (x : ℝ) ∨ d / 2 * c ≤ c - (x : ℝ) := by
    intro x c
    change min _ _ ≤ c ↔ _
    rw [min_le_iff, div_le_iff₀ pe, div_le_iff₀ pd]
    constructor <;> rintro (g | g) <;> [left; right; left; right] <;> linarith
  have lo_diag : ∀ x, lo x ≤ x := fun x => by
    rw [lo_le, sub_self]
    exact ⟨mul_nonneg (by linarith) (h0 x), mul_nonneg (by linarith) (by linarith [h1 x])⟩
  have hi_diag : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ hi x := fun x => by
    rw [le_hi, sub_self]
    exact ⟨mul_nonneg (by linarith) (by linarith [h1 x]), mul_nonneg (by linarith) (h0 x)⟩
  have lo_nonneg : ∀ x, 0 ≤ lo x := fun x =>
    (div_nonneg (h0 x) pe.le).trans (le_max_left _ _)
  have hi_le_one : ∀ x, hi x ≤ 1 := fun x => by
    rw [hi_le]; left; linarith [h1 x]
  -- sharp opponents
  have sharp_low : ∀ x : Set.Icc (0 : ℝ) 1, ∀ c, lo x < c → c ≤ 1 → ∃ y : Set.Icc (0 : ℝ) 1,
      Strip d e y c ∧ 2/3 * (x : ℝ) + 1/3 * y < c := by
    intro x c hc hc1
    have hc0 : 0 ≤ c := (lo_nonneg x).trans hc.le
    have h3 := mt (le_lo x c).2 (not_le.2 hc)
    push Not at h3
    have m1 : 0 ≤ e * c := mul_nonneg he hc0
    have m2 : 0 ≤ d * (1 - c) := mul_nonneg hd (by linarith)
    have m3 : e * c ≤ c := mul_le_of_le_one_left hc0 he1
    have m4 : 0 ≤ d * c := mul_nonneg hd hc0
    have m5 : 0 ≤ e * (1 - c) := mul_nonneg he (by linarith)
    rcases le_total (e * c) (d * (1 - c)) with h | h
    · refine ⟨⟨c - e * c, by linarith, by linarith⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        simp only <;> linarith [h3.1]
    · refine ⟨⟨c - d * (1 - c), by linarith, by linarith⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        simp only <;> linarith [h3.2]
  have sharp_high : ∀ x : Set.Icc (0 : ℝ) 1, ∀ c, 0 ≤ c → c < hi x → ∃ y : Set.Icc (0 : ℝ) 1,
      Strip d e y c ∧ c < 2/3 * (x : ℝ) + 1/3 * y := by
    intro x c hc0 hc
    have hc1 : c ≤ 1 := hc.le.trans (hi_le_one x)
    have h3 := mt (hi_le x c).2 (not_le.2 hc)
    push Not at h3
    have m1 : 0 ≤ e * c := mul_nonneg he hc0
    have m2 : 0 ≤ d * (1 - c) := mul_nonneg hd (by linarith)
    have m3 : e * (1 - c) ≤ 1 - c := mul_le_of_le_one_left (by linarith) he1
    have m4 : 0 ≤ d * c := mul_nonneg hd hc0
    have m5 : 0 ≤ e * (1 - c) := mul_nonneg he (by linarith)
    rcases le_total (e * (1 - c)) (d * c) with h | h
    · refine ⟨⟨c + e * (1 - c), by linarith, by linarith⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        simp only <;> linarith [h3.1]
    · refine ⟨⟨c + d * c, by linarith, by linarith⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        simp only <;> linarith [h3.2]
  rw [elimination_step (lo := lo) (hi := hi) (strip_diag hd he)
    (fun x => (lo_diag x).trans (hi_diag x))]
  · ext f
    refine forall_congr' fun x => ?_
    rw [lo_le, le_hi]
    rfl
  · intro x b h h'
    have hb0 := (lo_nonneg x).trans h
    have hb1 := h'.trans (hi_le_one x)
    obtain ⟨g1, g2⟩ := (lo_le x b).1 h
    obtain ⟨g3, g4⟩ := (le_hi x b).1 h'
    have m1 := mul_nonneg (sub_nonneg.2 hed) hb0
    have m2 := mul_nonneg (sub_nonneg.2 hed) (sub_nonneg.2 hb1)
    have m3 := mul_nonneg (sub_nonneg.2 hde) hb0
    have m4 := mul_nonneg (sub_nonneg.2 hde) (sub_nonneg.2 hb1)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro x y c hR hc
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hR
    rcases (le_lo x c).1 hc with h | h <;> linarith
  · intro x y c hR hc
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hR
    rcases (hi_le x c).1 hc with h | h <;> linarith
  · intro x b hb h
    have hb0 := (hb.mem hd).1
    have h2 := lo_diag x
    have h3 := h1 x
    refine ⟨(b + lo x) / 2, by linarith, by linarith, ⟨(b + lo x) / 2, by linarith, by linarith⟩,
      strip_diag hd he _, ?_⟩
    simp only
    linarith
  · intro x b hb h
    have hb1 := (hb.mem hd).2
    have h2 := hi_diag x
    have h3 := h0 x
    refine ⟨(b + hi x) / 2, by linarith, by linarith, ⟨(b + hi x) / 2, by linarith, by linarith⟩,
      strip_diag hd he _, ?_⟩
    simp only
    linarith
  · intro x b b' hb' h h'
    have hb1 := (hb'.mem hd).2
    obtain ⟨y, hy⟩ := sharp_low x ((b + b') / 2) (by linarith) (by linarith)
    exact ⟨_, by linarith, by linarith, y, hy⟩
  · intro x b b' hb' h h'
    have hb0 := (hb'.mem hd).1
    obtain ⟨y, hy⟩ := sharp_high x ((b + b') / 2) (by linarith) (by linarith)
    exact ⟨_, by linarith, by linarith, y, hy⟩

/-- The parameters of the strip after `n + 1` steps: `(1/2, 1)`, `(1/2, 1/4)`, `(1/8, 1/4)`, ... -/
noncomputable def stripWidth : ℕ → ℝ × ℝ
  | 0 => (1/2, 1)
  | n + 1 => ((stripWidth n).2 / 2, (stripWidth n).1 / 2)

/-- Bounds for the parameters. -/
theorem stripWidth_spec (n : ℕ) : 0 < (stripWidth n).1 ∧ 0 < (stripWidth n).2 ∧
    (stripWidth n).1 ≤ (1/2) ^ n ∧ (stripWidth n).2 ≤ (1/2) ^ n ∧
      (stripWidth n).1 ≤ 2 * (stripWidth n).2 ∧ (stripWidth n).2 ≤ 2 * (stripWidth n).1 := by
  induction n with
  | zero => simp only [stripWidth]; norm_num
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    simp only [stripWidth, pow_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The strategies left after `n + 1` steps** are those in the strip with the parameters
`stripWidth n`. -/
theorem survivors_succ (n : ℕ) (i : Fin 2) :
    survivors (n + 1) i = {f | ∀ x, Strip (stripWidth n).1 (stripWidth n).2 x (f x)} := by
  induction n generalizing i with
  | zero => exact first_step i
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stripWidth_spec n
    have hp : ((1:ℝ)/2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hS : survivors (n + 1) =
        fun _ => {f | ∀ x, Strip (stripWidth n).1 (stripWidth n).2 x (f x)} := funext ih
    change {f ∈ survivors (n + 1) i | ¬ IsWeaklyDominated (survivors (n + 1)) i f} = _
    rw [hS]
    exact later_step h1.le h2.le (h3.trans hp) (h4.trans hp) h5 h6 i

/-! ### Problem 9.1 (b) -/

/-- **Problem 9.1 (b)** (Krishna, pp. 143-144). The equilibrium strategies `β_i(x_i) = x_i` of part
(a) survive every step of the iterated elimination of weakly dominated strategies, and they are the
only strategies that do so. -/
theorem problem_9_1_b (i : Fin 2) (f : Set.Icc (0 : ℝ) 1 → ℝ) :
    (∀ n, f ∈ survivors n i) ↔ f = fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ) := by
  constructor
  · intro h
    funext x
    have hmem : ∀ n, Strip (stripWidth n).1 (stripWidth n).2 x (f x) := fun n => by
      have := h (n + 1)
      rw [survivors_succ] at this
      exact this x
    have hb := (hmem 0).mem (stripWidth_spec 0).1.le
    have hdist : ∀ n : ℕ, |f x - x| ≤ (1/2) ^ n := by
      intro n
      obtain ⟨h1, h2, h3, h4, -, -⟩ := stripWidth_spec n
      obtain ⟨⟨g1, -⟩, -, g2⟩ := hmem n
      have m1 : (stripWidth n).1 * f x ≤ (stripWidth n).1 := mul_le_of_le_one_right h1.le hb.2
      have m2 : (stripWidth n).2 * f x ≤ (stripWidth n).2 := mul_le_of_le_one_right h2.le hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hlim : Filter.Tendsto (fun n : ℕ => ((1:ℝ)/2) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := ge_of_tendsto' hlim hdist
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  · rintro rfl n
    cases n with
    | zero => exact fun x => x.2.1
    | succ n =>
      rw [survivors_succ]
      exact strip_diag (stripWidth_spec n).1.le (stripWidth_spec n).2.1.le

/-- **No finite number of steps is enough**: after every finite number of steps the bidders have
other strategies left besides those of the equilibrium. -/
theorem problem_9_1_b_rounds (n : ℕ) (i : Fin 2) :
    ∃ f ∈ survivors n i, f ≠ fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ) := by
  classical
  -- it is enough to consider the strategies left after one more step
  suffices h : ∃ f ∈ survivors (n + 1) i, f ≠ fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ) by
    obtain ⟨f, hf, hne⟩ := h
    exact ⟨f, hf.1, hne⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := stripWidth_spec n
  have hp : ((1:ℝ)/2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set δ := min (stripWidth n).1 (stripWidth n).2 / 4 with hδ
  have hδ0 : 0 < δ := div_pos (lt_min h1 h2) (by norm_num)
  have hδ1 : 4 * δ ≤ (stripWidth n).1 := by
    rw [hδ]; linarith [min_le_left (stripWidth n).1 (stripWidth n).2]
  have hδ2 : 4 * δ ≤ (stripWidth n).2 := by
    rw [hδ]; linarith [min_le_right (stripWidth n).1 (stripWidth n).2]
  set m : Set.Icc (0 : ℝ) 1 := ⟨1/2, by norm_num, by norm_num⟩ with hm
  have hmv : (m : ℝ) = 1/2 := rfl
  refine ⟨Function.update (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) m (1/2 + δ), ?_, fun h => ?_⟩
  · rw [survivors_succ]
    intro x
    by_cases hx : x = m
    · rw [hx, Function.update_self]
      unfold Strip
      rw [hmv]
      have m1 : 4 * δ * (1/4) ≤ (stripWidth n).1 * (1/2 - δ) :=
        mul_le_mul hδ1 (by linarith) (by norm_num) h1.le
      have m2 : 4 * δ * (1/4) ≤ (stripWidth n).2 * (1/2 - δ) :=
        mul_le_mul hδ2 (by linarith) (by norm_num) h2.le
      have m3 := mul_pos h1 hδ0
      have m4 := mul_pos h2 hδ0
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · rw [Function.update_of_ne hx]
      exact strip_diag h1.le h2.le x
  · have := congrFun h m
    rw [Function.update_self, hmv] at this
    linarith

end Krishna.EnglishEfficiency

set_option linter.style.longLine false
#print axioms Krishna.EnglishEfficiency.averaging
#print axioms Krishna.EnglishEfficiency.DominantAverage
#print axioms Krishna.EnglishEfficiency.DominantWeightedAverage
#print axioms Krishna.EnglishEfficiency.DominantAverage.weighted
#print axioms Krishna.EnglishEfficiency.DominantWeightedAverage.averaging
#print axioms Krishna.EnglishEfficiency.DominantWeightedAverage.eq_zero
#print axioms Krishna.EnglishEfficiency.DominantWeightedAverage.pos_of_mulVec_eq_one
#print axioms Krishna.EnglishEfficiency.lemma_E_1_weighted_det
#print axioms Krishna.EnglishEfficiency.lemma_E_1_weighted
#print axioms Krishna.EnglishEfficiency.lemma_E_1_weighted_unique
#print axioms Krishna.EnglishEfficiency.lemma_E_1_det
#print axioms Krishna.EnglishEfficiency.lemma_E_1
#print axioms Krishna.EnglishEfficiency.lemma_E_1_unique
#print axioms Krishna.EnglishEfficiency.claim_E_delete_average
#print axioms Krishna.EnglishEfficiency.claim_E_delete
#print axioms Krishna.EnglishEfficiency.equation_E_5
#print axioms Krishna.EnglishEfficiency.equation_E_6
#print axioms Krishna.EnglishEfficiency.RowDominantDiagonal
#print axioms Krishna.EnglishEfficiency.ColDominantDiagonal
#print axioms Krishna.EnglishEfficiency.RowDominantDiagonal.sum_pos
#print axioms Krishna.EnglishEfficiency.dominantWeightedAverage_of_pos
#print axioms Krishna.EnglishEfficiency.claim_E_dominant_diagonal_column
#print axioms Krishna.EnglishEfficiency.claim_E_dominant_diagonal
#print axioms Krishna.EnglishEfficiency.claim_E_dominant_diagonal_printed_false
#print axioms Krishna.EnglishEfficiency.dominantAverage_instance
#print axioms Krishna.EnglishEfficiency.IsMaximal
#print axioms Krishna.EnglishEfficiency.SingleCrossingOn
#print axioms Krishna.EnglishEfficiency.average
#print axioms Krishna.EnglishEfficiency.AverageCrossingOn
#print axioms Krishna.EnglishEfficiency.lt_average_iff
#print axioms Krishna.EnglishEfficiency.average_lt_of_others_lt
#print axioms Krishna.EnglishEfficiency.equation_9_5
#print axioms Krishna.EnglishEfficiency.averageCrossing_singleCrossing
#print axioms Krishna.EnglishEfficiency.averageCrossing_iff_singleCrossing
#print axioms Krishna.EnglishEfficiency.Valuations
#print axioms Krishna.EnglishEfficiency.Valuations.mk
#print axioms Krishna.EnglishEfficiency.Valuations.ω
#print axioms Krishna.EnglishEfficiency.Valuations.ω_pos
#print axioms Krishna.EnglishEfficiency.Valuations.v
#print axioms Krishna.EnglishEfficiency.Valuations.dv
#print axioms Krishna.EnglishEfficiency.Valuations.hasFDeriv
#print axioms Krishna.EnglishEfficiency.Valuations.dv_cont
#print axioms Krishna.EnglishEfficiency.Valuations.v_zero
#print axioms Krishna.EnglishEfficiency.Valuations.dv_nonneg
#print axioms Krishna.EnglishEfficiency.Valuations.dv_own_pos
#print axioms Krishna.EnglishEfficiency.Valuations.box
#print axioms Krishna.EnglishEfficiency.Valuations.zero_mem
#print axioms Krishna.EnglishEfficiency.Valuations.omega_mem
#print axioms Krishna.EnglishEfficiency.Valuations.convex_box
#print axioms Krishna.EnglishEfficiency.Valuations.v_cont
#print axioms Krishna.EnglishEfficiency.Valuations.SingleCrossing
#print axioms Krishna.EnglishEfficiency.Valuations.AverageCrossing
#print axioms Krishna.EnglishEfficiency.Valuations.mean_value
#print axioms Krishna.EnglishEfficiency.Valuations.v_mono
#print axioms Krishna.EnglishEfficiency.Valuations.v_strict
#print axioms Krishna.EnglishEfficiency.Valuations.v_nonneg
#print axioms Krishna.EnglishEfficiency.Valuations.update_mem_Icc
#print axioms Krishna.EnglishEfficiency.Valuations.equation_9_2
#print axioms Krishna.EnglishEfficiency.Valuations.dv_unique
#print axioms Krishna.EnglishEfficiency.Valuations.hasDeriv_average
#print axioms Krishna.EnglishEfficiency.Valuations.SingleCrossing.local_gain
#print axioms Krishna.EnglishEfficiency.Valuations.singleCrossing_raise
#print axioms Krishna.EnglishEfficiency.separable_dv
#print axioms Krishna.EnglishEfficiency.separable_averageCrossing
#print axioms Krishna.EnglishEfficiency.private_averageCrossing
#print axioms Krishna.EnglishEfficiency.common_not_singleCrossing
#print axioms Krishna.EnglishEfficiency.Valuations.linear
#print axioms Krishna.EnglishEfficiency.linear_averageCrossing
#print axioms Krishna.EnglishEfficiency.common_limit
#print axioms Krishna.EnglishEfficiency.Valuations.compose
#print axioms Krishna.EnglishEfficiency.problem_9_2_on
#print axioms Krishna.EnglishEfficiency.problem_9_2
#print axioms Krishna.EnglishEfficiency.twoPrivate
#print axioms Krishna.EnglishEfficiency.twoPrivate_averageCrossing
#print axioms Krishna.EnglishEfficiency.problem_9_2_printed_false
#print axioms Krishna.EnglishEfficiency.figure_9_3_single
#print axioms Krishna.EnglishEfficiency.figure_9_3_average
#print axioms Krishna.EnglishEfficiency.BreakEvenAt
#print axioms Krishna.EnglishEfficiency.BreakEvenAt.mem_box
#print axioms Krishna.EnglishEfficiency.CrossingNear
#print axioms Krishna.EnglishEfficiency.crossingNear
#print axioms Krishna.EnglishEfficiency.exists_rows
#print axioms Krishna.EnglishEfficiency.CrossingNear.averaging
#print axioms Krishna.EnglishEfficiency.CrossingNear.le
#print axioms Krishna.EnglishEfficiency.CrossingNear.lt
#print axioms Krishna.EnglishEfficiency.extendBy
#print axioms Krishna.EnglishEfficiency.extendBy_mem
#print axioms Krishna.EnglishEfficiency.extendBy_notMem
#print axioms Krishna.EnglishEfficiency.dist_extendBy_le
#print axioms Krishna.EnglishEfficiency.dominantAverage_of_crossing
#print axioms Krishna.EnglishEfficiency.breakEven_extend
#print axioms Krishna.EnglishEfficiency.IsBreakEvenPath
#print axioms Krishna.EnglishEfficiency.HasBreakEvenPaths
#print axioms Krishna.EnglishEfficiency.IsBreakEvenPath.restrict
#print axioms Krishna.EnglishEfficiency.breakEvenAt_zero
#print axioms Krishna.EnglishEfficiency.breakEvenAt_of_tendsto
#print axioms Krishna.EnglishEfficiency.breakEven_local
#print axioms Krishna.EnglishEfficiency.IsBreakEvenPath.near
#print axioms Krishna.EnglishEfficiency.IsBreakEvenPath.monotoneOn
#print axioms Krishna.EnglishEfficiency.IsBreakEvenPath.eqOn
#print axioms Krishna.EnglishEfficiency.IsBreakEvenPath.lt_of_eq
#print axioms Krishna.EnglishEfficiency.exists_breakEvenPath
#print axioms Krishna.EnglishEfficiency.averageCrossing_hasBreakEvenPaths
#print axioms Krishna.EnglishEfficiency.breakEvenPath
#print axioms Krishna.EnglishEfficiency.breakEvenPath_eq
#print axioms Krishna.EnglishEfficiency.breakEvenPath_isPath
#print axioms Krishna.EnglishEfficiency.breakEvenPath_spec
#print axioms Krishna.EnglishEfficiency.breakEvenPath_mem
#print axioms Krishna.EnglishEfficiency.breakEvenPath_zero
#print axioms Krishna.EnglishEfficiency.breakEvenPath_mono
#print axioms Krishna.EnglishEfficiency.breakEvenPath_cont
#print axioms Krishna.EnglishEfficiency.breakEvenPath_eq_cap
#print axioms Krishna.EnglishEfficiency.breakEvenPath_agree
#print axioms Krishna.EnglishEfficiency.exitTime
#print axioms Krishna.EnglishEfficiency.exitTime_nonempty
#print axioms Krishna.EnglishEfficiency.exitTime_nonneg
#print axioms Krishna.EnglishEfficiency.exitTime_le_iff
#print axioms Krishna.EnglishEfficiency.lt_exitTime_iff
#print axioms Krishna.EnglishEfficiency.tendsto_left
#print axioms Krishna.EnglishEfficiency.breakEvenPath_exitTime
#print axioms Krishna.EnglishEfficiency.v_exitTime
#print axioms Krishna.EnglishEfficiency.v_eq_of_le_exitTime
#print axioms Krishna.EnglishEfficiency.breakEvenPath_strict
#print axioms Krishna.EnglishEfficiency.breakEven_unique
#print axioms Krishna.EnglishEfficiency.tendsto_matrix_inv
#print axioms Krishna.EnglishEfficiency.breakEven_hasDeriv
#print axioms Krishna.EnglishEfficiency.lemma_9_2
#print axioms Krishna.EnglishEfficiency.lemma_9_2_all
#print axioms Krishna.EnglishEfficiency.equation_9_10_iff
#print axioms Krishna.EnglishEfficiency.figure_9_1
#print axioms Krishna.EnglishEfficiency.ExitPlan
#print axioms Krishna.EnglishEfficiency.ClockState
#print axioms Krishna.EnglishEfficiency.ClockState.mk
#print axioms Krishna.EnglishEfficiency.ClockState.active
#print axioms Krishna.EnglishEfficiency.ClockState.exits
#print axioms Krishna.EnglishEfficiency.ClockState.clock
#print axioms Krishna.EnglishEfficiency.plannedExit
#print axioms Krishna.EnglishEfficiency.nextExit
#print axioms Krishna.EnglishEfficiency.leavers
#print axioms Krishna.EnglishEfficiency.IsOver
#print axioms Krishna.EnglishEfficiency.leavers_subset
#print axioms Krishna.EnglishEfficiency.nextExit_le
#print axioms Krishna.EnglishEfficiency.leavers_nonempty
#print axioms Krishna.EnglishEfficiency.clock_le_nextExit
#print axioms Krishna.EnglishEfficiency.clockStep
#print axioms Krishna.EnglishEfficiency.clockStep_over
#print axioms Krishna.EnglishEfficiency.clockStep_not_over
#print axioms Krishna.EnglishEfficiency.clockStep_active_subset
#print axioms Krishna.EnglishEfficiency.clockInit
#print axioms Krishna.EnglishEfficiency.clockStage
#print axioms Krishna.EnglishEfficiency.clockFinal
#print axioms Krishna.EnglishEfficiency.winners
#print axioms Krishna.EnglishEfficiency.salePrice
#print axioms Krishna.EnglishEfficiency.clockStage_succ
#print axioms Krishna.EnglishEfficiency.clockStage_zero
#print axioms Krishna.EnglishEfficiency.clockStage_antitone
#print axioms Krishna.EnglishEfficiency.clockStage_eq_of_over
#print axioms Krishna.EnglishEfficiency.clockStage_card
#print axioms Krishna.EnglishEfficiency.clockFinal_over
#print axioms Krishna.EnglishEfficiency.clockStage_nonempty
#print axioms Krishna.EnglishEfficiency.winners_nonempty
#print axioms Krishna.EnglishEfficiency.notMem_winners
#print axioms Krishna.EnglishEfficiency.winners_eq_of_over
#print axioms Krishna.EnglishEfficiency.claim_9_6_efficient_iff
#print axioms Krishna.EnglishEfficiency.englishPayoff
#print axioms Krishna.EnglishEfficiency.plansAt
#print axioms Krishna.EnglishEfficiency.IsExPostEquilibrium
#print axioms Krishna.EnglishEfficiency.IsEfficient
#print axioms Krishna.EnglishEfficiency.englishGame
#print axioms Krishna.EnglishEfficiency.isExPostEquilibrium_iff_noRegret
#print axioms Krishna.EnglishEfficiency.IsExPostEquilibrium.isExPost
#print axioms Krishna.EnglishEfficiency.RegularPlans
#print axioms Krishna.EnglishEfficiency.RegularState
#print axioms Krishna.EnglishEfficiency.RegularState.mk
#print axioms Krishna.EnglishEfficiency.RegularState.subset
#print axioms Krishna.EnglishEfficiency.RegularState.exits_out
#print axioms Krishna.EnglishEfficiency.RegularState.exits_in
#print axioms Krishna.EnglishEfficiency.RegularState.order
#print axioms Krishna.EnglishEfficiency.RegularState.clock_le
#print axioms Krishna.EnglishEfficiency.RegularState.le_clock
#print axioms Krishna.EnglishEfficiency.RegularState.clock_eq
#print axioms Krishna.EnglishEfficiency.RegularPlans.round
#print axioms Krishna.EnglishEfficiency.RegularPlans.leavers
#print axioms Krishna.EnglishEfficiency.RegularPlans.stage
#print axioms Krishna.EnglishEfficiency.RegularPlans.winners
#print axioms Krishna.EnglishEfficiency.RegularPlans.mem_winners
#print axioms Krishna.EnglishEfficiency.RegularPlans.price
#print axioms Krishna.EnglishEfficiency.RegularPlans.wins
#print axioms Krishna.EnglishEfficiency.highBidders
#print axioms Krishna.EnglishEfficiency.rivalBid
#print axioms Krishna.EnglishEfficiency.secondPricePayoff
#print axioms Krishna.EnglishEfficiency.IsSecondPriceEquilibrium
#print axioms Krishna.EnglishEfficiency.IsSecondPriceEfficient
#print axioms Krishna.EnglishEfficiency.mem_highBidders
#print axioms Krishna.EnglishEfficiency.rivalBid_two
#print axioms Krishna.EnglishEfficiency.planBid
#print axioms Krishna.EnglishEfficiency.twoBidder_outcome
#print axioms Krishna.EnglishEfficiency.twoBidder_payoff
#print axioms Krishna.EnglishEfficiency.twoBidder_equilibrium
#print axioms Krishna.EnglishEfficiency.twoBidder_efficient
#print axioms Krishna.EnglishEfficiency.salePrice_eq_of_over
#print axioms Krishna.EnglishEfficiency.clockStage_clock_mono
#print axioms Krishna.EnglishEfficiency.clock_le_salePrice
#print axioms Krishna.EnglishEfficiency.salePrice_le_of_stay
#print axioms Krishna.EnglishEfficiency.stay_until_value_optimal
#print axioms Krishna.EnglishEfficiency.regularPlans_const
#print axioms Krishna.EnglishEfficiency.claim_9_private_english
#print axioms Krishna.EnglishEfficiency.rivalBid_update
#print axioms Krishna.EnglishEfficiency.rivalBid_le_of_mem
#print axioms Krishna.EnglishEfficiency.highBidders_eq_singleton
#print axioms Krishna.EnglishEfficiency.claim_9_private_second_price
#print axioms Krishna.EnglishEfficiency.exitTime_congr
#print axioms Krishna.EnglishEfficiency.exitTime_strictMono
#print axioms Krishna.EnglishEfficiency.inference_unique
#print axioms Krishna.EnglishEfficiency.inferredCaps
#print axioms Krishna.EnglishEfficiency.breakEvenStrategy
#print axioms Krishna.EnglishEfficiency.inferredCaps_eq
#print axioms Krishna.EnglishEfficiency.equation_9_8
#print axioms Krishna.EnglishEfficiency.capsWith
#print axioms Krishna.EnglishEfficiency.capsWith_mem
#print axioms Krishna.EnglishEfficiency.le_capsWith
#print axioms Krishna.EnglishEfficiency.subauction_agree
#print axioms Krishna.EnglishEfficiency.breakEvenStrategy_regular
#print axioms Krishna.EnglishEfficiency.maximal_of_last
#print axioms Krishna.EnglishEfficiency.capsWith_empty
#print axioms Krishna.EnglishEfficiency.payoff_single
#print axioms Krishna.EnglishEfficiency.lemma_9_1
#print axioms Krishna.EnglishEfficiency.FollowsBreakEven
#print axioms Krishna.EnglishEfficiency.breakEvenStrategy_follows
#print axioms Krishna.EnglishEfficiency.FollowsBreakEven.isEfficient
#print axioms Krishna.EnglishEfficiency.lemma_9_3
#print axioms Krishna.EnglishEfficiency.proposition_9_2_strategy
#print axioms Krishna.EnglishEfficiency.proposition_9_2
#print axioms Krishna.EnglishEfficiency.proposition_9_1
#print axioms Krishna.EnglishEfficiency.proposition_9_1_second_price
#print axioms Krishna.EnglishEfficiency.unevenValuations
#print axioms Krishna.EnglishEfficiency.unevenValuations_v
#print axioms Krishna.EnglishEfficiency.unevenValuations_averageCrossing
#print axioms Krishna.EnglishEfficiency.steepPath
#print axioms Krishna.EnglishEfficiency.lemma_9_1_printed_false
#print axioms Krishna.EnglishEfficiency.exitTime_linear
#print axioms Krishna.EnglishEfficiency.cyclicCoeff
#print axioms Krishna.EnglishEfficiency.cyclicValuations
#print axioms Krishna.EnglishEfficiency.cyclicValuations_v
#print axioms Krishna.EnglishEfficiency.cyclicValuations_averageCrossing
#print axioms Krishna.EnglishEfficiency.example_9_2_strategy
#print axioms Krishna.EnglishEfficiency.example_9_2
#print axioms Krishna.EnglishEfficiency.example_9_2_small
#print axioms Krishna.EnglishEfficiency.example_9_4
#print axioms Krishna.EnglishEfficiency.example_9_4_values
#print axioms Krishna.EnglishEfficiency.lemma_9_2_printed_false
#print axioms Krishna.EnglishEfficiency.problemValuations
#print axioms Krishna.EnglishEfficiency.problemValuations_v
#print axioms Krishna.EnglishEfficiency.problemValuations_singleCrossing
#print axioms Krishna.EnglishEfficiency.problem_9_1_a_strategy
#print axioms Krishna.EnglishEfficiency.problem_9_1_a
#print axioms Krishna.EnglishEfficiency.leavers_eq_singleton
#print axioms Krishna.EnglishEfficiency.waitValuations
#print axioms Krishna.EnglishEfficiency.waitValuations_v
#print axioms Krishna.EnglishEfficiency.waitValuations_v'
#print axioms Krishna.EnglishEfficiency.example_9_3_no_break_even
#print axioms Krishna.EnglishEfficiency.WaitPlans
#print axioms Krishna.EnglishEfficiency.WaitPlans.mk
#print axioms Krishna.EnglishEfficiency.WaitPlans.private_plan
#print axioms Krishna.EnglishEfficiency.WaitPlans.wait
#print axioms Krishna.EnglishEfficiency.WaitPlans.see
#print axioms Krishna.EnglishEfficiency.WaitPlans.lower_loses
#print axioms Krishna.EnglishEfficiency.WaitPlans.zero_loses
#print axioms Krishna.EnglishEfficiency.WaitPlans.zero_wins
#print axioms Krishna.EnglishEfficiency.WaitPlans.maximal
#print axioms Krishna.EnglishEfficiency.WaitPlans.optimal
#print axioms Krishna.EnglishEfficiency.waitAndSee
#print axioms Krishna.EnglishEfficiency.waitAndSeePrinted
#print axioms Krishna.EnglishEfficiency.pair_ne_univ
#print axioms Krishna.EnglishEfficiency.exits_add
#print axioms Krishna.EnglishEfficiency.example_9_3
#print axioms Krishna.EnglishEfficiency.example_9_3_printed
#print axioms Krishna.EnglishEfficiency.example_9_3_printed_false
#print axioms Krishna.EnglishEfficiency.leavers_lowest_exit
#print axioms Krishna.EnglishEfficiency.values_at_exit
#print axioms Krishna.EnglishEfficiency.claim_9_6_separable
#print axioms Krishna.EnglishEfficiency.IsSymmetric
#print axioms Krishna.EnglishEfficiency.CrossingEverywhere
#print axioms Krishna.EnglishEfficiency.comp_swap_eq
#print axioms Krishna.EnglishEfficiency.IsSymmetric.eq_of_eq
#print axioms Krishna.EnglishEfficiency.IsSymmetric.lt_of_lt
#print axioms Krishna.EnglishEfficiency.symmetric_averageCrossing
#print axioms Krishna.EnglishEfficiency.claim_9_6_symmetric
#print axioms Krishna.EnglishEfficiency.symmetricValuations
#print axioms Krishna.EnglishEfficiency.symmetricValuations_symmetric
#print axioms Krishna.EnglishEfficiency.productValuations
#print axioms Krishna.EnglishEfficiency.productValuations_v
#print axioms Krishna.EnglishEfficiency.example_9_1_singleCrossing
#print axioms Krishna.EnglishEfficiency.example_9_1_printed_false
#print axioms Krishna.EnglishEfficiency.IsEfficient.exists_earlier
#print axioms Krishna.EnglishEfficiency.example_9_1
#print axioms Krishna.EnglishEfficiency.example_9_1_average
#print axioms Krishna.EnglishEfficiency.bidPayoff
#print axioms Krishna.EnglishEfficiency.secondPricePayoff_problem
#print axioms Krishna.EnglishEfficiency.bidsOf
#print axioms Krishna.EnglishEfficiency.IsWeaklyDominated
#print axioms Krishna.EnglishEfficiency.survivors
#print axioms Krishna.EnglishEfficiency.isWeaklyDominated_iff
#print axioms Krishna.EnglishEfficiency.elimination_step
#print axioms Krishna.EnglishEfficiency.Strip
#print axioms Krishna.EnglishEfficiency.strip_diag
#print axioms Krishna.EnglishEfficiency.Strip.mem
#print axioms Krishna.EnglishEfficiency.first_step
#print axioms Krishna.EnglishEfficiency.later_step
#print axioms Krishna.EnglishEfficiency.stripWidth
#print axioms Krishna.EnglishEfficiency.stripWidth_spec
#print axioms Krishna.EnglishEfficiency.survivors_succ
#print axioms Krishna.EnglishEfficiency.problem_9_1_b
#print axioms Krishna.EnglishEfficiency.problem_9_1_b_rounds
