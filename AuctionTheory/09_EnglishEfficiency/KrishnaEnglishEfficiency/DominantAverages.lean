/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp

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
