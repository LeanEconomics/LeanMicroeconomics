/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.ChoquetFormulas
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Why the Riemann-style sum does not work

Gilboa, *Theory of Decision under Uncertainty*, Sections 16.1-16.2 (pp. 209-211).

With a non-additive `v` the sum `R(f, v) = ∑ xᵢ v(Eᵢ)` depends on the representation of `f`. If the
maximal events `{f = x}` are used (`riemannMax`), it is neither continuous nor monotone. The test
functions are those of the book: `bump A B e` is `1 + e` on `A`, `1` on `B` and `0` elsewhere.
Their Choquet integral has neither fault.
-/

namespace Gilboa.ChoquetUtility

open Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The Riemann-style sum over the maximal events on which `f` is constant (Gilboa, p. 210). -/
noncomputable def riemannMax (v : Finset S → ℝ) (f : S → ℝ) : ℝ :=
  ∑ t ∈ Finset.univ.image f, t * v (Finset.univ.filter fun s => f s = t)

omit [DecidableEq S] in
/-- With distinct values `xⱼ` the Riemann-style sum is the one over maximal events. -/
theorem riemannMax_eq {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ} {J : Type*} [Fintype J]
    {x : J → ℝ} {E : J → Finset S} (h : IsRepresentation x E f) (hx : Function.Injective x) :
    riemannMax v f = riemannSum v x E := by
  classical
  have hs : Finset.univ.image f ⊆ Finset.univ.image x := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj⟩ := h.cover s
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, (h.value j s hj).symm⟩
  rw [riemannMax, Finset.sum_subset hs fun t _ ht => ?_, Finset.sum_image fun i _ j _ hij => hx hij,
    riemannSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ext s
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, hs⟩
      obtain ⟨i, hi⟩ := h.cover s
      rwa [← hx ((h.value i s hi).symm.trans hs)]
    · exact fun hs => ⟨Finset.mem_univ s, h.value j s hs⟩
  · have : (Finset.univ.filter fun s => f s = t) = ∅ := Finset.filter_eq_empty_iff.2 fun s _ hs =>
      ht (Finset.mem_image.2 ⟨s, Finset.mem_univ s, hs⟩)
    rw [this, h0, mul_zero]

/-- The function `f_ε = (1 + ε, A; 1, B; 0, (A ∪ B)ᶜ)` (Gilboa, p. 210). -/
def bump (A B : Finset S) (e : ℝ) (s : S) : ℝ := if s ∈ A then 1 + e else if s ∈ B then 1 else 0

/-- The events of the representation of `bump A B e`. -/
def bumpEvents (A B : Finset S) : Fin 3 → Finset S := ![A, B, (A ∪ B)ᶜ]

theorem bump_representation {A B : Finset S} (hAB : Disjoint A B) (e : ℝ) :
    IsRepresentation ![1 + e, 1, 0] (bumpEvents A B) (bump A B e) := by
  have h1 : ∀ s, s ∈ B → s ∉ A := fun s hB hA => Finset.disjoint_left.1 hAB hA hB
  have h2 : Disjoint A (A ∪ B)ᶜ :=
    disjoint_compl_right.mono_right (Finset.compl_subset_compl.2 Finset.subset_union_left)
  have h3 : Disjoint B (A ∪ B)ᶜ :=
    disjoint_compl_right.mono_right (Finset.compl_subset_compl.2 Finset.subset_union_right)
  refine ⟨fun i j hij => ?_, fun s => ?_, fun j s hs => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hAB | exact hAB.symm | exact h2 | exact h2.symm |
        exact h3 | exact h3.symm
  · by_cases hA : s ∈ A
    · exact ⟨0, hA⟩
    · by_cases hB : s ∈ B
      · exact ⟨1, hB⟩
      · exact ⟨2, by simp [bumpEvents, hA, hB]⟩
  · fin_cases j
    · have hs : s ∈ A := hs
      simp [bump, hs]
    · have hs : s ∈ B := hs
      simp [bump, hs, h1 s hs]
    · have hs : s ∈ (A ∪ B)ᶜ := hs
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hs
      simp [bump, hs.1, hs.2]

/-- The function `f₀` is the indicator function of `A ∪ B`, with the shorter representation
`(1, A ∪ B; 0, (A ∪ B)ᶜ)` (Gilboa, p. 209). -/
theorem bump_zero_representation (A B : Finset S) :
    IsRepresentation ![1, 0] ![A ∪ B, (A ∪ B)ᶜ] (bump A B 0) := by
  refine ⟨fun i j hij => ?_, fun s => ?_, fun j s hs => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact disjoint_compl_right | exact disjoint_compl_left
  · by_cases h : s ∈ A ∪ B
    · exact ⟨0, h⟩
    · exact ⟨1, Finset.mem_compl.2 h⟩
  · fin_cases j
    · have hs : s ∈ A ∪ B := hs
      rcases Finset.mem_union.1 hs with h | h <;> simp [bump, h]
    · have hs : s ∈ (A ∪ B)ᶜ := hs
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hs
      simp [bump, hs.1, hs.2]

/-- **1. Ambiguity** (Gilboa, p. 209): for disjoint `A` and `B` the two representations of the same
function have the sums `v A + v B` and `v (A ∪ B)`; so they agree for all disjoint events only if
`v` is additive. -/
theorem claim_16_1_ambiguity (v : Finset S → ℝ) {A B : Finset S} (hAB : Disjoint A B) :
    IsRepresentation ![1, 1, 0] (bumpEvents A B) (bump A B 0) ∧
    IsRepresentation ![1, 0] ![A ∪ B, (A ∪ B)ᶜ] (bump A B 0) ∧
    riemannSum v ![1, 1, 0] (bumpEvents A B) = v A + v B ∧
    riemannSum v ![1, 0] ![A ∪ B, (A ∪ B)ᶜ] = v (A ∪ B) := by
  refine ⟨?_, bump_zero_representation A B, ?_, ?_⟩
  · simpa using bump_representation hAB 0
  · simp [riemannSum, Fin.sum_univ_three, bumpEvents]
  · simp [riemannSum, Fin.sum_univ_two]

/-- `R(f_ε, v) = (1 + ε) v(A) + v(B)` for small `ε ≠ 0` (Gilboa, p. 210). -/
theorem riemannMax_bump {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S} (hAB : Disjoint A B)
    {e : ℝ} (he : e ≠ 0) (he' : -1 < e) : riemannMax v (bump A B e) = (1 + e) * v A + v B := by
  have hx : Function.Injective ![1 + e, 1, 0] := by
    have h1 : (1 + e : ℝ) ≠ 0 := by linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by simp [he, h1, h1.symm])
  rw [riemannMax_eq h0 (bump_representation hAB e) hx]
  simp [riemannSum, Fin.sum_univ_three, bumpEvents]

/-- `R(f₀, v) = v(A ∪ B)` (Gilboa, p. 210). -/
theorem riemannMax_bump_zero {v : Finset S → ℝ} (h0 : v ∅ = 0) (A B : Finset S) :
    riemannMax v (bump A B 0) = v (A ∪ B) := by
  have hx : Function.Injective ![(1 : ℝ), 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [riemannMax_eq h0 (bump_zero_representation A B) hx]
  simp [riemannSum, Fin.sum_univ_two]

omit [Fintype S] in
/-- `f_ε → f₀` as `ε → 0` (Gilboa, p. 210). -/
theorem bump_continuous (A B : Finset S) : Continuous (bump A B) := by
  refine continuous_pi fun s => ?_
  unfold bump
  split_ifs <;> fun_prop

/-- **2. Discontinuity** (Gilboa, p. 210): `R(f_ε, v) → v(A) + v(B)` as `ε → 0`, while
`R(f₀, v) = v(A ∪ B)`. If the two differ, `R(·, v)` is not continuous. -/
theorem claim_16_1_discontinuity {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S}
    (hAB : Disjoint A B) :
    Tendsto (fun e => riemannMax v (bump A B e)) (𝓝[≠] 0) (𝓝 (v A + v B)) ∧
    riemannMax v (bump A B 0) = v (A ∪ B) ∧
    (v (A ∪ B) ≠ v A + v B → ¬ Continuous (riemannMax v)) := by
  have h1 : Tendsto (fun e => riemannMax v (bump A B e)) (𝓝[≠] 0) (𝓝 (v A + v B)) := by
    have h2 : Tendsto (fun e : ℝ => (1 + e) * v A + v B) (𝓝[≠] 0) (𝓝 (v A + v B)) := by
      have : Continuous fun e : ℝ => (1 + e) * v A + v B := by fun_prop
      have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h3
    refine h2.congr' ?_
    have h4 : ∀ᶠ e : ℝ in 𝓝[≠] 0, -1 < e :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [h4, self_mem_nhdsWithin] with e he he'
    exact (riemannMax_bump h0 hAB he' he).symm
  refine ⟨h1, riemannMax_bump_zero h0 A B, fun hne hc => hne ?_⟩
  have h5 := ((hc.comp (bump_continuous A B)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h6 := tendsto_nhds_unique h5 h1
  simpa [riemannMax_bump_zero h0] using h6

/-- **3. Violation of monotonicity** (Gilboa, p. 210): if `v(A ∪ B) > v(A) + v(B)`, then for all
small `ε > 0` the function `f_ε` dominates `f₀` but `R(f_ε, v) < R(f₀, v)`; if
`v(A ∪ B) < v(A) + v(B)`, the same happens in the other direction for `ε < 0` close to `0`. -/
theorem claim_16_1_monotonicity_violated {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S}
    (hAB : Disjoint A B) :
    (v A + v B < v (A ∪ B) → ∀ᶠ e in 𝓝[>] (0 : ℝ), (∀ s, bump A B 0 s ≤ bump A B e s) ∧
      riemannMax v (bump A B e) < riemannMax v (bump A B 0)) ∧
    (v (A ∪ B) < v A + v B → ∀ᶠ e in 𝓝[<] (0 : ℝ), (∀ s, bump A B e s ≤ bump A B 0 s) ∧
      riemannMax v (bump A B 0) < riemannMax v (bump A B e)) := by
  have h1 := (claim_16_1_discontinuity h0 hAB).1
  constructor
  · intro h
    have h2 := (h1.mono_left (nhdsWithin_mono 0 fun e (he : 0 < e) => he.ne')).eventually
      (gt_mem_nhds h)
    filter_upwards [h2, self_mem_nhdsWithin] with e he he'
    refine ⟨fun s => ?_, by rwa [riemannMax_bump_zero h0]⟩
    have : (0 : ℝ) < e := he'
    unfold bump
    split_ifs <;> linarith
  · intro h
    have h2 := (h1.mono_left (nhdsWithin_mono 0 fun e (he : e < 0) => he.ne)).eventually
      (lt_mem_nhds h)
    filter_upwards [h2, self_mem_nhdsWithin] with e he he'
    refine ⟨fun s => ?_, by rwa [riemannMax_bump_zero h0]⟩
    have : e < (0 : ℝ) := he'
    unfold bump
    split_ifs <;> linarith

/-- **The integral of `f_ε`** (Gilboa, p. 211): for `ε ≥ 0` the water fills
`1 · v(A ∪ B) + ε · v(A)`. -/
theorem claim_16_2_water {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S} (hAB : Disjoint A B)
    {e : ℝ} (he : 0 ≤ e) : choquet v (bump A B e) = 1 * v (A ∪ B) + e * v A := by
  have hx : Antitone ![1 + e, 1, 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have h1 : firstEvents (bumpEvents A B) 1 = A := by
    have := firstEvents_succ (bumpEvents A B) 0
    rw [Fin.val_zero, zero_add, firstEvents_zero, Finset.empty_union] at this
    exact this
  have h2 : firstEvents (bumpEvents A B) 2 = A ∪ B := by
    have := firstEvents_succ (bumpEvents A B) 1
    rw [Fin.val_one, h1] at this
    exact this
  rw [claim_16_3_increments h0 (bump_representation hAB e) hx, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, firstEvents_zero, h0, h1, h2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]
  ring

/-- For `-1 ≤ ε ≤ 0` the integral of `f_ε` is `(1 + ε) v(A ∪ B) + (-ε) v(B)` (Gilboa, p. 211). -/
theorem claim_16_2_water_neg {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S}
    (hAB : Disjoint A B) {e : ℝ} (he : e ≤ 0) (he' : -1 ≤ e) :
    choquet v (bump A B e) = (1 + e) * v (A ∪ B) + -e * v B := by
  rcases eq_or_lt_of_le he' with rfl | h
  · have e1 : bump A B (-1) = fun s => if s ∈ B then (1 : ℝ) else 0 := by
      funext s
      unfold bump
      by_cases hA : s ∈ A
      · simp [hA, Finset.disjoint_left.1 hAB hA]
      · simp [hA]
    rw [e1, choquet_indicator h0]
    ring
  · have h3 : 0 < 1 + e := by linarith
    have h1 : (fun s => (1 + e) * bump B A (-e / (1 + e)) s) = bump A B e := by
      funext s
      unfold bump
      by_cases hA : s ∈ A
      · simp [hA, Finset.disjoint_left.1 hAB hA]
      · by_cases hB : s ∈ B
        · simp only [hA, hB, ↓reduceIte]
          field_simp
          ring
        · simp [hA, hB]
    rw [← h1, claim_16_3_homogeneous h0 _ h3.le,
      claim_16_2_water h0 hAB.symm (div_nonneg (by linarith) h3.le), Finset.union_comm]
    field_simp

/-- **The water level is continuous at `ε = 0`** (Gilboa, p. 211), without monotonicity of `v`. -/
theorem claim_16_2_water_continuous {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S}
    (hAB : Disjoint A B) :
    Tendsto (fun e => choquet v (bump A B e)) (𝓝 0) (𝓝 (choquet v (bump A B 0))) := by
  have hr : ∀ᶠ e : ℝ in 𝓝 0, |choquet v (bump A B e) - v (A ∪ B)| ≤
      |e| * (|v A| + |v B| + |v (A ∪ B)|) := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with e he
    rcases le_total 0 e with h | h
    · rw [claim_16_2_water h0 hAB h]
      have e1 : 1 * v (A ∪ B) + e * v A - v (A ∪ B) = e * v A := by ring
      rw [e1, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg e)
      linarith [abs_nonneg (v B), abs_nonneg (v (A ∪ B))]
    · rw [claim_16_2_water_neg h0 hAB h he.le]
      have e1 : (1 + e) * v (A ∪ B) + -e * v B - v (A ∪ B) = e * (v (A ∪ B) - v B) := by ring
      rw [e1, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg e)
      linarith [abs_nonneg (v A)]
  have hz : choquet v (bump A B 0) = v (A ∪ B) := by
    rw [claim_16_2_water h0 hAB le_rfl]
    ring
  rw [hz, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun e : ℝ => |e| * (|v A| + |v B| + |v (A ∪ B)|) := by fun_prop
  have h1 := hc.tendsto 0
  rw [abs_zero, zero_mul] at h1
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hr h1

end Gilboa.ChoquetUtility
