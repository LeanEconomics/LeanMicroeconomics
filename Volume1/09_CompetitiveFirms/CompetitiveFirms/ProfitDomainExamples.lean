/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProductionDuality
import CompetitiveFirms.ProductionProperties

/-!
# Profit-domain and nonattainment examples

Kreps, pp. 201–203 and Problems 9.2, 9.7, 9.8 and 9.10(c), pp. 230–232.
The full dominance statement retains the everywhere-infinite case explicitly.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- A closed convex free-disposal technology with a freely available second output. -/
def LeftHalfspace : Set (Fin 2 → ℝ) := {z | z 0 ≤ 0}

/-- The halfspace satisfies the stated geometry but is not the whole space. -/
theorem leftHalfspace_geometry : IsClosed LeftHalfspace ∧ Convex ℝ LeftHalfspace ∧
    FreeDisposal LeftHalfspace ∧ LeftHalfspace ≠ Set.univ := by
  refine ⟨isClosed_le (continuous_apply 0) continuous_const, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb _
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy)
  · intro x hx y hy
    exact (hy 0).trans hx
  · intro he
    have h : (![1, 0] : Fin 2 → ℝ) ∈ LeftHalfspace := by rw [he]; trivial
    norm_num [LeftHalfspace] at h

/-- A positive price on the unrestricted output makes profit infinite. -/
theorem leftHalfspace_profit_top {p : Fin 2 → ℝ} (hp : 0 < p 1) :
    profitFn LeftHalfspace p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let z : Fin 2 → ℝ := ![0, (R + 1) / p 1]
  have hz : z ∈ LeftHalfspace := by simp [LeftHalfspace, z]
  refine ⟨p ⬝ᵥ z, ⟨z, hz, rfl⟩, ?_⟩
  simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_add]
  rw [mul_div_cancel₀ _ hp.ne']
  linarith

/-- Problem 9.7: distinct regular disposal sets can have identical infinite positive-price
profits. -/
theorem problem_9_7_infinite_profit :
    ∃ Z W : Set (Fin 2 → ℝ), IsClosed Z ∧ Convex ℝ Z ∧ FreeDisposal Z ∧
      IsClosed W ∧ Convex ℝ W ∧ FreeDisposal W ∧ Z ≠ W ∧
      ∀ p, StrictlyPositive p → profitFn Z p = ⊤ ∧ profitFn W p = ⊤ := by
  refine ⟨LeftHalfspace, Set.univ, leftHalfspace_geometry.1,
    leftHalfspace_geometry.2.1, leftHalfspace_geometry.2.2.1,
    isClosed_univ, convex_univ, fun _ _ _ _ => trivial,
    leftHalfspace_geometry.2.2.2, fun p hp => ?_⟩
  have h := leftHalfspace_profit_top (hp 1)
  refine ⟨h, top_unique ?_⟩
  rw [← h]
  exact profitFn_mono (Set.subset_univ _) p

/-- Problem 9.8: full profit dominance, including the everywhere-infinite dominating case. -/
theorem problem_9_8_full {k : ℕ} (Z W : Set (Fin k → ℝ)) :
    (∀ p, StrictlyPositive p → profitFn Z p ≤ profitFn W p) ↔
      (∀ p, StrictlyPositive p → profitFn W p = ⊤) ∨
        ClosedFreeDisposalHull Z ⊆ ClosedFreeDisposalHull W := by
  constructor
  · intro h
    by_cases hw : ∃ p, StrictlyPositive p ∧ profitFn W p < ⊤
    · obtain ⟨p, hp, hw⟩ := hw
      exact Or.inr ((problem_9_8 hp hw).mpr h)
    · left
      intro p hp
      exact top_unique (le_of_not_gt (fun hn => hw ⟨p, hp, hn⟩))
  · rintro (h | h) p hp
    · rw [h p hp]; exact le_top
    · rw [← profitFn_closedFreeDisposalHull Z (fun i => (hp i).le),
        ← profitFn_closedFreeDisposalHull W (fun i => (hp i).le)]
      exact profitFn_mono h p

/-- The whole-space technology has infinite profit at every nonzero price. -/
theorem profitFn_univ_nonzero {k : ℕ} {p : Fin k → ℝ} (hp : p ≠ 0) :
    profitFn Set.univ p = ⊤ := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hp (funext hn)
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let z : Fin k → ℝ := Pi.single i ((R + 1) / p i)
  refine ⟨p ⬝ᵥ z, ⟨z, trivial, rfl⟩, ?_⟩
  simp only [z, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [mul_div_cancel₀ _ hi]
  linarith

/-- A closed unbounded technology whose strictly positive-price supremum is not attained. -/
def ClosedUnattainedTechnology : Set (Fin 2 → ℝ) :=
  {z | 0 ≤ z 0 ∧ z 0 * (z 0 + z 1) ≤ -1}

/-- The nonattainment example is closed despite its unbounded escaping plans. -/
theorem closedUnattained_closed : IsClosed ClosedUnattainedTechnology :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le ((continuous_apply 0).mul ((continuous_apply 0).add (continuous_apply 1)))
      continuous_const)

/-- Every feasible plan has strictly negative profit at prices (1, 1). -/
theorem closedUnattained_cost_negative {z : Fin 2 → ℝ} (hz : z ∈ ClosedUnattainedTechnology) :
    (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ z < 0 := by
  have hz0 : 0 < z 0 := by
    apply lt_of_le_of_ne hz.1
    intro he
    have h := hz.2
    rw [← he] at h
    norm_num at h
  simp only [dotProduct, Fin.sum_univ_two, one_mul]
  by_contra hn
  have := mul_nonneg hz0.le (le_of_not_gt hn)
  linarith [hz.2]

/-- Explicit feasible plans have profit arbitrarily close to zero from below. -/
theorem closedUnattained_near_zero {r : ℝ} (hr : r < 0) :
    ∃ z ∈ ClosedUnattainedTechnology, (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ z = r / 2 := by
  let z : Fin 2 → ℝ := ![-2 / r, 2 / r + r / 2]
  have he : z 0 + z 1 = r / 2 := by dsimp [z]; ring
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · dsimp [z]
    exact (div_pos_of_neg_of_neg (by norm_num) hr).le
  · change z 0 * (z 0 + z 1) ≤ -1
    rw [he]
    dsimp [z]
    have heq : -2 / r * (r / 2) = -1 := by field_simp [hr.ne]
    exact heq.le
  · simpa only [dotProduct, Fin.sum_univ_two, one_mul] using he

/-- The extended supremum at prices (1, 1) is finite and equal to zero. -/
theorem closedUnattained_profit_zero :
    profitFn ClosedUnattainedTechnology (fun _ => 1) = 0 := by
  apply le_antisymm
  · exact profitFn_le fun z hz => EReal.coe_le_coe_iff.mpr (closedUnattained_cost_negative hz).le
  · by_contra hn
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp hr2
    obtain ⟨z, hz, he⟩ := closedUnattained_near_zero hr
    have hb := (le_profitFn (p := fun _ => 1) hz).trans hr1.le
    rw [he] at hb
    have := EReal.coe_le_coe_iff.mp hb
    linarith

/-- The finite supremum is not attained, even though the technology is closed. -/
theorem closedUnattained_supply_empty : supply ClosedUnattainedTechnology (fun _ => 1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have he := profitFn_eq_of_mem_supply hz
  rw [closedUnattained_profit_zero] at he
  have hzero : (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ z = 0 := EReal.coe_eq_coe_iff.mp he.symm
  exact (closedUnattained_cost_negative hz.1).ne hzero

/-- Problem 9.10(c): the whole-space technology has finite profit exactly at zero. -/
theorem profitFn_univ_finite_domain {k : ℕ} (p : Fin k → ℝ) :
    profitFn Set.univ p < ⊤ ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    rw [profitFn_univ_nonzero hp] at h
    exact lt_irrefl _ h
  · rintro rfl
    rw [profitFn_zero (Z := Set.univ) ⟨0, Set.mem_univ _⟩]
    exact EReal.coe_lt_top 0

/-- Problem 9.10(c): whole-space extended profit is discontinuous at zero. -/
theorem profitFn_univ_not_continuous_zero {k : ℕ} [Nonempty (Fin k)] :
    ¬ContinuousAt (profitFn (Set.univ : Set (Fin k → ℝ))) 0 := by
  intro h
  have hc : Continuous (fun t : ℝ => (fun _ : Fin k => t)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (fun _ : Fin k => t)) (𝓝[>] 0) (𝓝 0) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl := h.tendsto.comp ht
  rw [profitFn_zero (Z := Set.univ) ⟨0, Set.mem_univ _⟩] at hl
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      profitFn (Set.univ : Set (Fin k → ℝ)) (fun _ => t) = ⊤ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply profitFn_univ_nonzero
    intro hz
    have hzero := congrFun hz (Classical.arbitrary (Fin k))
    exact (ne_of_gt ht) hzero
  have heq : (0 : EReal) = ⊤ := tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds
  exact EReal.coe_ne_top 0 heq

/-- A nonclosed one-input technology excluding shutdown but approaching it. -/
def StrictNegativeTechnology : Set (Fin 1 → ℝ) := {z | z 0 < 0}

/-- Its positive-price extended profit is zero. -/
theorem strictNegative_profit_zero {p : Fin 1 → ℝ} (hp : 0 < p 0) :
    profitFn StrictNegativeTechnology p = 0 := by
  apply le_antisymm
  · apply profitFn_le
    intro z hz
    apply EReal.coe_le_coe_iff.mpr
    simpa only [dotProduct, Fin.sum_univ_one] using (mul_neg_of_pos_of_neg hp hz).le
  · by_contra hn
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp hr2
    let z : Fin 1 → ℝ := fun _ => r / (2 * p 0)
    have hz : z ∈ StrictNegativeTechnology := div_neg_of_neg_of_pos hr (by positivity)
    have he : p ⬝ᵥ z = r / 2 := by
      simp only [dotProduct, Fin.sum_univ_one, z]
      field_simp
    have hb := (le_profitFn (p := p) hz).trans hr1.le
    rw [he] at hb
    have := EReal.coe_le_coe_iff.mp hb
    linarith

/-- Problem 9.2: unrestricted technologies with the same profit need not share shutdown. -/
theorem problem_9_2_nonidentification :
    ∃ Z W : Set (Fin 1 → ℝ), (0 : Fin 1 → ℝ) ∈ Z ∧ 0 ∉ W ∧
      ∀ p, StrictlyPositive p → profitFn Z p = 0 ∧ profitFn W p = 0 := by
  refine ⟨{0}, StrictNegativeTechnology, Set.mem_singleton 0, ?_, fun p hp => ?_⟩
  · simp [StrictNegativeTechnology]
  · exact ⟨by simp [profitFn], strictNegative_profit_zero (hp 0)⟩

/-- The nonclosed technology never attains its finite positive-price supremum. -/
theorem strictNegative_supply_empty {p : Fin 1 → ℝ} (hp : 0 < p 0) :
    supply StrictNegativeTechnology p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have he := profitFn_eq_of_mem_supply hz
  rw [strictNegative_profit_zero hp] at he
  have hzero : p ⬝ᵥ z = 0 := EReal.coe_eq_coe_iff.mp he.symm
  have hneg : p ⬝ᵥ z < 0 := by
    simpa only [dotProduct, Fin.sum_univ_one] using mul_neg_of_pos_of_neg hp hz.1
  exact hneg.ne hzero

/-- The negative orthant satisfies the positive-price recession condition. -/
theorem nonpositiveTechnology_recession :
    RecessionProperty (Set.Iic (0 : Fin 1 → ℝ)) := by
  apply recession_of_finitePositiveProfit
  intro p hp
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simp only [dotProduct, Fin.sum_univ_one]
  exact mul_nonpos_of_nonneg_of_nonpos (hp 0).le (hz 0)

/-- Problem 9.7: at a boundary price supply can be unbounded despite recession. -/
theorem problem_9_7_zero_price_unbounded_supply :
    supply (Set.Iic (0 : Fin 1 → ℝ)) 0 = Set.Iic 0 ∧
      ¬Bornology.IsBounded (supply (Set.Iic (0 : Fin 1 → ℝ)) 0) := by
  have he : supply (Set.Iic (0 : Fin 1 → ℝ)) 0 = Set.Iic 0 := by
    ext z
    simp [supply]
  refine ⟨he, ?_⟩
  rw [he]
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let z : Fin 1 → ℝ := fun _ => -(|R| + 1)
  have hz : z ∈ Set.Iic (0 : Fin 1 → ℝ) := fun _ => by
    change -(|R| + 1) ≤ 0
    linarith [abs_nonneg R]
  have h := (norm_le_pi_norm z 0).trans (hR z hz)
  have habs : ‖z 0‖ = |R| + 1 := by
    simp only [z, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ |R| + 1)]
  rw [habs] at h
  linarith [le_abs_self R]

/-- The boundary-price example is closed, convex, free-disposal and permits shutdown. -/
theorem nonpositiveTechnology_regular :
    IsClosed (Set.Iic (0 : Fin 1 → ℝ)) ∧ Convex ℝ (Set.Iic (0 : Fin 1 → ℝ)) ∧
      FreeDisposal (Set.Iic (0 : Fin 1 → ℝ)) ∧
      RecessionProperty (Set.Iic (0 : Fin 1 → ℝ)) ∧ (0 : Fin 1 → ℝ) ∈ Set.Iic 0 := by
  exact ⟨isClosed_Iic, convex_Iic _, fun _ hx _ hy => hy.trans hx,
    nonpositiveTechnology_recession, fun _ => le_rfl⟩

end Kreps.CompetitiveFirms
