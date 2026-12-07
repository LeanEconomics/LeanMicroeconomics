/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.Semicontinuity

/-!
# Continuity and insatiability dependencies

Kreps I, Problem 10.4, p. 256. Lower semicontinuity supplies binding utility and
strict-quasiconcavity uniqueness; upper semicontinuity supplies attainment, positive
cost, unbounded cost and closed demand graphs. Local insatiability supplies the other
half of joint value continuity. The hypotheses are separated statement by statement.
The uniqueness argument adapts ClassicalDemand.ExpBasic.exercise_3_E_4_unique,
attributed to MWG Chapter 3 at repository commit 1d3b13b.
-/

namespace Kreps.ExpenditureMinimization
open ClassicalDemand ConsumerChoice Filter Topology
variable {k : ℕ}

/-- Problem 10.4: lower semicontinuity alone supplies the contraction step. -/
theorem lowerSemicontinuous_scale_down {u : (Fin k → ℝ) → ℝ}
    (hu : LowerSemicontinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) {v : ℝ} (hv : v < u x) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ v < u (a • x) := by
  have hpath : Tendsto (fun a : ℝ => a • x) (𝓝[<] 1) (𝓝[nonnegOrthant k] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun a : ℝ => a • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha i
      exact mul_nonneg ha.1.le (hx i)
  have he : ∀ᶠ a : ℝ in 𝓝[<] 1, v < u (a • x) := hpath.eventually (hu x hx v hv)
  have hI : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a, ha, hau⟩ := (hI.and he).exists
  exact ⟨a, ha.1, ha.2, hau⟩

/-- Problem 10.4, Proposition 10.2d: lower semicontinuity gives binding utility. -/
theorem lowerSemicontinuous_binding {u : (Fin k → ℝ) → ℝ}
    (hu : LowerSemicontinuousOn u (nonnegOrthant k)) {p x : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : u 0 ≤ v) (hx : x ∈ HicksianDemand u p v) :
    u x = v := by
  apply le_antisymm ?_ hx.1.2
  by_contra hn
  have hxu : v < u x := lt_of_not_ge hn
  have hne : x ≠ 0 := by intro h; rw [h] at hxu; exact (not_lt_of_ge hv) hxu
  obtain ⟨a, ha0, ha1, hau⟩ := lowerSemicontinuous_scale_down hu hx.1.1 hxu
  have hcost := hx.2 (a • x) ⟨fun i => mul_nonneg ha0.le (hx.1.1 i), hau.le⟩
  rw [dotProduct_smul, smul_eq_mul] at hcost
  nlinarith [exp_dotProduct_pos hp hx.1.1 hne]

/-- Problem 10.4, Proposition 10.2c: lower semicontinuity suffices for uniqueness under
strict quasiconcavity. This adapts the attributed ExpBasic.exercise_3_E_4_unique proof. -/
theorem lowerSemicontinuous_strictlyQuasiconcave_unique {u : (Fin k → ℝ) → ℝ}
    (hu : LowerSemicontinuousOn u (nonnegOrthant k))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant k) u) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (v : ℝ) : (HicksianDemand u p v).Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hxy : p ⬝ᵥ x = p ⬝ᵥ y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  let z : Fin k → ℝ := (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y
  have hz : z ∈ nonnegOrthant k := convex_nonnegOrthant k hx.1.1 hy.1.1
    (by norm_num) (by norm_num) (by norm_num)
  have hzu : v < u z := hq.2 x hx.1.1 y hy.1.1 hne (1 / 2)
    (by norm_num) (by norm_num) v hx.1.2 hy.1.2
  have hpz : p ⬝ᵥ z = p ⬝ᵥ x := by
    dsimp [z]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hxy]
    ring
  have hz0 : z ≠ 0 := by
    intro he
    have hx0 : p ⬝ᵥ x = 0 := by rw [← hpz, he, dotProduct_zero]
    have hxx : x = 0 := by
      by_contra h
      exact (exp_dotProduct_pos hp hx.1.1 h).ne' hx0
    have hyy : y = 0 := by
      by_contra h
      exact (exp_dotProduct_pos hp hy.1.1 h).ne' (hxy ▸ hx0)
    exact hne (hxx.trans hyy.symm)
  obtain ⟨a, ha0, ha1, hau⟩ := lowerSemicontinuous_scale_down hu hz hzu
  have hmin := hx.2 (a • z) ⟨fun i => mul_nonneg ha0.le (hz i), hau.le⟩
  rw [dotProduct_smul, smul_eq_mul, hpz] at hmin
  have hpos := exp_dotProduct_pos hp hz hz0
  rw [hpz] at hpos
  nlinarith

/-- Problem 10.4, Proposition 10.4b: upper semicontinuity gives strictly positive cost
above zero-bundle utility whenever the target is feasible. -/
theorem upperSemicontinuous_expenditure_pos {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : u 0 < v)
    (hne : (empConstraintSet u v).Nonempty) : 0 < expenditure u p v := by
  obtain ⟨x, hx⟩ := upperSemicontinuous_expenditure_attained hu hp hne
  rw [expenditure_eq_of_mem hx]
  apply exp_dotProduct_pos hp hx.1.1
  intro he
  subst x
  exact (not_le_of_gt hv) hx.1.2

/-- Problem 10.4, Proposition 10.4c: lower semicontinuity gives strict target increase
as soon as the higher target has a minimizing bundle; no local insatiability is needed. -/
theorem lowerSemicontinuous_expenditure_strict {u : (Fin k → ℝ) → ℝ}
    (hu : LowerSemicontinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v w : ℝ} (hv : u 0 ≤ v) (hvw : v < w)
    (hne : (HicksianDemand u p w).Nonempty) : expenditure u p v < expenditure u p w := by
  obtain ⟨x, hx⟩ := hne
  have hxu : v < u x := hvw.trans_le hx.1.2
  have hx0 : x ≠ 0 := by intro he; rw [he] at hxu; exact (not_lt_of_ge hv) hxu
  obtain ⟨a, ha0, ha1, hau⟩ := lowerSemicontinuous_scale_down hu hx.1.1 hxu
  have hle := supportFn_le (exp_bddBelow (u := u) hp v)
    (show a • x ∈ empConstraintSet u v from ⟨fun i => mul_nonneg ha0.le (hx.1.1 i), hau.le⟩)
  change expenditure u p v ≤ p ⬝ᵥ (a • x) at hle
  rw [dotProduct_smul, smul_eq_mul] at hle
  rw [expenditure_eq_of_mem hx]
  exact hle.trans_lt (by nlinarith [exp_dotProduct_pos hp hx.1.1 hx0])

/-- Problem 10.4, Proposition 10.4e: upper semicontinuity and global insatiability
already force expenditure to become unbounded. -/
theorem upperSemicontinuous_expenditure_unbounded {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) (hg : GloballyInsatiable u)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (K : ℝ) :
    ∃ v, AdmissibleTarget u v ∧ K < expenditure u p v := by
  obtain ⟨x, hx⟩ := upperSemicontinuous_consumer_attained hu hp (le_max_right K 0)
  obtain ⟨y, hy, hxy⟩ := hg x hx.1.1
  obtain ⟨z, hz, hyz⟩ := hg y hy
  have hv : AdmissibleTarget u (u y) :=
    ⟨(hx.2 0 (zero_mem_budgetSet p (le_max_right K 0))).trans hxy.le, z, hz, hyz⟩
  refine ⟨u y, hv, ?_⟩
  obtain ⟨w, hw⟩ := upperSemicontinuous_expenditure_attained hu hp ⟨y, hy, le_rfl⟩
  rw [expenditure_eq_of_mem hw]
  by_contra hn
  have hb : w ∈ budgetSet p (max K 0) :=
    ⟨hw.1.1, (le_of_not_gt hn).trans (le_max_left K 0)⟩
  exact (not_le_of_gt hxy) (hw.1.2.trans (hx.2 w hb))

/-- Upper semicontinuous utility and continuous expenditure suffice for the complete
closed-graph conclusion, on any continuously parameterized family. -/
theorem upperSemicontinuous_hicksian_sequential {P : Type*} [TopologicalSpace P]
    {u : (Fin k → ℝ) → ℝ} (hu : UpperSemicontinuousOn u (nonnegOrthant k))
    (p : P → Fin k → ℝ) (v : P → ℝ) (hp : Continuous p) (hv : Continuous v)
    (hpos : ∀ q, StrictlyPositive (p q))
    (he : Continuous (fun q => expenditure u (p q) (v q))) :
    ConsumerDemand.SequentialUpper (fun q => HicksianDemand u (p q) (v q)) := by
  intro q x q₀ x₀ hq hx hmem
  have hfeas : x₀ ∈ empConstraintSet u (v q₀) :=
    (upperSemicontinuous_constraint_graph hu).mem_of_tendsto
      (hx.prodMk_nhds (hv.continuousAt.tendsto.comp hq))
      (Eventually.of_forall fun n => (hmem n).1)
  have hc : Continuous (fun z : P × (Fin k → ℝ) => p z.1 ⬝ᵥ z.2) := by
    unfold dotProduct
    fun_prop
  have hval : p q₀ ⬝ᵥ x₀ = expenditure u (p q₀) (v q₀) :=
    tendsto_nhds_unique (hc.continuousAt.tendsto.comp (hq.prodMk_nhds hx))
      ((he.continuousAt.tendsto.comp hq).congr fun n => expenditure_eq_of_mem (hmem n))
  refine ⟨hfeas, fun y hy => ?_⟩
  rw [hval]
  exact supportFn_le (exp_bddBelow (hpos q₀) _) hy

/-- Problem 10.4, Proposition 10.3a: upper semicontinuity suffices for fixed-target
attainment, the upper correspondence condition and local compact boundedness. -/
theorem upperSemicontinuous_fixed_target_demand {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) {v : ℝ} (hv : AdmissibleTarget u v) :
    (∀ p : posPrices k, (HicksianDemand u p.val v).Nonempty) ∧
      ConsumerDemand.SequentialUpper (fun p : posPrices k => HicksianDemand u p.val v) ∧
      ConsumerDemand.LocalCompactBound (fun p : posPrices k => HicksianDemand u p.val v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨x, hx, hvx⟩ := hv.2
    exact upperSemicontinuous_expenditure_attained hu p.property ⟨x, hx, hvx.le⟩
  · exact upperSemicontinuous_hicksian_sequential hu Subtype.val (fun _ => v)
      continuous_subtype_val continuous_const (fun p => p.property)
      (continuousOn_iff_continuous_domRestrict.mp (proposition_10_3a_value u v))
  · let f : posPrices k → ExpenditureDomain u := fun p => ⟨(p.val, v), p.property, hv⟩
    have hf : Continuous f := by fun_prop
    intro p
    obtain ⟨K, hK, hb⟩ := hicksian_localCompactBound u (f p)
    exact ⟨K, hK, hf.continuousAt.tendsto.eventually hb⟩

/-- Problem 10.4, Proposition 10.3b: upper semicontinuity plus local insatiability gives
the joint correspondence conclusions as well as joint value continuity. -/
theorem upperSemicontinuous_joint_demand {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    (∀ q, (HicksianCorrespondence u q).Nonempty) ∧
      ConsumerDemand.SequentialUpper (HicksianCorrespondence u) ∧
      ConsumerDemand.LocalCompactBound (HicksianCorrespondence u) := by
  let F : ExpenditureDomain u → FeasibleExpenditureDomain u := fun q => ⟨q.val, q.property.1, by
    obtain ⟨x, hx, hvx⟩ := q.property.2.2
    exact ⟨x, hx, hvx.le⟩⟩
  have hF : Continuous F := continuous_subtype_val.subtype_mk _
  have he := (upperSemicontinuous_locallyNonsatiated_expenditure_continuous hu hl).comp hF
  refine ⟨?_, ?_, hicksian_localCompactBound u⟩
  · intro q
    exact upperSemicontinuous_expenditure_attained hu q.property.1 (F q).property.2
  · exact upperSemicontinuous_hicksian_sequential hu (fun q : ExpenditureDomain u => q.val.1)
      (fun q => q.val.2) (by fun_prop) (by fun_prop) (fun q => q.property.1) he

end Kreps.ExpenditureMinimization
