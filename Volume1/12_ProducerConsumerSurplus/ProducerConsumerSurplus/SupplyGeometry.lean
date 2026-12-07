/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.ProducerEnvelope

/-!
# The four geometries of Figure 12.2

Kreps I, pp. 291–292. Explicit two-good technologies realize the figure's smooth
rising supply, filled-in flat face, constant output at a kink, and discrete supply
across a nonconvex gap. These are concrete realizations of the schematic figure;
the source supplies no numerical formulas. Each technology satisfies Assumption 12.1.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- A production graph with output `q` and input requirement `C q`, restricted to `Q`. -/
def CostTechnology (C : ℝ → ℝ) (Q : Set ℝ) : Set (Fin 2 → ℝ) :=
  {z | z 0 ∈ Q ∧ z 1 = -C (z 0)}

/-- The netput plan associated with output `q`. -/
def CostPlan (C : ℝ → ℝ) (q : ℝ) : Fin 2 → ℝ := ![q, -C q]

/-- The two-good price line holds the input price at one. -/
theorem priceLine_two_goods (p : ℝ) : PriceLine ![1, 1] 0 p = ![p, 1] := by
  ext i
  fin_cases i <;> simp [PriceLine]

/-- Profit on a cost graph is the usual scalar revenue-minus-cost expression. -/
theorem costTechnology_profit {C : ℝ → ℝ} {Q : Set ℝ} {z : Fin 2 → ℝ}
    (hz : z ∈ CostTechnology C Q) (p : ℝ) :
    PriceLine ![1, 1] 0 p ⬝ᵥ z = p * z 0 - C (z 0) := by
  rw [priceLine_two_goods]
  simp [dotProduct, Fin.sum_univ_two, hz.2, sub_eq_add_neg]

/-- Output supply is precisely the set of scalar profit maximizers on the output domain. -/
theorem cost_output_mem_iff (C : ℝ → ℝ) (Q : Set ℝ) (p q : ℝ) :
    q ∈ OutputSupply (CostTechnology C Q) ![1, 1] 0 p ↔
      q ∈ Q ∧ ∀ r ∈ Q, p * r - C r ≤ p * q - C q := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨hz.1.1, ?_⟩
    intro r hr
    have hmem : CostPlan C r ∈ CostTechnology C Q := by
      exact ⟨hr, rfl⟩
    have h := hz.2 (CostPlan C r) hmem
    rwa [costTechnology_profit hmem p, costTechnology_profit hz.1 p] at h
  · rintro ⟨hq, hmax⟩
    refine ⟨CostPlan C q, ⟨⟨hq, rfl⟩, ?_⟩, rfl⟩
    intro z hz
    rw [costTechnology_profit hz p, costTechnology_profit (show
      CostPlan C q ∈ CostTechnology C Q from ⟨hq, rfl⟩) p]
    exact hmax (z 0) hz.1

/-- A closed output domain and continuous cost give a closed technology. -/
theorem costTechnology_isClosed {C : ℝ → ℝ} (hC : Continuous C) {Q : Set ℝ}
    (hQ : IsClosed Q) : IsClosed (CostTechnology C Q) :=
  (hQ.preimage (continuous_apply 0)).inter
    (isClosed_eq (continuous_apply 1) ((hC.comp (continuous_apply 0)).neg))

/-- The cost graph is the image of its output parameterization. -/
theorem costTechnology_eq_image (C : ℝ → ℝ) (Q : Set ℝ) :
    CostTechnology C Q = CostPlan C '' Q := by
  ext z
  constructor
  · intro hz
    refine ⟨z 0, hz.1, ?_⟩
    ext i
    fin_cases i <;> simp [CostPlan, hz.2]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, rfl⟩

/-- Every continuous cost graph on a nonempty compact output domain meets Assumption 12.1. -/
theorem compact_costTechnology_assumptions {C : ℝ → ℝ} (hC : Continuous C)
    {Q : Set ℝ} (hQ : IsCompact Q) (hne : Q.Nonempty) :
    ProductionAssumptions (CostTechnology C Q) := by
  have hc : Continuous (CostPlan C) := by unfold CostPlan; fun_prop
  have hK : IsCompact (CostTechnology C Q) := by
    rw [costTechnology_eq_image]
    exact hQ.image hc
  have hne' : (CostTechnology C Q).Nonempty := by
    rw [costTechnology_eq_image]
    exact hne.image _
  exact ⟨hK.isClosed, hne', Production.recession_of_compact_generator hK
    (fun z hz => ⟨z, hz, le_rfl⟩)⟩

/-- The smooth quadratic-cost technology used for region 1 of Figure 12.2. -/
def SmoothTechnology : Set (Fin 2 → ℝ) := CostTechnology (fun q => q ^ 2 / 2) (Set.Ici 0)

/-- The unbounded smooth technology still satisfies the source recession condition. -/
theorem smoothTechnology_assumptions : ProductionAssumptions SmoothTechnology := by
  refine ⟨costTechnology_isClosed (by fun_prop) isClosed_Ici,
    ⟨CostPlan (fun q => q ^ 2 / 2) 0, by
    exact ⟨by simp [CostPlan], rfl⟩⟩, Production.recession_of_finitePositiveProfit ?_⟩
  intro p hp
  let c := p 0 / p 1
  have hc : p 1 * c = p 0 := mul_div_cancel₀ _ (hp 1).ne'
  refine ⟨p 1 * c ^ 2 / 2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : z 1 = -(z 0 ^ 2 / 2) := hz.2
  simp only [dotProduct, Fin.sum_univ_two, hz1]
  rw [← hc]
  nlinarith [mul_nonneg (hp 1).le (sq_nonneg (z 0 - c))]

/-- **Figure 12.2, region 1:** smooth strictly convex cost gives the rising supply `q = p`. -/
theorem figure_12_2_smooth {p : ℝ} (hp : 0 < p) :
    OutputSupply SmoothTechnology ![1, 1] 0 p = {p} := by
  ext q
  rw [Set.mem_singleton_iff, SmoothTechnology, cost_output_mem_iff]
  constructor
  · intro h
    have hm := h.2 p hp.le
    nlinarith [sq_nonneg (q - p)]
  · intro he
    subst q
    refine ⟨hp.le, fun r _ => ?_⟩
    nlinarith [sq_nonneg (r - p)]

/-- The flat-faced technology used for region 2 of Figure 12.2. -/
def FlatTechnology : Set (Fin 2 → ℝ) := CostTechnology id (Set.Icc 0 1)

/-- The flat face satisfies all production assumptions. -/
theorem flatTechnology_assumptions : ProductionAssumptions FlatTechnology :=
  compact_costTechnology_assumptions continuous_id isCompact_Icc ⟨0, by norm_num⟩

/-- **Figure 12.2, region 2:** all intermediate outputs fill the flat supply segment. -/
theorem figure_12_2_flat : OutputSupply FlatTechnology ![1, 1] 0 1 = Set.Icc 0 1 := by
  ext q
  rw [FlatTechnology, cost_output_mem_iff]
  simp

/-- A bounded technology with a genuine kink at output one. -/
def KinkTechnology : Set (Fin 2 → ℝ) :=
  CostTechnology (fun q => max q (2 * q - 1)) (Set.Icc 0 2)

/-- The kink technology satisfies all production assumptions. -/
theorem kinkTechnology_assumptions : ProductionAssumptions KinkTechnology :=
  compact_costTechnology_assumptions (by fun_prop) isCompact_Icc ⟨0, by norm_num⟩

/-- **Figure 12.2, region 3:** a range of prices has exactly the same output at the kink. -/
theorem figure_12_2_kink {p : ℝ} (hp : p ∈ Set.Ioo 1 2) :
    OutputSupply KinkTechnology ![1, 1] 0 p = {1} := by
  ext q
  rw [Set.mem_singleton_iff, KinkTechnology, cost_output_mem_iff]
  have hm : max (1 : ℝ) (2 * 1 - 1) = 1 := by norm_num
  constructor
  · intro h
    have ho := h.2 1 (by norm_num)
    rw [hm] at ho
    rcases le_total q 1 with hq | hq
    · rw [max_eq_left (by linarith)] at ho
      nlinarith [hp.1]
    · rw [max_eq_right (by linarith)] at ho
      nlinarith [hp.2]
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    intro r _
    rw [hm]
    rcases le_total r 1 with hr | hr
    · rw [max_eq_left (by linarith)]
      nlinarith [hp.1]
    · rw [max_eq_right (by linarith)]
      nlinarith [hp.2]

/-- A two-plan nonconvex technology realizing the gap between regions 3 and 4. -/
def GapTechnology : Set (Fin 2 → ℝ) := CostTechnology id {0, 2}

/-- The discrete technology is compact and meets all production assumptions. -/
theorem gapTechnology_assumptions : ProductionAssumptions GapTechnology :=
  compact_costTechnology_assumptions continuous_id (Set.toFinite _).isCompact ⟨0, by simp⟩

/-- **Figure 12.2, gap 3–4:** only the two endpoints, not the intervening quantities,
are supplied. -/
theorem figure_12_2_gap : OutputSupply GapTechnology ![1, 1] 0 1 = {0, 2} := by
  ext q
  rw [GapTechnology, cost_output_mem_iff]
  simp

/-- The middle of the nonconvex gap is genuinely missing from supply. -/
theorem figure_12_2_gap_missing : (1 : ℝ) ∉ OutputSupply GapTechnology ![1, 1] 0 1 := by
  rw [figure_12_2_gap]
  norm_num

/-- **Figure 12.2(c):** crossed supply quantities at strictly ordered prices are impossible. -/
theorem figure_12_2_crossing_impossible {Y : Set (Fin k → ℝ)} (p : Fin k → ℝ) (i : Fin k)
    {a b x y : ℝ} (hab : a < b) (hx : x ∈ OutputSupply Y p i a)
    (hy : y ∈ OutputSupply Y p i b) : ¬ y < x := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact not_lt.mpr (proposition_12_2_firm p i hab hz hw)

end Kreps.ProducerConsumerSurplus
