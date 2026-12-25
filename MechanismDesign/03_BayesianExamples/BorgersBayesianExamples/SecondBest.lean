/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximisation of an expected value under one expected constraint

(public goods), which is used again on pp. 70-71 (bilateral trade). The book cites Luenberger
(1969); here everything is proved.
here everything is proved.

A rule `g : Ω → [0, 1]` is a probability of producing (or of trade) in each state. It yields the
expected welfare `∫ g W` and has to satisfy the constraint `0 ≤ ∫ g B`. In both applications `W`
is the first-best surplus and `B` is the surplus computed with virtual valuations.

* `kkt_iff`: under Slater's condition a rule solves the problem iff for some multiplier `l ≥ 0` it
  maximises `∫ g W + l ∫ g B`, is feasible, and `l ∫ g B = 0`. This is the correct form of the
  condition (3.31), (3.32), in which the complementary slackness is printed the wrong way round.
* `lagrangeRule W B l`: the rule `g = 1` where `W + l B > 0` and `g = 0` elsewhere; it maximises the
  Lagrange function (`lagrangeRule_max`), and is the only maximiser up to ties.
* `exists_multiplier`: if the first-best rule violates the constraint, some rule satisfies it
  strictly, and ties have probability zero, then a multiplier `l > 0` exists for which the
  constraint holds with equality (intermediate value theorem).
* `lagrangeRule_optimal`, `second_best`: then `lagrangeRule W B l` is optimal among all rules,
  random ones included, and every optimal rule agrees with it outside a set of probability zero.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable rule with values in `[0, 1]` (almost everywhere). -/
structure IsUnitRule (μ : Measure Ω) (g : Ω → ℝ) : Prop where
  measurable : Measurable g
  mem_Icc : ∀ᵐ ω ∂μ, g ω ∈ Set.Icc (0 : ℝ) 1

/-- The rule that is `1` where the Lagrange function has a positive coefficient `W + l B`, and `0`
elsewhere; the form of (3.34). -/
noncomputable def lagrangeRule (W B : Ω → ℝ) (l : ℝ) : Ω → ℝ :=
  {ω | 0 < W ω + l * B ω}.indicator 1

variable {μ : Measure Ω} {W B g g' : Ω → ℝ} {l : ℝ}

namespace IsUnitRule

theorem integrable_mul (hg : IsUnitRule μ g) (hW : Integrable W μ) :
    Integrable (fun ω => g ω * W ω) μ := by
  refine hW.bdd_mul (c := 1) hg.measurable.aestronglyMeasurable ?_
  filter_upwards [hg.mem_Icc] with ω h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem indicator {S : Set Ω} (hS : MeasurableSet S) : IsUnitRule μ (S.indicator 1) := by
  refine ⟨measurable_one.indicator hS, Eventually.of_forall fun ω => ?_⟩
  by_cases h : ω ∈ S <;> simp [h]

/-- Two rules are mixed with the probabilities `a` and `b`: the set of random rules is convex. -/
theorem mix (hg : IsUnitRule μ g) (hg' : IsUnitRule μ g') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsUnitRule μ fun ω => a * g ω + b * g' ω := by
  refine ⟨(hg.measurable.const_mul a).add (hg'.measurable.const_mul b), ?_⟩
  filter_upwards [hg.mem_Icc, hg'.mem_Icc] with ω h h'
  exact convex_Icc (0 : ℝ) 1 h h' ha hb hab

end IsUnitRule

theorem isUnitRule_lagrangeRule (hW : Measurable W) (hB : Measurable B) (l : ℝ) :
    IsUnitRule μ (lagrangeRule W B l) :=
  IsUnitRule.indicator (measurableSet_lt measurable_const (hW.add (hB.const_mul l)))

omit [MeasurableSpace Ω] in
theorem lagrangeRule_of_pos {ω : Ω} (h : 0 < W ω + l * B ω) : lagrangeRule W B l ω = 1 :=
  Set.indicator_of_mem (s := {ω | 0 < W ω + l * B ω}) h 1

omit [MeasurableSpace Ω] in
theorem lagrangeRule_of_nonpos {ω : Ω} (h : W ω + l * B ω ≤ 0) : lagrangeRule W B l ω = 0 :=
  Set.indicator_of_notMem (s := {ω | 0 < W ω + l * B ω}) (not_lt.2 h) 1

omit [MeasurableSpace Ω] in
/-- Pointwise maximisation of the Lagrange function (Börgers, pp. 55-56). -/
theorem lagrangeRule_pointwise {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    x * (W ω + l * B ω) ≤ lagrangeRule W B l ω * (W ω + l * B ω) := by
  rcases lt_or_ge 0 (W ω + l * B ω) with h | h
  · rw [lagrangeRule_of_pos h]
    exact mul_le_mul_of_nonneg_right hx.2 h.le
  · rw [lagrangeRule_of_nonpos h, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hx.1 h

theorem lagrange_integral (hg : IsUnitRule μ g) (hW : Integrable W μ) (hB : Integrable B μ)
    (l : ℝ) : ∫ ω, g ω * (W ω + l * B ω) ∂μ = ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ := by
  rw [← integral_const_mul, ← integral_add (hg.integrable_mul hW)
    ((hg.integrable_mul hB).const_mul l)]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- `lagrangeRule W B l` maximises the Lagrange function (3.31) among all rules, and every maximiser
agrees with it almost everywhere where `W + l B ≠ 0`. -/
theorem lagrangeRule_max (hWm : Measurable W) (hBm : Measurable B) (hW : Integrable W μ)
    (hB : Integrable B μ) (l : ℝ) (hg : IsUnitRule μ g) :
    ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ ≤
        ∫ ω, lagrangeRule W B l ω * W ω ∂μ + l * ∫ ω, lagrangeRule W B l ω * B ω ∂μ ∧
      (∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ =
        ∫ ω, lagrangeRule W B l ω * W ω ∂μ + l * ∫ ω, lagrangeRule W B l ω * B ω ∂μ →
        ∀ᵐ ω ∂μ, W ω + l * B ω ≠ 0 → g ω = lagrangeRule W B l ω) := by
  have hr : IsUnitRule μ (lagrangeRule W B l) := isUnitRule_lagrangeRule hWm hBm l
  have hL := hW.add (hB.const_mul l)
  rw [← lagrange_integral hg hW hB, ← lagrange_integral hr hW hB]
  have hle : ∀ᵐ ω ∂μ, g ω * (W ω + l * B ω) ≤ lagrangeRule W B l ω * (W ω + l * B ω) :=
    hg.mem_Icc.mono fun ω h => lagrangeRule_pointwise h ω
  refine ⟨integral_mono_ae (hg.integrable_mul hL) (hr.integrable_mul hL) hle, fun h => ?_⟩
  have := (integral_eq_iff_of_ae_le (hg.integrable_mul hL) (hr.integrable_mul hL) hle).1 h
  filter_upwards [this] with ω h1 h2 using mul_right_cancel₀ h2 h1

/-! ### Kuhn-Tucker conditions -/

/-- `g` solves the relaxed problem of p. 55: it maximises `∫ g W` among the rules with
`0 ≤ ∫ g B`. -/
def IsConstrainedMax (μ : Measure Ω) (W B g : Ω → ℝ) : Prop :=
  IsUnitRule μ g ∧ 0 ≤ ∫ ω, g ω * B ω ∂μ ∧
    ∀ g', IsUnitRule μ g' → 0 ≤ ∫ ω, g' ω * B ω ∂μ → ∫ ω, g' ω * W ω ∂μ ≤ ∫ ω, g ω * W ω ∂μ

/-- Sufficiency of the Kuhn-Tucker conditions. -/
theorem kkt_sufficient (hg : IsUnitRule μ g) (hl : 0 ≤ l)
    (hmax : ∀ g', IsUnitRule μ g' → ∫ ω, g' ω * W ω ∂μ + l * ∫ ω, g' ω * B ω ∂μ ≤
      ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ)
    (hfeas : 0 ≤ ∫ ω, g ω * B ω ∂μ) (hslack : l * ∫ ω, g ω * B ω ∂μ = 0) :
    IsConstrainedMax μ W B g := by
  refine ⟨hg, hfeas, fun g' hg' h => ?_⟩
  have h1 := hmax g' hg'
  have h2 := mul_nonneg hl h
  linarith

/-- Necessity of the Kuhn-Tucker conditions under Slater's condition: some rule satisfies the
constraint strictly. -/
theorem kkt_necessary (hW : Integrable W μ) (hB : Integrable B μ)
    (hslater : ∃ g₀, IsUnitRule μ g₀ ∧ 0 < ∫ ω, g₀ ω * B ω ∂μ) (h : IsConstrainedMax μ W B g) :
    ∃ l : ℝ, 0 ≤ l ∧ (∀ g', IsUnitRule μ g' →
        ∫ ω, g' ω * W ω ∂μ + l * ∫ ω, g' ω * B ω ∂μ ≤
          ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ) ∧
      l * ∫ ω, g ω * B ω ∂μ = 0 := by
  obtain ⟨hg, hfeas, hopt⟩ := h
  set V := ∫ ω, g ω * W ω ∂μ
  set S : Set (ℝ × ℝ) := {p | ∃ g', IsUnitRule μ g' ∧ p.1 < ∫ ω, g' ω * W ω ∂μ ∧
    p.2 < ∫ ω, g' ω * B ω ∂μ}
  have hSo : IsOpen S := by
    have : S = ⋃ g' ∈ {g' | IsUnitRule μ g'},
        Set.Iio (∫ ω, g' ω * W ω ∂μ) ×ˢ Set.Iio (∫ ω, g' ω * B ω ∂μ) := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Iio, exists_prop]
    rw [this]
    exact isOpen_biUnion fun g' _ => isOpen_Iio.prod isOpen_Iio
  have hSc : Convex ℝ S := by
    rintro p ⟨g₁, hg₁, h1, h2⟩ p' ⟨g₂, hg₂, h3, h4⟩ a b ha hb hab
    have key : ∀ {H : Ω → ℝ}, Integrable H μ → ∫ ω, (a * g₁ ω + b * g₂ ω) * H ω ∂μ =
        a * ∫ ω, g₁ ω * H ω ∂μ + b * ∫ ω, g₂ ω * H ω ∂μ := fun {H} hH => by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((hg₁.integrable_mul hH).const_mul a) ((hg₂.integrable_mul hH).const_mul b)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    have aux : ∀ {x y X Y : ℝ}, x < X → y < Y → a * x + b * y < a * X + b * Y := by
      intro x y X Y hx hy
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
          (mul_le_mul_of_nonneg_left hy.le hb)
    refine ⟨_, hg₁.mix hg₂ ha hb hab, ?_, ?_⟩
    · rw [key hW]; exact aux h1 h3
    · rw [key hB]; exact aux h2 h4
  have hnot : ((V, 0) : ℝ × ℝ) ∉ S := by
    rintro ⟨g', hg', h1, h2⟩
    exact absurd (hopt g' hg' h2.le) (not_le.2 h1)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSc hSo hnot
  set α := f (1, 0)
  set β := f (0, 1)
  have hfe : ∀ x y : ℝ, f (x, y) = x * α + y * β := fun x y => by
    have : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hS : ∀ g', IsUnitRule μ g' → ∀ x y, x < ∫ ω, g' ω * W ω ∂μ → y < ∫ ω, g' ω * B ω ∂μ →
      x * α + y * β < V * α := fun g' hg' x y hx hy => by
    have := hf (x, y) ⟨g', hg', hx, hy⟩
    rw [hfe, hfe] at this
    linarith
  have hα : 0 ≤ α := by
    by_contra hneg
    have hneg := not_le.1 hneg
    have h1 := hS g hg (V - (|β| + 1) / (-α)) (-1)
      (by have : 0 < (|β| + 1) / (-α) := by
            have := abs_nonneg β
            exact div_pos (by linarith) (by linarith)
          linarith) (by linarith)
    have h2 : (|β| + 1) / (-α) * α = -(|β| + 1) := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    have := le_abs_self β
    linarith
  have hβ : 0 ≤ β := by
    by_contra hneg
    have hneg := not_le.1 hneg
    have h1 := hS g hg (V - 1) (-((α + 1) / (-β))) (by linarith)
      (by have : 0 < (α + 1) / (-β) := div_pos (by linarith) (by linarith)
          linarith)
    have h2 : (α + 1) / (-β) * β = -(α + 1) := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    linarith
  have hcl : ∀ g', IsUnitRule μ g' →
      α * ∫ ω, g' ω * W ω ∂μ + β * ∫ ω, g' ω * B ω ∂μ ≤ α * V := fun g' hg' => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hd : 0 < α + β + 1 := by linarith
    have h1 := hS g' hg' (∫ ω, g' ω * W ω ∂μ - ε / (α + β + 1))
      (∫ ω, g' ω * B ω ∂μ - ε / (α + β + 1)) (by linarith [div_pos hε hd])
      (by linarith [div_pos hε hd])
    have h2 : ε / (α + β + 1) * (α + β) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith
    linarith
  have hα' : 0 < α := by
    refine lt_of_le_of_ne hα fun h0 => ?_
    obtain ⟨g₀, hg₀, h1⟩ := hslater
    have h2 := hcl g₀ hg₀
    rw [← h0, zero_mul, zero_mul, zero_add] at h2
    have hβ0 : β = 0 := by
      by_contra hne
      exact absurd h2 (not_le.2 (mul_pos (lt_of_le_of_ne hβ (Ne.symm hne)) h1))
    have h3 := hS g hg (V - 1) (-1) (by linarith) (by linarith)
    rw [← h0, hβ0] at h3
    simp at h3
  have hmul : ∀ g', IsUnitRule μ g' →
      ∫ ω, g' ω * W ω ∂μ + β / α * ∫ ω, g' ω * B ω ∂μ ≤ V := fun g' hg' => by
    have h1 := hcl g' hg'
    have h2 : α * (∫ ω, g' ω * W ω ∂μ + β / α * ∫ ω, g' ω * B ω ∂μ) =
        α * ∫ ω, g' ω * W ω ∂μ + β * ∫ ω, g' ω * B ω ∂μ := by field_simp
    exact le_of_mul_le_mul_left (h2.trans_le h1) hα'
  have h0 : 0 ≤ β / α := div_nonneg hβ hα
  have hs : β / α * ∫ ω, g ω * B ω ∂μ = 0 :=
    le_antisymm (by linarith [hmul g hg]) (mul_nonneg h0 hfeas)
  exact ⟨β / α, h0, fun g' hg' => by rw [hs, add_zero]; exact hmul g' hg', hs⟩

/-- **(3.31), (3.32), corrected** (Börgers, p. 55). Under Slater's condition a rule solves the
relaxed problem iff it is feasible and for some multiplier `l ≥ 0` it maximises the Lagrange
function and satisfies `l ∫ g B = 0`: the multiplier is positive only if the constraint binds. The
set of rules is convex because random rules are allowed. -/
theorem kkt_iff (hW : Integrable W μ) (hB : Integrable B μ)
    (hslater : ∃ g₀, IsUnitRule μ g₀ ∧ 0 < ∫ ω, g₀ ω * B ω ∂μ) (hg : IsUnitRule μ g) :
    IsConstrainedMax μ W B g ↔ 0 ≤ ∫ ω, g ω * B ω ∂μ ∧ ∃ l : ℝ, 0 ≤ l ∧
      (∀ g', IsUnitRule μ g' → ∫ ω, g' ω * W ω ∂μ + l * ∫ ω, g' ω * B ω ∂μ ≤
        ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ) ∧
      (0 < l → ∫ ω, g ω * B ω ∂μ = 0) := by
  constructor
  · intro h
    obtain ⟨l, h1, h2, h3⟩ := kkt_necessary hW hB hslater h
    exact ⟨h.2.1, l, h1, h2, fun hl => (mul_eq_zero.1 h3).resolve_left hl.ne'⟩
  · rintro ⟨h1, l, h2, h3, h4⟩
    refine kkt_sufficient hg h2 h3 h1 ?_
    rcases h2.eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [h4 h, mul_zero]

/-! ### Existence of the multiplier, and the optimal rule -/

/-- **Existence of the multiplier.** Suppose the first-best rule `1{W > 0}` violates the constraint,
some rule satisfies it strictly, and for every weight `m ∈ [0, 1]` the event `(1 - m) W + m B = 0`
has probability zero. Then for some `l > 0` the constraint binds at `lagrangeRule W B l`. -/
theorem exists_multiplier (hWm : Measurable W) (hBm : Measurable B) (hB : Integrable B μ)
    (hfirst : ∫ ω, lagrangeRule W B 0 ω * B ω ∂μ < 0)
    (hslater : ∃ g₀, IsUnitRule μ g₀ ∧ 0 < ∫ ω, g₀ ω * B ω ∂μ)
    (hties : ∀ m ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, (1 - m) * W ω + m * B ω ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ ∫ ω, lagrangeRule W B l ω * B ω ∂μ = 0 := by
  set r : ℝ → Ω → ℝ := fun m => {ω | 0 < (1 - m) * W ω + m * B ω}.indicator 1 with hr
  have hrm : ∀ m, IsUnitRule μ (r m) := fun m => IsUnitRule.indicator
    (measurableSet_lt measurable_const ((hWm.const_mul (1 - m)).add (hBm.const_mul m)))
  have hcont : ContinuousOn (fun m => ∫ ω, r m ω * B ω ∂μ) (Set.Icc 0 1) := by
    intro m hm
    refine continuousWithinAt_of_dominated (bound := fun ω => ‖B ω‖)
      (Eventually.of_forall fun m' => ((hrm m').integrable_mul hB).aestronglyMeasurable)
      (Eventually.of_forall fun m' => Eventually.of_forall fun ω => ?_) hB.norm ?_
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases h : ω ∈ {ω | 0 < (1 - m') * W ω + m' * B ω} <;> simp [hr, h]
    · filter_upwards [hties m hm] with ω hω
      refine (ContinuousAt.mul ?_ continuousAt_const).continuousWithinAt
      have hc : Continuous fun m : ℝ => (1 - m) * W ω + m * B ω := by fun_prop
      rcases lt_or_gt_of_ne hω with h | h
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with m' h'
        exact (Set.indicator_of_notMem (s := {ω | 0 < (1 - m') * W ω + m' * B ω})
          (not_lt.2 h'.le) 1).symm
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with m' h'
        exact (Set.indicator_of_mem (s := {ω | 0 < (1 - m') * W ω + m' * B ω}) h' 1).symm
  have h0 : ∫ ω, r 0 ω * B ω ∂μ < 0 := by
    have : r 0 = lagrangeRule W B 0 := by simp [hr, lagrangeRule]
    rwa [this]
  have h1 : 0 < ∫ ω, r 1 ω * B ω ∂μ := by
    obtain ⟨g₀, hg₀, h⟩ := hslater
    refine h.trans_le (integral_mono_ae (hg₀.integrable_mul hB) ((hrm 1).integrable_mul hB) ?_)
    filter_upwards [hg₀.mem_Icc] with ω hω
    rcases lt_or_ge 0 (B ω) with h' | h'
    · have : r 1 ω = 1 := Set.indicator_of_mem (by simpa using h') 1
      rw [this]
      exact mul_le_mul_of_nonneg_right hω.2 h'.le
    · have : r 1 ω = 0 := Set.indicator_of_notMem (by simpa using h') 1
      rw [this, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hω.1 h'
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc zero_le_one hcont ⟨h0.le, h1.le⟩
  have hm0' : m ≠ 0 := by rintro rfl; exact h0.ne hm0
  have hm1' : m ≠ 1 := by rintro rfl; exact h1.ne' hm0
  have hmp : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hm0')
  have hmq : 0 < 1 - m := sub_pos.2 (lt_of_le_of_ne hm.2 hm1')
  refine ⟨m / (1 - m), div_pos hmp hmq, ?_⟩
  have : lagrangeRule W B (m / (1 - m)) = r m := by
    have hset : {ω | 0 < W ω + m / (1 - m) * B ω} = {ω | 0 < (1 - m) * W ω + m * B ω} := by
      ext ω
      have : (1 - m) * W ω + m * B ω = (1 - m) * (W ω + m / (1 - m) * B ω) := by field_simp
      simp only [Set.mem_ofPred_eq, this]
      exact (mul_pos_iff_of_pos_left hmq).symm
    rw [lagrangeRule, hset]
  rw [this]
  exact hm0

/-- **The Lagrange argument.** If `l > 0` and the constraint binds at `lagrangeRule W B l`, this
rule solves the constrained problem, and every feasible rule with the same value agrees with it
almost everywhere where `W + l B ≠ 0`. -/
theorem lagrangeRule_optimal (hWm : Measurable W) (hBm : Measurable B) (hW : Integrable W μ)
    (hB : Integrable B μ) (hl : 0 < l) (hbind : ∫ ω, lagrangeRule W B l ω * B ω ∂μ = 0)
    (hg : IsUnitRule μ g) (hfeas : 0 ≤ ∫ ω, g ω * B ω ∂μ) :
    ∫ ω, g ω * W ω ∂μ ≤ ∫ ω, lagrangeRule W B l ω * W ω ∂μ ∧
      (∫ ω, g ω * W ω ∂μ = ∫ ω, lagrangeRule W B l ω * W ω ∂μ →
        ∀ᵐ ω ∂μ, W ω + l * B ω ≠ 0 → g ω = lagrangeRule W B l ω) := by
  obtain ⟨h1, h2⟩ := lagrangeRule_max hWm hBm hW hB l hg
  rw [hbind, mul_zero, add_zero] at h1 h2
  have h3 := mul_nonneg hl.le hfeas
  refine ⟨by linarith, fun h => h2 ?_⟩
  linarith

/-- **The second-best rule.** Under the hypotheses of `exists_multiplier` there is `l > 0` such that
the deterministic rule `lagrangeRule W B l` satisfies the constraint with equality, solves the
constrained problem among all rules, and is the only solution outside a set of probability zero. -/
theorem second_best (hWm : Measurable W) (hBm : Measurable B) (hW : Integrable W μ)
    (hB : Integrable B μ) (hfirst : ∫ ω, lagrangeRule W B 0 ω * B ω ∂μ < 0)
    (hslater : ∃ g₀, IsUnitRule μ g₀ ∧ 0 < ∫ ω, g₀ ω * B ω ∂μ)
    (hties : ∀ m ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, (1 - m) * W ω + m * B ω ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ ∫ ω, lagrangeRule W B l ω * B ω ∂μ = 0 ∧
      IsConstrainedMax μ W B (lagrangeRule W B l) ∧
      ∀ g, IsConstrainedMax μ W B g → g =ᵐ[μ] lagrangeRule W B l := by
  obtain ⟨l, hl, hbind⟩ := exists_multiplier hWm hBm hB hfirst hslater hties
  have hr : IsUnitRule μ (lagrangeRule W B l) := isUnitRule_lagrangeRule hWm hBm l
  refine ⟨l, hl, hbind, ⟨hr, hbind.ge, fun g hg h =>
    (lagrangeRule_optimal hWm hBm hW hB hl hbind hg h).1⟩, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := lagrangeRule_optimal hWm hBm hW hB hl hbind hg.1 hg.2.1
  have hp : 0 < 1 + l := by linarith
  filter_upwards [h2 (le_antisymm h1 (hg.2.2 _ hr hbind.ge)),
    hties (l / (1 + l)) ⟨(div_pos hl hp).le, (div_le_one hp).2 (by linarith)⟩] with ω h3 h4
  refine h3 fun h5 => h4 ?_
  have : (1 - l / (1 + l)) * W ω + l / (1 + l) * B ω = (W ω + l * B ω) / (1 + l) := by
    field_simp; ring
  rw [this, h5, zero_div]

end Borgers.BayesianExamples
