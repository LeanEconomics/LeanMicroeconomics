/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.SurplusIntegrals
import ProducerConsumerSurplus.Variations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Monotone

/-!
# Hicksian integrals under primitive consumer assumptions

Kreps I, Proposition 12.10(d) and Corollary 12.11, pp. 298–299. A Hicksian selection
is antitone in its own price, so it is continuous except at countably many prices.
At every continuity point, the two expenditure-minimization inequalities give the
derivative by a sandwich argument. This proves the integral identity without
requiring uniqueness of the whole demand bundle or differentiability everywhere.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory Filter Topology

variable {k : ℕ}

/-- Varying one coordinate through positive prices preserves strict positivity. -/
theorem priceLine_positive {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k)
    {t : ℝ} (ht : 0 < t) : StrictlyPositive (PriceLine p i t) := by
  intro j
  by_cases hj : j = i
  · simpa [PriceLine, hj] using ht
  · simpa [PriceLine, hj] using hp j

/-- The expenditure function is continuous along a positive own-price line. -/
theorem expenditure_priceLine_continuousOn (u : (Fin k → ℝ) → ℝ)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) (v : ℝ) :
    ContinuousOn (fun t => expenditure u (PriceLine p i t) v) (Set.Ioi 0) := by
  apply (ConcaveOn.continuousOn (relations_isOpen_strictlyPositive k)
    (proposition_3_E_2_iii u v)).comp
  · unfold PriceLine
    fun_prop
  · intro t ht
    exact priceLine_positive hp i ht

/-- Continuous supporting slopes differentiate a scalar value function. Only local
supporting inequalities are required; no differentiability premise is imposed on the value. -/
theorem hasDerivAt_of_continuous_support {E q : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hS : S ∈ 𝓝 x) (hq : ContinuousAt q x)
    (hs : ∀ s ∈ S, ∀ t ∈ S, E t ≤ E s + (t - s) * q s) : HasDerivAt E (q x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hx : x ∈ S := mem_of_mem_nhds hS
  have hshift : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 x) := by
    simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hq' := Metric.tendsto_nhds.mp (hq.tendsto.comp hshift) c hc
  filter_upwards [hshift.eventually hS, hq'] with h hh hqh
  rw [Real.dist_eq] at hqh
  change |q (x + h) - q x| < c at hqh
  have hu := hs x hx (x + h) hh
  have hl := hs (x + h) hh x hx
  have hab := neg_abs_le (h * (q (x + h) - q x))
  rw [abs_mul] at hab
  have hm := mul_le_mul_of_nonneg_left hqh.le (abs_nonneg h)
  simp only [Real.norm_eq_abs, smul_eq_mul]
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg h]

/-- An arbitrary Hicksian quantity provides the supporting slope of expenditure. -/
theorem hicksian_quantity_support (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) (v : ℝ) {s t q : ℝ} (ht : 0 < t)
    (hq : q ∈ HicksianGood u p i v s) :
    expenditure u (PriceLine p i t) v ≤
      expenditure u (PriceLine p i s) v + (t - s) * q := by
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨hle, heq⟩ := expenditure_le_linear hx (priceLine_positive hp i ht)
  have hd := priceLine_dot_sub p i t s x
  linarith

/-- Every Hicksian quantity selection is antitone on positive own-prices. -/
theorem hicksian_selection_antitone (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ)
    (i : Fin k) (v : ℝ) (h : ℝ → ℝ)
    (hh : ∀ t, 0 < t → h t ∈ HicksianGood u p i v t) :
    AntitoneOn h (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨x, hx, hxeq⟩ := hh a ha
    obtain ⟨y, hy, hyeq⟩ := hh b hb
    rw [← hxeq, ← hyeq]
    exact proposition_12_10a u p i v hlt hx hy

/-- Supporting slopes on a compact real interval integrate to the change in a continuous
value function. The supporting inequalities imply antitonicity and hence integrability. -/
theorem integral_of_support_on_interval (E q : ℝ → ℝ) (a b : ℝ)
    (hc : ContinuousOn E (Set.uIcc a b))
    (hs : ∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b, E t ≤ E s + (t - s) * q s) :
    IntervalIntegrable q volume a b ∧ (∫ t in a..b, q t) = E b - E a := by
  have hm : AntitoneOn q (Set.uIcc a b) := by
    intro s hsa t hta hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h₁ := hs s hsa t hta
      have h₂ := hs t hta s hsa
      nlinarith
  have hi : IntervalIntegrable q volume a b := hm.intervalIntegrable
  refine ⟨hi, surplus_integral_of_countable_exceptions _ q a b
    hm.countable_not_continuousWithinAt hc ?_ hi⟩
  intro t ht
  have hn : Set.uIcc a b ∈ 𝓝 t := Icc_mem_nhds ht.1.1 ht.1.2
  have hq : ContinuousWithinAt q (Set.uIcc a b) t := by
    by_contra hq
    exact ht.2 ⟨⟨ht.1.1.le, ht.1.2.le⟩, hq⟩
  exact hasDerivAt_of_continuous_support hn (hq.continuousAt hn) hs

/-- **Proposition 12.10(d), interval form:** selections are needed only on the price interval.
No existence, smoothness or integrability conclusion is assumed. -/
theorem hicksian_integral_on_interval (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) (v : ℝ) (h : ℝ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ t ∈ Set.uIcc a b, h t ∈ HicksianGood u p i v t) :
    IntervalIntegrable h volume a b ∧
      (∫ t in a..b, h t) = expenditure u (PriceLine p i b) v -
        expenditure u (PriceLine p i a) v := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact (lt_min ha hb).trans_le ht.1
  apply integral_of_support_on_interval _ h a b
    ((expenditure_priceLine_continuousOn u hp i v).mono hsub)
  intro s hs t ht
  exact hicksian_quantity_support u hp i v (hsub ht) (hh s hs)

/-- **Proposition 12.10(d):** every Hicksian selection integrates to the expenditure change.
Existence is provided separately from primitive consumer assumptions below. -/
theorem proposition_12_10d_selection (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) (v : ℝ) (h : ℝ → ℝ)
    (hh : ∀ t, 0 < t → h t ∈ HicksianGood u p i v t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable h volume a b ∧
      (∫ t in a..b, h t) = expenditure u (PriceLine p i b) v -
        expenditure u (PriceLine p i a) v := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact (lt_min ha hb).trans_le ht.1
  have hm := hicksian_selection_antitone u p i v h hh
  have hi : IntervalIntegrable h volume a b := (hm.mono hsub).intervalIntegrable
  refine ⟨hi, surplus_integral_of_countable_exceptions _ h a b
    hm.countable_not_continuousWithinAt
    ((expenditure_priceLine_continuousOn u hp i v).mono hsub) ?_ hi⟩
  intro t ht
  have ht0 : 0 < t := (lt_min ha hb).trans ht.1.1
  have hc : ContinuousWithinAt h (Set.Ioi 0) t := by
    by_contra hn
    exact ht.2 ⟨ht0, hn⟩
  apply hasDerivAt_of_continuous_support (Ioi_mem_nhds ht0)
    (hc.continuousAt (Ioi_mem_nhds ht0))
  intro s hs r hr
  exact hicksian_quantity_support u hp i v hr (hh s hs)

/-- **Proposition 12.10(d), primitive-assumption existence:** continuous utility and an
attainable target yield a selection and the expenditure integral at any positive endpoints. -/
theorem proposition_12_10d {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) (v : ℝ) (hv : ∃ x ∈ nonnegOrthant k, v ≤ u x) :
    ∃ h : ℝ → ℝ, (∀ t, 0 < t → h t ∈ HicksianGood u p i v t) ∧
      ∀ a b, 0 < a → 0 < b → IntervalIntegrable h volume a b ∧
        (∫ t in a..b, h t) = expenditure u (PriceLine p i b) v -
          expenditure u (PriceLine p i a) v := by
  classical
  have he : ∀ t : ℝ, 0 < t → ∃ q, q ∈ HicksianGood u p i v t := by
    intro t ht
    obtain ⟨x, hx⟩ := exercise_3_E_3 hu (priceLine_positive hp i ht) hv
    exact ⟨x i, x, hx, rfl⟩
  let h : ℝ → ℝ := fun t => if ht : 0 < t then (he t ht).choose else 0
  have hh : ∀ t, 0 < t → h t ∈ HicksianGood u p i v t := by
    intro t ht
    simpa [h, ht] using (he t ht).choose_spec
  exact ⟨h, hh, fun _ _ ha hb => proposition_12_10d_selection u hp i v h hh ha hb⟩

/-- **Corollary 12.11 / equations (12.1a,b):** EV integrates Hicksian demand at new
utility, whereas CV uses old utility; both integrals run from new to old price. -/
theorem corollary_12_11 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y) (hnew hold : ℝ → ℝ)
    (hn : ∀ t ∈ Set.uIcc b a,
      hnew t ∈ HicksianGood u p i (indirectUtility u (PriceLine p i b) y) t)
    (ho : ∀ t ∈ Set.uIcc b a,
      hold t ∈ HicksianGood u p i (indirectUtility u (PriceLine p i a) y) t) :
    EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y = ∫ t in b..a, hnew t ∧
      CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y = ∫ t in b..a, hold t := by
  obtain ⟨he, hc⟩ := proposition_12_9 hu hl
    (priceLine_positive hp i ha) (priceLine_positive hp i hb) hy
  rw [he, hc, (hicksian_integral_on_interval u hp i _ hnew hb ha hn).2,
    (hicksian_integral_on_interval u hp i _ hold hb ha ho).2]
  exact ⟨rfl, rfl⟩

end Kreps.ProducerConsumerSurplus
