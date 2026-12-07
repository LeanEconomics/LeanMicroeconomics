/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.ClassicalDemand.ExpContinuity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Properties of indirect utility, including zero income

Kreps I, Proposition 11.4, pp. 269–270. Continuity and quasiconvexity include the
zero-income boundary. The large-income limit uses extended reals, so it includes
both bounded and unbounded utility without an extra boundedness assumption.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology
open scoped NNReal

variable {k : ℕ}

/-- Positive prices and nonnegative income, including the boundary of Proposition 11.4. -/
def NonnegativeIncomeDomain (k : ℕ) : Set ((Fin k → ℝ) × ℝ) :=
  {q | StrictlyPositive q.1 ∧ 0 ≤ q.2}

/-- The price-income domain with zero income included is convex. -/
theorem convex_nonnegativeIncomeDomain : Convex ℝ (NonnegativeIncomeDomain k) := by
  intro q hq q' hq' a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · change 0 < a * q.1 i + b * q'.1 i
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hq.1 i))
        (mul_nonneg hb (hq'.1 i).le)
    · subst ha'
      simp only [zero_add] at hab
      subst hab
      simpa using hq'.1 i
  · exact add_nonneg (mul_nonneg ha hq.2) (mul_nonneg hb hq'.2)

/-- **Proposition 11.4:** continuity extends to zero income in the relative topology. -/
theorem indirectUtility_continuousOn_nonnegative {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    ContinuousOn (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      (NonnegativeIncomeDomain k) := by
  have hu' : Continuous (fun x : ConsumerDemand.NonnegativeOrthant k => u x.1) := by
    exact (continuousOn_iff_continuous_domRestrict.mp hu).comp
      (continuous_subtype_val.subtype_mk fun x => x.2)
  have hK := (ConsumerDemand.consumer_maximum_theorem hu').2.2.2
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : NonnegativeIncomeDomain k → ConsumerDemand.PriceIncome k :=
    fun q => (⟨q.1.1, q.2.1⟩, Real.toNNReal q.1.2)
  have hφ : Continuous φ :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_real_toNNReal.comp (continuous_snd.comp continuous_subtype_val))
  convert hK.comp hφ using 1
  funext q
  simp only [Set.domRestrict_apply, Function.comp_apply, φ]
  rw [indirectUtility_eq_kreps u q.1.1 q.2.1 q.1.2 q.2.2]
  congr
  exact (max_eq_left q.2.2).symm

/-- **Proposition 11.4:** quasiconvexity includes budgets with zero income. -/
theorem indirectUtility_quasiconvex_nonnegative {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    QuasiconvexOn ℝ (NonnegativeIncomeDomain k)
      (fun q => indirectUtility u q.1 q.2) := by
  intro t q hq q' hq' a b ha hb hab
  refine ⟨convex_nonnegativeIncomeDomain hq.1 hq'.1 ha hb hab, ?_⟩
  refine csSup_le ⟨u 0, 0, zero_mem_budgetSet _
    (add_nonneg (mul_nonneg ha hq.1.2) (mul_nonneg hb hq'.1.2)), rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hspend : a * (q.1 ⬝ᵥ x) + b * (q'.1 ⬝ᵥ x) ≤ a * q.2 + b * q'.2 := by
    simpa only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      add_dotProduct, smul_dotProduct, smul_eq_mul] using hx.2
  by_cases h1 : q.1 ⬝ᵥ x ≤ q.2
  · exact (le_indirectUtility hu hq.1.1 ⟨hx.1, h1⟩).trans hq.2
  · have h2 : q'.1 ⬝ᵥ x ≤ q'.2 := by
      by_contra hn
      have h1' := lt_of_not_ge h1
      have h2' := lt_of_not_ge hn
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith
      · subst ha'
        simp only [zero_add] at hab
        subst hab
        linarith
    exact (le_indirectUtility hu hq'.1.1 ⟨hx.1, h2⟩).trans hq'.2

/-- Indirect utility is nondecreasing in nonnegative income, without nonsatiation. -/
theorem indirectUtility_monotone_income {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    indirectUtility u p y ≤ indirectUtility u p z := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hy
  rw [indirectUtility_eq_of_mem hx]
  exact le_indirectUtility hu hp ⟨hx.1.1, hx.1.2.trans hyz⟩

/-- **Proposition 11.4:** strictly positive income gives utility strictly above the origin. -/
theorem indirectUtility_eq_zero_iff {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility u p y = u 0 ↔ y = 0 := by
  constructor
  · intro he
    by_contra hn
    have h := proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl hp
      (le_refl 0) (lt_of_le_of_ne hy (Ne.symm hn))
    rw [exp_indirectUtility_zero_wealth u hp, he] at h
    exact (lt_irrefl _ h)
  · rintro rfl
    exact exp_indirectUtility_zero_wealth u hp

/-- **Proposition 11.4:** increasing every price strictly lowers utility at positive income. -/
theorem indirectUtility_strict_prices {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p q : Fin k → ℝ} (hp : StrictlyPositive p) (hpq : ∀ i, p i < q i)
    {y : ℝ} (hy : 0 < y) : indirectUtility u q y < indirectUtility u p y := by
  have hq : StrictlyPositive q := fun i => (hp i).trans (hpq i)
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hq hy.le
  have hxne : x ≠ 0 := by
    intro he
    have heq : indirectUtility u q y = u 0 := by rw [indirectUtility_eq_of_mem hx, he]
    exact hy.ne' ((indirectUtility_eq_zero_iff hu hl hq hy.le).mp heq)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxne
  have hxi : 0 < x i := lt_of_le_of_ne (hx.1.1 i) (Ne.symm hi)
  have hcost : p ⬝ᵥ x < q ⬝ᵥ x := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_right (hpq j).le (hx.1.1 j)
    · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (hpq i) hxi⟩
  obtain ⟨z, hz, hbudget, hbetter⟩ := exists_better_affordable hl p hx.1.1
    (hcost.trans_le hx.1.2)
  rw [indirectUtility_eq_of_mem hx]
  exact (lt_of_not_ge hbetter.2).trans_le (le_indirectUtility hu hp ⟨hz, hbudget.le⟩)

/-- **Proposition 11.4:** income tending to infinity reaches the extended supremum of utility. -/
theorem indirectUtility_tendsto_sup {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    Tendsto (fun y : ℝ≥0 => (indirectUtility u p y : EReal)) atTop
      (𝓝 (sSup ((fun x => (u x : EReal)) '' nonnegOrthant k))) := by
  apply tendsto_atTop_isLUB
  · intro y z hyz
    exact EReal.coe_le_coe_iff.mpr (indirectUtility_monotone_income hu hp y.2 hyz)
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp y.2
      change (indirectUtility u p y : EReal) ≤ _
      have hv : indirectUtility u p (y : ℝ) = u x := indirectUtility_eq_of_mem hx
      exact (EReal.coe_le_coe_iff.mpr hv.le).trans (le_sSup ⟨x, hx.1.1, rfl⟩)
    · intro z hz
      apply sSup_le
      rintro _ ⟨x, hx, rfl⟩
      have hc : 0 ≤ p ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)
      exact (EReal.coe_le_coe_iff.mpr (le_indirectUtility hu hp ⟨hx, le_rfl⟩)).trans
        (hz ⟨(⟨p ⬝ᵥ x, hc⟩ : ℝ≥0), rfl⟩)

/-- **Proposition 11.4:** the complete properties of indirect utility, including the
zero-income boundary and the possibly infinite large-income limit. -/
theorem proposition_11_4 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    ContinuousOn (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      (NonnegativeIncomeDomain k) ∧
    QuasiconvexOn ℝ (NonnegativeIncomeDomain k) (fun q => indirectUtility u q.1 q.2) ∧
    (∀ p, StrictlyPositive p → StrictMonoOn (indirectUtility u p) (Set.Ici 0)) ∧
    (∀ p q, StrictlyPositive p → StrictlyPositive q → p ≤ q → ∀ y, 0 ≤ y →
      indirectUtility u q y ≤ indirectUtility u p y) ∧
    (∀ p q, StrictlyPositive p → (∀ i, p i < q i) → ∀ y, 0 < y →
      indirectUtility u q y < indirectUtility u p y) ∧
    (∀ p y a, 0 < a → indirectUtility u (a • p) (a * y) = indirectUtility u p y) ∧
    (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y → (indirectUtility u p y = u 0 ↔ y = 0)) ∧
    (∀ p, StrictlyPositive p →
      Tendsto (fun y : ℝ≥0 => (indirectUtility u p y : EReal)) atTop
        (𝓝 (sSup ((fun x => (u x : EReal)) '' nonnegOrthant k)))) := by
  refine ⟨indirectUtility_continuousOn_nonnegative hu, indirectUtility_quasiconvex_nonnegative hu,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp y hy z _ hyz
    exact proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl hp hy hyz
  · intro p q hp hq hpq y hy
    exact proposition_3_D_3_ii_prices hu hp hq hpq hy
  · intro p q hp hpq y hy
    exact indirectUtility_strict_prices hu hl hp hpq hy
  · intro p y a ha
    exact proposition_3_D_3_i u p y ha
  · intro p hp y hy
    exact indirectUtility_eq_zero_iff hu hl hp hy
  · intro p hp
    exact indirectUtility_tendsto_sup hu hp

end Kreps.ClassicDemandTheory
