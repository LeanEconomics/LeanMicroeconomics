/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.ClassicalDemand.ExpContinuity

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Basic.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Expenditure minimization from primitive utility assumptions

Kreps I, Sections 10.1–10.4, pp. 233–239. Utilities are defined on the ambient commodity
space and all economic hypotheses restrict them to the nonnegative orthant. The lower
endpoint `v = u 0` is included. An admissible target has a strictly better attainable
utility level, expressing `v < sup u` without assuming that utility is bounded above.
Supporting optimization proofs are attributed local copies of the MWG development.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Assumption 10.1:** every consumption bundle has a strictly preferred alternative. -/
def GloballyInsatiable (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant k, ∃ y ∈ nonnegOrthant k, u x < u y

/-- The target interval of p. 235, including its lower endpoint and excluding its supremum. -/
def AdmissibleTarget (u : (Fin k → ℝ) → ℝ) (v : ℝ) : Prop :=
  u 0 ≤ v ∧ ∃ x ∈ nonnegOrthant k, v < u x

/-- The Hicksian demand correspondence is the complete set of expenditure minimizers. -/
abbrev HicksianDemand := @ClassicalDemand.hicksianDemand

/-- The expenditure function is the infimum of expenditure on the upper contour set. -/
noncomputable abbrev ExpenditureFunction := @ClassicalDemand.expenditure

/-- **Proposition 10.2(a):** scaling all positive prices preserves all minimizers. -/
theorem proposition_10_2a (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (v : ℝ)
    {a : ℝ} (ha : 0 < a) : HicksianDemand u (a • p) v = HicksianDemand u p v :=
  proposition_3_E_3_i u p v ha

/-- **Proposition 10.2(b):** continuous utility and an admissible target ensure attainment. -/
theorem proposition_10_2b {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : AdmissibleTarget u v) : (HicksianDemand u p v).Nonempty := by
  obtain ⟨x, hx, hvx⟩ := hv.2
  exact exercise_3_E_3 hu hp ⟨x, hx, hvx.le⟩

/-- **Proposition 10.2(c):** quasiconcavity gives a convex set of minimizing bundles. -/
theorem proposition_10_2c_convex {u : (Fin k → ℝ) → ℝ}
    (hu : QuasiconcaveOn ℝ (nonnegOrthant k) u) (p : Fin k → ℝ) (v : ℝ) :
    Convex ℝ (HicksianDemand u p v) := exercise_3_E_4_convex hu p v

/-- **Proposition 10.2(c):** strict quasiconcavity gives a unique, attained solution. -/
theorem proposition_10_2c_unique {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant k) u) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : AdmissibleTarget u v) :
    ∃! x, x ∈ HicksianDemand u p v := by
  obtain ⟨x, hx⟩ := proposition_10_2b hu hp hv
  exact ⟨x, hx, fun y hy => exercise_3_E_4_unique hu hq hp v hy hx⟩

/-- **Proposition 10.2(d):** every minimizer gives exactly the target utility. -/
theorem proposition_10_2d {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : u 0 ≤ v) {x : Fin k → ℝ} (hx : x ∈ HicksianDemand u p v) :
    u x = v := proposition_3_E_3_ii hu hp hv hx

/-- Below or at zero-bundle utility, zero is the unique expenditure minimizer (p. 235). -/
theorem hicksianDemand_below_zero {u : (Fin k → ℝ) → ℝ} {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : v ≤ u 0) : HicksianDemand u p v = {0} := by
  ext x
  constructor
  · intro hx
    have hle := hx.2 0 ⟨fun _ => le_rfl, hv⟩
    rw [dotProduct_zero] at hle
    by_contra hne
    exact (not_lt_of_ge hle) (exp_dotProduct_pos hp hx.1.1 hne)
  · rintro rfl
    refine ⟨⟨fun _ => le_rfl, hv⟩, fun y hy => ?_⟩
    rw [dotProduct_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hy.1 i)

/-- **Proposition 10.4(a):** expenditure is homogeneous of degree one in prices. -/
theorem proposition_10_4a (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (v : ℝ)
    {a : ℝ} (ha : 0 < a) : ExpenditureFunction u (a • p) v = a * ExpenditureFunction u p v :=
  proposition_3_E_2_i u p v ha

/-- **Proposition 10.4(b):** at zero-bundle utility, minimum expenditure is zero. -/
theorem proposition_10_4b_zero (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : ExpenditureFunction u p (u 0) = 0 := by
  have hx : (0 : Fin k → ℝ) ∈ HicksianDemand u p (u 0) := by
    rw [hicksianDemand_below_zero hp le_rfl]
    exact Set.mem_singleton 0
  simpa using expenditure_eq_of_mem hx

/-- **Proposition 10.4(b):** a strictly higher attainable target costs strictly more than zero. -/
theorem proposition_10_4b_pos {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : AdmissibleTarget u v) (hv0 : u 0 < v) :
    0 < ExpenditureFunction u p v := by
  obtain ⟨x, hx⟩ := proposition_10_2b hu hp hv
  change 0 < expenditure u p v
  rw [expenditure_eq_of_mem hx]
  apply exp_dotProduct_pos hp hx.1.1
  intro heq
  subst x
  exact (not_le_of_gt hv0) hx.1.2

/-- **Proposition 10.4(c):** strict increase in target utility, including the lower endpoint. -/
theorem proposition_10_4c_utility {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v w : ℝ} (hv : u 0 ≤ v) (hw : AdmissibleTarget u w) (hvw : v < w) :
    ExpenditureFunction u p v < ExpenditureFunction u p w := by
  rcases hv.eq_or_lt with heq | hlt
  · rw [← heq, proposition_10_4b_zero u hp]
    exact proposition_10_4b_pos hu hp hw (hv.trans_lt hvw)
  · obtain ⟨x, hx, hwx⟩ := hw.2
    exact proposition_3_E_2_ii_utility hu hp hlt hvw ⟨x, hx, hwx.le⟩

/-- **Proposition 10.4(c):** increasing prices weakly increases expenditure. -/
theorem proposition_10_4c_prices (u : (Fin k → ℝ) → ℝ) {p q : Fin k → ℝ}
    (hp : StrictlyPositive p) (hpq : p ≤ q) (v : ℝ) :
    ExpenditureFunction u p v ≤ ExpenditureFunction u q v :=
  proposition_3_E_2_ii_prices u hp hpq v

/-- **Proposition 10.4(d):** expenditure is concave in strictly positive prices. -/
theorem proposition_10_4d (u : (Fin k → ℝ) → ℝ) (v : ℝ) :
    ConcaveOn ℝ {p : Fin k → ℝ | StrictlyPositive p}
      (fun p => ExpenditureFunction u p v) := proposition_3_E_2_iii u v

/-- **Proposition 10.5(a,b):** a minimizing bundle defines a supporting linear upper bound. -/
theorem proposition_10_5_support {u : (Fin k → ℝ) → ℝ} {p : Fin k → ℝ} {v : ℝ}
    {x : Fin k → ℝ} (hx : x ∈ HicksianDemand u p v) :
    ExpenditureFunction u p v = p ⬝ᵥ x ∧
      ∀ q, StrictlyPositive q → ExpenditureFunction u q v ≤ q ⬝ᵥ x :=
  ⟨expenditure_eq_of_mem hx, fun _ hq => (expenditure_le_linear hx hq).1⟩

/-- **Proposition 10.4(e):** globally insatiable utility requires unbounded expenditure. -/
theorem proposition_10_4e {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hg : GloballyInsatiable u)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (K : ℝ) :
    ∃ v, AdmissibleTarget u v ∧ K < ExpenditureFunction u p v := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp (le_max_right K 0)
  obtain ⟨y, hy, hxy⟩ := hg x hx.1.1
  obtain ⟨z, hz, hyz⟩ := hg y hy
  have hzero := hx.2 0 (zero_mem_budgetSet p (le_max_right K 0))
  have hv : AdmissibleTarget u (u y) := ⟨hzero.trans hxy.le, z, hz, hyz⟩
  refine ⟨u y, hv, ?_⟩
  obtain ⟨w, hw⟩ := proposition_10_2b hu hp hv
  change K < expenditure u p (u y)
  rw [expenditure_eq_of_mem hw]
  by_contra hn
  have hb : w ∈ budgetSet p (max K 0) :=
    ⟨hw.1.1, (le_of_not_gt hn).trans (le_max_left K 0)⟩
  exact (not_le_of_gt hxy) (hw.1.2.trans (hx.2 w hb))

/-- **Proposition 10.3(b), value-function part:** continuity jointly in prices and utility. -/
theorem proposition_10_3b_value {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    ContinuousOn (fun z : (Fin k → ℝ) × ℝ => ExpenditureFunction u z.1 z.2)
      {z | StrictlyPositive z.1 ∧ AdmissibleTarget u z.2} := by
  apply (proposition_3_E_2_iv (representsOn_utilityPref _ u) hu hl).mono
  intro z hz
  obtain ⟨x, hx, hvx⟩ := hz.2.2
  exact ⟨hz.1, x, hx, hvx.le⟩

end Kreps.ClassicDemandTheory.Expenditure
