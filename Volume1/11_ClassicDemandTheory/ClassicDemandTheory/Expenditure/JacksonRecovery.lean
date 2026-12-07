/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.CandidateUtility
import ClassicDemandTheory.Expenditure.DemandContinuity

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/JacksonRecovery.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Jackson's expenditure–utility correspondence

Kreps I, Proposition 10.17 and condition (10.7), pp. 253–254. Jackson's condition is
equivalent to continuity of the utility constructed in equation (10.6). The contraction
argument treats zero coordinates explicitly. Primitive normalized utility assumptions
generate the candidate expenditure system and Jackson's condition; the two constructions
are inverse. Existence, normalization, exact target range, expenditure equivalence and
uniqueness hold for finite and infinite upper utility bounds alike.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology
variable {k : ℕ}

/-- Jackson's condition (10.7), writing the higher target as `w = v + ε`. -/
def JacksonCondition (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant k, ∀ v ∈ I, 0 < v → ∀ w ∈ I, v < w →
    x ∈ RecoveredContour (fun p => e p w) →
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a • x ∈ RecoveredContour (fun p => e p v)

/-- **Proposition 10.17, sufficiency:** Jackson's condition gives lower semicontinuity,
including consumption bundles with zero coordinates. -/
theorem candidateUtility_lowerSemicontinuous {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (hJ : JacksonCondition e I) :
    LowerSemicontinuous (fun x : nonnegOrthant k => CandidateUtility e I x.val) := by
  intro x r hr
  by_cases hr0 : r < 0
  · exact Eventually.of_forall fun y => hr0.trans_le
      ((candidateUtility_greatest h y.property).2 (candidateValues_zero h y.property))
  obtain ⟨v, hrv, hvu⟩ := exists_between hr
  obtain ⟨w, hvw, hwu⟩ := exists_between hvu
  have hv0 : 0 < v := (le_of_not_gt hr0).trans_lt hrv
  have hux := (candidateUtility_greatest h x.property).1
  have hvI := h.downward _ hux.1 ⟨hv0.le, hvu.le⟩
  have hwI := h.downward _ hux.1 ⟨(hv0.trans hvw).le, hwu.le⟩
  have hxw : x.val ∈ RecoveredContour (fun p => e p w) := by
    rw [← candidateUtility_contour h hwI]
    exact ⟨x.property, hwu.le⟩
  obtain ⟨a, ha0, ha1, ha⟩ := hJ x.val x.property v hvI hv0 w hwI hvw hxw
  have hnear : ∀ᶠ y : nonnegOrthant k in 𝓝 x, a • x.val ≤ y.val := by
    change ∀ᶠ y : nonnegOrthant k in 𝓝 x, ∀ i, a * x.val i ≤ y.val i
    rw [eventually_all]
    intro i
    by_cases hz : x.val i = 0
    · exact Eventually.of_forall fun y => by simpa [hz] using y.property i
    · have hxi : 0 < x.val i := lt_of_le_of_ne (x.property i) (Ne.symm hz)
      have hax : a * x.val i < x.val i := by nlinarith
      have hc : Continuous (fun y : nonnegOrthant k => y.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      exact (hc.continuousAt.eventually (eventually_gt_nhds hax)).mono fun _ hy => hy.le
  filter_upwards [hnear] with y hy
  exact hrv.trans_le ((candidateUtility_greatest h y.property).2
    ⟨hvI, recoveredSet_upward ha hy⟩)

/-- **Proposition 10.17, necessity:** continuity supplies the common contraction required
by all strictly positive prices simultaneously. -/
theorem candidateUtility_jackson {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I)
    (hu : ContinuousOn (CandidateUtility e I) (nonnegOrthant k)) : JacksonCondition e I := by
  intro x hx v hv _ w hw hvw hxw
  have hxu : w ≤ CandidateUtility e I x :=
    (candidateUtility_greatest h hx).2 ⟨hw, hxw⟩
  obtain ⟨a, ha0, ha1, ha⟩ := finite_scale_down hu (fun _ : Unit => x)
    (fun _ => hx) (fun _ => hvw.trans_le hxu)
  refine ⟨a, ha0, ha1, ?_⟩
  rw [← candidateUtility_contour h hv]
  exact ⟨fun i => mul_nonneg ha0.le (hx i), (ha ()).le⟩

/-- **Proposition 10.17:** the additional condition is equivalent to continuity of the
utility recovered from a regular candidate expenditure function. -/
theorem candidateUtility_continuous_iff_jackson {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    ContinuousOn (CandidateUtility e I) (nonnegOrthant k) ↔ JacksonCondition e I := by
  refine ⟨candidateUtility_jackson h, fun hJ => ?_⟩
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_lower_upperSemicontinuous.mpr
      ⟨candidateUtility_lowerSemicontinuous h hJ, candidateUtility_upperSemicontinuous h⟩)

/-- Normalization at zero follows from strict increase in target utility. -/
theorem candidateUtility_zero {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) : CandidateUtility e I 0 = 0 := by
  have hz : (0 : Fin k → ℝ) ∈ nonnegOrthant k := fun _ => le_rfl
  have hu := (candidateUtility_greatest h hz).1
  apply le_antisymm ?_ ((candidateUtility_greatest h hz).2 (candidateValues_zero h hz))
  by_contra hn
  have hs := h.target_strictMono 1 (fun _ => one_pos) h.zero_mem hu.1 (lt_of_not_ge hn)
  have hb := hu.2.2 1 (fun _ => one_pos)
  simp only [h.zero 1 (fun _ => one_pos), dotProduct_zero] at hs hb
  exact (not_le_of_gt hs) hb

/-- Every target is attained by the recovered utility, so its range is exactly the
candidate's interval, including a finite open upper endpoint when applicable. -/
theorem candidateUtility_range {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    (CandidateUtility e I) '' nonnegOrthant k = I := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (candidateUtility_greatest h hx).1.1
  · intro v hv
    obtain ⟨x, hx, heq, _⟩ := proposition_10_15_attainment (h.price v hv)
      (p := 1) (fun _ => one_pos)
    refine ⟨x, hx.1, le_antisymm ?_ ((candidateUtility_greatest h hx.1).2 ⟨hv, hx⟩)⟩
    by_contra hn
    have hu := (candidateUtility_greatest h hx.1).1
    have hs := h.target_strictMono 1 (fun _ => one_pos) hv hu.1 (lt_of_not_ge hn)
    have hb := hu.2.2 1 (fun _ => one_pos)
    rw [heq] at hb
    exact (not_le_of_gt hs) hb

/-- Uniqueness of recovery on the whole target range follows from the exact contour identity. -/
theorem candidateUtility_unique {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {u : (Fin k → ℝ) → ℝ}
    (hrange : ∀ x ∈ nonnegOrthant k, u x ∈ I)
    (hcontour : ∀ v ∈ I, empConstraintSet u v = RecoveredContour (fun p => e p v))
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : u x = CandidateUtility e I x := by
  have hu := (candidateUtility_greatest h hx).1
  apply le_antisymm
  · apply (candidateUtility_greatest h hx).2
    refine ⟨hrange x hx, ?_⟩
    rw [← hcontour _ (hrange x hx)]
    exact ⟨hx, le_rfl⟩
  · have hm := hu.2
    rw [← hcontour _ hu.1] at hm
    exact hm.2

/-- A locally insatiable utility has no globally best consumption bundle. -/
theorem locallyNonsatiated_globallyInsatiable {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) : GloballyInsatiable u := by
  intro x hx
  obtain ⟨y, hy, _, hyu⟩ := hl x hx 1 zero_lt_one
  exact ⟨y, hy, lt_of_not_ge hyu.2⟩

/-- **Proposition 10.17, utility to expenditure:** primitive normalized utility hypotheses
give every candidate-system assumption on the full admissible target interval. -/
theorem expenditure_candidateSystem {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0) :
    CandidateSystem (expenditure u) {v | AdmissibleTarget u v} := by
  have hg := locallyNonsatiated_globallyInsatiable hl
  have hz : (0 : Fin k → ℝ) ∈ nonnegOrthant k := fun _ => le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hu0.le, ?_⟩
    simpa only [hu0] using hg 0 hz
  · intro v hv
    simpa only [hu0] using hv.1
  · intro v hv w hw
    exact ⟨hu0.symm ▸ hw.1, by
      obtain ⟨x, hx, hvx⟩ := hv.2
      exact ⟨x, hx, hw.2.trans_lt hvx⟩⟩
  · intro v hv
    obtain ⟨x, hx, hvx⟩ := hv.2
    obtain ⟨y, hy, hxy⟩ := hg x hx
    exact ⟨u x, ⟨hv.1.trans hvx.le, y, hy, hxy⟩, hvx⟩
  · intro v _
    exact ⟨proposition_10_3a_value u v, proposition_10_4d u v,
      fun p _ a ha => proposition_10_4a u p v ha,
      fun _ _ hp hpq => proposition_10_4c_prices u hp hpq v⟩
  · intro p hp
    have hc := (proposition_10_3b_value hu hl).comp
      (s := {v | AdmissibleTarget u v})
      (f := fun v : ℝ => (p, v))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨hp, hv⟩)
    exact hc
  · intro p hp v hv w hw hvw
    exact proposition_10_4c_utility hu hp hv.1 hw hvw
  · intro p hp
    simpa only [hu0] using proposition_10_4b_zero u hp
  · intro p hp K
    exact proposition_10_4e hu hg hp K

/-- At an admissible target, all positive-price inequalities recover the original regular
utility's upper contour using real-valued expenditure. -/
theorem regular_utility_real_contour {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    {v : ℝ} (hv : AdmissibleTarget u v) :
    empConstraintSet u v = RecoveredContour (fun p => expenditure u p v) := by
  obtain ⟨z, hz, hvz⟩ := hv.2
  have hne : (empConstraintSet u v).Nonempty := ⟨z, hz, hvz.le⟩
  have he : ∀ p, StrictlyPositive p → ExtendedExpenditure u p v = (expenditure u p v : EReal) :=
    fun p hp => supportFnE_eq_coe hne
      (bddBelow_of_subset_nonneg (fun _ hx => hx.1) (fun i => (hp i).le))
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, fun p hp => ?_⟩
    have hc := (regular_utility_contour_recovery hu hq hm v x).mp hx p hp
    rw [he p hp] at hc
    exact EReal.coe_le_coe_iff.mp hc
  · intro hx
    apply (regular_utility_contour_recovery hu hq hm v x).mpr
    intro p hp
    rw [he p hp]
    exact EReal.coe_le_coe_iff.mpr (hx.2 p hp)

/-- **Proposition 10.17, inverse identity:** constructing utility from its expenditure
recovers the original normalized regular utility at every consumption bundle. -/
theorem candidateUtility_of_expenditure {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    CandidateUtility (expenditure u) {v | AdmissibleTarget u v} x = u x := by
  apply Eq.symm
  apply candidateUtility_unique (expenditure_candidateSystem hu hl hu0) ?_
    (fun _ hv => regular_utility_real_contour hu hq hm hv) hx
  intro y hy
  exact ⟨hm (fun _ => le_rfl) hy hy, locallyNonsatiated_globallyInsatiable hl y hy⟩

/-- **Proposition 10.17, necessity:** every normalized continuous regular utility generates
an expenditure function satisfying Jackson's condition. -/
theorem expenditure_jackson {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0) :
    JacksonCondition (expenditure u) {v | AdmissibleTarget u v} := by
  apply candidateUtility_jackson (expenditure_candidateSystem hu hl hu0)
  exact hu.congr fun x hx => candidateUtility_of_expenditure hu hq hm hl hu0 hx

/-- The constructed utility's admissible targets are exactly the original target interval. -/
theorem candidateUtility_admissible {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (v : ℝ) :
    AdmissibleTarget (CandidateUtility e I) v ↔ v ∈ I := by
  constructor
  · intro hv
    obtain ⟨x, hx, hvx⟩ := hv.2
    have hv0 : 0 ≤ v := by simpa only [candidateUtility_zero h] using hv.1
    exact h.downward _ (candidateUtility_greatest h hx).1.1 ⟨hv0, hvx.le⟩
  · intro hv
    refine ⟨?_, ?_⟩
    · rw [candidateUtility_zero h]
      exact h.nonnegative v hv
    · obtain ⟨w, hw, hvw⟩ := h.no_max v hv
      rw [← candidateUtility_range h] at hw
      obtain ⟨x, hx, heq⟩ := hw
      exact ⟨x, hx, heq.symm ▸ hvw⟩

/-- **Proposition 10.16:** all stated properties of equation (10.6), under primitive
candidate-expenditure assumptions and without Jackson's additional condition. -/
theorem proposition_10_16 {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    (∀ x ∈ nonnegOrthant k,
      IsGreatest (CandidateValues e I x) (CandidateUtility e I x)) ∧
      UpperSemicontinuous (fun x : nonnegOrthant k => CandidateUtility e I x.val) ∧
      QuasiconcaveOn ℝ (nonnegOrthant k) (CandidateUtility e I) ∧
      MonotoneOn (CandidateUtility e I) (nonnegOrthant k) ∧
      LocallyNonsatiated (nonnegOrthant k) (utilityPref (CandidateUtility e I)) :=
  ⟨fun _ hx => candidateUtility_greatest h hx, candidateUtility_upperSemicontinuous h,
    candidateUtility_quasiconcave h, candidateUtility_monotone h,
    candidateUtility_locallyNonsatiated h⟩

/-- **Proposition 10.17, uniqueness:** a continuous monotone quasiconcave utility with
the required range and expenditure must equal the explicit candidate construction. -/
theorem candidateUtility_unique_of_expenditure {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    (hrange : u '' nonnegOrthant k = I)
    (he : ∀ p, StrictlyPositive p → ∀ v ∈ I, expenditure u p v = e p v)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : u x = CandidateUtility e I x := by
  apply candidateUtility_unique h (fun y hy => hrange ▸ ⟨y, hy, rfl⟩) ?_ hx
  intro v hv
  obtain ⟨z, hz, rfl⟩ := hrange.symm ▸ hv
  have hvA : AdmissibleTarget u (u z) :=
    ⟨hm (fun _ => le_rfl) hz hz, locallyNonsatiated_globallyInsatiable hl z hz⟩
  rw [regular_utility_real_contour hu hq hm hvA]
  ext y
  change (y ∈ nonnegOrthant k ∧ ∀ p, StrictlyPositive p → expenditure u p (u z) ≤ p ⬝ᵥ y) ↔ _
  constructor
  · rintro ⟨hy, hcost⟩
    refine ⟨hy, fun p hp => ?_⟩
    change e p (u z) ≤ p ⬝ᵥ y
    rw [← he p hp _ hv]
    exact hcost p hp
  · rintro ⟨hy, hcost⟩
    refine ⟨hy, fun p hp => ?_⟩
    rw [he p hp _ hv]
    exact hcost p hp

/-- **Proposition 10.17, existence:** every candidate satisfying Jackson's condition generates
a normalized continuous regular utility with exactly its target range and expenditure. -/
theorem proposition_10_17_existence {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (hJ : JacksonCondition e I) :
    ∃ u : (Fin k → ℝ) → ℝ,
      ContinuousOn u (nonnegOrthant k) ∧ QuasiconcaveOn ℝ (nonnegOrthant k) u ∧
      MonotoneOn u (nonnegOrthant k) ∧
      LocallyNonsatiated (nonnegOrthant k) (utilityPref u) ∧ u 0 = 0 ∧
      u '' nonnegOrthant k = I ∧
      ∀ p, StrictlyPositive p → ∀ v ∈ I, expenditure u p v = e p v :=
  ⟨CandidateUtility e I, (candidateUtility_continuous_iff_jackson h).mpr hJ,
    candidateUtility_quasiconcave h, candidateUtility_monotone h,
    candidateUtility_locallyNonsatiated h, candidateUtility_zero h,
    candidateUtility_range h, fun _ hp _ hv => candidateUtility_expenditure h hv hp⟩

end Kreps.ClassicDemandTheory.Expenditure
