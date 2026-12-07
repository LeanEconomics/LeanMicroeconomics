/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.CandidateRecovery

/-!
# Inverting expenditure without assuming continuous recovered utility

Kreps I, p. 274, recalling the counterexample of pp. 251–252. A general bridge
inverts a candidate expenditure system on the full nonnegative target range.
Joint inverse continuity includes zero income and follows from the expenditure
conditions, without assuming the recovered utility is continuous. Both recovery
constructions agree exactly, and the actual indirect utility is identified.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Expenditure Filter Topology
variable {k : ℕ}

/-- The maximum affordable nonnegative utility target, constructed directly from candidate
expenditure. -/
noncomputable def ExpenditureInverse (e : (Fin k → ℝ) → ℝ → ℝ)
    (p : Fin k → ℝ) (y : ℝ) : ℝ := sSup {v | 0 ≤ v ∧ e p v ≤ y}

/-- Continuous unbounded expenditure attains every nonnegative income at a nonnegative target. -/
theorem expenditureInverse_surjective {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : ∃ v, 0 ≤ v ∧ e p v = y := by
  obtain ⟨b, hb, hby⟩ := he.unbounded p hp y
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hb
    ((he.target_continuous p hp).mono fun _ hv => hv.1)
    (show y ∈ Set.Icc (e p 0) (e p b) by rw [he.zero p hp]; exact ⟨hy, hby.le⟩)
  exact ⟨v, hv.1, heq⟩

/-- The supremum construction equals every exact inverse target. -/
theorem expenditureInverse_eq_of_value {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v y : ℝ} (hv : 0 ≤ v) (hy : e p v = y) : ExpenditureInverse e p y = v := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨hv, hy.le⟩, ?_⟩
  intro w hw
  exact ((he.target_strictMono p hp).le_iff_le hw.1 hv).mp (hw.2.trans_eq hy.symm)

/-- The inverse target is nonnegative and spends the entire given income. -/
theorem expenditureInverse_spec {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ExpenditureInverse e p y ∧ e p (ExpenditureInverse e p y) = y := by
  obtain ⟨v, hv, heq⟩ := expenditureInverse_surjective he hp hy
  rw [expenditureInverse_eq_of_value he hp hv heq]
  exact ⟨hv, heq⟩

/-- An inverse target is below a nonnegative level exactly when that level costs at least the
given income. -/
theorem expenditureInverse_le_iff {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    ExpenditureInverse e p y ≤ v ↔ y ≤ e p v := by
  have hs := expenditureInverse_spec he hp hy
  simpa only [hs.2] using ((he.target_strictMono p hp).le_iff_le hs.1 hv).symm

/-- A nonnegative target is below inverse utility exactly when it is affordable. -/
theorem le_expenditureInverse_iff {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    v ≤ ExpenditureInverse e p y ↔ e p v ≤ y := by
  have hs := expenditureInverse_spec he hp hy
  simpa only [hs.2] using ((he.target_strictMono p hp).le_iff_le hv hs.1).symm

/-- The inverse utility is jointly continuous in positive prices and nonnegative income,
including zero, without continuity of recovered primitive utility. -/
theorem expenditureInverse_continuous {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) :
    ContinuousOn (fun q : (Fin k → ℝ) × ℝ => ExpenditureInverse e q.1 q.2)
      (NonnegativeIncomeDomain k) := by
  intro q hq
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : 0 ≤ a
    · have hlt : e q.1 a < q.2 :=
        lt_of_not_ge (fun h => (not_le_of_gt ha)
          ((expenditureInverse_le_iff he hq.1 hq.2 ha0).mpr h))
      have hc : ContinuousWithinAt (fun z : (Fin k → ℝ) × ℝ => e z.1 a - z.2)
          (NonnegativeIncomeDomain k) q :=
        (((he.price a ha0).continuous q.1 hq.1).comp continuous_fst.continuousWithinAt
          (fun _ hz => hz.1)).sub continuous_snd.continuousWithinAt
      have hev := hc.eventually (gt_mem_nhds (sub_neg.mpr hlt))
      filter_upwards [hev, self_mem_nhdsWithin] with z hz hdom
      exact lt_of_not_ge fun h => (not_le_of_gt (sub_neg.mp hz))
        ((expenditureInverse_le_iff he hdom.1 hdom.2 ha0).mp h)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (lt_of_not_ge ha0).trans_le (expenditureInverse_spec he hz.1 hz.2).1
  · intro b hb
    have hb0 : 0 ≤ b := (expenditureInverse_spec he hq.1 hq.2).1.trans hb.le
    have hlt : q.2 < e q.1 b :=
      lt_of_not_ge (fun h => (not_le_of_gt hb)
        ((le_expenditureInverse_iff he hq.1 hq.2 hb0).mpr h))
    have hc : ContinuousWithinAt (fun z : (Fin k → ℝ) × ℝ => z.2 - e z.1 b)
        (NonnegativeIncomeDomain k) q :=
      continuous_snd.continuousWithinAt.sub
        (((he.price b hb0).continuous q.1 hq.1).comp continuous_fst.continuousWithinAt
          (fun _ hz => hz.1))
    have hev := hc.eventually (gt_mem_nhds (sub_neg.mpr hlt))
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hdom
    exact lt_of_not_ge fun h => (not_le_of_gt (sub_neg.mp hz))
      ((le_expenditureInverse_iff he hdom.1 hdom.2 hb0).mp h)



/-- Every candidate expenditure system on the full nonnegative target range generates all
primitive candidate indirect-utility properties. -/
theorem expenditureInverse_candidate {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) : CandidateIndirect (ExpenditureInverse e) := by
  refine ⟨expenditureInverse_continuous he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp y hy z hz hyz
    have hs := expenditureInverse_spec he hp hy
    have ht := expenditureInverse_spec he hp hz
    exact ((he.target_strictMono p hp).lt_iff_lt hs.1 ht.1).mp (by rwa [hs.2, ht.2])
  · intro p q hp hq hpq y hy
    have hs := expenditureInverse_spec he hp hy
    apply (expenditureInverse_le_iff he hq hy hs.1).mpr
    exact hs.2.symm.trans_le ((he.price _ hs.1).monotone p q hp hpq)
  · intro p q hp hpq y hy
    have hq : StrictlyPositive q := fun i => (hp i).trans (hpq i)
    have hs := expenditureInverse_spec he hq hy.le
    obtain ⟨x, hx, hcost, _⟩ := proposition_10_15_attainment (he.price _ hs.1) hq
    have hxy : q ⬝ᵥ x = y := hcost.trans hs.2
    have hne : x ≠ 0 := by
      intro hzero
      rw [hzero, dotProduct_zero] at hxy
      exact hy.ne' hxy.symm
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, x i = 0 from fun h => hne (funext h))
    have hxi : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
    have hless : p ⬝ᵥ x < q ⬝ᵥ x := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_right (hpq j).le (hx.1 j))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (hpq i) hxi⟩
    have hval : e p (ExpenditureInverse e q y) < y :=
      (hx.2 p hp).trans_lt (hless.trans_eq hxy)
    exact lt_of_not_ge fun h => (not_le_of_gt hval)
      ((expenditureInverse_le_iff he hp hy.le hs.1).mp h)
  · intro p y hp hy a ha
    have hs := expenditureInverse_spec he hp hy
    apply expenditureInverse_eq_of_value he (fun i => mul_pos ha (hp i)) hs.1
    have hh := (he.price _ hs.1).homogeneous p hp a ha
    rw [hs.2] at hh
    convert hh using 1
  · intro t q hq q' hq' a b ha hb hab
    have ht : 0 ≤ t := (expenditureInverse_spec he hq.1.1 hq.1.2).1.trans hq.2
    have hdom := convex_nonnegativeIncomeDomain hq.1 hq'.1 ha hb hab
    refine ⟨hdom, (expenditureInverse_le_iff he hdom.1 hdom.2 ht).mpr ?_⟩
    have hc := (he.price t ht).concave.2 hq.1.1 hq'.1.1 ha hb hab
    have h1 := (expenditureInverse_le_iff he hq.1.1 hq.1.2 ht).mp hq.2
    have h2 := (expenditureInverse_le_iff he hq'.1.1 hq'.1.2 ht).mp hq'.2
    change a * q.2 + b * q'.2 ≤ e (a • q.1 + b • q'.1) t
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
      (mul_le_mul_of_nonneg_left h2 hb)).trans hc
  · intro p hp
    exact expenditureInverse_eq_of_value he hp le_rfl (he.zero p hp)
  · intro p hp B
    let v := max B 0 + 1
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hval : 0 ≤ e p v := by
      rw [← he.zero p hp]
      exact (he.target_strictMono p hp).monotoneOn (by simp) hv hv
    refine ⟨e p v, hval, ?_⟩
    rw [expenditureInverse_eq_of_value he hp hv rfl]
    dsimp [v]
    linarith [le_max_left B 0]



/-- The literal Chapter 11 all-price contour equals the existing Chapter 10 expenditure contour. -/
theorem expenditureInverse_contour {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {v : ℝ} (hv : 0 ≤ v) :
    IndirectContour (ExpenditureInverse e) v = RecoveredContour (fun p => e p v) := by
  ext x
  constructor
  · rintro ⟨hx, hval⟩
    refine ⟨hx, fun p hp => ?_⟩
    exact (le_expenditureInverse_iff he hp
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)) hv).mp (hval p hp)
  · rintro ⟨hx, hval⟩
    refine ⟨hx, fun p hp => ?_⟩
    exact (le_expenditureInverse_iff he hp
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)) hv).mpr (hval p hp)

/-- Recovering utility through the Chapter 11 indirect construction gives exactly the Chapter 10
candidate utility on the nonnegative orthant. -/
theorem expenditureInverse_recovered {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IndirectRecoveredUtility (ExpenditureInverse e) x = CandidateUtility e (Set.Ici 0) x := by
  have hV := expenditureInverse_candidate he
  have hr := indirectRecoveredUtility_greatest hV hx
  have hnonneg : 0 ≤ IndirectRecoveredUtility (ExpenditureInverse e) x :=
    (candidateUtility_greatest (incomeInverse_candidateSystem hV) hx).1.1
  have hu := candidateUtility_greatest he hx
  apply le_antisymm
  · apply hu.2
    refine ⟨hnonneg, ?_⟩
    rw [← expenditureInverse_contour he hnonneg]
    exact hr.1
  · apply hr.2
    change x ∈ IndirectContour (ExpenditureInverse e) (CandidateUtility e (Set.Ici 0) x)
    rw [expenditureInverse_contour he hu.1.1]
    exact hu.1.2

/-- The actual indirect utility of the recovered Chapter 10 utility equals the constructed
inverse expenditure. -/
theorem expenditureInverse_indirect {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility (CandidateUtility e (Set.Ici 0)) p y = ExpenditureInverse e p y := by
  rw [← indirectRecoveredUtility_indirect (expenditureInverse_candidate he) hp hy]
  unfold indirectUtility indirectUtilityOn
  congr 1
  exact Set.image_congr fun x hx => (expenditureInverse_recovered he hx.1).symm

end Kreps.ClassicDemandTheory
