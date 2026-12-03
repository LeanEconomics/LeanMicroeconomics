/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.UtilityRecovery
import ClassicDemandTheory.Expenditure.CandidateExpenditure

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CandidateUtility.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Utility from a candidate expenditure function

Kreps I, Proposition 10.16, pp. 250–251. The target domain is a nonnegative interval
containing zero and having no maximum. This allows both a finite open upper endpoint
and an unbounded interval. Compact feasible target sets give an attained maximum.
Exact upper contours imply upper semicontinuity, monotonicity and quasiconcavity.
Separation and continuity of expenditure from above give local insatiability without
assuming continuity of the constructed utility. The primitive hypotheses are slightly
weaker than the book's joint-continuity assumption: target continuity suffices here.
-/

namespace Kreps.ClassicDemandTheory.Expenditure
open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Primitive candidate-expenditure assumptions on a possibly bounded target interval. -/
structure CandidateSystem (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ) : Prop where
  /-- The lower endpoint is included. -/
  zero_mem : 0 ∈ I
  /-- Every permitted target is nonnegative. -/
  nonnegative : ∀ v ∈ I, 0 ≤ v
  /-- Every level between zero and a permitted target is permitted. -/
  downward : ∀ v ∈ I, Set.Icc 0 v ⊆ I
  /-- The upper endpoint is excluded, or the interval is unbounded. -/
  no_max : ∀ v ∈ I, ∃ w ∈ I, v < w
  /-- Each target has a regular price section. -/
  price : ∀ v ∈ I, RegularPriceSection (fun p => e p v)
  /-- Expenditure is continuous in the target on its full interval. -/
  target_continuous : ∀ p, StrictlyPositive p → ContinuousOn (e p) I
  /-- Expenditure increases strictly with the target. -/
  target_strictMono : ∀ p, StrictlyPositive p → StrictMonoOn (e p) I
  /-- Zero utility has zero expenditure. -/
  zero : ∀ p, StrictlyPositive p → e p 0 = 0
  /-- Expenditure is unbounded as the target approaches its upper endpoint. -/
  unbounded : ∀ p, StrictlyPositive p → ∀ K : ℝ, ∃ v ∈ I, K < e p v

/-- Feasible target levels in equation (10.6). -/
def CandidateValues (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : Fin k → ℝ) : Set ℝ :=
  {v | v ∈ I ∧ x ∈ RecoveredContour (fun p => e p v)}

/-- Equation (10.6), before attainment is established. -/
noncomputable def CandidateUtility (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ)
    (x : Fin k → ℝ) : ℝ := sSup (CandidateValues e I x)

/-- Zero is a feasible target at each consumption bundle. -/
theorem candidateValues_zero {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    0 ∈ CandidateValues e I x := by
  refine ⟨h.zero_mem, hx, fun p hp => ?_⟩
  change e p 0 ≤ p ⬝ᵥ x
  rw [h.zero p hp]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)

/-- Unbounded expenditure bounds all feasible target levels strictly below an excluded target. -/
theorem candidateValues_bounded {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (x : Fin k → ℝ) :
    ∃ b ∈ I, ∀ v ∈ CandidateValues e I x, v < b := by
  obtain ⟨b, hb, hcost⟩ := h.unbounded 1 (fun _ => one_pos) ((1 : Fin k → ℝ) ⬝ᵥ x)
  refine ⟨b, hb, fun v hv => ?_⟩
  by_contra hvb
  have hmono := (h.target_strictMono 1 (fun _ => one_pos)).monotoneOn hb hv.1
    (le_of_not_gt hvb)
  exact (not_le_of_gt hcost) (hmono.trans (hv.2.2 1 (fun _ => one_pos)))

/-- The feasible targets form a compact set even when the allowed target interval has
a finite open upper endpoint. -/
theorem candidateValues_compact {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsCompact (CandidateValues e I x) := by
  obtain ⟨b, hb, hbound⟩ := candidateValues_bounded h x
  have hclosed : IsClosed (CandidateValues e I x) := by
    apply isSeqClosed_iff_isClosed.mp
    intro v v₀ hv ht
    have hv₀ : v₀ ∈ Set.Icc 0 b := isClosed_Icc.mem_of_tendsto ht
      (Eventually.of_forall fun n => ⟨h.nonnegative _ (hv n).1, (hbound _ (hv n)).le⟩)
    have hvI := h.downward b hb hv₀
    refine ⟨hvI, hx, fun p hp => ?_⟩
    have hlim := (h.target_continuous p hp v₀ hvI).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (hv n).1⟩)
    exact le_of_tendsto hlim (Eventually.of_forall fun n => (hv n).2.2 p hp)
  exact isCompact_Icc.of_isClosed_subset hclosed
    (fun v hv => ⟨h.nonnegative v hv.1, (hbound v hv).le⟩)

/-- **Proposition 10.16:** the supremum in equation (10.6) is an attained maximum. -/
theorem candidateUtility_greatest {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsGreatest (CandidateValues e I x) (CandidateUtility e I x) := by
  obtain ⟨v, hv⟩ := (candidateValues_compact h hx).exists_isGreatest
    ⟨0, candidateValues_zero h hx⟩
  simpa only [CandidateUtility, hv.csSup_eq] using hv

/-- The recovered utility has precisely the candidate upper contours on its target domain. -/
theorem candidateUtility_contour {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {v : ℝ} (hv : v ∈ I) :
    empConstraintSet (CandidateUtility e I) v = RecoveredContour (fun p => e p v) := by
  ext x
  constructor
  · intro hx
    have hu := (candidateUtility_greatest h hx.1).1
    exact ⟨hx.1, fun p hp => ((h.target_strictMono p hp).monotoneOn hv hu.1 hx.2).trans
      (hu.2.2 p hp)⟩
  · intro hx
    exact ⟨hx.1, (candidateUtility_greatest h hx.1).2 ⟨hv, hx⟩⟩

/-- **Proposition 10.16:** recovered utility is nondecreasing. -/
theorem candidateUtility_monotone {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) : MonotoneOn (CandidateUtility e I) (nonnegOrthant k) := by
  intro x hx y hy hxy
  have hu := (candidateUtility_greatest h hx).1
  exact (candidateUtility_greatest h hy).2 ⟨hu.1, recoveredSet_upward hu.2 hxy⟩

/-- Upper contours at arbitrary real targets are closed, including targets outside the
candidate's interval. -/
theorem candidateUtility_closed_contour {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (r : ℝ) :
    IsClosed (empConstraintSet (CandidateUtility e I) r) := by
  by_cases hr : r ≤ 0
  · have heq : empConstraintSet (CandidateUtility e I) r = nonnegOrthant k := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hr.trans
        ((candidateUtility_greatest h hx).2 (candidateValues_zero h hx))⟩⟩
    rw [heq]
    exact exp_isClosed_nonnegOrthant k
  · by_cases hrI : r ∈ I
    · rw [candidateUtility_contour h hrI]
      exact isClosed_recoveredSet _
    · have heq : empConstraintSet (CandidateUtility e I) r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hrI (h.downward _ (candidateUtility_greatest h hx.1).1.1
          ⟨(lt_of_not_ge hr).le, hx.2⟩)
      rw [heq]
      exact isClosed_empty

/-- **Proposition 10.16:** recovered utility is upper semicontinuous. -/
theorem candidateUtility_upperSemicontinuous {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    UpperSemicontinuous (fun x : nonnegOrthant k => CandidateUtility e I x.val) := by
  intro x r hr
  have hc : IsClosed {y : nonnegOrthant k | r ≤ CandidateUtility e I y.val} := by
    simpa only [empConstraintSet, Set.preimage_ofPred_eq, Subtype.coe_prop, true_and] using
      (candidateUtility_closed_contour h r).preimage
        (continuous_subtype_val : Continuous (fun y : nonnegOrthant k => y.val))
  filter_upwards [hc.isOpen_compl.mem_nhds (not_le_of_gt hr)] with y hy
  exact lt_of_not_ge hy

/-- **Proposition 10.16:** recovered utility is quasiconcave. -/
theorem candidateUtility_quasiconcave {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) : QuasiconcaveOn ℝ (nonnegOrthant k) (CandidateUtility e I) := by
  intro r x hx y hy a b ha hb hab
  have hz := convex_nonnegOrthant k hx.1 hy.1 ha hb hab
  by_cases hr : r ≤ 0
  · exact ⟨hz, hr.trans ((candidateUtility_greatest h hz).2 (candidateValues_zero h hz))⟩
  · have hrI := h.downward _ (candidateUtility_greatest h hx.1).1.1
      ⟨(lt_of_not_ge hr).le, hx.2⟩
    have hcx : x ∈ RecoveredContour (fun p => e p r) := by
      rw [← candidateUtility_contour h hrI]; exact hx
    have hcy : y ∈ RecoveredContour (fun p => e p r) := by
      rw [← candidateUtility_contour h hrI]; exact hy
    have hcz := convex_recoveredSet (fun p => e p r) hcx hcy ha hb hab
    change a • x + b • y ∈ RecoveredContour (fun p => e p r) at hcz
    rwa [← candidateUtility_contour h hrI] at hcz

/-- The candidate function is exactly the constructed utility's expenditure. -/
theorem candidateUtility_expenditure {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {v : ℝ} (hv : v ∈ I) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : expenditure (CandidateUtility e I) p v = e p v := by
  obtain ⟨x, hx, heq, hmin⟩ := proposition_10_15_attainment (h.price v hv) hp
  change supportFn (empConstraintSet (CandidateUtility e I) v) p = e p v
  rw [candidateUtility_contour h hv]
  exact (supportFn_eq_of_mem_argmin ⟨hx, hmin⟩).trans heq

/-- Continuity of candidate expenditure from above puts each contour in the closure
of its strictly better contours. -/
theorem candidateUtility_mem_closure_better {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    x ∈ closure {y | y ∈ nonnegOrthant k ∧ CandidateUtility e I x < CandidateUtility e I y} := by
  let u := CandidateUtility e I
  let Z : Set (Fin k → ℝ) := {y | y ∈ nonnegOrthant k ∧ u x < u y}
  have hux := (candidateUtility_greatest h hx).1
  have hZc : Convex ℝ Z := by
    intro y hy z hz a b ha hb hab
    have hc := candidateUtility_quasiconcave h (min (u y) (u z))
      ⟨hy.1, min_le_left _ _⟩ ⟨hz.1, min_le_right _ _⟩ ha hb hab
    exact ⟨hc.1, (lt_min hy.2 hz.2).trans_le hc.2⟩
  have hZu : ∀ y ∈ Z, ∀ z, y ≤ z → z ∈ Z := by
    intro y hy z hyz
    have hz : z ∈ nonnegOrthant k := fun i => (hy.1 i).trans (hyz i)
    exact ⟨hz, hy.2.trans_le (candidateUtility_monotone h hy.1 hz hyz)⟩
  have hZclu : ∀ y ∈ closure Z, ∀ z, y ≤ z → z ∈ closure Z := by
    intro y hy z hyz
    have hm : Set.MapsTo (fun t => t + (z - y)) Z Z := by
      intro t ht
      exact hZu t ht _ (le_add_of_nonneg_right (sub_nonneg.mpr hyz))
    have hc := map_mem_closure (by fun_prop : Continuous (fun t => t + (z - y))) hy hm
    have he : y + (z - y) = z := by abel
    rwa [he] at hc
  have hZn : closure Z ⊆ nonnegOrthant k :=
    closure_minimal (fun _ hz => hz.1) (exp_isClosed_nonnegOrthant k)
  obtain ⟨w, hw, huw⟩ := h.no_max _ hux.1
  have hne : (closure Z).Nonempty := by
    obtain ⟨z, hz, _, _⟩ := proposition_10_15_attainment (h.price w hw)
      (p := 1) (fun _ => one_pos)
    exact ⟨z, subset_closure ⟨hz.1, huw.trans_le
      ((candidateUtility_greatest h hz.1).2 ⟨hw, hz⟩)⟩⟩
  apply (vcost_iii isClosed_closure hZc.closure hZclu hZn x).mpr
  intro p hp
  have hb := bddBelow_of_subset_nonneg hZn (fun i => (hp i).le)
  rw [supportFnE_eq_coe hne hb]
  apply EReal.coe_le_coe_iff.mpr
  apply le_trans ?_ (hux.2.2 p hp)
  have hI : ∀ᶠ v : ℝ in 𝓝[>] (u x), v ∈ I ∧ u x < v := by
    filter_upwards [Ioo_mem_nhdsGT huw] with v hv
    exact ⟨h.downward w hw ⟨(h.nonnegative _ hux.1).trans hv.1.le, hv.2.le⟩, hv.1⟩
  have hlim : Tendsto (e p) (𝓝[>] (u x)) (𝓝 (e p (u x))) :=
    (h.target_continuous p hp _ hux.1).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (hI.mono fun _ hv => hv.1)))
  apply ge_of_tendsto hlim
  filter_upwards [hI] with v hv
  obtain ⟨z, hz, heq, _⟩ := proposition_10_15_attainment (h.price v hv.1) hp
  rw [← heq]
  apply supportFn_le hb
  exact subset_closure ⟨hz.1, hv.2.trans_le
    ((candidateUtility_greatest h hz.1).2 ⟨hv.1, hz⟩)⟩

/-- **Proposition 10.16:** recovered utility is locally insatiable, including at the boundary. -/
theorem candidateUtility_locallyNonsatiated {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    LocallyNonsatiated (nonnegOrthant k) (utilityPref (CandidateUtility e I)) := by
  intro x hx ε hε
  have hc : Continuous (fun y : Fin k → ℝ => euclidDist y x) := by
    unfold euclidDist
    fun_prop
  have hn : {y : Fin k → ℝ | euclidDist y x < ε} ∈ 𝓝 x :=
    (isOpen_lt hc continuous_const).mem_nhds (by simpa [euclidDist] using hε)
  obtain ⟨y, hy, hyu⟩ := (mem_closure_iff_nhds.mp
    (candidateUtility_mem_closure_better h hx)) _ hn
  exact ⟨y, hyu.1, hy.le, hyu.2.le, not_le_of_gt hyu.2⟩

end Kreps.ClassicDemandTheory.Expenditure
