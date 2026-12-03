/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.Shephard
import Mathlib.Analysis.Convex.Continuous

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/DemandContinuity.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Continuity and local boundedness of expenditure minimizers

Kreps I, Proposition 10.3, pp. 236–237. Local compact containment follows directly
from positive prices and a feasible bundle whose utility exceeds the target.
The book's sequential upper condition follows from continuity of utility and
the expenditure value, using the demand correspondence's complete solution set.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Positive prices and admissible utility targets, with the subspace topology. -/
abbrev ExpenditureDomain (u : (Fin k → ℝ) → ℝ) :=
  {z : (Fin k → ℝ) × ℝ // StrictlyPositive z.1 ∧ AdmissibleTarget u z.2}

/-- The Hicksian correspondence on its economic parameter domain. -/
def HicksianCorrespondence (u : (Fin k → ℝ) → ℝ) (z : ExpenditureDomain u) :
    Set (Fin k → ℝ) := HicksianDemand u z.val.1 z.val.2

/-- **Proposition 10.3(a), value part:** fixed-target expenditure is continuous in prices. -/
theorem proposition_10_3a_value (u : (Fin k → ℝ) → ℝ) (v : ℝ) :
    ContinuousOn (fun p => ExpenditureFunction u p v)
      {p : Fin k → ℝ | StrictlyPositive p} := by
  apply (proposition_10_4d u v).continuousOn
  have heq : {p : Fin k → ℝ | StrictlyPositive p} =
      ⋂ i : Fin k, {p : Fin k → ℝ | 0 < p i} := by
    ext p
    simp [StrictlyPositive]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- **Proposition 10.3(a,b), bound:** a fixed compact budget contains all nearby minimizers. -/
theorem hicksian_localCompactBound (u : (Fin k → ℝ) → ℝ) :
    ConsumerDemand.LocalCompactBound (HicksianCorrespondence u) := by
  intro θ
  obtain ⟨z, hz, hvz⟩ := θ.property.2.2
  let p := θ.val.1
  let K := budgetSet p (4 * (p ⬝ᵥ z))
  refine ⟨K, isCompact_budgetSet θ.property.1 _, ?_⟩
  have hprices : ∀ᶠ η : ExpenditureDomain u in 𝓝 θ,
      ∀ i, p i / 2 ≤ η.val.1 i ∧ η.val.1 i ≤ 2 * p i := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun η : ExpenditureDomain u => η.val.1 i) := by fun_prop
    have hpi : 0 < p i := θ.property.1 i
    have hlo := hc.continuousAt.eventually (eventually_gt_nhds (by linarith : p i / 2 < p i))
    have hhi := hc.continuousAt.eventually (eventually_lt_nhds (by linarith : p i < 2 * p i))
    filter_upwards [hlo, hhi] with η hηlo hηhi
    exact ⟨hηlo.le, hηhi.le⟩
  have htarget : ∀ᶠ η : ExpenditureDomain u in 𝓝 θ, η.val.2 < u z :=
    (by fun_prop : Continuous (fun η : ExpenditureDomain u => η.val.2)).continuousAt.eventually
      (eventually_lt_nhds hvz)
  filter_upwards [hprices, htarget] with η hη hv
  intro x hx
  have hopt := hx.2 z ⟨hz, hv.le⟩
  have hlo : p ⬝ᵥ x ≤ 2 * (η.val.1 ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hxi : 0 ≤ x i := hx.1.1 i
    nlinarith [(hη i).1]
  have hhi : η.val.1 ⬝ᵥ z ≤ 2 * (p ⬝ᵥ z) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hη i).2 (hz i) |>.trans_eq (by ring)
  exact ⟨hx.1.1, by linarith⟩

/-- The value-function continuity sufficient for the closed-graph part of Proposition 10.3. -/
theorem hicksian_sequentialUpper {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (he : Continuous (fun θ : ExpenditureDomain u => ExpenditureFunction u θ.val.1 θ.val.2)) :
    ConsumerDemand.SequentialUpper (HicksianCorrespondence u) := by
  intro θ x θ₀ x₀ hθ hx hmem
  have hx0 : x₀ ∈ nonnegOrthant k := (exp_isClosed_nonnegOrthant k).mem_of_tendsto hx
    (Eventually.of_forall fun n => (hmem n).1.1)
  have hxu : Tendsto (fun n => u (x n)) atTop (𝓝 (u x₀)) :=
    (hu x₀ hx0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hx, Eventually.of_forall fun n => (hmem n).1.1⟩)
  have htarget := (by fun_prop : Continuous (fun η : ExpenditureDomain u => η.val.2)).tendsto θ₀
  have hcost : Continuous (fun q : ExpenditureDomain u × (Fin k → ℝ) => q.1.val.1 ⬝ᵥ q.2) := by
    unfold dotProduct
    fun_prop
  have heq : θ₀.val.1 ⬝ᵥ x₀ = ExpenditureFunction u θ₀.val.1 θ₀.val.2 :=
    tendsto_nhds_unique (hcost.continuousAt.tendsto.comp (hθ.prodMk_nhds hx))
      ((he.continuousAt.tendsto.comp hθ).congr fun n =>
        expenditure_eq_of_mem (hmem n))
  refine ⟨⟨hx0, le_of_tendsto_of_tendsto (htarget.comp hθ) hxu
    (Eventually.of_forall fun n => (hmem n).1.2)⟩, ?_⟩
  intro y hy
  rw [heq]
  exact supportFn_le (exp_bddBelow θ₀.property.1 θ₀.val.2) hy

/-- **Proposition 10.3(b), correspondence part:** nonemptiness, the book's upper condition,
and local compact boundedness follow from continuous, locally insatiable utility. -/
theorem proposition_10_3b_demand {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    (∀ θ, (HicksianCorrespondence u θ).Nonempty) ∧
      ConsumerDemand.SequentialUpper (HicksianCorrespondence u) ∧
      ConsumerDemand.LocalCompactBound (HicksianCorrespondence u) :=
  ⟨fun θ => proposition_10_2b hu θ.property.1 θ.property.2,
    hicksian_sequentialUpper hu
      (continuousOn_iff_continuous_domRestrict.mp (proposition_10_3b_value hu hl)),
    hicksian_localCompactBound u⟩

/-- The proof on pp. 236–237: strict quasiconcavity and global insatiability imply
local insatiability at every nonnegative bundle, including boundary bundles. -/
theorem strictlyQuasiconcave_locallyNonsatiated {u : (Fin k → ℝ) → ℝ}
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant k) u) (hg : GloballyInsatiable u) :
    LocallyNonsatiated (nonnegOrthant k) (utilityPref u) := by
  intro x hx ε hε
  obtain ⟨y, hy, hxy⟩ := hg x hx
  have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  have hc : Continuous (fun a : ℝ => euclidDist (a • x + (1 - a) • y) x) := by
    unfold euclidDist
    fun_prop
  have he := hc.continuousAt.eventually (eventually_lt_nhds
    (show euclidDist ((1 : ℝ) • x + (1 - 1) • y) x < ε by simpa [euclidDist] using hε))
  have hI : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a, ha, hd⟩ := (hI.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hz : a • x + (1 - a) • y ∈ nonnegOrthant k :=
    convex_nonnegOrthant k hx hy ha.1.le (sub_nonneg.mpr ha.2.le) (by ring)
  refine ⟨_, hz, hd.le, ?_⟩
  apply (representsOn_utilityPref _ u).strict_iff hz hx |>.mpr
  exact hq.2 x hx y hy hne a ha.1 ha.2 (u x) le_rfl hxy.le

/-- **Proposition 10.3(c):** under global insatiability and strict quasiconcavity,
the unique Hicksian selection is continuous on its entire economic domain. -/
theorem proposition_10_3c {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant k) u) (hg : GloballyInsatiable u)
    (s : ExpenditureDomain u → (Fin k → ℝ))
    (hs : ∀ θ, HicksianCorrespondence u θ = {s θ}) : Continuous s := by
  obtain ⟨_, hupper, hbound⟩ := proposition_10_3b_demand hu
    (strictlyQuasiconcave_locallyNonsatiated hq hg)
  have heq : HicksianCorrespondence u = fun θ => {s θ} := funext hs
  rw [heq] at hupper hbound
  exact ConsumerDemand.continuous_of_singleton_correspondence hupper hbound

/-- **Proposition 10.3(a), upper condition:** fixed-target Hicksian demand preserves
sequential limits without a local-insatiability assumption. -/
theorem proposition_10_3a_upper {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (v : ℝ) :
    ConsumerDemand.SequentialUpper
      (fun p : {p : Fin k → ℝ // StrictlyPositive p} => HicksianDemand u p.val v) := by
  intro p x p₀ x₀ hp hx hmem
  have hx0 : x₀ ∈ nonnegOrthant k := (exp_isClosed_nonnegOrthant k).mem_of_tendsto hx
    (Eventually.of_forall fun n => (hmem n).1.1)
  have hxu : Tendsto (fun n => u (x n)) atTop (𝓝 (u x₀)) :=
    (hu x₀ hx0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hx, Eventually.of_forall fun n => (hmem n).1.1⟩)
  have he : Continuous (fun p : {p : Fin k → ℝ // StrictlyPositive p} =>
      ExpenditureFunction u p.val v) :=
    continuousOn_iff_continuous_domRestrict.mp (proposition_10_3a_value u v)
  have hcost : Continuous
      (fun q : {p : Fin k → ℝ // StrictlyPositive p} × (Fin k → ℝ) => q.1.val ⬝ᵥ q.2) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply i).comp continuous_snd)
  have heq : p₀.val ⬝ᵥ x₀ = ExpenditureFunction u p₀.val v :=
    tendsto_nhds_unique (hcost.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
      ((he.continuousAt.tendsto.comp hp).congr fun n => expenditure_eq_of_mem (hmem n))
  refine ⟨⟨hx0, le_of_tendsto_of_tendsto tendsto_const_nhds hxu
    (Eventually.of_forall fun n => (hmem n).1.2)⟩, ?_⟩
  intro y hy
  rw [heq]
  exact supportFn_le (exp_bddBelow p₀.property v) hy

/-- **Proposition 10.3(a):** at an admissible fixed target, demand is nonempty,
sequentially upper semicontinuous and locally contained in a compact set. -/
theorem proposition_10_3a_demand {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {v : ℝ} (hv : AdmissibleTarget u v) :
    (∀ p : {p : Fin k → ℝ // StrictlyPositive p}, (HicksianDemand u p.val v).Nonempty) ∧
      ConsumerDemand.SequentialUpper
        (fun p : {p : Fin k → ℝ // StrictlyPositive p} => HicksianDemand u p.val v) ∧
      ConsumerDemand.LocalCompactBound
        (fun p : {p : Fin k → ℝ // StrictlyPositive p} => HicksianDemand u p.val v) := by
  refine ⟨fun p => proposition_10_2b hu p.property hv, proposition_10_3a_upper hu v, ?_⟩
  let f : {p : Fin k → ℝ // StrictlyPositive p} → ExpenditureDomain u :=
    fun p => ⟨(p.val, v), p.property, hv⟩
  have hf : Continuous f := by fun_prop
  intro p
  obtain ⟨K, hK, hb⟩ := hicksian_localCompactBound u (f p)
  exact ⟨K, hK, hf.continuousAt.tendsto.eventually hb⟩

end Kreps.ClassicDemandTheory.Expenditure
