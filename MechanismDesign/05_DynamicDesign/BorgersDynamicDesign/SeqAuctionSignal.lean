/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqAuction

/-!
# Several buyers with an independent additional signal

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.3 (pp. 224-227).

The model of `SignalModel` for each of several buyers: buyer `i` knows `τ_i`, later learns `ω_i`,
which is independent of `τ_i`, and has the valuation `v_i(τ_i, ω_i)`. The supports of the valuations
may depend on `τ_i`. This is needed for the handicap auction, see `SeqAuctionHandicap`.

* `SeqAuction.IsFeasibleSignal`: the mechanisms that are incentive compatible and individually
  rational if the additional signals are public.
* `SeqAuction.IsFeasibleSignal.revenue_le`: an upper bound for the revenue of all of them, and a
  sufficient condition for attaining it. The bound holds a fortiori if the signals are private,
  because a public signal removes deviations (`SignalModel.IsICPrivate.isICObs`).
-/

namespace Borgers.DynamicDesign

open MeasureTheory Function MWG.MechanismDesign

/-- **Incentive compatibility with a private signal**: no ex ante type gains by reporting `τ'` and
then using a reporting function `r` for the signal, provided that the expected utility exists. -/
def SignalModel.IsICPrivate (S : SignalModel) (K : SeqMechanism) : Prop :=
  ∀ τ ∈ S.anteSet, ∀ τ' ∈ S.anteSet, ∀ r : ℝ → ℝ, Measurable r →
    (∀ ω ∈ S.supp, r ω ∈ S.supp) →
    Integrable (fun ω => S.val τ ω * K.q τ' (r ω) - K.t τ' (r ω)) S.noise →
    ∫ ω, (S.val τ ω * K.q τ' (r ω) - K.t τ' (r ω)) ∂S.noise ≤ S.U K τ

/-- A mechanism that is incentive compatible with a private signal is so with a public one. -/
theorem SignalModel.IsICPrivate.isICObs {S : SignalModel} {K : SeqMechanism} {L : ℝ}
    (h : S.IsICPrivate K) (hK : S.IsAdmissible K) (hS : S.IsSmooth L) : S.IsICObs K :=
  fun τ hτ τ' hτ' => h τ hτ τ' hτ' id measurable_id (fun _ hω => hω)
    ((hK.integrable_mul hτ' (hS.int_val τ hτ)).sub (hK.pay τ' hτ'))

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The distribution of the ex ante types and the signals of all buyers. -/
noncomputable def signalLaw (S : ι → SignalModel) : Measure (ι → ℝ × ℝ) :=
  Measure.pi fun j => (S j).law

omit [LinearOrder ι] in
theorem isProbabilityMeasure_law_signal (S : SignalModel) : IsProbabilityMeasure S.law := by
  have := S.prob
  have := S.ante.isProbabilityMeasure
  unfold SignalModel.law
  infer_instance

omit [LinearOrder ι] in
theorem isProbabilityMeasure_signalLaw (S : ι → SignalModel) :
    IsProbabilityMeasure (signalLaw S) := by
  have := fun j => isProbabilityMeasure_law_signal (S j)
  unfold signalLaw
  infer_instance

/-- The possible profiles of ex ante types and signals. -/
def signalSet (S : ι → SignalModel) : Set (ι → ℝ × ℝ) :=
  {z | ∀ j, (z j).1 ∈ (S j).anteSet ∧ (z j).2 ∈ (S j).supp}

omit [LinearOrder ι] in
theorem ae_signalLaw_mem (S : ι → SignalModel) : ∀ᵐ z ∂signalLaw S, z ∈ signalSet S := by
  have := fun j => isProbabilityMeasure_law_signal (S j)
  exact ae_all_iff.2 fun j =>
    (measurePreserving_eval (fun j => (S j).law) j).quasiMeasurePreserving.ae (S j).law_ae

namespace SeqAuction

/-- The virtual valuations at a profile of ex ante types and signals. -/
noncomputable def signalVirtual (S : ι → SignalModel) (z : ι → ℝ × ℝ) (i : ι) : ℝ :=
  (S i).virt (z i).1 (z i).2

/-- The mechanism that buyer `i` faces if the others tell the truth. -/
noncomputable def signalInterim (A : SeqAuction ι) (S : ι → SignalModel) (i : ι) :
    SeqMechanism where
  q τ ω := ∫ z, A.q (update z i (τ, ω)) i ∂signalLaw S
  t τ ω := ∫ z, A.t (update z i (τ, ω)) i ∂signalLaw S

/-- **The mechanisms from which the seller can choose if the signals `ω_i` are public**: at most
one buyer gets the good, all expected values exist, and for every buyer `i` the mechanism that she
faces is incentive compatible and individually rational. -/
structure IsFeasibleSignal (A : SeqAuction ι) (S : ι → SignalModel) : Prop where
  alloc : ∀ z ∈ signalSet S, FeasAlloc (A.q z)
  meas : ∀ i, AEStronglyMeasurable (fun z => A.q z i) (signalLaw S)
  pay : ∀ i, Integrable (fun z => A.t z i) (signalLaw S)
  meas_interim : ∀ i, ∀ τ ∈ (S i).anteSet, ∀ ω ∈ (S i).supp,
    AEStronglyMeasurable (fun z => A.q (update z i (τ, ω)) i) (signalLaw S)
  pay_interim : ∀ i, ∀ τ ∈ (S i).anteSet, ∀ ω ∈ (S i).supp,
    Integrable (fun z => A.t (update z i (τ, ω)) i) (signalLaw S)
  interim : ∀ i, (S i).IsFeasibleObs (A.signalInterim S i)

/-- The seller's expected revenue `E[∑ t_i]`. -/
noncomputable def signalRevenue (A : SeqAuction ι) (S : ι → SignalModel) : ℝ :=
  ∫ z, ∑ i, A.t z i ∂signalLaw S

/-- The expected value of the largest positive virtual valuation. -/
noncomputable def signalMaxRevenue (S : ι → SignalModel) : ℝ :=
  ∫ z, ∑ i, topAlloc (signalVirtual S z) i * signalVirtual S z i ∂signalLaw S

variable {A : SeqAuction ι} {S : ι → SignalModel} {L : ι → ℝ}

omit [LinearOrder ι] in
theorem integrable_signalVirtual (hS : ∀ i, (S i).IsSmooth (L i)) (i : ι) :
    Integrable (fun z => signalVirtual S z i) (signalLaw S) := by
  have := fun j => isProbabilityMeasure_law_signal (S j)
  exact (measurePreserving_eval (fun j => (S j).law) i).integrable_comp_of_integrable
    (hS i).integrable_virt

omit [LinearOrder ι] in
theorem aemeasurable_signalVirtual (hS : ∀ i, (S i).IsSmooth (L i)) :
    AEMeasurable (signalVirtual S) (signalLaw S) :=
  AEMeasurable.of_eval fun i => (integrable_signalVirtual hS i).aestronglyMeasurable.aemeasurable

/-- The expected payment of buyer `i` is the expected value of `ψ_i q_i` minus the utility of her
lowest ex ante type. -/
theorem IsFeasibleSignal.payment (hA : A.IsFeasibleSignal S) (hS : ∀ i, (S i).IsSmooth (L i))
    (i : ι) : Integrable (fun z => A.q z i * signalVirtual S z i) (signalLaw S) ∧
      ∫ z, A.t z i ∂signalLaw S = (∫ z, A.q z i * signalVirtual S z i ∂signalLaw S) -
        (S i).U (A.signalInterim S i) (S i).ante.lo := by
  have hp := fun j => isProbabilityMeasure_law_signal (S j)
  have := (S i).prob
  have := (S i).ante.isProbabilityMeasure
  have hF := hA.interim i
  have hi : Integrable (fun z => A.q z i * signalVirtual S z i) (signalLaw S) := by
    refine (integrable_signalVirtual hS i).bdd_mul (c := 1) (hA.meas i) ?_
    filter_upwards [ae_signalLaw_mem S] with z hz
    have := unit_of_feas (hA.alloc z hz) i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  obtain ⟨it, e1⟩ := integral_update_pi (fun j => (S j).law) i (hA.pay i)
  have e2 := (integral_update_pi (fun j => (S j).law) i hi).2
  have e3 : ∀ x : ℝ × ℝ, ∫ z, A.q (update z i x) i * signalVirtual S (update z i x) i ∂signalLaw S =
      ((S i).virt x.1 x.2 - 0) * (A.signalInterim S i).q x.1 x.2 := fun x => by
    have : ∀ z, signalVirtual S (update z i x) i = (S i).virt x.1 x.2 := fun z => by
      simp only [signalVirtual, update_self]
    simp only [this]
    rw [sub_zero, mul_comm]
    exact integral_mul_const _ _
  have e4 : ∫ z, A.t z i ∂signalLaw S = (S i).profit (A.signalInterim S i) 0 := by
    refine e1.symm.trans ((integral_prod (μ := (S i).ante.measure) (ν := (S i).noise) _
      it).trans ?_)
    rw [(S i).ante.integral_eq]
    unfold SignalModel.profit
    simp only [zero_mul, sub_zero]
    rfl
  obtain ⟨-, e5⟩ := hF.ic.profit_eq hF.adm (hS i) hF.meas 0
  refine ⟨hi, ?_⟩
  rw [e4, e5]
  congr 1
  exact (integral_congr_ae (Filter.Eventually.of_forall e3)).symm.trans e2

/-- **The largest revenue with additional signals.** Every mechanism that is feasible if the signals
are public has at most the expected revenue `signalMaxRevenue S`. It has this revenue if the lowest
ex ante types get the expected utility zero and the good goes, with probability one, to a buyer
with the largest virtual valuation, if it is positive. -/
theorem IsFeasibleSignal.revenue_le (hA : A.IsFeasibleSignal S)
    (hS : ∀ i, (S i).IsSmooth (L i)) : A.signalRevenue S ≤ signalMaxRevenue S ∧
      ((∀ i, (S i).U (A.signalInterim S i) (S i).ante.lo = 0) →
        (∀ᵐ z ∂signalLaw S, PointwiseOptAlloc (signalVirtual S z) (A.q z)) →
          A.signalRevenue S = signalMaxRevenue S) := by
  have h := hA.payment hS
  have e : A.signalRevenue S = (∫ z, ∑ i, A.q z i * signalVirtual S z i ∂signalLaw S) -
      ∑ i, (S i).U (A.signalInterim S i) (S i).ante.lo := by
    rw [signalRevenue, integral_finsetSum _ fun i _ => hA.pay i,
      integral_finsetSum _ fun i _ => (h i).1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).2
  have i1 : Integrable (fun z => ∑ i, A.q z i * signalVirtual S z i) (signalLaw S) :=
    integrable_finsetSum _ fun i _ => (h i).1
  have i2 : Integrable (fun z => ∑ i, topAlloc (signalVirtual S z) i * signalVirtual S z i)
      (signalLaw S) := by
    refine integrable_finsetSum _ fun i _ => (integrable_signalVirtual hS i).bdd_mul (c := 1)
      ((topAlloc_isRule.meas i).comp_aemeasurable
        (aemeasurable_signalVirtual hS)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have := unit_of_feas (topAlloc_optimal (signalVirtual S z)).1 i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  constructor
  · have h1 : ∫ z, ∑ i, A.q z i * signalVirtual S z i ∂signalLaw S ≤ signalMaxRevenue S := by
      refine integral_mono_ae i1 i2 ?_
      filter_upwards [ae_signalLaw_mem S] with z hz
      exact (topAlloc_optimal _).2 _ (hA.alloc z hz)
    have h2 : 0 ≤ ∑ i, (S i).U (A.signalInterim S i) (S i).ante.lo :=
      Finset.sum_nonneg fun i _ => (hA.interim i).ir _ ⟨le_rfl, (S i).ante.lo_lt_hi.le⟩
    linarith
  · intro hU hopt
    rw [e, Finset.sum_eq_zero fun i _ => hU i, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [hopt, ae_signalLaw_mem S] with z hz hz'
    exact le_antisymm ((topAlloc_optimal _).2 _ (hA.alloc z hz'))
      (hz.2 _ (topAlloc_optimal _).1)

end SeqAuction

end Borgers.DynamicDesign
