/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqVirtual

/-!
# A buyer who learns an additional signal

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (pp. 218-224).

The buyer knows the ex ante type `τ` when she contracts. Later a signal `ω` is drawn, independently
of `τ`, and her valuation is `v(τ, ω)`. In Section 11.2.2 the signal is `γ = F(θ|τ)`, uniform on
`[0, 1]`, and `v(τ, γ) = F⁻¹(γ|τ)`; see the module `InformationQuantile`. In the handicap auction
(p. 227) `v(τ, ω) = a(τ) + ω`; see `SeqAuctionHandicap`. Here the signal is
publicly observable, so that only `τ` has to be elicited, for both.

* `SignalModel`, `SignalModel.IsSmooth`: the model and the smoothness that is needed, stated for
  averages over the signal.
* `SignalModel.IsICObs`: "incentive compatible with observable `γ`" (p. 221).
* `SignalModel.IsICObs.U_eq`: the integral form of the envelope theorem behind Proposition 11.9.
* `SignalModel.IsICObs.profit_eq`: the seller's profit is the expected virtual surplus minus the
  utility of the lowest ex ante type, (11.18)-(11.19).
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-- **A buyer with an additional signal** (Börgers, pp. 219-221). The ex ante type `τ` has the
distribution `ante`; the additional signal `ω` has the distribution `noise`, whatever `τ` is, and
takes values in `supp`; the valuation is `val τ ω`, with the derivative `slope τ ω` in `τ`. -/
structure SignalModel where
  ante : MWG.MechanismDesign.TypeDensity
  noise : Measure ℝ
  prob : IsProbabilityMeasure noise
  supp : Set ℝ
  supp_ae : ∀ᵐ ω ∂noise, ω ∈ supp
  val : ℝ → ℝ → ℝ
  slope : ℝ → ℝ → ℝ

namespace SignalModel

variable (S : SignalModel)

/-- The set of ex ante types. -/
abbrev anteSet : Set ℝ := Set.Icc S.ante.lo S.ante.hi

/-- The joint distribution of the ex ante type and the signal, which are independent. -/
noncomputable def law : Measure (ℝ × ℝ) := S.ante.measure.prod S.noise

/-- **Smoothness in the ex ante type.** The valuation and its derivative `slope` are integrable and
measurable, `E|v(τ, ω) - v(τ', ω)| ≤ L |τ - τ'|`, `E|slope| ≤ L`, and `E[v(τ, ω) p(ω)]` can be
differentiated under the integral for every weight `p` with `|p| ≤ 1`. -/
structure IsSmooth (S : SignalModel) (L : ℝ) : Prop where
  int_val : ∀ τ ∈ S.anteSet, Integrable (S.val τ) S.noise
  lip : ∀ τ ∈ S.anteSet, ∀ τ' ∈ S.anteSet, ∫ ω, |S.val τ ω - S.val τ' ω| ∂S.noise ≤ L * |τ - τ'|
  int_slope : ∀ τ ∈ S.anteSet, Integrable (S.slope τ) S.noise
  bound_slope : ∀ τ ∈ S.anteSet, ∫ ω, |S.slope τ ω| ∂S.noise ≤ L
  deriv : ∀ τ ∈ Set.Ioo S.ante.lo S.ante.hi, ∀ p : ℝ → ℝ, AEStronglyMeasurable p S.noise →
    (∀ᵐ ω ∂S.noise, |p ω| ≤ 1) →
    HasDerivAt (fun s => ∫ ω, S.val s ω * p ω ∂S.noise) (∫ ω, S.slope τ ω * p ω ∂S.noise) τ
  meas_val : AEStronglyMeasurable (fun z : ℝ × ℝ => S.val z.1 z.2) S.law
  meas_slope : AEStronglyMeasurable (fun z : ℝ × ℝ => S.slope z.1 z.2) S.law

/-- The virtual valuation `v(τ, ω) - (1 - G(τ))/g(τ) · ∂v(τ, ω)/∂τ`; compare (11.17), p. 221. -/
noncomputable def virt (τ ω : ℝ) : ℝ :=
  S.val τ ω - (1 - S.ante.cdf τ) / S.ante.dens τ * S.slope τ ω

variable (K : SeqMechanism)

/-- The expected utility of the ex ante type `τ` who reports `τ'` when the signal is public
(Börgers, p. 221). The second argument of the mechanism is the signal. -/
noncomputable def Uhat (τ' τ : ℝ) : ℝ := ∫ ω, (S.val τ ω * K.q τ' ω - K.t τ' ω) ∂S.noise

/-- The expected utility of the ex ante type `τ` from telling the truth (Börgers, p. 221). -/
noncomputable def U (τ : ℝ) : ℝ := S.Uhat K τ τ

/-- The mechanism assigns probabilities, and the expectations over the signal exist: the allocation
is measurable and the payment integrable in the signal, after every report. -/
structure IsAdmissible (S : SignalModel) (K : SeqMechanism) : Prop where
  unit : ∀ τ ∈ S.anteSet, ∀ ω ∈ S.supp, K.q τ ω ∈ Set.Icc (0 : ℝ) 1
  meas : ∀ τ ∈ S.anteSet, AEStronglyMeasurable (K.q τ) S.noise
  pay : ∀ τ ∈ S.anteSet, Integrable (K.t τ) S.noise

/-- **Incentive compatibility with observable signal** (Börgers, p. 221): no ex ante type gains by
reporting another one, if the signal is public. -/
def IsICObs : Prop := ∀ τ ∈ S.anteSet, ∀ τ' ∈ S.anteSet, S.Uhat K τ' τ ≤ S.U K τ

/-- Individual rationality for every ex ante type. -/
def IsIRObs : Prop := ∀ τ ∈ S.anteSet, 0 ≤ S.U K τ

/-- The mechanisms from which the seller can choose if the signal is public. -/
structure IsFeasibleObs (S : SignalModel) (K : SeqMechanism) : Prop where
  adm : S.IsAdmissible K
  meas : AEStronglyMeasurable (fun z : ℝ × ℝ => K.q z.1 z.2) S.law
  ic : S.IsICObs K
  ir : S.IsIRObs K

/-- The seller's expected profit if giving up the good costs her `c`. -/
noncomputable def profit (c : ℝ) : ℝ :=
  ∫ τ in S.ante.lo..S.ante.hi, (∫ ω, (K.t τ ω - c * K.q τ ω) ∂S.noise) * S.ante.dens τ

/-- The mechanism maximises expected profit among all mechanisms that are feasible with a public
signal. -/
def IsProfitMaxObs (c : ℝ) : Prop :=
  S.IsFeasibleObs K ∧ ∀ K' : SeqMechanism, S.IsFeasibleObs K' → S.profit K' c ≤ S.profit K c

variable {S K} {L : ℝ}

theorem ante_ae : ∀ᵐ τ ∂S.ante.measure, τ ∈ S.anteSet := mem_ae_iff.2 S.ante.measure_compl_Icc

theorem IsAdmissible.abs_q_le (h : S.IsAdmissible K) {τ : ℝ} (hτ : τ ∈ S.anteSet) :
    ∀ᵐ ω ∂S.noise, |K.q τ ω| ≤ 1 := by
  filter_upwards [S.supp_ae] with ω hω
  rw [abs_of_nonneg (h.unit τ hτ ω hω).1]
  exact (h.unit τ hτ ω hω).2

theorem IsAdmissible.integrable_mul (h : S.IsAdmissible K) {τ : ℝ} (hτ : τ ∈ S.anteSet)
    {f : ℝ → ℝ} (hf : Integrable f S.noise) : Integrable (fun ω => f ω * K.q τ ω) S.noise :=
  hf.mul_bdd (c := 1) (h.meas τ hτ) (h.abs_q_le hτ)

theorem IsAdmissible.integrable_q (h : S.IsAdmissible K) {τ : ℝ} (hτ : τ ∈ S.anteSet) :
    Integrable (K.q τ) S.noise := by
  have := S.prob
  simpa using h.integrable_mul hτ (integrable_const (1 : ℝ))

theorem IsAdmissible.Uhat_eq (h : S.IsAdmissible K) (hS : S.IsSmooth L) {τ τ' : ℝ}
    (hτ : τ ∈ S.anteSet) (hτ' : τ' ∈ S.anteSet) :
    S.Uhat K τ' τ = (∫ ω, S.val τ ω * K.q τ' ω ∂S.noise) - ∫ ω, K.t τ' ω ∂S.noise :=
  integral_sub (h.integrable_mul hτ' (hS.int_val τ hτ)) (h.pay τ' hτ')

/-- Differences of expected utilities after the same report are at most `L |τ - τ'|`. -/
theorem IsAdmissible.abs_Uhat_sub_le (h : S.IsAdmissible K) (hS : S.IsSmooth L) {τ τ' s : ℝ}
    (hτ : τ ∈ S.anteSet) (hτ' : τ' ∈ S.anteSet) (hs : s ∈ S.anteSet) :
    |S.Uhat K s τ - S.Uhat K s τ'| ≤ L * |τ - τ'| := by
  have i1 := h.integrable_mul hs (hS.int_val τ hτ)
  have i2 := h.integrable_mul hs (hS.int_val τ' hτ')
  have e : S.Uhat K s τ - S.Uhat K s τ' =
      ∫ ω, (S.val τ ω * K.q s ω - S.val τ' ω * K.q s ω) ∂S.noise := by
    rw [h.Uhat_eq hS hτ hs, h.Uhat_eq hS hτ' hs, integral_sub i1 i2]
    ring
  rw [e]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ (hS.lip τ hτ τ' hτ'))
  refine integral_mono_ae (i1.sub i2).abs ((hS.int_val τ hτ).sub (hS.int_val τ' hτ')).abs ?_
  filter_upwards [h.abs_q_le hs] with ω hω
  change |S.val τ ω * K.q s ω - S.val τ' ω * K.q s ω| ≤ |S.val τ ω - S.val τ' ω|
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hω

/-- `U` is Lipschitz with the constant `L`. -/
theorem IsICObs.abs_U_sub_le (hic : S.IsICObs K) (h : S.IsAdmissible K) (hS : S.IsSmooth L)
    {τ τ' : ℝ} (hτ : τ ∈ S.anteSet) (hτ' : τ' ∈ S.anteSet) :
    |S.U K τ - S.U K τ'| ≤ L * |τ - τ'| := by
  have h1 := hic τ hτ τ' hτ'
  have h2 := hic τ' hτ' τ hτ
  have h3 := abs_le.1 (h.abs_Uhat_sub_le hS hτ hτ' hτ)
  have h4 := abs_le.1 (h.abs_Uhat_sub_le hS hτ hτ' hτ')
  unfold U at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith [h3.2, h4.1]

/-- **The envelope formula at a point of differentiability.** -/
theorem IsICObs.deriv_U (hic : S.IsICObs K) (h : S.IsAdmissible K) (hS : S.IsSmooth L) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo S.ante.lo S.ante.hi) (hd : DifferentiableAt ℝ (S.U K) τ) :
    deriv (S.U K) τ = ∫ ω, S.slope τ ω * K.q τ ω ∂S.noise := by
  have hτ' := Set.Ioo_subset_Icc_self hτ
  have h1 := (hS.deriv τ hτ (K.q τ) (h.meas τ hτ') (h.abs_q_le hτ')).sub_const
    (∫ ω, K.t τ ω ∂S.noise)
  have h2 : HasDerivAt (fun s => S.Uhat K τ s) (∫ ω, S.slope τ ω * K.q τ ω ∂S.noise) τ := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with s hs
    exact h.Uhat_eq hS hs hτ'
  have h3 := hd.hasDerivAt.sub h2
  have hmin : IsLocalMin (S.U K - fun s => S.Uhat K τ s) τ := by
    filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with s hs
    change S.U K τ - S.Uhat K τ τ ≤ S.U K s - S.Uhat K τ s
    have := hic s hs τ hτ'
    unfold U at this ⊢
    linarith
  exact sub_eq_zero.1 (hmin.hasDerivAt_eq_zero h3)

/-- **Proposition 11.9 for a general signal** (Börgers, pp. 221-222): the marginal utility is
integrable and `U(τ) = U(τ̲) + ∫_{τ̲}^{τ} E[∂v(s, ω)/∂τ q(s, ω)] ds`. -/
theorem IsICObs.U_eq (hic : S.IsICObs K) (h : S.IsAdmissible K) (hS : S.IsSmooth L) :
    IntervalIntegrable (fun s => ∫ ω, S.slope s ω * K.q s ω ∂S.noise) volume S.ante.lo S.ante.hi ∧
      ∀ τ ∈ S.anteSet, S.U K τ = S.U K S.ante.lo +
        ∫ s in S.ante.lo..τ, ∫ ω, S.slope s ω * K.q s ω ∂S.noise := by
  obtain ⟨-, h1, h2⟩ := envelope_lipschitz_ftc S.ante.lo_lt_hi.le
    (fun x hx y hy => hic.abs_U_sub_le h hS hx hy) fun x hx hd => hic.deriv_U h hS hx hd
  refine ⟨h1, fun τ hτ => ?_⟩
  rw [h2 _ ⟨le_rfl, S.ante.lo_lt_hi.le⟩ τ hτ]
  ring

/-- Integrability with respect to the distribution of the ex ante type. -/
theorem integrable_ante_iff (D : MWG.MechanismDesign.TypeDensity) (f : ℝ → ℝ) :
    Integrable f D.measure ↔ IntervalIntegrable (fun τ => f τ * D.dens τ) volume D.lo D.hi := by
  rw [MWG.MechanismDesign.TypeDensity.measure,
    integrable_withDensity_iff_integrable_smul D.measurable_dens.real_toNNReal,
    intervalIntegrable_iff_integrableOn_Icc_of_le D.lo_lt_hi.le]
  have e : (fun x => (D.dens x).toNNReal • f x) = (Set.Icc D.lo D.hi).indicator
      fun τ => f τ * D.dens τ := by
    funext x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (D.dens_nonneg x), smul_eq_mul, mul_comm]
    by_cases hx : x ∈ Set.Icc D.lo D.hi
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, D.dens_eq_zero x hx, mul_zero]
  rw [e, integrable_indicator_iff measurableSet_Icc]

theorem hazard_nonneg {τ : ℝ} (hτ : τ ∈ S.anteSet) :
    0 ≤ (1 - S.ante.cdf τ) / S.ante.dens τ := by
  have := S.ante.isProbabilityMeasure
  refine div_nonneg ?_ (S.ante.dens_nonneg τ)
  rw [← S.ante.measureReal_Ici hτ]
  exact measureReal_nonneg

theorem aestronglyMeasurable_hazard : AEStronglyMeasurable
    (fun z : ℝ × ℝ => (1 - S.ante.cdf z.1) / S.ante.dens z.1) S.law := by
  have h1 : Continuous S.ante.cdf := intervalIntegral.continuous_primitive
    (fun a b => S.ante.integrable_dens.intervalIntegrable) _
  exact (((h1.measurable.const_sub 1).div S.ante.measurable_dens).comp
    measurable_fst).aestronglyMeasurable

/-- The valuation is integrable for the joint distribution. -/
theorem IsSmooth.integrable_val (hS : S.IsSmooth L) :
    Integrable (fun z : ℝ × ℝ => S.val z.1 z.2) S.law := by
  have := S.prob
  have := S.ante.isProbabilityMeasure
  have hL : 0 ≤ L := (integral_nonneg fun _ => abs_nonneg _).trans
    (hS.bound_slope _ ⟨le_rfl, S.ante.lo_lt_hi.le⟩)
  refine (integrable_prod_iff hS.meas_val).2 ⟨?_, ?_⟩
  · filter_upwards [S.ante_ae] with τ hτ
    exact hS.int_val τ hτ
  · refine Integrable.of_bound hS.meas_val.norm.integral_prod_right'
      ((∫ ω, |S.val S.ante.lo ω| ∂S.noise) + L * (S.ante.hi - S.ante.lo)) ?_
    filter_upwards [S.ante_ae] with τ hτ
    have hlo : S.ante.lo ∈ S.anteSet := ⟨le_rfl, S.ante.lo_lt_hi.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h1 := hS.lip τ hτ _ hlo
    rw [abs_of_nonneg (sub_nonneg.2 hτ.1)] at h1
    have h2 : ∫ ω, ‖S.val τ ω‖ ∂S.noise ≤
        ∫ ω, (|S.val S.ante.lo ω| + |S.val τ ω - S.val S.ante.lo ω|) ∂S.noise := by
      refine integral_mono (hS.int_val τ hτ).norm ((hS.int_val _ hlo).abs.add
        ((hS.int_val τ hτ).sub (hS.int_val _ hlo)).abs) fun ω => ?_
      change |S.val τ ω| ≤ |S.val S.ante.lo ω| + |S.val τ ω - S.val S.ante.lo ω|
      have := abs_add_le (S.val S.ante.lo ω) (S.val τ ω - S.val S.ante.lo ω)
      rwa [add_sub_cancel] at this
    have e0 : ∫ ω, (|S.val S.ante.lo ω| + |S.val τ ω - S.val S.ante.lo ω|) ∂S.noise =
        (∫ ω, |S.val S.ante.lo ω| ∂S.noise) + ∫ ω, |S.val τ ω - S.val S.ante.lo ω| ∂S.noise :=
      integral_add (hS.int_val _ hlo).abs ((hS.int_val τ hτ).sub (hS.int_val _ hlo)).abs
    rw [e0] at h2
    have h3 : L * (τ - S.ante.lo) ≤ L * (S.ante.hi - S.ante.lo) :=
      mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hL
    linarith

/-- Null sets for the distribution of the ex ante type are Lebesgue null sets of types. -/
theorem volume_ac_ante (D : MWG.MechanismDesign.TypeDensity) :
    volume.restrict (Set.Icc D.lo D.hi) ≪ D.measure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.restrict_apply hs]
  by_contra hne
  rw [D.measure_eq_ofReal hs, ENNReal.ofReal_eq_zero] at h0
  have h1 : ∫ x in s ∩ Set.Icc D.lo D.hi, D.dens x ≤ 0 :=
    (setIntegral_mono_set D.integrable_dens.integrableOn
      (Filter.Eventually.of_forall D.dens_nonneg)
      (Filter.Eventually.of_forall Set.inter_subset_left)).trans h0
  refine absurd h1 (not_le.2 ?_)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall D.dens_nonneg) D.integrable_dens.integrableOn]
  refine (pos_iff_ne_zero.2 hne).trans_le (measure_mono fun x hx => ⟨?_, hx⟩)
  exact (D.dens_pos x hx.2).ne'

/-- The rent term of the virtual valuation is integrable for the joint distribution. -/
theorem IsSmooth.integrable_hazard_slope (hS : S.IsSmooth L) : Integrable
    (fun z : ℝ × ℝ => (1 - S.ante.cdf z.1) / S.ante.dens z.1 * S.slope z.1 z.2) S.law := by
  have := S.prob
  have := S.ante.isProbabilityMeasure
  have hm := (aestronglyMeasurable_hazard (S := S)).mul hS.meas_slope
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [S.ante_ae] with τ hτ
    exact (hS.int_slope τ hτ).const_mul ((1 - S.ante.cdf τ) / S.ante.dens τ)
  · have hm2 := hm.norm.integral_prod_right'
    rw [integrable_ante_iff]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le S.ante.lo_lt_hi.le]
    have hac := volume_ac_ante S.ante
    refine Integrable.of_bound ((hm2.mono_ac hac).mul
      S.ante.measurable_dens.aestronglyMeasurable) L ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have h1 : ∀ ω, ‖(1 - S.ante.cdf τ) / S.ante.dens τ * S.slope τ ω‖ =
        (1 - S.ante.cdf τ) / S.ante.dens τ * |S.slope τ ω| := fun ω => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (S.hazard_nonneg hτ)]
    change ‖(∫ ω, ‖(1 - S.ante.cdf τ) / S.ante.dens τ * S.slope τ ω‖ ∂S.noise) *
      S.ante.dens τ‖ ≤ L
    simp only [h1]
    have hd := S.ante.dens_pos τ hτ
    have hr := S.ante.measureReal_Ici hτ
    have h2 : 1 - S.ante.cdf τ ≤ 1 := by rw [← hr]; exact measureReal_le_one
    have h3 : 0 ≤ 1 - S.ante.cdf τ := by rw [← hr]; exact measureReal_nonneg
    have h4 : 0 ≤ ∫ ω, |S.slope τ ω| ∂S.noise := integral_nonneg fun _ => abs_nonneg _
    rw [integral_const_mul]
    have e : (1 - S.ante.cdf τ) / S.ante.dens τ * (∫ ω, |S.slope τ ω| ∂S.noise) * S.ante.dens τ =
        (1 - S.ante.cdf τ) * ∫ ω, |S.slope τ ω| ∂S.noise := by field_simp
    rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 h4)]
    exact (mul_le_of_le_one_left h4 h2).trans (hS.bound_slope τ hτ)

theorem IsSmooth.integrable_virt (hS : S.IsSmooth L) :
    Integrable (fun z : ℝ × ℝ => S.virt z.1 z.2) S.law :=
  hS.integrable_val.sub hS.integrable_hazard_slope

theorem law_ae : ∀ᵐ z ∂S.law, z.1 ∈ S.anteSet ∧ z.2 ∈ S.supp := by
  have := S.prob
  have := S.ante.isProbabilityMeasure
  exact (Measure.quasiMeasurePreserving_fst.ae S.ante_ae).and
    (Measure.quasiMeasurePreserving_snd.ae S.supp_ae)

theorem IsAdmissible.abs_q_law (h : S.IsAdmissible K) :
    ∀ᵐ z ∂S.law, ‖K.q z.1 z.2‖ ≤ 1 := by
  filter_upwards [S.law_ae] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (h.unit _ hz.1 _ hz.2).1]
  exact (h.unit _ hz.1 _ hz.2).2

/-- **Equations (11.18) and (11.19) for a general signal** (Börgers, p. 222): the seller's profit is
the expected virtual surplus minus the utility of the lowest ex ante type. -/
theorem IsICObs.profit_eq (hic : S.IsICObs K) (h : S.IsAdmissible K) (hS : S.IsSmooth L)
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => K.q z.1 z.2) S.law) (c : ℝ) :
    Integrable (fun z : ℝ × ℝ => (S.virt z.1 z.2 - c) * K.q z.1 z.2) S.law ∧
    S.profit K c = (∫ z, (S.virt z.1 z.2 - c) * K.q z.1 z.2 ∂S.law) - S.U K S.ante.lo := by
  have := S.prob
  have := S.ante.isProbabilityMeasure
  have : IsProbabilityMeasure S.law := by unfold law; infer_instance
  have i1 : Integrable (fun z : ℝ × ℝ => (S.val z.1 z.2 - c) * K.q z.1 z.2) S.law :=
    (hS.integrable_val.sub (integrable_const c)).mul_bdd (c := 1) hm h.abs_q_law
  have i2 : Integrable (fun z : ℝ × ℝ => (1 - S.ante.cdf z.1) / S.ante.dens z.1 *
      S.slope z.1 z.2 * K.q z.1 z.2) S.law :=
    hS.integrable_hazard_slope.mul_bdd (c := 1) hm h.abs_q_law
  have e : (fun z : ℝ × ℝ => (S.virt z.1 z.2 - c) * K.q z.1 z.2) = fun z =>
      (S.val z.1 z.2 - c) * K.q z.1 z.2 - (1 - S.ante.cdf z.1) / S.ante.dens z.1 *
        S.slope z.1 z.2 * K.q z.1 z.2 := by
    funext z
    unfold virt
    ring
  refine ⟨by rw [e]; exact i1.sub i2, ?_⟩
  obtain ⟨hw, hU⟩ := hic.U_eq h hS
  set w : ℝ → ℝ := fun s => ∫ ω, S.slope s ω * K.q s ω ∂S.noise with hw0
  -- the average rent
  have hrent : IntervalIntegrable (fun τ => S.U K τ * S.ante.dens τ) volume S.ante.lo S.ante.hi ∧
      ∫ τ in S.ante.lo..S.ante.hi, S.U K τ * S.ante.dens τ =
        S.U K S.ante.lo + ∫ s in S.ante.lo..S.ante.hi, w s * (1 - S.ante.cdf s) := by
    have hc : ContinuousOn (fun τ => ∫ s in S.ante.lo..τ, w s)
        (Set.uIcc S.ante.lo S.ante.hi) :=
      intervalIntegral.continuousOn_primitive_interval' hw Set.left_mem_uIcc
    have j1 := S.ante.intervalIntegrable_dens.const_mul (S.U K S.ante.lo)
    have j2 := S.ante.intervalIntegrable_dens.continuousOn_mul hc
    have e1 : Set.EqOn (fun τ => S.U K S.ante.lo * S.ante.dens τ +
        (∫ s in S.ante.lo..τ, w s) * S.ante.dens τ) (fun τ => S.U K τ * S.ante.dens τ)
        (Set.uIcc S.ante.lo S.ante.hi) := fun τ hτ => by
      rw [Set.uIcc_of_le S.ante.lo_lt_hi.le] at hτ
      change _ = S.U K τ * _
      rw [hU τ hτ]
      ring
    refine ⟨(j1.add j2).congr fun τ hτ => e1 (Set.uIoc_subset_uIcc hτ), ?_⟩
    rw [← intervalIntegral.integral_congr e1, intervalIntegral.integral_add j1 j2,
      S.ante.integral_integral_eq hw, intervalIntegral.integral_const_mul,
      S.ante.integral_dens, mul_one]
  have e2 : S.profit K c = ∫ τ in S.ante.lo..S.ante.hi,
      ((∫ ω, (S.val τ ω - c) * K.q τ ω ∂S.noise) * S.ante.dens τ -
        S.U K τ * S.ante.dens τ) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le S.ante.lo_lt_hi.le] at hτ
    have k1 := h.integrable_mul hτ ((hS.int_val τ hτ).sub (integrable_const c))
    have k2 := (h.pay τ hτ).sub ((h.integrable_q hτ).const_mul c)
    have k3 : S.U K τ = (∫ ω, (S.val τ ω - c) * K.q τ ω ∂S.noise) -
        ∫ ω, (K.t τ ω - c * K.q τ ω) ∂S.noise := by
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
        (integral_sub k1 k2)
      change S.val τ ω * K.q τ ω - K.t τ ω =
        (S.val τ ω - c) * K.q τ ω - (K.t τ ω - c * K.q τ ω)
      ring
    rw [k3]
    ring
  have i3 : IntervalIntegrable (fun τ => (∫ ω, (S.val τ ω - c) * K.q τ ω ∂S.noise) *
      S.ante.dens τ) volume S.ante.lo S.ante.hi :=
    (integrable_ante_iff S.ante _).1 i1.integral_prod_left
  have e3 : ∫ z, (1 - S.ante.cdf z.1) / S.ante.dens z.1 * S.slope z.1 z.2 * K.q z.1 z.2 ∂S.law =
      ∫ s in S.ante.lo..S.ante.hi, w s * (1 - S.ante.cdf s) := by
    unfold law at i2 ⊢
    rw [integral_prod _ i2, S.ante.integral_eq]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le S.ante.lo_lt_hi.le] at hτ
    have hd := (S.ante.dens_pos τ hτ).ne'
    simp only [mul_assoc, integral_const_mul, hw0]
    field_simp
  rw [e2, intervalIntegral.integral_sub i3 hrent.1, hrent.2, e, integral_sub i1 i2, e3]
  have e4 : ∫ z, (S.val z.1 z.2 - c) * K.q z.1 z.2 ∂S.law = ∫ τ in S.ante.lo..S.ante.hi,
      (∫ ω, (S.val τ ω - c) * K.q τ ω ∂S.noise) * S.ante.dens τ := by
    unfold law at i1 ⊢
    rw [integral_prod _ i1, S.ante.integral_eq]
  rw [e4]
  ring

variable (S) in
/-- `E[max(ψ - c, 0)]`, an upper bound for the profit. -/
noncomputable def maxProfit (c : ℝ) : ℝ := ∫ z, max (S.virt z.1 z.2 - c) 0 ∂S.law

/-- No mechanism that is feasible with a public signal earns more than `E[max(ψ - c, 0)]`. This
value is reached if `U(τ̲) = 0` and the good is sold iff `ψ > c`, up to ties and probability
zero. -/
theorem IsFeasibleObs.profit_le (h : S.IsFeasibleObs K) (hS : S.IsSmooth L) (c : ℝ) :
    S.profit K c ≤ S.maxProfit c ∧ (S.U K S.ante.lo = 0 →
      (∀ᵐ z ∂S.law, (c < S.virt z.1 z.2 → K.q z.1 z.2 = 1) ∧
        (S.virt z.1 z.2 < c → K.q z.1 z.2 = 0)) → S.profit K c = S.maxProfit c) := by
  have := S.prob
  have := S.ante.isProbabilityMeasure
  have : IsProbabilityMeasure S.law := by unfold law; infer_instance
  obtain ⟨i1, e1⟩ := h.ic.profit_eq h.adm hS h.meas c
  have i2 : Integrable (fun z : ℝ × ℝ => max (S.virt z.1 z.2 - c) 0) S.law :=
    (hS.integrable_virt.sub (integrable_const c)).pos_part
  have hU := h.ir _ ⟨le_rfl, S.ante.lo_lt_hi.le⟩
  refine ⟨?_, fun h0 hp => ?_⟩
  · have : ∫ z, (S.virt z.1 z.2 - c) * K.q z.1 z.2 ∂S.law ≤ S.maxProfit c := by
      refine integral_mono_ae i1 i2 ?_
      filter_upwards [S.law_ae] with z hz
      have hq := h.adm.unit _ hz.1 _ hz.2
      change (S.virt z.1 z.2 - c) * K.q z.1 z.2 ≤ max (S.virt z.1 z.2 - c) 0
      rcases le_total (S.virt z.1 z.2 - c) 0 with h' | h'
      · rw [max_eq_right h']
        nlinarith [hq.1]
      · rw [max_eq_left h']
        nlinarith [hq.2]
    linarith
  · rw [e1, h0, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [hp] with z hz
    rcases lt_trichotomy (S.virt z.1 z.2) c with h' | h' | h'
    · rw [hz.2 h', max_eq_right (by linarith), mul_zero]
    · simp [h']
    · rw [hz.1 h', max_eq_left (by linarith), mul_one]

/-! ### Rules that are increasing in the ex ante type -/

/-- `E[(v(τ', ω) - v(τ, ω)) p(ω)]` is the integral of `E[∂v/∂τ p(ω)]` over the types between. -/
theorem IsSmooth.integral_slope (hS : S.IsSmooth L) {p : ℝ → ℝ}
    (hp : AEStronglyMeasurable p S.noise) (hp1 : ∀ᵐ ω ∂S.noise, |p ω| ≤ 1) :
    IntervalIntegrable (fun s => ∫ ω, S.slope s ω * p ω ∂S.noise) volume S.ante.lo S.ante.hi ∧
      ∀ τ ∈ S.anteSet, ∀ τ' ∈ S.anteSet, ∫ s in τ..τ', ∫ ω, S.slope s ω * p ω ∂S.noise =
        (∫ ω, S.val τ' ω * p ω ∂S.noise) - ∫ ω, S.val τ ω * p ω ∂S.noise := by
  have hi : ∀ τ ∈ S.anteSet, Integrable (fun ω => S.val τ ω * p ω) S.noise := fun τ hτ =>
    (hS.int_val τ hτ).mul_bdd (c := 1) hp hp1
  refine (envelope_lipschitz_ftc (W := fun τ => ∫ ω, S.val τ ω * p ω ∂S.noise) (L := L)
    S.ante.lo_lt_hi.le (fun τ hτ τ' hτ' => ?_) fun τ hτ _ => (hS.deriv τ hτ p hp hp1).deriv).2
  rw [← integral_sub (hi τ hτ) (hi τ' hτ')]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (hS.lip τ hτ τ' hτ'))
  refine integral_mono_ae ((hi τ hτ).sub (hi τ' hτ')).abs
    ((hS.int_val τ hτ).sub (hS.int_val τ' hτ')).abs ?_
  filter_upwards [hp1] with ω hω
  change |S.val τ ω * p ω - S.val τ' ω * p ω| ≤ |S.val τ ω - S.val τ' ω|
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hω

/-- The mechanism with the allocation rule `q` in which the ex ante type `τ` pays a sum that does
not depend on the signal and that leaves her the rent `∫_{τ̲}^{τ} E[∂v/∂τ q] ds`. -/
noncomputable def implementObs (S : SignalModel) (q : ℝ → ℝ → ℝ) : SeqMechanism where
  q := q
  t τ _ := (∫ ω, S.val τ ω * q τ ω ∂S.noise) -
    ∫ s in S.ante.lo..τ, ∫ ω, S.slope s ω * q s ω ∂S.noise

/-- If the valuation is increasing in `τ`, then every allocation rule that is increasing in `τ` can
be implemented with a public signal, with the utility zero of the lowest ex ante type. It need
not be increasing in the signal. -/
theorem implementObs_isFeasible (hS : S.IsSmooth L)
    (hpos : ∀ τ ∈ S.anteSet, ∀ᵐ ω ∂S.noise, 0 ≤ S.slope τ ω) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ S.anteSet, ∀ ω ∈ S.supp, q τ ω ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ τ ∈ S.anteSet, AEStronglyMeasurable (q τ) S.noise)
    (hm2 : AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) S.law)
    (hmono : ∀ ω ∈ S.supp, MonotoneOn (fun τ => q τ ω) S.anteSet) :
    S.IsFeasibleObs (S.implementObs q) ∧ S.U (S.implementObs q) S.ante.lo = 0 := by
  have := S.prob
  have := S.ante.isProbabilityMeasure
  have hadm : S.IsAdmissible (S.implementObs q) := ⟨hq, hm, fun τ _ => integrable_const _⟩
  set w : ℝ → ℝ := fun s => ∫ ω, S.slope s ω * q s ω ∂S.noise with hw
  have hslope : ∀ s ∈ S.anteSet, ∀ τ ∈ S.anteSet,
      Integrable (fun ω => S.slope s ω * q τ ω) S.noise := fun s hs τ hτ =>
    hadm.integrable_mul hτ (hS.int_slope s hs)
  have hwi : IntervalIntegrable w volume S.ante.lo S.ante.hi := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le S.ante.lo_lt_hi.le]
    have h1 : AEStronglyMeasurable w S.ante.measure :=
      (hS.meas_slope.mul hm2).integral_prod_right'
    refine Integrable.of_bound (h1.mono_ac (volume_ac_ante S.ante)) L ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (hS.bound_slope s hs))
    refine integral_mono_ae (hslope s hs s hs).norm (hS.int_slope s hs).abs ?_
    filter_upwards [hadm.abs_q_le hs] with ω hω
    change ‖S.slope s ω * q s ω‖ ≤ |S.slope s ω|
    rw [norm_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hω
  have hUhat : ∀ τ ∈ S.anteSet, ∀ τ' ∈ S.anteSet, S.Uhat (S.implementObs q) τ' τ =
      (∫ s in S.ante.lo..τ', w s) + ∫ s in τ'..τ, ∫ ω, S.slope s ω * q τ' ω ∂S.noise := by
    intro τ hτ τ' hτ'
    rw [hadm.Uhat_eq hS hτ hτ',
      (hS.integral_slope (hm τ' hτ') (hadm.abs_q_le hτ')).2 τ' hτ' τ hτ]
    change (∫ ω, S.val τ ω * q τ' ω ∂S.noise) - ∫ _ω, ((∫ ω, S.val τ' ω * q τ' ω ∂S.noise) -
      ∫ s in S.ante.lo..τ', w s) ∂S.noise = _
    rw [integral_const, probReal_univ, one_smul]
    ring
  have hU : ∀ τ ∈ S.anteSet, S.U (S.implementObs q) τ = ∫ s in S.ante.lo..τ, w s := by
    intro τ hτ
    rw [U, hUhat τ hτ τ hτ, intervalIntegral.integral_same, add_zero]
  have hlo : S.ante.lo ∈ S.anteSet := ⟨le_rfl, S.ante.lo_lt_hi.le⟩
  have hsub : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume S.ante.lo S.ante.hi →
      ∀ τ ∈ S.anteSet, ∀ τ' ∈ S.anteSet, IntervalIntegrable f volume τ τ' :=
    fun hf τ hτ τ' hτ' => hf.mono_set (by
      rw [Set.uIcc_of_le S.ante.lo_lt_hi.le]
      exact Set.uIcc_subset_Icc hτ hτ')
  have hcmp : ∀ s ∈ S.anteSet, ∀ τ ∈ S.anteSet, ∀ τ' ∈ S.anteSet, τ ≤ τ' →
      ∫ ω, S.slope s ω * q τ ω ∂S.noise ≤ ∫ ω, S.slope s ω * q τ' ω ∂S.noise := by
    intro s hs τ hτ τ' hτ' h
    refine integral_mono_ae (hslope s hs τ hτ) (hslope s hs τ' hτ') ?_
    filter_upwards [hpos s hs, S.supp_ae] with ω h1 h2
    exact mul_le_mul_of_nonneg_left (hmono ω h2 hτ hτ' h) h1
  refine ⟨⟨hadm, hm2, fun τ hτ τ' hτ' => ?_, fun τ hτ => ?_⟩, ?_⟩
  · have hv := (hS.integral_slope (hm τ' hτ') (hadm.abs_q_le hτ')).1
    rw [hU τ hτ, hUhat τ hτ τ' hτ', ← intervalIntegral.integral_add_adjacent_intervals
      (hsub hwi _ hlo _ hτ') (hsub hwi _ hτ' _ hτ)]
    refine add_le_add le_rfl ?_
    rcases le_total τ' τ with h | h
    · refine intervalIntegral.integral_mono_on h (hsub hv _ hτ' _ hτ) (hsub hwi _ hτ' _ hτ)
        fun s hs => ?_
      have hs' : s ∈ S.anteSet := ⟨hτ'.1.trans hs.1, hs.2.trans hτ.2⟩
      exact hcmp s hs' τ' hτ' s hs' hs.1
    · rw [intervalIntegral.integral_symm τ τ', intervalIntegral.integral_symm τ τ']
      refine neg_le_neg (intervalIntegral.integral_mono_on h (hsub hwi _ hτ _ hτ')
        (hsub hv _ hτ _ hτ') fun s hs => ?_)
      have hs' : s ∈ S.anteSet := ⟨hτ.1.trans hs.1, hs.2.trans hτ'.2⟩
      exact hcmp s hs' s hs' τ' hτ' hs.2
  · rw [hU τ hτ]
    refine intervalIntegral.integral_nonneg hτ.1 fun s hs => ?_
    have hs' : s ∈ S.anteSet := ⟨hs.1, hs.2.trans hτ.2⟩
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpos s hs', S.supp_ae] with ω h1 h2
    exact mul_nonneg h1 (hq s hs' ω h2).1
  · rw [hU _ hlo, intervalIntegral.integral_same]

end SignalModel

end Borgers.DynamicDesign
