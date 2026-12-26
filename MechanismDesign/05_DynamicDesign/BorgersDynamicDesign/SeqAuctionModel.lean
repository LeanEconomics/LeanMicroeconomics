/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.InformationModel
import BorgersDynamicDesign.SeqRevelation
import MWGMechanismDesign.Independent
import MWGMechanismDesign.OptimalAuction

/-!
# Several buyers whose information arrives sequentially: the model and the revenue formula

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.3 (pp. 224-226).

* `SeqAuction`: direct mechanisms `(q, t)` with several buyers; `SeqAuction.interim`: the
  mechanism `(Q_i, T_i)` that buyer `i` faces if the others tell the truth;
  `SeqAuction.IsFeasible`: incentive compatible and individually rational mechanisms.
* `claim_11_2_many_revelation`: the revelation principle.
* `claim_11_2_many_one_buyer`: `(Q_i, T_i)` is a feasible mechanism for one buyer, so that
  Propositions 11.3-11.7 apply to it. `claim_11_2_many_payment`: the expected payment of buyer `i`.
* `claim_11_2_many_revenue`: the expected revenue `∑ E[ψ_i q_i] - ∑ U_i(τ̲)`.

The types of buyer `j` have the joint distribution `(M j).law` on pairs `(τ_j, θ_j)`. The supports
may differ between buyers. The book takes them equal, "for convenience only". The buyers are
numbered, which is used to break ties in the next module.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Function

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Tools -/

/-- A function is integrable for the distribution of the two types iff its product with the joint
density is integrable on the rectangle. -/
theorem SeqModel.integrable_law_iff (M : SeqModel) (h : ℝ × ℝ → ℝ) : Integrable h M.law ↔
    Integrable (fun z => h z * (M.dens z.1 z.2 * M.ante.dens z.1)) M.rect := by
  rw [SeqModel.law, integrable_withDensity_iff_integrable_smul M.measurable_density.real_toNNReal]
  refine integrable_congr (Filter.Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ M.dens z.1 z.2 * M.ante.dens z.1 :=
    mul_nonneg (M.dens_nonneg _ _) (M.ante.dens_nonneg _)
  change (M.dens z.1 z.2 * M.ante.dens z.1).toNNReal • h z = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, smul_eq_mul, mul_comm]

/-- Both types lie in their intervals with probability one. -/
theorem SeqModel.ae_law_mem (M : SeqModel) :
    ∀ᵐ z ∂M.law, z.1 ∈ M.anteSet ∧ z.2 ∈ M.postSet := M.ae_law_iff.2 M.ae_rect_mem

/-- The payment of an incentive compatible mechanism is bounded and measurable, hence
integrable. -/
theorem SeqMechanism.IsIC.integrable_pay {K : SeqMechanism} {M : SeqModel} {C : ℝ}
    (h : K.IsIC M) (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (hm : K.IsMeasurable M) :
    Integrable (fun z : ℝ × ℝ => K.t z.1 z.2) M.law := by
  have := M.isProbabilityMeasure_law
  have := M.isFiniteMeasure_rect
  have hac : M.law ≪ M.rect := M.law_absolutelyContinuous
  have qf : Measure.QuasiMeasurePreserving Prod.fst M.rect (volume.restrict M.anteSet) :=
    Measure.quasiMeasurePreserving_fst (ν := volume.restrict M.postSet)
  set S : ℝ → ℝ := fun τ => M.surplus (K.q τ) τ with hS
  set P : ℝ × ℝ → ℝ := fun z => ∫ x in M.postSet, if x ≤ z.2 then K.q z.1 x else 0 with hP
  have hrule : ∀ τ ∈ M.anteSet, M.IsRule (K.q τ) := fun τ hτ => h.1.isRule hq hτ
  have hPeq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, P (τ, θ) = ∫ x in M.lo..θ, K.q τ x := by
    intro τ _ θ hθ
    have e : (fun x => if x ≤ θ then K.q τ x else 0) = (Set.Iic θ).indicator (K.q τ) := rfl
    change ∫ x in M.postSet, (if x ≤ θ then K.q τ x else 0) = _
    rw [e, setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hθ.1,
      ← integral_Icc_eq_integral_Ioc]
    congr 2
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2.trans hθ.2⟩, hx.2⟩⟩
  have hform : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
      K.t τ θ = θ * K.q τ θ - K.U M τ + S τ - P (τ, θ) := by
    intro τ hτ θ hθ
    have h1 := ((proposition_11_3 hq).1 h.1 τ hτ).2.2 θ hθ
    have h2 := h.1.Uhat_eq hq hτ τ
    rw [hPeq τ hτ θ hθ]
    change K.U M τ = K.u τ M.lo + S τ at h2
    rw [h2, h1, SeqMechanism.u]
    ring
  have hUc : ContinuousOn (K.U M) M.anteSet := by
    have hL : LipschitzOnWith (C * (M.hi - M.lo)).toNNReal (K.U M) M.anteSet := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (h.abs_U_sub_le hq hM hx hy).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
    exact hL.continuousOn
  have mU : AEStronglyMeasurable (fun z : ℝ × ℝ => K.U M z.1) M.rect :=
    (hUc.aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving qf
  have mS : AEStronglyMeasurable (fun z : ℝ × ℝ => S z.1) M.rect := by
    have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => K.q z.1 z.2 * (1 - M.F z.1 z.2)) M.rect :=
      hm.mul (measurable_const.sub M.measurable_F).aestronglyMeasurable
    have h2 : AEStronglyMeasurable S (volume.restrict M.anteSet) := by
      refine AEStronglyMeasurable.congr h1.integral_prod_right'
        (Filter.Eventually.of_forall fun τ => ?_)
      change ∫ θ in M.postSet, _ = ∫ θ in M.lo..M.hi, _
      rw [intervalIntegral.integral_of_le M.lo_lt_hi.le, ← integral_Icc_eq_integral_Ioc]
    exact h2.comp_quasiMeasurePreserving qf
  have mP : AEStronglyMeasurable P M.rect := by
    have qm : Measure.QuasiMeasurePreserving (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2))
        (M.rect.prod (volume.restrict M.postSet)) M.rect := by
      refine ⟨(measurable_fst.comp measurable_fst).prodMk measurable_snd, ?_⟩
      have e : (M.rect.prod (volume.restrict M.postSet)).map (Prod.map Prod.fst id) =
          (M.rect.map Prod.fst).prod ((volume.restrict M.postSet).map id) :=
        (Measure.map_prod_map _ _ measurable_fst measurable_id).symm
      rw [show (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) = Prod.map Prod.fst id from rfl, e,
        Measure.map_id]
      exact qf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
    have h1 : AEStronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => K.q w.1.1 w.2)
        (M.rect.prod (volume.restrict M.postSet)) :=
      AEStronglyMeasurable.comp_quasiMeasurePreserving
        (f := fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) hm qm
    have hs : MeasurableSet {w : (ℝ × ℝ) × ℝ | w.2 ≤ w.1.2} :=
      measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
    exact (h1.indicator hs).integral_prod_right'
  have mt : AEStronglyMeasurable (fun z : ℝ × ℝ => K.t z.1 z.2) M.rect := by
    refine (((measurable_snd.aestronglyMeasurable.mul hm).sub mU).add mS |>.sub mP).congr ?_
    filter_upwards [M.ae_rect_mem] with z hz
    exact (hform z.1 hz.1 z.2 hz.2).symm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hUc
  refine Integrable.of_bound (mt.mono_ac hac) (M.hi + B + (M.hi - M.lo) + (M.hi - M.lo)) ?_
  filter_upwards [M.ae_law_mem] with z hz
  have hr := hrule z.1 hz.1
  have b1 : |z.2 * K.q z.1 z.2| ≤ M.hi := by
    have h0 := hq _ hz.1 _ hz.2
    have h1 : 0 ≤ z.2 := M.lo_nonneg.trans hz.2.1
    rw [abs_of_nonneg (mul_nonneg h1 h0.1)]
    exact (mul_le_of_le_one_right h1 h0.2).trans hz.2.2
  have b2 : |K.U M z.1| ≤ B := hB _ hz.1
  have b3 : |S z.1| ≤ M.hi - M.lo := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := M.lo) (b := M.hi) (C := 1)
      (f := fun θ => K.q z.1 θ * (1 - M.F z.1 θ)) fun x hx => by
        rw [Set.uIoc_of_le M.lo_lt_hi.le] at hx
        have h1 := hr.2 x ⟨hx.1.le, hx.2⟩
        have h2 := M.F_mem z.1 (θ := x) ⟨hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 (sub_nonneg.2 h2.2))]
        nlinarith [h1.1, h1.2, h2.1, h2.2]
    rwa [one_mul, abs_of_pos (sub_pos.2 M.lo_lt_hi)] at this
  have b4 : |P z| ≤ M.hi - M.lo := by
    rw [show P z = _ from hPeq z.1 hz.1 z.2 hz.2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := M.lo) (b := z.2) (C := 1)
      (f := K.q z.1) fun x hx => by
        rw [Set.uIoc_of_le hz.2.1] at hx
        have h1 := hr.2 x ⟨hx.1.le, hx.2.trans hz.2.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
        exact h1.2
    rw [one_mul, abs_of_nonneg (sub_nonneg.2 hz.2.1)] at this
    exact this.trans (sub_le_sub_right hz.2.2 _)
  rw [hform z.1 hz.1 z.2 hz.2, Real.norm_eq_abs]
  change |z.2 * K.q z.1 z.2 - K.U M z.1 + S z.1 - P z| ≤ _
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- The profit of an incentive compatible mechanism for one buyer without costs, as the expected
payment and in terms of the virtual valuation. -/
theorem SeqMechanism.IsIC.profit_law {K : SeqMechanism} {M : SeqModel} {C : ℝ}
    (h : K.IsIC M) (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (hm : K.IsMeasurable M) :
    Integrable (fun z : ℝ × ℝ => M.virt z.1 z.2 * K.q z.1 z.2) M.law ∧
    ∫ z, K.t z.1 z.2 ∂M.law = K.profit M 0 ∧
    ∫ z, K.t z.1 z.2 ∂M.law =
      (∫ z, M.virt z.1 z.2 * K.q z.1 z.2 ∂M.law) - K.U M M.ante.lo := by
  have i1 := (hq.integrable_virt hM hm 0).1
  have i2 : Integrable (fun z : ℝ × ℝ => M.virt z.1 z.2 * K.q z.1 z.2) M.law := by
    rw [M.integrable_law_iff]
    simpa using i1
  have e1 : ∫ z, K.t z.1 z.2 ∂M.law = K.profit M 0 := by
    rw [M.integral_law K.t ((M.integrable_law_iff _).1 (h.integrable_pay hM hq hm))]
    unfold SeqMechanism.profit
    simp
  refine ⟨i2, e1, ?_⟩
  rw [e1, claim_11_2_equation_11_8 hM hq hm h 0, M.integral_law (fun τ θ => M.virt τ θ * K.q τ θ)
    ((M.integrable_law_iff _).1 i2)]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  ring

/-- If `x` is drawn from `μ i` and, independently, a profile `z` from the product, then the profile
with `x` in the place of `z i` has the product distribution. -/
theorem measurePreserving_update_pi {α : Type*} [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : α × (ι → α) => update p.2 i p.1) ((μ i).prod (Measure.pi μ))
      (Measure.pi μ) := by
  have hm : Measurable fun p : α × (ι → α) => update p.2 i p.1 :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  refine ⟨hm, ?_⟩
  have h1 : MeasurePreserving (Prod.map (Function.eval i) id)
      ((Measure.pi μ).prod (Measure.pi μ)) ((μ i).prod (Measure.pi μ)) :=
    (measurePreserving_eval μ i).prod (MeasurePreserving.id _)
  rw [← h1.map_eq, Measure.map_map hm h1.measurable]
  exact MWG.MechanismDesign.map_splice μ i

/-- The law of iterated expectations for one buyer: the expectation of `f` is the expected value,
for the types of buyer `i`, of the expectation of `f` for the types of the others. -/
theorem integral_update_pi {α : Type*} [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {f : (ι → α) → ℝ}
    (hf : Integrable f (Measure.pi μ)) :
    Integrable (fun x => ∫ z, f (update z i x) ∂Measure.pi μ) (μ i) ∧
      ∫ x, ∫ z, f (update z i x) ∂Measure.pi μ ∂μ i = ∫ z, f z ∂Measure.pi μ := by
  have hp := measurePreserving_update_pi μ i
  have h1 : Integrable (fun p : α × (ι → α) => f (update p.2 i p.1))
      ((μ i).prod (Measure.pi μ)) := hp.integrable_comp_of_integrable hf
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [← integral_prod (fun p : α × (ι → α) => f (update p.2 i p.1)) h1]
  conv_rhs => rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable (by
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable)).symm

/-! ### Direct mechanisms -/

/-- **A direct mechanism with several buyers** (Börgers, p. 225): for each profile `z` of types
`z i = (τ_i, θ_i)` the probabilities `q z i` with which buyer `i` gets the good, and the payments
`t z i`. -/
structure SeqAuction (ι : Type*) where
  q : (ι → ℝ × ℝ) → ι → ℝ
  t : (ι → ℝ × ℝ) → ι → ℝ

/-- The distribution of the types of all buyers. They are independent across buyers. -/
noncomputable def profileLaw (M : ι → SeqModel) : Measure (ι → ℝ × ℝ) :=
  Measure.pi fun j => (M j).law

omit [LinearOrder ι] in
theorem isProbabilityMeasure_profileLaw (M : ι → SeqModel) :
    IsProbabilityMeasure (profileLaw M) := by
  have := fun j => (M j).isProbabilityMeasure_law
  unfold profileLaw
  infer_instance

/-- The possible profiles of types. -/
def profileSet (M : ι → SeqModel) : Set (ι → ℝ × ℝ) :=
  {z | ∀ j, (z j).1 ∈ (M j).anteSet ∧ (z j).2 ∈ (M j).postSet}

omit [LinearOrder ι] in
theorem ae_profileLaw_mem (M : ι → SeqModel) : ∀ᵐ z ∂profileLaw M, z ∈ profileSet M := by
  have := fun j => (M j).isProbabilityMeasure_law
  refine ae_all_iff.2 fun j => ?_
  exact (measurePreserving_eval (fun j => (M j).law) j).quasiMeasurePreserving.ae
    (M j).ae_law_mem

omit [Fintype ι] in
theorem update_mem_profileSet {M : ι → SeqModel} {z : ι → ℝ × ℝ} (hz : z ∈ profileSet M) {i : ι}
    {τ θ : ℝ} (hτ : τ ∈ (M i).anteSet) (hθ : θ ∈ (M i).postSet) :
    update z i (τ, θ) ∈ profileSet M := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [update_self]
    exact ⟨hτ, hθ⟩
  · rw [update_of_ne hj]
    exact hz j

omit [LinearOrder ι] in
/-- An integrable function of the types of buyer `i` is integrable on profiles. -/
theorem integrable_eval_profile (M : ι → SeqModel) (i : ι) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (M i).law) : Integrable (fun z => f (z i)) (profileLaw M) := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  exact (measurePreserving_eval (fun j => (M j).law) i).integrable_comp_of_integrable hf

namespace SeqAuction

/-- **The mechanism `(Q_i, T_i)`** (Börgers, p. 225): the expected probability `Q_i(τ_i, θ_i)` with
which buyer `i` gets the good, and her expected payment `T_i(τ_i, θ_i)`, if the others tell the
truth. -/
noncomputable def interim (A : SeqAuction ι) (M : ι → SeqModel) (i : ι) : SeqMechanism where
  q τ θ := ∫ z, A.q (update z i (τ, θ)) i ∂profileLaw M
  t τ θ := ∫ z, A.t (update z i (τ, θ)) i ∂profileLaw M

/-- **Incentive compatible and individually rational mechanisms** (Börgers, p. 225). The good is
given to at most one buyer, `q(z) ∈ Δ`; the expected values that define `(Q_i, T_i)` exist; and for
every buyer `i` the mechanism `(Q_i, T_i)` is incentive compatible (Definition 11.2) and
individually rational (Definition 11.3). -/
structure IsFeasible (A : SeqAuction ι) (M : ι → SeqModel) : Prop where
  alloc : ∀ z ∈ profileSet M, MWG.MechanismDesign.FeasAlloc (A.q z)
  meas : ∀ i, AEStronglyMeasurable (fun z => A.q z i) (profileLaw M)
  pay : ∀ i, Integrable (fun z => A.t z i) (profileLaw M)
  meas_interim : ∀ i, ∀ τ ∈ (M i).anteSet, ∀ θ ∈ (M i).postSet,
    AEStronglyMeasurable (fun z => A.q (update z i (τ, θ)) i) (profileLaw M)
  pay_interim : ∀ i, ∀ τ ∈ (M i).anteSet, ∀ θ ∈ (M i).postSet,
    Integrable (fun z => A.t (update z i (τ, θ)) i) (profileLaw M)
  ic : ∀ i, (A.interim M i).IsIC (M i)
  ir : ∀ i, (A.interim M i).IsIR (M i)

/-- The seller's expected revenue `E[∑ t_i]`. -/
noncomputable def revenue (A : SeqAuction ι) (M : ι → SeqModel) : ℝ :=
  ∫ z, ∑ i, A.t z i ∂profileLaw M

/-- **An optimal mechanism**: feasible, with the largest revenue among all feasible mechanisms. -/
def IsOptimal (A : SeqAuction ι) (M : ι → SeqModel) : Prop :=
  A.IsFeasible M ∧ ∀ A' : SeqAuction ι, A'.IsFeasible M → A'.revenue M ≤ A.revenue M

/-- The virtual valuations `ψ_i(τ_i, θ_i)` at a profile of types. -/
noncomputable def virtual (M : ι → SeqModel) (z : ι → ℝ × ℝ) (i : ι) : ℝ :=
  (M i).virt (z i).1 (z i).2

variable {A : SeqAuction ι} {M : ι → SeqModel} {C : ι → ℝ}

omit [LinearOrder ι] in
theorem unit_of_feas {w : ι → ℝ} (hw : MWG.MechanismDesign.FeasAlloc w) (i : ι) :
    w i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hw.1 i, (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans hw.2⟩

/-- The expected winning probabilities are probabilities, and measurable. -/
theorem interim_unit
    (h1 : ∀ z ∈ profileSet M, MWG.MechanismDesign.FeasAlloc (A.q z))
    (h2 : ∀ i, AEStronglyMeasurable (fun z => A.q z i) (profileLaw M)) (i : ι) :
    (A.interim M i).IsUnitAlloc (M i) ∧ (A.interim M i).IsMeasurable (M i) ∧
      Integrable (fun z => A.q z i) (profileLaw M) := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  have := isProbabilityMeasure_profileLaw M
  have hi : Integrable (fun z => A.q z i) (profileLaw M) := by
    refine Integrable.of_bound (h2 i) 1 ?_
    filter_upwards [ae_profileLaw_mem M] with z hz
    have := unit_of_feas (h1 z hz) i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  refine ⟨fun τ hτ θ hθ => ?_, ?_, hi⟩
  · have h3 : ∀ᵐ z ∂profileLaw M, A.q (update z i (τ, θ)) i ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [ae_profileLaw_mem M] with z hz
      exact unit_of_feas (h1 _ (update_mem_profileSet hz hτ hθ)) i
    refine ⟨integral_nonneg_of_ae (h3.mono fun z hz => hz.1), ?_⟩
    have h4 := integral_mono_of_nonneg (h3.mono fun z hz => hz.1) (integrable_const (1 : ℝ))
      (h3.mono fun z hz => hz.2)
    rwa [integral_const, probReal_univ, one_smul] at h4
  · have h3 := (integral_update_pi (fun j => (M j).law) i hi).1.aestronglyMeasurable
    refine (AEStronglyMeasurable.mono_ac ?_ h3)
    exact fun s hs => by
      have h5 : ∀ᵐ z ∂(M i).law, z ∉ s := measure_eq_zero_iff_ae_notMem.1 hs
      exact measure_eq_zero_iff_ae_notMem.2 ((M i).ae_law_iff.1 h5)

/-- **Propositions 11.3-11.7 carry over** (Börgers, p. 225). For a feasible mechanism and every
buyer `i`, `(Q_i, T_i)` is a feasible mechanism for one buyer. Hence every result on such mechanisms
holds for it, e.g. `Q_i(τ_i, θ_i)` is increasing in `θ_i`, `T_i` is given by the formula of
Proposition 11.5, and individual rationality is equivalent to `U_i(τ̲) ≥ 0`. -/
theorem claim_11_2_many_one_buyer (hA : A.IsFeasible M) (hM : ∀ i, (M i).IsSmooth (C i)) (i : ι) :
    (A.interim M i).IsFeasible (M i) ∧
    (∀ τ ∈ (M i).anteSet, MonotoneOn ((A.interim M i).q τ) (M i).postSet) ∧
    (∀ τ ∈ (M i).anteSet, ∀ θ ∈ (M i).postSet, (A.interim M i).t τ θ =
      (M i).fee (A.interim M i).q ((A.interim M i).t (M i).ante.lo (M i).lo) τ +
        θ * (A.interim M i).q τ θ - ∫ x in (M i).lo..θ, (A.interim M i).q τ x) ∧
    ((A.interim M i).IsIR (M i) ↔ 0 ≤ (A.interim M i).U (M i) (M i).ante.lo) := by
  obtain ⟨h1, h2, -⟩ := interim_unit hA.alloc hA.meas i
  exact ⟨⟨h1, h2, hA.ic i, hA.ir i⟩, fun τ hτ => (hA.ic i).1.monotoneOn_q hτ,
    proposition_11_5 (hM i) h1 (hA.ic i), proposition_11_7 (hM i) h1 (hA.ic i)⟩

omit [LinearOrder ι] in
/-- The virtual valuation of buyer `i` is integrable. -/
theorem integrable_virtual (hM : ∀ i, (M i).IsSmooth (C i)) (i : ι) :
    Integrable (fun x : ℝ × ℝ => (M i).virt x.1 x.2) (M i).law ∧
      Integrable (fun z => virtual M z i) (profileLaw M) := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  have hone : (⟨fun _ _ => 1, fun _ _ => 0⟩ : SeqMechanism).IsUnitAlloc (M i) := fun _ _ _ _ => by
    simp
  have hv : Integrable (fun x : ℝ × ℝ => (M i).virt x.1 x.2) (M i).law := by
    have := (hone.integrable_virt (hM i) aestronglyMeasurable_const 0).1
    rw [(M i).integrable_law_iff]
    simpa using this
  exact ⟨hv, (measurePreserving_eval (fun j => (M j).law) i).integrable_comp_of_integrable hv⟩

/-- **The expected payment of buyer `i`** (Börgers, p. 225): it equals
`∫∫ ψ_i(τ_i, θ_i) Q_i(τ_i, θ_i) dF_i dG_i - U_i(τ̲)`, which is `E[ψ_i q_i] - U_i(τ̲)`. -/
theorem claim_11_2_many_payment (hA : A.IsFeasible M) (hM : ∀ i, (M i).IsSmooth (C i)) (i : ι) :
    Integrable (fun z => virtual M z i * A.q z i) (profileLaw M) ∧
    ∫ z, A.t z i ∂profileLaw M =
      (∫ x, (M i).virt x.1 x.2 * (A.interim M i).q x.1 x.2 ∂(M i).law) -
        (A.interim M i).U (M i) (M i).ante.lo ∧
    ∫ z, A.t z i ∂profileLaw M = (∫ z, virtual M z i * A.q z i ∂profileLaw M) -
      (A.interim M i).U (M i) (M i).ante.lo := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  obtain ⟨h1, h2, h3⟩ := interim_unit hA.alloc hA.meas i
  obtain ⟨-, -, h4⟩ := (hA.ic i).profit_law (hM i) h1 h2
  have hv2 := (integrable_virtual hM i).2
  have hi : Integrable (fun z => virtual M z i * A.q z i) (profileLaw M) := by
    refine hv2.mul_bdd (c := 1) (hA.meas i) ?_
    filter_upwards [ae_profileLaw_mem M] with z hz
    have := unit_of_feas (hA.alloc z hz) i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  have e1 := (integral_update_pi (fun j => (M j).law) i (hA.pay i)).2
  have e2 := (integral_update_pi (fun j => (M j).law) i hi).2
  have e3 : ∀ x : ℝ × ℝ, ∫ z, virtual M (update z i x) i * A.q (update z i x) i ∂profileLaw M =
      (M i).virt x.1 x.2 * (A.interim M i).q x.1 x.2 := fun x => by
    have : ∀ z, virtual M (update z i x) i = (M i).virt x.1 x.2 := fun z => by
      simp only [virtual, update_self]
    simp only [this]
    exact integral_const_mul _ _
  have e4 : ∫ z, A.t z i ∂profileLaw M = ∫ x, (A.interim M i).t x.1 x.2 ∂(M i).law := e1.symm
  have e5 : ∫ z, virtual M z i * A.q z i ∂profileLaw M =
      ∫ x, (M i).virt x.1 x.2 * (A.interim M i).q x.1 x.2 ∂(M i).law :=
    e2.symm.trans (integral_congr_ae (Filter.Eventually.of_forall e3))
  exact ⟨hi, e4.trans h4, by rw [e5]; exact e4.trans h4⟩

/-- **The seller's expected revenue** (Börgers, p. 226): for every feasible mechanism it equals
`E[∑ ψ_i(τ_i, θ_i) q_i(τ, θ)] - ∑ U_i(τ̲)`. -/
theorem claim_11_2_many_revenue (hA : A.IsFeasible M) (hM : ∀ i, (M i).IsSmooth (C i)) :
    Integrable (fun z => ∑ i, A.q z i * virtual M z i) (profileLaw M) ∧
    A.revenue M = (∫ z, ∑ i, A.q z i * virtual M z i ∂profileLaw M) -
      ∑ i, (A.interim M i).U (M i) (M i).ante.lo := by
  have h := claim_11_2_many_payment hA hM
  have hi : ∀ i, Integrable (fun z => A.q z i * virtual M z i) (profileLaw M) := fun i => by
    simpa only [mul_comm] using (h i).1
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [revenue, integral_finsetSum _ fun i _ => hA.pay i, integral_finsetSum _ fun i _ => hi i,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).2.2]
  simp only [mul_comm]

end SeqAuction

/-! ### The revelation principle -/

/-- A selling procedure in two stages for several buyers. At the first stage, before she knows her
valuation, each buyer `i` chooses an element of `X i`; when she knows it she chooses an element of
`Y i`. The profile of choices determines who gets the good and the payments. -/
structure SeqAuctionGame (ι : Type*) [Fintype ι] (X Y : ι → Type*) where
  win : ((i : ι) → X i × Y i) → ι → ℝ
  pay : ((i : ι) → X i × Y i) → ι → ℝ
  feas : ∀ m, MWG.MechanismDesign.FeasAlloc (win m)

namespace SeqAuctionGame

variable {X Y : ι → Type*} (G : SeqAuctionGame ι X Y) (M : ι → SeqModel)

/-- The choices of the buyers at the profile `z` of types. -/
def play (σ : (i : ι) → DynStrategy (X i) fun _ => Y i) (z : ι → ℝ × ℝ) (i : ι) : X i × Y i :=
  ((σ i).first (z i).1, (σ i).second (z i).1 (z i).2 ((σ i).first (z i).1))

/-- The two-stage decision problem of buyer `i` if the others use the strategies `σ`. -/
noncomputable def problem (σ : (i : ι) → DynStrategy (X i) fun _ => Y i) (i : ι) :
    DynGame (X i) fun _ => Y i where
  win a b := ∫ z, G.win (update (play σ z) i (a, b)) i ∂profileLaw M
  pay a b := ∫ z, G.pay (update (play σ z) i (a, b)) i ∂profileLaw M
  win_mem a b := by
    have := isProbabilityMeasure_profileLaw M
    have h := fun z => SeqAuction.unit_of_feas (G.feas (update (play σ z) i (a, b))) i
    refine ⟨integral_nonneg fun z => (h z).1, ?_⟩
    have h4 := integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (h z).1)
      (integrable_const (μ := profileLaw M) (1 : ℝ)) (Filter.Eventually.of_forall fun z => (h z).2)
    rwa [integral_const, probReal_univ, one_smul] at h4

/-- An equilibrium: every buyer's strategy is optimal at both stages, given the strategies of the
others. -/
def IsEquilibrium (σ : (i : ι) → DynStrategy (X i) fun _ => Y i) : Prop :=
  ∀ i, (G.problem M σ i).IsOptimal (M i) (σ i)

/-- The direct mechanism that plays the strategies `σ` for the buyers. -/
def toDirect (σ : (i : ι) → DynStrategy (X i) fun _ => Y i) : SeqAuction ι where
  q z := G.win (play σ z)
  t z := G.pay (play σ z)

/-- **The revelation principle with several buyers** (Börgers, p. 225). For every equilibrium of a
two-stage selling procedure there is a direct mechanism in which truth telling is incentive
compatible and that has the same allocation and the same payments at all types. -/
theorem claim_11_2_many_revelation (σ : (i : ι) → DynStrategy (X i) fun _ => Y i)
    (h : G.IsEquilibrium M σ) :
    (∀ z, MWG.MechanismDesign.FeasAlloc ((G.toDirect σ).q z)) ∧
    (∀ i, ((G.toDirect σ).interim M i).IsIC (M i)) ∧
    (∀ z i, (G.toDirect σ).q z i = G.win (play σ z) i ∧
      (G.toDirect σ).t z i = G.pay (play σ z) i) ∧
    ∀ i τ, ((G.toDirect σ).interim M i).U (M i) τ = (G.problem M σ i).strategyValue (M i) (σ i) τ
    := by
  have hplay : ∀ z i x, play σ (update z i x) = update (play σ z) i
      ((σ i).first x.1, (σ i).second x.1 x.2 ((σ i).first x.1)) := fun z i x => by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [play, update_self]
    · simp only [play, update_of_ne hj]
  have e : ∀ i, (G.toDirect σ).interim M i = (G.problem M σ i).toDirect (σ i) := fun i => by
    unfold SeqAuction.interim toDirect DynGame.toDirect problem
    simp only [hplay]
  refine ⟨fun z => G.feas _, fun i => ?_, fun z i => ⟨rfl, rfl⟩, fun i τ => ?_⟩
  · rw [e]
    exact DynGame.toDirect_isIC (h i)
  · rw [e]
    rfl

end SeqAuctionGame

end Borgers.DynamicDesign
