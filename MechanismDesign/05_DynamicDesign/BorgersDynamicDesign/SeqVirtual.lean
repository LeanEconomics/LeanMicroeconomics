/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqImplement

/-!
# Sequential screening: the virtual surplus and the seller's profit

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 216-217).

* `SeqModel.virt τ θ`: the function `ψ` of p. 217; `SeqModel.IsRegular`: Assumption 11.1.
* `SeqMechanism.profit M c`: the seller's expected profit when she has the cost `c` of giving up
  the good. For `c = 0` this is the expected revenue of Section 11.2.1; the cost is needed for
  Problem 11.5(a).
* `claim_11_2_equation_11_8`: the profit of an incentive compatible direct mechanism is
  `∫∫ (ψ - c) q f g - U(τ̲)`.
* `claim_11_2_psi_continuous`: `ψ` is continuous if, in addition to the assumptions of p. 205, `g`
  is continuous and `f` is continuous in `θ`. (The book does not state these two, and they
  cannot be dropped: see `claim_11_2_psi_continuous_printed_false` in the module `SeqExamples`.)
* `SeqModel.cutoff c τ`: the cut-off `p(τ)`; `claim_11_2_cutoff`, `claim_11_2_cutoff_antitone`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

namespace SeqModel

variable (M : SeqModel)

/-- The function `ψ(τ, θ) = θ + (1 - G(τ))/g(τ) · (∂F(θ|τ)/∂τ)/f(θ|τ)` (Börgers, p. 217). -/
noncomputable def virt (τ θ : ℝ) : ℝ :=
  θ + (1 - M.ante.cdf τ) / M.ante.dens τ * (M.dF τ θ / M.dens τ θ)

/-- **Assumption 11.1** (Börgers, p. 217): `ψ` is increasing in `τ` and in `θ`. -/
def IsRegular : Prop :=
  (∀ τ ∈ M.anteSet, MonotoneOn (M.virt τ) M.postSet) ∧
    ∀ θ ∈ M.postSet, MonotoneOn (fun τ => M.virt τ θ) M.anteSet

/-- `ψ(τ, ·)` is strictly increasing in `θ`. -/
def IsStrictRegular : Prop := ∀ τ ∈ M.anteSet, StrictMonoOn (M.virt τ) M.postSet

theorem virt_hi (τ : ℝ) : M.virt τ M.hi = M.hi := by simp [virt, M.dF_hi]

theorem virt_lo (τ : ℝ) : M.virt τ M.lo = M.lo := by simp [virt, M.dF_lo]

theorem ante_cdf_mem {τ : ℝ} (hτ : τ ∈ M.anteSet) : M.ante.cdf τ ∈ Set.Icc (0 : ℝ) 1 := by
  have := M.ante.isProbabilityMeasure
  rw [← M.ante.measureReal_Iic hτ]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem continuous_ante_cdf : Continuous M.ante.cdf :=
  intervalIntegral.continuous_primitive
    (fun _ _ => M.ante.integrable_dens.intervalIntegrable) _

/-- `ψ f g = θ f g + (1 - G) ∂F/∂τ`. -/
theorem virt_mul_density {τ θ : ℝ} (hτ : τ ∈ M.anteSet) (hθ : θ ∈ M.postSet) :
    M.virt τ θ * (M.dens τ θ * M.ante.dens τ) =
      θ * (M.dens τ θ * M.ante.dens τ) + (1 - M.ante.cdf τ) * M.dF τ θ := by
  have h1 := (M.dens_pos τ θ hθ).ne'
  have h2 := (M.ante.dens_pos τ hτ).ne'
  unfold virt
  field_simp

/-- `ψ ≤ θ`: the virtual surplus is at most the surplus. -/
theorem IsSmooth.virt_le {M : SeqModel} {C : ℝ} (hM : M.IsSmooth C) {τ θ : ℝ}
    (hτ : τ ∈ M.anteSet) (hθ : θ ∈ M.postSet) : M.virt τ θ ≤ θ := by
  have h1 := M.dens_pos τ θ hθ
  have h2 := M.ante.dens_pos τ hτ
  have h3 := (M.ante_cdf_mem hτ).2
  have := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.2 h3) h2.le)
    (div_nonpos_of_nonpos_of_nonneg (hM.dF_nonpos hτ hθ) h1.le)
  unfold virt
  linarith

end SeqModel

/-- The seller's expected profit from a direct mechanism under truth-telling, if giving up the good
costs her `c`. For `c = 0` this is her expected revenue (Börgers, p. 216). -/
noncomputable def SeqMechanism.profit (K : SeqMechanism) (M : SeqModel) (c : ℝ) : ℝ :=
  ∫ τ in M.ante.lo..M.ante.hi,
    (∫ θ in M.lo..M.hi, (K.t τ θ - c * K.q τ θ) * M.dens τ θ) * M.ante.dens τ

/-- The allocation rule is (jointly) measurable; the book leaves this implicit. -/
def SeqMechanism.IsMeasurable (K : SeqMechanism) (M : SeqModel) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × ℝ => K.q z.1 z.2) M.rect

variable {K : SeqMechanism} {M : SeqModel} {C : ℝ}

theorem SeqMechanism.IsUnitAlloc.integrable_surplus (hq : K.IsUnitAlloc M)
    (hm : K.IsMeasurable M) (c : ℝ) : Integrable
      (fun z : ℝ × ℝ => (z.2 - c) * K.q z.1 z.2 * (M.dens z.1 z.2 * M.ante.dens z.1)) M.rect := by
  have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => (z.2 - c) * K.q z.1 z.2) M.rect :=
    AEStronglyMeasurable.mul (measurable_snd.sub_const c).aestronglyMeasurable hm
  refine M.integrable_mul_density h1 (|M.lo| + |M.hi| + |c|) fun τ hτ θ hθ => ?_
  change |(θ - c) * K.q τ θ| ≤ _
  rw [abs_mul, abs_of_nonneg (hq τ hτ θ hθ).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hq τ hτ θ hθ).2).trans ?_
  have h2 : |θ| ≤ |M.lo| + |M.hi| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le M.lo, abs_nonneg M.hi, hθ.1]
    · linarith [le_abs_self M.hi, abs_nonneg M.lo, hθ.2]
  exact (abs_sub _ _).trans (by linarith)

theorem SeqMechanism.IsUnitAlloc.integrable_rent (hq : K.IsUnitAlloc M) (hM : M.IsSmooth C)
    (hm : K.IsMeasurable M) : Integrable
      (fun z : ℝ × ℝ => (1 - M.ante.cdf z.1) * (K.q z.1 z.2 * M.dF z.1 z.2)) M.rect := by
  have h1 : Measurable fun z : ℝ × ℝ => 1 - M.ante.cdf z.1 :=
    (M.continuous_ante_cdf.measurable.comp measurable_fst).const_sub 1
  refine M.integrable_rect_of_bound
    (h1.aestronglyMeasurable.mul (hm.mul hM.aestronglyMeasurable_dF)) C fun τ hτ θ hθ => ?_
  have hG := M.ante_cdf_mem hτ
  change |(1 - M.ante.cdf τ) * (K.q τ θ * M.dF τ θ)| ≤ C
  rw [abs_mul, abs_mul, abs_of_nonneg (hq τ hτ θ hθ).1, abs_of_nonneg (sub_nonneg.2 hG.2)]
  have h2 : K.q τ θ * |M.dF τ θ| ≤ |M.dF τ θ| :=
    mul_le_of_le_one_left (abs_nonneg _) (hq τ hτ θ hθ).2
  exact (mul_le_of_le_one_left (mul_nonneg (hq τ hτ θ hθ).1 (abs_nonneg _))
    (by linarith [hG.1])).trans (h2.trans (hM.bound τ hτ θ hθ))

theorem SeqMechanism.IsUnitAlloc.integrable_virt (hq : K.IsUnitAlloc M) (hM : M.IsSmooth C)
    (hm : K.IsMeasurable M) (c : ℝ) :
    Integrable (fun z : ℝ × ℝ => (M.virt z.1 z.2 - c) * K.q z.1 z.2 *
      (M.dens z.1 z.2 * M.ante.dens z.1)) M.rect ∧
    ∫ z, (M.virt z.1 z.2 - c) * K.q z.1 z.2 * (M.dens z.1 z.2 * M.ante.dens z.1) ∂M.rect =
      (∫ z, (z.2 - c) * K.q z.1 z.2 * (M.dens z.1 z.2 * M.ante.dens z.1) ∂M.rect) +
      ∫ z, (1 - M.ante.cdf z.1) * (K.q z.1 z.2 * M.dF z.1 z.2) ∂M.rect := by
  have i1 := hq.integrable_surplus hm c
  have i2 := hq.integrable_rent hM hm
  have e : (fun z : ℝ × ℝ => (M.virt z.1 z.2 - c) * K.q z.1 z.2 *
      (M.dens z.1 z.2 * M.ante.dens z.1)) =ᵐ[M.rect] fun z =>
      (z.2 - c) * K.q z.1 z.2 * (M.dens z.1 z.2 * M.ante.dens z.1) +
        (1 - M.ante.cdf z.1) * (K.q z.1 z.2 * M.dF z.1 z.2) := by
    filter_upwards [M.ae_rect_mem] with z hz
    have := M.virt_mul_density hz.1 hz.2
    linear_combination K.q z.1 z.2 * this
  exact ⟨(i1.add i2).congr e.symm, by rw [integral_congr_ae e, integral_add i1 i2]⟩

/-- **Equation (11.8)** (Börgers, p. 216). The seller's expected profit from an incentive compatible
direct mechanism is `∫∫ (ψ(τ, θ) - c) q(τ, θ) f(θ|τ) g(τ) dθ dτ - U(τ̲)`. -/
theorem claim_11_2_equation_11_8 (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M)
    (hm : K.IsMeasurable M) (h : K.IsIC M) (c : ℝ) :
    K.profit M c = (∫ τ in M.ante.lo..M.ante.hi, ∫ θ in M.lo..M.hi,
      (M.virt τ θ - c) * K.q τ θ * (M.dens τ θ * M.ante.dens τ)) - K.U M M.ante.lo := by
  obtain ⟨i0, e0⟩ := hq.integrable_virt hM hm c
  have i1 := hq.integrable_surplus hm c
  have i2 := hq.integrable_rent hM hm
  rw [M.integral_rect (h := fun τ θ => (M.virt τ θ - c) * K.q τ θ *
    (M.dens τ θ * M.ante.dens τ)) i0, e0,
    ← M.integral_rect (h := fun τ θ => (θ - c) * K.q τ θ * (M.dens τ θ * M.ante.dens τ)) i1,
    ← M.integral_rect (h := fun τ θ => (1 - M.ante.cdf τ) * (K.q τ θ * M.dF τ θ)) i2]
  obtain ⟨hv, hU⟩ := proposition_11_4_payoff hM hq h
  have hUeq : ∀ τ ∈ M.anteSet, K.U M τ = K.U M M.ante.lo +
      ∫ s in M.ante.lo..τ, M.marg (K.q s) s := fun τ hτ => by
    rw [hU τ hτ]
    unfold SeqModel.marg
    rw [intervalIntegral.integral_neg]
    ring
  -- the expected utility of the buyer
  have iU : IntervalIntegrable (fun τ => K.U M τ * M.ante.dens τ) volume M.ante.lo M.ante.hi := by
    refine (M.ante.intervalIntegrable_dens).continuousOn_mul ?_
    exact (lemma_11_1 hM hq h).2.2.continuousOn
  have iR : IntervalIntegrable (fun τ => (∫ s in M.ante.lo..τ, M.marg (K.q s) s) *
      M.ante.dens τ) volume M.ante.lo M.ante.hi :=
    (M.ante.intervalIntegrable_dens).continuousOn_mul
      (intervalIntegral.continuousOn_primitive_interval' hv Set.left_mem_uIcc)
  have eU : ∫ τ in M.ante.lo..M.ante.hi, K.U M τ * M.ante.dens τ = K.U M M.ante.lo -
      ∫ τ in M.ante.lo..M.ante.hi, ∫ θ in M.lo..M.hi,
        (1 - M.ante.cdf τ) * (K.q τ θ * M.dF τ θ) := by
    have e1 : ∫ τ in M.ante.lo..M.ante.hi, K.U M τ * M.ante.dens τ =
        ∫ τ in M.ante.lo..M.ante.hi, (K.U M M.ante.lo * M.ante.dens τ +
          (∫ s in M.ante.lo..τ, M.marg (K.q s) s) * M.ante.dens τ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le M.ante.lo_lt_hi.le] at hτ
      simp only [hUeq τ hτ, add_mul]
    rw [e1, intervalIntegral.integral_add (M.ante.intervalIntegrable_dens.const_mul _) iR,
      intervalIntegral.integral_const_mul, M.ante.integral_dens, mul_one,
      M.ante.integral_integral_eq hv, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [intervalIntegral.integral_const_mul, SeqModel.marg]
    ring
  have iS := M.intervalIntegrable_inner
    (h := fun τ θ => (θ - c) * K.q τ θ * (M.dens τ θ * M.ante.dens τ)) i1
  have eP : K.profit M c = ∫ τ in M.ante.lo..M.ante.hi,
      ((∫ θ in M.lo..M.hi, (θ - c) * K.q τ θ * (M.dens τ θ * M.ante.dens τ)) -
        K.U M τ * M.ante.dens τ) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le M.ante.lo_lt_hi.le] at hτ
    obtain ⟨j1, j2, j3⟩ := h.1.integral_t hq hτ
    have j4 := ((h.1.isRule hq hτ).intervalIntegrable_mul
      (M.intervalIntegrable_dens τ M.lo M.hi)).const_mul c
    have k1 : ∫ θ in M.lo..M.hi, (K.t τ θ - c * K.q τ θ) * M.dens τ θ =
        (∫ θ in M.lo..M.hi, K.t τ θ * M.dens τ θ) -
          ∫ θ in M.lo..M.hi, c * (K.q τ θ * M.dens τ θ) := by
      rw [← intervalIntegral.integral_sub j2 j4]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    have k2 : ∫ θ in M.lo..M.hi, (θ - c) * K.q τ θ * (M.dens τ θ * M.ante.dens τ) =
        ((∫ θ in M.lo..M.hi, θ * K.q τ θ * M.dens τ θ) -
          ∫ θ in M.lo..M.hi, c * (K.q τ θ * M.dens τ θ)) * M.ante.dens τ := by
      rw [← intervalIntegral.integral_sub j1 j4, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    simp only [k1, k2, j3]
    ring
  rw [eP, intervalIntegral.integral_sub iS iU, eU]
  ring

/-! ### Continuity of `ψ` and the cut-off -/

/-- The derivative `∂F/∂τ` is Lipschitz in `θ`, since `f` is Lipschitz in `τ`. -/
theorem SeqModel.IsPrinted.abs_dF_sub_le (hM : M.IsPrinted C) {τ θ θ' : ℝ} (hτ : τ ∈ M.anteSet)
    (hθ : θ ∈ M.postSet) (hθ' : θ' ∈ M.postSet) :
    |M.dF τ θ - M.dF τ θ'| ≤ C * |θ - θ'| := by
  have h1 := (hM.smooth.hasDerivWithinAt hτ hθ).sub (hM.smooth.hasDerivWithinAt hτ hθ')
  have hlip : ∀ s ∈ M.anteSet, |(M.F s θ - M.F s θ') - (M.F τ θ - M.F τ θ')| ≤
      C * |θ - θ'| * |s - τ| := by
    intro s hs
    have e : ∀ s, M.F s θ - M.F s θ' = ∫ x in θ'..θ, M.dens s x := fun s =>
      intervalIntegral.integral_interval_sub_left (M.intervalIntegrable_dens s _ _)
        (M.intervalIntegrable_dens s _ _)
    rw [e, e, ← intervalIntegral.integral_sub (M.intervalIntegrable_dens s _ _)
      (M.intervalIntegrable_dens τ _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * |s - τ|)
      fun x hx => ?_).trans (by linarith)
    have hx' : x ∈ M.postSet := Set.uIcc_subset_Icc hθ' hθ (Set.uIoc_subset_uIcc hx)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => M.dens s x)
      (fun y hy => (hM.dens_diff x hx' y hy).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hM.dens_bound y hy x hx')
      (convex_Icc M.ante.lo M.ante.hi) hτ hs
    simpa [Real.norm_eq_abs] using this
  have hne : (nhdsWithin τ (M.anteSet \ {τ})).NeBot := by
    rw [Set.sdiff_eq, Set.inter_comm, nhdsWithin_inter']
    exact uniqueDiffWithinAt_iff_accPt.1 (M.uniqueDiffOn_anteSet τ hτ)
  refine le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 h1).abs ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hpos : 0 < |s - τ| := abs_pos.2 (sub_ne_zero.2 hs.2)
  rw [slope_def_field, abs_div, div_le_iff₀ hpos]
  exact hlip s hs.1

/-- **`ψ` is continuous in `(τ, θ)`** (Börgers, p. 217), under the assumptions of p. 205 and
continuity of `g` and of `f(·|τ)`. -/
theorem claim_11_2_psi_continuous (hM : M.IsPrinted C) (hg : ContinuousOn M.ante.dens M.anteSet)
    (hf : ∀ τ ∈ M.anteSet, ContinuousOn (M.dens τ) M.postSet) :
    ContinuousOn (fun z : ℝ × ℝ => M.virt z.1 z.2) (M.anteSet ×ˢ M.postSet) := by
  have hC : 0 ≤ C := hM.smooth.nonneg
  have h1 : ContinuousOn (fun z : ℝ × ℝ => M.dens z.1 z.2) (M.anteSet ×ˢ M.postSet) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ C.toNNReal
      (fun τ hτ => hf τ hτ) fun θ hθ => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => M.dens s θ)
      (fun s hs => (hM.dens_diff θ hθ s hs).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hM.dens_bound s hs θ hθ)
      (convex_Icc M.ante.lo M.ante.hi) hy hx
    rw [Real.coe_toNNReal _ hC, dist_eq_norm, dist_eq_norm]
    exact this
  have h2 : ContinuousOn (fun z : ℝ × ℝ => M.dF z.1 z.2) (M.anteSet ×ˢ M.postSet) := by
    have : ContinuousOn (fun z : ℝ × ℝ => M.dF z.2 z.1) (M.postSet ×ˢ M.anteSet) := by
      refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ C.toNNReal
        (fun θ hθ => hM.continuous_dF θ hθ) fun τ hτ => LipschitzOnWith.of_dist_le_mul
          fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ hC, Real.dist_eq, Real.dist_eq]
      exact hM.abs_dF_sub_le hτ hx hy
    exact this.comp continuous_swap.continuousOn fun z hz => ⟨hz.2, hz.1⟩
  have h3 : ContinuousOn (fun z : ℝ × ℝ => (1 - M.ante.cdf z.1) / M.ante.dens z.1)
      (M.anteSet ×ˢ M.postSet) :=
    ((continuous_const.sub (M.continuous_ante_cdf.comp continuous_fst)).continuousOn).div
      (hg.comp continuous_fst.continuousOn fun z hz => hz.1)
      fun z hz => (M.ante.dens_pos _ hz.1).ne'
  exact continuous_snd.continuousOn.add
    (h3.mul (h2.div h1 fun z hz => (M.dens_pos _ _ hz.2).ne'))

/-- The cut-off `p(τ) = min {θ ∈ [lo, hi] | ψ(τ, θ) ≥ c}` (Börgers, p. 217, for `c = 0`). -/
noncomputable def SeqModel.cutoff (M : SeqModel) (c τ : ℝ) : ℝ :=
  sInf {θ ∈ M.postSet | c ≤ M.virt τ θ}

theorem SeqModel.cutoff_mem (M : SeqModel) {c : ℝ} (hc : c ≤ M.hi) (τ : ℝ) :
    M.cutoff c τ ∈ M.postSet := by
  have hb : BddBelow {θ ∈ M.postSet | c ≤ M.virt τ θ} := ⟨M.lo, fun _ h => h.1.1⟩
  have hh : M.hi ∈ {θ ∈ M.postSet | c ≤ M.virt τ θ} := ⟨M.hi_mem, by rwa [M.virt_hi]⟩
  exact ⟨le_csInf ⟨_, hh⟩ fun _ h => h.1.1, csInf_le hb hh⟩

theorem SeqModel.virt_lt_of_lt_cutoff {c τ θ : ℝ} (hθ : θ ∈ M.postSet)
    (h : θ < M.cutoff c τ) : M.virt τ θ < c := by
  by_contra hcon
  exact absurd (csInf_le ⟨M.lo, fun _ h => h.1.1⟩
    (show θ ∈ {θ ∈ M.postSet | c ≤ M.virt τ θ} from ⟨hθ, not_lt.1 hcon⟩)) (not_le.2 h)

theorem SeqModel.IsRegular.le_virt_of_cutoff_lt (hr : M.IsRegular) {c τ θ : ℝ} (hc : c ≤ M.hi)
    (hτ : τ ∈ M.anteSet) (hθ : θ ∈ M.postSet) (h : M.cutoff c τ < θ) : c ≤ M.virt τ θ := by
  obtain ⟨x, hx, hxθ⟩ := exists_lt_of_csInf_lt (s := {θ ∈ M.postSet | c ≤ M.virt τ θ})
    ⟨M.hi, M.hi_mem, by rwa [M.virt_hi]⟩ h
  exact hx.2.trans (hr.1 τ hτ hx.1 hθ hxθ.le)

/-- **The cut-off** (Börgers, p. 217). If `ψ(τ, ·)` is continuous then the minimum `p(τ)` exists.
Under Assumption 11.1 `ψ(τ, θ) ≥ c` for all `θ ≥ p(τ)` and `ψ(τ, θ) < c` for all `θ < p(τ)`. -/
theorem claim_11_2_cutoff {c : ℝ} (hc : c ≤ M.hi) {τ : ℝ} (hτ : τ ∈ M.anteSet)
    (hcont : ContinuousOn (M.virt τ) M.postSet) :
    IsLeast {θ ∈ M.postSet | c ≤ M.virt τ θ} (M.cutoff c τ) ∧
      (M.IsRegular → ∀ θ ∈ M.postSet, (c ≤ M.virt τ θ ↔ M.cutoff c τ ≤ θ)) := by
  have hcl : IsClosed {θ ∈ M.postSet | c ≤ M.virt τ θ} :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hb : BddBelow {θ ∈ M.postSet | c ≤ M.virt τ θ} := ⟨M.lo, fun _ h => h.1.1⟩
  have hmem := hcl.csInf_mem ⟨M.hi, M.hi_mem, by rwa [M.virt_hi]⟩ hb
  refine ⟨⟨hmem, fun θ hθ => csInf_le hb hθ⟩, fun hr θ hθ => ⟨fun h => csInf_le hb ⟨hθ, h⟩,
    fun h => ?_⟩⟩
  exact hmem.2.trans (hr.1 τ hτ hmem.1 hθ h)

/-- **The cut-off is decreasing in the ex ante type** under Assumption 11.1 (Börgers, p. 217). -/
theorem claim_11_2_cutoff_antitone (hr : M.IsRegular) {c : ℝ} (hc : c ≤ M.hi) :
    AntitoneOn (M.cutoff c) M.anteSet := by
  intro τ hτ τ' hτ' hle
  refine csInf_le_csInf ⟨M.lo, fun _ h => h.1.1⟩ ⟨M.hi, M.hi_mem, by rwa [M.virt_hi]⟩ ?_
  exact fun θ hθ => ⟨hθ.1, hθ.2.trans (hr.2 θ hθ.1 hτ hτ' hle)⟩

end Borgers.DynamicDesign
