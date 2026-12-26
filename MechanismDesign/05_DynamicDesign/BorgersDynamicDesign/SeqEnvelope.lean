/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqEnvelopeTools
import BorgersDynamicDesign.SeqLaw
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Sequential screening: envelope theorem and revenue equivalence

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 210-214, 216).

* `SeqModel.marg p τ = -∫ p(θ) ∂F(θ|τ)/∂τ dθ`: the marginal utility of a higher ex ante type
  under the allocation `p` for the ex post types.
* `proposition_11_3`: incentive compatibility with respect to `θ`.
* `claim_11_2_equation_11_3`: the corrected form of (11.3);
  `claim_11_2_equation_11_3_printed_false`.
* `lemma_11_1`: `U` is increasing and Lipschitz, hence absolutely continuous.
* `proposition_11_4_i`: at every interior point of differentiability `U'(τ) = marg (q τ) τ`;
  `proposition_11_4_i_ae`: `U` is differentiable almost everywhere;
  `proposition_11_4_i_countable`: everywhere except at countably many points, as the book says. The
  book's proof gives only "almost everywhere"; the stronger statement uses that `∂F/∂τ` is
  continuous in `τ`.
* `proposition_11_4_ii`, `proposition_11_4_payoff`, `proposition_11_5`, `proposition_11_7`.
* `claim_11_2_transfers_unique`: the allocation rule and `t(τ̲, θ̲)` determine all transfers.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

namespace SeqModel

variable (M : SeqModel)

/-- `-∫ p(θ) ∂F(θ|τ)/∂τ dθ`, the right side of the envelope formula of Proposition 11.4(i)
(Börgers, p. 212) for the allocation `p` of the ex post types. -/
noncomputable def marg (p : ℝ → ℝ) (τ : ℝ) : ℝ := -∫ θ in M.lo..M.hi, p θ * M.dF τ θ

variable {M} {C : ℝ}

/-- For every ex ante type, `∂F(·|τ)/∂τ` is measurable. -/
theorem IsSmooth.aestronglyMeasurable_dF_right (h : M.IsSmooth C) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    AEStronglyMeasurable (M.dF τ) (volume.restrict M.postSet) := by
  have hne : (nhdsWithin τ (M.anteSet \ {τ})).NeBot := by
    rw [Set.sdiff_eq, Set.inter_comm, nhdsWithin_inter']
    exact uniqueDiffWithinAt_iff_accPt.1 (M.uniqueDiffOn_anteSet τ hτ)
  refine (aemeasurable_of_tendsto_metrizable_ae (nhdsWithin τ (M.anteSet \ {τ}))
    (f := fun s θ => slope (fun s => M.F s θ) τ s) (fun s => ?_) ?_).aestronglyMeasurable
  · have : Measurable fun θ => (s - τ)⁻¹ * (M.F s θ - M.F τ θ) :=
      ((M.continuous_F s).measurable.sub (M.continuous_F τ).measurable).const_mul _
    exact this.aemeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact hasDerivWithinAt_iff_tendsto_slope.1 (h.hasDerivWithinAt hτ hθ)

theorem IsSmooth.intervalIntegrable_dF (h : M.IsSmooth C) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    IntervalIntegrable (M.dF τ) volume M.lo M.hi := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le M.lo_lt_hi.le]
  refine Integrable.of_bound (h.aestronglyMeasurable_dF_right hτ) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  exact h.bound τ hτ θ hθ

/-- An allocation of the ex post types: increasing with values in `[0, 1]`. -/
def IsRule (M : SeqModel) (p : ℝ → ℝ) : Prop :=
  MonotoneOn p M.postSet ∧ ∀ θ ∈ M.postSet, p θ ∈ Set.Icc (0 : ℝ) 1

theorem IsRule.intervalIntegrable {p : ℝ → ℝ} (hp : M.IsRule p) :
    IntervalIntegrable p volume M.lo M.hi :=
  MonotoneOn.intervalIntegrable (by rw [Set.uIcc_of_le M.lo_lt_hi.le]; exact hp.1)

theorem IsRule.intervalIntegrable_mul {p w : ℝ → ℝ} (hp : M.IsRule p)
    (hw : IntervalIntegrable w volume M.lo M.hi) :
    IntervalIntegrable (fun θ => p θ * w θ) volume M.lo M.hi := by
  have hp' := hp.intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le M.lo_lt_hi.le] at hw hp' ⊢
  refine hw.bdd_mul (c := 1) hp'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.2 θ hθ).1]
  exact (hp.2 θ hθ).2

theorem aestronglyMeasurable_uIoc {w : ℝ → ℝ} (hw : IntervalIntegrable w volume M.lo M.hi) :
    AEStronglyMeasurable w (volume.restrict (Set.uIoc M.lo M.hi)) := by
  rw [Set.uIoc_of_le M.lo_lt_hi.le]
  exact hw.aestronglyMeasurable

theorem IsSmooth.abs_marg_le (h : M.IsSmooth C) {p : ℝ → ℝ} (hp : M.IsRule p) {τ : ℝ}
    (hτ : τ ∈ M.anteSet) : |M.marg p τ| ≤ C * (M.hi - M.lo) := by
  have key : ‖∫ θ in M.lo..M.hi, p θ * M.dF τ θ‖ ≤ C * |M.hi - M.lo| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [Set.uIoc_of_le M.lo_lt_hi.le] at hθ
    have hθ' := Set.Ioc_subset_Icc_self hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.2 θ hθ').1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp.2 θ hθ').2).trans (h.bound τ hτ θ hθ')
  rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 M.lo_lt_hi), ← abs_neg] at key

theorem IsSmooth.marg_nonneg (h : M.IsSmooth C) {p : ℝ → ℝ} (hp : M.IsRule p) {τ : ℝ}
    (hτ : τ ∈ M.anteSet) : 0 ≤ M.marg p τ := by
  rw [marg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg M.lo_lt_hi.le fun θ hθ => ?_
  exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hp.2 θ hθ).1 (h.dF_nonpos hτ hθ))

/-- By first-order stochastic dominance a larger allocation gives a larger marginal utility. -/
theorem IsSmooth.marg_mono (h : M.IsSmooth C) {p p' : ℝ → ℝ} (hp : M.IsRule p)
    (hp' : M.IsRule p') {τ : ℝ} (hτ : τ ∈ M.anteSet) (hle : ∀ θ ∈ M.postSet, p θ ≤ p' θ) :
    M.marg p τ ≤ M.marg p' τ := by
  refine neg_le_neg (intervalIntegral.integral_mono_on M.lo_lt_hi.le
    (hp'.intervalIntegrable_mul (h.intervalIntegrable_dF hτ))
    (hp.intervalIntegrable_mul (h.intervalIntegrable_dF hτ)) fun θ hθ => ?_)
  exact mul_le_mul_of_nonpos_right (hle θ hθ) (h.dF_nonpos hτ hθ)

/-- `∫ p(θ) (1 - F(θ|τ)) dθ`, the expected surplus of type `τ` over the lowest ex post type. -/
noncomputable def surplus (M : SeqModel) (p : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ θ in M.lo..M.hi, p θ * (1 - M.F τ θ)

theorem intervalIntegrable_one_sub_F (τ : ℝ) :
    IntervalIntegrable (fun θ => 1 - M.F τ θ) volume M.lo M.hi :=
  (continuous_const.sub (M.continuous_F τ)).intervalIntegrable _ _

theorem surplus_sub {p : ℝ → ℝ} (hp : M.IsRule p) (τ τ' : ℝ) :
    M.surplus p τ - M.surplus p τ' = ∫ θ in M.lo..M.hi, p θ * (M.F τ' θ - M.F τ θ) := by
  rw [surplus, surplus, ← intervalIntegral.integral_sub
    (hp.intervalIntegrable_mul (intervalIntegrable_one_sub_F τ))
    (hp.intervalIntegrable_mul (intervalIntegrable_one_sub_F τ'))]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  ring

/-- Integration by parts (Börgers, p. 211). -/
theorem surplus_eq {p : ℝ → ℝ} (hp : M.IsRule p) (τ : ℝ) :
    M.surplus p τ = ∫ θ in M.lo..M.hi, (∫ x in M.lo..θ, p x) * M.dens τ θ :=
  ((M.post τ).integral_integral_eq hp.intervalIntegrable).symm

theorem IsSmooth.surplus_mono (h : M.IsSmooth C) {p : ℝ → ℝ} (hp : M.IsRule p) :
    MonotoneOn (M.surplus p) M.anteSet := by
  intro τ hτ τ' hτ' hle
  rw [← sub_nonneg, surplus_sub hp]
  refine intervalIntegral.integral_nonneg M.lo_lt_hi.le fun θ hθ => ?_
  exact mul_nonneg (hp.2 θ hθ).1 (sub_nonneg.2 (h.antitoneOn_F hθ hτ hτ' hle))

theorem IsSmooth.abs_surplus_sub_le (h : M.IsSmooth C) {p : ℝ → ℝ} (hp : M.IsRule p) {τ τ' : ℝ}
    (hτ : τ ∈ M.anteSet) (hτ' : τ' ∈ M.anteSet) :
    |M.surplus p τ - M.surplus p τ'| ≤ C * (M.hi - M.lo) * |τ - τ'| := by
  have h1 : ‖∫ θ in M.lo..M.hi, p θ * (M.F τ' θ - M.F τ θ)‖ ≤ C * |τ - τ'| * |M.hi - M.lo| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [Set.uIoc_of_le M.lo_lt_hi.le] at hθ
    have hθ' := Set.Ioc_subset_Icc_self hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.2 θ hθ').1, abs_sub_comm τ τ']
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp.2 θ hθ').2).trans
      (h.abs_F_sub_le hθ' hτ' hτ)
  rw [surplus_sub hp, ← Real.norm_eq_abs]
  rw [abs_of_pos (sub_pos.2 M.lo_lt_hi)] at h1
  linarith

/-- **Equation (11.5)** (Börgers, p. 213): differentiation under the integral. -/
theorem IsSmooth.hasDerivAt_surplus (h : M.IsSmooth C) {p : ℝ → ℝ} (hp : M.IsRule p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo M.ante.lo M.ante.hi) : HasDerivAt (M.surplus p) (M.marg p τ) τ := by
  have hsub : ∀ θ ∈ Set.uIoc M.lo M.hi, θ ∈ M.postSet := fun θ hθ => by
    rw [Set.uIoc_of_le M.lo_lt_hi.le] at hθ
    exact Set.Ioc_subset_Icc_self hθ
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := M.lo) (b := M.hi) (F := fun s θ => p θ * (1 - M.F s θ))
    (F' := fun s θ => p θ * -M.dF s θ) (bound := fun _ => C) (x₀ := τ)
    (Ioo_mem_nhds hτ.1 hτ.2)
    (Filter.Eventually.of_forall fun s =>
      aestronglyMeasurable_uIoc (hp.intervalIntegrable_mul (intervalIntegrable_one_sub_F s)))
    (hp.intervalIntegrable_mul (intervalIntegrable_one_sub_F τ))
    (aestronglyMeasurable_uIoc (hp.intervalIntegrable_mul
      (h.intervalIntegrable_dF (Set.Ioo_subset_Icc_self hτ)).neg))
    (Filter.Eventually.of_forall fun θ hθ s hs => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hp.2 θ (hsub θ hθ)).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hp.2 θ (hsub θ hθ)).2).trans
        (h.bound s (Set.Ioo_subset_Icc_self hs) θ (hsub θ hθ)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ s hs =>
      ((h.hasDerivAt hs (hsub θ hθ)).const_sub 1).const_mul (p θ))
  have e : M.marg p τ = ∫ θ in M.lo..M.hi, p θ * -M.dF τ θ := by
    rw [marg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  rw [e]
  exact key.2

/-- The expected surplus is the integral of the marginal utility. -/
theorem IsSmooth.integral_marg (h : M.IsSmooth C) {p : ℝ → ℝ} (hp : M.IsRule p) :
    IntervalIntegrable (M.marg p) volume M.ante.lo M.ante.hi ∧
      ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet,
        ∫ s in τ..τ', M.marg p s = M.surplus p τ' - M.surplus p τ :=
  (envelope_lipschitz_ftc M.ante.lo_lt_hi.le (fun _ hx _ hy => h.abs_surplus_sub_le hp hx hy)
    fun _ hx _ => (h.hasDerivAt_surplus hp hx).deriv).2

end SeqModel

variable {K : SeqMechanism} {M : SeqModel} {C : ℝ}

/-- **Proposition 11.3** (Börgers, p. 210). A direct mechanism is incentive compatible with respect
to the ex post type iff for every ex ante type `τ` (i) `q(τ, ·)` is increasing, (ii) `u(τ, ·)` is
absolutely continuous, differentiable except in at most countably many points, and `∂u/∂θ = q` at
every interior point of differentiability, and (iii) the transfers satisfy the formula of
Lemma 2.4. At the two ends the equation in (ii) can fail
(`Borgers.Screening.lemma_2_2_printed_false`). -/
theorem proposition_11_3 (hq : K.IsUnitAlloc M) : K.IsICPost M ↔ ∀ τ ∈ M.anteSet,
    MonotoneOn (K.q τ) M.postSet ∧
    (AbsolutelyContinuousOnInterval (K.u τ) M.lo M.hi ∧
      {θ ∈ M.postSet | ¬DifferentiableAt ℝ (K.u τ) θ}.Countable ∧
      ∀ θ ∈ Set.Ioo M.lo M.hi, DifferentiableAt ℝ (K.u τ) θ → deriv (K.u τ) θ = K.q τ θ) ∧
    ∀ θ ∈ M.postSet, K.t τ θ =
      K.t τ M.lo + (θ * K.q τ θ - M.lo * K.q τ M.lo) - ∫ x in M.lo..θ, K.q τ x := by
  refine ⟨fun h τ hτ => ?_, fun h τ hτ => ?_⟩
  · have hs : (K.slice τ).IsIC (Set.Icc M.lo M.hi) := h τ hτ
    obtain ⟨-, -, h3, h4⟩ := Screening.lemma_2_2 hs (hq τ hτ)
    refine ⟨hs.monotoneOn_q, ⟨?_, h3, h4⟩, fun θ hθ => Screening.lemma_2_4 hs θ hθ⟩
    refine (envelope_lipschitz_ftc (W := K.u τ) (L := 1) M.lo_lt_hi.le (fun x hx y hy => ?_) h4).1
    obtain ⟨b1, b2⟩ := hs.payoff_slope_bounds hy hx
    change (x - y) * K.q τ y ≤ K.u τ x - K.u τ y at b1
    change K.u τ x - K.u τ y ≤ (x - y) * K.q τ x at b2
    have q1 := hq τ hτ x hx
    have q2 := hq τ hτ y hy
    rw [one_mul, abs_le]
    rcases le_total y x with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
      constructor <;> nlinarith [q1.1, q1.2, q2.1, q2.2]
    · rw [abs_of_nonpos (sub_nonpos.2 hxy)]
      constructor <;> nlinarith [q1.1, q1.2, q2.1, q2.2]
  · exact (Screening.proposition_2_2 (K.slice τ) M.lo M.hi).2 ⟨(h τ hτ).1, (h τ hτ).2.2⟩

namespace SeqMechanism

theorem IsICPost.isRule (h : K.IsICPost M) (hq : K.IsUnitAlloc M) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    M.IsRule (K.q τ) := ⟨h.monotoneOn_q hτ, hq τ hτ⟩

/-- `Û(τ'|τ) = u(τ', lo) + ∫ q(τ', θ) (1 - F(θ|τ)) dθ`. -/
theorem IsICPost.Uhat_eq (h : K.IsICPost M) (hq : K.IsUnitAlloc M) {τ' : ℝ}
    (hτ' : τ' ∈ M.anteSet) (τ : ℝ) :
    K.Uhat M τ' τ = K.u τ' M.lo + M.surplus (K.q τ') τ := by
  have hr := h.isRule hq hτ'
  have hc : IntervalIntegrable (fun θ => (∫ x in M.lo..θ, K.q τ' x) * M.dens τ θ)
      volume M.lo M.hi := by
    refine (M.intervalIntegrable_dens τ _ _).continuousOn_mul ?_
    exact intervalIntegral.continuousOn_primitive_interval' hr.intervalIntegrable
      Set.left_mem_uIcc
  rw [SeqModel.surplus_eq hr, ← mul_one (K.u τ' M.lo), ← M.integral_dens τ,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((M.intervalIntegrable_dens τ _ _).const_mul _) hc]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
  rw [h.u_eq hτ' hθ, add_mul]

end SeqMechanism

/-- **Equation (11.3), corrected** (Börgers, p. 211). `Û(τ'|τ)` is the integral of
`q(τ', θ) [1 - F(θ|τ)]` plus the utility `u(τ', lo)` of the lowest ex post type, which the book
omits. The omission does not matter for the proofs, which use differences only. -/
theorem claim_11_2_equation_11_3 (h : K.IsICPost M) (hq : K.IsUnitAlloc M) :
    ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, K.Uhat M τ' τ =
      K.u τ' M.lo + ∫ θ in M.lo..M.hi, K.q τ' θ * (1 - M.F τ θ) :=
  fun τ _ _ hτ' => h.Uhat_eq hq hτ' τ

/-- **Equation (11.3) as printed is false** (Börgers, p. 211), in every model: never selling the
good and always charging `1` is incentive compatible and gives `Û(τ'|τ) = -1`, but the printed
right side is zero. -/
theorem claim_11_2_equation_11_3_printed_false (M : SeqModel) :
    ∃ K : SeqMechanism, K.IsUnitAlloc M ∧ K.IsIC M ∧ ∀ τ τ', K.Uhat M τ' τ ≠
      ∫ θ in M.lo..M.hi, K.q τ' θ * (1 - M.F τ θ) := by
  have hU : ∀ τ τ', (⟨fun _ _ => 0, fun _ _ => 1⟩ : SeqMechanism).Uhat M τ' τ = -1 := by
    intro τ τ'
    simp [SeqMechanism.Uhat, SeqMechanism.u, M.integral_dens]
  refine ⟨⟨fun _ _ => 0, fun _ _ => 1⟩, fun _ _ _ _ => by simp, ?_, fun τ τ' => ?_⟩
  · refine proposition_11_2.2 ⟨fun τ _ θ _ θ' _ => by simp [SeqMechanism.u], fun τ _ τ' _ => ?_⟩
    rw [SeqMechanism.U, hU, hU]
  · rw [hU]
    simp

namespace SeqMechanism

theorem IsIC.U_sub_ge (h : K.IsIC M) (hq : K.IsUnitAlloc M) {τ τ' : ℝ} (hτ : τ ∈ M.anteSet)
    (hτ' : τ' ∈ M.anteSet) :
    M.surplus (K.q τ') τ - M.surplus (K.q τ') τ' ≤ K.U M τ - K.U M τ' := by
  have h1 := (proposition_11_2.1 h).2 τ hτ τ' hτ'
  have e1 := h.1.Uhat_eq hq hτ' τ
  have e2 : K.U M τ' = _ := h.1.Uhat_eq hq hτ' τ'
  linarith

/-- **Equation (11.4)** (Börgers, p. 211): `U` is Lipschitz with the constant `C (hi - lo)`. -/
theorem IsIC.abs_U_sub_le (h : K.IsIC M) (hq : K.IsUnitAlloc M) (hM : M.IsSmooth C) {τ τ' : ℝ}
    (hτ : τ ∈ M.anteSet) (hτ' : τ' ∈ M.anteSet) :
    |K.U M τ - K.U M τ'| ≤ C * (M.hi - M.lo) * |τ - τ'| := by
  have h1 := h.U_sub_ge hq hτ hτ'
  have h2 := h.U_sub_ge hq hτ' hτ
  have b1 := hM.abs_surplus_sub_le (h.1.isRule hq hτ') hτ hτ'
  have b2 := hM.abs_surplus_sub_le (h.1.isRule hq hτ) hτ' hτ
  rw [abs_sub_comm τ' τ] at b2
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b2.1]

end SeqMechanism

/-- **Lemma 11.1** (Börgers, pp. 211-212). In an incentive compatible direct mechanism the expected
utility `U` of the ex ante type is increasing, Lipschitz with the constant `C (hi - lo)` (11.4),
and absolutely continuous. -/
theorem lemma_11_1 (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (h : K.IsIC M) :
    MonotoneOn (K.U M) M.anteSet ∧
      (∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet,
        |K.U M τ - K.U M τ'| ≤ C * (M.hi - M.lo) * |τ - τ'|) ∧
      AbsolutelyContinuousOnInterval (K.U M) M.ante.lo M.ante.hi := by
  refine ⟨fun τ hτ τ' hτ' hle => ?_, fun τ hτ τ' hτ' => h.abs_U_sub_le hq hM hτ hτ', ?_⟩
  · have h1 := h.U_sub_ge hq hτ' hτ
    have h2 := hM.surplus_mono (h.1.isRule hq hτ) hτ hτ' hle
    linarith
  · exact (envelope_lipschitz_ftc (w := deriv (K.U M)) M.ante.lo_lt_hi.le
      (fun _ hx _ hy => h.abs_U_sub_le hq hM hx hy) fun _ _ _ => rfl).1

/-- **Proposition 11.4(i)**, the envelope formula (Börgers, pp. 212-213): at every interior ex ante
type `τ` where `U` is differentiable, `U'(τ) = ∂Û(τ|τ)/∂τ = -∫ q(τ, θ) ∂F(θ|τ)/∂τ dθ`. -/
theorem proposition_11_4_i (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (h : K.IsIC M) :
    ∀ τ ∈ Set.Ioo M.ante.lo M.ante.hi, DifferentiableAt ℝ (K.U M) τ →
      HasDerivAt (fun s => K.Uhat M τ s) (deriv (K.U M) τ) τ ∧
      deriv (K.U M) τ = -∫ θ in M.lo..M.hi, K.q τ θ * M.dF τ θ := by
  intro τ hτ hd
  have hτ' := Set.Ioo_subset_Icc_self hτ
  have h0 : HasDerivAt (fun s => K.Uhat M τ s) (M.marg (K.q τ) τ) τ := by
    have := (hM.hasDerivAt_surplus (h.1.isRule hq hτ') hτ).const_add (K.u τ M.lo)
    exact this.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => h.1.Uhat_eq hq hτ' s)
  have h1 := hd.hasDerivAt.sub h0
  have h2 : IsLocalMin (fun s => K.U M s - K.Uhat M τ s) τ := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    have := (proposition_11_2.1 h).2 s (Set.Ioo_subset_Icc_self hs) τ hτ'
    change K.U M τ - K.U M τ ≤ _
    linarith
  have h3 := h2.hasDerivAt_eq_zero h1
  have h4 : deriv (K.U M) τ = M.marg (K.q τ) τ := by linarith
  exact ⟨by rwa [h4], h4⟩

/-- **Proposition 11.4(i)**, differentiability almost everywhere: what the book's proof shows
(Börgers, p. 213). Continuity of `∂F/∂τ` in `τ` is not needed for this. -/
theorem proposition_11_4_i_ae (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (h : K.IsIC M) :
    ∀ᵐ τ, τ ∈ M.anteSet → DifferentiableAt ℝ (K.U M) τ := by
  have := (lemma_11_1 hM hq h).2.2.ae_differentiableAt
  rwa [Set.uIcc_of_le M.ante.lo_lt_hi.le] at this

/-- **Proposition 11.4(i)**, differentiability except in at most countably many points, as printed
(Börgers, p. 212). The book's proof gives "almost everywhere" only. The set is countable because
the functions `Û(τ'|·)` have derivatives that are continuous uniformly in `τ'`. -/
theorem proposition_11_4_i_countable (hM : M.IsSmooth C) (hc : M.HasContinuousDF)
    (hq : K.IsUnitAlloc M) (h : K.IsIC M) :
    {τ ∈ M.anteSet | ¬DifferentiableAt ℝ (K.U M) τ}.Countable := by
  have key : {τ ∈ Set.Ioo M.ante.lo M.ante.hi |
      ¬HasDerivAt (K.U M) (M.marg (K.q τ) τ) τ}.Countable := by
    refine envelope_countable (v := fun s => M.marg (K.q s) s) fun τ hτ ε hε => ?_
    have hτ' := Set.Ioo_subset_Icc_self hτ
    -- the distance of `∂F/∂τ` at two nearby types is small on average
    have hint : ∀ x ∈ Set.Ioo M.ante.lo M.ante.hi, IntervalIntegrable
        (fun θ => |M.dF x θ - M.dF τ θ|) volume M.lo M.hi := fun x hx =>
      ((hM.intervalIntegrable_dF (Set.Ioo_subset_Icc_self hx)).sub
        (hM.intervalIntegrable_dF hτ')).abs
    have hlim : Filter.Tendsto (fun x => ∫ θ in M.lo..M.hi, |M.dF x θ - M.dF τ θ|) (nhds τ)
        (nhds (∫ θ in M.lo..M.hi, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * C) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with x hx
        exact SeqModel.aestronglyMeasurable_uIoc (hint x hx)
      · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with x hx
        refine Filter.Eventually.of_forall fun θ hθ => ?_
        rw [Set.uIoc_of_le M.lo_lt_hi.le] at hθ
        have hθ' := Set.Ioc_subset_Icc_self hθ
        have b1 := hM.bound x (Set.Ioo_subset_Icc_self hx) θ hθ'
        have b2 := hM.bound τ hτ' θ hθ'
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith)
      · refine Filter.Eventually.of_forall fun θ hθ => ?_
        rw [Set.uIoc_of_le M.lo_lt_hi.le] at hθ
        have c1 : ContinuousAt (fun x => M.dF x θ) τ :=
          (hc θ (Set.Ioc_subset_Icc_self hθ)).continuousAt (Icc_mem_nhds hτ.1 hτ.2)
        have c2 := (c1.sub (continuousAt_const (y := M.dF τ θ))).abs
        simpa [ContinuousAt] using c2
    rw [intervalIntegral.integral_zero] at hlim
    have hev := (hlim.eventually_lt_const (half_pos hε)).and (Ioo_mem_nhds hτ.1 hτ.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun s r hs hr => ?_⟩
    have hs2 := hball (y := s) (by rwa [Real.dist_eq])
    have hr2 := hball (y := r) (by rwa [Real.dist_eq])
    have hsI := Set.Ioo_subset_Icc_self hs2.2
    have hrI := Set.Ioo_subset_Icc_self hr2.2
    have hrule := h.1.isRule hq hsI
    have h1 := h.U_sub_ge hq hrI hsI
    rcases eq_or_ne s r with rfl | hne
    · simp
    -- the mean value theorem for `Û(s|·)`
    have hmv : ∃ x, |x - τ| < δ ∧
        M.surplus (K.q s) r - M.surplus (K.q s) s = M.marg (K.q s) x * (r - s) := by
      have hin : ∀ x, min s r ≤ x → x ≤ max s r → |x - τ| < δ := fun x hx1 hx2 => by
        rw [abs_lt] at hs hr ⊢
        constructor
        · rcases min_le_iff.1 hx1 with h' | h' <;> linarith [hs.1, hr.1]
        · rcases le_max_iff.1 hx2 with h' | h' <;> linarith [hs.2, hr.2]
      have hdiff : ∀ x, min s r ≤ x → x ≤ max s r →
          HasDerivAt (M.surplus (K.q s)) (M.marg (K.q s) x) x := fun x hx1 hx2 =>
        hM.hasDerivAt_surplus hrule (hball (by rw [Real.dist_eq]; exact hin x hx1 hx2)).2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (M.surplus (K.q s)) (M.marg (K.q s)) hlt
          (fun x hx => (hdiff x (by simp [hlt.le, hx.1])
            (by simp [hx.2])).continuousAt.continuousWithinAt)
          fun x hx => hdiff x (by simp [hx.1.le]) (by simp [hx.2.le])
        refine ⟨x, hin x (by simp [hx.1.le]) (by simp [hx.2.le]), ?_⟩
        rw [he, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      · obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (M.surplus (K.q s)) (M.marg (K.q s)) hlt
          (fun x hx => (hdiff x (by simp [hx.1])
            (by simp [hx.2])).continuousAt.continuousWithinAt)
          fun x hx => hdiff x (by simp [hx.1.le]) (by simp [hx.2.le])
        refine ⟨x, hin x (by simp [hx.1.le]) (by simp [hx.2.le]), ?_⟩
        rw [he, div_mul_eq_mul_div, eq_div_iff (sub_pos.2 hlt).ne']
        ring
    obtain ⟨x, hx, hxe⟩ := hmv
    have hx2 := hball (y := x) (by rwa [Real.dist_eq])
    have hxI := Set.Ioo_subset_Icc_self hx2.2
    have hclose : |M.marg (K.q s) x - M.marg (K.q s) s| ≤ ε := by
      have i1 := hrule.intervalIntegrable_mul (hM.intervalIntegrable_dF hxI)
      have i2 := hrule.intervalIntegrable_mul (hM.intervalIntegrable_dF hsI)
      have e : M.marg (K.q s) x - M.marg (K.q s) s =
          ∫ θ in M.lo..M.hi, K.q s θ * (M.dF s θ - M.dF x θ) := by
        simp only [mul_sub]
        rw [intervalIntegral.integral_sub i2 i1, SeqModel.marg, SeqModel.marg]
        ring
      rw [e]
      refine (intervalIntegral.abs_integral_le_integral_abs M.lo_lt_hi.le).trans ?_
      have hle : ∫ θ in M.lo..M.hi, |K.q s θ * (M.dF s θ - M.dF x θ)| ≤
          ∫ θ in M.lo..M.hi, (|M.dF s θ - M.dF τ θ| + |M.dF x θ - M.dF τ θ|) := by
        refine intervalIntegral.integral_mono_on M.lo_lt_hi.le ?_
          ((hint s hs2.2).add (hint x hx2.2)) fun θ hθ => ?_
        · exact (hrule.intervalIntegrable_mul ((hM.intervalIntegrable_dF hsI).sub
            (hM.intervalIntegrable_dF hxI))).abs
        · rw [abs_mul, abs_of_nonneg (hrule.2 θ hθ).1]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hrule.2 θ hθ).2).trans ?_
          have := abs_sub_le (M.dF s θ) (M.dF τ θ) (M.dF x θ)
          rwa [abs_sub_comm (M.dF τ θ) (M.dF x θ)] at this
      rw [intervalIntegral.integral_add (hint s hs2.2) (hint x hx2.2)] at hle
      linarith [hs2.1, hx2.1]
    have h2 : -(ε * |r - s|) ≤ (M.marg (K.q s) x - M.marg (K.q s) s) * (r - s) := by
      have := neg_abs_le ((M.marg (K.q s) x - M.marg (K.q s) s) * (r - s))
      rw [abs_mul] at this
      have h3 := mul_le_mul_of_nonneg_right hclose (abs_nonneg (r - s))
      linarith
    rw [hxe] at h1
    linarith
  refine ((key.insert M.ante.lo).insert M.ante.hi).mono ?_
  rintro τ ⟨hτ, hd⟩
  by_cases h1 : τ = M.ante.hi
  · exact Or.inl h1
  by_cases h2 : τ = M.ante.lo
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr ⟨⟨lt_of_le_of_ne hτ.1 (Ne.symm h2), lt_of_le_of_ne hτ.2 h1⟩,
    fun h' => hd h'.differentiableAt⟩)

/-- `U` is the integral of the envelope formula (Börgers, p. 213):
`U(τ) = U(τ̲) - ∫_{τ̲}^{τ} ∫ q(s, θ) ∂F(θ|s)/∂τ dθ ds`. The inner integral is integrable in `s`,
although `q` is not assumed to be measurable in the ex ante type. -/
theorem proposition_11_4_payoff (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (h : K.IsIC M) :
    IntervalIntegrable (fun s => M.marg (K.q s) s) volume M.ante.lo M.ante.hi ∧
      ∀ τ ∈ M.anteSet, K.U M τ = K.U M M.ante.lo -
        ∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, K.q s θ * M.dF s θ := by
  obtain ⟨-, h1, h2⟩ := envelope_lipschitz_ftc (W := K.U M) (w := fun s => M.marg (K.q s) s)
    M.ante.lo_lt_hi.le (fun _ hx _ hy => h.abs_U_sub_le hq hM hx hy)
    fun x hx hd => (proposition_11_4_i hM hq h x hx hd).2
  refine ⟨h1, fun τ hτ => ?_⟩
  have := h2 _ M.ante_lo_mem τ hτ
  unfold SeqModel.marg at this
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- `U(τ)` is expected surplus minus the expected payment. -/
theorem SeqMechanism.IsICPost.integral_t (h : K.IsICPost M) (hq : K.IsUnitAlloc M) {τ : ℝ}
    (hτ : τ ∈ M.anteSet) :
    IntervalIntegrable (fun θ => θ * K.q τ θ * M.dens τ θ) volume M.lo M.hi ∧
    IntervalIntegrable (fun θ => K.t τ θ * M.dens τ θ) volume M.lo M.hi ∧
    ∫ θ in M.lo..M.hi, K.t τ θ * M.dens τ θ =
      (∫ θ in M.lo..M.hi, θ * K.q τ θ * M.dens τ θ) - K.U M τ := by
  have i1 : IntervalIntegrable (fun θ => θ * K.q τ θ * M.dens τ θ) volume M.lo M.hi := by
    have := ((h.isRule hq hτ).intervalIntegrable_mul (M.intervalIntegrable_dens τ _ _)
      ).mul_continuousOn (g := fun θ => θ) continuousOn_id
    refine this.congr fun θ _ => ?_
    ring
  have i2 := h.intervalIntegrable_u hτ τ
  have e : ∀ θ, K.t τ θ * M.dens τ θ = θ * K.q τ θ * M.dens τ θ - K.u τ θ * M.dens τ θ := by
    intro θ
    unfold SeqMechanism.u
    ring
  refine ⟨i1, ?_, ?_⟩
  · simp only [e]
    exact i1.sub i2
  · simp only [e]
    rw [intervalIntegral.integral_sub i1 i2]
    rfl

/-- **Proposition 11.4(ii)** (Börgers, pp. 212-213). The expected transfer of every ex ante type is
determined by the allocation rule and the expected utility of the lowest ex ante type. -/
theorem proposition_11_4_ii (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (h : K.IsIC M) :
    ∀ τ ∈ M.anteSet, ∫ θ in M.lo..M.hi, K.t τ θ * M.dens τ θ =
      (∫ θ in M.lo..M.hi, θ * K.q τ θ * M.dens τ θ) +
      (∫ θ in M.lo..M.hi, (K.t M.ante.lo θ - θ * K.q M.ante.lo θ) * M.dens M.ante.lo θ) +
      ∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, K.q s θ * M.dF s θ := by
  intro τ hτ
  have h1 := (proposition_11_4_payoff hM hq h).2 τ hτ
  have h2 := (h.1.integral_t hq hτ).2.2
  have h3 : ∫ θ in M.lo..M.hi, (K.t M.ante.lo θ - θ * K.q M.ante.lo θ) * M.dens M.ante.lo θ =
      -K.U M M.ante.lo := by
    rw [SeqMechanism.U, SeqMechanism.Uhat, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [SeqMechanism.u]
    ring
  rw [h2, h3, h1]
  ring

/-- The function `t₀` of Proposition 11.5 (Börgers, p. 214), for the allocation rule `q` and the
transfer `c = t(τ̲, θ̲)`. -/
noncomputable def SeqModel.fee (M : SeqModel) (q : ℝ → ℝ → ℝ) (c τ : ℝ) : ℝ :=
  c - M.lo * q M.ante.lo M.lo +
    (∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, q s θ * M.dF s θ) +
    ∫ θ in M.lo..M.hi, ∫ x in M.lo..θ,
      (q τ x * M.dens τ θ - q M.ante.lo x * M.dens M.ante.lo θ)

/-- The transfers of Proposition 11.5 (Börgers, p. 214), for the allocation rule `q` and the
transfer `c = t(τ̲, θ̲)`. -/
noncomputable def SeqModel.transfer (M : SeqModel) (q : ℝ → ℝ → ℝ) (c τ θ : ℝ) : ℝ :=
  M.fee q c τ + θ * q τ θ - ∫ x in M.lo..θ, q τ x

theorem SeqModel.fee_eq {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ)) (c : ℝ) {τ : ℝ}
    (hτ : τ ∈ M.anteSet) : M.fee q c τ = c - M.lo * q M.ante.lo M.lo +
      (∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, q s θ * M.dF s θ) +
      (M.surplus (q τ) τ - M.surplus (q M.ante.lo) M.ante.lo) := by
  have hi : ∀ τ ∈ M.anteSet, IntervalIntegrable
      (fun θ => (∫ x in M.lo..θ, q τ x) * M.dens τ θ) volume M.lo M.hi := fun τ hτ =>
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul
      (intervalIntegral.continuousOn_primitive_interval' (hq τ hτ).intervalIntegrable
        Set.left_mem_uIcc)
  have e : ∫ θ in M.lo..M.hi, ∫ x in M.lo..θ,
      (q τ x * M.dens τ θ - q M.ante.lo x * M.dens M.ante.lo θ) =
      M.surplus (q τ) τ - M.surplus (q M.ante.lo) M.ante.lo := by
    rw [M.surplus_eq (hq τ hτ), M.surplus_eq (hq _ M.ante_lo_mem),
      ← intervalIntegral.integral_sub (hi τ hτ) (hi _ M.ante_lo_mem)]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have hsub : Set.uIcc M.lo θ ⊆ Set.uIcc M.lo M.hi :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc hθ
    change ∫ x in M.lo..θ, (q τ x * M.dens τ θ - q M.ante.lo x * M.dens M.ante.lo θ) = _
    rw [intervalIntegral.integral_sub
      (((hq τ hτ).intervalIntegrable.mono_set hsub).mul_const _)
      (((hq _ M.ante_lo_mem).intervalIntegrable.mono_set hsub).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rw [fee, e]

/-- **Proposition 11.5** (Börgers, p. 214). In an incentive compatible direct mechanism
`t(τ, θ) = t₀(τ) + θ q(τ, θ) - ∫_{lo}^{θ} q(τ, x) dx`, where `t₀` depends only on the allocation
rule and on `t(τ̲, θ̲)`. -/
theorem proposition_11_5 (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (h : K.IsIC M) :
    ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
      K.t τ θ = M.fee K.q (K.t M.ante.lo M.lo) τ + θ * K.q τ θ - ∫ x in M.lo..θ, K.q τ x := by
  intro τ hτ θ hθ
  have h1 := h.1.u_eq hτ hθ
  have h2 : K.U M τ = _ := h.1.Uhat_eq hq hτ τ
  have h3 : K.U M M.ante.lo = _ := h.1.Uhat_eq hq M.ante_lo_mem M.ante.lo
  have h4 := (proposition_11_4_payoff hM hq h).2 τ hτ
  rw [SeqModel.fee_eq (fun τ hτ => h.1.isRule hq hτ) _ hτ]
  unfold SeqMechanism.u at h1 h2 h3
  linarith

/-- Börgers, p. 214: given the allocation rule, incentive compatibility determines all transfers up
to the single number `t(τ̲, θ̲)`. (The book states this for types above the lowest ones.) -/
theorem claim_11_2_transfers_unique (hM : M.IsSmooth C) {K₁ K₂ : SeqMechanism}
    (hq : K₁.IsUnitAlloc M) (h₁ : K₁.IsIC M) (h₂ : K₂.IsIC M) (he : K₁.q = K₂.q)
    (ht : K₁.t M.ante.lo M.lo = K₂.t M.ante.lo M.lo) :
    ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K₁.t τ θ = K₂.t τ θ := by
  intro τ hτ θ hθ
  have hq₂ : K₂.IsUnitAlloc M := fun τ hτ θ hθ => by
    rw [← he]
    exact hq τ hτ θ hθ
  rw [proposition_11_5 hM hq h₁ τ hτ θ hθ, proposition_11_5 hM hq₂ h₂ τ hτ θ hθ, he, ht]

/-- **Proposition 11.7** (Börgers, pp. 215-216). An incentive compatible direct mechanism is
individually rational iff `U(τ̲) ≥ 0`. -/
theorem proposition_11_7 (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) (h : K.IsIC M) :
    K.IsIR M ↔ 0 ≤ K.U M M.ante.lo :=
  ⟨fun h' => h' _ M.ante_lo_mem, fun h' _ hτ =>
    h'.trans ((lemma_11_1 hM hq h).1 M.ante_lo_mem hτ hτ.1)⟩

/-- Börgers, p. 205: first-order stochastic dominance makes a higher ex ante type good news. The
expected valuation is increasing in the ex ante type. -/
theorem claim_11_2_good_news (hM : M.IsSmooth C) :
    MonotoneOn (fun τ => ∫ θ in M.lo..M.hi, θ * M.dens τ θ) M.anteSet := by
  set K : SeqMechanism := ⟨fun _ _ => 1, fun _ _ => 0⟩ with hK
  have hu : K.IsUnitAlloc M := fun _ _ _ _ => by simp [hK]
  have hp : K.IsICPost M := fun _ _ θ _ _ _ => by simp [hK, SeqMechanism.u]
  have e : ∀ τ, ∫ θ in M.lo..M.hi, θ * M.dens τ θ = K.Uhat M M.ante.lo τ := fun τ => by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [hK, SeqMechanism.u]
  intro τ hτ τ' hτ' hle
  simp only [e]
  rw [hp.Uhat_eq hu M.ante_lo_mem, hp.Uhat_eq hu M.ante_lo_mem]
  exact add_le_add le_rfl (hM.surplus_mono (hp.isRule hu M.ante_lo_mem) hτ hτ' hle)

end Borgers.DynamicDesign
