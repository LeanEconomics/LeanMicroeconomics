/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.SingleAgent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sequential screening: the model

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 205-210).

* `SeqModel`: the ex ante type `τ` has the distribution function `G` and the density `g > 0` on an
  interval (`SeqModel.ante`); given `τ` the ex post type `θ` has the distribution function `F(θ|τ)`
  (`SeqModel.F`) and the density `f(θ|τ) > 0` on `[lo, hi]` (`SeqModel.dens`), `0 ≤ lo < hi`.
  `SeqModel.dF` is the derivative of `F(θ|τ)` with respect to `τ`, one-sided at the two ends.
* `SeqModel.IsSmooth`: the part of the book's assumptions on `F` that the results need;
  `SeqModel.IsPrinted`: all the assumptions of p. 205.
* `SeqMechanism`: direct mechanisms `(q, t)` (Definition 11.1), with the ex post utility `u`, the
  expected utility `Uhat τ' τ` of type `τ` after the report `τ'`, and `U τ = Uhat τ τ`.
* `IsICPost` (11.1), `IsICAnte`, `IsIC` (Definition 11.2), `IsIR` (Definition 11.3) and
  `proposition_11_2`.
* `linModel a`: types in `[0, 1]`, `τ` uniform, `F(θ|τ) = θ + a τ (θ² - θ)`. For `0 < a < 1` it
  satisfies all assumptions (`linModel_isPrinted`); `a = 1` is the model of Problem 11.5(a).

Departures. The density is assumed to be jointly measurable. The conditional density is given for
every real `τ`; outside the support its values do not matter, and a family given only on the support
can be extended by its end values. The strict inequality `∂F/∂τ < 0` is
required for `θ` in the open interval only, as printed on p. 205: at the two ends `F` is constant in
`τ` (`SeqModel.dF_lo`, `SeqModel.dF_hi`). In Definition 11.2(ii) the reporting function ranges over
all functions for which the expected utility of the deviation exists.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-- **The model of Section 11.2.1** (Börgers, p. 205): the distribution of the ex ante type `τ`, the
support `[lo, hi]` of the ex post type `θ`, and the conditional density `dens τ θ = f(θ|τ)`. -/
structure SeqModel where
  ante : MWG.MechanismDesign.TypeDensity
  lo : ℝ
  hi : ℝ
  lo_nonneg : 0 ≤ lo
  lo_lt_hi : lo < hi
  dens : ℝ → ℝ → ℝ
  measurable_dens : Measurable (Function.uncurry dens)
  dens_pos : ∀ τ, ∀ θ ∈ Set.Icc lo hi, 0 < dens τ θ
  dens_eq_zero : ∀ τ θ, θ ∉ Set.Icc lo hi → dens τ θ = 0
  integral_dens : ∀ τ, ∫ θ in lo..hi, dens τ θ = 1

namespace SeqModel

variable (M : SeqModel)

/-- The set of ex ante types. -/
abbrev anteSet : Set ℝ := Set.Icc M.ante.lo M.ante.hi

/-- The set of ex post types. -/
abbrev postSet : Set ℝ := Set.Icc M.lo M.hi

/-- The distribution of the ex post type given the ex ante type `τ`. -/
noncomputable def post (τ : ℝ) : MWG.MechanismDesign.TypeDensity where
  lo := M.lo
  hi := M.hi
  lo_lt_hi := M.lo_lt_hi
  dens := M.dens τ
  measurable_dens := M.measurable_dens.comp measurable_prodMk_left
  dens_pos := M.dens_pos τ
  dens_eq_zero := M.dens_eq_zero τ
  integral_dens := M.integral_dens τ

/-- The conditional distribution function `F(θ|τ)`. -/
noncomputable def F (τ θ : ℝ) : ℝ := ∫ x in M.lo..θ, M.dens τ x

/-- The derivative `∂F(θ|τ)/∂τ` (one-sided at the lowest and the highest ex ante type). -/
noncomputable def dF (τ θ : ℝ) : ℝ := derivWithin (fun s => M.F s θ) M.anteSet τ

theorem post_cdf (τ θ : ℝ) : (M.post τ).cdf θ = M.F τ θ := rfl

theorem lo_mem : M.lo ∈ M.postSet := ⟨le_rfl, M.lo_lt_hi.le⟩

theorem hi_mem : M.hi ∈ M.postSet := ⟨M.lo_lt_hi.le, le_rfl⟩

theorem ante_lo_mem : M.ante.lo ∈ M.anteSet := ⟨le_rfl, M.ante.lo_lt_hi.le⟩

theorem ante_hi_mem : M.ante.hi ∈ M.anteSet := ⟨M.ante.lo_lt_hi.le, le_rfl⟩

theorem uniqueDiffOn_anteSet : UniqueDiffOn ℝ M.anteSet := uniqueDiffOn_Icc M.ante.lo_lt_hi

theorem dens_nonneg (τ θ : ℝ) : 0 ≤ M.dens τ θ := (M.post τ).dens_nonneg θ

theorem integrable_dens (τ : ℝ) : Integrable (M.dens τ) := (M.post τ).integrable_dens

theorem intervalIntegrable_dens (τ a b : ℝ) : IntervalIntegrable (M.dens τ) volume a b :=
  (M.integrable_dens τ).intervalIntegrable

theorem F_lo (τ : ℝ) : M.F τ M.lo = 0 := intervalIntegral.integral_same

theorem F_hi (τ : ℝ) : M.F τ M.hi = 1 := M.integral_dens τ

/-- `F(·|τ)` is increasing. -/
theorem monotone_F (τ : ℝ) : Monotone (M.F τ) := by
  intro x y hxy
  have h := intervalIntegral.integral_add_adjacent_intervals (M.intervalIntegrable_dens τ M.lo x)
    (M.intervalIntegrable_dens τ x y)
  have h' := intervalIntegral.integral_nonneg (μ := volume) hxy fun u _ => M.dens_nonneg τ u
  unfold F
  linarith

/-- `F(·|τ)` is strictly increasing on the support. -/
theorem strictMonoOn_F (τ : ℝ) : StrictMonoOn (M.F τ) M.postSet := by
  intro x hx y hy hxy
  have h := intervalIntegral.integral_add_adjacent_intervals (M.intervalIntegrable_dens τ M.lo x)
    (M.intervalIntegrable_dens τ x y)
  have h' : 0 < ∫ u in x..y, M.dens τ u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (M.intervalIntegrable_dens τ x y)
      (fun u hu => M.dens_pos τ u ⟨hx.1.trans hu.1.le, hu.2.le.trans hy.2⟩) hxy
  unfold F
  linarith

theorem F_mem (τ : ℝ) {θ : ℝ} (hθ : θ ∈ M.postSet) : M.F τ θ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← M.F_lo τ, ← M.F_hi τ]
  exact ⟨M.monotone_F τ hθ.1, M.monotone_F τ hθ.2⟩

theorem continuous_F (τ : ℝ) : Continuous (M.F τ) :=
  intervalIntegral.continuous_primitive (fun a b => M.intervalIntegrable_dens τ a b) _

theorem dF_lo (τ : ℝ) : M.dF τ M.lo = 0 := by
  have : (fun s => M.F s M.lo) = fun _ => 0 := funext fun s => M.F_lo s
  rw [dF, this, derivWithin_fun_const]
  rfl

theorem dF_hi (τ : ℝ) : M.dF τ M.hi = 0 := by
  have : (fun s => M.F s M.hi) = fun _ => 1 := funext fun s => M.F_hi s
  rw [dF, this, derivWithin_fun_const]
  rfl

/-- **The assumptions on `F` that the results need** (Börgers, p. 205): `F(θ|τ)` is differentiable
in `τ`, the derivative is bounded by `C`, and it is nonpositive (first-order stochastic dominance).
Continuity of the derivative and strict inequality are not required here. -/
structure IsSmooth (M : SeqModel) (C : ℝ) : Prop where
  diff : ∀ θ ∈ M.postSet, DifferentiableOn ℝ (fun τ => M.F τ θ) M.anteSet
  bound : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, |M.dF τ θ| ≤ C
  fosd : ∀ τ ∈ M.anteSet, ∀ θ ∈ Set.Ioo M.lo M.hi, M.dF τ θ ≤ 0

/-- Strict first-order stochastic dominance (Börgers, p. 205): `∂F(θ|τ)/∂τ < 0` for `θ` in the open
interval. -/
def IsStrictFOSD (M : SeqModel) : Prop :=
  ∀ τ ∈ M.anteSet, ∀ θ ∈ Set.Ioo M.lo M.hi, M.dF τ θ < 0

/-- The derivative `∂F(θ|τ)/∂τ` is continuous in `τ`. -/
def HasContinuousDF (M : SeqModel) : Prop :=
  ∀ θ ∈ M.postSet, ContinuousOn (fun τ => M.dF τ θ) M.anteSet

/-- **All assumptions of p. 205** (Börgers): `F` and `f` are continuously differentiable in `τ` with
derivatives bounded by `C`, and first-order stochastic dominance is strict. -/
structure IsPrinted (M : SeqModel) (C : ℝ) : Prop where
  smooth : M.IsSmooth C
  strict : M.IsStrictFOSD
  continuous_dF : M.HasContinuousDF
  dens_diff : ∀ θ ∈ M.postSet, DifferentiableOn ℝ (fun τ => M.dens τ θ) M.anteSet
  dens_cont : ∀ θ ∈ M.postSet,
    ContinuousOn (fun τ => derivWithin (fun s => M.dens s θ) M.anteSet τ) M.anteSet
  dens_bound : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
    |derivWithin (fun s => M.dens s θ) M.anteSet τ| ≤ C

variable {M} {C : ℝ}

theorem IsSmooth.hasDerivWithinAt (h : M.IsSmooth C) {τ θ : ℝ} (hτ : τ ∈ M.anteSet)
    (hθ : θ ∈ M.postSet) : HasDerivWithinAt (fun s => M.F s θ) (M.dF τ θ) M.anteSet τ :=
  (h.diff θ hθ τ hτ).hasDerivWithinAt

theorem IsSmooth.hasDerivAt (h : M.IsSmooth C) {τ θ : ℝ}
    (hτ : τ ∈ Set.Ioo M.ante.lo M.ante.hi) (hθ : θ ∈ M.postSet) :
    HasDerivAt (fun s => M.F s θ) (M.dF τ θ) τ :=
  (h.hasDerivWithinAt (Set.Ioo_subset_Icc_self hτ) hθ).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)

theorem IsSmooth.dF_nonpos (h : M.IsSmooth C) {τ θ : ℝ} (hτ : τ ∈ M.anteSet)
    (hθ : θ ∈ M.postSet) : M.dF τ θ ≤ 0 := by
  rcases hθ.1.eq_or_lt with h1 | h1
  · rw [← h1, M.dF_lo]
  rcases hθ.2.eq_or_lt with h2 | h2
  · rw [h2, M.dF_hi]
  exact h.fosd τ hτ θ ⟨h1, h2⟩

theorem IsSmooth.nonneg (h : M.IsSmooth C) : 0 ≤ C :=
  (abs_nonneg _).trans (h.bound _ M.ante_lo_mem _ M.lo_mem)

/-- First-order stochastic dominance: `F(θ|τ)` is decreasing in `τ`. -/
theorem IsSmooth.antitoneOn_F (h : M.IsSmooth C) {θ : ℝ} (hθ : θ ∈ M.postSet) :
    AntitoneOn (fun τ => M.F τ θ) M.anteSet :=
  antitoneOn_of_deriv_nonpos (convex_Icc _ _) (h.diff θ hθ).continuousOn
    ((h.diff θ hθ).mono interior_subset) fun τ hτ => by
      rw [interior_Icc] at hτ
      rw [(h.hasDerivAt hτ hθ).deriv]
      exact h.dF_nonpos (Set.Ioo_subset_Icc_self hτ) hθ

/-- Under strict first-order stochastic dominance `F(θ|τ)` is strictly decreasing in `τ`. -/
theorem IsStrictFOSD.strictAntiOn_F (hs : M.IsStrictFOSD) (h : M.IsSmooth C) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo M.lo M.hi) : StrictAntiOn (fun τ => M.F τ θ) M.anteSet :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (h.diff θ (Set.Ioo_subset_Icc_self hθ)).continuousOn
    fun τ hτ => by
      rw [interior_Icc] at hτ
      rw [(h.hasDerivAt hτ (Set.Ioo_subset_Icc_self hθ)).deriv]
      exact hs τ (Set.Ioo_subset_Icc_self hτ) θ hθ

/-- `F(θ|τ)` is Lipschitz in `τ` with the constant `C`. -/
theorem IsSmooth.abs_F_sub_le (h : M.IsSmooth C) {θ τ τ' : ℝ} (hθ : θ ∈ M.postSet)
    (hτ : τ ∈ M.anteSet) (hτ' : τ' ∈ M.anteSet) :
    |M.F τ θ - M.F τ' θ| ≤ C * |τ - τ'| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => M.F s θ) (f' := fun s => M.dF s θ) (C := C)
    (fun s hs => h.hasDerivWithinAt hs hθ) (fun s hs => by
      rw [Real.norm_eq_abs]; exact h.bound s hs θ hθ) (convex_Icc M.ante.lo M.ante.hi) hτ' hτ
  simpa [Real.norm_eq_abs] using this

end SeqModel

/-- **Definition 11.1** (Börgers, p. 206). A (dynamic) direct mechanism: after the reports `τ` and
`θ` the buyer gets the good with probability `q τ θ` and pays `t τ θ`. The requirement
`q τ θ ∈ [0, 1]` is `IsUnitAlloc`. -/
structure SeqMechanism where
  q : ℝ → ℝ → ℝ
  t : ℝ → ℝ → ℝ

namespace SeqMechanism

variable (K : SeqMechanism) (M : SeqModel)

/-- The static direct mechanism for the ex post type that the buyer faces after the report `τ`. -/
def slice (τ : ℝ) : Screening.DirectMechanism := ⟨K.q τ, K.t τ⟩

/-- The utility `u(τ, θ) = θ q(τ, θ) - t(τ, θ)` (Börgers, p. 208). -/
def u (τ θ : ℝ) : ℝ := θ * K.q τ θ - K.t τ θ

theorem slice_payoff (τ θ : ℝ) : (K.slice τ).payoff θ = K.u τ θ := rfl

/-- The expected utility `Û(τ'|τ)` of the ex ante type `τ` who reports `τ'` and then reports `θ`
truthfully (Börgers, p. 208). -/
noncomputable def Uhat (τ' τ : ℝ) : ℝ := ∫ θ in M.lo..M.hi, K.u τ' θ * M.dens τ θ

/-- The expected utility `U(τ) = Û(τ|τ)` of the ex ante type `τ` from telling the truth
(Börgers, p. 208). -/
noncomputable def U (τ : ℝ) : ℝ := K.Uhat M τ τ

/-- `q(τ, θ) ∈ [0, 1]` for all types (Definition 11.1). -/
def IsUnitAlloc : Prop := ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.q τ θ ∈ Set.Icc (0 : ℝ) 1

/-- **Definition 11.2(i)** (Börgers, p. 208), equation (11.1): incentive compatibility with respect
to the ex post type `θ`. -/
def IsICPost : Prop := ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, ∀ θ' ∈ M.postSet,
  θ * K.q τ θ' - K.t τ θ' ≤ K.u τ θ

/-- **Definition 11.2(ii)** (Börgers, p. 208): incentive compatibility with respect to the ex ante
type `τ`. No type `τ` gains by reporting `τ'` and then using any reporting function `r` for the ex
post type for which the expected utility exists. -/
def IsICAnte : Prop := ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, ∀ r : ℝ → ℝ,
  (∀ θ ∈ M.postSet, r θ ∈ M.postSet) →
  IntervalIntegrable (fun θ => (θ * K.q τ' (r θ) - K.t τ' (r θ)) * M.dens τ θ) volume M.lo M.hi →
  ∫ θ in M.lo..M.hi, (θ * K.q τ' (r θ) - K.t τ' (r θ)) * M.dens τ θ ≤ K.U M τ

/-- **Definition 11.2** (Börgers, p. 208): incentive compatibility. -/
def IsIC : Prop := K.IsICPost M ∧ K.IsICAnte M

/-- **Definition 11.3** (Börgers, p. 209): individual rationality for every ex ante type. -/
def IsIR : Prop := ∀ τ ∈ M.anteSet, 0 ≤ K.U M τ

variable {K M}

theorem isICPost_iff_slice : K.IsICPost M ↔ ∀ τ ∈ M.anteSet, (K.slice τ).IsIC M.postSet := Iff.rfl

theorem IsICPost.monotoneOn_q (h : K.IsICPost M) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    MonotoneOn (K.q τ) M.postSet := (isICPost_iff_slice.1 h τ hτ).monotoneOn_q

theorem IsICPost.intervalIntegrable_q (h : K.IsICPost M) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    IntervalIntegrable (K.q τ) volume M.lo M.hi :=
  MonotoneOn.intervalIntegrable (by
    rw [Set.uIcc_of_le M.lo_lt_hi.le]; exact h.monotoneOn_q hτ)

/-- The envelope formula in `θ`: `u(τ, θ) = u(τ, lo) + ∫_{lo}^{θ} q(τ, x) dx`. -/
theorem IsICPost.u_eq (h : K.IsICPost M) {τ θ : ℝ} (hτ : τ ∈ M.anteSet) (hθ : θ ∈ M.postSet) :
    K.u τ θ = K.u τ M.lo + ∫ x in M.lo..θ, K.q τ x :=
  (isICPost_iff_slice.1 h τ hτ).payoff_eq hθ

theorem IsICPost.continuousOn_u (h : K.IsICPost M) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    ContinuousOn (K.u τ) M.postSet := by
  have h1 : ContinuousOn (fun θ => K.u τ M.lo + ∫ x in M.lo..θ, K.q τ x) M.postSet := by
    have := intervalIntegral.continuousOn_primitive_interval' (h.intervalIntegrable_q hτ)
      Set.left_mem_uIcc
    rw [Set.uIcc_of_le M.lo_lt_hi.le] at this
    exact continuousOn_const.add this
  exact h1.congr fun θ hθ => h.u_eq hτ hθ

/-- Under (11.1) the expected utility `Û(τ'|τ)` exists. -/
theorem IsICPost.intervalIntegrable_u (h : K.IsICPost M) {τ' : ℝ} (hτ' : τ' ∈ M.anteSet)
    (τ : ℝ) : IntervalIntegrable (fun θ => K.u τ' θ * M.dens τ θ) volume M.lo M.hi :=
  (M.intervalIntegrable_dens τ _ _).continuousOn_mul (by
    rw [Set.uIcc_of_le M.lo_lt_hi.le]; exact h.continuousOn_u hτ')

end SeqMechanism

variable {K : SeqMechanism} {M : SeqModel}

/-- **Proposition 11.2** (Börgers, p. 209). A direct mechanism is incentive compatible iff it
satisfies (11.1) and `U(τ) ≥ Û(τ'|τ)` for all `τ`, `τ'` (11.2). -/
theorem proposition_11_2 : K.IsIC M ↔ K.IsICPost M ∧
    ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, K.Uhat M τ' τ ≤ K.U M τ := by
  refine and_congr_right fun h => ⟨fun h2 τ hτ τ' hτ' => ?_, fun h2 τ hτ τ' hτ' r hr hi => ?_⟩
  · exact h2 τ hτ τ' hτ' (fun θ => θ) (fun _ hθ => hθ) (h.intervalIntegrable_u hτ' τ)
  · refine le_trans ?_ (h2 τ hτ τ' hτ')
    refine intervalIntegral.integral_mono_on M.lo_lt_hi.le hi (h.intervalIntegrable_u hτ' τ) ?_
    intro θ hθ
    exact mul_le_mul_of_nonneg_right (h τ' hτ' θ hθ (r θ) (hr θ hθ)) (M.dens_nonneg τ θ)

/-- Börgers, p. 209: in an incentive compatible direct mechanism the buyer reports `θ` truthfully
also off the equilibrium path. After any report `τ'`, true or not, truth-telling about `θ` is
optimal, since `θ` is the payoff type. -/
theorem claim_11_2_truth_off_path (h : K.IsIC M) {τ' θ : ℝ} (hτ' : τ' ∈ M.anteSet)
    (hθ : θ ∈ M.postSet) : IsMaxOn (fun θ' => θ * K.q τ' θ' - K.t τ' θ') M.postSet θ :=
  fun θ' hθ' => h.1 τ' hτ' θ hθ θ' hθ'

/-! ### A family of examples -/

/-- The conditional density `1 + a τ (2 θ - 1)` on `[0, 1]`, with `τ` replaced by the nearest point
of `[0, 1]`. Where this vanishes (`a = τ = 1`, `θ = 0`) the density is set to `1`, which does not
change the distribution. -/
noncomputable def linDens (a τ θ : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun θ => if 1 + a * max 0 (min τ 1) * (2 * θ - 1) = 0 then 1 else
    1 + a * max 0 (min τ 1) * (2 * θ - 1)) θ

theorem linDens_slope_mem {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    a * max 0 (min τ 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : max 0 (min τ 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have h0 : 0 ≤ max 0 (min τ 1) := le_max_left _ _
  exact ⟨mul_nonneg ha.1 h0, (mul_le_of_le_one_right ha.1 h1).trans ha.2⟩

theorem linDens_of_pos {a τ θ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    linDens a τ θ = 1 + a * max 0 (min τ 1) * (2 * θ - 1) := by
  obtain ⟨h0, h1⟩ := linDens_slope_mem ha τ
  have : 0 < 1 + a * max 0 (min τ 1) * (2 * θ - 1) := by nlinarith [hθ.1, hθ.2]
  rw [linDens, Set.indicator_of_mem (Set.Ioc_subset_Icc_self hθ)]
  simp only [this.ne', ↓reduceIte]

theorem linDens_integral {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..θ, linDens a τ x = θ + a * max 0 (min τ 1) * (θ ^ 2 - θ) := by
  set b := a * max 0 (min τ 1) with hb
  have e : ∫ x in (0 : ℝ)..θ, linDens a τ x = ∫ x in (0 : ℝ)..θ, (1 + b * (2 * x - 1)) := by
    rw [intervalIntegral.integral_of_le hθ.1, intervalIntegral.integral_of_le hθ.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    exact linDens_of_pos ha ⟨hx.1, hx.2.trans hθ.2⟩
  have h : ∀ x ∈ Set.uIcc 0 θ,
      HasDerivAt (fun x : ℝ => x + b * (x ^ 2 - x)) (1 + b * (2 * x - 1)) x := fun x _ => by
    have h1 := (((hasDerivAt_id' x).pow 2).sub (hasDerivAt_id' x)).const_mul b
    have h2 := (hasDerivAt_id' x).add h1
    convert h2 using 1
    norm_num
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The model with `τ` uniform on `[0, 1]`, `θ ∈ [0, 1]` and `F(θ|τ) = θ + a τ (θ² - θ)`. For
`a = 1` this is the model of Problem 11.5(a). -/
noncomputable def linModel (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : SeqModel where
  ante := MWG.MechanismDesign.uniform01
  lo := 0
  hi := 1
  lo_nonneg := le_rfl
  lo_lt_hi := zero_lt_one
  dens := linDens a
  measurable_dens := by
    have hS : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Icc (0 : ℝ) 1} :=
      measurable_snd measurableSet_Icc
    have hm : Measurable fun z : ℝ × ℝ => 1 + a * max 0 (min z.1 1) * (2 * z.2 - 1) := by fun_prop
    exact (Measurable.ite (hm (measurableSet_singleton 0)) measurable_const hm).indicator hS
  dens_pos := fun τ θ hθ => by
    obtain ⟨h0, h1⟩ := linDens_slope_mem ha τ
    rw [linDens, Set.indicator_of_mem hθ]
    split_ifs with h
    · exact zero_lt_one
    · refine lt_of_le_of_ne ?_ (Ne.symm h)
      nlinarith [hθ.1, hθ.2]
  dens_eq_zero := fun _ _ hθ => Set.indicator_of_notMem hθ _
  integral_dens := fun τ => by
    rw [linDens_integral ha τ ⟨zero_le_one, le_rfl⟩]
    ring

theorem linModel_anteSet (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).anteSet = Set.Icc (0 : ℝ) 1 := rfl

theorem linModel_postSet (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).postSet = Set.Icc (0 : ℝ) 1 := rfl

theorem linModel_F {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : (linModel a ha).F τ θ = θ + a * τ * (θ ^ 2 - θ) := by
  have h := linDens_integral ha τ hθ
  rwa [min_eq_left hτ.2, max_eq_right hτ.1] at h

theorem linModel_dens {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : a < 1 ∨ 0 < θ) :
    (linModel a ha).dens τ θ = 1 + a * τ * (2 * θ - 1) := by
  have hp : 0 < 1 + a * τ * (2 * θ - 1) := by
    have h1 : a * τ ≤ a := mul_le_of_le_one_right ha.1 hτ.2
    have h0 : 0 ≤ a * τ := mul_nonneg ha.1 hτ.1
    rcases h with h | h
    · nlinarith [mul_nonneg h0 hθ.1]
    · nlinarith [hθ.2, ha.2]
  change linDens a τ θ = _
  rw [linDens, Set.indicator_of_mem hθ, min_eq_left hτ.2, max_eq_right hτ.1]
  simp only [hp.ne', ↓reduceIte]

theorem linModel_hasDerivWithinAt {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ θ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => (linModel a ha).F s θ) (a * (θ ^ 2 - θ)) (Set.Icc 0 1) τ := by
  have h1 : HasDerivAt (fun s : ℝ => θ + a * s * (θ ^ 2 - θ)) (a * (θ ^ 2 - θ)) τ := by
    have := (((hasDerivAt_id' τ).const_mul a).mul_const (θ ^ 2 - θ)).const_add θ
    simpa using this
  exact h1.hasDerivWithinAt.congr (fun s hs => linModel_F ha hs hθ) (linModel_F ha hτ hθ)

theorem linModel_dF {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : (linModel a ha).dF τ θ = a * (θ ^ 2 - θ) :=
  (linModel_hasDerivWithinAt ha hτ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)

/-- The model `linModel a` satisfies `IsSmooth`, for every `a ∈ [0, 1]`. -/
theorem linModel_isSmooth {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : (linModel a ha).IsSmooth 1 where
  diff := fun _ hθ _ hτ => (linModel_hasDerivWithinAt ha hτ hθ).differentiableWithinAt
  bound := fun τ hτ θ hθ => by
    have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := hθ
    rw [linModel_dF ha hτ hθ, abs_le]
    have h1 : 0 ≤ θ * (1 - θ) := mul_nonneg hθ'.1 (sub_nonneg.2 hθ'.2)
    have h2 : θ * (1 - θ) ≤ 1 := by nlinarith [hθ'.1, hθ'.2]
    constructor <;> nlinarith [ha.1, ha.2, mul_nonneg ha.1 h1]
  fosd := fun τ hτ θ hθ => by
    have hθ' : θ ∈ Set.Ioo (0 : ℝ) 1 := hθ
    rw [linModel_dF ha hτ (Set.Ioo_subset_Icc_self hθ')]
    nlinarith [mul_nonneg ha.1 (mul_nonneg hθ'.1.le (sub_nonneg.2 hθ'.2.le))]

theorem linModel_isStrictFOSD {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < a) :
    (linModel a ha).IsStrictFOSD := fun τ hτ θ hθ => by
  have hθ' : θ ∈ Set.Ioo (0 : ℝ) 1 := hθ
  rw [linModel_dF ha hτ (Set.Ioo_subset_Icc_self hθ')]
  nlinarith [mul_pos h0 (mul_pos hθ'.1 (sub_pos.2 hθ'.2))]

theorem linModel_hasContinuousDF {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).HasContinuousDF := fun _ hθ =>
  continuousOn_const.congr fun _ hτ => linModel_dF ha hτ hθ

/-- **An instance of all assumptions of p. 205**: `linModel a` with `0 < a < 1`. -/
theorem linModel_isPrinted {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < a) (h1 : a < 1) :
    (linModel a ha).IsPrinted 1 := by
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (linModel a ha).dens s θ) (a * (2 * θ - 1)) (Set.Icc 0 1) τ := by
    intro τ hτ θ hθ
    have h2 : HasDerivAt (fun s : ℝ => 1 + a * s * (2 * θ - 1)) (a * (2 * θ - 1)) τ := by
      have := (((hasDerivAt_id' τ).const_mul a).mul_const (2 * θ - 1)).const_add 1
      simpa using this
    exact h2.hasDerivWithinAt.congr (fun s hs => linModel_dens ha hs hθ (Or.inl h1))
      (linModel_dens ha hτ hθ (Or.inl h1))
  have he : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun s => (linModel a ha).dens s θ) (Set.Icc 0 1) τ = a * (2 * θ - 1) :=
    fun τ hτ θ hθ => (hd τ hτ θ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  refine ⟨linModel_isSmooth ha, linModel_isStrictFOSD ha h0, linModel_hasContinuousDF ha,
    fun θ hθ τ hτ => (hd τ hτ θ hθ).differentiableWithinAt,
    fun θ hθ => continuousOn_const.congr fun τ hτ => he τ hτ θ hθ, fun τ hτ θ hθ => ?_⟩
  have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := hθ
  have e := he τ hτ θ hθ
  change |derivWithin (fun s => (linModel a ha).dens s θ) (Set.Icc 0 1) τ| ≤ 1
  rw [e, abs_le]
  constructor <;> nlinarith [hθ'.1, hθ'.2, ha.1, ha.2, mul_nonneg ha.1 hθ'.1,
    mul_nonneg ha.1 (sub_nonneg.2 hθ'.2)]

end Borgers.DynamicDesign
