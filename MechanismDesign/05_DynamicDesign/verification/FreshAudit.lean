import BorgersScreening.SingleAgent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Order.UpperLower
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import BorgersScreening.SellerRevenue
import BorgersScreening.PostedPriceOptimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MWGMechanismDesign.Independent
import MWGMechanismDesign.OptimalAuction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MWGMechanismDesign.EnvelopeCompletion
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sequential screening: the joint distribution of the two types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 205-218).

* `SeqModel.rect`: Lebesgue measure on the rectangle of types; `SeqModel.law`: the joint
  distribution of `(τ, θ)`, with the density `g(τ) f(θ|τ)`. The two have the same null sets
  (`SeqModel.ae_law_iff`), so "outside a set of probability zero" can be read either way.
* `SeqModel.integral_rect`, `SeqModel.integral_law`: Fubini's theorem in the book's notation.
* `SeqModel.measurable_F`, `SeqModel.aestronglyMeasurable_dF`: `F(θ|τ)` and `∂F(θ|τ)/∂τ` are jointly
  measurable.
* `SeqModel.aestronglyMeasurable_of_monotone`: an allocation rule that is increasing in both types
  is jointly measurable.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

namespace SeqModel

variable (M : SeqModel)

/-- Lebesgue measure on the rectangle of types. -/
noncomputable def rect : Measure (ℝ × ℝ) :=
  (volume.restrict M.anteSet).prod (volume.restrict M.postSet)

theorem isFiniteMeasure_rect : IsFiniteMeasure M.rect := by
  unfold rect
  infer_instance

theorem rect_eq : M.rect = (volume : Measure (ℝ × ℝ)).restrict (M.anteSet ×ˢ M.postSet) := by
  rw [rect, Measure.prod_restrict]
  rfl

theorem ae_rect_mem : ∀ᵐ z ∂M.rect, z.1 ∈ M.anteSet ∧ z.2 ∈ M.postSet := by
  rw [rect_eq]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

/-- Almost every point of the rectangle is an interior point. -/
theorem ae_rect_mem_Ioo :
    ∀ᵐ z ∂M.rect, z.1 ∈ Set.Ioo M.ante.lo M.ante.hi ∧ z.2 ∈ Set.Ioo M.lo M.hi := by
  have e : M.rect = (volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo M.ante.lo M.ante.hi ×ˢ Set.Ioo M.lo M.hi) := by
    rw [rect, anteSet, postSet, ← restrict_Ioo_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc,
      Measure.prod_restrict]
    rfl
  rw [e]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

/-- Fubini's theorem on the rectangle, in the notation of the book. -/
theorem integral_rect {h : ℝ → ℝ → ℝ} (hh : Integrable (fun z : ℝ × ℝ => h z.1 z.2) M.rect) :
    ∫ τ in M.ante.lo..M.ante.hi, ∫ θ in M.lo..M.hi, h τ θ = ∫ z, h z.1 z.2 ∂M.rect := by
  rw [rect, integral_prod _ hh, intervalIntegral.integral_of_le M.ante.lo_lt_hi.le,
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  change ∫ θ in M.lo..M.hi, h τ θ = _
  rw [intervalIntegral.integral_of_le M.lo_lt_hi.le, ← integral_Icc_eq_integral_Ioc]

theorem intervalIntegrable_inner {h : ℝ → ℝ → ℝ}
    (hh : Integrable (fun z : ℝ × ℝ => h z.1 z.2) M.rect) :
    IntervalIntegrable (fun τ => ∫ θ in M.lo..M.hi, h τ θ) volume M.ante.lo M.ante.hi := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le M.ante.lo_lt_hi.le]
  refine (hh.integral_prod_left).congr (Filter.Eventually.of_forall fun τ => ?_)
  change _ = ∫ θ in M.lo..M.hi, h τ θ
  rw [intervalIntegral.integral_of_le M.lo_lt_hi.le, ← integral_Icc_eq_integral_Ioc]

/-- A bounded measurable function on the rectangle is integrable. -/
theorem integrable_rect_of_bound {h : ℝ × ℝ → ℝ} (hm : AEStronglyMeasurable h M.rect) (B : ℝ)
    (hb : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, |h (τ, θ)| ≤ B) : Integrable h M.rect := by
  have := M.isFiniteMeasure_rect
  refine Integrable.of_bound hm B ?_
  filter_upwards [M.ae_rect_mem] with z hz
  exact hb z.1 hz.1 z.2 hz.2

/-- The joint density `f(θ|τ) g(τ)` is integrable on the rectangle. -/
theorem integrable_density :
    Integrable (fun z : ℝ × ℝ => M.dens z.1 z.2 * M.ante.dens z.1) M.rect := by
  have hm : Measurable fun z : ℝ × ℝ => M.dens z.1 z.2 * M.ante.dens z.1 :=
    M.measurable_dens.mul (M.ante.measurable_dens.comp measurable_fst)
  rw [rect, integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun τ =>
    ((M.integrable_dens τ).mul_const (M.ante.dens τ)).integrableOn (s := M.postSet), ?_⟩
  refine (M.ante.integrable_dens.integrableOn (s := M.anteSet)).congr
    (Filter.Eventually.of_forall fun τ => ?_)
  change M.ante.dens τ = ∫ θ in M.postSet, ‖M.dens τ θ * M.ante.dens τ‖
  have e : ∀ θ, ‖M.dens τ θ * M.ante.dens τ‖ = M.dens τ θ * M.ante.dens τ := fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (M.dens_nonneg τ θ) (M.ante.dens_nonneg τ))]
  simp only [e]
  rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le M.lo_lt_hi.le, M.integral_dens, one_mul]

/-- A bounded measurable function times the joint density is integrable. -/
theorem integrable_mul_density {h : ℝ × ℝ → ℝ} (hm : AEStronglyMeasurable h M.rect) (B : ℝ)
    (hb : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, |h (τ, θ)| ≤ B) :
    Integrable (fun z => h z * (M.dens z.1 z.2 * M.ante.dens z.1)) M.rect := by
  refine M.integrable_density.bdd_mul (c := B) hm ?_
  filter_upwards [M.ae_rect_mem] with z hz
  exact hb z.1 hz.1 z.2 hz.2

/-- **The joint distribution of the two types** (Börgers, p. 205): density `f(θ|τ) g(τ)`. -/
noncomputable def law : Measure (ℝ × ℝ) :=
  M.rect.withDensity fun z => ((M.dens z.1 z.2 * M.ante.dens z.1).toNNReal : ENNReal)

theorem measurable_density : Measurable fun z : ℝ × ℝ => M.dens z.1 z.2 * M.ante.dens z.1 :=
  M.measurable_dens.mul (M.ante.measurable_dens.comp measurable_fst)

/-- A property holds with probability one iff it holds at almost every point of the rectangle. -/
theorem ae_law_iff {p : ℝ × ℝ → Prop} : (∀ᵐ z ∂M.law, p z) ↔ ∀ᵐ z ∂M.rect, p z := by
  rw [law, ae_withDensity_iff M.measurable_density.real_toNNReal.coe_nnreal_ennreal]
  refine ⟨fun h => ?_, fun h => h.mono fun z hz _ => hz⟩
  filter_upwards [h, M.ae_rect_mem] with z hz hm
  refine hz ?_
  have : 0 < M.dens z.1 z.2 * M.ante.dens z.1 :=
    mul_pos (M.dens_pos _ _ hm.2) (M.ante.dens_pos _ hm.1)
  simpa using this

theorem integral_law (h : ℝ → ℝ → ℝ)
    (hh : Integrable (fun z : ℝ × ℝ => h z.1 z.2 * (M.dens z.1 z.2 * M.ante.dens z.1)) M.rect) :
    ∫ z, h z.1 z.2 ∂M.law =
      ∫ τ in M.ante.lo..M.ante.hi, (∫ θ in M.lo..M.hi, h τ θ * M.dens τ θ) * M.ante.dens τ := by
  have e1 : ∀ τ, (∫ θ in M.lo..M.hi, h τ θ * M.dens τ θ) * M.ante.dens τ =
      ∫ θ in M.lo..M.hi, h τ θ * (M.dens τ θ * M.ante.dens τ) := fun τ => by
    rw [← intervalIntegral.integral_mul_const]
    simp only [mul_assoc]
  simp only [e1]
  rw [M.integral_rect hh, law,
    integral_withDensity_eq_integral_smul M.measurable_density.real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (M.dens z.1 z.2 * M.ante.dens z.1).toNNReal • h z.1 z.2 = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (mul_nonneg (M.dens_nonneg _ _)
    (M.ante.dens_nonneg _)), smul_eq_mul, mul_comm]

/-- The joint distribution is a probability measure. -/
theorem isProbabilityMeasure_law : IsProbabilityMeasure M.law := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ z, ENNReal.ofReal (M.dens z.1 z.2 * M.ante.dens z.1) ∂M.rect = 1
  rw [← ofReal_integral_eq_lintegral_ofReal M.integrable_density
    (Filter.Eventually.of_forall fun z => mul_nonneg (M.dens_nonneg _ _) (M.ante.dens_nonneg _)),
    ← M.integral_rect (h := fun τ θ => M.dens τ θ * M.ante.dens τ) M.integrable_density]
  simp only [intervalIntegral.integral_mul_const, M.integral_dens, one_mul, M.ante.integral_dens,
    ENNReal.ofReal_one]

/-- `F(θ|τ)` is jointly measurable in `(τ, θ)`. -/
theorem measurable_F : Measurable fun z : ℝ × ℝ => M.F z.1 z.2 := by
  have hd : Measurable fun p : (ℝ × ℝ) × ℝ => M.dens p.1.1 p.2 :=
    M.measurable_dens.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h1 : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ Set.Ioc M.lo p.1.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have h2 : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ Set.Ioc p.1.2 M.lo} :=
    (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have m1 := ((hd.indicator h1).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have m2 := ((hd.indicator h2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert m1.sub m2 using 1
  funext z
  change ∫ x in M.lo..z.2, M.dens z.1 x = _
  rw [intervalIntegral, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  rfl

/-- `∂F(θ|τ)/∂τ` is jointly measurable. -/
theorem IsSmooth.aestronglyMeasurable_dF {M : SeqModel} {C : ℝ} (h : M.IsSmooth C) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => M.dF z.1 z.2) M.rect := by
  have hs : ∀ n : ℕ, AEMeasurable (fun z : ℝ × ℝ => ((1 : ℝ) / ((n : ℝ) + 1))⁻¹ *
      (M.F (z.1 + 1 / ((n : ℝ) + 1)) z.2 - M.F z.1 z.2)) M.rect := fun n => by
    have h1 : Measurable fun z : ℝ × ℝ => M.F (z.1 + 1 / ((n : ℝ) + 1)) z.2 :=
      M.measurable_F.comp ((measurable_fst.add_const _).prodMk measurable_snd)
    exact ((h1.sub M.measurable_F).const_mul _).aemeasurable
  refine (aemeasurable_of_tendsto_metrizable_ae Filter.atTop hs ?_).aestronglyMeasurable
  filter_upwards [M.ae_rect_mem_Ioo] with z hz
  have hd := (h.hasDerivAt hz.1 (Set.Ioo_subset_Icc_self hz.2)).tendsto_slope_zero
  have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n => ?_⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact this.ne'
  exact hd.comp ht

/-- An allocation rule that is increasing in both types is jointly measurable. -/
theorem aestronglyMeasurable_of_monotone {q : ℝ → ℝ → ℝ}
    (h1 : ∀ τ ∈ M.anteSet, MonotoneOn (q τ) M.postSet)
    (h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => q τ θ) M.anteSet) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) M.rect := by
  set Q : ℝ × ℝ → ℝ := fun z => q (Set.projIcc _ _ M.ante.lo_lt_hi.le z.1)
    (Set.projIcc _ _ M.lo_lt_hi.le z.2) with hQ
  have hmono : Monotone Q := fun x y hxy =>
    (h1 _ (Subtype.coe_prop _) (Subtype.coe_prop _) (Subtype.coe_prop _)
      (Set.monotone_projIcc _ hxy.2)).trans
    (h2 _ (Subtype.coe_prop _) (Subtype.coe_prop _) (Subtype.coe_prop _)
      (Set.monotone_projIcc _ hxy.1))
  have hnull : ∀ c, NullMeasurableSet (Q ⁻¹' Set.Ioi c) (volume : Measure (ℝ × ℝ)) := fun c => by
    set e := MeasurableEquiv.finTwoArrow (α := ℝ)
    have hu : IsUpperSet (e ⁻¹' (Q ⁻¹' Set.Ioi c)) := fun x y hxy hx =>
      lt_of_lt_of_le hx (hmono ⟨hxy 0, hxy 1⟩)
    have := hu.ordConnected.nullMeasurableSet.preimage
      (volume_preserving_finTwoArrow ℝ).symm.quasiMeasurePreserving
    convert this using 1
    ext z
    simp [e]
  have hQm : AEMeasurable Q (volume : Measure (ℝ × ℝ)) :=
    NullMeasurable.aemeasurable fun s hs =>
      (@measurable_of_Ioi ℝ (NullMeasurableSpace (ℝ × ℝ) volume) _ _ _ _ _ _ _ Q hnull) hs
  rw [rect_eq]
  refine (hQm.mono_measure Measure.restrict_le_self).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
  simp only [hQ, Set.projIcc_of_mem _ hz.1, Set.projIcc_of_mem _ hz.2]

end SeqModel

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two facts about functions of one variable

Used for the envelope theorem of Börgers, *An Introduction to the Theory of Mechanism Design*,
Proposition 11.4 (pp. 212-213).

* `envelope_countable`: if `U(r) - U(s) ≥ v(s) (r - s) - ε |r - s|` for all `s`, `r` close to a
  point, for every `ε > 0` and around every point of an open interval, then `U' = v` except in at
  most countably many points. The functions `U` that are the largest of a family with uniformly
  continuous derivatives have this property. For convex functions one can take `ε = 0`.
* `envelope_lipschitz_ftc`: a Lipschitz function is the integral of its derivative, in the form that
  the envelope theorem needs.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-- The points `x` such that the values of `v` just to the right of `x` are bounded away from `v x`
from above are countable in number. -/
theorem envelope_countable_right (v : ℝ → ℝ) :
    {x | ∃ z, v x < z ∧ ∃ d, x < d ∧ ∀ y ∈ Set.Ioo x d, z ≤ v y}.Countable := by
  refine (Set.countable_iUnion fun p : ℚ =>
    countable_image_lt_image_Ioi_within (Set.Iio (p : ℝ)) v).mono ?_
  rintro x ⟨z, hz, d, hd, h⟩
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hd
  exact Set.mem_iUnion.2 ⟨p, hp1, z, hz, fun y hy hxy => h y ⟨hxy, hy.trans hp2⟩⟩

theorem envelope_hasDerivWithinAt_right {U v : ℝ → ℝ} {x : ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s r, |s - x| < δ → |r - x| < δ →
      v s * (r - s) - ε * |r - s| ≤ U r - U s)
    (hx : ¬∃ z, v x < z ∧ ∃ d, x < d ∧ ∀ y ∈ Set.Ioo x d, z ≤ v y) :
    HasDerivWithinAt U (v x) (Set.Ici x) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hU⟩ := h (c / 4) (by positivity)
  have : ∃ y₀ ∈ Set.Ioo x (x + δ), v y₀ < v x + c / 4 := by
    by_contra hcon
    push Not at hcon
    exact hx ⟨v x + c / 4, by linarith, x + δ, by linarith, hcon⟩
  obtain ⟨y₀, hy₀, hv⟩ := this
  have hn : Set.Ico x y₀ ∈ nhdsWithin x (Set.Ici x) := Ico_mem_nhdsGE hy₀.1
  filter_upwards [hn] with y hy
  have ax : |x - x| < δ := by simpa using hδ
  have ay : |y - x| < δ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2, hy₀.2]⟩
  have ay₀ : |y₀ - x| < δ := abs_lt.2 ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have h1 := hU x y ax ay
  have h2 := hU y x ay ax
  have h3 := hU y y₀ ay ay₀
  have h4 := hU y₀ y ay₀ ay
  rw [abs_of_nonneg (sub_nonneg.2 hy.1)] at h1
  rw [abs_of_nonpos (sub_nonpos.2 hy.1)] at h2
  rw [abs_of_pos (sub_pos.2 hy.2)] at h3
  rw [abs_of_neg (sub_neg.2 hy.2)] at h4
  have h5 : v y ≤ v y₀ + c / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) (sub_pos.2 hy.2)]
  have h6 : v y ≤ v x + 3 * c / 4 := by linarith
  have h7 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 hy.1)
  have h8 := mul_nonneg hc.le (sub_nonneg.2 hy.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1), smul_eq_mul, abs_le]
  constructor <;> nlinarith

/-- **Differentiability except at countably many points.** See the header of the module. -/
theorem envelope_countable {U v : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Set.Ioo a b, ∀ ε > 0, ∃ δ > 0, ∀ s r, |s - x| < δ → |r - x| < δ →
      v s * (r - s) - ε * |r - s| ≤ U r - U s) :
    {x ∈ Set.Ioo a b | ¬HasDerivAt U (v x) x}.Countable := by
  have c1 := envelope_countable_right v
  have c2 := (envelope_countable_right fun x => -v (-x)).preimage (neg_injective (G := ℝ))
  refine (c1.union c2).mono ?_
  rintro x ⟨hx, hd⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  refine hd ?_
  have d1 := envelope_hasDerivWithinAt_right (h x hx) hcon.1
  have d2 : HasDerivWithinAt (fun y => U (-y)) (-v (- -x)) (Set.Ici (-x)) (-x) := by
    refine envelope_hasDerivWithinAt_right (v := fun y => -v (-y)) (fun ε hε => ?_) hcon.2
    obtain ⟨δ, hδ, hU⟩ := h x hx ε hε
    refine ⟨δ, hδ, fun s r hs hr => ?_⟩
    have e : ∀ w : ℝ, |-w - x| = |w - -x| := fun w => by
      rw [← abs_neg]; congr 1; ring
    have := hU (-s) (-r) (by rwa [e]) (by rwa [e])
    have e2 : |-r - -s| = |r - s| := by rw [← abs_neg]; congr 1; ring
    rw [e2] at this
    linarith
  have d3 : HasDerivWithinAt U (v x) (Set.Iic x) x := by
    have hm : Set.MapsTo (fun y : ℝ => -y) (Set.Iic x) (Set.Ici (-x)) := fun y hy =>
      Set.mem_Ici.2 (neg_le_neg (Set.mem_Iic.1 hy))
    have := d2.comp x (hasDerivAt_neg' x).hasDerivWithinAt hm
    simpa [Function.comp_def] using this
  have := d3.union d1
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- A Lipschitz function `W` on `[a, b]` whose derivative is `w` wherever it exists in the open
interval is the integral of `w`. -/
theorem envelope_lipschitz_ftc {W w : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hL : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |W x - W y| ≤ L * |x - y|)
    (hd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ W x → deriv W x = w x) :
    AbsolutelyContinuousOnInterval W a b ∧ IntervalIntegrable w volume a b ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∫ s in x..y, w s = W y - W x := by
  have hlip : LipschitzOnWith L.toNNReal W (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact (hL x hx y hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
  have hac := hlip.absolutelyContinuousOnInterval
  have hae : ∀ᵐ x, x ∈ Set.Ioc a b → deriv W x = w x := by
    have h1 : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
    filter_upwards [hac.ae_differentiableAt, h1] with x hx hxb hm
    refine hd x ⟨hm.1, lt_of_le_of_ne hm.2 hxb⟩ (hx ?_)
    rw [Set.uIcc_of_le hab]
    exact Set.Ioc_subset_Icc_self hm
  have hi : IntervalIntegrable (deriv W) volume a b := hac.intervalIntegrable_deriv
  refine ⟨hac, ?_, fun x hx y hy => ?_⟩
  · refine hi.congr_ae ?_
    rw [Set.uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).2 hae
  · have hsub : Set.uIcc x y ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact Set.uIcc_subset_Icc hx hy
    rw [← (hac.mono hsub).integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hm
    exact (hs ⟨(le_min hx.1 hy.1).trans_lt hm.1, hm.2.trans (max_le hx.2 hy.2)⟩).symm

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sequential screening: implementable allocation rules

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 210-215).

* `proposition_11_6`: an allocation rule that is increasing in `τ` and `θ` can be implemented, with
  the transfers of Proposition 11.5 and any value of `t(τ̲, θ̲)`; `proposition_11_6_transfer`.
* `claim_11_2_ic_iff`: the exact condition. A direct mechanism is incentive compatible iff it
  satisfies (11.1), the envelope formula for `U`, and an integrated form of monotonicity in `τ`.
* `claim_11_2_not_monotone`: incentive compatibility does not imply that `q` is increasing in `τ`
  (stated without example on pp. 210 and 214): the converse of Proposition 11.6 is false.
* `proposition_11_4_i_printed_false_at_end`: the formula of Proposition 11.4(i) can fail for the
  one-sided derivative at the lowest ex ante type.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

variable {K : SeqMechanism} {M : SeqModel} {C : ℝ}

/-- The mechanism with the allocation rule `q` and the transfers of Proposition 11.5. -/
noncomputable def SeqModel.implement (M : SeqModel) (q : ℝ → ℝ → ℝ) (c : ℝ) : SeqMechanism :=
  ⟨q, M.transfer q c⟩

theorem SeqModel.implement_u {q : ℝ → ℝ → ℝ} (c τ θ : ℝ) :
    (M.implement q c).u τ θ = -M.fee q c τ + ∫ x in M.lo..θ, q τ x := by
  change θ * q τ θ - (M.fee q c τ + θ * q τ θ - ∫ x in M.lo..θ, q τ x) = _
  ring

theorem SeqModel.implement_isICPost {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ))
    (c : ℝ) : (M.implement q c).IsICPost M := by
  intro τ hτ
  refine (Screening.DirectMechanism.isIC_iff_payoff (K := (M.implement q c).slice τ)).2
    ⟨(hq τ hτ).1, fun θ _ => ?_⟩
  change (M.implement q c).u τ θ = (M.implement q c).u τ M.lo + ∫ x in M.lo..θ, q τ x
  rw [M.implement_u, M.implement_u, intervalIntegral.integral_same]
  ring

theorem SeqModel.implement_isUnitAlloc {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ))
    (c : ℝ) : (M.implement q c).IsUnitAlloc M := fun τ hτ => (hq τ hτ).2

theorem SeqModel.implement_t_lowest (q : ℝ → ℝ → ℝ) (c : ℝ) :
    (M.implement q c).t M.ante.lo M.lo = c := by
  change M.fee q c M.ante.lo + _ - _ = c
  simp [SeqModel.fee]

theorem SeqModel.implement_U {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ)) (c : ℝ)
    {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    (M.implement q c).U M τ = (M.implement q c).U M M.ante.lo -
      ∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, q s θ * M.dF s θ := by
  have hp := M.implement_isICPost hq c
  have hu := M.implement_isUnitAlloc hq c
  have h1 : (M.implement q c).U M τ = _ := hp.Uhat_eq hu hτ τ
  have h2 : (M.implement q c).U M M.ante.lo = _ := hp.Uhat_eq hu M.ante_lo_mem M.ante.lo
  rw [h1, h2, M.implement_u, M.implement_u, SeqModel.fee_eq hq c hτ,
    SeqModel.fee_eq hq c M.ante_lo_mem]
  simp only [intervalIntegral.integral_same]
  change _ + M.surplus (q τ) τ = _ + M.surplus (q M.ante.lo) M.ante.lo - _
  ring

/-- The payoff `U(τ̲)` of the lowest ex ante type under the transfers of Proposition 11.5. -/
theorem SeqModel.implement_U_lowest {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ))
    (c : ℝ) : (M.implement q c).U M M.ante.lo =
      M.lo * q M.ante.lo M.lo - c + M.surplus (q M.ante.lo) M.ante.lo := by
  have h2 : (M.implement q c).U M M.ante.lo = _ :=
    (M.implement_isICPost hq c).Uhat_eq (M.implement_isUnitAlloc hq c) M.ante_lo_mem M.ante.lo
  rw [h2, M.implement_u, SeqModel.fee_eq hq c M.ante_lo_mem]
  simp only [intervalIntegral.integral_same]
  change _ + M.surplus (q M.ante.lo) M.ante.lo = _
  ring

/-- **The exact condition for incentive compatibility** (not in the book, which has the necessary
conditions of Propositions 11.3-11.5 and the sufficient one of Proposition 11.6). A direct mechanism
is incentive compatible iff (11.1) holds, `U` satisfies the envelope formula, and for all `τ`, `τ'`
the marginal utility under the own allocation exceeds that under the allocation of `τ'` on average
over the types between `τ'` and `τ`. The last integral is `ΔU` on p. 215. -/
theorem claim_11_2_ic_iff (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) :
    K.IsIC M ↔ K.IsICPost M ∧
      (IntervalIntegrable (fun s => M.marg (K.q s) s) volume M.ante.lo M.ante.hi ∧
        ∀ τ ∈ M.anteSet, K.U M τ = K.U M M.ante.lo -
          ∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, K.q s θ * M.dF s θ) ∧
      ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet,
        0 ≤ ∫ s in τ'..τ, (M.marg (K.q s) s - M.marg (K.q τ') s) := by
  have key : K.IsICPost M → (IntervalIntegrable (fun s => M.marg (K.q s) s) volume
      M.ante.lo M.ante.hi ∧ ∀ τ ∈ M.anteSet, K.U M τ = K.U M M.ante.lo -
        ∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, K.q s θ * M.dF s θ) →
      ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, K.U M τ - K.Uhat M τ' τ =
        ∫ s in τ'..τ, (M.marg (K.q s) s - M.marg (K.q τ') s) := by
    intro hp hU τ hτ τ' hτ'
    have hr := hp.isRule hq hτ'
    have hsub : ∀ x ∈ M.anteSet, ∀ y ∈ M.anteSet,
        Set.uIcc x y ⊆ Set.uIcc M.ante.lo M.ante.hi := fun x hx y hy => by
      rw [Set.uIcc_of_le M.ante.lo_lt_hi.le]
      exact Set.uIcc_subset_Icc hx hy
    obtain ⟨i1, e1⟩ := hM.integral_marg hr
    have hv : ∀ x ∈ M.anteSet, K.U M x = K.U M M.ante.lo +
        ∫ s in M.ante.lo..x, M.marg (K.q s) s := fun x hx => by
      rw [hU.2 x hx]
      unfold SeqModel.marg
      rw [intervalIntegral.integral_neg]
      ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hU.1.mono_set (hsub _ M.ante_lo_mem _ hτ')) (hU.1.mono_set (hsub _ hτ' _ hτ))
    rw [intervalIntegral.integral_sub (hU.1.mono_set (hsub _ hτ' _ hτ))
      (i1.mono_set (hsub _ hτ' _ hτ)), e1 τ' hτ' τ hτ]
    have e2 := hp.Uhat_eq hq hτ' τ
    have e3 : K.U M τ' = _ := hp.Uhat_eq hq hτ' τ'
    have e4 := hv τ hτ
    have e5 := hv τ' hτ'
    linarith
  constructor
  · intro h
    have hU := proposition_11_4_payoff hM hq h
    refine ⟨h.1, hU, fun τ hτ τ' hτ' => ?_⟩
    rw [← key h.1 hU τ hτ τ' hτ', sub_nonneg]
    exact (proposition_11_2.1 h).2 τ hτ τ' hτ'
  · rintro ⟨hp, hU, hm⟩
    refine proposition_11_2.2 ⟨hp, fun τ hτ τ' hτ' => ?_⟩
    rw [← sub_nonneg, key hp hU τ hτ τ' hτ']
    exact hm τ hτ τ' hτ'

/-- A sufficient condition: for every ex ante type the marginal utility at `s` is larger under the
allocation of `s` than under that of a lower type, and smaller than under that of a higher type. -/
theorem SeqModel.implement_isIC (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ))
    (hv : IntervalIntegrable (fun s => M.marg (q s) s) volume M.ante.lo M.ante.hi)
    (hlow : ∀ τ ∈ M.anteSet, ∀ s ∈ M.anteSet, τ ≤ s → M.marg (q τ) s ≤ M.marg (q s) s)
    (hhigh : ∀ τ ∈ M.anteSet, ∀ s ∈ M.anteSet, s ≤ τ → M.marg (q s) s ≤ M.marg (q τ) s)
    (c : ℝ) : (M.implement q c).IsIC M := by
  refine (claim_11_2_ic_iff hM (M.implement_isUnitAlloc hq c)).2
    ⟨M.implement_isICPost hq c, ⟨hv, fun τ hτ => M.implement_U hq c hτ⟩, fun τ hτ τ' hτ' => ?_⟩
  change 0 ≤ ∫ s in τ'..τ, (M.marg (q s) s - M.marg (q τ') s)
  rcases le_total τ' τ with hle | hle
  · exact intervalIntegral.integral_nonneg hle fun s hs =>
      sub_nonneg.2 (hlow τ' hτ' s ⟨hτ'.1.trans hs.1, hs.2.trans hτ.2⟩ hs.1)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hle fun s hs => by
      rw [neg_sub]
      exact sub_nonneg.2 (hhigh τ' hτ' s ⟨hτ.1.trans hs.1, hs.2.trans hτ'.2⟩ hs.2)

/-- The marginal utility under the own allocation is integrable if `q` is jointly measurable. -/
theorem SeqModel.IsSmooth.intervalIntegrable_marg (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1)
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) M.rect) :
    IntervalIntegrable (fun s => M.marg (q s) s) volume M.ante.lo M.ante.hi := by
  refine (M.intervalIntegrable_inner (h := fun τ θ => q τ θ * M.dF τ θ)
    (M.integrable_rect_of_bound (hm.mul hM.aestronglyMeasurable_dF) C fun τ hτ θ hθ => ?_)).neg
  change |q τ θ * M.dF τ θ| ≤ C
  rw [abs_mul, abs_of_nonneg (hq τ hτ θ hθ).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq τ hτ θ hθ).2).trans (hM.bound τ hτ θ hθ)

/-- **Proposition 11.6 with the transfers** (Börgers, p. 215). If `q` is increasing in `τ` and `θ`,
then with the transfers of Proposition 11.5, for any value `c` of `t(τ̲, θ̲)`, the direct mechanism
is incentive compatible. -/
theorem proposition_11_6_transfer (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ τ ∈ M.anteSet, MonotoneOn (q τ) M.postSet)
    (h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => q τ θ) M.anteSet) (c : ℝ) :
    (M.implement q c).IsIC M ∧ (M.implement q c).t M.ante.lo M.lo = c := by
  have hr : ∀ τ ∈ M.anteSet, M.IsRule (q τ) := fun τ hτ => ⟨h1 τ hτ, hq τ hτ⟩
  refine ⟨M.implement_isIC hM hr (hM.intervalIntegrable_marg hq
    (M.aestronglyMeasurable_of_monotone h1 h2)) (fun τ hτ s hs hle => ?_)
    (fun τ hτ s hs hle => ?_) c, M.implement_t_lowest q c⟩
  · exact hM.marg_mono (hr τ hτ) (hr s hs) hs fun θ hθ => h2 θ hθ hτ hs hle
  · exact hM.marg_mono (hr s hs) (hr τ hτ) hs fun θ hθ => h2 θ hθ hs hτ hle

/-- **Proposition 11.6** (Börgers, p. 215). If `q` is increasing in `τ` and in `θ`, then there is a
transfer schedule `t` such that `(q, t)` is incentive compatible. -/
theorem proposition_11_6 (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ τ ∈ M.anteSet, MonotoneOn (q τ) M.postSet)
    (h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => q τ θ) M.anteSet) :
    ∃ t : ℝ → ℝ → ℝ, (⟨q, t⟩ : SeqMechanism).IsIC M :=
  ⟨M.transfer q 0, (proposition_11_6_transfer hM hq h1 h2 0).1⟩

/-! ### Threshold rules -/

/-- `r` is the allocation of a posted price `p` for the ex post types; the type `p` itself may be
treated in either way. -/
def SeqModel.IsThreshold (M : SeqModel) (r : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ θ ∈ M.postSet, (θ < p → r θ = 0) ∧ (p < θ → r θ = 1)

theorem SeqModel.IsThreshold.integral_eq {r : ℝ → ℝ} {p : ℝ} (h : M.IsThreshold r p)
    (hp : p ∈ M.postSet) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume M.lo M.hi) :
    IntervalIntegrable (fun θ => r θ * w θ) volume M.lo M.hi ∧
      ∫ θ in M.lo..M.hi, r θ * w θ = ∫ θ in p..M.hi, w θ := by
  have hne : ∀ᵐ θ : ℝ, θ ≠ p := by simp [ae_iff]
  have hsub1 : Set.uIcc M.lo p ⊆ Set.uIcc M.lo M.hi := Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.Icc_subset_uIcc hp)
  have hsub2 : Set.uIcc p M.hi ⊆ Set.uIcc M.lo M.hi := Set.uIcc_subset_uIcc
    (Set.Icc_subset_uIcc hp) Set.right_mem_uIcc
  have a1 : ∀ᵐ θ, θ ∈ Set.uIoc M.lo p → r θ * w θ = 0 := by
    filter_upwards [hne] with θ hθ hm
    rw [Set.uIoc_of_le hp.1] at hm
    rw [(h θ ⟨hm.1.le, hm.2.trans hp.2⟩).1 (lt_of_le_of_ne hm.2 hθ), zero_mul]
  have a2 : ∀ᵐ θ, θ ∈ Set.uIoc p M.hi → r θ * w θ = w θ := by
    refine Filter.Eventually.of_forall fun θ hm => ?_
    rw [Set.uIoc_of_le hp.2] at hm
    rw [(h θ ⟨hp.1.trans hm.1.le, hm.2⟩).2 hm.1, one_mul]
  have i1 : IntervalIntegrable (fun θ => r θ * w θ) volume M.lo p := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [a1] with θ hθ hm using (hθ hm).symm
  have i2 : IntervalIntegrable (fun θ => r θ * w θ) volume p M.hi := by
    refine (hw.mono_set hsub2).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [a2] with θ hθ hm using (hθ hm).symm
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_ae a1, intervalIntegral.integral_congr_ae a2]
  simp

theorem SeqModel.IsThreshold.surplus_eq {r : ℝ → ℝ} {p : ℝ} (h : M.IsThreshold r p)
    (hp : p ∈ M.postSet) (τ : ℝ) : M.surplus r τ = ∫ θ in p..M.hi, (1 - M.F τ θ) :=
  (h.integral_eq hp (SeqModel.intervalIntegrable_one_sub_F τ)).2

theorem SeqModel.IsThreshold.marg_eq (hM : M.IsSmooth C) {r : ℝ → ℝ} {p : ℝ}
    (h : M.IsThreshold r p) (hp : p ∈ M.postSet) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    M.marg r τ = -∫ θ in p..M.hi, M.dF τ θ := by
  rw [SeqModel.marg, (h.integral_eq hp (hM.intervalIntegrable_dF hτ)).2]

/-- `∫_p^1 (1 - F(θ|τ)) dθ` in the model `linModel a`. -/
theorem linModel_integral {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ p : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ in p..1, (1 - (linModel a ha).F τ θ) =
      (1 - p) ^ 2 / 2 + a * τ * (1 / 6 - p ^ 2 / 2 + p ^ 3 / 3) := by
  have e : ∫ θ in p..1, (1 - (linModel a ha).F τ θ) =
      ∫ θ in p..1, (1 - (θ + a * τ * (θ ^ 2 - θ))) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hp.2] at hθ
    simp only [linModel_F ha hτ ⟨hp.1.trans hθ.1, hθ.2⟩]
  have hd : ∀ x ∈ Set.uIcc p 1, HasDerivAt
      (fun x : ℝ => x - (x ^ 2 / 2 + a * τ * (x ^ 3 / 3 - x ^ 2 / 2)))
      (1 - (x + a * τ * (x ^ 2 - x))) x := fun x _ => by
    have h1 := (((hasDerivAt_id' x).pow 3).div_const 3).sub
      (((hasDerivAt_id' x).pow 2).div_const 2)
    have h2 := ((hasDerivAt_id' x).pow 2).div_const 2
    have h3 := (hasDerivAt_id' x).sub (h2.add (h1.const_mul (a * τ)))
    convert h3 using 1
    norm_num
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem linModel_surplus_threshold {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ p : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {r : ℝ → ℝ}
    (h : (linModel a ha).IsThreshold r p) : (linModel a ha).surplus r τ =
      (1 - p) ^ 2 / 2 + a * τ * (1 / 6 - p ^ 2 / 2 + p ^ 3 / 3) :=
  (h.surplus_eq hp τ).trans (linModel_integral ha hτ hp)

theorem linModel_surplus_const {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    (linModel a ha).surplus (fun _ => x) τ = x * (1 / 2 + a * τ / 6) := by
  have := linModel_integral ha hτ ⟨le_rfl, zero_le_one⟩
  rw [SeqModel.surplus, intervalIntegral.integral_const_mul]
  change x * ∫ θ in (0 : ℝ)..1, (1 - (linModel a ha).F τ θ) = _
  rw [this]
  ring

/-! ### Two examples -/

/-- Ex ante types below `1/2` may buy at the price `1/2` after learning `θ`; the others pay `1/8`
and get the good with probability `1/2`. -/
noncomputable def switchMechanism : SeqMechanism where
  q τ θ := if τ < 1 / 2 then (if θ < 1 / 2 then 0 else 1) else 1 / 2
  t τ θ := if τ < 1 / 2 then (if θ < 1 / 2 then 0 else 1 / 2) else 1 / 8

/-- **Incentive compatibility does not imply that `q` is increasing in the ex ante type** (Börgers,
pp. 210 and 214, stated without an example); the converse of Proposition 11.6 is false. In the
model with `F(θ|τ) = θ + a τ (θ² - θ)`, which for `0 < a < 1` satisfies all assumptions of p. 205,
`switchMechanism` is incentive compatible and individually rational, but every ex post type above
`1/2` gets the good with probability `1` after a report `τ < 1/2` and with probability `1/2` after a
higher report. -/
theorem claim_11_2_not_monotone {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    switchMechanism.IsUnitAlloc (linModel a ha) ∧ switchMechanism.IsIC (linModel a ha) ∧
      switchMechanism.IsIR (linModel a ha) ∧
      ∀ τ < 1 / 2, ∀ τ' ≥ 1 / 2, ∀ θ ≥ 1 / 2,
        switchMechanism.q τ' θ < switchMechanism.q τ θ := by
  have hu : switchMechanism.IsUnitAlloc (linModel a ha) := fun τ _ θ _ => by
    simp only [switchMechanism]
    split_ifs <;> norm_num
  have hp : switchMechanism.IsICPost (linModel a ha) := fun τ _ θ _ θ' _ => by
    simp only [switchMechanism, SeqMechanism.u]
    split_ifs <;> linarith
  have hU : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      switchMechanism.Uhat (linModel a ha) τ' τ = 1 / 8 + a * τ / 12 := by
    intro τ' hτ' τ hτ
    rw [hp.Uhat_eq hu hτ' τ]
    by_cases h : τ' < 1 / 2
    · rw [linModel_surplus_threshold ha hτ (p := 1 / 2) ⟨by norm_num, by norm_num⟩ fun θ _ =>
        ⟨fun h1 => by simp only [switchMechanism, h, h1, ↓reduceIte],
          fun h1 => by simp only [switchMechanism, h, not_lt.2 h1.le, ↓reduceIte]⟩]
      have : (linModel a ha).lo < 1 / 2 := by change (0 : ℝ) < 1 / 2; norm_num
      simp only [SeqMechanism.u, switchMechanism, h, this, ↓reduceIte]
      ring
    · have e : switchMechanism.q τ' = fun _ => 1 / 2 := by
        funext θ
        simp only [switchMechanism, h, ↓reduceIte]
      rw [e, linModel_surplus_const ha hτ]
      simp only [SeqMechanism.u, switchMechanism, h, ↓reduceIte]
      change 0 * _ - _ + _ = _
      ring
  refine ⟨hu, proposition_11_2.2 ⟨hp, fun τ hτ τ' hτ' => ?_⟩, fun τ hτ => ?_,
    fun τ hτ τ' hτ' θ hθ => ?_⟩
  · rw [SeqMechanism.U, hU τ' hτ' τ hτ, hU τ hτ τ hτ]
  · rw [SeqMechanism.U, hU τ hτ τ hτ]
    have := mul_nonneg ha.1 hτ.1
    change 0 ≤ a * τ at this
    linarith
  · simp only [switchMechanism, hτ, not_lt.2 hτ', not_lt.2 hθ, ↓reduceIte]
    norm_num

/-- All ex ante types but the lowest buy the good at the price `1/2` before they learn `θ`. -/
noncomputable def advanceSaleExceptLowest : SeqMechanism where
  q τ _ := if τ = 0 then 0 else 1
  t τ _ := if τ = 0 then 0 else 1 / 2

/-- **The formula of Proposition 11.4(i) can fail at the lowest ex ante type** (Börgers, p. 212). In
the model `linModel a` with `a > 0` the mechanism `advanceSaleExceptLowest` is incentive compatible
and individually rational, and `U` has at `τ = 0` the one-sided derivative `a/6`, but
`-∫ q(0, θ) ∂F(θ|0)/∂τ dθ = 0`. -/
theorem proposition_11_4_i_printed_false_at_end {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h0 : 0 < a) : advanceSaleExceptLowest.IsUnitAlloc (linModel a ha) ∧
      advanceSaleExceptLowest.IsIC (linModel a ha) ∧
      advanceSaleExceptLowest.IsIR (linModel a ha) ∧
      HasDerivWithinAt (advanceSaleExceptLowest.U (linModel a ha)) (a / 6) (Set.Icc 0 1) 0 ∧
      -∫ θ in (0 : ℝ)..1, advanceSaleExceptLowest.q 0 θ * (linModel a ha).dF 0 θ ≠ a / 6 := by
  have hu : advanceSaleExceptLowest.IsUnitAlloc (linModel a ha) := fun τ _ θ _ => by
    simp only [advanceSaleExceptLowest]
    split_ifs <;> norm_num
  have hp : advanceSaleExceptLowest.IsICPost (linModel a ha) := fun τ _ θ _ θ' _ => by
    simp only [advanceSaleExceptLowest, SeqMechanism.u]
    exact le_rfl
  have hU : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      advanceSaleExceptLowest.Uhat (linModel a ha) τ' τ = if τ' = 0 then 0 else a * τ / 6 := by
    intro τ' hτ' τ hτ
    rw [hp.Uhat_eq hu hτ' τ]
    have e : advanceSaleExceptLowest.q τ' = fun _ => if τ' = 0 then 0 else 1 := rfl
    rw [e, linModel_surplus_const ha hτ]
    simp only [SeqMechanism.u, advanceSaleExceptLowest]
    change 0 * _ - _ + _ = _
    split_ifs <;> ring
  have hUU : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      advanceSaleExceptLowest.U (linModel a ha) τ = a * τ / 6 := fun τ hτ => by
    rw [SeqMechanism.U, hU τ hτ τ hτ]
    split_ifs with h
    · rw [h]
      ring
    · rfl
  have hnn : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a * τ / 6 := fun τ hτ => by
    have := mul_nonneg ha.1 hτ.1
    linarith
  refine ⟨hu, proposition_11_2.2 ⟨hp, fun τ hτ τ' hτ' => ?_⟩, fun τ hτ => ?_, ?_, ?_⟩
  · rw [hUU τ hτ, hU τ' hτ' τ hτ]
    split_ifs
    · exact hnn τ hτ
    · exact le_rfl
  · rw [hUU τ hτ]
    exact hnn τ hτ
  · have h1 : HasDerivAt (fun τ : ℝ => a * τ / 6) (a / 6) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_mul a).div_const 6
      simpa using this
    exact h1.hasDerivWithinAt.congr hUU (hUU 0 ⟨le_rfl, zero_le_one⟩)
  · simp only [advanceSaleExceptLowest, ↓reduceIte, zero_mul, intervalIntegral.integral_zero,
      neg_zero]
    exact (by positivity : (0 : ℝ) < a / 6).ne

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The dynamic revelation principle

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 206-208).

* `DynGame A B`: a mechanism in which the buyer first chooses `a` (after learning `τ`) and then an
  element of `B a` (after learning `θ`). `a` and `b` are the buyer's complete plans for the moves
  before and after she learns `θ`; moves of nature and the seller's randomisation are contained in
  the probability `win` of getting the good and the expected payment `pay`. This is the reduced form
  of an arbitrary game form in the sense of p. 207.
* `DynStrategy`: a pair `(σ₁, σ₂)`, where `σ₂` depends on both types and on the first action.
* `DynGame.IsOptimal`: `σ` is optimal. After the first action that `σ` prescribes, the second action
  is best for every `θ`, and no first action followed by any plan is better. (As in Proposition 2.1,
  optimality is required for every type, not for almost every type.) Nothing is required
  after a first action that `σ` does not prescribe.
* `proposition_11_1`: the dynamic revelation principle; `proposition_11_1_ex_ante`: the version for
  strategies that are only required to be optimal ex ante.
* `isIC_iff_truth_optimal`: Definition 11.2 says that truth-telling is an optimal strategy.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-- **A dynamic mechanism** (Börgers, p. 207), in reduced form; see the header of the module. -/
structure DynGame (A : Type*) (B : A → Type*) where
  win : ∀ a, B a → ℝ
  pay : ∀ a, B a → ℝ
  win_mem : ∀ a b, win a b ∈ Set.Icc (0 : ℝ) 1

/-- A strategy `σ = (σ₁, σ₂)` of the buyer (Börgers, pp. 206-207): `first τ` is the first action and
`second τ θ a` the action after the first action `a`. -/
structure DynStrategy (A : Type*) (B : A → Type*) where
  first : ℝ → A
  second : ℝ → ℝ → ∀ a, B a

namespace DynGame

variable {A : Type*} {B : A → Type*} (G : DynGame A B) (M : SeqModel)

/-- The utility of the ex post type `θ` after the actions `a` and `b`. -/
def payoff (θ : ℝ) (a : A) (b : B a) : ℝ := θ * G.win a b - G.pay a b

/-- The expected utility of the ex ante type `τ` from the first action `a` and the plan `s`. -/
noncomputable def value (τ : ℝ) (a : A) (s : ℝ → B a) : ℝ :=
  ∫ θ in M.lo..M.hi, G.payoff θ a (s θ) * M.dens τ θ

/-- The expected utility of the ex ante type `τ` from the strategy `σ`. -/
noncomputable def strategyValue (σ : DynStrategy A B) (τ : ℝ) : ℝ :=
  G.value M τ (σ.first τ) fun θ => σ.second τ θ (σ.first τ)

/-- `σ` is optimal ex ante: no first action followed by a plan whose expected utility exists is
better, for any ex ante type. -/
def IsExAnteOptimal (σ : DynStrategy A B) : Prop :=
  ∀ τ ∈ M.anteSet, ∀ a, ∀ s : ℝ → B a,
    IntervalIntegrable (fun θ => G.payoff θ a (s θ) * M.dens τ θ) volume M.lo M.hi →
    G.value M τ a s ≤ G.strategyValue M σ τ

/-- `σ` is optimal: it is optimal ex ante, and after the first action that it prescribes the second
action is best for every ex post type. -/
def IsOptimal (σ : DynStrategy A B) : Prop :=
  (∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, ∀ b : B (σ.first τ),
    G.payoff θ _ b ≤ G.payoff θ _ (σ.second τ θ (σ.first τ))) ∧ G.IsExAnteOptimal M σ

/-- The direct mechanism in which the reports of `θ` and `τ` replace the strategy `σ`. -/
def toDirect (σ : DynStrategy A B) : SeqMechanism where
  q τ θ := G.win (σ.first τ) (σ.second τ θ (σ.first τ))
  t τ θ := G.pay (σ.first τ) (σ.second τ θ (σ.first τ))

end DynGame

/-- A direct mechanism as a game: the actions are the reports. -/
def SeqMechanism.game (K : SeqMechanism) {M : SeqModel} (hK : K.IsUnitAlloc M) :
    DynGame M.anteSet fun _ => M.postSet where
  win a b := K.q a b
  pay a b := K.t a b
  win_mem a b := hK a a.2 b b.2

/-- The truthful strategy in a direct mechanism. (The projections are only there to have reports
for all real numbers.) -/
noncomputable def SeqModel.truth (M : SeqModel) :
    DynStrategy M.anteSet fun _ => M.postSet where
  first τ := Set.projIcc _ _ M.ante.lo_lt_hi.le τ
  second _ θ _ := Set.projIcc _ _ M.lo_lt_hi.le θ

theorem SeqModel.truth_first (M : SeqModel) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    M.truth.first τ = ⟨τ, hτ⟩ := Set.projIcc_of_mem M.ante.lo_lt_hi.le hτ

theorem SeqModel.truth_second (M : SeqModel) {θ : ℝ} (hθ : θ ∈ M.postSet) (τ : ℝ)
    (a : M.anteSet) : M.truth.second τ θ a = ⟨θ, hθ⟩ := Set.projIcc_of_mem M.lo_lt_hi.le hθ

variable {K : SeqMechanism} {M : SeqModel}

theorem strategyValue_truth (hK : K.IsUnitAlloc M) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    (K.game hK).strategyValue M M.truth τ = K.U M τ := by
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
  simp only [DynGame.payoff, SeqMechanism.game, M.truth_first hτ, M.truth_second hθ,
    SeqMechanism.u]

theorem isExAnteOptimal_truth_iff (hK : K.IsUnitAlloc M) :
    (K.game hK).IsExAnteOptimal M M.truth ↔ K.IsICAnte M := by
  constructor
  · intro h τ hτ τ' hτ' r hr hi
    have e : ∀ θ ∈ Set.uIcc M.lo M.hi, (θ * K.q τ' (r θ) - K.t τ' (r θ)) * M.dens τ θ =
        (K.game hK).payoff θ ⟨τ', hτ'⟩ (Set.projIcc _ _ M.lo_lt_hi.le (r θ)) * M.dens τ θ := by
      intro θ hθ
      rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
      simp only [DynGame.payoff, SeqMechanism.game, Set.projIcc_of_mem _ (hr θ hθ)]
    rw [← strategyValue_truth hK hτ, intervalIntegral.integral_congr e]
    refine h τ hτ ⟨τ', hτ'⟩ (fun θ => Set.projIcc _ _ M.lo_lt_hi.le (r θ)) (hi.congr ?_)
    intro θ hθ
    exact e θ (Set.uIoc_subset_uIcc hθ)
  · intro h τ hτ a s hi
    rw [strategyValue_truth hK hτ]
    exact h τ hτ a a.2 (fun θ => s θ) (fun θ _ => (s θ).2) hi

/-- **Definition 11.2** (Börgers, p. 208): a direct mechanism is incentive compatible iff the
truthful strategy is optimal in it. -/
theorem isIC_iff_truth_optimal (hK : K.IsUnitAlloc M) :
    K.IsIC M ↔ (K.game hK).IsOptimal M M.truth := by
  refine and_congr ⟨fun h τ hτ θ hθ b => ?_, fun h τ hτ θ hθ θ' hθ' => ?_⟩
    (isExAnteOptimal_truth_iff hK).symm
  · rw [M.truth_second hθ, DynGame.payoff, DynGame.payoff]
    simp only [SeqMechanism.game, M.truth_first hτ]
    exact h τ hτ θ hθ b b.2
  · have := h τ hτ θ hθ ⟨θ', hθ'⟩
    rw [M.truth_second hθ, DynGame.payoff, DynGame.payoff] at this
    simpa only [SeqMechanism.game, M.truth_first hτ, SeqMechanism.u] using this

variable {A : Type*} {B : A → Type*}

theorem DynGame.toDirect_isUnitAlloc (G : DynGame A B) (σ : DynStrategy A B) (M : SeqModel) :
    (G.toDirect σ).IsUnitAlloc M := fun _ _ _ _ => G.win_mem _ _

theorem DynGame.toDirect_U (G : DynGame A B) (σ : DynStrategy A B) (M : SeqModel) (τ : ℝ) :
    (G.toDirect σ).U M τ = G.strategyValue M σ τ := rfl

theorem DynGame.toDirect_isICAnte {G : DynGame A B} {σ : DynStrategy A B} {M : SeqModel}
    (h : G.IsExAnteOptimal M σ) : (G.toDirect σ).IsICAnte M :=
  fun τ hτ τ' _ r _ hi => h τ hτ (σ.first τ') (fun θ => σ.second τ' (r θ) (σ.first τ')) hi

theorem DynGame.toDirect_isIC {G : DynGame A B} {σ : DynStrategy A B} {M : SeqModel}
    (h : G.IsOptimal M σ) : (G.toDirect σ).IsIC M :=
  ⟨fun τ hτ θ hθ θ' _ => h.1 τ hτ θ hθ (σ.second τ θ' (σ.first τ)), toDirect_isICAnte h.2⟩

/-- **Proposition 11.1 (Dynamic Revelation Principle)** (Börgers, p. 207). For every dynamic
mechanism and every optimal strategy `σ` of the buyer there is a direct mechanism with an optimal
strategy `σ'` such that (i) `σ'` tells the truth about `τ`, and about `θ` after a true report of
`τ`; (ii) for all types the probability of getting the good and the payment are the probability and
the expected payment that result from `σ`. -/
theorem proposition_11_1 (G : DynGame A B) (M : SeqModel) (σ : DynStrategy A B)
    (h : G.IsOptimal M σ) : ∃ (K : SeqMechanism) (hK : K.IsUnitAlloc M)
      (σ' : DynStrategy M.anteSet fun _ => M.postSet),
      (K.game hK).IsOptimal M σ' ∧
      (∀ τ ∈ M.anteSet, (σ'.first τ : ℝ) = τ ∧
        ∀ θ ∈ M.postSet, (σ'.second τ θ (σ'.first τ) : ℝ) = θ) ∧
      ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
        K.q τ θ = G.win (σ.first τ) (σ.second τ θ (σ.first τ)) ∧
        K.t τ θ = G.pay (σ.first τ) (σ.second τ θ (σ.first τ)) := by
  refine ⟨G.toDirect σ, G.toDirect_isUnitAlloc σ M, M.truth,
    (isIC_iff_truth_optimal _).1 (DynGame.toDirect_isIC h), fun τ hτ => ⟨?_, fun θ hθ => ?_⟩,
    fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  · rw [M.truth_first hτ]
  · rw [M.truth_second hθ]

/-- **Proposition 11.1 for strategies that are optimal ex ante** (Börgers, p. 207): if `σ` is only
required to maximise the expected utility of every ex ante type, then so does truth-telling in the
direct mechanism. -/
theorem proposition_11_1_ex_ante (G : DynGame A B) (M : SeqModel) (σ : DynStrategy A B)
    (h : G.IsExAnteOptimal M σ) : ∃ (K : SeqMechanism) (hK : K.IsUnitAlloc M),
      (K.game hK).IsExAnteOptimal M M.truth ∧
      ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
        K.q τ θ = G.win (σ.first τ) (σ.second τ θ (σ.first τ)) ∧
        K.t τ θ = G.pay (σ.first τ) (σ.second τ θ (σ.first τ)) :=
  ⟨G.toDirect σ, G.toDirect_isUnitAlloc σ M,
    (isExAnteOptimal_truth_iff _).2 (DynGame.toDirect_isICAnte h), fun _ _ _ _ => ⟨rfl, rfl⟩⟩

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal sequential screening

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 216-219).

* `SeqMechanism.IsFeasible`, `SeqMechanism.IsProfitMax`: the seller maximises expected profit over
  all incentive compatible and individually rational direct mechanisms with a measurable allocation
  rule. The cost `c` of giving up the good is zero in Section 11.2.1.
* `proposition_11_8_iff`: under Assumption 11.1 the exact characterisation. A feasible mechanism is
  optimal iff `U(τ̲) = 0` and, with probability one, `q = 1` where `ψ > c` and `q = 0` where
  `ψ < c`.
* `proposition_11_8`: the mechanism (11.10)-(11.12) is incentive compatible, individually rational
  and optimal; `proposition_11_8_exists`: it exists.
* `proposition_11_8_only_if`: the converse, corrected. If `ψ` is strictly increasing in `θ`, then
  every optimal mechanism has the form (11.10)-(11.11) for almost every `τ` and every `θ` other than
  the cut-off. The printed "only if" is refuted in the module `SeqExamples`.
* `proposition_11_8_all_mechanisms`: with Proposition 11.1 the mechanism is optimal among all
  dynamic mechanisms.
* `claim_11_2_option_menu`: the optimal mechanism as a menu of option contracts.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

variable {K : SeqMechanism} {M : SeqModel} {C : ℝ}

/-- A direct mechanism that the seller can choose: incentive compatible, individually rational, with
probabilities as allocations and a measurable allocation rule. -/
structure SeqMechanism.IsFeasible (K : SeqMechanism) (M : SeqModel) : Prop where
  unit : K.IsUnitAlloc M
  meas : K.IsMeasurable M
  ic : K.IsIC M
  ir : K.IsIR M

/-- The mechanism maximises the seller's expected profit among all feasible direct mechanisms. -/
def SeqMechanism.IsProfitMax (K : SeqMechanism) (M : SeqModel) (c : ℝ) : Prop :=
  K.IsFeasible M ∧ ∀ K' : SeqMechanism, K'.IsFeasible M → K'.profit M c ≤ K.profit M c

/-! ### Mechanisms that agree on the rectangle of types -/

/-- The two mechanisms agree for all types. -/
def SeqMechanism.Agree (K K' : SeqMechanism) (M : SeqModel) : Prop :=
  ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.q τ θ = K'.q τ θ ∧ K.t τ θ = K'.t τ θ

theorem SeqMechanism.Agree.symm {K K' : SeqMechanism} (h : K.Agree K' M) : K'.Agree K M :=
  fun τ hτ θ hθ => ⟨(h τ hτ θ hθ).1.symm, (h τ hτ θ hθ).2.symm⟩

theorem SeqMechanism.Agree.Uhat_eq {K K' : SeqMechanism} (h : K.Agree K' M) {τ' : ℝ}
    (hτ' : τ' ∈ M.anteSet) (τ : ℝ) : K.Uhat M τ' τ = K'.Uhat M τ' τ := by
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
  simp only [SeqMechanism.u, h τ' hτ' θ hθ]

theorem SeqMechanism.Agree.isIC {K K' : SeqMechanism} (h : K.Agree K' M) (hK : K.IsIC M) :
    K'.IsIC M := by
  obtain ⟨h1, h2⟩ := proposition_11_2.1 hK
  refine proposition_11_2.2 ⟨fun τ hτ θ hθ θ' hθ' => ?_, fun τ hτ τ' hτ' => ?_⟩
  · have := h1 τ hτ θ hθ θ' hθ'
    unfold SeqMechanism.u at this ⊢
    rwa [(h τ hτ θ hθ).1, (h τ hτ θ hθ).2, (h τ hτ θ' hθ').1, (h τ hτ θ' hθ').2] at this
  · rw [SeqMechanism.U, ← h.Uhat_eq hτ' τ, ← h.Uhat_eq hτ τ]
    exact h2 τ hτ τ' hτ'

theorem SeqMechanism.Agree.isFeasible {K K' : SeqMechanism} (h : K.Agree K' M)
    (hK : K.IsFeasible M) : K'.IsFeasible M := by
  have hU : ∀ τ ∈ M.anteSet, K.U M τ = K'.U M τ := fun τ hτ => h.Uhat_eq hτ τ
  refine ⟨fun τ hτ θ hθ => ?_, ?_, h.isIC hK.ic, fun τ hτ => ?_⟩
  · rw [← (h τ hτ θ hθ).1]
    exact hK.unit τ hτ θ hθ
  · refine AEStronglyMeasurable.congr hK.meas ?_
    filter_upwards [M.ae_rect_mem] with z hz
    exact (h z.1 hz.1 z.2 hz.2).1
  · rw [← hU τ hτ]
    exact hK.ir τ hτ

theorem SeqMechanism.Agree.profit_eq {K K' : SeqMechanism} (h : K.Agree K' M) (c : ℝ) :
    K.profit M c = K'.profit M c := by
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [Set.uIcc_of_le M.ante.lo_lt_hi.le] at hτ
  have : ∫ θ in M.lo..M.hi, (K.t τ θ - c * K.q τ θ) * M.dens τ θ =
      ∫ θ in M.lo..M.hi, (K'.t τ θ - c * K'.q τ θ) * M.dens τ θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
    simp only [h τ hτ θ hθ]
  simp only [this]

theorem SeqMechanism.Agree.isProfitMax {K K' : SeqMechanism} (h : K.Agree K' M) {c : ℝ}
    (hK : K.IsProfitMax M c) : K'.IsProfitMax M c :=
  ⟨h.isFeasible hK.1, fun K'' h'' => by rw [← h.profit_eq]; exact hK.2 K'' h''⟩

/-! ### The largest value of the profit -/

/-- `∫∫ max(ψ - c, 0) f g`, an upper bound for the profit that is attained under Assumption 11.1. -/
noncomputable def SeqModel.maxProfit (M : SeqModel) (c : ℝ) : ℝ :=
  ∫ z, max (M.virt z.1 z.2 - c) 0 * (M.dens z.1 z.2 * M.ante.dens z.1) ∂M.rect

/-- The allocation rule serves the types with `ψ > c` and not those with `ψ < c`, with probability
one. -/
def SeqMechanism.IsPointwiseMax (K : SeqMechanism) (M : SeqModel) (c : ℝ) : Prop :=
  ∀ᵐ z ∂M.law, (c < M.virt z.1 z.2 → K.q z.1 z.2 = 1) ∧ (M.virt z.1 z.2 < c → K.q z.1 z.2 = 0)

/-- Every feasible mechanism yields at most `maxProfit`, with equality iff `U(τ̲) = 0` and the rule
maximises (11.8) pointwise, with probability one. This needs no regularity assumption. -/
theorem SeqMechanism.IsFeasible.profit_le (hK : K.IsFeasible M) (hM : M.IsSmooth C) (c : ℝ) :
    K.profit M c ≤ M.maxProfit c ∧
      (K.profit M c = M.maxProfit c ↔ K.U M M.ante.lo = 0 ∧ K.IsPointwiseMax M c) := by
  set d : ℝ × ℝ → ℝ := fun z => M.dens z.1 z.2 * M.ante.dens z.1 with hd
  obtain ⟨i1, -⟩ := hK.unit.integrable_virt hM hK.meas c
  -- the case `q = 1` gives integrability of `(ψ - c) f g`
  have hone : (⟨fun _ _ => 1, fun _ _ => 0⟩ : SeqMechanism).IsUnitAlloc M := fun _ _ _ _ => by
    simp
  obtain ⟨i2, -⟩ := hone.integrable_virt hM aestronglyMeasurable_const c
  have i3 : Integrable (fun z : ℝ × ℝ => max (M.virt z.1 z.2 - c) 0 * d z) M.rect := by
    refine i2.pos_part.congr (Filter.Eventually.of_forall fun z => ?_)
    have h0 : 0 ≤ d z := mul_nonneg (M.dens_nonneg _ _) (M.ante.dens_nonneg _)
    change max ((M.virt z.1 z.2 - c) * 1 * d z) 0 = max (M.virt z.1 z.2 - c) 0 * d z
    rw [mul_one, max_mul_of_nonneg _ _ h0, zero_mul]
  have hrev := claim_11_2_equation_11_8 hM hK.unit hK.meas hK.ic c
  rw [M.integral_rect (h := fun τ θ => (M.virt τ θ - c) * K.q τ θ *
    (M.dens τ θ * M.ante.dens τ)) i1] at hrev
  have hgap : M.maxProfit c - K.profit M c = (∫ z, (max (M.virt z.1 z.2 - c) 0 * d z -
      (M.virt z.1 z.2 - c) * K.q z.1 z.2 * d z) ∂M.rect) + K.U M M.ante.lo := by
    rw [integral_sub i3 i1, hrev, SeqModel.maxProfit]
    ring
  have hnn : ∀ᵐ z ∂M.rect, 0 ≤ max (M.virt z.1 z.2 - c) 0 * d z -
      (M.virt z.1 z.2 - c) * K.q z.1 z.2 * d z := by
    filter_upwards [M.ae_rect_mem] with z hz
    have h0 : 0 ≤ d z := mul_nonneg (M.dens_nonneg _ _) (M.ante.dens_nonneg _)
    rw [← sub_mul]
    refine mul_nonneg ?_ h0
    have hq := hK.unit _ hz.1 _ hz.2
    rcases le_total (M.virt z.1 z.2 - c) 0 with h | h
    · rw [max_eq_right h]
      nlinarith [hq.1]
    · rw [max_eq_left h]
      nlinarith [hq.2]
  have hint := integral_nonneg_of_ae hnn
  have hU := hK.ir _ M.ante_lo_mem
  refine ⟨by linarith, ?_⟩
  have hiff : (∫ z, (max (M.virt z.1 z.2 - c) 0 * d z -
      (M.virt z.1 z.2 - c) * K.q z.1 z.2 * d z) ∂M.rect) = 0 ↔ K.IsPointwiseMax M c := by
    rw [integral_eq_zero_iff_of_nonneg_ae hnn (i3.sub i1), SeqMechanism.IsPointwiseMax,
      M.ae_law_iff]
    refine Filter.eventually_congr ?_
    filter_upwards [M.ae_rect_mem] with z hz
    have h0 : 0 < d z := mul_pos (M.dens_pos _ _ hz.2) (M.ante.dens_pos _ hz.1)
    change max (M.virt z.1 z.2 - c) 0 * d z - (M.virt z.1 z.2 - c) * K.q z.1 z.2 * d z = 0 ↔ _
    rw [← sub_mul, mul_eq_zero, or_iff_left h0.ne']
    rcases lt_trichotomy (M.virt z.1 z.2) c with h | h | h
    · rw [max_eq_right (by linarith)]
      refine ⟨fun h' => ⟨fun h2 => absurd h2 (not_lt.2 h.le), fun _ => ?_⟩, fun h' => ?_⟩
      · have : (M.virt z.1 z.2 - c) * K.q z.1 z.2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by linarith)
      · rw [h'.2 h]
        ring
    · simp [h]
    · rw [max_eq_left (by linarith)]
      refine ⟨fun h' => ⟨fun _ => ?_, fun h2 => absurd h2 (not_lt.2 h.le)⟩, fun h' => ?_⟩
      · have : (M.virt z.1 z.2 - c) * (1 - K.q z.1 z.2) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left (by linarith)
        linarith
      · rw [h'.1 h]
        ring
  rw [← hiff]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

/-- The transfer `t(τ̲, θ̲)` for which the lowest ex ante type gets the expected utility zero. -/
noncomputable def SeqModel.zeroRent (M : SeqModel) (q : ℝ → ℝ → ℝ) : ℝ :=
  M.lo * q M.ante.lo M.lo + M.surplus (q M.ante.lo) M.ante.lo

/-- An increasing allocation rule that maximises (11.8) pointwise is optimal, with the transfers of
Proposition 11.5 and `U(τ̲) = 0`. -/
theorem SeqModel.implement_isProfitMax (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ} {c : ℝ}
    (hq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ τ ∈ M.anteSet, MonotoneOn (q τ) M.postSet)
    (h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => q τ θ) M.anteSet)
    (h3 : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
      (c < M.virt τ θ → q τ θ = 1) ∧ (M.virt τ θ < c → q τ θ = 0)) :
    (M.implement q (M.zeroRent q)).IsProfitMax M c ∧
      (M.implement q (M.zeroRent q)).U M M.ante.lo = 0 ∧
      (M.implement q (M.zeroRent q)).profit M c = M.maxProfit c := by
  have hr : ∀ τ ∈ M.anteSet, M.IsRule (q τ) := fun τ hτ => ⟨h1 τ hτ, hq τ hτ⟩
  have hU : (M.implement q (M.zeroRent q)).U M M.ante.lo = 0 := by
    rw [M.implement_U_lowest hr, SeqModel.zeroRent]
    ring
  have hic := (proposition_11_6_transfer hM hq h1 h2 (M.zeroRent q)).1
  have hF : (M.implement q (M.zeroRent q)).IsFeasible M :=
    ⟨hq, M.aestronglyMeasurable_of_monotone h1 h2, hic,
      (proposition_11_7 hM (M.implement_isUnitAlloc hr _) hic).2 hU.ge⟩
  have hv := ((hF.profit_le hM c).2).2 ⟨hU, M.ae_law_iff.2 (by
    filter_upwards [M.ae_rect_mem] with z hz
    exact h3 z.1 hz.1 z.2 hz.2)⟩
  exact ⟨⟨hF, fun K' hK' => by rw [hv]; exact (hK'.profit_le hM c).1⟩, hU, hv⟩

/-- **The rule (11.9)** (Börgers, p. 217): serve the buyer iff `ψ(τ, θ) ≥ c`; and the rule that
does not serve her if `ψ(τ, θ) = c`. Under Assumption 11.1 both are optimal with the transfers of
Proposition 11.5. -/
theorem claim_11_2_equation_11_9 (hM : M.IsSmooth C) (hr : M.IsRegular) (c : ℝ) :
    (M.implement (fun τ θ => if c ≤ M.virt τ θ then 1 else 0)
      (M.zeroRent fun τ θ => if c ≤ M.virt τ θ then 1 else 0)).IsProfitMax M c ∧
    (M.implement (fun τ θ => if c < M.virt τ θ then 1 else 0)
      (M.zeroRent fun τ θ => if c < M.virt τ θ then 1 else 0)).IsProfitMax M c := by
  constructor
  · refine (M.implement_isProfitMax hM (fun τ _ θ _ => ?_) (fun τ hτ θ hθ θ' hθ' hle => ?_)
      (fun θ hθ τ hτ τ' hτ' hle => ?_) fun τ _ θ _ => ⟨fun h => ?_, fun h => ?_⟩).1
    · split_ifs <;> norm_num
    · split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans (hr.1 τ hτ hθ hθ' hle)) b
      · exact zero_le_one
      · exact le_rfl
    · beta_reduce
      split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans (hr.2 θ hθ hτ hτ' hle)) b
      · exact zero_le_one
      · exact le_rfl
    · simp only [h.le, ↓reduceIte]
    · simp only [not_le.2 h, ↓reduceIte]
  · refine (M.implement_isProfitMax hM (fun τ _ θ _ => ?_) (fun τ hτ θ hθ θ' hθ' hle => ?_)
      (fun θ hθ τ hτ τ' hτ' hle => ?_) fun τ _ θ _ => ⟨fun h => ?_, fun h => ?_⟩).1
    · split_ifs <;> norm_num
    · split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans_le (hr.1 τ hτ hθ hθ' hle)) b
      · exact zero_le_one
      · exact le_rfl
    · beta_reduce
      split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans_le (hr.2 θ hθ hτ hτ' hle)) b
      · exact zero_le_one
      · exact le_rfl
    · simp only [h, ↓reduceIte]
    · simp only [not_lt.2 h.le, ↓reduceIte]

/-- **Proposition 11.8, the exact condition** (Börgers, pp. 216-218, corrected). Under Assumption
11.1 a direct mechanism is optimal iff it is feasible, `U(τ̲) = 0`, and with probability one
`q(τ, θ) = 1` if `ψ(τ, θ) > c` and `q(τ, θ) = 0` if `ψ(τ, θ) < c`. Nothing is said about types with
`ψ(τ, θ) = c`, who can have positive probability (`proposition_11_8_ties_printed_false`). -/
theorem proposition_11_8_iff (hM : M.IsSmooth C) (hr : M.IsRegular) (c : ℝ) :
    K.IsProfitMax M c ↔
      K.IsFeasible M ∧ K.U M M.ante.lo = 0 ∧ K.IsPointwiseMax M c := by
  refine and_congr_right fun hK => ?_
  rw [← (hK.profit_le hM c).2]
  obtain ⟨h1, h2⟩ := claim_11_2_equation_11_9 hM hr c
  set K₀ := M.implement (fun τ θ => if c ≤ M.virt τ θ then 1 else 0)
    (M.zeroRent fun τ θ => if c ≤ M.virt τ θ then 1 else 0) with hK₀
  have h3 : K₀.profit M c = M.maxProfit c := by
    refine ((h1.1.profit_le hM c).2).2 ⟨?_, M.ae_law_iff.2 (Filter.Eventually.of_forall
      fun z => ⟨fun h => ?_, fun h => ?_⟩)⟩
    · rw [hK₀, M.implement_U_lowest (q := fun τ θ => if c ≤ M.virt τ θ then 1 else 0)
        fun τ hτ => h1.1.ic.1.isRule h1.1.unit hτ, SeqModel.zeroRent]
      ring
    · change (if c ≤ M.virt z.1 z.2 then (1 : ℝ) else 0) = 1
      simp only [h.le, ↓reduceIte]
    · change (if c ≤ M.virt z.1 z.2 then (1 : ℝ) else 0) = 0
      simp only [not_le.2 h, ↓reduceIte]
  constructor
  · intro h
    exact le_antisymm (hK.profit_le hM c).1 (h3 ▸ h K₀ h1.1)
  · intro h K' hK'
    rw [h]
    exact (hK'.profit_le hM c).1

/-! ### The cut-off form of the optimal mechanism -/

theorem SeqModel.IsThreshold.primitive {r : ℝ → ℝ} {p : ℝ} (h : M.IsThreshold r p)
    (hr : M.IsRule r) (hp : p ∈ M.postSet) {θ : ℝ} (hθ : θ ∈ M.postSet) :
    ∫ x in M.lo..θ, r x = θ * r θ - p * r θ := by
  have h1 := Screening.eq_postedPrice_of_threshold h
  have h2 := Screening.rent_postedPrice (lo := M.lo) (hi := M.hi) hp (hr.2 p hp) hθ
  rw [Screening.postedPrice_t, ← h1 θ hθ] at h2
  have h3 : ∫ x in M.lo..θ, r x = ∫ x in M.lo..θ, (Screening.postedPrice p (r p)).q x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hθ.1] at hx
    exact h1 x ⟨hx.1, hx.2.trans hθ.2⟩
  linarith

theorem SeqModel.isRule_cutoff (M : SeqModel) (p : ℝ) :
    M.IsRule (fun θ => if p ≤ θ then 1 else 0) ∧
      M.IsThreshold (fun θ => if p ≤ θ then 1 else 0) p := by
  refine ⟨⟨fun x _ y _ hxy => ?_, fun θ _ => ?_⟩, fun θ _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · beta_reduce
    split_ifs with a b
    · exact le_rfl
    · exact absurd (a.trans hxy) b
    · exact zero_le_one
    · exact le_rfl
  · beta_reduce
    split_ifs <;> norm_num
  · simp only [not_le.2 h, ↓reduceIte]
  · simp only [h.le, ↓reduceIte]

/-- Integration by parts: `∫_p^{hi} (1 - F) = ∫_p^{hi} θ f - p (1 - F(p))`. -/
theorem SeqModel.IsThreshold.surplus_eq_mean {r : ℝ → ℝ} {p : ℝ} (h : M.IsThreshold r p)
    (hp : p ∈ M.postSet) (τ : ℝ) : M.surplus r τ =
      (∫ θ in p..M.hi, θ * M.dens τ θ) - p * (1 - M.F τ p) := by
  obtain ⟨hr', h'⟩ := M.isRule_cutoff p
  have hw : IntervalIntegrable (fun θ => (θ - p) * M.dens τ θ) volume M.lo M.hi :=
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul (by fun_prop)
  have e0 : M.surplus r τ = M.surplus (fun θ => if p ≤ θ then 1 else 0) τ := by
    rw [h.surplus_eq hp, h'.surplus_eq hp]
  have e1 : ∫ θ in p..M.hi, M.dens τ θ = 1 - M.F τ p := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (M.intervalIntegrable_dens τ M.lo p) (M.intervalIntegrable_dens τ p M.hi)
    rw [M.integral_dens] at this
    unfold SeqModel.F
    linarith
  have j1 : IntervalIntegrable (fun θ => θ * M.dens τ θ) volume p M.hi :=
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul continuousOn_id
  rw [e0, SeqModel.surplus_eq hr', ← e1, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub j1 ((M.intervalIntegrable_dens τ _ _).const_mul p)]
  have e2 := (h'.integral_eq hp hw).2
  calc _ = ∫ θ in M.lo..M.hi, (if p ≤ θ then 1 else 0) * ((θ - p) * M.dens τ θ) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
        simp only [h'.primitive hr' hp hθ]
        ring
    _ = _ := by
        rw [e2]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        ring

/-- **The mechanism of Proposition 11.8** (Börgers, pp. 217-218), equations (11.10)-(11.12), with
the cut-off `p(τ) = min {θ | ψ(τ, θ) ≥ c}` and `t₀` from Proposition 11.5. -/
structure SeqMechanism.IsCutoffMechanism (K : SeqMechanism) (M : SeqModel) (c : ℝ) : Prop where
  alloc : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.q τ θ = if M.cutoff c τ ≤ θ then 1 else 0
  pay : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.t τ θ =
    if M.cutoff c τ ≤ θ then M.fee K.q (K.t M.ante.lo M.lo) τ + M.cutoff c τ
      else M.fee K.q (K.t M.ante.lo M.lo) τ
  lowest : K.t M.ante.lo M.lo =
    (∫ θ in M.cutoff c M.ante.lo..M.hi, θ * M.dens M.ante.lo θ) -
      M.cutoff c M.ante.lo * (1 - M.F M.ante.lo (M.cutoff c M.ante.lo)) +
      M.lo * K.q M.ante.lo M.lo

/-- **Proposition 11.8, "if"** (Börgers, pp. 217-218). Under Assumption 11.1, with `ψ` continuous in
`θ`, the direct mechanism (11.10)-(11.12) is incentive compatible, individually rational and
optimal among all feasible direct mechanisms, and `U(τ̲) = 0`. -/
theorem proposition_11_8 (hM : M.IsSmooth C) (hr : M.IsRegular)
    (hcont : ∀ τ ∈ M.anteSet, ContinuousOn (M.virt τ) M.postSet) {c : ℝ} (hc : c ≤ M.hi)
    (hK : K.IsCutoffMechanism M c) : K.IsProfitMax M c ∧ K.U M M.ante.lo = 0 := by
  have hth : ∀ τ ∈ M.anteSet, M.IsThreshold (K.q τ) (M.cutoff c τ) := fun τ hτ θ hθ => by
    rw [hK.alloc τ hτ θ hθ]
    exact ⟨fun h => by simp only [not_le.2 h, ↓reduceIte], fun h => by
      simp only [h.le, ↓reduceIte]⟩
  have hu : K.IsUnitAlloc M := fun τ hτ θ hθ => by
    rw [hK.alloc τ hτ θ hθ]
    split_ifs <;> norm_num
  have h1 : ∀ τ ∈ M.anteSet, MonotoneOn (K.q τ) M.postSet := fun τ hτ x hx y hy hxy => by
    rw [hK.alloc τ hτ x hx, hK.alloc τ hτ y hy]
    exact (M.isRule_cutoff (M.cutoff c τ)).1.1 hx hy hxy
  have h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => K.q τ θ) M.anteSet := by
    intro θ hθ τ hτ τ' hτ' hle
    have hp := claim_11_2_cutoff_antitone hr hc hτ hτ' hle
    beta_reduce
    rw [hK.alloc τ hτ θ hθ, hK.alloc τ' hτ' θ hθ]
    split_ifs with a b
    · exact le_rfl
    · exact absurd (hp.trans a) b
    · exact zero_le_one
    · exact le_rfl
  have h3 : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
      (c < M.virt τ θ → K.q τ θ = 1) ∧ (M.virt τ θ < c → K.q τ θ = 0) := by
    intro τ hτ θ hθ
    have hiff := (claim_11_2_cutoff hc hτ (hcont τ hτ)).2 hr θ hθ
    rw [hK.alloc τ hτ θ hθ]
    refine ⟨fun h => by simp only [hiff.1 h.le, ↓reduceIte], fun h => ?_⟩
    have hn : ¬M.cutoff c τ ≤ θ := fun h' => absurd (hiff.2 h') (not_le.2 h)
    simp only [hn, ↓reduceIte]
  have hz : K.t M.ante.lo M.lo = M.zeroRent K.q := by
    rw [hK.lowest, SeqModel.zeroRent,
      (hth _ M.ante_lo_mem).surplus_eq_mean (M.cutoff_mem hc _)]
    ring
  obtain ⟨g1, g2, -⟩ := M.implement_isProfitMax hM hu h1 h2 h3
  have hag : (M.implement K.q (M.zeroRent K.q)).Agree K M := fun τ hτ θ hθ => by
    refine ⟨rfl, ?_⟩
    change M.fee K.q _ τ + θ * K.q τ θ - ∫ x in M.lo..θ, K.q τ x = _
    rw [(hth τ hτ).primitive ⟨h1 τ hτ, hu τ hτ⟩ (M.cutoff_mem hc τ) hθ, hK.pay τ hτ θ hθ, ← hz,
      hK.alloc τ hτ θ hθ]
    split_ifs <;> ring
  exact ⟨hag.isProfitMax g1, by rw [← g2]; exact (hag.Uhat_eq M.ante_lo_mem _).symm⟩

/-- The mechanism of Proposition 11.8 exists. -/
theorem proposition_11_8_exists (M : SeqModel) {c : ℝ} (hc : c ≤ M.hi) :
    ∃ K : SeqMechanism, K.IsCutoffMechanism M c := by
  set q : ℝ → ℝ → ℝ := fun τ θ => if M.cutoff c τ ≤ θ then 1 else 0 with hq
  have hlow : (M.implement q (M.zeroRent q)).t M.ante.lo M.lo = M.zeroRent q :=
    M.implement_t_lowest q _
  refine ⟨M.implement q (M.zeroRent q), fun _ _ _ _ => rfl, fun τ hτ θ hθ => ?_, ?_⟩
  · obtain ⟨r1, r2⟩ := M.isRule_cutoff (M.cutoff c τ)
    rw [hlow]
    change M.fee q _ τ + θ * q τ θ - ∫ x in M.lo..θ, q τ x = _
    rw [show ∫ x in M.lo..θ, q τ x = θ * q τ θ - M.cutoff c τ * q τ θ from
      r2.primitive r1 (M.cutoff_mem hc τ) hθ]
    change _ = if M.cutoff c τ ≤ θ then M.fee q (M.zeroRent q) τ + _ else M.fee q (M.zeroRent q) τ
    simp only [hq]
    split_ifs <;> ring
  · obtain ⟨r1, r2⟩ := M.isRule_cutoff (M.cutoff c M.ante.lo)
    rw [hlow, SeqModel.zeroRent]
    change M.lo * q M.ante.lo M.lo + M.surplus (fun θ => if M.cutoff c M.ante.lo ≤ θ then 1 else 0)
      M.ante.lo = _ + M.lo * q M.ante.lo M.lo
    rw [r2.surplus_eq_mean (M.cutoff_mem hc _)]
    ring

/-- **Proposition 11.8, "only if", corrected** (Börgers, pp. 217-218). Suppose that `ψ` is strictly
increasing in `θ`. In every optimal mechanism `U(τ̲) = 0`, and for almost every ex ante type `τ` the
buyer gets the good if `θ > p(τ)` and does not get it if `θ < p(τ)`, and pays `t₀(τ)` plus `p(τ)`
times the probability of getting the good. The type `θ = p(τ)` and a set of ex ante types of
probability zero cannot be controlled. -/
theorem proposition_11_8_only_if (hM : M.IsSmooth C) (hr : M.IsRegular) (hs : M.IsStrictRegular)
    {c : ℝ} (hc : c ≤ M.hi) (hK : K.IsProfitMax M c) : K.U M M.ante.lo = 0 ∧
      ∀ᵐ τ ∂M.ante.measure, ∀ θ ∈ M.postSet,
        (M.cutoff c τ < θ → K.q τ θ = 1) ∧ (θ < M.cutoff c τ → K.q τ θ = 0) ∧
        K.t τ θ = M.fee K.q (K.t M.ante.lo M.lo) τ + M.cutoff c τ * K.q τ θ := by
  obtain ⟨hF, hU, hmax⟩ := (proposition_11_8_iff hM hr c).1 hK
  refine ⟨hU, ?_⟩
  have h1 := Measure.ae_ae_of_ae_prod (M.ae_law_iff.1 hmax)
  have hac : M.ante.measure ≪ volume.restrict M.anteSet := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.restrict_apply hs] at h0
    have h2 : M.ante.measure (s ∩ M.anteSet) = 0 := withDensity_absolutelyContinuous _ _ h0
    refine measure_mono_null (t := (s ∩ M.anteSet) ∪ M.anteSetᶜ) (fun x hx => ?_)
      (measure_union_null h2 M.ante.measure_compl_Icc)
    by_cases hm : x ∈ M.anteSet
    · exact Or.inl ⟨hx, hm⟩
    · exact Or.inr hm
  filter_upwards [hac.ae_le h1, mem_ae_iff.2 M.ante.measure_compl_Icc] with τ hae hτ
  have hdense : ∀ a b, M.lo ≤ a → a < b → b ≤ M.hi → ∃ x ∈ Set.Ioo a b,
      (c < M.virt τ x → K.q τ x = 1) ∧ (M.virt τ x < c → K.q τ x = 0) := by
    intro a b ha hab hb
    have hsub : Set.Ioo a b ⊆ M.postSet := fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
    have h3 := ae_restrict_of_ae_restrict_of_subset hsub hae
    have hne : (ae (volume.restrict (Set.Ioo a b))).NeBot := by
      rw [ae_restrict_neBot, Real.volume_Ioo]
      simpa using hab
    obtain ⟨x, hx1, hx2⟩ := (h3.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨x, hx2, hx1⟩
  have hmono := hF.ic.1.monotoneOn_q hτ
  have hth : M.IsThreshold (K.q τ) (M.cutoff c τ) := by
    intro θ hθ
    have hp := M.cutoff_mem hc τ
    constructor
    · intro h
      obtain ⟨x, hx, hx'⟩ := hdense θ _ hθ.1 h hp.2
      have hxm : x ∈ M.postSet := ⟨hθ.1.trans hx.1.le, hx.2.le.trans hp.2⟩
      have := hx'.2 (SeqModel.virt_lt_of_lt_cutoff hxm hx.2)
      exact le_antisymm (this ▸ hmono hθ hxm hx.1.le) (hF.unit τ hτ θ hθ).1
    · intro h
      obtain ⟨x, hx, hx'⟩ := hdense _ θ hp.1 h hθ.2
      have hxm : x ∈ M.postSet := ⟨hp.1.trans hx.1.le, hx.2.le.trans hθ.2⟩
      obtain ⟨y, hy1, hy2⟩ := exists_between hx.1
      have hym : y ∈ M.postSet := ⟨hp.1.trans hy1.le, hy2.le.trans hxm.2⟩
      have hlt := (hr.le_virt_of_cutoff_lt hc hτ hym hy1).trans_lt (hs τ hτ hym hxm hy2)
      exact le_antisymm (hF.unit τ hτ θ hθ).2 (hx'.1 hlt ▸ hmono hxm hθ hx.2.le)
  intro θ hθ
  refine ⟨(hth θ hθ).2, (hth θ hθ).1, ?_⟩
  rw [proposition_11_5 hM hF.unit hF.ic τ hτ θ hθ,
    hth.primitive (hF.ic.1.isRule hF.unit hτ) (M.cutoff_mem hc τ) hθ]
  ring

/-! ### All dynamic mechanisms and option contracts -/

/-- **Proposition 11.8 with Proposition 11.1.** The seller cannot do better with any dynamic
mechanism: whatever mechanism she offers, if the buyer plays an optimal strategy that gives
every ex ante type at least zero, the expected profit is at most that of an optimal direct
mechanism. (The allocation that results from the strategy has to be measurable for the profit to
make sense.) -/
theorem proposition_11_8_all_mechanisms {A : Type*} {B : A → Type*} {c : ℝ}
    (hK : K.IsProfitMax M c) (G : DynGame A B) (σ : DynStrategy A B) (hσ : G.IsOptimal M σ)
    (hpart : ∀ τ ∈ M.anteSet, 0 ≤ G.strategyValue M σ τ) (hm : (G.toDirect σ).IsMeasurable M) :
    ∫ τ in M.ante.lo..M.ante.hi, (∫ θ in M.lo..M.hi,
      (G.pay (σ.first τ) (σ.second τ θ (σ.first τ)) -
        c * G.win (σ.first τ) (σ.second τ θ (σ.first τ))) * M.dens τ θ) * M.ante.dens τ ≤
      K.profit M c :=
  hK.2 (G.toDirect σ) ⟨G.toDirect_isUnitAlloc σ M, hm, DynGame.toDirect_isIC hσ, hpart⟩

/-- **A menu of option contracts** (Börgers, p. 218): in period 1 the buyer picks a contract `a`
from the menu, indexed by the ex ante types, and pays the fee `s a`; in period 2 she may buy the
good at the exercise price `p a`. -/
def optionMenu (M : SeqModel) (s p : ℝ → ℝ) : DynGame M.anteSet fun _ => Bool where
  win _ b := if b then 1 else 0
  pay a b := if b then s a + p a else s a
  win_mem _ b := by cases b <;> norm_num

/-- The buyer picks the contract of her ex ante type and exercises the option of a contract with the
exercise price `p a` iff `θ ≥ p a`. -/
noncomputable def optionStrategy (M : SeqModel) (p : ℝ → ℝ) :
    DynStrategy M.anteSet fun _ => Bool where
  first τ := Set.projIcc _ _ M.ante.lo_lt_hi.le τ
  second _ θ a := decide (p a ≤ θ)

/-- **The optimal mechanism as a menu of option contracts** (Börgers, pp. 218-219). Let `K` be the
mechanism of Proposition 11.8. In the menu with the fees `t₀(τ)` and the exercise prices `p(τ)` it
is optimal for the buyer to pick the contract of her ex ante type and to exercise the option iff
`θ ≥ p(τ)`. The contract of `τ'` gives the ex ante type `τ` the utility `Û(τ'|τ)` of the report
`τ'` in the direct mechanism, and the outcome is that of the direct mechanism for all types. -/
theorem claim_11_2_option_menu (hM : M.IsSmooth C) (hr : M.IsRegular)
    (hcont : ∀ τ ∈ M.anteSet, ContinuousOn (M.virt τ) M.postSet) {c : ℝ} (hc : c ≤ M.hi)
    (hK : K.IsCutoffMechanism M c) :
    (optionMenu M (M.fee K.q (K.t M.ante.lo M.lo)) (M.cutoff c)).IsOptimal M
        (optionStrategy M (M.cutoff c)) ∧
      (∀ (τ' : M.anteSet) (τ : ℝ),
        (optionMenu M (M.fee K.q (K.t M.ante.lo M.lo)) (M.cutoff c)).value M τ τ'
          (fun θ => (optionStrategy M (M.cutoff c)).second τ θ τ') = K.Uhat M τ' τ) ∧
      ((optionMenu M (M.fee K.q (K.t M.ante.lo M.lo)) (M.cutoff c)).toDirect
        (optionStrategy M (M.cutoff c))).Agree K M := by
  set G := optionMenu M (M.fee K.q (K.t M.ante.lo M.lo)) (M.cutoff c) with hG
  have hbest : ∀ (θ : ℝ) (a : M.anteSet) (b : Bool),
      G.payoff θ a b ≤ G.payoff θ a (decide (M.cutoff c a ≤ θ)) := by
    intro θ a b
    by_cases h : M.cutoff c a ≤ θ
    · cases b <;> simp only [hG, DynGame.payoff, optionMenu, h, decide_true, Bool.false_eq_true,
        ↓reduceIte] <;> linarith
    · cases b <;> simp only [hG, DynGame.payoff, optionMenu, h, decide_false, Bool.false_eq_true,
        ↓reduceIte] <;> linarith [not_le.1 h]
  have hpay : ∀ (a : M.anteSet), ∀ θ ∈ M.postSet,
      G.payoff θ a (decide (M.cutoff c a ≤ θ)) = K.u a θ := by
    intro a θ hθ
    rw [SeqMechanism.u, hK.alloc a a.2 θ hθ, hK.pay a a.2 θ hθ]
    by_cases h : M.cutoff c a ≤ θ <;>
      simp only [hG, DynGame.payoff, optionMenu, h, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte]
  have hval : ∀ (τ' : M.anteSet) (τ : ℝ), G.value M τ τ'
      (fun θ => (optionStrategy M (M.cutoff c)).second τ θ τ') = K.Uhat M τ' τ := by
    intro τ' τ
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
    change G.payoff θ τ' (decide (M.cutoff c τ' ≤ θ)) * _ = _
    rw [hpay τ' θ hθ]
  have hfirst : ∀ τ (hτ : τ ∈ M.anteSet),
      (optionStrategy M (M.cutoff c)).first τ = ⟨τ, hτ⟩ := fun τ hτ =>
    Set.projIcc_of_mem M.ante.lo_lt_hi.le hτ
  have hic := (proposition_11_8 hM hr hcont hc hK).1.1.ic
  refine ⟨⟨fun τ hτ θ hθ b => hbest θ _ b, fun τ hτ a s hs => ?_⟩, hval, fun τ hτ θ hθ => ?_⟩
  · rw [DynGame.strategyValue, hval, hfirst τ hτ]
    refine le_trans ?_ ((proposition_11_2.1 hic).2 τ hτ a a.2)
    refine intervalIntegral.integral_mono_on M.lo_lt_hi.le hs
      (hic.1.intervalIntegrable_u a.2 τ) fun θ hθ => ?_
    rw [← hpay a θ hθ]
    exact mul_le_mul_of_nonneg_right (hbest θ a (s θ)) (M.dens_nonneg τ θ)
  · rw [hK.alloc τ hτ θ hθ, hK.pay τ hτ θ hθ]
    simp only [DynGame.toDirect, hfirst τ hτ]
    simp only [optionStrategy, hG, optionMenu, decide_eq_true_eq]
    constructor <;> trivial

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sequential screening: two models and what Proposition 11.8 does not say

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 216-218).

* `linModel_virt`: `ψ(τ, θ) = θ (1 - a + a θ (1 + τ)) / (1 + a τ (2 θ - 1))` in the model
  `linModel a`; `linModel_isRegular`, `linModel_isStrictRegular`, `linModel_continuousOn_virt`: this
  model satisfies Assumption 11.1 and all hypotheses of the results on Proposition 11.8.
* `proposition_11_8_printed_false`: in it there is an optimal mechanism that is not of the form
  (11.10): the "only if" of Proposition 11.8 fails for single types.
* `tieModel`: a model that satisfies all assumptions of p. 205 and Assumption 11.1, but in which
  `ψ = 0` on a set of types with positive probability. `proposition_11_8_ties_printed_false`: there
  are two optimal mechanisms with different allocation rules on that set.
  `claim_11_2_psi_continuous_printed_false`: `ψ` is not continuous in this model, although the book
  says that its assumptions guarantee it.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-- Every nondegenerate rectangle of types has positive probability. -/
theorem SeqModel.law_rectangle_ne_zero (M : SeqModel) {a b a' b' : ℝ} (h1 : M.ante.lo ≤ a)
    (h2 : a < b) (h3 : b ≤ M.ante.hi) (h1' : M.lo ≤ a') (h2' : a' < b') (h3' : b' ≤ M.hi) :
    M.law (Set.Ioo a b ×ˢ Set.Ioo a' b') ≠ 0 := by
  intro h
  have h4 : M.rect (Set.Ioo a b ×ˢ Set.Ioo a' b') = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (M.ae_law_iff.1 (measure_eq_zero_iff_ae_notMem.1 h))
  have e1 : Set.Ioo a b ∩ M.anteSet = Set.Ioo a b := Set.inter_eq_left.2 fun x hx =>
    ⟨h1.trans hx.1.le, hx.2.le.trans h3⟩
  have e2 : Set.Ioo a' b' ∩ M.postSet = Set.Ioo a' b' := Set.inter_eq_left.2 fun x hx =>
    ⟨h1'.trans hx.1.le, hx.2.le.trans h3'⟩
  rw [SeqModel.rect, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo, e1, e2, Real.volume_Ioo, Real.volume_Ioo,
    mul_eq_zero, ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero] at h4
  rcases h4 with h4 | h4 <;> linarith

/-! ### The model `linModel` -/

theorem linModel_denom_pos {a τ θ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : a < 1 ∨ 0 < θ) : 0 < 1 + a * τ * (2 * θ - 1) := by
  have h1 : a * τ ≤ a := mul_le_of_le_one_right ha.1 hτ.2
  have h0 : 0 ≤ a * τ := mul_nonneg ha.1 hτ.1
  rcases h with h | h
  · nlinarith [mul_nonneg h0 hθ.1]
  · nlinarith [hθ.2, ha.2]

/-- The function `ψ` in the model `linModel a`. -/
theorem linModel_virt {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : (linModel a ha).virt τ θ =
      θ * ((1 - a + a * θ * (1 + τ)) / (1 + a * τ * (2 * θ - 1))) := by
  rcases hθ.1.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact (linModel a ha).virt_lo τ
  have hG : (linModel a ha).ante.cdf τ = τ := MWG.MechanismDesign.uniform01_cdf hτ
  have hg : (linModel a ha).ante.dens τ = 1 := by
    change (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 - 0 : ℝ)⁻¹) τ = 1
    rw [Set.indicator_of_mem hτ]
    norm_num
  have hp := (linModel_denom_pos ha hτ hθ (Or.inr h)).ne'
  rw [SeqModel.virt, hG, hg, linModel_dF ha hτ hθ, linModel_dens ha hτ hθ (Or.inr h)]
  rw [div_one, mul_div_assoc', mul_div_assoc', eq_div_iff hp, add_mul, div_mul_cancel₀ _ hp]
  ring

theorem linModel_ratio_nonneg {a τ θ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : 0 < θ) :
    0 < (1 - a + a * θ * (1 + τ)) / (1 + a * τ * (2 * θ - 1)) := by
  refine div_pos ?_ (linModel_denom_pos ha hτ hθ (Or.inr h))
  have h1 : 0 ≤ a * θ * τ := mul_nonneg (mul_nonneg ha.1 hθ.1) hτ.1
  rcases ha.2.eq_or_lt with h2 | h2
  · rw [h2] at h1 ⊢
    linarith
  · have := mul_nonneg ha.1 hθ.1
    linarith

/-- `ψ(τ, ·)` is strictly increasing in the model `linModel a`. -/
theorem linModel_isStrictRegular {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).IsStrictRegular := by
  intro τ hτ x hx y hy hxy
  change τ ∈ Set.Icc (0 : ℝ) 1 at hτ
  change x ∈ Set.Icc (0 : ℝ) 1 at hx
  change y ∈ Set.Icc (0 : ℝ) 1 at hy
  rw [linModel_virt ha hτ hx, linModel_virt ha hτ hy]
  have hy0 : 0 < y := hx.1.trans_lt hxy
  have hry := linModel_ratio_nonneg ha hτ hy hy0
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_pos hy0 hry
  · have hle : (1 - a + a * x * (1 + τ)) / (1 + a * τ * (2 * x - 1)) ≤
        (1 - a + a * y * (1 + τ)) / (1 + a * τ * (2 * y - 1)) := by
      rw [div_le_div_iff₀ (linModel_denom_pos ha hτ hx (Or.inr h))
        (linModel_denom_pos ha hτ hy (Or.inr hy0)), ← sub_nonneg]
      have e : (1 - a + a * y * (1 + τ)) * (1 + a * τ * (2 * x - 1)) -
          (1 - a + a * x * (1 + τ)) * (1 + a * τ * (2 * y - 1)) =
          (y - x) * (a * ((1 - τ) * (1 + a * τ))) := by ring
      rw [e]
      exact mul_nonneg (sub_nonneg.2 hxy.le) (mul_nonneg ha.1 (mul_nonneg (sub_nonneg.2 hτ.2)
        (add_nonneg zero_le_one (mul_nonneg ha.1 hτ.1))))
    exact (mul_le_mul_of_nonneg_left hle hx.1).trans_lt (mul_lt_mul_of_pos_right hxy hry)

/-- **Assumption 11.1 holds** in the model `linModel a`, for every `a ∈ [0, 1]`. -/
theorem linModel_isRegular {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : (linModel a ha).IsRegular := by
  refine ⟨fun τ hτ => (linModel_isStrictRegular ha τ hτ).monotoneOn, fun θ hθ s hs t ht hst => ?_⟩
  change θ ∈ Set.Icc (0 : ℝ) 1 at hθ
  change s ∈ Set.Icc (0 : ℝ) 1 at hs
  change t ∈ Set.Icc (0 : ℝ) 1 at ht
  beta_reduce
  rw [linModel_virt ha hs hθ, linModel_virt ha ht hθ]
  rcases hθ.1.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hθ.1
    rw [div_le_div_iff₀ (linModel_denom_pos ha hs hθ (Or.inr h))
      (linModel_denom_pos ha ht hθ (Or.inr h)), ← sub_nonneg]
    have e : (1 - a + a * θ * (1 + t)) * (1 + a * s * (2 * θ - 1)) -
        (1 - a + a * θ * (1 + s)) * (1 + a * t * (2 * θ - 1)) =
        (t - s) * (a * ((1 - θ) * (1 - a + 2 * (a * θ)))) := by ring
    rw [e]
    exact mul_nonneg (sub_nonneg.2 hst) (mul_nonneg ha.1 (mul_nonneg (sub_nonneg.2 hθ.2)
      (add_nonneg (sub_nonneg.2 ha.2) (mul_nonneg zero_le_two (mul_nonneg ha.1 hθ.1)))))

theorem linModel_virt_pos {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ θ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : 0 < θ) :
    0 < (linModel a ha).virt τ θ := by
  rw [linModel_virt ha hτ hθ]
  exact mul_pos h (linModel_ratio_nonneg ha hτ hθ h)

/-- `ψ(τ, ·)` is continuous in the model `linModel a`; for `a = τ = 1` too, where the density
vanishes at `θ = 0`. -/
theorem linModel_continuousOn_virt {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∀ τ ∈ (linModel a ha).anteSet,
      ContinuousOn ((linModel a ha).virt τ) (linModel a ha).postSet := by
  intro τ hτ
  change τ ∈ Set.Icc (0 : ℝ) 1 at hτ
  have key : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (a < 1 ∨ 0 < θ) →
      ContinuousWithinAt ((linModel a ha).virt τ) (Set.Icc 0 1) θ := by
    intro θ hθ h
    have h1 : ContinuousAt (fun θ : ℝ => θ * ((1 - a + a * θ * (1 + τ)) /
        (1 + a * τ * (2 * θ - 1)))) θ :=
      continuousAt_id.mul (ContinuousAt.div (by fun_prop) (by fun_prop)
        (linModel_denom_pos ha hτ hθ h).ne')
    exact h1.continuousWithinAt.congr (fun x hx => linModel_virt ha hτ hx)
      (linModel_virt ha hτ hθ)
  intro θ hθ
  change θ ∈ Set.Icc (0 : ℝ) 1 at hθ
  change ContinuousWithinAt _ (Set.Icc (0 : ℝ) 1) θ
  by_cases h : a < 1 ∨ 0 < θ
  · exact key θ hθ h
  · -- at `θ = 0` use `0 ≤ ψ ≤ θ`
    rw [not_or, not_lt, not_lt] at h
    have h0 : θ = 0 := le_antisymm h.2 hθ.1
    have hv0 : (linModel a ha).virt τ 0 = 0 := (linModel a ha).virt_lo τ
    rw [h0, ContinuousWithinAt, hv0]
    have hid : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases hx.1.eq_or_lt with h' | h'
      · rw [← h', hv0]
      · exact (linModel_virt_pos ha hτ hx h').le
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (linModel_isSmooth ha).virt_le hτ hx

/-- The mechanism in which every buyer pays `1/2` before she learns `θ`; after that she gets the
good if `θ ≠ 0`, and the ex post type `0` gets it with probability `x`. -/
noncomputable def advanceSale (x : ℝ) : SeqMechanism where
  q _ θ := if θ = 0 then x else 1
  t _ _ := 1 / 2

/-- In the model `linModel a` selling in advance at the price `1/2`, the expected valuation of the
lowest ex ante type, is optimal, whatever is done with the ex post type `0`. The profit is `1/2`. -/
theorem linModel_advanceSale {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : (advanceSale x).IsProfitMax (linModel a ha) 0 ∧
      (advanceSale x).profit (linModel a ha) 0 = 1 / 2 := by
  have hu : (advanceSale x).IsUnitAlloc (linModel a ha) := fun _ _ θ _ => by
    simp only [advanceSale]
    split_ifs
    · exact hx
    · exact ⟨zero_le_one, le_rfl⟩
  have hp : (advanceSale x).IsICPost (linModel a ha) := fun τ _ θ hθ θ' _ => by
    simp only [SeqMechanism.u, advanceSale]
    have h0 : (0 : ℝ) ≤ θ := hθ.1
    by_cases h : θ = 0
    · simp [h]
    · have : (if θ' = 0 then x else 1) ≤ (1 : ℝ) := by split_ifs <;> linarith [hx.2]
      simp only [h, ↓reduceIte]
      linarith [mul_le_mul_of_nonneg_left this h0]
  have hm : (advanceSale x).IsMeasurable (linModel a ha) := by
    have : Measurable fun z : ℝ × ℝ => if z.2 = 0 then x else (1 : ℝ) :=
      Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
        measurable_const
    exact this.aestronglyMeasurable
  have hic : (advanceSale x).IsIC (linModel a ha) :=
    proposition_11_2.2 ⟨hp, fun τ _ τ' _ => le_rfl⟩
  have hth : (linModel a ha).IsThreshold ((advanceSale x).q 0) 0 := fun θ hθ =>
    ⟨fun h => absurd hθ.1 (not_le.2 h), fun h => by
      simp only [advanceSale, h.ne', ↓reduceIte]⟩
  have hU : (advanceSale x).U (linModel a ha) (linModel a ha).ante.lo = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (advanceSale x).U (linModel a ha) 0 = _ := hp.Uhat_eq hu h0 0
    change (advanceSale x).U (linModel a ha) 0 = 0
    rw [h1, linModel_surplus_threshold ha h0 h0 hth]
    change 0 * _ - 1 / 2 + _ = _
    ring
  have hF : (advanceSale x).IsFeasible (linModel a ha) :=
    ⟨hu, hm, hic, (proposition_11_7 (linModel_isSmooth ha) hu hic).2 hU.ge⟩
  refine ⟨(proposition_11_8_iff (linModel_isSmooth ha) (linModel_isRegular ha) 0).2
    ⟨hF, hU, (linModel a ha).ae_law_iff.2 ?_⟩, ?_⟩
  · filter_upwards [(linModel a ha).ae_rect_mem] with z hz
    have hv : (linModel a ha).virt z.1 0 = 0 := (linModel a ha).virt_lo _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : z.2 ≠ 0 := fun h' => by rw [h', hv] at h; exact lt_irrefl _ h
      simp only [advanceSale, this, ↓reduceIte]
    · exfalso
      rcases (show (0 : ℝ) ≤ z.2 from hz.2.1).eq_or_lt with h' | h'
      · rw [← h', hv] at h
        exact lt_irrefl _ h
      · exact absurd (linModel_virt_pos ha hz.1 hz.2 h') (not_lt.2 h.le)
  · have e : ∀ τ, ∫ θ in (linModel a ha).lo..(linModel a ha).hi,
        ((advanceSale x).t τ θ - 0 * (advanceSale x).q τ θ) * (linModel a ha).dens τ θ =
        1 / 2 := fun τ => by
      simp only [advanceSale, zero_mul, sub_zero]
      rw [intervalIntegral.integral_const_mul, (linModel a ha).integral_dens, mul_one]
    unfold SeqMechanism.profit
    simp only [e]
    rw [intervalIntegral.integral_const_mul, (linModel a ha).ante.integral_dens, mul_one]

/-- **Proposition 11.8, "only if", as printed is false** (Börgers, p. 217). In the model
`linModel a` Assumption 11.1 holds, even strictly in `θ`, and the cut-off is `p(τ) = 0` for all
`τ`. The mechanism `advanceSale 0` is optimal, but it does not serve the ex post type
`θ = 0 ≥ p(τ)`. -/
theorem proposition_11_8_printed_false {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).IsRegular ∧ (linModel a ha).IsStrictRegular ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, (linModel a ha).cutoff 0 τ = 0) ∧
      (advanceSale 0).IsProfitMax (linModel a ha) 0 ∧ ∀ τ, (advanceSale 0).q τ 0 ≠ 1 := by
  refine ⟨linModel_isRegular ha, linModel_isStrictRegular ha, fun τ _ => ?_,
    (linModel_advanceSale ha ⟨le_rfl, zero_le_one⟩).1, fun τ => by simp [advanceSale]⟩
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨(linModel a ha).lo_mem, ?_⟩)
    ((linModel a ha).cutoff_mem zero_le_one τ).1
  exact ((linModel a ha).virt_lo τ).ge

/-! ### A model with ties -/

/-- The integral of a step function. -/
theorem tie_integral (A B : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, (if y ≤ 1 / 2 then A else B) =
      if x ≤ 1 / 2 then A * x else A / 2 + B * (x - 1 / 2) := by
  have h1 : ∀ z ≤ (1 / 2 : ℝ), 0 ≤ z → ∀ y ∈ Set.uIcc 0 z, (if y ≤ 1 / 2 then A else B) = A := by
    intro z hz hz0 y hy
    rw [Set.uIcc_of_le hz0] at hy
    simp only [hy.2.trans hz, ↓reduceIte]
  split_ifs with h
  · rw [intervalIntegral.integral_congr (h1 x h hx), intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [not_le] at h
    have h2 : ∀ y ∈ Set.uIoc (1 / 2) x, (if y ≤ 1 / 2 then A else B) = B := by
      intro y hy
      rw [Set.uIoc_of_le h.le] at hy
      simp only [not_le.2 hy.1, ↓reduceIte]
    have i1 : IntervalIntegrable (fun y : ℝ => if y ≤ 1 / 2 then A else B) volume 0 (1 / 2) :=
      (intervalIntegrable_const (c := A)).congr fun y hy =>
        (h1 _ le_rfl (by norm_num) y (Set.uIoc_subset_uIcc hy)).symm
    have i2 : IntervalIntegrable (fun y : ℝ => if y ≤ 1 / 2 then A else B) volume (1 / 2) x :=
      (intervalIntegrable_const (c := B)).congr fun y hy => (h2 y hy).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr (h1 _ le_rfl (by norm_num)),
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h2),
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring

theorem tie_integral_indicator (A B : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..x, (Set.Icc (0 : ℝ) 1).indicator (fun y => if y ≤ 1 / 2 then A else B) y =
      if x ≤ 1 / 2 then A * x else A / 2 + B * (x - 1 / 2) := by
  rw [← tie_integral A B hx.1]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hx.1] at hy
  exact Set.indicator_of_mem (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy.1, hy.2.trans hx.2⟩) _

/-- The distribution of the ex ante type in `tieModel`: density `1/2` on `[0, 1/2]` and `3/2` on
`(1/2, 1]`. -/
noncomputable def tieAnte : MWG.MechanismDesign.TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := (Set.Icc (0 : ℝ) 1).indicator fun τ => if τ ≤ 1 / 2 then 1 / 2 else 3 / 2
  measurable_dens := (Measurable.ite measurableSet_Iic measurable_const
    measurable_const).indicator measurableSet_Icc
  dens_pos := fun x hx => by
    rw [Set.indicator_of_mem hx]
    split_ifs <;> norm_num
  dens_eq_zero := fun x hx => Set.indicator_of_notMem hx _
  integral_dens := by
    rw [tie_integral_indicator _ _ ⟨zero_le_one, le_rfl⟩]
    norm_num

theorem tie_slope_mem (τ : ℝ) : max 0 (min τ 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The model with ties: given `τ ∈ [0, 1]` the ex post type has the density `1 - τ/2` on
`[0, 1/2]` and `1 + τ/2` on `(1/2, 1]`. -/
noncomputable def tieModel : SeqModel where
  ante := tieAnte
  lo := 0
  hi := 1
  lo_nonneg := le_rfl
  lo_lt_hi := zero_lt_one
  dens := fun τ => (Set.Icc (0 : ℝ) 1).indicator fun θ =>
    if θ ≤ 1 / 2 then 1 - max 0 (min τ 1) / 2 else 1 + max 0 (min τ 1) / 2
  measurable_dens := by
    have hS : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Icc (0 : ℝ) 1} :=
      measurable_snd measurableSet_Icc
    have h1 : Measurable fun z : ℝ × ℝ => 1 - max 0 (min z.1 1) / 2 := by fun_prop
    have h2 : Measurable fun z : ℝ × ℝ => 1 + max 0 (min z.1 1) / 2 := by fun_prop
    exact (Measurable.ite (measurable_snd measurableSet_Iic) h1 h2).indicator hS
  dens_pos := fun τ θ hθ => by
    obtain ⟨h0, h1⟩ := tie_slope_mem τ
    rw [Set.indicator_of_mem hθ]
    split_ifs <;> linarith
  dens_eq_zero := fun _ _ hθ => Set.indicator_of_notMem hθ _
  integral_dens := fun τ => by
    rw [tie_integral_indicator _ _ ⟨zero_le_one, le_rfl⟩]
    norm_num
    ring

theorem tieModel_dens {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    tieModel.dens τ θ = if θ ≤ 1 / 2 then 1 - τ / 2 else 1 + τ / 2 := by
  change (Set.Icc (0 : ℝ) 1).indicator (fun θ =>
    if θ ≤ 1 / 2 then 1 - max 0 (min τ 1) / 2 else 1 + max 0 (min τ 1) / 2) θ = _
  rw [Set.indicator_of_mem hθ, min_eq_left hτ.2, max_eq_right hτ.1]

/-- `F(θ|τ) = θ - τ min(θ, 1 - θ) / 2`. -/
theorem tieModel_F {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    tieModel.F τ θ = θ - τ * (min θ (1 - θ) / 2) := by
  have h := tie_integral_indicator (1 - max 0 (min τ 1) / 2) (1 + max 0 (min τ 1) / 2) hθ
  refine (show tieModel.F τ θ = _ from h).trans ?_
  rw [min_eq_left hτ.2, max_eq_right hτ.1]
  split_ifs with h1
  · rw [min_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith)]
    ring

theorem tieModel_hasDerivWithinAt {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => tieModel.F s θ) (-(min θ (1 - θ) / 2)) (Set.Icc 0 1) τ := by
  have h1 : HasDerivAt (fun s : ℝ => θ - s * (min θ (1 - θ) / 2)) (-(min θ (1 - θ) / 2)) τ := by
    simpa using ((hasDerivAt_id' τ).mul_const (min θ (1 - θ) / 2)).const_sub θ
  exact h1.hasDerivWithinAt.congr (fun s hs => tieModel_F hs hθ) (tieModel_F hτ hθ)

theorem tieModel_dF {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    tieModel.dF τ θ = -(min θ (1 - θ) / 2) :=
  (tieModel_hasDerivWithinAt hτ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)

/-- `tieModel` satisfies all assumptions of p. 205. -/
theorem tieModel_isPrinted : tieModel.IsPrinted 1 := by
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => tieModel.dens s θ) (if θ ≤ 1 / 2 then -(1 / 2) else 1 / 2) (Set.Icc 0 1) τ := by
    intro τ hτ θ hθ
    have h2 : HasDerivAt (fun s : ℝ => if θ ≤ 1 / 2 then 1 - s / 2 else 1 + s / 2)
        (if θ ≤ 1 / 2 then -(1 / 2) else 1 / 2) τ := by
      split_ifs
      · exact ((hasDerivAt_id' τ).div_const 2).const_sub 1
      · exact ((hasDerivAt_id' τ).div_const 2).const_add 1
    exact h2.hasDerivWithinAt.congr (fun s hs => tieModel_dens hs hθ) (tieModel_dens hτ hθ)
  have he : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun s => tieModel.dens s θ) (Set.Icc 0 1) τ =
        if θ ≤ 1 / 2 then -(1 / 2) else 1 / 2 := fun τ hτ θ hθ =>
    (hd τ hτ θ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hstrict : tieModel.IsStrictFOSD := fun τ hτ θ hθ => by
    have hθ' : θ ∈ Set.Ioo (0 : ℝ) 1 := hθ
    rw [tieModel_dF hτ (Set.Ioo_subset_Icc_self hθ')]
    have : 0 < min θ (1 - θ) := lt_min hθ'.1 (sub_pos.2 hθ'.2)
    linarith
  refine ⟨⟨fun θ hθ τ hτ => (tieModel_hasDerivWithinAt hτ hθ).differentiableWithinAt,
    fun τ hτ θ hθ => ?_, fun τ hτ θ hθ => (hstrict τ hτ θ hθ).le⟩, hstrict,
    fun θ hθ => continuousOn_const.congr fun τ hτ => tieModel_dF hτ hθ,
    fun θ hθ τ hτ => (hd τ hτ θ hθ).differentiableWithinAt,
    fun θ hθ => continuousOn_const.congr fun τ hτ => he τ hτ θ hθ, fun τ hτ θ hθ => ?_⟩
  · have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := hθ
    have h1 : 0 ≤ min θ (1 - θ) := le_min hθ'.1 (sub_nonneg.2 hθ'.2)
    have h2 : min θ (1 - θ) ≤ 1 := (min_le_left _ _).trans hθ'.2
    rw [tieModel_dF hτ hθ, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · have e := he τ hτ θ hθ
    change |derivWithin (fun s => tieModel.dens s θ) (Set.Icc 0 1) τ| ≤ 1
    rw [e]
    split_ifs
    · rw [abs_neg, abs_of_pos] <;> norm_num
    · rw [abs_of_pos] <;> norm_num

/-- The function `ψ` in `tieModel`. -/
theorem tieModel_virt {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    tieModel.virt τ θ =
      if θ ≤ 1 / 2 then (if τ ≤ 1 / 2 then 0 else θ / (2 - τ))
      else (if τ ≤ 1 / 2 then θ - (2 - τ) * (1 - θ) / (2 + τ)
        else θ - (1 - τ) * (1 - θ) / (2 + τ)) := by
  have hG : tieModel.ante.cdf τ =
      if τ ≤ 1 / 2 then 1 / 2 * τ else 1 / 2 / 2 + 3 / 2 * (τ - 1 / 2) :=
    tie_integral_indicator _ _ hτ
  have hg : tieModel.ante.dens τ = if τ ≤ 1 / 2 then 1 / 2 else 3 / 2 := by
    change (Set.Icc (0 : ℝ) 1).indicator (fun τ => if τ ≤ 1 / 2 then 1 / 2 else 3 / 2) τ = _
    rw [Set.indicator_of_mem hτ]
  have h1 : (2 - τ) ≠ 0 := by linarith [hτ.2]
  have h2 : (2 + τ) ≠ 0 := by linarith [hτ.1]
  have h3 : 1 - τ / 2 = (2 - τ) / 2 := by ring
  have h4 : 1 + τ / 2 = (2 + τ) / 2 := by ring
  rw [SeqModel.virt, hG, hg, tieModel_dF hτ hθ, tieModel_dens hτ hθ, h3, h4]
  by_cases a : θ ≤ 1 / 2 <;> by_cases b : τ ≤ 1 / 2 <;> simp only [a, b, ↓reduceIte]
  · rw [min_eq_left (by linarith)]
    field_simp
    ring
  · rw [min_eq_left (by linarith)]
    field_simp
    ring
  · rw [min_eq_right (by linarith)]
    field_simp
    ring
  · rw [min_eq_right (by linarith)]
    field_simp
    ring

/-- `tieModel` satisfies Assumption 11.1. -/
theorem tieModel_isRegular : tieModel.IsRegular := by
  constructor
  · intro τ hτ x hx y hy hxy
    change τ ∈ Set.Icc (0 : ℝ) 1 at hτ
    change x ∈ Set.Icc (0 : ℝ) 1 at hx
    change y ∈ Set.Icc (0 : ℝ) 1 at hy
    have h1 : 0 < 2 - τ := by linarith [hτ.2]
    have h2 : 0 < 2 + τ := by linarith [hτ.1]
    rw [tieModel_virt hτ hx, tieModel_virt hτ hy]
    by_cases a : x ≤ 1 / 2 <;> by_cases b : y ≤ 1 / 2 <;> by_cases d : τ ≤ 1 / 2 <;>
      simp only [a, b, d, ↓reduceIte]
    · exact le_rfl
    · exact div_le_div_of_nonneg_right hxy h1.le
    · rw [sub_nonneg, div_le_iff₀ h2]
      nlinarith [hτ.1, hτ.2]
    · have e1 : x / (2 - τ) ≤ 1 / 2 / (2 - τ) := div_le_div_of_nonneg_right a h1.le
      have e2 : 1 / 2 / (2 - τ) ≤ 1 / 2 - (1 - τ) * (1 / 2) / (2 + τ) := by
        have e : 1 / 2 - (1 - τ) * (1 / 2) / (2 + τ) = (1 + 2 * τ) / (2 * (2 + τ)) := by
          field_simp
          ring
        rw [e, div_le_div_iff₀ h1 (by linarith)]
        nlinarith [hτ.1, hτ.2, mul_nonneg hτ.1 (sub_nonneg.2 hτ.2)]
      have e3 : (1 - τ) * (1 - y) / (2 + τ) ≤ (1 - τ) * (1 / 2) / (2 + τ) := by
        refine div_le_div_of_nonneg_right ?_ h2.le
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hτ.2])
      linarith
    · exact absurd (hxy.trans b) a
    · exact absurd (hxy.trans b) a
    · have : (2 - τ) * (1 - y) / (2 + τ) ≤ (2 - τ) * (1 - x) / (2 + τ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h1.le) h2.le
      linarith
    · have : (1 - τ) * (1 - y) / (2 + τ) ≤ (1 - τ) * (1 - x) / (2 + τ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
          (by linarith [hτ.2])) h2.le
      linarith
  · intro θ hθ s hs t ht hst
    change θ ∈ Set.Icc (0 : ℝ) 1 at hθ
    change s ∈ Set.Icc (0 : ℝ) 1 at hs
    change t ∈ Set.Icc (0 : ℝ) 1 at ht
    have h1 : 0 < 2 - s := by linarith [hs.2]
    have h2 : 0 < 2 + s := by linarith [hs.1]
    have h3 : 0 < 2 - t := by linarith [ht.2]
    have h4 : 0 < 2 + t := by linarith [ht.1]
    have h5 := sub_nonneg.2 hθ.2
    beta_reduce
    rw [tieModel_virt hs hθ, tieModel_virt ht hθ]
    by_cases a : θ ≤ 1 / 2 <;> by_cases b : s ≤ 1 / 2 <;> by_cases d : t ≤ 1 / 2 <;>
      simp only [a, b, d, ↓reduceIte]
    · exact le_rfl
    · exact div_nonneg hθ.1 h3.le
    · exact absurd (hst.trans d) b
    · exact div_le_div_of_nonneg_left hθ.1 h3 (by linarith)
    · refine sub_le_sub_left ?_ _
      rw [div_le_div_iff₀ h4 h2]
      nlinarith [mul_nonneg h5 (sub_nonneg.2 hst)]
    · refine sub_le_sub_left ?_ _
      rw [div_le_div_iff₀ h4 h2]
      nlinarith [mul_nonneg h5 (sub_nonneg.2 hst), mul_nonneg h5 h2.le, mul_nonneg h5 h4.le]
    · exact absurd (hst.trans d) b
    · refine sub_le_sub_left ?_ _
      rw [div_le_div_iff₀ h4 h2]
      nlinarith [mul_nonneg h5 (sub_nonneg.2 hst)]

/-- **Proposition 11.8, "only if": ties can have positive probability** (Börgers, p. 217). The model
`tieModel` satisfies all assumptions of p. 205 and Assumption 11.1, but it has two optimal direct
mechanisms whose allocation rules differ, `1` against `0`, on a set of types with positive
probability. So optimality does not determine the allocation rule even up to probability zero. -/
theorem proposition_11_8_ties_printed_false : tieModel.IsPrinted 1 ∧ tieModel.IsRegular ∧
    ∃ K K' : SeqMechanism, K.IsProfitMax tieModel 0 ∧ K'.IsProfitMax tieModel 0 ∧
      tieModel.law {z | K.q z.1 z.2 = 1 ∧ K'.q z.1 z.2 = 0} ≠ 0 := by
  obtain ⟨h1, h2⟩ := claim_11_2_equation_11_9 tieModel_isPrinted.smooth tieModel_isRegular 0
  refine ⟨tieModel_isPrinted, tieModel_isRegular, _, _, h1, h2, fun h => ?_⟩
  refine tieModel.law_rectangle_ne_zero (a := 0) (b := 1 / 2) (a' := 0) (b' := 1 / 2) le_rfl
    (by norm_num) (by change (1 / 2 : ℝ) ≤ 1; norm_num) le_rfl (by norm_num)
    (by change (1 / 2 : ℝ) ≤ 1; norm_num) (measure_mono_null (fun z hz => ?_) h)
  have hv : tieModel.virt z.1 z.2 = 0 := by
    rw [tieModel_virt ⟨hz.1.1.le, by linarith [hz.1.2]⟩ ⟨hz.2.1.le, by linarith [hz.2.2]⟩]
    simp only [hz.1.2.le, hz.2.2.le, ↓reduceIte]
  constructor
  · change (if 0 ≤ tieModel.virt z.1 z.2 then (1 : ℝ) else 0) = 1
    simp only [hv, le_refl, ↓reduceIte]
  · change (if 0 < tieModel.virt z.1 z.2 then (1 : ℝ) else 0) = 0
    simp only [hv, lt_irrefl, ↓reduceIte]

/-- **"Our assumptions guarantee that `ψ` is continuous" is false** (Börgers, p. 217). The model
`tieModel` satisfies all assumptions of p. 205, but `g` is not continuous, and `ψ(·, 1/4)` jumps
at `τ = 1/2`. See `claim_11_2_psi_continuous` for sufficient conditions. -/
theorem claim_11_2_psi_continuous_printed_false : tieModel.IsPrinted 1 ∧
    ¬ContinuousOn (fun z : ℝ × ℝ => tieModel.virt z.1 z.2)
      (tieModel.anteSet ×ˢ tieModel.postSet) := by
  refine ⟨tieModel_isPrinted, fun h => ?_⟩
  have hq : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : ContinuousOn (fun τ => tieModel.virt τ (1 / 4)) (Set.Icc 0 1) :=
    h.comp (f := fun τ : ℝ => (τ, (1 / 4 : ℝ))) (by fun_prop) fun τ hτ => ⟨hτ, hq⟩
  have h2 : Filter.Tendsto (fun τ => tieModel.virt τ (1 / 4))
      (nhdsWithin (1 / 2) (Set.Ioc (1 / 2) 1)) (nhds (tieModel.virt (1 / 2) (1 / 4))) :=
    (h1 _ hh).mono fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩
  have hne : (nhdsWithin (1 / 2 : ℝ) (Set.Ioc (1 / 2) 1)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT (by norm_num)]
    infer_instance
  have h3 : (1 / 8 : ℝ) ≤ tieModel.virt (1 / 2) (1 / 4) := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [tieModel_virt ⟨by linarith [hτ.1], hτ.2⟩ hq]
    have a : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [a, not_le.2 hτ.1, ↓reduceIte]
    rw [le_div_iff₀ (by linarith [hτ.2])]
    linarith [hτ.1]
  rw [tieModel_virt hh hq] at h3
  norm_num at h3

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problems (a) and (b) of Chapter 11

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.5 (p. 233).

* Problem (a): the model `linModel 1`, that is `τ` uniform on `[0, 1]` and
  `F(θ|τ) = θ + τ ((θ - 1/2)² - 1/4)`. `problem_11_a_i`, `problem_11_a_ii`, `problem_11_a_iii`.
* Problem (b): deterministic mechanisms. The printed statement is false in both directions
  (`problem_11_b_only_if_printed_false`, `problem_11_b_if_printed_false`). `problem_11_b` is the
  correct one: under strict first-order stochastic dominance a deterministic mechanism is incentive
  compatible iff it is a decreasing cut-off with the transfers of Proposition 11.5.
  `problem_11_b_monotone`: then `q` is increasing in `τ` for all `θ` but at most one.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-! ### Problem (a) -/

theorem prob_one_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The model of Problem (a) (Börgers, p. 233). The density `f(θ|τ) = 1 + τ (2 θ - 1)` vanishes at
`τ = 1`, `θ = 0`, against the assumptions of p. 205; at this point `linModel 1` uses another value,
which changes neither `F` nor `ψ`. -/
noncomputable def problemModel : SeqModel := linModel 1 prob_one_mem

/-- `problemModel` has the distribution functions of Problem (a). -/
theorem problemModel_F {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    problemModel.ante.cdf τ = τ ∧
      problemModel.F τ θ = θ + τ * ((θ - 1 / 2) ^ 2 - 1 / 4) := by
  refine ⟨MWG.MechanismDesign.uniform01_cdf hτ, ?_⟩
  rw [problemModel, linModel_F prob_one_mem hτ hθ]
  ring

/-- `ψ(τ, θ) = θ² (1 + τ) / (1 + τ (2 θ - 1))`. -/
theorem problemModel_virt {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    problemModel.virt τ θ = θ ^ 2 * (1 + τ) / (1 + τ * (2 * θ - 1)) := by
  rw [problemModel, linModel_virt prob_one_mem hτ hθ]
  ring

/-- **Problem 11.5(a)(i)** (Börgers, p. 233): `ψ` is increasing in `τ` and `θ`, so Assumption 11.1
holds; `F` has the properties that Section 11.2.1 needs, with strict first-order stochastic
dominance. -/
theorem problem_11_a_i : problemModel.IsRegular ∧ problemModel.IsStrictRegular ∧
    problemModel.IsSmooth 1 ∧ problemModel.IsStrictFOSD ∧ problemModel.HasContinuousDF :=
  ⟨linModel_isRegular _, linModel_isStrictRegular _, linModel_isSmooth _,
    linModel_isStrictFOSD _ zero_lt_one, linModel_hasContinuousDF _⟩

/-- **Problem 11.5(a)(ii)** (Börgers, p. 233): without an opportunity cost the optimal mechanism is
ex post efficient. Every buyer with a positive valuation gets the good with probability one under
every optimal mechanism (up to probability zero), and selling to all types at the price `1/2`, paid
before `θ` is known, is optimal; the profit is `1/2`. -/
theorem problem_11_a_ii :
    (∀ K : SeqMechanism, K.IsProfitMax problemModel 0 →
      ∀ᵐ z ∂problemModel.law, K.q z.1 z.2 = 1) ∧
    (advanceSale 1).IsProfitMax problemModel 0 ∧ (∀ τ θ, (advanceSale 1).q τ θ = 1) ∧
    (advanceSale 1).profit problemModel 0 = 1 / 2 := by
  refine ⟨fun K hK => ?_, (linModel_advanceSale prob_one_mem prob_one_mem).1, fun τ θ => ?_,
    (linModel_advanceSale prob_one_mem prob_one_mem).2⟩
  · have h1 := ((proposition_11_8_iff problem_11_a_i.2.2.1 problem_11_a_i.1 0).1 hK).2.2
    rw [SeqMechanism.IsPointwiseMax, problemModel.ae_law_iff] at h1
    rw [problemModel.ae_law_iff]
    filter_upwards [h1, problemModel.ae_rect_mem_Ioo] with z hz hm
    exact hz.1 (linModel_virt_pos prob_one_mem (Set.Ioo_subset_Icc_self hm.1)
      (Set.Ioo_subset_Icc_self hm.2) hm.2.1)
  · simp [advanceSale]

/-- The cut-off of Problem (a)(iii). -/
noncomputable def problemCutoff (c τ : ℝ) : ℝ :=
  (c * τ + √(c - (1 - c) * c * τ ^ 2)) / (1 + τ)

theorem problemCutoff_iff {c τ θ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    (c < problemModel.virt τ θ ↔ problemCutoff c τ < θ) ∧
      (problemModel.virt τ θ < c ↔ θ < problemCutoff c τ) := by
  have h1 : 0 < 1 + τ := by linarith [hτ.1]
  have hD : 0 < 1 + τ * (2 * θ - 1) := by
    have := linModel_denom_pos prob_one_mem hτ (Set.Ioc_subset_Icc_self hθ) (Or.inr hθ.1)
    rwa [one_mul] at this
  set R := c - (1 - c) * c * τ ^ 2 with hR
  have hR0 : (c * τ) ^ 2 ≤ R := by
    have : 0 ≤ c * ((1 - τ) * (1 + τ)) :=
      mul_nonneg hc.1.le (mul_nonneg (sub_nonneg.2 hτ.2) h1.le)
    nlinarith
  have hs := Real.sqrt_nonneg R
  have hsq : √R * √R = R := Real.mul_self_sqrt ((sq_nonneg _).trans hR0)
  have hs1 : c * τ ≤ √R := Real.le_sqrt_of_sq_le hR0
  have hpos : 0 < (1 + τ) * θ - c * τ + √R := by
    have := mul_pos h1 hθ.1
    linarith
  have key : (1 + τ) * (θ ^ 2 * (1 + τ) - c * (1 + τ * (2 * θ - 1))) =
      ((1 + τ) * θ - c * τ - √R) * ((1 + τ) * θ - c * τ + √R) := by
    have : ((1 + τ) * θ - c * τ - √R) * ((1 + τ) * θ - c * τ + √R) =
      ((1 + τ) * θ - c * τ) ^ 2 - √R * √R := by ring
    rw [this, hsq, hR]
    ring
  rw [problemModel_virt hτ (Set.Ioc_subset_Icc_self hθ), lt_div_iff₀ hD, div_lt_iff₀ hD,
    problemCutoff, ← hR, div_lt_iff₀ h1, lt_div_iff₀ h1]
  constructor
  · constructor
    · intro h
      have h2 := mul_pos h1 (sub_pos.2 h)
      rw [key] at h2
      have := pos_of_mul_pos_left h2 hpos.le
      linarith
    · intro h
      have h2 : 0 < ((1 + τ) * θ - c * τ - √R) * ((1 + τ) * θ - c * τ + √R) :=
        mul_pos (by linarith) hpos
      rw [← key] at h2
      have := pos_of_mul_pos_right h2 h1.le
      linarith
  · constructor
    · intro h
      by_contra hcon
      have h2 : 0 ≤ ((1 + τ) * θ - c * τ - √R) * ((1 + τ) * θ - c * τ + √R) :=
        mul_nonneg (by linarith) hpos.le
      rw [← key] at h2
      have := nonneg_of_mul_nonneg_right h2 h1
      linarith
    · intro h
      by_contra hcon
      have h2 : 0 ≤ (1 + τ) * (θ ^ 2 * (1 + τ) - c * (1 + τ * (2 * θ - 1))) :=
        mul_nonneg h1.le (by linarith)
      rw [key] at h2
      have := nonneg_of_mul_nonneg_left h2 hpos
      linarith

/-- The cut-off is above the efficient one, `c`, for every ex ante type but the highest. -/
theorem lt_problemCutoff {c τ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    c ≤ problemCutoff c τ ∧ (τ < 1 → c < problemCutoff c τ) := by
  have h1 : 0 < 1 + τ := by linarith [hτ.1]
  have e : c ^ 2 ≤ c - (1 - c) * c * τ ^ 2 ∧ (τ < 1 → c ^ 2 < c - (1 - c) * c * τ ^ 2) := by
    have h2 : 0 < c * (1 - c) := mul_pos hc.1 (sub_pos.2 hc.2)
    have h3 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
    refine ⟨by nlinarith [mul_nonneg h2.le (sub_nonneg.2 h3)], fun h => ?_⟩
    have h4 : τ ^ 2 < 1 := by nlinarith [hτ.1]
    nlinarith [mul_pos h2 (sub_pos.2 h4)]
  unfold problemCutoff
  refine ⟨?_, fun h => ?_⟩
  · rw [le_div_iff₀ h1]
    linarith [Real.le_sqrt_of_sq_le e.1]
  · rw [lt_div_iff₀ h1]
    linarith [Real.lt_sqrt_of_sq_lt (e.2 h)]

/-- **Problem 11.5(a)(iii)** (Börgers, p. 233). Let the seller have the opportunity cost
`c ∈ (0, 1)`. The rule `q*(τ, θ) = 1` if `θ > (cτ + √(c - (1 - c) c τ²))/(1 + τ)` and `0` otherwise
is optimal, with suitable transfers. Every optimal mechanism has this rule up to probability zero.
None is ex post efficient: with positive probability the valuation exceeds `c` but the good is not
sold. -/
theorem problem_11_a_iii {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ t : ℝ → ℝ → ℝ, (⟨fun τ θ => if problemCutoff c τ < θ then 1 else 0, t⟩ :
      SeqMechanism).IsProfitMax problemModel c) ∧
    ∀ K : SeqMechanism, K.IsProfitMax problemModel c →
      (∀ᵐ z ∂problemModel.law, K.q z.1 z.2 = if problemCutoff c z.1 < z.2 then 1 else 0) ∧
      problemModel.law {z | c < z.2 ∧ K.q z.1 z.2 = 0} ≠ 0 := by
  obtain ⟨hr, -, hM, -⟩ := problem_11_a_i
  have hpos : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 < problemCutoff c τ := fun τ hτ =>
    hc.1.trans_le (lt_problemCutoff hc hτ).1
  have hrule : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (c < problemModel.virt τ θ ↔ problemCutoff c τ < θ) := by
    intro τ hτ θ hθ
    rcases hθ.1.eq_or_lt with h | h
    · have h0 : problemModel.virt τ 0 = 0 := problemModel.virt_lo τ
      rw [← h, h0]
      exact ⟨fun h' => absurd h' (not_lt.2 hc.1.le),
        fun h' => absurd h' (not_lt.2 (hpos τ hτ).le)⟩
    · exact (problemCutoff_iff hc hτ ⟨h, hθ.2⟩).1
  refine ⟨?_, fun K hK => ?_⟩
  · obtain ⟨-, h2⟩ := claim_11_2_equation_11_9 hM hr c
    set q : ℝ → ℝ → ℝ := fun τ θ => if c < problemModel.virt τ θ then 1 else 0 with hq
    have hag : (problemModel.implement q (problemModel.zeroRent q)).Agree
        ⟨fun τ θ => if problemCutoff c τ < θ then 1 else 0,
          problemModel.transfer q (problemModel.zeroRent q)⟩ problemModel := by
      refine fun τ hτ θ hθ => ⟨?_, rfl⟩
      change (if c < problemModel.virt τ θ then (1 : ℝ) else 0) =
        if problemCutoff c τ < θ then 1 else 0
      simp only [hrule τ hτ θ hθ]
    exact ⟨_, hag.isProfitMax h2⟩
  · have h1 := ((proposition_11_8_iff hM hr c).1 hK).2.2
    rw [SeqMechanism.IsPointwiseMax, problemModel.ae_law_iff] at h1
    have hne : ∀ᵐ z ∂problemModel.rect, z.2 ≠ problemCutoff c z.1 := by
      have hm : Measurable (problemCutoff c) := by
        unfold problemCutoff
        fun_prop
      have hS : MeasurableSet {z : ℝ × ℝ | z.2 ≠ problemCutoff c z.1} :=
        (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
      refine (Measure.ae_prod_iff_ae_ae hS).2 (Filter.Eventually.of_forall fun τ => ?_)
      refine ae_restrict_of_ae ?_
      simp [ae_iff]
    have h2 : ∀ᵐ z ∂problemModel.law,
        K.q z.1 z.2 = if problemCutoff c z.1 < z.2 then 1 else 0 := by
      rw [problemModel.ae_law_iff]
      filter_upwards [h1, problemModel.ae_rect_mem_Ioo, hne] with z hz hm hn
      have hi := problemCutoff_iff hc (Set.Ioo_subset_Icc_self hm.1) (θ := z.2)
        (Set.Ioo_subset_Ioc_self hm.2)
      rcases lt_or_gt_of_ne hn with h | h
      · rw [hz.2 (hi.2.2 h)]
        simp only [not_lt.2 h.le, ↓reduceIte]
      · rw [hz.1 (hi.1.2 h)]
        simp only [h, ↓reduceIte]
    refine ⟨h2, fun h0 => ?_⟩
    -- near the lowest ex ante type the cut-off is above `m`, the midpoint of `c` and `√c`
    have hsq : c < √c := by
      refine Real.lt_sqrt_of_sq_lt ?_
      nlinarith [mul_pos hc.1 (sub_pos.2 hc.2)]
    have h00 : problemCutoff c 0 = √c := by simp [problemCutoff]
    have hcont : ContinuousAt (problemCutoff c) 0 := by
      unfold problemCutoff
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hev := hcont.eventually_const_lt (u := (c + √c) / 2) (by rw [h00]; linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hs1 : √c ≤ 1 := Real.sqrt_le_one.2 hc.2.le
    refine problemModel.law_rectangle_ne_zero (a := 0) (b := min δ 1) (a' := c)
      (b' := (c + √c) / 2) le_rfl (lt_min hδ zero_lt_one) (min_le_right _ _) hc.1.le
      (by linarith) (by change (c + √c) / 2 ≤ 1; linarith [hc.2])
      (measure_mono_null (t := {z | c < z.2 ∧ K.q z.1 z.2 = 0} ∪
        {z | ¬K.q z.1 z.2 = if problemCutoff c z.1 < z.2 then 1 else 0}) (fun z hz => ?_)
        (measure_union_null h0 (ae_iff.1 h2)))
    by_cases hq : K.q z.1 z.2 = if problemCutoff c z.1 < z.2 then 1 else 0
    · refine Or.inl ⟨hz.2.1, ?_⟩
      have h3 := hball (y := z.1) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hz.1.1]
        exact hz.1.2.trans_le (min_le_left _ _))
      rw [hq]
      simp only [not_lt.2 (hz.2.2.trans h3).le, ↓reduceIte]
    · exact Or.inr hq

/-! ### Problem (b) -/

/-- A mechanism is deterministic if `q(τ, θ) ∈ {0, 1}` for all types (Börgers, p. 233). -/
def SeqMechanism.IsDeterministic (K : SeqMechanism) (M : SeqModel) : Prop :=
  ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.q τ θ = 0 ∨ K.q τ θ = 1

variable {K : SeqMechanism} {M : SeqModel} {C : ℝ}

theorem SeqMechanism.IsDeterministic.isUnitAlloc (h : K.IsDeterministic M) : K.IsUnitAlloc M :=
  fun τ hτ θ hθ => by
    rcases h τ hτ θ hθ with h | h <;> rw [h] <;> norm_num

/-- **Problem 11.5(b), corrected** (Börgers, p. 233). Let first-order stochastic dominance be
strict. A deterministic direct mechanism is incentive compatible iff there is a decreasing cut-off
`p(τ)` such that ex post types above it get the good and those below it do not, and the transfers
are those of Proposition 11.5 for the given `t(τ̲, θ̲)`. The type `θ = p(τ)` may be treated in any
way, and Proposition 11.4(ii) alone, as printed, does not determine the transfers. -/
theorem problem_11_b (hM : M.IsSmooth C) (hs : M.IsStrictFOSD) (hd : K.IsDeterministic M) :
    K.IsIC M ↔ ∃ p : ℝ → ℝ, AntitoneOn p M.anteSet ∧
      (∀ τ ∈ M.anteSet, p τ ∈ M.postSet ∧ M.IsThreshold (K.q τ) (p τ)) ∧
      ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.t τ θ = M.transfer K.q (K.t M.ante.lo M.lo) τ θ := by
  have hu := hd.isUnitAlloc
  constructor
  · intro h
    have h1 : ∀ τ, ∃ p, τ ∈ M.anteSet → p ∈ M.postSet ∧ M.IsThreshold (K.q τ) p := by
      intro τ
      by_cases hτ : τ ∈ M.anteSet
      · obtain ⟨p, hp, h2⟩ := (Screening.claim_2_2_nonstochastic M.lo_lt_hi.le
          (hd τ hτ)).1 (h.1.monotoneOn_q hτ)
        exact ⟨p, fun _ => ⟨hp, h2⟩⟩
      · exact ⟨0, fun h' => absurd h' hτ⟩
    choose p hp using h1
    refine ⟨p, fun τ hτ τ' hτ' hle => ?_, fun τ hτ => hp τ hτ, fun τ hτ θ hθ =>
      proposition_11_5 hM hu h τ hτ θ hθ⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨p1, t1⟩ := hp τ hτ
    obtain ⟨p2, t2⟩ := hp τ' hτ'
    have hlt : τ < τ' := lt_of_le_of_ne hle fun h' => by
      rw [h'] at hcon
      exact lt_irrefl _ hcon
    have a1 := h.U_sub_ge hu hτ hτ'
    have a2 := h.U_sub_ge hu hτ' hτ
    rw [t2.surplus_eq p2, t2.surplus_eq p2] at a1
    rw [t1.surplus_eq p1, t1.surplus_eq p1] at a2
    have hi : ∀ s a b, IntervalIntegrable (fun θ => 1 - M.F s θ) volume a b := fun s a b =>
      (continuous_const.sub (M.continuous_F s)).intervalIntegrable _ _
    have b1 := intervalIntegral.integral_add_adjacent_intervals (hi τ (p τ) (p τ'))
      (hi τ (p τ') M.hi)
    have b2 := intervalIntegral.integral_add_adjacent_intervals (hi τ' (p τ) (p τ'))
      (hi τ' (p τ') M.hi)
    have b3 := intervalIntegral.integral_sub (hi τ' (p τ) (p τ')) (hi τ (p τ) (p τ'))
    have b4 : 0 < ∫ θ in p τ..p τ', ((1 - M.F τ' θ) - (1 - M.F τ θ)) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hi τ' _ _).sub (hi τ _ _)) (fun θ hθ => ?_) hcon
      have := hs.strictAntiOn_F hM (θ := θ) ⟨p1.1.trans_lt hθ.1, hθ.2.trans_le p2.2⟩ hτ hτ' hlt
      change M.F τ' θ < M.F τ θ at this
      linarith
    linarith
  · rintro ⟨p, hanti, hp, ht⟩
    have hrule : ∀ τ ∈ M.anteSet, M.IsRule (K.q τ) := fun τ hτ =>
      ⟨(Screening.claim_2_2_nonstochastic M.lo_lt_hi.le (hd τ hτ)).2 ⟨p τ, hp τ hτ⟩, hu τ hτ⟩
    set r : ℝ → ℝ → ℝ := fun τ θ => if p τ ≤ θ then 1 else 0 with hr
    have hr1 : ∀ τ, M.IsRule (r τ) ∧ M.IsThreshold (r τ) (p τ) := fun τ => M.isRule_cutoff (p τ)
    have hr2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => r τ θ) M.anteSet := by
      intro θ _ τ hτ τ' hτ' hle
      have := hanti hτ hτ' hle
      simp only [hr]
      split_ifs with a b
      · exact le_rfl
      · exact absurd (this.trans a) b
      · exact zero_le_one
      · exact le_rfl
    have he : ∀ τ ∈ M.anteSet, ∀ s ∈ M.anteSet, M.marg (K.q τ) s = M.marg (r τ) s :=
      fun τ hτ s hs => by
        rw [(hp τ hτ).2.marg_eq hM (hp τ hτ).1 hs, (hr1 τ).2.marg_eq hM (hp τ hτ).1 hs]
    have hv : IntervalIntegrable (fun s => M.marg (K.q s) s) volume M.ante.lo M.ante.hi := by
      refine (hM.intervalIntegrable_marg (q := r) (fun τ _ => (hr1 τ).1.2)
        (M.aestronglyMeasurable_of_monotone (fun τ _ => (hr1 τ).1.1) hr2)).congr fun s hs => ?_
      rw [Set.uIoc_of_le M.ante.lo_lt_hi.le] at hs
      exact (he s (Set.Ioc_subset_Icc_self hs) s (Set.Ioc_subset_Icc_self hs)).symm
    have hic := M.implement_isIC hM hrule hv (fun τ hτ s hs hle => by
        rw [he τ hτ s hs, he s hs s hs]
        exact hM.marg_mono (hr1 τ).1 (hr1 s).1 hs fun θ hθ => hr2 θ hθ hτ hs hle)
      (fun τ hτ s hs hle => by
        rw [he τ hτ s hs, he s hs s hs]
        exact hM.marg_mono (hr1 s).1 (hr1 τ).1 hs fun θ hθ => hr2 θ hθ hs hτ hle)
      (K.t M.ante.lo M.lo)
    have hag : (M.implement K.q (K.t M.ante.lo M.lo)).Agree K M :=
      fun τ hτ θ hθ => ⟨rfl, (ht τ hτ θ hθ).symm⟩
    exact hag.isIC hic

/-- **Problem 11.5(b), monotonicity in `τ`** (Börgers, p. 233). In an incentive compatible
deterministic mechanism, for ex ante types `τ < τ'` there is at most one ex post type `θ` with
`q(τ', θ) < q(τ, θ)`. -/
theorem problem_11_b_monotone (hM : M.IsSmooth C) (hs : M.IsStrictFOSD)
    (hd : K.IsDeterministic M) (h : K.IsIC M) :
    ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, τ < τ' →
      {θ ∈ M.postSet | K.q τ' θ < K.q τ θ}.Subsingleton := by
  obtain ⟨p, hanti, hp, -⟩ := (problem_11_b hM hs hd).1 h
  have hu := hd.isUnitAlloc
  intro τ hτ τ' hτ' hlt
  have key : ∀ θ ∈ {θ ∈ M.postSet | K.q τ' θ < K.q τ θ}, θ = p τ := by
    rintro θ ⟨hθ, h1⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · rw [((hp τ hτ).2 θ hθ).1 h2] at h1
      exact absurd (hu τ' hτ' θ hθ).1 (not_le.2 h1)
    · rw [((hp τ' hτ').2 θ hθ).2 ((hanti hτ hτ' hlt.le).trans_lt h2)] at h1
      exact absurd (hu τ hτ θ hθ).2 (not_le.2 h1)
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

/-- The posted price `1/2`; the indifferent type `θ = 1/2` is served iff `τ < 1/2`. -/
noncomputable def splitIndifferent : SeqMechanism where
  q τ θ := if θ < 1 / 2 ∨ (θ = 1 / 2 ∧ 1 / 2 ≤ τ) then 0 else 1
  t τ θ := if θ < 1 / 2 ∨ (θ = 1 / 2 ∧ 1 / 2 ≤ τ) then 0 else 1 / 2

theorem prob_half_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- **Problem 11.5(b), "only if", as printed is false** (Börgers, p. 233). In a model that satisfies
all assumptions of p. 205 the mechanism `splitIndifferent` is deterministic and incentive
compatible, but `q` is not increasing in `τ`. -/
theorem problem_11_b_only_if_printed_false :
    (linModel (1 / 2) prob_half_mem).IsPrinted 1 ∧
      splitIndifferent.IsDeterministic (linModel (1 / 2) prob_half_mem) ∧
      splitIndifferent.IsIC (linModel (1 / 2) prob_half_mem) ∧
      ¬∀ θ ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun τ => splitIndifferent.q τ θ) (Set.Icc 0 1) := by
  have hu : ∀ τ θ, splitIndifferent.u τ θ = max (θ - 1 / 2) 0 := by
    intro τ θ
    simp only [SeqMechanism.u, splitIndifferent]
    split_ifs with h
    · rw [max_eq_right (by rcases h with h | h <;> linarith)]
      ring
    · rw [not_or, not_lt] at h
      rw [max_eq_left (by linarith [h.1])]
      ring
  refine ⟨linModel_isPrinted _ (by norm_num) (by norm_num), fun τ _ θ _ => ?_,
    proposition_11_2.2 ⟨fun τ _ θ _ θ' _ => ?_, fun τ _ τ' _ => ?_⟩, fun h => ?_⟩
  · simp only [splitIndifferent]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hu]
    simp only [splitIndifferent]
    split_ifs
    · simp
    · linarith [le_max_left (θ - 1 / 2) 0]
  · refine le_of_eq (intervalIntegral.integral_congr fun θ _ => ?_)
    simp only [hu]
  · have := h (1 / 2) prob_half_mem ⟨le_rfl, zero_le_one⟩ prob_half_mem (by norm_num)
    norm_num [splitIndifferent] at this

/-- The good is never sold; the payment depends on the report `θ` and has the mean zero. -/
noncomputable def meanZeroPayment : SeqMechanism where
  q _ _ := 0
  t _ θ := θ * (1 - θ) - 1 / 6

/-- **Problem 11.5(b), "if", as printed is false** (Börgers, p. 233). In the same model the
mechanism `meanZeroPayment` is deterministic, `q` is increasing in both types, and `t` satisfies the
formula of Proposition 11.4(ii), but it is not incentive compatible. (The formula fixes only the
expected transfer of every ex ante type.) -/
theorem problem_11_b_if_printed_false : (linModel (1 / 2) prob_half_mem).IsPrinted 1 ∧
    meanZeroPayment.IsDeterministic (linModel (1 / 2) prob_half_mem) ∧
    (∀ τ, Monotone (meanZeroPayment.q τ)) ∧ (∀ θ, Monotone fun τ => meanZeroPayment.q τ θ) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..1, meanZeroPayment.t τ θ * (linModel (1 / 2) prob_half_mem).dens τ θ =
        (∫ θ in (0 : ℝ)..1,
          θ * meanZeroPayment.q τ θ * (linModel (1 / 2) prob_half_mem).dens τ θ) +
        (∫ θ in (0 : ℝ)..1, (meanZeroPayment.t 0 θ - θ * meanZeroPayment.q 0 θ) *
          (linModel (1 / 2) prob_half_mem).dens 0 θ) +
        ∫ s in (0 : ℝ)..τ, ∫ θ in (0 : ℝ)..1,
          meanZeroPayment.q s θ * (linModel (1 / 2) prob_half_mem).dF s θ) ∧
    ¬meanZeroPayment.IsIC (linModel (1 / 2) prob_half_mem) := by
  have key : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∫ θ in (0 : ℝ)..1,
      (θ * (1 - θ) - 1 / 6) * (linModel (1 / 2) prob_half_mem).dens τ θ = 0 := by
    intro τ hτ
    have e : ∫ θ in (0 : ℝ)..1, (θ * (1 - θ) - 1 / 6) *
        (linModel (1 / 2) prob_half_mem).dens τ θ =
        ∫ θ in (0 : ℝ)..1, (θ * (1 - θ) - 1 / 6) * (1 + 1 / 2 * τ * (2 * θ - 1)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le zero_le_one] at hθ
      rw [linModel_dens prob_half_mem hτ hθ (Or.inl (by norm_num))]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun x : ℝ => (x ^ 2 / 2 - x ^ 3 / 3 - x / 6) + 1 / 2 * τ *
          (-(x ^ 4 / 2) + x ^ 3 - 2 / 3 * x ^ 2 + x / 6))
        ((x * (1 - x) - 1 / 6) * (1 + 1 / 2 * τ * (2 * x - 1))) x := fun x _ => by
      have d1 := hasDerivAt_id' x
      have h1 := (((d1.pow 2).div_const 2).sub ((d1.pow 3).div_const 3)).sub (d1.div_const 6)
      have h2 := (((((d1.pow 4).div_const 2).neg).add (d1.pow 3)).sub
        ((d1.pow 2).const_mul (2 / 3))).add (d1.div_const 6)
      convert h1.add (h2.const_mul (1 / 2 * τ)) using 1
      norm_num
      ring
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  refine ⟨linModel_isPrinted _ (by norm_num) (by norm_num), fun _ _ _ _ => Or.inl rfl,
    fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun τ hτ => ?_, fun h => ?_⟩
  · simp only [meanZeroPayment, mul_zero, zero_mul, sub_zero, intervalIntegral.integral_zero,
      zero_add, add_zero]
    rw [key τ hτ, key 0 ⟨le_rfl, zero_le_one⟩]
  · have := h.1 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) prob_half_mem 0 ⟨le_rfl, zero_le_one⟩
    norm_num [SeqMechanism.u, meanZeroPayment] at this

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sequential against static screening

Börgers, *An Introduction to the Theory of Mechanism Design*, p. 204 ("a revenue-maximizing seller
benefits from screening an agent sequentially") and Section 11.2.1.

In static screening the seller meets the buyer when she already knows `θ`, and he offers a
mechanism of Section 2.2, which does not ask for the ex ante type.

* `claim_11_1_static_feasible`, `claim_11_1_sequential_ge_static`: every static mechanism is a
  feasible sequential one, so the optimal sequential mechanism earns at least as much.
* `claim_11_1_sequential_gt_static`: in the model `linModel a` it earns strictly more: `1/2`,
  against at most `3/8` for every static mechanism.
* `linModel_continuousOn_virt_joint`: an instance of the hypotheses of `claim_11_2_psi_continuous`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Screening

/-- A static mechanism as a sequential one: it ignores the report of `τ`. -/
def staticMechanism (K : DirectMechanism) : SeqMechanism := ⟨fun _ => K.q, fun _ => K.t⟩

/-- Every static mechanism that satisfies the constraints of Section 2.2 satisfies those of
Section 11.2.1. -/
theorem claim_11_1_static_feasible {M : SeqModel} {K : DirectMechanism}
    (hK : K.IsFeasible M.postSet) : (staticMechanism K).IsFeasible M := by
  obtain ⟨h1, h2, h3⟩ := hK
  refine ⟨fun _ _ => h1, M.aestronglyMeasurable_of_monotone (fun _ _ => h2.monotoneOn_q)
    (fun _ _ _ _ _ _ _ => le_rfl), proposition_11_2.2 ⟨fun _ _ => h2, fun _ _ _ _ => le_rfl⟩,
    fun τ _ => ?_⟩
  exact intervalIntegral.integral_nonneg M.lo_lt_hi.le fun θ hθ =>
    mul_nonneg (h3 θ hθ) (M.dens_nonneg τ θ)

/-- **Sequential screening is at least as good as static screening** (Börgers, p. 204). -/
theorem claim_11_1_sequential_ge_static {M : SeqModel} {K : SeqMechanism} {c : ℝ}
    (hK : K.IsProfitMax M c) {K' : DirectMechanism} (hK' : K'.IsFeasible M.postSet) :
    (staticMechanism K').profit M c ≤ K.profit M c :=
  hK.2 _ (claim_11_1_static_feasible hK')

/-- In the model `linModel a` the expected revenue of a static mechanism is the one for the
distribution of `θ` given the mean ex ante type `1/2`. -/
theorem linModel_static_profit {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {K : DirectMechanism}
    (hK : K.IsFeasible (Set.Icc 0 1)) : (staticMechanism K).profit (linModel a ha) 0 =
      K.revenue ((linModel a ha).post (1 / 2)).measure := by
  have hF : (staticMechanism K).IsFeasible (linModel a ha) := claim_11_1_static_feasible hK
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hi : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable
      (fun θ => K.t θ * (linModel a ha).dens τ θ) volume 0 1 := fun τ hτ =>
    (hF.ic.1.integral_t hF.unit hτ).2.1
  set D : ℝ → ℝ := fun τ => ∫ θ in (0 : ℝ)..1, K.t θ * (linModel a ha).dens τ θ with hD
  have hdens : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      (linModel a ha).dens τ θ = 1 + a * τ * (2 * θ - 1) := fun τ hτ θ hθ => by
    rw [Set.uIoc_of_le zero_le_one] at hθ
    exact linModel_dens ha hτ (Set.Ioc_subset_Icc_self hθ) (Or.inr hθ.1)
  have haff : ∀ τ ∈ Set.Icc (0 : ℝ) 1, D τ = D 0 + 2 * τ * (D (1 / 2) - D 0) := by
    intro τ hτ
    rw [hD]
    beta_reduce
    rw [← intervalIntegral.integral_sub (hi _ hh) (hi _ h0), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi _ h0) (((hi _ hh).sub (hi _ h0)).const_mul _)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
    rw [hdens τ hτ θ hθ, hdens _ hh θ hθ, hdens 0 h0 θ hθ]
    ring
  have e1 : (staticMechanism K).profit (linModel a ha) 0 = ∫ τ in (0 : ℝ)..1, D τ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    change τ ∈ Set.uIcc (0 : ℝ) 1 at hτ
    rw [Set.uIcc_of_le zero_le_one] at hτ
    have hg : (linModel a ha).ante.dens τ = 1 := by
      change (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 - 0 : ℝ)⁻¹) τ = 1
      rw [Set.indicator_of_mem hτ]
      norm_num
    simp only [hg, mul_one, zero_mul, sub_zero]
    rfl
  have e2 : ∫ τ in (0 : ℝ)..1, D τ = ∫ τ in (0 : ℝ)..1, (D 0 + τ * (2 * (D (1 / 2) - D 0))) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hτ
    rw [haff τ hτ]
    ring
  rw [e1, e2, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_id, DirectMechanism.revenue,
    MWG.MechanismDesign.TypeDensity.integral_eq]
  change _ = D (1 / 2)
  rw [smul_eq_mul]
  ring

/-- **Sequential screening is strictly better than static screening** (Börgers, p. 204), in every
model `linModel a` with `a ∈ [0, 1]`, which includes the one of Problem (a). An optimal sequential
mechanism exists and earns `1/2`; no static mechanism earns more than `3/8`. -/
theorem claim_11_1_sequential_gt_static {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∃ K : SeqMechanism, K.IsProfitMax (linModel a ha) 0) ∧
    (∀ K : SeqMechanism, K.IsProfitMax (linModel a ha) 0 →
      K.profit (linModel a ha) 0 = 1 / 2) ∧
    ∀ K : DirectMechanism, K.IsFeasible (Set.Icc 0 1) →
      (staticMechanism K).profit (linModel a ha) 0 ≤ 3 / 8 := by
  obtain ⟨h1, h2⟩ := linModel_advanceSale ha (x := 1) ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨_, h1⟩, fun K hK => ?_, fun K hK => ?_⟩
  · rw [← h2]
    exact le_antisymm (h1.2 K hK.1) (hK.2 _ h1.1)
  · rw [linModel_static_profit ha hK]
    obtain ⟨p, hp, -, hopt, hrev⟩ :=
      proposition_2_5_exists ((linModel a ha).post (1 / 2)) (linModel a ha).lo_nonneg
    refine (hopt.2 K hK).trans ?_
    change p ∈ Set.Icc (0 : ℝ) 1 at hp
    rw [hrev, SeqModel.post_cdf, linModel_F ha ⟨by norm_num, by norm_num⟩ hp]
    have h3 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.2 hp.2)
    have h4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h5 : a * p ≤ 1 := (mul_le_of_le_one_left hp.1 ha.2).trans hp.2
    have h6 := mul_nonneg h3 (sub_nonneg.2 h5)
    nlinarith

/-- For `a < 1` the model `linModel a` has continuous densities, and `ψ` is jointly continuous. -/
theorem linModel_continuousOn_virt_joint {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < a)
    (h1 : a < 1) : ContinuousOn (fun z : ℝ × ℝ => (linModel a ha).virt z.1 z.2)
      ((linModel a ha).anteSet ×ˢ (linModel a ha).postSet) := by
  refine claim_11_2_psi_continuous (linModel_isPrinted ha h0 h1) ?_ ?_
  · have : ContinuousOn (fun _ : ℝ => (1 - 0 : ℝ)⁻¹) (Set.Icc 0 1) := continuousOn_const
    exact this.congr fun τ hτ => Set.indicator_of_mem hτ (fun _ : ℝ => (1 - 0 : ℝ)⁻¹)
  · intro τ hτ
    have : ContinuousOn (fun θ : ℝ => 1 + a * τ * (2 * θ - 1)) (Set.Icc 0 1) := by fun_prop
    exact this.congr fun θ hθ => linModel_dens ha hτ hθ (Or.inl h1)

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A payoff-relevant first signal

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 205-206): "in this
formulation the initial information `τ` is not directly payoff relevant ... this assumption is
without loss of generality". Let the buyer observe `τ` and later `γ`, with an arbitrary joint law
`H`, and let her valuation be `θ(τ, γ)`. The model with the types `τ` and `θ`, where
`F(θ|τ) = Prob[γ : θ(τ, γ) ≤ θ | τ]`, is the same decision problem.

* `reducedKernel`: the conditional law of the valuation given `τ`.
* `claim_11_2_payoff_relevant_cdf`: the two displayed formulas for `G` and `F`.
* `claim_11_2_payoff_relevant_law`: the joint law of `τ` and the valuation is given by `G` and `F`.
* `claim_11_2_payoff_relevant_choice`: a buyer who knows `γ` gains nothing over one who knows only
  the valuation: a choice that is optimal for each valuation is optimal for each `γ`, and every
  expectation of a function of `(τ, θ)` can be computed in the reduced model.
-/

namespace Borgers.DynamicDesign

open MeasureTheory ProbabilityTheory

variable (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H] (v : ℝ × ℝ → ℝ)

/-- The conditional law of the valuation `v(τ, γ)` given `τ`. -/
noncomputable def reducedKernel (hv : Measurable v) : Kernel ℝ ℝ where
  toFun τ := (H.condKernel τ).map fun γ => v (τ, γ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : ∀ τ, (H.condKernel τ).map (fun γ => v (τ, γ)) s =
        H.condKernel τ (Prod.mk τ ⁻¹' (v ⁻¹' s)) := fun τ =>
      Measure.map_apply (hv.comp measurable_prodMk_left) hs
    simp only [e]
    exact Kernel.measurable_kernel_prodMk_left (hv hs)

/-- **The reinterpretation of p. 206**: with `G(τ) = H(τ, γ̄)`, the distribution function of the
first signal, and `F(θ|τ) = Prob[γ : v(τ, γ) ≤ θ | τ]`. -/
theorem claim_11_2_payoff_relevant_cdf (hv : Measurable v) :
    (∀ τ, cdf H.fst τ = H.real (Set.Iic τ ×ˢ Set.univ)) ∧
    ∀ τ θ, (reducedKernel H v hv τ).real (Set.Iic θ) =
      (H.condKernel τ).real {γ | v (τ, γ) ≤ θ} := by
  have : IsProbabilityMeasure H.fst := inferInstance
  refine ⟨fun τ => ?_, fun τ θ => ?_⟩
  · rw [cdf_eq_real, measureReal_def, measureReal_def, Measure.fst_apply measurableSet_Iic]
    congr 2
    ext z
    simp
  · rw [measureReal_def, measureReal_def]
    congr 1
    exact Measure.map_apply (hv.comp measurable_prodMk_left) measurableSet_Iic

theorem reducedKernel_isMarkov (hv : Measurable v) : IsMarkovKernel (reducedKernel H v hv) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff
    (hv.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩

/-- The joint law of `τ` and the valuation is the one of the model in which `τ` has the law `G` and
the valuation has the conditional law `F(·|τ)`. -/
theorem claim_11_2_payoff_relevant_law (hv : Measurable v) :
    H.map (fun z => (z.1, v z)) = H.fst ⊗ₘ reducedKernel H v hv := by
  have := reducedKernel_isMarkov H v hv
  have hm : Measurable fun z : ℝ × ℝ => (z.1, v z) := measurable_fst.prodMk hv
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply hs]
  conv_lhs => rw [← H.disintegrate H.condKernel, Measure.compProd_apply (hm hs)]
  refine lintegral_congr fun τ => ?_
  exact (Measure.map_apply (hv.comp measurable_prodMk_left) (measurable_prodMk_left hs)).symm

/-- **The first signal need not be payoff relevant** (Börgers, pp. 205-206). Offer the buyer, after
the first report, any set of options `b` with the winning probability `q b` and the payment `t b`.
If `β θ` is a best option for every valuation `θ`, then it is a best option at every pair of
signals, so knowing `γ` in addition to the valuation is worthless. The expectation of every function
`h` of `τ` and the valuation, such as the payoffs of the buyer and the seller, is the one computed
with `G` and `F`. -/
theorem claim_11_2_payoff_relevant_choice (hv : Measurable v) :
    (∀ {B : Type*} (q t : B → ℝ) (β : ℝ → B), (∀ θ b, θ * q b - t b ≤ θ * q (β θ) - t (β θ)) →
      ∀ z b, v z * q b - t b ≤ v z * q (β (v z)) - t (β (v z))) ∧
    ∀ h : ℝ × ℝ → ℝ, Measurable h → Integrable (fun z => h (z.1, v z)) H →
      ∫ z, h (z.1, v z) ∂H = ∫ τ, ∫ θ, h (τ, θ) ∂reducedKernel H v hv τ ∂H.fst := by
  have := reducedKernel_isMarkov H v hv
  refine ⟨fun q t β h z b => h (v z) b, fun h hh hi => ?_⟩
  have hm : Measurable fun z : ℝ × ℝ => (z.1, v z) := measurable_fst.prodMk hv
  have h1 := integral_map (μ := H) hm.aemeasurable hh.aestronglyMeasurable
  rw [← h1, claim_11_2_payoff_relevant_law]
  refine Measure.integral_compProd ?_
  rw [← claim_11_2_payoff_relevant_law]
  exact (integrable_map_measure hh.aestronglyMeasurable hm.aemeasurable).2 hi

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The additional information of the buyer

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (pp. 219-221).

The ex post type is a function `θ = F⁻¹(γ|τ)` of the ex ante type and of the signal `γ = F(θ|τ)`,
which is uniform on `[0, 1]` and independent of `τ`.

* `SeqModel.quant τ γ = F⁻¹(γ|τ)`, with `SeqModel.F_quant`, `SeqModel.quant_F`.
* `claim_11_2_signal_uniform`, `claim_11_2_signal_independent`, `claim_11_2_type_from_signal`.
* `SeqModel.IsLipDens`: the density `f(θ|τ)` is Lipschitz in `τ`. This follows from the assumptions
  of p. 205 (`SeqModel.IsPrinted.isLipDens`) and is what the differentiation of the quantile needs.
* `claim_11_2_quantile_deriv`: the formula of p. 221 for the derivative of `F⁻¹(γ|τ)` in `τ`. It
  holds at every `θ` where `F(·|τ)` has the derivative `f(θ|τ)`, so for almost every `γ`, and for
  every `γ` in the open interval if `f(·|τ)` is continuous. The book does not mention the condition.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Filter Topology

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

theorem integral_unitLaw (h : ℝ → ℝ) : ∫ γ, h γ ∂unitLaw = ∫ γ in (0 : ℝ)..1, h γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

theorem ae_unitLaw_mem : ∀ᵐ γ ∂unitLaw, γ ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem ae_unitLaw_mem_Ioo : ∀ᵐ γ ∂unitLaw, γ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitLaw, ← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

namespace SeqModel

variable (M : SeqModel)

/-- **The quantile function** `F⁻¹(γ|τ)` (Börgers, p. 219): the least ex post type `θ` with
`F(θ|τ) ≥ γ`. For `γ` outside `[0, 1]` the nearest point of `[0, 1]` is used. -/
noncomputable def quant (τ γ : ℝ) : ℝ := sInf {θ ∈ M.postSet | max 0 (min γ 1) ≤ M.F τ θ}

theorem quant_isLeast (τ γ : ℝ) :
    IsLeast {θ ∈ M.postSet | max 0 (min γ 1) ≤ M.F τ θ} (M.quant τ γ) := by
  have hc : IsClosed {θ ∈ M.postSet | max 0 (min γ 1) ≤ M.F τ θ} :=
    isClosed_Icc.inter (isClosed_le continuous_const (M.continuous_F τ))
  refine hc.isLeast_csInf ⟨M.hi, M.hi_mem, ?_⟩ ⟨M.lo, fun θ hθ => hθ.1.1⟩
  rw [M.F_hi]
  exact max_le zero_le_one (min_le_right _ _)

theorem quant_mem (τ γ : ℝ) : M.quant τ γ ∈ M.postSet := (M.quant_isLeast τ γ).1.1

theorem clamp_of_mem {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : max 0 (min γ 1) = γ := by
  rw [min_eq_left hγ.2, max_eq_right hγ.1]

/-- `F(F⁻¹(γ|τ)|τ) = γ` (Börgers, p. 221). -/
theorem F_quant (τ : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : M.F τ (M.quant τ γ) = γ := by
  have h := M.quant_isLeast τ γ
  rw [clamp_of_mem hγ] at h
  refine le_antisymm ?_ h.1.2
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc M.lo_lt_hi.le (M.continuous_F τ).continuousOn
    (show γ ∈ Set.Icc (M.F τ M.lo) (M.F τ M.hi) by rwa [M.F_lo, M.F_hi])
  exact (M.monotone_F τ (h.2 ⟨hθ, he.ge⟩)).trans he.le

/-- `F⁻¹(F(θ|τ)|τ) = θ` (Börgers, p. 219). -/
theorem quant_F (τ : ℝ) {θ : ℝ} (hθ : θ ∈ M.postSet) : M.quant τ (M.F τ θ) = θ :=
  (M.strictMonoOn_F τ).injOn (M.quant_mem τ _) hθ (M.F_quant τ (M.F_mem τ hθ))

theorem quant_le_iff (τ γ : ℝ) {θ : ℝ} (hθ : θ ∈ M.postSet) :
    M.quant τ γ ≤ θ ↔ max 0 (min γ 1) ≤ M.F τ θ :=
  ⟨fun h => (M.quant_isLeast τ γ).1.2.trans (M.monotone_F τ h),
    fun h => (M.quant_isLeast τ γ).2 ⟨hθ, h⟩⟩

theorem quant_lt_iff (τ : ℝ) {γ θ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ M.postSet) :
    M.quant τ γ < θ ↔ γ < M.F τ θ := by
  rw [← (M.strictMonoOn_F τ).lt_iff_lt (M.quant_mem τ γ) hθ, M.F_quant τ hγ]

theorem lt_quant_iff (τ : ℝ) {γ θ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ M.postSet) :
    θ < M.quant τ γ ↔ M.F τ θ < γ := by
  rw [← (M.strictMonoOn_F τ).lt_iff_lt hθ (M.quant_mem τ γ), M.F_quant τ hγ]

theorem strictMonoOn_quant (τ : ℝ) : StrictMonoOn (M.quant τ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rwa [← (M.strictMonoOn_F τ).lt_iff_lt (M.quant_mem τ x) (M.quant_mem τ y), M.F_quant τ hx,
    M.F_quant τ hy]

/-- `F⁻¹(γ|τ)` is jointly measurable. -/
theorem measurable_quant : Measurable fun z : ℝ × ℝ => M.quant z.1 z.2 := by
  refine measurable_of_Iic fun θ => ?_
  by_cases h1 : θ < M.lo
  · convert MeasurableSet.empty
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact h1.trans_le (M.quant_mem _ _).1
  by_cases h2 : M.hi < θ
  · convert MeasurableSet.univ
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    exact (M.quant_mem _ _).2.trans h2.le
  · have hθ : θ ∈ M.postSet := ⟨not_lt.1 h1, not_lt.1 h2⟩
    have e : (fun z : ℝ × ℝ => M.quant z.1 z.2) ⁻¹' Set.Iic θ =
        {z | max 0 (min z.2 1) ≤ M.F z.1 θ} := by
      ext z
      exact M.quant_le_iff z.1 z.2 hθ
    rw [e]
    exact measurableSet_le (by fun_prop)
      (M.measurable_F.comp (measurable_fst.prodMk measurable_const))

theorem measurable_quant_right (τ : ℝ) : Measurable (M.quant τ) :=
  M.measurable_quant.comp measurable_prodMk_left

/-- The map `(τ, γ) ↦ (τ, F⁻¹(γ|τ))` from the ex ante type and the signal to the two types. -/
noncomputable def toTypes (z : ℝ × ℝ) : ℝ × ℝ := (z.1, M.quant z.1 z.2)

theorem measurable_toTypes : Measurable M.toTypes := measurable_fst.prodMk M.measurable_quant

/-- **The signal `γ = F(θ|τ)` is uniformly distributed on `[0, 1]`, whatever `τ` is**
(Börgers, p. 219). -/
theorem map_F (τ : ℝ) : (M.post τ).measure.map (M.F τ) = unitLaw := by
  have := (M.post τ).isProbabilityMeasure
  have hm := (M.continuous_F τ).measurable
  have : IsProbabilityMeasure ((M.post τ).measure.map (M.F τ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have := isProbabilityMeasure_unitLaw
  have hs : ∀ᵐ θ ∂(M.post τ).measure, θ ∈ M.postSet := mem_ae_iff.2 (M.post τ).measure_compl_Icc
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with h0 | h0
  · have e1 : (M.post τ).measure (M.F τ ⁻¹' Set.Iic a) = 0 := by
      refine measure_mono_null (fun θ hθ => ?_) (M.post τ).measure_compl_Icc
      intro h
      exact absurd ((M.F_mem τ h).1.trans hθ) (not_le.2 h0)
    have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      linarith
    rw [e1, e2, measure_empty]
  rcases le_or_gt a 1 with h1 | h1
  · have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, h1⟩
    have e1 : (M.post τ).measure (M.F τ ⁻¹' Set.Iic a) =
        (M.post τ).measure (Set.Iic (M.quant τ a)) := by
      refine measure_congr ?_
      filter_upwards [hs] with θ hθ
      refine propext ?_
      change M.F τ θ ≤ a ↔ θ ≤ M.quant τ a
      rw [← not_lt, ← not_lt, not_iff_not]
      exact (M.quant_lt_iff τ ha hθ).symm
    have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h2, h3, -⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h2, h3⟩
        exact ⟨h3, h2, h3.trans h1⟩
    have e3 := (M.post τ).measureReal_Iic (M.quant_mem τ a)
    rw [M.post_cdf, M.F_quant τ ha] at e3
    rw [e1, e2, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact congrArg ENNReal.ofReal e3
  · have e1 : (M.post τ).measure (M.F τ ⁻¹' Set.Iic a) = 1 := by
      rw [← (M.post τ).isProbabilityMeasure.measure_univ]
      refine measure_congr ?_
      filter_upwards [hs] with θ hθ
      exact propext ⟨fun _ => trivial, fun _ => (M.F_mem τ hθ).2.trans h1.le⟩
    have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
      Set.inter_eq_right.2 fun x hx => hx.2.trans h1.le
    rw [e1, e2, Real.volume_Icc]
    norm_num

/-- The ex post type `F⁻¹(γ|τ)` has the conditional distribution `F(·|τ)`. -/
theorem map_quant (τ : ℝ) : unitLaw.map (M.quant τ) = (M.post τ).measure := by
  rw [← M.map_F τ, Measure.map_map (M.measurable_quant_right τ) (M.continuous_F τ).measurable]
  have e : (M.quant τ ∘ M.F τ) =ᵐ[(M.post τ).measure] id := by
    filter_upwards [mem_ae_iff.2 (M.post τ).measure_compl_Icc] with θ hθ
    exact M.quant_F τ hθ
  rw [Measure.map_congr e, Measure.map_id]

/-- **Change of variables** `γ = F(θ|τ)` (Börgers, p. 220). -/
theorem integral_quant (τ : ℝ) {h : ℝ → ℝ} (hh : AEStronglyMeasurable h (M.post τ).measure) :
    ∫ γ, h (M.quant τ γ) ∂unitLaw = ∫ θ in M.lo..M.hi, h θ * M.dens τ θ := by
  have e := (M.post τ).integral_eq h
  rw [← M.map_quant τ, integral_map (M.measurable_quant_right τ).aemeasurable
    (by rwa [M.map_quant])] at e
  exact e

theorem ae_quant {τ : ℝ} {p : ℝ → Prop} (h : ∀ᵐ θ ∂(M.post τ).measure, p θ) :
    ∀ᵐ γ ∂unitLaw, p (M.quant τ γ) := by
  rw [← M.map_quant τ] at h
  exact ae_of_ae_map (M.measurable_quant_right τ).aemeasurable h

/-- A property that holds almost everywhere on `[lo, hi]` holds with probability one given `τ`. -/
theorem ae_post {τ : ℝ} {p : ℝ → Prop} (h : ∀ᵐ θ, θ ∈ Set.Ioo M.lo M.hi → p θ) :
    ∀ᵐ θ ∂(M.post τ).measure, θ ∈ Set.Ioo M.lo M.hi ∧ p θ := by
  have hac : (M.post τ).measure ≪ volume := withDensity_absolutelyContinuous _ _
  have h1 : ∀ x : ℝ, ∀ᵐ θ : ℝ, θ ≠ x := fun x => by simp [ae_iff]
  filter_upwards [hac.ae_le h, hac.ae_le (h1 M.lo), hac.ae_le (h1 M.hi),
    mem_ae_iff.2 (M.post τ).measure_compl_Icc] with θ h2 h3 h4 h5
  have : θ ∈ Set.Ioo M.lo M.hi := ⟨lt_of_le_of_ne h5.1 (Ne.symm h3), lt_of_le_of_ne h5.2 h4⟩
  exact ⟨this, h2 this⟩

/-- The pair `(τ, F⁻¹(γ|τ))` has the joint distribution of the two types. -/
theorem map_toTypes : (M.ante.measure.prod unitLaw).map M.toTypes = M.law := by
  have := isProbabilityMeasure_unitLaw
  have := M.ante.isProbabilityMeasure
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply M.measurable_toTypes hA, Measure.prod_apply (M.measurable_toTypes hA)]
  have e1 : ∀ τ, unitLaw (Prod.mk τ ⁻¹' (M.toTypes ⁻¹' A)) =
      (M.post τ).measure (Prod.mk τ ⁻¹' A) := fun τ => by
    rw [← M.map_quant τ, Measure.map_apply (M.measurable_quant_right τ)
      (measurable_prodMk_left hA)]
    rfl
  have hd := M.measurable_density.real_toNNReal.coe_nnreal_ennreal
  have hda := M.ante.measurable_dens.real_toNNReal.coe_nnreal_ennreal
  have hpm : Measurable fun τ => (M.post τ).measure (Prod.mk τ ⁻¹' A) := by
    simp only [← e1]
    exact measurable_measure_prodMk_left (M.measurable_toTypes hA)
  simp only [e1]
  rw [law, withDensity_apply _ hA, ← lintegral_indicator hA, rect,
    lintegral_prod _ (hd.indicator hA).aemeasurable, MWG.MechanismDesign.TypeDensity.measure,
    lintegral_withDensity_eq_lintegral_mul _ hda hpm]
  have e2 : ∀ τ, ∫⁻ θ in M.postSet, A.indicator (fun z : ℝ × ℝ =>
      ((M.dens z.1 z.2 * M.ante.dens z.1).toNNReal : ENNReal)) (τ, θ) =
        ((M.ante.dens τ).toNNReal : ENNReal) * (M.post τ).measure (Prod.mk τ ⁻¹' A) := fun τ => by
    have hs := measurable_prodMk_left (x := τ) hA
    have hdt := (M.post τ).measurable_dens.real_toNNReal.coe_nnreal_ennreal
    rw [MWG.MechanismDesign.TypeDensity.measure, withDensity_apply _ hs,
      ← lintegral_const_mul _ hdt, ← lintegral_indicator hs, ← lintegral_indicator
        measurableSet_Icc]
    refine lintegral_congr fun θ => ?_
    by_cases h1 : θ ∈ M.postSet
    · rw [Set.indicator_of_mem h1]
      by_cases h2 : (τ, θ) ∈ A
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (show θ ∈ Prod.mk τ ⁻¹' A from h2)]
        change ((M.dens τ θ * M.ante.dens τ).toNNReal : ENNReal) =
          ((M.ante.dens τ).toNNReal : ENNReal) * ((M.dens τ θ).toNNReal : ENNReal)
        rw [mul_comm, Real.toNNReal_mul (M.ante.dens_nonneg τ), ENNReal.coe_mul]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (show θ ∉ Prod.mk τ ⁻¹' A from h2)]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : θ ∈ Prod.mk τ ⁻¹' A
      · rw [Set.indicator_of_mem h2]
        change 0 = ((M.ante.dens τ).toNNReal : ENNReal) * ((M.dens τ θ).toNNReal : ENNReal)
        rw [M.dens_eq_zero τ θ h1]
        simp
      · rw [Set.indicator_of_notMem h2]
  simp only [e2]
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun τ => ?_
  by_cases h1 : τ ∈ M.anteSet
  · rw [Set.indicator_of_mem h1]
    rfl
  · rw [Set.indicator_of_notMem h1]
    change ((M.ante.dens τ).toNNReal : ENNReal) * _ = 0
    rw [M.ante.dens_eq_zero τ h1]
    simp

theorem ae_toTypes {p : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂M.law, p z) :
    ∀ᵐ z ∂M.ante.measure.prod unitLaw, p (M.toTypes z) := by
  rw [← M.map_toTypes] at h
  exact ae_of_ae_map M.measurable_toTypes.aemeasurable h

theorem law_absolutelyContinuous : M.law ≪ M.rect := withDensity_absolutelyContinuous _ _

theorem aestronglyMeasurable_toTypes {f : ℝ × ℝ → ℝ} (h : AEStronglyMeasurable f M.rect) :
    AEStronglyMeasurable (fun z => f (M.toTypes z)) (M.ante.measure.prod unitLaw) := by
  refine AEStronglyMeasurable.comp_measurable ?_ M.measurable_toTypes
  rw [M.map_toTypes]
  exact h.mono_ac M.law_absolutelyContinuous

end SeqModel

variable (M : SeqModel) {C C' : ℝ}

/-- **The buyer's payoff type is a compound of `τ` and the signal `γ = F(θ|τ)`** (Börgers, p. 219):
`θ = F⁻¹(γ|τ)`, and the formulation with `(τ, γ)` is isomorphic to that with `(τ, θ)`: for every
`τ`, `θ ↦ F(θ|τ)` is a bijection from the ex post types to `[0, 1]` with the inverse `F⁻¹(·|τ)`. -/
theorem claim_11_2_type_from_signal (τ : ℝ) :
    Set.BijOn (M.F τ) M.postSet (Set.Icc 0 1) ∧
      Set.InvOn (M.quant τ) (M.F τ) M.postSet (Set.Icc 0 1) :=
  ⟨⟨fun _ hθ => M.F_mem τ hθ, (M.strictMonoOn_F τ).injOn,
    fun γ hγ => ⟨M.quant τ γ, M.quant_mem τ γ, M.F_quant τ hγ⟩⟩,
    fun _ hθ => M.quant_F τ hθ, fun _ hγ => M.F_quant τ hγ⟩

/-- **The signal is uniform on the unit interval for every `τ`** (Börgers, p. 219):
`Pr(γ < γ₀ | τ) = γ₀`. -/
theorem claim_11_2_signal_uniform (τ : ℝ) :
    (M.post τ).measure.map (M.F τ) = unitLaw ∧ ∀ γ₀ ∈ Set.Icc (0 : ℝ) 1,
      (M.post τ).measure.real {θ | M.F τ θ < γ₀} = γ₀ := by
  refine ⟨M.map_F τ, fun γ₀ h => ?_⟩
  have e : (M.post τ).measure {θ | M.F τ θ < γ₀} = unitLaw (Set.Iio γ₀) := by
    rw [← M.map_F τ, Measure.map_apply (M.continuous_F τ).measurable measurableSet_Iio]
    rfl
  have e2 : Set.Iio γ₀ ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 γ₀ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.le.trans h.2⟩⟩
  rw [measureReal_def, e, Measure.restrict_apply measurableSet_Iio, e2, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal h.1]

/-- **The signal `γ = F(θ|τ)` is stochastically independent of `τ`** (Börgers, p. 219). -/
theorem claim_11_2_signal_independent :
    M.law.map (fun z => (z.1, M.F z.1 z.2)) = M.ante.measure.prod unitLaw ∧
      ProbabilityTheory.IndepFun Prod.fst (fun z => M.F z.1 z.2) M.law := by
  have := isProbabilityMeasure_unitLaw
  have := M.ante.isProbabilityMeasure
  have := M.isProbabilityMeasure_law
  have hm : Measurable fun z : ℝ × ℝ => (z.1, M.F z.1 z.2) :=
    measurable_fst.prodMk M.measurable_F
  have e : M.law.map (fun z => (z.1, M.F z.1 z.2)) = M.ante.measure.prod unitLaw := by
    rw [← M.map_toTypes, Measure.map_map hm M.measurable_toTypes]
    have h : ((fun z : ℝ × ℝ => (z.1, M.F z.1 z.2)) ∘ M.toTypes) =ᵐ[M.ante.measure.prod unitLaw]
        id := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_unitLaw_mem] with z hz
      exact Prod.ext rfl (M.F_quant z.1 hz)
    rw [Measure.map_congr h, Measure.map_id]
  refine ⟨e, ?_⟩
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    M.measurable_F.aemeasurable, e]
  have e1 : M.law.map Prod.fst = M.ante.measure := by
    have := congrArg (Measure.map Prod.fst) e
    rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod, measure_univ, one_smul] at this
    exact this
  have e2 : M.law.map (fun z => M.F z.1 z.2) = unitLaw := by
    have := congrArg (Measure.map Prod.snd) e
    rw [Measure.map_map measurable_snd hm, Measure.map_snd_prod, measure_univ, one_smul] at this
    exact this
  rw [e1, e2]

/-! ### The derivative of the quantile function in the ex ante type -/

namespace SeqModel

/-- The density `f(θ|τ)` is Lipschitz in `τ` with the constant `C`, uniformly in the interior ex
post types. -/
def IsLipDens (M : SeqModel) (C : ℝ) : Prop := ∀ θ ∈ Set.Ioo M.lo M.hi, ∀ τ ∈ M.anteSet,
  ∀ τ' ∈ M.anteSet, |M.dens τ θ - M.dens τ' θ| ≤ C * |τ - τ'|

/-- The assumptions of p. 205 imply that `f(θ|τ)` is Lipschitz in `τ`. -/
theorem IsPrinted.isLipDens {M : SeqModel} (h : M.IsPrinted C) : M.IsLipDens C := by
  intro θ hθ τ hτ τ' hτ'
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => M.dens s θ) (C := C)
    (fun s hs => (h.dens_diff θ hθ' s hs).hasDerivWithinAt) (fun s hs => by
      rw [Real.norm_eq_abs]; exact h.dens_bound s hs θ hθ') (convex_Icc _ _) hτ' hτ
  simpa [Real.norm_eq_abs] using this

/-- `linModel a` has a density that is Lipschitz in `τ`, for every `a ∈ [0, 1]`. -/
theorem linModel_isLipDens {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).IsLipDens 1 := by
  intro θ hθ τ hτ τ' hτ'
  have hθ' : θ ∈ Set.Ioo (0 : ℝ) 1 := hθ
  rw [linModel_dens ha hτ (Set.Ioo_subset_Icc_self hθ') (Or.inr hθ'.1),
    linModel_dens ha hτ' (Set.Ioo_subset_Icc_self hθ') (Or.inr hθ'.1)]
  have e : 1 + a * τ * (2 * θ - 1) - (1 + a * τ' * (2 * θ - 1)) =
      a * (2 * θ - 1) * (τ - τ') := by ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [ha.1, ha.2, hθ'.1, hθ'.2, mul_nonneg ha.1 hθ'.1.le,
    mul_nonneg ha.1 (sub_nonneg.2 hθ'.2.le)]

variable {M : SeqModel}

/-- The quantile of an interior signal is continuous in the signal. -/
theorem continuousAt_quant (τ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo M.lo M.hi) :
    ContinuousAt (M.quant τ) (M.F τ θ) := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h01 : M.F τ θ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 := M.strictMonoOn_F τ M.lo_mem hθ' hθ.1
    have h2 := M.strictMonoOn_F τ hθ' M.hi_mem hθ.2
    rw [M.F_lo] at h1
    rw [M.F_hi] at h2
    exact ⟨h1, h2⟩
  rw [ContinuousAt, M.quant_F τ hθ', tendsto_order]
  constructor
  · intro a ha
    set b := max a ((M.lo + θ) / 2) with hb
    have hb1 : b < θ := max_lt ha (by linarith [hθ.1])
    have hb2 : b ∈ M.postSet :=
      ⟨le_trans (by linarith [hθ.1]) (le_max_right _ _), hb1.le.trans hθ'.2⟩
    filter_upwards [Ioo_mem_nhds h01.1 h01.2, lt_mem_nhds (M.strictMonoOn_F τ hb2 hθ' hb1)]
      with γ h1 h2
    exact (le_max_left _ _).trans_lt ((M.lt_quant_iff τ (Set.Ioo_subset_Icc_self h1) hb2).2 h2)
  · intro a ha
    set b := min a ((M.hi + θ) / 2) with hb
    have hb1 : θ < b := lt_min ha (by linarith [hθ.2])
    have hb2 : b ∈ M.postSet :=
      ⟨hθ'.1.trans hb1.le, le_trans (min_le_right _ _) (by linarith [hθ.2])⟩
    filter_upwards [Ioo_mem_nhds h01.1 h01.2, gt_mem_nhds (M.strictMonoOn_F τ hθ' hb2 hb1)]
      with γ h1 h2
    exact ((M.quant_lt_iff τ (Set.Ioo_subset_Icc_self h1) hb2).2 h2).trans_le (min_le_left _ _)

/-- The quantile of an interior signal is continuous in the ex ante type. -/
theorem IsSmooth.tendsto_quant (hM : M.IsSmooth C) {τ θ : ℝ} (hτ : τ ∈ M.anteSet)
    (hθ : θ ∈ Set.Ioo M.lo M.hi) :
    Tendsto (fun s => M.quant s (M.F τ θ)) (𝓝[M.anteSet] τ) (𝓝 θ) := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h01 := M.F_mem τ hθ'
  have hc : ∀ b ∈ M.postSet, Tendsto (fun s => M.F s b) (𝓝[M.anteSet] τ) (𝓝 (M.F τ b)) :=
    fun b hb => (hM.diff b hb).continuousOn τ hτ
  rw [tendsto_order]
  constructor
  · intro a ha
    set b := max a ((M.lo + θ) / 2) with hb
    have hb1 : b < θ := max_lt ha (by linarith [hθ.1])
    have hb2 : b ∈ M.postSet :=
      ⟨le_trans (by linarith [hθ.1]) (le_max_right _ _), hb1.le.trans hθ'.2⟩
    filter_upwards [(hc b hb2).eventually (gt_mem_nhds (M.strictMonoOn_F τ hb2 hθ' hb1))] with s h2
    exact (le_max_left _ _).trans_lt ((M.lt_quant_iff s h01 hb2).2 h2)
  · intro a ha
    set b := min a ((M.hi + θ) / 2) with hb
    have hb1 : θ < b := lt_min ha (by linarith [hθ.2])
    have hb2 : b ∈ M.postSet :=
      ⟨hθ'.1.trans hb1.le, le_trans (min_le_right _ _) (by linarith [hθ.2])⟩
    filter_upwards [(hc b hb2).eventually (lt_mem_nhds (M.strictMonoOn_F τ hθ' hb2 hb1))] with s h2
    exact ((M.quant_lt_iff s h01 hb2).2 h2).trans_le (min_le_left _ _)

/-- The derivative of `F⁻¹(γ|τ)` in `τ` at a point where `F(·|τ)` has the derivative `f(·|τ)`. -/
theorem IsSmooth.hasDerivWithinAt_quant (hM : M.IsSmooth C) (hl : M.IsLipDens C') {τ θ : ℝ}
    (hτ : τ ∈ M.anteSet) (hθ : θ ∈ Set.Ioo M.lo M.hi)
    (hd : HasDerivAt (M.F τ) (M.dens τ θ) θ) :
    HasDerivWithinAt (fun s => M.quant s (M.F τ θ)) (-M.dF τ θ / M.dens τ θ) M.anteSet τ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h01 := M.F_mem τ hθ'
  have hpos := M.dens_pos τ θ hθ'
  have hT := hM.tendsto_quant hτ hθ
  -- `k s = F(θ_s|τ)` with `θ_s = F⁻¹(γ|s)`
  have hk : HasDerivWithinAt (fun s => M.F τ (M.quant s (M.F τ θ))) (-M.dF τ θ) M.anteSet τ := by
    have h1 : HasDerivWithinAt (fun s => M.F τ θ + (M.F τ θ - M.F s θ)) (-M.dF τ θ)
        M.anteSet τ := by
      have := ((hM.hasDerivWithinAt hτ hθ').const_sub (M.F τ θ)).const_add (M.F τ θ)
      simpa using this
    have h2 : HasDerivWithinAt (fun s => M.F τ (M.quant s (M.F τ θ)) -
        (M.F τ θ + (M.F τ θ - M.F s θ))) 0 M.anteSet τ := by
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hC : 0 < |C'| + 1 := by positivity
      have h3 : ∀ᶠ s in 𝓝[M.anteSet] τ, |M.quant s (M.F τ θ) - θ| < ε / (|C'| + 1) := by
        have := (tendsto_iff_dist_tendsto_zero.1 hT).eventually (gt_mem_nhds (div_pos hε hC))
        simpa [Real.dist_eq] using this
      filter_upwards [h3, self_mem_nhdsWithin] with s hs hsm
      set x := M.quant s (M.F τ θ) with hx
      have hxm : x ∈ M.postSet := M.quant_mem _ _
      have hFx : M.F s x = M.F τ θ := M.F_quant s h01
      have e1 : ∀ r, M.F r x - M.F r θ = ∫ y in θ..x, M.dens r y := fun r =>
        intervalIntegral.integral_interval_sub_left (M.intervalIntegrable_dens r _ _)
          (M.intervalIntegrable_dens r _ _)
      have e2 : M.F τ x - (M.F τ θ + (M.F τ θ - M.F s θ)) =
          ∫ y in θ..x, (M.dens τ y - M.dens s y) := by
        rw [intervalIntegral.integral_sub (M.intervalIntegrable_dens τ _ _)
          (M.intervalIntegrable_dens s _ _), ← e1 τ, ← e1 s, hFx]
        ring
      have e3 : M.F τ (M.quant τ (M.F τ θ)) - (M.F τ θ + (M.F τ θ - M.F τ θ)) = 0 := by
        rw [M.F_quant τ h01]
        ring
      rw [e2, e3, sub_zero, smul_zero, sub_zero]
      have h4 : ‖∫ y in θ..x, (M.dens τ y - M.dens s y)‖ ≤ (|C'| * |τ - s|) * |x - θ| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        have h5 : ∀ᵐ y : ℝ, y ≠ M.hi := by simp [ae_iff]
        filter_upwards [h5] with y hy hyx
        have hy1 : y ∈ Set.Ioo M.lo M.hi := by
          rw [Set.uIoc] at hyx
          exact ⟨(le_min hθ'.1 hxm.1).trans_lt hyx.1,
            lt_of_le_of_ne (hyx.2.trans (max_le hθ'.2 hxm.2)) hy⟩
        rw [Real.norm_eq_abs]
        exact (hl y hy1 τ hτ s hsm).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
      refine h4.trans ?_
      rw [Real.norm_eq_abs, abs_sub_comm s τ]
      have h6 : |C'| * |x - θ| ≤ ε := by
        have := (lt_div_iff₀ hC).1 hs
        nlinarith [abs_nonneg (x - θ), abs_nonneg C']
      nlinarith [abs_nonneg (τ - s)]
    have h3 := h2.add h1
    refine (h3.congr_deriv (zero_add _)).congr (fun s _ => ?_) ?_
    · simp
    · simp
  have hq : HasDerivAt (M.quant τ) (M.dens τ θ)⁻¹ (M.F τ θ) := by
    refine HasDerivAt.of_local_left_inverse (continuousAt_quant τ hθ)
      (by rwa [M.quant_F τ hθ']) hpos.ne' ?_
    have h1 := M.strictMonoOn_F τ M.lo_mem hθ' hθ.1
    have h2 := M.strictMonoOn_F τ hθ' M.hi_mem hθ.2
    rw [M.F_lo] at h1
    rw [M.F_hi] at h2
    filter_upwards [Ioo_mem_nhds h1 h2] with γ hγ
    exact M.F_quant τ (Set.Ioo_subset_Icc_self hγ)
  have hq' : HasDerivAt (M.quant τ) (M.dens τ θ)⁻¹
      ((fun s => M.F τ (M.quant s (M.F τ θ))) τ) := by
    change HasDerivAt _ _ (M.F τ (M.quant τ (M.F τ θ)))
    rwa [M.F_quant τ h01]
  have h := hq'.comp_hasDerivWithinAt τ hk
  refine (h.congr_deriv (by rw [mul_comm]; rfl)).congr (fun s _ => ?_) ?_
  · exact (M.quant_F τ (M.quant_mem _ _)).symm
  · exact (M.quant_F τ (M.quant_mem _ _)).symm

/-- The derivative `∂F⁻¹(γ|τ)/∂τ` (one-sided at the lowest and the highest ex ante type). -/
noncomputable def dquant (M : SeqModel) (τ γ : ℝ) : ℝ :=
  derivWithin (fun s => M.quant s γ) M.anteSet τ

/-- `-(∂F(θ|τ)/∂τ)/f(θ|τ)` at `θ = F⁻¹(γ|τ)`. -/
noncomputable def qslope (M : SeqModel) (τ γ : ℝ) : ℝ :=
  -M.dF τ (M.quant τ γ) / M.dens τ (M.quant τ γ)

theorem ae_hasDerivAt_F (M : SeqModel) (τ : ℝ) :
    ∀ᵐ θ ∂(M.post τ).measure, θ ∈ Set.Ioo M.lo M.hi ∧ HasDerivAt (M.F τ) (M.dens τ θ) θ := by
  refine M.ae_post ?_
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (M.integrable_dens τ).locallyIntegrable] with θ h _
  exact h M.lo

/-- For almost every `γ` the quantile has the derivative `qslope` in `τ`. -/
theorem IsSmooth.ae_hasDerivWithinAt_quant (hM : M.IsSmooth C) (hl : M.IsLipDens C') {τ : ℝ}
    (hτ : τ ∈ M.anteSet) : ∀ᵐ γ ∂unitLaw,
      HasDerivWithinAt (fun s => M.quant s γ) (M.qslope τ γ) M.anteSet τ := by
  filter_upwards [M.ae_quant (M.ae_hasDerivAt_F τ), ae_unitLaw_mem] with γ h1 h2
  have := hM.hasDerivWithinAt_quant hl hτ h1.1 h1.2
  rwa [M.F_quant τ h2] at this

end SeqModel

variable {M}

/-- **The derivative of the quantile** (Börgers, pp. 220-221):
`∂F⁻¹(γ|τ)/∂τ = -(∂F(θ|τ)/∂τ)/f(θ|τ)` at `θ = F⁻¹(γ|τ)`. For every `τ` this holds for almost every
`γ`; if `f(·|τ)` is continuous it holds for every `γ ∈ (0, 1)`. -/
theorem claim_11_2_quantile_deriv (hM : M.IsSmooth C) (hl : M.IsLipDens C') {τ : ℝ}
    (hτ : τ ∈ M.anteSet) :
    (∀ᵐ γ ∂unitLaw, DifferentiableWithinAt ℝ (fun s => M.quant s γ) M.anteSet τ ∧
      M.dF τ (M.quant τ γ) / M.dens τ (M.quant τ γ) = -M.dquant τ γ) ∧
    (ContinuousOn (M.dens τ) (Set.Ioo M.lo M.hi) → ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (fun s => M.quant s γ) M.anteSet τ ∧
        M.dF τ (M.quant τ γ) / M.dens τ (M.quant τ γ) = -M.dquant τ γ) := by
  have key : ∀ γ, HasDerivWithinAt (fun s => M.quant s γ) (M.qslope τ γ) M.anteSet τ →
      DifferentiableWithinAt ℝ (fun s => M.quant s γ) M.anteSet τ ∧
        M.dF τ (M.quant τ γ) / M.dens τ (M.quant τ γ) = -M.dquant τ γ := fun γ h => by
    refine ⟨h.differentiableWithinAt, ?_⟩
    rw [SeqModel.dquant, h.derivWithin (M.uniqueDiffOn_anteSet τ hτ), SeqModel.qslope]
    ring
  refine ⟨?_, fun hc γ hγ => key γ ?_⟩
  · filter_upwards [hM.ae_hasDerivWithinAt_quant hl hτ] with γ h
    exact key γ h
  · have hγ' := Set.Ioo_subset_Icc_self hγ
    have hθ : M.quant τ γ ∈ Set.Ioo M.lo M.hi := by
      constructor
      · rw [M.lt_quant_iff τ hγ' M.lo_mem, M.F_lo]
        exact hγ.1
      · rw [M.quant_lt_iff τ hγ' M.hi_mem, M.F_hi]
        exact hγ.2
    have hd : HasDerivAt (M.F τ) (M.dens τ (M.quant τ γ)) (M.quant τ γ) :=
      intervalIntegral.integral_hasDerivAt_right (M.intervalIntegrable_dens τ _ _)
        ((M.post τ).measurable_dens.stronglyMeasurable.stronglyMeasurableAtFilter)
        (hc.continuousAt (Ioo_mem_nhds hθ.1 hθ.2))
    have := hM.hasDerivWithinAt_quant hl hτ hθ hd
    rwa [M.F_quant τ hγ'] at this

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The sequential screening model in terms of the additional signal

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (pp. 219-221).

* `SeqModel.signal`: the model of Section 11.2.1 with the signal `γ = F(θ|τ)` in place of `θ`,
  as a `SignalModel`; `SeqModel.signal_isSmooth`: it has the smoothness needed there. The difference
  quotients of `F⁻¹(γ|τ)` in `τ` converge in mean (`tendsto_integral_abs_sub`), so no
  bound for the derivative `∂F⁻¹(γ|τ)/∂τ` is needed. The book differentiates under the integral
  without comment.
* `SeqMechanism.toSignal`, `SeqMechanism.ofSignal`: direct mechanisms `(q̃, t̃)` in terms of
  `(τ, γ)` and direct mechanisms `(q, t)` in terms of `(τ, θ)`.
* `claim_11_2_isomorphic`: the two formulations have the same incentive compatible mechanisms, if
  the signal is private.
* `claim_11_2_equation_11_16`: (11.13)-(11.16), the seller's objective after the change of
  variables; `claim_11_2_equation_11_17`: the formula for `ψ̃`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Filter Topology

/-- Convergence in mean of nonnegative functions that converge almost everywhere and whose
integrals converge (Scheffé). -/
theorem tendsto_integral_abs_sub {l : Filter ℝ} [l.IsCountablyGenerated] {μ : Measure ℝ}
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ᶠ s in l, Integrable (f s) μ)
    (h0 : ∀ᶠ s in l, ∀ᵐ x ∂μ, 0 ≤ f s x) (hg : Integrable g μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun s => f s x) l (𝓝 (g x)))
    (hint : Tendsto (fun s => ∫ x, f s x ∂μ) l (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun s => ∫ x, |f s x - g x| ∂μ) l (𝓝 0) := by
  have h1 : Tendsto (fun s => ∫ x, max (g x - f s x) 0 ∂μ) l (𝓝 (∫ x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|) ?_ ?_ hg.abs ?_
    · filter_upwards [hf] with s hs
      exact (hg.sub hs).pos_part.aestronglyMeasurable
    · filter_upwards [h0] with s hs
      filter_upwards [hs] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (g x)]) (abs_nonneg _)
    · filter_upwards [hlim] with x hx
      have := (hx.const_sub (g x)).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using this
  have h2 := (h1.const_mul 2).add (hint.sub_const (∫ x, g x ∂μ))
  rw [integral_zero, mul_zero, sub_self, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hf] with s hs
  have i1 : Integrable (fun x => 2 * max (g x - f s x) 0) μ :=
    (hg.sub hs).pos_part.const_mul 2
  have i2 : Integrable (fun x => f s x - g x) μ := hs.sub hg
  rw [← integral_const_mul, ← integral_sub hs hg, ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change 2 * max (g x - f s x) 0 + (f s x - g x) = |f s x - g x|
  rcases le_total (g x) (f s x) with h | h
  · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring

namespace SeqModel

/-- **The model in terms of `(τ, γ)`** (Börgers, pp. 219-221): the additional signal `γ` is uniform
on `[0, 1]` and the valuation is `F⁻¹(γ|τ)`. -/
noncomputable def signal (M : SeqModel) : SignalModel where
  ante := M.ante
  noise := unitLaw
  prob := isProbabilityMeasure_unitLaw
  supp := Set.Icc 0 1
  supp_ae := ae_unitLaw_mem
  val := M.quant
  slope := M.qslope

variable {M : SeqModel} {C C' : ℝ}

theorem isRule_one : M.IsRule fun _ => 1 := ⟨monotoneOn_const, fun _ _ => by simp⟩

theorem post_absolutelyContinuous (M : SeqModel) (τ : ℝ) :
    (M.post τ).measure ≪ volume.restrict M.postSet := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.restrict_apply hs] at h0
  refine measure_mono_null (fun x hx => ?_) (measure_union_null
    ((withDensity_absolutelyContinuous volume _ :
      (M.post τ).measure ≪ volume) h0) (M.post τ).measure_compl_Icc)
  by_cases h : x ∈ M.postSet
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h

/-- By first-order stochastic dominance the quantiles are increasing in `τ`. -/
theorem IsSmooth.quant_mono (hM : M.IsSmooth C) (γ : ℝ) :
    MonotoneOn (fun τ => M.quant τ γ) M.anteSet := by
  intro τ hτ τ' hτ' h
  have h1 := M.quant_mem τ' γ
  exact (M.quant_le_iff τ γ h1).2 ((M.quant_isLeast τ' γ).1.2.trans
    (hM.antitoneOn_F h1 hτ hτ' h))

theorem integrable_quant (M : SeqModel) (τ : ℝ) : Integrable (M.quant τ) unitLaw := by
  have := isProbabilityMeasure_unitLaw
  refine Integrable.of_bound (M.measurable_quant_right τ).aestronglyMeasurable
    (|M.lo| + |M.hi|) (Eventually.of_forall fun γ => ?_)
  have h := M.quant_mem τ γ
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le M.lo, abs_nonneg M.hi, h.1]
  · linarith [le_abs_self M.hi, abs_nonneg M.lo, h.2]

/-- The expected valuation of the ex ante type `τ`. -/
theorem integral_quant_eq (M : SeqModel) (τ : ℝ) :
    ∫ γ, M.quant τ γ ∂unitLaw = M.lo + M.surplus (fun _ => 1) τ := by
  rw [M.integral_quant τ (h := fun θ => θ) measurable_id.aestronglyMeasurable,
    surplus_eq isRule_one]
  have e : ∀ θ, (∫ _x in M.lo..θ, (1 : ℝ)) * M.dens τ θ = θ * M.dens τ θ - M.lo * M.dens τ θ :=
    fun θ => by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  simp only [e]
  have i1 : IntervalIntegrable (fun θ => θ * M.dens τ θ) volume M.lo M.hi :=
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul continuousOn_id
  rw [intervalIntegral.integral_sub i1
    ((M.intervalIntegrable_dens τ _ _).const_mul _), intervalIntegral.integral_const_mul,
    M.integral_dens]
  ring

theorem qslope_nonneg (hM : M.IsSmooth C) {τ : ℝ} (hτ : τ ∈ M.anteSet) (γ : ℝ) :
    0 ≤ M.qslope τ γ :=
  div_nonneg (neg_nonneg.2 (hM.dF_nonpos hτ (M.quant_mem τ γ))) (M.dens_nonneg _ _)

theorem IsSmooth.aestronglyMeasurable_ratio (hM : M.IsSmooth C) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    AEStronglyMeasurable (fun θ => -M.dF τ θ / M.dens τ θ) (M.post τ).measure := by
  have h1 := ((hM.aestronglyMeasurable_dF_right hτ).neg.aemeasurable.div
    ((M.post τ).measurable_dens.aemeasurable)).aestronglyMeasurable
  exact h1.mono_ac (M.post_absolutelyContinuous τ)

/-- The slope of `θ = F⁻¹(γ|τ)` in `τ` is integrable in `γ`, and its average is the right side of
the envelope formula of Proposition 11.4 for the allocation `1`. -/
theorem IsSmooth.integral_qslope (hM : M.IsSmooth C) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    Integrable (M.qslope τ) unitLaw ∧
      ∫ γ, M.qslope τ γ ∂unitLaw = M.marg (fun _ => 1) τ := by
  have hm := hM.aestronglyMeasurable_ratio hτ
  have hne : ∀ θ ∈ Set.uIcc M.lo M.hi, -M.dF τ θ / M.dens τ θ * M.dens τ θ = -M.dF τ θ :=
    fun θ hθ => by
      rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
      exact div_mul_cancel₀ _ (M.dens_pos τ θ hθ).ne'
  constructor
  · have h1 : Integrable (fun θ => -M.dF τ θ / M.dens τ θ) (M.post τ).measure := by
      rw [SignalModel.integrable_ante_iff]
      exact (hM.intervalIntegrable_dF hτ).neg.congr fun θ hθ =>
        (hne θ (Set.uIoc_subset_uIcc hθ)).symm
    rw [← M.map_quant τ] at h1
    exact h1.comp_measurable (M.measurable_quant_right τ)
  · refine (M.integral_quant τ hm).trans ?_
    rw [intervalIntegral.integral_congr hne, marg, ← intervalIntegral.integral_neg]
    simp only [one_mul]

/-- **The model in terms of `(τ, γ)` is smooth in the ex ante type.** -/
theorem signal_isSmooth (hM : M.IsSmooth C) (hl : M.IsLipDens C') :
    M.signal.IsSmooth (C * (M.hi - M.lo)) where
  int_val := fun τ _ => M.integrable_quant τ
  lip := by
    have key : ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, τ' ≤ τ →
        ∫ γ, |M.quant τ γ - M.quant τ' γ| ∂unitLaw ≤ C * (M.hi - M.lo) * |τ - τ'| := by
      intro τ hτ τ' hτ' h
      have e : ∀ γ, |M.quant τ γ - M.quant τ' γ| = M.quant τ γ - M.quant τ' γ := fun γ =>
        abs_of_nonneg (sub_nonneg.2 (hM.quant_mono γ hτ' hτ h))
      simp only [e]
      rw [integral_sub (M.integrable_quant τ) (M.integrable_quant τ'), M.integral_quant_eq,
        M.integral_quant_eq]
      have := (le_abs_self _).trans (hM.abs_surplus_sub_le isRule_one hτ hτ')
      linarith
    intro τ hτ τ' hτ'
    rcases le_total τ' τ with h | h
    · exact key τ hτ τ' hτ' h
    · have := key τ' hτ' τ hτ h
      change ∫ γ, |M.quant τ γ - M.quant τ' γ| ∂unitLaw ≤ _
      simpa only [abs_sub_comm] using this
  int_slope := fun τ hτ => (hM.integral_qslope hτ).1
  bound_slope := fun τ hτ => by
    have e : ∀ γ, |M.qslope τ γ| = M.qslope τ γ := fun γ => abs_of_nonneg (qslope_nonneg hM hτ γ)
    change ∫ γ, |M.qslope τ γ| ∂unitLaw ≤ _
    simp only [e]
    rw [(hM.integral_qslope hτ).2]
    exact (le_abs_self _).trans (hM.abs_marg_le isRule_one hτ)
  deriv := by
    intro τ hτ p hp hp1
    have hτ' := Set.Ioo_subset_Icc_self hτ
    change HasDerivAt (fun s => ∫ γ, M.quant s γ * p γ ∂unitLaw)
      (∫ γ, M.qslope τ γ * p γ ∂unitLaw) τ
    have hsub : ∀ᶠ s in 𝓝[≠] τ, s ∈ M.anteSet :=
      eventually_nhdsWithin_of_eventually_nhds (Icc_mem_nhds hτ.1 hτ.2)
    have hint : ∀ s, Integrable (fun γ => (s - τ)⁻¹ * (M.quant s γ - M.quant τ γ)) unitLaw :=
      fun s => ((M.integrable_quant s).sub (M.integrable_quant τ)).const_mul _
    have hL1 : Tendsto (fun s => ∫ γ, |(s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ|
        ∂unitLaw) (𝓝[≠] τ) (𝓝 0) := by
      refine tendsto_integral_abs_sub (Eventually.of_forall hint) ?_
        (hM.integral_qslope hτ').1 ?_ ?_
      · filter_upwards [hsub] with s hs
        refine Eventually.of_forall fun γ => ?_
        rcases le_total τ s with h | h
        · exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 h))
            (sub_nonneg.2 (hM.quant_mono γ hτ' hs h))
        · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 h))
            (sub_nonpos.2 (hM.quant_mono γ hs hτ' h))
      · filter_upwards [hM.ae_hasDerivWithinAt_quant hl hτ'] with γ hγ
        have := hasDerivAt_iff_tendsto_slope.1 (hγ.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
        exact this
      · have h1 := hasDerivAt_iff_tendsto_slope.1 (hM.hasDerivAt_surplus isRule_one hτ)
        rw [(hM.integral_qslope hτ').2]
        refine h1.congr fun s => ?_
        rw [integral_const_mul, integral_sub (M.integrable_quant s) (M.integrable_quant τ),
          M.integral_quant_eq, M.integral_quant_eq, slope_def_field]
        ring
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hL1
    have j : ∀ f : ℝ → ℝ, Integrable f unitLaw → Integrable (fun γ => f γ * p γ) unitLaw :=
      fun f hf => hf.mul_bdd (c := 1) hp hp1
    have e : slope (fun s => ∫ γ, M.quant s γ * p γ ∂unitLaw) τ s -
        ∫ γ, M.qslope τ γ * p γ ∂unitLaw =
          ∫ γ, ((s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ) * p γ ∂unitLaw := by
      have e1 : ∀ γ, ((s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ) * p γ =
          (s - τ)⁻¹ * (M.quant s γ * p γ - M.quant τ γ * p γ) - M.qslope τ γ * p γ :=
        fun γ => by ring
      simp only [e1]
      have i1 : Integrable (fun γ => (s - τ)⁻¹ * (M.quant s γ * p γ - M.quant τ γ * p γ))
          unitLaw := ((j _ (M.integrable_quant s)).sub (j _ (M.integrable_quant τ))).const_mul _
      rw [integral_sub i1 (j _ (hM.integral_qslope hτ').1),
        integral_const_mul, integral_sub (j _ (M.integrable_quant s))
          (j _ (M.integrable_quant τ)), slope_def_field]
      ring
    rw [e]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae ((j _ ((hint s).sub (hM.integral_qslope hτ').1)).norm)
      ((hint s).sub (hM.integral_qslope hτ').1).abs ?_
    filter_upwards [hp1] with γ hγ
    change ‖((s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ) * p γ‖ ≤
      |(s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ|
    rw [norm_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hγ
  meas_val := M.measurable_quant.aestronglyMeasurable
  meas_slope := M.aestronglyMeasurable_toTypes (f := fun z => -M.dF z.1 z.2 / M.dens z.1 z.2)
    ((hM.aestronglyMeasurable_dF.neg.aemeasurable.div
      M.measurable_dens.aemeasurable).aestronglyMeasurable)

/-- **Equation (11.15)** (Börgers, p. 220): `ψ̃(τ, γ) = ψ(τ, F⁻¹(γ|τ))`. -/
theorem signal_virt (M : SeqModel) (τ γ : ℝ) :
    M.signal.virt τ γ = M.virt τ (M.quant τ γ) := by
  change M.quant τ γ - (1 - M.ante.cdf τ) / M.ante.dens τ * M.qslope τ γ = _
  rw [qslope, virt]
  ring

/-- Expectations for the joint distribution as integrals with the density. -/
theorem integral_law_rect (M : SeqModel) (h : ℝ × ℝ → ℝ) :
    ∫ z, h z ∂M.law = ∫ z, h z * (M.dens z.1 z.2 * M.ante.dens z.1) ∂M.rect := by
  rw [law, integral_withDensity_eq_integral_smul M.measurable_density.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (M.dens z.1 z.2 * M.ante.dens z.1).toNNReal • h z = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (mul_nonneg (M.dens_nonneg _ _)
    (M.ante.dens_nonneg _)), smul_eq_mul, mul_comm]

theorem rect_absolutelyContinuous (M : SeqModel) : M.rect ≪ M.law :=
  Measure.AbsolutelyContinuous.mk fun s _ h0 => by
    have h1 : ∀ᵐ z ∂M.law, z ∉ s := measure_eq_zero_iff_ae_notMem.1 h0
    exact measure_eq_zero_iff_ae_notMem.2 (M.ae_law_iff.1 h1)

/-- The change of variables `γ = F(θ|τ)` for the joint distribution. -/
theorem integral_toTypes (M : SeqModel) {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h M.rect) :
    ∫ z, h (M.toTypes z) ∂M.signal.law = ∫ z, h z ∂M.law := by
  rw [← M.map_toTypes, integral_map M.measurable_toTypes.aemeasurable
    (by rw [M.map_toTypes]; exact hh.mono_ac M.law_absolutelyContinuous)]
  rfl

theorem IsSmooth.aestronglyMeasurable_virt (hM : M.IsSmooth C) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => M.virt z.1 z.2) M.rect := by
  have h1 : Measurable fun z : ℝ × ℝ => (1 - M.ante.cdf z.1) / M.ante.dens z.1 :=
    ((M.continuous_ante_cdf.measurable.const_sub 1).div M.ante.measurable_dens).comp
      measurable_fst
  exact (measurable_snd.aemeasurable.add (h1.aemeasurable.mul
    (hM.aestronglyMeasurable_dF.aemeasurable.div
      M.measurable_dens.aemeasurable))).aestronglyMeasurable

/-- The upper bounds for the profit with a private and with a public signal are the same. -/
theorem IsSmooth.signal_maxProfit (hM : M.IsSmooth C) (c : ℝ) :
    M.signal.maxProfit c = M.maxProfit c := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => max (M.virt z.1 z.2 - c) 0) M.rect :=
    ((hM.aestronglyMeasurable_virt.aemeasurable.sub_const c).max
      aemeasurable_const).aestronglyMeasurable
  rw [maxProfit, ← M.integral_law_rect (h := fun z => max (M.virt z.1 z.2 - c) 0),
    ← M.integral_toTypes hm, SignalModel.maxProfit]
  simp only [M.signal_virt]
  rfl

end SeqModel

/-! ### Mechanisms in terms of the signal -/

/-- The mechanism `q̃(τ, γ) = q(τ, F⁻¹(γ|τ))`, `t̃(τ, γ) = t(τ, F⁻¹(γ|τ))` (Börgers, p. 220). -/
noncomputable def SeqMechanism.toSignal (K : SeqMechanism) (M : SeqModel) : SeqMechanism where
  q τ γ := K.q τ (M.quant τ γ)
  t τ γ := K.t τ (M.quant τ γ)

/-- The mechanism `q(τ, θ) = q̃(τ, F(θ|τ))`, `t(τ, θ) = t̃(τ, F(θ|τ))` (Börgers, p. 223). -/
noncomputable def SeqMechanism.ofSignal (L : SeqMechanism) (M : SeqModel) : SeqMechanism where
  q τ θ := L.q τ (M.F τ θ)
  t τ θ := L.t τ (M.F τ θ)

/-- **Incentive compatibility if the buyer reports `τ` and the private signal `γ`** (Börgers,
p. 219): Definition 11.2 for the types `(τ, γ)` with the valuation `F⁻¹(γ|τ)`. After a report `τ'`
the buyer can use any reporting function `r` for the signal. -/
def SeqMechanism.IsICSignal (L : SeqMechanism) (M : SeqModel) : Prop :=
  (∀ τ ∈ M.anteSet, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
    M.quant τ γ * L.q τ γ' - L.t τ γ' ≤ M.quant τ γ * L.q τ γ - L.t τ γ) ∧
  ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, ∀ r : ℝ → ℝ,
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, r γ ∈ Set.Icc (0 : ℝ) 1) →
    Integrable (fun γ => M.quant τ γ * L.q τ' (r γ) - L.t τ' (r γ)) unitLaw →
    ∫ γ, (M.quant τ γ * L.q τ' (r γ) - L.t τ' (r γ)) ∂unitLaw ≤ M.signal.U L τ

variable {K L : SeqMechanism} {M : SeqModel} {C C' : ℝ}

theorem SeqMechanism.IsICPost.integrable_u_quant (h : K.IsICPost M) {τ' : ℝ}
    (hτ' : τ' ∈ M.anteSet) (τ : ℝ) :
    Integrable (fun γ => K.u τ' (M.quant τ γ)) unitLaw ∧
      ∫ γ, K.u τ' (M.quant τ γ) ∂unitLaw = K.Uhat M τ' τ := by
  have h1 : Integrable (K.u τ') (M.post τ).measure := by
    rw [SignalModel.integrable_ante_iff]
    exact h.intervalIntegrable_u hτ' τ
  refine ⟨?_, M.integral_quant τ h1.aestronglyMeasurable⟩
  rw [← M.map_quant τ] at h1
  exact h1.comp_measurable (M.measurable_quant_right τ)

/-- **The formulations with `(τ, θ)` and with `(τ, γ)` are isomorphic** (Börgers, p. 219): a direct
mechanism is incentive compatible with a private signal `γ` iff the corresponding mechanism for
`(τ, θ)` is incentive compatible, and then the expected utilities are the same. -/
theorem claim_11_2_isomorphic : (L.IsICSignal M ↔ (L.ofSignal M).IsIC M) ∧
    ((L.ofSignal M).IsICPost M → ∀ τ ∈ M.anteSet, (L.ofSignal M).U M τ = M.signal.U L τ) ∧
    (∀ τ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ((L.ofSignal M).toSignal M).q τ γ = L.q τ γ ∧
      ((L.ofSignal M).toSignal M).t τ γ = L.t τ γ) ∧
    ((K.toSignal M).ofSignal M).Agree K M := by
  have hu : ∀ τ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, (L.ofSignal M).u τ (M.quant τ γ) =
      M.quant τ γ * L.q τ γ - L.t τ γ := fun τ γ hγ => by
    simp only [SeqMechanism.u, SeqMechanism.ofSignal, M.F_quant τ hγ]
  have hpost : (∀ τ ∈ M.anteSet, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
      M.quant τ γ * L.q τ γ' - L.t τ γ' ≤ M.quant τ γ * L.q τ γ - L.t τ γ) ↔
      (L.ofSignal M).IsICPost M := by
    constructor
    · intro h τ hτ θ hθ θ' hθ'
      have := h τ hτ _ (M.F_mem τ hθ) _ (M.F_mem τ hθ')
      rwa [M.quant_F τ hθ] at this
    · intro h τ hτ γ hγ γ' hγ'
      have := h τ hτ _ (M.quant_mem τ γ) _ (M.quant_mem τ γ')
      rw [hu τ γ hγ] at this
      simpa only [SeqMechanism.ofSignal, M.F_quant τ hγ'] using this
  have hU : (L.ofSignal M).IsICPost M → ∀ τ ∈ M.anteSet,
      (L.ofSignal M).U M τ = M.signal.U L τ := fun h τ hτ => by
    rw [SeqMechanism.U, ← (h.integrable_u_quant hτ τ).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_unitLaw_mem] with γ hγ
    exact hu τ γ hγ
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hU, fun τ γ hγ => ?_, fun τ _ θ hθ => ?_⟩
  · have hp := hpost.1 h.1
    refine proposition_11_2.2 ⟨hp, fun τ hτ τ' hτ' => ?_⟩
    obtain ⟨i1, e1⟩ := hp.integrable_u_quant hτ' τ
    have := h.2 τ hτ τ' hτ' (fun γ => M.F τ' (M.quant τ γ))
      (fun γ _ => M.F_mem τ' (M.quant_mem τ γ)) i1
    rw [hU hp τ hτ, ← e1]
    exact this
  · refine ⟨hpost.2 h.1, fun τ hτ τ' hτ' r hr hi => ?_⟩
    obtain ⟨i1, e1⟩ := h.1.integrable_u_quant hτ' τ
    refine le_trans ?_ ((e1.trans_le ((proposition_11_2.1 h).2 τ hτ τ' hτ')).trans
      (hU h.1 τ hτ).le)
    refine integral_mono_ae hi i1 ?_
    filter_upwards [ae_unitLaw_mem] with γ hγ
    have := h.1 τ' hτ' _ (M.quant_mem τ γ) _ (M.quant_mem τ' (r γ))
    simpa only [SeqMechanism.ofSignal, M.F_quant τ' (hr γ hγ)] using this
  · simp only [SeqMechanism.toSignal, SeqMechanism.ofSignal, M.F_quant τ hγ, and_self]
  · simp only [SeqMechanism.toSignal, SeqMechanism.ofSignal, M.quant_F τ hθ, and_self]

/-- Allocation rules for the types `(τ, θ)`: measurable, with probabilities as values. -/
def IsAllocRule (M : SeqModel) (q : ℝ → ℝ → ℝ) : Prop :=
  (∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1) ∧
    AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) M.rect

/-- Allocation rules for the types `(τ, γ)`: measurable, with probabilities as values. -/
def IsSignalRule (M : SeqModel) (q : ℝ → ℝ → ℝ) : Prop :=
  (∀ τ ∈ M.anteSet, ∀ γ ∈ Set.Icc (0 : ℝ) 1, q τ γ ∈ Set.Icc (0 : ℝ) 1) ∧
    AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) M.signal.law

/-- The objective (11.13) (Börgers, p. 220): `∫∫ ψ(τ, θ) q(τ, θ) f(θ|τ) g(τ) dθ dτ`. -/
noncomputable def objective (M : SeqModel) (q : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z, M.virt z.1 z.2 * q z.1 z.2 ∂M.law

/-- The objective (11.16) (Börgers, p. 220): `∫∫ ψ̃(τ, γ) q̃(τ, γ) g(τ) dγ dτ`. -/
noncomputable def signalObjective (M : SeqModel) (q : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z, M.signal.virt z.1 z.2 * q z.1 z.2 ∂M.signal.law

/-- **Equations (11.13)-(11.16)** (Börgers, p. 220). The change of variables turns (11.13) for `q`
into (11.16) for `q̃(τ, γ) = q(τ, F⁻¹(γ|τ))`, and `q` maximises (11.13) among all allocation rules
iff `q̃` maximises (11.16). -/
theorem claim_11_2_equation_11_16 (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ} (hq : IsAllocRule M q) :
    signalObjective M (fun τ γ => q τ (M.quant τ γ)) = objective M q ∧
    ((∀ q', IsAllocRule M q' → objective M q' ≤ objective M q) ↔
      ∀ q', IsSignalRule M q' →
        signalObjective M q' ≤ signalObjective M fun τ γ => q τ (M.quant τ γ)) := by
  have key : ∀ q', IsAllocRule M q' →
      signalObjective M (fun τ γ => q' τ (M.quant τ γ)) = objective M q' := fun q' h => by
    have := M.integral_toTypes (h := fun z => M.virt z.1 z.2 * q' z.1 z.2)
      (hM.aestronglyMeasurable_virt.mul h.2)
    rw [objective, ← this, signalObjective]
    simp only [M.signal_virt]
    rfl
  have hto : ∀ q', IsAllocRule M q' → IsSignalRule M fun τ γ => q' τ (M.quant τ γ) :=
    fun q' h => ⟨fun τ hτ γ _ => h.1 τ hτ _ (M.quant_mem τ γ),
      M.aestronglyMeasurable_toTypes h.2⟩
  have hof : ∀ q', IsSignalRule M q' → IsAllocRule M fun τ θ => q' τ (M.F τ θ) :=
    fun q' h => by
      refine ⟨fun τ hτ θ hθ => h.1 τ hτ _ (M.F_mem τ hθ), ?_⟩
      refine AEStronglyMeasurable.mono_ac M.rect_absolutelyContinuous ?_
      have h2 := h.2
      change AEStronglyMeasurable _ (M.ante.measure.prod unitLaw) at h2
      rw [← (claim_11_2_signal_independent M).1] at h2
      exact h2.comp_measurable (measurable_fst.prodMk M.measurable_F)
  have hround : ∀ q', IsSignalRule M q' → signalObjective M q' =
      objective M fun τ θ => q' τ (M.F τ θ) := fun q' h => by
    rw [← key _ (hof q' h)]
    refine integral_congr_ae ?_
    filter_upwards [M.signal.law_ae] with z hz
    simp only [M.F_quant z.1 hz.2]
  refine ⟨key q hq, fun h q' hq' => ?_, fun h q' hq' => ?_⟩
  · rw [hround q' hq', key q hq]
    exact h _ (hof q' hq')
  · rw [← key q hq, ← key q' hq']
    exact h _ (hto q' hq')

/-- **Equation (11.17)** (Börgers, p. 221):
`ψ̃(τ, γ) = F⁻¹(γ|τ) - (1 - G(τ))/g(τ) · ∂F⁻¹(γ|τ)/∂τ`, for every `τ` and almost every `γ`. -/
theorem claim_11_2_equation_11_17 (hM : M.IsSmooth C) (hl : M.IsLipDens C') {τ : ℝ}
    (hτ : τ ∈ M.anteSet) : ∀ᵐ γ ∂unitLaw, M.virt τ (M.quant τ γ) =
      M.quant τ γ - (1 - M.ante.cdf τ) / M.ante.dens τ * M.dquant τ γ := by
  filter_upwards [(claim_11_2_quantile_deriv hM hl hτ).1] with γ h
  rw [SeqModel.virt, h.2]
  ring

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The role of private information

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (pp. 218-224).

* `proposition_11_9`: the expected utility of the ex ante type if the signal `γ` is public. The
  proof in the book concludes that `U` is differentiable. This is false
  (`proposition_11_9_proof_printed_false`): `U` has a kink where `q̃` jumps in `τ`. The integral
  formula is true, because `U` is Lipschitz.
* `claim_11_2_equation_11_19`: the seller's profit if `γ` is public.
* `proposition_11_10`: an optimal mechanism with a private signal is also optimal with a public
  signal. `claim_11_2_same_payoffs`, `claim_11_2_a_fortiori`: the payoffs.
* `claim_11_2_reverse`, `claim_11_2_reverse_false`: the converse fails.
* `claim_11_2_no_private_information`: the static benchmark of p. 223.
* `claim_11_2_disclosure`, `claim_11_2_contract_early`: p. 224.

The results assume `SeqModel.IsSmooth` and `SeqModel.IsLipDens`; both follow from the assumptions of
p. 205 (`SeqModel.IsPrinted.smooth`, `SeqModel.IsPrinted.isLipDens`).
-/

namespace Borgers.DynamicDesign

open MeasureTheory

namespace SignalModel

variable {S : SignalModel} {K K' : SeqMechanism}

/-- Mechanisms that agree for all types and signals have the same properties if the signal is
public. -/
theorem IsFeasibleObs.congr (hK : S.IsFeasibleObs K)
    (h : ∀ τ ∈ S.anteSet, ∀ ω ∈ S.supp, K.q τ ω = K'.q τ ω ∧ K.t τ ω = K'.t τ ω) :
    S.IsFeasibleObs K' ∧ (∀ τ ∈ S.anteSet, S.U K τ = S.U K' τ) ∧
      ∀ c, S.profit K c = S.profit K' c := by
  have hU : ∀ τ' ∈ S.anteSet, ∀ τ, S.Uhat K τ' τ = S.Uhat K' τ' τ := fun τ' hτ' τ => by
    refine integral_congr_ae ?_
    filter_upwards [S.supp_ae] with ω hω
    rw [(h τ' hτ' ω hω).1, (h τ' hτ' ω hω).2]
  have hq : ∀ τ ∈ S.anteSet, K.q τ =ᵐ[S.noise] K'.q τ := fun τ hτ => by
    filter_upwards [S.supp_ae] with ω hω
    exact (h τ hτ ω hω).1
  have ht : ∀ τ ∈ S.anteSet, K.t τ =ᵐ[S.noise] K'.t τ := fun τ hτ => by
    filter_upwards [S.supp_ae] with ω hω
    exact (h τ hτ ω hω).2
  refine ⟨⟨⟨fun τ hτ ω hω => ?_, fun τ hτ => (hK.adm.meas τ hτ).congr (hq τ hτ),
    fun τ hτ => (hK.adm.pay τ hτ).congr (ht τ hτ)⟩, hK.meas.congr ?_, fun τ hτ τ' hτ' => ?_,
    fun τ hτ => ?_⟩, fun τ hτ => hU τ hτ τ, fun c => ?_⟩
  · rw [← (h τ hτ ω hω).1]
    exact hK.adm.unit τ hτ ω hω
  · filter_upwards [S.law_ae] with z hz
    exact (h z.1 hz.1 z.2 hz.2).1
  · rw [U, ← hU τ' hτ' τ, ← hU τ hτ τ]
    exact hK.ic τ hτ τ' hτ'
  · rw [U, ← hU τ hτ τ]
    exact hK.ir τ hτ
  · refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le S.ante.lo_lt_hi.le] at hτ
    have : ∫ ω, (K.t τ ω - c * K.q τ ω) ∂S.noise = ∫ ω, (K'.t τ ω - c * K'.q τ ω) ∂S.noise := by
      refine integral_congr_ae ?_
      filter_upwards [S.supp_ae] with ω hω
      rw [(h τ hτ ω hω).1, (h τ hτ ω hω).2]
    simp only [this]

end SignalModel

variable {K L : SeqMechanism} {M : SeqModel} {C C' : ℝ}

/-- The expected utilities of p. 221 in the book's notation: with a public signal the ex ante type
`τ` who reports `τ'` gets `∫_0^1 [F⁻¹(γ|τ) q̃(τ', γ) - t̃(τ', γ)] dγ`. -/
theorem claim_11_2_utility_observable (τ' τ : ℝ) : M.signal.Uhat L τ' τ =
    ∫ γ in (0 : ℝ)..1, (M.quant τ γ * L.q τ' γ - L.t τ' γ) := integral_unitLaw _

/-- **Proposition 11.9** (Börgers, pp. 221-222). If a direct mechanism `(q̃, t̃)` is incentive
compatible with observable `γ`, then
`U(τ) = U(τ̲) + ∫_{τ̲}^{τ} ∫_0^1 ∂F⁻¹(γ|s)/∂τ q̃(s, γ) dγ ds`. -/
theorem proposition_11_9 (hM : M.IsSmooth C) (hl : M.IsLipDens C')
    (hL : M.signal.IsAdmissible L) (hic : M.signal.IsICObs L) :
    IntervalIntegrable (fun s => ∫ γ in (0 : ℝ)..1, M.dquant s γ * L.q s γ) volume
      M.ante.lo M.ante.hi ∧
    ∀ τ ∈ M.anteSet, M.signal.U L τ = M.signal.U L M.ante.lo +
      ∫ s in M.ante.lo..τ, ∫ γ in (0 : ℝ)..1, M.dquant s γ * L.q s γ := by
  obtain ⟨h1, h2⟩ := hic.U_eq hL (M.signal_isSmooth hM hl)
  have e : ∀ s ∈ M.anteSet, ∫ ω, M.signal.slope s ω * L.q s ω ∂M.signal.noise =
      ∫ γ in (0 : ℝ)..1, M.dquant s γ * L.q s γ := fun s hs => by
    rw [← integral_unitLaw]
    refine integral_congr_ae ?_
    filter_upwards [(claim_11_2_quantile_deriv hM hl hs).1] with γ hγ
    change M.qslope s γ * _ = _
    rw [SeqModel.qslope, neg_div, hγ.2, neg_neg]
  refine ⟨h1.congr fun s hs => e s ?_, fun τ hτ => ?_⟩
  · have := Set.uIoc_subset_uIcc hs
    rwa [Set.uIcc_of_le M.ante.lo_lt_hi.le] at this
  · rw [h2 τ hτ]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => e s ?_
    have hs' : s ∈ Set.Icc M.ante.lo τ := by
      rwa [Set.uIcc_of_le (show M.signal.ante.lo ≤ τ from hτ.1)] at hs
    exact ⟨hs'.1, hs'.2.trans hτ.2⟩

/-- **The derivative in Proposition 11.9** (Börgers, p. 222): almost everywhere `U` is
differentiable, and at every interior point of differentiability
`U'(τ) = ∫_0^1 ∂F⁻¹(γ|τ)/∂τ q̃(τ, γ) dγ`. -/
theorem proposition_11_9_deriv (hM : M.IsSmooth C) (hl : M.IsLipDens C')
    (hL : M.signal.IsAdmissible L) (hic : M.signal.IsICObs L) :
    (∀ᵐ τ, τ ∈ M.anteSet → DifferentiableAt ℝ (M.signal.U L) τ) ∧
    ∀ τ ∈ Set.Ioo M.ante.lo M.ante.hi, DifferentiableAt ℝ (M.signal.U L) τ →
      deriv (M.signal.U L) τ = ∫ γ in (0 : ℝ)..1, M.dquant τ γ * L.q τ γ := by
  have hS := M.signal_isSmooth hM hl
  constructor
  · have hac := (envelope_lipschitz_ftc M.ante.lo_lt_hi.le
      (fun x hx y hy => hic.abs_U_sub_le hL hS hx hy) fun x hx hd => hic.deriv_U hL hS hx hd).1
    have := hac.ae_differentiableAt
    rwa [Set.uIcc_of_le M.ante.lo_lt_hi.le] at this
  · intro τ hτ hd
    refine (hic.deriv_U hL hS hτ hd).trans ?_
    rw [← integral_unitLaw]
    refine integral_congr_ae ?_
    filter_upwards [(claim_11_2_quantile_deriv hM hl (Set.Ioo_subset_Icc_self hτ)).1] with γ hγ
    change M.qslope τ γ * _ = _
    rw [SeqModel.qslope, neg_div, hγ.2, neg_neg]

/-- Advance sale to the ex ante types `τ ≥ 1/2`, at the expected valuation of the type `1/2`. -/
noncomputable def kinkMechanism (a : ℝ) : SeqMechanism where
  q τ _ := if 1 / 2 ≤ τ then 1 else 0
  t τ _ := if 1 / 2 ≤ τ then 1 / 2 + a / 12 else 0

/-- **The proof of Proposition 11.9 contains a false step** (Börgers, p. 222): "`U` is
differentiable". In the model `linModel a` with `a > 0`, which for `a < 1` satisfies all assumptions
of p. 205, the mechanism `kinkMechanism a` is incentive compatible with observable `γ`, and also
with a private signal, but `U` has a kink at `τ = 1/2`, where `q̃` jumps. The two limits in the
proof give `U'(τ-) ≤ ∫ ∂F⁻¹(γ|τ)/∂τ q̃(τ, γ) dγ ≤ U'(τ+)` only. -/
theorem proposition_11_9_proof_printed_false {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < a) :
    (linModel a ha).signal.IsFeasibleObs (kinkMechanism a) ∧
      (kinkMechanism a).IsFeasible (linModel a ha) ∧
      ¬DifferentiableAt ℝ ((linModel a ha).signal.U (kinkMechanism a)) (1 / 2) := by
  set M := linModel a ha with hMdef
  have hanteSet : M.anteSet = Set.Icc 0 1 := rfl
  have hmean : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∫ γ, M.quant τ γ ∂unitLaw = 1 / 2 + a * τ / 6 :=
    fun τ hτ => by
      rw [M.integral_quant_eq, linModel_surplus_const ha hτ 1]
      change (0 : ℝ) + _ = _
      ring
  have := isProbabilityMeasure_unitLaw
  have : IsProbabilityMeasure M.signal.noise := isProbabilityMeasure_unitLaw
  have hU : ∀ τ' τ, τ ∈ Set.Icc (0 : ℝ) 1 → M.signal.Uhat (kinkMechanism a) τ' τ =
      if 1 / 2 ≤ τ' then a * (τ - 1 / 2) / 6 else 0 := by
    intro τ' τ hτ
    change ∫ γ, (M.quant τ γ * (if 1 / 2 ≤ τ' then 1 else 0) -
      (if 1 / 2 ≤ τ' then 1 / 2 + a / 12 else 0)) ∂unitLaw = _
    split_ifs with h
    · simp only [mul_one]
      rw [integral_sub (M.integrable_quant τ) (integrable_const _), hmean τ hτ, integral_const,
        probReal_univ, one_smul]
      ring
    · simp
  have hmono : ∀ θ : ℝ, Monotone fun τ => (kinkMechanism a).q τ θ := by
    intro θ x y hxy
    change (if 1 / 2 ≤ x then (1 : ℝ) else 0) ≤ if 1 / 2 ≤ y then 1 else 0
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hxy) h2
    · exact zero_le_one
    · exact le_rfl
  have hq : Measurable fun z : ℝ × ℝ => (kinkMechanism a).q z.1 z.2 :=
    (hmono 0).measurable.comp measurable_fst
  have hunit : ∀ τ θ, (kinkMechanism a).q τ θ ∈ Set.Icc (0 : ℝ) 1 := fun τ θ => by
    change (if 1 / 2 ≤ τ then (1 : ℝ) else 0) ∈ _
    split_ifs <;> simp
  have hic : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ τ' ∈ Set.Icc (0 : ℝ) 1,
      M.signal.Uhat (kinkMechanism a) τ' τ ≤ M.signal.Uhat (kinkMechanism a) τ τ := by
    intro τ hτ τ' _
    rw [hU _ _ hτ, hU _ _ hτ]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · nlinarith
    · nlinarith
    · exact le_rfl
  have hir : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ M.signal.Uhat (kinkMechanism a) τ τ := by
    intro τ hτ
    rw [hU _ _ hτ]
    split_ifs with h1
    · nlinarith
    · exact le_rfl
  have hpost : (kinkMechanism a).IsICPost M := fun τ _ θ _ θ' _ => le_rfl
  have hUhat : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ τ, (kinkMechanism a).Uhat M τ' τ =
      M.signal.Uhat (kinkMechanism a) τ' τ := fun τ' hτ' τ =>
    (hpost.integrable_u_quant hτ' τ).2.symm
  refine ⟨⟨⟨fun τ _ γ _ => hunit τ γ, fun τ _ => measurable_const.aestronglyMeasurable,
    fun τ _ => integrable_const _⟩, hq.aestronglyMeasurable, hic, hir⟩,
    ⟨fun τ _ θ _ => hunit τ θ, hq.aestronglyMeasurable, proposition_11_2.2 ⟨hpost, ?_⟩, ?_⟩, ?_⟩
  · intro τ hτ τ' hτ'
    rw [SeqMechanism.U, hUhat τ' hτ', hUhat τ hτ]
    exact hic τ hτ τ' hτ'
  · intro τ hτ
    rw [SeqMechanism.U, hUhat τ hτ]
    exact hir τ hτ
  · intro hd
    have hev : ∀ s ∈ Set.Icc (0 : ℝ) 1, M.signal.U (kinkMechanism a) s =
        if 1 / 2 ≤ s then a * (s - 1 / 2) / 6 else 0 := fun s hs => hU s s hs
    have h1 : HasDerivWithinAt (M.signal.U (kinkMechanism a)) (a / 6) (Set.Icc (1 / 2) 1)
        (1 / 2) := by
      have : HasDerivAt (fun s : ℝ => a * (s - 1 / 2) / 6) (a / 6) (1 / 2) := by
        have := (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul a).div_const 6
        simpa using this
      refine this.hasDerivWithinAt.congr (fun s hs => ?_) ?_
      · rw [hev s ⟨by linarith [hs.1], hs.2⟩, ite_eq_left hs.1]
      · rw [hev _ ⟨by norm_num, by norm_num⟩, ite_eq_left le_rfl]
    have h2 : HasDerivWithinAt (M.signal.U (kinkMechanism a)) 0 (Set.Icc 0 (1 / 2)) (1 / 2) := by
      refine (hasDerivWithinAt_const (1 / 2 : ℝ) (Set.Icc 0 (1 / 2)) (0 : ℝ)).congr
        (fun s hs => ?_) ?_
      · rw [hev s ⟨hs.1, by linarith [hs.2]⟩]
        split_ifs with h
        · rw [le_antisymm hs.2 h]
          ring
        · rfl
      · rw [hev _ ⟨by norm_num, by norm_num⟩, ite_eq_left le_rfl]
        ring
    have u1 := h1.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ⟨le_rfl, by norm_num⟩)
    have u2 := h2.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ⟨by norm_num, le_rfl⟩)
    rw [hd.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ⟨le_rfl, by norm_num⟩)] at u1
    rw [hd.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ⟨by norm_num, le_rfl⟩)] at u2
    linarith

/-- **Equations (11.18) and (11.19)** (Börgers, p. 222). With observable `γ` the seller's expected
profit is `∫∫ (ψ̃(τ, γ) - c) q̃(τ, γ) g(τ) dγ dτ - U(τ̲)`. The book has `c = 0`. -/
theorem claim_11_2_equation_11_19 (hM : M.IsSmooth C) (hl : M.IsLipDens C')
    (hL : M.signal.IsFeasibleObs L) (c : ℝ) :
    M.signal.profit L c = (∫ τ in M.ante.lo..M.ante.hi,
      (∫ γ in (0 : ℝ)..1, (M.signal.virt τ γ - c) * L.q τ γ) * M.ante.dens τ) -
        M.signal.U L M.ante.lo := by
  have := isProbabilityMeasure_unitLaw
  have := M.ante.isProbabilityMeasure
  obtain ⟨i, e⟩ := hL.ic.profit_eq hL.adm (M.signal_isSmooth hM hl) hL.meas c
  rw [e]
  have h1 : ∫ z, (M.signal.virt z.1 z.2 - c) * L.q z.1 z.2 ∂M.signal.law =
      ∫ τ in M.ante.lo..M.ante.hi,
        (∫ γ, (M.signal.virt τ γ - c) * L.q τ γ ∂unitLaw) * M.ante.dens τ := by
    refine (integral_prod (μ := M.ante.measure) (ν := unitLaw) _ i).trans ?_
    rw [M.ante.integral_eq]
  rw [h1]
  simp only [integral_unitLaw]
  rfl

/-- **"A fortiori"** (Börgers, p. 223). If a direct mechanism is feasible when `γ` is private, then
the corresponding mechanism is feasible when `γ` is public, and all ex ante types and the seller
have the same expected payoffs. No regularity is needed. -/
theorem claim_11_2_a_fortiori (hK : K.IsFeasible M) :
    M.signal.IsFeasibleObs (K.toSignal M) ∧
      (∀ τ ∈ M.anteSet, M.signal.U (K.toSignal M) τ = K.U M τ) ∧
      ∀ c, M.signal.profit (K.toSignal M) c = K.profit M c := by
  have hpost := hK.ic.1
  have hqi : ∀ τ ∈ M.anteSet, Integrable (K.q τ) (M.post τ).measure := fun τ hτ => by
    rw [SignalModel.integrable_ante_iff]
    exact (hpost.isRule hK.unit hτ).intervalIntegrable_mul (M.intervalIntegrable_dens τ _ _)
  have hti : ∀ τ ∈ M.anteSet, Integrable (K.t τ) (M.post τ).measure := fun τ hτ => by
    rw [SignalModel.integrable_ante_iff]
    exact (hpost.integral_t hK.unit hτ).2.1
  have hcomp : ∀ τ, ∀ f : ℝ → ℝ, Integrable f (M.post τ).measure →
      Integrable (fun γ => f (M.quant τ γ)) unitLaw := fun τ f hf => by
    rw [← M.map_quant τ] at hf
    exact hf.comp_measurable (M.measurable_quant_right τ)
  have hU : ∀ τ ∈ M.anteSet, M.signal.U (K.toSignal M) τ = K.U M τ := fun τ hτ =>
    (hpost.integrable_u_quant hτ τ).2
  have hadm : M.signal.IsAdmissible (K.toSignal M) :=
    ⟨fun τ hτ γ _ => hK.unit τ hτ _ (M.quant_mem τ γ),
      fun τ hτ => (hcomp τ _ (hqi τ hτ)).aestronglyMeasurable, fun τ hτ => hcomp τ _ (hti τ hτ)⟩
  refine ⟨⟨hadm, M.aestronglyMeasurable_toTypes hK.meas, fun τ hτ τ' hτ' => ?_,
    fun τ hτ => ?_⟩, hU, fun c => ?_⟩
  · rw [hU τ hτ]
    refine le_trans ?_ ((hpost.integrable_u_quant hτ' τ).2.trans_le
      ((proposition_11_2.1 hK.ic).2 τ hτ τ' hτ'))
    refine integral_mono ((hadm.integrable_mul hτ' (M.integrable_quant τ)).sub
      (hadm.pay τ' hτ')) (hpost.integrable_u_quant hτ' τ).1 fun γ => ?_
    exact hpost τ' hτ' _ (M.quant_mem τ γ) _ (M.quant_mem τ' γ)
  · rw [hU τ hτ]
    exact hK.ir τ hτ
  · refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le M.signal.ante.lo_lt_hi.le] at hτ
    have h1 := M.integral_quant τ (h := fun θ => K.t τ θ - c * K.q τ θ)
      ((hti τ hτ).sub ((hqi τ hτ).const_mul c)).aestronglyMeasurable
    exact congrArg (· * M.ante.dens τ) h1

/-- **Proposition 11.10** (Börgers, pp. 222-223). Suppose Assumption 11.1 holds. If a mechanism
`(q̃, t̃)` is optimal when `γ` is privately observed, then it is also optimal when `γ` is publicly
observed. A mechanism for a private signal is optimal if the corresponding mechanism for the types
`(τ, θ)` is (`claim_11_2_isomorphic`). -/
theorem proposition_11_10 (hM : M.IsSmooth C) (hl : M.IsLipDens C') (hr : M.IsRegular) {c : ℝ}
    (hL : (L.ofSignal M).IsProfitMax M c) : M.signal.IsProfitMaxObs L c ∧
      M.signal.profit L c = M.maxProfit c := by
  obtain ⟨hF, hU, hp⟩ := (proposition_11_8_iff hM hr c).1 hL
  obtain ⟨h1, -, h3⟩ := claim_11_2_a_fortiori hF
  obtain ⟨g1, -, g3⟩ := h1.congr (K' := L) fun τ _ γ hγ =>
    (claim_11_2_isomorphic (K := L)).2.2.1 τ γ hγ
  have hv : M.signal.profit L c = M.maxProfit c := by
    rw [← g3, h3]
    exact ((hF.profit_le hM c).2).2 ⟨hU, hp⟩
  refine ⟨⟨g1, fun K' hK' => ?_⟩, hv⟩
  rw [hv, ← hM.signal_maxProfit c]
  exact (hK'.profit_le (M.signal_isSmooth hM hl) c).1

/-- **Proposition 11.10 for a mechanism `(q, t)` in terms of `(τ, θ)`** (Börgers, pp. 222-223). -/
theorem proposition_11_10_types (hM : M.IsSmooth C) (hl : M.IsLipDens C') (hr : M.IsRegular)
    {c : ℝ} (hK : K.IsProfitMax M c) : M.signal.IsProfitMaxObs (K.toSignal M) c :=
  (proposition_11_10 hM hl hr
    ((claim_11_2_isomorphic (L := K)).2.2.2.symm.isProfitMax hK)).1

/-- **The payoffs do not depend on whether `γ` is private or public** (Börgers, p. 223). Under
Assumption 11.1 the seller has the same expected profit in every optimal mechanism with a private
signal and in every optimal mechanism with a public signal, and an optimal mechanism with a private
signal gives every ex ante type the same expected utility in the two cases. -/
theorem claim_11_2_same_payoffs (hM : M.IsSmooth C) (hl : M.IsLipDens C') (hr : M.IsRegular)
    {c : ℝ} (hK : K.IsProfitMax M c) :
    (∀ L, M.signal.IsProfitMaxObs L c → M.signal.profit L c = K.profit M c) ∧
      ∀ τ ∈ M.anteSet, M.signal.U (K.toSignal M) τ = K.U M τ := by
  obtain ⟨h1, h2, h3⟩ := claim_11_2_a_fortiori hK.1
  have h := proposition_11_10_types hM hl hr hK
  refine ⟨fun L hL => ?_, h2⟩
  rw [← h3]
  exact le_antisymm (h.2 L hL.1) (hL.2 _ h.1)

/-- The mechanism with the same allocation in which every ex ante type pays the expected value of
the original payment, whatever the signal is. -/
noncomputable def SeqMechanism.averagePay (L : SeqMechanism) : SeqMechanism where
  q := L.q
  t τ _ := ∫ γ, L.t τ γ ∂unitLaw

/-- **Transfers with a public signal are determined only in expectation** (Börgers, p. 223). If a
mechanism is optimal with observable `γ`, it stays so if every ex ante type pays the expected
payment. The new mechanism is not incentive compatible with a private signal if after some report
`τ` the probability of getting the good is larger for one signal than for another at which the
valuation is positive. -/
theorem claim_11_2_reverse {c : ℝ} (hL : M.signal.IsProfitMaxObs L c) :
    M.signal.IsProfitMaxObs L.averagePay c ∧
      (∀ τ ∈ M.anteSet, M.signal.U L.averagePay τ = M.signal.U L τ) ∧
      (∀ τ ∈ M.anteSet, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
        0 < M.quant τ γ → L.q τ γ < L.q τ γ' → ¬L.averagePay.IsICSignal M) := by
  have := isProbabilityMeasure_unitLaw
  have : IsProbabilityMeasure M.signal.noise := isProbabilityMeasure_unitLaw
  obtain ⟨hF, hmax⟩ := hL
  have hadm : M.signal.IsAdmissible L.averagePay :=
    ⟨hF.adm.unit, hF.adm.meas, fun τ _ => integrable_const _⟩
  have hint : ∀ τ, ∫ γ, L.averagePay.t τ γ ∂unitLaw = ∫ γ, L.t τ γ ∂unitLaw := fun τ => by
    change ∫ _γ, (∫ γ, L.t τ γ ∂unitLaw) ∂unitLaw = _
    rw [integral_const, probReal_univ, one_smul]
  have hU : ∀ τ' ∈ M.anteSet, ∀ τ,
      M.signal.Uhat L.averagePay τ' τ = M.signal.Uhat L τ' τ := fun τ' hτ' τ => by
    have i1 := hF.adm.integrable_mul hτ' (M.integrable_quant τ)
    refine (integral_sub i1 (hadm.pay τ' hτ')).trans
      (Eq.trans ?_ (integral_sub i1 (hF.adm.pay τ' hτ')).symm)
    exact congrArg _ (hint τ')
  have hprofit : M.signal.profit L.averagePay c = M.signal.profit L c := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le M.signal.ante.lo_lt_hi.le] at hτ
    have i1 := (hF.adm.integrable_q hτ).const_mul c
    refine congrArg (· * M.ante.dens τ) ((integral_sub (hadm.pay τ hτ) i1).trans
      (Eq.trans ?_ (integral_sub (hF.adm.pay τ hτ) i1).symm))
    exact congrArg (· - _) (hint τ)
  refine ⟨⟨⟨hadm, hF.meas, fun τ hτ τ' hτ' => ?_, fun τ hτ => ?_⟩, fun K' hK' => ?_⟩,
    fun τ hτ => hU τ hτ τ, fun τ hτ γ hγ γ' hγ' hpos hlt hic => ?_⟩
  · rw [SignalModel.U, hU τ' hτ', hU τ hτ]
    exact hF.ic τ hτ τ' hτ'
  · rw [SignalModel.U, hU τ hτ]
    exact hF.ir τ hτ
  · rw [hprofit]
    exact hmax K' hK'
  · have := hic.1 τ hτ γ hγ γ' hγ'
    have h2 := mul_lt_mul_of_pos_left hlt hpos
    simp only [SeqMechanism.averagePay] at this
    linarith

/-- **The converse of Proposition 11.10 is false** (Börgers, p. 223). In the model `linModel a`,
which satisfies Assumption 11.1, with the opportunity cost `1/2` there is a mechanism that is
optimal with observable `γ`, but is not incentive compatible if `γ` is private. -/
theorem claim_11_2_reverse_false {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ L : SeqMechanism, (linModel a ha).signal.IsProfitMaxObs L (1 / 2) ∧
      ¬L.IsICSignal (linModel a ha) := by
  set M := linModel a ha with hMdef
  have hhi : M.hi = 1 := rfl
  have hc : (1 / 2 : ℝ) ≤ M.hi := by rw [hhi]; norm_num
  have hM := linModel_isSmooth ha
  have hr := linModel_isRegular ha
  have hcont := linModel_continuousOn_virt ha
  obtain ⟨K, hK⟩ := proposition_11_8_exists M hc
  have hopt := (proposition_11_8 hM hr hcont hc hK).1
  have hobs := proposition_11_10_types hM (SeqModel.linModel_isLipDens ha) hr hopt
  have h0 : (0 : ℝ) ∈ M.anteSet := ⟨le_rfl, zero_le_one⟩
  have hcut := (claim_11_2_cutoff hc h0 (hcont 0 h0)).2 hr
  refine ⟨_, (claim_11_2_reverse hobs).1, ?_⟩
  -- a signal with a small positive valuation
  have hvc : Filter.Tendsto (M.virt 0) (nhdsWithin 0 M.postSet) (nhds (M.virt 0 0)) :=
    hcont 0 h0 0 M.lo_mem
  have hv0 : M.virt 0 0 = 0 := M.virt_lo 0
  rw [hv0] at hvc
  have hev := hvc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hev2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      M.virt 0 θ < 1 / 2 ∧ θ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hle : nhdsWithin (0 : ℝ) (Set.Ioo 0 1) ≤ nhdsWithin 0 M.postSet :=
      nhdsWithin_mono _ Set.Ioo_subset_Icc_self
    have h1 := (hev.filter_mono hle).and self_mem_nhdsWithin
    rwa [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at h1
  obtain ⟨θ, hθv, hθ⟩ := hev2.exists
  have hθm : θ ∈ M.postSet := Set.Ioo_subset_Icc_self hθ
  have h1m : (1 : ℝ) ∈ M.postSet := M.hi_mem
  refine (claim_11_2_reverse hobs).2.2 0 h0 (M.F 0 θ) (M.F_mem 0 hθm) (M.F 0 1)
    (M.F_mem 0 M.hi_mem) ?_ ?_
  · rw [M.quant_F 0 hθm]
    exact hθ.1
  · change K.q 0 (M.quant 0 (M.F 0 θ)) < K.q 0 (M.quant 0 (M.F 0 1))
    rw [M.quant_F 0 hθm, M.quant_F 0 h1m, hK.alloc 0 h0 θ hθm, hK.alloc 0 h0 1 h1m,
      ite_eq_right (fun h => absurd ((hcut θ hθm).2 h) (not_le.2 hθv)),
      ite_eq_left ((hcut 1 M.hi_mem).1 (by
        have : M.virt 0 1 = 1 := M.virt_hi 0
        rw [this]; norm_num))]
    exact zero_lt_one

/-- The mechanism that sells the option to buy at the seller's cost `c`, for the fee `A`. -/
noncomputable def costOption (A c : ℝ) : Screening.DirectMechanism where
  q θ := if c ≤ θ then 1 else 0
  t θ := A + if c ≤ θ then c else 0

/-- **No private information when the contract is signed** (Börgers, p. 223). If the buyer learns
her type `θ`, with the distribution `D`, only after the contract is signed, then the seller can
extract all gains from trade: every mechanism that is individually rational in expectation gives the
seller at most `E[max(θ - c, 0)]`, and selling the option to buy at the price `c` for the fee
`E[max(θ - c, 0)]` gives exactly this, is incentive compatible, and leaves the buyer with the
expected utility zero. -/
theorem claim_11_2_no_private_information (D : MWG.MechanismDesign.TypeDensity) (c : ℝ) :
    (∀ K : Screening.DirectMechanism, K.IsUnitAlloc (Set.Icc D.lo D.hi) →
      Integrable K.q D.measure → Integrable K.t D.measure → 0 ≤ ∫ θ, K.payoff θ ∂D.measure →
      ∫ θ, (K.t θ - c * K.q θ) ∂D.measure ≤ ∫ θ, max (θ - c) 0 ∂D.measure) ∧
    (costOption (∫ θ, max (θ - c) 0 ∂D.measure) c).IsIC Set.univ ∧
    ∫ θ, (costOption (∫ θ, max (θ - c) 0 ∂D.measure) c).payoff θ ∂D.measure = 0 ∧
    ∫ θ, ((costOption (∫ θ, max (θ - c) 0 ∂D.measure) c).t θ -
      c * (costOption (∫ θ, max (θ - c) 0 ∂D.measure) c).q θ) ∂D.measure =
        ∫ θ, max (θ - c) 0 ∂D.measure := by
  have := D.isProbabilityMeasure
  have hsupp : ∀ᵐ θ ∂D.measure, θ ∈ Set.Icc D.lo D.hi := mem_ae_iff.2 D.measure_compl_Icc
  have iθ : Integrable (fun θ : ℝ => θ) D.measure := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable (|D.lo| + |D.hi|) ?_
    filter_upwards [hsupp] with θ h
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le D.lo, abs_nonneg D.hi, h.1]
    · linarith [le_abs_self D.hi, abs_nonneg D.lo, h.2]
  have im : Integrable (fun θ => max (θ - c) 0) D.measure :=
    (iθ.sub (integrable_const c)).pos_part
  set A := ∫ θ, max (θ - c) 0 ∂D.measure with hA
  refine ⟨fun K hu hq ht h0 => ?_, fun θ _ θ' _ => ?_, ?_, ?_⟩
  · have iq : Integrable (fun θ => θ * K.q θ) D.measure := by
      refine iθ.mul_bdd (c := 1) hq.aestronglyMeasurable ?_
      filter_upwards [hsupp] with θ h
      rw [Real.norm_eq_abs, abs_of_nonneg (hu θ h).1]
      exact (hu θ h).2
    have i1 : Integrable (fun θ => (θ - c) * K.q θ) D.measure :=
      (iq.sub (hq.const_mul c)).congr (Filter.Eventually.of_forall fun θ => by
        change θ * K.q θ - c * K.q θ = _
        ring)
    have e : ∫ θ, (K.t θ - c * K.q θ) ∂D.measure =
        (∫ θ, (θ - c) * K.q θ ∂D.measure) - ∫ θ, K.payoff θ ∂D.measure := by
      have i2 : Integrable K.payoff D.measure := iq.sub ht
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      change _ = (θ - c) * K.q θ - (θ * K.q θ - K.t θ)
      ring
    have h2 : ∫ θ, (θ - c) * K.q θ ∂D.measure ≤ A := by
      refine integral_mono_ae i1 im ?_
      filter_upwards [hsupp] with θ h
      have := hu θ h
      change (θ - c) * K.q θ ≤ max (θ - c) 0
      rcases le_total (θ - c) 0 with h' | h'
      · rw [max_eq_right h']
        nlinarith [this.1]
      · rw [max_eq_left h']
        nlinarith [this.2]
    linarith
  · simp only [Screening.DirectMechanism.payoff, costOption]
    split_ifs <;> linarith
  · have e : ∀ θ, (costOption A c).payoff θ = max (θ - c) 0 - A := fun θ => by
      simp only [Screening.DirectMechanism.payoff, costOption]
      split_ifs with h
      · rw [max_eq_left (by linarith)]
        ring
      · rw [max_eq_right (by linarith)]
        ring
    simp only [e]
    rw [integral_sub im (integrable_const _), integral_const, probReal_univ, one_smul, ← hA,
      sub_self]
  · have e : ∀ θ, (costOption A c).t θ - c * (costOption A c).q θ = A := fun θ => by
      simp only [costOption]
      split_ifs <;> ring
    simp only [e, integral_const, probReal_univ, one_smul]

/-- **The seller wants the buyer to learn as much as possible** (Börgers, p. 224). Suppose that the
seller discloses only the signal `s = φ(γ)`. Let `P` be a mechanism, with a second argument `s`, for
which no ex ante type gains by misreporting `τ`, and which every ex ante type accepts. Under
Assumption 11.1 it earns at most the profit of the optimal mechanism when the buyer privately learns
all of `γ`. (The expected utility of the ex ante type `τ` after the report `τ'` is
`E[F⁻¹(γ|τ) q(τ', φ(γ)) - t(τ', φ(γ))]`, whether or not she learns more than `φ(γ)`.) -/
theorem claim_11_2_disclosure (hM : M.IsSmooth C) (hl : M.IsLipDens C') (hr : M.IsRegular) {c : ℝ}
    (hK : K.IsProfitMax M c) (φ : ℝ → ℝ) (P : SeqMechanism)
    (hP : M.signal.IsFeasibleObs ⟨fun τ γ => P.q τ (φ γ), fun τ γ => P.t τ (φ γ)⟩) :
    M.signal.profit ⟨fun τ γ => P.q τ (φ γ), fun τ γ => P.t τ (φ γ)⟩ c ≤ K.profit M c := by
  rw [← (claim_11_2_a_fortiori hK.1).2.2 c]
  exact (proposition_11_10_types hM hl hr hK).2 _ hP

/-- **The seller likes to contract early** (Börgers, p. 224). If the buyer signs only after she has
learned `θ`, participation has to be optimal for every pair `(τ, θ)`. Every such mechanism is
feasible also when the contract is signed before `θ` is known, so it cannot earn more than the
optimal mechanism of Section 11.2.1. -/
theorem claim_11_2_contract_early {c : ℝ} (hK : K.IsProfitMax M c) {K' : SeqMechanism}
    (hq : K'.IsUnitAlloc M) (hm : K'.IsMeasurable M) (hic : K'.IsIC M)
    (hir : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, 0 ≤ K'.u τ θ) :
    K'.IsFeasible M ∧ K'.profit M c ≤ K.profit M c := by
  have hF : K'.IsFeasible M := ⟨hq, hm, hic, fun τ hτ =>
    intervalIntegral.integral_nonneg M.lo_lt_hi.le fun θ hθ =>
      mul_nonneg (hir τ hτ θ hθ) (M.dens_nonneg τ θ)⟩
  exact ⟨hF, hK.2 K' hF⟩

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 11.10 without Assumption 11.1

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (p. 223).

The book says that Proposition 11.10 may fail if Assumption 11.1 is violated, in particular if the
optimal rule with a public signal `γ` is not increasing in `γ`, and refers to Problem 11.5(c), which
has discrete ex ante types.

* `claim_11_2_public_optimum`: with a public signal it is enough that `ψ̃(τ, γ)` is increasing in
  `τ`; the good is then sold iff `ψ̃ ≥ c`.
* `claim_11_2_private_loss`: if on a rectangle of low signals `ψ̃ > c`, and on a rectangle of higher
  signals, for the same ex ante types, `ψ̃ < c`, then every mechanism for a private signal earns
  strictly less than `E[max(ψ - c, 0)]`.
* `failModel`: a model that satisfies all assumptions of p. 205 (`failModel_isPrinted`), but not
  Assumption 11.1. `claim_11_2_extension_fails`: both statements apply to it, so the seller loses
  if the signal is private, and Proposition 11.10 fails.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

variable {K : SeqMechanism} {M : SeqModel} {C C' : ℝ}

/-- **The optimum with a public signal** (Börgers, p. 222). If `ψ̃(τ, γ)` is increasing in the ex
ante type, then selling the good iff `ψ̃(τ, γ) ≥ c` is optimal with observable `γ`, whether or not
this rule is increasing in `γ`. -/
theorem claim_11_2_public_optimum (hM : M.IsSmooth C) (hl : M.IsLipDens C') {c : ℝ}
    (hmono : ∀ γ ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun τ => M.signal.virt τ γ) M.anteSet) :
    M.signal.IsProfitMaxObs
      (M.signal.implementObs fun τ γ => if c ≤ M.signal.virt τ γ then 1 else 0) c ∧
    M.signal.profit (M.signal.implementObs fun τ γ => if c ≤ M.signal.virt τ γ then 1 else 0) c =
      M.maxProfit c := by
  classical
  have hS := M.signal_isSmooth hM hl
  have hind : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}, AEMeasurable f μ →
      AEStronglyMeasurable (fun x => if c ≤ f x then (1 : ℝ) else 0) μ := fun hf => by
    have : Measurable fun y : ℝ => if c ≤ y then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    exact (this.comp_aemeasurable hf).aestronglyMeasurable
  obtain ⟨h1, h2⟩ := SignalModel.implementObs_isFeasible hS
    (fun τ hτ => Filter.Eventually.of_forall fun γ => SeqModel.qslope_nonneg hM hτ γ)
    (q := fun τ γ => if c ≤ M.signal.virt τ γ then 1 else 0)
    (fun τ _ γ _ => by split_ifs <;> simp) (fun τ hτ => hind
      ((hS.int_val τ hτ).sub ((hS.int_slope τ hτ).const_mul _)).aestronglyMeasurable.aemeasurable)
    (hind hS.integrable_virt.aestronglyMeasurable.aemeasurable)
    (fun γ hγ τ hτ τ' hτ' h => by
      beta_reduce
      split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans (hmono γ hγ hτ hτ' h)) b
      · exact zero_le_one
      · exact le_rfl)
  have hv := (h1.profit_le hS c).2 h2 (Filter.Eventually.of_forall fun z =>
    ⟨fun h => ite_eq_left h.le, fun h => ite_eq_right (not_le.2 h)⟩)
  refine ⟨⟨h1, fun K' hK' => ?_⟩, hv.trans (hM.signal_maxProfit c)⟩
  rw [hv]
  exact (hK'.profit_le hS c).1

/-- **When the seller loses because the signal is private** (Börgers, p. 223). If the pointwise
optimal rule serves the signals in `(γ₁, γ₂)` but not the higher signals in `(γ₃, γ₄)`, for all ex
ante types in `(τ₁, τ₂)`, then no mechanism with a private signal reaches `E[max(ψ - c, 0)]`: the
rule is not increasing in `θ`, against Proposition 11.3(i). -/
theorem claim_11_2_private_loss (hM : M.IsSmooth C) {c τ₁ τ₂ γ₁ γ₂ γ₃ γ₄ : ℝ}
    (h1 : M.ante.lo ≤ τ₁) (h2 : τ₁ < τ₂) (h3 : τ₂ ≤ M.ante.hi) (h4 : 0 ≤ γ₁) (h5 : γ₁ < γ₂)
    (h6 : γ₂ ≤ γ₃) (h7 : γ₃ < γ₄) (h8 : γ₄ ≤ 1)
    (hpos : ∀ τ ∈ Set.Ioo τ₁ τ₂, ∀ γ ∈ Set.Ioo γ₁ γ₂, c < M.signal.virt τ γ)
    (hneg : ∀ τ ∈ Set.Ioo τ₁ τ₂, ∀ γ ∈ Set.Ioo γ₃ γ₄, M.signal.virt τ γ < c)
    (hK : K.IsFeasible M) : K.profit M c < M.maxProfit c := by
  have := isProbabilityMeasure_unitLaw
  have := M.ante.isProbabilityMeasure
  refine lt_of_le_of_ne (hK.profit_le hM c).1 fun he => ?_
  have hp := M.ae_toTypes (((hK.profit_le hM c).2).1 he).2
  have hp2 := Measure.ae_ae_of_ae_prod hp
  have hex : ∃ τ ∈ Set.Ioo τ₁ τ₂, ∀ᵐ γ ∂unitLaw,
      (c < M.virt τ (M.quant τ γ) → K.q τ (M.quant τ γ) = 1) ∧
        (M.virt τ (M.quant τ γ) < c → K.q τ (M.quant τ γ) = 0) := by
    have hne := (M.ante.measure_Ioo_pos h1 h2 h3).ne'
    obtain ⟨τ, hτ, hτ'⟩ := Filter.Frequently.exists
      ((frequently_ae_mem_iff.2 hne).and_eventually hp2)
    exact ⟨τ, hτ, hτ'⟩
  obtain ⟨τ, hτ, hq⟩ := hex
  have hin : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ γ ∈ Set.Ioo a b,
      (c < M.virt τ (M.quant τ γ) → K.q τ (M.quant τ γ) = 1) ∧
        (M.virt τ (M.quant τ γ) < c → K.q τ (M.quant τ γ) = 0) := fun a b ha hab hb => by
    have hne : unitLaw (Set.Ioo a b) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)), Real.volume_Ioo]
      simpa using hab
    obtain ⟨γ, hγ, hγ'⟩ := Filter.Frequently.exists
      ((frequently_ae_mem_iff.2 hne).and_eventually hq)
    exact ⟨γ, hγ, hγ'⟩
  obtain ⟨x, hx, hx1, -⟩ := hin γ₁ γ₂ h4 h5 (h6.trans (h7.le.trans h8))
  obtain ⟨y, hy, -, hy1⟩ := hin γ₃ γ₄ ((h4.trans h5.le).trans h6) h7 h8
  have e1 := hx1 (by rw [← M.signal_virt]; exact hpos τ hτ x hx)
  have e2 := hy1 (by rw [← M.signal_virt]; exact hneg τ hτ y hy)
  have hxy : x < y := (hx.2.trans_le h6).trans hy.1
  have hmon := hK.ic.1.monotoneOn_q (τ := τ) ⟨h1.trans hτ.1.le, hτ.2.le.trans h3⟩
    (M.quant_mem τ x) (M.quant_mem τ y) (M.strictMonoOn_quant τ
      ⟨h4.trans hx.1.le, hxy.le.trans (hy.2.le.trans h8)⟩
      ⟨((h4.trans h5.le).trans h6).trans hy.1.le, hy.2.le.trans h8⟩ hxy).le
  rw [e1, e2] at hmon
  exact absurd hmon (by norm_num)

/-! ### A model that violates Assumption 11.1 -/

/-- `√((1 + τ/2)² - 2 τ x)`. -/
noncomputable def failRoot (τ x : ℝ) : ℝ := √((1 + τ / 2) ^ 2 - 2 * τ * x)

/-- The distribution function of `failModel`, as a function of `x = θ - 1/16`. -/
noncomputable def failCdf (τ x : ℝ) : ℝ := 2 * x / (1 + τ / 2 + failRoot τ x)

theorem failRoot_arg {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ^ 2 ≤ (1 + τ / 2) ^ 2 - 2 * τ * x := by
  nlinarith [hτ.1, hτ.2, hx.1, hx.2, mul_nonneg hτ.1 (sub_nonneg.2 hx.2)]

theorem failRoot_ge {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ failRoot τ x := Real.le_sqrt_of_sq_le (failRoot_arg hτ hx)

theorem failRoot_sq {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    failRoot τ x ^ 2 = (1 + τ / 2) ^ 2 - 2 * τ * x :=
  Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2).trans (failRoot_arg hτ hx))

theorem failRoot_hasDerivAt_x {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => failRoot τ y) (-τ / failRoot τ x) x := by
  have h0 := failRoot_ge hτ hx
  have h1 : HasDerivAt (fun y : ℝ => (1 + τ / 2) ^ 2 - 2 * τ * y) (-(2 * τ)) x := by
    simpa using ((hasDerivAt_id' x).const_mul (2 * τ)).const_sub ((1 + τ / 2) ^ 2)
  have h2 := h1.sqrt (by linarith [failRoot_arg hτ hx] : (1 + τ / 2) ^ 2 - 2 * τ * x ≠ 0)
  refine h2.congr_deriv ?_
  change -(2 * τ) / (2 * failRoot τ x) = _
  field_simp

theorem failRoot_hasDerivAt_t {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => failRoot s x) ((1 + τ / 2 - 2 * x) / (2 * failRoot τ x)) τ := by
  have h0 := failRoot_ge hτ hx
  have h1 : HasDerivAt (fun s : ℝ => (1 + s / 2) ^ 2 - 2 * s * x) (1 + τ / 2 - 2 * x) τ := by
    have a := ((((hasDerivAt_id' τ).div_const 2).const_add 1).pow 2)
    have b := ((hasDerivAt_id' τ).const_mul 2).mul_const x
    refine (a.sub b).congr_deriv ?_
    simp
    ring
  exact h1.sqrt (by linarith [failRoot_arg hτ hx] : (1 + τ / 2) ^ 2 - 2 * τ * x ≠ 0)

theorem failCdf_hasDerivAt_x {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (failCdf τ) (failRoot τ x)⁻¹ x := by
  have h0 := failRoot_ge hτ hx
  have hR : failRoot τ x ≠ 0 := by linarith
  have hD : 1 + τ / 2 + failRoot τ x ≠ 0 := by linarith [hτ.1]
  have h1 := ((hasDerivAt_id' x).const_mul 2).div
    ((failRoot_hasDerivAt_x hτ hx).const_add (1 + τ / 2)) hD
  refine h1.congr_deriv ?_
  have h2 := failRoot_sq hτ hx
  rw [div_eq_iff (pow_ne_zero 2 hD)]
  field_simp
  linear_combination 4 * h2

/-- `x = γ + (τ/2) γ (1 - γ)` for `γ = failCdf τ x`. -/
theorem failCdf_eq {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    failCdf τ x + τ / 2 * (failCdf τ x * (1 - failCdf τ x)) = x := by
  have h0 := failRoot_ge hτ hx
  have hD : 1 + τ / 2 + failRoot τ x ≠ 0 := by linarith [hτ.1]
  have h2 := failRoot_sq hτ hx
  have hg : failCdf τ x * (1 + τ / 2 + failRoot τ x) = 2 * x := div_mul_cancel₀ _ hD
  have h3 : 1 + τ / 2 + failRoot τ x = 2 + τ - τ * failCdf τ x := by
    refine mul_left_cancel₀ hD ?_
    linear_combination h2 + τ * hg
  rw [h3] at hg
  linear_combination hg / 2

theorem failCdf_hasDerivAt_t {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (fun s => failCdf s x)
      (-(failCdf τ x * (1 - failCdf τ x)) / (2 * failRoot τ x)) τ := by
  have h0 := failRoot_ge hτ hx
  have hR : failRoot τ x ≠ 0 := by linarith
  have hD : 1 + τ / 2 + failRoot τ x ≠ 0 := by linarith [hτ.1]
  have h2 : HasDerivAt (fun s => 1 + s / 2 + failRoot s x)
      (1 / 2 + (1 + τ / 2 - 2 * x) / (2 * failRoot τ x)) τ :=
    (((hasDerivAt_id' τ).div_const 2).const_add 1).add (failRoot_hasDerivAt_t hτ hx)
  have h1 := (hasDerivAt_const τ (2 * x)).div h2 hD
  refine h1.congr_deriv ?_
  unfold failCdf
  rw [div_eq_iff (pow_ne_zero 2 hD)]
  generalize hd : 1 + τ / 2 + failRoot τ x = D at hD ⊢
  have h3 : 1 + τ / 2 = D - failRoot τ x := by linarith
  rw [h3]
  field_simp
  ring

theorem failCdf_zero (τ : ℝ) : failCdf τ 0 = 0 := by simp [failCdf]

theorem failCdf_one {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : failCdf τ 1 = 1 := by
  have h : failRoot τ 1 = 1 - τ / 2 := by
    rw [failRoot, show (1 + τ / 2) ^ 2 - 2 * τ * 1 = (1 - τ / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith [hτ.2])
  rw [failCdf, h]
  norm_num

theorem fail_clamp_mem (τ : ℝ) : max 0 (min τ 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The conditional density of `failModel`. -/
noncomputable def failDens (τ θ : ℝ) : ℝ := (Set.Icc (1 / 16 : ℝ) (17 / 16)).indicator
  (fun θ => (failRoot (max 0 (min τ 1)) (θ - 1 / 16))⁻¹) θ

theorem failDens_integral (τ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (1 / 16 : ℝ) (17 / 16)) :
    ∫ x in (1 / 16 : ℝ)..θ, failDens τ x = failCdf (max 0 (min τ 1)) (θ - 1 / 16) := by
  have hs := fail_clamp_mem τ
  set s := max 0 (min τ 1) with hsdef
  have hm : ∀ x ∈ Set.uIcc (1 / 16) θ, x - 1 / 16 ∈ Set.Icc (0 : ℝ) 1 := fun x hx => by
    rw [Set.uIcc_of_le hθ.1] at hx
    constructor <;> linarith [hx.1, hx.2, hθ.2]
  have e : ∫ x in (1 / 16 : ℝ)..θ, failDens τ x =
      ∫ x in (1 / 16 : ℝ)..θ, (failRoot s (x - 1 / 16))⁻¹ := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have := hm x hx
    exact Set.indicator_of_mem (show x ∈ Set.Icc (1 / 16 : ℝ) (17 / 16) from
      ⟨by linarith [this.1], by linarith [this.2]⟩) _
  have hd : ∀ x ∈ Set.uIcc (1 / 16) θ, HasDerivAt (fun x => failCdf s (x - 1 / 16))
      (failRoot s (x - 1 / 16))⁻¹ x := fun x hx => by
    have h1 := (failCdf_hasDerivAt_x hs (hm x hx)).comp x ((hasDerivAt_id' x).sub_const (1 / 16))
    exact h1.congr_deriv (mul_one _)
  have hc : ContinuousOn (fun x => (failRoot s (x - 1 / 16))⁻¹) (Set.uIcc (1 / 16) θ) := by
    refine ContinuousOn.inv₀ ?_ fun x hx => by linarith [failRoot_ge hs (hm x hx)]
    unfold failRoot
    exact (Continuous.sqrt (by fun_prop)).continuousOn
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, sub_self,
    failCdf_zero, sub_zero]

/-- The ex ante distribution of `failModel`: density `(1 + 6 τ)/4` on `[0, 1]`. -/
noncomputable def failAnte : MWG.MechanismDesign.TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := (Set.Icc (0 : ℝ) 1).indicator fun τ => (1 + 6 * τ) / 4
  measurable_dens := (by fun_prop : Measurable fun τ : ℝ => (1 + 6 * τ) / 4).indicator
    measurableSet_Icc
  dens_pos := fun x hx => by
    rw [Set.indicator_of_mem hx]
    linarith [hx.1]
  dens_eq_zero := fun x hx => Set.indicator_of_notMem hx _
  integral_dens := by
    have e : ∫ x in (0 : ℝ)..1, (Set.Icc (0 : ℝ) 1).indicator (fun τ => (1 + 6 * τ) / 4) x =
        ∫ x in (0 : ℝ)..1, (1 + 6 * x) / 4 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact Set.indicator_of_mem hx _
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x + 3 * x ^ 2) / 4)
      (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · norm_num
    · refine (((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).const_mul 3)).div_const
        4).congr_deriv ?_
      simp
      ring

theorem failAnte_cdf {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    failAnte.cdf τ = (τ + 3 * τ ^ 2) / 4 := by
  change ∫ x in (0 : ℝ)..τ, (Set.Icc (0 : ℝ) 1).indicator (fun τ => (1 + 6 * τ) / 4) x = _
  have e : ∫ x in (0 : ℝ)..τ, (Set.Icc (0 : ℝ) 1).indicator (fun τ => (1 + 6 * τ) / 4) x =
      ∫ x in (0 : ℝ)..τ, (1 + 6 * x) / 4 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hτ.1] at hx
    exact Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx.1, hx.2.trans hτ.2⟩) _
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x + 3 * x ^ 2) / 4)
    (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · ring
  · refine (((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).const_mul 3)).div_const
      4).congr_deriv ?_
    simp
    ring

/-- **A model that violates Assumption 11.1.** The ex ante type has the density `(1 + 6 τ)/4` on
`[0, 1]`, and `θ = 1/16 + γ + (τ/2) γ (1 - γ)` with `γ` uniform on `[0, 1]`. -/
noncomputable def failModel : SeqModel where
  ante := failAnte
  lo := 1 / 16
  hi := 17 / 16
  lo_nonneg := by norm_num
  lo_lt_hi := by norm_num
  dens := failDens
  measurable_dens := by
    have hS : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Icc (1 / 16 : ℝ) (17 / 16)} :=
      measurable_snd measurableSet_Icc
    have hm : Measurable fun z : ℝ × ℝ => (failRoot (max 0 (min z.1 1)) (z.2 - 1 / 16))⁻¹ := by
      unfold failRoot
      fun_prop
    exact hm.indicator hS
  dens_pos := fun τ θ hθ => by
    rw [failDens, Set.indicator_of_mem hθ]
    refine inv_pos.2 (lt_of_lt_of_le (by norm_num) (failRoot_ge (fail_clamp_mem τ) ?_))
    constructor <;> linarith [hθ.1, hθ.2]
  dens_eq_zero := fun _ _ hθ => Set.indicator_of_notMem hθ _
  integral_dens := fun τ => by
    rw [failDens_integral τ ⟨by norm_num, le_rfl⟩, show (17 / 16 - 1 / 16 : ℝ) = 1 by norm_num,
      failCdf_one (fail_clamp_mem τ)]

theorem failModel_x {θ : ℝ} (hθ : θ ∈ failModel.postSet) : θ - 1 / 16 ∈ Set.Icc (0 : ℝ) 1 := by
  have h : θ ∈ Set.Icc (1 / 16 : ℝ) (17 / 16) := hθ
  constructor <;> linarith [h.1, h.2]

theorem fail_clamp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : max 0 (min τ 1) = τ := by
  rw [min_eq_left hτ.2, max_eq_right hτ.1]

theorem failModel_F {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ failModel.postSet) :
    failModel.F τ θ = failCdf τ (θ - 1 / 16) := by
  have := failDens_integral τ hθ
  rwa [fail_clamp hτ] at this

theorem failModel_dens {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ failModel.postSet) :
    failModel.dens τ θ = (failRoot τ (θ - 1 / 16))⁻¹ := by
  change failDens τ θ = _
  rw [failDens, Set.indicator_of_mem (show θ ∈ Set.Icc (1 / 16 : ℝ) (17 / 16) from hθ),
    fail_clamp hτ]

theorem failModel_hasDerivWithinAt {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ failModel.postSet) : HasDerivWithinAt (fun s => failModel.F s θ)
      (-(failModel.F τ θ * (1 - failModel.F τ θ)) / (2 * failRoot τ (θ - 1 / 16)))
      (Set.Icc 0 1) τ := by
  rw [failModel_F hτ hθ]
  exact (failCdf_hasDerivAt_t hτ (failModel_x hθ)).hasDerivWithinAt.congr
    (fun s hs => failModel_F hs hθ) (failModel_F hτ hθ)

theorem failModel_dF {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ failModel.postSet) :
    failModel.dF τ θ =
      -(failModel.F τ θ * (1 - failModel.F τ θ)) / (2 * failRoot τ (θ - 1 / 16)) :=
  (failModel_hasDerivWithinAt hτ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)

/-- `failModel` satisfies all assumptions of p. 205. -/
theorem failModel_isPrinted : failModel.IsPrinted 6 := by
  have hR : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ failModel.postSet,
      1 / 2 ≤ failRoot τ (θ - 1 / 16) := fun τ hτ θ hθ => failRoot_ge hτ (failModel_x hθ)
  have hrc : ∀ x, Continuous fun s => failRoot s x := fun x => by
    unfold failRoot
    fun_prop
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ failModel.postSet,
      HasDerivWithinAt (fun s => failModel.dens s θ)
        (-((1 + τ / 2 - 2 * (θ - 1 / 16)) / (2 * failRoot τ (θ - 1 / 16))) /
          failRoot τ (θ - 1 / 16) ^ 2) (Set.Icc 0 1) τ := fun τ hτ θ hθ => by
    have h1 := (failRoot_hasDerivAt_t hτ (failModel_x hθ)).inv
      (by linarith [hR τ hτ θ hθ] : failRoot τ (θ - 1 / 16) ≠ 0)
    exact h1.hasDerivWithinAt.congr (fun s hs => failModel_dens hs hθ) (failModel_dens hτ hθ)
  have he : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ failModel.postSet,
      derivWithin (fun s => failModel.dens s θ) failModel.anteSet τ =
        -((1 + τ / 2 - 2 * (θ - 1 / 16)) / (2 * failRoot τ (θ - 1 / 16))) /
          failRoot τ (θ - 1 / 16) ^ 2 := fun τ hτ θ hθ =>
    (hd τ hτ θ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hF : ∀ τ, ∀ θ ∈ failModel.postSet, failModel.F τ θ ∈ Set.Icc (0 : ℝ) 1 :=
    fun τ θ hθ => failModel.F_mem τ hθ
  refine ⟨⟨fun θ hθ τ hτ => (failModel_hasDerivWithinAt hτ hθ).differentiableWithinAt,
    fun τ hτ θ hθ => ?_, fun τ hτ θ hθ => ?_⟩, fun τ hτ θ hθ => ?_, fun θ hθ => ?_,
    fun θ hθ τ hτ => (hd τ hτ θ hθ).differentiableWithinAt, fun θ hθ => ?_,
    fun τ hτ θ hθ => ?_⟩
  · have h1 := hR τ hτ θ hθ
    have h2 := hF τ θ hθ
    rw [failModel_dF hτ hθ, abs_div, abs_neg, abs_of_nonneg
      (mul_nonneg h2.1 (sub_nonneg.2 h2.2)), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [h2.1, h2.2]
  · have hθ' := Set.Ioo_subset_Icc_self hθ
    have h1 := hR τ hτ θ hθ'
    have h2 := hF τ θ hθ'
    rw [failModel_dF hτ hθ']
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (mul_nonneg h2.1 (sub_nonneg.2 h2.2))) (by linarith)
  · have hθ' := Set.Ioo_subset_Icc_self hθ
    have h1 := hR τ hτ θ hθ'
    have h2 := failModel.strictMonoOn_F τ failModel.lo_mem hθ' hθ.1
    have h3 := failModel.strictMonoOn_F τ hθ' failModel.hi_mem hθ.2
    rw [failModel.F_lo] at h2
    rw [failModel.F_hi] at h3
    rw [failModel_dF hτ hθ']
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos h2 (sub_pos.2 h3))) (by linarith)
  · have hc : ContinuousOn (fun τ => failModel.F τ θ) (Set.Icc 0 1) := fun τ hτ =>
      (failModel_hasDerivWithinAt hτ hθ).continuousWithinAt
    refine ContinuousOn.congr (f := fun τ =>
      -(failModel.F τ θ * (1 - failModel.F τ θ)) / (2 * failRoot τ (θ - 1 / 16))) ?_
      fun τ hτ => failModel_dF hτ hθ
    refine ContinuousOn.div ((hc.mul (continuousOn_const.sub hc)).neg)
      (continuousOn_const.mul (hrc _).continuousOn) fun τ hτ => ?_
    linarith [hR τ hτ θ hθ]
  · refine ContinuousOn.congr (f := fun τ =>
      -((1 + τ / 2 - 2 * (θ - 1 / 16)) / (2 * failRoot τ (θ - 1 / 16))) /
        failRoot τ (θ - 1 / 16) ^ 2) ?_ fun τ hτ => he τ hτ θ hθ
    refine ContinuousOn.div (ContinuousOn.div (by fun_prop)
      (continuousOn_const.mul (hrc _).continuousOn) fun τ hτ => ?_).neg
      ((hrc _).pow 2).continuousOn fun τ hτ => ?_
    · have h1 := hR τ hτ θ hθ
      exact (by linarith : (2 : ℝ) * failRoot τ (θ - 1 / 16) ≠ 0)
    · exact pow_ne_zero 2 (by linarith [hR τ hτ θ hθ])
  · have h1 := hR τ hτ θ hθ
    have h2 := failModel_x hθ
    have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := hτ
    rw [he τ hτ θ hθ, abs_div, abs_neg, abs_div]
    set r := failRoot τ (θ - 1 / 16) with hr
    have h3 : |1 + τ / 2 - 2 * (θ - 1 / 16)| ≤ 3 / 2 := by
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, hτ'.1, hτ'.2]
    rw [abs_of_pos (by linarith : 0 < 2 * r), abs_of_nonneg (sq_nonneg r), div_div,
      div_le_iff₀ (by positivity)]
    have h4 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
    have h5 : (1 / 4 : ℝ) ≤ 2 * r * r ^ 2 := by nlinarith
    linarith

/-- `ψ̃(τ, γ) = 1/16 + γ + (τ - H(τ))/2 · γ (1 - γ)` in `failModel`, where
`H = (1 - G)/g = (1 - τ)(4 + 3 τ)/(1 + 6 τ)`. -/
theorem failModel_virt {τ γ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    failModel.signal.virt τ γ = 1 / 16 + γ +
      (τ - (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ)) / 2 * (γ * (1 - γ)) := by
  have hm := failModel.quant_mem τ γ
  have hx := failModel_x hm
  have hF := failModel.F_quant τ hγ
  have h1 := failRoot_ge hτ hx
  have h2 := failCdf_eq hτ hx
  rw [← failModel_F hτ hm, hF] at h2
  have hg : failModel.ante.dens τ = (1 + 6 * τ) / 4 :=
    Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) (f := fun τ => (1 + 6 * τ) / 4) hτ
  have hG : failModel.ante.cdf τ = (τ + 3 * τ ^ 2) / 4 := failAnte_cdf hτ
  have hne : failRoot τ (failModel.quant τ γ - 1 / 16) ≠ 0 := by linarith
  have h6 : 1 + 6 * τ ≠ 0 := by linarith [hτ.1]
  rw [failModel.signal_virt, SeqModel.virt, failModel_dF hτ hm, failModel_dens hτ hm, hF, hg, hG]
  have h7 : failModel.quant τ γ = 1 / 16 + γ + τ / 2 * (γ * (1 - γ)) := by linarith
  have h8 : -(γ * (1 - γ)) / (2 * failRoot τ (failModel.quant τ γ - 1 / 16)) /
      (failRoot τ (failModel.quant τ γ - 1 / 16))⁻¹ = -(γ * (1 - γ)) / 2 := by
    generalize failRoot τ (failModel.quant τ γ - 1 / 16) = r at hne ⊢
    field_simp
  rw [h8, h7]
  field_simp
  ring

/-- **Proposition 11.10 can fail if Assumption 11.1 is violated** (Börgers, p. 223). The model
`failModel` satisfies all assumptions of p. 205. With observable `γ` the seller can earn
`E[max(ψ, 0)]`, by a rule that is not increasing in `γ`. Every mechanism that is feasible with a
private signal earns strictly less. Hence no optimal mechanism with a private signal is optimal with
a public one, and Assumption 11.1 is violated. -/
theorem claim_11_2_extension_fails : failModel.IsPrinted 6 ∧ ¬failModel.IsRegular ∧
    ∃ L : SeqMechanism, failModel.signal.IsProfitMaxObs L 0 ∧
      (∀ K : SeqMechanism, K.IsFeasible failModel →
        K.profit failModel 0 < failModel.signal.profit L 0) ∧
      ∀ K : SeqMechanism, K.IsProfitMax failModel 0 →
        ¬failModel.signal.IsProfitMaxObs (K.toSignal failModel) 0 := by
  have hP := failModel_isPrinted
  have hl := hP.isLipDens
  have hmono : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      MonotoneOn (fun τ => failModel.signal.virt τ γ) failModel.anteSet := by
    intro γ hγ τ hτ τ' hτ' h
    have hτ0 : τ ∈ Set.Icc (0 : ℝ) 1 := hτ
    have hτ0' : τ' ∈ Set.Icc (0 : ℝ) 1 := hτ'
    beta_reduce
    rw [failModel_virt hτ0 hγ, failModel_virt hτ0' hγ]
    have h1 : (1 - τ') * (4 + 3 * τ') / (1 + 6 * τ') ≤ (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ) := by
      rw [div_le_div_iff₀ (by linarith [hτ0'.1]) (by linarith [hτ0.1])]
      have h2 : 0 ≤ (τ' - τ) * (25 + 3 * (τ + τ') + 18 * (τ * τ')) :=
        mul_nonneg (sub_nonneg.2 h) (by
          have := mul_nonneg hτ0.1 hτ0'.1
          linarith [hτ0.1, hτ0'.1])
      linarith
    have h3 : 0 ≤ γ * (1 - γ) := mul_nonneg hγ.1 (sub_nonneg.2 hγ.2)
    have := mul_le_mul_of_nonneg_right (by linarith : (τ - (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ)) / 2
      ≤ (τ' - (1 - τ') * (4 + 3 * τ') / (1 + 6 * τ')) / 2) h3
    linarith
  obtain ⟨h1, h2⟩ := claim_11_2_public_optimum hP.smooth hl (c := 0) hmono
  have hloss : ∀ K : SeqMechanism, K.IsFeasible failModel →
      K.profit failModel 0 < failModel.maxProfit 0 := fun K hK => by
    refine claim_11_2_private_loss (τ₁ := 0) (τ₂ := 1 / 100) (γ₁ := 0) (γ₂ := 1 / 16)
      (γ₃ := 1 / 4) (γ₄ := 3 / 10) hP.smooth le_rfl (by norm_num)
      (show (1 / 100 : ℝ) ≤ 1 by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun τ hτ γ hγ => ?_) (fun τ hτ γ hγ => ?_) hK
    · have hτ0 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, by linarith [hτ.2]⟩
      rw [failModel_virt hτ0 ⟨hγ.1.le, by linarith [hγ.2]⟩]
      have h3 : (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ) ≤ 4 := by
        rw [div_le_iff₀ (by linarith [hτ.1])]
        nlinarith [hτ.1]
      nlinarith [hτ.1, hγ.1, hγ.2, mul_nonneg hγ.1.le (show 0 ≤ 1 - γ by linarith [hγ.2])]
    · have hτ0 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, by linarith [hτ.2]⟩
      rw [failModel_virt hτ0 ⟨by linarith [hγ.1], by linarith [hγ.2]⟩]
      have h3 : 374 / 100 ≤ (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ) - τ := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by linarith [hτ.1])]
        nlinarith [hτ.1, hτ.2]
      have h4 : 0 < γ * (1 - γ) := mul_pos (by linarith [hγ.1]) (by linarith [hγ.2])
      nlinarith [hγ.1, hγ.2, mul_nonneg (sub_nonneg.2 hγ.1.le) (sub_nonneg.2 hγ.2.le)]
  refine ⟨hP, fun hr => ?_, _, h1, fun K hK => by rw [h2]; exact hloss K hK, fun K hK hK' => ?_⟩
  · have h3 := (claim_11_2_equation_11_9 hP.smooth hr 0).1
    have h4 := ((claim_11_2_same_payoffs hP.smooth hl hr h3).1 _ h1).symm
    rw [h2] at h4
    exact (hloss _ h3.1).ne h4
  · have h3 := hK'.2 _ h1.1
    rw [h2, (claim_11_2_a_fortiori hK.1).2.2] at h3
    exact absurd h3 (not_le.2 (hloss K hK.1))

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The optimal mechanism with several buyers

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.3 (pp. 226-227).

* `strictAlloc`: the allocation rule of p. 226, which keeps the good if two buyers have the same
  largest virtual valuation; `topAlloc`: the same rule with ties broken in favour of the buyer
  with the smaller number. Both are increasing in the buyer's own virtual valuation.
* `Assumption112`: Assumption 11.2.
* `SeqAuction.IsFeasible.revenue_le`: an upper bound for the revenue of all feasible mechanisms,
  and when it is attained. It needs no regularity.
* `claim_11_2_many_Q_monotone`, `claim_11_2_many_implementable`: under Assumption 11.2 the expected
  winning probabilities are increasing, so the rule can be implemented.
* `proposition_11_11_iff`: the exact form of Proposition 11.11. A mechanism is optimal iff it is
  feasible, maximises `∑ ψ_i q_i` with probability one, and has the interim payments (ii).
* `proposition_11_11`: if `ψ_i(τ_i, ·)` is strictly increasing, then ties have probability zero and
  a mechanism is optimal iff (i) holds with probability one and (ii) holds.

The book states (i) for all profiles of types, and has only weak monotonicity in Assumption 11.2.
Counterexamples to both directions of the printed statement are in `SeqAuctionExamples`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Function MWG.MechanismDesign

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The allocation rules -/

open Classical in
/-- **The allocation rule of p. 226** (Börgers), as a function of the virtual valuations: buyer `i`
gets the good iff `ψ_i > 0` and `ψ_i > ψ_j` for all `j ≠ i`. -/
noncomputable def strictAlloc (J : ι → ℝ) (i : ι) : ℝ :=
  if 0 < J i ∧ ∀ j, j ≠ i → J j < J i then 1 else 0

open Classical in
/-- The allocation rule of p. 226 with ties broken in favour of the buyer with the smaller
number. -/
noncomputable def topAlloc (J : ι → ℝ) (i : ι) : ℝ :=
  if 0 < J i ∧ ∀ j, j ≠ i → J j < J i ∨ (J j = J i ∧ i < j) then 1 else 0

omit [Fintype ι] in
theorem topAlloc_winner_unique {J : ι → ℝ} {i k : ι}
    (hi : 0 < J i ∧ ∀ j, j ≠ i → J j < J i ∨ (J j = J i ∧ i < j))
    (hk : 0 < J k ∧ ∀ j, j ≠ k → J j < J k ∨ (J j = J k ∧ k < j)) : i = k := by
  by_contra hne
  rcases hi.2 k (Ne.symm hne) with h1 | ⟨h1, h2⟩ <;> rcases hk.2 i hne with h3 | ⟨h3, h4⟩
  · linarith
  · linarith
  · linarith
  · exact absurd h2 (not_lt.2 h4.le)

/-- If some virtual valuation is positive, then `topAlloc` gives the good to a buyer with the
largest one. -/
theorem topAlloc_cases (J : ι → ℝ) :
    (∃ i, 0 < J i ∧ (∀ j, J j ≤ J i) ∧ ∀ j, topAlloc J j = if j = i then 1 else 0) ∨
      ((∀ i, J i ≤ 0) ∧ ∀ i, topAlloc J i = 0) := by
  classical
  by_cases h : ∃ i, 0 < J i
  · left
    obtain ⟨i₀, hi₀⟩ := h
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ J ⟨i₀, Finset.mem_univ _⟩
    set s := Finset.univ.filter fun i => J i = J m with hs
    have hne : s.Nonempty := ⟨m, by simp [hs]⟩
    set i := s.min' hne with hi
    have hiJ : J i = J m := (Finset.mem_filter.1 (s.min'_mem hne)).2
    have hwin : 0 < J i ∧ ∀ j, j ≠ i → J j < J i ∨ (J j = J i ∧ i < j) := by
      refine ⟨hiJ ▸ hi₀.trans_le (hm i₀ (Finset.mem_univ _)), fun j hj => ?_⟩
      rcases (hm j (Finset.mem_univ _)).lt_or_eq with h1 | h1
      · exact Or.inl (hiJ ▸ h1)
      · refine Or.inr ⟨h1.trans hiJ.symm, lt_of_le_of_ne (s.min'_le j ?_) (Ne.symm hj)⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    refine ⟨i, hwin.1, fun j => hiJ ▸ hm j (Finset.mem_univ _), fun j => ?_⟩
    unfold topAlloc
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left hwin, ite_eq_left rfl]
    · rw [ite_eq_right fun h1 => hj (topAlloc_winner_unique h1 hwin), ite_eq_right hj]
  · right
    push Not at h
    exact ⟨h, fun i => ite_eq_right fun h1 => absurd h1.1 (not_lt.2 (h i))⟩

/-- "The seller's objective is maximized when full weight is placed on the maximal virtual
valuation, provided that it is positive" (Börgers, p. 226). -/
theorem topAlloc_optimal (J : ι → ℝ) : PointwiseOptAlloc J (topAlloc J) := by
  rcases topAlloc_cases J with ⟨i, hi, hmax, htop⟩ | ⟨hneg, htop⟩
  · have hsum : ∑ j, topAlloc J j = 1 := by simp [htop]
    have hval : ∑ j, topAlloc J j * J j = J i := by simp [htop]
    refine ⟨⟨fun j => ?_, hsum.le⟩, fun w hw => ?_⟩
    · rw [htop]
      split_ifs <;> norm_num
    · rw [hval]
      calc ∑ j, w j * J j ≤ ∑ j, w j * J i :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j) (hw.1 j)
        _ = (∑ j, w j) * J i := (Finset.sum_mul _ _ _).symm
        _ ≤ J i := mul_le_of_le_one_left hi.le hw.2
  · refine ⟨⟨fun j => (htop j).ge, by simp [htop]⟩, fun w hw => ?_⟩
    have : ∑ j, topAlloc J j * J j = 0 := by simp [htop]
    rw [this]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw.1 j) (hneg j)

/-- Without ties at the top the two rules coincide. -/
theorem strictAlloc_eq_topAlloc {J : ι → ℝ} (h : ∀ i j, i ≠ j → 0 < J i → J i ≠ J j) :
    strictAlloc J = topAlloc J := by
  funext i
  unfold strictAlloc topAlloc
  congr 1
  refine propext (and_congr_right fun h0 => forall₂_congr fun j hj => ?_)
  exact ⟨Or.inl, fun h1 => h1.resolve_right fun h2 => h i j (Ne.symm hj) h0 h2.1.symm⟩

/-- The rule of p. 226 gives the good to at most one buyer. -/
theorem strictAlloc_feas (J : ι → ℝ) : FeasAlloc (strictAlloc J) := by
  have hle : ∀ i, strictAlloc J i ≤ topAlloc J i := fun i => by
    unfold strictAlloc topAlloc
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, fun j hj => Or.inl (h1.2 j hj)⟩ h2
    · exact zero_le_one
    · exact le_rfl
  refine ⟨fun i => ?_, (Finset.sum_le_sum fun i _ => hle i).trans (topAlloc_optimal J).1.2⟩
  unfold strictAlloc
  split_ifs <;> norm_num

/-- **The maximiser is unique without ties** (Börgers, p. 226). If the virtual valuations are
different from each other and from zero, then the only feasible allocation that maximises
`∑ ψ_i q_i` is the rule of p. 226. -/
theorem pointwiseOpt_unique {J w : ι → ℝ} (h1 : ∀ i j, i ≠ j → J i ≠ J j) (h0 : ∀ i, J i ≠ 0) :
    PointwiseOptAlloc J w ↔ w = strictAlloc J := by
  have htop := strictAlloc_eq_topAlloc (J := J) fun i j hij _ => h1 i j hij
  refine ⟨fun hw => ?_, fun h => h ▸ htop ▸ topAlloc_optimal J⟩
  have hval : ∑ i, w i * J i = ∑ i, topAlloc J i * J i :=
    le_antisymm ((topAlloc_optimal J).2 w hw.1) (hw.2 _ (topAlloc_optimal J).1)
  rw [htop]
  rcases topAlloc_cases J with ⟨i, hi, hmax, ht⟩ | ⟨hneg, ht⟩
  · have hv : ∑ j, w j * J j = J i := by simp [hval, ht]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ w j * (J i - J j) := fun j _ =>
      mul_nonneg (hw.1.1 j) (sub_nonneg.2 (hmax j))
    have e : ∑ j, w j * (J i - J j) + (1 - ∑ j, w j) * J i = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hv]
      ring
    have h2 := Finset.sum_nonneg hnn
    have h3 : 0 ≤ (1 - ∑ j, w j) * J i := mul_nonneg (sub_nonneg.2 hw.1.2) hi.le
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith)
    have h5 : ∑ j, w j = 1 := by
      have := (mul_eq_zero.1 (by linarith : (1 - ∑ j, w j) * J i = 0)).resolve_right hi.ne'
      linarith
    have h6 : ∀ j, j ≠ i → w j = 0 := fun j hj =>
      (mul_eq_zero.1 (h4 j (Finset.mem_univ _))).resolve_right
        (sub_ne_zero.2 (h1 i j (Ne.symm hj)))
    funext j
    rw [ht]
    split_ifs with hj
    · subst hj
      rwa [Finset.sum_eq_single j (fun k _ hk => h6 k hk)
        (fun h => absurd (Finset.mem_univ _) h)] at h5
    · exact h6 j hj
  · have hv : ∑ j, w j * J j = 0 := by simp [hval, ht]
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw.1.1 j) (hneg j)).1 hv
    funext j
    rw [ht]
    exact (mul_eq_zero.1 (h4 j (Finset.mem_univ _))).resolve_right (h0 j)

/-- What the proofs below need of an allocation rule `w`, a function of the virtual valuations. -/
structure IsAuctionRule (w : (ι → ℝ) → ι → ℝ) : Prop where
  feas : ∀ J, FeasAlloc (w J)
  meas : ∀ i, Measurable fun J => w J i
  mono : ∀ J i x y, x ≤ y → w (update J i x) i ≤ w (update J i y) i

theorem topAlloc_isRule : IsAuctionRule (topAlloc (ι := ι)) := by
  refine ⟨fun J => (topAlloc_optimal J).1, fun i => ?_, fun J i x y hxy => ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    refine (measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
    refine MeasurableSet.congr (s := ⋂ j, {J : ι → ℝ | j ≠ i →
      J j < J i ∨ (J j = J i ∧ i < j)}) (MeasurableSet.iInter fun j => ?_)
      (Set.ext fun J => Set.mem_iInter)
    by_cases hj : j = i
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, true_implies]
      exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
        ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (MeasurableSet.const _))
  · unfold topAlloc
    simp only [update_self]
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd ⟨h1.1.trans_le hxy, fun j hj => ?_⟩ h2
      have := h1.2 j hj
      rw [update_of_ne hj] at this ⊢
      rcases this with h3 | ⟨h3, h4⟩
      · exact Or.inl (h3.trans_le hxy)
      · rcases hxy.lt_or_eq with h5 | h5
        · exact Or.inl (h3 ▸ h5)
        · exact Or.inr ⟨h3.trans h5, h4⟩
    · exact zero_le_one
    · exact le_rfl

theorem strictAlloc_isRule : IsAuctionRule (strictAlloc (ι := ι)) := by
  refine ⟨strictAlloc_feas, fun i => ?_, fun J i x y hxy => ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    refine (measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
    refine MeasurableSet.congr (s := ⋂ j, {J : ι → ℝ | j ≠ i → J j < J i})
      (MeasurableSet.iInter fun j => ?_) (Set.ext fun J => Set.mem_iInter)
    by_cases hj : j = i
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, true_implies]
      exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · unfold strictAlloc
    simp only [update_self]
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd ⟨h1.1.trans_le hxy, fun j hj => ?_⟩ h2
      have := h1.2 j hj
      rw [update_of_ne hj] at this ⊢
      exact this.trans_le hxy
    · exact zero_le_one
    · exact le_rfl

/-! ### An upper bound for the revenue -/

/-- **Assumption 11.2** (Börgers, p. 226): `ψ_i(τ_i, θ_i)` is increasing in `τ_i` and `θ_i`. -/
def Assumption112 (M : ι → SeqModel) : Prop := ∀ i, (M i).IsRegular

/-- `E[∑ ψ_i q_i]` for the rule that gives the good to a buyer with the largest virtual valuation,
if it is positive: the expected value of the largest positive virtual valuation. -/
noncomputable def maxRevenue (M : ι → SeqModel) : ℝ :=
  ∫ z, ∑ i, topAlloc (SeqAuction.virtual M z) i * SeqAuction.virtual M z i ∂profileLaw M

namespace SeqAuction

variable {A : SeqAuction ι} {M : ι → SeqModel} {C : ι → ℝ}

omit [LinearOrder ι] in
theorem aemeasurable_virtual (hM : ∀ i, (M i).IsSmooth (C i)) :
    AEMeasurable (virtual M) (profileLaw M) := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  refine AEMeasurable.of_eval fun i => ?_
  exact (((hM i).aestronglyMeasurable_virt.mono_ac
    (M i).law_absolutelyContinuous).comp_measurePreserving
      (measurePreserving_eval (fun j => (M j).law) i)).aemeasurable

theorem integrable_rule {w : (ι → ℝ) → ι → ℝ} (hw : IsAuctionRule w)
    (hM : ∀ i, (M i).IsSmooth (C i)) :
    Integrable (fun z => ∑ i, w (virtual M z) i * virtual M z i) (profileLaw M) := by
  refine integrable_finsetSum _ fun i _ => ?_
  refine (integrable_virtual hM i).2.bdd_mul (c := 1)
    ((hw.meas i).comp_aemeasurable (aemeasurable_virtual hM)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have := unit_of_feas (hw.feas (virtual M z)) i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

/-- **The largest revenue** (Börgers, p. 226). Every incentive compatible and individually rational
mechanism has at most the expected revenue `maxRevenue M`. It has exactly this revenue iff the
lowest ex ante type of every buyer gets the expected utility zero and, with probability one, the
allocation maximises `∑ ψ_i q_i`. No regularity is needed. -/
theorem IsFeasible.revenue_le (hA : A.IsFeasible M) (hM : ∀ i, (M i).IsSmooth (C i)) :
    A.revenue M ≤ maxRevenue M ∧ (A.revenue M = maxRevenue M ↔
      (∀ i, (A.interim M i).U (M i) (M i).ante.lo = 0) ∧
        ∀ᵐ z ∂profileLaw M, PointwiseOptAlloc (virtual M z) (A.q z)) := by
  obtain ⟨i1, e1⟩ := claim_11_2_many_revenue hA hM
  have i2 := integrable_rule topAlloc_isRule hM
  have hU : ∀ i ∈ Finset.univ, 0 ≤ (A.interim M i).U (M i) (M i).ante.lo := fun i _ =>
    hA.ir i _ (M i).ante_lo_mem
  have hUs := Finset.sum_nonneg hU
  have hle : ∀ᵐ z ∂profileLaw M, 0 ≤ ∑ i, topAlloc (virtual M z) i * virtual M z i -
      ∑ i, A.q z i * virtual M z i := by
    filter_upwards [ae_profileLaw_mem M] with z hz
    exact sub_nonneg.2 ((topAlloc_optimal _).2 _ (hA.alloc z hz))
  have hint := integral_nonneg_of_ae hle
  have hiff : ∫ z, (∑ i, topAlloc (virtual M z) i * virtual M z i -
      ∑ i, A.q z i * virtual M z i) ∂profileLaw M = 0 ↔
        ∀ᵐ z ∂profileLaw M, PointwiseOptAlloc (virtual M z) (A.q z) := by
    rw [integral_eq_zero_iff_of_nonneg_ae hle (i2.sub i1)]
    refine Filter.eventually_congr ?_
    filter_upwards [ae_profileLaw_mem M] with z hz
    change _ - _ = (0 : ℝ) ↔ _
    rw [sub_eq_zero]
    exact ⟨fun h => ⟨hA.alloc z hz, fun w hw => ((topAlloc_optimal _).2 w hw).trans h.le⟩,
      fun h => le_antisymm (h.2 _ (topAlloc_optimal _).1)
        ((topAlloc_optimal _).2 _ (hA.alloc z hz))⟩
  rw [integral_sub i2 i1] at hint hiff
  change 0 ≤ maxRevenue M - _ at hint
  change maxRevenue M - _ = 0 ↔ _ at hiff
  refine ⟨by linarith, ?_⟩
  have hs0 : (∀ i, (A.interim M i).U (M i) (M i).ante.lo = 0) ↔
      ∑ i, (A.interim M i).U (M i) (M i).ante.lo = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg hU]
    simp
  rw [← hiff, hs0]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

/-! ### Implementation -/

/-- The expected winning probabilities `Q_i(τ_i, θ_i)` under the rule `w`. -/
noncomputable def ruleQ (M : ι → SeqModel) (w : (ι → ℝ) → ι → ℝ) (i : ι) (τ θ : ℝ) : ℝ :=
  ∫ z, w (virtual M (update z i (τ, θ))) i ∂profileLaw M

/-- The mechanism with the allocation rule `w` in which buyer `i` pays `T_i(τ_i, θ_i)`, given by
the formula of Proposition 11.11(ii), whatever the types of the others are. -/
noncomputable def implementRule (M : ι → SeqModel) (w : (ι → ℝ) → ι → ℝ) : SeqAuction ι where
  q z := w (virtual M z)
  t z i := (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) (z i).1 (z i).2

omit [Fintype ι] in
theorem virtual_update (M : ι → SeqModel) (z : ι → ℝ × ℝ) (i : ι) (x : ℝ × ℝ) :
    virtual M (update z i x) = update (virtual M z) i ((M i).virt x.1 x.2) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [virtual, update_self]
  · simp only [virtual, update_of_ne hj]

theorem implementRule_interim (M : ι → SeqModel) (w : (ι → ℝ) → ι → ℝ) (i : ι) :
    (implementRule M w).interim M i =
      (M i).implement (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) := by
  have := isProbabilityMeasure_profileLaw M
  have h : ((implementRule M w).interim M i).t =
      (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) := by
    funext τ θ
    change ∫ z, (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i))
      (update z i (τ, θ) i).1 (update z i (τ, θ) i).2 ∂profileLaw M = _
    simp only [update_self]
    rw [integral_const, probReal_univ, one_smul]
  change (⟨((implementRule M w).interim M i).q, ((implementRule M w).interim M i).t⟩ :
    SeqMechanism) = _
  rw [h]
  rfl

/-- **The expected winning probabilities are increasing** (Börgers, p. 226): under Assumption 11.2
the expected winning probability `Q_i(τ_i, θ_i)` is increasing in both arguments. This holds for
`strictAlloc`, `topAlloc` and every other rule that is increasing in the buyer's own virtual
valuation. -/
theorem claim_11_2_many_Q_monotone {w : (ι → ℝ) → ι → ℝ} (hw : IsAuctionRule w)
    (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M) (i : ι) :
    (∀ τ θ, AEStronglyMeasurable (fun z => w (virtual M (update z i (τ, θ))) i) (profileLaw M)) ∧
    (∀ τ θ, ruleQ M w i τ θ ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ τ ∈ (M i).anteSet, MonotoneOn (ruleQ M w i τ) (M i).postSet) ∧
    ∀ θ ∈ (M i).postSet, MonotoneOn (fun τ => ruleQ M w i τ θ) (M i).anteSet := by
  have := isProbabilityMeasure_profileLaw M
  have hm : ∀ τ θ, AEStronglyMeasurable (fun z => w (virtual M (update z i (τ, θ))) i)
      (profileLaw M) := fun τ θ => by
    simp only [virtual_update]
    have h1 : Measurable fun J : ι → ℝ => update J i ((M i).virt τ θ) :=
      measurable_update'.comp (measurable_id.prodMk measurable_const)
    exact (((hw.meas i).comp h1).comp_aemeasurable (aemeasurable_virtual hM)).aestronglyMeasurable
  have hu : ∀ τ θ z, w (virtual M (update z i (τ, θ))) i ∈ Set.Icc (0 : ℝ) 1 := fun τ θ z =>
    unit_of_feas (hw.feas _) i
  have hi : ∀ τ θ, Integrable (fun z => w (virtual M (update z i (τ, θ))) i) (profileLaw M) :=
    fun τ θ => Integrable.of_bound (hm τ θ) 1 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu τ θ z).1]
      exact (hu τ θ z).2)
  have hmono : ∀ τ θ τ' θ', (M i).virt τ θ ≤ (M i).virt τ' θ' →
      ruleQ M w i τ θ ≤ ruleQ M w i τ' θ' := fun τ θ τ' θ' h => by
    refine integral_mono (hi _ _) (hi _ _) fun z => ?_
    simp only [virtual_update]
    exact hw.mono _ i _ _ h
  refine ⟨hm, fun τ θ => ⟨integral_nonneg fun z => (hu τ θ z).1, ?_⟩,
    fun τ hτ θ hθ θ' hθ' h => hmono _ _ _ _ ((hr i).1 τ hτ hθ hθ' h),
    fun θ hθ τ hτ τ' hτ' h => hmono _ _ _ _ ((hr i).2 θ hθ hτ hτ' h)⟩
  have h4 := integral_mono (hi τ θ) (integrable_const (1 : ℝ)) fun z => (hu τ θ z).2
  rwa [integral_const, probReal_univ, one_smul] at h4

/-- **The rule can be implemented** (Börgers, p. 226): under Assumption 11.2 the rules `strictAlloc`
and `topAlloc` are part of an incentive compatible and individually rational mechanism in which the
lowest ex ante type of every buyer gets the expected utility zero. -/
theorem claim_11_2_many_implementable {w : (ι → ℝ) → ι → ℝ} (hw : IsAuctionRule w)
    (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M) :
    (implementRule M w).IsFeasible M ∧
      ∀ i, ((implementRule M w).interim M i).U (M i) (M i).ante.lo = 0 := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  have := isProbabilityMeasure_profileLaw M
  have hQ := claim_11_2_many_Q_monotone hw hM hr
  have hrule : ∀ i, ∀ τ ∈ (M i).anteSet, (M i).IsRule (ruleQ M w i τ) := fun i τ hτ =>
    ⟨(hQ i).2.2.1 τ hτ, fun θ _ => (hQ i).2.1 τ θ⟩
  have hU : ∀ i, ((implementRule M w).interim M i).U (M i) (M i).ante.lo = 0 := fun i => by
    rw [implementRule_interim, (M i).implement_U_lowest (hrule i), SeqModel.zeroRent]
    ring
  have hic : ∀ i, ((implementRule M w).interim M i).IsIC (M i) := fun i => by
    rw [implementRule_interim]
    exact (proposition_11_6_transfer (hM i) (fun τ _ θ _ => (hQ i).2.1 τ θ) (hQ i).2.2.1
      (hQ i).2.2.2 _).1
  have hunit : ∀ i, ((implementRule M w).interim M i).IsUnitAlloc (M i) := fun i τ _ θ _ =>
    (hQ i).2.1 τ θ
  refine ⟨⟨fun z _ => hw.feas _, fun i => ?_, fun i => ?_, fun i τ _ θ _ => (hQ i).1 τ θ,
    fun i τ _ θ _ => ?_, hic, fun i => (proposition_11_7 (hM i) (hunit i) (hic i)).2 (hU i).ge⟩, hU⟩
  · exact ((hw.meas i).comp_aemeasurable (aemeasurable_virtual hM)).aestronglyMeasurable
  · have h1 := (hic i).integrable_pay (hM i) (hunit i) (by
      rw [implementRule_interim]
      exact (M i).aestronglyMeasurable_of_monotone (hQ i).2.2.1 (hQ i).2.2.2)
    have h2 : (fun x : ℝ × ℝ => ((implementRule M w).interim M i).t x.1 x.2) = fun x =>
        (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) x.1 x.2 := by
      rw [implementRule_interim]
      rfl
    rw [h2] at h1
    exact integrable_eval_profile M i h1
  · have e : (fun z => (implementRule M w).t (update z i (τ, θ)) i) = fun _ =>
        (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) τ θ := by
      funext z
      simp only [implementRule, update_self]
    rw [e]
    exact integrable_const _

/-- The payment (ii) of Proposition 11.11 with `T_i(τ̲, θ̲)` such that the lowest ex ante type has
the expected utility zero. -/
def HasOptimalPayments (A : SeqAuction ι) (M : ι → SeqModel) : Prop :=
  ∀ i, ∀ τ ∈ (M i).anteSet, ∀ θ ∈ (M i).postSet, (A.interim M i).t τ θ =
    (M i).fee (A.interim M i).q ((M i).zeroRent (A.interim M i).q) τ +
      θ * (A.interim M i).q τ θ - ∫ x in (M i).lo..θ, (A.interim M i).q τ x

/-- "`T_i(τ̲, θ̲)` is pinned down by the condition that the expected utility of the lowest type is
zero" (Börgers, p. 227). -/
theorem claim_11_2_many_pinned_down (hA : A.IsFeasible M) (hM : ∀ i, (M i).IsSmooth (C i)) :
    (∀ i, (A.interim M i).U (M i) (M i).ante.lo = 0) ↔ A.HasOptimalPayments M := by
  refine forall_congr' fun i => ?_
  obtain ⟨h1, -, -⟩ := interim_unit hA.alloc hA.meas i
  have h2 := proposition_11_5 (hM i) h1 (hA.ic i)
  have hlo := (M i).ante_lo_mem
  have hU := (hA.ic i).1.Uhat_eq h1 hlo (M i).ante.lo
  change (A.interim M i).U (M i) (M i).ante.lo = _ at hU
  have hz : (A.interim M i).U (M i) (M i).ante.lo = (M i).zeroRent (A.interim M i).q -
      (A.interim M i).t (M i).ante.lo (M i).lo := by
    rw [hU, SeqModel.zeroRent, SeqMechanism.u]
    ring
  constructor
  · intro h τ hτ θ hθ
    rw [h2 τ hτ θ hθ, show (A.interim M i).t (M i).ante.lo (M i).lo =
      (M i).zeroRent (A.interim M i).q by linarith]
  · intro h
    have h3 := h _ hlo _ (M i).lo_mem
    have h4 : ((M i).implement (A.interim M i).q ((M i).zeroRent (A.interim M i).q)).t
      (M i).ante.lo (M i).lo = _ := SeqModel.implement_t_lowest _ _
    rw [hz, h3]
    exact sub_eq_zero.2 h4.symm

/-- **An optimal mechanism** (Börgers, pp. 226-227). Under Assumption 11.2 the rule of p. 226 with
ties broken in favour of the smaller number, with the payments (ii), is optimal. -/
theorem claim_11_2_many_optimal_exists (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M) :
    (implementRule M topAlloc).IsOptimal M ∧
      (implementRule M topAlloc).revenue M = maxRevenue M := by
  obtain ⟨h1, h2⟩ := claim_11_2_many_implementable topAlloc_isRule hM hr
  have h3 := ((h1.revenue_le hM).2).2
    ⟨h2, Filter.Eventually.of_forall fun z => topAlloc_optimal _⟩
  exact ⟨⟨h1, fun A' hA' => h3 ▸ (hA'.revenue_le hM).1⟩, h3⟩

/-- **Proposition 11.11, the exact form** (Börgers, pp. 226-227, corrected). Under Assumption 11.2 a
mechanism is optimal among all incentive compatible and individually rational mechanisms iff it is
one of them, with probability one it maximises `∑ ψ_i(τ_i, θ_i) q_i(τ, θ)` over `Δ`, and the
expected payments are given by (ii). -/
theorem proposition_11_11_iff (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M) :
    A.IsOptimal M ↔ A.IsFeasible M ∧
      (∀ᵐ z ∂profileLaw M, PointwiseOptAlloc (virtual M z) (A.q z)) ∧ A.HasOptimalPayments M := by
  refine and_congr_right fun hA => ?_
  obtain ⟨h1, h2⟩ := claim_11_2_many_optimal_exists hM hr
  rw [and_comm, ← claim_11_2_many_pinned_down hA hM, ← (hA.revenue_le hM).2]
  refine ⟨fun h => le_antisymm (hA.revenue_le hM).1 (h2 ▸ h _ h1.1), fun h A' hA' => ?_⟩
  rw [h]
  exact (hA'.revenue_le hM).1

/-! ### Ties have probability zero under strict monotonicity -/

/-- If `ψ(τ, ·)` is strictly increasing, then `ψ` takes every value with probability zero. -/
theorem ae_virt_ne_of_strict {M : SeqModel} {C : ℝ}
    (hs : M.IsStrictRegular) (hM : M.IsSmooth C) (v : ℝ) :
    ∀ᵐ x ∂M.law, M.virt x.1 x.2 ≠ v := by
  rw [M.ae_law_iff]
  have hn : NullMeasurableSet {x : ℝ × ℝ | M.virt x.1 x.2 = v} M.rect :=
    nullMeasurableSet_eq_fun hM.aestronglyMeasurable_virt.aemeasurable aemeasurable_const
  obtain ⟨t, hts, htm, hte⟩ := hn.exists_measurable_subset_ae_eq
  refine measure_eq_zero_iff_ae_notMem.1 ((measure_congr hte).symm.trans ?_)
  rw [SeqModel.rect, Measure.measure_prod_null htm]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  change (volume.restrict M.postSet) (Prod.mk τ ⁻¹' t) = 0
  rw [Measure.restrict_apply (measurable_prodMk_left htm)]
  refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
  exact (hs τ hτ).injOn hx.2 hy.2 ((hts hx.1).trans (hts hy.1).symm)

/-- **Ties have probability zero** if every `ψ_i(τ_i, ·)` is strictly increasing. -/
theorem claim_11_2_many_no_ties (hM : ∀ i, (M i).IsSmooth (C i))
    (hs : ∀ i, (M i).IsStrictRegular) : ∀ᵐ z ∂profileLaw M,
      (∀ i j, i ≠ j → virtual M z i ≠ virtual M z j) ∧ ∀ i, virtual M z i ≠ 0 := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  have := isProbabilityMeasure_profileLaw M
  refine Filter.Eventually.and (ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_)
    (ae_all_iff.2 fun i => ?_)
  · by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun z h => absurd hij h
    have hn : NullMeasurableSet {z | virtual M z i = virtual M z j} (profileLaw M) :=
      nullMeasurableSet_eq_fun (integrable_virtual hM i).2.aemeasurable
        (integrable_virtual hM j).2.aemeasurable
    obtain ⟨t, hts, htm, hte⟩ := hn.exists_measurable_subset_ae_eq
    have h0 : profileLaw M t = 0 := by
      have h1 := (measurePreserving_update_pi (fun j => (M j).law) i).comp
        (Measure.measurePreserving_swap (μ := profileLaw M) (ν := (M i).law))
      change MeasurePreserving _ _ (profileLaw M) at h1
      rw [← h1.measure_preimage htm.nullMeasurableSet,
        Measure.measure_prod_null (h1.measurable htm)]
      refine Filter.Eventually.of_forall fun z => ?_
      refine measure_mono_null (fun x hx => ?_)
        (measure_eq_zero_iff_ae_notMem.2 ((ae_virt_ne_of_strict (hs i) (hM i) (virtual M z j))))
      have h2 : virtual M (update z i x) i = virtual M (update z i x) j := hts hx
      rw [virtual_update, update_self, update_of_ne (Ne.symm hij)] at h2
      exact h2
    have h3 := measure_eq_zero_iff_ae_notMem.1 ((measure_congr hte).symm.trans h0)
    filter_upwards [h3] with z hz _ using hz
  · exact (measurePreserving_eval (fun j => (M j).law) i).quasiMeasurePreserving.ae
      (ae_virt_ne_of_strict (hs i) (hM i) 0)

/-- **Proposition 11.11** (Börgers, pp. 226-227). Suppose that Assumption 11.2 holds and that every
`ψ_i(τ_i, ·)` is strictly increasing. An incentive compatible and individually rational mechanism is
optimal iff
(i) with probability one `q_i(τ, θ) = 1` if `ψ_i > 0` and `ψ_i > ψ_j` for all `j ≠ i`, and
`q_i(τ, θ) = 0` otherwise, and
(ii) the expected payments are `T_i(τ_i, θ_i) = T_i0(τ_i) + θ_i Q_i(τ_i, θ_i) - ∫ Q_i(τ_i, x) dx`,
with the lowest type's expected utility equal to zero. -/
theorem proposition_11_11 (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M)
    (hs : ∀ i, (M i).IsStrictRegular) (hA : A.IsFeasible M) :
    A.IsOptimal M ↔ (∀ᵐ z ∂profileLaw M, ∀ i, A.q z i = strictAlloc (virtual M z) i) ∧
      A.HasOptimalPayments M := by
  rw [proposition_11_11_iff hM hr, and_iff_right hA]
  refine and_congr_left fun _ => Filter.eventually_congr ?_
  filter_upwards [claim_11_2_many_no_ties hM hs] with z hz
  rw [pointwiseOpt_unique hz.1 hz.2, funext_iff]

end SeqAuction

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 11.11 as printed, and the special case of the handicap auction

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.3 (pp. 226-227).

* `claim_11_2_many_instance`: two buyers of the type `linModel a` satisfy all hypotheses of
  Proposition 11.11.
* `proposition_11_11_printed_false`: the "only if" fails for single profiles of types.
* `SeqModel.shift`, `proposition_11_11_ties_printed_false`: the "if" fails if virtual valuations are
  only weakly increasing: the rule (i) keeps the good at ties, which can have positive probability.
* `claim_11_2_handicap_printed_false`: the special case of p. 227, in which
  `(∂F_i/∂τ_i)/f_i` does not depend on `θ_i`, cannot occur under the assumptions of p. 224. The
  handicap auction for models in which it does occur is in `SeqAuctionHandicap`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Function MWG.MechanismDesign

namespace SeqAuction

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : SeqAuction ι} {M : ι → SeqModel}

/-- A change of the allocation rule that no buyer notices, whatever her type is, except with
probability zero, changes neither feasibility nor the revenue. -/
theorem IsFeasible.congr (hA : A.IsFeasible M) {q' : (ι → ℝ × ℝ) → ι → ℝ}
    (h1 : ∀ z ∈ profileSet M, FeasAlloc (q' z)) (h2 : ∀ᵐ z ∂profileLaw M, q' z = A.q z)
    (h3 : ∀ i x, ∀ᵐ z ∂profileLaw M, q' (update z i x) = A.q (update z i x)) :
    (⟨q', A.t⟩ : SeqAuction ι).IsFeasible M ∧
      (∀ i, (⟨q', A.t⟩ : SeqAuction ι).interim M i = A.interim M i) ∧
      (⟨q', A.t⟩ : SeqAuction ι).revenue M = A.revenue M := by
  have hi : ∀ i, (⟨q', A.t⟩ : SeqAuction ι).interim M i = A.interim M i := fun i => by
    have : ((⟨q', A.t⟩ : SeqAuction ι).interim M i).q = (A.interim M i).q := by
      funext τ θ
      refine integral_congr_ae ?_
      filter_upwards [h3 i (τ, θ)] with z hz
      exact congrFun hz i
    change (⟨((⟨q', A.t⟩ : SeqAuction ι).interim M i).q, (A.interim M i).t⟩ : SeqMechanism) = _
    rw [this]
  refine ⟨⟨h1, fun i => (hA.meas i).congr ?_, hA.pay, fun i τ hτ θ hθ =>
    (hA.meas_interim i τ hτ θ hθ).congr ?_, hA.pay_interim, fun i => ?_, fun i => ?_⟩, hi, rfl⟩
  · filter_upwards [h2] with z hz
    exact (congrFun hz i).symm
  · filter_upwards [h3 i (τ, θ)] with z hz
    exact (congrFun hz i).symm
  · rw [hi]
    exact hA.ic i
  · rw [hi]
    exact hA.ir i

omit [LinearOrder ι] in
/-- A single type of a buyer has probability zero. -/
theorem ae_ne_profile (M : ι → SeqModel) (j : ι) (x : ℝ × ℝ) :
    ∀ᵐ z ∂profileLaw M, z j ≠ x := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  have h0 : ∀ᵐ y ∂(M j).law, y ≠ x := by
    have h1 : (M j).law {x} = 0 := by
      refine (M j).law_absolutelyContinuous ?_
      rw [SeqModel.rect, show ({x} : Set (ℝ × ℝ)) = {x.1} ×ˢ {x.2} from
        Set.singleton_prod_singleton.symm, Measure.prod_prod, measure_singleton, zero_mul]
    exact measure_eq_zero_iff_ae_notMem.1 h1
  exact (measurePreserving_eval (fun j => (M j).law) j).quasiMeasurePreserving.ae h0

end SeqAuction

/-- **Instance of the hypotheses of Proposition 11.11**: two buyers whose types have the
distribution `linModel a`. -/
theorem claim_11_2_many_instance {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∀ _i : Fin 2, (linModel a ha).IsSmooth 1) ∧
      Assumption112 (fun _ : Fin 2 => linModel a ha) ∧
      ∀ _i : Fin 2, (linModel a ha).IsStrictRegular :=
  ⟨fun _ => linModel_isSmooth ha, fun _ => linModel_isRegular ha,
    fun _ => linModel_isStrictRegular ha⟩

/-- **The "only if" of Proposition 11.11 is false as printed** (Börgers, p. 226). With two buyers
there is an optimal mechanism that keeps the good at one profile of types at which `ψ_1 > 0` and
`ψ_1 > ψ_2`. So (i) need not hold for all `(τ, θ)`, but only with probability one. -/
theorem proposition_11_11_printed_false {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : SeqAuction (Fin 2), A.IsOptimal (fun _ => linModel a ha) ∧
      ∃ z ∈ profileSet (fun _ : Fin 2 => linModel a ha),
        strictAlloc (SeqAuction.virtual (fun _ => linModel a ha) z) 0 = 1 ∧ A.q z 0 = 0 := by
  classical
  obtain ⟨hM, hr, -⟩ := claim_11_2_many_instance ha
  set M : Fin 2 → SeqModel := fun _ => linModel a ha with hMdef
  obtain ⟨⟨hF, hmax⟩, -⟩ := SeqAuction.claim_11_2_many_optimal_exists (C := fun _ => 1) hM hr
  set A := SeqAuction.implementRule M topAlloc with hA
  set z₀ : Fin 2 → ℝ × ℝ := fun j => if j = 0 then (0, 1) else (0, 0) with hz₀
  set q' : (Fin 2 → ℝ × ℝ) → Fin 2 → ℝ := fun z => if z = z₀ then 0 else A.q z with hq'
  have hne : ∀ z, z ≠ z₀ → q' z = A.q z := fun z hz => ite_eq_right hz
  have h2 : ∀ᵐ z ∂profileLaw M, q' z = A.q z := by
    filter_upwards [SeqAuction.ae_ne_profile M 0 (z₀ 0)] with z hz
    exact hne z fun h => hz (congrFun h 0)
  have h3 : ∀ i x, ∀ᵐ z ∂profileLaw M, q' (update z i x) = A.q (update z i x) := fun i x => by
    obtain ⟨j, hj⟩ := exists_ne i
    filter_upwards [SeqAuction.ae_ne_profile M j (z₀ j)] with z hz
    refine hne _ fun h => hz ?_
    rw [← h, update_of_ne hj]
  obtain ⟨g1, -, g3⟩ := hF.congr (q' := q') (fun z hz => by
    by_cases h : z = z₀
    · rw [hq']
      simp only [h, ↓reduceIte]
      exact ⟨fun _ => le_rfl, by simp⟩
    · rw [hne z h]
      exact hF.alloc z hz) h2 h3
  refine ⟨⟨q', A.t⟩, ⟨g1, fun A' hA' => g3 ▸ hmax A' hA'⟩, z₀, fun j => ?_, ?_, ?_⟩
  · have e1 : (0 : ℝ) ∈ (linModel a ha).anteSet := ⟨le_rfl, zero_le_one⟩
    by_cases hj : j = 0
    · simp only [hz₀, hj, ↓reduceIte]
      exact ⟨e1, (linModel a ha).hi_mem⟩
    · simp only [hz₀, hj, ↓reduceIte]
      exact ⟨e1, (linModel a ha).lo_mem⟩
  · have v0 : SeqAuction.virtual M z₀ 0 = 1 := (linModel a ha).virt_hi 0
    have v1 : SeqAuction.virtual M z₀ 1 = 0 := (linModel a ha).virt_lo 0
    refine ite_eq_left ⟨by rw [v0]; exact zero_lt_one, fun j hj => ?_⟩
    have : j = 1 := by omega
    rw [this, v0, v1]
    exact zero_lt_one
  · change (if z₀ = z₀ then (0 : Fin 2 → ℝ) else A.q z₀) 0 = 0
    simp

/-! ### Ties with positive probability -/

/-- The model `M` with `d` added to every valuation. -/
def SeqModel.shift (M : SeqModel) (d : ℝ) (hd : 0 ≤ d) : SeqModel where
  ante := M.ante
  lo := M.lo + d
  hi := M.hi + d
  lo_nonneg := add_nonneg M.lo_nonneg hd
  lo_lt_hi := by linarith [M.lo_lt_hi]
  dens τ θ := M.dens τ (θ - d)
  measurable_dens := M.measurable_dens.comp
    (measurable_fst.prodMk (measurable_snd.sub_const d))
  dens_pos := fun τ θ h => M.dens_pos τ _ ⟨by linarith [h.1], by linarith [h.2]⟩
  dens_eq_zero := fun τ θ h => M.dens_eq_zero τ _ fun h' =>
    h ⟨by linarith [h'.1], by linarith [h'.2]⟩
  integral_dens := fun τ => by
    rw [intervalIntegral.integral_comp_sub_right (fun x => M.dens τ x), add_sub_cancel_right,
      add_sub_cancel_right]
    exact M.integral_dens τ

namespace SeqModel

variable {M : SeqModel} {d : ℝ} (hd : 0 ≤ d)

theorem shift_F (τ θ : ℝ) : (M.shift d hd).F τ θ = M.F τ (θ - d) := by
  change ∫ x in M.lo + d..θ, M.dens τ (x - d) = _
  rw [intervalIntegral.integral_comp_sub_right (fun x => M.dens τ x), add_sub_cancel_right]
  rfl

theorem shift_dF (τ θ : ℝ) : (M.shift d hd).dF τ θ = M.dF τ (θ - d) := by
  change derivWithin (fun s => (M.shift d hd).F s θ) M.anteSet τ = _
  simp only [shift_F]
  rfl

theorem shift_virt (τ θ : ℝ) : (M.shift d hd).virt τ θ = M.virt τ (θ - d) + d := by
  rw [virt, virt, shift_dF]
  change θ + (1 - M.ante.cdf τ) / M.ante.dens τ * (M.dF τ (θ - d) / M.dens τ (θ - d)) = _
  ring

theorem shift_mem {θ : ℝ} (h : θ ∈ (M.shift d hd).postSet) : θ - d ∈ M.postSet := by
  have h1 : M.lo + d ≤ θ := h.1
  have h2 : θ ≤ M.hi + d := h.2
  constructor <;> linarith

theorem shift_isSmooth {C : ℝ} (h : M.IsSmooth C) : (M.shift d hd).IsSmooth C := by
  refine ⟨fun θ hθ => ?_, fun τ hτ θ hθ => ?_, fun τ hτ θ hθ => ?_⟩
  · simp only [shift_F]
    exact h.diff _ (shift_mem hd hθ)
  · rw [shift_dF]
    exact h.bound τ hτ _ (shift_mem hd hθ)
  · rw [shift_dF]
    have h1 : M.lo + d < θ := hθ.1
    have h2 : θ < M.hi + d := hθ.2
    exact h.fosd τ hτ _ ⟨by linarith, by linarith⟩

theorem shift_isStrictFOSD (h : M.IsStrictFOSD) : (M.shift d hd).IsStrictFOSD := by
  intro τ hτ θ hθ
  rw [shift_dF]
  have h1 : M.lo + d < θ := hθ.1
  have h2 : θ < M.hi + d := hθ.2
  exact h τ hτ _ ⟨by linarith, by linarith⟩

theorem shift_isPrinted {C : ℝ} (h : M.IsPrinted C) : (M.shift d hd).IsPrinted C := by
  refine ⟨shift_isSmooth hd h.smooth, shift_isStrictFOSD hd h.strict, fun θ hθ => ?_,
    fun θ hθ => h.dens_diff _ (shift_mem hd hθ), fun θ hθ => h.dens_cont _ (shift_mem hd hθ),
    fun τ hτ θ hθ => h.dens_bound τ hτ _ (shift_mem hd hθ)⟩
  simp only [shift_dF]
  exact h.continuous_dF _ (shift_mem hd hθ)

theorem shift_isRegular (h : M.IsRegular) : (M.shift d hd).IsRegular := by
  refine ⟨fun τ hτ θ hθ θ' hθ' hle => ?_, fun θ hθ τ hτ τ' hτ' hle => ?_⟩
  · rw [shift_virt, shift_virt]
    exact add_le_add (h.1 τ hτ (shift_mem hd hθ) (shift_mem hd hθ') (by linarith)) le_rfl
  · beta_reduce
    rw [shift_virt, shift_virt]
    exact add_le_add (h.2 _ (shift_mem hd hθ) hτ hτ' hle) le_rfl

end SeqModel

/-- **The "if" of Proposition 11.11 is false as printed** (Börgers, p. 226), because of ties. Let
the two buyers have the types of `tieModel` with `1` added to the valuations. This model satisfies
all assumptions of p. 224 and Assumption 11.2. The rule (i), with the payments (ii), is incentive
compatible and individually rational, but not optimal: with positive probability both virtual
valuations equal `1`, and the rule keeps the good. -/
theorem proposition_11_11_ties_printed_false : ∃ M : SeqModel, M.IsPrinted 1 ∧
    Assumption112 (fun _ : Fin 2 => M) ∧ ∃ A : SeqAuction (Fin 2),
      A.IsFeasible (fun _ => M) ∧
      (∀ z i, A.q z i = strictAlloc (SeqAuction.virtual (fun _ => M) z) i) ∧
      A.HasOptimalPayments (fun _ => M) ∧ ¬A.IsOptimal fun _ => M := by
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  set M := tieModel.shift 1 h1 with hMdef
  have hP : M.IsPrinted 1 := SeqModel.shift_isPrinted h1 tieModel_isPrinted
  have hr : Assumption112 (fun _ : Fin 2 => M) := fun _ =>
    SeqModel.shift_isRegular h1 tieModel_isRegular
  have hM : ∀ _i : Fin 2, M.IsSmooth 1 := fun _ => hP.smooth
  have hp := M.isProbabilityMeasure_law
  obtain ⟨hF, hU⟩ := SeqAuction.claim_11_2_many_implementable (C := fun _ => 1)
    (strictAlloc_isRule (ι := Fin 2)) hM hr
  refine ⟨M, hP, hr, SeqAuction.implementRule (fun _ => M) strictAlloc, hF, fun _ _ => rfl,
    (SeqAuction.claim_11_2_many_pinned_down (C := fun _ => 1) hF hM).1 hU, fun hopt => ?_⟩
  have hae := ((SeqAuction.proposition_11_11_iff (C := fun _ => 1) hM hr).1 hopt).2.1
  set S : Set (ℝ × ℝ) := Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 1 (3 / 2) with hS
  have hS0 : M.law S ≠ 0 := by
    refine M.law_rectangle_ne_zero le_rfl (by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      (show (0 : ℝ) + 1 ≤ 1 by norm_num) (by norm_num) (show (3 / 2 : ℝ) ≤ 1 + 1 by norm_num)
  have hne : profileLaw (fun _ : Fin 2 => M) (Set.pi Set.univ fun _ => S) ≠ 0 := by
    rw [profileLaw, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => hS0
  obtain ⟨z, hz, hz'⟩ := ((frequently_ae_mem_iff.2 hne).and_eventually hae).exists
  have hv : ∀ i, SeqAuction.virtual (fun _ : Fin 2 => M) z i = 1 := fun i => by
    have h2 := hz i (Set.mem_univ _)
    have h3 : (z i).1 ∈ Set.Icc (0 : ℝ) 1 := ⟨h2.1.1.le, by linarith [h2.1.2]⟩
    have h4 : (z i).2 - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩
    change M.virt (z i).1 (z i).2 = 1
    rw [hMdef, SeqModel.shift_virt, tieModel_virt h3 h4, ite_eq_left (by linarith [h2.2.2]),
      ite_eq_left h2.1.2.le, zero_add]
  have h5 : ∀ i, strictAlloc (SeqAuction.virtual (fun _ : Fin 2 => M) z) i = 0 := fun i => by
    refine ite_eq_right fun h => ?_
    obtain ⟨j, hj⟩ := exists_ne i
    have := h.2 j hj
    rw [hv, hv] at this
    exact lt_irrefl _ this
  have h6 := hz'.2 (fun i => if i = 0 then 1 else 0)
    ⟨fun i => by beta_reduce; split_ifs <;> norm_num, by simp⟩
  have h7 : ∀ i, (SeqAuction.implementRule (fun _ : Fin 2 => M) strictAlloc).q z i = 0 := h5
  simp only [hv, h7] at h6
  norm_num at h6

/-! ### The special case of p. 227 -/

/-- **The special case of the handicap auction is empty** (Börgers, p. 227). The book considers the
case that `(∂F_i(θ_i|τ_i)/∂τ_i)/f_i(θ_i|τ_i)` is equal to some `φ_i(τ_i)` that does not depend on
`θ_i`. Under the assumptions of p. 224, in particular that the support of `θ_i` is the same bounded
interval for all `τ_i`, this is impossible: such a family of distributions would move with `τ_i`.

The proof uses `E(τ) = ∫ exp(λ(θ - θ̄)) f(θ|τ) dθ ≤ 1`. The special case implies that
`E(τ̄) = E(τ̲) exp(λ Δ)`, where `Δ > 0` is the difference between the expected valuations of the two
types, and this is larger than `1` for large `λ`. -/
theorem claim_11_2_handicap_printed_false {M : SeqModel} {C : ℝ} (hM : M.IsSmooth C)
    (hs : M.IsStrictFOSD) : ¬∃ φ : ℝ → ℝ, ∀ τ ∈ M.anteSet, ∀ θ ∈ Set.Ioo M.lo M.hi,
      M.dF τ θ / M.dens τ θ = φ τ := by
  rintro ⟨φ, hφ⟩
  have hlh := M.lo_lt_hi
  have hae : ∀ τ ∈ M.anteSet, ∀ p : ℝ → ℝ,
      M.marg p τ = -φ τ * ∫ θ in M.lo..M.hi, p θ * M.dens τ θ := fun τ hτ p => by
    rw [SeqModel.marg, neg_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le hlh.le fun θ hθ => ?_
    have h1 := M.dens_pos τ θ (Set.Ioo_subset_Icc_self hθ)
    have h2 := (div_eq_iff h1.ne').1 (hφ τ hτ θ hθ)
    change p θ * M.dF τ θ = φ τ * (p θ * M.dens τ θ)
    rw [h2]
    ring
  have hone : M.IsRule fun _ => 1 := ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => by simp⟩
  have hm1 : ∀ τ ∈ M.anteSet, M.marg (fun _ => 1) τ = -φ τ := fun τ hτ => by
    rw [hae τ hτ]
    simp only [one_mul]
    rw [M.integral_dens, mul_one]
  have hφneg : ∀ τ ∈ M.anteSet, φ τ < 0 := fun τ hτ => by
    have hmid : (M.lo + M.hi) / 2 ∈ Set.Ioo M.lo M.hi := ⟨by linarith, by linarith⟩
    rw [← hφ τ hτ _ hmid]
    exact div_neg_of_neg_of_pos (hs τ hτ _ hmid) (M.dens_pos τ _ (Set.Ioo_subset_Icc_self hmid))
  have hcont : ∀ p, M.IsRule p → ContinuousOn (M.surplus p) M.anteSet := fun p hp => by
    have hL : LipschitzOnWith (C * (M.hi - M.lo)).toNNReal (M.surplus p) M.anteSet := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (hM.abs_surplus_sub_le hp hx hy).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
    exact hL.continuousOn
  set a := M.ante.lo with ha
  set b := M.ante.hi with hb
  have hab : a < b := M.ante.lo_lt_hi
  set S₀ := M.surplus fun _ => 1 with hS₀
  set Δ := S₀ b - S₀ a with hΔ
  have hΔpos : 0 < Δ := by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope S₀ (M.marg fun _ => 1) hab (hcont _ hone)
      fun x hx => hM.hasDerivAt_surplus hone hx
    rw [hm1 c (Set.Ioo_subset_Icc_self hc), eq_div_iff (sub_pos.2 hab).ne'] at he
    rw [hΔ, ← he]
    exact mul_pos (neg_pos.2 (hφneg c (Set.Ioo_subset_Icc_self hc))) (sub_pos.2 hab)
  -- the exponential moments
  have key : ∀ l : ℝ, 0 < l →
      (∫ θ in M.lo..M.hi, Real.exp (l * (θ - M.hi)) * M.dens b θ) =
        (∫ θ in M.lo..M.hi, Real.exp (l * (θ - M.hi)) * M.dens a θ) * Real.exp (l * Δ) := by
    intro l hl
    set p : ℝ → ℝ := fun θ => Real.exp (l * (θ - M.hi)) with hp
    have hprule : M.IsRule p := by
      refine ⟨fun x _ y _ h => Real.exp_le_exp.2 ?_, fun x hx => ⟨(Real.exp_pos _).le, ?_⟩⟩
      · exact mul_le_mul_of_nonneg_left (by linarith) hl.le
      · exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith [hx.2]))
    have hprim : ∀ θ, ∫ x in M.lo..θ, p x = (p θ - p M.lo) / l := fun θ => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => p x / l)
        (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      · ring
      · have h1 := (((hasDerivAt_id' x).sub_const M.hi).const_mul l).exp.div_const l
        refine h1.congr_deriv ?_
        rw [mul_one, mul_div_assoc, div_self hl.ne', mul_one]
    set W : ℝ → ℝ := fun τ => ∫ θ in M.lo..M.hi, p θ * M.dens τ θ with hW
    have hWs : ∀ τ, W τ = l * M.surplus p τ + p M.lo := fun τ => by
      have i1 : IntervalIntegrable (fun θ => p θ * M.dens τ θ) volume M.lo M.hi :=
        (M.intervalIntegrable_dens τ _ _).continuousOn_mul (by fun_prop)
      have i2 := (M.intervalIntegrable_dens τ M.lo M.hi).const_mul (p M.lo)
      have e : ∀ θ, (p θ - p M.lo) / l * M.dens τ θ =
          l⁻¹ * (p θ * M.dens τ θ - p M.lo * M.dens τ θ) := fun θ => by
        field_simp
      rw [SeqModel.surplus_eq hprule]
      simp only [hprim, e]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, M.integral_dens, ← mul_assoc, mul_inv_cancel₀ hl.ne']
      ring
    have hd : ∀ τ ∈ Set.Ioo a b, HasDerivAt (fun τ => W τ * Real.exp (-(l * S₀ τ))) 0 τ := by
      intro τ hτ
      have hτ' : τ ∈ M.anteSet := Set.Ioo_subset_Icc_self hτ
      have h1 : HasDerivAt W (l * M.marg p τ) τ := by
        have := ((hM.hasDerivAt_surplus hprule hτ).const_mul l).add_const (p M.lo)
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hWs)
      have h2 : HasDerivAt S₀ (M.marg (fun _ => 1) τ) τ := hM.hasDerivAt_surplus hone hτ
      have h3 := h1.mul (h2.const_mul l).neg.exp
      refine h3.congr_deriv ?_
      rw [hm1 τ hτ', hae τ hτ' p]
      change l * (-φ τ * W τ) * _ + _ = _
      ring
    have hc : ContinuousOn (fun τ => W τ * Real.exp (-(l * S₀ τ))) (Set.Icc a b) := by
      refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn
        ((hcont _ hone).const_mul l).neg)
      exact (((hcont p hprule).const_mul l).add continuousOn_const).congr fun τ _ => hWs τ
    obtain ⟨c, -, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hab hc hd
    have h4 : W b * Real.exp (-(l * S₀ b)) = W a * Real.exp (-(l * S₀ a)) := by
      have := (div_eq_zero_iff.1 he.symm).resolve_right (sub_pos.2 hab).ne'
      linarith
    change W b = W a * Real.exp (l * Δ)
    have h5 : Real.exp (l * Δ) = Real.exp (-(l * S₀ a)) * Real.exp (l * S₀ b) := by
      rw [← Real.exp_add]
      congr 1
      rw [hΔ]
      ring
    rw [h5, ← mul_assoc, ← h4, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- a lower bound for the lowest type
  set x₀ := max M.lo (M.hi - Δ / 2) with hx₀
  have hx1 : x₀ < M.hi := max_lt hlh (by linarith)
  have hx2 : M.lo ≤ x₀ := le_max_left _ _
  have hx3 : M.hi - Δ / 2 ≤ x₀ := le_max_right _ _
  set P := ∫ θ in x₀..M.hi, M.dens a θ with hP
  have hPpos : 0 < P := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (M.intervalIntegrable_dens a M.lo x₀) (M.intervalIntegrable_dens a x₀ M.hi)
    have h2 := M.strictMonoOn_F a ⟨hx2, hx1.le⟩ M.hi_mem hx1
    have h3 : M.F a M.hi = 1 := M.F_hi a
    rw [M.integral_dens] at h1
    unfold SeqModel.F at h2 h3
    linarith
  set l := 2 / (P * Δ) with hl
  have hlpos : 0 < l := by positivity
  have hp0 : ∀ θ, 0 ≤ Real.exp (l * (θ - M.hi)) := fun θ => (Real.exp_pos _).le
  have hint : ∀ τ u v, IntervalIntegrable (fun θ => Real.exp (l * (θ - M.hi)) * M.dens τ θ)
      volume u v := fun τ u v =>
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul (by fun_prop)
  have h1 : Real.exp (-(l * Δ / 2)) * P ≤
      ∫ θ in M.lo..M.hi, Real.exp (l * (θ - M.hi)) * M.dens a θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a M.lo x₀) (hint a x₀ M.hi), hP,
      ← intervalIntegral.integral_const_mul]
    refine le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg hx2 fun θ _ =>
      mul_nonneg (hp0 θ) (M.dens_nonneg a θ)) ?_
    refine intervalIntegral.integral_mono_on hx1.le
      ((M.intervalIntegrable_dens a _ _).const_mul _) (hint a _ _) fun θ hθ => ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (M.dens_nonneg a θ)
    have := mul_le_mul_of_nonneg_left (hx3.trans hθ.1) hlpos.le
    linarith
  have h2 : ∫ θ in M.lo..M.hi, Real.exp (l * (θ - M.hi)) * M.dens b θ ≤ 1 := by
    rw [← M.integral_dens b]
    refine intervalIntegral.integral_mono_on hlh.le (hint b _ _)
      (M.intervalIntegrable_dens b _ _) fun θ hθ => ?_
    refine mul_le_of_le_one_left (M.dens_nonneg b θ) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonneg_of_nonpos hlpos.le (by linarith [hθ.2])
  rw [key l hlpos] at h2
  have h3 := (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (l * Δ)).le).trans h2
  have h4 : Real.exp (-(l * Δ / 2)) * P * Real.exp (l * Δ) = P * Real.exp (l * Δ / 2) := by
    rw [mul_comm (Real.exp _) P, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h5 := Real.add_one_le_exp (l * Δ / 2)
  have h6 : P * (l * Δ / 2) = 1 := by
    rw [hl]
    field_simp
  have h7 := mul_le_mul_of_nonneg_left h5 hPpos.le
  rw [h4] at h3
  linarith

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The handicap auction

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.3 (p. 227).

The book considers the special case that `(∂F_i(θ_i|τ_i)/∂τ_i)/f_i(θ_i|τ_i) = φ_i(τ_i)` does not
depend on `θ_i`. With a common bounded support this is impossible
(`claim_11_2_handicap_printed_false`). It holds if the distribution of the valuation moves with the
ex ante type, `θ_i = a_i(τ_i) + ω_i` with `ω_i` independent of `τ_i`; then `φ_i = -a_i'`
(`claim_11_2_handicap_location`). This module proves the book's claims for this model.

* `HandicapBuyer`, `HandicapBuyer.premium`: the model, and the premium
  `p_i(τ_i) = -(1 - G_i(τ_i))/g_i(τ_i) φ_i(τ_i)`.
* `claim_11_2_handicap_dominant`: in the second round it is weakly dominant to bid the valuation
  minus the premium.
* `claim_11_2_handicap_equilibrium`: with the fee `handicapFee` it is optimal for every type `τ_i`
  to buy the premium `p_i(τ_i)`, also in combination with any bids in the second round.
* `claim_11_2_handicap_optimal`: the outcome is the optimal allocation rule, and no mechanism that
  is incentive compatible and individually rational has a higher expected revenue.

The second round has the reserve price zero for the bids: a buyer whose valuation is below her
premium does not buy. The book says "without reserve price", but if negative bids could win, then
the good would be sold although all virtual valuations are negative.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Function MWG.MechanismDesign

/-! ### The second round -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The price in the second-price auction with the bids `b` for buyer `i`, if she wins: the highest
bid of the others, or zero if this is negative. -/
noncomputable def rivalBid (b : ι → ℝ) (i : ι) : ℝ :=
  ((Finset.univ.erase i).sup fun j => (b j).toNNReal : NNReal)

theorem rivalBid_nonneg (b : ι → ℝ) (i : ι) : 0 ≤ rivalBid b i := NNReal.coe_nonneg _

theorem le_rivalBid (b : ι → ℝ) {i j : ι} (h : j ≠ i) : b j ≤ rivalBid b i := by
  refine (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 ?_)
  exact Finset.le_sup (f := fun j => (b j).toNNReal)
    (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)

theorem rivalBid_le {b : ι → ℝ} {i : ι} {x : ℝ} (hx : 0 ≤ x) (h : ∀ j, j ≠ i → b j ≤ x) :
    rivalBid b i ≤ x := by
  rw [rivalBid, ← Real.coe_toNNReal x hx, NNReal.coe_le_coe]
  exact Finset.sup_le fun j hj => Real.toNNReal_le_toNNReal (h j (Finset.ne_of_mem_erase hj))

theorem rivalBid_update (b : ι → ℝ) (i : ι) (x : ℝ) : rivalBid (update b i x) i = rivalBid b i := by
  unfold rivalBid
  congr 1
  refine Finset.sup_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

theorem measurable_rivalBid (i : ι) : Measurable fun b : ι → ℝ => rivalBid b i := by
  have h : ∀ s : Finset ι, Measurable fun b : ι → ℝ => s.sup fun j => (b j).toNNReal := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact measurable_const
    | insert a s _ ih =>
      simp only [Finset.sup_insert]
      exact (measurable_pi_apply a).real_toNNReal.sup ih
  exact (h _).coe_nnreal_real

theorem topAlloc_mem (b : ι → ℝ) (i : ι) : topAlloc b i ∈ Set.Icc (0 : ℝ) 1 :=
  SeqAuction.unit_of_feas (topAlloc_optimal b).1 i

/-- **Bidding the valuation is weakly dominant** (Börgers, p. 227). A buyer who has acquired the
premium `p` and wins pays the second highest bid and `p`. Her effective valuation is `θ - p`.
Whatever the bids `b` of the others are, no bid `x` gives her more than the bid `θ - p`, which
gives her `max(θ - p - r, 0)`, where `r` is the price. -/
theorem claim_11_2_handicap_dominant (b : ι → ℝ) (i : ι) (θ p : ℝ) :
    topAlloc (update b i (θ - p)) i * (θ - p - rivalBid b i) = max (θ - p - rivalBid b i) 0 ∧
      ∀ x, topAlloc (update b i x) i * (θ - p - rivalBid b i) ≤
        topAlloc (update b i (θ - p)) i * (θ - p - rivalBid b i) := by
  have h1 : topAlloc (update b i (θ - p)) i * (θ - p - rivalBid b i) =
      max (θ - p - rivalBid b i) 0 := by
    have hr := rivalBid_nonneg b i
    unfold topAlloc
    simp only [update_self]
    split_ifs with h
    · rw [one_mul, max_eq_left]
      refine sub_nonneg.2 (rivalBid_le h.1.le fun j hj => ?_)
      have := h.2 j hj
      rw [update_of_ne hj] at this
      rcases this with h2 | h2
      · exact h2.le
      · exact h2.1.le
    · rw [zero_mul, max_eq_right]
      by_contra hc
      push Not at hc
      refine h ⟨by linarith, fun j hj => Or.inl ?_⟩
      rw [update_of_ne hj]
      linarith [le_rivalBid b hj]
  refine ⟨h1, fun x => h1 ▸ ?_⟩
  have h2 := topAlloc_mem (update b i x) i
  rcases le_total (θ - p - rivalBid b i) 0 with h | h
  · rw [max_eq_right h]
    exact mul_nonpos_of_nonneg_of_nonpos h2.1 h
  · rw [max_eq_left h]
    exact mul_le_of_le_one_left h h2.2

/-! ### The model -/

/-- **A buyer whose valuation is `θ = a(τ) + ω`** (Börgers, p. 227). The ex ante type `τ` has the
distribution `ante`; the shock `ω` is independent of `τ`, bounded, and has the distribution
`noise`; `loc = a` is increasing with the bounded derivative `dloc = a'`. -/
structure HandicapBuyer where
  ante : TypeDensity
  noise : Measure ℝ
  prob : IsProbabilityMeasure noise
  bound : ℝ
  noise_bound : ∀ᵐ ω ∂noise, |ω| ≤ bound
  loc : ℝ → ℝ
  dloc : ℝ → ℝ
  lip : ℝ
  measurable_loc : Measurable loc
  measurable_dloc : Measurable dloc
  hasDerivAt_loc : ∀ τ ∈ Set.Icc ante.lo ante.hi, HasDerivAt loc (dloc τ) τ
  dloc_mem : ∀ τ ∈ Set.Icc ante.lo ante.hi, dloc τ ∈ Set.Icc 0 lip

namespace HandicapBuyer

/-- **The premium** `p(τ) = -(1 - G(τ))/g(τ) φ(τ)` with `φ = -a'` (Börgers, p. 227). -/
noncomputable def premium (B : HandicapBuyer) (τ : ℝ) : ℝ :=
  (1 - B.ante.cdf τ) / B.ante.dens τ * B.dloc τ

/-- Assumption 11.2 for this model: the virtual valuation `θ - p(τ)` is increasing in `τ` for given
`θ`, that is, the premium is decreasing. -/
def IsRegular (B : HandicapBuyer) : Prop :=
  AntitoneOn B.premium (Set.Icc B.ante.lo B.ante.hi)

/-- The buyer as a buyer with an additional signal `ω`. -/
def signal (B : HandicapBuyer) : SignalModel where
  ante := B.ante
  noise := B.noise
  prob := B.prob
  supp := {ω | |ω| ≤ B.bound}
  supp_ae := B.noise_bound
  val τ ω := B.loc τ + ω
  slope τ _ := B.dloc τ

variable (B : HandicapBuyer)

/-- **The virtual valuation** is `θ + (1 - G(τ))/g(τ) φ(τ) = θ - p(τ)` (Börgers, p. 227). -/
theorem claim_11_2_handicap_virtual (τ ω : ℝ) :
    B.signal.virt τ ω = B.loc τ + ω - B.premium τ := rfl

theorem monotoneOn_loc : MonotoneOn B.loc (Set.Icc B.ante.lo B.ante.hi) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x hx => (B.hasDerivAt_loc x hx).continuousAt.continuousWithinAt)
    (fun x hx => (B.hasDerivAt_loc x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => (B.dloc_mem x (interior_subset hx)).1

theorem abs_loc_sub_le {τ τ' : ℝ} (hτ : τ ∈ Set.Icc B.ante.lo B.ante.hi)
    (hτ' : τ' ∈ Set.Icc B.ante.lo B.ante.hi) : |B.loc τ - B.loc τ'| ≤ B.lip * |τ - τ'| := by
  refine (convex_Icc B.ante.lo B.ante.hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := B.dloc) (fun x hx => (B.hasDerivAt_loc x hx).hasDerivWithinAt) (fun x hx => ?_) hτ' hτ
  rw [Real.norm_eq_abs, abs_of_nonneg (B.dloc_mem x hx).1]
  exact (B.dloc_mem x hx).2

theorem integrable_noise : Integrable (fun ω : ℝ => ω) B.noise := by
  have := B.prob
  exact Integrable.of_bound measurable_id.aestronglyMeasurable B.bound B.noise_bound

theorem premium_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc B.ante.lo B.ante.hi) : 0 ≤ B.premium τ :=
  mul_nonneg (SignalModel.hazard_nonneg (S := B.signal) hτ) (B.dloc_mem τ hτ).1

/-- The model has the smoothness of `SignalModel.IsSmooth`. -/
theorem signal_isSmooth : B.signal.IsSmooth B.lip := by
  have := B.prob
  have : IsProbabilityMeasure B.signal.noise := B.prob
  have hc : ∀ c : ℝ, ∫ _ω, c ∂B.noise = c := fun c => by
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨fun τ _ => (integrable_const _).add B.integrable_noise, fun τ hτ τ' hτ' => ?_,
    fun τ _ => integrable_const _, fun τ hτ => ?_, fun τ hτ p hp hp1 => ?_, ?_, ?_⟩
  · have e : ∀ ω, |B.signal.val τ ω - B.signal.val τ' ω| = |B.loc τ - B.loc τ'| := fun ω => by
      change |B.loc τ + ω - (B.loc τ' + ω)| = _
      rw [add_sub_add_right_eq_sub]
    simp only [e]
    exact (hc _).le.trans (B.abs_loc_sub_le hτ hτ')
  · refine (hc |B.dloc τ|).le.trans ?_
    rw [abs_of_nonneg (B.dloc_mem τ hτ).1]
    exact (B.dloc_mem τ hτ).2
  · have ip : Integrable p B.noise := Integrable.of_bound hp 1 hp1
    have iω : Integrable (fun ω => ω * p ω) B.noise :=
      B.integrable_noise.mul_bdd (c := 1) hp hp1
    have e : (fun s => ∫ ω, B.signal.val s ω * p ω ∂B.signal.noise) = fun s =>
        B.loc s * (∫ ω, p ω ∂B.noise) + ∫ ω, ω * p ω ∂B.noise := by
      funext s
      rw [← integral_const_mul, ← integral_add (ip.const_mul _) iω]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      change (B.loc s + ω) * p ω = _
      ring
    rw [e]
    have h1 := ((B.hasDerivAt_loc τ (Set.Ioo_subset_Icc_self hτ)).mul_const
      (∫ ω, p ω ∂B.noise)).add_const (∫ ω, ω * p ω ∂B.noise)
    refine h1.congr_deriv ?_
    exact (integral_const_mul _ _).symm
  · exact ((B.measurable_loc.comp measurable_fst).add measurable_snd).aestronglyMeasurable
  · exact (B.measurable_dloc.comp measurable_fst).aestronglyMeasurable

end HandicapBuyer

/-- **The special case of p. 227 with moving supports** (Börgers, p. 227). If `θ = a(τ) + ω` and the
distribution function `H` of `ω` has the derivative `h`, then
`∂F(θ|τ)/∂τ = -a'(τ) f(θ|τ)`: the quotient `(∂F/∂τ)/f` is `φ(τ) = -a'(τ)` for all `θ`. -/
theorem claim_11_2_handicap_location (B : HandicapBuyer) {h : ℝ → ℝ} {τ θ : ℝ}
    (hτ : τ ∈ Set.Icc B.ante.lo B.ante.hi)
    (hH : HasDerivAt (fun x => B.noise.real (Set.Iic x)) (h (θ - B.loc τ)) (θ - B.loc τ)) :
    (∀ s, B.noise.real {ω | B.loc s + ω ≤ θ} = B.noise.real (Set.Iic (θ - B.loc s))) ∧
    HasDerivAt (fun x => B.noise.real {ω | B.loc τ + ω ≤ x}) (h (θ - B.loc τ)) θ ∧
    HasDerivAt (fun s => B.noise.real {ω | B.loc s + ω ≤ θ}) (-B.dloc τ * h (θ - B.loc τ)) τ := by
  have e : ∀ s x, {ω | B.loc s + ω ≤ x} = Set.Iic (x - B.loc s) := fun s x => by
    ext ω
    exact ⟨fun h => by simp only [Set.mem_ofPred_eq] at h; exact Set.mem_Iic.2 (by linarith),
      fun h => by have := Set.mem_Iic.1 h; simp only [Set.mem_ofPred_eq]; linarith⟩
  refine ⟨fun s => by rw [e], ?_, ?_⟩
  · simp only [e]
    exact (hH.comp θ ((hasDerivAt_id' θ).sub_const (B.loc τ))).congr_deriv (mul_one _)
  · simp only [e]
    refine (hH.comp τ ((B.hasDerivAt_loc τ hτ).const_sub θ)).congr_deriv ?_
    ring

/-! ### The first round -/

/-- The signal models of all buyers. -/
def handicapSignals (B : ι → HandicapBuyer) (j : ι) : SignalModel := (B j).signal

/-- The bids `θ_j - p_j(τ_j)` of the buyers if they buy the premia designed for them. They are the
virtual valuations. -/
noncomputable def handicapBids (B : ι → HandicapBuyer) : (ι → ℝ × ℝ) → ι → ℝ :=
  SeqAuction.signalVirtual (handicapSignals B)

/-- The distribution of the own shock and, independently, of the types of all buyers. -/
noncomputable def handicapLaw (B : ι → HandicapBuyer) (i : ι) : Measure (ℝ × (ι → ℝ × ℝ)) :=
  (B i).noise.prod (signalLaw (handicapSignals B))

/-- The probability of winning if the effective valuation is `x + ω`. -/
noncomputable def handicapWin (B : ι → HandicapBuyer) (i : ι) (x : ℝ) : ℝ :=
  ∫ p, topAlloc (update (handicapBids B p.2) i (x + p.1)) i ∂handicapLaw B i

/-- The expected surplus `E[max(x + ω - r, 0)]` in the second round if the effective valuation is
`x + ω`. -/
noncomputable def handicapValue (B : ι → HandicapBuyer) (i : ι) (x : ℝ) : ℝ :=
  ∫ p, max (x + p.1 - rivalBid (handicapBids B p.2) i) 0 ∂handicapLaw B i

/-- The information rent `∫_{τ̲}^{τ} a_i'(s) Pr(i wins | s) ds`. -/
noncomputable def handicapRent (B : ι → HandicapBuyer) (i : ι) (τ : ℝ) : ℝ :=
  ∫ s in (B i).ante.lo..τ, (B i).dloc s * handicapWin B i ((B i).loc s - (B i).premium s)

/-- **The fee** `t_i0(τ_i)` for the premium `p_i(τ_i)` (Börgers, p. 227): the expected surplus in
the second round minus the information rent. -/
noncomputable def handicapFee (B : ι → HandicapBuyer) (i : ι) (τ : ℝ) : ℝ :=
  handicapValue B i ((B i).loc τ - (B i).premium τ) - handicapRent B i τ

/-- The expected payoff of buyer `i` with the ex ante type `τ` who buys the premium designed for
`τ'` and then bids `β ω`, if the others buy the premia designed for them and bid their valuations
minus the premia. -/
noncomputable def handicapPayoff (B : ι → HandicapBuyer) (i : ι) (τ τ' : ℝ) (β : ℝ → ℝ) : ℝ :=
  -handicapFee B i τ' + ∫ p, topAlloc (update (handicapBids B p.2) i (β p.1)) i *
    ((B i).loc τ + p.1 - (B i).premium τ' - rivalBid (handicapBids B p.2) i) ∂handicapLaw B i

variable (B : ι → HandicapBuyer) (i : ι)

omit [LinearOrder ι] in
theorem isProbabilityMeasure_handicapLaw : IsProbabilityMeasure (handicapLaw B i) := by
  have := (B i).prob
  have := isProbabilityMeasure_signalLaw (handicapSignals B)
  unfold handicapLaw
  infer_instance

omit [Fintype ι] [LinearOrder ι] in
theorem handicapSignals_smooth (j : ι) : (handicapSignals B j).IsSmooth (B j).lip :=
  (B j).signal_isSmooth

theorem integrable_rivalBid :
    Integrable (fun z => rivalBid (handicapBids B z) i) (signalLaw (handicapSignals B)) := by
  have hS := handicapSignals_smooth B
  have h1 : Integrable (fun z => ∑ j, |handicapBids B z j|) (signalLaw (handicapSignals B)) :=
    integrable_finsetSum _ fun j _ => (SeqAuction.integrable_signalVirtual hS j).abs
  refine h1.mono' ((measurable_rivalBid i).comp_aemeasurable
    (SeqAuction.aemeasurable_signalVirtual hS)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rivalBid_nonneg _ _)]
  refine rivalBid_le (Finset.sum_nonneg fun j _ => abs_nonneg _) fun j _ => (le_abs_self _).trans ?_
  exact Finset.single_le_sum (f := fun j => |handicapBids B z j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j)

omit [LinearOrder ι] in
theorem aemeasurable_handicapBids :
    AEMeasurable (fun p : ℝ × (ι → ℝ × ℝ) => handicapBids B p.2) (handicapLaw B i) := by
  have := isProbabilityMeasure_signalLaw (handicapSignals B)
  exact (SeqAuction.aemeasurable_signalVirtual (handicapSignals_smooth B)).comp_snd

theorem aestronglyMeasurable_win {β : ℝ → ℝ} (hβ : Measurable β) :
    AEStronglyMeasurable (fun p : ℝ × (ι → ℝ × ℝ) =>
      topAlloc (update (handicapBids B p.2) i (β p.1)) i) (handicapLaw B i) := by
  have h1 : Measurable fun y : (ι → ℝ) × ℝ => topAlloc (update y.1 i y.2) i :=
    (topAlloc_isRule.meas i).comp measurable_update'
  exact (h1.comp_aemeasurable ((aemeasurable_handicapBids B i).prodMk
    (hβ.comp measurable_fst).aemeasurable)).aestronglyMeasurable

/-- `x + ω - r` is integrable. -/
theorem integrable_margin (x : ℝ) : Integrable (fun p : ℝ × (ι → ℝ × ℝ) =>
    x + p.1 - rivalBid (handicapBids B p.2) i) (handicapLaw B i) := by
  have := (B i).prob
  have := isProbabilityMeasure_signalLaw (handicapSignals B)
  have := isProbabilityMeasure_handicapLaw B i
  have h1 : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => p.1) (handicapLaw B i) :=
    (B i).integrable_noise.comp_fst _
  have h2 : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => rivalBid (handicapBids B p.2) i)
      (handicapLaw B i) := (integrable_rivalBid B i).comp_snd _
  exact ((integrable_const x).add h1).sub h2

theorem integrable_win_mul {β : ℝ → ℝ} (hβ : Measurable β) {f : ℝ × (ι → ℝ × ℝ) → ℝ}
    (hf : Integrable f (handicapLaw B i)) : Integrable (fun p =>
      topAlloc (update (handicapBids B p.2) i (β p.1)) i * f p) (handicapLaw B i) := by
  refine hf.bdd_mul (c := 1) (aestronglyMeasurable_win B i hβ)
    (Filter.Eventually.of_forall fun p => ?_)
  have := topAlloc_mem (update (handicapBids B p.2) i (β p.1)) i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

theorem integrable_win {β : ℝ → ℝ} (hβ : Measurable β) : Integrable (fun p =>
    topAlloc (update (handicapBids B p.2) i (β p.1)) i) (handicapLaw B i) := by
  have := isProbabilityMeasure_handicapLaw B i
  simpa using integrable_win_mul B i hβ (integrable_const (1 : ℝ))

theorem handicapWin_mem (x : ℝ) : handicapWin B i x ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_handicapLaw B i
  refine ⟨integral_nonneg fun p => (topAlloc_mem _ _).1, ?_⟩
  have h := integral_mono (integrable_win B i (β := fun ω => x + ω) (by fun_prop))
    (integrable_const (1 : ℝ)) fun p => (topAlloc_mem _ _).2
  rwa [integral_const, probReal_univ, one_smul] at h

theorem handicapWin_mono : Monotone (handicapWin B i) := fun x y h =>
  integral_mono (integrable_win B i (β := fun ω => x + ω) (by fun_prop))
    (integrable_win B i (β := fun ω => y + ω) (by fun_prop)) fun p =>
      topAlloc_isRule.mono _ i _ _ (by linarith)

/-- The value of the second round lies above its tangents: with the effective valuation `y + ω` the
buyer can bid as if it were `x + ω`. -/
theorem handicapValue_ge (x y : ℝ) :
    handicapValue B i x + handicapWin B i x * (y - x) ≤ handicapValue B i y := by
  have i1 := (integrable_margin B i x).pos_part
  have i2 := (integrable_win B i (β := fun ω => x + ω) (by fun_prop)).mul_const (y - x)
  rw [handicapValue, handicapWin, ← integral_mul_const, ← integral_add i1 i2]
  refine integral_mono (i1.add i2) (integrable_margin B i y).pos_part fun p => ?_
  obtain ⟨h1, -⟩ := claim_11_2_handicap_dominant (handicapBids B p.2) i (x + p.1) 0
  obtain ⟨h2, h3⟩ := claim_11_2_handicap_dominant (handicapBids B p.2) i (y + p.1) 0
  have h4 := h3 (x + p.1)
  rw [h2] at h4
  simp only [sub_zero] at h1 h4
  change max (x + p.1 - rivalBid (handicapBids B p.2) i) 0 +
    topAlloc (update (handicapBids B p.2) i (x + p.1)) i * (y - x) ≤
      max (y + p.1 - rivalBid (handicapBids B p.2) i) 0
  rw [← h1]
  linarith

theorem abs_handicapValue_sub_le (x y : ℝ) :
    |handicapValue B i x - handicapValue B i y| ≤ |x - y| := by
  have h1 := handicapValue_ge B i x y
  have h2 := handicapValue_ge B i y x
  have h3 := handicapWin_mem B i x
  have h4 := handicapWin_mem B i y
  rw [abs_le]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]
  · rw [abs_of_nonneg (by linarith)]
    constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]

/-- With a fixed premium `p₀`, the value of the second round, as a function of the ex ante type, is
the integral of `a'(s) Pr(win)`. -/
theorem handicapValue_ftc (p₀ : ℝ) :
    IntervalIntegrable (fun s => (B i).dloc s * handicapWin B i ((B i).loc s - p₀)) volume
      (B i).ante.lo (B i).ante.hi ∧
    ∀ τ ∈ Set.Icc (B i).ante.lo (B i).ante.hi, ∀ τ' ∈ Set.Icc (B i).ante.lo (B i).ante.hi,
      ∫ s in τ..τ', (B i).dloc s * handicapWin B i ((B i).loc s - p₀) =
        handicapValue B i ((B i).loc τ' - p₀) - handicapValue B i ((B i).loc τ - p₀) := by
  refine (envelope_lipschitz_ftc (W := fun s => handicapValue B i ((B i).loc s - p₀))
    (L := (B i).lip) (B i).ante.lo_lt_hi.le (fun x hx y hy => ?_) fun x hx hd => ?_).2
  · refine (abs_handicapValue_sub_le B i _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact (B i).abs_loc_sub_le hx hy
  · have h1 := ((B i).hasDerivAt_loc x (Set.Ioo_subset_Icc_self hx)).const_mul
      (handicapWin B i ((B i).loc x - p₀))
    have h2 := hd.hasDerivAt.sub h1
    have hmin : IsLocalMin ((fun s => handicapValue B i ((B i).loc s - p₀)) - fun s =>
        handicapWin B i ((B i).loc x - p₀) * (B i).loc s) x := by
      refine Filter.Eventually.of_forall fun s => ?_
      have := handicapValue_ge B i ((B i).loc x - p₀) ((B i).loc s - p₀)
      change handicapValue B i ((B i).loc x - p₀) - _ * _ ≤
        handicapValue B i ((B i).loc s - p₀) - _ * _
      linarith
    rw [mul_comm]
    exact sub_eq_zero.1 (hmin.hasDerivAt_eq_zero h2)

variable {B i}

theorem intervalIntegrable_rent (hr : (B i).IsRegular) :
    IntervalIntegrable (fun s => (B i).dloc s *
      handicapWin B i ((B i).loc s - (B i).premium s)) volume (B i).ante.lo (B i).ante.hi := by
  have hmono : MonotoneOn (fun s => handicapWin B i ((B i).loc s - (B i).premium s))
      (Set.Icc (B i).ante.lo (B i).ante.hi) := fun x hx y hy h =>
    handicapWin_mono B i (sub_le_sub ((B i).monotoneOn_loc hx hy h) (hr hx hy h))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (B i).ante.lo_lt_hi.le]
  refine Integrable.of_bound ((B i).measurable_dloc.aestronglyMeasurable.mul
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmono).aestronglyMeasurable)
    (B i).lip ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := (B i).dloc_mem s hs
  have h2 := handicapWin_mem B i ((B i).loc s - (B i).premium s)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact (mul_le_of_le_one_right h1.1 h2.2).trans h1.2

/-- No ex ante type gains by buying the premium designed for another type. -/
theorem handicapValue_sub_fee_le (hr : (B i).IsRegular) {τ τ' : ℝ}
    (hτ : τ ∈ Set.Icc (B i).ante.lo (B i).ante.hi)
    (hτ' : τ' ∈ Set.Icc (B i).ante.lo (B i).ante.hi) :
    handicapValue B i ((B i).loc τ - (B i).premium τ') - handicapFee B i τ' ≤
      handicapRent B i τ := by
  have hI := intervalIntegrable_rent hr
  obtain ⟨hJ, hF⟩ := handicapValue_ftc B i ((B i).premium τ')
  have hlo : (B i).ante.lo ∈ Set.Icc (B i).ante.lo (B i).ante.hi :=
    ⟨le_rfl, (B i).ante.lo_lt_hi.le⟩
  have hsub : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume (B i).ante.lo (B i).ante.hi →
      ∀ x ∈ Set.Icc (B i).ante.lo (B i).ante.hi, ∀ y ∈ Set.Icc (B i).ante.lo (B i).ante.hi,
        IntervalIntegrable f volume x y := fun hf x hx y hy => hf.mono_set (by
      rw [Set.uIcc_of_le (B i).ante.lo_lt_hi.le]
      exact Set.uIcc_subset_Icc hx hy)
  have e1 : handicapRent B i τ - handicapRent B i τ' = ∫ s in τ'..τ, (B i).dloc s *
      handicapWin B i ((B i).loc s - (B i).premium s) :=
    intervalIntegral.integral_interval_sub_left (hsub hI _ hlo _ hτ) (hsub hI _ hlo _ hτ')
  have e2 := hF τ' hτ' τ hτ
  have key : ∫ s in τ'..τ, (B i).dloc s * handicapWin B i ((B i).loc s - (B i).premium τ') ≤
      ∫ s in τ'..τ, (B i).dloc s * handicapWin B i ((B i).loc s - (B i).premium s) := by
    rcases le_total τ' τ with h | h
    · refine intervalIntegral.integral_mono_on h (hsub hJ _ hτ' _ hτ) (hsub hI _ hτ' _ hτ)
        fun s hs => ?_
      have hs' : s ∈ Set.Icc (B i).ante.lo (B i).ante.hi := ⟨hτ'.1.trans hs.1, hs.2.trans hτ.2⟩
      exact mul_le_mul_of_nonneg_left (handicapWin_mono B i
        (sub_le_sub_left (hr hτ' hs' hs.1) _)) ((B i).dloc_mem s hs').1
    · rw [intervalIntegral.integral_symm τ τ', intervalIntegral.integral_symm τ τ']
      refine neg_le_neg (intervalIntegral.integral_mono_on h (hsub hI _ hτ _ hτ')
        (hsub hJ _ hτ _ hτ') fun s hs => ?_)
      have hs' : s ∈ Set.Icc (B i).ante.lo (B i).ante.hi := ⟨hτ.1.trans hs.1, hs.2.trans hτ'.2⟩
      exact mul_le_mul_of_nonneg_left (handicapWin_mono B i
        (sub_le_sub_left (hr hs' hτ' hs.2) _)) ((B i).dloc_mem s hs').1
  unfold handicapFee
  linarith

variable (B i)

theorem handicapPayoff_le (τ τ' : ℝ) {β : ℝ → ℝ} (hβ : Measurable β) :
    handicapPayoff B i τ τ' β ≤
      handicapValue B i ((B i).loc τ - (B i).premium τ') - handicapFee B i τ' ∧
    handicapPayoff B i τ τ' (fun ω => (B i).loc τ + ω - (B i).premium τ') =
      handicapValue B i ((B i).loc τ - (B i).premium τ') - handicapFee B i τ' := by
  have hm : ∀ p : ℝ × (ι → ℝ × ℝ), (B i).loc τ + p.1 - (B i).premium τ' -
      rivalBid (handicapBids B p.2) i = (B i).loc τ - (B i).premium τ' + p.1 -
        rivalBid (handicapBids B p.2) i := fun p => by ring
  have i1 := integrable_margin B i ((B i).loc τ - (B i).premium τ')
  unfold handicapPayoff handicapValue
  constructor
  · rw [neg_add_eq_sub]
    refine sub_le_sub_right ?_ _
    refine integral_mono ?_ i1.pos_part fun p => ?_
    · simp only [hm]
      exact integrable_win_mul B i hβ i1
    · obtain ⟨h1, h2⟩ := claim_11_2_handicap_dominant (handicapBids B p.2) i
        ((B i).loc τ + p.1) ((B i).premium τ')
      have h3 := h2 (β p.1)
      rw [h1] at h3
      change _ ≤ max ((B i).loc τ - (B i).premium τ' + p.1 - rivalBid (handicapBids B p.2) i) 0
      rw [← hm]
      exact h3
  · rw [neg_add_eq_sub]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [(claim_11_2_handicap_dominant (handicapBids B p.2) i
      ((B i).loc τ + p.1) ((B i).premium τ')).1, hm]

variable {B i}

/-- **The handicap auction has the equilibrium of p. 227** (Börgers). Let the premium be decreasing
(Assumption 11.2) and let the fee for the premium `p_i(τ_i)` be `handicapFee`. Suppose that the
others buy the premia designed for them and bid their valuations minus the premia. Then it is
optimal for each ex ante type `τ` of buyer `i` to buy the premium `p_i(τ)` and to bid `θ - p_i(τ)`:
no other premium, combined with any bids in the second round, gives her more. Her expected payoff
is the information rent, so she is willing to participate; it is zero for the lowest type. -/
theorem claim_11_2_handicap_equilibrium (hr : (B i).IsRegular) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (B i).ante.lo (B i).ante.hi) :
    (∀ τ' ∈ Set.Icc (B i).ante.lo (B i).ante.hi, ∀ β : ℝ → ℝ, Measurable β →
      handicapPayoff B i τ τ' β ≤
        handicapPayoff B i τ τ fun ω => (B i).loc τ + ω - (B i).premium τ) ∧
    (handicapPayoff B i τ τ fun ω => (B i).loc τ + ω - (B i).premium τ) = handicapRent B i τ ∧
    0 ≤ handicapRent B i τ ∧ handicapRent B i (B i).ante.lo = 0 := by
  have h1 : (handicapPayoff B i τ τ fun ω => (B i).loc τ + ω - (B i).premium τ) =
      handicapRent B i τ := by
    rw [(handicapPayoff_le B i τ τ measurable_id).2, handicapFee]
    ring
  refine ⟨fun τ' hτ' β hβ => ?_, h1, ?_, intervalIntegral.integral_same⟩
  · rw [h1]
    exact (handicapPayoff_le B i τ τ' hβ).1.trans (handicapValue_sub_fee_le hr hτ hτ')
  · exact intervalIntegral.integral_nonneg hτ.1 fun s hs =>
      mul_nonneg ((B i).dloc_mem s ⟨hs.1, hs.2.trans hτ.2⟩).1 (handicapWin_mem B i _).1

/-! ### The outcome is optimal -/

/-- The outcome of the handicap auction as a direct mechanism: the winner is the buyer with the
highest bid `θ_i - p_i(τ_i)`, if it is positive; buyer `i` pays the fee, and if she wins the second
highest bid and her premium. -/
noncomputable def handicapOutcome (B : ι → HandicapBuyer) : SeqAuction ι where
  q z := topAlloc (handicapBids B z)
  t z i := handicapFee B i (z i).1 + topAlloc (handicapBids B z) i *
    (rivalBid (handicapBids B z) i + (B i).premium (z i).1)

omit [Fintype ι] in
theorem handicapBids_update (B : ι → HandicapBuyer) (z : ι → ℝ × ℝ) (i : ι) (τ ω : ℝ) :
    handicapBids B (update z i (τ, ω)) =
      update (handicapBids B z) i ((B i).loc τ + ω - (B i).premium τ) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [handicapBids, SeqAuction.signalVirtual, update_self]
    rfl
  · simp only [handicapBids, SeqAuction.signalVirtual, update_of_ne hj]

theorem handicapOutcome_update (B : ι → HandicapBuyer) (z : ι → ℝ × ℝ) (i : ι) (τ ω : ℝ) :
    (handicapOutcome B).q (update z i (τ, ω)) i =
      topAlloc (update (handicapBids B z) i ((B i).loc τ + ω - (B i).premium τ)) i ∧
    (handicapOutcome B).t (update z i (τ, ω)) i = handicapFee B i τ +
      topAlloc (update (handicapBids B z) i ((B i).loc τ + ω - (B i).premium τ)) i *
        (rivalBid (handicapBids B z) i + (B i).premium τ) := by
  unfold handicapOutcome
  simp only [handicapBids_update, rivalBid_update, update_self, and_self]

/-- What buyer `i` gets from the report `τ'` and the reporting function `r` for the shock is what
she gets in the auction from the premium for `τ'` and the corresponding bids. -/
theorem handicapOutcome_payoff (B : ι → HandicapBuyer) (i : ι) (τ τ' : ℝ) {r : ℝ → ℝ}
    (hr : Measurable r) :
    Integrable (fun ω => ((handicapOutcome B).signalInterim (handicapSignals B) i).q τ' (r ω))
      (B i).noise ∧
    Integrable (fun ω => ((handicapOutcome B).signalInterim (handicapSignals B) i).t τ' (r ω))
      (B i).noise ∧
    ∫ ω, (((B i).loc τ + ω) *
        ((handicapOutcome B).signalInterim (handicapSignals B) i).q τ' (r ω) -
      ((handicapOutcome B).signalInterim (handicapSignals B) i).t τ' (r ω)) ∂(B i).noise =
      handicapPayoff B i τ τ' fun ω => (B i).loc τ' + r ω - (B i).premium τ' := by
  have := (B i).prob
  have := isProbabilityMeasure_signalLaw (handicapSignals B)
  have := isProbabilityMeasure_handicapLaw B i
  set β : ℝ → ℝ := fun ω => (B i).loc τ' + r ω - (B i).premium τ' with hβdef
  have hβ : Measurable β := (hr.const_add _).sub_const _
  set Q : ℝ → ℝ := fun ω => ∫ z, topAlloc (update (handicapBids B z) i (β ω)) i
    ∂signalLaw (handicapSignals B) with hQ
  have eq : ∀ ω, ((handicapOutcome B).signalInterim (handicapSignals B) i).q τ' (r ω) = Q ω :=
    fun ω => integral_congr_ae (Filter.Eventually.of_forall fun z =>
      (handicapOutcome_update B z i τ' (r ω)).1)
  have iq := integrable_win B i hβ
  have ir : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => rivalBid (handicapBids B p.2) i +
      (B i).premium τ') (handicapLaw B i) :=
    ((integrable_rivalBid B i).comp_snd _).add (integrable_const _)
  have it : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => handicapFee B i τ' +
      topAlloc (update (handicapBids B p.2) i (β p.1)) i *
        (rivalBid (handicapBids B p.2) i + (B i).premium τ')) (handicapLaw B i) :=
    (integrable_const _).add (integrable_win_mul B i hβ ir)
  have et : ∀ ω, ((handicapOutcome B).signalInterim (handicapSignals B) i).t τ' (r ω) =
      ∫ z, (handicapFee B i τ' + topAlloc (update (handicapBids B z) i (β ω)) i *
        (rivalBid (handicapBids B z) i + (B i).premium τ')) ∂signalLaw (handicapSignals B) :=
    fun ω => integral_congr_ae (Filter.Eventually.of_forall fun z =>
      (handicapOutcome_update B z i τ' (r ω)).2)
  simp only [eq, et]
  have jq : Integrable Q (B i).noise := iq.integral_prod_left
  have jt := it.integral_prod_left
  refine ⟨jq, jt, ?_⟩
  have iω : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => topAlloc (update (handicapBids B p.2) i
      (β p.1)) i * ((B i).loc τ + p.1)) (handicapLaw B i) := integrable_win_mul B i hβ
    ((integrable_const _).add ((B i).integrable_noise.comp_fst _))
  have jω : Integrable (fun ω => ((B i).loc τ + ω) * Q ω) (B i).noise := by
    refine iω.integral_prod_left.congr (Filter.Eventually.of_forall fun ω => ?_)
    change ∫ z, topAlloc (update (handicapBids B z) i (β ω)) i * ((B i).loc τ + ω)
      ∂signalLaw (handicapSignals B) = _
    rw [integral_mul_const, mul_comm]
  have e1 : ∫ ω, ((B i).loc τ + ω) * Q ω ∂(B i).noise = ∫ p, topAlloc (update
      (handicapBids B p.2) i (β p.1)) i * ((B i).loc τ + p.1) ∂handicapLaw B i := by
    refine Eq.trans ?_ (integral_prod _ iω).symm
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change _ = ∫ z, topAlloc (update (handicapBids B z) i (β ω)) i * ((B i).loc τ + ω)
      ∂signalLaw (handicapSignals B)
    rw [integral_mul_const, mul_comm]
  have e3 : ∫ ω, ∫ z, (handicapFee B i τ' + topAlloc (update (handicapBids B z) i (β ω)) i *
      (rivalBid (handicapBids B z) i + (B i).premium τ')) ∂signalLaw (handicapSignals B)
        ∂(B i).noise = ∫ p, (handicapFee B i τ' +
          topAlloc (update (handicapBids B p.2) i (β p.1)) i *
            (rivalBid (handicapBids B p.2) i + (B i).premium τ')) ∂handicapLaw B i :=
    (integral_prod _ it).symm
  rw [integral_sub jω jt, e1, e3, ← integral_sub iω it, handicapPayoff]
  have i3 : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => topAlloc (update (handicapBids B p.2) i
      (β p.1)) i * ((B i).loc τ + p.1 - (B i).premium τ' - rivalBid (handicapBids B p.2) i))
      (handicapLaw B i) := by
    refine integrable_win_mul B i hβ ((integrable_margin B i
      ((B i).loc τ - (B i).premium τ')).congr (Filter.Eventually.of_forall fun p => ?_))
    beta_reduce
    ring
  have e2 : ∫ _p, -handicapFee B i τ' ∂handicapLaw B i = -handicapFee B i τ' := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← e2, ← integral_add (integrable_const _) i3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  beta_reduce
  ring

theorem integrable_handicapFee (hr : (B i).IsRegular) :
    Integrable (handicapFee B i) (B i).ante.measure := by
  have := (B i).ante.isProbabilityMeasure
  have hI := intervalIntegrable_rent hr
  have hac : (B i).ante.measure ≪ volume.restrict (Set.Icc (B i).ante.lo (B i).ante.hi) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.restrict_apply hs] at h0
    have h1 : (B i).ante.measure (s ∩ Set.Icc (B i).ante.lo (B i).ante.hi) = 0 :=
      withDensity_absolutelyContinuous _ _ h0
    refine measure_mono_null (t := s ∩ Set.Icc (B i).ante.lo (B i).ante.hi ∪
      (Set.Icc (B i).ante.lo (B i).ante.hi)ᶜ) (fun x hx => ?_)
      (measure_union_null h1 (B i).ante.measure_compl_Icc)
    by_cases h : x ∈ Set.Icc (B i).ante.lo (B i).ante.hi
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have hRc : ContinuousOn (handicapRent B i) (Set.Icc (B i).ante.lo (B i).ante.hi) := by
    have := intervalIntegral.continuousOn_primitive_interval' hI Set.left_mem_uIcc
    rwa [Set.uIcc_of_le (B i).ante.lo_lt_hi.le] at this
  have hRm := (hRc.aestronglyMeasurable measurableSet_Icc).mono_ac hac
  have hVc : Continuous (handicapValue B i) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_handicapValue_sub_le B i x y
  have hcdf : Measurable (B i).ante.cdf := (intervalIntegral.continuous_primitive
    (fun a b => (B i).ante.integrable_dens.intervalIntegrable) _).measurable
  have hpm : Measurable (B i).premium :=
    ((hcdf.const_sub 1).div (B i).ante.measurable_dens).mul (B i).measurable_dloc
  have hVm : Measurable fun τ => handicapValue B i ((B i).loc τ - (B i).premium τ) :=
    hVc.measurable.comp ((B i).measurable_loc.sub hpm)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hRc
  have hV0 : ∀ x, 0 ≤ handicapValue B i x := fun x => integral_nonneg fun p => le_max_right _ _
  have hVmono : Monotone (handicapValue B i) := fun x y h => by
    have h1 := handicapValue_ge B i x y
    have h2 := mul_nonneg (handicapWin_mem B i x).1 (sub_nonneg.2 h)
    linarith
  refine Integrable.of_bound (hVm.aestronglyMeasurable.sub hRm)
    (handicapValue B i ((B i).loc (B i).ante.hi) + C) ?_
  have hsupp : ∀ᵐ τ ∂(B i).ante.measure, τ ∈ Set.Icc (B i).ante.lo (B i).ante.hi :=
    mem_ae_iff.2 (B i).ante.measure_compl_Icc
  filter_upwards [hsupp] with τ hτ
  have h1 := hVmono (sub_le_self ((B i).loc τ) ((B i).premium_nonneg hτ))
  have h2 := hVmono ((B i).monotoneOn_loc hτ ⟨(B i).ante.lo_lt_hi.le, le_rfl⟩ hτ.2)
  have h3 := hC τ hτ
  refine (norm_sub_le _ _).trans (add_le_add ?_ h3)
  rw [Real.norm_eq_abs, abs_of_nonneg (hV0 _)]
  exact h1.trans h2

/-- **The handicap auction is optimal** (Börgers, p. 227). Let all premia be decreasing. The outcome
of the handicap auction gives the good to the buyer with the largest virtual valuation
`ψ_i = θ_i - p_i(τ_i)`, if it is positive. It is incentive compatible and individually rational,
also if the buyers can misreport the shocks. Its expected revenue is the expected value of the
largest positive virtual valuation, and no mechanism that is incentive compatible and
individually rational has a larger one, even if the shocks `ω_i` are public. -/
theorem claim_11_2_handicap_optimal (hr : ∀ i, (B i).IsRegular) :
    (∀ z i, (handicapOutcome B).q z i =
      topAlloc (fun j => (B j).loc (z j).1 + (z j).2 - (B j).premium (z j).1) i) ∧
    (handicapOutcome B).IsFeasibleSignal (handicapSignals B) ∧
    (∀ i, (handicapSignals B i).IsICPrivate
      ((handicapOutcome B).signalInterim (handicapSignals B) i)) ∧
    (handicapOutcome B).signalRevenue (handicapSignals B) =
      SeqAuction.signalMaxRevenue (handicapSignals B) ∧
    ∀ A : SeqAuction ι, A.IsFeasibleSignal (handicapSignals B) →
      A.signalRevenue (handicapSignals B) ≤
        (handicapOutcome B).signalRevenue (handicapSignals B) := by
  have hS := handicapSignals_smooth B
  have hprob := fun j => (B j).prob
  have hp := isProbabilityMeasure_signalLaw (handicapSignals B)
  have hpj := fun j => isProbabilityMeasure_law_signal (handicapSignals B j)
  have hante := fun j => (B j).ante.isProbabilityMeasure
  have hqm : ∀ i, AEStronglyMeasurable (fun z => (handicapOutcome B).q z i)
      (signalLaw (handicapSignals B)) := fun i => ((topAlloc_isRule.meas i).comp_aemeasurable
    (SeqAuction.aemeasurable_signalVirtual hS)).aestronglyMeasurable
  have hqb : ∀ i z, ‖(handicapOutcome B).q z i‖ ≤ 1 := fun i z => by
    have : (handicapOutcome B).q z i ∈ Set.Icc (0 : ℝ) 1 := topAlloc_mem (handicapBids B z) i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  have hqi : ∀ i, Integrable (fun z => (handicapOutcome B).q z i)
      (signalLaw (handicapSignals B)) := fun i =>
    Integrable.of_bound (hqm i) 1 (Filter.Eventually.of_forall (hqb i))
  have hslice : ∀ i x, AEStronglyMeasurable (fun z => topAlloc (update (handicapBids B z) i x) i)
      (signalLaw (handicapSignals B)) := fun i x => by
    have h1 : Measurable fun b : ι → ℝ => update b i x :=
      measurable_update'.comp (measurable_id.prodMk measurable_const)
    exact (((topAlloc_isRule.meas i).comp h1).comp_aemeasurable
      (SeqAuction.aemeasurable_signalVirtual hS)).aestronglyMeasurable
  have hprem : ∀ i, Integrable (fun z : ι → ℝ × ℝ => (B i).premium (z i).1)
      (signalLaw (handicapSignals B)) := fun i =>
    (measurePreserving_eval (fun j => (handicapSignals B j).law) i).integrable_comp_of_integrable
      (hS i).integrable_hazard_slope
  have hfee : ∀ i, Integrable (fun z : ι → ℝ × ℝ => handicapFee B i (z i).1)
      (signalLaw (handicapSignals B)) := fun i => by
    have : IsProbabilityMeasure (handicapSignals B i).noise := (B i).prob
    have h1 : Integrable (fun x : ℝ × ℝ => handicapFee B i x.1) (handicapSignals B i).law :=
      (integrable_handicapFee (hr i)).comp_fst _
    exact (measurePreserving_eval (fun j =>
      (handicapSignals B j).law) i).integrable_comp_of_integrable h1
  have hU : ∀ i τ, (handicapSignals B i).U
      ((handicapOutcome B).signalInterim (handicapSignals B) i) τ =
        handicapPayoff B i τ τ fun ω => (B i).loc τ + ω - (B i).premium τ := fun i τ =>
    (handicapOutcome_payoff B i τ τ measurable_id).2.2
  have hadm : ∀ i, (handicapSignals B i).IsAdmissible
      ((handicapOutcome B).signalInterim (handicapSignals B) i) := fun i => by
    refine ⟨fun τ _ ω _ => ⟨integral_nonneg fun z => (topAlloc_mem _ _).1, ?_⟩, fun τ _ =>
      (handicapOutcome_payoff B i τ τ measurable_id).1.aestronglyMeasurable, fun τ _ =>
      (handicapOutcome_payoff B i τ τ measurable_id).2.1⟩
    have h4 := integral_mono_of_nonneg (μ := signalLaw (handicapSignals B))
      (f := fun z => (handicapOutcome B).q (update z i (τ, ω)) i) (g := fun _ => (1 : ℝ))
      (Filter.Eventually.of_forall fun z => (topAlloc_mem _ _).1) (integrable_const _)
      (Filter.Eventually.of_forall fun z => (topAlloc_mem _ _).2)
    rwa [integral_const, probReal_univ, one_smul] at h4
  have hpriv : ∀ i, (handicapSignals B i).IsICPrivate
      ((handicapOutcome B).signalInterim (handicapSignals B) i) := by
    intro i τ hτ τ' hτ' r hrm _ _
    rw [hU]
    refine (handicapOutcome_payoff B i τ τ' hrm).2.2.le.trans ?_
    exact (claim_11_2_handicap_equilibrium (hr i) hτ).1 τ' hτ' _ ((hrm.const_add _).sub_const _)
  have hF : (handicapOutcome B).IsFeasibleSignal (handicapSignals B) := by
    refine ⟨fun z _ => (topAlloc_optimal _).1, hqm, fun i => ?_, fun i τ _ ω _ => ?_,
      fun i τ _ ω _ => ?_, fun i => ⟨hadm i, ?_, (hpriv i).isICObs (hadm i) (hS i),
        fun τ hτ => ?_⟩⟩
    · exact (hfee i).add (((integrable_rivalBid B i).add (hprem i)).bdd_mul (c := 1) (hqm i)
        (Filter.Eventually.of_forall (hqb i)))
    · simp only [(handicapOutcome_update B _ i τ ω).1]
      exact hslice i _
    · simp only [(handicapOutcome_update B _ i τ ω).2]
      refine (integrable_const _).add (((integrable_rivalBid B i).add
        (integrable_const _)).bdd_mul (c := 1) (hslice i _)
          (Filter.Eventually.of_forall fun z => ?_))
      have := topAlloc_mem (update (handicapBids B z) i ((B i).loc τ + ω - (B i).premium τ)) i
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2
    · exact (integral_update_pi (fun j => (handicapSignals B j).law) i
        (hqi i)).1.aestronglyMeasurable
    · obtain ⟨-, h2, h3, -⟩ := claim_11_2_handicap_equilibrium (hr i) hτ
      rw [hU, h2]
      exact h3
  have hrev := (hF.revenue_le hS).2 (fun i => ?_)
    (Filter.Eventually.of_forall fun z => topAlloc_optimal _)
  · exact ⟨fun z i => rfl, hF, hpriv, hrev, fun A hA => hrev ▸ (hA.revenue_le hS).1⟩
  · have hlo : (B i).ante.lo ∈ Set.Icc (B i).ante.lo (B i).ante.hi :=
      ⟨le_rfl, (B i).ante.lo_lt_hi.le⟩
    obtain ⟨-, h2, -, h4⟩ := claim_11_2_handicap_equilibrium (hr i) hlo
    exact (hU i _).trans (h2.trans h4)

/-- **An instance**: `τ` and `ω` are independent and uniform on `[0, 1]` and `θ = τ + ω`. -/
noncomputable def uniformHandicap : HandicapBuyer where
  ante := uniform01
  noise := unitLaw
  prob := isProbabilityMeasure_unitLaw
  bound := 1
  noise_bound := by
    filter_upwards [ae_unitLaw_mem] with ω hω
    rw [abs_of_nonneg hω.1]
    exact hω.2
  loc τ := τ
  dloc _ := 1
  lip := 1
  measurable_loc := measurable_id
  measurable_dloc := measurable_const
  hasDerivAt_loc := fun τ _ => hasDerivAt_id' τ
  dloc_mem := fun _ _ => ⟨zero_le_one, le_rfl⟩

/-- In the instance the premium is `p(τ) = 1 - τ`, which is decreasing, and the virtual valuation is
`θ - (1 - τ) = 2 τ + ω - 1`. -/
theorem claim_11_2_handicap_instance : uniformHandicap.IsRegular ∧
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, uniformHandicap.premium τ = 1 - τ := by
  have h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, uniformHandicap.premium τ = 1 - τ := fun τ hτ => by
    change (1 - uniform01.cdf τ) / uniform01.dens τ * 1 = _
    have hd : uniform01.dens τ = 1 := by
      change (Set.Icc (0 : ℝ) 1).indicator (fun _ => ((1 : ℝ) - 0)⁻¹) τ = 1
      rw [Set.indicator_of_mem hτ]
      norm_num
    rw [uniform01_cdf hτ, hd, div_one, mul_one]
  refine ⟨fun x hx y hy hxy => ?_, h⟩
  rw [h x hx, h y hy]
  linarith

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dynamic allocations

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.3 (pp. 228-231) and
endnote 1.

* `RepeatedMechanism` (Definition 11.4), `RepeatedMechanism.IsIC` (Definition 11.5),
  `RepeatedMechanism.IsIR` (Definition 11.6).
* `RepeatedMechanism.average`: the static mechanism `(q̂ˢ, t̂ˢ)` of the proof of Proposition 11.12.
* `proposition_11_12`: repeating the optimal posted price is optimal. `proposition_11_12_general`:
  so is every sequence of optimal static mechanisms, deterministic or not.
  `proposition_11_12_iff`: a dynamic mechanism is optimal iff its average is an optimal static
  mechanism.
* `proposition_11_12_all_procedures`: the same bound for every way of selling in which the
  buyer's behaviour can influence what happens later.
* `claim_11_3_no_response`: if the optimal price is unique, no optimal mechanism responds to the
  buyer's behaviour.
* `claim_11_3_lower_after_refusal`, `claim_11_3_raise_printed_false`, `claim_11_3_waiting`: the
  discussion of commitment on pp. 230-231. The book's remark that a purchase makes it
  profitable to raise the price is false.
* `endnote_11_1`: with different discount factors the gains from trade are unbounded.

The periods are `0, …, T - 1`, and the payoffs of period `τ` have the weight `δ^τ`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Borgers.Screening MWG.MechanismDesign

/-- **Definition 11.4** (Börgers, pp. 228-229, printed without number). A dynamic direct mechanism:
for each period `τ` and each report the probability of getting the good and the payment. -/
structure RepeatedMechanism (T : ℕ) where
  q : Fin T → ℝ → ℝ
  t : Fin T → ℝ → ℝ

/-- The sum `β` of the discount factors (Börgers, p. 230). -/
def discountSum (δ : ℝ) (T : ℕ) : ℝ := ∑ τ : Fin T, δ ^ (τ : ℕ)

/-- `β = (1 - δ^T)/(1 - δ)` (Börgers, p. 230). -/
theorem claim_11_3_beta {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (T : ℕ) :
    discountSum δ T = (1 - δ ^ T) / (1 - δ) := by
  rw [discountSum, Fin.sum_univ_eq_sum_range (fun i => δ ^ i) T, geom_sum_eq hδ.2.ne,
    ← neg_div_neg_eq, neg_sub, neg_sub]

theorem discountSum_pos {δ : ℝ} (hδ : 0 ≤ δ) {T : ℕ} (hT : 0 < T) : 0 < discountSum δ T := by
  have h : δ ^ ((⟨0, hT⟩ : Fin T) : ℕ) ≤ discountSum δ T :=
    Finset.single_le_sum (f := fun τ : Fin T => δ ^ (τ : ℕ)) (fun τ _ => pow_nonneg hδ _)
      (Finset.mem_univ _)
  rw [pow_zero] at h
  linarith

namespace RepeatedMechanism

variable {T : ℕ} (K : RepeatedMechanism T) (δ : ℝ)

/-- The utility of type `θ` who reports `r` (Börgers, pp. 228-229). -/
def report (θ r : ℝ) : ℝ := ∑ τ : Fin T, δ ^ (τ : ℕ) * (θ * K.q τ r - K.t τ r)

/-- The utility `u(θ)` from telling the truth (Börgers, p. 229). -/
def payoff (θ : ℝ) : ℝ := K.report δ θ θ

/-- **Definition 11.5** (Börgers, p. 229): incentive compatibility on the type set `S`. -/
def IsIC (S : Set ℝ) : Prop := ∀ θ ∈ S, ∀ r ∈ S, K.report δ θ r ≤ K.payoff δ θ

/-- **Definition 11.6** (Börgers, p. 229): individual rationality on the type set `S`. -/
def IsIR (S : Set ℝ) : Prop := ∀ θ ∈ S, 0 ≤ K.payoff δ θ

/-- The mechanisms from which the seller can choose: the allocations are probabilities, and the
mechanism is incentive compatible and individually rational. -/
def IsFeasible (S : Set ℝ) : Prop :=
  (∀ τ, ∀ θ ∈ S, K.q τ θ ∈ Set.Icc (0 : ℝ) 1) ∧ K.IsIC δ S ∧ K.IsIR δ S

/-- The seller's expected utility `E[∑ δ^τ t_τ(θ)]` (Börgers, p. 230). -/
noncomputable def revenue (m : Measure ℝ) : ℝ := ∫ θ, ∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ ∂m

/-- The mechanism maximises the seller's expected utility among all feasible mechanisms. -/
def IsOptimal (m : Measure ℝ) (S : Set ℝ) : Prop :=
  K.IsFeasible δ S ∧ ∀ K' : RepeatedMechanism T, K'.IsFeasible δ S → K'.revenue δ m ≤ K.revenue δ m

/-- **The static mechanism `(q̂ˢ, t̂ˢ)`** of the proof of Proposition 11.12 (Börgers, p. 230): the
discounted averages over the periods. -/
noncomputable def average : DirectMechanism where
  q θ := (∑ τ : Fin T, δ ^ (τ : ℕ) * K.q τ θ) / discountSum δ T
  t θ := (∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ) / discountSum δ T

/-- The dynamic mechanism that uses the static mechanism `P τ` in period `τ`. -/
def ofPeriods (P : Fin T → DirectMechanism) : RepeatedMechanism T where
  q τ := (P τ).q
  t τ := (P τ).t

variable {K δ}

theorem report_eq (hβ : discountSum δ T ≠ 0) (θ r : ℝ) : K.report δ θ r =
    discountSum δ T * (θ * (K.average δ).q r - (K.average δ).t r) := by
  have e : K.report δ θ r = θ * (∑ τ : Fin T, δ ^ (τ : ℕ) * K.q τ r) -
      ∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ r := by
    rw [report, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [e, average]
  field_simp

theorem revenue_eq (hβ : discountSum δ T ≠ 0) (m : Measure ℝ) :
    K.revenue δ m = discountSum δ T * (K.average δ).revenue m := by
  have e : (K.average δ).revenue m = K.revenue δ m / discountSum δ T := integral_div _ _
  rw [e, mul_div_cancel₀ _ hβ]

/-- **The key step of the proof of Proposition 11.12** (Börgers, p. 230): if a dynamic mechanism is
incentive compatible and individually rational, then so is the static mechanism of its
averages. The converse holds if the allocations of all periods are probabilities. -/
theorem average_isFeasible_iff (hδ : 0 ≤ δ) (hT : 0 < T) {S : Set ℝ}
    (hq : ∀ τ, ∀ θ ∈ S, K.q τ θ ∈ Set.Icc (0 : ℝ) 1) :
    K.IsFeasible δ S ↔ (K.average δ).IsFeasible S := by
  have hβ := discountSum_pos hδ hT
  have hu : (K.average δ).IsUnitAlloc S := fun θ hθ => by
    refine ⟨div_nonneg (Finset.sum_nonneg fun τ _ =>
      mul_nonneg (pow_nonneg hδ _) (hq τ θ hθ).1) hβ.le, (div_le_one hβ).2 ?_⟩
    exact Finset.sum_le_sum fun τ _ => mul_le_of_le_one_right (pow_nonneg hδ _) (hq τ θ hθ).2
  have h1 : K.IsIC δ S ↔ (K.average δ).IsIC S := by
    refine forall₂_congr fun θ _ => forall₂_congr fun r _ => ?_
    rw [payoff, report_eq hβ.ne', report_eq hβ.ne', mul_le_mul_iff_right₀ hβ]
    rfl
  have h2 : K.IsIR δ S ↔ (K.average δ).IsIR S := by
    refine forall₂_congr fun θ _ => ?_
    rw [payoff, report_eq hβ.ne', mul_nonneg_iff_of_pos_left hβ]
    rfl
  exact ⟨fun h => ⟨hu, h1.1 h.2.1, h2.1 h.2.2⟩, fun h => ⟨hq, h1.2 h.2.1, h2.2 h.2.2⟩⟩

/-- The average of a repeated static mechanism is this mechanism. -/
theorem average_repeat (hβ : discountSum δ T ≠ 0) (P : DirectMechanism) :
    ((ofPeriods fun _ => P : RepeatedMechanism T).average δ) = P := by
  unfold average ofPeriods
  simp only [← Finset.sum_mul]
  change (⟨fun θ => discountSum δ T * P.q θ / discountSum δ T,
    fun θ => discountSum δ T * P.t θ / discountSum δ T⟩ : DirectMechanism) = P
  simp only [mul_div_cancel_left₀ _ hβ]

end RepeatedMechanism

open RepeatedMechanism

variable {T : ℕ} {δ : ℝ} {m : Measure ℝ} {S : Set ℝ}

/-- **Proposition 11.12, characterisation** (Börgers, p. 230). A feasible dynamic mechanism is
optimal iff the static mechanism of its discounted averages is an optimal static mechanism. This
holds for every distribution of the type and every type set. -/
theorem proposition_11_12_iff (hδ : 0 ≤ δ) (hT : 0 < T) {K : RepeatedMechanism T}
    (hK : K.IsFeasible δ S) : K.IsOptimal δ m S ↔ (K.average δ).IsOptimal m S := by
  have hβ := discountSum_pos hδ hT
  constructor
  · intro h
    refine ⟨(average_isFeasible_iff hδ hT hK.1).1 hK, fun P hP => ?_⟩
    have h1 : (ofPeriods fun _ => P : RepeatedMechanism T).IsFeasible δ S := by
      refine (average_isFeasible_iff (K := ofPeriods fun _ => P) hδ hT fun _ => hP.1).2 ?_
      rwa [average_repeat hβ.ne']
    have h2 := h.2 _ h1
    rw [revenue_eq hβ.ne', revenue_eq hβ.ne', average_repeat hβ.ne'] at h2
    exact le_of_mul_le_mul_left h2 hβ
  · intro h
    refine ⟨hK, fun K' hK' => ?_⟩
    rw [revenue_eq hβ.ne', revenue_eq hβ.ne']
    exact mul_le_mul_of_nonneg_left
      (h.2 _ ((average_isFeasible_iff hδ hT hK'.1).1 hK')) hβ.le

/-- **Proposition 11.12 for any static optimum** (Börgers, p. 230). If `P` is an optimal static
mechanism, deterministic or stochastic, then using `P` in every period is optimal among all dynamic
mechanisms, with `β` times the static revenue. -/
theorem proposition_11_12_repeat (hδ : 0 ≤ δ) (hT : 0 < T) {P : DirectMechanism}
    (hP : P.IsOptimal m S) : (ofPeriods fun _ => P : RepeatedMechanism T).IsOptimal δ m S ∧
      (ofPeriods fun _ => P : RepeatedMechanism T).revenue δ m =
        discountSum δ T * P.revenue m := by
  have hβ := (discountSum_pos hδ hT).ne'
  have h1 : (ofPeriods fun _ => P : RepeatedMechanism T).IsFeasible δ S := by
    refine (average_isFeasible_iff (K := ofPeriods fun _ => P) hδ hT fun _ => hP.1.1).2 ?_
    rw [average_repeat hβ]
    exact hP.1
  refine ⟨(proposition_11_12_iff hδ hT h1).2 ?_, ?_⟩
  · rwa [average_repeat hβ]
  · rw [revenue_eq hβ, average_repeat hβ]

/-- **Different static optima in different periods.** If every `P τ` is an optimal static mechanism
with an integrable payment, then using `P τ` in period `τ` is optimal. So with two optimal prices
the price may change over time, and the optimal dynamic mechanism is not unique. -/
theorem proposition_11_12_general (hδ : 0 ≤ δ) (hT : 0 < T) {P : Fin T → DirectMechanism}
    (hP : ∀ τ, (P τ).IsOptimal m S) (hi : ∀ τ, Integrable (P τ).t m) :
    (ofPeriods P).IsOptimal δ m S := by
  have hF : (ofPeriods P).IsFeasible δ S := by
    refine ⟨fun τ => (hP τ).1.1, fun θ hθ r hr => ?_, fun θ hθ => ?_⟩
    · exact Finset.sum_le_sum fun τ _ =>
        mul_le_mul_of_nonneg_left ((hP τ).1.2.1 θ hθ r hr) (pow_nonneg hδ _)
    · change 0 ≤ ∑ τ : Fin T, δ ^ (τ : ℕ) * (P τ).payoff θ
      exact Finset.sum_nonneg fun τ _ => mul_nonneg (pow_nonneg hδ _) ((hP τ).1.2.2 θ hθ)
  have h0 := hP ⟨0, hT⟩
  obtain ⟨h1, h2⟩ := proposition_11_12_repeat (δ := δ) hδ hT h0
  refine ⟨hF, fun K' hK' => (h1.2 K' hK').trans ?_⟩
  have e : (ofPeriods P).revenue δ m = ∑ τ : Fin T, ∫ θ, δ ^ (τ : ℕ) * (P τ).t θ ∂m :=
    integral_finsetSum _ fun τ _ => (hi τ).const_mul _
  rw [h2, e, discountSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun τ _ => ?_
  refine (mul_le_mul_of_nonneg_left ((hP τ).2 _ h0.1) (pow_nonneg hδ _)).trans ?_
  exact (integral_const_mul _ _).ge

/-- **Proposition 11.12** (Börgers, pp. 229-230). Let the type have a positive density on
`[θ̲, θ̄]`, `θ̲ ≥ 0`, let `p*` maximise `p (1 - F(p))`, and let `(qˢ, tˢ)` be the posted price `p*`:
types `θ ≥ p*` get the good and pay `p*`, the others get nothing and pay nothing. Then the
repetition of this mechanism in all periods is optimal among all incentive compatible and
individually rational dynamic mechanisms. The seller's expected utility is
`p* (1 - F(p*)) β`. -/
theorem proposition_11_12 (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ} (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p))
    (hδ : 0 ≤ δ) (hT : 0 < T) {K : RepeatedMechanism T}
    (hK : ∀ τ θ, K.q τ θ = (if p ≤ θ then 1 else 0) ∧ K.t τ θ = if p ≤ θ then p else 0) :
    K.IsOptimal δ D.measure (Set.Icc D.lo D.hi) ∧
      K.revenue δ D.measure = p * (1 - D.cdf p) * discountSum δ T := by
  have := D.isProbabilityMeasure
  have e : K = ofPeriods fun _ => postedPrice p 1 := by
    have h1 : ∀ θ, (postedPrice p 1).q θ = if p ≤ θ then 1 else 0 := fun θ => by
      simp only [postedPrice]
      rcases lt_trichotomy p θ with h | h | h
      · simp only [h, h.le, ↓reduceIte]
      · simp [h]
      · simp only [not_lt.2 h.le, not_le.2 h, h.ne, ↓reduceIte]
    have h2 : ∀ θ, (postedPrice p 1).t θ = if p ≤ θ then p else 0 := fun θ => by
      have : (postedPrice p 1).t θ = p * (postedPrice p 1).q θ := rfl
      rw [this, h1]
      split_ifs <;> ring
    change (⟨K.q, K.t⟩ : RepeatedMechanism T) = ⟨fun _ => _, fun _ => _⟩
    congr 1
    · funext τ θ
      rw [(hK τ θ).1, h1]
    · funext τ θ
      rw [(hK τ θ).2, h2]
  have hP : (postedPrice p 1).IsOptimal D.measure (Set.Icc D.lo D.hi) := by
    refine proposition_2_5_general h0 D.lo_lt_hi.le D.measure_compl_Icc fun p' hp' => ?_
    rw [D.measureReal_Ici hp, D.measureReal_Ici hp']
    exact hmax p' hp'
  obtain ⟨h1, h2⟩ := proposition_11_12_repeat (δ := δ) hδ hT hP
  rw [e]
  refine ⟨h1, ?_⟩
  rw [h2, postedPrice_one_revenue, D.measureReal_Ici hp, mul_comm]

/-- **Every selling procedure** (Börgers, pp. 230-231). Let the seller commit to any procedure over
the `T` periods, in which what happens later may depend on the buyer's earlier behaviour. A complete
plan `s` of the buyer leads to the probabilities `win s τ` and the expected payments `pay s τ`. If
every type `θ` chooses a best plan `σ θ`, and gets at least zero, then the seller earns at most what
he earns with the constant price `p*`: "any mechanism that responds to the buyer's buying behaviour"
cannot do better, because the buyer adapts her behaviour. -/
theorem proposition_11_12_all_procedures (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ}
    (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p))
    (hδ : 0 ≤ δ) (hT : 0 < T) {A : Type*} (win pay : A → Fin T → ℝ)
    (hw : ∀ s τ, win s τ ∈ Set.Icc (0 : ℝ) 1) (σ : ℝ → A)
    (hσ : ∀ θ ∈ Set.Icc D.lo D.hi, ∀ s, ∑ τ : Fin T, δ ^ (τ : ℕ) * (θ * win s τ - pay s τ) ≤
      ∑ τ : Fin T, δ ^ (τ : ℕ) * (θ * win (σ θ) τ - pay (σ θ) τ))
    (hir : ∀ θ ∈ Set.Icc D.lo D.hi,
      0 ≤ ∑ τ : Fin T, δ ^ (τ : ℕ) * (θ * win (σ θ) τ - pay (σ θ) τ)) :
    ∫ θ, ∑ τ : Fin T, δ ^ (τ : ℕ) * pay (σ θ) τ ∂D.measure ≤
      p * (1 - D.cdf p) * discountSum δ T := by
  set K₀ : RepeatedMechanism T :=
    ⟨fun _ θ => if p ≤ θ then 1 else 0, fun _ θ => if p ≤ θ then p else 0⟩ with hK₀
  obtain ⟨h1, h2⟩ := proposition_11_12 (K := K₀) D h0 hp hmax hδ hT fun _ _ => ⟨rfl, rfl⟩
  rw [← h2]
  exact h1.2 ⟨fun τ θ => win (σ θ) τ, fun τ θ => pay (σ θ) τ⟩
    ⟨fun τ θ _ => hw _ τ, fun θ hθ r _ => hσ θ hθ (σ r), hir⟩

/-- **No optimal mechanism responds to the buyer's behaviour** (Börgers, pp. 230-231: "the
mechanism does not display any real dynamics", "any mechanism that responds to the buyer's buying
behavior is suboptimal"), if the optimal price `p*` is unique and `δ > 0`. In every optimal dynamic
mechanism types above `p*` get the good in every period, and types below `p*` in no period; the
present value of the payments is `p* β` and `0`. (How the payments are spread over the periods is
not determined.) -/
theorem claim_11_3_no_response (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ}
    (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' ≠ p → p' * (1 - D.cdf p') < p * (1 - D.cdf p))
    (hδ : 0 < δ) (hT : 0 < T) {K : RepeatedMechanism T}
    (hK : K.IsOptimal δ D.measure (Set.Icc D.lo D.hi)) : ∀ θ ∈ Set.Icc D.lo D.hi,
      (p < θ → (∀ τ, K.q τ θ = 1) ∧
        ∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ = p * discountSum δ T) ∧
      (θ < p → (∀ τ, K.q τ θ = 0) ∧ ∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ = 0) := by
  have hβ := discountSum_pos hδ.le hT
  obtain ⟨h1, h2, -⟩ := proposition_2_5_unique_density D h0 hp hmax
    ((proposition_11_12_iff hδ.le hT hK.1).1 hK)
  intro θ hθ
  have hq := fun τ => hK.1.1 τ θ hθ
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h1 θ hθ h
    refine ⟨fun τ => ?_, (div_eq_iff hβ.ne').1 h4⟩
    have h5 : ∑ τ : Fin T, δ ^ (τ : ℕ) * K.q τ θ = 1 * discountSum δ T :=
      (div_eq_iff hβ.ne').1 h3
    have h6 : ∑ τ : Fin T, δ ^ (τ : ℕ) * (1 - K.q τ θ) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [h5, discountSum]
      ring
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
      mul_nonneg (pow_nonneg hδ.le _) (sub_nonneg.2 (hq τ).2)).1 h6 τ (Finset.mem_univ _)
    linarith [(mul_eq_zero.1 h7).resolve_left (pow_ne_zero _ hδ.ne')]
  · intro h
    obtain ⟨h3, h4⟩ := h2 θ hθ h
    refine ⟨fun τ => ?_, (div_eq_zero_iff.1 h4).resolve_right hβ.ne'⟩
    have h5 : ∑ τ : Fin T, δ ^ (τ : ℕ) * K.q τ θ = 0 :=
      (div_eq_zero_iff.1 h3).resolve_right hβ.ne'
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
      mul_nonneg (pow_nonneg hδ.le _) (hq τ).1).1 h5 τ (Finset.mem_univ _)
    exact (mul_eq_zero.1 h7).resolve_left (pow_ne_zero _ hδ.ne')

/-- **An instance** (types uniform on `[0, 1]`): repeating the price `1/2` is optimal, it earns
`β/4`, and in every optimal mechanism the types above `1/2` get the good in every period and the
types below `1/2` in no period. -/
theorem proposition_11_12_uniform (hδ : 0 < δ) (hT : 0 < T) :
    (ofPeriods fun _ => postedPrice (1 / 2) 1 : RepeatedMechanism T).IsOptimal δ
      uniform01.measure (Set.Icc 0 1) ∧
    (ofPeriods fun _ => postedPrice (1 / 2) 1 : RepeatedMechanism T).revenue δ
      uniform01.measure = discountSum δ T * (1 / 4) ∧
    ∀ K : RepeatedMechanism T, K.IsOptimal δ uniform01.measure (Set.Icc 0 1) →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ τ, (1 / 2 < θ → K.q τ θ = 1) ∧ (θ < 1 / 2 → K.q τ θ = 0) := by
  obtain ⟨h1, h2, -⟩ := proposition_2_5_uniform
  obtain ⟨h3, h4⟩ := proposition_11_12_repeat (δ := δ) hδ.le hT h1
  refine ⟨h3, by rw [h4, h2], fun K hK θ hθ τ => ?_⟩
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc uniform01.lo uniform01.hi :=
    ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) ≤ 1 by norm_num⟩
  have h5 := claim_11_3_no_response uniform01 le_rfl hmem (fun p' hp' hne => ?_) hδ hT hK θ hθ
  · exact ⟨fun h => (h5.1 h).1 τ, fun h => (h5.2 h).1 τ⟩
  · rw [uniform01_cdf hp', uniform01_cdf hmem]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne)]

/-! ### Commitment -/

/-- **After a refusal both sides gain from a lower price** (Börgers, pp. 230-231). If the buyer
refuses the price `p`, then `θ < p`, and she will never buy at `p`. For every lower price `p' > 0`
in the support, the seller, who has no cost, earns a positive expected amount given `θ < p`,
instead of zero, and every type `θ ∈ (p', p)` gains `θ - p' > 0`. So the optimal mechanism is not
renegotiation-proof. -/
theorem claim_11_3_lower_after_refusal (D : TypeDensity) {p p' : ℝ}
    (hp : p ≤ D.hi) (hp' : D.lo ≤ p') (h0 : 0 < p') (h : p' < p) :
    0 < p' * (D.measure.real (Set.Ici p' ∩ Set.Iio p) / D.measure.real (Set.Iio p)) ∧
    p * (D.measure.real (Set.Ici p ∩ Set.Iio p) / D.measure.real (Set.Iio p)) = 0 ∧
    ∀ θ ∈ Set.Ioo p' p, θ - p < 0 ∧ 0 < θ - p' := by
  have := D.isProbabilityMeasure
  have h1 : 0 < D.measure.real (Set.Ici p' ∩ Set.Iio p) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    refine ((D.measure_Ioo_pos hp' h hp).trans_le (measure_mono fun x hx => ?_)).ne'
    exact ⟨hx.1.le, hx.2⟩
  have h2 : 0 < D.measure.real (Set.Iio p) :=
    h1.trans_le (measureReal_mono Set.inter_subset_right)
  refine ⟨mul_pos h0 (div_pos h1 h2), ?_, fun θ hθ => ⟨sub_neg.2 hθ.2, sub_pos.2 hθ.1⟩⟩
  have e : Set.Ici p ∩ Set.Iio p = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
    exact fun h => absurd h.2 (not_lt.2 h.1)
  rw [e, measureReal_empty, zero_div, mul_zero]

/-- **It is not profitable to raise the price after a purchase** (Börgers, p. 231). The book says
that buying at `p*` "reveals to the seller that her valuation exceeds `p*`, which makes it
profitable for the seller to raise the price a little bit". This is false: given `θ ≥ p*`, the
price `p*` earns `p*` for sure, and a higher price `p'` earns `p' Pr(θ ≥ p' | θ ≥ p*)`, which is
at most `p*`, and strictly less if `p*` is the only optimal price. -/
theorem claim_11_3_raise_printed_false (D : TypeDensity) {p : ℝ} (hp : p ∈ Set.Ico D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p)) :
    p * (D.measure.real (Set.Ici p) / D.measure.real (Set.Ici p)) = p ∧
    (∀ p' ∈ Set.Icc p D.hi,
      p' * (D.measure.real (Set.Ici p') / D.measure.real (Set.Ici p)) ≤ p) ∧
    ∀ p' ∈ Set.Icc p D.hi, p' * (1 - D.cdf p') ≠ p * (1 - D.cdf p) →
      p' * (D.measure.real (Set.Ici p') / D.measure.real (Set.Ici p)) < p := by
  have := D.isProbabilityMeasure
  have hp1 : p ∈ Set.Icc D.lo D.hi := Set.Ico_subset_Icc_self hp
  have h1 : 0 < D.measure.real (Set.Ici p) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    refine ((D.measure_Ioo_pos hp.1 hp.2 le_rfl).trans_le (measure_mono fun x hx => ?_)).ne'
    exact hx.1.le
  have hle : ∀ p' ∈ Set.Icc p D.hi, p' ∈ Set.Icc D.lo D.hi := fun p' h =>
    ⟨hp.1.trans h.1, h.2⟩
  refine ⟨by rw [div_self h1.ne', mul_one], fun p' h => ?_, fun p' h hne => ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ h1, D.measureReal_Ici hp1, D.measureReal_Ici (hle p' h)]
    exact hmax p' (hle p' h)
  · rw [← mul_div_assoc, div_lt_iff₀ h1, D.measureReal_Ici hp1, D.measureReal_Ici (hle p' h)]
    exact lt_of_le_of_ne (hmax p' (hle p' h)) hne

/-- **A responsive price changes the buyer's behaviour** (Börgers, p. 231). Let the price in the
first of two periods be `p`, and in the second period `p` after a purchase and `p' < p` after a
refusal. Then buying in both periods gives type `θ` the utility `(1 + δ)(θ - p)`, and waiting for
the lower price gives `δ (θ - p')`. If the buyer discounts the future with `δ > 0`, then the types
in `(p, p + δ (p - p'))`, who would buy at a constant price `p`, prefer to refuse. -/
theorem claim_11_3_waiting (hδ : 0 < δ) {p p' : ℝ} (h : p' < p) :
    p < p + δ * (p - p') ∧ ∀ θ ∈ Set.Ioo p (p + δ * (p - p')),
      0 < (θ - p) + δ * (θ - p) ∧ (θ - p) + δ * (θ - p) < δ * (θ - p') := by
  have h1 : 0 < δ * (p - p') := mul_pos hδ (sub_pos.2 h)
  refine ⟨by linarith, fun θ hθ => ?_⟩
  have h2 : 0 < δ * (θ - p) := mul_pos hδ (sub_pos.2 hθ.1)
  constructor
  · linarith [hθ.1]
  · linarith [hθ.2]

/-- **Endnote 1** (Börgers, p. 234). If the buyer and the seller have different discount factors and
there are at least two periods, then money transfers between the periods alone make both of them
better off by any amount: "the intertemporal gains of trade are infinite". With a common discount
factor the transfers `t` give the buyer `-x` if they give the seller `x`. -/
theorem endnote_11_1 {δB δS : ℝ} (hne : δB ≠ δS) (hT : 2 ≤ T) :
    (∀ N : ℝ, ∃ t : Fin T → ℝ,
      N ≤ -∑ τ : Fin T, δB ^ (τ : ℕ) * t τ ∧ N ≤ ∑ τ : Fin T, δS ^ (τ : ℕ) * t τ) ∧
    ∀ t : Fin T → ℝ, (-∑ τ : Fin T, δB ^ (τ : ℕ) * t τ) + ∑ τ : Fin T, δB ^ (τ : ℕ) * t τ = 0 := by
  refine ⟨fun N => ?_, fun t => neg_add_cancel _⟩
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
  -- pay `x` in the first period and `y` in the second
  have key : ∀ (d x y : ℝ), ∑ τ : Fin (n + 2), d ^ (τ : ℕ) *
      (if (τ : ℕ) = 0 then x else if (τ : ℕ) = 1 then y else 0) = x + d * y := by
    intro d x y
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp
  have hd : δS - δB ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set y := 2 * |N| / (δS - δB) with hy
  refine ⟨fun τ => if (τ : ℕ) = 0 then -((δB + δS) / 2 * y) else if (τ : ℕ) = 1 then y else 0,
    ?_, ?_⟩
  · rw [key]
    have : -(-((δB + δS) / 2 * y) + δB * y) = (δS - δB) * y / 2 := by ring
    rw [this, hy, mul_div_cancel₀ _ hd, mul_div_cancel_left₀ _ two_ne_zero]
    exact le_abs_self N
  · rw [key]
    have : -((δB + δS) / 2 * y) + δS * y = (δS - δB) * y / 2 := by ring
    rw [this, hy, mul_div_cancel₀ _ hd, mul_div_cancel_left₀ _ two_ne_zero]
    exact le_abs_self N

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dynamic allocations with several buyers

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.3, the last paragraph
(p. 231). The book says that the arguments of the section apply unchanged to several buyers whose
valuations do not change over time, and that the optimal mechanism then repeats the optimal static
auction, a second-price auction with an optimally chosen reserve price.

* `claim_11_3_many_repeat`: the averaging argument with several buyers. If a static auction is
  optimal, then repeating it in every period is optimal among all dynamic mechanisms.
* `premiumAlloc`, `premiumPay`: the second-price auction in which buyer `i` pays the premium `c i`
  on top of the price. With equal premia `r` this is the second-price auction with reserve price
  `r`.
* `claim_11_3_many_second_price`: the claim of the book for identically distributed types with an
  increasing virtual valuation, `claim_11_3_many_uniform` an instance.
* `claim_11_3_many_printed_false`: without identical distributions the claim is false.

The static auctions are those of MWG, Section 23.F: `y θ i` is the probability that buyer `i` gets
the good, and `t θ i` is the transfer *to* buyer `i`, so buyer `i` pays `-t θ i`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory MWG.MechanismDesign Function

variable {ι : Type*} [Fintype ι]

/-- A dynamic direct mechanism with several buyers (Börgers, p. 231): the allocations and the
transfers to the buyers in the periods, as functions of the reported types. -/
structure RepeatedAuction (T : ℕ) (ι : Type*) where
  y : Fin T → (ι → ℝ) → ι → ℝ
  t : Fin T → (ι → ℝ) → ι → ℝ

namespace RepeatedAuction

variable {T : ℕ} (K : RepeatedAuction T ι) (δ : ℝ) (D : ι → TypeDensity)

/-- Buyer `i`'s expected discounted utility from the report `r` if the type is `x`. -/
noncomputable def report [DecidableEq ι] (i : ι) (x r : ℝ) : ℝ :=
  ∑ τ : Fin T, δ ^ (τ : ℕ) * ∫ θ, linU allocV i (K.y τ (update θ i r), K.t τ (update θ i r)) x
    ∂Measure.pi (fun j => (D j).measure)

/-- Feasible dynamic mechanisms: at most one buyer gets the good in each period, the expectations
exist, and the mechanism is Bayesian incentive compatible and interim individually rational for
the discounted sums of the utilities. -/
def IsFeasible [DecidableEq ι] : Prop :=
  (∀ τ, ∀ θ, (∀ i, θ i ∈ Set.Icc (D i).lo (D i).hi) → FeasAlloc (K.y τ θ)) ∧
    (∀ τ, InterimIntegrable (Measure.pi fun j => (D j).measure) allocV (K.y τ) (K.t τ)
      (fun i => (D i).lo) (fun i => (D i).hi)) ∧
    (∀ τ i, Integrable (fun θ => K.t τ θ i) (Measure.pi fun j => (D j).measure)) ∧
    (∀ τ i, Integrable (fun θ => K.y τ θ i * (D i).virtualValue (θ i))
      (Measure.pi fun j => (D j).measure)) ∧
    (∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, ∀ r ∈ Set.Icc (D i).lo (D i).hi,
      K.report δ D i x r ≤ K.report δ D i x x) ∧
    ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ K.report δ D i x x

/-- The seller's expected discounted revenue. -/
noncomputable def revenue : ℝ :=
  ∑ i, ∫ θ, ∑ τ : Fin T, δ ^ (τ : ℕ) * -K.t τ θ i ∂Measure.pi (fun j => (D j).measure)

/-- The mechanism maximises the seller's revenue among all feasible dynamic mechanisms. -/
def IsOptimal [DecidableEq ι] : Prop :=
  K.IsFeasible δ D ∧ ∀ K' : RepeatedAuction T ι, K'.IsFeasible δ D →
    K'.revenue δ D ≤ K.revenue δ D

/-- The averages over the periods of the allocations. -/
noncomputable def avgY (θ : ι → ℝ) (i : ι) : ℝ :=
  (∑ τ : Fin T, δ ^ (τ : ℕ) * K.y τ θ i) / discountSum δ T

/-- The averages over the periods of the transfers. -/
noncomputable def avgT (θ : ι → ℝ) (i : ι) : ℝ :=
  (∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ i) / discountSum δ T

variable {K δ D}

theorem integral_avg [DecidableEq ι] (hK : K.IsFeasible δ D) {i : ι} (x : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (D i).lo (D i).hi) :
    ∫ θ, linU allocV i (K.avgY δ (update θ i r), K.avgT δ (update θ i r)) x
      ∂Measure.pi (fun j => (D j).measure) = K.report δ D i x r / discountSum δ T := by
  have h1 : ∀ θ : ι → ℝ, linU allocV i (K.avgY δ (update θ i r), K.avgT δ (update θ i r)) x =
      (∑ τ : Fin T, δ ^ (τ : ℕ) *
        linU allocV i (K.y τ (update θ i r), K.t τ (update θ i r)) x) / discountSum δ T := by
    intro θ
    simp only [linU, allocV, avgY, avgT]
    rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun τ _ => by ring
  simp_rw [h1]
  rw [integral_div, integral_finsetSum _ fun τ _ => ?_, report]
  · simp_rw [integral_const_mul]
  · exact (((hK.2.1 τ i r hr).1.const_mul x).add (hK.2.1 τ i r hr).2).const_mul _

/-- The static mechanism of the averages is feasible (Börgers, pp. 230-231). -/
theorem avg_isFeasible [DecidableEq ι] (hδ : 0 ≤ δ) (hT : 0 < T) (hK : K.IsFeasible δ D) :
    OptAuctionFeasible D (K.avgY δ) (K.avgT δ) := by
  have hβ := discountSum_pos hδ hT
  have hII : InterimIntegrable (Measure.pi fun j => (D j).measure) allocV (K.avgY δ) (K.avgT δ)
      (fun i => (D i).lo) (fun i => (D i).hi) := fun i a ha =>
    ⟨(integrable_finsetSum _ fun τ _ => (hK.2.1 τ i a ha).1.const_mul _).div_const _,
      (integrable_finsetSum _ fun τ _ => (hK.2.1 τ i a ha).2.const_mul _).div_const _⟩
  refine ⟨fun θ hθ => ⟨fun i => div_nonneg (Finset.sum_nonneg fun τ _ =>
    mul_nonneg (pow_nonneg hδ _) ((hK.1 τ θ hθ).1 i)) hβ.le, ?_⟩, hII, fun i x hx r hr => ?_,
    fun i => (integrable_finsetSum _ fun τ _ => (hK.2.2.1 τ i).const_mul _).div_const _,
    fun i => ?_, fun i x hx => ?_⟩
  · change ∑ i, (∑ τ : Fin T, δ ^ (τ : ℕ) * K.y τ θ i) / discountSum δ T ≤ 1
    rw [← Finset.sum_div, div_le_one hβ, Finset.sum_comm]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (pow_nonneg hδ _) (hK.1 τ θ hθ).2
  · rw [integral_avg hK x hr, integral_avg hK x hx]
    exact div_le_div_of_nonneg_right (hK.2.2.2.2.1 i x hx r hr) hβ.le
  · have e : (fun θ => K.avgY δ θ i * (D i).virtualValue (θ i)) = fun θ =>
        (∑ τ : Fin T, δ ^ (τ : ℕ) * (K.y τ θ i * (D i).virtualValue (θ i))) /
          discountSum δ T := by
      funext θ
      rw [avgY, div_mul_eq_mul_div, Finset.sum_mul]
      simp only [mul_assoc]
    rw [e]
    exact (integrable_finsetSum _ fun τ _ => (hK.2.2.2.1 τ i).const_mul _).div_const _
  · have h := integral_avg hK x hx
    rw [eq_23_D_10 (hII i x hx).1 (hII i x hx).2] at h
    rw [interimU, h]
    exact div_nonneg (hK.2.2.2.2.2 i x hx) hβ.le

theorem revenue_eq (hβ : discountSum δ T ≠ 0) :
    K.revenue δ D = discountSum δ T * auctionRevenue D (K.avgT δ) := by
  rw [revenue, auctionRevenue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext θ
  rw [avgT, mul_neg, mul_div_cancel₀ _ hβ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun τ _ => mul_neg _ _

theorem repeat_isFeasible [DecidableEq ι] (hδ : 0 ≤ δ) {y t : (ι → ℝ) → ι → ℝ}
    (h : OptAuctionFeasible D y t) :
    (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).IsFeasible δ D := by
  have e : ∀ i x r, (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).report δ D i x r =
      discountSum δ T * ∫ θ, linU allocV i (y (update θ i r), t (update θ i r)) x
        ∂Measure.pi (fun j => (D j).measure) := fun i x r => by
    rw [discountSum, Finset.sum_mul]
    rfl
  have hβ : 0 ≤ discountSum δ T := Finset.sum_nonneg fun τ _ => pow_nonneg hδ _
  refine ⟨fun _ => h.1, fun _ => h.2.1, fun _ => h.2.2.2.1, fun _ => h.2.2.2.2.1,
    fun i x hx r hr => ?_, fun i x hx => ?_⟩
  · rw [e, e]
    exact mul_le_mul_of_nonneg_left (h.2.2.1 i x hx r hr) hβ
  · rw [e, eq_23_D_10 (h.2.1 i x hx).1 (h.2.1 i x hx).2]
    exact mul_nonneg hβ (h.2.2.2.2.2 i x hx)

theorem repeat_revenue (hβ : discountSum δ T ≠ 0) (y t : (ι → ℝ) → ι → ℝ) :
    (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).revenue δ D =
      discountSum δ T * auctionRevenue D t := by
  rw [revenue_eq hβ]
  congr 2
  funext θ i
  simp only [avgT, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ hβ

end RepeatedAuction

/-- **Several buyers, the averaging argument** (Börgers, p. 231). If the static auction `(y, t)` is
optimal among all Bayesian incentive compatible and individually rational auctions, then repeating
it in every period is optimal among all dynamic mechanisms, and a dynamic mechanism is
optimal iff its average is an optimal static auction. -/
theorem claim_11_3_many_repeat [DecidableEq ι] {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T)
    {D : ι → TypeDensity} {y t : (ι → ℝ) → ι → ℝ} (h : OptAuctionFeasible D y t)
    (hopt : ∀ y' t', OptAuctionFeasible D y' t' → auctionRevenue D t' ≤ auctionRevenue D t) :
    (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).IsOptimal δ D ∧
      (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).revenue δ D =
        discountSum δ T * auctionRevenue D t ∧
      ∀ K : RepeatedAuction T ι, K.IsFeasible δ D → (K.IsOptimal δ D ↔
        auctionRevenue D (K.avgT δ) = auctionRevenue D t) := by
  have hβ := discountSum_pos hδ hT
  have h1 := RepeatedAuction.repeat_revenue (T := T) (D := D) hβ.ne' y t
  have h2 : ∀ K : RepeatedAuction T ι, K.IsFeasible δ D →
      K.revenue δ D ≤ discountSum δ T * auctionRevenue D t := fun K hK => by
    rw [RepeatedAuction.revenue_eq hβ.ne']
    exact mul_le_mul_of_nonneg_left (hopt _ _ (RepeatedAuction.avg_isFeasible hδ hT hK)) hβ.le
  have h3 := RepeatedAuction.repeat_isFeasible (T := T) hδ h
  refine ⟨⟨h3, fun K hK => (h2 K hK).trans h1.ge⟩, h1, fun K hK => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩
  · refine le_antisymm (hopt _ _ (RepeatedAuction.avg_isFeasible hδ hT hK)) ?_
    have h5 := h4.2 _ h3
    rw [h1, RepeatedAuction.revenue_eq hβ.ne'] at h5
    exact le_of_mul_le_mul_left h5 hβ
  · refine ⟨hK, fun K' hK' => (h2 K' hK').trans ?_⟩
    rw [RepeatedAuction.revenue_eq hβ.ne', h4]

/-! ### Second-price auctions -/

variable [LinearOrder ι]

/-- The allocation of the second-price auction in which buyer `i` pays the premium `c i` on top of
the price: the highest positive `θ i - c i` wins. With `c i = r` for all `i`: the highest type wins
if it exceeds the reserve price `r`. Ties are broken by the number of the buyer. -/
noncomputable def premiumAlloc (c θ : ι → ℝ) (i : ι) : ℝ := topAlloc (fun j => θ j - c j) i

/-- The payment: the winner pays `c i` plus the highest positive `θ j - c j` of the others. With
`c i = r` this is the maximum of `r` and the second-highest type (`premiumPay_reserve`). -/
noncomputable def premiumPay (c θ : ι → ℝ) (i : ι) : ℝ :=
  premiumAlloc c θ i * (c i + rivalBid (fun j => θ j - c j) i)

/-- With equal premia the price is the maximum of the reserve price `r` and the other buyers'
types. -/
theorem premiumPay_reserve (r : ℝ) (θ : ι → ℝ) (i : ι) :
    r ≤ r + rivalBid (fun j => θ j - r) i ∧
      (∀ j, j ≠ i → θ j ≤ r + rivalBid (fun j => θ j - r) i) ∧
      ∀ x, r ≤ x → (∀ j, j ≠ i → θ j ≤ x) → r + rivalBid (fun j => θ j - r) i ≤ x := by
  refine ⟨le_add_of_nonneg_right (rivalBid_nonneg _ _), fun j hj => ?_, fun x hx h => ?_⟩
  · linarith [le_rivalBid (fun j => θ j - r) hj]
  · linarith [rivalBid_le (b := fun j => θ j - r) (i := i) (sub_nonneg.2 hx)
      fun j hj => sub_le_sub_right (h j hj) r]

omit [Fintype ι] in
theorem premium_update (c θ : ι → ℝ) (i : ι) (a : ℝ) :
    (fun j => update θ i a j - c j) = update (fun j => θ j - c j) i (a - c i) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [update_of_ne h]

/-- The utility of type `x` who reports `a`, against the types `θ` of the others. -/
theorem premium_utility (c θ : ι → ℝ) (i : ι) (x a : ℝ) :
    linU allocV i (premiumAlloc c (update θ i a), fun j => -premiumPay c (update θ i a) j) x =
      topAlloc (update (fun j => θ j - c j) i (a - c i)) i *
        (x - c i - rivalBid (fun j => θ j - c j) i) := by
  simp only [linU, allocV, premiumPay, premiumAlloc, premium_update, rivalBid_update]
  ring

omit [Fintype ι] [LinearOrder ι] in
theorem measurable_sub_premium (c : ι → ℝ) : Measurable fun (θ : ι → ℝ) j => θ j - c j :=
  measurable_id.sub_const c

theorem measurable_premiumAlloc (c : ι → ℝ) (i : ι) :
    Measurable fun θ : ι → ℝ => premiumAlloc c θ i :=
  (topAlloc_isRule.meas i).comp (measurable_sub_premium c)

theorem premiumAlloc_mem (c θ : ι → ℝ) (i : ι) : premiumAlloc c θ i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (topAlloc_optimal fun j => θ j - c j).1
  exact ⟨h.1 i, (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2⟩

theorem premiumPay_bound (D : ι → TypeDensity) (c θ : ι → ℝ) (i : ι)
    (hθ : ∀ j, θ j ∈ Set.Icc (D j).lo (D j).hi) :
    |premiumPay c θ i| ≤ |c i| + ∑ j, (|(D j).hi| + |c j|) := by
  have h1 := premiumAlloc_mem c θ i
  have h2 : rivalBid (fun j => θ j - c j) i ≤ ∑ j, (|(D j).hi| + |c j|) := by
    refine rivalBid_le (Finset.sum_nonneg fun j _ => by positivity) fun j _ => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => |(D j).hi| + |c j|)
      (fun j _ => by positivity) (Finset.mem_univ j))
    linarith [(hθ j).2, le_abs_self (D j).hi, neg_abs_le (c j)]
  have h3 := rivalBid_nonneg (fun j => θ j - c j) i
  rw [premiumPay, abs_mul, abs_of_nonneg h1.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans ((abs_add_le _ _).trans ?_)
  rw [abs_of_nonneg h3]
  linarith

theorem measurable_premiumPay (c : ι → ℝ) (i : ι) :
    Measurable fun θ : ι → ℝ => premiumPay c θ i := by
  have h : Measurable fun θ : ι → ℝ => rivalBid (fun j => θ j - c j) i :=
    (measurable_rivalBid i).comp (measurable_sub_premium c)
  exact (measurable_premiumAlloc c i).mul (h.const_add (c i))

omit [LinearOrder ι] in
theorem ae_pi_mem_support (D : ι → TypeDensity) :
    ∀ᵐ θ ∂Measure.pi (fun j => (D j).measure), ∀ j, θ j ∈ Set.Icc (D j).lo (D j).hi := by
  have : ∀ j, IsProbabilityMeasure (D j).measure := fun j => (D j).isProbabilityMeasure
  refine ae_all_iff.2 fun j => ?_
  have h : ∀ᵐ x ∂(D j).measure, x ∈ Set.Icc (D j).lo (D j).hi := (D j).measure_compl_Icc
  exact (measurePreserving_eval (fun j => (D j).measure) j).quasiMeasurePreserving.ae h

/-- These auctions are Bayesian incentive compatible and individually rational for all
distributions of the types; if `c i ≥ θ̲_i`, then the lowest type of buyer `i` gets zero. -/
theorem premium_isFeasible (D : ι → TypeDensity) (c : ι → ℝ) :
    OptAuctionFeasible D (premiumAlloc c) (fun θ i => -premiumPay c θ i) ∧
      ∀ i, (D i).lo ≤ c i → interimU (Measure.pi fun j => (D j).measure) allocV (premiumAlloc c)
        (fun θ i => -premiumPay c θ i) i (D i).lo = 0 := by
  have : ∀ j, IsProbabilityMeasure (D j).measure := fun j => (D j).isProbabilityMeasure
  have hae := ae_pi_mem_support D
  have hII : InterimIntegrable (Measure.pi fun j => (D j).measure) allocV (premiumAlloc c)
      (fun θ i => -premiumPay c θ i) (fun i => (D i).lo) (fun i => (D i).hi) := by
    intro i a ha
    have hm : Measurable fun θ : ι → ℝ => update θ i a := measurable_update_left
    refine ⟨Integrable.of_bound ((measurable_premiumAlloc c i).comp hm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => ?_), Integrable.of_bound
      ((measurable_premiumPay c i).comp hm).neg.aestronglyMeasurable
      (|c i| + ∑ j, (|(D j).hi| + |c j|)) (hae.mono fun θ hθ => ?_)⟩
    · have h := premiumAlloc_mem c (update θ i a) i
      exact (abs_of_nonneg h.1).trans_le h.2
    · refine (abs_neg _).trans_le (premiumPay_bound D c _ i fun j => ?_)
      rcases eq_or_ne j i with rfl | hj
      · simpa using ha
      · simpa [update_of_ne hj] using hθ j
  have hU : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      interimU (Measure.pi fun j => (D j).measure) allocV (premiumAlloc c)
        (fun θ i => -premiumPay c θ i) i x =
      ∫ θ, max (x - c i - rivalBid (fun j => θ j - c j) i) 0
        ∂Measure.pi (fun j => (D j).measure) := by
    intro i x hx
    rw [interimU, ← eq_23_D_10 (hII i x hx).1 (hII i x hx).2]
    congr 1
    funext θ
    rw [premium_utility]
    exact (claim_11_2_handicap_dominant _ i x (c i)).1
  refine ⟨⟨fun θ _ => (topAlloc_optimal _).1, hII, fun i x hx r hr => ?_, fun i => ?_, fun i => ?_,
    fun i x hx => ?_⟩, fun i hc => ?_⟩
  · refine integral_mono (((hII i r hr).1.const_mul x).add (hII i r hr).2)
      (((hII i x hx).1.const_mul x).add (hII i x hx).2) fun θ => ?_
    change linU allocV i (premiumAlloc c (update θ i r),
        fun j => -premiumPay c (update θ i r) j) x ≤
      linU allocV i (premiumAlloc c (update θ i x), fun j => -premiumPay c (update θ i x) j) x
    rw [premium_utility, premium_utility]
    exact (claim_11_2_handicap_dominant _ i x (c i)).2 _
  · refine Integrable.of_bound (measurable_premiumPay c i).neg.aestronglyMeasurable
      (|c i| + ∑ j, (|(D j).hi| + |c j|)) (hae.mono fun θ hθ => ?_)
    exact (abs_neg _).trans_le (premiumPay_bound D c _ i hθ)
  · have hv : Integrable (fun θ : ι → ℝ => (D i).virtualValue (θ i))
        (Measure.pi fun j => (D j).measure) :=
      (measurePreserving_eval (fun j => (D j).measure) i).integrable_comp_of_integrable
        (oa_integrable_virtualValue (D i))
    refine hv.bdd_mul (c := 1)
      (measurable_premiumAlloc c i).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
    have h := premiumAlloc_mem c θ i
    exact (abs_of_nonneg h.1).trans_le h.2
  · rw [hU i x hx]
    exact integral_nonneg fun θ => le_max_right _ _
  · rw [hU i _ ⟨le_rfl, (D i).lo_lt_hi.le⟩]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun θ => max_eq_right ?_)
    linarith [rivalBid_nonneg (fun j => θ j - c j) i]

/-- The revenue of a feasible auction is at most the expected virtual valuation of the winner,
with equality for the premium auctions with `c i ≥ θ̲_i`. -/
theorem premium_revenue (D : ι → TypeDensity) (c : ι → ℝ) :
    auctionRevenue D (fun θ i => -premiumPay c θ i) ≤ ∑ i, ∫ θ, premiumAlloc c θ i *
        (D i).virtualValue (θ i) ∂Measure.pi (fun j => (D j).measure) ∧
      ((∀ i, (D i).lo ≤ c i) → auctionRevenue D (fun θ i => -premiumPay c θ i) =
        ∑ i, ∫ θ, premiumAlloc c θ i * (D i).virtualValue (θ i)
          ∂Measure.pi (fun j => (D j).measure)) := by
  obtain ⟨h1, h2⟩ := premium_isFeasible D c
  have h3 := eq_23_D_16 D h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
  constructor
  · rw [auctionRevenue, h3]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
      h1.2.2.2.2.2 i _ ⟨le_rfl, (D i).lo_lt_hi.le⟩)
  · intro hc
    rw [auctionRevenue, h3, Finset.sum_eq_zero fun i _ => h2 i (hc i), sub_zero]

/-- **The second-price auction with the optimal reserve price in each period** (Börgers, p. 231).
Let the types of the buyers be independent with the same distribution, let the virtual valuation
`J(θ) = θ - (1 - F(θ))/f(θ)` be increasing, and let `J(r) = 0`. Then the second-price auction with
the reserve price `r`, held in each of the `T` periods, is optimal among all dynamic mechanisms. -/
theorem claim_11_3_many_second_price {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T) (D : TypeDensity)
    (hJ : MonotoneOn D.virtualValue (Set.Icc D.lo D.hi)) {r : ℝ} (hr : r ∈ Set.Icc D.lo D.hi)
    (hJr : D.virtualValue r = 0) :
    (⟨fun _ => premiumAlloc fun _ => r, fun _ θ i => -premiumPay (fun _ => r) θ i⟩ :
      RepeatedAuction T ι).IsOptimal δ fun _ => D := by
  obtain ⟨h1, h2⟩ := premium_isFeasible (fun _ : ι => D) fun _ => r
  refine (claim_11_3_many_repeat hδ hT h1 fun y' t' h => ?_).1
  refine example_23_F_2 (fun _ => D) h1 (fun i => h2 i hr.1) (fun θ hθ => ?_) h
  refine ⟨(topAlloc_optimal _).1, fun w hw => ?_⟩
  rcases topAlloc_cases fun j => θ j - r with ⟨i, hi, hmax, htop⟩ | ⟨hneg, htop⟩
  · have e : ∑ j, premiumAlloc (fun _ => r) θ j * D.virtualValue (θ j) =
        D.virtualValue (θ i) := by
      simp [premiumAlloc, htop]
    have h0 : 0 ≤ D.virtualValue (θ i) := by
      rw [← hJr]
      exact hJ hr (hθ i) (sub_pos.1 hi).le
    rw [e]
    calc ∑ j, w j * D.virtualValue (θ j) ≤ ∑ j, w j * D.virtualValue (θ i) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (hJ (hθ j) (hθ i) (by simpa using hmax j)) (hw.1 j)
      _ = (∑ j, w j) * D.virtualValue (θ i) := (Finset.sum_mul _ _ _).symm
      _ ≤ D.virtualValue (θ i) := mul_le_of_le_one_left h0 hw.2
  · have e : ∑ j, premiumAlloc (fun _ => r) θ j * D.virtualValue (θ j) = 0 := by
      simp [premiumAlloc, htop]
    rw [e]
    refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw.1 j) ?_
    rw [← hJr]
    exact hJ (hθ j) hr (sub_nonpos.1 (hneg j))

/-- **An instance**: with any number of buyers whose types are uniform on `[0, 1]`, the second-price
auction with the reserve price `1/2` in each period is optimal. -/
theorem claim_11_3_many_uniform {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T) :
    (⟨fun _ => premiumAlloc fun _ => 1 / 2, fun _ θ i => -premiumPay (fun _ => 1 / 2) θ i⟩ :
      RepeatedAuction T ι).IsOptimal δ fun _ => uniformDensity 0 1 zero_lt_one := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine claim_11_3_many_second_price hδ hT _ (fun x hx y hy hxy => ?_) h ?_
  · rw [oa_uniform_virtualValue zero_lt_one hx, oa_uniform_virtualValue zero_lt_one hy]
    linarith
  · rw [oa_uniform_virtualValue zero_lt_one h]
    norm_num

/-- **The claim of p. 231 is false for buyers with different distributions.** Let the types of two
buyers be uniform on `[0, 1]` and on `[0, 2]`. Then repeating the second-price auction with a common
reserve price `r` is not optimal, whatever `r` is. (Better: the first buyer pays the premium `1/2`,
the second the premium `1`.) -/
theorem claim_11_3_many_printed_false {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T) (r : ℝ) :
    ¬(⟨fun _ => premiumAlloc fun _ => r, fun _ θ i => -premiumPay (fun _ => r) θ i⟩ :
      RepeatedAuction T (Fin 2)).IsOptimal δ
        ![uniformDensity 0 1 zero_lt_one, uniformDensity 0 2 zero_lt_two] := by
  set D : Fin 2 → TypeDensity :=
    ![uniformDensity 0 1 zero_lt_one, uniformDensity 0 2 zero_lt_two] with hD
  have : ∀ j, IsProbabilityMeasure (D j).measure := fun j => (D j).isProbabilityMeasure
  set P := Measure.pi fun j => (D j).measure with hP
  set c : Fin 2 → ℝ := ![1 / 2, 1] with hc
  intro h
  have hβ := discountSum_pos hδ hT
  obtain ⟨g1, -⟩ := premium_isFeasible D c
  obtain ⟨g2, -⟩ := premium_isFeasible D fun _ => r
  have h1 := h.2 _ (RepeatedAuction.repeat_isFeasible (T := T) hδ g1)
  rw [RepeatedAuction.repeat_revenue hβ.ne', RepeatedAuction.repeat_revenue hβ.ne'] at h1
  have h2 := le_of_mul_le_mul_left h1 hβ
  have hlo : ∀ i, (D i).lo ≤ c i := by
    intro i
    fin_cases i
    · change (0 : ℝ) ≤ 1 / 2
      norm_num
    · change (0 : ℝ) ≤ 1
      norm_num
  rw [(premium_revenue D c).2 hlo] at h2
  have h3 := h2.trans (premium_revenue D fun _ => r).1
  rw [← integral_finsetSum _ fun i _ => g1.2.2.2.2.1 i,
    ← integral_finsetSum _ fun i _ => g2.2.2.2.2.1 i] at h3
  have hv0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, (D 0).virtualValue x = 2 * x - 1 := fun x hx =>
    oa_uniform_virtualValue zero_lt_one hx
  have hv1 : ∀ x ∈ Set.Icc (0 : ℝ) 2, (D 1).virtualValue x = 2 * x - 2 := fun x hx =>
    oa_uniform_virtualValue zero_lt_two hx
  set B : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ ![Set.Ioo (9 / 10 : ℝ) (19 / 20), Set.Ioo (1 : ℝ) (21 / 20)] with hB
  have hBm : MeasurableSet B := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i
    · exact measurableSet_Ioo
    · exact measurableSet_Ioo
  have hBpos : 0 < P.real B := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [hP, hB, Measure.pi_pi, Fin.prod_univ_two]
    refine mul_ne_zero ?_ ?_
    · exact ((D 0).measure_Ioo_pos (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num)
        (show (19 / 20 : ℝ) ≤ 1 by norm_num)).ne'
    · exact ((D 1).measure_Ioo_pos (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num)
        (show (21 / 20 : ℝ) ≤ 2 by norm_num)).ne'
  have h4 : ∫ θ, (∑ i, premiumAlloc (fun _ => r) θ i * (D i).virtualValue (θ i)) +
      B.indicator (fun _ => 7 / 10) θ ∂P ≤
      ∫ θ, ∑ i, premiumAlloc c θ i * (D i).virtualValue (θ i) ∂P := by
    refine integral_mono_ae ((integrable_finsetSum _ fun i _ => g2.2.2.2.2.1 i).add
      ((integrable_const _).indicator hBm)) (integrable_finsetSum _ fun i _ => g1.2.2.2.2.1 i)
      ((ae_pi_mem_support D).mono fun θ hθ => ?_)
    have hθ0 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := hθ 0
    have hθ1 : θ 1 ∈ Set.Icc (0 : ℝ) 2 := hθ 1
    -- the auction with premia maximises the virtual valuation of the winner
    have hmax := (topAlloc_optimal fun j => θ j - c j).2 (premiumAlloc (fun _ => r) θ)
      (topAlloc_optimal _).1
    have hw0 := premiumAlloc_mem (fun _ => r) θ 1
    simp only [Fin.sum_univ_two] at hmax ⊢
    rw [hv0 _ hθ0, hv1 _ hθ1]
    have c0 : c 0 = 1 / 2 := rfl
    have c1 : c 1 = 1 := rfl
    rw [c0, c1] at hmax
    by_cases hθB : θ ∈ B
    · have b0 : θ 0 ∈ Set.Ioo (9 / 10 : ℝ) (19 / 20) := hθB 0 (Set.mem_univ _)
      have b1 : θ 1 ∈ Set.Ioo (1 : ℝ) (21 / 20) := hθB 1 (Set.mem_univ _)
      rw [Set.indicator_of_mem hθB]
      have e0 : premiumAlloc (fun _ => r) θ 0 = 0 := by
        refine ite_eq_right fun h => ?_
        have h5 := h.2 1 (by decide)
        rcases h5 with h5 | h5
        · have h5' : θ 1 - r < θ 0 - r := h5
          linarith [b0.2, b1.1]
        · have h5' : θ 1 - r = θ 0 - r := h5.1
          linarith [b0.2, b1.1]
      have e1 : premiumAlloc c θ 0 = 1 := by
        refine ite_eq_left ⟨show 0 < θ 0 - c 0 by rw [c0]; linarith [b0.1], fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · refine Or.inl (show θ 1 - c 1 < θ 0 - c 0 from ?_)
          rw [c0, c1]
          linarith [b0.1, b1.2]
      have e2 : premiumAlloc c θ 1 = 0 := by
        have h6 := (topAlloc_optimal fun j => θ j - c j).1.2
        have h7 := (premiumAlloc_mem c θ 1).1
        rw [Fin.sum_univ_two] at h6
        have h8 : premiumAlloc c θ 0 + premiumAlloc c θ 1 ≤ 1 := h6
        linarith
      rw [e0, e1, e2]
      nlinarith [hw0.1, hw0.2, b0.1, b1.1, b1.2]
    · rw [Set.indicator_of_notMem hθB]
      have hmax' : premiumAlloc (fun _ => r) θ 0 * (θ 0 - 1 / 2) +
        premiumAlloc (fun _ => r) θ 1 * (θ 1 - 1) ≤
        premiumAlloc c θ 0 * (θ 0 - 1 / 2) + premiumAlloc c θ 1 * (θ 1 - 1) := hmax
      linarith
  rw [integral_add (integrable_finsetSum _ fun i _ => g2.2.2.2.2.1 i)
    ((integrable_const _).indicator hBm), integral_indicator_const _ hBm, smul_eq_mul] at h4
  linarith

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem (c) of Chapter 11: two ex ante types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.5, Problem (c)
(pp. 233-234).

The ex ante type is `τ_L` or `τ_H`, equally likely, and `γ = F(θ|τ)` is the part of the second
signal that is independent of `τ`. The book prints `F(θ|τ_H) = θ` and `F(θ|τ_L) = θ`. The results it
asks for belong to `F(θ|τ_L) = √θ`, so that type `τ_H` has the valuation `γ` and type `τ_L` the
valuation `γ²`; with the printed distributions they are false (`problem_11_c_printed_false`).

* `problem_11_c_i`: `γ` is uniform and independent of `τ`.
* `problem_11_c_ii`, `problem_11_c_iii`: the optimal mechanism if the seller observes `γ`.
* `problem_11_c_iv`, `problem_11_c_v`, `problem_11_c_vi`: what the allocation of (ii) implies if the
  buyer observes `γ` privately.
* `problem_11_c_vii`: the rent of type `τ_H` rises from `1/12` to at least `11/96`, and no mechanism
  with a private `γ` attains the profit of (ii). So the conclusion of Proposition 11.10 fails with
  two ex ante types.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-! ### Part (i) -/

/-- **Problem 11 (c)(i)** (Börgers, p. 233), with `F(θ|τ_L) = √θ`. Let `τ` (`true` for `τ_H`)
and `θ` be random variables such that both ex ante types are equally likely and `θ` has the
conditional distribution functions `θ` and `√θ` on `[0, 1]`. Then `γ`, which is `θ` for `τ_H` and
`√θ` for `τ_L`, is uniformly distributed on `[0, 1]` and independent of `τ`. -/
theorem problem_11_c_i {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Bool} {θ : Ω → ℝ} (hτ : Measurable τ) (hθ : Measurable θ)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | τ ω = true ∧ θ ω ≤ x} = x / 2)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | τ ω = false ∧ θ ω ≤ x} = √x / 2) :
    P.map (fun ω => if τ ω = true then θ ω else √(θ ω)) = unitLaw ∧
      ProbabilityTheory.IndepFun τ (fun ω => if τ ω = true then θ ω else √(θ ω)) P := by
  have := isProbabilityMeasure_unitLaw
  set g : Ω → ℝ := fun ω => if τ ω = true then θ ω else √(θ ω) with hg
  have hA : ∀ b, MeasurableSet {ω | τ ω = b} := fun b => hτ (measurableSet_singleton b)
  have hgm : Measurable g := Measurable.ite (hA true) hθ hθ.sqrt
  -- the probability of `τ = b` and `γ ≤ x`
  have h1 : ∀ b, ∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | τ ω = b ∧ g ω ≤ x} = x / 2 := by
    intro b x hx
    cases b
    · have e : {ω | τ ω = false ∧ g ω ≤ x} = {ω | τ ω = false ∧ θ ω ≤ x ^ 2} := by
        ext ω
        refine and_congr_right fun h => ?_
        simp only [hg, h, Bool.false_eq_true, ↓reduceIte]
        exact Real.sqrt_le_left hx.1
      rw [e, hL _ ⟨sq_nonneg x, pow_le_one₀ hx.1 hx.2⟩, Real.sqrt_sq hx.1]
    · have e : {ω | τ ω = true ∧ g ω ≤ x} = {ω | τ ω = true ∧ θ ω ≤ x} := by
        ext ω
        refine and_congr_right fun h => ?_
        simp only [hg, h, ↓reduceIte]
      rw [e, hH x hx]
  have hle : ∀ b x, P.real {ω | τ ω = b ∧ g ω ≤ x} ≤ P.real {ω | τ ω = b} := fun b x =>
    measureReal_mono fun ω h => h.1
  have hsum : P.real {ω | τ ω = true} + P.real {ω | τ ω = false} = 1 := by
    have e : {ω | τ ω = false} = {ω | τ ω = true}ᶜ := by
      ext ω
      simp
    rw [e, probReal_compl_eq_one_sub (hA true)]
    ring
  have h01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hhalf : ∀ b, P.real {ω | τ ω = b} = 1 / 2 := by
    have a1 := (h1 true 1 h01).symm.trans_le (hle true 1)
    have a2 := (h1 false 1 h01).symm.trans_le (hle false 1)
    intro b
    cases b <;> linarith
  have hunit : ∀ x : ℝ, unitLaw.real (Set.Iic x) = max 0 (min x 1) := by
    intro x
    have e : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min x 1) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      tauto
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, e, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal', max_comm]
  have h2 : ∀ b x, P.real {ω | τ ω = b ∧ g ω ≤ x} = 1 / 2 * unitLaw.real (Set.Iic x) := by
    intro b x
    rw [hunit]
    rcases lt_or_ge x 0 with hx | hx
    · rw [max_eq_left ((min_le_left _ _).trans hx.le), mul_zero]
      refine le_antisymm ?_ measureReal_nonneg
      have hs : {ω | τ ω = b ∧ g ω ≤ x} ⊆ {ω | τ ω = b ∧ g ω ≤ 0} := fun ω h =>
        ⟨h.1, h.2.trans hx.le⟩
      exact (measureReal_mono hs).trans_eq ((h1 b 0 h00).trans (zero_div _))
    · rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_left hx1, max_eq_right hx, h1 b x ⟨hx, hx1⟩]
        ring
      · rw [min_eq_right hx1, max_eq_right zero_le_one]
        refine le_antisymm ((hle b x).trans_eq ((hhalf b).trans (mul_one _).symm)) ?_
        refine (((h1 b 1 h01).trans (mul_one (1 / 2 : ℝ)).symm).symm).trans_le ?_
        exact measureReal_mono fun ω h => ⟨h.1, h.2.trans hx1⟩
  have h3 : ∀ b, (P.restrict {ω | τ ω = b}).map g = (2⁻¹ : ENNReal) • unitLaw := by
    intro b
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.map_apply hgm measurableSet_Iic, Measure.restrict_apply (hgm measurableSet_Iic),
      Measure.smul_apply, smul_eq_mul]
    have e : g ⁻¹' Set.Iic x ∩ {ω | τ ω = b} = {ω | τ ω = b ∧ g ω ≤ x} := by
      ext ω
      exact and_comm
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)), ENNReal.toReal_mul]
    refine (h2 b x).trans ?_
    norm_num [measureReal_def]
  have h4 : ∀ b (A : Set ℝ), MeasurableSet A →
      P (τ ⁻¹' {b} ∩ g ⁻¹' A) = 2⁻¹ * unitLaw A := by
    intro b A hAm
    have h5 := congrArg (fun m => m A) (h3 b)
    simp only [Measure.map_apply hgm hAm, Measure.restrict_apply (hgm hAm), Measure.smul_apply,
      smul_eq_mul] at h5
    rw [Set.inter_comm]
    exact h5
  have hsplit : ∀ B : Set Ω, MeasurableSet B →
      P B = P (τ ⁻¹' {true} ∩ B) + P (τ ⁻¹' {false} ∩ B) := by
    intro B hB
    rw [← measure_inter_add_sdiff B (hA true)]
    congr 1
    · rw [Set.inter_comm]
      rfl
    · congr 1
      ext ω
      simp [Set.mem_sdiff, and_comm]
  have h6 : ∀ A : Set ℝ, MeasurableSet A → P (g ⁻¹' A) = unitLaw A := by
    intro A hAm
    rw [hsplit _ (hgm hAm), h4 _ _ hAm, h4 _ _ hAm, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h7 : ∀ b, P (τ ⁻¹' {b}) = 2⁻¹ := by
    intro b
    have := h4 b Set.univ MeasurableSet.univ
    rwa [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at this
  refine ⟨Measure.ext fun A hAm => by rw [Measure.map_apply hgm hAm, h6 A hAm], ?_⟩
  refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.2 fun s A hs hAm => ?_
  rw [h6 A hAm]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have e : s = Set.univ := by
      ext b
      cases b <;> simp [ht, hf]
    rw [e, Set.preimage_univ, Set.univ_inter, h6 A hAm, measure_univ, one_mul]
  · have e : s = {true} := by
      ext b
      cases b <;> simp [ht, hf]
    rw [e, h4 _ _ hAm, h7]
  · have e : s = {false} := by
      ext b
      cases b <;> simp [ht, hf]
    rw [e, h4 _ _ hAm, h7]
  · have e : s = ∅ := by
      ext b
      cases b <;> simp [ht, hf]
    rw [e, Set.preimage_empty, Set.empty_inter, measure_empty, zero_mul]

/-- Random variables as in part (i) exist. -/
theorem problem_11_c_i_instance : ∃ (P : Measure (Bool × ℝ)) (θ : Bool × ℝ → ℝ),
    IsProbabilityMeasure P ∧ Measurable θ ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | ω.1 = true ∧ θ ω ≤ x} = x / 2) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | ω.1 = false ∧ θ ω ≤ x} = √x / 2 := by
  have := isProbabilityMeasure_unitLaw
  set c : Measure Bool := (2⁻¹ : ENNReal) • Measure.count with hc
  have hc1 : ∀ b, c {b} = 2⁻¹ := fun b => by
    rw [hc, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  have hcu : IsProbabilityMeasure c := by
    refine ⟨?_⟩
    have e : (Set.univ : Set Bool) = {true} ∪ {false} := by
      ext b
      cases b <;> simp
    rw [e, measure_union (by simp) (measurableSet_singleton _), hc1, hc1,
      ENNReal.inv_two_add_inv_two]
  have hP : ∀ b, ∀ x ∈ Set.Icc (0 : ℝ) 1, (c.prod unitLaw).real ({b} ×ˢ Set.Iic x) = x / 2 := by
    intro b x hx
    have e : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
    rw [measureReal_def, Measure.prod_prod, hc1, Measure.restrict_apply measurableSet_Iic, e,
      Real.volume_Icc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.1]
    norm_num
    ring
  refine ⟨c.prod unitLaw, fun ω => if ω.1 = true then ω.2 else (max ω.2 0) ^ 2, inferInstance,
    ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd
      ((measurable_snd.max measurable_const).pow_const 2)
  · rw [← hP true x hx]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic]
    exact and_congr_right fun h => by simp only [h, ↓reduceIte]
  · rw [← hP false (√x) ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.2 hx.2⟩]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic]
    refine and_congr_right fun h => ?_
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [← Real.le_sqrt (le_max_right _ _) hx.1, max_le_iff]
    exact and_iff_left (Real.sqrt_nonneg x)

/-! ### The mechanisms -/

/-- A direct mechanism `(q_L, q_H, t_L, t_H)` of Problem (c) as a function of the report `τ` and of
`γ`. -/
structure TwoScheme where
  qH : ℝ → ℝ
  qL : ℝ → ℝ
  tH : ℝ → ℝ
  tL : ℝ → ℝ

/-- The step function that is `1` from `a` on. -/
noncomputable def stepAt (a γ : ℝ) : ℝ := if a ≤ γ then 1 else 0

theorem stepAt_mem (a γ : ℝ) : stepAt a γ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold stepAt
  split_ifs <;> norm_num

theorem measurable_stepAt (a : ℝ) : Measurable (stepAt a) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem integrable_unit_of_continuous {h : ℝ → ℝ} (hh : Continuous h) : Integrable h unitLaw :=
  hh.continuousOn.integrableOn_compact isCompact_Icc

theorem integral_stepAt {h : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ γ, h γ * stepAt a γ ∂unitLaw = ∫ γ in a..1, h γ := by
  have e : (fun γ => h γ * stepAt a γ) = (Set.Ici a).indicator h := by
    funext γ
    by_cases h1 : a ≤ γ
    · rw [stepAt, ite_eq_left h1, mul_one, Set.indicator_of_mem (show γ ∈ Set.Ici a from h1)]
    · rw [stepAt, ite_eq_right h1, mul_zero,
        Set.indicator_of_notMem (show γ ∉ Set.Ici a from h1)]
  have e2 : Set.Ici a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a 1 := by
    ext γ
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.1.trans h.1, h.2⟩⟩
  rw [e, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, e2,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.2]

/-- The integral of a quadratic function over `[a, 1]`. -/
theorem integral_quadratic (a b c d : ℝ) : ∫ γ in a..1, (b * γ ^ 2 + c * γ + d) =
    b * (1 - a ^ 3) / 3 + c * (1 - a ^ 2) / 2 + d * (1 - a) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem integral_quadratic_step {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (b c d : ℝ) :
    ∫ γ, (b * γ ^ 2 + c * γ + d) * stepAt a γ ∂unitLaw =
      b * (1 - a ^ 3) / 3 + c * (1 - a ^ 2) / 2 + d * (1 - a) := by
  rw [integral_stepAt ha, integral_quadratic]

namespace TwoScheme

variable (K : TwoScheme) (v : ℝ → ℝ)

/-- The expected utility of type `τ_H`, whose valuation is `γ`. -/
noncomputable def rentH : ℝ := ∫ γ, (γ * K.qH γ - K.tH γ) ∂unitLaw

/-- The expected utility of type `τ_L`, whose valuation is `v γ`. -/
noncomputable def rentL : ℝ := ∫ γ, (v γ * K.qL γ - K.tL γ) ∂unitLaw

/-- **Incentive compatibility and individual rationality if the seller observes `γ`**. The type
`τ_L` has the valuation `v γ`; the corrected problem has `v γ = γ²`. -/
def IsFeasibleObs : Prop :=
  ((∀ γ ∈ Set.Icc (0 : ℝ) 1, K.qH γ ∈ Set.Icc (0 : ℝ) 1 ∧ K.qL γ ∈ Set.Icc (0 : ℝ) 1) ∧
    AEStronglyMeasurable K.qH unitLaw ∧ AEStronglyMeasurable K.qL unitLaw ∧
    Integrable K.tH unitLaw ∧ Integrable K.tL unitLaw) ∧
  (∫ γ, (γ * K.qL γ - K.tL γ) ∂unitLaw ≤ K.rentH ∧
    ∫ γ, (v γ * K.qH γ - K.tH γ) ∂unitLaw ≤ K.rentL v) ∧ 0 ≤ K.rentH ∧ 0 ≤ K.rentL v

/-- The seller's expected profit. -/
noncomputable def profit : ℝ := ((∫ γ, K.tH γ ∂unitLaw) + ∫ γ, K.tL γ ∂unitLaw) / 2

/-- The mechanism is optimal among the feasible mechanisms with observable `γ`. -/
def IsOptimalObs : Prop :=
  K.IsFeasibleObs v ∧ ∀ K' : TwoScheme, K'.IsFeasibleObs v → K'.profit ≤ K.profit

/-- **Incentive compatibility and individual rationality if the buyer observes `γ` privately**
(for the corrected problem, `v γ = γ²`): in addition `γ` is reported truthfully after a truthful
report of `τ`, and no misreport of `τ` followed by any reports `r γ` is profitable. -/
def IsFeasiblePriv : Prop :=
  K.IsFeasibleObs (fun γ => γ ^ 2) ∧
  (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
    γ * K.qH γ' - K.tH γ' ≤ γ * K.qH γ - K.tH γ ∧
      γ ^ 2 * K.qL γ' - K.tL γ' ≤ γ ^ 2 * K.qL γ - K.tL γ) ∧
  ∀ r : ℝ → ℝ, Measurable r → (∀ γ ∈ Set.Icc (0 : ℝ) 1, r γ ∈ Set.Icc (0 : ℝ) 1) →
    (Integrable (fun γ => γ * K.qL (r γ) - K.tL (r γ)) unitLaw →
      ∫ γ, (γ * K.qL (r γ) - K.tL (r γ)) ∂unitLaw ≤ K.rentH) ∧
    (Integrable (fun γ => γ ^ 2 * K.qH (r γ) - K.tH (r γ)) unitLaw →
      ∫ γ, (γ ^ 2 * K.qH (r γ) - K.tH (r γ)) ∂unitLaw ≤ K.rentL fun γ => γ ^ 2)

variable {K v}

theorem integrable_mul_q {q : ℝ → ℝ} (hq : ∀ γ ∈ Set.Icc (0 : ℝ) 1, q γ ∈ Set.Icc (0 : ℝ) 1)
    (hqm : AEStronglyMeasurable q unitLaw) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun γ => h γ * q γ) unitLaw := by
  refine (integrable_unit_of_continuous hh).mul_bdd (c := 1) hqm ?_
  filter_upwards [ae_unitLaw_mem] with γ hγ
  exact (abs_of_nonneg (hq γ hγ).1).trans_le (hq γ hγ).2

/-- The profit is the virtual surplus minus the rents that are not needed. -/
theorem profit_eq (hv : Continuous v) (hK : K.IsFeasibleObs v) : 2 * K.profit =
    (∫ γ, γ * K.qH γ ∂unitLaw) + (∫ γ, (2 * v γ - γ) * K.qL γ ∂unitLaw) - 2 * K.rentL v -
      (K.rentH - ∫ γ, (γ * K.qL γ - K.tL γ) ∂unitLaw) := by
  obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK
  have a1 : Integrable (fun γ => γ * K.qH γ) unitLaw :=
    integrable_mul_q (fun γ h => (hq γ h).1) m1 continuous_id
  have a2 : Integrable (fun γ => γ * K.qL γ) unitLaw :=
    integrable_mul_q (fun γ h => (hq γ h).2) m2 continuous_id
  have a3 := integrable_mul_q (fun γ h => (hq γ h).2) m2 hv
  have e1 : K.rentH = (∫ γ, γ * K.qH γ ∂unitLaw) - ∫ γ, K.tH γ ∂unitLaw := integral_sub a1 i1
  have e2 : K.rentL v = (∫ γ, v γ * K.qL γ ∂unitLaw) - ∫ γ, K.tL γ ∂unitLaw := integral_sub a3 i2
  have e3 : ∫ γ, (γ * K.qL γ - K.tL γ) ∂unitLaw =
      (∫ γ, γ * K.qL γ ∂unitLaw) - ∫ γ, K.tL γ ∂unitLaw := integral_sub a2 i2
  have e4 : ∫ γ, (2 * v γ - γ) * K.qL γ ∂unitLaw =
      2 * (∫ γ, v γ * K.qL γ ∂unitLaw) - ∫ γ, γ * K.qL γ ∂unitLaw := by
    rw [← integral_const_mul, ← integral_sub (a3.const_mul 2) a2]
    congr 1
    funext γ
    ring
  rw [profit, e1, e2, e3, e4]
  ring

theorem surplusH_le (hK : K.IsFeasibleObs v) : ∫ γ, γ * K.qH γ ∂unitLaw ≤ 1 / 2 ∧
    (∫ γ, γ * K.qH γ ∂unitLaw = 1 / 2 → ∀ᵐ γ ∂unitLaw, K.qH γ = 1) := by
  obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK
  have a1 : Integrable (fun γ => γ * K.qH γ) unitLaw :=
    integrable_mul_q (fun γ h => (hq γ h).1) m1 continuous_id
  have e0 : ∫ γ, γ ∂unitLaw = 1 / 2 := by
    rw [integral_unitLaw, integral_id]
    norm_num
  have e : ∫ γ, γ * (1 - K.qH γ) ∂unitLaw = 1 / 2 - ∫ γ, γ * K.qH γ ∂unitLaw := by
    have i0 : Integrable (fun γ : ℝ => γ) unitLaw := integrable_unit_of_continuous continuous_id
    rw [← e0, ← integral_sub i0 a1]
    congr 1
    funext γ
    ring
  have hn : ∀ᵐ γ ∂unitLaw, 0 ≤ γ * (1 - K.qH γ) := by
    filter_upwards [ae_unitLaw_mem] with γ hγ
    exact mul_nonneg hγ.1 (sub_nonneg.2 (hq γ hγ).1.2)
  have hi : Integrable (fun γ => γ * (1 - K.qH γ)) unitLaw := by
    refine ((integrable_unit_of_continuous continuous_id).sub a1).congr
      (Filter.Eventually.of_forall fun γ => ?_)
    change γ - γ * K.qH γ = γ * (1 - K.qH γ)
    ring
  refine ⟨by linarith [integral_nonneg_of_ae hn], fun h => ?_⟩
  rw [h, sub_self] at e
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).1 e, ae_unitLaw_mem_Ioo] with γ h1 h2
  linarith [(mul_eq_zero.1 h1).resolve_left h2.1.ne']

/-- For any allocation the virtual surplus `2γ² - γ` of type `τ_L` is at most `5/24`, and only the
allocation of part (ii) attains it. -/
theorem surplusL_le (hK : K.IsFeasibleObs v) :
    ∫ γ, (2 * γ ^ 2 - γ) * K.qL γ ∂unitLaw ≤ 5 / 24 ∧
    (∫ γ, (2 * γ ^ 2 - γ) * K.qL γ ∂unitLaw = 5 / 24 →
      ∀ᵐ γ ∂unitLaw, K.qL γ = stepAt (1 / 2) γ) := by
  obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK
  have hc : Continuous fun γ : ℝ => 2 * γ ^ 2 - γ := by fun_prop
  have a1 := integrable_mul_q (fun γ h => (hq γ h).2) m2 hc
  have a2 := integrable_mul_q (fun γ _ => stepAt_mem (1 / 2) γ)
    (measurable_stepAt (1 / 2)).aestronglyMeasurable hc
  have e0 : ∫ γ, (2 * γ ^ 2 - γ) * stepAt (1 / 2) γ ∂unitLaw = 5 / 24 := by
    have h := integral_quadratic_step (a := 1 / 2) (by norm_num) 2 (-1) 0
    rw [show (5 / 24 : ℝ) = 2 * (1 - (1 / 2) ^ 3) / 3 + (-1) * (1 - (1 / 2) ^ 2) / 2 +
      0 * (1 - 1 / 2) by norm_num, ← h]
    congr 1
    funext γ
    ring
  have e : ∫ γ, (2 * γ ^ 2 - γ) * (stepAt (1 / 2) γ - K.qL γ) ∂unitLaw =
      5 / 24 - ∫ γ, (2 * γ ^ 2 - γ) * K.qL γ ∂unitLaw := by
    rw [← e0, ← integral_sub a2 a1]
    congr 1
    funext γ
    ring
  have hn : ∀ᵐ γ ∂unitLaw, 0 ≤ (2 * γ ^ 2 - γ) * (stepAt (1 / 2) γ - K.qL γ) := by
    filter_upwards [ae_unitLaw_mem] with γ hγ
    have h1 := (hq γ hγ).2
    by_cases h : 1 / 2 ≤ γ
    · rw [stepAt, ite_eq_left h]
      refine mul_nonneg ?_ (sub_nonneg.2 h1.2)
      nlinarith
    · rw [stepAt, ite_eq_right h]
      refine mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith [h1.1])
      nlinarith [hγ.1, not_le.1 h]
  have hi : Integrable (fun γ => (2 * γ ^ 2 - γ) * (stepAt (1 / 2) γ - K.qL γ)) unitLaw := by
    refine (a2.sub a1).congr (Filter.Eventually.of_forall fun γ => ?_)
    change (2 * γ ^ 2 - γ) * stepAt (1 / 2) γ - (2 * γ ^ 2 - γ) * K.qL γ = _
    ring
  refine ⟨by linarith [integral_nonneg_of_ae hn], fun h => ?_⟩
  rw [h, sub_self] at e
  have hne : ∀ᵐ γ ∂unitLaw, γ ≠ 1 / 2 :=
    ae_restrict_of_ae (Measure.ae_ne volume (1 / 2 : ℝ))
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).1 e, ae_unitLaw_mem_Ioo, hne]
    with γ h1 h2 h3
  have h4 : 2 * γ ^ 2 - γ ≠ 0 := by
    have : 2 * γ ^ 2 - γ = 2 * (γ * (γ - 1 / 2)) := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero (mul_ne_zero h2.1.ne' (sub_ne_zero.2 h3))
  linarith [(mul_eq_zero.1 h1).resolve_left h4]

end TwoScheme

open TwoScheme

/-- The expected utility of type `τ_L` from an allocation that equals the one of part (ii) and the
payments `t̄` for `γ < 1/2` and `t̄ + 1/4` for `γ ≥ 1/2` is `1/6 - t̄`. -/
theorem stepRent_low (s : ℝ) :
    ∫ γ, (γ ^ 2 * stepAt (1 / 2) γ - (s + stepAt (1 / 2) γ / 4)) ∂unitLaw = 1 / 6 - s := by
  have := isProbabilityMeasure_unitLaw
  have h := integral_quadratic_step (a := 1 / 2) (by norm_num) 1 0 (-(1 / 4))
  have hi := integrable_mul_q (fun γ _ => stepAt_mem (1 / 2) γ)
    (measurable_stepAt (1 / 2)).aestronglyMeasurable
    (show Continuous fun γ : ℝ => 1 * γ ^ 2 + 0 * γ + -(1 / 4) by fun_prop)
  have e : (fun γ => γ ^ 2 * stepAt (1 / 2) γ - (s + stepAt (1 / 2) γ / 4)) =
      fun γ => (1 * γ ^ 2 + 0 * γ + -(1 / 4)) * stepAt (1 / 2) γ - s := by
    funext γ
    ring
  rw [e, integral_sub hi (integrable_const s), h, integral_const, probReal_univ]
  norm_num

/-- The expected utility of type `τ_H` who reports `τ_L` with these payments, and then `1` if
`γ ≥ 1/4` and `0` otherwise, is `9/32 - t̄`. -/
theorem stepRent_high (s : ℝ) :
    ∫ γ, ((γ - 1 / 4) * stepAt (1 / 4) γ - s) ∂unitLaw = 9 / 32 - s := by
  have := isProbabilityMeasure_unitLaw
  have h := integral_quadratic_step (a := 1 / 4) (by norm_num) 0 1 (-(1 / 4))
  have hi := integrable_mul_q (fun γ _ => stepAt_mem (1 / 4) γ)
    (measurable_stepAt (1 / 4)).aestronglyMeasurable
    (show Continuous fun γ : ℝ => 0 * γ ^ 2 + 1 * γ + -(1 / 4) by fun_prop)
  have e : (fun γ => (γ - 1 / 4) * stepAt (1 / 4) γ - s) =
      fun γ => (0 * γ ^ 2 + 1 * γ + -(1 / 4)) * stepAt (1 / 4) γ - s := by
    funext γ
    ring
  rw [e, integral_sub hi (integrable_const s), h, integral_const, probReal_univ]
  norm_num

/-! ### Parts (ii) and (iii) -/

/-- An optimal mechanism with observable `γ`: type `τ_H` always gets the good for `5/12`, and type
`τ_L` gets it for `γ ≥ 1/2` and pays the valuation `γ²`. -/
noncomputable def obsScheme : TwoScheme where
  qH _ := 1
  qL := stepAt (1 / 2)
  tH _ := 5 / 12
  tL γ := γ ^ 2 * stepAt (1 / 2) γ

theorem obsScheme_facts : obsScheme.IsFeasibleObs (fun γ => γ ^ 2) ∧
    obsScheme.profit = 17 / 48 := by
  have := isProbabilityMeasure_unitLaw
  have hs2 := integral_quadratic_step (a := 1 / 2) (by norm_num) 1 0 0
  have hs3 := integral_quadratic_step (a := 1 / 2) (by norm_num) (-1) 1 0
  have hi := integrable_mul_q (fun γ _ => stepAt_mem (1 / 2) γ)
    (measurable_stepAt (1 / 2)).aestronglyMeasurable
    (show Continuous fun γ : ℝ => γ ^ 2 by fun_prop)
  have e1 : obsScheme.rentH = 1 / 12 := by
    have h := integral_quadratic 0 0 1 (-(5 / 12))
    rw [rentH, integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    simp only [obsScheme]
    ring
  have e2 : obsScheme.rentL (fun γ => γ ^ 2) = 0 := by
    simp only [rentL, obsScheme, sub_self, integral_zero]
  have e3 : ∫ γ, (γ * obsScheme.qL γ - obsScheme.tL γ) ∂unitLaw = 1 / 12 := by
    refine Eq.trans ?_ (hs3.trans (by norm_num))
    congr 1
    funext γ
    simp only [obsScheme]
    ring
  have e4 : ∫ γ, (γ ^ 2 * obsScheme.qH γ - obsScheme.tH γ) ∂unitLaw = -(1 / 12) := by
    have h := integral_quadratic 0 1 0 (-(5 / 12))
    rw [integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    simp only [obsScheme]
    ring
  have e5 : ∫ γ, obsScheme.tL γ ∂unitLaw = 7 / 24 := by
    refine Eq.trans ?_ (hs2.trans (by norm_num))
    congr 1
    funext γ
    simp only [obsScheme]
    ring
  refine ⟨⟨⟨fun γ _ => ⟨?_, stepAt_mem _ _⟩, aestronglyMeasurable_const,
    (measurable_stepAt _).aestronglyMeasurable, integrable_const _, hi⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · norm_num [obsScheme]
  · rw [e3, e1]
  · rw [e4, e2]
    norm_num
  · rw [e1]
    norm_num
  · rw [e2]
  · rw [profit, e5]
    simp only [obsScheme, integral_const, probReal_univ, smul_eq_mul]
    norm_num

/-- **Problem 11 (c)(ii)** (Börgers, p. 233), with `F(θ|τ_L) = √θ`. If the seller observes `γ`, then
the maximal profit is `17/48`, it is attained, and in every optimal mechanism, up to probability
zero, `q_H(γ) = 1` for all `γ`, and `q_L(γ) = 0` for `γ < 1/2` and `q_L(γ) = 1` for `γ ≥ 1/2`. -/
theorem problem_11_c_ii : obsScheme.IsOptimalObs (fun γ => γ ^ 2) ∧ obsScheme.profit = 17 / 48 ∧
    ∀ K : TwoScheme, K.IsOptimalObs (fun γ => γ ^ 2) →
      ∀ᵐ γ ∂unitLaw, K.qH γ = 1 ∧ K.qL γ = if γ < 1 / 2 then 0 else 1 := by
  obtain ⟨h1, h2⟩ := obsScheme_facts
  have hv : Continuous fun γ : ℝ => γ ^ 2 := by fun_prop
  refine ⟨⟨h1, fun K hK => ?_⟩, h2, fun K hK => ?_⟩
  · rw [h2]
    linarith [profit_eq hv hK, (surplusH_le hK).1, (surplusL_le hK).1, hK.2.1.1, hK.2.2.2]
  · have h3 := hK.2 _ h1
    rw [h2] at h3
    have g0 := profit_eq hv hK.1
    have g1 := surplusH_le hK.1
    have g2 := surplusL_le hK.1
    have g3 := hK.1.2.1.1
    have g4 := hK.1.2.2.2
    filter_upwards [g1.2 (by linarith [g1.1, g2.1]), g2.2 (by linarith [g1.1, g2.1])] with γ h4 h5
    refine ⟨h4, h5.trans ?_⟩
    unfold stepAt
    by_cases h : γ < 1 / 2
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]

/-- **Problem 11 (c)(iii)** (Börgers, p. 233). In every optimal mechanism with observable `γ` type
`τ_H` has the expected utility `1/12`, and type `τ_L` the expected utility zero. -/
theorem problem_11_c_iii {K : TwoScheme} (hK : K.IsOptimalObs fun γ => γ ^ 2) :
    K.rentH = 1 / 12 ∧ K.rentL (fun γ => γ ^ 2) = 0 := by
  obtain ⟨h1, h2⟩ := obsScheme_facts
  have hv : Continuous fun γ : ℝ => γ ^ 2 := by fun_prop
  have h3 := hK.2 _ h1
  rw [h2] at h3
  have g0 := profit_eq hv hK.1
  have g1 := surplusH_le hK.1
  have g2 := surplusL_le hK.1
  have g3 := hK.1.2.1.1
  have g4 := hK.1.2.2.2
  have g5 : K.rentL (fun γ => γ ^ 2) = 0 := by linarith [g1.1, g2.1]
  have g6 := g2.2 (by linarith [g1.1, g2.1])
  refine ⟨?_, g5⟩
  obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK.1
  have a2 : Integrable (fun γ => γ * K.qL γ) unitLaw :=
    integrable_mul_q (fun γ h => (hq γ h).2) m2 continuous_id
  have a3 := integrable_mul_q (fun γ h => (hq γ h).2) m2 hv
  -- the utility of `τ_H` after the report `τ_L` exceeds that of `τ_L` by `∫ (γ - γ²) q_L`
  have e1 : ∫ γ, (γ * K.qL γ - K.tL γ) ∂unitLaw - K.rentL (fun γ => γ ^ 2) =
      ∫ γ, (γ - γ ^ 2) * K.qL γ ∂unitLaw := by
    have b : ∫ γ, (γ - γ ^ 2) * K.qL γ ∂unitLaw =
        ∫ γ, γ * K.qL γ ∂unitLaw - ∫ γ, γ ^ 2 * K.qL γ ∂unitLaw := by
      rw [← integral_sub a2 a3]
      congr 1
      funext γ
      ring
    rw [rentL, integral_sub a2 i2, integral_sub a3 i2, b]
    ring
  have e2 : ∫ γ, (γ - γ ^ 2) * K.qL γ ∂unitLaw = 1 / 12 := by
    have h := integral_quadratic_step (a := 1 / 2) (by norm_num) (-1) 1 0
    refine Eq.trans (integral_congr_ae ?_) (h.trans (by norm_num))
    filter_upwards [g6] with γ h5
    rw [h5]
    ring
  linarith [g1.1, g2.1]

/-! ### Parts (iv) to (vi) -/

/-- **Problem 11 (c)(iv)** (Börgers, p. 234). Let the buyer observe `γ` privately. The payments
`t_L` induce type `τ_L`, with the valuation `γ²`, to report `γ` truthfully with the allocation of
part (ii) iff there is a number `t̄` with `t_L(γ) = t̄` for `γ < 1/2` and `t_L(γ) = t̄ + 1/4` for
`γ ≥ 1/2`. -/
theorem problem_11_c_iv (t : ℝ → ℝ) :
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
      γ ^ 2 * stepAt (1 / 2) γ' - t γ' ≤ γ ^ 2 * stepAt (1 / 2) γ - t γ) ↔
    ∃ s : ℝ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, t γ = if γ < 1 / 2 then s else s + 1 / 4 := by
  have hlo : ∀ γ : ℝ, γ < 1 / 2 → stepAt (1 / 2) γ = 0 := fun γ h => ite_eq_right (not_le.2 h)
  have hhi : ∀ γ : ℝ, 1 / 2 ≤ γ → stepAt (1 / 2) γ = 1 := fun γ h => ite_eq_left h
  constructor
  · intro h
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have c1 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, γ < 1 / 2 → t γ = t 0 := by
      intro γ hγ hlt
      have a1 := h γ hγ 0 h0
      have a2 := h 0 h0 γ hγ
      rw [hlo γ hlt, hlo 0 (by norm_num)] at a1 a2
      linarith
    have c2 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ γ → t γ = t (1 / 2) := by
      intro γ hγ hle
      have a1 := h γ hγ _ hm
      have a2 := h _ hm γ hγ
      rw [hhi γ hle, hhi _ le_rfl] at a1 a2
      linarith
    have a1 := h _ hm 0 h0
    rw [hhi _ le_rfl, hlo 0 (by norm_num)] at a1
    -- the types just below `1/2` do not want to buy
    have a2 : 1 / 4 ≤ t (1 / 2) - t 0 := by
      by_contra hlt
      push Not at hlt
      have b1 := h 0 h0 _ hm
      rw [hhi _ le_rfl, hlo 0 (by norm_num)] at b1
      have hd : 0 ≤ t (1 / 2) - t 0 := by linarith
      have b2 : √(t (1 / 2) - t 0) < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      have b3 := Real.sqrt_nonneg (t (1 / 2) - t 0)
      set x := (√(t (1 / 2) - t 0) + 1 / 2) / 2 with hx
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx2 : x < 1 / 2 := by linarith
      have b4 := h x hx1 _ hm
      rw [hhi _ le_rfl, hlo x hx2, c1 x hx1 hx2] at b4
      have b5 : x ≤ √(t (1 / 2) - t 0) := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    refine ⟨t 0, fun γ hγ => ?_⟩
    by_cases hlt : γ < 1 / 2
    · rw [ite_eq_left hlt, c1 γ hγ hlt]
    · rw [ite_eq_right hlt, c2 γ hγ (not_lt.1 hlt)]
      linarith
  · rintro ⟨s, hs⟩ γ hγ γ' hγ'
    rw [hs γ hγ, hs γ' hγ']
    by_cases h1 : γ < 1 / 2 <;> by_cases h2 : γ' < 1 / 2
    · rw [hlo γ h1, hlo γ' h2, ite_eq_left h1, ite_eq_left h2]
    · rw [hlo γ h1, hhi γ' (not_lt.1 h2), ite_eq_left h1, ite_eq_right h2]
      nlinarith [hγ.1]
    · rw [hhi γ (not_lt.1 h1), hlo γ' h2, ite_eq_right h1, ite_eq_left h2]
      nlinarith [not_lt.1 h1]
    · rw [hhi γ (not_lt.1 h1), hhi γ' (not_lt.1 h2), ite_eq_right h1, ite_eq_right h2]

/-- With the payments of part (iv) type `τ_H`, after the report `τ_L`, gets at most
`max (γ - 1/4) 0 - t̄`, and exactly this from the report `1` if `γ ≥ 1/4` and `0` otherwise. -/
theorem problem_11_c_best {t : ℝ → ℝ} {s : ℝ}
    (hs : ∀ γ ∈ Set.Icc (0 : ℝ) 1, t γ = if γ < 1 / 2 then s else s + 1 / 4) (γ : ℝ) :
    (∀ γ' ∈ Set.Icc (0 : ℝ) 1, γ * stepAt (1 / 2) γ' - t γ' ≤
      (γ - 1 / 4) * stepAt (1 / 4) γ - s) ∧
    γ * stepAt (1 / 2) (stepAt (1 / 4) γ) - t (stepAt (1 / 4) γ) =
      (γ - 1 / 4) * stepAt (1 / 4) γ - s := by
  constructor
  · intro γ' h'
    rw [hs γ' h']
    unfold stepAt
    by_cases h2 : γ' < 1 / 2 <;> by_cases h3 : 1 / 4 ≤ γ
    · rw [ite_eq_right (not_le.2 h2), ite_eq_left h2, ite_eq_left h3]
      linarith
    · rw [ite_eq_right (not_le.2 h2), ite_eq_left h2, ite_eq_right h3]
      linarith
    · rw [ite_eq_left (not_lt.1 h2), ite_eq_right h2, ite_eq_left h3]
      linarith
    · rw [ite_eq_left (not_lt.1 h2), ite_eq_right h2, ite_eq_right h3]
      linarith [not_le.1 h3]
  · by_cases h3 : 1 / 4 ≤ γ
    · have e : stepAt (1 / 4) γ = 1 := ite_eq_left h3
      rw [e, hs 1 (by norm_num), stepAt, ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
      ring
    · have e : stepAt (1 / 4) γ = 0 := ite_eq_right h3
      rw [e, hs 0 (by norm_num), stepAt]
      norm_num

/-- **Problem 11 (c)(v)** (Börgers, p. 234). If the payments induce type `τ_L` to report `γ`
truthfully, then type `τ_H`, after the report `τ_L`, does not report `γ ∈ (1/4, 1/2)` truthfully:
every report `γ' ≥ 1/2` is better than the truth and than every other report below `1/2`. -/
theorem problem_11_c_v {t : ℝ → ℝ} (ht : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
      γ ^ 2 * stepAt (1 / 2) γ' - t γ' ≤ γ ^ 2 * stepAt (1 / 2) γ - t γ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) {γ' : ℝ} (hγ' : γ' ∈ Set.Icc (1 / 2 : ℝ) 1) :
    γ * stepAt (1 / 2) γ - t γ < γ * stepAt (1 / 2) γ' - t γ' ∧
      ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
        γ * stepAt (1 / 2) x - t x < γ * stepAt (1 / 2) γ' - t γ' := by
  obtain ⟨s, hs⟩ := (problem_11_c_iv t).1 ht
  have key : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
      γ * stepAt (1 / 2) x - t x < γ * stepAt (1 / 2) γ' - t γ' := by
    intro x hx
    rw [hs x ⟨hx.1, by linarith [hx.2]⟩, hs γ' ⟨by linarith [hγ'.1], hγ'.2⟩, stepAt, stepAt,
      ite_eq_right (not_le.2 hx.2), ite_eq_left hx.2, ite_eq_left hγ'.1,
      ite_eq_right (not_lt.2 hγ'.1)]
    linarith [hγ.1]
  exact ⟨key γ ⟨by linarith [hγ.1], hγ.2⟩, key⟩

/-- **Problem 11 (c)(vi)** (Börgers, p. 234). If the payments induce type `τ_L` to report `γ`
truthfully, then type `τ_H` who reports `τ_L` and then chooses the best report of `γ` has an
expected utility that exceeds the expected utility of `τ_L` by `11/96 > 1/12`. (The best report is
`1` for `γ ≥ 1/4` and `0` for `γ < 1/4`.) -/
theorem problem_11_c_vi {t : ℝ → ℝ} (ht : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
      γ ^ 2 * stepAt (1 / 2) γ' - t γ' ≤ γ ^ 2 * stepAt (1 / 2) γ - t γ) :
    (∀ γ, ∀ γ' ∈ Set.Icc (0 : ℝ) 1, γ * stepAt (1 / 2) γ' - t γ' ≤
      γ * stepAt (1 / 2) (stepAt (1 / 4) γ) - t (stepAt (1 / 4) γ)) ∧
    ∫ γ, (γ * stepAt (1 / 2) (stepAt (1 / 4) γ) - t (stepAt (1 / 4) γ)) ∂unitLaw -
      ∫ γ, (γ ^ 2 * stepAt (1 / 2) γ - t γ) ∂unitLaw = 11 / 96 ∧ (1 / 12 : ℝ) < 11 / 96 := by
  obtain ⟨s, hs⟩ := (problem_11_c_iv t).1 ht
  refine ⟨fun γ γ' h' => ?_, ?_, by norm_num⟩
  · rw [(problem_11_c_best hs γ).2]
    exact (problem_11_c_best hs γ).1 γ' h'
  · have e1 : ∫ γ, (γ * stepAt (1 / 2) (stepAt (1 / 4) γ) - t (stepAt (1 / 4) γ)) ∂unitLaw =
        9 / 32 - s := by
      simp_rw [fun γ => (problem_11_c_best hs γ).2]
      exact stepRent_high s
    have e2 : ∫ γ, (γ ^ 2 * stepAt (1 / 2) γ - t γ) ∂unitLaw = 1 / 6 - s := by
      refine Eq.trans (integral_congr_ae ?_) (stepRent_low s)
      filter_upwards [ae_unitLaw_mem] with γ hγ
      rw [hs γ hγ, stepAt]
      by_cases h : γ < 1 / 2
      · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]
        ring
      · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]
    rw [e1, e2]
    ring

/-! ### Part (vii) -/

/-- In every interval there are points at which an almost sure property holds. -/
theorem exists_mem_Ioo_of_ae {p : ℝ → Prop} (h : ∀ᵐ γ ∂unitLaw, p γ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : ∃ x ∈ Set.Ioo a b, p x := by
  by_contra hne
  push Not at hne
  have h1 : unitLaw (Set.Ioo a b) = 0 := measure_mono_null (fun x hx => hne x hx) (ae_iff.1 h)
  have h2 : Set.Ioo a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioo a b :=
    Set.inter_eq_left.2 fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Measure.restrict_apply measurableSet_Ioo, h2, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- If a mechanism is feasible with a private `γ`, and type `τ_L` gets the allocation of part (ii)
up to probability zero, then the rent of type `τ_H` exceeds that of `τ_L` by at least `11/96`. -/
theorem TwoScheme.IsFeasiblePriv.rent_ge {K : TwoScheme} (hK : K.IsFeasiblePriv)
    (hL : ∀ᵐ γ ∂unitLaw, K.qL γ = stepAt (1 / 2) γ) :
    K.rentL (fun γ => γ ^ 2) + 11 / 96 ≤ K.rentH := by
  obtain ⟨⟨⟨hq, -⟩, -⟩, hIC, hdev⟩ := hK
  have hic := fun γ hγ γ' hγ' => (hIC γ hγ γ' hγ').2
  have hmono : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x < y → K.qL x ≤ K.qL y := by
    intro x hx y hy hxy
    have a1 := hic x hx y hy
    have a2 := hic y hy x hx
    have a3 : 0 < y ^ 2 - x ^ 2 := by nlinarith [hx.1]
    by_contra hlt
    push Not at hlt
    nlinarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have q0 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, γ < 1 / 2 → K.qL γ = 0 := by
    intro γ hγ hlt
    obtain ⟨x, hx, hpx⟩ := exists_mem_Ioo_of_ae hL hγ.1 hlt (by norm_num)
    have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1.trans hx.1.le, by linarith [hx.2]⟩
    have := hmono γ hγ x hx1 hx.1
    rw [hpx, stepAt, ite_eq_right (not_le.2 hx.2)] at this
    exact le_antisymm this (hq γ hγ).2.1
  have q1 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, 1 / 2 < γ → K.qL γ = 1 := by
    intro γ hγ hlt
    obtain ⟨x, hx, hpx⟩ := exists_mem_Ioo_of_ae hL (by norm_num) hlt hγ.2
    have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le.trans hγ.2⟩
    have := hmono x hx1 γ hγ hx.2
    rw [hpx, stepAt, ite_eq_left hx.1.le] at this
    exact le_antisymm (hq γ hγ).2.2 this
  have t0 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, γ < 1 / 2 → K.tL γ = K.tL 0 := by
    intro γ hγ hlt
    have a1 := hic γ hγ 0 h0
    have a2 := hic 0 h0 γ hγ
    rw [q0 γ hγ hlt, q0 0 h0 (by norm_num)] at a1 a2
    linarith
  have t1 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, 1 / 2 < γ → K.tL γ = K.tL 1 := by
    intro γ hγ hlt
    have a1 := hic γ hγ 1 h1
    have a2 := hic 1 h1 γ hγ
    rw [q1 γ hγ hlt, q1 1 h1 (by norm_num)] at a1 a2
    linarith
  set d := K.tL 1 - K.tL 0 with hd
  have d0 : 0 ≤ d := by
    have a := hic 0 h0 1 h1
    rw [q0 0 h0 (by norm_num), q1 1 h1 (by norm_num)] at a
    linarith
  have d1 : d ≤ 1 := by
    have a := hic 1 h1 0 h0
    rw [q0 0 h0 (by norm_num), q1 1 h1 (by norm_num)] at a
    linarith
  have hsq : √d = 1 / 2 := by
    have b3 := Real.sqrt_nonneg d
    have b4 : √d ≤ 1 := Real.sqrt_le_one.2 d1
    rcases lt_trichotomy (√d) (1 / 2) with hlt | heq | hgt
    · exfalso
      set x := (√d + 1 / 2) / 2 with hx
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx2 : x < 1 / 2 := by linarith
      have a := hic x hx1 1 h1
      rw [q0 x hx1 hx2, q1 1 h1 (by norm_num), t0 x hx1 hx2] at a
      have : x ≤ √d := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    · exact heq
    · exfalso
      set x := (√d + 1 / 2) / 2 with hx
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx2 : 1 / 2 < x := by linarith
      have a := hic x hx1 0 h0
      rw [q1 x hx1 hx2, q0 0 h0 (by norm_num), t1 x hx1 hx2] at a
      have : √d ≤ x := Real.sqrt_le_iff.2 ⟨hx1.1, by linarith⟩
      linarith
  have hd4 : K.tL 1 = K.tL 0 + 1 / 4 := by
    have := Real.sq_sqrt d0
    rw [hsq] at this
    linarith
  have e2 : K.rentL (fun γ => γ ^ 2) = 1 / 6 - K.tL 0 := by
    refine Eq.trans (integral_congr_ae ?_) (stepRent_low (K.tL 0))
    have hne : ∀ᵐ γ ∂unitLaw, γ ≠ 1 / 2 :=
      ae_restrict_of_ae (Measure.ae_ne volume (1 / 2 : ℝ))
    filter_upwards [ae_unitLaw_mem, hne] with γ hγ h2
    rcases lt_or_gt_of_ne h2 with h | h
    · rw [q0 γ hγ h, t0 γ hγ h, stepAt, ite_eq_right (not_le.2 h)]
      ring
    · rw [q1 γ hγ h, t1 γ hγ h, stepAt, ite_eq_left h.le, hd4]
  have e3 : (fun γ => γ * K.qL (stepAt (1 / 4) γ) - K.tL (stepAt (1 / 4) γ)) =
      fun γ => (γ - 1 / 4) * stepAt (1 / 4) γ - K.tL 0 := by
    funext γ
    by_cases h : 1 / 4 ≤ γ
    · have e : stepAt (1 / 4) γ = 1 := ite_eq_left h
      rw [e, q1 1 h1 (by norm_num), hd4]
      ring
    · have e : stepAt (1 / 4) γ = 0 := ite_eq_right h
      rw [e, q0 0 h0 (by norm_num)]
      ring
  have h3 := (hdev (stepAt (1 / 4)) (measurable_stepAt _) fun γ _ => stepAt_mem _ _).1
  rw [e3, stepRent_high] at h3
  have := isProbabilityMeasure_unitLaw
  have h4 := h3 ((integrable_mul_q (fun γ _ => stepAt_mem (1 / 4) γ)
    (measurable_stepAt (1 / 4)).aestronglyMeasurable
    (show Continuous fun γ : ℝ => γ - 1 / 4 by fun_prop)).sub (integrable_const _))
  rw [e2]
  linarith

/-- The cheapest way to implement the allocation of part (ii) if `γ` is private: `τ_H` always gets
the good for `37/96`; `τ_L` pays `1/6` for an option to buy at the price `1/4`. -/
noncomputable def privScheme : TwoScheme where
  qH _ := 1
  qL := stepAt (1 / 2)
  tH _ := 37 / 96
  tL γ := 1 / 6 + stepAt (1 / 2) γ / 4

theorem privScheme_facts : privScheme.IsFeasiblePriv ∧ privScheme.rentH = 11 / 96 ∧
    privScheme.rentL (fun γ => γ ^ 2) = 0 ∧ privScheme.profit = 65 / 192 := by
  have := isProbabilityMeasure_unitLaw
  have hi : Integrable (stepAt (1 / 2)) unitLaw :=
    Integrable.of_bound (measurable_stepAt _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun γ =>
        (abs_of_nonneg (stepAt_mem _ γ).1).trans_le (stepAt_mem _ γ).2)
  have hs : ∀ γ ∈ Set.Icc (0 : ℝ) 1, privScheme.tL γ =
      if γ < 1 / 2 then 1 / 6 else 1 / 6 + 1 / 4 := by
    intro γ _
    simp only [privScheme, stepAt]
    by_cases h : γ < 1 / 2
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]
      ring
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]
  have hic := (problem_11_c_iv privScheme.tL).2 ⟨_, hs⟩
  have e1 : privScheme.rentH = 11 / 96 := by
    have h := integral_quadratic 0 0 1 (-(37 / 96))
    rw [rentH, integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    simp only [privScheme]
    ring
  have e2 : privScheme.rentL (fun γ => γ ^ 2) = 0 := (stepRent_low (1 / 6)).trans (by norm_num)
  have e4 : ∫ γ, (γ ^ 2 * (1 : ℝ) - 37 / 96) ∂unitLaw = -(5 / 96) := by
    have h := integral_quadratic 0 1 0 (-(37 / 96))
    rw [integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    ring
  have e5 : ∫ γ, stepAt (1 / 2) γ ∂unitLaw = 1 / 2 := by
    have h := integral_quadratic_step (a := 1 / 2) (by norm_num) 0 0 1
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    ring
  have hibest : Integrable (fun γ => (γ - 1 / 4) * stepAt (1 / 4) γ - 1 / 6) unitLaw :=
    (integrable_mul_q (fun γ _ => stepAt_mem (1 / 4) γ)
      (measurable_stepAt (1 / 4)).aestronglyMeasurable
      (show Continuous fun γ : ℝ => γ - 1 / 4 by fun_prop)).sub (integrable_const _)
  -- misreports of `τ`
  have hd1 : ∀ r : ℝ → ℝ, (∀ γ ∈ Set.Icc (0 : ℝ) 1, r γ ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (fun γ => γ * privScheme.qL (r γ) - privScheme.tL (r γ)) unitLaw →
      ∫ γ, (γ * privScheme.qL (r γ) - privScheme.tL (r γ)) ∂unitLaw ≤ privScheme.rentH := by
    intro r hr hir
    have h5 : ∫ γ, ((γ - 1 / 4) * stepAt (1 / 4) γ - 1 / 6) ∂unitLaw = privScheme.rentH := by
      rw [stepRent_high, e1]
      norm_num
    rw [← h5]
    refine integral_mono_ae hir hibest ?_
    filter_upwards [ae_unitLaw_mem] with γ hγ
    exact (problem_11_c_best hs γ).1 (r γ) (hr γ hγ)
  have hd2 : ∫ γ, (γ ^ 2 * (1 : ℝ) - 37 / 96) ∂unitLaw ≤ privScheme.rentL fun γ => γ ^ 2 := by
    rw [e4, e2]
    norm_num
  have hitL : Integrable privScheme.tL unitLaw := (integrable_const _).add (hi.div_const 4)
  refine ⟨⟨⟨⟨fun γ _ => ⟨?_, stepAt_mem _ _⟩, aestronglyMeasurable_const,
    (measurable_stepAt _).aestronglyMeasurable, integrable_const _, hitL⟩, ⟨?_, hd2⟩, ?_, ?_⟩,
    fun γ hγ γ' hγ' => ⟨le_rfl, hic γ hγ γ' hγ'⟩, fun r _ hr => ⟨hd1 r hr, fun _ => hd2⟩⟩,
    e1, e2, ?_⟩
  · norm_num [privScheme]
  · refine hd1 id (fun γ h => h) ?_
    exact (integrable_mul_q (fun γ _ => stepAt_mem (1 / 2) γ)
      (measurable_stepAt (1 / 2)).aestronglyMeasurable continuous_id).sub hitL
  · rw [e1]
    norm_num
  · rw [e2]
  · have e6 : ∫ γ, privScheme.tL γ ∂unitLaw = 7 / 24 := by
      have b : ∫ γ, privScheme.tL γ ∂unitLaw =
          ∫ _, (1 / 6 : ℝ) ∂unitLaw + ∫ γ, stepAt (1 / 2) γ / 4 ∂unitLaw :=
        integral_add (integrable_const _) (hi.div_const 4)
      rw [b, integral_div (4 : ℝ) (stepAt (1 / 2)), e5, integral_const, probReal_univ]
      norm_num
    rw [profit, e6]
    simp only [privScheme, integral_const, probReal_univ, smul_eq_mul]
    norm_num

/-- **Problem 11 (c)(vii)** (Börgers, p. 234). If the buyer observes `γ` privately, then the seller
must concede a higher rent for the allocation of part (ii): in every feasible mechanism with this
allocation (up to probability zero) type `τ_H` gets at least `11/96` instead of `1/12`, and the
profit is at most `65/192` instead of `17/48 = 68/192`; `privScheme` attains both. Moreover every
feasible mechanism with a private `γ` earns less than `17/48`. So the private observation of
`γ` costs the seller something, and the conclusion of Proposition 11.10 fails with two ex ante
types. -/
theorem problem_11_c_vii :
    (∀ K : TwoScheme, K.IsFeasiblePriv → (∀ᵐ γ ∂unitLaw, K.qL γ = stepAt (1 / 2) γ) →
      11 / 96 ≤ K.rentH ∧ K.profit ≤ 65 / 192) ∧
    (privScheme.IsFeasiblePriv ∧ privScheme.qH = (fun _ => 1) ∧
      privScheme.qL = stepAt (1 / 2) ∧ privScheme.rentH = 11 / 96 ∧
      privScheme.profit = 65 / 192) ∧
    (∀ K : TwoScheme, K.IsFeasiblePriv → K.profit < 17 / 48) ∧ (65 / 192 : ℝ) < 17 / 48 := by
  have hv : Continuous fun γ : ℝ => γ ^ 2 := by fun_prop
  have key : ∀ K : TwoScheme, K.IsFeasiblePriv → (∀ᵐ γ ∂unitLaw, K.qL γ = stepAt (1 / 2) γ) →
      11 / 96 ≤ K.rentH ∧ K.profit ≤ 65 / 192 := by
    intro K hK hL
    have h1 := hK.rent_ge hL
    have h2 := hK.1.2.2.2
    refine ⟨by linarith, ?_⟩
    obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK.1
    have a1 : Integrable (fun γ => γ * K.qH γ) unitLaw :=
      integrable_mul_q (fun γ h => (hq γ h).1) m1 continuous_id
    have a3 := integrable_mul_q (fun γ h => (hq γ h).2) m2 hv
    have e1 : K.rentH = (∫ γ, γ * K.qH γ ∂unitLaw) - ∫ γ, K.tH γ ∂unitLaw := integral_sub a1 i1
    have e2 : K.rentL (fun γ => γ ^ 2) = (∫ γ, γ ^ 2 * K.qL γ ∂unitLaw) - ∫ γ, K.tL γ ∂unitLaw :=
      integral_sub a3 i2
    have e3 : ∫ γ, γ ^ 2 * K.qL γ ∂unitLaw = 7 / 24 := by
      have h := integral_quadratic_step (a := 1 / 2) (by norm_num) 1 0 0
      refine Eq.trans (integral_congr_ae ?_) (h.trans (by norm_num))
      filter_upwards [hL] with γ h5
      rw [h5]
      ring
    rw [profit]
    linarith [(surplusH_le hK.1).1]
  obtain ⟨p1, p2, -, p4⟩ := privScheme_facts
  refine ⟨key, ⟨p1, rfl, rfl, p2, p4⟩, fun K hK => ?_, by norm_num⟩
  by_contra hge
  push Not at hge
  have g0 := profit_eq hv hK.1
  have g1 := surplusH_le hK.1
  have g2 := surplusL_le hK.1
  have g3 := hK.1.2.1.1
  have g4 := hK.1.2.2.2
  linarith [(key K hK (g2.2 (by linarith [g1.1, g2.1]))).2]

/-- **Problem 11 (c) as printed is false** (Börgers, p. 233). With the printed `F(θ|τ_L) = θ` the
type `τ_L` has the valuation `γ` as well. Then in every optimal mechanism with observable `γ` type
`τ_L` gets the good for almost all `γ`, not only for `γ ≥ 1/2`, and the expected utility of `τ_H` is
zero and not `1/12`. An optimal mechanism is to sell always at the price `1/2`. -/
theorem problem_11_c_printed_false :
    (⟨fun _ => 1, fun _ => 1, fun _ => 1 / 2, fun _ => 1 / 2⟩ : TwoScheme).IsOptimalObs id ∧
    ∀ K : TwoScheme, K.IsOptimalObs id →
      (∀ᵐ γ ∂unitLaw, K.qH γ = 1 ∧ K.qL γ = 1) ∧ K.rentH = 0 ∧
      ¬∀ᵐ γ ∂unitLaw, K.qL γ = if γ < 1 / 2 then 0 else 1 := by
  have := isProbabilityMeasure_unitLaw
  have e0 : ∫ γ : ℝ, (γ * 1 - 1 / 2) ∂unitLaw = 0 := by
    have h := integral_quadratic 0 0 1 (-(1 / 2))
    rw [integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    ring
  set N : TwoScheme := ⟨fun _ => 1, fun _ => 1, fun _ => 1 / 2, fun _ => 1 / 2⟩ with hN
  have hNf : N.IsFeasibleObs id := by
    refine ⟨⟨fun γ _ => ⟨?_, ?_⟩, aestronglyMeasurable_const, aestronglyMeasurable_const,
      integrable_const _, integrable_const _⟩, ⟨le_rfl, le_rfl⟩, e0.ge, e0.ge⟩
    · norm_num [hN]
    · norm_num [hN]
  have hNp : N.profit = 1 / 2 := by
    simp only [profit, hN, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  -- the valuations are the same, so the bound for `q_H` holds for `q_L` as well
  have hswap : ∀ K : TwoScheme, K.IsFeasibleObs id →
      (∫ γ, γ * K.qL γ ∂unitLaw ≤ 1 / 2 ∧
        (∫ γ, γ * K.qL γ ∂unitLaw = 1 / 2 → ∀ᵐ γ ∂unitLaw, K.qL γ = 1)) := by
    intro K hK
    obtain ⟨⟨hq, m1, m2, i1, i2⟩, ⟨c1, c2⟩, c3, c4⟩ := hK
    exact surplusH_le (K := ⟨K.qL, K.qH, K.tL, K.tH⟩) (v := id)
      ⟨⟨fun γ h => ⟨(hq γ h).2, (hq γ h).1⟩, m2, m1, i2, i1⟩, ⟨c2, c1⟩, c4, c3⟩
  have hform : ∀ K : TwoScheme, K.IsFeasibleObs id → 2 * K.profit =
      (∫ γ, γ * K.qH γ ∂unitLaw) + (∫ γ, γ * K.qL γ ∂unitLaw) - K.rentH - K.rentL id := by
    intro K hK
    obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK
    have a1 : Integrable (fun γ => γ * K.qH γ) unitLaw :=
      integrable_mul_q (fun γ h => (hq γ h).1) m1 continuous_id
    have a2 : Integrable (fun γ => γ * K.qL γ) unitLaw :=
      integrable_mul_q (fun γ h => (hq γ h).2) m2 continuous_id
    have e1 : K.rentH = (∫ γ, γ * K.qH γ ∂unitLaw) - ∫ γ, K.tH γ ∂unitLaw := integral_sub a1 i1
    have e2 : K.rentL id = (∫ γ, γ * K.qL γ ∂unitLaw) - ∫ γ, K.tL γ ∂unitLaw := integral_sub a2 i2
    rw [profit, e1, e2]
    ring
  refine ⟨⟨hNf, fun K hK => ?_⟩, fun K hK => ?_⟩
  · rw [hNp]
    linarith [hform K hK, (surplusH_le hK).1, (hswap K hK).1, hK.2.2.1, hK.2.2.2]
  · have h1 := hK.2 _ hNf
    rw [hNp] at h1
    have g0 := hform K hK.1
    have g1 := surplusH_le hK.1
    have g2 := hswap K hK.1
    have g3 := hK.1.2.2.1
    have g4 := hK.1.2.2.2
    have hall : ∀ᵐ γ ∂unitLaw, K.qH γ = 1 ∧ K.qL γ = 1 :=
      (g1.2 (by linarith [g1.1, g2.1])).and (g2.2 (by linarith [g1.1, g2.1]))
    refine ⟨hall, by linarith [g1.1, g2.1], fun h => ?_⟩
    obtain ⟨x, hx, h2, h3⟩ := exists_mem_Ioo_of_ae (hall.and h) le_rfl
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    rw [h2.2, ite_eq_left hx.2] at h3
    exact one_ne_zero h3

end Borgers.DynamicDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem (d) of Chapter 11: a private signal that hurts the buyer

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.5, Problem (d) (p. 234).

The buyer first observes `τ ∈ {1, 3}`, then, after accepting the mechanism, `σ ∈ {1, 3}`. The
valuation is `τ + σ`, all draws are equally likely, and the seller's opportunity cost is `1/2`.
Signals are coded as Booleans, `true` for `3` and `false` for `1` (`sigVal`).

* `problem_11_d_i`: in every incentive compatible mechanism lying off the path is optimal.
* `problem_11_d_ii`: the optimal mechanisms have `q₁₁ = 0` and `q₁₃ = q₃₁ = q₃₃ = 1`. The printed
  `q₁₁ = 1` is an error (`problem_11_d_ii_printed_false`).
* `problem_11_d_iii`: without the signal `σ`, always selling is optimal.
* `problem_11_d_iv`: the buyer is worse off with the private signal.
-/

namespace Borgers.DynamicDesign

/-- The value of a signal: `true` stands for `3`, `false` for `1`. -/
def sigVal (b : Bool) : ℝ := if b then 3 else 1

/-- A direct mechanism of Problem (d): the probabilities `q_{τσ}` and the payments `t_{τσ}`. -/
structure SignalScheme where
  q : Bool → Bool → ℝ
  t : Bool → Bool → ℝ

namespace SignalScheme

variable (K : SignalScheme)

/-- The utility of the buyer with the signals `(τ, σ)` who reports `(τ', σ')`. -/
def post (τ σ τ' σ' : Bool) : ℝ := (sigVal τ + sigVal σ) * K.q τ' σ' - K.t τ' σ'

/-- The expected utility of type `τ` who reports `τ'`, and then `r σ` after the signal `σ`. -/
noncomputable def plan (τ τ' : Bool) (r : Bool → Bool) : ℝ :=
  (K.post τ false τ' (r false) + K.post τ true τ' (r true)) / 2

/-- The expected utility `U_τ` from telling the truth. -/
noncomputable def rent (τ : Bool) : ℝ := K.plan τ τ id

/-- Incentive compatibility: no plan of misreporting is better than the truth. -/
def IsIC : Prop := ∀ τ τ' r, K.plan τ τ' r ≤ K.rent τ

/-- Feasible mechanisms: probabilities, incentive compatible, and each type `τ` participates. -/
def IsFeasible : Prop :=
  (∀ τ σ, K.q τ σ ∈ Set.Icc (0 : ℝ) 1) ∧ K.IsIC ∧ ∀ τ, 0 ≤ K.rent τ

/-- The seller's expected profit, with the opportunity cost `1/2`. -/
noncomputable def profit : ℝ :=
  ((K.t false false - K.q false false / 2) + (K.t false true - K.q false true / 2) +
    (K.t true false - K.q true false / 2) + (K.t true true - K.q true true / 2)) / 4

/-- The mechanism maximises the profit among all feasible mechanisms. -/
def IsOptimal : Prop := K.IsFeasible ∧ ∀ K' : SignalScheme, K'.IsFeasible → K'.profit ≤ K.profit

variable {K}

/-- Incentive compatibility implies that the second signal is reported truthfully after a truthful
first report. -/
theorem IsIC.post_le (h : K.IsIC) (τ σ σ' : Bool) : K.post τ σ τ σ' ≤ K.post τ σ τ σ := by
  have h1 := h τ τ (Function.update id σ σ')
  cases σ <;> simp [plan, rent] at h1 <;> linarith

/-- The rent of the high type: `U₃ ≥ U₁ + q₁₁ + q₁₃`. -/
theorem IsIC.rent_true (h : K.IsIC) :
    K.rent false + K.q false false + K.q false true ≤ K.rent true := by
  have h1 := h true false fun _ => true
  have h2 := h.post_le false true false
  simp only [plan, rent, post, sigVal, id, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  linarith

/-- The profit is the virtual surplus minus the rents that are not needed. -/
theorem profit_eq : K.profit = (-(K.q false false) / 2 + 3 / 2 * K.q false true +
    7 / 2 * K.q true false + 11 / 2 * K.q true true) / 4 - K.rent false -
      (K.rent true - (K.rent false + K.q false false + K.q false true)) / 2 := by
  simp only [profit, plan, rent, post, sigVal, id, Bool.false_eq_true, ↓reduceIte]
  ring

end SignalScheme

/-- **Problem 11 (d)(i)** (Börgers, p. 234). In every incentive compatible mechanism lying off the
equilibrium path is optimal: after the report `τ = 1`, type `τ = 3` optimally reports `σ = 3` for
both values of `σ`, and after the report `τ = 3`, type `τ = 1` optimally reports `σ = 1` for both
values of `σ`. -/
theorem problem_11_d_i {K : SignalScheme} (h : K.IsIC) (σ σ' : Bool) :
    K.post true σ false σ' ≤ K.post true σ false true ∧
      K.post false σ true σ' ≤ K.post false σ true false := by
  have h1 := h.post_le false true false
  have h2 := h.post_le false false true
  have h3 := h.post_le true true false
  have h4 := h.post_le true false true
  constructor <;> cases σ <;> cases σ' <;>
    simp only [SignalScheme.post, sigVal, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 ⊢ <;>
    linarith

/-- The optimal mechanism of Problem (d)(ii): the posted price `4`, so that only the lowest type
`τ = σ = 1` does not buy. -/
def fourScheme : SignalScheme where
  q τ σ := if τ || σ then 1 else 0
  t τ σ := if τ || σ then 4 else 0

theorem fourScheme_facts : fourScheme.IsFeasible ∧ fourScheme.profit = 21 / 8 := by
  refine ⟨⟨fun τ σ => ?_, fun τ τ' r => ?_, fun τ => ?_⟩, ?_⟩
  · cases τ <;> cases σ <;> simp [fourScheme]
  · rcases h1 : r false <;> rcases h2 : r true <;> cases τ <;> cases τ' <;>
      norm_num [SignalScheme.plan, SignalScheme.rent, SignalScheme.post, fourScheme, sigVal,
        h1, h2]
  · cases τ <;>
      norm_num [SignalScheme.plan, SignalScheme.rent, SignalScheme.post, fourScheme, sigVal]
  · norm_num [SignalScheme.profit, fourScheme]

/-- **Problem 11 (d)(ii), corrected** (Börgers, p. 234). A feasible mechanism is optimal iff
`q₁₁ = 0`, `q₁₃ = q₃₁ = q₃₃ = 1`, `U₁ = 0` and `U₃ = 1`. The maximal profit is `21/8`; the posted
price `4` attains it. The book prints `q₁₁ = 1`. -/
theorem problem_11_d_ii : fourScheme.IsOptimal ∧ fourScheme.profit = 21 / 8 ∧
    ∀ K : SignalScheme, K.IsFeasible → (K.IsOptimal ↔ K.q false false = 0 ∧ K.q false true = 1 ∧
      K.q true false = 1 ∧ K.q true true = 1 ∧ K.rent false = 0 ∧ K.rent true = 1) := by
  obtain ⟨h1, h2⟩ := fourScheme_facts
  have key : ∀ K : SignalScheme, K.IsFeasible → K.profit ≤ 21 / 8 := fun K hK => by
    rw [SignalScheme.profit_eq]
    linarith [hK.2.1.rent_true, hK.2.2 false, (hK.1 false false).1, (hK.1 false true).2,
      (hK.1 true false).2, (hK.1 true true).2]
  refine ⟨⟨h1, fun K hK => (key K hK).trans h2.ge⟩, h2, fun K hK => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h3 := h.2 _ h1
    rw [h2, SignalScheme.profit_eq] at h3
    have g1 := hK.2.1.rent_true
    have g2 := hK.2.2 false
    have g3 := (hK.1 false false).1
    have g4 := (hK.1 false true).2
    have g5 := (hK.1 true false).2
    have g6 := (hK.1 true true).2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
    refine ⟨hK, fun K' hK' => (key K' hK').trans ?_⟩
    rw [SignalScheme.profit_eq, g1, g2, g3, g4, g5, g6]
    norm_num

/-- **Problem 11 (d)(ii) as printed is false** (Börgers, p. 234): no optimal mechanism has
`q₁₁ = 1`. With `q₁₁ = 1` the profit is at most `5/2 < 21/8`. -/
theorem problem_11_d_ii_printed_false : (¬∃ K : SignalScheme, K.IsOptimal ∧ K.q false false = 1 ∧
      K.q false true = 1 ∧ K.q true false = 1 ∧ K.q true true = 1) ∧
    ∀ K : SignalScheme, K.IsFeasible → K.q false false = 1 → K.profit ≤ 5 / 2 := by
  refine ⟨fun ⟨K, hK, h, _⟩ => ?_, fun K hK h => ?_⟩
  · linarith [((problem_11_d_ii.2.2 K hK.1).1 hK).1]
  · rw [SignalScheme.profit_eq, h]
    linarith [hK.2.1.rent_true, hK.2.2 false, (hK.1 false true).2, (hK.1 true false).2,
      (hK.1 true true).2]

/-- A static direct mechanism of Problem (d)(iii): the buyer knows only `τ`. -/
structure NoSignalScheme where
  q : Bool → ℝ
  t : Bool → ℝ

namespace NoSignalScheme

variable (K : NoSignalScheme)

/-- The expected utility of type `τ`, whose expected valuation is `τ + 2`, from the report `τ'`. -/
def report (τ τ' : Bool) : ℝ := (sigVal τ + 2) * K.q τ' - K.t τ'

/-- Feasible static mechanisms: probabilities, incentive compatible, individually rational. -/
def IsFeasible : Prop :=
  (∀ τ, K.q τ ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ τ τ', K.report τ τ' ≤ K.report τ τ) ∧
    ∀ τ, 0 ≤ K.report τ τ

/-- The seller's expected profit, with the opportunity cost `1/2`. -/
noncomputable def profit : ℝ := ((K.t false - K.q false / 2) + (K.t true - K.q true / 2)) / 2

/-- The mechanism maximises the profit among all feasible static mechanisms. -/
def IsOptimal : Prop :=
  K.IsFeasible ∧ ∀ K' : NoSignalScheme, K'.IsFeasible → K'.profit ≤ K.profit

end NoSignalScheme

/-- The price `3` for everybody. -/
def threeScheme : NoSignalScheme := ⟨fun _ => 1, fun _ => 3⟩

/-- The expected valuations of Problem (d)(iii) are `θ₁ = 3` and `θ₃ = 5`. -/
theorem problem_11_d_iii_values :
    ((sigVal false + sigVal false) + (sigVal false + sigVal true)) / 2 = 3 ∧
      ((sigVal true + sigVal false) + (sigVal true + sigVal true)) / 2 = 5 ∧
      sigVal false + 2 = 3 ∧ sigVal true + 2 = 5 := by
  norm_num [sigVal]

/-- **Problem 11 (d)(iii)** (Börgers, p. 234). If the buyer does not observe `σ`, then
`q₁ = q₃ = 1` with the price `3` is optimal, with the profit `5/2`. A feasible mechanism is optimal
iff `q₁ = q₃ = 1` and both types pay `3`. -/
theorem problem_11_d_iii : threeScheme.IsOptimal ∧ threeScheme.profit = 5 / 2 ∧
    ∀ K : NoSignalScheme, K.IsOptimal ↔
      K.q false = 1 ∧ K.q true = 1 ∧ K.t false = 3 ∧ K.t true = 3 := by
  have hF : ∀ K : NoSignalScheme, K.q false = 1 → K.q true = 1 → K.t false = 3 → K.t true = 3 →
      K.IsFeasible ∧ K.profit = 5 / 2 := by
    intro K h1 h2 h3 h4
    refine ⟨⟨fun τ => ?_, fun τ τ' => ?_, fun τ => ?_⟩, ?_⟩
    · cases τ
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    · cases τ <;> cases τ' <;> simp only [NoSignalScheme.report, h1, h2, h3, h4, le_refl]
    · cases τ <;> norm_num [NoSignalScheme.report, h1, h2, h3, h4, sigVal]
    · rw [NoSignalScheme.profit, h1, h2, h3, h4]
      norm_num
  have key : ∀ K : NoSignalScheme, K.IsFeasible → K.profit ≤ 5 / 2 ∧ (K.profit = 5 / 2 →
      K.q false = 1 ∧ K.q true = 1 ∧ K.t false = 3 ∧ K.t true = 3) := by
    intro K hK
    have g1 := hK.2.1 true false
    have g2 := hK.2.2 false
    have g3 := (hK.1 false).2
    have g4 := (hK.1 true).2
    simp only [NoSignalScheme.report, sigVal, Bool.false_eq_true, ↓reduceIte] at g1 g2
    rw [NoSignalScheme.profit]
    refine ⟨by linarith, fun h => ⟨?_, ?_, ?_, ?_⟩⟩ <;> linarith
  obtain ⟨h1, h2⟩ := hF threeScheme rfl rfl rfl rfl
  refine ⟨⟨h1, fun K hK => (key K hK).1.trans h2.ge⟩, h2, fun K => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (key K h.1).2 (le_antisymm (key K h.1).1 (h2.ge.trans (h.2 _ h1)))
  · obtain ⟨g1, g2⟩ := hF K h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨g1, fun K' hK' => (key K' hK').1.trans g2.ge⟩

/-- **Problem 11 (d)(iv)** (Börgers, p. 234). The buyer is worse off if she receives the signal `σ`
privately than if she does not receive it. In every optimal mechanism with the private signal
the ex ante expected utility is `1/2`, and in every optimal mechanism without it `1`. Type `τ = 3`
gets `1` instead of `2`, and type `τ = 1` gets zero in both cases. -/
theorem problem_11_d_iv {K : SignalScheme} {K' : NoSignalScheme} (hK : K.IsOptimal)
    (hK' : K'.IsOptimal) :
    (K.rent false = 0 ∧ K.rent true = 1 ∧ K'.report false false = 0 ∧ K'.report true true = 2) ∧
      (K.rent false + K.rent true) / 2 = 1 / 2 ∧
      (K'.report false false + K'.report true true) / 2 = 1 := by
  obtain ⟨-, -, -, -, h5, h6⟩ := (problem_11_d_ii.2.2 K hK.1).1 hK
  obtain ⟨g1, g2, g3, g4⟩ := (problem_11_d_iii.2.2 K').1 hK'
  have e1 : K'.report false false = 0 := by
    rw [NoSignalScheme.report, g1, g3]
    norm_num [sigVal]
  have e2 : K'.report true true = 2 := by
    rw [NoSignalScheme.report, g2, g4]
    norm_num [sigVal]
  refine ⟨⟨h5, h6, e1, e2⟩, ?_, ?_⟩
  · rw [h5, h6]; norm_num
  · rw [e1, e2]; norm_num

end Borgers.DynamicDesign

set_option linter.style.longLine false
#print axioms Borgers.DynamicDesign.SeqModel
#print axioms Borgers.DynamicDesign.SeqModel.mk
#print axioms Borgers.DynamicDesign.SeqModel.ante
#print axioms Borgers.DynamicDesign.SeqModel.lo
#print axioms Borgers.DynamicDesign.SeqModel.hi
#print axioms Borgers.DynamicDesign.SeqModel.lo_nonneg
#print axioms Borgers.DynamicDesign.SeqModel.lo_lt_hi
#print axioms Borgers.DynamicDesign.SeqModel.dens
#print axioms Borgers.DynamicDesign.SeqModel.measurable_dens
#print axioms Borgers.DynamicDesign.SeqModel.dens_pos
#print axioms Borgers.DynamicDesign.SeqModel.dens_eq_zero
#print axioms Borgers.DynamicDesign.SeqModel.integral_dens
#print axioms Borgers.DynamicDesign.SeqModel.anteSet
#print axioms Borgers.DynamicDesign.SeqModel.postSet
#print axioms Borgers.DynamicDesign.SeqModel.post
#print axioms Borgers.DynamicDesign.SeqModel.F
#print axioms Borgers.DynamicDesign.SeqModel.dF
#print axioms Borgers.DynamicDesign.SeqModel.post_cdf
#print axioms Borgers.DynamicDesign.SeqModel.lo_mem
#print axioms Borgers.DynamicDesign.SeqModel.hi_mem
#print axioms Borgers.DynamicDesign.SeqModel.ante_lo_mem
#print axioms Borgers.DynamicDesign.SeqModel.ante_hi_mem
#print axioms Borgers.DynamicDesign.SeqModel.uniqueDiffOn_anteSet
#print axioms Borgers.DynamicDesign.SeqModel.dens_nonneg
#print axioms Borgers.DynamicDesign.SeqModel.integrable_dens
#print axioms Borgers.DynamicDesign.SeqModel.intervalIntegrable_dens
#print axioms Borgers.DynamicDesign.SeqModel.F_lo
#print axioms Borgers.DynamicDesign.SeqModel.F_hi
#print axioms Borgers.DynamicDesign.SeqModel.monotone_F
#print axioms Borgers.DynamicDesign.SeqModel.strictMonoOn_F
#print axioms Borgers.DynamicDesign.SeqModel.F_mem
#print axioms Borgers.DynamicDesign.SeqModel.continuous_F
#print axioms Borgers.DynamicDesign.SeqModel.dF_lo
#print axioms Borgers.DynamicDesign.SeqModel.dF_hi
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.mk
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.diff
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.bound
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.fosd
#print axioms Borgers.DynamicDesign.SeqModel.IsStrictFOSD
#print axioms Borgers.DynamicDesign.SeqModel.HasContinuousDF
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.mk
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.smooth
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.strict
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.continuous_dF
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.dens_diff
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.dens_cont
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.dens_bound
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.hasDerivWithinAt
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.hasDerivAt
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.dF_nonpos
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.nonneg
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.antitoneOn_F
#print axioms Borgers.DynamicDesign.SeqModel.IsStrictFOSD.strictAntiOn_F
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.abs_F_sub_le
#print axioms Borgers.DynamicDesign.SeqMechanism
#print axioms Borgers.DynamicDesign.SeqMechanism.mk
#print axioms Borgers.DynamicDesign.SeqMechanism.q
#print axioms Borgers.DynamicDesign.SeqMechanism.t
#print axioms Borgers.DynamicDesign.SeqMechanism.slice
#print axioms Borgers.DynamicDesign.SeqMechanism.u
#print axioms Borgers.DynamicDesign.SeqMechanism.slice_payoff
#print axioms Borgers.DynamicDesign.SeqMechanism.Uhat
#print axioms Borgers.DynamicDesign.SeqMechanism.U
#print axioms Borgers.DynamicDesign.SeqMechanism.IsUnitAlloc
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICAnte
#print axioms Borgers.DynamicDesign.SeqMechanism.IsIC
#print axioms Borgers.DynamicDesign.SeqMechanism.IsIR
#print axioms Borgers.DynamicDesign.SeqMechanism.isICPost_iff_slice
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.monotoneOn_q
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.intervalIntegrable_q
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.u_eq
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.continuousOn_u
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.intervalIntegrable_u
#print axioms Borgers.DynamicDesign.proposition_11_2
#print axioms Borgers.DynamicDesign.claim_11_2_truth_off_path
#print axioms Borgers.DynamicDesign.linDens
#print axioms Borgers.DynamicDesign.linDens_slope_mem
#print axioms Borgers.DynamicDesign.linDens_of_pos
#print axioms Borgers.DynamicDesign.linDens_integral
#print axioms Borgers.DynamicDesign.linModel
#print axioms Borgers.DynamicDesign.linModel_anteSet
#print axioms Borgers.DynamicDesign.linModel_postSet
#print axioms Borgers.DynamicDesign.linModel_F
#print axioms Borgers.DynamicDesign.linModel_dens
#print axioms Borgers.DynamicDesign.linModel_hasDerivWithinAt
#print axioms Borgers.DynamicDesign.linModel_dF
#print axioms Borgers.DynamicDesign.linModel_isSmooth
#print axioms Borgers.DynamicDesign.linModel_isStrictFOSD
#print axioms Borgers.DynamicDesign.linModel_hasContinuousDF
#print axioms Borgers.DynamicDesign.linModel_isPrinted
#print axioms Borgers.DynamicDesign.SeqModel.rect
#print axioms Borgers.DynamicDesign.SeqModel.isFiniteMeasure_rect
#print axioms Borgers.DynamicDesign.SeqModel.rect_eq
#print axioms Borgers.DynamicDesign.SeqModel.ae_rect_mem
#print axioms Borgers.DynamicDesign.SeqModel.ae_rect_mem_Ioo
#print axioms Borgers.DynamicDesign.SeqModel.integral_rect
#print axioms Borgers.DynamicDesign.SeqModel.intervalIntegrable_inner
#print axioms Borgers.DynamicDesign.SeqModel.integrable_rect_of_bound
#print axioms Borgers.DynamicDesign.SeqModel.integrable_density
#print axioms Borgers.DynamicDesign.SeqModel.integrable_mul_density
#print axioms Borgers.DynamicDesign.SeqModel.law
#print axioms Borgers.DynamicDesign.SeqModel.measurable_density
#print axioms Borgers.DynamicDesign.SeqModel.ae_law_iff
#print axioms Borgers.DynamicDesign.SeqModel.integral_law
#print axioms Borgers.DynamicDesign.SeqModel.isProbabilityMeasure_law
#print axioms Borgers.DynamicDesign.SeqModel.measurable_F
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.aestronglyMeasurable_dF
#print axioms Borgers.DynamicDesign.SeqModel.aestronglyMeasurable_of_monotone
#print axioms Borgers.DynamicDesign.envelope_countable_right
#print axioms Borgers.DynamicDesign.envelope_hasDerivWithinAt_right
#print axioms Borgers.DynamicDesign.envelope_countable
#print axioms Borgers.DynamicDesign.envelope_lipschitz_ftc
#print axioms Borgers.DynamicDesign.SeqModel.marg
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.aestronglyMeasurable_dF_right
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.intervalIntegrable_dF
#print axioms Borgers.DynamicDesign.SeqModel.IsRule
#print axioms Borgers.DynamicDesign.SeqModel.IsRule.intervalIntegrable
#print axioms Borgers.DynamicDesign.SeqModel.IsRule.intervalIntegrable_mul
#print axioms Borgers.DynamicDesign.SeqModel.aestronglyMeasurable_uIoc
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.abs_marg_le
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.marg_nonneg
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.marg_mono
#print axioms Borgers.DynamicDesign.SeqModel.surplus
#print axioms Borgers.DynamicDesign.SeqModel.intervalIntegrable_one_sub_F
#print axioms Borgers.DynamicDesign.SeqModel.surplus_sub
#print axioms Borgers.DynamicDesign.SeqModel.surplus_eq
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.surplus_mono
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.abs_surplus_sub_le
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.hasDerivAt_surplus
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.integral_marg
#print axioms Borgers.DynamicDesign.proposition_11_3
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.isRule
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.Uhat_eq
#print axioms Borgers.DynamicDesign.claim_11_2_equation_11_3
#print axioms Borgers.DynamicDesign.claim_11_2_equation_11_3_printed_false
#print axioms Borgers.DynamicDesign.SeqMechanism.IsIC.U_sub_ge
#print axioms Borgers.DynamicDesign.SeqMechanism.IsIC.abs_U_sub_le
#print axioms Borgers.DynamicDesign.lemma_11_1
#print axioms Borgers.DynamicDesign.proposition_11_4_i
#print axioms Borgers.DynamicDesign.proposition_11_4_i_ae
#print axioms Borgers.DynamicDesign.proposition_11_4_i_countable
#print axioms Borgers.DynamicDesign.proposition_11_4_payoff
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.integral_t
#print axioms Borgers.DynamicDesign.proposition_11_4_ii
#print axioms Borgers.DynamicDesign.SeqModel.fee
#print axioms Borgers.DynamicDesign.SeqModel.transfer
#print axioms Borgers.DynamicDesign.SeqModel.fee_eq
#print axioms Borgers.DynamicDesign.proposition_11_5
#print axioms Borgers.DynamicDesign.claim_11_2_transfers_unique
#print axioms Borgers.DynamicDesign.proposition_11_7
#print axioms Borgers.DynamicDesign.claim_11_2_good_news
#print axioms Borgers.DynamicDesign.SeqModel.implement
#print axioms Borgers.DynamicDesign.SeqModel.implement_u
#print axioms Borgers.DynamicDesign.SeqModel.implement_isICPost
#print axioms Borgers.DynamicDesign.SeqModel.implement_isUnitAlloc
#print axioms Borgers.DynamicDesign.SeqModel.implement_t_lowest
#print axioms Borgers.DynamicDesign.SeqModel.implement_U
#print axioms Borgers.DynamicDesign.SeqModel.implement_U_lowest
#print axioms Borgers.DynamicDesign.claim_11_2_ic_iff
#print axioms Borgers.DynamicDesign.SeqModel.implement_isIC
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.intervalIntegrable_marg
#print axioms Borgers.DynamicDesign.proposition_11_6_transfer
#print axioms Borgers.DynamicDesign.proposition_11_6
#print axioms Borgers.DynamicDesign.SeqModel.IsThreshold
#print axioms Borgers.DynamicDesign.SeqModel.IsThreshold.integral_eq
#print axioms Borgers.DynamicDesign.SeqModel.IsThreshold.surplus_eq
#print axioms Borgers.DynamicDesign.SeqModel.IsThreshold.marg_eq
#print axioms Borgers.DynamicDesign.linModel_integral
#print axioms Borgers.DynamicDesign.linModel_surplus_threshold
#print axioms Borgers.DynamicDesign.linModel_surplus_const
#print axioms Borgers.DynamicDesign.switchMechanism
#print axioms Borgers.DynamicDesign.claim_11_2_not_monotone
#print axioms Borgers.DynamicDesign.advanceSaleExceptLowest
#print axioms Borgers.DynamicDesign.proposition_11_4_i_printed_false_at_end
#print axioms Borgers.DynamicDesign.DynGame
#print axioms Borgers.DynamicDesign.DynGame.mk
#print axioms Borgers.DynamicDesign.DynGame.win
#print axioms Borgers.DynamicDesign.DynGame.pay
#print axioms Borgers.DynamicDesign.DynGame.win_mem
#print axioms Borgers.DynamicDesign.DynStrategy
#print axioms Borgers.DynamicDesign.DynStrategy.mk
#print axioms Borgers.DynamicDesign.DynStrategy.first
#print axioms Borgers.DynamicDesign.DynStrategy.second
#print axioms Borgers.DynamicDesign.DynGame.payoff
#print axioms Borgers.DynamicDesign.DynGame.value
#print axioms Borgers.DynamicDesign.DynGame.strategyValue
#print axioms Borgers.DynamicDesign.DynGame.IsExAnteOptimal
#print axioms Borgers.DynamicDesign.DynGame.IsOptimal
#print axioms Borgers.DynamicDesign.DynGame.toDirect
#print axioms Borgers.DynamicDesign.SeqMechanism.game
#print axioms Borgers.DynamicDesign.SeqModel.truth
#print axioms Borgers.DynamicDesign.SeqModel.truth_first
#print axioms Borgers.DynamicDesign.SeqModel.truth_second
#print axioms Borgers.DynamicDesign.strategyValue_truth
#print axioms Borgers.DynamicDesign.isExAnteOptimal_truth_iff
#print axioms Borgers.DynamicDesign.isIC_iff_truth_optimal
#print axioms Borgers.DynamicDesign.DynGame.toDirect_isUnitAlloc
#print axioms Borgers.DynamicDesign.DynGame.toDirect_U
#print axioms Borgers.DynamicDesign.DynGame.toDirect_isICAnte
#print axioms Borgers.DynamicDesign.DynGame.toDirect_isIC
#print axioms Borgers.DynamicDesign.proposition_11_1
#print axioms Borgers.DynamicDesign.proposition_11_1_ex_ante
#print axioms Borgers.DynamicDesign.SeqModel.virt
#print axioms Borgers.DynamicDesign.SeqModel.IsRegular
#print axioms Borgers.DynamicDesign.SeqModel.IsStrictRegular
#print axioms Borgers.DynamicDesign.SeqModel.virt_hi
#print axioms Borgers.DynamicDesign.SeqModel.virt_lo
#print axioms Borgers.DynamicDesign.SeqModel.ante_cdf_mem
#print axioms Borgers.DynamicDesign.SeqModel.continuous_ante_cdf
#print axioms Borgers.DynamicDesign.SeqModel.virt_mul_density
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.virt_le
#print axioms Borgers.DynamicDesign.SeqMechanism.profit
#print axioms Borgers.DynamicDesign.SeqMechanism.IsMeasurable
#print axioms Borgers.DynamicDesign.SeqMechanism.IsUnitAlloc.integrable_surplus
#print axioms Borgers.DynamicDesign.SeqMechanism.IsUnitAlloc.integrable_rent
#print axioms Borgers.DynamicDesign.SeqMechanism.IsUnitAlloc.integrable_virt
#print axioms Borgers.DynamicDesign.claim_11_2_equation_11_8
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.abs_dF_sub_le
#print axioms Borgers.DynamicDesign.claim_11_2_psi_continuous
#print axioms Borgers.DynamicDesign.SeqModel.cutoff
#print axioms Borgers.DynamicDesign.SeqModel.cutoff_mem
#print axioms Borgers.DynamicDesign.SeqModel.virt_lt_of_lt_cutoff
#print axioms Borgers.DynamicDesign.SeqModel.IsRegular.le_virt_of_cutoff_lt
#print axioms Borgers.DynamicDesign.claim_11_2_cutoff
#print axioms Borgers.DynamicDesign.claim_11_2_cutoff_antitone
#print axioms Borgers.DynamicDesign.SeqMechanism.IsFeasible
#print axioms Borgers.DynamicDesign.SeqMechanism.IsFeasible.mk
#print axioms Borgers.DynamicDesign.SeqMechanism.IsFeasible.unit
#print axioms Borgers.DynamicDesign.SeqMechanism.IsFeasible.meas
#print axioms Borgers.DynamicDesign.SeqMechanism.IsFeasible.ic
#print axioms Borgers.DynamicDesign.SeqMechanism.IsFeasible.ir
#print axioms Borgers.DynamicDesign.SeqMechanism.IsProfitMax
#print axioms Borgers.DynamicDesign.SeqMechanism.Agree
#print axioms Borgers.DynamicDesign.SeqMechanism.Agree.symm
#print axioms Borgers.DynamicDesign.SeqMechanism.Agree.Uhat_eq
#print axioms Borgers.DynamicDesign.SeqMechanism.Agree.isIC
#print axioms Borgers.DynamicDesign.SeqMechanism.Agree.isFeasible
#print axioms Borgers.DynamicDesign.SeqMechanism.Agree.profit_eq
#print axioms Borgers.DynamicDesign.SeqMechanism.Agree.isProfitMax
#print axioms Borgers.DynamicDesign.SeqModel.maxProfit
#print axioms Borgers.DynamicDesign.SeqMechanism.IsPointwiseMax
#print axioms Borgers.DynamicDesign.SeqMechanism.IsFeasible.profit_le
#print axioms Borgers.DynamicDesign.SeqModel.zeroRent
#print axioms Borgers.DynamicDesign.SeqModel.implement_isProfitMax
#print axioms Borgers.DynamicDesign.claim_11_2_equation_11_9
#print axioms Borgers.DynamicDesign.proposition_11_8_iff
#print axioms Borgers.DynamicDesign.SeqModel.IsThreshold.primitive
#print axioms Borgers.DynamicDesign.SeqModel.isRule_cutoff
#print axioms Borgers.DynamicDesign.SeqModel.IsThreshold.surplus_eq_mean
#print axioms Borgers.DynamicDesign.SeqMechanism.IsCutoffMechanism
#print axioms Borgers.DynamicDesign.SeqMechanism.IsCutoffMechanism.mk
#print axioms Borgers.DynamicDesign.SeqMechanism.IsCutoffMechanism.alloc
#print axioms Borgers.DynamicDesign.SeqMechanism.IsCutoffMechanism.pay
#print axioms Borgers.DynamicDesign.SeqMechanism.IsCutoffMechanism.lowest
#print axioms Borgers.DynamicDesign.proposition_11_8
#print axioms Borgers.DynamicDesign.proposition_11_8_exists
#print axioms Borgers.DynamicDesign.proposition_11_8_only_if
#print axioms Borgers.DynamicDesign.proposition_11_8_all_mechanisms
#print axioms Borgers.DynamicDesign.optionMenu
#print axioms Borgers.DynamicDesign.optionStrategy
#print axioms Borgers.DynamicDesign.claim_11_2_option_menu
#print axioms Borgers.DynamicDesign.SeqModel.law_rectangle_ne_zero
#print axioms Borgers.DynamicDesign.linModel_denom_pos
#print axioms Borgers.DynamicDesign.linModel_virt
#print axioms Borgers.DynamicDesign.linModel_ratio_nonneg
#print axioms Borgers.DynamicDesign.linModel_isStrictRegular
#print axioms Borgers.DynamicDesign.linModel_isRegular
#print axioms Borgers.DynamicDesign.linModel_virt_pos
#print axioms Borgers.DynamicDesign.linModel_continuousOn_virt
#print axioms Borgers.DynamicDesign.advanceSale
#print axioms Borgers.DynamicDesign.linModel_advanceSale
#print axioms Borgers.DynamicDesign.proposition_11_8_printed_false
#print axioms Borgers.DynamicDesign.tie_integral
#print axioms Borgers.DynamicDesign.tie_integral_indicator
#print axioms Borgers.DynamicDesign.tieAnte
#print axioms Borgers.DynamicDesign.tie_slope_mem
#print axioms Borgers.DynamicDesign.tieModel
#print axioms Borgers.DynamicDesign.tieModel_dens
#print axioms Borgers.DynamicDesign.tieModel_F
#print axioms Borgers.DynamicDesign.tieModel_hasDerivWithinAt
#print axioms Borgers.DynamicDesign.tieModel_dF
#print axioms Borgers.DynamicDesign.tieModel_isPrinted
#print axioms Borgers.DynamicDesign.tieModel_virt
#print axioms Borgers.DynamicDesign.tieModel_isRegular
#print axioms Borgers.DynamicDesign.proposition_11_8_ties_printed_false
#print axioms Borgers.DynamicDesign.claim_11_2_psi_continuous_printed_false
#print axioms Borgers.DynamicDesign.prob_one_mem
#print axioms Borgers.DynamicDesign.problemModel
#print axioms Borgers.DynamicDesign.problemModel_F
#print axioms Borgers.DynamicDesign.problemModel_virt
#print axioms Borgers.DynamicDesign.problem_11_a_i
#print axioms Borgers.DynamicDesign.problem_11_a_ii
#print axioms Borgers.DynamicDesign.problemCutoff
#print axioms Borgers.DynamicDesign.problemCutoff_iff
#print axioms Borgers.DynamicDesign.lt_problemCutoff
#print axioms Borgers.DynamicDesign.problem_11_a_iii
#print axioms Borgers.DynamicDesign.SeqMechanism.IsDeterministic
#print axioms Borgers.DynamicDesign.SeqMechanism.IsDeterministic.isUnitAlloc
#print axioms Borgers.DynamicDesign.problem_11_b
#print axioms Borgers.DynamicDesign.problem_11_b_monotone
#print axioms Borgers.DynamicDesign.splitIndifferent
#print axioms Borgers.DynamicDesign.prob_half_mem
#print axioms Borgers.DynamicDesign.problem_11_b_only_if_printed_false
#print axioms Borgers.DynamicDesign.meanZeroPayment
#print axioms Borgers.DynamicDesign.problem_11_b_if_printed_false
#print axioms Borgers.DynamicDesign.staticMechanism
#print axioms Borgers.DynamicDesign.claim_11_1_static_feasible
#print axioms Borgers.DynamicDesign.claim_11_1_sequential_ge_static
#print axioms Borgers.DynamicDesign.linModel_static_profit
#print axioms Borgers.DynamicDesign.claim_11_1_sequential_gt_static
#print axioms Borgers.DynamicDesign.linModel_continuousOn_virt_joint
#print axioms Borgers.DynamicDesign.reducedKernel
#print axioms Borgers.DynamicDesign.claim_11_2_payoff_relevant_cdf
#print axioms Borgers.DynamicDesign.reducedKernel_isMarkov
#print axioms Borgers.DynamicDesign.claim_11_2_payoff_relevant_law
#print axioms Borgers.DynamicDesign.claim_11_2_payoff_relevant_choice
#print axioms Borgers.DynamicDesign.SignalModel
#print axioms Borgers.DynamicDesign.SignalModel.mk
#print axioms Borgers.DynamicDesign.SignalModel.ante
#print axioms Borgers.DynamicDesign.SignalModel.noise
#print axioms Borgers.DynamicDesign.SignalModel.prob
#print axioms Borgers.DynamicDesign.SignalModel.supp
#print axioms Borgers.DynamicDesign.SignalModel.supp_ae
#print axioms Borgers.DynamicDesign.SignalModel.val
#print axioms Borgers.DynamicDesign.SignalModel.slope
#print axioms Borgers.DynamicDesign.SignalModel.anteSet
#print axioms Borgers.DynamicDesign.SignalModel.law
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.mk
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.int_val
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.lip
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.int_slope
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.bound_slope
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.deriv
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.meas_val
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.meas_slope
#print axioms Borgers.DynamicDesign.SignalModel.virt
#print axioms Borgers.DynamicDesign.SignalModel.Uhat
#print axioms Borgers.DynamicDesign.SignalModel.U
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.mk
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.unit
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.meas
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.pay
#print axioms Borgers.DynamicDesign.SignalModel.IsICObs
#print axioms Borgers.DynamicDesign.SignalModel.IsIRObs
#print axioms Borgers.DynamicDesign.SignalModel.IsFeasibleObs
#print axioms Borgers.DynamicDesign.SignalModel.IsFeasibleObs.mk
#print axioms Borgers.DynamicDesign.SignalModel.IsFeasibleObs.adm
#print axioms Borgers.DynamicDesign.SignalModel.IsFeasibleObs.meas
#print axioms Borgers.DynamicDesign.SignalModel.IsFeasibleObs.ic
#print axioms Borgers.DynamicDesign.SignalModel.IsFeasibleObs.ir
#print axioms Borgers.DynamicDesign.SignalModel.profit
#print axioms Borgers.DynamicDesign.SignalModel.IsProfitMaxObs
#print axioms Borgers.DynamicDesign.SignalModel.ante_ae
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.abs_q_le
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.integrable_mul
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.integrable_q
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.Uhat_eq
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.abs_Uhat_sub_le
#print axioms Borgers.DynamicDesign.SignalModel.IsICObs.abs_U_sub_le
#print axioms Borgers.DynamicDesign.SignalModel.IsICObs.deriv_U
#print axioms Borgers.DynamicDesign.SignalModel.IsICObs.U_eq
#print axioms Borgers.DynamicDesign.SignalModel.integrable_ante_iff
#print axioms Borgers.DynamicDesign.SignalModel.hazard_nonneg
#print axioms Borgers.DynamicDesign.SignalModel.aestronglyMeasurable_hazard
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.integrable_val
#print axioms Borgers.DynamicDesign.SignalModel.volume_ac_ante
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.integrable_hazard_slope
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.integrable_virt
#print axioms Borgers.DynamicDesign.SignalModel.law_ae
#print axioms Borgers.DynamicDesign.SignalModel.IsAdmissible.abs_q_law
#print axioms Borgers.DynamicDesign.SignalModel.IsICObs.profit_eq
#print axioms Borgers.DynamicDesign.SignalModel.maxProfit
#print axioms Borgers.DynamicDesign.SignalModel.IsFeasibleObs.profit_le
#print axioms Borgers.DynamicDesign.SignalModel.IsSmooth.integral_slope
#print axioms Borgers.DynamicDesign.SignalModel.implementObs
#print axioms Borgers.DynamicDesign.SignalModel.implementObs_isFeasible
#print axioms Borgers.DynamicDesign.unitLaw
#print axioms Borgers.DynamicDesign.isProbabilityMeasure_unitLaw
#print axioms Borgers.DynamicDesign.integral_unitLaw
#print axioms Borgers.DynamicDesign.ae_unitLaw_mem
#print axioms Borgers.DynamicDesign.ae_unitLaw_mem_Ioo
#print axioms Borgers.DynamicDesign.SeqModel.quant
#print axioms Borgers.DynamicDesign.SeqModel.quant_isLeast
#print axioms Borgers.DynamicDesign.SeqModel.quant_mem
#print axioms Borgers.DynamicDesign.SeqModel.clamp_of_mem
#print axioms Borgers.DynamicDesign.SeqModel.F_quant
#print axioms Borgers.DynamicDesign.SeqModel.quant_F
#print axioms Borgers.DynamicDesign.SeqModel.quant_le_iff
#print axioms Borgers.DynamicDesign.SeqModel.quant_lt_iff
#print axioms Borgers.DynamicDesign.SeqModel.lt_quant_iff
#print axioms Borgers.DynamicDesign.SeqModel.strictMonoOn_quant
#print axioms Borgers.DynamicDesign.SeqModel.measurable_quant
#print axioms Borgers.DynamicDesign.SeqModel.measurable_quant_right
#print axioms Borgers.DynamicDesign.SeqModel.toTypes
#print axioms Borgers.DynamicDesign.SeqModel.measurable_toTypes
#print axioms Borgers.DynamicDesign.SeqModel.map_F
#print axioms Borgers.DynamicDesign.SeqModel.map_quant
#print axioms Borgers.DynamicDesign.SeqModel.integral_quant
#print axioms Borgers.DynamicDesign.SeqModel.ae_quant
#print axioms Borgers.DynamicDesign.SeqModel.ae_post
#print axioms Borgers.DynamicDesign.SeqModel.map_toTypes
#print axioms Borgers.DynamicDesign.SeqModel.ae_toTypes
#print axioms Borgers.DynamicDesign.SeqModel.law_absolutelyContinuous
#print axioms Borgers.DynamicDesign.SeqModel.aestronglyMeasurable_toTypes
#print axioms Borgers.DynamicDesign.claim_11_2_type_from_signal
#print axioms Borgers.DynamicDesign.claim_11_2_signal_uniform
#print axioms Borgers.DynamicDesign.claim_11_2_signal_independent
#print axioms Borgers.DynamicDesign.SeqModel.IsLipDens
#print axioms Borgers.DynamicDesign.SeqModel.IsPrinted.isLipDens
#print axioms Borgers.DynamicDesign.SeqModel.linModel_isLipDens
#print axioms Borgers.DynamicDesign.SeqModel.continuousAt_quant
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.tendsto_quant
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.hasDerivWithinAt_quant
#print axioms Borgers.DynamicDesign.SeqModel.dquant
#print axioms Borgers.DynamicDesign.SeqModel.qslope
#print axioms Borgers.DynamicDesign.SeqModel.ae_hasDerivAt_F
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.ae_hasDerivWithinAt_quant
#print axioms Borgers.DynamicDesign.claim_11_2_quantile_deriv
#print axioms Borgers.DynamicDesign.tendsto_integral_abs_sub
#print axioms Borgers.DynamicDesign.SeqModel.signal
#print axioms Borgers.DynamicDesign.SeqModel.isRule_one
#print axioms Borgers.DynamicDesign.SeqModel.post_absolutelyContinuous
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.quant_mono
#print axioms Borgers.DynamicDesign.SeqModel.integrable_quant
#print axioms Borgers.DynamicDesign.SeqModel.integral_quant_eq
#print axioms Borgers.DynamicDesign.SeqModel.qslope_nonneg
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.aestronglyMeasurable_ratio
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.integral_qslope
#print axioms Borgers.DynamicDesign.SeqModel.signal_isSmooth
#print axioms Borgers.DynamicDesign.SeqModel.signal_virt
#print axioms Borgers.DynamicDesign.SeqModel.integral_law_rect
#print axioms Borgers.DynamicDesign.SeqModel.rect_absolutelyContinuous
#print axioms Borgers.DynamicDesign.SeqModel.integral_toTypes
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.aestronglyMeasurable_virt
#print axioms Borgers.DynamicDesign.SeqModel.IsSmooth.signal_maxProfit
#print axioms Borgers.DynamicDesign.SeqMechanism.toSignal
#print axioms Borgers.DynamicDesign.SeqMechanism.ofSignal
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICSignal
#print axioms Borgers.DynamicDesign.SeqMechanism.IsICPost.integrable_u_quant
#print axioms Borgers.DynamicDesign.claim_11_2_isomorphic
#print axioms Borgers.DynamicDesign.IsAllocRule
#print axioms Borgers.DynamicDesign.IsSignalRule
#print axioms Borgers.DynamicDesign.objective
#print axioms Borgers.DynamicDesign.signalObjective
#print axioms Borgers.DynamicDesign.claim_11_2_equation_11_16
#print axioms Borgers.DynamicDesign.claim_11_2_equation_11_17
#print axioms Borgers.DynamicDesign.SignalModel.IsFeasibleObs.congr
#print axioms Borgers.DynamicDesign.claim_11_2_utility_observable
#print axioms Borgers.DynamicDesign.proposition_11_9
#print axioms Borgers.DynamicDesign.proposition_11_9_deriv
#print axioms Borgers.DynamicDesign.kinkMechanism
#print axioms Borgers.DynamicDesign.proposition_11_9_proof_printed_false
#print axioms Borgers.DynamicDesign.claim_11_2_equation_11_19
#print axioms Borgers.DynamicDesign.claim_11_2_a_fortiori
#print axioms Borgers.DynamicDesign.proposition_11_10
#print axioms Borgers.DynamicDesign.proposition_11_10_types
#print axioms Borgers.DynamicDesign.claim_11_2_same_payoffs
#print axioms Borgers.DynamicDesign.SeqMechanism.averagePay
#print axioms Borgers.DynamicDesign.claim_11_2_reverse
#print axioms Borgers.DynamicDesign.claim_11_2_reverse_false
#print axioms Borgers.DynamicDesign.costOption
#print axioms Borgers.DynamicDesign.claim_11_2_no_private_information
#print axioms Borgers.DynamicDesign.claim_11_2_disclosure
#print axioms Borgers.DynamicDesign.claim_11_2_contract_early
#print axioms Borgers.DynamicDesign.claim_11_2_public_optimum
#print axioms Borgers.DynamicDesign.claim_11_2_private_loss
#print axioms Borgers.DynamicDesign.failRoot
#print axioms Borgers.DynamicDesign.failCdf
#print axioms Borgers.DynamicDesign.failRoot_arg
#print axioms Borgers.DynamicDesign.failRoot_ge
#print axioms Borgers.DynamicDesign.failRoot_sq
#print axioms Borgers.DynamicDesign.failRoot_hasDerivAt_x
#print axioms Borgers.DynamicDesign.failRoot_hasDerivAt_t
#print axioms Borgers.DynamicDesign.failCdf_hasDerivAt_x
#print axioms Borgers.DynamicDesign.failCdf_eq
#print axioms Borgers.DynamicDesign.failCdf_hasDerivAt_t
#print axioms Borgers.DynamicDesign.failCdf_zero
#print axioms Borgers.DynamicDesign.failCdf_one
#print axioms Borgers.DynamicDesign.fail_clamp_mem
#print axioms Borgers.DynamicDesign.failDens
#print axioms Borgers.DynamicDesign.failDens_integral
#print axioms Borgers.DynamicDesign.failAnte
#print axioms Borgers.DynamicDesign.failAnte_cdf
#print axioms Borgers.DynamicDesign.failModel
#print axioms Borgers.DynamicDesign.failModel_x
#print axioms Borgers.DynamicDesign.fail_clamp
#print axioms Borgers.DynamicDesign.failModel_F
#print axioms Borgers.DynamicDesign.failModel_dens
#print axioms Borgers.DynamicDesign.failModel_hasDerivWithinAt
#print axioms Borgers.DynamicDesign.failModel_dF
#print axioms Borgers.DynamicDesign.failModel_isPrinted
#print axioms Borgers.DynamicDesign.failModel_virt
#print axioms Borgers.DynamicDesign.claim_11_2_extension_fails
#print axioms Borgers.DynamicDesign.SeqModel.integrable_law_iff
#print axioms Borgers.DynamicDesign.SeqModel.ae_law_mem
#print axioms Borgers.DynamicDesign.SeqMechanism.IsIC.integrable_pay
#print axioms Borgers.DynamicDesign.SeqMechanism.IsIC.profit_law
#print axioms Borgers.DynamicDesign.measurePreserving_update_pi
#print axioms Borgers.DynamicDesign.integral_update_pi
#print axioms Borgers.DynamicDesign.SeqAuction
#print axioms Borgers.DynamicDesign.SeqAuction.mk
#print axioms Borgers.DynamicDesign.SeqAuction.q
#print axioms Borgers.DynamicDesign.SeqAuction.t
#print axioms Borgers.DynamicDesign.profileLaw
#print axioms Borgers.DynamicDesign.isProbabilityMeasure_profileLaw
#print axioms Borgers.DynamicDesign.profileSet
#print axioms Borgers.DynamicDesign.ae_profileLaw_mem
#print axioms Borgers.DynamicDesign.update_mem_profileSet
#print axioms Borgers.DynamicDesign.integrable_eval_profile
#print axioms Borgers.DynamicDesign.SeqAuction.interim
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.mk
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.alloc
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.meas
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.pay
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.meas_interim
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.pay_interim
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.ic
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.ir
#print axioms Borgers.DynamicDesign.SeqAuction.revenue
#print axioms Borgers.DynamicDesign.SeqAuction.IsOptimal
#print axioms Borgers.DynamicDesign.SeqAuction.virtual
#print axioms Borgers.DynamicDesign.SeqAuction.unit_of_feas
#print axioms Borgers.DynamicDesign.SeqAuction.interim_unit
#print axioms Borgers.DynamicDesign.SeqAuction.claim_11_2_many_one_buyer
#print axioms Borgers.DynamicDesign.SeqAuction.integrable_virtual
#print axioms Borgers.DynamicDesign.SeqAuction.claim_11_2_many_payment
#print axioms Borgers.DynamicDesign.SeqAuction.claim_11_2_many_revenue
#print axioms Borgers.DynamicDesign.SeqAuctionGame
#print axioms Borgers.DynamicDesign.SeqAuctionGame.mk
#print axioms Borgers.DynamicDesign.SeqAuctionGame.win
#print axioms Borgers.DynamicDesign.SeqAuctionGame.pay
#print axioms Borgers.DynamicDesign.SeqAuctionGame.feas
#print axioms Borgers.DynamicDesign.SeqAuctionGame.play
#print axioms Borgers.DynamicDesign.SeqAuctionGame.problem
#print axioms Borgers.DynamicDesign.SeqAuctionGame.IsEquilibrium
#print axioms Borgers.DynamicDesign.SeqAuctionGame.toDirect
#print axioms Borgers.DynamicDesign.SeqAuctionGame.claim_11_2_many_revelation
#print axioms Borgers.DynamicDesign.strictAlloc
#print axioms Borgers.DynamicDesign.topAlloc
#print axioms Borgers.DynamicDesign.topAlloc_winner_unique
#print axioms Borgers.DynamicDesign.topAlloc_cases
#print axioms Borgers.DynamicDesign.topAlloc_optimal
#print axioms Borgers.DynamicDesign.strictAlloc_eq_topAlloc
#print axioms Borgers.DynamicDesign.strictAlloc_feas
#print axioms Borgers.DynamicDesign.pointwiseOpt_unique
#print axioms Borgers.DynamicDesign.IsAuctionRule
#print axioms Borgers.DynamicDesign.IsAuctionRule.mk
#print axioms Borgers.DynamicDesign.IsAuctionRule.feas
#print axioms Borgers.DynamicDesign.IsAuctionRule.meas
#print axioms Borgers.DynamicDesign.IsAuctionRule.mono
#print axioms Borgers.DynamicDesign.topAlloc_isRule
#print axioms Borgers.DynamicDesign.strictAlloc_isRule
#print axioms Borgers.DynamicDesign.Assumption112
#print axioms Borgers.DynamicDesign.maxRevenue
#print axioms Borgers.DynamicDesign.SeqAuction.aemeasurable_virtual
#print axioms Borgers.DynamicDesign.SeqAuction.integrable_rule
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.revenue_le
#print axioms Borgers.DynamicDesign.SeqAuction.ruleQ
#print axioms Borgers.DynamicDesign.SeqAuction.implementRule
#print axioms Borgers.DynamicDesign.SeqAuction.virtual_update
#print axioms Borgers.DynamicDesign.SeqAuction.implementRule_interim
#print axioms Borgers.DynamicDesign.SeqAuction.claim_11_2_many_Q_monotone
#print axioms Borgers.DynamicDesign.SeqAuction.claim_11_2_many_implementable
#print axioms Borgers.DynamicDesign.SeqAuction.HasOptimalPayments
#print axioms Borgers.DynamicDesign.SeqAuction.claim_11_2_many_pinned_down
#print axioms Borgers.DynamicDesign.SeqAuction.claim_11_2_many_optimal_exists
#print axioms Borgers.DynamicDesign.SeqAuction.proposition_11_11_iff
#print axioms Borgers.DynamicDesign.SeqAuction.ae_virt_ne_of_strict
#print axioms Borgers.DynamicDesign.SeqAuction.claim_11_2_many_no_ties
#print axioms Borgers.DynamicDesign.SeqAuction.proposition_11_11
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasible.congr
#print axioms Borgers.DynamicDesign.SeqAuction.ae_ne_profile
#print axioms Borgers.DynamicDesign.claim_11_2_many_instance
#print axioms Borgers.DynamicDesign.proposition_11_11_printed_false
#print axioms Borgers.DynamicDesign.SeqModel.shift
#print axioms Borgers.DynamicDesign.SeqModel.shift_F
#print axioms Borgers.DynamicDesign.SeqModel.shift_dF
#print axioms Borgers.DynamicDesign.SeqModel.shift_virt
#print axioms Borgers.DynamicDesign.SeqModel.shift_mem
#print axioms Borgers.DynamicDesign.SeqModel.shift_isSmooth
#print axioms Borgers.DynamicDesign.SeqModel.shift_isStrictFOSD
#print axioms Borgers.DynamicDesign.SeqModel.shift_isPrinted
#print axioms Borgers.DynamicDesign.SeqModel.shift_isRegular
#print axioms Borgers.DynamicDesign.proposition_11_11_ties_printed_false
#print axioms Borgers.DynamicDesign.claim_11_2_handicap_printed_false
#print axioms Borgers.DynamicDesign.SignalModel.IsICPrivate
#print axioms Borgers.DynamicDesign.SignalModel.IsICPrivate.isICObs
#print axioms Borgers.DynamicDesign.signalLaw
#print axioms Borgers.DynamicDesign.isProbabilityMeasure_law_signal
#print axioms Borgers.DynamicDesign.isProbabilityMeasure_signalLaw
#print axioms Borgers.DynamicDesign.signalSet
#print axioms Borgers.DynamicDesign.ae_signalLaw_mem
#print axioms Borgers.DynamicDesign.SeqAuction.signalVirtual
#print axioms Borgers.DynamicDesign.SeqAuction.signalInterim
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.mk
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.alloc
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.meas
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.pay
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.meas_interim
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.pay_interim
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.interim
#print axioms Borgers.DynamicDesign.SeqAuction.signalRevenue
#print axioms Borgers.DynamicDesign.SeqAuction.signalMaxRevenue
#print axioms Borgers.DynamicDesign.SeqAuction.integrable_signalVirtual
#print axioms Borgers.DynamicDesign.SeqAuction.aemeasurable_signalVirtual
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.payment
#print axioms Borgers.DynamicDesign.SeqAuction.IsFeasibleSignal.revenue_le
#print axioms Borgers.DynamicDesign.rivalBid
#print axioms Borgers.DynamicDesign.rivalBid_nonneg
#print axioms Borgers.DynamicDesign.le_rivalBid
#print axioms Borgers.DynamicDesign.rivalBid_le
#print axioms Borgers.DynamicDesign.rivalBid_update
#print axioms Borgers.DynamicDesign.measurable_rivalBid
#print axioms Borgers.DynamicDesign.topAlloc_mem
#print axioms Borgers.DynamicDesign.claim_11_2_handicap_dominant
#print axioms Borgers.DynamicDesign.HandicapBuyer
#print axioms Borgers.DynamicDesign.HandicapBuyer.mk
#print axioms Borgers.DynamicDesign.HandicapBuyer.ante
#print axioms Borgers.DynamicDesign.HandicapBuyer.noise
#print axioms Borgers.DynamicDesign.HandicapBuyer.prob
#print axioms Borgers.DynamicDesign.HandicapBuyer.bound
#print axioms Borgers.DynamicDesign.HandicapBuyer.noise_bound
#print axioms Borgers.DynamicDesign.HandicapBuyer.loc
#print axioms Borgers.DynamicDesign.HandicapBuyer.dloc
#print axioms Borgers.DynamicDesign.HandicapBuyer.lip
#print axioms Borgers.DynamicDesign.HandicapBuyer.measurable_loc
#print axioms Borgers.DynamicDesign.HandicapBuyer.measurable_dloc
#print axioms Borgers.DynamicDesign.HandicapBuyer.hasDerivAt_loc
#print axioms Borgers.DynamicDesign.HandicapBuyer.dloc_mem
#print axioms Borgers.DynamicDesign.HandicapBuyer.premium
#print axioms Borgers.DynamicDesign.HandicapBuyer.IsRegular
#print axioms Borgers.DynamicDesign.HandicapBuyer.signal
#print axioms Borgers.DynamicDesign.HandicapBuyer.claim_11_2_handicap_virtual
#print axioms Borgers.DynamicDesign.HandicapBuyer.monotoneOn_loc
#print axioms Borgers.DynamicDesign.HandicapBuyer.abs_loc_sub_le
#print axioms Borgers.DynamicDesign.HandicapBuyer.integrable_noise
#print axioms Borgers.DynamicDesign.HandicapBuyer.premium_nonneg
#print axioms Borgers.DynamicDesign.HandicapBuyer.signal_isSmooth
#print axioms Borgers.DynamicDesign.claim_11_2_handicap_location
#print axioms Borgers.DynamicDesign.handicapSignals
#print axioms Borgers.DynamicDesign.handicapBids
#print axioms Borgers.DynamicDesign.handicapLaw
#print axioms Borgers.DynamicDesign.handicapWin
#print axioms Borgers.DynamicDesign.handicapValue
#print axioms Borgers.DynamicDesign.handicapRent
#print axioms Borgers.DynamicDesign.handicapFee
#print axioms Borgers.DynamicDesign.handicapPayoff
#print axioms Borgers.DynamicDesign.isProbabilityMeasure_handicapLaw
#print axioms Borgers.DynamicDesign.handicapSignals_smooth
#print axioms Borgers.DynamicDesign.integrable_rivalBid
#print axioms Borgers.DynamicDesign.aemeasurable_handicapBids
#print axioms Borgers.DynamicDesign.aestronglyMeasurable_win
#print axioms Borgers.DynamicDesign.integrable_margin
#print axioms Borgers.DynamicDesign.integrable_win_mul
#print axioms Borgers.DynamicDesign.integrable_win
#print axioms Borgers.DynamicDesign.handicapWin_mem
#print axioms Borgers.DynamicDesign.handicapWin_mono
#print axioms Borgers.DynamicDesign.handicapValue_ge
#print axioms Borgers.DynamicDesign.abs_handicapValue_sub_le
#print axioms Borgers.DynamicDesign.handicapValue_ftc
#print axioms Borgers.DynamicDesign.intervalIntegrable_rent
#print axioms Borgers.DynamicDesign.handicapValue_sub_fee_le
#print axioms Borgers.DynamicDesign.handicapPayoff_le
#print axioms Borgers.DynamicDesign.claim_11_2_handicap_equilibrium
#print axioms Borgers.DynamicDesign.handicapOutcome
#print axioms Borgers.DynamicDesign.handicapBids_update
#print axioms Borgers.DynamicDesign.handicapOutcome_update
#print axioms Borgers.DynamicDesign.handicapOutcome_payoff
#print axioms Borgers.DynamicDesign.integrable_handicapFee
#print axioms Borgers.DynamicDesign.claim_11_2_handicap_optimal
#print axioms Borgers.DynamicDesign.uniformHandicap
#print axioms Borgers.DynamicDesign.claim_11_2_handicap_instance
#print axioms Borgers.DynamicDesign.RepeatedMechanism
#print axioms Borgers.DynamicDesign.RepeatedMechanism.mk
#print axioms Borgers.DynamicDesign.RepeatedMechanism.q
#print axioms Borgers.DynamicDesign.RepeatedMechanism.t
#print axioms Borgers.DynamicDesign.discountSum
#print axioms Borgers.DynamicDesign.claim_11_3_beta
#print axioms Borgers.DynamicDesign.discountSum_pos
#print axioms Borgers.DynamicDesign.RepeatedMechanism.report
#print axioms Borgers.DynamicDesign.RepeatedMechanism.payoff
#print axioms Borgers.DynamicDesign.RepeatedMechanism.IsIC
#print axioms Borgers.DynamicDesign.RepeatedMechanism.IsIR
#print axioms Borgers.DynamicDesign.RepeatedMechanism.IsFeasible
#print axioms Borgers.DynamicDesign.RepeatedMechanism.revenue
#print axioms Borgers.DynamicDesign.RepeatedMechanism.IsOptimal
#print axioms Borgers.DynamicDesign.RepeatedMechanism.average
#print axioms Borgers.DynamicDesign.RepeatedMechanism.ofPeriods
#print axioms Borgers.DynamicDesign.RepeatedMechanism.report_eq
#print axioms Borgers.DynamicDesign.RepeatedMechanism.revenue_eq
#print axioms Borgers.DynamicDesign.RepeatedMechanism.average_isFeasible_iff
#print axioms Borgers.DynamicDesign.RepeatedMechanism.average_repeat
#print axioms Borgers.DynamicDesign.proposition_11_12_iff
#print axioms Borgers.DynamicDesign.proposition_11_12_repeat
#print axioms Borgers.DynamicDesign.proposition_11_12_general
#print axioms Borgers.DynamicDesign.proposition_11_12
#print axioms Borgers.DynamicDesign.proposition_11_12_all_procedures
#print axioms Borgers.DynamicDesign.claim_11_3_no_response
#print axioms Borgers.DynamicDesign.proposition_11_12_uniform
#print axioms Borgers.DynamicDesign.claim_11_3_lower_after_refusal
#print axioms Borgers.DynamicDesign.claim_11_3_raise_printed_false
#print axioms Borgers.DynamicDesign.claim_11_3_waiting
#print axioms Borgers.DynamicDesign.endnote_11_1
#print axioms Borgers.DynamicDesign.RepeatedAuction
#print axioms Borgers.DynamicDesign.RepeatedAuction.mk
#print axioms Borgers.DynamicDesign.RepeatedAuction.y
#print axioms Borgers.DynamicDesign.RepeatedAuction.t
#print axioms Borgers.DynamicDesign.RepeatedAuction.report
#print axioms Borgers.DynamicDesign.RepeatedAuction.IsFeasible
#print axioms Borgers.DynamicDesign.RepeatedAuction.revenue
#print axioms Borgers.DynamicDesign.RepeatedAuction.IsOptimal
#print axioms Borgers.DynamicDesign.RepeatedAuction.avgY
#print axioms Borgers.DynamicDesign.RepeatedAuction.avgT
#print axioms Borgers.DynamicDesign.RepeatedAuction.integral_avg
#print axioms Borgers.DynamicDesign.RepeatedAuction.avg_isFeasible
#print axioms Borgers.DynamicDesign.RepeatedAuction.revenue_eq
#print axioms Borgers.DynamicDesign.RepeatedAuction.repeat_isFeasible
#print axioms Borgers.DynamicDesign.RepeatedAuction.repeat_revenue
#print axioms Borgers.DynamicDesign.claim_11_3_many_repeat
#print axioms Borgers.DynamicDesign.premiumAlloc
#print axioms Borgers.DynamicDesign.premiumPay
#print axioms Borgers.DynamicDesign.premiumPay_reserve
#print axioms Borgers.DynamicDesign.premium_update
#print axioms Borgers.DynamicDesign.premium_utility
#print axioms Borgers.DynamicDesign.measurable_sub_premium
#print axioms Borgers.DynamicDesign.measurable_premiumAlloc
#print axioms Borgers.DynamicDesign.premiumAlloc_mem
#print axioms Borgers.DynamicDesign.premiumPay_bound
#print axioms Borgers.DynamicDesign.measurable_premiumPay
#print axioms Borgers.DynamicDesign.ae_pi_mem_support
#print axioms Borgers.DynamicDesign.premium_isFeasible
#print axioms Borgers.DynamicDesign.premium_revenue
#print axioms Borgers.DynamicDesign.claim_11_3_many_second_price
#print axioms Borgers.DynamicDesign.claim_11_3_many_uniform
#print axioms Borgers.DynamicDesign.claim_11_3_many_printed_false
#print axioms Borgers.DynamicDesign.problem_11_c_i
#print axioms Borgers.DynamicDesign.problem_11_c_i_instance
#print axioms Borgers.DynamicDesign.TwoScheme
#print axioms Borgers.DynamicDesign.TwoScheme.mk
#print axioms Borgers.DynamicDesign.TwoScheme.qH
#print axioms Borgers.DynamicDesign.TwoScheme.qL
#print axioms Borgers.DynamicDesign.TwoScheme.tH
#print axioms Borgers.DynamicDesign.TwoScheme.tL
#print axioms Borgers.DynamicDesign.stepAt
#print axioms Borgers.DynamicDesign.stepAt_mem
#print axioms Borgers.DynamicDesign.measurable_stepAt
#print axioms Borgers.DynamicDesign.integrable_unit_of_continuous
#print axioms Borgers.DynamicDesign.integral_stepAt
#print axioms Borgers.DynamicDesign.integral_quadratic
#print axioms Borgers.DynamicDesign.integral_quadratic_step
#print axioms Borgers.DynamicDesign.TwoScheme.rentH
#print axioms Borgers.DynamicDesign.TwoScheme.rentL
#print axioms Borgers.DynamicDesign.TwoScheme.IsFeasibleObs
#print axioms Borgers.DynamicDesign.TwoScheme.profit
#print axioms Borgers.DynamicDesign.TwoScheme.IsOptimalObs
#print axioms Borgers.DynamicDesign.TwoScheme.IsFeasiblePriv
#print axioms Borgers.DynamicDesign.TwoScheme.integrable_mul_q
#print axioms Borgers.DynamicDesign.TwoScheme.profit_eq
#print axioms Borgers.DynamicDesign.TwoScheme.surplusH_le
#print axioms Borgers.DynamicDesign.TwoScheme.surplusL_le
#print axioms Borgers.DynamicDesign.stepRent_low
#print axioms Borgers.DynamicDesign.stepRent_high
#print axioms Borgers.DynamicDesign.obsScheme
#print axioms Borgers.DynamicDesign.obsScheme_facts
#print axioms Borgers.DynamicDesign.problem_11_c_ii
#print axioms Borgers.DynamicDesign.problem_11_c_iii
#print axioms Borgers.DynamicDesign.problem_11_c_iv
#print axioms Borgers.DynamicDesign.problem_11_c_best
#print axioms Borgers.DynamicDesign.problem_11_c_v
#print axioms Borgers.DynamicDesign.problem_11_c_vi
#print axioms Borgers.DynamicDesign.exists_mem_Ioo_of_ae
#print axioms Borgers.DynamicDesign.TwoScheme.IsFeasiblePriv.rent_ge
#print axioms Borgers.DynamicDesign.privScheme
#print axioms Borgers.DynamicDesign.privScheme_facts
#print axioms Borgers.DynamicDesign.problem_11_c_vii
#print axioms Borgers.DynamicDesign.problem_11_c_printed_false
#print axioms Borgers.DynamicDesign.sigVal
#print axioms Borgers.DynamicDesign.SignalScheme
#print axioms Borgers.DynamicDesign.SignalScheme.mk
#print axioms Borgers.DynamicDesign.SignalScheme.q
#print axioms Borgers.DynamicDesign.SignalScheme.t
#print axioms Borgers.DynamicDesign.SignalScheme.post
#print axioms Borgers.DynamicDesign.SignalScheme.plan
#print axioms Borgers.DynamicDesign.SignalScheme.rent
#print axioms Borgers.DynamicDesign.SignalScheme.IsIC
#print axioms Borgers.DynamicDesign.SignalScheme.IsFeasible
#print axioms Borgers.DynamicDesign.SignalScheme.profit
#print axioms Borgers.DynamicDesign.SignalScheme.IsOptimal
#print axioms Borgers.DynamicDesign.SignalScheme.IsIC.post_le
#print axioms Borgers.DynamicDesign.SignalScheme.IsIC.rent_true
#print axioms Borgers.DynamicDesign.SignalScheme.profit_eq
#print axioms Borgers.DynamicDesign.problem_11_d_i
#print axioms Borgers.DynamicDesign.fourScheme
#print axioms Borgers.DynamicDesign.fourScheme_facts
#print axioms Borgers.DynamicDesign.problem_11_d_ii
#print axioms Borgers.DynamicDesign.problem_11_d_ii_printed_false
#print axioms Borgers.DynamicDesign.NoSignalScheme
#print axioms Borgers.DynamicDesign.NoSignalScheme.mk
#print axioms Borgers.DynamicDesign.NoSignalScheme.q
#print axioms Borgers.DynamicDesign.NoSignalScheme.t
#print axioms Borgers.DynamicDesign.NoSignalScheme.report
#print axioms Borgers.DynamicDesign.NoSignalScheme.IsFeasible
#print axioms Borgers.DynamicDesign.NoSignalScheme.profit
#print axioms Borgers.DynamicDesign.NoSignalScheme.IsOptimal
#print axioms Borgers.DynamicDesign.threeScheme
#print axioms Borgers.DynamicDesign.problem_11_d_iii_values
#print axioms Borgers.DynamicDesign.problem_11_d_iii
#print axioms Borgers.DynamicDesign.problem_11_d_iv
