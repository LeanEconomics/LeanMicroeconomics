/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.Continuum
import IncentivesRentExtraction.OutputChoice
import IncentivesRentExtraction.TwoTypeProgram
import MWGMechanismDesign.TypeDensity

/-!
# The optimal contract with a continuum of types

Laffont and Martimort, Appendix 2.1, second part (pp. 87-89), (2.136)-(2.149). The type has a
density `f > 0` on `[θ̲, θ̄]` (`TypeDensity`, from `MWGMechanismDesign`), `F` is its distribution
function.

* `ScreenFeasible`, `screenPayoff`: the principal's problem over **all** mechanisms with
  nonnegative outputs, incentive constraints and participation constraints. Nothing about
  differentiability, continuity or integrability is assumed: all integrals exist automatically.
* `equation_2_142`: the payoff of any incentive compatible mechanism as expected virtual surplus.
* `virtualCost`: `θ + F(θ)/f(θ)`; `MonotoneHazard`: `F/f` is nondecreasing.
* `claim_2_continuum_optimal_iff`: the solution of (2.143) with the rents (2.144) is optimal, and a
  feasible mechanism is optimal iff its output agrees with it almost everywhere and the rent of the
  least efficient type is zero. `claim_2_continuum_unique`: then the rents agree at every type, and
  the outputs at every interior continuity point.
* `equation_2_143`, `claim_2_continuum_distortion`, `equation_2_144`, `claim_2_cutoff`,
  `claim_2_cutoff_inada`, `equation_2_145_149`.
* `uniform_continuum`: types uniform on `[1, 2]` and `S(q) = 2√q` give `qSB(θ) = 1/(2θ - 1)²`.
-/

namespace Incentives.RentExtraction

open MeasureTheory

/-- The virtual marginal cost `θ + F(θ)/f(θ)` of (2.143). -/
noncomputable def virtualCost (D : MWG.MechanismDesign.TypeDensity) (θ : ℝ) : ℝ :=
  θ + D.cdf θ / D.dens θ

/-- The monotone hazard rate property (Laffont-Martimort, p. 87): `F/f` is nondecreasing on the type
set. -/
def MonotoneHazard (D : MWG.MechanismDesign.TypeDensity) : Prop :=
  MonotoneOn (fun θ => D.cdf θ / D.dens θ) (Set.Icc D.lo D.hi)

/-- **(2.136)-(2.138)** (Laffont-Martimort, p. 87) in primitive form: nonnegative outputs, all
incentive constraints (2.123), all participation constraints. A mechanism is a pair `(q, t)`. -/
def ScreenFeasible (D : MWG.MechanismDesign.TypeDensity) (m : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ m.1 θ) ∧ TypeIC m.1 m.2 D.lo D.hi ∧
    ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ m.2 θ - θ * m.1 θ

/-- The principal's expected payoff `∫ (S(q(θ)) - t(θ)) f(θ) dθ`. -/
noncomputable def screenPayoff (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity)
    (m : (ℝ → ℝ) × (ℝ → ℝ)) : ℝ := ∫ θ in D.lo..D.hi, (S (m.1 θ) - m.2 θ) * D.dens θ

/-- The second-best output `qSB(θ)`: the maximiser of the virtual surplus
`S(q) - (θ + F(θ)/f(θ)) q` over `q ≥ 0`. -/
noncomputable def sbOutput (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) (θ : ℝ) : ℝ :=
  output S (virtualCost D θ)

/-- The second-best mechanism: `qSB` with the transfers (2.150) that leave no rent to `θ̄`. -/
noncomputable def sbMechanism (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) :
    (ℝ → ℝ) × (ℝ → ℝ) := (sbOutput S D, rentTransfer (sbOutput S D) D.hi 0)

/-- The distribution function is continuous on the type set. -/
theorem cdf_continuousOn (D : MWG.MechanismDesign.TypeDensity) :
    ContinuousOn D.cdf (Set.Icc D.lo D.hi) := by
  have h := intervalIntegral.continuousOn_primitive_interval' D.intervalIntegrable_dens
    Set.left_mem_uIcc
  rwa [Set.uIcc_of_le D.lo_lt_hi.le] at h

/-- `F(θ) > 0` for every type above the most efficient one. -/
theorem cdf_pos (D : MWG.MechanismDesign.TypeDensity) {θ : ℝ} (hlt : D.lo < θ) (hθ : θ ≤ D.hi) :
    0 < D.cdf θ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on D.integrable_dens.intervalIntegrable
    (fun x hx => D.dens_pos x ⟨hx.1.le, hx.2.le.trans hθ⟩) hlt

/-- `F(θ̲) = 0` and `F(θ̄) = 1`. -/
theorem cdf_ends (D : MWG.MechanismDesign.TypeDensity) : D.cdf D.lo = 0 ∧ D.cdf D.hi = 1 :=
  ⟨intervalIntegral.integral_same, D.integral_dens⟩

/-- The virtual cost is at least the cost; it is equal at `θ̲` and strictly larger elsewhere. -/
theorem virtualCost_facts (D : MWG.MechanismDesign.TypeDensity) : virtualCost D D.lo = D.lo ∧
    (∀ θ ∈ Set.Icc D.lo D.hi, θ ≤ virtualCost D θ) ∧
      ∀ θ, D.lo < θ → θ ≤ D.hi → θ < virtualCost D θ := by
  have h : ∀ θ, D.lo < θ → θ ≤ D.hi → θ < virtualCost D θ := fun θ h1 h2 => by
    have := div_pos (cdf_pos D h1 h2) (D.dens_pos θ ⟨h1.le, h2⟩)
    unfold virtualCost; linarith
  have h0 : virtualCost D D.lo = D.lo := by simp [virtualCost, (cdf_ends D).1]
  refine ⟨h0, fun θ hθ => ?_, h⟩
  rcases hθ.1.lt_or_eq with hlt | heq
  · exact (h θ hlt hθ.2).le
  · rw [← heq, h0]

/-- Under the monotone hazard rate property the virtual cost is strictly increasing. -/
theorem MonotoneHazard.virtualCost_strictMono {D : MWG.MechanismDesign.TypeDensity}
    (h : MonotoneHazard D) : StrictMonoOn (virtualCost D) (Set.Icc D.lo D.hi) :=
  fun _ hx _ hy hxy => add_lt_add_of_lt_of_le hxy (h hx hy hxy.le)

/-- A nonincreasing function times the density is integrable. -/
theorem antitone_mul_dens (D : MWG.MechanismDesign.TypeDensity) {g : ℝ → ℝ}
    (hg : AntitoneOn g (Set.Icc D.lo D.hi)) :
    IntervalIntegrable (fun θ => g θ * D.dens θ) volume D.lo D.hi := by
  have hle := D.lo_lt_hi.le
  have hgi : IntervalIntegrable g volume D.lo D.hi := by
    apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hle]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hgi ⊢
  refine Integrable.bdd_mul (c := |g D.lo| + |g D.hi|) D.integrable_dens.integrableOn
    hgi.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun x hx => ?_))
  have hx' := Set.Ioc_subset_Icc_self hx
  have h1 := hg ⟨le_rfl, hle⟩ hx' hx'.1
  have h2 := hg hx' ⟨hle, le_rfl⟩ hx'.2
  rw [Real.norm_eq_abs]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (g D.hi), abs_nonneg (g D.lo)]
  · linarith [le_abs_self (g D.lo), abs_nonneg (g D.hi)]

/-- The integration by parts of p. 87 in Fubini form:
`∫ (∫_θ^θ̄ q) f(θ) dθ = ∫ q(θ) F(θ) dθ`. No continuity is needed. -/
theorem integral_rent_eq (D : MWG.MechanismDesign.TypeDensity) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume D.lo D.hi) :
    ∫ θ in D.lo..D.hi, (∫ s in θ..D.hi, q s) * D.dens θ = ∫ θ in D.lo..D.hi, q θ * D.cdf θ := by
  have hle := D.lo_lt_hi.le
  have hcF : IntervalIntegrable (fun θ => q θ * D.cdf θ) volume D.lo D.hi := by
    have := hq.continuousOn_mul (g := D.cdf) (by rw [Set.uIcc_of_le hle]; exact cdf_continuousOn D)
    simpa only [mul_comm] using this
  have hprim : IntervalIntegrable (fun θ => (∫ s in D.lo..θ, q s) * D.dens θ) volume D.lo D.hi :=
    D.intervalIntegrable_dens.continuousOn_mul
      (intervalIntegral.continuousOn_primitive_interval' hq Set.left_mem_uIcc)
  have h1 := D.integral_integral_eq hq
  have e1 : ∫ θ in D.lo..D.hi, (∫ s in θ..D.hi, q s) * D.dens θ =
      ∫ θ in D.lo..D.hi, ((∫ s in D.lo..D.hi, q s) * D.dens θ -
        (∫ s in D.lo..θ, q s) * D.dens θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hq.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hθ))
      (hq.mono_set (Set.uIcc_subset_uIcc hθ Set.right_mem_uIcc))
    rw [← h2]; ring
  have e2 : ∫ θ in D.lo..D.hi, q θ * (1 - D.cdf θ) =
      ∫ θ in D.lo..D.hi, (q θ - q θ * D.cdf θ) :=
    intervalIntegral.integral_congr fun θ _ => by ring
  rw [e1, intervalIntegral.integral_sub (D.intervalIntegrable_dens.const_mul _) hprim,
    intervalIntegral.integral_const_mul, D.integral_dens, h1, e2,
    intervalIntegral.integral_sub hq hcF]
  ring

/-- The virtual surplus of a nonincreasing nonnegative output schedule is integrable against the
density. -/
theorem virtual_integrable {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    (D : MWG.MechanismDesign.TypeDensity) {q : ℝ → ℝ} (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (h0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ q θ) :
    IntervalIntegrable (fun θ => (S (q θ) - θ * q θ) * D.dens θ) volume D.lo D.hi ∧
      IntervalIntegrable (fun θ => q θ * D.cdf θ) volume D.lo D.hi ∧
      (∀ θ ∈ Set.Icc D.lo D.hi, (S (q θ) - virtualCost D θ * q θ) * D.dens θ =
        (S (q θ) - θ * q θ) * D.dens θ - q θ * D.cdf θ) ∧
      IntervalIntegrable (fun θ => (S (q θ) - virtualCost D θ * q θ) * D.dens θ) volume
        D.lo D.hi := by
  have hle := D.lo_lt_hi.le
  have hSq : AntitoneOn (fun θ => S (q θ)) (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    hS.strictMonoOn.monotoneOn (h0 y hy) (h0 x hx) (hq hx hy hxy)
  have i1 : IntervalIntegrable (fun θ => (S (q θ) - θ * q θ) * D.dens θ) volume D.lo D.hi := by
    refine ((antitone_mul_dens D hSq).sub ((antitone_mul_dens D hq).continuousOn_mul
      (g := fun θ => θ) continuousOn_id)).congr fun θ _ => ?_
    ring
  have i2 : IntervalIntegrable (fun θ => q θ * D.cdf θ) volume D.lo D.hi := by
    have hqi : IntervalIntegrable q volume D.lo D.hi := by
      apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hle]
    have := hqi.continuousOn_mul (g := D.cdf) (by rw [Set.uIcc_of_le hle]; exact cdf_continuousOn D)
    simpa only [mul_comm] using this
  have e : ∀ θ ∈ Set.Icc D.lo D.hi, (S (q θ) - virtualCost D θ * q θ) * D.dens θ =
      (S (q θ) - θ * q θ) * D.dens θ - q θ * D.cdf θ := fun θ hθ => by
    have := (D.dens_pos θ hθ).ne'
    unfold virtualCost; field_simp; ring
  refine ⟨i1, i2, e, (i1.sub i2).congr fun θ hθ => (e θ ?_).symm⟩
  rw [Set.uIoc_of_le hle] at hθ
  exact Set.Ioc_subset_Icc_self hθ

/-- **(2.141), (2.142)** (Laffont-Martimort, p. 87). For every incentive compatible mechanism with
nonnegative outputs the principal's payoff is
`∫ (S(q(θ)) - (θ + F(θ)/f(θ)) q(θ)) f(θ) dθ - U(θ̄)`. -/
theorem equation_2_142 {S S' : ℝ → ℝ} (hS : SurplusFn S S') (D : MWG.MechanismDesign.TypeDensity)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (h0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ m.1 θ)
    (hIC : TypeIC m.1 m.2 D.lo D.hi) :
    screenPayoff S D m = (∫ θ in D.lo..D.hi, (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) -
      (m.2 D.hi - D.hi * m.1 D.hi) := by
  have hle := D.lo_lt_hi.le
  obtain ⟨hq, hU⟩ := typeIC_iff.1 hIC
  obtain ⟨i1, i2, e, -⟩ := virtual_integrable hS D hq h0
  have hqi : IntervalIntegrable m.1 volume D.lo D.hi := by
    apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hle]
  set U0 := m.2 D.hi - D.hi * m.1 D.hi with hU0
  have i3 : IntervalIntegrable (fun θ => (∫ s in θ..D.hi, m.1 s) * D.dens θ) volume D.lo D.hi := by
    refine D.intervalIntegrable_dens.continuousOn_mul ?_
    have := intervalIntegral.continuousOn_primitive_interval' hqi Set.right_mem_uIcc
    refine this.neg.congr fun θ _ => ?_
    exact intervalIntegral.integral_symm _ _
  have e1 : screenPayoff S D m = ∫ θ in D.lo..D.hi, ((S (m.1 θ) - θ * m.1 θ) * D.dens θ -
      (U0 * D.dens θ + (∫ s in θ..D.hi, m.1 s) * D.dens θ)) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hle] at hθ
    have h1 := hU θ hθ
    have h2 : m.2 θ = θ * m.1 θ + (U0 + ∫ s in θ..D.hi, m.1 s) := by linarith
    simp only [h2]; ring
  have e2 : ∫ θ in D.lo..D.hi, (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ =
      ∫ θ in D.lo..D.hi, ((S (m.1 θ) - θ * m.1 θ) * D.dens θ - m.1 θ * D.cdf θ) :=
    intervalIntegral.integral_congr fun θ hθ => e θ (by rwa [Set.uIcc_of_le hle] at hθ)
  rw [e1, e2, intervalIntegral.integral_sub i1 ((D.intervalIntegrable_dens.const_mul U0).add i3),
    intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_add (D.intervalIntegrable_dens.const_mul U0) i3,
    intervalIntegral.integral_const_mul, D.integral_dens, integral_rent_eq D hqi]
  ring

/-- **p. 87** (Laffont-Martimort): under incentive compatibility and nonnegative outputs, all
participation constraints (2.138) reduce to the one of the least efficient type, `U(θ̄) ≥ 0`. -/
theorem equation_2_138 {q t : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi)
    (h0 : ∀ θ ∈ Set.Icc lo hi, 0 ≤ q θ) (hIC : TypeIC q t lo hi) :
    (∀ θ ∈ Set.Icc lo hi, 0 ≤ t θ - θ * q θ) ↔ 0 ≤ t hi - hi * q hi := by
  refine ⟨fun h => h hi ⟨hle, le_rfl⟩, fun h θ hθ => ?_⟩
  rw [(typeIC_iff.1 hIC).2 θ hθ]
  exact add_nonneg h (intervalIntegral.integral_nonneg hθ.2
    fun s hs => h0 s ⟨hθ.1.trans hs.1, hs.2⟩)

/-- `qSB(θ)` maximises the virtual surplus at every type. -/
theorem sbOutput_spec {S S' : ℝ → ℝ} (hS : SurplusFn S S') {D : MWG.MechanismDesign.TypeDensity}
    (hb : ∃ b, 0 < b ∧ S' b < D.lo) {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    OutputMax (fun x => S x - virtualCost D θ * x) (sbOutput S D θ) :=
  hS.output_spec (hb.imp fun _ h =>
    ⟨h.1, h.2.trans_le (hθ.1.trans ((virtualCost_facts D).2.1 θ hθ))⟩)

/-- **p. 87** (Laffont-Martimort). Under the monotone hazard rate property `qSB` is nonincreasing,
and strictly decreasing wherever it is positive: there is no bunching, except on the shut-down
region `qSB = 0`. -/
theorem claim_2_no_bunching {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    AntitoneOn (sbOutput S D) (Set.Icc D.lo D.hi) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi, ∀ θ' ∈ Set.Icc D.lo D.hi, θ < θ' → 0 < sbOutput S D θ →
        sbOutput S D θ' < sbOutput S D θ :=
  ⟨fun _ hx _ hy hxy => hS.output_anti (hM.virtualCost_strictMono.monotoneOn hx hy hxy)
      (sbOutput_spec hS hb hx) (sbOutput_spec hS hb hy),
    fun _ hx _ hy hxy h0 => hS.output_strictAnti (hM.virtualCost_strictMono hx hy hxy)
      (sbOutput_spec hS hb hx) (sbOutput_spec hS hb hy) h0⟩

/-- **Footnote 31** (Laffont-Martimort, p. 87). If the pointwise solution `qSB` is not
nonincreasing, then no transfer schedule makes it incentive compatible, so it is not the solution.
-/
theorem footnote_2_31 {S : ℝ → ℝ} {D : MWG.MechanismDesign.TypeDensity}
    (hM : ¬ AntitoneOn (sbOutput S D) (Set.Icc D.lo D.hi)) (t : ℝ → ℝ) :
    ¬ ScreenFeasible D (sbOutput S D, t) := fun h => hM (equation_2_126 h.2.1).2

/-- The second-best mechanism is feasible under the monotone hazard rate property, and leaves no
rent to the least efficient type. -/
theorem sbMechanism_feasible {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    ScreenFeasible D (sbMechanism S D) ∧
      (sbMechanism S D).2 D.hi - D.hi * (sbMechanism S D).1 D.hi = 0 := by
  have h0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ (sbMechanism S D).1 θ := fun θ hθ =>
    (sbOutput_spec hS hb hθ).1
  have hIC : TypeIC (sbMechanism S D).1 (sbMechanism S D).2 D.lo D.hi :=
    rentTransfer_IC (claim_2_no_bunching hS hb hM).1 0
  have hU : (sbMechanism S D).2 D.hi - D.hi * (sbMechanism S D).1 D.hi = 0 := by
    simp [sbMechanism, rentTransfer]
  exact ⟨⟨h0, hIC, (equation_2_138 D.lo_lt_hi.le h0 hIC).2 hU.ge⟩, hU⟩

/-- **(2.136)-(2.144)** (Laffont-Martimort, pp. 87-88), complete form. Under the monotone hazard
rate property, a mechanism is optimal among **all** mechanisms with nonnegative outputs satisfying
all incentive and participation constraints iff it is one of them, its output equals `qSB(θ)` for
almost every type, and the least efficient type gets no rent. In particular `sbMechanism` is
optimal. -/
theorem claim_2_continuum_optimal_iff {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    IsBest (ScreenFeasible D) (screenPayoff S D) (sbMechanism S D) ∧
    ∀ m, IsBest (ScreenFeasible D) (screenPayoff S D) m ↔ ScreenFeasible D m ∧
      (∀ᵐ θ, θ ∈ Set.Icc D.lo D.hi → m.1 θ = sbOutput S D θ) ∧ m.2 D.hi - D.hi * m.1 D.hi = 0 := by
  have hle := D.lo_lt_hi.le
  obtain ⟨hsF, hsU⟩ := sbMechanism_feasible hS hb hM
  have hanti := (claim_2_no_bunching hS hb hM).1
  have is := (virtual_integrable hS D hanti fun θ hθ => (sbOutput_spec hS hb hθ).1).2.2.2
  have hsV := equation_2_142 hS D hsF.1 hsF.2.1
  rw [hsU, sub_zero] at hsV
  -- the loss from another mechanism
  have key : ∀ m, ScreenFeasible D m → screenPayoff S D (sbMechanism S D) - screenPayoff S D m =
      (∫ θ in D.lo..D.hi, ((S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ -
        (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ)) + (m.2 D.hi - D.hi * m.1 D.hi) ∧
      IntervalIntegrable (fun θ => (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) *
        D.dens θ - (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) volume D.lo D.hi := by
    intro m hm
    have im := (virtual_integrable hS D (equation_2_126 hm.2.1).2 hm.1).2.2.2
    refine ⟨?_, is.sub im⟩
    rw [hsV, equation_2_142 hS D hm.1 hm.2.1, intervalIntegral.integral_sub is im]
    simp only [sbMechanism]; ring
  have hpt : ∀ m, ScreenFeasible D m → ∀ θ ∈ Set.Icc D.lo D.hi,
      0 ≤ (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ -
        (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ := fun m hm θ hθ => by
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 ((sbOutput_spec hS hb hθ).2 _ (hm.1 θ hθ))) (D.dens_nonneg θ)
  have hhi : D.hi ∈ Set.Icc D.lo D.hi := ⟨hle, le_rfl⟩
  have hopt : IsBest (ScreenFeasible D) (screenPayoff S D) (sbMechanism S D) := by
    refine ⟨hsF, fun m hm => ?_⟩
    have h1 := (key m hm).1
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hle (hpt m hm)
    have h3 := hm.2.2 D.hi hhi
    linarith
  refine ⟨hopt, fun m => ⟨fun h => ?_, fun ⟨hm, hae, hU⟩ => ?_⟩⟩
  · have hm := h.1
    obtain ⟨h1, him⟩ := key m hm
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hle (hpt m hm)
    have h3 := hm.2.2 D.hi hhi
    have h4 := h.2 _ hsF
    have h5 : ∫ θ in D.lo..D.hi, ((S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) *
        D.dens θ - (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) = 0 := by linarith
    refine ⟨hm, ?_, by linarith⟩
    rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle ((ae_restrict_iff'
      measurableSet_Ioc).2 (Filter.Eventually.of_forall fun θ hθ =>
        hpt m hm θ (Set.Ioc_subset_Icc_self hθ))) him, Filter.EventuallyEq,
      ae_restrict_iff' measurableSet_Ioc] at h5
    have hne : ∀ᵐ θ : ℝ, θ ≠ D.lo := by
      rw [ae_iff]; simp
    filter_upwards [h5, hne] with θ h6 h7 hθ
    have h8 := h6 ⟨lt_of_le_of_ne hθ.1 (Ne.symm h7), hθ.2⟩
    rw [← sub_mul] at h8
    have h9 := (mul_eq_zero.1 h8).resolve_right (D.dens_pos θ hθ).ne'
    by_contra hc
    exact (sub_pos.2 ((hS.net _).max_strict (sbOutput_spec hS hb hθ) (hm.1 θ hθ) hc)).ne' h9
  · have h1 := (key m hm).1
    rw [hU, add_zero, intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_] at h1
    · rw [intervalIntegral.integral_zero] at h1
      exact ⟨hm, fun m' hm' => (hopt.2 m' hm').trans (sub_eq_zero.1 h1).le⟩
    · filter_upwards [hae] with θ hθ hmem
      rw [Set.uIoc_of_le hle] at hmem
      rw [hθ (Set.Ioc_subset_Icc_self hmem), sub_self]

/-- Uniqueness at every type: in any optimal mechanism every type gets the rent (2.144), and at
every interior type where `qSB` is continuous the output is `qSB(θ)`. -/
theorem claim_2_continuum_unique {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) :
    (∀ θ ∈ Set.Icc D.lo D.hi, m.2 θ - θ * m.1 θ = ∫ s in θ..D.hi, sbOutput S D s) ∧
      ∀ θ ∈ Set.Ioo D.lo D.hi, ContinuousAt (sbOutput S D) θ → m.1 θ = sbOutput S D θ := by
  obtain ⟨hF, hae, hU⟩ := ((claim_2_continuum_optimal_iff hS hb hM).2 m).1 hm
  obtain ⟨hq, hR⟩ := typeIC_iff.1 hF.2.1
  constructor
  · intro θ hθ
    rw [hR θ hθ, hU, zero_add]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with x hx hmem
    rw [Set.uIoc_of_le hθ.2] at hmem
    exact hx ⟨hθ.1.trans hmem.1.le, hmem.2⟩
  · intro θ hθ hc
    have hd : Dense {x | x ∈ Set.Icc D.lo D.hi → m.1 x = sbOutput S D x} :=
      Measure.dense_of_ae hae
    have hθ' := Set.Ioo_subset_Icc_self hθ
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hc ε hε
      obtain ⟨x, hx, hx1, hx2⟩ := hd.exists_between
        (show max D.lo (θ - δ) < θ from max_lt hθ.1 (by linarith))
      have hxI : x ∈ Set.Icc D.lo D.hi := ⟨(le_max_left _ _).trans hx1.le, hx2.le.trans hθ.2.le⟩
      have h2 := h1 (x := x) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [(le_max_right D.lo (θ - δ)).trans_lt hx1])
      rw [Real.dist_eq] at h2
      have h3 := hq hxI hθ' hx2.le
      rw [hx hxI] at h3
      linarith [(abs_lt.1 h2).2]
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hc ε hε
      obtain ⟨x, hx, hx1, hx2⟩ := hd.exists_between
        (show θ < min D.hi (θ + δ) from lt_min hθ.2 (by linarith))
      have hxI : x ∈ Set.Icc D.lo D.hi := ⟨hθ.1.le.trans hx1.le, hx2.le.trans (min_le_left _ _)⟩
      have h2 := h1 (x := x) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx2.trans_le (min_le_right D.hi (θ + δ))])
      rw [Real.dist_eq] at h2
      have h3 := hq hθ' hxI hx1.le
      rw [hx hxI] at h3
      linarith [(abs_lt.1 h2).1]

/-- If the density is continuous on the type set, `qSB` is continuous there. -/
theorem sbOutput_continuousOn {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    (hc : ContinuousOn D.dens (Set.Icc D.lo D.hi)) :
    ContinuousOn (sbOutput S D) (Set.Icc D.lo D.hi) := fun θ hθ => by
  have h1 : ContinuousOn (virtualCost D) (Set.Icc D.lo D.hi) :=
    continuousOn_id.add ((cdf_continuousOn D).div hc fun x hx => (D.dens_pos x hx).ne')
  refine hS.output_tendsto (h1 θ hθ) ?_ (sbOutput_spec hS hb hθ)
  filter_upwards [self_mem_nhdsWithin] with x hx using sbOutput_spec hS hb hx

/-- **(2.143)** (Laffont-Martimort, p. 87). A positive output is the second-best output of type `θ`
iff `S'(q) = θ + F(θ)/f(θ)`; under the Inada condition all second-best outputs are positive. -/
theorem equation_2_143 {S S' : ℝ → ℝ} (hS : SurplusFn S S') {D : MWG.MechanismDesign.TypeDensity}
    (hb : ∃ b, 0 < b ∧ S' b < D.lo) {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    (∀ q, 0 < q → (q = sbOutput S D θ ↔ S' q = θ + D.cdf θ / D.dens θ)) ∧
      (Inada S' → 0 < sbOutput S D θ) := by
  have h := sbOutput_spec hS hb hθ
  refine ⟨fun q hq => ⟨?_, fun hd => (hS.output_eq_of_foc hq hd).symm⟩,
    fun hI => (hS.output_pos_iff h).2 (hI.exists_gt _)⟩
  rintro rfl
  exact (hS.output_iff_foc hq).1 h

/-- **p. 88** (Laffont-Martimort). No distortion for the most efficient type, and a strict downward
distortion for every other type whose first-best output is positive. -/
theorem claim_2_continuum_distortion {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) :
    sbOutput S D D.lo = output S D.lo ∧ ∀ θ, D.lo < θ → θ ≤ D.hi → 0 < output S θ →
      sbOutput S D θ < output S θ := by
  refine ⟨by rw [sbOutput, (virtualCost_facts D).1], fun θ h1 h2 h0 => ?_⟩
  exact hS.output_strictAnti ((virtualCost_facts D).2.2 θ h1 h2)
    (hS.output_spec (hb.imp fun _ h => ⟨h.1, h.2.trans h1⟩)) (sbOutput_spec hS hb ⟨h1.le, h2⟩) h0

/-- **(2.144)** (Laffont-Martimort, p. 88). The rent of type `θ` in the optimal mechanism is
`∫_θ^θ̄ qSB`. It is positive iff some less efficient type produces a positive amount; under the
Inada condition it is positive for every type except `θ̄`. -/
theorem equation_2_144 {S S' : ℝ → ℝ} (hS : SurplusFn S S') {D : MWG.MechanismDesign.TypeDensity}
    (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) {θ : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) :
    (sbMechanism S D).2 θ - θ * (sbMechanism S D).1 θ = ∫ s in θ..D.hi, sbOutput S D s ∧
      (0 < ∫ s in θ..D.hi, sbOutput S D s ↔ ∃ x, θ < x ∧ x ≤ D.hi ∧ 0 < sbOutput S D x) ∧
      (Inada S' → (0 < ∫ s in θ..D.hi, sbOutput S D s ↔ θ < D.hi)) := by
  have hanti := (claim_2_no_bunching hS hb hM).1
  have h2 : 0 < ∫ s in θ..D.hi, sbOutput S D s ↔ ∃ x, θ < x ∧ x ≤ D.hi ∧ 0 < sbOutput S D x := by
    constructor
    · intro h
      by_contra hc
      push Not at hc
      refine h.ne' ?_
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Filter.Eventually.of_forall fun x hx => ?_), intervalIntegral.integral_zero]
      rw [Set.uIoc_of_le hθ.2] at hx
      exact le_antisymm (hc x hx.1 hx.2) (sbOutput_spec hS hb ⟨hθ.1.trans hx.1.le, hx.2⟩).1
    · rintro ⟨x, hx1, hx2, hx⟩
      have hxI : x ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hx1.le, hx2⟩
      have hhi : D.hi ∈ Set.Icc D.lo D.hi := ⟨D.lo_lt_hi.le, le_rfl⟩
      have i1 : IntervalIntegrable (sbOutput S D) volume θ x :=
        (hanti.mono (Set.uIcc_subset_Icc hθ hxI)).intervalIntegrable
      have i2 : IntervalIntegrable (sbOutput S D) volume x D.hi :=
        (hanti.mono (Set.uIcc_subset_Icc hxI hhi)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      refine add_pos_of_pos_of_nonneg (intervalIntegral.intervalIntegral_pos_of_pos_on i1
        (fun y hy => ?_) hx1) (intervalIntegral.integral_nonneg hx2 fun y hy =>
          (sbOutput_spec hS hb ⟨hxI.1.trans hy.1, hy.2⟩).1)
      exact hx.trans_le (hanti ⟨hθ.1.trans hy.1.le, hy.2.le.trans hx2⟩ hxI hy.2.le)
  refine ⟨by simp only [sbMechanism, rentTransfer]; ring, h2, fun hI => ?_⟩
  rw [h2]
  exact ⟨fun ⟨x, h1, h3, _⟩ => h1.trans_le h3, fun h =>
    ⟨D.hi, h, le_rfl, (equation_2_143 hS hb ⟨D.lo_lt_hi.le, le_rfl⟩).2 hI⟩⟩

/-- The virtual surplus `S(qSB) - (θ + F/f) qSB` of type `θ` at the second best is nonnegative, and
it is zero iff `qSB(θ) = 0`. -/
theorem virtual_surplus_zero_iff {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) {θ : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) :
    0 ≤ S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ ∧
      (S (sbOutput S D θ) = (θ + D.cdf θ / D.dens θ) * sbOutput S D θ ↔ sbOutput S D θ = 0) := by
  have h := sbOutput_spec hS hb hθ
  have h0 := h.2 0 le_rfl
  beta_reduce at h0
  rw [hS.zero, mul_zero, sub_zero] at h0
  refine ⟨h0, fun he => ?_, fun he => by rw [he, hS.zero, mul_zero]⟩
  by_contra hne
  have h1 := (hS.net (virtualCost D θ)).max_strict h le_rfl (Ne.symm hne)
  beta_reduce at h1
  rw [hS.zero, mul_zero, sub_zero, he] at h1
  unfold virtualCost at h1
  linarith

/-- The objective of p. 88 for the cut-off type: expected virtual surplus when only the types in
`[θ̲, x]` are served. -/
noncomputable def cutoffValue (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) (x : ℝ) : ℝ :=
  ∫ θ in D.lo..x, (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ

/-- **p. 88** (Laffont-Martimort), shut-down of types, corrected. (i) The types with `qSB = 0` form
an interval `[θ*, θ̄]`. (ii) A cut-off `x` maximises the expected virtual surplus iff `qSB = 0` for
all types above `x`; so serving everybody, `x = θ̄`, is always optimal. (iii) At a type with
`qSB > 0` the virtual surplus is strictly positive, so the "interior" condition
`S(qSB(θ*)) = (θ* + F(θ*)/f(θ*)) qSB(θ*)` holds only where `qSB(θ*) = 0`
(`virtual_surplus_zero_iff`). -/
theorem claim_2_cutoff {S S' : ℝ → ℝ} (hS : SurplusFn S S') {D : MWG.MechanismDesign.TypeDensity}
    (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    (∀ θ ∈ Set.Icc D.lo D.hi, ∀ θ' ∈ Set.Icc D.lo D.hi, θ ≤ θ' → sbOutput S D θ = 0 →
      sbOutput S D θ' = 0) ∧
    ∀ x ∈ Set.Icc D.lo D.hi, (∀ y ∈ Set.Icc D.lo D.hi, cutoffValue S D y ≤ cutoffValue S D x) ↔
      ∀ θ ∈ Set.Icc D.lo D.hi, x < θ → sbOutput S D θ = 0 := by
  have hanti := (claim_2_no_bunching hS hb hM).1
  have hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ sbOutput S D θ := fun θ hθ => (sbOutput_spec hS hb hθ).1
  have hint := (virtual_integrable hS D hanti hq0).2.2.2
  have hsub : ∀ a ∈ Set.Icc D.lo D.hi, ∀ b ∈ Set.Icc D.lo D.hi, IntervalIntegrable
      (fun θ => (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ) volume a b :=
    fun a ha b hb' => hint.mono_set (by
      rw [Set.uIcc_of_le D.lo_lt_hi.le]; exact Set.uIcc_subset_Icc ha hb')
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  have hnn : ∀ θ ∈ Set.Icc D.lo D.hi,
      0 ≤ (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ := fun θ hθ =>
    mul_nonneg (virtual_surplus_zero_iff hS hb hθ).1 (D.dens_nonneg θ)
  have hdiff : ∀ a ∈ Set.Icc D.lo D.hi, ∀ b ∈ Set.Icc D.lo D.hi,
      cutoffValue S D b = cutoffValue S D a + ∫ θ in a..b,
        (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ := fun a ha b hb' =>
    (intervalIntegral.integral_add_adjacent_intervals (hsub _ hlo a ha) (hsub a ha b hb')).symm
  refine ⟨fun θ hθ θ' hθ' hle h0 => le_antisymm (h0 ▸ hanti hθ hθ' hle) (hq0 θ' hθ'),
    fun x hx => ⟨fun h θ hθ hlt => ?_, fun h y hy => ?_⟩⟩
  · by_contra hne
    have hpos := lt_of_le_of_ne (hq0 θ hθ) (Ne.symm hne)
    have h1 := h θ hθ
    rw [hdiff x hx θ hθ] at h1
    have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on (hsub x hx θ hθ) (fun y hy => by
      have hyI : y ∈ Set.Icc D.lo D.hi := ⟨hx.1.trans hy.1.le, hy.2.le.trans hθ.2⟩
      obtain ⟨a1, a2⟩ := virtual_surplus_zero_iff hS hb hyI
      refine mul_pos (lt_of_le_of_ne a1 fun he => ?_) (D.dens_pos y hyI)
      have a3 := a2.1 (sub_eq_zero.1 he.symm)
      have a4 := hanti hyI hθ hy.2.le
      linarith) hlt
    linarith
  · rcases le_total y x with hle | hle
    · rw [hdiff y hy x hx]
      have := intervalIntegral.integral_nonneg (μ := volume) hle
        fun θ hθ => hnn θ ⟨hy.1.trans hθ.1, hθ.2.trans hx.2⟩
      linarith
    · rw [hdiff x hx y hy, intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Filter.Eventually.of_forall fun θ hθ => ?_), intervalIntegral.integral_zero, add_zero]
      rw [Set.uIoc_of_le hle] at hθ
      rw [h θ ⟨hx.1.trans hθ.1.le, hθ.2.trans hy.2⟩ hθ.1, hS.zero, mul_zero, sub_zero, zero_mul]

/-- **p. 88** (Laffont-Martimort): the Inada condition ensures `θ* = θ̄`. The only optimal cut-off
is `θ̄` as soon as `S'` exceeds the virtual cost `θ̄ + 1/f(θ̄)` of the least efficient type
somewhere, which the Inada condition implies. -/
theorem claim_2_cutoff_inada {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    (Inada S' → ∃ a, 0 < a ∧ D.hi + 1 / D.dens D.hi < S' a) ∧
    ((∃ a, 0 < a ∧ D.hi + 1 / D.dens D.hi < S' a) → ∀ x ∈ Set.Icc D.lo D.hi,
      (∀ y ∈ Set.Icc D.lo D.hi, cutoffValue S D y ≤ cutoffValue S D x) ↔ x = D.hi) := by
  have hhi : D.hi ∈ Set.Icc D.lo D.hi := ⟨D.lo_lt_hi.le, le_rfl⟩
  refine ⟨fun hI => hI.exists_gt _, fun ha x hx => ?_⟩
  have hv : virtualCost D D.hi = D.hi + 1 / D.dens D.hi := by rw [virtualCost, (cdf_ends D).2]
  rw [← hv] at ha
  have hpos := (hS.output_pos_iff (sbOutput_spec hS hb hhi)).2 ha
  rw [(claim_2_cutoff hS hb hM).2 x hx]
  constructor
  · intro h
    by_contra hne
    exact hpos.ne' (h D.hi hhi (lt_of_le_of_ne hx.2 hne))
  · rintro rfl θ hθ hlt
    exact absurd hθ.2 (not_le.2 hlt)

/-- **(2.145)-(2.149)** (Laffont-Martimort, pp. 88-89), the derivation by the Pontryagin principle.
The Hamiltonian is `H(q, U, θ) = (S(q) - θ q - U) f(θ) - μ q`. A co-state variable with
`μ' = -∂H/∂U = f` and the transversality condition `μ(θ̲) = 0` is `F`; and an output maximises the
Hamiltonian iff it maximises the virtual surplus, which gives (2.143) again. -/
theorem equation_2_145_149 {S : ℝ → ℝ} {D : MWG.MechanismDesign.TypeDensity} {μ : ℝ → ℝ}
    (hc : ContinuousOn μ (Set.Icc D.lo D.hi))
    (hμ : ∀ θ ∈ Set.Ioo D.lo D.hi, HasDerivAt μ (D.dens θ) θ) (h0 : μ D.lo = 0) :
    ∀ θ ∈ Set.Icc D.lo D.hi, μ θ = D.cdf θ ∧
      (∀ U q : ℝ, HasDerivAt (fun U => (S q - θ * q - U) * D.dens θ - μ θ * q) (-D.dens θ) U) ∧
      ∀ U q : ℝ, OutputMax (fun q => (S q - θ * q - U) * D.dens θ - μ θ * q) q ↔
        OutputMax (fun q => S q - (θ + μ θ / D.dens θ) * q) q := by
  intro θ hθ
  have hd := D.dens_pos θ hθ
  refine ⟨?_, fun U q => ?_, fun U q => and_congr_right fun _ => forall₂_congr fun x _ => ?_⟩
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
      (hc.mono (Set.Icc_subset_Icc le_rfl hθ.2))
      (fun x hx => hμ x ⟨hx.1, hx.2.trans_le hθ.2⟩) D.integrable_dens.intervalIntegrable
    rw [h0, sub_zero] at this
    exact this.symm
  · have h1 := (((hasDerivAt_id U).const_sub (S q - θ * q)).mul_const (D.dens θ)).sub_const
      (μ θ * q)
    simpa using h1
  · have e : ∀ x, (S x - θ * x - U) * D.dens θ - μ θ * x =
        D.dens θ * (S x - (θ + μ θ / D.dens θ) * x) - U * D.dens θ := fun x => by
      field_simp; ring
    simp only [e, sub_le_sub_iff_right, mul_le_mul_iff_right₀ hd]

/-- **A concrete instance of Appendix 2.1**: `S(q) = 2√q` and types uniform on `[1, 2]`. The
monotone hazard rate property holds, `θ + F(θ)/f(θ) = 2θ - 1`, `qSB(θ) = 1/(2θ - 1)²` against the
first best `1/θ²`, and all hypotheses of the appendix are satisfied. -/
theorem uniform_continuum :
    let D := MWG.MechanismDesign.uniformDensity 1 2 one_lt_two
    MonotoneHazard D ∧ (∃ b : ℝ, 0 < b ∧ 1 / √b < D.lo) ∧
      ∀ θ ∈ Set.Icc (1 : ℝ) 2, virtualCost D θ = 2 * θ - 1 ∧
        sbOutput (fun q => 2 * √q) D θ = 1 / (2 * θ - 1) ^ 2 ∧
        output (fun q => 2 * √q) θ = 1 / θ ^ 2 := by
  intro D
  have hdens : ∀ θ ∈ Set.Icc (1 : ℝ) 2, D.dens θ = 1 := fun θ hθ => by
    change (Set.Icc (1 : ℝ) 2).indicator (fun _ => ((2 : ℝ) - 1)⁻¹) θ = 1
    rw [Set.indicator_of_mem hθ]; norm_num
  have hcdf : ∀ θ ∈ Set.Icc (1 : ℝ) 2, D.cdf θ = θ - 1 := fun θ hθ => by
    change ∫ s in (1 : ℝ)..θ, D.dens s = θ - 1
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le hθ.1] at hs; exact hdens s ⟨hs.1, hs.2.trans hθ.2⟩]
    simp
  refine ⟨fun x hx y hy hxy => ?_, ⟨4, by norm_num, ?_⟩, fun θ hθ => ?_⟩
  · have hx' : x ∈ Set.Icc (1 : ℝ) 2 := hx
    have hy' : y ∈ Set.Icc (1 : ℝ) 2 := hy
    simp only [hdens x hx', hdens y hy', hcdf x hx', hcdf y hy']
    linarith
  · change 1 / √(4 : ℝ) < 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · have hv : virtualCost D θ = 2 * θ - 1 := by
      rw [virtualCost, hdens θ hθ, hcdf θ hθ]; ring
    have h1 : 0 < 2 * θ - 1 := by linarith [hθ.1]
    have h2 : 0 < θ := by linarith [hθ.1]
    refine ⟨hv, ?_, ?_⟩
    · rw [sbOutput, hv]
      exact sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output h1).1 (sqrtSurplus_output h1).2
    · exact sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output h2).1 (sqrtSurplus_output h2).2

end Incentives.RentExtraction
