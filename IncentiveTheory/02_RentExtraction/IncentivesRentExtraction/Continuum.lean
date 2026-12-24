/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGMechanismDesign.LinearBIC
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Incentive compatibility with a continuum of types

Laffont and Martimort, Appendix 2.1, first part (pp. 85-86), (2.123)-(2.135). The agent of type
`θ ∈ [lo, hi]` has the utility `t - θ q`. A direct mechanism is a pair of functions `q`, `t`.

* `TypeIC q t lo hi`: (2.123) = (2.132), all incentive constraints.
* `typeIC_iff`: a mechanism is incentive compatible iff `q` is nonincreasing and
  `U(θ) = U(hi) + ∫_θ^hi q`. No differentiability is assumed; this is the envelope theorem of
  `MWGMechanismDesign` (Proposition 23.D.2 there) with the benefit `-q`.
* `equation_2_126`, `claim_2_ae_differentiable`, `claim_2_same_points`: monotonicity, a.e.
  differentiability, and `t` is differentiable where `q` is.
* `equation_2_128_131`: for differentiable mechanisms the local constraints (2.128), (2.131) are
  equivalent to all incentive constraints; `equation_2_130`: the second-order condition.
* `equation_2_134`, `equation_2_135`: the integral form, and `U' = -q` where `q` is continuous.
-/

namespace Incentives.RentExtraction

/-- **(2.123), (2.132)** (Laffont-Martimort, pp. 85-86). Truth telling is optimal for every type:
`t(θ) - θ q(θ) ≥ t(θ') - θ q(θ')` for all `θ`, `θ'` in `[lo, hi]`. -/
def TypeIC (q t : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc lo hi, ∀ θ' ∈ Set.Icc lo hi, t θ' - θ * q θ' ≤ t θ - θ * q θ

/-- `TypeIC` is the linear incentive constraint of `MWGMechanismDesign` with the benefit `-q`. -/
theorem typeIC_iff_linearIC {q t : ℝ → ℝ} {lo hi : ℝ} :
    TypeIC q t lo hi ↔ MWG.MechanismDesign.LinearIC (fun θ => -q θ) t lo hi := by
  refine forall₂_congr fun θ _ => forall₂_congr fun θ' _ => ?_
  constructor <;> intro h <;> linarith

/-- **(2.126)** (Laffont-Martimort, p. 85). Adding (2.124) and (2.125): incentive compatibility
requires `(θ - θ')(q(θ') - q(θ)) ≥ 0`, so output is nonincreasing in the type. -/
theorem equation_2_126 {q t : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi) :
    (∀ θ ∈ Set.Icc lo hi, ∀ θ' ∈ Set.Icc lo hi, 0 ≤ (θ - θ') * (q θ' - q θ)) ∧
      AntitoneOn q (Set.Icc lo hi) := by
  have h1 : ∀ θ ∈ Set.Icc lo hi, ∀ θ' ∈ Set.Icc lo hi, 0 ≤ (θ - θ') * (q θ' - q θ) :=
    fun θ hθ θ' hθ' => by linarith [h θ hθ θ' hθ', h θ' hθ' θ hθ]
  refine ⟨h1, fun x hx y hy hxy => ?_⟩
  rcases hxy.lt_or_eq with hlt | rfl
  · by_contra hc
    nlinarith [h1 y hy x hx, mul_pos (sub_pos.2 hlt) (sub_pos.2 (not_le.1 hc))]
  · exact le_rfl

/-- **(2.139)-(2.140)** (Laffont-Martimort, p. 87) together with (2.126): the complete
characterisation of incentive compatible mechanisms, without any differentiability. A mechanism is
incentive compatible iff `q` is nonincreasing and `U(θ) = U(hi) + ∫_θ^hi q(τ) dτ`, where
`U(θ) = t(θ) - θ q(θ)`. -/
theorem typeIC_iff {q t : ℝ → ℝ} {lo hi : ℝ} : TypeIC q t lo hi ↔
    AntitoneOn q (Set.Icc lo hi) ∧
      ∀ θ ∈ Set.Icc lo hi, t θ - θ * q θ = t hi - hi * q hi + ∫ s in θ..hi, q s := by
  rw [typeIC_iff_linearIC, MWG.MechanismDesign.linearIC_iff]
  have hmono : MonotoneOn (fun θ => -q θ) (Set.Icc lo hi) ↔ AntitoneOn q (Set.Icc lo hi) :=
    ⟨fun h x hx y hy hxy => neg_le_neg_iff.1 (h hx hy hxy),
      fun h x hx y hy hxy => neg_le_neg_iff.2 (h hx hy hxy)⟩
  rw [hmono]
  refine and_congr_right fun ha => ?_
  have hint : ∀ θ ∈ Set.Icc lo hi, IntervalIntegrable q MeasureTheory.volume lo θ ∧
      IntervalIntegrable q MeasureTheory.volume θ hi := fun θ hθ => by
    constructor <;> apply AntitoneOn.intervalIntegrable
    · rw [Set.uIcc_of_le hθ.1]; exact ha.mono (Set.Icc_subset_Icc le_rfl hθ.2)
    · rw [Set.uIcc_of_le hθ.2]; exact ha.mono (Set.Icc_subset_Icc hθ.1 le_rfl)
  constructor
  · intro h θ hθ
    have hle := hθ.1.trans hθ.2
    have h1 := h θ hθ
    have h2 := h hi ⟨hle, le_rfl⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hint θ hθ).1 (hint θ hθ).2
    rw [intervalIntegral.integral_neg] at h1 h2
    linarith
  · intro h θ hθ
    have hle := hθ.1.trans hθ.2
    have h1 := h θ hθ
    have h2 := h lo ⟨le_rfl, hle⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hint θ hθ).1 (hint θ hθ).2
    rw [intervalIntegral.integral_neg]
    linarith

/-- The transfer that implements a nonincreasing output schedule `q` and leaves the rent `U0` to the
least efficient type. -/
noncomputable def rentTransfer (q : ℝ → ℝ) (hi U0 θ : ℝ) : ℝ := θ * q θ + (U0 + ∫ s in θ..hi, q s)

/-- Every nonincreasing output schedule is implementable, and `rentTransfer` implements it. -/
theorem rentTransfer_IC {q : ℝ → ℝ} {lo hi : ℝ} (hq : AntitoneOn q (Set.Icc lo hi)) (U0 : ℝ) :
    TypeIC q (rentTransfer q hi U0) lo hi := by
  refine typeIC_iff.2 ⟨hq, fun θ _ => ?_⟩
  simp only [rentTransfer, intervalIntegral.integral_same]
  ring

/-- **(2.133)-(2.134)** (Laffont-Martimort, p. 86). In an incentive compatible mechanism
`t(θ) - θ q(θ) = t(θ') - θ q(θ') + ((θ - θ') q(θ') - ∫_θ'^θ q)`, and the last term is nonnegative
because `q` is nonincreasing. -/
theorem equation_2_134 {q t : ℝ → ℝ} {lo hi θ θ' : ℝ} (h : TypeIC q t lo hi)
    (hθ : θ ∈ Set.Icc lo hi) (hθ' : θ' ∈ Set.Icc lo hi) :
    t θ - θ * q θ = t θ' - θ * q θ' + ((θ - θ') * q θ' - ∫ s in θ'..θ, q s) ∧
      0 ≤ (θ - θ') * q θ' - ∫ s in θ'..θ, q s := by
  obtain ⟨ha, hU⟩ := typeIC_iff.1 h
  have hint : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi,
      IntervalIntegrable q MeasureTheory.volume a b := fun a ha' b hb' =>
    (ha.mono (Set.uIcc_subset_Icc ha' hb')).intervalIntegrable
  have hhi : hi ∈ Set.Icc lo hi := ⟨hθ.1.trans hθ.2, le_rfl⟩
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hint θ' hθ' θ hθ) (hint θ hθ hi hhi)
  have e : t θ - θ * q θ = t θ' - θ * q θ' + ((θ - θ') * q θ' - ∫ s in θ'..θ, q s) := by
    linarith [hU θ hθ, hU θ' hθ']
  exact ⟨e, by linarith [h θ hθ θ' hθ']⟩

/-- **p. 85** (Laffont-Martimort): since `q` is monotone, `q` is differentiable almost
everywhere. -/
theorem claim_2_ae_differentiable {q t : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi) :
    ∀ᵐ θ, θ ∈ Set.Icc lo hi → DifferentiableWithinAt ℝ q (Set.Icc lo hi) θ := by
  have hm : MonotoneOn (fun θ => -q θ) (Set.Icc lo hi) :=
    fun x hx y hy hxy => neg_le_neg_iff.2 ((equation_2_126 h).2 hx hy hxy)
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with θ hθ hmem
  have := (hθ hmem).neg
  simpa using this

/-- **(2.135), footnote 29** (Laffont-Martimort, p. 86). The rent satisfies `U'(θ) = -q(θ)` at every
type where `q` is continuous (within `[lo, hi]`). -/
theorem equation_2_135 {q t : ℝ → ℝ} {lo hi θ : ℝ} (h : TypeIC q t lo hi)
    (hθ : θ ∈ Set.Icc lo hi) (hc : ContinuousWithinAt q (Set.Icc lo hi) θ) :
    HasDerivWithinAt (fun x => t x - x * q x) (-q θ) (Set.Icc lo hi) θ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  have h1 := Metric.continuousWithinAt_iff.1 hc c hc0
  obtain ⟨δ, hδ, h1⟩ := h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ hδ)]
    with x hx hxb
  have h2 := h1 hx hxb
  rw [Real.dist_eq] at h2
  have a1 := h θ hθ x hx
  have a2 := h x hx θ hθ
  have e1 : 0 ≤ t x - x * q x - (t θ - θ * q θ) - (x - θ) • -q θ := by
    rw [smul_eq_mul]; linarith
  have e2 : t x - x * q x - (t θ - θ * q θ) - (x - θ) • -q θ ≤ (x - θ) * (q θ - q x) := by
    rw [smul_eq_mul]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg e1]
  calc _ ≤ |(x - θ) * (q θ - q x)| := e2.trans (le_abs_self _)
    _ = |q x - q θ| * |x - θ| := by rw [abs_mul, abs_sub_comm (q θ), mul_comm]
    _ ≤ c * |x - θ| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)

/-- **p. 85** (Laffont-Martimort): "`t` is also differentiable with the same points of
non-differentiability". At every type `θ ≠ 0` (types are positive in the book) the transfer is
differentiable iff the output is. -/
theorem claim_2_same_points {q t : ℝ → ℝ} {lo hi θ : ℝ} (h : TypeIC q t lo hi)
    (hθ : θ ∈ Set.Icc lo hi) (h0 : θ ≠ 0) :
    DifferentiableWithinAt ℝ t (Set.Icc lo hi) θ ↔
      DifferentiableWithinAt ℝ q (Set.Icc lo hi) θ := by
  constructor
  · intro ht
    -- continuity of `t` forces continuity of `q`
    have hcq : ContinuousWithinAt q (Set.Icc lo hi) θ := by
      have hlim : Filter.Tendsto
          (fun x => (|t x - t θ| + |x - θ| * (|q lo| + |q hi| + |q θ|)) / |θ|)
          (nhdsWithin θ (Set.Icc lo hi)) (nhds 0) := by
        have c1 : ContinuousWithinAt
            (fun x => (|t x - t θ| + |x - θ| * (|q lo| + |q hi| + |q θ|)) / |θ|)
            (Set.Icc lo hi) θ :=
          (((ht.continuousWithinAt.sub continuousWithinAt_const).abs).add
            (((continuousWithinAt_id.sub continuousWithinAt_const).abs).mul
              continuousWithinAt_const)).div_const _
        have := c1.tendsto
        simpa using this
      rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with x hx
      have a1 := h θ hθ x hx
      have a2 := h x hx θ hθ
      have hle := hθ.1.trans hθ.2
      have ha := (equation_2_126 h).2
      have b1 := ha ⟨le_rfl, hle⟩ hx hx.1
      have b2 := ha hx ⟨hle, le_rfl⟩ hx.2
      have b3 : |q x - q θ| ≤ |q lo| + |q hi| + |q θ| := by
        refine (abs_sub _ _).trans (add_le_add_left (abs_le.2 ⟨?_, ?_⟩) _)
        · linarith [neg_abs_le (q hi), abs_nonneg (q lo)]
        · linarith [le_abs_self (q lo), abs_nonneg (q hi)]
      rw [Real.dist_eq, le_div_iff₀ (abs_pos.2 h0), ← abs_mul]
      have b4 := mul_le_mul_of_nonneg_left b3 (abs_nonneg (x - θ))
      rw [← abs_mul] at b4
      have b5 := abs_le.1 b4
      have b6 := neg_abs_le (t x - t θ)
      have b7 := le_abs_self (t x - t θ)
      refine abs_le.2 ⟨by linarith, by linarith⟩
    have hU := (equation_2_135 h hθ hcq).differentiableWithinAt
    have h3 : DifferentiableWithinAt ℝ (fun x => (t x - (t x - x * q x)) / x) (Set.Icc lo hi) θ :=
      (ht.sub hU).div differentiableWithinAt_id h0
    refine h3.congr_of_eventuallyEq ?_ (by field_simp; ring)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with x hx
    have hx0 : x ≠ 0 := hx
    field_simp; ring
  · intro hq
    have hU := (equation_2_135 h hθ hq.continuousWithinAt).differentiableWithinAt
    exact (hU.add (differentiableWithinAt_id.mul hq)).congr (fun x _ => by simp)
      (by simp)

/-- **(2.127)-(2.134)** (Laffont-Martimort, pp. 85-86). For schedules differentiable on `[lo, hi]`
the global incentive constraints (2.132) hold iff the two local constraints hold: the first-order
condition (2.128) `t'(θ) = θ q'(θ)` and the monotonicity condition (2.131) `q'(θ) ≤ 0`. -/
theorem equation_2_128_131 {q t q' t' : ℝ → ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (hq : ∀ θ ∈ Set.Icc lo hi, HasDerivWithinAt q (q' θ) (Set.Icc lo hi) θ)
    (ht : ∀ θ ∈ Set.Icc lo hi, HasDerivWithinAt t (t' θ) (Set.Icc lo hi) θ) :
    TypeIC q t lo hi ↔ ∀ θ ∈ Set.Icc lo hi, t' θ - θ * q' θ = 0 ∧ -q' θ ≥ 0 := by
  constructor
  · intro h θ hθ
    have hu := uniqueDiffOn_Icc hlt θ hθ
    have h1 := equation_2_135 h hθ (hq θ hθ).continuousWithinAt
    have h2 := (ht θ hθ).sub ((hasDerivWithinAt_id θ _).mul (hq θ hθ))
    have h3 := hu.eq_deriv _ h2 h1
    simp only [id] at h3
    have h4 := (hq θ hθ).derivWithin hu
    have h5 := (equation_2_126 h).2.derivWithin_nonpos (x := θ)
    rw [h4] at h5
    exact ⟨by linarith, by linarith⟩
  · intro h θ hθ θ' hθ'
    have hd : ∀ x ∈ Set.Icc lo hi, HasDerivWithinAt (fun x => t x - θ * q x) ((x - θ) * q' x)
        (Set.Icc lo hi) x := fun x hx => by
      have e : t' x - θ * q' x = (x - θ) * q' x := by linarith [(h x hx).1]
      rw [← e]; exact (ht x hx).sub ((hq x hx).const_mul θ)
    have key : ∀ a b, a ∈ Set.Icc lo hi → b ∈ Set.Icc lo hi →
        ContinuousOn (fun x => t x - θ * q x) (Set.Icc a b) ∧ ∀ x ∈ interior (Set.Icc a b),
          HasDerivWithinAt (fun x => t x - θ * q x) ((x - θ) * q' x) (interior (Set.Icc a b)) x :=
      fun a b ha hb => by
        have hs : Set.Icc a b ⊆ Set.Icc lo hi := Set.Icc_subset_Icc ha.1 hb.2
        exact ⟨fun x hx => ((hd x (hs hx)).continuousWithinAt).mono hs,
          fun x hx => (hd x (hs (interior_subset hx))).mono (interior_subset.trans hs)⟩
    rcases le_total θ' θ with hle | hle
    · obtain ⟨c1, c2⟩ := key θ' θ hθ' hθ
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ' θ) c1 c2 (fun x hx => ?_)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hx' := interior_subset hx
      have := (h x ⟨hθ'.1.trans hx'.1, hx'.2.trans hθ.2⟩).2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx'.2]) (by linarith)
    · obtain ⟨c1, c2⟩ := key θ θ' hθ hθ'
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc θ θ') c1 c2 (fun x hx => ?_)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hx' := interior_subset hx
      have := (h x ⟨hθ.1.trans hx'.1, hx'.2.trans hθ'.2⟩).2
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx'.1]) (by linarith)

/-- **(2.129)-(2.131)** (Laffont-Martimort, p. 86). Where (2.128) holds and `q`, `t` are twice
differentiable, `t''(θ) - θ q''(θ) = q'(θ)`; so the local second-order condition (2.130) is
`-q'(θ) ≥ 0`. -/
theorem equation_2_130 {q' t' : ℝ → ℝ} {q'' t'' lo hi θ : ℝ} (hlt : lo < hi)
    (hθ : θ ∈ Set.Icc lo hi) (hfoc : ∀ x ∈ Set.Icc lo hi, t' x - x * q' x = 0)
    (hq : HasDerivWithinAt q' q'' (Set.Icc lo hi) θ)
    (ht : HasDerivWithinAt t' t'' (Set.Icc lo hi) θ) :
    t'' - θ * q'' = q' θ ∧ (t'' - θ * q'' ≤ 0 ↔ -q' θ ≥ 0) := by
  have h1 := (hasDerivWithinAt_id θ (Set.Icc lo hi)).mul hq
  have h2 : HasDerivWithinAt t' (1 * q' θ + id θ * q'') (Set.Icc lo hi) θ :=
    h1.congr (fun x hx => by simp only [Pi.mul_apply, id]; linarith [hfoc x hx])
      (by simp only [Pi.mul_apply, id]; linarith [hfoc θ hθ])
  have h3 := (uniqueDiffOn_Icc hlt θ hθ).eq_deriv _ ht h2
  simp only [id] at h3
  have e : t'' - θ * q'' = q' θ := by rw [h3]; ring
  exact ⟨e, by rw [e]; constructor <;> intro h <;> linarith⟩

/-- When output is strictly decreasing, every incentive constraint is strict. -/
theorem typeIC_strict {q t : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi)
    (hq : StrictAntiOn q (Set.Icc lo hi)) {θ θ' : ℝ} (hθ : θ ∈ Set.Icc lo hi)
    (hθ' : θ' ∈ Set.Icc lo hi) (hne : θ' ≠ θ) : t θ' - θ * q θ' < t θ - θ * q θ := by
  have hm : (θ + θ') / 2 ∈ Set.Icc lo hi :=
    ⟨by linarith [hθ.1, hθ'.1], by linarith [hθ.2, hθ'.2]⟩
  have h1 := h θ hθ _ hm
  have h2 := h _ hm θ' hθ'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h3 := hq hθ' hm (by linarith)
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h3)]
  · have h3 := hq hm hθ' (by linarith)
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h3)]

end Incentives.RentExtraction
