/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.NonlinearReduction

/-!
# Optimal nonlinear pricing

Börgers, Section 2.3, pp. 18-24: the model with types in `[lo, hi]`, Assumption 2.1,
Proposition 2.6, the absence of distortion at the top and the downward distortion below it.

`NonlinearPrintedModel` has the assumptions exactly as printed. `NonlinearModel` is weaker (the
slope of `ν` at zero may be infinite, as in Example 2.1) and the results are proved for it.
Expected profits of incentive-compatible mechanisms always exist on `[lo, hi]`, so the optimum is
over all incentive-compatible and individually rational direct mechanisms, without conditions of
measurability, integrability or boundedness.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The nonlinear pricing model with types in `[lo, hi]`. The last two fields say that the largest
type's marginal willingness to pay is above the marginal cost `c` at some positive quantity and
below it at another one. -/
structure NonlinearModel (ν f : ℝ → ℝ) (c lo hi : ℝ) : Prop where
  cost_pos : 0 < c
  lo_lt_hi : lo < hi
  utility : NonlinearUtility ν
  density : NonlinearDensity f (Set.Icc lo hi) lo
  top_trades : ∃ x, 0 < x ∧ c < hi * deriv ν x
  top_finite : ∃ x, 0 < x ∧ hi * deriv ν x < c

/-- The assumptions of Section 2.3 as printed on pp. 18-19, with `ν₁ = ν'`, `ν₂ = ν''`:
`hi ν'(0) > c`, and `hi ν'(q)` has a limit below `c` as `q → ∞`. -/
structure NonlinearPrintedModel (ν ν₁ ν₂ f : ℝ → ℝ) (c lo hi : ℝ) : Prop where
  cost_pos : 0 < c
  lo_lt_hi : lo < hi
  utility : NonlinearSmoothUtility ν ν₁ ν₂
  density : NonlinearDensity f (Set.Icc lo hi) lo
  top_trades : c < hi * ν₁ 0
  top_finite : ∃ L, Filter.Tendsto (fun q => hi * ν₁ q) Filter.atTop (nhds L) ∧ L < c

/-- The printed assumptions imply the weaker ones. -/
theorem NonlinearPrintedModel.toModel {ν ν₁ ν₂ f : ℝ → ℝ} {c lo hi : ℝ}
    (h : NonlinearPrintedModel ν ν₁ ν₂ f c lo hi) : NonlinearModel ν f c lo hi := by
  refine ⟨h.cost_pos, h.lo_lt_hi, h.utility.toUtility, h.density, ?_, ?_⟩
  · have ht : Filter.Tendsto ν₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν₁ 0)) :=
      (h.utility.continuousOn₁ 0 (Set.mem_Ici.2 le_rfl)).mono Set.Ioi_subset_Ici_self
    obtain ⟨x, hx, hx0⟩ := (((ht.const_mul hi).eventually (lt_mem_nhds h.top_trades)).and
      self_mem_nhdsWithin).exists
    exact ⟨x, hx0, by rwa [(h.utility.hasDerivAt hx0).deriv]⟩
  · obtain ⟨L, hL, hLc⟩ := h.top_finite
    obtain ⟨x, hx, hx0⟩ := ((hL.eventually (gt_mem_nhds hLc)).and
      (Filter.eventually_gt_atTop 0)).exists
    exact ⟨x, hx0, by rwa [(h.utility.hasDerivAt hx0).deriv]⟩

/-- On `[lo, hi]` the distribution function is `F(θ) = ∫_{lo}^{θ} f`. -/
theorem nonlinearCDF_Icc (f : ℝ → ℝ) {lo hi θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    nonlinearCDF f (Set.Icc lo hi) θ = ∫ x in lo..θ, f x := by
  have h := nonlinear_integral_Iic (nonlinearTypeSet_Icc (hθ.1.trans hθ.2)) f hθ
  rwa [Measure.restrict_restrict measurableSet_Iic] at h

/-- The virtual value on `[lo, hi]` in the notation of the book. -/
theorem nonlinearVirtual_Icc (f : ℝ → ℝ) {lo hi θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    nonlinearVirtual f (Set.Icc lo hi) θ = θ - (1 - ∫ x in lo..θ, f x) / f θ := by
  rw [nonlinearVirtual, nonlinearCDF_Icc f hθ]

/-- **Assumption 2.1** (Börgers, p. 23), "regularity": the virtual value `θ - (1 - F(θ)) / f(θ)`
is (weakly) increasing on `[lo, hi]`. -/
def NonlinearRegular (f : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  MonotoneOn (fun θ => θ - (1 - ∫ x in lo..θ, f x) / f θ) (Set.Icc lo hi)

/-- Regularity in terms of `nonlinearVirtual`. -/
theorem nonlinearRegular_iff (f : ℝ → ℝ) (lo hi : ℝ) :
    NonlinearRegular f lo hi ↔
      MonotoneOn (nonlinearVirtual f (Set.Icc lo hi)) (Set.Icc lo hi) := by
  constructor <;> intro h x hx y hy hxy
  · rw [nonlinearVirtual_Icc f hx, nonlinearVirtual_Icc f hy]
    exact h hx hy hxy
  · have := h hx hy hxy
    rwa [nonlinearVirtual_Icc f hx, nonlinearVirtual_Icc f hy] at this

/-- The highest type has `F(hi) = 1`. -/
theorem nonlinearCDF_top {f : ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hf : NonlinearDensity f (Set.Icc lo hi) lo) : ∫ x in lo..hi, f x = 1 := by
  rw [intervalIntegral.integral_of_le hlh, ← integral_Icc_eq_integral_Ioc, hf.mass]

/-- Every type below the highest has `F(θ) < 1`. -/
theorem nonlinearCDF_lt_one {f : ℝ → ℝ} {lo hi θ : ℝ} (hf : NonlinearDensity f (Set.Icc lo hi) lo)
    (hθ : θ ∈ Set.Icc lo hi) (hlt : θ < hi) : ∫ x in lo..θ, f x < 1 := by
  have hi1 : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, IntervalIntegrable f volume a b :=
    fun a ha b hb => (hf.integrable.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hlo : lo ∈ Set.Icc lo hi := ⟨le_rfl, hθ.1.trans hθ.2⟩
  have hhi : hi ∈ Set.Icc lo hi := ⟨hθ.1.trans hθ.2, le_rfl⟩
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi1 lo hlo θ hθ) (hi1 θ hθ hi hhi)
  rw [nonlinearCDF_top hlo.2 hf] at h1
  have h2 : 0 < ∫ x in θ..hi, f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi1 θ hθ hi hhi)
      (fun x hx => hf.pos x ⟨hθ.1.trans hx.1.le, hx.2.le⟩) hlt
  linarith

/-- (Börgers, p. 23.) A sufficient condition for regularity is an increasing hazard rate
`f(θ) / (1 - F(θ))`. At the highest type the rate is infinite, so the condition is on `[lo, hi)`. -/
theorem claim_2_3_hazard_rate {f : ℝ → ℝ} {lo hi : ℝ} (hf : NonlinearDensity f (Set.Icc lo hi) lo)
    (h : MonotoneOn (fun θ => f θ / (1 - ∫ x in lo..θ, f x)) (Set.Ico lo hi)) :
    NonlinearRegular f lo hi := by
  intro x hx y hy hxy
  change x - (1 - ∫ s in lo..x, f s) / f x ≤ y - (1 - ∫ s in lo..y, f s) / f y
  rcases hy.2.eq_or_lt with rfl | hy1
  · have h1 : ∫ s in lo..y, f s = 1 := nonlinearCDF_top (hx.1.trans hx.2) hf
    have h2 := nonlinearVirtual_le hf hx
    rw [nonlinearVirtual_Icc f hx] at h2
    rw [h1]
    simp only [sub_self, zero_div, sub_zero]
    linarith
  · have h1 := h ⟨hx.1, hxy.trans_lt hy1⟩ ⟨hy.1, hy1⟩ hxy
    have h2 := sub_pos.2 (nonlinearCDF_lt_one hf hx (hxy.trans_lt hy1))
    have h3 := sub_pos.2 (nonlinearCDF_lt_one hf hy hy1)
    have h4 := one_div_le_one_div_of_le (div_pos (hf.pos x hx) h2) h1
    simp only [one_div, inv_div] at h4
    linarith

/-- A monotone function times an integrable one is integrable on `[lo, hi]`. -/
theorem nonlinear_mono_mul_integrable {g f : ℝ → ℝ} {lo hi : ℝ}
    (hg : MonotoneOn g (Set.Icc lo hi)) (hf : IntegrableOn f (Set.Icc lo hi)) :
    IntegrableOn (fun θ => g θ * f θ) (Set.Icc lo hi) := by
  refine Integrable.bdd_mul (c := |g lo| + |g hi|) hf
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hg).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun θ hθ => ?_)
  have h1 := hg ⟨le_rfl, hθ.1.trans hθ.2⟩ hθ hθ.1
  have h2 := hg hθ ⟨hθ.1.trans hθ.2, le_rfl⟩ hθ.2
  rw [Real.norm_eq_abs, abs_le]
  have h3 := neg_abs_le (g lo)
  have h4 := le_abs_self (g hi)
  have h5 := abs_nonneg (g lo)
  have h6 := abs_nonneg (g hi)
  constructor <;> linarith

/-- On `[lo, hi]` the expected profit of every incentive-compatible mechanism exists, although the
book places no bound on quantities. -/
theorem nonlinear_profit_integrable {ν f : ℝ → ℝ} {c lo hi : ℝ} (hν : NonlinearUtility ν)
    (hf : IntegrableOn f (Set.Icc lo hi)) {m : NonlinearMechanism (Set.Icc lo hi)}
    (hm : NonlinearIC ν m) : NonlinearProfitIntegrable f c m := by
  rcases le_or_gt lo hi with hlh | hlh
  swap
  · simp [NonlinearProfitIntegrable, Set.Icc_eq_empty (not_le.2 hlh)]
  have hq := ((equation_2_18 (nonlinearTypeSet_Icc hlh) hν.strictMono m).1 hm).1
  have hw := (nonlinear_monotone_iff hν.strictMono m.q_nonneg).2 hq
  have hU : MonotoneOn (fun θ => θ * ν (m.q θ) - m.t θ) (Set.Icc lo hi) := by
    intro x hx y hy hxy
    have h1 := hm y hy x hx
    have h2 := mul_nonneg (sub_nonneg.2 hxy) (hν.nonneg (m.q_nonneg x hx))
    simp only
    linarith
  have h1 := nonlinear_mono_mul_integrable (g := fun θ => θ) (fun _ _ _ _ h => h)
    (nonlinear_mono_mul_integrable hw hf)
  have h2 := nonlinear_mono_mul_integrable hU hf
  have h3 := (nonlinear_mono_mul_integrable hq hf).const_mul c
  refine ((h1.sub h2).sub h3).congr_fun (fun θ _ => ?_) measurableSet_Icc
  simp only [Pi.sub_apply]
  ring

/-- For each type the surplus is bounded by the largest surplus with the highest type. -/
theorem NonlinearModel.surplus_bound {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi) :
    ∃ B, ∀ θ ∈ Set.Icc lo hi, ∀ x, 0 ≤ x → nonlinearSurplus ν c θ x ≤ B := by
  obtain ⟨q, ⟨hq, hfoc⟩, -⟩ := claim_2_3_foc_exists h.utility h.cost_pos h.top_finite le_rfl
  refine ⟨nonlinearSurplus ν c hi q, fun θ hθ x hx => ?_⟩
  refine le_trans ?_ ((claim_2_3_foc_iff_max h.utility h.cost_pos hq).1 hfoc (Set.mem_Ici.2 hx))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hθ.2 (h.utility.nonneg hx)) _

/-- **Expected profit is expected virtual surplus** (Börgers, (2.22)-(2.24), pp. 20-21), for every
incentive-compatible mechanism on `[lo, hi]`; the utility of the lowest type is subtracted, and
(2.20) makes it zero. -/
theorem claim_2_3_virtual_surplus {ν f : ℝ → ℝ} {c lo hi : ℝ} (hlh : lo ≤ hi)
    (hν : NonlinearUtility ν) (hf : NonlinearDensity f (Set.Icc lo hi) lo)
    {m : NonlinearMechanism (Set.Icc lo hi)} (hm : NonlinearIC ν m) :
    nonlinearProfit f c m = (∫ θ in Set.Icc lo hi,
      (ν (m.q θ) * (θ - (1 - ∫ x in lo..θ, f x) / f θ) - c * m.q θ) * f θ) -
        (lo * ν (m.q lo) - m.t lo) := by
  obtain ⟨hw, hU⟩ :=
    (nonlinear_ic_iff_aux (nonlinearTypeSet_Icc hlh) (fun θ => ν (m.q θ)) m.t).1 hm
  have hw0 : ∀ θ ∈ Set.Icc lo hi, 0 ≤ ν (m.q θ) := fun θ hθ => hν.nonneg (m.q_nonneg θ hθ)
  have hUm : MonotoneOn (fun θ => ∫ x in lo..θ, ν (m.q x)) (Set.Icc lo hi) := by
    intro x hx y hy hxy
    have h1 := hU x hx
    have h2 := hU y hy
    have h3 := hm y hy x hx
    have h4 := mul_nonneg (sub_nonneg.2 hxy) (hw0 x hx)
    simp only at h1 h2 ⊢
    linarith
  have h := (equation_2_24 (k := fun θ => c * m.q θ) hf hw hw0 hU
    (nonlinear_mono_mul_integrable hUm hf.integrable)
    (nonlinear_profit_integrable hν hf.integrable hm)).2
  refine h.trans (congrArg (· - _) (setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_))
  rw [nonlinearVirtual_Icc f hθ]
  ring

/-- **Equation (2.20)** (Börgers, p. 20). At an optimum the lowest type gets utility zero: from any
incentive-compatible and individually rational mechanism, raising all transfers by the utility of
the lowest type gives such a mechanism with utility zero for that type, and raises expected profit
by exactly that utility. -/
theorem equation_2_20 {ν f : ℝ → ℝ} {c lo hi : ℝ} (hlh : lo ≤ hi)
    (hν : NonlinearUtility ν) (hf : NonlinearDensity f (Set.Icc lo hi) lo)
    {m : NonlinearMechanism (Set.Icc lo hi)} (hm : NonlinearIC ν m) :
    ∃ m' : NonlinearMechanism (Set.Icc lo hi), m'.q = m.q ∧ NonlinearIC ν m' ∧ NonlinearIR ν m' ∧
      m'.t lo = lo * ν (m'.q lo) ∧
      nonlinearProfit f c m' = nonlinearProfit f c m + (lo * ν (m.q lo) - m.t lo) := by
  have hIC : NonlinearIC ν (⟨m.q, fun θ => m.t θ + (lo * ν (m.q lo) - m.t lo), m.q_nonneg⟩ :
      NonlinearMechanism (Set.Icc lo hi)) := fun θ hθ θ' hθ' => by
    have := hm θ hθ θ' hθ'
    simp only
    linarith
  refine ⟨⟨m.q, fun θ => m.t θ + (lo * ν (m.q lo) - m.t lo), m.q_nonneg⟩, rfl, hIC,
    (equation_2_19 (nonlinearTypeSet_Icc hlh) hν hIC).2 (by simp), by simp, ?_⟩
  rw [claim_2_3_virtual_surplus hlh hν hf hIC, claim_2_3_virtual_surplus hlh hν hf hm]
  simp only
  ring

/-- **Proposition 2.6 without assuming a finite slope of `ν` at zero** (Börgers, p. 24). In the
regular model, any mechanism that solves the pointwise first-order condition with the virtual
value as weight, with transfers `t(θ) = θ ν(q(θ)) - ∫_{lo}^{θ} ν(q(x)) dx`, is incentive compatible
and individually rational, and maximises expected profit among all such direct mechanisms; every
other optimal mechanism agrees with it for almost every type. -/
theorem proposition_2_6_general {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi)
    (hreg : NonlinearRegular f lo hi) (ms : NonlinearMechanism (Set.Icc lo hi))
    (hfoc : ∀ θ ∈ Set.Icc lo hi,
      NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) (ms.q θ))
    (ht : ∀ θ ∈ Set.Icc lo hi, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x)) :
    MonotoneOn ms.q (Set.Icc lo hi) ∧ NonlinearIC ν ms ∧ NonlinearIR ν ms ∧
    ∀ m : NonlinearMechanism (Set.Icc lo hi), NonlinearIC ν m → NonlinearIR ν m →
      nonlinearProfit f c m ≤ nonlinearProfit f c ms ∧
      (nonlinearProfit f c m = nonlinearProfit f c ms →
        ∀ᵐ θ ∂(volume.restrict (Set.Icc lo hi)), m.q θ = ms.q θ ∧ m.t θ = ms.t θ) := by
  obtain ⟨B, hB⟩ := h.surplus_bound
  have hmono : MonotoneOn ms.q (Set.Icc lo hi) := fun x hx y hy hxy =>
    claim_2_3_monotone_in_weight h.utility h.cost_pos (ms.q_nonneg x hx) (ms.q_nonneg y hy)
      (hfoc x hx) (hfoc y hy) (hreg hx hy hxy)
  obtain ⟨h1, h2, -, h4⟩ := nonlinear_optimal (B := fun _ => B) h.density h.utility h.cost_pos
    (h.density.integrable.const_mul B) hB ms hmono
    (fun θ hθ => by rw [nonlinearVirtual_Icc f hθ]; exact hfoc θ hθ) ht
  exact ⟨hmono, h1, h2, fun m hm hm' =>
    h4 m hm hm' (nonlinear_profit_integrable h.utility h.density.integrable hm)⟩

/-- **Proposition 2.6, existence.** A mechanism as described in the proposition exists, and its
quantity schedule is unique on `[lo, hi]`. -/
theorem proposition_2_6_exists {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi) :
    (∃ ms : NonlinearMechanism (Set.Icc lo hi), (∀ θ ∈ Set.Icc lo hi,
        NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) (ms.q θ)) ∧
      ∀ θ ∈ Set.Icc lo hi, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x)) ∧
    ∀ θ ∈ Set.Icc lo hi,
      ∃! q, 0 ≤ q ∧ NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) q := by
  have hex : ∀ θ ∈ Set.Icc lo hi,
      ∃! q, 0 ≤ q ∧ NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) q := by
    intro θ hθ
    refine claim_2_3_foc_exists h.utility h.cost_pos h.top_finite ?_
    have := nonlinearVirtual_le h.density hθ
    rw [nonlinearVirtual_Icc f hθ] at this
    exact this.trans hθ.2
  refine ⟨?_, hex⟩
  choose! q hq _ using hex
  exact ⟨⟨q, fun θ => θ * ν (q θ) - ∫ x in lo..θ, ν (q x), fun θ hθ => (hq θ hθ).1⟩,
    fun θ hθ => (hq θ hθ).2, fun θ _ => rfl⟩

/-- **Proposition 2.6** (Börgers, p. 24), with the printed assumptions and conditions. Suppose `F`
is regular and (i) `q(θ) = 0` if `ν'(0) (θ - (1 - F(θ)) / f(θ)) ≤ c`, (ii)
`ν'(q(θ)) (θ - (1 - F(θ)) / f(θ)) = c` otherwise, and
`t(θ) = θ ν(q(θ)) - ∫_{lo}^{θ} ν(q(x)) dx`. Then `q` is increasing, `(q, t)` is incentive compatible
and individually rational and maximises expected profit among all such direct mechanisms, and
every maximiser agrees with it for almost every type. -/
theorem proposition_2_6 {ν ν₁ ν₂ f : ℝ → ℝ} {c lo hi : ℝ}
    (h : NonlinearPrintedModel ν ν₁ ν₂ f c lo hi) (hreg : NonlinearRegular f lo hi)
    (ms : NonlinearMechanism (Set.Icc lo hi))
    (hq0 : ∀ θ ∈ Set.Icc lo hi, ν₁ 0 * (θ - (1 - ∫ x in lo..θ, f x) / f θ) ≤ c → ms.q θ = 0)
    (hq1 : ∀ θ ∈ Set.Icc lo hi, c < ν₁ 0 * (θ - (1 - ∫ x in lo..θ, f x) / f θ) →
      ν₁ (ms.q θ) * (θ - (1 - ∫ x in lo..θ, f x) / f θ) = c)
    (ht : ∀ θ ∈ Set.Icc lo hi, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x)) :
    MonotoneOn ms.q (Set.Icc lo hi) ∧ NonlinearIC ν ms ∧ NonlinearIR ν ms ∧
    ∀ m : NonlinearMechanism (Set.Icc lo hi), NonlinearIC ν m → NonlinearIR ν m →
      nonlinearProfit f c m ≤ nonlinearProfit f c ms ∧
      (nonlinearProfit f c m = nonlinearProfit f c ms →
        ∀ᵐ θ ∂(volume.restrict (Set.Icc lo hi)), m.q θ = ms.q θ ∧ m.t θ = ms.t θ) :=
  proposition_2_6_general h.toModel hreg ms
    (fun θ hθ => (claim_2_3_foc_printed h.utility h.cost_pos (ms.q_nonneg θ hθ)).2
      ⟨hq0 θ hθ, hq1 θ hθ⟩) ht

/-- **Existence of the schedule of Proposition 2.6 under the printed assumptions** (Börgers,
pp. 22-23): conditions (i) and (ii) determine exactly one quantity for every type. -/
theorem proposition_2_6_schedule {ν ν₁ ν₂ f : ℝ → ℝ} {c lo hi : ℝ}
    (h : NonlinearPrintedModel ν ν₁ ν₂ f c lo hi) :
    ∀ θ ∈ Set.Icc lo hi, ∃! q, 0 ≤ q ∧
      (ν₁ 0 * (θ - (1 - ∫ x in lo..θ, f x) / f θ) ≤ c → q = 0) ∧
      (c < ν₁ 0 * (θ - (1 - ∫ x in lo..θ, f x) / f θ) →
        ν₁ q * (θ - (1 - ∫ x in lo..θ, f x) / f θ) = c) := by
  intro θ hθ
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := (proposition_2_6_exists h.toModel).2 θ hθ
  exact ⟨q, ⟨h1, (claim_2_3_foc_printed h.utility h.cost_pos h1).1 h2⟩, fun y hy =>
    h3 y ⟨hy.1, (claim_2_3_foc_printed h.utility h.cost_pos hy.1).2 hy.2⟩⟩

/-- **The first best** (Börgers, pp. 22 and 24). If the seller observes the type `θ`, no quantity
`q ≥ 0` and transfer `t` that type `θ` accepts give a profit above the maximal surplus, and the
quantity `q⋆` that maximises the surplus, sold for `θ ν(q⋆)`, attains it. -/
theorem claim_2_3_observable {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c θ qs : ℝ} (hc : 0 < c)
    (hqs : 0 ≤ qs) (h : NonlinearFOC ν c θ qs) :
    (∀ q t, 0 ≤ q → 0 ≤ θ * ν q - t → t - c * q ≤ nonlinearSurplus ν c θ qs) ∧
      0 ≤ θ * ν qs - θ * ν qs ∧ θ * ν qs - c * qs = nonlinearSurplus ν c θ qs := by
  refine ⟨fun q t hq ht => ?_, by simp, rfl⟩
  have h1 : nonlinearSurplus ν c θ q ≤ nonlinearSurplus ν c θ qs :=
    (claim_2_3_foc_iff_max hν hc hqs).1 h (Set.mem_Ici.2 hq)
  simp only [nonlinearSurplus] at h1 ⊢
  linarith

/-- **No distortion at the top**, (2.33) (Börgers, p. 24). In a schedule that solves the
pointwise problem, the highest type buys a positive quantity with `hi ν'(q(hi)) = c`, which is the
unique first-best quantity for that type. -/
theorem claim_2_3_no_distortion_top {ν f : ℝ → ℝ} {c lo hi q : ℝ} (h : NonlinearModel ν f c lo hi)
    (hq : 0 ≤ q) (hfoc : NonlinearFOC ν c (hi - (1 - ∫ x in lo..hi, f x) / f hi) q) :
    0 < q ∧ hi * deriv ν q = c ∧
      ∀ x, 0 ≤ x → x ≠ q → nonlinearSurplus ν c hi x < nonlinearSurplus ν c hi q := by
  rw [nonlinearCDF_top h.lo_lt_hi.le h.density, sub_self, zero_div, sub_zero] at hfoc
  have hst := fun x hx hne => claim_2_3_max_strict h.utility h.cost_pos hq hfoc (x := x) hx hne
  rcases hfoc with ⟨-, h1⟩ | ⟨h1, h2⟩
  · obtain ⟨x, hx, hlt⟩ := h.top_trades
    exact absurd (h1 x hx) (not_le.2 hlt)
  · exact ⟨h1, h2, hst⟩

/-- **Downward distortion** (Börgers, pp. 24-25). Every type gets at most the first-best quantity,
and every type below the highest that buys a positive quantity gets strictly less than it. -/
theorem claim_2_3_downward_distortion {ν f : ℝ → ℝ} {c lo hi θ q qF : ℝ}
    (h : NonlinearModel ν f c lo hi) (hθ : θ ∈ Set.Icc lo hi) (hq : 0 ≤ q) (hqF : 0 ≤ qF)
    (hfoc : NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) q) (hF : NonlinearFOC ν c θ qF) :
    q ≤ qF ∧ (θ < hi → 0 < q → q < qF) := by
  have hle := nonlinearVirtual_le h.density hθ
  rw [nonlinearVirtual_Icc f hθ] at hle
  have h1 := claim_2_3_monotone_in_weight h.utility h.cost_pos hq hqF hfoc hF hle
  refine ⟨h1, fun hlt hpos => lt_of_le_of_ne h1 ?_⟩
  rintro rfl
  have h2 := div_pos (sub_pos.2 (nonlinearCDF_lt_one h.density hθ hlt)) (h.density.pos θ hθ)
  rcases hfoc with ⟨h3, -⟩ | ⟨-, h3⟩
  · exact hpos.ne' h3
  rcases hF with ⟨h4, -⟩ | ⟨-, h4⟩
  · exact hpos.ne' h4
  have h5 : (1 - ∫ x in lo..θ, f x) / f θ * deriv ν q = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact h2.ne' h6
  · rw [h6, mul_zero] at h4
    exact h.cost_pos.ne h4

/-- (Börgers, p. 18.) A larger `θ` means a larger willingness to pay `θ ν(q)` for every positive
quantity, and a larger marginal willingness to pay `θ ν'(q)`. -/
theorem claim_2_3_willingness_to_pay {ν ν₁ ν₂ : ℝ → ℝ} (hν : NonlinearSmoothUtility ν ν₁ ν₂)
    {θ θ' q : ℝ} (hθ : θ < θ') : (0 < q → θ * ν q < θ' * ν q) ∧ (0 ≤ q → θ * ν₁ q < θ' * ν₁ q) := by
  refine ⟨fun hq => mul_lt_mul_of_pos_right hθ ?_,
    fun hq => mul_lt_mul_of_pos_right hθ (hν.pos q hq)⟩
  have := hν.toUtility.strictMono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq
  rwa [hν.zero] at this

/-- (Börgers, p. 22.) The term `(1 - F(θ)) / f(θ)` that is subtracted from the type in the virtual
surplus is positive for every type below the highest and zero for the highest. -/
theorem claim_2_3_information_rent {f : ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hf : NonlinearDensity f (Set.Icc lo hi) lo) :
    (∀ θ ∈ Set.Icc lo hi, θ < hi → 0 < (1 - ∫ x in lo..θ, f x) / f θ) ∧
      (1 - ∫ x in lo..hi, f x) / f hi = 0 := by
  refine ⟨fun θ hθ hlt => div_pos (sub_pos.2 (nonlinearCDF_lt_one hf hθ hlt)) (hf.pos θ hθ), ?_⟩
  rw [nonlinearCDF_top hlh hf, sub_self, zero_div]

/-- The uniform density on `[0, 1]`. -/
theorem nonlinearDensity_uniform : NonlinearDensity (fun _ => 1) (Set.Icc 0 1) 0 where
  typeSet := nonlinearTypeSet_Icc zero_le_one
  integrable := integrableOn_const (by simp)
  pos _ _ := one_pos
  mass := by simp

/-- **Equation (2.34)** (Börgers, p. 25). For uniform types on `[0, 1]` the virtual value is
`2θ - 1`. -/
theorem equation_2_34 (θ : ℝ) : θ - (1 - ∫ _ in (0 : ℝ)..θ, (1 : ℝ)) / 1 = 2 * θ - 1 := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The uniform distribution on `[0, 1]` satisfies Assumption 2.1. -/
theorem nonlinearRegular_uniform : NonlinearRegular (fun _ => 1) 0 1 := by
  intro x _ y _ hxy
  simp only [equation_2_34]
  linarith

/-- A concrete instance of all printed assumptions of Section 2.3: `ν(q) = 1 - 1 / (1 + q)`,
`c = 1/2`, uniform types on `[0, 1]`. -/
theorem nonlinearPrintedModel_instance :
    NonlinearPrintedModel (fun q => 1 - (1 + q)⁻¹) (fun q => ((1 + q) ^ 2)⁻¹)
      (fun q => -2 * ((1 + q) ^ 3)⁻¹) (fun _ => 1) (1 / 2) 0 1 where
  cost_pos := by norm_num
  lo_lt_hi := one_pos
  utility := nonlinearSmoothUtility_instance
  density := nonlinearDensity_uniform
  top_trades := by norm_num
  top_finite := by
    refine ⟨0, ?_, by norm_num⟩
    simp only [one_mul]
    exact ((Filter.tendsto_pow_atTop two_ne_zero).comp
      (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)).inv_tendsto_atTop

end Borgers.Screening
