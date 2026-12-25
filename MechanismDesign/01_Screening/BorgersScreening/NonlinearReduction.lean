/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Prod
import BorgersScreening.NonlinearPointwise

/-!
# Nonlinear pricing: the seller's objective and the optimality theorem

Börgers, Section 2.3, pp. 20-24, equations (2.20)-(2.24). The change of the order of integration
(2.23), the seller's profit as expected virtual surplus (2.24), and the optimality theorem behind
Proposition 2.6 for an arbitrary interval of types.

The book does not discuss integrability. On `[lo, hi]` it is automatic
(`nonlinear_profit_integrable` in `NonlinearPricing`), because quantities of an
incentive-compatible mechanism are increasing. On an unbounded type set the theorem compares with
every feasible mechanism whose expected profit exists.
-/

namespace Borgers.Screening

open MeasureTheory

/-- **Change of the order of integration** (Börgers, (2.23), pp. 20-21) for nonnegative `g` and `f`
and any σ-finite measure `μ` on the line. The double integral
`∫ (∫_{x ≤ θ} g(x) dx) f(θ) dθ` exists if and only if `∫ g(x) (∫_{θ ≥ x} f(θ) dθ) dx` does, and then
the two are equal. -/
theorem nonlinear_swap {μ : Measure ℝ} [SFinite μ] {g f : ℝ → ℝ} (hg : AEStronglyMeasurable g μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hgi : ∀ᵐ θ ∂μ, IntegrableOn g (Set.Iic θ) μ) (hfi : Integrable f μ) :
    (Integrable (fun θ => (∫ x in Set.Iic θ, g x ∂μ) * f θ) μ ↔
      Integrable (fun x => g x * ∫ θ in Set.Ici x, f θ ∂μ) μ) ∧
    (Integrable (fun θ => (∫ x in Set.Iic θ, g x ∂μ) * f θ) μ →
      ∫ θ, (∫ x in Set.Iic θ, g x ∂μ) * f θ ∂μ = ∫ x, g x * ∫ θ in Set.Ici x, f θ ∂μ ∂μ) := by
  let h : ℝ × ℝ → ℝ := Set.indicator {p | p.2 ≤ p.1} fun p => g p.2 * f p.1
  have hmeas : AEStronglyMeasurable h (μ.prod μ) :=
    (hg.comp_snd.mul hfi.aestronglyMeasurable.comp_fst).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have e1 : ∀ θ, (fun x => h (θ, x)) = Set.indicator (Set.Iic θ) fun x => g x * f θ := by
    intro θ; funext x; simp only [h, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]
  have e2 : ∀ x, (fun θ => h (θ, x)) = Set.indicator (Set.Ici x) fun θ => g x * f θ := by
    intro x; funext θ; simp only [h, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]
  have i1 : ∀ θ, ∫ x, h (θ, x) ∂μ = (∫ x in Set.Iic θ, g x ∂μ) * f θ := by
    intro θ
    rw [e1 θ, integral_indicator measurableSet_Iic, integral_mul_const]
  have i2 : ∀ x, ∫ θ, h (θ, x) ∂μ = g x * ∫ θ in Set.Ici x, f θ ∂μ := by
    intro x
    rw [e2 x, integral_indicator measurableSet_Ici, integral_const_mul]
  have n1 : (fun θ => ∫ x, ‖h (θ, x)‖ ∂μ) =ᵐ[μ] fun θ => (∫ x in Set.Iic θ, g x ∂μ) * f θ := by
    filter_upwards [hf0] with θ hθ
    rw [← i1 θ]
    refine integral_congr_ae ?_
    filter_upwards [hg0] with x hx
    refine Real.norm_of_nonneg ?_
    simp only [h, Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    · exact mul_nonneg hx hθ
    · exact le_rfl
  have n2 : (fun x => ∫ θ, ‖h (θ, x)‖ ∂μ) =ᵐ[μ] fun x => g x * ∫ θ in Set.Ici x, f θ ∂μ := by
    filter_upwards [hg0] with x hx
    rw [← i2 x]
    refine integral_congr_ae ?_
    filter_upwards [hf0] with θ hθ
    refine Real.norm_of_nonneg ?_
    simp only [h, Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    · exact mul_nonneg hx hθ
    · exact le_rfl
  have p1 : Integrable h (μ.prod μ) ↔
      Integrable (fun θ => (∫ x in Set.Iic θ, g x ∂μ) * f θ) μ := by
    rw [integrable_prod_iff hmeas, integrable_congr n1]
    refine and_iff_right ?_
    filter_upwards [hgi] with θ hθ
    rw [e1 θ, integrable_indicator_iff measurableSet_Iic]
    exact hθ.mul_const _
  have p2 : Integrable h (μ.prod μ) ↔ Integrable (fun x => g x * ∫ θ in Set.Ici x, f θ ∂μ) μ := by
    rw [integrable_prod_iff' hmeas, integrable_congr n2]
    refine and_iff_right (Filter.Eventually.of_forall fun x => ?_)
    rw [e2 x, integrable_indicator_iff measurableSet_Ici]
    exact hfi.integrableOn.const_mul _
  refine ⟨p1.symm.trans p2, fun hi => ?_⟩
  have hh := p1.2 hi
  calc ∫ θ, (∫ x in Set.Iic θ, g x ∂μ) * f θ ∂μ = ∫ θ, ∫ x, h (θ, x) ∂μ ∂μ := by simp only [i1]
    _ = ∫ x, ∫ θ, h (θ, x) ∂μ ∂μ := integral_integral_swap hh
    _ = _ := by simp only [i2]

/-- A density of the seller's beliefs on the interval of types `S` with least element `lo`:
integrable, strictly positive on `S`, with total mass one (Börgers, p. 19). -/
structure NonlinearDensity (f : ℝ → ℝ) (S : Set ℝ) (lo : ℝ) : Prop where
  typeSet : NonlinearTypeSet S lo
  integrable : IntegrableOn f S
  pos : ∀ θ ∈ S, 0 < f θ
  mass : ∫ x in S, f x = 1

/-- The cumulative distribution function `F(θ)` of the density `f` on the type set `S`. -/
noncomputable def nonlinearCDF (f : ℝ → ℝ) (S : Set ℝ) (θ : ℝ) : ℝ := ∫ x in Set.Iic θ ∩ S, f x

/-- The virtual value `θ - (1 - F(θ)) / f(θ)`. -/
noncomputable def nonlinearVirtual (f : ℝ → ℝ) (S : Set ℝ) (θ : ℝ) : ℝ :=
  θ - (1 - nonlinearCDF f S θ) / f θ

/-- The type set is measurable. -/
theorem NonlinearTypeSet.measurableSet {S : Set ℝ} {lo : ℝ} (h : NonlinearTypeSet S lo) :
    MeasurableSet S := h.ord.measurableSet

/-- The probability of the types above `θ` is `1 - F(θ)`. -/
theorem nonlinear_survival {f : ℝ → ℝ} {S : Set ℝ} {lo : ℝ} (hf : NonlinearDensity f S lo)
    (θ : ℝ) :
    ∫ x in Set.Ici θ, f x ∂(volume.restrict S) = 1 - nonlinearCDF f S θ := by
  have h1 := integral_add_compl (μ := volume.restrict S) (measurableSet_Iic (a := θ)) hf.integrable
  rw [hf.mass, Set.compl_Iic, Measure.restrict_restrict measurableSet_Iic] at h1
  have h2 : ∫ x in Set.Ici θ, f x ∂(volume.restrict S) =
      ∫ x in Set.Ioi θ, f x ∂(volume.restrict S) := integral_Ici_eq_integral_Ioi
  rw [h2]
  unfold nonlinearCDF
  linarith

/-- `F(θ) ≤ 1`: the subtracted term of the virtual value is nonnegative, so that the virtual value
is at most the type (Börgers, p. 22). -/
theorem nonlinearCDF_le_one {f : ℝ → ℝ} {S : Set ℝ} {lo : ℝ} (hf : NonlinearDensity f S lo)
    (θ : ℝ) :
    nonlinearCDF f S θ ≤ 1 := by
  have h : 0 ≤ ∫ x in Set.Ici θ, f x ∂(volume.restrict S) := by
    refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
    exact (ae_restrict_iff' hf.typeSet.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => (hf.pos x hx).le)
  rw [nonlinear_survival hf] at h
  linarith

/-- The virtual value is at most the type. -/
theorem nonlinearVirtual_le {f : ℝ → ℝ} {S : Set ℝ} {lo : ℝ} (hf : NonlinearDensity f S lo)
    {θ : ℝ} (hθ : θ ∈ S) : nonlinearVirtual f S θ ≤ θ := by
  have := div_nonneg (sub_nonneg.2 (nonlinearCDF_le_one hf θ)) (hf.pos θ hθ).le
  unfold nonlinearVirtual
  linarith

/-- On the type set, the integral of `w` up to `θ` is the interval integral from `lo`. -/
theorem nonlinear_integral_Iic {S : Set ℝ} {lo : ℝ} (hS : NonlinearTypeSet S lo) (w : ℝ → ℝ)
    {θ : ℝ} (hθ : θ ∈ S) : ∫ x in Set.Iic θ, w x ∂(volume.restrict S) = ∫ x in lo..θ, w x := by
  have h : Set.Iic θ ∩ S = Set.Icc lo θ := by
    ext x
    exact ⟨fun hx => ⟨hS.lo_le x hx.2, hx.1⟩, fun hx => ⟨hx.2, hS.Icc_subset hθ hx⟩⟩
  rw [Measure.restrict_restrict measurableSet_Iic, h, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (hS.lo_le θ hθ)]

/-- (2.23) for a nonnegative increasing `w` and the density `f`: the integral of
`(∫_{lo}^{θ} w) f(θ)` equals the integral of `w (1 - F)`, and one exists iff the other does. -/
theorem equation_2_23 {f w : ℝ → ℝ} {S : Set ℝ} {lo : ℝ} (hf : NonlinearDensity f S lo)
    (hw : MonotoneOn w S) (hw0 : ∀ θ ∈ S, 0 ≤ w θ) :
    (IntegrableOn (fun θ => (∫ x in lo..θ, w x) * f θ) S ↔
      IntegrableOn (fun θ => w θ * (1 - nonlinearCDF f S θ)) S) ∧
    (IntegrableOn (fun θ => (∫ x in lo..θ, w x) * f θ) S →
      ∫ θ in S, (∫ x in lo..θ, w x) * f θ = ∫ θ in S, w θ * (1 - nonlinearCDF f S θ)) := by
  have hSm := hf.typeSet.measurableSet
  have hae : ∀ {p : ℝ → Prop}, (∀ θ ∈ S, p θ) → ∀ᵐ θ ∂(volume.restrict S), p θ := fun h =>
    (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall h)
  have h := nonlinear_swap (μ := volume.restrict S) (g := w) (f := f)
    (aemeasurable_restrict_of_monotoneOn hSm hw).aestronglyMeasurable (hae hw0)
    (hae fun θ hθ => (hf.pos θ hθ).le) (hae fun θ hθ => by
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
      have h1 : Set.Iic θ ∩ S = Set.Icc lo θ := by
        ext x
        exact ⟨fun hx => ⟨hf.typeSet.lo_le x hx.2, hx.1⟩,
          fun hx => ⟨hx.2, hf.typeSet.Icc_subset hθ hx⟩⟩
      rw [h1]
      exact (hw.mono (hf.typeSet.Icc_subset hθ)).integrableOn_isCompact isCompact_Icc) hf.integrable
  simp only [nonlinear_survival hf] at h
  have hc : (fun θ => (∫ x in Set.Iic θ, w x ∂(volume.restrict S)) * f θ)
      =ᵐ[volume.restrict S] fun θ => (∫ x in lo..θ, w x) * f θ :=
    hae fun θ hθ => congrArg (· * f θ) (nonlinear_integral_Iic hf.typeSet w hθ)
  rw [integrable_congr hc, integral_congr_ae hc] at h
  exact h

/-- **Expected profit as expected virtual surplus** (Börgers, (2.22)-(2.24), pp. 20-21). Let `w ≥ 0`
be increasing, let the transfer `t` leave type `θ` the utility `U₀ + ∫_{lo}^{θ} w`, and let `k` be
the cost. If the expected profit and the expected utility of the buyer exist, then expected profit
equals the expectation of `w(θ) ψ(θ) - k(θ)`, with `ψ` the virtual value, minus `U₀`. -/
theorem equation_2_24 {f w t k : ℝ → ℝ} {S : Set ℝ} {lo U₀ : ℝ} (hf : NonlinearDensity f S lo)
    (hw : MonotoneOn w S) (hw0 : ∀ θ ∈ S, 0 ≤ w θ)
    (hU : ∀ θ ∈ S, θ * w θ - t θ = U₀ + ∫ x in lo..θ, w x)
    (hUi : IntegrableOn (fun θ => (∫ x in lo..θ, w x) * f θ) S)
    (hP : IntegrableOn (fun θ => (t θ - k θ) * f θ) S) :
    IntegrableOn (fun θ => (nonlinearVirtual f S θ * w θ - k θ) * f θ) S ∧
      ∫ θ in S, (t θ - k θ) * f θ =
        (∫ θ in S, (nonlinearVirtual f S θ * w θ - k θ) * f θ) - U₀ := by
  have hSm := hf.typeSet.measurableSet
  obtain ⟨h1, h2⟩ := equation_2_23 hf hw hw0
  have hsw := h1.1 hUi
  have hcongr : Set.EqOn (fun θ => (nonlinearVirtual f S θ * w θ - k θ) * f θ)
      (fun θ => (t θ - k θ) * f θ + U₀ * f θ + (∫ x in lo..θ, w x) * f θ -
        w θ * (1 - nonlinearCDF f S θ)) S := by
    intro θ hθ
    have hne := (hf.pos θ hθ).ne'
    have h3 := hU θ hθ
    have h4 : (∫ x in lo..θ, w x) = θ * w θ - t θ - U₀ := by linarith
    simp only [nonlinearVirtual]
    rw [h4]
    field_simp
    ring
  have hU0 : IntegrableOn (fun θ => U₀ * f θ) S := hf.integrable.const_mul U₀
  have h5 : IntegrableOn (fun θ => (t θ - k θ) * f θ + U₀ * f θ) S := hP.add hU0
  have h6 : IntegrableOn (fun θ => (t θ - k θ) * f θ + U₀ * f θ + (∫ x in lo..θ, w x) * f θ) S :=
    h5.add hUi
  refine ⟨(h6.sub hsw).congr_fun hcongr.symm hSm, ?_⟩
  rw [setIntegral_congr_fun hSm hcongr, integral_sub h6 hsw, integral_add h5 hUi,
    integral_add hP hU0, integral_const_mul, hf.mass, h2 hUi]
  ring

/-- The seller's expected profit from a direct mechanism. -/
noncomputable def nonlinearProfit {S : Set ℝ} (f : ℝ → ℝ) (c : ℝ)
    (m : NonlinearMechanism S) : ℝ :=
  ∫ θ in S, (m.t θ - c * m.q θ) * f θ

/-- The expected profit exists. -/
def NonlinearProfitIntegrable {S : Set ℝ} (f : ℝ → ℝ) (c : ℝ)
    (m : NonlinearMechanism S) : Prop :=
  IntegrableOn (fun θ => (m.t θ - c * m.q θ) * f θ) S

/-- For an incentive-compatible and individually rational mechanism whose expected profit exists,
the expected utility of the buyer exists as well, as soon as the largest possible surplus of each
type has an integrable upper bound `B`. -/
theorem nonlinear_utility_integrable {f ν B : ℝ → ℝ} {S : Set ℝ} {lo c : ℝ}
    (hf : NonlinearDensity f S lo) (hν : NonlinearUtility ν)
    (hB : IntegrableOn (fun θ => B θ * f θ) S)
    (hBb : ∀ θ ∈ S, ∀ x, 0 ≤ x → nonlinearSurplus ν c θ x ≤ B θ) {m : NonlinearMechanism S}
    (hIC : NonlinearIC ν m) (hIR : NonlinearIR ν m) (hP : NonlinearProfitIntegrable f c m) :
    IntegrableOn (fun θ => (∫ x in lo..θ, ν (m.q x)) * f θ) S := by
  have hSm := hf.typeSet.measurableSet
  obtain ⟨hw, hU⟩ := (nonlinear_ic_iff_aux hf.typeSet (fun θ => ν (m.q θ)) m.t).1 hIC
  have hw0 : ∀ θ ∈ S, 0 ≤ ν (m.q θ) := fun θ hθ => hν.nonneg (m.q_nonneg θ hθ)
  have hlo := hIR lo hf.typeSet.lo_mem
  have hii : ∀ θ ∈ S, IntervalIntegrable (fun x => ν (m.q x)) volume lo θ := fun θ hθ =>
    (hw.mono (by
      rw [Set.uIcc_of_le (hf.typeSet.lo_le θ hθ)]
      exact hf.typeSet.Icc_subset hθ)).intervalIntegrable
  have hm : MonotoneOn (fun θ => ∫ x in lo..θ, ν (m.q x)) S := by
    intro x hx y hy hxy
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii x hx)
      ((hii x hx).symm.trans (hii y hy))]
    have : 0 ≤ ∫ s in x..y, ν (m.q s) := intervalIntegral.integral_nonneg hxy fun s hs =>
      hw0 s (hf.typeSet.ord.out hx hy hs)
    linarith
  refine Integrable.mono' (hB.sub hP)
    ((aemeasurable_restrict_of_monotoneOn hSm hm).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun θ hθ => ?_)
  have h0 : 0 ≤ ∫ x in lo..θ, ν (m.q x) :=
    intervalIntegral.integral_nonneg (hf.typeSet.lo_le θ hθ) fun x hx =>
      hw0 x (hf.typeSet.Icc_subset hθ hx)
  have hfp := hf.pos θ hθ
  rw [Real.norm_of_nonneg (mul_nonneg h0 hfp.le)]
  have h1 := hU θ hθ
  have h2 := hBb θ hθ (m.q θ) (m.q_nonneg θ hθ)
  simp only [nonlinearSurplus] at h1 h2
  simp only [Pi.sub_apply]
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hfp.le

/-- **Optimality for a general interval of types.** Suppose `q⋆ ≥ 0` is increasing on `S` and solves
for every type the first-order condition with the virtual value as weight, and
`t⋆(θ) = θ ν(q⋆(θ)) - ∫_{lo}^{θ} ν(q⋆(x)) dx`. If the largest surplus of each type has an integrable
upper bound `B`, then `(q⋆, t⋆)` is incentive compatible, individually rational, has an expected
profit, and is at least as good as every other such mechanism; and any mechanism that does equally
well agrees with it, in quantity and transfer, for almost every type. -/
theorem nonlinear_optimal {f ν B : ℝ → ℝ} {S : Set ℝ} {lo c : ℝ}
    (hf : NonlinearDensity f S lo) (hν : NonlinearUtility ν) (hc : 0 < c)
    (hB : IntegrableOn (fun θ => B θ * f θ) S)
    (hBb : ∀ θ ∈ S, ∀ x, 0 ≤ x → nonlinearSurplus ν c θ x ≤ B θ) (ms : NonlinearMechanism S)
    (hmono : MonotoneOn ms.q S)
    (hfoc : ∀ θ ∈ S, NonlinearFOC ν c (nonlinearVirtual f S θ) (ms.q θ))
    (ht : ∀ θ ∈ S, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x)) :
    NonlinearIC ν ms ∧ NonlinearIR ν ms ∧ NonlinearProfitIntegrable f c ms ∧
    ∀ m : NonlinearMechanism S, NonlinearIC ν m → NonlinearIR ν m →
      NonlinearProfitIntegrable f c m → nonlinearProfit f c m ≤ nonlinearProfit f c ms ∧
      (nonlinearProfit f c m = nonlinearProfit f c ms →
        ∀ᵐ θ ∂(volume.restrict S), m.q θ = ms.q θ ∧ m.t θ = ms.t θ) := by
  have hSm := hf.typeSet.measurableSet
  have hae : ∀ {p : ℝ → Prop}, (∀ θ ∈ S, p θ) → ∀ᵐ θ ∂(volume.restrict S), p θ := fun h =>
    (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall h)
  have hw : MonotoneOn (fun θ => ν (ms.q θ)) S :=
    (nonlinear_monotone_iff hν.strictMono ms.q_nonneg).2 hmono
  have hw0 : ∀ θ ∈ S, 0 ≤ ν (ms.q θ) := fun θ hθ => hν.nonneg (ms.q_nonneg θ hθ)
  have hlo : ms.t lo = lo * ν (ms.q lo) := by
    have := ht lo hf.typeSet.lo_mem
    rw [intervalIntegral.integral_same] at this
    linarith
  have hIC : NonlinearIC ν ms := by
    refine (equation_2_18 hf.typeSet hν.strictMono ms).2 ⟨hmono, fun θ hθ => ?_⟩
    rw [ht θ hθ, hlo]
    ring
  have hIR : NonlinearIR ν ms := (equation_2_19 hf.typeSet hν hIC).2 hlo.le
  have hUs : ∀ θ ∈ S, θ * ν (ms.q θ) - ms.t θ = 0 + ∫ x in lo..θ, ν (ms.q x) := by
    intro θ hθ
    rw [ht θ hθ]
    ring
  -- the surplus of the candidate is integrable
  have hqm := (aemeasurable_restrict_of_monotoneOn hSm hmono (μ := volume)).aestronglyMeasurable
  have hwm := (aemeasurable_restrict_of_monotoneOn hSm hw (μ := volume)).aestronglyMeasurable
  have hvs0 : ∀ θ ∈ S, 0 ≤ nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ := by
    intro θ hθ
    have h : nonlinearSurplus ν c (nonlinearVirtual f S θ) 0 ≤
        nonlinearSurplus ν c (nonlinearVirtual f S θ) (ms.q θ) :=
      (claim_2_3_foc_iff_max hν hc (ms.q_nonneg θ hθ)).1 (hfoc θ hθ) (Set.mem_Ici.2 le_rfl)
    simpa [nonlinearSurplus, hν.zero] using h
  have hle : ∀ θ ∈ S, nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ ≤
      θ * ν (ms.q θ) - c * ms.q θ := fun θ hθ =>
    sub_le_sub_right (mul_le_mul_of_nonneg_right (nonlinearVirtual_le hf hθ) (hw0 θ hθ)) _
  have hsi : IntegrableOn (fun θ => (θ * ν (ms.q θ) - c * ms.q θ) * f θ) S := by
    refine Integrable.mono' hB
      (((aestronglyMeasurable_id.mul hwm).sub (hqm.const_mul c)).mul
        hf.integrable.aestronglyMeasurable) (hae fun θ hθ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ((hvs0 θ hθ).trans (hle θ hθ)) (hf.pos θ hθ).le)]
    exact mul_le_mul_of_nonneg_right (hBb θ hθ _ (ms.q_nonneg θ hθ)) (hf.pos θ hθ).le
  have hsf : ∀ θ ∈ S, ν (ms.q θ) * (1 - nonlinearCDF f S θ) =
      (θ * ν (ms.q θ) - c * ms.q θ) * f θ -
        (nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ) * f θ := by
    intro θ hθ
    have := (hf.pos θ hθ).ne'
    unfold nonlinearVirtual
    field_simp
    ring
  have hcdf : AEStronglyMeasurable (nonlinearCDF f S) (volume.restrict S) := by
    refine (aemeasurable_restrict_of_monotoneOn hSm fun x _ y _ hxy => ?_).aestronglyMeasurable
    refine setIntegral_mono_set (hf.integrable.mono_set Set.inter_subset_right) ?_
      (Set.inter_subset_inter_left S (Set.Iic_subset_Iic.2 hxy)).eventuallyLE
    exact (ae_restrict_iff' (measurableSet_Iic.inter hSm)).2
      (Filter.Eventually.of_forall fun z hz => (hf.pos z hz.2).le)
  have hsurv : IntegrableOn (fun θ => ν (ms.q θ) * (1 - nonlinearCDF f S θ)) S := by
    refine Integrable.mono' hsi (hwm.mul (aestronglyMeasurable_const.sub hcdf))
      (hae fun θ hθ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 θ hθ) (sub_nonneg.2 (nonlinearCDF_le_one hf θ))),
      hsf θ hθ]
    have := mul_nonneg (hvs0 θ hθ) (hf.pos θ hθ).le
    linarith
  have hUi := (equation_2_23 hf hw hw0).1.2 hsurv
  have hPs : NonlinearProfitIntegrable f c ms := by
    refine (hsi.sub hUi).congr_fun (fun θ hθ => ?_) hSm
    simp only [Pi.sub_apply]
    rw [ht θ hθ]
    ring
  obtain ⟨hvi, hve⟩ := equation_2_24 (k := fun θ => c * ms.q θ) hf hw hw0 hUs hUi hPs
  refine ⟨hIC, hIR, hPs, fun m h1 h2 h3 => ?_⟩
  obtain ⟨hmw, hmU⟩ := (nonlinear_ic_iff_aux hf.typeSet (fun θ => ν (m.q θ)) m.t).1 h1
  have hmU' := nonlinear_utility_integrable hf hν hB hBb h1 h2 h3
  obtain ⟨hmi, hme⟩ := equation_2_24 (k := fun θ => c * m.q θ) hf hmw
    (fun θ hθ => hν.nonneg (m.q_nonneg θ hθ)) hmU hmU' h3
  have hU0 := h2 lo hf.typeSet.lo_mem
  have hpt : ∀ θ ∈ S, (nonlinearVirtual f S θ * ν (m.q θ) - c * m.q θ) * f θ ≤
      (nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ) * f θ := fun θ hθ =>
    mul_le_mul_of_nonneg_right
      ((claim_2_3_foc_iff_max hν hc (ms.q_nonneg θ hθ)).1 (hfoc θ hθ)
        (Set.mem_Ici.2 (m.q_nonneg θ hθ))) (hf.pos θ hθ).le
  have hint := setIntegral_mono_on hmi hvi hSm hpt
  have e1 : nonlinearProfit f c m = _ := hme
  have e2 : nonlinearProfit f c ms = _ := hve
  refine ⟨by rw [e1, e2]; linarith, fun heq => ?_⟩
  rw [e1, e2] at heq
  have hd0 : ∫ θ in S, ((nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ) * f θ -
      (nonlinearVirtual f S θ * ν (m.q θ) - c * m.q θ) * f θ) = 0 := by
    rw [integral_sub hvi hmi]
    linarith
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
    (hae fun θ hθ => sub_nonneg.2 (hpt θ hθ)) (hvi.sub hmi)).1 hd0
  have hq : ∀ᵐ θ ∂(volume.restrict S), m.q θ = ms.q θ := by
    filter_upwards [hz, hae fun θ hθ => hθ] with θ h hθ
    by_contra hne
    have h4 := claim_2_3_max_strict hν hc (ms.q_nonneg θ hθ) (hfoc θ hθ) (m.q_nonneg θ hθ) hne
    have h5 := mul_lt_mul_of_pos_right h4 (hf.pos θ hθ)
    simp only [nonlinearSurplus] at h5
    simp only [Pi.zero_apply] at h
    linarith
  filter_upwards [hq, hae fun θ hθ => hθ] with θ h hθ
  refine ⟨h, ?_⟩
  have h6 : ∫ x in lo..θ, ν (m.q x) = ∫ x in lo..θ, ν (ms.q x) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h7 := (ae_restrict_iff' hSm).1 hq
    filter_upwards [h7] with x hx hxm
    rw [Set.uIoc_of_le (hf.typeSet.lo_le θ hθ)] at hxm
    rw [hx (hf.typeSet.Icc_subset hθ ⟨hxm.1.le, hxm.2⟩)]
  have h8 := hmU θ hθ
  have h9 := hUs θ hθ
  rw [h6, h] at h8
  have h10 : lo * ν (m.q lo) - m.t lo = 0 := by linarith
  rw [h10] at h8
  linarith

end Borgers.Screening
