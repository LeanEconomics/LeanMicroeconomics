/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.NonlinearTwoType
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear tariffs with a continuum of types

Tirole, Supplementary Section §3.5.1.2, pp. 154-157 (up to "More General Demand Functions").

The taste `θ` has density `f > 0` and distribution function `F` on `[θ̲, θ̄]`; this is MWG's
`TypeDensity` (MWG Ch 23). A menu is a quantity schedule `q(θ) ≥ 0` and a payment schedule
`T(θ) = T(q(θ))`; type `θ` reporting `θ̂` gets `θV(q(θ̂)) − T(θ̂)` (`ntUtil`), its own bundle
gives `U(θ)` (`ncU`). Individual rationality (3.7) is `NCIR`, incentive compatibility (3.9) is
`NCIC`, profit `Πᵐ = ∫ (T(q(θ)) − cq(θ)) f(θ) dθ` is `ncProfit`, and `NCFeasible` adds the
integrability needed for `Πᵐ`. The integrand of the integrated-by-parts profit,
`[θV(q) − cq]f(θ) − V(q)[1 − F(θ)]`, is `ncVirtualSurplus`; the payment defined by (3.13) with
`U(θ̲) = 0` is `ncTariff`.

The model is MWG's Example 23.F.1 with effort `e = q`, `g = V`, transfer `t = −T` and principal
payoff `v(q) = −cq` (`eq_3_9`, `nc_U_eq_ocU`, `nc_profit_eq_ocPayoff`, `nc_feasible_ocFeasible`);
MWG's results are imported, not re-proved.

* (3.8) suffices for (3.7) (`eq_3_8`); fn 48: `q` nondecreasing and a.e. differentiable,
  `T` nondecreasing in `q` (`footnote_3_48`, `footnote_3_48_tariff`); (3.10), (3.11).
* Necessity: IC iff `V(q(·))` nondecreasing and `U(θ) = U(θ̲) + ∫_{θ̲}^{θ} V(q(u)) du`
  (`eq_3_13_iff`); (3.13) (`eq_3_13`); `U(θ̲) = 0` at an optimum (`nc_U_lo_eq_zero`); `U` is
  convex (`nc_U_convexOn`); the envelope formula (3.12) at every differentiability point of `U`
  (`eq_3_12`) and almost everywhere (`eq_3_12_ae`); fn 50 (`footnote_3_50`).
* p. 156: `Πᵐ` rewritten (`claim_3_5_1_2_b`) and integrated by parts (`claim_3_5_1_2_c`,
  `footnote_3_51`); the sufficiency theorem (`claim_3_5_1_2_d`): a nondecreasing `V(q(·))` that
  maximises the virtual surplus pointwise, with `T` from (3.13), is IC, IR and optimal among all
  feasible menus; conversely every optimal menu maximises it almost everywhere
  (`claim_3_5_1_2_d_necessity`); (3.14) (`eq_3_14`); marginal willingness to pay above cost
  except at `θ̄` (`claim_3_5_1_2_e`); underprovision (`claim_3_5_1_2_f`); (3.15) (`eq_3_15`);
  an increasing hazard rate gives an increasing `θ − (1 − F)/f` (`claim_3_5_1_2_g`), holds for
  nondecreasing densities and the uniform (`claim_3_5_1_2_h`, `claim_3_5_1_2_h_uniform`) and
  makes `q` nondecreasing (`claim_3_5_1_2_i`); fn 52 (`footnote_3_52`, `footnote_3_52_cross`).
* Instance: `θ` uniform on `[2, 3]`, `V = quadV`, `0 ≤ c ≤ 1`: `q(θ) = 1 − c/(2θ − 3)`,
  `T(θ) = θV(q(θ)) − (θ − 2)/2 − (c²/4)(1/(2θ − 3) − 1)` is feasible and optimal
  (`nc_quad_uniform_instance`).

Departures: integrability of the schedules is assumed explicitly; (3.10) needs `q'(θ) ≠ 0`;
(3.12) is proved where `U` is differentiable (a.e.), not "everywhere"; fn 52's local second-order
condition is replaced by the global argument it leads to; fn 53 is verbal.
-/

namespace TIO.PriceDiscrimination

open MeasureTheory MWG.MechanismDesign

/-! ### The model (pp. 154-155) -/

/-- **Model** (Tirole, §3.5.1.2, p. 155). The utility of type `θ` from his own bundle,
`U(θ) = θV(q(θ)) − T(q(θ))`; `T θ` is the payment `T(q(θ))` of type `θ`. -/
def ncU (V q T : ℝ → ℝ) (θ : ℝ) : ℝ := ntUtil V θ (q θ) (T θ)

/-- **(3.7)** (Tirole, p. 154). Individual rationality: `θV(q(θ)) − T(q(θ)) ≥ 0` for all
`θ ∈ [θ̲, θ̄]`. -/
def NCIR (V q T : ℝ → ℝ) (lo hi : ℝ) : Prop := ∀ θ ∈ Set.Icc lo hi, 0 ≤ ncU V q T θ

/-- **(3.9)** (Tirole, p. 155). Incentive compatibility:
`θV(q(θ)) − T(q(θ)) ≥ θV(q(θ̂)) − T(q(θ̂))` for all `θ, θ̂ ∈ [θ̲, θ̄]`. -/
def NCIC (V q T : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc lo hi, ∀ θh ∈ Set.Icc lo hi, ntUtil V θ (q θh) (T θh) ≤ ncU V q T θ

/-- **Model** (Tirole, p. 154). The monopolist's profit `Πᵐ = ∫ (T(q(θ)) − cq(θ)) f(θ) dθ`,
as an expectation over the type distribution. -/
noncomputable def ncProfit (D : TypeDensity) (c : ℝ) (q T : ℝ → ℝ) : ℝ :=
  ∫ θ, (T θ - c * q θ) ∂D.measure

/-- **Model** (Tirole, pp. 154-155). A feasible menu: `q ≥ 0`, (3.9), (3.7), and the
integrability that makes `Πᵐ` (and its integration by parts) meaningful. -/
def NCFeasible (D : TypeDensity) (V q T : ℝ → ℝ) : Prop :=
  (∀ θ, 0 ≤ q θ) ∧ NCIC V q T D.lo D.hi ∧ NCIR V q T D.lo D.hi ∧ Integrable q D.measure ∧
    Integrable T D.measure ∧ Integrable (fun θ => θ * V (q θ)) D.measure ∧
    Integrable (fun θ => V (q θ) * ((1 - D.cdf θ) / D.dens θ)) D.measure

/-- **Model** (Tirole, p. 156). The integrand `[θV(q) − cq]f(θ) − V(q)[1 − F(θ)]` of the
integrated-by-parts profit (the "virtual surplus" at quantity `x`). -/
noncomputable def ncVirtualSurplus (D : TypeDensity) (c : ℝ) (V : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  (θ * V x - c * x) * D.dens θ - V x * (1 - D.cdf θ)

/-- **(3.13)** (Tirole, p. 155). The payment that leaves type `θ` the utility
`U(θ) = ∫_{θ̲}^{θ} V(q(u)) du`: `T(q(θ)) = θV(q(θ)) − ∫_{θ̲}^{θ} V(q(u)) du`. -/
noncomputable def ncTariff (V q : ℝ → ℝ) (lo θ : ℝ) : ℝ := θ * V (q θ) - ∫ u in lo..θ, V (q u)

/-! ### Bridges to MWG Example 23.F.1 -/

/-- **(3.9)** (Tirole, p. 155) is MWG's incentive compatibility `LinearIC` (Proposition 23.D.2)
with `v̄ = V ∘ q` and `t̄ = −T`. -/
theorem eq_3_9 {V q T : ℝ → ℝ} {lo hi : ℝ} :
    NCIC V q T lo hi ↔ LinearIC (fun θ => V (q θ)) (fun θ => -T θ) lo hi := by
  unfold NCIC LinearIC ncU ntUtil
  simp only [← sub_eq_add_neg]

/-- `U(θ)` is MWG's `ocU` with `g = V`, `e = q`, `t = −T`. -/
theorem nc_U_eq_ocU (V q T : ℝ → ℝ) (θ : ℝ) : ncU V q T θ = ocU V q (fun θ => -T θ) θ := by
  unfold ncU ntUtil ocU; ring

/-- `Πᵐ` is MWG's principal payoff with `v(q) = −cq` and `t = −T`. -/
theorem nc_profit_eq_ocPayoff (D : TypeDensity) (c : ℝ) (q T : ℝ → ℝ) :
    ncProfit D c q T = ocPayoff D (fun x => -c * x) q (fun θ => -T θ) := by
  unfold ncProfit ocPayoff
  congr 1; funext θ; ring

/-- A feasible menu is a feasible contract of MWG Example 23.F.1 (`ū = 0`). -/
theorem nc_feasible_ocFeasible {D : TypeDensity} {V q T : ℝ → ℝ} (c : ℝ)
    (h : NCFeasible D V q T) : OCFeasible D (fun x => -c * x) V 0 q (fun θ => -T θ) := by
  obtain ⟨hq, hIC, hIR, hqi, hT, hθV, hr⟩ := h
  refine ⟨hq, eq_3_9.1 hIC, fun θ hθ => ?_, hqi.const_mul (-c), hT.neg, hθV, hr⟩
  rw [← nc_U_eq_ocU]; exact hIR θ hθ

/-- On `[θ̲, θ̄]` the virtual surplus is `f(θ)(−cx + V(x)J(θ))`, `J` MWG's virtual value
`θ − (1 − F(θ))/f(θ)`. -/
theorem nc_virtualSurplus_eq (D : TypeDensity) (c : ℝ) (V : ℝ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) (x : ℝ) :
    ncVirtualSurplus D c V θ x = D.dens θ * (-c * x + V x * D.virtualValue θ) := by
  have := (D.dens_pos θ hθ).ne'
  unfold ncVirtualSurplus TypeDensity.virtualValue
  field_simp
  ring

/-- Maximising the virtual surplus over `x ≥ 0` is MWG's relaxed problem `max v(x) + g(x)J(θ)`. -/
theorem nc_argmax_iff (D : TypeDensity) (c : ℝ) (V : ℝ → ℝ) {θ x : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) :
    OCArgmax (ncVirtualSurplus D c V θ) x ↔
      OCArgmax (fun y => -c * y + V y * D.virtualValue θ) x := by
  have hd := D.dens_pos θ hθ
  unfold OCArgmax
  simp only [nc_virtualSurplus_eq D c V hθ, mul_le_mul_iff_of_pos_left hd]

/-! ### Constraints, footnote 48, (3.10)-(3.13) -/

/-- **Claim** (Tirole, p. 154). The profit as a weighted integral,
`Πᵐ = ∫_{θ̲}^{θ̄} [T(q(θ)) − cq(θ)] f(θ) dθ`. -/
theorem claim_3_5_1_2_a (D : TypeDensity) (c : ℝ) (q T : ℝ → ℝ) :
    ncProfit D c q T = ∫ θ in D.lo..D.hi, (T θ - c * q θ) * D.dens θ :=
  D.integral_eq _

/-- **(3.8)** (Tirole, p. 155). It suffices that the lowest type is willing to buy: given (3.9)
and `V(q(θ̲)) ≥ 0`, type `θ` can take type `θ̲`'s bundle and obtain
`θV(q(θ̲)) − T(q(θ̲)) ≥ (θ − θ̲)V(q(θ̲)) ≥ 0`, so (3.7) holds for all `θ`. -/
theorem eq_3_8 {V q T : ℝ → ℝ} {lo hi : ℝ} (hIC : NCIC V q T lo hi) (hlo : lo ≤ hi)
    (hV : 0 ≤ V (q lo)) (h38 : 0 ≤ ncU V q T lo) : NCIR V q T lo hi := by
  intro θ hθ
  have h1 := hIC θ hθ lo ⟨le_rfl, hlo⟩
  have h2 := mul_nonneg (sub_nonneg.2 hθ.1) hV
  unfold ncU ntUtil at *
  nlinarith

/-- **Footnote 48** (Tirole, p. 155). From (3.9), `q` is nondecreasing in `θ` (for `V` strictly
increasing on `q ≥ 0`), hence differentiable almost everywhere. -/
theorem footnote_3_48 {V q T : ℝ → ℝ} {lo hi : ℝ} (hV : StrictMonoOn V (Set.Ici 0))
    (hq : ∀ θ, 0 ≤ q θ) (hIC : NCIC V q T lo hi) :
    MonotoneOn q (Set.Icc lo hi) ∧ ∀ᵐ θ, θ ∈ Set.Ioo lo hi → DifferentiableAt ℝ q θ := by
  have hm : MonotoneOn q (Set.Icc lo hi) :=
    (oc_monotone_comp_iff hV hq).1 (eq_23_F_3.1 (eq_3_9.1 hIC)).1
  refine ⟨hm, ?_⟩
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with θ hθ hmem
  exact (hθ (Set.Ioo_subset_Icc_self hmem)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)

/-- **Footnote 48** (Tirole, p. 155), "`T` must obviously be nondecreasing in `q`": under (3.9),
with `θ̲ ≥ 0` and `V` nondecreasing on `q ≥ 0`, a type buying more pays at least as much. -/
theorem nc_tariff_le_of_quantity_le {V q T : ℝ → ℝ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hV : MonotoneOn V (Set.Ici 0)) (hq : ∀ θ, 0 ≤ q θ) (hIC : NCIC V q T lo hi)
    {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Set.Icc lo hi) (h2 : θ₂ ∈ Set.Icc lo hi) (hq12 : q θ₁ ≤ q θ₂) :
    T θ₁ ≤ T θ₂ := by
  have h := hIC θ₁ h1 θ₂ h2
  have hVle := hV (Set.mem_Ici.2 (hq θ₁)) (Set.mem_Ici.2 (hq θ₂)) hq12
  have := mul_le_mul_of_nonneg_left hVle (hlo.trans h1.1)
  unfold ncU ntUtil at h
  linarith

/-- **Footnote 48** (Tirole, p. 155), for the payment: under (3.9), with `θ̲ ≥ 0` and `V`
strictly increasing on `q ≥ 0`, the payment `T(q(θ))` is nondecreasing in `θ`, hence
differentiable almost everywhere. -/
theorem footnote_3_48_tariff {V q T : ℝ → ℝ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hV : StrictMonoOn V (Set.Ici 0)) (hq : ∀ θ, 0 ≤ q θ) (hIC : NCIC V q T lo hi) :
    MonotoneOn T (Set.Icc lo hi) ∧ ∀ᵐ θ, θ ∈ Set.Ioo lo hi → DifferentiableAt ℝ T θ := by
  have hqm := (footnote_3_48 hV hq hIC).1
  have hm : MonotoneOn T (Set.Icc lo hi) := fun a ha b hb hab =>
    nc_tariff_le_of_quantity_le hlo hV.monotoneOn hq hIC ha hb (hqm ha hb hab)
  refine ⟨hm, ?_⟩
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with θ hθ hmem
  exact (hθ (Set.Ioo_subset_Icc_self hmem)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)

/-- **(3.10)** (Tirole, p. 155). With a tariff function `T(·)` of the quantity, if the
schedule `q(·)` and `T(·)` are differentiable (at `θ` and `q(θ)`) and `q'(θ) ≠ 0`, the
incentive constraint at an interior `θ` gives `θV'(q(θ)) − T'(q(θ)) = 0`. -/
theorem eq_3_10 {V q Tf : ℝ → ℝ} {lo hi θ q' v τ : ℝ}
    (hIC : NCIC V q (fun x => Tf (q x)) lo hi) (hθ : θ ∈ Set.Ioo lo hi)
    (hq : HasDerivAt q q' θ) (hq' : q' ≠ 0) (hV : HasDerivAt V v (q θ))
    (hT : HasDerivAt Tf τ (q θ)) : θ * v - τ = 0 := by
  have hmax : IsLocalMax (fun x => θ * V (q x) - Tf (q x)) θ := by
    filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with x hx
    exact hIC θ (Set.Ioo_subset_Icc_self hθ) x hx
  have hd : HasDerivAt (fun x => θ * V (q x) - Tf (q x)) ((θ * v - τ) * q') θ := by
    exact (((hV.comp θ hq).const_mul θ).sub (hT.comp θ hq)).congr_deriv (by ring)
  rcases mul_eq_zero.1 (hmax.hasDerivAt_eq_zero hd) with h | h
  · exact h
  · exact absurd h hq'

/-- **(3.11)** (Tirole, p. 155). With `α` the inverse of the quantity function
(`α(q(θ)) = θ`), (3.10) reads `T'(q) = α(q)V'(q)` at `q = q(θ)`. -/
theorem eq_3_11 {V q Tf α : ℝ → ℝ} {lo hi θ q' v τ : ℝ}
    (hIC : NCIC V q (fun x => Tf (q x)) lo hi) (hθ : θ ∈ Set.Ioo lo hi)
    (hq : HasDerivAt q q' θ) (hq' : q' ≠ 0) (hV : HasDerivAt V v (q θ))
    (hT : HasDerivAt Tf τ (q θ)) (hα : α (q θ) = θ) : τ = α (q θ) * v := by
  have := eq_3_10 hIC hθ hq hq' hV hT
  rw [hα]; linarith

/-- **Claim** (Tirole, p. 155), `U(θ) = max_{θ̂} [θV(q(θ̂)) − T(q(θ̂))]`: as a maximum of affine
functions of `θ`, `U` is convex on `[θ̲, θ̄]` under (3.9). -/
theorem nc_U_convexOn {V q T : ℝ → ℝ} {lo hi : ℝ} (hIC : NCIC V q T lo hi) :
    ConvexOn ℝ (Set.Icc lo hi) (ncU V q T) := by
  refine ⟨convex_Icc lo hi, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Set.Icc lo hi := convex_Icc lo hi hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (hIC x hx _ hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hIC y hy _ hz) hb
  simp only [smul_eq_mul] at h1 h2 ⊢
  unfold ncU ntUtil at h1 h2 ⊢
  have e : (a * x + b * y) * V (q (a * x + b * y)) - T (a * x + b * y) =
      a * (x * V (q (a * x + b * y)) - T (a * x + b * y)) +
        b * (y * V (q (a * x + b * y)) - T (a * x + b * y)) := by
    rw [← sub_eq_zero]; linear_combination (T (a * x + b * y)) * hab
  rw [e]
  linarith

/-- **(3.12)** (Tirole, p. 155), the envelope theorem: under (3.9), at every interior `θ` where
`U` is differentiable, `U'(θ) = V(q(θ))`. -/
theorem eq_3_12 {V q T : ℝ → ℝ} {lo hi θ d : ℝ} (hIC : NCIC V q T lo hi)
    (hθ : θ ∈ Set.Ioo lo hi) (hU : HasDerivAt (ncU V q T) d θ) : d = V (q θ) := by
  have hmin : IsLocalMin (fun x => ncU V q T x - x * V (q θ)) θ := by
    filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with x hx
    have := hIC x hx θ (Set.Ioo_subset_Icc_self hθ)
    simp only [ncU, ntUtil] at this ⊢
    linarith
  have hd : HasDerivAt (fun x => ncU V q T x - x * V (q θ)) (d - 1 * V (q θ)) θ :=
    hU.sub ((hasDerivAt_id' θ).mul_const _)
  have := hmin.hasDerivAt_eq_zero hd
  linarith

/-- **(3.12)** (Tirole, p. 155), almost everywhere: under (3.9) and `V(q(θ)) ≥ 0`, `U` is
nondecreasing, hence differentiable almost everywhere, and `U'(θ) = V(q(θ))` for almost every
interior `θ`. -/
theorem eq_3_12_ae {V q T : ℝ → ℝ} {lo hi : ℝ} (hIC : NCIC V q T lo hi)
    (hV : ∀ θ ∈ Set.Icc lo hi, 0 ≤ V (q θ)) :
    ∀ᵐ θ, θ ∈ Set.Ioo lo hi → HasDerivAt (ncU V q T) (V (q θ)) θ := by
  have hm : MonotoneOn (ncU V q T) (Set.Icc lo hi) := by
    intro x hx y hy hxy
    have h1 := hIC y hy x hx
    have h2 := mul_nonneg (sub_nonneg.2 hxy) (hV x hx)
    unfold ncU ntUtil at *
    nlinarith
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with θ hθ hmem
  have hd := (hθ (Set.Ioo_subset_Icc_self hmem)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)
  have := eq_3_12 hIC hmem hd.hasDerivAt
  rw [← this]
  exact hd.hasDerivAt

/-- **(3.12)-(3.13)** (Tirole, p. 155), necessity and sufficiency (MWG (23.F.3)): the menu
satisfies (3.9) iff `V(q(·))` is nondecreasing and `U(θ) = U(θ̲) + ∫_{θ̲}^{θ} V(q(u)) du`. -/
theorem eq_3_13_iff {V q T : ℝ → ℝ} {lo hi : ℝ} :
    NCIC V q T lo hi ↔ MonotoneOn (fun θ => V (q θ)) (Set.Icc lo hi) ∧
      ∀ θ ∈ Set.Icc lo hi, ncU V q T θ = ncU V q T lo + ∫ u in lo..θ, V (q u) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := eq_23_F_3.1 (eq_3_9.1 h)
    exact ⟨h1, fun θ hθ => by simpa only [nc_U_eq_ocU] using h2 θ hθ⟩
  · rintro ⟨h1, h2⟩
    refine eq_3_9.2 (eq_23_F_3.2 ⟨h1, fun θ hθ => ?_⟩)
    simpa only [nc_U_eq_ocU] using h2 θ hθ

/-- **(3.13)** (Tirole, p. 155). Under (3.9) and `U(θ̲) = 0`,
`U(θ) = ∫_{θ̲}^{θ} V(q(u)) du`. -/
theorem eq_3_13 {V q T : ℝ → ℝ} {lo hi : ℝ} (hIC : NCIC V q T lo hi)
    (h0 : ncU V q T lo = 0) : ∀ θ ∈ Set.Icc lo hi, ncU V q T θ = ∫ u in lo..θ, V (q u) := by
  intro θ hθ
  rw [(eq_3_13_iff.1 hIC).2 θ hθ, h0, zero_add]

/-- **Claim** (Tirole, p. 155), "use is made of the individual rationality constraint
(`U(θ̲) = 0`)": a profit-maximising feasible menu leaves the lowest type no surplus (otherwise
raise every payment by `U(θ̲)`), given `V ≥ 0` on `q ≥ 0`. -/
theorem nc_U_lo_eq_zero (D : TypeDensity) {c : ℝ} {V q T : ℝ → ℝ}
    (hV0 : ∀ x, 0 ≤ x → 0 ≤ V x) (hf : NCFeasible D V q T)
    (hopt : ∀ q' T', NCFeasible D V q' T' → ncProfit D c q' T' ≤ ncProfit D c q T) :
    ncU V q T D.lo = 0 := by
  have := D.isProbabilityMeasure
  obtain ⟨hq, hIC, hIR, hqi, hT, hθV, hr⟩ := hf
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  by_contra hne
  have hpos : 0 < ncU V q T D.lo := lt_of_le_of_ne (hIR _ hlo) (Ne.symm hne)
  set δ := ncU V q T D.lo with hδ
  have hfeas : NCFeasible D V q (fun θ => T θ + δ) := by
    refine ⟨hq, fun θ hθ θh hθh => ?_, fun θ hθ => ?_, hqi, hT.add (integrable_const _), hθV,
      hr⟩
    · have := hIC θ hθ θh hθh
      unfold ncU ntUtil at this ⊢
      linarith
    · have h1 := hIC θ hθ D.lo hlo
      have h2 := mul_nonneg (sub_nonneg.2 hθ.1) (hV0 _ (hq D.lo))
      simp only [ncU, ntUtil, hδ] at h1 h2 ⊢
      nlinarith
  have h := hopt q _ hfeas
  unfold ncProfit at h
  have e : ∫ θ, (T θ + δ - c * q θ) ∂D.measure = ∫ θ, (T θ - c * q θ) ∂D.measure + δ := by
    have e1 : ∫ θ, ((T θ - c * q θ) + δ) ∂D.measure =
        ∫ θ, (T θ - c * q θ) ∂D.measure + ∫ _θ, δ ∂D.measure :=
      integral_add (hT.sub (hqi.const_mul c)) (integrable_const δ)
    rw [integral_const, probReal_univ, one_smul] at e1
    rw [← e1]
    congr 1; funext θ; ring
  rw [e] at h
  linarith

/-- **Footnote 50** (Tirole, p. 155). The two-type analogue of (3.13): at an optimal two-type
menu, `U(θ₁) = 0` and `U(θ₂) = U(θ₁) + (θ₂ − θ₁)V(q(θ₁))` (`claim_3_5_1_1_c`). -/
theorem footnote_3_50 {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁) (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ntUtil V θ₁ q₁ T₁ = 0 ∧
      ntUtil V θ₂ q₂ T₂ = ntUtil V θ₁ q₁ T₁ + (θ₂ - θ₁) * V q₁ := by
  obtain ⟨e1, -, e3⟩ := claim_3_5_1_1_c hl0 hl1 h12 hV1 h
  exact ⟨e1, by rw [e1, e3, zero_add]⟩

/-! ### The optimal schedule (p. 156) -/

/-- **Claim** (Tirole, p. 156). For an incentive-compatible menu with `U(θ̲) = 0`,
`T(q(θ)) = θV(q(θ)) − U(θ)` and
`Πᵐ = ∫_{θ̲}^{θ̄} (θV(q(θ)) − ∫_{θ̲}^{θ} V(q(u)) du − cq(θ)) f(θ) dθ`. -/
theorem claim_3_5_1_2_b (D : TypeDensity) (c : ℝ) {V q T : ℝ → ℝ}
    (hIC : NCIC V q T D.lo D.hi) (h0 : ncU V q T D.lo = 0) :
    ncProfit D c q T = ∫ θ in D.lo..D.hi,
      (θ * V (q θ) - (∫ u in D.lo..θ, V (q u)) - c * q θ) * D.dens θ := by
  rw [claim_3_5_1_2_a]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le D.lo_lt_hi.le] at hθ
  have := eq_3_13 hIC h0 θ hθ
  unfold ncU ntUtil at this
  rw [show T θ = θ * V (q θ) - ∫ u in D.lo..θ, V (q u) by linarith]

/-- **Claim** (Tirole, p. 156), integrating by parts: for a feasible menu with `U(θ̲) = 0`,
`Πᵐ = ∫_{θ̲}^{θ̄} {[θV(q(θ)) − cq(θ)] f(θ) − V(q(θ))[1 − F(θ)]} dθ` (via MWG (23.F.4), whose
Fubini argument needs no differentiability). -/
theorem claim_3_5_1_2_c (D : TypeDensity) (c : ℝ) {V q T : ℝ → ℝ} (h : NCFeasible D V q T)
    (h0 : ncU V q T D.lo = 0) :
    ncProfit D c q T = ∫ θ in D.lo..D.hi, ncVirtualSurplus D c V θ (q θ) := by
  obtain ⟨-, hIC, -, hqi, hT, hθV, hr⟩ := h
  rw [nc_profit_eq_ocPayoff, eq_23_F_4 (v := fun x => -c * x) D (eq_3_9.1 hIC)
    (hqi.const_mul (-c)) hT.neg hθV hr, ← nc_U_eq_ocU, h0, sub_zero, D.integral_eq]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le D.lo_lt_hi.le] at hθ
  rw [nc_virtualSurplus_eq D c V hθ]
  ring

/-- **Footnote 51** (Tirole, p. 156). In the integration by parts `−[1 − F(θ)]` is taken as the
integral of `f(θ)dθ`: `−[1 − F(θ)] − (−[1 − F(θ̲)]) = ∫_{θ̲}^{θ} f`, and the boundary term
vanishes at `θ̄`: `−[1 − F(θ̄)] = 0`. -/
theorem footnote_3_51 (D : TypeDensity) (θ : ℝ) :
    -(1 - D.cdf θ) - -(1 - D.cdf D.lo) = ∫ s in D.lo..θ, D.dens s ∧ -(1 - D.cdf D.hi) = 0 := by
  have h0 : D.cdf D.lo = 0 := intervalIntegral.integral_same
  have h1 : D.cdf D.hi = 1 := D.integral_dens
  refine ⟨?_, by rw [h1]; ring⟩
  rw [h0]
  change _ = D.cdf θ
  ring

/-- **Claim** (Tirole, p. 156), the main sufficiency theorem. Let `q ≥ 0` maximise the virtual
surplus `[θV(q) − cq]f(θ) − V(q)[1 − F(θ)]` pointwise for every `θ`, with `V(q(·))`
nondecreasing and `V(q(θ)) ≥ 0`, and define `T` by (3.13) (`U(θ̲) = 0`). Then (given the
integrability of `q`, `T`, `θV(q)` and `V(q)(1 − F)/f`) the menu is incentive compatible,
individually rational, leaves `U(θ̲) = 0`, and maximises `Πᵐ` among all feasible menus. -/
theorem claim_3_5_1_2_d (D : TypeDensity) (c : ℝ) {V q : ℝ → ℝ} (hq : ∀ θ, 0 ≤ q θ)
    (hmono : MonotoneOn (fun θ => V (q θ)) (Set.Icc D.lo D.hi))
    (hV : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ V (q θ))
    (hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (ncVirtualSurplus D c V θ) (q θ))
    (hqi : Integrable q D.measure) (hTi : Integrable (ncTariff V q D.lo) D.measure)
    (hθV : Integrable (fun θ => θ * V (q θ)) D.measure)
    (hr : Integrable (fun θ => V (q θ) * ((1 - D.cdf θ) / D.dens θ)) D.measure) :
    NCFeasible D V q (ncTariff V q D.lo) ∧ ncU V q (ncTariff V q D.lo) D.lo = 0 ∧
      ∀ q' T', NCFeasible D V q' T' →
        ncProfit D c q' T' ≤ ncProfit D c q (ncTariff V q D.lo) := by
  have hU : ∀ θ, ncU V q (ncTariff V q D.lo) θ = ∫ u in D.lo..θ, V (q u) := by
    intro θ; unfold ncU ntUtil ncTariff; ring
  have hIC : NCIC V q (ncTariff V q D.lo) D.lo D.hi := by
    refine eq_3_13_iff.2 ⟨hmono, fun θ _ => ?_⟩
    rw [hU, hU, intervalIntegral.integral_same, zero_add]
  have hIR : NCIR V q (ncTariff V q D.lo) D.lo D.hi := by
    intro θ hθ
    rw [hU]
    exact intervalIntegral.integral_nonneg hθ.1 fun u hu => hV u ⟨hu.1, hu.2.trans hθ.2⟩
  have hfeas : NCFeasible D V q (ncTariff V q D.lo) := ⟨hq, hIC, hIR, hqi, hTi, hθV, hr⟩
  have h0 : ncU V q (ncTariff V q D.lo) D.lo = 0 := by rw [hU, intervalIntegral.integral_same]
  refine ⟨hfeas, h0, fun q' T' h' => ?_⟩
  rw [nc_profit_eq_ocPayoff, nc_profit_eq_ocPayoff]
  exact example_23_F_1 D (nc_feasible_ocFeasible c hfeas) (by rw [← nc_U_eq_ocU]; exact h0)
    (fun θ hθ => (nc_argmax_iff D c V hθ).1 (hmax θ hθ)) (nc_feasible_ocFeasible c h')

/-- **Claim** (Tirole, p. 156), "the maximization of `Πᵐ` ... requires that the term under the
integral be maximized with respect to `q(θ)` for all `θ`", in its precise (almost everywhere)
form: when a schedule `q*` as in `claim_3_5_1_2_d` exists and `V ≥ 0` on `q ≥ 0`, every optimal
feasible menu maximises the virtual surplus at almost every type. -/
theorem claim_3_5_1_2_d_necessity (D : TypeDensity) (c : ℝ) {V qs q T : ℝ → ℝ}
    (hV0 : ∀ x, 0 ≤ x → 0 ≤ V x) (hqs : ∀ θ, 0 ≤ qs θ)
    (hmono : MonotoneOn (fun θ => V (qs θ)) (Set.Icc D.lo D.hi))
    (hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (ncVirtualSurplus D c V θ) (qs θ))
    (hqi : Integrable qs D.measure) (hTi : Integrable (ncTariff V qs D.lo) D.measure)
    (hθV : Integrable (fun θ => θ * V (qs θ)) D.measure)
    (hr : Integrable (fun θ => V (qs θ) * ((1 - D.cdf θ) / D.dens θ)) D.measure)
    (hf : NCFeasible D V q T)
    (hopt : ∀ q' T', NCFeasible D V q' T' → ncProfit D c q' T' ≤ ncProfit D c q T) :
    ∀ᵐ θ ∂D.measure, OCArgmax (ncVirtualSurplus D c V θ) (q θ) := by
  obtain ⟨hfs, h0s, hopts⟩ := claim_3_5_1_2_d D c hqs hmono (fun θ _ => hV0 _ (hqs θ)) hmax hqi
    hTi hθV hr
  have h0 := nc_U_lo_eq_zero D hV0 hf hopt
  have heq := le_antisymm (hopts q T hf) (hopt _ _ hfs)
  obtain ⟨hq, hIC, -, hqi', hT', hθV', hr'⟩ := hf
  obtain ⟨-, hICs, -, -, -, -, -⟩ := hfs
  have hae : ∀ᵐ θ ∂D.measure, θ ∈ Set.Icc D.lo D.hi := mem_ae_iff.2 D.measure_compl_Icc
  rw [nc_profit_eq_ocPayoff, nc_profit_eq_ocPayoff,
    eq_23_F_4 (v := fun x => -c * x) D (eq_3_9.1 hIC) (hqi'.const_mul (-c)) hT'.neg hθV' hr',
    eq_23_F_4 (v := fun x => -c * x) D (eq_3_9.1 hICs) (hqi.const_mul (-c)) hTi.neg hθV hr,
    ← nc_U_eq_ocU, ← nc_U_eq_ocU, h0, h0s, sub_zero, sub_zero] at heq
  have hle : (fun θ => -c * q θ + V (q θ) * D.virtualValue θ) ≤ᵐ[D.measure]
      fun θ => -c * qs θ + V (qs θ) * D.virtualValue θ := by
    filter_upwards [hae] with θ hθ
    exact ((nc_argmax_iff D c V hθ).1 (hmax θ hθ)).2 (q θ) (hq θ)
  have he := (integral_eq_iff_of_ae_le
    (oc_integrable_vJ (v := fun x => -c * x) D (hqi'.const_mul (-c)) hθV' hr')
    (oc_integrable_vJ (v := fun x => -c * x) D (hqi.const_mul (-c)) hθV hr) hle).1 heq
  filter_upwards [he, hae] with θ he hθ
  refine (nc_argmax_iff D c V hθ).2 ⟨hq θ, fun y hy => ?_⟩
  have := ((nc_argmax_iff D c V hθ).1 (hmax θ hθ)).2 y hy
  simp only at he this ⊢
  linarith

/-- **(3.14)** (Tirole, p. 156). If `x > 0` maximises the virtual surplus at `θ` and `V` has
derivative `V'(x)` there, then `θV'(x) = c + ((1 − F(θ))/f(θ))V'(x)`. -/
theorem eq_3_14 (D : TypeDensity) {c : ℝ} {V : ℝ → ℝ} {θ x v : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) (hx : 0 < x) (hv : HasDerivAt V v x)
    (hmax : OCArgmax (ncVirtualSurplus D c V θ) x) :
    θ * v = c + (1 - D.cdf θ) / D.dens θ * v := by
  have hd := D.dens_pos θ hθ
  unfold OCArgmax ncVirtualSurplus at hmax
  have hloc : IsLocalMax (fun y => (θ * V y - c * y) * D.dens θ - V y * (1 - D.cdf θ)) x :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy => hmax.2 y (le_of_lt hy)
  have hder : HasDerivAt (fun y => (θ * V y - c * y) * D.dens θ - V y * (1 - D.cdf θ))
      ((θ * v - c * 1) * D.dens θ - v * (1 - D.cdf θ)) x :=
    (((hv.const_mul θ).sub ((hasDerivAt_id' x).const_mul c)).mul_const (D.dens θ)).sub
      (hv.mul_const (1 - D.cdf θ))
  have h0 := hloc.hasDerivAt_eq_zero hder
  have h1 : (1 - D.cdf θ) / D.dens θ * v = θ * v - c := by
    rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
    linear_combination (-1 : ℝ) * h0
  linarith

/-- **Claim** (Tirole, p. 156). Under (3.14) with `V'(q(θ)) > 0`, the marginal willingness to pay
exceeds marginal cost, `θV'(q(θ)) > c`, except for the highest type, where `θ̄V'(q(θ̄)) = c`. -/
theorem claim_3_5_1_2_e (D : TypeDensity) {c θ v : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi)
    (hv : 0 < v) (h : θ * v = c + (1 - D.cdf θ) / D.dens θ * v) :
    (θ < D.hi → c < θ * v) ∧ (θ = D.hi → θ * v = c) := by
  refine ⟨fun hlt => ?_, fun he => ?_⟩
  · have := mul_pos (div_pos (oc_one_sub_cdf_pos D hθ hlt) (D.dens_pos θ hθ)) hv
    linarith
  · have h1 : D.cdf D.hi = 1 := D.integral_dens
    rw [he, h1] at h
    rw [he]
    norm_num at h
    exact h

/-- **Claim** (Tirole, p. 156), "the monopolist induces consumers to purchase a suboptimal
quantity": with `V` strictly increasing on `q ≥ 0`, for `θ < θ̄` a maximiser `x` of the virtual
surplus is at most the socially optimal quantity `y` (the type's demand at price `c`), strictly
when `x > 0` and `V'(x) > 0`. -/
theorem claim_3_5_1_2_f (D : TypeDensity) {c : ℝ} {V : ℝ → ℝ}
    (hV : StrictMonoOn V (Set.Ici 0)) {θ x y : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi)
    (hlt : θ < D.hi) (hx : OCArgmax (ncVirtualSurplus D c V θ) x)
    (hy : IsTypeDemand V θ c y) :
    x ≤ y ∧ ∀ v, 0 < x → HasDerivAt V v x → 0 < v → x < y := by
  have e : (fun e => -c * e + V e * θ) = typeNetSurplus V θ c := by
    funext e; unfold typeNetSurplus; ring
  have hy' : OCArgmax (fun e => -c * e + V e * θ) y := by rw [e]; exact hy
  have hle := example_23_F_1_le_firstBest (v := fun e => -c * e) D hV hθ hlt
    ((nc_argmax_iff D c V hθ).1 hx) hy'
  refine ⟨hle, fun v hx0 hv hvpos => lt_of_le_of_ne hle fun hxy => ?_⟩
  have h1 := eq_3_14 D hθ hx0 hv hx
  subst hxy
  have h2 := nt_demand_foc hv hx0 hy
  have := mul_pos (div_pos (oc_one_sub_cdf_pos D hθ hlt) (D.dens_pos θ hθ)) hvpos
  linarith

/-- **(3.15)** (Tirole, p. 156). With the marginal price `p = T'(q(θ)) = θV'(q(θ))` (consumer
optimisation, (3.10)), (3.14) becomes `(p − c)/p = (1 − F(θ))/(θf(θ))` (for `θ > 0`,
`V'(q(θ)) > 0`). -/
theorem eq_3_15 (D : TypeDensity) {c θ v p : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) (hθ0 : 0 < θ)
    (hv : 0 < v) (hp : p = θ * v) (h : θ * v = c + (1 - D.cdf θ) / D.dens θ * v) :
    (p - c) / p = (1 - D.cdf θ) / (θ * D.dens θ) := by
  have hd := (D.dens_pos θ hθ).ne'
  subst hp
  rw [show θ * v - c = (1 - D.cdf θ) / D.dens θ * v by linarith]
  field_simp

/-- **Claim** (Tirole, p. 156). If the hazard rate `f/(1 − F)` is nondecreasing on `[θ̲, θ̄)`,
then `(1 − F)/f` is nonincreasing on `[θ̲, θ̄]` and `θ − (1 − F(θ))/f(θ)` is strictly
increasing. -/
theorem claim_3_5_1_2_g (D : TypeDensity)
    (hhaz : MonotoneOn (fun θ => D.dens θ / (1 - D.cdf θ)) (Set.Ico D.lo D.hi)) :
    AntitoneOn (fun θ => (1 - D.cdf θ) / D.dens θ) (Set.Icc D.lo D.hi) ∧
      StrictMonoOn D.virtualValue (Set.Icc D.lo D.hi) := by
  have hanti : AntitoneOn (fun θ => (1 - D.cdf θ) / D.dens θ) (Set.Icc D.lo D.hi) := by
    intro a ha b hb hab
    simp only
    rcases eq_or_lt_of_le hb.2 with hbe | hblt
    · have h1 : D.cdf D.hi = 1 := D.integral_dens
      rw [hbe, h1, sub_self, zero_div]
      exact div_nonneg (oc_one_sub_cdf_nonneg D ha) (D.dens_pos a ha).le
    · have halt : a < D.hi := lt_of_le_of_lt hab hblt
      have h := hhaz ⟨ha.1, halt⟩ ⟨hb.1, hblt⟩ hab
      simp only at h
      rw [← inv_div (D.dens b), ← inv_div (D.dens a)]
      exact inv_anti₀ (div_pos (D.dens_pos a ha) (oc_one_sub_cdf_pos D ha halt)) h
  refine ⟨hanti, fun a ha b hb hab => ?_⟩
  have := hanti ha hb hab.le
  simp only at this
  simp only [TypeDensity.virtualValue]
  linarith

/-- **Claim** (Tirole, p. 156), "any distribution with nondecreasing density" has a
nondecreasing hazard rate `f/(1 − F)` on `[θ̲, θ̄)`. -/
theorem claim_3_5_1_2_h (D : TypeDensity) (hf : MonotoneOn D.dens (Set.Icc D.lo D.hi)) :
    MonotoneOn (fun θ => D.dens θ / (1 - D.cdf θ)) (Set.Ico D.lo D.hi) := by
  intro a ha b hb hab
  have ha' : a ∈ Set.Icc D.lo D.hi := Set.Ico_subset_Icc_self ha
  have hb' : b ∈ Set.Icc D.lo D.hi := Set.Ico_subset_Icc_self hb
  have hFa := oc_one_sub_cdf_pos D ha' ha.2
  have hFb := oc_one_sub_cdf_pos D hb' hb.2
  have hsplit : D.cdf b = D.cdf a + ∫ s in a..b, D.dens s :=
    (intervalIntegral.integral_add_adjacent_intervals D.integrable_dens.intervalIntegrable
      D.integrable_dens.intervalIntegrable).symm
  have hI : 0 ≤ ∫ s in a..b, D.dens s :=
    intervalIntegral.integral_nonneg hab fun s _ => D.dens_nonneg s
  have hfab := hf ha' hb' hab
  have key : D.dens b * (1 - D.cdf a) =
      D.dens b * (1 - D.cdf b) + D.dens b * ∫ s in a..b, D.dens s := by rw [hsplit]; ring
  simp only
  rw [div_le_div_iff₀ hFa hFb]
  linarith [mul_le_mul_of_nonneg_right hfab hFb.le, mul_nonneg (D.dens_nonneg b) hI]

/-- **Claim** (Tirole, p. 156): the uniform distribution has a nondecreasing hazard rate. -/
theorem claim_3_5_1_2_h_uniform {a b : ℝ} (h : a < b) :
    MonotoneOn (fun θ => (uniformDensity a b h).dens θ / (1 - (uniformDensity a b h).cdf θ))
      (Set.Ico a b) := by
  refine claim_3_5_1_2_h (uniformDensity a b h) fun x hx y hy _ => le_of_eq ?_
  change (Set.Icc a b).indicator (fun _ => (b - a)⁻¹) x =
    (Set.Icc a b).indicator (fun _ => (b - a)⁻¹) y
  rw [Set.indicator_of_mem (show x ∈ Set.Icc a b from hx),
    Set.indicator_of_mem (show y ∈ Set.Icc a b from hy)]

/-- **Claim** (Tirole, p. 156), "from equation 3.14 ... `q(θ)` increases with `θ`": with a
nondecreasing hazard rate and `V` strictly increasing on `q ≥ 0`, any pointwise maximiser of the
virtual surplus is nondecreasing in `θ` (monotone comparative statics, MWG `oc_maximizer_mono`). -/
theorem claim_3_5_1_2_i (D : TypeDensity) {c : ℝ} {V q : ℝ → ℝ}
    (hV : StrictMonoOn V (Set.Ici 0))
    (hhaz : MonotoneOn (fun θ => D.dens θ / (1 - D.cdf θ)) (Set.Ico D.lo D.hi))
    (hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (ncVirtualSurplus D c V θ) (q θ)) :
    MonotoneOn q (Set.Icc D.lo D.hi) := by
  have hJ := (claim_3_5_1_2_g D hhaz).2
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact oc_maximizer_mono (v := fun x => -c * x) hV (hJ ha hb h)
      ((nc_argmax_iff D c V ha).1 (hmax a ha)) ((nc_argmax_iff D c V hb).1 (hmax b hb))

/-- **Footnote 52** (Tirole, p. 156). With `U(θ, θ̂) = θV(q(θ̂)) − T(q(θ̂))` and the first-order
condition (3.10) at every type, `∂U/∂θ̂(θ, x) = (θ − x)V'(q(x))q'(x)`; in particular
`∂²U/∂θ∂θ̂ = V'(q)q' ≥ 0` when `q` is nondecreasing. -/
theorem footnote_3_52_cross {V q Tf V' T' : ℝ → ℝ} {θ x q'x : ℝ}
    (hq : HasDerivAt q q'x x) (hV : HasDerivAt V (V' (q x)) (q x))
    (hT : HasDerivAt Tf (T' (q x)) (q x)) (hfoc : x * V' (q x) = T' (q x)) :
    HasDerivAt (fun y => θ * V (q y) - Tf (q y)) ((θ - x) * (V' (q x) * q'x)) x := by
  refine (((hV.comp x hq).const_mul θ).sub (hT.comp x hq)).congr_deriv ?_
  rw [← hfoc]; ring

/-- **Footnote 52** (Tirole, p. 156), the global argument: if `q` is differentiable and
nondecreasing (`q' ≥ 0`), `V' ≥ 0`, and the first-order condition (3.10)
`θV'(q(θ)) = T'(q(θ))` holds at every type, then the tariff `T(·)` satisfies all the incentive
constraints (3.9), not only the local ones. -/
theorem footnote_3_52 {V q Tf V' T' q' : ℝ → ℝ} {lo hi : ℝ}
    (hq : ∀ x ∈ Set.Icc lo hi, HasDerivAt q (q' x) x) (hV : ∀ y, HasDerivAt V (V' y) y)
    (hT : ∀ y, HasDerivAt Tf (T' y) y) (hfoc : ∀ x ∈ Set.Icc lo hi, x * V' (q x) = T' (q x))
    (hV' : ∀ x ∈ Set.Icc lo hi, 0 ≤ V' (q x)) (hq' : ∀ x ∈ Set.Icc lo hi, 0 ≤ q' x) :
    NCIC V q (fun x => Tf (q x)) lo hi := by
  intro θ hθ θh hθh
  have hder : ∀ x ∈ Set.Icc lo hi, HasDerivAt (fun y => θ * V (q y) - Tf (q y))
      ((θ - x) * (V' (q x) * q' x)) x := fun x hx =>
    footnote_3_52_cross (hq x hx) (hV (q x)) (hT (q x)) (hfoc x hx)
  have hcont : ContinuousOn (fun y => θ * V (q y) - Tf (q y)) (Set.Icc lo hi) :=
    fun x hx => (hder x hx).continuousAt.continuousWithinAt
  change θ * V (q θh) - Tf (q θh) ≤ θ * V (q θ) - Tf (q θ)
  rcases le_total θ θh with h | h
  · have hanti : AntitoneOn (fun y => θ * V (q y) - Tf (q y)) (Set.Icc θ hi) := by
      have hsub : Set.Icc θ hi ⊆ Set.Icc lo hi := Set.Icc_subset_Icc_left hθ.1
      refine antitoneOn_of_deriv_nonpos (convex_Icc θ hi) (hcont.mono hsub) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hder x (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' := hsub (Set.Ioo_subset_Icc_self hx)
        rw [(hder x hx').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1])
          (mul_nonneg (hV' x hx') (hq' x hx'))
    exact hanti ⟨le_rfl, hθ.2⟩ ⟨h, hθh.2⟩ h
  · have hmono : MonotoneOn (fun y => θ * V (q y) - Tf (q y)) (Set.Icc lo θ) := by
      have hsub : Set.Icc lo θ ⊆ Set.Icc lo hi := Set.Icc_subset_Icc_right hθ.2
      refine monotoneOn_of_deriv_nonneg (convex_Icc lo θ) (hcont.mono hsub) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hder x (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' := hsub (Set.Ioo_subset_Icc_self hx)
        rw [(hder x hx').deriv]
        exact mul_nonneg (by linarith [hx.2]) (mul_nonneg (hV' x hx') (hq' x hx'))
    exact hmono ⟨hθh.1, h⟩ ⟨hθ.1, le_rfl⟩ h

/-! ### Instance: uniform types on `[2, 3]` and `V = quadV` -/

/-- The schedule of the instance, `q(θ) = 1 − c/(2θ − 3)` on `[2, 3]` (the denominator is
floored at `1`, which keeps `q` continuous and nonnegative on `ℝ`). -/
noncomputable def ncQuadQ (c θ : ℝ) : ℝ := 1 - c / max 1 (2 * θ - 3)

/-- The instance schedule is continuous. -/
theorem ncQuadQ_continuous (c : ℝ) : Continuous (ncQuadQ c) :=
  continuous_const.sub (continuous_const.div (continuous_const.max
    ((continuous_const.mul continuous_id).sub continuous_const))
    fun _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')

/-- On `[2, 3]`, `q(θ) = 1 − c/(2θ − 3)`. -/
theorem ncQuadQ_of_mem {c θ : ℝ} (hθ : θ ∈ Set.Icc (2 : ℝ) 3) :
    ncQuadQ c θ = 1 - c / (2 * θ - 3) := by
  unfold ncQuadQ; rw [max_eq_right (by linarith [hθ.1])]

/-- The rent of the instance in closed form:
`∫_2^θ V(q(u)) du = (θ − 2)/2 + (c²/4)(1/(2θ − 3) − 1)` for `θ ∈ [2, 3]`. -/
theorem nc_quad_integral {c θ : ℝ} (hθ : θ ∈ Set.Icc (2 : ℝ) 3) :
    ∫ u in (2 : ℝ)..θ, quadV (ncQuadQ c u) = (θ - 2) / 2 + c ^ 2 / 4 * (1 / (2 * θ - 3) - 1) := by
  have hG : ∀ u, 1 ≤ 2 * u - 3 → HasDerivAt (fun u => u / 2 + c ^ 2 / 4 * (2 * u - 3)⁻¹)
      (quadV (1 - c / (2 * u - 3))) u := by
    intro u hu
    have hne : 2 * u - 3 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u => 2 * u - 3) (2 * 1) u :=
      ((hasDerivAt_id' u).const_mul 2).sub_const 3
    refine (((hasDerivAt_id' u).div_const 2).add ((h1.inv hne).const_mul (c ^ 2 / 4))).congr_deriv
      ?_
    unfold quadV
    field_simp
    ring
  have hint : IntervalIntegrable (fun u => quadV (ncQuadQ c u)) volume 2 θ :=
    (quadV_differentiable.continuous.comp (ncQuadQ_continuous c)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
    (f := fun u => u / 2 + c ^ 2 / 4 * (2 * u - 3)⁻¹)
    (fun u hu => (hG u (by linarith [hu.1])).continuousAt.continuousWithinAt)
    (fun u hu => by
      rw [ncQuadQ_of_mem ⟨hu.1.le, hu.2.le.trans hθ.2⟩]
      exact hG u (by linarith [hu.1])) hint]
  norm_num
  ring

/-- **Claim** (Tirole, §3.5.1.2, pp. 155-156), a concrete instance of the sufficiency theorem
`claim_3_5_1_2_d`: `θ` uniform on `[2, 3]` (`f = 1`, `F(θ) = θ − 2`, `θ − (1 − F)/f = 2θ − 3`),
`V = quadV` and `0 ≤ c ≤ 1`. The schedule `q(θ) = 1 − c/(2θ − 3)` (which solves (3.14),
`θ(1 − q) = c + (3 − θ)(1 − q)`) with the payment
`T(θ) = θV(q(θ)) − (θ − 2)/2 − (c²/4)(1/(2θ − 3) − 1)` from (3.13) is feasible, leaves
`U(2) = 0`, and maximises `Πᵐ` among all feasible menus. -/
theorem nc_quad_uniform_instance {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let D := uniformDensity 2 3 (by norm_num)
    let q := ncQuadQ c
    NCFeasible D quadV q (ncTariff quadV q D.lo) ∧
      ncU quadV q (ncTariff quadV q D.lo) D.lo = 0 ∧
      (∀ q' T', NCFeasible D quadV q' T' →
        ncProfit D c q' T' ≤ ncProfit D c q (ncTariff quadV q D.lo)) ∧
      ∀ θ ∈ Set.Icc (2 : ℝ) 3, q θ = 1 - c / (2 * θ - 3) ∧
        ncTariff quadV q D.lo θ =
          θ * quadV (q θ) - ((θ - 2) / 2 + c ^ 2 / 4 * (1 / (2 * θ - 3) - 1)) := by
  intro D q
  have hlo : D.lo = 2 := rfl
  have hq01 : ∀ θ ∈ Set.Icc (2 : ℝ) 3,
      0 ≤ q θ ∧ q θ ≤ 1 ∧ (2 * θ - 3) * q θ = 2 * θ - 3 - c := by
    intro θ hθ
    have hpos : 0 < 2 * θ - 3 := by linarith [hθ.1]
    have h1 : c / (2 * θ - 3) ≤ c := div_le_self hc0 (by linarith [hθ.1])
    have h2 : 0 ≤ c / (2 * θ - 3) := div_nonneg hc0 hpos.le
    simp only [q]
    rw [ncQuadQ_of_mem hθ]
    refine ⟨by linarith, by linarith, ?_⟩
    field_simp
  have hq0 : ∀ θ, 0 ≤ q θ := by
    intro θ
    have : c / max 1 (2 * θ - 3) ≤ c := div_le_self hc0 (le_max_left _ _)
    simp only [q, ncQuadQ]
    linarith
  have hVb : ∀ θ ∈ Set.Icc (2 : ℝ) 3, 0 ≤ quadV (q θ) ∧ quadV (q θ) ≤ 1 / 2 := by
    intro θ hθ
    obtain ⟨h0, h1, -⟩ := hq01 θ hθ
    unfold quadV
    constructor <;> nlinarith
  have hT : ∀ θ ∈ Set.Icc (2 : ℝ) 3, ncTariff quadV q D.lo θ =
      θ * quadV (q θ) - ((θ - 2) / 2 + c ^ 2 / 4 * (1 / (2 * θ - 3) - 1)) := by
    intro θ hθ
    rw [hlo]
    exact congrArg (fun z => θ * quadV (q θ) - z) (nc_quad_integral hθ)
  have hmono : MonotoneOn (fun θ => quadV (q θ)) (Set.Icc D.lo D.hi) := by
    intro a ha b hb hab
    obtain ⟨ha0, ha1, -⟩ := hq01 a ha
    obtain ⟨hb0, hb1, -⟩ := hq01 b hb
    have hqab : q a ≤ q b := by
      simp only [q]
      rw [ncQuadQ_of_mem ha, ncQuadQ_of_mem hb]
      have := div_le_div_of_nonneg_left hc0 (by linarith [ha.1] : (0 : ℝ) < 2 * a - 3)
        (by linarith : 2 * a - 3 ≤ 2 * b - 3)
      linarith
    simp only
    unfold quadV
    nlinarith
  have hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (ncVirtualSurplus D c quadV θ) (q θ) := by
    intro θ hθ
    refine (nc_argmax_iff D c quadV hθ).2 ⟨hq0 θ, fun y _ => ?_⟩
    have hJ : D.virtualValue θ = 2 * θ - 3 := oa_uniform_virtualValue (by norm_num) hθ
    obtain ⟨-, -, hJq⟩ := hq01 θ hθ
    have hJ1 : 0 ≤ 2 * θ - 3 := by linarith [hθ.1, show (2 : ℝ) ≤ θ from hθ.1]
    have key : (-c * q θ + quadV (q θ) * D.virtualValue θ) -
        (-c * y + quadV y * D.virtualValue θ) = (2 * θ - 3) / 2 * (y - q θ) ^ 2 := by
      rw [hJ]; unfold quadV; linear_combination (y - q θ) * hJq
    have := mul_nonneg (div_nonneg hJ1 (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (y - q θ))
    linarith
  have hVq : Continuous fun θ => quadV (q θ) :=
    quadV_differentiable.continuous.comp (ncQuadQ_continuous c)
  have hr : ∀ θ ∈ Set.Icc D.lo D.hi, (1 - D.cdf θ) / D.dens θ = 3 - θ := by
    intro θ hθ
    have hd : D.dens θ = ((3 : ℝ) - 2)⁻¹ := by
      change (Set.Icc (2 : ℝ) 3).indicator (fun _ => ((3 : ℝ) - 2)⁻¹) θ = _
      exact Set.indicator_of_mem hθ _
    have h := oa_uniform_cdf (a := (2 : ℝ)) (b := 3) (by norm_num) (x := θ) hθ
    change (1 - (uniformDensity 2 3 (by norm_num)).cdf θ) / D.dens θ = _
    rw [h, hd]; norm_num; ring
  have hfeas := claim_3_5_1_2_d D c hq0 hmono (fun θ hθ => (hVb θ hθ).1) hmax
    (oc_integrable_of_bound D (ncQuadQ_continuous c).measurable 1 fun θ hθ => by
      obtain ⟨h0, h1, -⟩ := hq01 θ hθ
      rw [abs_le]; constructor <;> linarith)
    (oc_integrable_of_bound D ((continuous_id.mul hVq).sub
      (intervalIntegral.continuous_primitive (fun a b => hVq.intervalIntegrable a b) 2)).measurable
      3 fun θ hθ => by
        rw [hT θ hθ]
        obtain ⟨h0, h1⟩ := hVb θ hθ
        have h2 : (2 : ℝ) ≤ θ := hθ.1
        have h3 : θ ≤ 3 := hθ.2
        have hw0 : 0 ≤ 1 / (2 * θ - 3) := div_nonneg zero_le_one (by linarith)
        have hw1 : 1 / (2 * θ - 3) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have hc2 : c ^ 2 ≤ 1 := by nlinarith
        have hp1 : 0 ≤ c ^ 2 * (1 - 1 / (2 * θ - 3)) := mul_nonneg (sq_nonneg c) (by linarith)
        have hp2 : c ^ 2 * (1 - 1 / (2 * θ - 3)) ≤ 1 := by nlinarith
        have hp3 : 0 ≤ θ * quadV (q θ) := mul_nonneg (by linarith) h0
        have hp4 : θ * quadV (q θ) ≤ 3 * (1 / 2) := mul_le_mul h3 h1 h0 (by norm_num)
        rw [abs_le]; constructor <;> nlinarith)
    (oc_integrable_of_bound D (continuous_id.mul hVq).measurable 3 fun θ hθ => by
      obtain ⟨h0, h1⟩ := hVb θ hθ
      have h2 : (2 : ℝ) ≤ θ := hθ.1
      have hp3 : 0 ≤ θ * quadV (q θ) := mul_nonneg (by linarith) h0
      have hp4 : θ * quadV (q θ) ≤ 3 * (1 / 2) := mul_le_mul hθ.2 h1 h0 (by norm_num)
      rw [abs_le]; constructor <;> linarith)
    (oc_integrable_of_bound D (hVq.measurable.mul
      ((measurable_const.sub D.continuous_cdf.measurable).div D.measurable_dens)) 1
      fun θ hθ => by
        rw [hr θ hθ]
        obtain ⟨h0, h1⟩ := hVb θ hθ
        have h2 : (2 : ℝ) ≤ θ := hθ.1
        have h3 : θ ≤ 3 := hθ.2
        have hp : quadV (q θ) * (3 - θ) ≤ 1 / 2 * 1 := mul_le_mul h1 (by linarith) (by linarith)
          (by norm_num)
        have hp' : 0 ≤ quadV (q θ) * (3 - θ) := mul_nonneg h0 (by linarith)
        rw [abs_le]; constructor <;> linarith)
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2, fun θ hθ => ⟨ncQuadQ_of_mem hθ, hT θ hθ⟩⟩

end TIO.PriceDiscrimination
