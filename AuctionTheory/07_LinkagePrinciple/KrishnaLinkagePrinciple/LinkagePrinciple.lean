/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.ExpectedPayments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The linkage principle

Krishna, *Auction Theory*, §7.1 and §7.3 (pp. 105-107 and 110).

* `proposition_7_1`: two auctions in which only the winner pays. If the expected price on winning
  responds more strongly to the own signal in `A` than in `B`, `W₂^A(x, x) ≥ W₂^B(x, x)`, then the
  expected revenue in `A` is at least that in `B`.
* `proposition_7_2`: the same for the expected payments `M^A(z, x)` in arbitrary standard auctions.
* `equation_7_1`, `equation_7_3`, `equation_7_7`: the first-order conditions, derived from the
  incentive constraints.
* `nonneg_of_linear_ode`: the last step of the proof of Proposition 7.1. A function with
  `Δ' = -r Δ + e`, `r, e ≥ 0`, and the limit `0` at `0` is nonnegative. The rate `r = g / G` may
  have an infinite integral at `0`.

The book differentiates without comment. Here `W^A`, or `M^A`, is assumed to be differentiable as
a function of two variables at the points `(x, x)`, `0 < x < ω`, and `g(· | x)` and `v(x, ·)` to be
continuous at `x`. The conditions `W^A(0, 0) = 0` and `M^A(0, 0) = 0` are read as limits, since
winning with the signal `0` has probability zero. For comparisons with the first-price auction the
module `FirstPriceLowest` needs none of these conditions.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### Calculus -/

/-- A nonnegativity criterion (the last step of the proof on p. 107). Suppose that `Δ' = -r Δ + e`
on `(0, ω)` with `r, e ≥ 0`, so that `Δ' ≥ 0` wherever `Δ ≤ 0`, and that `Δ(x) → 0` as `x → 0`.
Then `Δ ≥ 0`. -/
theorem nonneg_of_linear_ode {ω : EReal} {D r e : ℝ → ℝ}
    (hD : ∀ x ∈ openSupport ω, HasDerivAt D (-(r x) * D x + e x) x)
    (hr : ∀ x ∈ openSupport ω, 0 ≤ r x) (he : ∀ x ∈ openSupport ω, 0 ≤ e x)
    (h0 : Tendsto D (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) : ∀ b ∈ openSupport ω, 0 ≤ D b := by
  intro b hb
  by_contra hneg
  push Not at hneg
  have hlt : D b < D b / 2 := by linarith
  obtain ⟨a, ha, hab⟩ : ∃ a, D b / 2 < D a ∧ a ∈ Set.Ioo 0 b :=
    ((h0.eventually_const_lt (by linarith : D b / 2 < 0)).and (Ioo_mem_nhdsGT hb.1)).exists
  have hop : ∀ x ∈ Set.Icc a b, x ∈ openSupport ω := fun x hx =>
    ⟨hab.1.trans_le hx.1, lt_of_le_of_lt (by exact_mod_cast hx.2) hb.2⟩
  have hc : ContinuousOn D (Set.Icc a b) := fun x hx =>
    (hD x (hop x hx)).continuousAt.continuousWithinAt
  have hK : IsCompact (Set.Icc a b ∩ D ⁻¹' Set.Ici (D b / 2)) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      Set.inter_subset_left
  obtain ⟨c, ⟨hcI, hcD⟩, hmax⟩ := hK.exists_isGreatest ⟨a, ⟨le_rfl, hab.2.le⟩, ha.le⟩
  have hsub : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hcI.1
  have hmono : MonotoneOn D (Set.Icc c b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c b) (hc.mono hsub) (fun x hx => ?_)
      fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (hD x (hop x (hsub (Set.Ioo_subset_Icc_self hx)))).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc] at hx
      have hx' := hop x (hsub (Set.Ioo_subset_Icc_self hx))
      rw [(hD x hx').deriv]
      have h1 : D x < D b / 2 := by
        by_contra hge
        exact absurd (hmax ⟨hsub (Set.Ioo_subset_Icc_self hx), not_lt.1 hge⟩) (not_le.2 hx.1)
      nlinarith [mul_nonneg (hr x hx') (by linarith : 0 ≤ -D x), he x hx']
  have h2 := hmono ⟨le_rfl, hcI.2⟩ ⟨hcI.2, le_rfl⟩ hcI.2
  have h3 : D b / 2 ≤ D c := hcD
  linarith

/-- The partial derivatives and the derivative along the diagonal of a differentiable function of
two variables. -/
theorem diag_hasDerivAt {N : ℝ → ℝ → ℝ} {x : ℝ}
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => N p.1 p.2) (x, x)) :
    HasDerivAt (fun z => N z x) (deriv (fun z => N z x) x) x ∧
      HasDerivAt (fun y => N x y) (deriv (fun y => N x y) x) x ∧
      HasDerivAt (fun y => N y y) (deriv (fun z => N z x) x + deriv (fun y => N x y) x) x := by
  have hF := h.hasFDerivAt
  set L := fderiv ℝ (fun p : ℝ × ℝ => N p.1 p.2) (x, x)
  have h1 : HasDerivAt (fun z => N z x) (L (1, 0)) x :=
    hF.comp_hasDerivAt (f := fun z : ℝ => (z, x)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x x))
  have h2 : HasDerivAt (fun y => N x y) (L (0, 1)) x :=
    hF.comp_hasDerivAt (f := fun y : ℝ => (x, y)) x
      ((hasDerivAt_const x x).prodMk (hasDerivAt_id x))
  have h3 : HasDerivAt (fun y => N y y) (L (1, 1)) x :=
    hF.comp_hasDerivAt (f := fun y : ℝ => (y, y)) x ((hasDerivAt_id x).prodMk (hasDerivAt_id x))
  refine ⟨h1.differentiableAt.hasDerivAt, h2.differentiableAt.hasDerivAt, ?_⟩
  rw [h1.deriv, h2.deriv, ← map_add]
  simpa using h3

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

theorem winValue_eq {x : ℝ} (hx : x ∈ M.types) {z : ℝ} (hz : 0 ≤ z) :
    winValue M v z x = ∫ s in (0 : ℝ)..z, v x s * M.highestDensity x s := by
  rw [winValue, SymmetricModel.setIntegral_highestLaw hx measurableSet_Ioc,
    intervalIntegral.integral_of_le hz]

theorem integrable_v_density (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) :
    Integrable fun s => v x s * M.highestDensity x s := by
  have hi := (SymmetricModel.integrableOn_highestLaw_iff hx MeasurableSet.univ _).1
    (SymmetricModel.integrable_v hv hx).1.integrableOn
  rwa [integrableOn_univ] at hi

/-- The derivative of `∫₀ᶻ v(x, y) g(y | x) dy` at `z = x` is `v(x, x) g(x | x)`. -/
theorem hasDerivAt_winValue (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x)
    (hc : ContinuousAt (fun s => v x s * M.highestDensity x s) x) :
    HasDerivAt (fun z => winValue M v z x) (v x x * M.highestDensity x x) x := by
  have hi := integrable_v_density hv hx
  refine (intervalIntegral.integral_hasDerivAt_right (a := 0) hi.intervalIntegrable
    ⟨Set.univ, univ_mem, hi.aestronglyMeasurable.restrict⟩ hc).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx0] with z hz using winValue_eq hx hz.le

/-- The derivative of `G(z | x)` at `z = x` is `g(x | x)`. -/
theorem hasDerivAt_highestCdf {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x)
    (hc : ContinuousAt (M.highestDensity x) x) :
    HasDerivAt (fun z => M.highestCdf x z) (M.highestDensity x x) x := by
  have hi := SymmetricModel.integrable_highestDensity hx
  refine (intervalIntegral.integral_hasDerivAt_right (a := 0) hi.intervalIntegrable
    ⟨Set.univ, univ_mem, hi.aestronglyMeasurable.restrict⟩ hc).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx0] with z hz using
    SymmetricModel.highestCdf_eq_interval hx hz.le

/-! ### First-order conditions -/

/-- **Incentive compatibility of a payment function** `N(z, x)`, the expected payment of a type `x`
who acts like `z` and wins if `Y₁ < z`: it is optimal to choose `z = x`. The payment functions of
equilibria of standard auctions satisfy it (`IsIncreasingEq.incentive`). So does the average over
the public signal in an auction with public information. -/
def IsIncentive (M : SymmetricModel k) (v N : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ M.types, ∀ z ∈ closedSupport M.ω,
    winValue M v z x - N z x ≤ winValue M v x x - N x x

theorem IsIncreasingEq.isIncentive {A : Format (Fin (k + 2))} {β : ℝ → ℝ}
    (h : IsIncreasingEq M A β) (hv : M.IsReducedValue v) (i : Fin (k + 2)) :
    IsIncentive M v (mimicPay M A β i) := fun _ hx _ hz => h.incentive hv i hx hz

theorem IsIncentive.isLocalMax {N : ℝ → ℝ → ℝ} (h : IsIncentive M v N) {x : ℝ} (hx : x ∈ M.types)
    (hxo : x ∈ openSupport M.ω) : IsLocalMax (fun z => winValue M v z x - N z x) x := by
  filter_upwards [(isOpen_openSupport M.ω).mem_nhds hxo] with z hz
  exact h x hx z (openSupport_subset_closedSupport _ hz)

/-- **Equation (7.7)** (Krishna, p. 110): `M₁^A(x, x) = v(x, x) g(x | x)`, the first-order condition
for the expected payments. It follows from the incentive constraints. -/
theorem equation_7_7 {N : ℝ → ℝ → ℝ} (h : IsIncentive M v N) (hv : M.IsReducedValue v) {x : ℝ}
    (hx : x ∈ M.types) (hxo : x ∈ openSupport M.ω)
    (hc : ContinuousAt (fun s => v x s * M.highestDensity x s) x)
    (hN : DifferentiableAt ℝ (fun z => N z x) x) :
    deriv (fun z => N z x) x = v x x * M.highestDensity x x := by
  have := (h.isLocalMax hx hxo).hasDerivAt_eq_zero
    ((hasDerivAt_winValue hv hx hxo.1 hc).sub hN.hasDerivAt)
  linarith

/-- **The first-order condition on p. 106** (Krishna), rearranged:
`W₁^A(x, x) = (g(x | x) / G(x | x)) v(x, x) - (g(x | x) / G(x | x)) W^A(x, x)`. -/
theorem winPrice_foc {W : ℝ → ℝ → ℝ} (h : IsIncentive M v fun z x => M.highestCdf x z * W z x)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hxo : x ∈ openSupport M.ω)
    (hG : 0 < M.highestCdf x x) (hg : ContinuousAt (M.highestDensity x) x)
    (hvc : ContinuousAt (v x) x) (hW : DifferentiableAt ℝ (fun z => W z x) x) :
    deriv (fun z => W z x) x = M.highestDensity x x / M.highestCdf x x * v x x -
      M.highestDensity x x / M.highestCdf x x * W x x := by
  have h1 := (hasDerivAt_highestCdf hx hxo.1 hg).mul hW.hasDerivAt
  have h2 := equation_7_7 h hv hx hxo (hvc.mul hg) h1.differentiableAt
  rw [show (fun z => M.highestCdf x z * W z x) = (fun z => M.highestCdf x z) * fun z => W z x from
    rfl, h1.deriv] at h2
  field_simp
  linarith

/-- **Equation (7.1)** (Krishna, p. 106). -/
theorem equation_7_1 {WA WB : ℝ → ℝ → ℝ}
    (hA : IsIncentive M v fun z x => M.highestCdf x z * WA z x)
    (hB : IsIncentive M v fun z x => M.highestCdf x z * WB z x)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hxo : x ∈ openSupport M.ω)
    (hG : 0 < M.highestCdf x x) (hg : ContinuousAt (M.highestDensity x) x)
    (hvc : ContinuousAt (v x) x) (hWA : DifferentiableAt ℝ (fun z => WA z x) x)
    (hWB : DifferentiableAt ℝ (fun z => WB z x) x) :
    deriv (fun z => WA z x) x - deriv (fun z => WB z x) x =
      -(M.highestDensity x x / M.highestCdf x x) * (WA x x - WB x x) := by
  rw [winPrice_foc hA hv hx hxo hG hg hvc hWA, winPrice_foc hB hv hx hxo hG hg hvc hWB]
  ring

/-- **Equations (7.2) and (7.3)** (Krishna, pp. 106-107): the derivative of
`Δ(x) = W^A(x, x) - W^B(x, x)`. -/
theorem equation_7_3 {WA WB : ℝ → ℝ → ℝ}
    (hA : IsIncentive M v fun z x => M.highestCdf x z * WA z x)
    (hB : IsIncentive M v fun z x => M.highestCdf x z * WB z x)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hxo : x ∈ openSupport M.ω)
    (hG : 0 < M.highestCdf x x) (hg : ContinuousAt (M.highestDensity x) x)
    (hvc : ContinuousAt (v x) x)
    (hWA : DifferentiableAt ℝ (fun p : ℝ × ℝ => WA p.1 p.2) (x, x))
    (hWB : DifferentiableAt ℝ (fun p : ℝ × ℝ => WB p.1 p.2) (x, x)) :
    HasDerivAt (fun y => WA y y - WB y y)
      ((deriv (fun z => WA z x) x - deriv (fun z => WB z x) x) +
        (deriv (fun y => WA x y) x - deriv (fun y => WB x y) x)) x ∧
    HasDerivAt (fun y => WA y y - WB y y)
      (-(M.highestDensity x x / M.highestCdf x x) * (WA x x - WB x x) +
        (deriv (fun y => WA x y) x - deriv (fun y => WB x y) x)) x := by
  obtain ⟨a1, a2, a3⟩ := diag_hasDerivAt hWA
  obtain ⟨b1, b2, b3⟩ := diag_hasDerivAt hWB
  have h := a3.sub b3
  refine ⟨h.congr_deriv (by ring), h.congr_deriv ?_⟩
  rw [← equation_7_1 hA hB hv hx hxo hG hg hvc a1.differentiableAt b1.differentiableAt]
  ring

/-! ### The two propositions -/

/-- **The argument for Proposition 7.2** for payment functions: the linkage condition on the
diagonal implies `M^A(x, x) ≥ M^B(x, x)` for all `0 < x < ω`. -/
theorem payments_le_of_linkage {NA NB : ℝ → ℝ → ℝ} (hA : IsIncentive M v NA)
    (hB : IsIncentive M v NB) (hv : M.IsReducedValue v) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hc : ∀ x ∈ openSupport M.ω, ContinuousAt (fun s => v x s * M.highestDensity x s) x)
    (dA : ∀ x ∈ openSupport M.ω, DifferentiableAt ℝ (fun p : ℝ × ℝ => NA p.1 p.2) (x, x))
    (dB : ∀ x ∈ openSupport M.ω, DifferentiableAt ℝ (fun p : ℝ × ℝ => NB p.1 p.2) (x, x))
    (h1 : ∀ x ∈ openSupport M.ω, deriv (fun y => NB x y) x ≤ deriv (fun y => NA x y) x)
    (h2A : Tendsto (fun x => NA x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : Tendsto (fun x => NB x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ x ∈ openSupport M.ω, NB x x ≤ NA x x := by
  have key := nonneg_of_linear_ode (ω := M.ω) (D := fun x => NA x x - NB x x) (r := fun _ => 0)
    (e := fun x => deriv (fun y => NA x y) x - deriv (fun y => NB x y) x) (fun x hx => ?_)
    (fun _ _ => le_rfl) (fun x hx => sub_nonneg.2 (h1 x hx)) (by simpa using h2A.sub h2B)
  · exact fun x hx => sub_nonneg.1 (key x hx)
  · obtain ⟨a1, -, a3⟩ := diag_hasDerivAt (dA x hx)
    obtain ⟨b1, -, b3⟩ := diag_hasDerivAt (dB x hx)
    refine (a3.sub b3).congr_deriv ?_
    rw [equation_7_7 hA hv (hty x hx) hx (hc x hx) a1.differentiableAt,
      equation_7_7 hB hv (hty x hx) hx (hc x hx) b1.differentiableAt]
    ring

/-- **The argument for Proposition 7.1** for price functions: the linkage condition on the diagonal
implies `W^A(x, x) ≥ W^B(x, x)` for all `0 < x < ω`. -/
theorem prices_le_of_linkage {WA WB : ℝ → ℝ → ℝ}
    (hA : IsIncentive M v fun z x => M.highestCdf x z * WA z x)
    (hB : IsIncentive M v fun z x => M.highestCdf x z * WB z x)
    (hv : M.IsReducedValue v) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hg : ∀ x ∈ openSupport M.ω, ContinuousAt (M.highestDensity x) x)
    (hvc : ∀ x ∈ openSupport M.ω, ContinuousAt (v x) x)
    (dA : ∀ x ∈ openSupport M.ω, DifferentiableAt ℝ (fun p : ℝ × ℝ => WA p.1 p.2) (x, x))
    (dB : ∀ x ∈ openSupport M.ω, DifferentiableAt ℝ (fun p : ℝ × ℝ => WB p.1 p.2) (x, x))
    (h1 : ∀ x ∈ openSupport M.ω, deriv (fun y => WB x y) x ≤ deriv (fun y => WA x y) x)
    (h2A : Tendsto (fun x => WA x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : Tendsto (fun x => WB x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ x ∈ openSupport M.ω, WB x x ≤ WA x x := by
  have key := nonneg_of_linear_ode (ω := M.ω) (D := fun x => WA x x - WB x x)
    (r := fun x => M.highestDensity x x / M.highestCdf x x)
    (e := fun x => deriv (fun y => WA x y) x - deriv (fun y => WB x y) x)
    (fun x hx => (equation_7_3 hA hB hv (hty x hx) hx (hG x hx) (hg x hx) (hvc x hx) (dA x hx)
      (dB x hx)).2)
    (fun x hx => div_nonneg (SymmetricModel.highestDensity_nonneg (hty x hx) x) (hG x hx).le)
    (fun x hx => sub_nonneg.2 (h1 x hx)) (by simpa using h2A.sub h2B)
  exact fun x hx => sub_nonneg.1 (key x hx)

/-- **Proposition 7.1, the revenue ranking (linkage) principle** (Krishna, p. 106). Let `A` and `B`
be two auctions in which the highest bidder wins and only he pays, with symmetric and increasing
equilibria. Suppose that (1) `W₂^A(x, x) ≥ W₂^B(x, x)` for all `x`, and (2) `W^A(x, x)` and
`W^B(x, x)` tend to `0` as `x → 0`. Then the expected revenue in `A` is at least the expected
revenue in `B`. Moreover every type of every bidder expects to pay at least as much on winning in
`A` as in `B`.

The regularity that the book uses tacitly: all signals in `(0, ω)` are types with `G(x | x) > 0`,
`g(· | x)` and `v(x, ·)` are continuous at `x`, and `W^A` and `W^B` are differentiable at `(x, x)`.
Affiliation is not used in the proof. -/
theorem proposition_7_1 {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ}
    (hA : IsIncreasingEq M A βA) (hB : IsIncreasingEq M B βB) (pA : ∀ b i, A.payLose b i = 0)
    (pB : ∀ b i, B.payLose b i = 0) (hv : M.IsReducedValue v)
    (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hg : ∀ x ∈ openSupport M.ω, ContinuousAt (M.highestDensity x) x)
    (hvc : ∀ x ∈ openSupport M.ω, ContinuousAt (v x) x)
    (dA : ∀ i, ∀ x ∈ openSupport M.ω,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => winPrice M A βA i p.1 p.2) (x, x))
    (dB : ∀ i, ∀ x ∈ openSupport M.ω,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => winPrice M B βB i p.1 p.2) (x, x))
    (h1 : ∀ i, ∀ x ∈ openSupport M.ω,
      deriv (fun y => winPrice M B βB i x y) x ≤ deriv (fun y => winPrice M A βA i x y) x)
    (h2A : ∀ i, Tendsto (fun x => winPrice M A βA i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : ∀ i, Tendsto (fun x => winPrice M B βB i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    M.expRevenue B βB ≤ M.expRevenue A βA ∧
      ∀ i, ∀ x ∈ openSupport M.ω, winPrice M B βB i x x ≤ winPrice M A βA i x x := by
  have eA := fun (i : Fin (k + 2)) {x z : ℝ} (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) =>
    mimicPay_eq_mul_winPrice pA hA.strict hA.sold hx hz i
  have eB := fun (i : Fin (k + 2)) {x z : ℝ} (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) =>
    mimicPay_eq_mul_winPrice pB hB.strict hB.sold hx hz i
  have hW : ∀ i, ∀ x ∈ openSupport M.ω, winPrice M B βB i x x ≤ winPrice M A βA i x x := fun i =>
    prices_le_of_linkage
      (fun x hx z hz => by
        have := hA.incentive hv i hx hz
        rwa [eA i hx hz, eA i hx (M.types_subset hx)] at this)
      (fun x hx z hz => by
        have := hB.incentive hv i hx hz
        rwa [eB i hx hz, eB i hx (M.types_subset hx)] at this)
      hv hty hG hg hvc (dA i) (dB i) (h1 i) (h2A i) (h2B i)
  refine ⟨expRevenue_mono hA hB fun i x hx hxo => ?_, hW⟩
  rw [eA i hx (M.types_subset hx), eB i hx (M.types_subset hx)]
  exact mul_le_mul_of_nonneg_left (hW i x hxo) (hG x hxo).le

/-- **Proposition 7.2, the alternative linkage principle** (Krishna, p. 110). Let `A` and `B` be two
auctions in which the highest bidder wins, with symmetric and increasing equilibria; losers may
pay. Suppose that (1) `M₂^A(x, x) ≥ M₂^B(x, x)` for all `x`, and (2) `M^A(x, x)` and `M^B(x, x)`
tend to `0` as `x → 0`. Then the expected revenue in `A` is at least the expected revenue in `B`,
and every type of every bidder expects to pay at least as much in `A` as in `B`.

The regularity that the book uses tacitly: all signals in `(0, ω)` are types, `v(x, ·) g(· | x)` is
continuous at `x`, and `M^A` and `M^B` are differentiable at `(x, x)`. -/
theorem proposition_7_2 {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ}
    (hA : IsIncreasingEq M A βA) (hB : IsIncreasingEq M B βB) (hv : M.IsReducedValue v)
    (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hc : ∀ x ∈ openSupport M.ω, ContinuousAt (fun s => v x s * M.highestDensity x s) x)
    (dA : ∀ i, ∀ x ∈ openSupport M.ω,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => mimicPay M A βA i p.1 p.2) (x, x))
    (dB : ∀ i, ∀ x ∈ openSupport M.ω,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => mimicPay M B βB i p.1 p.2) (x, x))
    (h1 : ∀ i, ∀ x ∈ openSupport M.ω,
      deriv (fun y => mimicPay M B βB i x y) x ≤ deriv (fun y => mimicPay M A βA i x y) x)
    (h2A : ∀ i, Tendsto (fun x => mimicPay M A βA i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : ∀ i, Tendsto (fun x => mimicPay M B βB i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    M.expRevenue B βB ≤ M.expRevenue A βA ∧
      ∀ i, ∀ x ∈ openSupport M.ω, mimicPay M B βB i x x ≤ mimicPay M A βA i x x := by
  have hN := fun i => payments_le_of_linkage (hA.isIncentive hv i) (hB.isIncentive hv i) hv hty hc
    (dA i) (dB i) (h1 i) (h2A i) (h2B i)
  exact ⟨expRevenue_mono hA hB fun i x _ hxo => hN i x hxo, hN⟩

end Krishna.LinkagePrinciple
