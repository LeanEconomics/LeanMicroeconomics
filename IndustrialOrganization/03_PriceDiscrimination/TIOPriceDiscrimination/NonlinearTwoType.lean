/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.TwoPartTariff
import MWGMechanismDesign.OptimalContract

/-!
# Fully nonlinear tariffs with two types

Tirole, §3.3.2 (pp. 148-149), §3.3.2.1 (p. 149) and the Supplementary Section §3.5.1, §3.5.1.1
(pp. 153-154). The consumer model is `TIOPriceDiscrimination.TwoTypeModel`.

A monopolist offers two bundles `(q₁, T₁)`, `(q₂, T₂)`; type `θ` gets `θV(q) − T` (`ntUtil`),
the profit is `Πᵐ = lam(T₁ − cq₁) + (1 − lam)(T₂ − cq₂)` (`ntProfit`). A menu is feasible
(`NTFeasible`) if quantities are nonnegative and both individual rationality constraints (3.3)
and both incentive compatibility constraints (3.4) hold; `IsNTOptimal` is profit maximisation over
feasible menus. The reduced problem is `ntReduced`; `IsNTReducedSolution` its solutions. The low
type's distorted taste is `θ₁' = θ₁ − ((1 − lam)/lam)(θ₂ − θ₁)` (`ntVirtualTaste`) and (3.5)'s
right-hand side is `ntLowPrice`.

Proved:
* The two-type optimum. `claim_3_5_1_1_b`: at every optimal menu `T₁ = θ₁V(q₁)` and
  `T₂ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)`; `claim_3_5_1_1_c`: the rent `(θ₂ − θ₁)V(q₁)`;
  `claim_3_5_1_1_d`: a solution of the reduced problem gives an optimal menu (so the omitted
  constraints hold, `claim_3_5_1_1_g`); `claim_3_5_1_1_e`: conversely every optimal menu solves
  the reduced problem; `eq_3_3`, `eq_3_4`, `eq_3_5`, `eq_3_5_foc`, `eq_3_6`, `eq_3_6_foc`;
  `claim_3_5_1_1_f`: `q₂` socially optimal, `θ₁V'(q₁) > c`, `q₁ < D₁(c)`, `q₁ < q₂`;
  `claim_3_5_1_1_a`: serving both types forces `lam > (θ₂ − θ₁)/θ₂`.
* §3.3.2: `footnote_3_28` (sorting), `claim_3_3_2_a` (no personal-arbitrage constraint binds
  under a two-part tariff), `claim_3_3_2_b` and `footnote_3_29` (the bundle `C₂` improves on the
  two-part tariff), `claim_3_3_2_c` (tangency: `q₂ = D₂(c)`), Conclusions 1-3
  (`claim_3_3_2_d`, `claim_3_3_2_e`, `claim_3_3_2_f`, the last with uniqueness of `D₂(c)` through
  MWG's `oc_argmax_unique`), `footnote_3_31`.
* §3.3.2.1: linear pricing is a special nonlinear tariff, so the monopolist is weakly worse off
  (`claim_3_3_2_1_a`, `claim_3_3_2_1_b`).
* Upward-binding individual rationality (p. 154): `claim_3_5_1_1_h`, `footnote_3_46`, and
  `claim_3_5_1_1_i` (with a superior substitute, the lowest type's constraint no longer suffices).
* The quadratic example in closed form (`nt_quad_optimum`, `claim_3_5_1_1_a_example`,
  `nt_quad_instance`).

Departures (docs/corrections.md): the printed `θ₂V(q₁) − T₁ > 0` holds only weakly in general
(`eq_3_3`, `eq_3_3_counterexample`); "`θ₁V'(q₁) > c`" and "`q₂ > q₁`" need `c > 0`, `lam < 1` and
`q₁ > 0`; the optimum is characterised through the reduced problem's solution (whose existence is
a hypothesis), with `V(q₁) ≥ 0` in place of `V' > 0`.
-/

namespace TIO.PriceDiscrimination

/-! ### The model (§3.5.1, p. 153) -/

/-- Type `θ`'s net utility `θV(q) − T` from the bundle `(q, T)` (Tirole, §3.5.1, p. 153). -/
def ntUtil (V : ℝ → ℝ) (θ q T : ℝ) : ℝ := θ * V q - T

/-- The monopolist's profit `Πᵐ = lam(T₁ − cq₁) + (1 − lam)(T₂ − cq₂)` (Tirole, p. 153). -/
def ntProfit (lam c q₁ T₁ q₂ T₂ : ℝ) : ℝ := lam * (T₁ - c * q₁) + (1 - lam) * (T₂ - c * q₂)

/-- A feasible menu (Tirole, p. 153): `qᵢ ≥ 0`, the individual rationality constraints
`θᵢV(qᵢ) − Tᵢ ≥ 0` ((3.3) for `θ₁`) and the incentive compatibility constraints ((3.4) for `θ₂`,
and the one for `θ₁`). -/
def NTFeasible (V : ℝ → ℝ) (θ₁ θ₂ q₁ T₁ q₂ T₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 ≤ ntUtil V θ₁ q₁ T₁ ∧ 0 ≤ ntUtil V θ₂ q₂ T₂ ∧
    ntUtil V θ₂ q₁ T₁ ≤ ntUtil V θ₂ q₂ T₂ ∧ ntUtil V θ₁ q₂ T₂ ≤ ntUtil V θ₁ q₁ T₁

/-- An optimal nonlinear tariff (Tirole, pp. 149, 153): a feasible menu maximising `Πᵐ` over
all feasible menus. -/
def IsNTOptimal (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ) : Prop :=
  NTFeasible V θ₁ θ₂ q₁ T₁ q₂ T₂ ∧ ∀ x₁ S₁ x₂ S₂, NTFeasible V θ₁ θ₂ x₁ S₁ x₂ S₂ →
    ntProfit lam c x₁ S₁ x₂ S₂ ≤ ntProfit lam c q₁ T₁ q₂ T₂

/-- The high type's tariff `T₂ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)` (Tirole, p. 153). -/
def ntHighTariff (V : ℝ → ℝ) (θ₁ θ₂ q₁ q₂ : ℝ) : ℝ := θ₂ * V q₂ - (θ₂ - θ₁) * V q₁

/-- The reduced objective `lam[θ₁V(q₁) − cq₁] + (1 − lam)[θ₂V(q₂) − cq₂ − (θ₂ − θ₁)V(q₁)]`
(Tirole, p. 154). -/
def ntReduced (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ q₂ : ℝ) : ℝ :=
  lam * (θ₁ * V q₁ - c * q₁) + (1 - lam) * (θ₂ * V q₂ - c * q₂ - (θ₂ - θ₁) * V q₁)

/-- `(q₁, q₂)` solves the reduced (unconstrained) problem over `q₁, q₂ ≥ 0` (Tirole, p. 154). -/
def IsNTReducedSolution (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ q₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ q₂ ∧ ∀ x y, 0 ≤ x → 0 ≤ y →
    ntReduced V θ₁ θ₂ lam c x y ≤ ntReduced V θ₁ θ₂ lam c q₁ q₂

/-- The low type's distorted ("virtual") taste `θ₁ − ((1 − lam)/lam)(θ₂ − θ₁)`. -/
noncomputable def ntVirtualTaste (lam θ₁ θ₂ : ℝ) : ℝ := θ₁ - (1 - lam) / lam * (θ₂ - θ₁)

/-- The right-hand side of (3.5), `c/(1 − ((1 − lam)/lam)(θ₂ − θ₁)/θ₁)` (Tirole, p. 154). -/
noncomputable def ntLowPrice (lam θ₁ θ₂ c : ℝ) : ℝ := c / (1 - (1 - lam) / lam * (θ₂ - θ₁) / θ₁)

/-- The tariff of the bundle `C₂ = (q, T)` on type `θ₂`'s indifference curve through
`B₁ = (q₁, T₁)` (Tirole, p. 148, Figure 3.6). -/
def ntC2Tariff (V : ℝ → ℝ) (θ₂ q₁ T₁ q : ℝ) : ℝ := θ₂ * V q - θ₂ * V q₁ + T₁

/-! ### General lemmas -/

/-- Bridge to MWG Ch 23: `q` is a demand iff it maximises the net surplus over `q ≥ 0` in the
sense of MWG's `OCArgmax`. -/
theorem nt_isTypeDemand_iff_ocArgmax {V : ℝ → ℝ} {θ p q : ℝ} :
    IsTypeDemand V θ p q ↔ MWG.MechanismDesign.OCArgmax (typeNetSurplus V θ p) q := Iff.rfl

/-- Adding the two incentive constraints: `(θ₂ − θ₁)(V(q₂) − V(q₁)) ≥ 0`. -/
theorem nt_ic_sum {V : ℝ → ℝ} {θ₁ θ₂ q₁ T₁ q₂ T₂ : ℝ}
    (h2 : ntUtil V θ₂ q₁ T₁ ≤ ntUtil V θ₂ q₂ T₂) (h1 : ntUtil V θ₁ q₂ T₂ ≤ ntUtil V θ₁ q₁ T₁) :
    0 ≤ (θ₂ - θ₁) * (V q₂ - V q₁) := by
  unfold ntUtil at h1 h2
  nlinarith

/-- Rescaling tastes and prices by `κ > 0` leaves demands unchanged. -/
theorem nt_isTypeDemand_smul {V : ℝ → ℝ} {θ p q κ : ℝ} (hκ : 0 < κ) :
    IsTypeDemand V θ p q ↔ IsTypeDemand V (κ * θ) (κ * p) q := by
  have e : ∀ y, typeNetSurplus V (κ * θ) (κ * p) y = κ * typeNetSurplus V θ p y := by
    intro y; unfold typeNetSurplus; ring
  unfold IsTypeDemand
  simp only [e, mul_le_mul_iff_of_pos_left hκ]

/-- A demand of type `θ` at `p` is a demand of type `θ'` at `(θ'/θ)p`. -/
theorem nt_demand_rescale {V : ℝ → ℝ} {θ θ' p q : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ')
    (h : IsTypeDemand V θ p q) : IsTypeDemand V θ' (θ' / θ * p) q := by
  have h1 := (nt_isTypeDemand_smul (κ := θ' / θ) (div_pos hθ' hθ)).1 h
  have e : θ' / θ * θ = θ' := by field_simp
  rwa [e] at h1

/-- A bundle that is not a demand is strictly worse than a demand. -/
theorem nt_lt_of_not_demand {V : ℝ → ℝ} {θ p q q' : ℝ} (h : IsTypeDemand V θ p q) (hq' : 0 ≤ q')
    (hn : ¬ IsTypeDemand V θ p q') : typeNetSurplus V θ p q' < typeNetSurplus V θ p q :=
  lt_of_not_ge fun hge => hn ⟨hq', fun y hy => (h.2 y hy).trans hge⟩

/-- First-order condition: a positive demand `q` at `p` has `θV'(q) = p`. -/
theorem nt_demand_foc {V : ℝ → ℝ} {θ p q v : ℝ} (hv : HasDerivAt V v q) (hq : 0 < q)
    (h : IsTypeDemand V θ p q) : θ * v = p := by
  have hmax : IsLocalMax (fun y => θ * V y - p * y) q := by
    filter_upwards [Ioi_mem_nhds hq] with y hy
    exact h.2 y (le_of_lt hy)
  have hd : HasDerivAt (fun y => θ * V y - p * y) (θ * v - p * 1) q :=
    (hv.const_mul θ).sub ((hasDerivAt_id q).const_mul p)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- A positive demand of type `θ` at `p ≠ 0` (with `V` differentiable there) is not a demand of
another type `θ' ≠ θ` at the same price. -/
theorem nt_not_demand_of_taste_ne {V : ℝ → ℝ} {θ θ' p q : ℝ} (hV : DifferentiableAt ℝ V q)
    (hq : 0 < q) (hθ : 0 < θ) (hθ' : 0 < θ') (hne : θ ≠ θ') (hp : p ≠ 0)
    (h : IsTypeDemand V θ p q) : ¬ IsTypeDemand V θ' p q := by
  intro h'
  refine tt_demand_not_max_of_ne hV hq h ?_ (nt_demand_rescale hθ' hθ h')
  intro heq
  have h1 : θ / θ' = 1 := mul_right_cancel₀ hp (heq.trans (one_mul p).symm)
  rw [div_eq_one_iff_eq hθ'.ne'] at h1
  exact hne h1

/-- The low type's reduced objective is `lam` times the net surplus of the virtual taste. -/
theorem nt_lowObjective_eq {V : ℝ → ℝ} {θ₁ θ₂ lam c : ℝ} (hl : lam ≠ 0) (q : ℝ) :
    lam * (θ₁ * V q - c * q) - (1 - lam) * ((θ₂ - θ₁) * V q) =
      lam * typeNetSurplus V (ntVirtualTaste lam θ₁ θ₂) c q := by
  have h : lam * ((1 - lam) / lam) = 1 - lam := by field_simp
  unfold typeNetSurplus ntVirtualTaste
  linear_combination (θ₂ - θ₁) * V q * h

/-- The reduced objective splits as `lam S(θ₁', q₁) + (1 − lam) S(θ₂, q₂)` (net surpluses at
the price `c`). -/
theorem nt_reduced_eq {V : ℝ → ℝ} {θ₁ θ₂ lam c : ℝ} (hl : lam ≠ 0) (x y : ℝ) :
    ntReduced V θ₁ θ₂ lam c x y = lam * typeNetSurplus V (ntVirtualTaste lam θ₁ θ₂) c x +
      (1 - lam) * typeNetSurplus V θ₂ c y := by
  rw [← nt_lowObjective_eq hl]
  unfold ntReduced typeNetSurplus
  ring

/-- A pair of demands (virtual taste at `c`, high taste at `c`) solves the reduced problem. -/
theorem nt_reducedSolution_of {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam ≤ 1) (h1 : IsTypeDemand V (ntVirtualTaste lam θ₁ θ₂) c q₁)
    (h2 : IsTypeDemand V θ₂ c q₂) : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂ := by
  refine ⟨h1.1, h2.1, fun x y hx hy => ?_⟩
  rw [nt_reduced_eq hl0.ne', nt_reduced_eq hl0.ne']
  have a := mul_le_mul_of_nonneg_left (h1.2 x hx) hl0.le
  have b := mul_le_mul_of_nonneg_left (h2.2 y hy) (sub_nonneg.2 hl1)
  linarith

/-- At a solution of the reduced problem `(θ₂ − θ₁)(V(q₂) − V(q₁)) ≥ 0`. -/
theorem nt_reduced_V_le {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) : 0 ≤ (θ₂ - θ₁) * (V q₂ - V q₁) := by
  obtain ⟨hq₁, hq₂, hmax⟩ := h
  have a := hmax q₂ q₂ hq₂ hq₂
  have b := hmax q₁ q₁ hq₁ hq₁
  unfold ntReduced at a b
  have hd : θ₂ * V q₁ - c * q₁ ≤ θ₂ * V q₂ - c * q₂ := by
    have h' : (1 - lam) * (θ₂ * V q₁ - c * q₁) ≤ (1 - lam) * (θ₂ * V q₂ - c * q₂) := by linarith
    exact le_of_mul_le_mul_left h' (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hd hl0]

/-! ### §3.5.1.1 The two-type case (pp. 153-154) -/

/-- **(3.3)** (Tirole, §3.5.1.1, p. 153). If the low type's individual rationality constraint
`θ₁V(q₁) − T₁ ≥ 0` holds, the high type is willing to buy `(q₁, T₁)`: `θ₂V(q₁) − T₁ ≥ 0`
(for `θ₁ ≤ θ₂`, `V(q₁) ≥ 0`), strictly when `θ₁ < θ₂` and `V(q₁) > 0`. The printed strict
inequality fails in general (`eq_3_3_counterexample`). -/
theorem eq_3_3 {V : ℝ → ℝ} {θ₁ θ₂ q₁ T₁ : ℝ} (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : 0 ≤ ntUtil V θ₁ q₁ T₁) :
    0 ≤ ntUtil V θ₂ q₁ T₁ ∧ (θ₁ < θ₂ → 0 < V q₁ → 0 < ntUtil V θ₂ q₁ T₁) := by
  unfold ntUtil at *
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 h12) hV1],
    fun h' hv => by nlinarith [mul_pos (sub_pos.2 h') hv]⟩

/-- **(3.3)**, correction (Tirole, p. 153). The printed "`θ₂V(q₁) − T₁ > 0`" can fail although
(3.3) holds: in the example (`V = quadV`, `θ₁ = 1`, `θ₂ = 2`) the null bundle `q₁ = T₁ = 0`. -/
theorem eq_3_3_counterexample :
    0 ≤ ntUtil quadV 1 0 0 ∧ ¬ 0 < ntUtil quadV 2 0 0 := by
  simp [ntUtil, quadV_zero]

/-- **(3.4)** (Tirole, §3.5.1.1, p. 153). In every feasible menu (3.3) bounds `T₁ ≤ θ₁V(q₁)`
and (3.4) then bounds `T₂ ≤ θ₂V(q₂) − θ₂V(q₁) + T₁ ≤ θ₂V(q₂) − (θ₂ − θ₁)V(q₁)`. -/
theorem eq_3_4 {V : ℝ → ℝ} {θ₁ θ₂ q₁ T₁ q₂ T₂ : ℝ} (h : NTFeasible V θ₁ θ₂ q₁ T₁ q₂ T₂) :
    T₁ ≤ θ₁ * V q₁ ∧ T₂ ≤ θ₂ * V q₂ - θ₂ * V q₁ + T₁ ∧
      T₂ ≤ ntHighTariff V θ₁ θ₂ q₁ q₂ := by
  obtain ⟨-, -, h1, -, h2, -⟩ := h
  unfold ntUtil at h1 h2
  unfold ntHighTariff
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The profit of a feasible menu is at most the reduced objective. -/
theorem nt_profit_le_reduced {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : NTFeasible V θ₁ θ₂ q₁ T₁ q₂ T₂) :
    ntProfit lam c q₁ T₁ q₂ T₂ ≤ ntReduced V θ₁ θ₂ lam c q₁ q₂ := by
  obtain ⟨h1, -, h2⟩ := eq_3_4 h
  unfold ntProfit ntReduced
  unfold ntHighTariff at h2
  have a := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (c * q₁)) hl0
  have b := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (c * q₂)) (sub_nonneg.2 hl1)
  linarith

/-- The menu `(q₁, θ₁V(q₁))`, `(q₂, θ₂V(q₂) − (θ₂ − θ₁)V(q₁))` earns the reduced objective. -/
theorem nt_candidate_profit (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ q₂ : ℝ) :
    ntProfit lam c q₁ (θ₁ * V q₁) q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) =
      ntReduced V θ₁ θ₂ lam c q₁ q₂ := by
  unfold ntProfit ntHighTariff ntReduced
  ring

/-- The menu with binding (3.3) and (3.4) is feasible when `V(q₁) ≥ 0` and
`(θ₂ − θ₁)(V(q₂) − V(q₁)) ≥ 0`. -/
theorem nt_candidate_feasible {V : ℝ → ℝ} {θ₁ θ₂ q₁ q₂ : ℝ} (h12 : θ₁ ≤ θ₂) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hV1 : 0 ≤ V q₁) (hV12 : 0 ≤ (θ₂ - θ₁) * (V q₂ - V q₁)) :
    NTFeasible V θ₁ θ₂ q₁ (θ₁ * V q₁) q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) := by
  unfold NTFeasible ntUtil ntHighTariff
  have := mul_nonneg (sub_nonneg.2 h12) hV1
  refine ⟨hq₁, hq₂, by linarith, by linarith, by linarith, by linarith⟩

/-- **Claim** (Tirole, §3.5.1.1, p. 153), "the monopolist serves both types (which will occur if
`lam` is sufficiently large)". Necessary condition in the general model: if `c > 0`, `V(0) = 0`
and the reduced problem is solved with `q₁ > 0`, `V(q₁) ≥ 0`, then the virtual taste is
positive, equivalently `lam > (θ₂ − θ₁)/θ₂`. (Sufficiency in the example:
`claim_3_5_1_1_a_example`.) -/
theorem claim_3_5_1_1_a {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 < lam) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc : 0 < c) (hV0 : V 0 = 0) (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂)
    (hq₁ : 0 < q₁) (hV1 : 0 ≤ V q₁) :
    0 < ntVirtualTaste lam θ₁ θ₂ ∧ (θ₂ - θ₁) / θ₂ < lam := by
  have a := h.2.2 0 q₂ le_rfl h.2.1
  rw [nt_reduced_eq hl0.ne', nt_reduced_eq hl0.ne'] at a
  have hs : typeNetSurplus V (ntVirtualTaste lam θ₁ θ₂) c 0 ≤
      typeNetSurplus V (ntVirtualTaste lam θ₁ θ₂) c q₁ := by
    have := le_of_add_le_add_right a
    exact le_of_mul_le_mul_left this hl0
  unfold typeNetSurplus at hs
  rw [hV0] at hs
  have hpos : 0 < ntVirtualTaste lam θ₁ θ₂ := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hV1, mul_pos hc hq₁]
  refine ⟨hpos, ?_⟩
  have h2 : 0 < θ₂ := h1.trans h12
  unfold ntVirtualTaste at hpos
  have e : lam * ((1 - lam) / lam * (θ₂ - θ₁)) = (1 - lam) * (θ₂ - θ₁) := by field_simp
  rw [div_lt_iff₀ h2]
  nlinarith [mul_pos hl0 hpos]

/-- **Claim** (Tirole, §3.5.1.1, p. 153). Because the monopolist benefits from high prices,
at every optimal menu (3.3) binds, `T₁ = θ₁V(q₁)`, and then (3.4) binds,
`T₂ = θ₂V(q₂) − θ₂V(q₁) + T₁ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)` (for `0 < lam < 1`, `θ₁ ≤ θ₂` and
`V(q₁) ≥ 0`). -/
theorem claim_3_5_1_1_b {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    T₁ = θ₁ * V q₁ ∧ T₂ = ntHighTariff V θ₁ θ₂ q₁ q₂ := by
  obtain ⟨hf, hopt⟩ := h
  have hic := nt_ic_sum hf.2.2.2.2.1 hf.2.2.2.2.2
  have hc := hopt _ _ _ _ (nt_candidate_feasible h12 hf.1 hf.2.1 hV1 hic)
  obtain ⟨b1, -, b2⟩ := eq_3_4 hf
  unfold ntProfit at hc
  have p1 : 0 ≤ lam * (θ₁ * V q₁ - T₁) := mul_nonneg hl0.le (by linarith)
  have p2 : 0 ≤ (1 - lam) * (ntHighTariff V θ₁ θ₂ q₁ q₂ - T₂) :=
    mul_nonneg (by linarith) (by linarith)
  have z1 : lam * (θ₁ * V q₁ - T₁) = 0 := by linarith
  have z2 : (1 - lam) * (ntHighTariff V θ₁ θ₂ q₁ q₂ - T₂) = 0 := by linarith
  rcases mul_eq_zero.1 z1 with h | h
  · exact absurd h hl0.ne'
  rcases mul_eq_zero.1 z2 with h' | h'
  · exact absurd h' (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Claim** (Tirole, §3.5.1.1, p. 153), the economic content of the binding constraints: at an
optimal menu `T₁` appropriates the low type's surplus, and the high type keeps the rent
`θ₂V(q₁) − T₁ = (θ₂ − θ₁)V(q₁)`, which is also his surplus from his own bundle. -/
theorem claim_3_5_1_1_c {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ntUtil V θ₁ q₁ T₁ = 0 ∧ ntUtil V θ₂ q₁ T₁ = (θ₂ - θ₁) * V q₁ ∧
      ntUtil V θ₂ q₂ T₂ = (θ₂ - θ₁) * V q₁ := by
  obtain ⟨e1, e2⟩ := claim_3_5_1_1_b hl0 hl1 h12 hV1 h
  unfold ntUtil
  rw [e1, e2]
  unfold ntHighTariff
  refine ⟨by ring, by ring, by ring⟩

/-- **Claim** (Tirole, §3.5.1.1, p. 154), the reduced problem. If `(q₁, q₂)` solves
`max λ[θ₁V(q₁) − cq₁] + (1 − λ)[θ₂V(q₂) − cq₂ − (θ₂ − θ₁)V(q₁)]` over `q₁, q₂ ≥ 0`
(`0 ≤ lam < 1`, `θ₁ ≤ θ₂`, `V(q₁) ≥ 0`), then the menu `(q₁, θ₁V(q₁))`,
`(q₂, θ₂V(q₂) − (θ₂ − θ₁)V(q₁))` is an optimal nonlinear tariff: it satisfies all four
constraints (including the ignored incentive constraint of `θ₁`) and no feasible menu earns
more. -/
theorem claim_3_5_1_1_d {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (h12 : θ₁ ≤ θ₂) (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) (hV1 : 0 ≤ V q₁) :
    IsNTOptimal V θ₁ θ₂ lam c q₁ (θ₁ * V q₁) q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) := by
  refine ⟨nt_candidate_feasible h12 h.1 h.2.1 hV1 (nt_reduced_V_le hl0 hl1 h),
    fun x₁ S₁ x₂ S₂ hf => ?_⟩
  rw [nt_candidate_profit]
  exact (nt_profit_le_reduced hl0 hl1.le hf).trans (h.2.2 x₁ x₂ hf.1 hf.2.1)

/-- **Claim** (Tirole, §3.5.1.1, p. 154), converse: when the reduced problem has a solution
`(r₁, r₂)` with `V(r₁) ≥ 0`, the quantities of every optimal menu (with `V(q₁) ≥ 0`) solve the
reduced problem. -/
theorem claim_3_5_1_1_e {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ r₁ r₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) (hr : IsNTReducedSolution V θ₁ θ₂ lam c r₁ r₂)
    (hVr : 0 ≤ V r₁) : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂ := by
  obtain ⟨e1, e2⟩ := claim_3_5_1_1_b hl0 hl1 h12 hV1 h
  refine ⟨h.1.1, h.1.2.1, fun x y hx hy => ?_⟩
  have hp : ntProfit lam c q₁ T₁ q₂ T₂ = ntReduced V θ₁ θ₂ lam c q₁ q₂ := by
    rw [e1, e2, nt_candidate_profit]
  have hcand := h.2 _ _ _ _ (claim_3_5_1_1_d hl0.le hl1 h12 hr hVr).1
  rw [nt_candidate_profit] at hcand
  linarith [hr.2.2 x y hx hy]

/-- **(3.5)** (Tirole, §3.5.1.1, p. 154), without derivatives. At a solution of the reduced
problem (`lam > 0`, `θ₁ > 0`, positive virtual taste `θ₁'`), `q₁` maximises
`θ₁'V(q) − cq`, i.e. it is the demand of type `θ₁` at the marginal price
`c/(1 − ((1 − lam)/lam)(θ₂ − θ₁)/θ₁)`. -/
theorem eq_3_5 {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 < lam) (h1 : 0 < θ₁)
    (hv : 0 < ntVirtualTaste lam θ₁ θ₂) (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) :
    IsTypeDemand V (ntVirtualTaste lam θ₁ θ₂) c q₁ ∧
      IsTypeDemand V θ₁ (ntLowPrice lam θ₁ θ₂ c) q₁ := by
  have hd : IsTypeDemand V (ntVirtualTaste lam θ₁ θ₂) c q₁ := by
    refine ⟨h.1, fun x hx => ?_⟩
    have a := h.2.2 x q₂ hx h.2.1
    rw [nt_reduced_eq hl0.ne', nt_reduced_eq hl0.ne'] at a
    exact le_of_mul_le_mul_left (le_of_add_le_add_right a) hl0
  refine ⟨hd, ?_⟩
  have e : ntLowPrice lam θ₁ θ₂ c = θ₁ / ntVirtualTaste lam θ₁ θ₂ * c := by
    have hD : 1 - (1 - lam) / lam * (θ₂ - θ₁) / θ₁ = ntVirtualTaste lam θ₁ θ₂ / θ₁ := by
      unfold ntVirtualTaste
      field_simp
    rw [ntLowPrice, hD]
    field_simp
  rw [e]
  exact nt_demand_rescale hv h1 hd

/-- **(3.5)** (Tirole, §3.5.1.1, p. 154), first-order form:
`θ₁V'(q₁) = c/(1 − ((1 − lam)/lam)(θ₂ − θ₁)/θ₁)` at an interior solution `q₁ > 0`. -/
theorem eq_3_5_foc {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ v : ℝ} (hl0 : 0 < lam) (h1 : 0 < θ₁)
    (hvt : 0 < ntVirtualTaste lam θ₁ θ₂) (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂)
    (hq₁ : 0 < q₁) (hv : HasDerivAt V v q₁) : θ₁ * v = ntLowPrice lam θ₁ θ₂ c :=
  nt_demand_foc hv hq₁ (eq_3_5 hl0 h1 hvt h).2

/-- **(3.6)** (Tirole, §3.5.1.1, p. 154). At a solution of the reduced problem (`lam < 1`),
`q₂` maximises `θ₂V(q) − cq`: it is the demand `D₂(c)`, the socially optimal quantity. -/
theorem eq_3_6 {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl1 : lam < 1)
    (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) : IsTypeDemand V θ₂ c q₂ := by
  refine ⟨h.2.1, fun y hy => ?_⟩
  have a := h.2.2 q₁ y h.1 hy
  unfold ntReduced at a
  have h' : (1 - lam) * (θ₂ * V y - c * y) ≤ (1 - lam) * (θ₂ * V q₂ - c * q₂) := by linarith
  unfold typeNetSurplus
  exact le_of_mul_le_mul_left h' (by linarith)

/-- **(3.6)** (Tirole, §3.5.1.1, p. 154), first-order form: `θ₂V'(q₂) = c` at `q₂ > 0`. -/
theorem eq_3_6_foc {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ v : ℝ} (hl1 : lam < 1)
    (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) (hq₂ : 0 < q₂) (hv : HasDerivAt V v q₂) :
    θ₂ * v = c :=
  nt_demand_foc hv hq₂ (eq_3_6 hl1 h)

/-- **Claim** (Tirole, §3.5.1.1, p. 154), "this proves conclusion 3". At a solution of the
reduced problem with `0 < lam < 1`, `0 < θ₁ < θ₂`, `c > 0`, `V(0) = 0`, `q₁ > 0`, `V(q₁) ≥ 0`
and `V` differentiable at `q₁`: `q₂` is socially optimal (a demand of `θ₂` at `c`); `q₁` is
below every socially optimal quantity of `θ₁`; `q₁ < q₂`; and `θ₁V'(q₁) > c`. -/
theorem claim_3_5_1_1_f {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hc : 0 < c) (hV0 : V 0 = 0)
    (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) (hq₁ : 0 < q₁) (hV1 : 0 ≤ V q₁)
    (hdiff : DifferentiableAt ℝ V q₁) :
    IsTypeDemand V θ₂ c q₂ ∧ (∀ d₁, IsTypeDemand V θ₁ c d₁ → q₁ < d₁) ∧ q₁ < q₂ ∧
      ∀ v, HasDerivAt V v q₁ → c < θ₁ * v := by
  have hvt := (claim_3_5_1_1_a hl0 h1 h12 hc hV0 h hq₁ hV1).1
  have hlt : ntVirtualTaste lam θ₁ θ₂ < θ₁ := by
    unfold ntVirtualTaste
    have : 0 < (1 - lam) / lam * (θ₂ - θ₁) :=
      mul_pos (div_pos (by linarith) hl0) (by linarith)
    linarith
  obtain ⟨hd', hdP⟩ := eq_3_5 hl0 h1 hvt h
  have hP : c < ntLowPrice lam θ₁ θ₂ c := by
    have e : ntLowPrice lam θ₁ θ₂ c = θ₁ / ntVirtualTaste lam θ₁ θ₂ * c := by
      have hD : 1 - (1 - lam) / lam * (θ₂ - θ₁) / θ₁ = ntVirtualTaste lam θ₁ θ₂ / θ₁ := by
        unfold ntVirtualTaste
        field_simp
      rw [ntLowPrice, hD]
      field_simp
    rw [e]
    exact lt_mul_of_one_lt_left hc ((one_lt_div hvt).2 hlt)
  have h2 := eq_3_6 hl1 h
  refine ⟨h2, fun d₁ hd₁ => ?_, ?_, fun v hv => ?_⟩
  · refine lt_of_le_of_ne (tt_demand_anti hd₁ hdP hP) fun heq => ?_
    rw [← heq] at hd₁
    exact tt_demand_not_max_of_ne hdiff hq₁ hdP hP.ne hd₁
  · have hθ2 : 0 < θ₂ := h1.trans h12
    have hq := nt_demand_rescale hvt hθ2 hd'
    have hcp : c < θ₂ / ntVirtualTaste lam θ₁ θ₂ * c :=
      lt_mul_of_one_lt_left hc ((one_lt_div hvt).2 (hlt.trans h12))
    refine lt_of_le_of_ne (tt_demand_anti h2 hq hcp) fun heq => ?_
    rw [← heq] at h2
    exact tt_demand_not_max_of_ne hdiff hq₁ hq hcp.ne h2
  · rw [nt_demand_foc hv hq₁ hdP]
    exact hP

/-- **Claim** (Tirole, §3.5.1.1, p. 154), the ignored incentive constraint of the low type.
With `T₂ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)` and `T₁ = θ₁V(q₁)`, `0 ≥ θ₁V(q₂) − T₂` is equivalent to
`0 ≥ −(θ₂ − θ₁)[V(q₂) − V(q₁)]`, and it holds at every solution of the reduced problem. -/
theorem claim_3_5_1_1_g {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} :
    (ntUtil V θ₁ q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) ≤ 0 ↔
      -((θ₂ - θ₁) * (V q₂ - V q₁)) ≤ 0) ∧
    (0 ≤ lam → lam < 1 → IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂ →
      ntUtil V θ₁ q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) ≤ ntUtil V θ₁ q₁ (θ₁ * V q₁)) := by
  have e : ntUtil V θ₁ q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) = -((θ₂ - θ₁) * (V q₂ - V q₁)) := by
    unfold ntUtil ntHighTariff; ring
  refine ⟨by rw [e], fun hl0 hl1 h => ?_⟩
  rw [e]
  have := nt_reduced_V_le hl0 hl1 h
  unfold ntUtil
  linarith

/-! ### Upward-binding individual rationality (p. 154) -/

/-- The value `Ũ(θ) = max_{q̃ ≥ 0} [kθV(q̃) − c̃q̃]` of a substitute with utility `kθV(q̃)` sold
competitively at `c̃` (Tirole, p. 154, fn. 46): `u` is attained at a maximiser `q̃`. -/
def IsSubstituteValue (V : ℝ → ℝ) (k ct θ u : ℝ) : Prop :=
  ∃ qt, IsTypeDemand V (k * θ) ct qt ∧ u = typeNetSurplus V (k * θ) ct qt

/-- **Claim** (Tirole, §3.5.1.1, p. 154), the superior substitute. With `k > 0` the substitute
is the good itself at the marginal price `c̃/k`, which is `≥ c` when `c̃ ≥ kc`; and its value
rises with the taste faster than the low type's: `Ũ(θ₂) − Ũ(θ₁) ≥ k(θ₂ − θ₁)V(q̃₁) ≥ 0`
(for `θ₁ ≤ θ₂`, `k ≥ 0`, `V(q̃₁) ≥ 0`), which is why the constraint may bind upward. -/
theorem claim_3_5_1_1_h {V : ℝ → ℝ} {k c ct θ θ₁ θ₂ q qt₁ u₁ u₂ : ℝ} :
    (0 < k → (IsTypeDemand V (k * θ) ct q ↔ IsTypeDemand V θ (ct / k) q)) ∧
    (0 < k → k * c ≤ ct → c ≤ ct / k) ∧
    (0 ≤ k → θ₁ ≤ θ₂ → 0 ≤ V qt₁ → IsTypeDemand V (k * θ₁) ct qt₁ →
      u₁ = typeNetSurplus V (k * θ₁) ct qt₁ → IsSubstituteValue V k ct θ₂ u₂ →
      k * (θ₂ - θ₁) * V qt₁ ≤ u₂ - u₁ ∧ 0 ≤ u₂ - u₁) := by
  refine ⟨fun hk => ?_, fun hk hc => (le_div_iff₀ hk).2 (by linarith), ?_⟩
  · have e : ct = k * (ct / k) := by field_simp
    conv_lhs => rw [e]
    exact (nt_isTypeDemand_smul hk).symm
  · rintro hk h12 hV hd₁ rfl ⟨qt₂, hd₂, rfl⟩
    have a := hd₂.2 qt₁ hd₁.1
    unfold typeNetSurplus at a ⊢
    have b := mul_nonneg (mul_nonneg hk (sub_nonneg.2 h12)) hV
    constructor <;> nlinarith

/-- **Footnote 46** (Tirole, p. 154). With the substitute, the high type's constraint is
`θ₂V(q₂) − T₂ ≥ Ũ(θ₂) = max_{q̃}[kθ₂V(q̃) − c̃q̃]`: when the maximum is attained this is
equivalent to `θ₂V(q₂) − T₂ ≥ kθ₂V(q̃) − c̃q̃` for every `q̃ ≥ 0`. -/
theorem footnote_3_46 {V : ℝ → ℝ} {k ct θ₂ q₂ T₂ u : ℝ} (hu : IsSubstituteValue V k ct θ₂ u) :
    u ≤ ntUtil V θ₂ q₂ T₂ ↔ ∀ qt, 0 ≤ qt → k * θ₂ * V qt - ct * qt ≤ ntUtil V θ₂ q₂ T₂ := by
  obtain ⟨qt, hd, rfl⟩ := hu
  exact ⟨fun h y hy => (hd.2 y hy).trans h, fun h => h qt hd.1⟩

/-- **Claim** (Tirole, §3.5.1.1, p. 154), "the individual rationality constraint ... may be
upward binding". With the substitute, the low type's constraint and incentive compatibility no
longer imply the high type's: `V = quadV`, `θ₁ = 1`, `θ₂ = 2`, `k = 1`, `c = 1/4`, `c̃ = 1/2`
(so `Ũ(1) = 1/8`, `Ũ(2) = 9/16`), and the single bundle `(1/2, 1/4)` offered to both types. -/
theorem claim_3_5_1_1_i :
    IsSubstituteValue quadV 1 (1 / 2) 1 (1 / 8) ∧ IsSubstituteValue quadV 1 (1 / 2) 2 (9 / 16) ∧
      (1 : ℝ) * (1 / 4) ≤ 1 / 2 ∧
      ntUtil quadV 2 (1 / 2) (1 / 4) ≤ ntUtil quadV 2 (1 / 2) (1 / 4) ∧
      1 / 8 ≤ ntUtil quadV 1 (1 / 2) (1 / 4) ∧ ntUtil quadV 2 (1 / 2) (1 / 4) < 9 / 16 := by
  refine ⟨⟨quadDemand 1 (1 / 2), ?_, ?_⟩, ⟨quadDemand 2 (1 / 2), ?_, ?_⟩, by norm_num, le_rfl,
    ?_, ?_⟩
  · rw [one_mul]; exact (claim_3_3_1_d (by norm_num) (by norm_num)).1
  · norm_num [typeNetSurplus, quadV, quadDemand]
  · rw [one_mul]; exact (claim_3_3_1_d (by norm_num) (by norm_num)).1
  · norm_num [typeNetSurplus, quadV, quadDemand]
  · norm_num [ntUtil, quadV]
  · norm_num [ntUtil, quadV]

/-! ### §3.3.2 Fully nonlinear tariffs (pp. 148-149) -/

/-- **Footnote 28** (Tirole, p. 148), the sorting condition. Type `θ`'s indifference curve
`T = θV(q) − u` in the `(q, T)` plane has slope `θV'(q)`, so where curves cross the type-`θ₂`
curve is steeper (`V'(q) > 0`, `θ₁ < θ₂`). -/
theorem footnote_3_28 {V : ℝ → ℝ} {θ₁ θ₂ u₁ u₂ q v : ℝ} (hv : HasDerivAt V v q) (hvpos : 0 < v)
    (h12 : θ₁ < θ₂) :
    HasDerivAt (fun x => θ₁ * V x - u₁) (θ₁ * v) q ∧
      HasDerivAt (fun x => θ₂ * V x - u₂) (θ₂ * v) q ∧ θ₁ * v < θ₂ * v :=
  ⟨(hv.const_mul θ₁).sub_const u₁, (hv.const_mul θ₂).sub_const u₂,
    mul_lt_mul_of_pos_right h12 hvpos⟩

/-- **Footnote 28** (Tirole, p. 148), single crossing: indifference curves of different types
meet at two quantities only if `V` takes the same value there (never, for `V` injective). -/
theorem footnote_3_28_single_crossing {V : ℝ → ℝ} {θ₁ θ₂ u₁ u₂ x y : ℝ} (h12 : θ₁ ≠ θ₂)
    (hx : θ₁ * V x - u₁ = θ₂ * V x - u₂) (hy : θ₁ * V y - u₁ = θ₂ * V y - u₂) : V x = V y := by
  have h : (θ₂ - θ₁) * (V x - V y) = 0 := by linarith
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h).symm h12
  · linarith

/-- **Claim** (Tirole, §3.3.2, p. 148). Under a two-part tariff `A + pq` (`p > 0`) none of the
personal-arbitrage constraints binds: with positive demands `qᵢ = Dᵢ(p)` (`V` differentiable
there, `0 < θ₁ < θ₂`), type `θ₂` strictly prefers `B₂` to `B₁` and type `θ₁` strictly prefers
`B₁` to `B₂`. -/
theorem claim_3_3_2_a {V : ℝ → ℝ} {θ₁ θ₂ p A q₁ q₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂)
    (hp : 0 < p) (hd₁ : IsTypeDemand V θ₁ p q₁) (hd₂ : IsTypeDemand V θ₂ p q₂) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hV₁ : DifferentiableAt ℝ V q₁) (hV₂ : DifferentiableAt ℝ V q₂) :
    ntUtil V θ₂ q₁ (A + p * q₁) < ntUtil V θ₂ q₂ (A + p * q₂) ∧
      ntUtil V θ₁ q₂ (A + p * q₂) < ntUtil V θ₁ q₁ (A + p * q₁) := by
  have e : ∀ θ q, ntUtil V θ q (A + p * q) = typeNetSurplus V θ p q - A := by
    intro θ q; unfold ntUtil typeNetSurplus; ring
  simp only [e]
  have a := nt_lt_of_not_demand hd₂ hq₁.le
    (nt_not_demand_of_taste_ne hV₁ hq₁ h1 (h1.trans h12) h12.ne hp.ne' hd₁)
  have b := nt_lt_of_not_demand hd₁ hq₂.le
    (nt_not_demand_of_taste_ne hV₂ hq₂ (h1.trans h12) h1 h12.ne' hp.ne' hd₂)
  constructor <;> linarith

/-- **Footnote 29** (Tirole, p. 148). Type `θ₁` does not want to choose `C₂ = (q, T)` on type
`θ₂`'s indifference curve through `B₁ = (q₁, T₁)`, provided `V(q) ≥ V(q₁)` and `θ₁ ≤ θ₂`. -/
theorem footnote_3_29 {V : ℝ → ℝ} {θ₁ θ₂ q₁ T₁ q : ℝ} (h12 : θ₁ ≤ θ₂) (hV : V q₁ ≤ V q) :
    ntUtil V θ₁ q (ntC2Tariff V θ₂ q₁ T₁ q) ≤ ntUtil V θ₁ q₁ T₁ := by
  unfold ntUtil ntC2Tariff
  nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 hV)]

/-- **Claim** (Tirole, §3.3.2, p. 148), "the two-part tariff is not optimal". Take a two-part
tariff `A + pq` with `c < p` (`0 ≤ c`; the optimal one has `c < p₃`, `claim_3_3_1_4_c`) that
both types accept (`A ≤ S₁(p)`), with demands `qᵢ = Dᵢ(p)`, `q₂ > 0`, `V` nondecreasing on
`q ≥ 0`, differentiable at `q₂`, `V(q₁) ≥ 0`. Its menu `B₁, B₂` is feasible; replacing `B₂` by
`C₂ = (D₂(c), T)` on type `θ₂`'s indifference curve through `B₁` keeps the menu feasible and
strictly raises the profit when `lam < 1`. -/
theorem claim_3_3_2_b {V : ℝ → ℝ} {θ₁ θ₂ lam c p A q₁ q₂ q₂' : ℝ} (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hl1 : lam < 1) (hc : 0 ≤ c) (hcp : c < p)
    (hVm : MonotoneOn V (Set.Ici 0)) (hV1 : 0 ≤ V q₁) (hd₁ : IsTypeDemand V θ₁ p q₁)
    (hd₂ : IsTypeDemand V θ₂ p q₂) (hd₂' : IsTypeDemand V θ₂ c q₂')
    (hA : A ≤ typeNetSurplus V θ₁ p q₁) (hq₂ : 0 < q₂) (hV₂ : DifferentiableAt ℝ V q₂) :
    NTFeasible V θ₁ θ₂ q₁ (A + p * q₁) q₂ (A + p * q₂) ∧
      NTFeasible V θ₁ θ₂ q₁ (A + p * q₁) q₂' (ntC2Tariff V θ₂ q₁ (A + p * q₁) q₂') ∧
      ntProfit lam c q₁ (A + p * q₁) q₂ (A + p * q₂) <
        ntProfit lam c q₁ (A + p * q₁) q₂' (ntC2Tariff V θ₂ q₁ (A + p * q₁) q₂') := by
  have hp : 0 < p := lt_of_le_of_lt hc hcp
  have e : ∀ θ q, ntUtil V θ q (A + p * q) = typeNetSurplus V θ p q - A := by
    intro θ q; unfold ntUtil typeNetSurplus; ring
  have hθV : 0 ≤ (θ₂ - θ₁) * V q₁ := mul_nonneg (by linarith) hV1
  have hs12 : typeNetSurplus V θ₁ p q₁ ≤ typeNetSurplus V θ₂ p q₁ := by
    unfold typeNetSurplus; linarith
  have hic2 := hd₂.2 q₁ hd₁.1
  have hic1 := hd₁.2 q₂ hd₂.1
  -- q₁ ≤ q₂', hence V(q₁) ≤ V(q₂')
  have hθ2 : 0 < θ₂ := h1.trans h12
  have hq1' := nt_demand_rescale h1 hθ2 hd₁
  have hcp' : c < θ₂ / θ₁ * p :=
    hcp.trans (lt_mul_of_one_lt_left hp ((one_lt_div h1).2 h12))
  have hqq : q₁ ≤ q₂' := tt_demand_anti hd₂' hq1' hcp'
  have hVq : V q₁ ≤ V q₂' := hVm (Set.mem_Ici.2 hd₁.1) (Set.mem_Ici.2 hd₂'.1) hqq
  refine ⟨⟨hd₁.1, hd₂.1, ?_, ?_, ?_, ?_⟩, ⟨hd₁.1, hd₂'.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e]; linarith
  · rw [e]; linarith
  · rw [e, e]; linarith
  · rw [e, e]; linarith
  · rw [e]; linarith
  · unfold ntUtil ntC2Tariff; unfold typeNetSurplus at hA hs12; linarith
  · unfold ntUtil ntC2Tariff; linarith
  · exact footnote_3_29 h12.le hVq
  · have hn := tt_demand_not_max_of_ne hV₂ hq₂ hd₂ hcp.ne
    have hlt := nt_lt_of_not_demand hd₂' hd₂.1 hn
    unfold ntProfit ntC2Tariff
    unfold typeNetSurplus at hlt hic2
    have : 0 < (1 - lam) * ((θ₂ * V q₂' - c * q₂') - (θ₂ * V q₂ - c * q₂) +
        ((θ₂ * V q₂ - p * q₂) - (θ₂ * V q₁ - p * q₁))) :=
      mul_pos (by linarith) (by linarith)
    linarith

/-- **Claim** (Tirole, §3.3.2, pp. 148-149), the construction of `C₂`. On type `θ₂`'s
indifference curve `T = θ₂V(q) − u`, the monopolist's profit `T − cq` is maximised exactly at
the socially optimal quantities, the demands of `θ₂` at `c`: `q₂ = D₂(c)`. -/
theorem claim_3_3_2_c {V : ℝ → ℝ} {θ₂ c u q : ℝ} :
    (0 ≤ q ∧ ∀ y, 0 ≤ y → (θ₂ * V y - u) - c * y ≤ (θ₂ * V q - u) - c * q) ↔
      IsTypeDemand V θ₂ c q := by
  unfold IsTypeDemand typeNetSurplus
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, fun y hy => by linarith [h y hy]⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, fun y hy => by linarith [h y hy]⟩

/-- **Claim** (Tirole, §3.3.2, p. 149), tangency at `C₂`: at an interior `q > 0` the slope
`θ₂V'(q)` of the type-`θ₂` indifference curve equals the slope `c` of the monopolist's. -/
theorem claim_3_3_2_c_foc {V : ℝ → ℝ} {θ₂ c q v : ℝ} (hv : HasDerivAt V v q) (hq : 0 < q)
    (h : IsTypeDemand V θ₂ c q) : θ₂ * v = c :=
  nt_demand_foc hv hq h

/-- **Conclusion 1** (Tirole, §3.3.2, p. 149; proved in §3.5.1.1). At an optimal nonlinear
tariff the low-demand consumers derive no net surplus, the high-demand consumers derive
`(θ₂ − θ₁)V(q₁)`, which is positive when `θ₁ < θ₂` and `V(q₁) > 0`. -/
theorem claim_3_3_2_d {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ < θ₂) (hV1 : 0 < V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ntUtil V θ₁ q₁ T₁ = 0 ∧ 0 < ntUtil V θ₂ q₂ T₂ := by
  obtain ⟨a, -, b⟩ := claim_3_5_1_1_c hl0 hl1 h12.le hV1.le h
  exact ⟨a, by rw [b]; exact mul_pos (sub_pos.2 h12) hV1⟩

/-- **Conclusion 2** (Tirole, §3.3.2, p. 149; proved in §3.5.1.1). At an optimal nonlinear
tariff the binding personal-arbitrage constraint is the high type's: he is indifferent between
the two bundles, while the low type's constraint has slack `(θ₂ − θ₁)(V(q₂) − V(q₁))`, positive
when `θ₁ < θ₂` and `V(q₁) < V(q₂)`. -/
theorem claim_3_3_2_e {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ntUtil V θ₂ q₂ T₂ = ntUtil V θ₂ q₁ T₁ ∧
      ntUtil V θ₁ q₁ T₁ - ntUtil V θ₁ q₂ T₂ = (θ₂ - θ₁) * (V q₂ - V q₁) ∧
      (θ₁ < θ₂ → V q₁ < V q₂ → ntUtil V θ₁ q₂ T₂ < ntUtil V θ₁ q₁ T₁) := by
  obtain ⟨e1, e2⟩ := claim_3_5_1_1_b hl0 hl1 h12 hV1 h
  have key : ntUtil V θ₁ q₁ T₁ - ntUtil V θ₁ q₂ T₂ = (θ₂ - θ₁) * (V q₂ - V q₁) := by
    unfold ntUtil; rw [e1, e2]; unfold ntHighTariff; ring
  refine ⟨by unfold ntUtil; rw [e1, e2]; unfold ntHighTariff; ring, key, fun h' hv => ?_⟩
  have := mul_pos (sub_pos.2 h') (sub_pos.2 hv)
  linarith

/-- **Conclusion 3** (Tirole, §3.3.2, p. 149; proved in §3.5.1.1, p. 154). At an optimal
nonlinear tariff (with `0 < lam < 1`, `0 < θ₁ < θ₂`, `c > 0`, `V(0) = 0`, `q₁ > 0`,
`V(q₁) ≥ 0`, `V` differentiable at `q₁`, and a solution `(r₁, r₂)` of the reduced problem with
`V(r₁) ≥ 0`), the high-demand consumers purchase the socially optimal quantity `q₂ = D₂(c)`
(equal to `D₂(c)` when `V` is strictly concave, by MWG's `oc_argmax_unique`), the low-demand
consumers a suboptimal `q₁ < D₁(c)`. -/
theorem claim_3_3_2_f {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ r₁ r₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hc : 0 < c) (hV0 : V 0 = 0)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) (hq₁ : 0 < q₁) (hV1 : 0 ≤ V q₁)
    (hdiff : DifferentiableAt ℝ V q₁) (hr : IsNTReducedSolution V θ₁ θ₂ lam c r₁ r₂)
    (hVr : 0 ≤ V r₁) :
    IsTypeDemand V θ₂ c q₂ ∧ (∀ d₁, IsTypeDemand V θ₁ c d₁ → q₁ < d₁) ∧
      (StrictConcaveOn ℝ (Set.Ici 0) V → ∀ d₂, IsTypeDemand V θ₂ c d₂ → q₂ = d₂) := by
  have hred := claim_3_5_1_1_e hl0 hl1 h12.le hV1 h hr hVr
  obtain ⟨a, b, -, -⟩ := claim_3_5_1_1_f hl0 hl1 h1 h12 hc hV0 hred hq₁ hV1 hdiff
  refine ⟨a, b, fun hcv d₂ hd₂ => ?_⟩
  have hsc : StrictConcaveOn ℝ (Set.Ici 0) (typeNetSurplus V θ₂ c) := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy s t hs ht hst => ?_⟩
    have := hcv.2 hx hy hxy hs ht hst
    simp only [smul_eq_mul, typeNetSurplus] at this ⊢
    nlinarith [mul_lt_mul_of_pos_left this (h1.trans h12)]
  exact MWG.MechanismDesign.oc_argmax_unique hsc a hd₂

/-- **Footnote 31** (Tirole, p. 149). Lowering `q₁` while compensating type `θ₁` through
`T₁(q) = θ₁V(q) − u` (`δT₁ = θ₁V'(q₁)δq₁`) leaves type `θ₁` indifferent, while type `θ₂`'s
utility from that bundle, `θ₂V(q) − T₁(q)`, has derivative `(θ₂ − θ₁)V'(q₁)` and strictly falls
when `q` falls (`V` strictly increasing on `q ≥ 0`, `θ₁ < θ₂`). -/
theorem footnote_3_31 {V : ℝ → ℝ} {θ₁ θ₂ u q₁ v : ℝ} (hv : HasDerivAt V v q₁) :
    HasDerivAt (fun q => θ₁ * V q - u) (θ₁ * v) q₁ ∧
      (∀ q, θ₁ * V q - (θ₁ * V q - u) = u) ∧
      HasDerivAt (fun q => θ₂ * V q - (θ₁ * V q - u)) ((θ₂ - θ₁) * v) q₁ ∧
      (θ₁ < θ₂ → StrictMonoOn V (Set.Ici 0) → ∀ q, 0 ≤ q → q < q₁ →
        θ₂ * V q - (θ₁ * V q - u) < θ₂ * V q₁ - (θ₁ * V q₁ - u)) := by
  refine ⟨(hv.const_mul θ₁).sub_const u, fun q => by ring, ?_, fun h12 hm q hq hlt => ?_⟩
  · have := (hv.const_mul θ₂).sub ((hv.const_mul θ₁).sub_const u)
    convert this using 1
    ring
  · have hV := hm (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (hq.trans hlt.le)) hlt
    nlinarith [mul_lt_mul_of_pos_left hV (sub_pos.2 h12)]

/-! ### §3.3.2.1 Welfare (p. 149) -/

/-- **Claim** (Tirole, §3.3.2.1, p. 149). Linear pricing is a special nonlinear tariff: at the
marginal price `p` the menu `(Dᵢ(p), pDᵢ(p))` is feasible (`V(0) = 0`) and earns the linear
profit `(p − c)D(p)`. -/
theorem claim_3_3_2_1_a {V D₁ D₂ : ℝ → ℝ} {θ₁ θ₂ lam c p : ℝ} (hV0 : V 0 = 0)
    (hd₁ : IsTypeDemand V θ₁ p (D₁ p)) (hd₂ : IsTypeDemand V θ₂ p (D₂ p)) :
    NTFeasible V θ₁ θ₂ (D₁ p) (p * D₁ p) (D₂ p) (p * D₂ p) ∧
      ntProfit lam c (D₁ p) (p * D₁ p) (D₂ p) (p * D₂ p) = linearProfit lam D₁ D₂ c p := by
  have e : ∀ θ q, ntUtil V θ q (p * q) = typeNetSurplus V θ p q := by
    intro θ q; unfold ntUtil typeNetSurplus; ring
  refine ⟨⟨hd₁.1, hd₂.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e]; exact tt_surplus_nonneg hV0 hd₁
  · rw [e]; exact tt_surplus_nonneg hV0 hd₂
  · rw [e, e]; exact hd₂.2 _ hd₁.1
  · rw [e, e]; exact hd₁.2 _ hd₂.1
  · unfold ntProfit linearProfit twoTypeDemand; ring

/-- **Claim** (Tirole, §3.3.2.1, p. 149), "the monopolist is made worse off" by forced linear
pricing: the profit at every linear price is at most the optimal nonlinear profit
(`max` over linear `≤ max` over nonlinear tariffs). -/
theorem claim_3_3_2_1_b {V D₁ D₂ : ℝ → ℝ} {θ₁ θ₂ lam c p q₁ T₁ q₂ T₂ : ℝ} (hV0 : V 0 = 0)
    (hd₁ : IsTypeDemand V θ₁ p (D₁ p)) (hd₂ : IsTypeDemand V θ₂ p (D₂ p))
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    linearProfit lam D₁ D₂ c p ≤ ntProfit lam c q₁ T₁ q₂ T₂ := by
  obtain ⟨hf, he⟩ := claim_3_3_2_1_a (lam := lam) (c := c) hV0 hd₁ hd₂
  rw [← he]
  exact h.2 _ _ _ _ hf

/-! ### The quadratic example -/

/-- **Claim** (Tirole, §3.5.1.1, p. 153), sufficiency in the example: with `0 < c < θ₂` the
virtual taste exceeds `c` (so the reduced solution serves the low type, `q₁ = 1 − c/θ₁' > 0`)
iff `lam > (θ₂ − θ₁)/(θ₂ − c)`, i.e. `lam` is sufficiently large. -/
theorem claim_3_5_1_1_a_example {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hc2 : c < θ₂) :
    c < ntVirtualTaste lam θ₁ θ₂ ↔ (θ₂ - θ₁) / (θ₂ - c) < lam := by
  have e : ntVirtualTaste lam θ₁ θ₂ - c = (lam * (θ₂ - c) - (θ₂ - θ₁)) / lam := by
    unfold ntVirtualTaste; field_simp; ring
  rw [div_lt_iff₀ (sub_pos.2 hc2), ← sub_pos, e, div_pos_iff_of_pos_right hl0, sub_pos]

/-- The example's optimal nonlinear tariff (Tirole, §3.5.1.1, pp. 153-154, with `V = quadV`):
for `0 < lam < 1`, `0 < θ₁ < θ₂`, `0 < c < θ₁'` (`θ₁'` the virtual taste), the menu
`q₁ = 1 − c/θ₁'`, `T₁ = θ₁(1 − (c/θ₁')²)/2`, `q₂ = 1 − c/θ₂`,
`T₂ = θ₂(1 − (c/θ₂)²)/2 − (θ₂ − θ₁)(1 − (c/θ₁')²)/2` is optimal, and
`q₁ < D₁(c) = 1 − c/θ₁ < q₂ = D₂(c)`. -/
theorem nt_quad_optimum {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc : 0 < c) (hcv : c < ntVirtualTaste lam θ₁ θ₂) :
    IsNTOptimal quadV θ₁ θ₂ lam c (quadDemand (ntVirtualTaste lam θ₁ θ₂) c)
        (θ₁ * (1 - (c / ntVirtualTaste lam θ₁ θ₂) ^ 2) / 2) (quadDemand θ₂ c)
        (θ₂ * (1 - (c / θ₂) ^ 2) / 2 - (θ₂ - θ₁) * (1 - (c / ntVirtualTaste lam θ₁ θ₂) ^ 2) / 2) ∧
      quadDemand (ntVirtualTaste lam θ₁ θ₂) c < quadDemand θ₁ c ∧
      quadDemand θ₁ c < quadDemand θ₂ c := by
  set t := ntVirtualTaste lam θ₁ θ₂ with ht
  have htpos : 0 < t := hc.trans hcv
  have hlt : t < θ₁ := by
    rw [ht]; unfold ntVirtualTaste
    have : 0 < (1 - lam) / lam * (θ₂ - θ₁) :=
      mul_pos (div_pos (by linarith) hl0) (by linarith)
    linarith
  have h2 : 0 < θ₂ := h1.trans h12
  have hred : IsNTReducedSolution quadV θ₁ θ₂ lam c (quadDemand t c) (quadDemand θ₂ c) :=
    nt_reducedSolution_of hl0 hl1.le (claim_3_3_1_d htpos hcv.le).1
      (claim_3_3_1_d h2 (by linarith)).1
  have hV1 : 0 ≤ quadV (quadDemand t c) := by
    have h0 : 0 ≤ quadDemand t c := (claim_3_3_1_d htpos hcv.le).1.1
    have h1' : quadDemand t c ≤ 1 := by
      unfold quadDemand; have := div_pos hc htpos; linarith
    unfold quadV; nlinarith
  have hopt := claim_3_5_1_1_d hl0.le hl1 h12.le hred hV1
  have e1 : θ₁ * quadV (quadDemand t c) = θ₁ * (1 - (c / t) ^ 2) / 2 := by
    unfold quadV quadDemand; ring
  have e2 : ntHighTariff quadV θ₁ θ₂ (quadDemand t c) (quadDemand θ₂ c) =
      θ₂ * (1 - (c / θ₂) ^ 2) / 2 - (θ₂ - θ₁) * (1 - (c / t) ^ 2) / 2 := by
    unfold ntHighTariff quadV quadDemand; ring
  rw [e1, e2] at hopt
  refine ⟨hopt, ?_, ?_⟩
  · unfold quadDemand
    have := div_lt_div_of_pos_left hc htpos hlt
    linarith
  · unfold quadDemand
    have := div_lt_div_of_pos_left hc h1 h12
    linarith

/-- A concrete instance (Tirole, §3.5.1.1, with `V = quadV`): `lam = 3/4`, `θ₁ = 2`, `θ₂ = 3`,
`c = 1` (virtual taste `5/3`). The optimal menu is `(2/5, 16/25)`, `(2/3, 76/75)`, and
`q₁ = 2/5 < D₁(1) = 1/2 < q₂ = D₂(1) = 2/3`. -/
theorem nt_quad_instance :
    IsNTOptimal quadV 2 3 (3 / 4) 1 (2 / 5) (16 / 25) (2 / 3) (76 / 75) ∧
      (2 / 5 : ℝ) < quadDemand 2 1 ∧ quadDemand 2 1 < 2 / 3 := by
  have ht : ntVirtualTaste (3 / 4) 2 3 = 5 / 3 := by unfold ntVirtualTaste; norm_num
  have h := nt_quad_optimum (lam := 3 / 4) (θ₁ := 2) (θ₂ := 3) (c := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ht]; norm_num)
  rw [ht] at h
  norm_num [quadDemand] at h ⊢
  exact h

end TIO.PriceDiscrimination
