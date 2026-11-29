/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.StrategicInteraction
import TIOProductSelection.ProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Deriv

/-!
# Vertical differentiation

Tirole, *The Theory of Industrial Organization*, §7.5.1, pp. 296-298.

Consumers with taste `θ`, uniform with density 1 on `[θ_, θ̄]`, `θ̄ = θ_ + 1`, get `θs − p` from
one unit of quality `s` at price `p` and `0` from not buying. Two firms with qualities
`0 < s₁ < s₂` and unit cost `c` compete in prices. The demands are Chapter 2's
`TIO.ProductSelection.demandHigh`/`demandLow` (`N = 1`) for the uniform measure `vdMeasure`
(`vdD₁`, `vdD₂`): Lebesgue measures of the sets of buyers, including the participation
constraint and the price regions where a firm has no demand. `vdD₁_eq`, `vdD₂_eq` compute
them in closed form for all prices.

* `claim_7_5_a`: in the covered region the demands are `D₁ = (p₂ − p₁)/Δs − θ_`,
  `D₂ = θ̄ − (p₂ − p₁)/Δs`.
* `claim_7_5_b`: under Assumptions 1 and 2, `(p₁ᶜ, p₂ᶜ)` is a Nash equilibrium (Chapter 5's
  `IsNashPair`) of the price game with the GLOBAL demands, with demands `(θ̄ − 2θ_)/3`,
  `(2θ̄ − θ_)/3` and profits `(θ̄ − 2θ_)²Δs/9`, `(2θ̄ − θ_)²Δs/9`;
  `claim_7_5_b_reaction` (reaction functions, global maxima of the interior profits),
  `claim_7_5_b_unique` (their unique intersection), `claim_7_5_b_unique_global` (the ONLY
  Nash equilibrium of the global game, boundary `θ̄ = 2θ_` included; steps `vd_eqm_cost`,
  `vd_guarantee`, `vd_eqm_boundary`, `vd_eqm_firm1_sells`, `vd_eqm_firm2_foc`,
  `vd_eqm_firm1_low`, `vd_eqm_firm1_high`), `claim_7_5_b_ranking` (higher price and
  profit for the high quality), `claim_7_5_b_bertrand` (`Δs = 0`: marginal-cost pricing).
* `footnote_7_35`; `claim_7_5_c`: in the quality game on `[s_, s̄]` the pure equilibria are
  exactly `(s_, s̄)` and `(s̄, s_)` when `θ̄ > 2θ_`; `claim_7_5_c_boundary`: when `θ̄ = 2θ_`
  they are all pairs with one quality at `s̄`; `claim_7_5_c_bridge` (the reduced-form profits
  are the price-equilibrium profits); `claim_7_5_c_sequential` (sequential choice).
* `claim_7_5_d` (precise part): a low quality no consumer values above cost earns no profit.
* `claim_7_5_e` (corrected): when `θ̄ < 2θ_`, firm 1 charges `c` and firm 2 the limit price
  `c + Δ_`, serving everyone, profit `Δ_`; `claim_7_5_e_printed_false`: the printed
  `c + Δ̄/2` is not an equilibrium price.
* `footnote_7_37`: for convex `c(s)`, every `θ ≥ θ_` prefers `s̄` at marginal-cost prices iff
  `θ_ ≥ c'(s̄)` (left derivative); `footnote_7_37_constant`.

Departures (docs/corrections.md): qualities are positive (`0 < s₁`); claim (e) is corrected.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition TIO.ProductSelection

/-! ### The model (p. 296) -/

/-- The population of consumers: `θ` uniform with density 1 on `[θ_, θ̄]`, `θ̄ = θ_ + 1`
(Tirole, §7.5.1, p. 296). -/
noncomputable def vdMeasure (θl : ℝ) : Measure ℝ := volume.restrict (Set.Icc θl (θl + 1))

/-- Demand for the low quality `s₁` (Tirole, §7.5.1, p. 296): Chapter 2's `demandLow`. -/
noncomputable def vdD₁ (θl s₁ s₂ p₁ p₂ : ℝ) : ℝ := demandLow (vdMeasure θl) 1 s₁ s₂ p₁ p₂

/-- Demand for the high quality `s₂` (Tirole, §7.5.1, p. 296): Chapter 2's `demandHigh`. -/
noncomputable def vdD₂ (θl s₁ s₂ p₁ p₂ : ℝ) : ℝ := demandHigh (vdMeasure θl) 1 s₁ s₂ p₁ p₂

/-- Firm 1's profit `(p₁ − c)D₁(p₁, p₂)` (own price first) (Tirole, p. 296). -/
noncomputable def vdProfit₁ (θl s₁ s₂ c p₁ p₂ : ℝ) : ℝ := (p₁ - c) * vdD₁ θl s₁ s₂ p₁ p₂

/-- Firm 2's profit `(p₂ − c)D₂(p₁, p₂)` (own price first) (Tirole, p. 296). -/
noncomputable def vdProfit₂ (θl s₁ s₂ c p₂ p₁ : ℝ) : ℝ := (p₂ - c) * vdD₂ θl s₁ s₂ p₁ p₂

/-- Assumption 1, `θ̄ ≥ 2θ_` (Tirole, p. 296). -/
def VdAssumption1 (θl : ℝ) : Prop := 2 * θl ≤ θl + 1

/-- Assumption 2, `c + ((θ̄ − 2θ_)/3)(s₂ − s₁) ≤ θ_ s₁` (Tirole, p. 296). -/
def VdAssumption2 (θl c s₁ s₂ : ℝ) : Prop := c + (θl + 1 - 2 * θl) / 3 * (s₂ - s₁) ≤ θl * s₁

/-- The equilibrium price of the low quality, `p₁ᶜ = c + ((θ̄ − 2θ_)/3)Δs` (p. 296). -/
noncomputable def vdP₁ (θl c d : ℝ) : ℝ := c + (θl + 1 - 2 * θl) / 3 * d

/-- The equilibrium price of the high quality, `p₂ᶜ = c + ((2θ̄ − θ_)/3)Δs` (p. 296). -/
noncomputable def vdP₂ (θl c d : ℝ) : ℝ := c + (2 * (θl + 1) - θl) / 3 * d

/-- The assumptions have an instance: `θ_ = 1/4`, `s₁ = 1`, `s₂ = 2`, `c = 0`, with
`θ̄ > 2θ_` strictly. -/
theorem vd_assumptions_instance :
    VdAssumption1 (1 / 4) ∧ 2 * (1 / 4 : ℝ) < 1 / 4 + 1 ∧ VdAssumption2 (1 / 4) 0 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [VdAssumption1, VdAssumption2]

/-- The population has mass 1. -/
theorem vdMeasure_univ (θl : ℝ) : vdMeasure θl Set.univ = 1 := by
  rw [vdMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- A set of consumers sandwiched between `(a, b)` and `[a, b]` has mass `max (b − a) 0`. -/
theorem vd_real_sandwich (θl : ℝ) {T : Set ℝ} {a b : ℝ}
    (h₁ : Set.Ioo a b ⊆ T ∩ Set.Icc θl (θl + 1)) (h₂ : T ∩ Set.Icc θl (θl + 1) ⊆ Set.Icc a b) :
    (vdMeasure θl).real T = max (b - a) 0 := by
  rw [Measure.real, vdMeasure, Measure.restrict_apply' measurableSet_Icc]
  have : volume (T ∩ Set.Icc θl (θl + 1)) = ENNReal.ofReal (b - a) := by
    apply le_antisymm
    · rw [← Real.volume_Icc]; exact measure_mono h₂
    · rw [← Real.volume_Ioo]; exact measure_mono h₁
  rw [this, ENNReal.toReal_ofReal']

/-- The consumer prefers the high quality iff `θ ≥ (p₂ − p₁)/Δs`, and buys it iff moreover
`θ ≥ p₂/s₂`. -/
theorem vd_buysHigh_iff {s₁ s₂ p₁ p₂ θ : ℝ} (hs : s₁ < s₂) (hs₂ : 0 < s₂) :
    BuysHigh s₁ s₂ p₁ p₂ θ ↔ (p₂ - p₁) / (s₂ - s₁) ≤ θ ∧ p₂ / s₂ ≤ θ := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  rw [BuysHigh, div_le_iff₀ hd, div_le_iff₀ hs₂]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The consumer buys the low quality iff `p₁/s₁ ≤ θ < (p₂ − p₁)/Δs`. -/
theorem vd_buysLow_iff {s₁ s₂ p₁ p₂ θ : ℝ} (hs : s₁ < s₂) (hs₁ : 0 < s₁) :
    BuysLow s₁ s₂ p₁ p₂ θ ↔ θ < (p₂ - p₁) / (s₂ - s₁) ∧ p₁ / s₁ ≤ θ := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  rw [BuysLow, lt_div_iff₀ hd, div_le_iff₀ hs₁]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The global demand for the high quality:
`D₂ = max (θ̄ − max θ_ (max ((p₂ − p₁)/Δs) (p₂/s₂))) 0`. -/
theorem vdD₂_eq {θl s₁ s₂ p₁ p₂ : ℝ} (hs : s₁ < s₂) (hs₂ : 0 < s₂) :
    vdD₂ θl s₁ s₂ p₁ p₂ =
      max (θl + 1 - max θl (max ((p₂ - p₁) / (s₂ - s₁)) (p₂ / s₂))) 0 := by
  rw [vdD₂, demandHigh, one_mul]
  apply vd_real_sandwich
  · intro θ ⟨h1, h2⟩
    rw [max_lt_iff, max_lt_iff] at h1
    exact ⟨(vd_buysHigh_iff hs hs₂).2 ⟨h1.2.1.le, h1.2.2.le⟩, h1.1.le, h2.le⟩
  · rintro θ ⟨hb, h1, h2⟩
    have := (vd_buysHigh_iff hs hs₂).1 hb
    exact ⟨max_le h1 (max_le this.1 this.2), h2⟩

/-- The global demand for the low quality:
`D₁ = max (min θ̄ ((p₂ − p₁)/Δs) − max θ_ (p₁/s₁)) 0`. -/
theorem vdD₁_eq {θl s₁ s₂ p₁ p₂ : ℝ} (hs : s₁ < s₂) (hs₁ : 0 < s₁) :
    vdD₁ θl s₁ s₂ p₁ p₂ =
      max (min (θl + 1) ((p₂ - p₁) / (s₂ - s₁)) - max θl (p₁ / s₁)) 0 := by
  rw [vdD₁, demandLow, one_mul]
  apply vd_real_sandwich
  · intro θ ⟨h1, h2⟩
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    exact ⟨(vd_buysLow_iff hs hs₁).2 ⟨h2.2, h1.2.le⟩, h1.1.le, h2.1.le⟩
  · rintro θ ⟨hb, h1, h2⟩
    have := (vd_buysLow_iff hs hs₁).1 hb
    exact ⟨max_le h1 this.2, le_min h2 this.1.le⟩

theorem vdD₁_nonneg (θl s₁ s₂ p₁ p₂ : ℝ) : 0 ≤ vdD₁ θl s₁ s₂ p₁ p₂ := by
  rw [vdD₁, demandLow, one_mul]; exact measureReal_nonneg

theorem vdD₂_nonneg (θl s₁ s₂ p₁ p₂ : ℝ) : 0 ≤ vdD₂ θl s₁ s₂ p₁ p₂ := by
  rw [vdD₂, demandHigh, one_mul]; exact measureReal_nonneg

/-- `D₂ ≤ max (θ̄ − (p₂ − p₁)/Δs) 0` and `D₂ ≤ 1`. -/
theorem vdD₂_le {θl s₁ s₂ p₁ p₂ : ℝ} (hs : s₁ < s₂) (hs₂ : 0 < s₂) :
    vdD₂ θl s₁ s₂ p₁ p₂ ≤ max (θl + 1 - (p₂ - p₁) / (s₂ - s₁)) 0 ∧
      vdD₂ θl s₁ s₂ p₁ p₂ ≤ 1 := by
  rw [vdD₂_eq hs hs₂]
  have e1 := le_max_left ((p₂ - p₁) / (s₂ - s₁)) (p₂ / s₂)
  have e2 := le_max_right θl (max ((p₂ - p₁) / (s₂ - s₁)) (p₂ / s₂))
  have e3 := le_max_left θl (max ((p₂ - p₁) / (s₂ - s₁)) (p₂ / s₂))
  refine ⟨max_le_max (by linarith) le_rfl, max_le (by linarith) zero_le_one⟩

/-- `D₁ ≤ max ((p₂ − p₁)/Δs − θ_) 0`. -/
theorem vdD₁_le {θl s₁ s₂ p₁ p₂ : ℝ} (hs : s₁ < s₂) (hs₁ : 0 < s₁) :
    vdD₁ θl s₁ s₂ p₁ p₂ ≤ max ((p₂ - p₁) / (s₂ - s₁) - θl) 0 := by
  rw [vdD₁_eq hs hs₁]
  have e1 := min_le_right (θl + 1) ((p₂ - p₁) / (s₂ - s₁))
  have e2 := le_max_left θl (p₁ / s₁)
  exact max_le_max (by linarith) le_rfl

/-! ### Price competition (pp. 296-297) -/

/-- **Claim** (Tirole, §7.5.1, p. 296). The consumer `θ` is indifferent between the brands iff
`θs₁ − p₁ = θs₂ − p₂`, i.e. `θ = (p₂ − p₁)/Δs`. When the market is covered and both firms
compete (`θ_ ≤ (p₂ − p₁)/Δs ≤ θ̄`, and the lowest consumer accepts the low quality,
`p₁ ≤ θ_ s₁`), the demands are `D₁ = (p₂ − p₁)/Δs − θ_` and `D₂ = θ̄ − (p₂ − p₁)/Δs`. -/
theorem claim_7_5_a {θl s₁ s₂ p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hlo : θl ≤ (p₂ - p₁) / (s₂ - s₁)) (hhi : (p₂ - p₁) / (s₂ - s₁) ≤ θl + 1)
    (hcov : p₁ ≤ θl * s₁) :
    (∀ θ, θ * s₁ - p₁ = θ * s₂ - p₂ ↔ θ = (p₂ - p₁) / (s₂ - s₁)) ∧
      vdD₁ θl s₁ s₂ p₁ p₂ = (p₂ - p₁) / (s₂ - s₁) - θl ∧
      vdD₂ θl s₁ s₂ p₁ p₂ = θl + 1 - (p₂ - p₁) / (s₂ - s₁) := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  have hs₂ : 0 < s₂ := hs₁.trans hs
  set a := (p₂ - p₁) / (s₂ - s₁) with ha
  have had : a * (s₂ - s₁) = p₂ - p₁ := by rw [ha]; field_simp
  refine ⟨fun θ => ?_, ?_, ?_⟩
  · rw [ha, eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith
  · rw [vdD₁_eq hs hs₁, ← ha]
    have he : p₁ / s₁ ≤ θl := by rw [div_le_iff₀ hs₁]; linarith
    rw [max_eq_left he, min_eq_right hhi, max_eq_left (by linarith)]
  · rw [vdD₂_eq hs hs₂, ← ha]
    have hb : p₂ / s₂ ≤ a := by
      rw [div_le_iff₀ hs₂]
      nlinarith [mul_le_mul_of_nonneg_right hlo hs₁.le]
    rw [max_eq_left hb, max_eq_right hlo, max_eq_left (by linarith)]

/-- **Claim** (Tirole, §7.5.1, p. 296). The reaction functions. With the interior demands,
firm 2's profit `(p₂ − c)(θ̄ − (p₂ − p₁)/Δs)` is maximised over all `p₂` at
`R₂(p₁) = (p₁ + c + Δ̄)/2`, and firm 1's profit `(p₁ − c)((p₂ − p₁)/Δs − θ_)` at
`R₁(p₂) = (p₂ + c − Δ_)/2`, where `Δ̄ = θ̄Δs`, `Δ_ = θ_Δs`. -/
theorem claim_7_5_b_reaction {θl c d : ℝ} (hd : 0 < d) (p₁ p₂ q : ℝ) :
    (q - c) * (θl + 1 - (q - p₁) / d) ≤
      ((p₁ + c + (θl + 1) * d) / 2 - c) *
        (θl + 1 - ((p₁ + c + (θl + 1) * d) / 2 - p₁) / d) ∧
    (q - c) * ((p₂ - q) / d - θl) ≤
      ((p₂ + c - θl * d) / 2 - c) * ((p₂ - (p₂ + c - θl * d) / 2) / d - θl) := by
  constructor
  · have key : ((p₁ + c + (θl + 1) * d) / 2 - c) *
        (θl + 1 - ((p₁ + c + (θl + 1) * d) / 2 - p₁) / d) - (q - c) * (θl + 1 - (q - p₁) / d)
        = (q - (p₁ + c + (θl + 1) * d) / 2) ^ 2 / d := by
      field_simp; ring
    have : 0 ≤ (q - (p₁ + c + (θl + 1) * d) / 2) ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
    linarith
  · have key : ((p₂ + c - θl * d) / 2 - c) * ((p₂ - (p₂ + c - θl * d) / 2) / d - θl)
        - (q - c) * ((p₂ - q) / d - θl) = (q - (p₂ + c - θl * d) / 2) ^ 2 / d := by
      field_simp; ring
    have : 0 ≤ (q - (p₂ + c - θl * d) / 2) ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
    linarith

/-- **Claim** (Tirole, §7.5.1, p. 296). The reaction functions intersect exactly at
`p₁ᶜ = c + (Δ̄ − 2Δ_)/3 = c + ((θ̄ − 2θ_)/3)Δs` and `p₂ᶜ = c + (2Δ̄ − Δ_)/3
= c + ((2θ̄ − θ_)/3)Δs`. -/
theorem claim_7_5_b_unique {θl c d p₁ p₂ : ℝ} :
    (p₂ = (p₁ + c + (θl + 1) * d) / 2 ∧ p₁ = (p₂ + c - θl * d) / 2) ↔
      p₁ = vdP₁ θl c d ∧ p₂ = vdP₂ θl c d := by
  unfold vdP₁ vdP₂
  constructor
  · rintro ⟨h2, h1⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- The two forms of the equilibrium prices: `c + (Δ̄ − 2Δ_)/3` and `c + (2Δ̄ − Δ_)/3`. -/
theorem vdP_delta_forms (θl c d : ℝ) :
    vdP₁ θl c d = c + ((θl + 1) * d - 2 * (θl * d)) / 3 ∧
      vdP₂ θl c d = c + (2 * ((θl + 1) * d) - θl * d) / 3 := by
  unfold vdP₁ vdP₂; constructor <;> ring

/-- **Claim** (Tirole, §7.5.1, pp. 296-297). Under Assumptions 1 and 2 (qualities
`0 < s₁ < s₂`), `(p₁ᶜ, p₂ᶜ)` is a Nash equilibrium of the price game with the global demands
(every deviation, including to prices where a firm loses all demand or where consumers drop
out, is unprofitable). The equilibrium demands are `D₁ᶜ = (θ̄ − 2θ_)/3`, `D₂ᶜ = (2θ̄ − θ_)/3`
and the profits `Π¹ = (θ̄ − 2θ_)²Δs/9`, `Π² = (2θ̄ − θ_)²Δs/9`. -/
theorem claim_7_5_b {θl c s₁ s₂ : ℝ} (hθ : 0 ≤ θl) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (h1 : VdAssumption1 θl) (h2 : VdAssumption2 θl c s₁ s₂) :
    IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c)
        (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) ∧
      vdD₁ θl s₁ s₂ (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) = (θl + 1 - 2 * θl) / 3 ∧
      vdD₂ θl s₁ s₂ (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) = (2 * (θl + 1) - θl) / 3 ∧
      vdProfit₁ θl s₁ s₂ c (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) =
        (θl + 1 - 2 * θl) ^ 2 * (s₂ - s₁) / 9 ∧
      vdProfit₂ θl s₁ s₂ c (vdP₂ θl c (s₂ - s₁)) (vdP₁ θl c (s₂ - s₁)) =
        (2 * (θl + 1) - θl) ^ 2 * (s₂ - s₁) / 9 := by
  unfold VdAssumption1 at h1
  unfold VdAssumption2 at h2
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  set d := s₂ - s₁ with hdd
  set P₁ := vdP₁ θl c d with hP₁
  set P₂ := vdP₂ θl c d with hP₂
  have hgap : (P₂ - P₁) / d = (θl + 1 + θl) / 3 := by
    rw [hP₁, hP₂, vdP₁, vdP₂, div_eq_iff hd.ne']; ring
  have hcov := claim_7_5_a (θl := θl) (p₁ := P₁) (p₂ := P₂) hs₁ hs (by rw [hgap]; linarith)
    (by rw [hgap]; linarith) (by rw [hP₁, vdP₁]; linarith)
  have hD₁ : vdD₁ θl s₁ s₂ P₁ P₂ = (θl + 1 - 2 * θl) / 3 := by
    rw [hcov.2.1, hgap]; ring
  have hD₂ : vdD₂ θl s₁ s₂ P₁ P₂ = (2 * (θl + 1) - θl) / 3 := by
    rw [hcov.2.2, hgap]; ring
  have hpr₁ : vdProfit₁ θl s₁ s₂ c P₁ P₂ = (θl + 1 - 2 * θl) ^ 2 * d / 9 := by
    rw [vdProfit₁, hD₁, hP₁, vdP₁]; ring
  have hpr₂ : vdProfit₂ θl s₁ s₂ c P₂ P₁ = (2 * (θl + 1) - θl) ^ 2 * d / 9 := by
    rw [vdProfit₂, hD₂, hP₂, vdP₂]; ring
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, hD₁, hD₂, hpr₁, hpr₂⟩
  · -- firm 1's deviations
    rw [hpr₁]
    have hpos : 0 ≤ (θl + 1 - 2 * θl) ^ 2 * d / 9 := by positivity
    unfold vdProfit₁
    rcases le_or_gt q c with hq | hq
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₁_nonneg _ _ _ _ _)).trans hpos
    have hle := mul_le_mul_of_nonneg_left (vdD₁_le (θl := θl) (p₁ := q) (p₂ := P₂) hs hs₁)
      (by linarith : 0 ≤ q - c)
    refine hle.trans ?_
    rcases le_total ((P₂ - q) / (s₂ - s₁) - θl) 0 with hm | hm
    · rw [max_eq_right hm, mul_zero]; exact hpos
    rw [max_eq_left hm, ← hdd]
    set a := (P₂ - q) / d with ha
    have had : a * d = P₂ - q := by rw [ha]; field_simp
    have hq' : q - c = (2 * (θl + 1) - θl) / 3 * d - a * d := by
      rw [had, hP₂, vdP₂]; ring
    rw [hq']
    nlinarith [mul_nonneg hd.le (sq_nonneg ((2 * (θl + 1) - θl) / 3 - a - (θl + 1 - 2 * θl) / 3))]
  · -- firm 2's deviations
    rw [hpr₂]
    have hpos : 0 ≤ (2 * (θl + 1) - θl) ^ 2 * d / 9 := by positivity
    unfold vdProfit₂
    rcases le_or_gt q c with hq | hq
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₂_nonneg _ _ _ _ _)).trans hpos
    have hle := mul_le_mul_of_nonneg_left
      (vdD₂_le (θl := θl) (p₁ := P₁) (p₂ := q) hs (hs₁.trans hs)).1 (by linarith : 0 ≤ q - c)
    refine hle.trans ?_
    rcases le_total (θl + 1 - (q - P₁) / (s₂ - s₁)) 0 with hm | hm
    · rw [max_eq_right hm, mul_zero]; exact hpos
    rw [max_eq_left hm, ← hdd]
    set a := (q - P₁) / d with ha
    have had : a * d = q - P₁ := by rw [ha]; field_simp
    have hq' : q - c = a * d + (θl + 1 - 2 * θl) / 3 * d := by
      rw [had, hP₁, vdP₁]; ring
    rw [hq']
    nlinarith [mul_nonneg hd.le (sq_nonneg (a + (θl + 1 - 2 * θl) / 3 - (2 * (θl + 1) - θl) / 3))]

/-- A first-order condition from global optimality: if `G δ ≤ v` for small `δ > 0` while
`G δ ≥ v + δF − κδ²`, then `F ≤ 0`. -/
theorem vd_foc {F κ r v : ℝ} {G : ℝ → ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hle : ∀ δ, 0 < δ → δ < r → G δ ≤ v)
    (hlow : ∀ δ, 0 < δ → δ < r → v + δ * F - κ * δ ^ 2 ≤ G δ) : F ≤ 0 := by
  by_contra hF'
  have hF : 0 < F := lt_of_not_ge hF'
  set δ := min (r / 2) (F / (2 * (κ + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδF : δ ≤ F / (2 * (κ + 1)) := min_le_right _ _
  have hκδ : κ * δ < F := by
    have h1 : κ * δ ≤ κ * (F / (2 * (κ + 1))) := mul_le_mul_of_nonneg_left hδF hκ
    have h2 : κ * (F / (2 * (κ + 1))) < F := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have := hlow δ hδ0 hδr
  have := hle δ hδ0 hδr
  nlinarith [mul_pos hδ0 (sub_pos.2 hκδ)]

/-- The high-quality demand in the interior region: `D₂ = θ̄ − (q − p₁)/Δs` when
`θ_ ≤ (q − p₁)/Δs ≤ θ̄` and the indifferent consumer buys (`p₁s₂ ≤ q s₁`). -/
theorem vd_D₂_exact {θl s₁ d p₁ q : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (h1 : θl ≤ (q - p₁) / d)
    (h2 : p₁ * (s₁ + d) ≤ q * s₁) (h3 : (q - p₁) / d ≤ θl + 1) :
    vdD₂ θl s₁ (s₁ + d) p₁ q = θl + 1 - (q - p₁) / d := by
  rw [vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left]
  have hp : q / (s₁ + d) ≤ (q - p₁) / d := by
    rw [div_le_div_iff₀ (by linarith) hd]; nlinarith
  rw [max_eq_left hp, max_eq_right h1, max_eq_left (by linarith)]

/-- The low-quality demand when the lowest consumer buys it (`q ≤ θ_ s₁`):
`D₁ = (p₂ − q)/Δs − θ_`, for `θ_ ≤ (p₂ − q)/Δs ≤ θ̄`. -/
theorem vd_D₁_exact_low {θl s₁ d q p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (h1 : q ≤ θl * s₁)
    (h2 : θl ≤ (p₂ - q) / d) (h3 : (p₂ - q) / d ≤ θl + 1) :
    vdD₁ θl s₁ (s₁ + d) q p₂ = (p₂ - q) / d - θl := by
  rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left, min_eq_right h3,
    max_eq_left ((div_le_iff₀ hs₁).2 h1), max_eq_left (by linarith)]

/-- The low-quality demand when the lowest consumers do not buy (`q ≥ θ_ s₁`):
`D₁ = (p₂ − q)/Δs − q/s₁`, for `q/s₁ ≤ (p₂ − q)/Δs ≤ θ̄`. -/
theorem vd_D₁_exact_high {θl s₁ d q p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (h1 : θl * s₁ ≤ q)
    (h2 : q / s₁ ≤ (p₂ - q) / d) (h3 : (p₂ - q) / d ≤ θl + 1) :
    vdD₁ θl s₁ (s₁ + d) q p₂ = (p₂ - q) / d - q / s₁ := by
  rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left, min_eq_right h3,
    max_eq_right ((le_div_iff₀ hs₁).2 h1), max_eq_left (by linarith)]

/-- Step 1 of `claim_7_5_b_unique_global`: in an equilibrium the low-quality firm does not
price below cost. -/
theorem vd_eqm_cost {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (hθ1 : θl ≤ 1)
    (hcθ : c ≤ θl * s₁)
    (hN1 : ∀ b, vdProfit₁ θl s₁ (s₁ + d) c b p₂ ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂)
    (hN2 : ∀ b, vdProfit₂ θl s₁ (s₁ + d) c b p₁ ≤ vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁) :
    c ≤ p₁ := by
  have hpr₁ : 0 ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂ := by
    have := hN1 c; rwa [vdProfit₁, sub_self, zero_mul] at this
  have hpr₂ : 0 ≤ vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁ := by
    have := hN2 c; rwa [vdProfit₂, sub_self, zero_mul] at this
  have hD₁0 := vdD₁_nonneg θl s₁ (s₁ + d) p₁ p₂
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  have hD₁ : vdD₁ θl s₁ (s₁ + d) p₁ p₂ = 0 := by
    by_contra hne
    have : vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂ < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (lt_of_le_of_ne hD₁0 (Ne.symm hne))
    linarith
  rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left] at hD₁
  have hps : p₁ / s₁ < θl := by rw [div_lt_iff₀ hs₁]; linarith
  rw [max_eq_left hps.le] at hD₁
  have hm : min (θl + 1) ((p₂ - p₁) / d) ≤ θl := by
    by_contra h'
    have : 0 < min (θl + 1) ((p₂ - p₁) / d) - θl := by linarith [lt_of_not_ge h']
    rw [max_eq_left this.le] at hD₁; linarith
  have ha : (p₂ - p₁) / d ≤ θl := by
    rcases min_le_iff.1 hm with h | h
    · linarith
    · exact h
  have ha' : p₂ ≤ p₁ + θl * d := by rw [div_le_iff₀ hd] at ha; linarith
  have hD₂ : vdD₂ θl s₁ (s₁ + d) p₁ p₂ = 1 := by
    rw [vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left]
    have hb : p₂ / (s₁ + d) ≤ θl := by rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [max_eq_left (max_le ha hb), max_eq_left (by linarith)]; ring
  have hp₂c : c ≤ p₂ := by rw [vdProfit₂, hD₂, mul_one] at hpr₂; linarith
  -- firm 2's deviation to its reaction price
  have haR : ((p₁ + c + (θl + 1) * d) / 2 - p₁) / d = (c - p₁ + (θl + 1) * d) / (2 * d) := by
    field_simp; ring
  have hDR : vdD₂ θl s₁ (s₁ + d) p₁ ((p₁ + c + (θl + 1) * d) / 2) =
      θl + 1 - ((p₁ + c + (θl + 1) * d) / 2 - p₁) / d := by
    refine vd_D₂_exact hs₁ hd ?_ ?_ ?_
    · rw [haR, le_div_iff₀ (by positivity)]; nlinarith
    · have h2p : 2 * p₁ ≤ (θl + 1) * s₁ := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hlt hs₁, mul_le_mul_of_nonneg_right h2p hd.le]
    · rw [haR, div_le_iff₀ (by positivity)]; nlinarith
  have hdev := hN2 ((p₁ + c + (θl + 1) * d) / 2)
  rw [vdProfit₂, vdProfit₂, hDR, hD₂, mul_one, haR] at hdev
  have e : ((p₁ + c + (θl + 1) * d) / 2 - c) * (θl + 1 - (c - p₁ + (θl + 1) * d) / (2 * d)) =
      (p₁ - c + θl * d + d) ^ 2 / (4 * d) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at hdev
  have hu : p₁ - c + θl * d < d := by nlinarith
  have hu2 := mul_le_mul_of_nonneg_right (show p₂ - c ≤ p₁ - c + θl * d by linarith)
    (by positivity : (0 : ℝ) ≤ 4 * d)
  nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 hu)]

/-- Step 2 of `claim_7_5_b_unique_global`: against any `p₁ ≥ c`, the high-quality firm earns at
least `(θ_ + 2)(2θ_ + 1)Δs/9` at the price `p₂ᶜ`. -/
theorem vd_guarantee {θl c s₁ d p₁ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (hθ : 0 ≤ θl)
    (hθ1 : θl ≤ 1) (hA2 : c + (1 - θl) / 3 * d ≤ θl * s₁) (hp₁ : c ≤ p₁) :
    (θl + 2) * (2 * θl + 1) * d / 9 ≤ vdProfit₂ θl s₁ (s₁ + d) c (vdP₂ θl c d) p₁ := by
  rw [vdProfit₂, vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left, vdP₂]
  have hb1 : (c + (2 * (θl + 1) - θl) / 3 * d - p₁) / d ≤ (θl + 2) / 3 := by
    rw [div_le_iff₀ hd]; nlinarith
  have hb2 : (c + (2 * (θl + 1) - θl) / 3 * d) / (s₁ + d) ≤ (θl + 2) / 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hM : max θl (max ((c + (2 * (θl + 1) - θl) / 3 * d - p₁) / d)
      ((c + (2 * (θl + 1) - θl) / 3 * d) / (s₁ + d))) ≤ (θl + 2) / 3 :=
    max_le (by linarith) (max_le hb1 hb2)
  have hDlow : (2 * θl + 1) / 3 ≤ max (θl + 1 - max θl
      (max ((c + (2 * (θl + 1) - θl) / 3 * d - p₁) / d)
        ((c + (2 * (θl + 1) - θl) / 3 * d) / (s₁ + d)))) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have := mul_le_mul_of_nonneg_left hDlow
    (show 0 ≤ c + (2 * (θl + 1) - θl) / 3 * d - c by nlinarith)
  nlinarith

/-- Step 3 of `claim_7_5_b_unique_global` (the boundary `θ̄ = 2θ_`, here `θ_ = 1`): if firm 2
charges `c + Δs`, firm 1 charges `c`; otherwise firm 2 gains by raising its price. -/
theorem vd_eqm_boundary {c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (hcθ : c ≤ s₁)
    (hp₁c : c ≤ p₁) (hp₂e : p₂ = c + d)
    (hN2 : ∀ b, vdProfit₂ 1 s₁ (s₁ + d) c b p₁ ≤ vdProfit₂ 1 s₁ (s₁ + d) c p₂ p₁) :
    p₁ = c := by
  by_contra hne
  have hgt : c < p₁ := lt_of_le_of_ne hp₁c (Ne.symm hne)
  have hD₂1 := (vdD₂_le (θl := 1) (p₁ := p₁) (p₂ := p₂) (by linarith : s₁ < s₁ + d)
    (by linarith)).2
  have hη0 : 0 < min s₁ (p₁ - c) / 2 := half_pos (lt_min hs₁ (by linarith))
  have hη1 : min s₁ (p₁ - c) / 2 < s₁ := by linarith [min_le_left s₁ (p₁ - c)]
  have hη2 : min s₁ (p₁ - c) / 2 ≤ p₁ - c := by linarith [min_le_right s₁ (p₁ - c)]
  generalize min s₁ (p₁ - c) / 2 = η at hη0 hη1 hη2
  have hdev := hN2 (p₂ + η)
  have hup : vdProfit₂ 1 s₁ (s₁ + d) c p₂ p₁ ≤ d := by
    rw [vdProfit₂]
    have := mul_le_mul_of_nonneg_left hD₂1 (by linarith : (0 : ℝ) ≤ p₂ - c)
    linarith
  have hlow : (d + η) * (1 - η / (s₁ + d)) ≤ vdProfit₂ 1 s₁ (s₁ + d) c (p₂ + η) p₁ := by
    rw [vdProfit₂, vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left]
    have he : 0 ≤ η / (s₁ + d) := by positivity
    have hb1 : (p₂ + η - p₁) / d ≤ 1 + η / (s₁ + d) := by
      have : (p₂ + η - p₁) / d ≤ 1 := by rw [div_le_iff₀ hd]; linarith
      linarith
    have hb2 : (p₂ + η) / (s₁ + d) ≤ 1 + η / (s₁ + d) := by
      rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]
      linarith
    have hM := max_le (by linarith : (1 : ℝ) ≤ 1 + η / (s₁ + d)) (max_le hb1 hb2)
    have hX := le_max_left (1 + 1 - max 1 (max ((p₂ + η - p₁) / d) ((p₂ + η) / (s₁ + d)))) 0
    have := mul_le_mul_of_nonneg_left ((show 1 - η / (s₁ + d) ≤ _ by linarith).trans hX)
      (by linarith : (0 : ℝ) ≤ p₂ + η - c)
    rw [show p₂ + η - c = d + η by rw [hp₂e]; ring] at this ⊢
    exact this
  have e : (d + η) * (1 - η / (s₁ + d)) = d + η * (s₁ - η) / (s₁ + d) := by
    field_simp; ring
  have : 0 < η * (s₁ - η) / (s₁ + d) := div_pos (mul_pos hη0 (by linarith)) (by linarith)
  linarith

/-- Step 4 of `claim_7_5_b_unique_global`: if `p₂ > c + Δ_`, firm 1 sells a positive amount in
equilibrium: `p₁ > c`, `(p₂ − p₁)/Δs > θ_` and the indifferent consumer buys. -/
theorem vd_eqm_firm1_sells {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d)
    (hcθ : c ≤ θl * s₁) (hmain : c + θl * d < p₂)
    (hN1 : ∀ b, vdProfit₁ θl s₁ (s₁ + d) c b p₂ ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) :
    c < p₁ ∧ θl * d < p₂ - p₁ ∧ p₁ * (s₁ + d) < p₂ * s₁ := by
  have hD₁0 := vdD₁_nonneg θl s₁ (s₁ + d) p₁ p₂
  have hU : c < min (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁)) := by
    refine lt_min (by linarith) (lt_min ?_ (by nlinarith))
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hcθ hd.le, mul_lt_mul_of_pos_right hmain hs₁]
  have hU1 := min_le_left (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁))
  have hU2 := (min_le_right (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁))).trans
    (min_le_left _ _)
  have hU3 := (min_le_right (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁))).trans
    (min_le_right _ _)
  generalize min (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁)) = U at hU hU1 hU2 hU3
  have hq₀ : 0 < vdProfit₁ θl s₁ (s₁ + d) c ((c + U) / 2) p₂ := by
    refine mul_pos (by linarith) ?_
    rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left]
    have hX : max θl ((c + U) / 2 / s₁) < min (θl + 1) ((p₂ - (c + U) / 2) / d) := by
      refine max_lt (lt_min (by linarith) ?_) (lt_min ?_ ?_)
      · rw [lt_div_iff₀ hd]; linarith
      · rw [div_lt_iff₀ hs₁]; linarith
      · rw [div_lt_div_iff₀ hs₁ hd]
        have : (c + U) / 2 * (s₁ + d) < p₂ * s₁ := by
          rw [le_div_iff₀ (by linarith)] at hU2; nlinarith
        nlinarith
    rw [max_eq_left (by linarith)]; linarith
  have hpos₁ : 0 < vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂ := hq₀.trans_le (hN1 _)
  have hp₁c' : c < p₁ := by
    by_contra h'
    have : vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [le_of_not_gt h']) hD₁0
    linarith
  have hD₁pos : 0 < vdD₁ θl s₁ (s₁ + d) p₁ p₂ := by
    by_contra h'
    have h0 : vdD₁ θl s₁ (s₁ + d) p₁ p₂ = 0 := le_antisymm (le_of_not_gt h') hD₁0
    rw [vdProfit₁, h0, mul_zero] at hpos₁; exact lt_irrefl _ hpos₁
  rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left] at hD₁pos
  have hX₁ : max θl (p₁ / s₁) < min (θl + 1) ((p₂ - p₁) / d) := by
    by_contra h'
    rw [max_eq_right (by linarith [le_of_not_gt h'])] at hD₁pos; exact lt_irrefl _ hD₁pos
  have haθ : θl * d < p₂ - p₁ := by
    have := (le_max_left θl (p₁ / s₁)).trans_lt (hX₁.trans_le (min_le_right _ _))
    rwa [lt_div_iff₀ hd] at this
  have hpart : p₁ * (s₁ + d) < p₂ * s₁ := by
    have := (le_max_right θl (p₁ / s₁)).trans_lt (hX₁.trans_le (min_le_right _ _))
    rw [div_lt_div_iff₀ hs₁ hd] at this; nlinarith
  exact ⟨hp₁c', haθ, hpart⟩

/-- Step 5 of `claim_7_5_b_unique_global`: in the interior region firm 2 is on its reaction
function, `p₂ = (p₁ + c + Δ̄)/2`. -/
theorem vd_eqm_firm2_foc {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d)
    (haθ : θl * d < p₂ - p₁) (hpart : p₁ * (s₁ + d) < p₂ * s₁)
    (haθ' : p₂ - p₁ < (θl + 1) * d)
    (hN2 : ∀ b, vdProfit₂ θl s₁ (s₁ + d) c b p₁ ≤ vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁) :
    2 * p₂ = p₁ + c + (θl + 1) * d := by
  have hD₂q : ∀ q, θl * d ≤ q - p₁ → p₁ * (s₁ + d) ≤ q * s₁ → q - p₁ ≤ (θl + 1) * d →
      vdProfit₂ θl s₁ (s₁ + d) c q p₁ = (q - c) * (θl + 1 - (q - p₁) / d) := by
    intro q h1' h2' h3'
    rw [vdProfit₂, vd_D₂_exact hs₁ hd ((le_div_iff₀ hd).2 h1') h2' ((div_le_iff₀ hd).2 h3')]
  have hv₂ := hD₂q p₂ haθ.le hpart.le haθ'.le
  have hR2 : θl + 1 - (p₂ - p₁) / d - (p₂ - c) / d ≤ 0 := by
    refine vd_foc (G := fun δ => vdProfit₂ θl s₁ (s₁ + d) c (p₂ + δ) p₁) (κ := 1 / d)
      (v := vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁) (r := (θl + 1) * d - (p₂ - p₁)) (by linarith)
      (by positivity) (fun δ _ _ => hN2 _) ?_
    intro δ hδ0 hδr
    rw [hD₂q (p₂ + δ) (by linarith) (by nlinarith) (by linarith), hv₂]
    apply le_of_eq; field_simp; ring
  have hL2 : -(θl + 1 - (p₂ - p₁) / d - (p₂ - c) / d) ≤ 0 := by
    have hr : 0 < min (p₂ - p₁ - θl * d) ((p₂ * s₁ - p₁ * (s₁ + d)) / s₁) :=
      lt_min (by linarith) (div_pos (by linarith) hs₁)
    refine vd_foc (G := fun δ => vdProfit₂ θl s₁ (s₁ + d) c (p₂ - δ) p₁) (κ := 1 / d)
      (v := vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁) (r := min (p₂ - p₁ - θl * d)
        ((p₂ * s₁ - p₁ * (s₁ + d)) / s₁)) hr (by positivity) (fun δ _ _ => hN2 _) ?_
    intro δ hδ0 hδr
    have hδ1 : δ < p₂ - p₁ - θl * d := hδr.trans_le (min_le_left _ _)
    have hδ2 : δ * s₁ < p₂ * s₁ - p₁ * (s₁ + d) :=
      (lt_div_iff₀ hs₁).1 (hδr.trans_le (min_le_right _ _))
    rw [hD₂q (p₂ - δ) (by linarith) (by nlinarith) (by linarith), hv₂]
    apply le_of_eq; field_simp; ring
  have hF0 : (θl + 1 - (p₂ - p₁) / d - (p₂ - c) / d) * d = 0 := by
    rw [le_antisymm hR2 (by linarith)]; ring
  field_simp at hF0
  linarith

/-- Step 6 of `claim_7_5_b_unique_global` (the lowest consumer buys the low quality): firm 1's
first-order conditions pin `p₁ = p₁ᶜ`. -/
theorem vd_eqm_firm1_low {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d)
    (hA2 : c + (1 - θl) / 3 * d ≤ θl * s₁) (hX : p₁ ≤ θl * s₁) (haθ : θl * d < p₂ - p₁)
    (haθ' : p₂ - p₁ < (θl + 1) * d) (hp₂R : 2 * p₂ = p₁ + c + (θl + 1) * d)
    (hN1 : ∀ b, vdProfit₁ θl s₁ (s₁ + d) c b p₂ ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) :
    3 * (p₁ - c) = (1 - θl) * d := by
  have hD₁q : ∀ q, q ≤ θl * s₁ → θl * d ≤ p₂ - q → p₂ - q ≤ (θl + 1) * d →
      vdProfit₁ θl s₁ (s₁ + d) c q p₂ = (q - c) * ((p₂ - q) / d - θl) := by
    intro q h1' h2' h3'
    rw [vdProfit₁, vd_D₁_exact_low hs₁ hd h1' ((le_div_iff₀ hd).2 h2') ((div_le_iff₀ hd).2 h3')]
  have hv₁ := hD₁q p₁ hX haθ.le haθ'.le
  have hL1 : (p₁ - c) / d - ((p₂ - p₁) / d - θl) ≤ 0 := by
    refine vd_foc (G := fun δ => vdProfit₁ θl s₁ (s₁ + d) c (p₁ - δ) p₂) (κ := 1 / d)
      (v := vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) (r := (θl + 1) * d - (p₂ - p₁)) (by linarith)
      (by positivity) (fun δ _ _ => hN1 _) ?_
    intro δ hδ0 hδr
    rw [hD₁q (p₁ - δ) (by linarith) (by linarith) (by linarith), hv₁]
    apply le_of_eq; field_simp; ring
  have hle : 3 * (p₁ - c) ≤ (1 - θl) * d := by
    have := mul_nonpos_of_nonpos_of_nonneg hL1 hd.le
    field_simp at this
    linarith
  have hge : (1 - θl) * d ≤ 3 * (p₁ - c) := by
    rcases lt_or_eq_of_le hX with hXl | hXe
    · have hr : 0 < min (θl * s₁ - p₁) (p₂ - p₁ - θl * d) := lt_min (by linarith) (by linarith)
      have hR1 : -((p₁ - c) / d - ((p₂ - p₁) / d - θl)) ≤ 0 := by
        refine vd_foc (G := fun δ => vdProfit₁ θl s₁ (s₁ + d) c (p₁ + δ) p₂) (κ := 1 / d)
          (v := vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) (r := min (θl * s₁ - p₁) (p₂ - p₁ - θl * d))
          hr (by positivity) (fun δ _ _ => hN1 _) ?_
        intro δ hδ0 hδr
        have hδ1 : δ < θl * s₁ - p₁ := hδr.trans_le (min_le_left _ _)
        have hδ2 : δ < p₂ - p₁ - θl * d := hδr.trans_le (min_le_right _ _)
        rw [hD₁q (p₁ + δ) (by linarith) (by linarith) (by linarith), hv₁]
        apply le_of_eq; field_simp; ring
      have := mul_nonneg (by linarith : 0 ≤ (p₁ - c) / d - ((p₂ - p₁) / d - θl)) hd.le
      field_simp at this
      linarith
    · nlinarith
  linarith

/-- Step 7 of `claim_7_5_b_unique_global`: under Assumption 2 no equilibrium has the lowest
consumers priced out of the low quality (`p₁ > θ_ s₁`). -/
theorem vd_eqm_firm1_high {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d)
    (hA2 : c + (1 - θl) / 3 * d ≤ θl * s₁) (hY : θl * s₁ < p₁) (hp₁c : c < p₁)
    (hpart : p₁ * (s₁ + d) < p₂ * s₁) (haθ' : p₂ - p₁ < (θl + 1) * d)
    (hp₂R : 2 * p₂ = p₁ + c + (θl + 1) * d)
    (hN1 : ∀ b, vdProfit₁ θl s₁ (s₁ + d) c b p₂ ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) : False := by
  have hD₁q : ∀ q, θl * s₁ ≤ q → q * (s₁ + d) ≤ p₂ * s₁ → p₂ - q ≤ (θl + 1) * d →
      vdProfit₁ θl s₁ (s₁ + d) c q p₂ = (q - c) * ((p₂ - q) / d - q / s₁) := by
    intro q h1' h2' h3'
    rw [vdProfit₁, vd_D₁_exact_high hs₁ hd h1'
      ((div_le_div_iff₀ hs₁ hd).2 (by nlinarith)) ((div_le_iff₀ hd).2 h3')]
  have hv₁ := hD₁q p₁ hY.le hpart.le haθ'.le
  have hr : 0 < min ((θl + 1) * d - (p₂ - p₁)) (p₁ - θl * s₁) :=
    lt_min (by linarith) (by linarith)
  have hL1 : (p₁ - c) * (1 / d + 1 / s₁) - ((p₂ - p₁) / d - p₁ / s₁) ≤ 0 := by
    refine vd_foc (G := fun δ => vdProfit₁ θl s₁ (s₁ + d) c (p₁ - δ) p₂)
      (κ := 1 / d + 1 / s₁) (v := vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂)
      (r := min ((θl + 1) * d - (p₂ - p₁)) (p₁ - θl * s₁)) hr (by positivity)
      (fun δ _ _ => hN1 _) ?_
    intro δ hδ0 hδr
    have hδ1 : δ < (θl + 1) * d - (p₂ - p₁) := hδr.trans_le (min_le_left _ _)
    have hδ2 : δ < p₁ - θl * s₁ := hδr.trans_le (min_le_right _ _)
    rw [hD₁q (p₁ - δ) (by linarith) (by nlinarith) (by linarith), hv₁]
    apply le_of_eq; field_simp; ring
  have hN : (p₁ - c) * (s₁ + d) - (p₂ - p₁) * s₁ + p₁ * d ≤ 0 := by
    have h' := mul_nonpos_of_nonpos_of_nonneg hL1 (by positivity : (0 : ℝ) ≤ d * s₁)
    have e : ((p₁ - c) * (1 / d + 1 / s₁) - ((p₂ - p₁) / d - p₁ / s₁)) * (d * s₁) =
        (p₁ - c) * (s₁ + d) - (p₂ - p₁) * s₁ + p₁ * d := by field_simp; ring
    linarith
  nlinarith [mul_pos (sub_pos.2 hY) hd, mul_pos (sub_pos.2 hp₁c) hd]

/-- **Claim** (Tirole, §7.5.1, p. 296), uniqueness among ALL equilibria. Under Assumptions 1
and 2 (qualities `0 < s₁ < s₂`), `(p₁ᶜ, p₂ᶜ)` is the ONLY Nash equilibrium of the price game
with the global demands (no restriction to interior or reaction-function equilibria; the
boundary `θ̄ = 2θ_`, where firm 1 sells nothing, is included). -/
theorem claim_7_5_b_unique_global {θl c s₁ s₂ : ℝ} (hθ : 0 ≤ θl) (hs₁ : 0 < s₁)
    (hs : s₁ < s₂) (h1 : VdAssumption1 θl) (h2 : VdAssumption2 θl c s₁ s₂) (p₁ p₂ : ℝ) :
    IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) p₁ p₂ ↔
      p₁ = vdP₁ θl c (s₂ - s₁) ∧ p₂ = vdP₂ θl c (s₂ - s₁) := by
  refine ⟨fun hN => ?_, fun ⟨e₁, e₂⟩ => e₁ ▸ e₂ ▸ (claim_7_5_b hθ hs₁ hs h1 h2).1⟩
  obtain ⟨d, rfl⟩ : ∃ d, s₂ = s₁ + d := ⟨s₂ - s₁, by ring⟩
  have hd : 0 < d := by linarith
  rw [add_sub_cancel_left]
  unfold VdAssumption1 at h1
  unfold VdAssumption2 at h2
  rw [add_sub_cancel_left] at h2
  have hθ1 : θl ≤ 1 := by linarith
  have hA2 : c + (1 - θl) / 3 * d ≤ θl * s₁ := by linarith
  have hcθ : c ≤ θl * s₁ := by nlinarith
  obtain ⟨hN1, hN2⟩ := hN
  have hp₁c := vd_eqm_cost hs₁ hd hθ1 hcθ hN1 hN2
  have hguar := (vd_guarantee hs₁ hd hθ hθ1 hA2 hp₁c).trans (hN2 _)
  have hD₂0 := vdD₂_nonneg θl s₁ (s₁ + d) p₁ p₂
  have hD₂1 := (vdD₂_le (θl := θl) (p₁ := p₁) (p₂ := p₂) (by linarith : s₁ < s₁ + d)
    (by linarith)).2
  have hVpos : 0 < (θl + 2) * (2 * θl + 1) * d / 9 := by positivity
  have hp₂V : (θl + 2) * (2 * θl + 1) * d / 9 ≤ p₂ - c := by
    rcases le_or_gt p₂ c with hp | hp
    · have : vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hD₂0
      linarith
    · have : vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁ ≤ p₂ - c := by
        rw [vdProfit₂]; nlinarith
      linarith
  rcases le_or_gt p₂ (c + θl * d) with hb | hmain
  · -- the boundary `θ̄ = 2θ_`
    have hsq : (θl - 1) ^ 2 * d ≤ 0 := by nlinarith
    have hθe : θl = 1 := by
      have h0 : (θl - 1) ^ 2 ≤ 0 := by
        by_contra h'
        have := mul_pos (lt_of_not_ge h') hd
        linarith
      have := pow_eq_zero_iff (n := 2) (a := θl - 1) two_ne_zero |>.1
        (le_antisymm h0 (sq_nonneg _))
      linarith
    subst hθe
    have hp₂e : p₂ = c + d := by nlinarith
    have hp₁e := vd_eqm_boundary hs₁ hd (by linarith) hp₁c hp₂e hN2
    refine ⟨?_, ?_⟩
    · rw [hp₁e, vdP₁]; ring
    · rw [hp₂e, vdP₂]; ring
  obtain ⟨hp₁c', haθ, hpart⟩ := vd_eqm_firm1_sells hs₁ hd hcθ hmain hN1
  -- firm 2 sells a positive amount
  have hD₂pos : 0 < vdD₂ θl s₁ (s₁ + d) p₁ p₂ := by
    by_contra h'
    have h0 : vdD₂ θl s₁ (s₁ + d) p₁ p₂ = 0 := le_antisymm (le_of_not_gt h') hD₂0
    rw [vdProfit₂, h0, mul_zero] at hguar; linarith
  rw [vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left] at hD₂pos
  have haθ' : p₂ - p₁ < (θl + 1) * d := by
    have hX : max θl (max ((p₂ - p₁) / d) (p₂ / (s₁ + d))) < θl + 1 := by
      by_contra h'
      rw [max_eq_right (by linarith [le_of_not_gt h'])] at hD₂pos; exact lt_irrefl _ hD₂pos
    have := (le_max_left _ _).trans_lt ((le_max_right θl _).trans_lt hX)
    rwa [div_lt_iff₀ hd] at this
  have hp₂R := vd_eqm_firm2_foc hs₁ hd haθ hpart haθ' hN2
  rcases le_or_gt p₁ (θl * s₁) with hX | hY
  · have h3 := vd_eqm_firm1_low hs₁ hd hA2 hX haθ haθ' hp₂R hN1
    refine ⟨?_, ?_⟩
    · rw [vdP₁]; linarith
    · rw [vdP₂]; linarith
  · exact (vd_eqm_firm1_high hs₁ hd hA2 hY hp₁c' hpart haθ' hp₂R hN1).elim

/-- **Claim** (Tirole, §7.5.1, p. 297). The high-quality firm charges a higher price and, when
`Δs > 0`, makes a higher profit than the low-quality producer. -/
theorem claim_7_5_b_ranking {θl c d : ℝ} (hθ : 0 ≤ θl) (hd : 0 < d) :
    vdP₁ θl c d < vdP₂ θl c d ∧
      (θl + 1 - 2 * θl) ^ 2 * d / 9 < (2 * (θl + 1) - θl) ^ 2 * d / 9 := by
  unfold vdP₁ vdP₂
  constructor
  · nlinarith
  · have : (θl + 1 - 2 * θl) ^ 2 < (2 * (θl + 1) - θl) ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_right this hd
    linarith

/-- **Claim** (Tirole, §7.5.1, p. 297). Undifferentiated firms (`Δs = 0`) charge their marginal
cost and make no profit: `p₁ = p₂ = c` is a Nash equilibrium of the price game with the global
demands, with zero profits (Bertrand). -/
theorem claim_7_5_b_bertrand (θl s c : ℝ) :
    IsNashPair (vdProfit₁ θl s s c) (vdProfit₂ θl s s c) c c ∧
      vdProfit₁ θl s s c c c = 0 ∧ vdProfit₂ θl s s c c c = 0 := by
  have z₁ : vdProfit₁ θl s s c c c = 0 := by rw [vdProfit₁, sub_self, zero_mul]
  have z₂ : vdProfit₂ θl s s c c c = 0 := by rw [vdProfit₂, sub_self, zero_mul]
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, z₁, z₂⟩
  · rw [z₁, vdProfit₁]
    rcases le_or_gt q c with hq | hq
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₁_nonneg _ _ _ _ _)
    have hempty : {θ | BuysLow s s q c θ} = ∅ := by
      ext θ
      simp only [BuysLow, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h; linarith
    rw [vdD₁, demandLow, hempty, measureReal_empty, mul_zero, mul_zero]
  · rw [z₂, vdProfit₂]
    rcases le_or_gt q c with hq | hq
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₂_nonneg _ _ _ _ _)
    have hempty : {θ | BuysHigh s s c q θ} = ∅ := by
      ext θ
      simp only [BuysHigh, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h; linarith
    rw [vdD₂, demandHigh, hempty, measureReal_empty, mul_zero, mul_zero]

/-! ### Quality choice (p. 297) -/

/-- **Footnote 35** (Tirole, p. 297). If `c + ((θ̄ − 2θ_)/3)(s̄ − s_) ≤ θ_ s_`, Assumption 2
holds for any quality choices `s_ ≤ s₁ < s₂ ≤ s̄` (given Assumption 1 and `θ_ ≥ 0`). -/
theorem footnote_7_35 {θl c sl sh s₁ s₂ : ℝ} (hθ : 0 ≤ θl) (h1 : VdAssumption1 θl)
    (h35 : c + (θl + 1 - 2 * θl) / 3 * (sh - sl) ≤ θl * sl) (hl : sl ≤ s₁) (hh : s₂ ≤ sh) :
    VdAssumption2 θl c s₁ s₂ := by
  unfold VdAssumption1 at h1
  unfold VdAssumption2
  have hB : 0 ≤ (θl + 1 - 2 * θl) / 3 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : s₂ - s₁ ≤ sh - sl) hB,
    mul_le_mul_of_nonneg_left hl hθ]

/-- The reduced-form profit of a firm with quality `s` facing a rival with quality `s'` in the
second-stage price equilibrium (Tirole, p. 297): `(θ̄ − 2θ_)²(s' − s)/9` for the low quality,
`(2θ̄ − θ_)²(s − s')/9` for the high quality, and `0` when the qualities coincide. -/
noncomputable def vdQualityProfit (θl s s' : ℝ) : ℝ :=
  if s < s' then (θl + 1 - 2 * θl) ^ 2 * (s' - s) / 9
  else if s' < s then (2 * (θl + 1) - θl) ^ 2 * (s - s') / 9 else 0

/-- **Claim** (Tirole, §7.5.1, p. 297), the bridge to the price game. If `[s_, s̄]` satisfies
footnote 35's condition, for any qualities `s_ ≤ s₁ < s₂ ≤ s̄` the reduced-form profits are the
profits of the price equilibrium `(p₁ᶜ, p₂ᶜ)` of `claim_7_5_b`; for equal qualities they are
the zero Bertrand profits of `claim_7_5_b_bertrand`. -/
theorem claim_7_5_c_bridge {θl c sl sh s₁ s₂ : ℝ} (hθ : 0 ≤ θl) (h1 : VdAssumption1 θl)
    (hsl : 0 < sl) (h35 : c + (θl + 1 - 2 * θl) / 3 * (sh - sl) ≤ θl * sl) (hl : sl ≤ s₁)
    (hs : s₁ < s₂) (hh : s₂ ≤ sh) :
    IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c)
        (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) ∧
      vdQualityProfit θl s₁ s₂ =
        vdProfit₁ θl s₁ s₂ c (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) ∧
      vdQualityProfit θl s₂ s₁ =
        vdProfit₂ θl s₁ s₂ c (vdP₂ θl c (s₂ - s₁)) (vdP₁ θl c (s₂ - s₁)) ∧
      vdQualityProfit θl s₁ s₁ = vdProfit₁ θl s₁ s₁ c c c := by
  have hb := claim_7_5_b hθ (hsl.trans_le hl) hs h1 (footnote_7_35 hθ h1 h35 hl hh)
  refine ⟨hb.1, ?_, ?_, ?_⟩
  · rw [hb.2.2.2.1, vdQualityProfit]; simp only [hs, ↓reduceIte]
  · rw [hb.2.2.2.2, vdQualityProfit]; simp only [not_lt.2 hs.le, hs, ↓reduceIte]
  · rw [(claim_7_5_b_bertrand θl s₁ c).2.1, vdQualityProfit]; simp

/-- The quality game: each firm picks a quality in `[s_, s̄]`, payoff `vdQualityProfit`. -/
noncomputable def vdQualityGame (θl sl sh : ℝ) : Set.Icc sl sh → Set.Icc sl sh → ℝ :=
  fun a b => vdQualityProfit θl a b

theorem vdQualityProfit_nonneg (θl s s' : ℝ) : 0 ≤ vdQualityProfit θl s s' := by
  unfold vdQualityProfit
  split_ifs with h h'
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  · exact le_rfl

/-- The reduced profit of the high-quality firm, `(2θ̄ − θ_)²(s − s')/9`, is positive when
`s' < s` (`θ_ ≥ 0`). -/
theorem vdQualityProfit_high_pos {θl s s' : ℝ} (hθ : 0 ≤ θl) (h : s' < s) :
    0 < vdQualityProfit θl s s' := by
  unfold vdQualityProfit
  simp only [not_lt.2 h.le, h, ↓reduceIte]
  have : 0 < 2 * (θl + 1) - θl := by linarith
  have : 0 < s - s' := sub_pos.2 h
  positivity

/-- **Claim** (Tirole, §7.5.1, p. 297): maximal differentiation. With `θ̄ > 2θ_` (strict
Assumption 1) and `s_ < s̄`, the pure-strategy Nash equilibria of the quality game are exactly
`(s₁ᶜ, s₂ᶜ) = (s_, s̄)` and the pair obtained by reversing the firms' indices. -/
theorem claim_7_5_c {θl sl sh : ℝ} (hθ : 0 ≤ θl) (h1 : 2 * θl < θl + 1) (hsl : sl < sh)
    (a₁ a₂ : Set.Icc sl sh) :
    IsNashPair (vdQualityGame θl sl sh) (vdQualityGame θl sl sh) a₁ a₂ ↔
      ((a₁ : ℝ) = sl ∧ (a₂ : ℝ) = sh) ∨ ((a₁ : ℝ) = sh ∧ (a₂ : ℝ) = sl) := by
  have hB0 : 0 < θl + 1 - 2 * θl := by linarith
  have hA0 : 0 < 2 * (θl + 1) - θl := by linarith
  have hB := pow_pos hB0 2
  have hA := pow_pos hA0 2
  let L : Set.Icc sl sh := ⟨sl, le_rfl, hsl.le⟩
  let H : Set.Icc sl sh := ⟨sh, hsl.le, le_rfl⟩
  -- the best payoffs against a fixed rival quality `r`
  have hiLow : ∀ x r : ℝ, x < r → vdQualityProfit θl x r = (θl + 1 - 2 * θl) ^ 2 * (r - x) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [h, ↓reduceIte]
  have hiHigh : ∀ x r : ℝ, r < x →
      vdQualityProfit θl x r = (2 * (θl + 1) - θl) ^ 2 * (x - r) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [not_lt.2 h.le, h, ↓reduceIte]
  have hiEq : ∀ x : ℝ, vdQualityProfit θl x x = 0 := fun x => by simp [vdQualityProfit]
  -- the equilibrium property of one ordered pair `(low, high) = (s_, s̄)`
  have eqm : ∀ b : ℝ, sl ≤ b → b ≤ sh → vdQualityProfit θl b sh ≤ vdQualityProfit θl sl sh ∧
      vdQualityProfit θl b sl ≤ vdQualityProfit θl sh sl := by
    intro b hb1 hb2
    constructor
    · rw [hiLow _ _ hsl]
      rcases lt_or_eq_of_le hb2 with h | h
      · rw [hiLow _ _ h]
        have := mul_le_mul_of_nonneg_left (by linarith : sh - b ≤ sh - sl) hB.le
        linarith
      · rw [h, hiEq]; positivity
    · rw [hiHigh _ _ hsl]
      rcases lt_or_eq_of_le hb1 with h | h
      · rw [hiHigh _ _ h]
        have := mul_le_mul_of_nonneg_left (by linarith : b - sl ≤ sh - sl) hA.le
        linarith
      · rw [← h, hiEq]; positivity
  constructor
  · rintro ⟨hN1, hN2⟩
    obtain ⟨x, hx1, hx2⟩ := a₁
    obtain ⟨y, hy1, hy2⟩ := a₂
    simp only [vdQualityGame] at hN1 hN2 ⊢
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · left
      constructor
      · by_contra hne
        have hlt : sl < x := lt_of_le_of_ne hx1 (Ne.symm hne)
        have := hN1 L
        simp only [L] at this
        rw [hiLow _ _ hxy, hiLow _ _ (hlt.trans hxy)] at this
        nlinarith [mul_lt_mul_of_pos_left (by linarith : y - x < y - sl) hB]
      · by_contra hne
        have hlt : y < sh := lt_of_le_of_ne hy2 hne
        have := hN2 H
        simp only [H] at this
        rw [hiHigh _ _ hxy, hiHigh _ _ (hxy.trans hlt)] at this
        nlinarith [mul_lt_mul_of_pos_left (by linarith : y - x < sh - x) hA]
    · exfalso
      subst hxy
      rcases lt_or_eq_of_le hx2 with h | h
      · have := hN1 H
        simp only [H] at this
        rw [hiEq, hiHigh _ _ h] at this
        nlinarith [mul_pos hA (sub_pos.2 h)]
      · have := hN1 L
        simp only [L] at this
        rw [hiEq, h, hiLow _ _ hsl] at this
        nlinarith [mul_pos hB (sub_pos.2 hsl)]
    · right
      constructor
      · by_contra hne
        have hlt : x < sh := lt_of_le_of_ne hx2 hne
        have := hN1 H
        simp only [H] at this
        rw [hiHigh _ _ hxy, hiHigh _ _ (hxy.trans hlt)] at this
        nlinarith [mul_lt_mul_of_pos_left (by linarith : x - y < sh - y) hA]
      · by_contra hne
        have hlt : sl < y := lt_of_le_of_ne hy1 (Ne.symm hne)
        have := hN2 L
        simp only [L] at this
        rw [hiLow _ _ hxy, hiLow _ _ (hlt.trans hxy)] at this
        nlinarith [mul_lt_mul_of_pos_left (by linarith : x - y < x - sl) hB]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [vdQualityGame, h₁, h₂]; exact (eqm b b.2.1 b.2.2).1
      · simp only [vdQualityGame, h₁, h₂]; exact (eqm b b.2.1 b.2.2).2
    · refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [vdQualityGame, h₁, h₂]; exact (eqm b b.2.1 b.2.2).2
      · simp only [vdQualityGame, h₁, h₂]; exact (eqm b b.2.1 b.2.2).1

/-- The quality-game instance of `claim_7_5_c`: `θ_ = 1/4`, `[s_, s̄] = [1, 2]`, `c = 0` satisfy
footnote 35's condition, and `(s_, s̄)` is a quality equilibrium. -/
theorem claim_7_5_c_instance :
    (0 : ℝ) + (1 / 4 + 1 - 2 * (1 / 4)) / 3 * (2 - 1) ≤ 1 / 4 * 1 ∧
      IsNashPair (vdQualityGame (1 / 4) 1 2) (vdQualityGame (1 / 4) 1 2)
        ⟨1, le_rfl, by norm_num⟩ ⟨2, by norm_num, le_rfl⟩ := by
  refine ⟨by norm_num, ?_⟩
  exact (claim_7_5_c (by norm_num) (by norm_num) (by norm_num) _ _).2 (Or.inl ⟨rfl, rfl⟩)

/-- **Claim** (Tirole, §7.5.1, p. 297), the boundary case `θ̄ = 2θ_` of `claim_7_5_c`. The
low-quality firm's profit `(θ̄ − 2θ_)²Δs/9` is then identically zero, and the pure-strategy
equilibria of the quality game (`s_ < s̄`) are exactly the pairs in which at least one firm
chooses `s̄`: differentiation is no longer forced (`(s̄, s̄)` is an equilibrium). -/
theorem claim_7_5_c_boundary {θl sl sh : ℝ} (h1 : θl + 1 = 2 * θl)
    (a₁ a₂ : Set.Icc sl sh) :
    IsNashPair (vdQualityGame θl sl sh) (vdQualityGame θl sl sh) a₁ a₂ ↔
      (a₁ : ℝ) = sh ∨ (a₂ : ℝ) = sh := by
  have hA0 : 0 < 2 * (θl + 1) - θl := by linarith
  have hA := pow_pos hA0 2
  have hlow : ∀ x r : ℝ, x ≤ r → vdQualityProfit θl x r = 0 := by
    intro x r h
    unfold vdQualityProfit
    rcases lt_or_eq_of_le h with h | h
    · simp only [h, ↓reduceIte]; rw [show θl + 1 - 2 * θl = 0 by linarith]; ring
    · simp [h]
  have hiHigh : ∀ x r : ℝ, r < x →
      vdQualityProfit θl x r = (2 * (θl + 1) - θl) ^ 2 * (x - r) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [not_lt.2 h.le, h, ↓reduceIte]
  let H : Set.Icc sl sh := ⟨sh, le_trans a₁.2.1 a₁.2.2, le_rfl⟩
  obtain ⟨x, hx1, hx2⟩ := a₁
  obtain ⟨y, hy1, hy2⟩ := a₂
  simp only
  constructor
  · rintro ⟨hN1, hN2⟩
    by_contra hne
    push Not at hne
    have hxs : x < sh := lt_of_le_of_ne hx2 hne.1
    have hys : y < sh := lt_of_le_of_ne hy2 hne.2
    rcases le_total x y with hxy | hxy
    · have := hN1 H
      simp only [vdQualityGame, H] at this
      rw [hlow _ _ hxy, hiHigh _ _ hys] at this
      nlinarith [mul_pos hA (sub_pos.2 hys)]
    · have := hN2 H
      simp only [vdQualityGame, H] at this
      rw [hlow _ _ hxy, hiHigh _ _ hxs] at this
      nlinarith [mul_pos hA (sub_pos.2 hxs)]
  · -- one firm at `s̄`: the other cannot gain, and the firm at `s̄` cannot gain either
    have top : ∀ u v : ℝ, u ≤ sh → v ≤ sh →
        vdQualityProfit θl u v ≤ vdQualityProfit θl sh v := by
      intro u v hu hv
      rcases le_or_gt u v with huv | huv
      · rw [hlow _ _ huv]; exact vdQualityProfit_nonneg _ _ _
      · rw [hiHigh _ _ huv, hiHigh _ _ (huv.trans_le hu)]
        have := mul_le_mul_of_nonneg_left (by linarith : u - v ≤ sh - v) hA.le
        linarith
    have zero : ∀ u : ℝ, u ≤ sh → vdQualityProfit θl u sh = 0 := fun u hu => hlow _ _ hu
    rintro (h | h)
    · subst h
      refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [vdQualityGame]; exact top _ _ b.2.2 hy2
      · simp only [vdQualityGame]; rw [zero _ b.2.2, zero _ hy2]
    · subst h
      refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [vdQualityGame]; rw [zero _ b.2.2, zero _ hx2]
      · simp only [vdQualityGame]; exact top _ _ b.2.2 hx2

/-- **Claim** (Tirole, §7.5.1, p. 297): sequential choice of quality. With `θ̄ > 2θ_` and
`s_ < s̄`: (i) against a leader at `s̄`, the follower's unique best quality is `s_`;
(ii) whatever the follower does, a leader with quality `s ≠ s̄` earns strictly less than the
leader at `s̄` facing `s_`. So the first entrant chooses `s̄`, the second `s_`, and the outcome
is unique. -/
theorem claim_7_5_c_sequential {θl sl sh : ℝ} (hθ : 0 ≤ θl) (h1 : 2 * θl < θl + 1)
    (hsl : sl < sh) :
    (∀ y, sl ≤ y → y ≤ sh → y ≠ sl → vdQualityProfit θl y sh < vdQualityProfit θl sl sh) ∧
      ∀ s r, sl ≤ s → s ≤ sh → sl ≤ r → r ≤ sh → s ≠ sh →
        vdQualityProfit θl s r < vdQualityProfit θl sh sl := by
  have hB0 : 0 < θl + 1 - 2 * θl := by linarith
  have hA0 : 0 < 2 * (θl + 1) - θl := by linarith
  have hB := pow_pos hB0 2
  have hAB : (θl + 1 - 2 * θl) ^ 2 < (2 * (θl + 1) - θl) ^ 2 := by nlinarith
  have hiLow : ∀ x r : ℝ, x < r → vdQualityProfit θl x r = (θl + 1 - 2 * θl) ^ 2 * (r - x) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [h, ↓reduceIte]
  have hiHigh : ∀ x r : ℝ, r < x →
      vdQualityProfit θl x r = (2 * (θl + 1) - θl) ^ 2 * (x - r) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [not_lt.2 h.le, h, ↓reduceIte]
  have hiEq : ∀ x : ℝ, vdQualityProfit θl x x = 0 := fun x => by simp [vdQualityProfit]
  have hgap : 0 < sh - sl := sub_pos.2 hsl
  refine ⟨fun y hy1 hy2 hne => ?_, fun s r hs1 hs2 hr1 hr2 hne => ?_⟩
  · have hly : sl < y := lt_of_le_of_ne hy1 (Ne.symm hne)
    rw [hiLow _ _ hsl]
    rcases lt_or_eq_of_le hy2 with h | h
    · rw [hiLow _ _ h]
      nlinarith [mul_lt_mul_of_pos_left (by linarith : sh - y < sh - sl) hB]
    · rw [h, hiEq]; positivity
  · have hs : s < sh := lt_of_le_of_ne hs2 hne
    rw [hiHigh _ _ hsl]
    rcases lt_trichotomy s r with h | h | h
    · rw [hiLow _ _ h]
      have h2 := mul_le_mul_of_nonneg_left (by linarith : r - s ≤ sh - sl) hB.le
      nlinarith [mul_lt_mul_of_pos_right hAB hgap]
    · rw [h, hiEq]; positivity
    · rw [hiHigh _ _ h]
      nlinarith [mul_lt_mul_of_pos_left (by linarith : s - r < sh - sl) (pow_pos hA0 2)]

/-- **Claim** (Tirole, §7.5.1, p. 297), the precise part of the robustness remark. If the low
quality is so low that no consumer values it above cost (`θ̄ s₁ ≤ c`, `s₁ ≥ 0`), the
low-quality firm faces no demand at any price above cost and earns no positive profit at any
prices. -/
theorem claim_7_5_d {θl s₁ s₂ c : ℝ} (hs₁ : 0 ≤ s₁) (hlow : (θl + 1) * s₁ ≤ c) :
    (∀ p₁ p₂, c < p₁ → vdD₁ θl s₁ s₂ p₁ p₂ = 0) ∧ ∀ p₁ p₂, vdProfit₁ θl s₁ s₂ c p₁ p₂ ≤ 0 := by
  have hzero : ∀ p₁ p₂, c < p₁ → vdD₁ θl s₁ s₂ p₁ p₂ = 0 := by
    intro p₁ p₂ hp
    rw [vdD₁, demandLow, one_mul, Measure.real, vdMeasure,
      Measure.restrict_apply' measurableSet_Icc]
    have : {θ | BuysLow s₁ s₂ p₁ p₂ θ} ∩ Set.Icc θl (θl + 1) = ∅ := by
      ext θ
      simp only [BuysLow, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, h⟩ _ hθ
      nlinarith [mul_le_mul_of_nonneg_right hθ hs₁]
    rw [this, measure_empty, ENNReal.toReal_zero]
  refine ⟨hzero, fun p₁ p₂ => ?_⟩
  unfold vdProfit₁
  rcases le_or_gt p₁ c with hp | hp
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₁_nonneg _ _ _ _ _)
  · rw [hzero p₁ p₂ hp, mul_zero]

/-- **Claim** (Tirole, §7.5.1, p. 297), CORRECTED. When Assumption 1 is violated, `θ̄ < 2θ_`
(and the lowest consumer values the low quality at least at cost, `c ≤ θ_ s₁`), the price
game has the Nash equilibrium in which firm 1 charges `c` and faces no demand, and firm 2
charges the limit price `c + Δ_ = c + θ_Δs`, serves the whole market and earns `Δ_`. (The
book prints `c + Δ̄/2` and `Δ̄/2`; see `claim_7_5_e_printed_false`.) -/
theorem claim_7_5_e {θl c s₁ s₂ : ℝ} (h1 : θl + 1 < 2 * θl) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hc : c ≤ θl * s₁) :
    IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c (c + θl * (s₂ - s₁)) ∧
      vdD₁ θl s₁ s₂ c (c + θl * (s₂ - s₁)) = 0 ∧ vdD₂ θl s₁ s₂ c (c + θl * (s₂ - s₁)) = 1 ∧
      vdProfit₁ θl s₁ s₂ c c (c + θl * (s₂ - s₁)) = 0 ∧
      vdProfit₂ θl s₁ s₂ c (c + θl * (s₂ - s₁)) c = θl * (s₂ - s₁) := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  have hs₂ : 0 < s₂ := hs₁.trans hs
  have hθ1 : 1 < θl := by linarith
  set d := s₂ - s₁ with hdd
  have ha : (c + θl * d - c) / d = θl := by field_simp; ring
  have hD₂ : vdD₂ θl s₁ s₂ c (c + θl * d) = 1 := by
    rw [vdD₂_eq hs hs₂, ← hdd, ha]
    have hb : (c + θl * d) / s₂ ≤ θl := by rw [div_le_iff₀ hs₂, hdd]; nlinarith
    rw [max_eq_left hb, max_self]; norm_num
  have hD₁ : vdD₁ θl s₁ s₂ c (c + θl * d) = 0 := by
    have := vdD₁_le (θl := θl) (p₁ := c) (p₂ := c + θl * d) hs hs₁
    rw [← hdd, ha, sub_self, max_self] at this
    exact le_antisymm this (vdD₁_nonneg _ _ _ _ _)
  have hpr₁ : vdProfit₁ θl s₁ s₂ c c (c + θl * d) = 0 := by rw [vdProfit₁, sub_self, zero_mul]
  have hpr₂ : vdProfit₂ θl s₁ s₂ c (c + θl * d) c = θl * d := by rw [vdProfit₂, hD₂]; ring
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, hD₁, hD₂, hpr₁, hpr₂⟩
  · rw [hpr₁]
    unfold vdProfit₁
    rcases le_or_gt q c with hq | hq
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₁_nonneg _ _ _ _ _)
    have h0 : vdD₁ θl s₁ s₂ q (c + θl * d) = 0 := by
      have := vdD₁_le (θl := θl) (p₁ := q) (p₂ := c + θl * d) hs hs₁
      rw [← hdd] at this
      have hlt : (c + θl * d - q) / d - θl ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hd]; linarith
      rw [max_eq_right hlt] at this
      exact le_antisymm this (vdD₁_nonneg _ _ _ _ _)
    rw [h0, mul_zero]
  · rw [hpr₂]
    unfold vdProfit₂
    have hθd : 0 < θl * d := by positivity
    rcases le_or_gt q c with hq | hq
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₂_nonneg _ _ _ _ _)).trans hθd.le
    have hle := vdD₂_le (θl := θl) (p₁ := c) (p₂ := q) hs hs₂
    rw [← hdd] at hle
    rcases le_or_gt (q - c) (θl * d) with hx | hx
    · have := mul_le_mul_of_nonneg_left hle.2 (by linarith : 0 ≤ q - c)
      linarith
    refine (mul_le_mul_of_nonneg_left hle.1 (by linarith : 0 ≤ q - c)).trans ?_
    rcases le_total (θl + 1 - (q - c) / d) 0 with hm | hm
    · rw [max_eq_right hm, mul_zero]; exact hθd.le
    rw [max_eq_left hm]
    set a := (q - c) / d with hadef
    have had : q - c = a * d := by rw [hadef]; field_simp
    have hat : θl < a := by rw [hadef, lt_div_iff₀ hd]; linarith
    rw [had]
    nlinarith [mul_pos hd (mul_pos (sub_pos.2 hat) (by linarith : (0 : ℝ) < a - 1))]

/-- **Claim** (Tirole, §7.5.1, p. 297): the printed statement is false. Under the hypotheses
of `claim_7_5_e`, no price `p₂ < c + Δ_` of firm 2 is part of an equilibrium with `p₁ = c`; in
particular neither the printed `c + Δ̄/2` (`Δ̄ = θ̄Δs`) nor `c + Δ_/2` is (firm 2 gains by
raising its price to the limit price `c + Δ_`). -/
theorem claim_7_5_e_printed_false {θl c s₁ s₂ : ℝ} (h1 : θl + 1 < 2 * θl) (hs₁ : 0 < s₁)
    (hs : s₁ < s₂) (hc : c ≤ θl * s₁) :
    (∀ p₂, p₂ < c + θl * (s₂ - s₁) →
      ¬ IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c p₂) ∧
    ¬ IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c
        (c + (θl + 1) * (s₂ - s₁) / 2) ∧
    ¬ IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c (c + θl * (s₂ - s₁) / 2) := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  have hθd : 0 < θl * (s₂ - s₁) := mul_pos (by linarith) hd
  have gen : ∀ p₂, p₂ < c + θl * (s₂ - s₁) →
      ¬ IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c p₂ := by
    intro p₂ hp ⟨_, hN2⟩
    have hdev := hN2 (c + θl * (s₂ - s₁))
    rw [(claim_7_5_e h1 hs₁ hs hc).2.2.2.2] at hdev
    unfold vdProfit₂ at hdev
    have hle := (vdD₂_le (θl := θl) (p₁ := c) (p₂ := p₂) hs (hs₁.trans hs)).2
    rcases le_or_gt p₂ c with hq | hq
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : p₂ - c ≤ 0)
        (vdD₂_nonneg θl s₁ s₂ c p₂)]
    · nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ p₂ - c)]
  refine ⟨gen, gen _ ?_, gen _ ?_⟩
  · have : (θl + 1) * (s₂ - s₁) < 2 * (θl * (s₂ - s₁)) := by nlinarith
    linarith
  · linarith

/-- The instance of `claim_7_5_e`: `θ_ = 2` (`θ̄ = 3 < 4 = 2θ_`), `s₁ = 1`, `s₂ = 2`, `c = 0`:
firm 2 charges `Δ_ = 2` and earns `2`, while the printed price `Δ̄/2 = 3/2` is no
equilibrium. -/
theorem claim_7_5_e_instance :
    IsNashPair (vdProfit₁ 2 1 2 0) (vdProfit₂ 2 1 2 0) 0 (0 + 2 * (2 - 1)) ∧
      ¬ IsNashPair (vdProfit₁ 2 1 2 0) (vdProfit₂ 2 1 2 0) 0 (0 + (2 + 1) * (2 - 1) / 2) :=
  ⟨(claim_7_5_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
    (claim_7_5_e_printed_false (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1⟩

/-! ### Footnote 37 (p. 297) -/

/-- **Footnote 37** (Tirole, p. 297). Quality `s ∈ [s_, s̄]` costs `c(s)` per unit, `c` convex
(Tirole's `c'' ≥ 0`; `c' ≥ 0` is not needed) with left derivative `c'(s̄)` at `s̄`. At
marginal-cost prices consumer `θ` maximises `θs − c(s)`; every consumer `θ ∈ [θ_, θ̄]` (weakly)
prefers the highest quality `s̄` iff `θ_ ≥ c'(s̄)`. -/
theorem footnote_7_37 {cs : ℝ → ℝ} {c' θl sl sh : ℝ} (hsl : sl < sh)
    (hconv : ConvexOn ℝ (Set.Icc sl sh) cs) (hder : HasDerivWithinAt cs c' (Set.Iio sh) sh) :
    (∀ θ ∈ Set.Icc θl (θl + 1), ∀ s ∈ Set.Icc sl sh, θ * s - cs s ≤ θ * sh - cs sh) ↔
      c' ≤ θl := by
  constructor
  · intro h
    have ht := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp hder
    apply le_of_tendsto ht
    have hev : ∀ᶠ t in nhdsWithin sh (Set.Iio sh), sl < t :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds hsl)
    filter_upwards [self_mem_nhdsWithin, hev] with t ht1 ht2
    have key := h θl ⟨le_rfl, by linarith⟩ t ⟨ht2.le, (Set.mem_Iio.1 ht1).le⟩
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.2 (Set.mem_Iio.1 ht1))]
    linarith
  · intro hc θ hθ s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · have hsl' := hconv.slope_le_of_hasDerivWithinAt_Iio hs ⟨hsl.le, le_rfl⟩ hlt hder
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hsl'
      nlinarith [hθ.1, mul_le_mul_of_nonneg_right (hc.trans hθ.1) (sub_pos.2 hlt).le]
    · rw [heq]

/-- **Footnote 37** (Tirole, p. 297): "this is satisfied in particular in our model, in which
`c' ≡ 0`": with a constant unit cost and `θ_ ≥ 0`, every consumer prefers `s̄`. -/
theorem footnote_7_37_constant {k θl sl sh : ℝ} (hsl : sl < sh) (hθ : 0 ≤ θl) :
    ∀ θ ∈ Set.Icc θl (θl + 1), ∀ s ∈ Set.Icc sl sh, θ * s - k ≤ θ * sh - k :=
  (footnote_7_37 (cs := fun _ => k) hsl (convexOn_const k (convex_Icc sl sh))
    (hasDerivWithinAt_const _ _ k)).2 hθ

end TIO.ProductDifferentiation
