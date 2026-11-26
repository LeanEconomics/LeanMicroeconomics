/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.CapitalAccumulation
import TIOEntryAccommodationExit.StackelbergSpenceDixit

/-!
# Long-term capital-accumulation games

Tirole, §8.6.1.2, pp. 343–346 (Spence 1979; Fudenberg and Tirole 1983b).

* Investment paths (`IsInvestPath`): capital starts at 0, never falls, and grows at rate at most
  `Īᵢ`; ramp paths reach any steady-state level (`rampPath`, `rampPath_isInvestPath`).
* The limit `r → 0` (`claim_8_6_k`): if both capital stocks are constant from date `T` on and
  investment has stopped, the time-average payoff `r∫₀^∞[Πⁱ(K₁, K₂) − Iᵢ]e^{−rt}dt` tends to the
  steady-state profit `Πⁱ(K₁ˢˢ, K₂ˢˢ)`.
* Precommitment (open-loop) equilibria (`claim_8_6_l`): with payoff `Πⁱ(K₁ˢˢ, K₂ˢˢ)`, a profile
  of investment paths is a Nash equilibrium iff its steady state is a Nash equilibrium of the
  static game in capitals (Ch 5's `IsNashPair`); for `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)` that is the Cournot
  point `C = (1/3, 1/3)` (§8.2's `claim_8_2_b`), reached by many distinct paths.
* Figure 8.18 (`figure_8_18`): steady-state reaction curves, `C`, the Stackelberg points
  `S₁ = (1/2, 1/4)`, `S₂ = (1/4, 1/2)` (§8.2's `claim_8_2_a`) and the investment-growth path.
* Elementary pieces of the Markov perfect equilibrium of Figure 8.19: the head-start condition
  for firm 1 to reach its Stackelberg level before firm 2 reaches its reaction curve when both
  invest at the same maximal rate (`claim_8_6_m_headstart`), and firm 1's preference for the
  status quo at a point past its reaction curve (`claim_8_6_n_status_quo`).

Departures (see the corrections file): investment rates are encoded by paths (monotone,
`Īᵢ`-Lipschitz, starting at 0); the limit game is the `r → 0` limit of `r` times the discounted
payoff for paths that stop investing at a finite date. The closed-loop (Markov) differential game
of Figure 8.19, its bang-bang equilibrium, the multiplicity of equilibria, footnote 82's
early-stopping selection and the Hanig–Reynolds linear-strategy result (claim 8.6(o)) are cited
and recorded as OPEN.
-/

namespace TIO.EntryAccommodationExit

open Filter Topology

/-! ## The model, pp. 343–344 -/

/-- An **investment path** (Tirole, §8.6.1.2, p. 343): `K(0) = 0`, `K` nondecreasing (investment
irreversible, no depreciation) and `K(t) − K(s) ≤ Ī(t − s)` for `s ≤ t` (investment rate
`0 ≤ I ≤ Ī`). -/
def IsInvestPath (Ibar : ℝ) (K : ℝ → ℝ) : Prop :=
  K 0 = 0 ∧ Monotone K ∧ ∀ s t, s ≤ t → K t - K s ≤ Ibar * (t - s)

/-- The ramp path: invest at the maximal rate `Ī` until the level `k` is reached, then stop. -/
noncomputable def rampPath (Ibar k t : ℝ) : ℝ := max 0 (min (Ibar * t) k)

/-- A ramp path to `k ≥ 0` is an investment path, and it reaches `k` at date `k/Ī`. -/
theorem rampPath_isInvestPath {Ibar k : ℝ} (hI : 0 < Ibar) (hk : 0 ≤ k) :
    IsInvestPath Ibar (rampPath Ibar k) ∧ (∀ t, k / Ibar ≤ t → rampPath Ibar k t = k) ∧
      Tendsto (rampPath Ibar k) atTop (𝓝 k) := by
  have hconst : ∀ t, k / Ibar ≤ t → rampPath Ibar k t = k := by
    intro t ht
    rw [div_le_iff₀ hI] at ht
    rw [rampPath, min_eq_right (by linarith), max_eq_right hk]
  refine ⟨⟨by simp [rampPath, hk], fun s t hst => ?_, fun s t hst => ?_⟩, hconst, ?_⟩
  · exact max_le_max le_rfl (min_le_min (by nlinarith) le_rfl)
  · simp only [rampPath, max_def, min_def]
    split_ifs <;> nlinarith
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (k / Ibar)).mono fun t ht =>
      (hconst t ht).symm)

/-- The steady-state level of an investment path is nonnegative. -/
theorem investPath_ss_nonneg {Ibar k : ℝ} {K : ℝ → ℝ} (hK : IsInvestPath Ibar K)
    (hlim : Tendsto K atTop (𝓝 k)) : 0 ≤ k :=
  ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun _ ht => hK.1 ▸ hK.2.1 ht)

/-- **Claim** (Tirole, §8.6.1.2, p. 344), the limit of infinite patience. Suppose that from date
`T ≥ 0` on, both capital stocks are constant (`k₁`, `k₂`) and investment has stopped, and that the
net profit flow `Πⁱ(K₁(t), K₂(t)) − Iᵢ(t)` is integrable and bounded by `B` on `[0, T]`. Then the
time-average payoff `r∫₀^∞[Πⁱ(K₁, K₂) − Iᵢ]e^{−rt}dt` tends to the steady-state profit
`Πⁱ(k₁, k₂)` as `r → 0⁺`: only the steady-state capital levels matter and the private cost of
investment is ignored. -/
theorem claim_8_6_k (P : ℝ → ℝ → ℝ) {K₁ K₂ I : ℝ → ℝ} {k₁ k₂ T B : ℝ} (hT : 0 ≤ T)
    (hK₁ : ∀ t, T ≤ t → K₁ t = k₁) (hK₂ : ∀ t, T ≤ t → K₂ t = k₂) (hI : ∀ t, T ≤ t → I t = 0)
    (hint : IntervalIntegrable (fun t => P (K₁ t) (K₂ t) - I t) MeasureTheory.volume 0 T)
    (hB : ∀ t ∈ Set.Icc 0 T, |P (K₁ t) (K₂ t) - I t| ≤ B) :
    Tendsto (fun r => r * ∫ t in Set.Ioi 0, (P (K₁ t) (K₂ t) - I t) * Real.exp (-r * t))
      (𝓝[>] 0) (𝓝 (P k₁ k₂)) := by
  set g := fun t => P (K₁ t) (K₂ t) - I t with hg
  have hgT : ∀ t, T < t → g t = P k₁ k₂ := by
    intro t ht
    simp only [hg, hK₁ t ht.le, hK₂ t ht.le, hI t ht.le, sub_zero]
  have hsplit : ∀ r, 0 < r → ∫ t in Set.Ioi 0, g t * Real.exp (-r * t) =
      (∫ t in (0 : ℝ)..T, g t * Real.exp (-r * t)) + P k₁ k₂ * Real.exp (-r * T) / r := by
    intro r hr
    have hcont : Continuous fun t => Real.exp (-r * t) := by fun_prop
    have h1 : IntervalIntegrable (fun t => g t * Real.exp (-r * t)) MeasureTheory.volume 0 T :=
      hint.mul_continuousOn hcont.continuousOn
    have hTi : MeasureTheory.IntegrableOn (fun t => P k₁ k₂ * Real.exp (-r * t))
        (Set.Ioi T) := (integrableOn_exp_mul_Ioi (by linarith) T).const_mul _
    have heq : Set.EqOn (fun t => P k₁ k₂ * Real.exp (-r * t))
        (fun t => g t * Real.exp (-r * t)) (Set.Ioi T) := by
      intro t ht
      simp only [hgT t ht]
    have h2 : MeasureTheory.IntegrableOn (fun t => g t * Real.exp (-r * t)) (Set.Ioi T) :=
      hTi.congr_fun heq measurableSet_Ioi
    rw [← intervalIntegral.integral_interval_add_Ioi' h1 h2,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq.symm, el_integral_Ioi hr]
  have hsmall : ∀ r, 0 < r →
      |r * ∫ t in (0 : ℝ)..T, g t * Real.exp (-r * t)| ≤ r * (B * T) := by
    intro r hr
    rw [abs_mul, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := B)
      (f := fun t => g t * Real.exp (-r * t)) (fun t ht => ?_)
    · rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at this
    · rw [Set.uIoc_of_le hT] at ht
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have he : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have := hB t ⟨ht.1.le, ht.2⟩
      nlinarith [abs_nonneg (g t), Real.exp_pos (-r * t)]
  have hlim1 : Tendsto (fun r => r * ∫ t in (0 : ℝ)..T, g t * Real.exp (-r * t))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (a := fun r => r * (B * T)) ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [Real.norm_eq_abs]
      exact hsmall r hr
    · have : Tendsto (fun r : ℝ => r * (B * T)) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (B * T)
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hlim2 : Tendsto (fun r => P k₁ k₂ * Real.exp (-r * T)) (𝓝[>] 0) (𝓝 (P k₁ k₂)) := by
    have := ((by fun_prop : Continuous fun r : ℝ => P k₁ k₂ * Real.exp (-r * T)).tendsto 0)
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have := hlim1.add hlim2
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [hsplit r hr]
  field_simp

/-! ## Precommitment (open-loop) equilibria, p. 344 -/

/-- A precommitment strategy of a firm with maximal investment rate `Ī`: an investment path
together with its steady-state (limit) capital level. -/
def OLStrat (Ibar : ℝ) : Type :=
  {p : (ℝ → ℝ) × ℝ // IsInvestPath Ibar p.1 ∧ Tendsto p.1 atTop (𝓝 p.2)}

/-- The steady-state capital of a precommitment strategy, a nonnegative capital level. -/
def olSS {Ibar : ℝ} (s : OLStrat Ibar) : SDCap := ⟨s.1.2, investPath_ss_nonneg s.2.1 s.2.2⟩

/-- The ramp strategy reaching `k`. -/
noncomputable def olRamp {Ibar : ℝ} (hI : 0 < Ibar) (k : SDCap) : OLStrat Ibar :=
  ⟨(rampPath Ibar k.1, k.1), (rampPath_isInvestPath hI k.2).1, (rampPath_isInvestPath hI k.2).2.2⟩

/-- **Claim** (Tirole, §8.6.1.2, p. 344), precommitment equilibria are static. In the limit game
firm `i`'s payoff from a profile of precommitted investment paths is `Pᵢ(Kᵢˢˢ, Kⱼˢˢ)`. With
`Īᵢ > 0` every nonnegative steady state is reachable (by a ramp path), and a profile of paths is a
Nash equilibrium iff its steady state is a Nash equilibrium of the static game in capitals:
"Cournot-Nash equilibria with a larger strategy space". -/
theorem claim_8_6_l {Ibar₁ Ibar₂ : ℝ} (hI₁ : 0 < Ibar₁) (hI₂ : 0 < Ibar₂)
    (P₁ P₂ : SDCap → SDCap → ℝ) (s₁ : OLStrat Ibar₁) (s₂ : OLStrat Ibar₂) :
    (∀ k : SDCap, olSS (olRamp hI₁ k) = k ∧ olSS (olRamp hI₂ k) = k) ∧
    (ShortRunPriceCompetition.IsNashPair (fun (a : OLStrat Ibar₁) (b : OLStrat Ibar₂) =>
        P₁ (olSS a) (olSS b)) (fun b a => P₂ (olSS b) (olSS a)) s₁ s₂ ↔
      ShortRunPriceCompetition.IsNashPair P₁ P₂ (olSS s₁) (olSS s₂)) := by
  refine ⟨fun k => ⟨rfl, rfl⟩, ⟨fun ⟨h1, h2⟩ => ⟨fun k => ?_, fun k => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨fun a => h1 _, fun b => h2 _⟩⟩⟩
  · exact h1 (olRamp hI₁ k)
  · exact h2 (olRamp hI₂ k)

/-- **Claim** (Tirole, §8.6.1.2, p. 344), the quadratic instance `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)` of
§8.2. A profile of precommitted paths is an equilibrium iff both steady-state capitals equal the
Cournot level `1/3` (the point `C`, where each firm's marginal productivity of capital
`1 − 2Kᵢ − Kⱼ` is zero given the rival's steady state). Many paths are equilibria: the ramp
paths to `1/3` at rates `Īᵢ` and `Īᵢ/2` are distinct equilibrium strategies. -/
theorem claim_8_6_l_cournot {Ibar₁ Ibar₂ : ℝ} (hI₁ : 0 < Ibar₁) (hI₂ : 0 < Ibar₂)
    (s₁ : OLStrat Ibar₁) (s₂ : OLStrat Ibar₂) :
    (ShortRunPriceCompetition.IsNashPair (fun (a : OLStrat Ibar₁) (b : OLStrat Ibar₂) =>
        sdP₁ (olSS a) (olSS b)) (fun b a => sdP₁ (olSS b) (olSS a)) s₁ s₂ ↔
      s₁.1.2 = 1 / 3 ∧ s₂.1.2 = 1 / 3) ∧
    1 - 2 * (1 / 3 : ℝ) - 1 / 3 = 0 ∧
    rampPath Ibar₁ (1 / 3) ≠ rampPath (Ibar₁ / 2) (1 / 3) := by
  refine ⟨(claim_8_6_l hI₁ hI₂ sdP₁ sdP₁ s₁ s₂).2.trans ((claim_8_2_b).1 _ _), by norm_num,
    fun h => ?_⟩
  have := congrFun h (1 / (3 * Ibar₁))
  simp only [rampPath] at this
  have e1 : Ibar₁ * (1 / (3 * Ibar₁)) = 1 / 3 := by field_simp
  have e2 : Ibar₁ / 2 * (1 / (3 * Ibar₁)) = 1 / 6 := by field_simp; ring
  rw [e1, e2] at this
  norm_num at this

/-- **Figure 8.18** (Tirole, §8.6.1.2, p. 344), for `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`. The steady-state
reaction curves are `Rᵢ(Kⱼ) = (1 − Kⱼ)/2` (best responses, §8.2's `claim_8_2_a`); they intersect
at `C = (1/3, 1/3)`, which lies on the investment-growth path `K₁ = K₂` (both firms investing at
the same maximal rate `Ī`, `Kᵢ(t) = Īt`, at `t = 1/(3Ī)`); the Stackelberg points are
`S₁ = (1/2, 1/4)` on `R₂` and
`S₂ = (1/4, 1/2)` on `R₁`, and `S₁` maximises firm 1's profit along `R₂`. -/
theorem figure_8_18 :
    (∀ K₁ K₂ : ℝ, sdProfit K₂ K₁ ≤ sdProfit ((1 - K₁) / 2) K₁) ∧
    (1 - 1 / 3 : ℝ) / 2 = 1 / 3 ∧
    (∀ Ibar : ℝ, 0 < Ibar → Ibar * (1 / (3 * Ibar)) = 1 / 3) ∧
    (1 - 1 / 2 : ℝ) / 2 = 1 / 4 ∧
    (∀ K₁ : ℝ, sdProfit K₁ ((1 - K₁) / 2) ≤ sdProfit (1 / 2) ((1 - 1 / 2) / 2)) ∧
    (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 4 : ℝ) < 1 / 3 := by
  refine ⟨fun K₁ K₂ => ?_, by norm_num, fun Ibar hI => by field_simp, by norm_num, fun K₁ => ?_,
    by norm_num, by norm_num⟩
  · unfold sdProfit; nlinarith [sq_nonneg (K₂ - (1 - K₁) / 2)]
  · unfold sdProfit; nlinarith [sq_nonneg (K₁ - 1 / 2)]

/-! ## Markov perfect equilibria, pp. 344–345 -/

/-- **Claim** (Tirole, §8.6.1.2, pp. 344–345), the head start, for `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`.
From an initial state `(K₁⁰, K₂⁰)` with `K₁⁰ ≤ 1/2`, let both firms invest at the same maximal
rate `Ī > 0` (the diagonal motion of Figure 8.19). Firm 1 reaches its Stackelberg level `1/2`
while firm 2 is still strictly below its reaction curve `R₂(K₁) = (1 − K₁)/2` iff
`K₁⁰ − K₂⁰ > 1/4`; in particular from `(0, 0)` firm 2 reaches `R₂` first (at `C`). -/
theorem claim_8_6_m_headstart {Ibar K₁₀ K₂₀ : ℝ} (hI : 0 < Ibar) (h₁ : K₁₀ ≤ 1 / 2) :
    (∀ t, 0 ≤ t → K₁₀ + Ibar * t ≤ 1 / 2 → K₂₀ + Ibar * t < (1 - (K₁₀ + Ibar * t)) / 2) ↔
      1 / 4 < K₁₀ - K₂₀ := by
  constructor
  · intro h
    have ht : 0 ≤ (1 / 2 - K₁₀) / Ibar := div_nonneg (by linarith) hI.le
    have := h _ ht (by rw [mul_div_cancel₀ _ hI.ne']; linarith)
    rw [mul_div_cancel₀ _ hI.ne'] at this
    linarith
  · intro h t ht h2
    nlinarith

/-- **Claim** (Tirole, §8.6.1.2, p. 345), firm 1 at a point past its reaction curve. If firm 1's
profit falls in its own capital beyond its reaction curve and falls in the rival's capital
(`Π¹ⱼ < 0`, at nonnegative own capital), and `R₁` is nonincreasing, then at `A = (a₁, a₂)` with
`a₁ ≥ R₁(a₂)`, `a₁ ≥ 0`, firm 1 weakly prefers the status quo to any state reached by further
investment of either firm. For `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`, `R₁(K₂) = (1 − K₂)/2` these hypotheses
hold (`claim_8_6_n_instance`). -/
theorem claim_8_6_n_status_quo {P : ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ}
    (hown : ∀ K₂ x y, R₁ K₂ ≤ x → x ≤ y → P y K₂ ≤ P x K₂)
    (hriv : ∀ x y y', 0 ≤ x → y ≤ y' → P x y' ≤ P x y) (hR : Antitone R₁)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : R₁ a₂ ≤ a₁) (ha0 : 0 ≤ a₁) (hb₁ : a₁ ≤ b₁) (hb₂ : a₂ ≤ b₂) :
    P b₁ b₂ ≤ P a₁ a₂ :=
  (hown b₂ a₁ b₁ ((hR hb₂).trans ha) hb₁).trans (hriv a₁ a₂ b₂ ha0 hb₂)

/-- The hypotheses of `claim_8_6_n_status_quo` hold for `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)` with
`R₁(K₂) = (1 − K₂)/2`. -/
theorem claim_8_6_n_instance :
    (∀ K₂ x y : ℝ, (1 - K₂) / 2 ≤ x → x ≤ y → sdProfit y K₂ ≤ sdProfit x K₂) ∧
    (∀ x y y' : ℝ, 0 ≤ x → y ≤ y' → sdProfit x y' ≤ sdProfit x y) ∧
    Antitone fun K₂ : ℝ => (1 - K₂) / 2 := by
  refine ⟨fun K₂ x y h1 h2 => ?_, fun x y y' hx hy => ?_, fun a b hab => ?_⟩
  · unfold sdProfit; nlinarith
  · unfold sdProfit; nlinarith
  · simp only; linarith

end TIO.EntryAccommodationExit
