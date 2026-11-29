import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TIOMonopoly.PricingExercises
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Basic
import MWGAdverseSelection.Unraveling
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import TIOMonopoly.Pricing
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The notion of product space

Tirole, §2.1, pp. 96-100.

* Vertical differentiation (§2.1.1). Consumers with taste `θ` (distributed by a probability
  measure `μ`, `F(θ) = μ{θ' < θ}`) get `θs − p` from a good of quality `s` at price `p`.
  `claim_2_1_1_b`: `D(p) = N[1 − F(p/s)]`. With two qualities `s₁ < s₂`, `p₁ < p₂`:
  `claim_2_1_1_c` (Tirole's chain of inequalities), `claim_2_1_1_d` (the low quality is
  dominated, `D₂ = N[1 − F(p₂/s₂)]`, `D₁ = 0`) and `claim_2_1_1_e` (the nondominated case,
  `D₂ = N[1 − F(θ̃)]`, `D₁ = N[F(θ̃) − F(p₁/s₁)]`). `claim_2_1_1_a` and `footnote_2_1` are the
  reinterpretation `U = s − p/θ` and the wealth effect.
* Horizontal differentiation (§2.1.2, the linear city, Figure 2.2): the indifferent consumer
  `x̃ = (p₂ − p₁ + t)/2t` (`claim_2_1_2_a`), the competitive demands (`claim_2_1_2_b`), no demand
  for the dearer shop (`claim_2_1_2_c`, `claim_2_1_2_d`), local monopolies
  (`claim_2_1_2_e`, `claim_2_1_2_f`), and the kink of Figure 2.2d (`figure_2_2d`).
* The goods-characteristics approach (§2.1.3, `claim_2_1_3_a`) and the CES utility of the
  traditional approach (§2.1.4): `claim_2_1_4_a`, quasi-concavity forces `ρ ≤ 1`.

Demands are derived from consumer choices (ties go to the higher-quality good, or to shop 1,
and to buying), as Lebesgue or `μ`-measures of the sets of buyers.
-/

namespace TIO.ProductSelection

open MeasureTheory

/-! ### Vertical differentiation (§2.1.1) -/

/-- Tirole's `F(θ)`: the fraction of consumers with a taste parameter less than `θ`
(Tirole, §2.1.1, p. 96). -/
noncomputable def tasteCDF (μ : Measure ℝ) (θ : ℝ) : ℝ := μ.real (Set.Iio θ)

/-- Demand for a single quality `s` at price `p`: the number of consumers with `θs ≥ p`
(Tirole, §2.1.1, p. 97). -/
noncomputable def vertDemand (μ : Measure ℝ) (N s p : ℝ) : ℝ := N * μ.real {θ | p ≤ θ * s}

/-- **Claim** (Tirole, §2.1.1, p. 96). The reinterpretation `U = s − (1/θ)p`: for `θ > 0` it ranks
purchases (and not buying, `0`) exactly as `U = θs − p`. -/
theorem claim_2_1_1_a {θ s s' p p' : ℝ} (hθ : 0 < θ) :
    (θ * s' - p' ≤ θ * s - p ↔ s' - p' / θ ≤ s - p / θ) ∧ (0 ≤ θ * s - p ↔ 0 ≤ s - p / θ) := by
  have e : ∀ x y : ℝ, θ * x - y = θ * (x - y / θ) := by
    intro x y; field_simp
  rw [e s p, e s' p']
  exact ⟨mul_le_mul_iff_of_pos_left hθ, mul_nonneg_iff_of_pos_left hθ⟩

/-- **Footnote 1** (Tirole, p. 97). With `U = u(I − p) + s` and the first-order expansion
`U ≃ −u'(I)p + s`, the taste parameter is `θ = 1/u'(I)`; if `u` is concave (`u'` antitone and
positive), wealthier consumers have a higher `θ`. -/
theorem footnote_2_1 {u' : ℝ → ℝ} (hpos : ∀ I, 0 < u' I) (hanti : Antitone u') :
    Monotone (fun I => 1 / u' I) := by
  intro I J hIJ
  simp only
  exact one_div_le_one_div_of_le (hpos J) (hanti hIJ)

/-- **Claim** (Tirole, §2.1.1, p. 97). The demand for a single quality is `D(p) = N[1 − F(p/s)]`. -/
theorem claim_2_1_1_b (μ : Measure ℝ) [IsProbabilityMeasure μ] {N s p : ℝ} (hs : 0 < s) :
    vertDemand μ N s p = N * (1 - tasteCDF μ (p / s)) := by
  have hset : {θ : ℝ | p ≤ θ * s} = (Set.Iio (p / s))ᶜ := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iio, not_lt]
    rw [div_le_iff₀ hs]
  rw [vertDemand, hset, probReal_compl_eq_one_sub measurableSet_Iio, tasteCDF]

/-- The consumer with taste `θ` buys the high quality `s₂` (at `p₂`) rather than the low quality
`s₁` (at `p₁`) or nothing; ties go to the higher quality and to buying (Tirole, p. 97). -/
def BuysHigh (s₁ s₂ p₁ p₂ θ : ℝ) : Prop := θ * s₁ - p₁ ≤ θ * s₂ - p₂ ∧ 0 ≤ θ * s₂ - p₂

/-- The consumer with taste `θ` buys the low quality `s₁` (Tirole, p. 97). -/
def BuysLow (s₁ s₂ p₁ p₂ θ : ℝ) : Prop := θ * s₂ - p₂ < θ * s₁ - p₁ ∧ 0 ≤ θ * s₁ - p₁

/-- Demand for the high quality (Tirole, p. 97). -/
noncomputable def demandHigh (μ : Measure ℝ) (N s₁ s₂ p₁ p₂ : ℝ) : ℝ :=
  N * μ.real {θ | BuysHigh s₁ s₂ p₁ p₂ θ}

/-- Demand for the low quality (Tirole, p. 97). -/
noncomputable def demandLow (μ : Measure ℝ) (N s₁ s₂ p₁ p₂ : ℝ) : ℝ :=
  N * μ.real {θ | BuysLow s₁ s₂ p₁ p₂ θ}

/-- **Claim** (Tirole, §2.1.1, p. 97). If the quality per dollar is higher for quality 2,
`s₂/p₂ ≥ s₁/p₁`, then
`(θs₂ − p₂) − (θs₁ − p₁) = p₂(θs₂/p₂ − 1) − p₁(θs₁/p₁ − 1) ≥ (p₂ − p₁)(θs₁/p₁ − 1)`,
which is `≥ 0` when `θs₁ ≥ p₁`. -/
theorem claim_2_1_1_c {s₁ s₂ p₁ p₂ θ : ℝ} (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hθ : 0 ≤ θ)
    (hq : s₁ / p₁ ≤ s₂ / p₂) :
    (θ * s₂ - p₂) - (θ * s₁ - p₁) = p₂ * (θ * s₂ / p₂ - 1) - p₁ * (θ * s₁ / p₁ - 1) ∧
      (p₂ - p₁) * (θ * s₁ / p₁ - 1) ≤ p₂ * (θ * s₂ / p₂ - 1) - p₁ * (θ * s₁ / p₁ - 1) ∧
      (p₁ ≤ θ * s₁ → 0 ≤ (θ * s₂ - p₂) - (θ * s₁ - p₁)) := by
  have hp₂ : 0 < p₂ := hp₁.trans hp
  have key : θ * s₁ / p₁ ≤ θ * s₂ / p₂ := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hq hθ
  have h1 : (θ * s₂ - p₂) - (θ * s₁ - p₁) = p₂ * (θ * s₂ / p₂ - 1) - p₁ * (θ * s₁ / p₁ - 1) := by
    field_simp
  have h2 : (p₂ - p₁) * (θ * s₁ / p₁ - 1) ≤ p₂ * (θ * s₂ / p₂ - 1) - p₁ * (θ * s₁ / p₁ - 1) := by
    nlinarith
  refine ⟨h1, h2, fun hθs => ?_⟩
  have : 0 ≤ θ * s₁ / p₁ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hp₁]; linarith
  rw [h1]
  nlinarith

/-- **Claim** (Tirole, §2.1.1, p. 97). When the low quality is dominated (`s₂/p₂ ≥ s₁/p₁`),
`D₂(p₁, p₂) = N[1 − F(p₂/s₂)]` and the demand for the low quality is zero. -/
theorem claim_2_1_1_d (μ : Measure ℝ) [IsProbabilityMeasure μ] {N s₁ s₂ p₁ p₂ : ℝ}
    (hs₁ : 0 < s₁) (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hq : s₁ / p₁ ≤ s₂ / p₂) :
    demandHigh μ N s₁ s₂ p₁ p₂ = N * (1 - tasteCDF μ (p₂ / s₂)) ∧
      demandLow μ N s₁ s₂ p₁ p₂ = 0 := by
  have hp₂ : 0 < p₂ := hp₁.trans hp
  have hs₂ : 0 < s₂ := by
    have : 0 < s₁ / p₁ := div_pos hs₁ hp₁
    have : 0 < s₂ / p₂ := lt_of_lt_of_le this hq
    exact (div_pos_iff_of_pos_right hp₂).1 this
  -- a consumer who gets a nonnegative surplus from either good weakly prefers good 2
  have pref : ∀ θ, 0 ≤ θ → p₁ ≤ θ * s₁ → θ * s₁ - p₁ ≤ θ * s₂ - p₂ := fun θ hθ h =>
    sub_nonneg.1 ((claim_2_1_1_c hp₁ hp hθ hq).2.2 h)
  have hhigh : {θ | BuysHigh s₁ s₂ p₁ p₂ θ} = (Set.Iio (p₂ / s₂))ᶜ := by
    ext θ
    simp only [BuysHigh, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iio, not_lt]
    rw [div_le_iff₀ hs₂]
    constructor
    · rintro ⟨-, h⟩; linarith
    · intro h
      have hθ : 0 ≤ θ := by
        by_contra hneg
        push Not at hneg
        nlinarith
      refine ⟨?_, by linarith⟩
      by_cases h1 : p₁ ≤ θ * s₁
      · exact pref θ hθ h1
      · push Not at h1; linarith
  have hlow : {θ | BuysLow s₁ s₂ p₁ p₂ θ} = ∅ := by
    ext θ
    simp only [BuysLow, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hlt
    by_contra h
    push Not at h
    have hθ : 0 ≤ θ := by
      by_contra hneg
      push Not at hneg
      nlinarith
    linarith [pref θ hθ (by linarith)]
  refine ⟨?_, ?_⟩
  · rw [demandHigh, hhigh, probReal_compl_eq_one_sub measurableSet_Iio, tasteCDF]
  · rw [demandLow, hlow, measureReal_empty, mul_zero]

/-- **Claim** (Tirole, §2.1.1, p. 97). The nondominated case `s₂/p₂ < s₁/p₁`: with
`θ̃ = (p₂ − p₁)/(s₂ − s₁)`, consumers with `θ ≥ θ̃` buy the high quality, those with
`p₁/s₁ ≤ θ < θ̃` the low quality: `D₂ = N[1 − F(θ̃)]`, `D₁ = N[F(θ̃) − F(p₁/s₁)]`. -/
theorem claim_2_1_1_e (μ : Measure ℝ) [IsProbabilityMeasure μ] {N s₁ s₂ p₁ p₂ : ℝ}
    (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hq : s₂ / p₂ < s₁ / p₁) :
    (∀ θ, θ * s₁ - p₁ ≤ θ * s₂ - p₂ ↔ (p₂ - p₁) / (s₂ - s₁) ≤ θ) ∧
      p₁ / s₁ < (p₂ - p₁) / (s₂ - s₁) ∧
      demandHigh μ N s₁ s₂ p₁ p₂ = N * (1 - tasteCDF μ ((p₂ - p₁) / (s₂ - s₁))) ∧
      demandLow μ N s₁ s₂ p₁ p₂ =
        N * (tasteCDF μ ((p₂ - p₁) / (s₂ - s₁)) - tasteCDF μ (p₁ / s₁)) := by
  have hds : 0 < s₂ - s₁ := sub_pos.2 hs
  have hs₂ : 0 < s₂ := hs₁.trans hs
  have hp₂ : 0 < p₂ := hp₁.trans hp
  have hcross : s₂ * p₁ < s₁ * p₂ := by
    rw [div_lt_div_iff₀ hp₂ hp₁] at hq; linarith
  have hiff : ∀ θ, θ * s₁ - p₁ ≤ θ * s₂ - p₂ ↔ (p₂ - p₁) / (s₂ - s₁) ≤ θ := by
    intro θ
    rw [div_le_iff₀ hds]
    constructor <;> intro h <;> linarith
  have hthr : p₁ / s₁ < (p₂ - p₁) / (s₂ - s₁) := by
    rw [div_lt_div_iff₀ hs₁ hds]; nlinarith
  set θt := (p₂ - p₁) / (s₂ - s₁) with hθt
  have hhigh : {θ | BuysHigh s₁ s₂ p₁ p₂ θ} = (Set.Iio θt)ᶜ := by
    ext θ
    simp only [BuysHigh, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iio, not_lt]
    constructor
    · exact fun h => (hiff θ).1 h.1
    · intro h
      refine ⟨(hiff θ).2 h, ?_⟩
      have h1 : p₁ ≤ θ * s₁ := by
        have := hthr.le.trans h
        rwa [div_le_iff₀ hs₁] at this
      linarith [(hiff θ).2 h]
  have hlow : {θ | BuysLow s₁ s₂ p₁ p₂ θ} = Set.Iio θt \ Set.Iio (p₁ / s₁) := by
    ext θ
    simp only [BuysLow, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iio, not_lt]
    rw [div_le_iff₀ hs₁]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linarith⟩
      by_contra hc
      push Not at hc
      linarith [(hiff θ).2 hc]
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linarith⟩
      by_contra hc
      push Not at hc
      linarith [(hiff θ).1 hc]
  refine ⟨hiff, hthr, ?_, ?_⟩
  · rw [demandHigh, hhigh, probReal_compl_eq_one_sub measurableSet_Iio, tasteCDF]
  · rw [demandLow, hlow, tasteCDF, tasteCDF]
    have hsub : Set.Iio θt ∩ Set.Iio (p₁ / s₁) = Set.Iio (p₁ / s₁) := by
      rw [Set.inter_eq_right]; exact Set.Iio_subset_Iio hthr.le
    have := measureReal_sdiff_add_inter (μ := μ) (s := Set.Iio θt)
      (measurableSet_Iio (a := p₁ / s₁))
    rw [hsub] at this
    rw [← this]
    ring

/-! ### Horizontal differentiation: the linear city (§2.1.2) -/

/-- Utility at location `x` of buying from shop 1 (at `0`): `s̄ − p₁ − tx` (Tirole, p. 98). -/
def cityU₁ (sbar t p₁ x : ℝ) : ℝ := sbar - p₁ - t * x

/-- Utility at location `x` of buying from shop 2 (at `1`): `s̄ − p₂ − t(1 − x)` (p. 98). -/
def cityU₂ (sbar t p₂ x : ℝ) : ℝ := sbar - p₂ - t * (1 - x)

/-- The consumer at `x` buys from shop 1 (ties go to shop 1 and to buying). -/
def BuysShop₁ (sbar t p₁ p₂ x : ℝ) : Prop :=
  cityU₂ sbar t p₂ x ≤ cityU₁ sbar t p₁ x ∧ 0 ≤ cityU₁ sbar t p₁ x

/-- The consumer at `x` buys from shop 2. -/
def BuysShop₂ (sbar t p₁ p₂ x : ℝ) : Prop :=
  cityU₁ sbar t p₁ x < cityU₂ sbar t p₂ x ∧ 0 ≤ cityU₂ sbar t p₂ x

/-- Demand for shop 1: `N` times the length of the set of its customers in `[0, 1]`. -/
noncomputable def cityD₁ (N sbar t p₁ p₂ : ℝ) : ℝ :=
  N * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₁ sbar t p₁ p₂ x}

/-- Demand for shop 2. -/
noncomputable def cityD₂ (N sbar t p₁ p₂ : ℝ) : ℝ :=
  N * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₂ sbar t p₁ p₂ x}

/-- The indifferent consumer `x̃(p₁, p₂) = (p₂ − p₁ + t)/2t` (Tirole, p. 98). -/
noncomputable def xTilde (t p₁ p₂ : ℝ) : ℝ := (p₂ - p₁ + t) / (2 * t)

/-- **Claim** (Tirole, §2.1.2, p. 98). `p₁ + tx̃ = p₂ + t(1 − x̃) ⟺ x̃ = (p₂ − p₁ + t)/2t`, and a
consumer weakly prefers shop 1 iff she lives at `x ≤ x̃`. -/
theorem claim_2_1_2_a {t p₁ p₂ : ℝ} (ht : 0 < t) :
    (∀ x, p₁ + t * x = p₂ + t * (1 - x) ↔ x = xTilde t p₁ p₂) ∧
      ∀ sbar x, cityU₂ sbar t p₂ x ≤ cityU₁ sbar t p₁ x ↔ x ≤ xTilde t p₁ p₂ := by
  refine ⟨fun x => ?_, fun sbar x => ?_⟩
  · rw [xTilde, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · rw [xTilde, le_div_iff₀ (by positivity), cityU₁, cityU₂]
    constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §2.1.2, p. 98). When `|p₂ − p₁| ≤ t` and prices are not too high (the
indifferent consumer buys: `p₁ + p₂ + t ≤ 2s̄`), `D₁ = N x̃` and `D₂ = N(1 − x̃)`. -/
theorem claim_2_1_2_b {N sbar t p₁ p₂ : ℝ} (ht : 0 < t) (h₁ : p₂ - p₁ ≤ t) (h₂ : p₁ - p₂ ≤ t)
    (hbuy : p₁ + p₂ + t ≤ 2 * sbar) :
    cityD₁ N sbar t p₁ p₂ = N * xTilde t p₁ p₂ ∧
      cityD₂ N sbar t p₁ p₂ = N * (1 - xTilde t p₁ p₂) := by
  have hx0 : 0 ≤ xTilde t p₁ p₂ := by unfold xTilde; apply div_nonneg <;> linarith
  have hx1 : xTilde t p₁ p₂ ≤ 1 := by
    unfold xTilde; rw [div_le_one (by positivity)]; linarith
  have hpref := (claim_2_1_2_a (p₁ := p₁) (p₂ := p₂) ht).2 sbar
  have hU₁ : 0 ≤ cityU₁ sbar t p₁ (xTilde t p₁ p₂) := by
    unfold cityU₁ xTilde
    rw [mul_div_assoc', sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have hS₁ : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₁ sbar t p₁ p₂ x} =
      Set.Icc 0 (xTilde t p₁ p₂) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, BuysShop₁]
    constructor
    · rintro ⟨⟨h0, -⟩, h, -⟩; exact ⟨h0, (hpref x).1 h⟩
    · rintro ⟨h0, h⟩
      refine ⟨⟨h0, h.trans hx1⟩, (hpref x).2 h, ?_⟩
      unfold cityU₁ at hU₁ ⊢
      nlinarith
  have hS₂ : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₂ sbar t p₁ p₂ x} =
      Set.Ioc (xTilde t p₁ p₂) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, BuysShop₂]
    constructor
    · rintro ⟨⟨-, h1⟩, h, -⟩
      refine ⟨?_, h1⟩
      by_contra hc
      push Not at hc
      linarith [(hpref x).2 hc]
    · rintro ⟨h, h1⟩
      have hlt : cityU₁ sbar t p₁ x < cityU₂ sbar t p₂ x := by
        by_contra hc
        push Not at hc
        linarith [(hpref x).1 hc]
      refine ⟨⟨hx0.trans h.le, h1⟩, hlt, ?_⟩
      have : cityU₁ sbar t p₁ (xTilde t p₁ p₂) = cityU₂ sbar t p₂ (xTilde t p₁ p₂) := by
        have := ((claim_2_1_2_a (p₁ := p₁) (p₂ := p₂) ht).1 (xTilde t p₁ p₂)).2 rfl
        unfold cityU₁ cityU₂; linarith
      unfold cityU₂ at this ⊢
      nlinarith
  refine ⟨?_, ?_⟩
  · rw [cityD₁, hS₁, Real.volume_real_Icc_of_le hx0, sub_zero]
  · rw [cityD₂, hS₂, Real.volume_real_Ioc_of_le hx1]

/-- **Claim** (Tirole, §2.1.2, p. 98). If `p₂ − p₁ ≥ t`, shop 2 has no demand. -/
theorem claim_2_1_2_c {N sbar t p₁ p₂ : ℝ} (ht : 0 < t) (hgap : t ≤ p₂ - p₁) :
    cityD₂ N sbar t p₁ p₂ = 0 := by
  have : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₂ sbar t p₁ p₂ x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, BuysShop₂, cityU₁, cityU₂,
      Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx hlt
    nlinarith [hx.2]
  rw [cityD₂, this, measureReal_empty, mul_zero]

/-- **Claim** (Tirole, §2.1.2, p. 98). If `p₂ − p₁ ≥ t`, shop 1 has demand `N` when
`p₁ ≤ s̄ − t` and `N(s̄ − p₁)/t` when `s̄ − t < p₁ ≤ s̄` (the market is then not covered). -/
theorem claim_2_1_2_d {N sbar t p₁ p₂ : ℝ} (ht : 0 < t) (hgap : t ≤ p₂ - p₁) :
    (p₁ ≤ sbar - t → cityD₁ N sbar t p₁ p₂ = N) ∧
      (sbar - t < p₁ → p₁ ≤ sbar → cityD₁ N sbar t p₁ p₂ = N * ((sbar - p₁) / t)) := by
  have hpref : ∀ x, x ≤ 1 → cityU₂ sbar t p₂ x ≤ cityU₁ sbar t p₁ x := by
    intro x hx; unfold cityU₁ cityU₂; nlinarith
  refine ⟨fun hp => ?_, fun hp hp' => ?_⟩
  · have : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₁ sbar t p₁ p₂ x} = Set.Icc 0 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, BuysShop₁, and_iff_left_iff_imp]
      intro hx
      refine ⟨hpref x hx.2, ?_⟩
      unfold cityU₁; nlinarith [hx.2]
    rw [cityD₁, this, Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one]
  · have hb0 : 0 ≤ (sbar - p₁) / t := div_nonneg (by linarith) ht.le
    have hb1 : (sbar - p₁) / t ≤ 1 := by rw [div_le_one ht]; linarith
    have : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₁ sbar t p₁ p₂ x} =
        Set.Icc 0 ((sbar - p₁) / t) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, BuysShop₁]
      rw [le_div_iff₀ ht]
      constructor
      · rintro ⟨⟨h0, -⟩, -, h⟩; unfold cityU₁ at h; exact ⟨h0, by linarith⟩
      · rintro ⟨h0, h⟩
        have hx1 : x ≤ 1 := by
          have := (le_div_iff₀ ht).2 h; linarith
        exact ⟨⟨h0, hx1⟩, hpref x hx1, by unfold cityU₁; linarith⟩
    rw [cityD₁, this, Real.volume_real_Icc_of_le hb0, sub_zero]

/-- **Claim** (Tirole, §2.1.2, p. 98). With `p₁, p₂ ∈ [s̄ − t, s̄]`, the consumer at `x̃` does not
buy iff `p₁ + p₂ + t > 2s̄`. -/
theorem claim_2_1_2_e {sbar t p₁ p₂ : ℝ} (ht : 0 < t) :
    cityU₁ sbar t p₁ (xTilde t p₁ p₂) < 0 ↔ 2 * sbar < p₁ + p₂ + t := by
  unfold cityU₁ xTilde
  rw [mul_div_assoc', sub_neg, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **Claim** (Tirole, §2.1.2, p. 98). Local monopolies: if `p₁, p₂ ≤ s̄` and
`p₁ + p₂ + t > 2s̄` (which forces `p₁, p₂ > s̄ − t`), then `D₁ = N(s̄ − p₁)/t` and
`D₂ = N(s̄ − p₂)/t`. -/
theorem claim_2_1_2_f {N sbar t p₁ p₂ : ℝ} (ht : 0 < t) (hp₁' : p₁ ≤ sbar)
    (hp₂' : p₂ ≤ sbar) (hmon : 2 * sbar < p₁ + p₂ + t) :
    cityD₁ N sbar t p₁ p₂ = N * ((sbar - p₁) / t) ∧
      cityD₂ N sbar t p₁ p₂ = N * ((sbar - p₂) / t) := by
  have hb0 : 0 ≤ (sbar - p₁) / t := div_nonneg (by linarith) ht.le
  have hb0' : 0 ≤ (sbar - p₂) / t := div_nonneg (by linarith) ht.le
  have h1 : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₁ sbar t p₁ p₂ x} =
      Set.Icc 0 ((sbar - p₁) / t) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, BuysShop₁, cityU₁, cityU₂]
    rw [le_div_iff₀ ht]
    constructor
    · rintro ⟨⟨h0, -⟩, -, h⟩; exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, by nlinarith⟩, by nlinarith, by linarith⟩
  have h2 : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ BuysShop₂ sbar t p₁ p₂ x} =
      Set.Icc (1 - (sbar - p₂) / t) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, BuysShop₂, cityU₁, cityU₂]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ht]
    constructor
    · rintro ⟨⟨-, h1⟩, -, h⟩; exact ⟨by linarith, h1⟩
    · rintro ⟨h, h1⟩
      exact ⟨⟨by nlinarith, h1⟩, by nlinarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [cityD₁, h1, Real.volume_real_Icc_of_le hb0, sub_zero]
  · rw [cityD₂, h2, Real.volume_real_Icc_of_le (by linarith)]
    ring

/-- **Figure 2.2d** (Tirole, §2.1.2, p. 99). The residual demand for good 1, at a given
`p₂ ∈ (s̄ − t, s̄)`, has a kink at `p₁ᵏ = 2s̄ − t − p₂` where the local-monopoly and competitive
regimes meet: to the right a unit increase in `p₁` lowers `D₁` by `N/t`, to the left a unit decrease
raises it by only `N/2t`. -/
theorem figure_2_2d {N sbar t p₂ : ℝ} (ht : 0 < t) (hp₂ : sbar - t < p₂) (hp₂' : p₂ < sbar) :
    HasDerivWithinAt (fun p₁ => cityD₁ N sbar t p₁ p₂) (-(N / t))
        (Set.Ici (2 * sbar - t - p₂)) (2 * sbar - t - p₂) ∧
      HasDerivWithinAt (fun p₁ => cityD₁ N sbar t p₁ p₂) (-(N / (2 * t)))
        (Set.Iic (2 * sbar - t - p₂)) (2 * sbar - t - p₂) := by
  set pk := 2 * sbar - t - p₂ with hpk
  have hpk1 : sbar - t < pk := by rw [hpk]; linarith
  have hpk2 : pk < sbar := by rw [hpk]; linarith
  constructor
  · -- right of the kink: local monopoly (the kink itself is the competitive borderline)
    have hf : HasDerivAt (fun p₁ => N * ((sbar - p₁) / t)) (-(N / t)) pk := by
      have := ((hasDerivAt_id pk).const_sub sbar).div_const t |>.const_mul N
      simp only [id] at this
      convert this using 1; ring
    apply hf.hasDerivWithinAt.congr_of_eventuallyEq
    · have hmem : Set.Ico pk sbar ∈ nhdsWithin pk (Set.Ici pk) :=
        Ico_mem_nhdsGE hpk2
      filter_upwards [hmem] with p₁ hp
      rcases eq_or_lt_of_le hp.1 with h | h
      · rw [← h]
        have hb := claim_2_1_2_b (N := N) (sbar := sbar) ht (p₁ := pk) (p₂ := p₂)
          (by rw [hpk]; linarith) (by rw [hpk]; linarith) (by rw [hpk]; linarith)
        rw [hb.1, xTilde, hpk]
        field_simp
        ring
      · exact (claim_2_1_2_f ht hp.2.le hp₂'.le
          (by rw [hpk] at h; linarith)).1
    · have hb := claim_2_1_2_b (N := N) (sbar := sbar) ht (p₁ := pk) (p₂ := p₂)
        (by rw [hpk]; linarith) (by rw [hpk]; linarith) (by rw [hpk]; linarith)
      rw [hb.1, xTilde, hpk]
      field_simp
      ring
  · have hf : HasDerivAt (fun p₁ => N * xTilde t p₁ p₂) (-(N / (2 * t))) pk := by
      unfold xTilde
      have := (((hasDerivAt_id pk).const_sub p₂).add_const t).div_const (2 * t) |>.const_mul N
      simp only [id] at this
      convert this using 1
      ring
    apply hf.hasDerivWithinAt.congr_of_eventuallyEq
    · have hlo : max (sbar - t) (p₂ - t) < pk := max_lt hpk1 (by rw [hpk]; linarith)
      have hmem : Set.Ioc (max (sbar - t) (p₂ - t)) pk ∈ nhdsWithin pk (Set.Iic pk) :=
        Ioc_mem_nhdsLE hlo
      filter_upwards [hmem] with p₁ hp
      have h1 := (max_lt_iff.1 hp.1)
      exact (claim_2_1_2_b ht (by linarith) (by rw [hpk] at hp; linarith [hp.2])
        (by rw [hpk] at hp; linarith [hp.2])).1
    · exact (claim_2_1_2_b ht (by rw [hpk]; linarith) (by rw [hpk]; linarith)
        (by rw [hpk]; linarith)).1

/-! ### Goods–characteristics and the traditional consumer-theory approach (§2.1.3–§2.1.4) -/

/-- **Claim** (Tirole, §2.1.3, p. 99). Food 1 supplies two units of protein and one of vitamins,
food 2 one and two, food 3 one of each; a consumer who cares only about the characteristics of
the bundle is indifferent between one unit each of foods 1 and 2 and three units of food 3. -/
theorem claim_2_1_3_a (u : ℝ × ℝ → ℝ) :
    u ((1 : ℝ) • ((2 : ℝ), (1 : ℝ)) + (1 : ℝ) • ((1 : ℝ), (2 : ℝ))) =
      u ((3 : ℝ) • ((1 : ℝ), (1 : ℝ))) := by
  have h : (1 : ℝ) • ((2 : ℝ), (1 : ℝ)) + (1 : ℝ) • ((1 : ℝ), (2 : ℝ)) =
      (3 : ℝ) • ((1 : ℝ), (1 : ℝ)) := by
    simp only [one_smul, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    norm_num
  rw [h]

/-- The CES subutility `(Σᵢ qᵢ^ρ)^{1/ρ}` of the differentiated sector (Tirole, §2.1.4, p. 99). -/
noncomputable def cesIndex {n : ℕ} (ρ : ℝ) (q : Fin n → ℝ) : ℝ :=
  (∑ i, q i ^ ρ) ^ (1 / ρ)

/-- **Claim** (Tirole, §2.1.4, p. 99). "For `U` to be quasi-concave, `ρ` must be `≤ 1`": if
`ρ > 1` and there are at least two differentiated goods, `U(q₀, (Σ qᵢ^ρ)^{1/ρ})` is not
quasi-concave on the nonnegative orthant whenever `U` is strictly increasing in its second
argument (the two unit bundles `eₐ`, `e_b` beat their midpoint). -/
theorem claim_2_1_4_a {n : ℕ} {ρ : ℝ} (hρ : 1 < ρ) {a b : Fin n} (hab : a ≠ b)
    (U : ℝ → ℝ → ℝ) (hU : ∀ q₀, StrictMono (U q₀)) (q₀ : ℝ) :
    ¬ QuasiconcaveOn ℝ {q : Fin n → ℝ | ∀ i, 0 ≤ q i} (fun q => U q₀ (cesIndex ρ q)) := by
  intro hq
  have hρ0 : 0 < ρ := by linarith
  let ea : Fin n → ℝ := fun i => if i = a then 1 else 0
  let eb : Fin n → ℝ := fun i => if i = b then 1 else 0
  have hsingle : ∀ c : Fin n, cesIndex ρ (fun i => if i = c then 1 else 0) = 1 := by
    intro c
    unfold cesIndex
    have : ∀ i : Fin n, ((if i = c then (1 : ℝ) else 0) ^ ρ) = if i = c then 1 else 0 := by
      intro i; split_ifs <;> simp [Real.zero_rpow hρ0.ne']
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.one_rpow]
  have hmid : cesIndex ρ ((1 / 2 : ℝ) • ea + (1 / 2 : ℝ) • eb) = 2 ^ (1 / ρ - 1) := by
    unfold cesIndex
    have : ∀ i : Fin n, (((1 / 2 : ℝ) • ea + (1 / 2 : ℝ) • eb) i) ^ ρ =
        (if i = a then (1 / 2 : ℝ) ^ ρ else 0) + (if i = b then (1 / 2 : ℝ) ^ ρ else 0) := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ea, eb]
      by_cases ha : i = a
      · have hb : i ≠ b := ha ▸ hab
        simp [ha, hab]
      · by_cases hb : i = b
        · simp [hb, Ne.symm hab]
        · simp [ha, hb, Real.zero_rpow hρ0.ne']
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : (1 / 2 : ℝ) ^ ρ + (1 / 2 : ℝ) ^ ρ = (2 : ℝ) ^ (1 - ρ) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), sub_eq_add_neg,
        Real.rpow_add (by norm_num), Real.rpow_one]
      ring
    rw [h2, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  have hlt : (2 : ℝ) ^ (1 / ρ - 1) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    rw [sub_neg, div_lt_one hρ0]; exact hρ
  have hnn : ∀ c : Fin n, ∀ i, 0 ≤ (fun i => if i = c then (1 : ℝ) else 0) i := by
    intro c i; simp only; split_ifs <;> norm_num
  have hconv := hq (U q₀ 1)
  have hA : ea ∈ {q ∈ {q : Fin n → ℝ | ∀ i, 0 ≤ q i} | U q₀ 1 ≤ U q₀ (cesIndex ρ q)} :=
    ⟨hnn a, by rw [hsingle a]⟩
  have hB : eb ∈ {q ∈ {q : Fin n → ℝ | ∀ i, 0 ≤ q i} | U q₀ 1 ≤ U q₀ (cesIndex ρ q)} :=
    ⟨hnn b, by rw [hsingle b]⟩
  have := (hconv hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).2
  simp only at this
  rw [hmid] at this
  exact absurd ((hU q₀).le_iff_le.1 this) (not_le.2 hlt)

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The choice of quality: Spence's distortion

Tirole, §2.2.1, pp. 100-102.

A monopolist chooses an output `q` and a quality `s`; `P(q, s)` is the inverse demand and
`C(q, s)` the cost. The planner maximises `W(q, s) = ∫₀^q P(x, s) dx − C(q, s)`, the monopolist
`Πᵐ(q, s) = qP(q, s) − C(q, s)`.

* `eq_2_1`, `eq_2_2`: the planner's first-order conditions `P = C_q` and `∫₀^q P_s = C_s`
  (the second by differentiation under the integral sign, `hasDerivAt_grossSurplus_quality`).
* `eq_2_3`, `eq_2_4`: the monopolist's `P + qP_q = C_q` and `qP_s = C_s`.
* `claim_2_2_1_a`, `claim_2_2_1_b`: Spence's proposition: for a given output the monopolist
  undersupplies quality (every planner's optimum at that output is strictly higher) when the
  average marginal valuation of quality `(∫₀^q P_s)/q` exceeds the marginal consumer's `P_s(q, s)`,
  and oversupplies it when it is lower. The book's "undersupplies quality relative to the
  optimum" is made precise for a planner's welfare concave in quality (docs/corrections.md).
* `claim_2_2_1_c`: services that are perfect substitutes for price reductions,
  `P = D⁻¹(q) + s`, `C = sq`: (2.4) holds identically and there is no bias.
-/

namespace TIO.ProductSelection

open MeasureTheory

/-- Social welfare `W(q, s) = ∫₀^q P(x, s) dx − C(q, s)` (Tirole, §2.2.1, p. 100). -/
noncomputable def planWelfare (P C : ℝ → ℝ → ℝ) (q s : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..q, P x s) - C q s

/-- The monopolist's profit `Πᵐ(q, s) = qP(q, s) − C(q, s)` (Tirole, §2.2.1, p. 101). -/
def monoProfit (P C : ℝ → ℝ → ℝ) (q s : ℝ) : ℝ := q * P q s - C q s

/-- **Equation (2.1)** (Tirole, p. 100): at an optimum of the planner in output, `P(q, s) = C_q`. -/
theorem eq_2_1 {P C : ℝ → ℝ → ℝ} {q s Cq : ℝ} (hP : Continuous (fun x => P x s))
    (hC : HasDerivAt (fun q' => C q' s) Cq q)
    (hmax : IsLocalMax (fun q' => planWelfare P C q' s) q) : P q s = Cq := by
  have hd : HasDerivAt (fun q' => planWelfare P C q' s) (P q s - Cq) q :=
    (hP.integral_hasStrictDerivAt 0 q).hasDerivAt.sub hC
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- Differentiation of the gross surplus `∫₀^q P(x, s) dx` in quality under the integral sign,
when `P` and `P_s` are continuous in `x` and `P_s` is bounded on `[0, q]` near `s`. -/
theorem hasDerivAt_grossSurplus_quality {P Ps : ℝ → ℝ → ℝ} {q s B : ℝ}
    (hP : ∀ s', Continuous (fun x => P x s')) (hPs : ∀ s', Continuous (fun x => Ps x s'))
    (hd : ∀ x s', HasDerivAt (fun s'' => P x s'') (Ps x s') s')
    (hB : ∀ x ∈ Set.uIcc 0 q, ∀ s' ∈ Metric.ball s 1, |Ps x s'| ≤ B) :
    HasDerivAt (fun s' => ∫ x in (0 : ℝ)..q, P x s') (∫ x in (0 : ℝ)..q, Ps x s) s := by
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := q) (F := fun s' x => P x s') (F' := fun s' x => Ps x s')
    (x₀ := s) (bound := fun _ => B) (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun s' => (hP s').aestronglyMeasurable)
    ((hP s).intervalIntegrable 0 q) (hPs s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s' hs' => by
      simpa using hB x (Set.uIoc_subset_uIcc hx) s' hs')
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ s' _ => hd x s')
  exact this.2

/-- **Equation (2.2)** (Tirole, p. 100): at an optimum of the planner in quality,
`∫₀^q P_s(x, s) dx = C_s(q, s)`. -/
theorem eq_2_2 {P Ps C : ℝ → ℝ → ℝ} {q s B Cs : ℝ}
    (hP : ∀ s', Continuous (fun x => P x s')) (hPs : ∀ s', Continuous (fun x => Ps x s'))
    (hd : ∀ x s', HasDerivAt (fun s'' => P x s'') (Ps x s') s')
    (hB : ∀ x ∈ Set.uIcc 0 q, ∀ s' ∈ Metric.ball s 1, |Ps x s'| ≤ B)
    (hC : HasDerivAt (fun s' => C q s') Cs s)
    (hmax : IsLocalMax (fun s' => planWelfare P C q s') s) :
    (∫ x in (0 : ℝ)..q, Ps x s) = Cs := by
  have hd' : HasDerivAt (fun s' => planWelfare P C q s') ((∫ x in (0 : ℝ)..q, Ps x s) - Cs) s :=
    (hasDerivAt_grossSurplus_quality hP hPs hd hB).sub hC
  have := hmax.hasDerivAt_eq_zero hd'
  linarith

/-- **Equation (2.3)** (Tirole, p. 101): marginal revenue equals marginal cost,
`P(q, s) + qP_q(q, s) = C_q(q, s)`. -/
theorem eq_2_3 {P C : ℝ → ℝ → ℝ} {q s Pq Cq : ℝ} (hPq : HasDerivAt (fun q' => P q' s) Pq q)
    (hC : HasDerivAt (fun q' => C q' s) Cq q)
    (hmax : IsLocalMax (fun q' => monoProfit P C q' s) q) : P q s + q * Pq = Cq := by
  have hd : HasDerivAt (fun q' => monoProfit P C q' s) (1 * P q s + q * Pq - Cq) q :=
    ((hasDerivAt_id q).mul hPq).sub hC
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- **Equation (2.4)** (Tirole, p. 101): the monopolist's quality at a given output,
`qP_s(q, s) = C_s(q, s)`. -/
theorem eq_2_4 {P C : ℝ → ℝ → ℝ} {q s Ps Cs : ℝ} (hPs : HasDerivAt (fun s' => P q s') Ps s)
    (hC : HasDerivAt (fun s' => C q s') Cs s)
    (hmax : IsLocalMax (fun s' => monoProfit P C q s') s) : q * Ps = Cs := by
  have hd : HasDerivAt (fun s' => monoProfit P C q s') (q * Ps - Cs) s :=
    (hPs.const_mul q).sub hC
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- A concave function with a positive derivative at an interior point `a` is maximised (over a
convex set) only to the right of `a`. -/
theorem concave_max_gt_of_deriv_pos {f : ℝ → ℝ} {S : Set ℝ} {a f' sstar : ℝ}
    (hf : ConcaveOn ℝ S f) (ha : S ∈ nhds a) (hd : HasDerivAt f f' a) (hpos : 0 < f')
    (hs : sstar ∈ S) (hmax : ∀ s ∈ S, f s ≤ f sstar) : a < sstar := by
  rcases lt_trichotomy sstar a with h | h | h
  · have hsl := hf.le_slope_of_hasDerivAt hs (mem_of_mem_nhds ha) h hd
    rw [slope_def_field] at hsl
    have hfa := hmax a (mem_of_mem_nhds ha)
    have : 0 < (f a - f sstar) / (a - sstar) := lt_of_lt_of_le hpos hsl
    have : 0 < f a - f sstar := by
      rwa [div_pos_iff_of_pos_right (sub_pos.2 h)] at this
    linarith
  · subst h
    have hloc : IsLocalMax f sstar := Filter.mem_of_superset ha fun y hy => hmax y hy
    linarith [hloc.hasDerivAt_eq_zero hd]
  · exact h

/-- A concave function with a negative derivative at an interior point `a` is maximised only to
the left of `a`. -/
theorem concave_max_lt_of_deriv_neg {f : ℝ → ℝ} {S : Set ℝ} {a f' sstar : ℝ}
    (hf : ConcaveOn ℝ S f) (ha : S ∈ nhds a) (hd : HasDerivAt f f' a) (hneg : f' < 0)
    (hs : sstar ∈ S) (hmax : ∀ s ∈ S, f s ≤ f sstar) : sstar < a := by
  rcases lt_trichotomy sstar a with h | h | h
  · exact h
  · subst h
    have hloc : IsLocalMax f sstar := Filter.mem_of_superset ha fun y hy => hmax y hy
    linarith [hloc.hasDerivAt_eq_zero hd]
  · have hsl := hf.slope_le_of_hasDerivAt (mem_of_mem_nhds ha) hs h hd
    rw [slope_def_field] at hsl
    have hfa := hmax a (mem_of_mem_nhds ha)
    have : (f sstar - f a) / (sstar - a) < 0 := lt_of_le_of_lt hsl hneg
    have : f sstar - f a < 0 := by
      rwa [div_neg_iff, or_iff_right (fun h' => absurd h'.2 (not_lt.2 (sub_pos.2 h).le)),
        and_iff_left (sub_pos.2 h)] at this
    linarith

/-- **Claim** (Tirole, §2.2.1, p. 101): Spence's proposition, undersupply. At a given output
`q > 0`, let `sᵐ` be the monopolist's quality, satisfying (2.4) `qP_s(q, sᵐ) = C_s(q, sᵐ)`. If
the average marginal valuation of quality exceeds the marginal one,
`(∫₀^q P_s(x, sᵐ) dx)/q > P_s(q, sᵐ)`, and the planner's welfare is concave in quality, then
every quality the planner would choose at that output is strictly higher than `sᵐ`. -/
theorem claim_2_2_1_a {P C : ℝ → ℝ → ℝ} {S : Set ℝ} {q sm G Psq Cs sstar : ℝ} (hq : 0 < q)
    (hconc : ConcaveOn ℝ S (fun s => planWelfare P C q s)) (hS : S ∈ nhds sm)
    (hW : HasDerivAt (fun s => planWelfare P C q s) (G - Cs) sm)
    (h24 : q * Psq = Cs) (hbias : Psq < G / q)
    (hs : sstar ∈ S) (hmax : ∀ s ∈ S, planWelfare P C q s ≤ planWelfare P C q sstar) :
    sm < sstar := by
  apply concave_max_gt_of_deriv_pos hconc hS hW _ hs hmax
  rw [lt_div_iff₀ hq] at hbias
  linarith

/-- **Claim** (Tirole, §2.2.1, p. 101): "and conversely". If the average marginal valuation of
quality is lower than the marginal consumer's, the monopolist oversupplies quality at the given
output: every planner's quality at that output is strictly lower. -/
theorem claim_2_2_1_b {P C : ℝ → ℝ → ℝ} {S : Set ℝ} {q sm G Psq Cs sstar : ℝ} (hq : 0 < q)
    (hconc : ConcaveOn ℝ S (fun s => planWelfare P C q s)) (hS : S ∈ nhds sm)
    (hW : HasDerivAt (fun s => planWelfare P C q s) (G - Cs) sm)
    (h24 : q * Psq = Cs) (hbias : G / q < Psq)
    (hs : sstar ∈ S) (hmax : ∀ s ∈ S, planWelfare P C q s ≤ planWelfare P C q sstar) :
    sstar < sm := by
  apply concave_max_lt_of_deriv_neg hconc hS hW _ hs hmax
  rw [div_lt_iff₀ hq] at hbias
  linarith

/-- **Claim** (Tirole, §2.2.1, p. 101). Services that are perfect substitutes for price
reductions: with `P(q, s) = D⁻¹(q) + s` and `C(q, s) = sq`, equation (2.4) holds at every
`(q, s)` (`P_s = 1`, `C_s = q`), and the average and marginal valuations of quality coincide. -/
theorem claim_2_2_1_c (Dinv : ℝ → ℝ) (q s : ℝ) (hq : 0 < q) :
    HasDerivAt (fun s' => Dinv q + s') 1 s ∧ HasDerivAt (fun s' => s' * q) q s ∧ q * 1 = q ∧
      (∫ _ in (0 : ℝ)..q, (1 : ℝ)) / q = 1 := by
  refine ⟨?_, ?_, mul_one q, ?_⟩
  · simpa using (hasDerivAt_id s).const_add (Dinv q)
  · simpa using (hasDerivAt_id s).mul_const q
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, div_self hq.ne']

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Applications of the quality distortion

Tirole, §2.2.1.1, pp. 102-104, with Exercises 2.1 and 2.2.

* Swan's optimal-durability theorem: with `P(q, s) = sP̃(qs)` and `C(q, s) = c(s)q`, welfare and
  profit depend on `q̃ = qs` and on the unit cost of durability `c(s)/s` only
  (`claim_2_2_1_1_a`, `claim_2_2_1_1_c`); both the planner and the monopolist minimise `c(s)/s`
  (`claim_2_2_1_1_b`, `claim_2_2_1_1_d`, `swan_invariance`); `footnote_2_6` is the
  representative consumer `sU'(qs) = p`.
* The Dorfman–Steiner condition `s/pq = ε_s/ε_p` (`claim_2_2_1_1_e` to `claim_2_2_1_1_g`) and
  Exercise 2.1 (Cobb–Douglas demand: the advertising/sales ratio is `β/α`, whatever the cost).
  `footnote_2_8_a`, `footnote_2_8_b`: Butters' `(1 − 1/N)^s ≃ e^{-s/N}`.
* "Underprovision" in the vertical model (`claim_2_2_1_1_h`) and Exercise 2.2 (uniform tastes,
  `C = (cs²/2)q`): the average valuation exceeds the marginal one (i), yet the monopoly
  `(1/3, 2/3c)` and the planner `(2/3, 2/3c)` choose the same quality (ii), both as unique global
  optima. `claim_2_2_1_a_instance` is a concrete instance of Spence's proposition.
* "Overprovision" with utility `θ + (α − θ)s − p` (`claim_2_2_1_1_i`).
-/

namespace TIO.ProductSelection

open MeasureTheory Real

/-! ### Swan's optimal-durability theorem -/

/-- **Claim** (Tirole, §2.2.1.1, p. 102). With `P(q, s) = sP̃(qs)` and `C(q, s) = c(s)q`, social
welfare is `W(q, s) = ∫₀^{qs} P̃ − (c(s)/s) qs`: it depends on the total services `q̃ = qs` and on
the unit cost of durability `c(s)/s`. -/
theorem claim_2_2_1_1_a {Pt c : ℝ → ℝ} {q s : ℝ} (hs : 0 < s) :
    planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s =
      (∫ z in (0 : ℝ)..q * s, Pt z) - c s / s * (q * s) := by
  unfold planWelfare
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right _ hs.ne',
    zero_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  beta_reduce
  field_simp

/-- **Claim** (Tirole, §2.2.1.1, p. 102). The planner minimises the unit cost of durability: if
`(q*, s*)` maximises `W` over `q ≥ 0`, `s > 0` with positive total services `q*s* > 0`, then
`c(s*)/s* ≤ c(s)/s` for every `s > 0`. -/
theorem claim_2_2_1_1_b {Pt c : ℝ → ℝ} {qstar sstar : ℝ} (hs : 0 < sstar)
    (hpos : 0 < qstar * sstar)
    (hmax : ∀ q s, 0 ≤ q → 0 < s →
      planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s ≤
        planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') qstar sstar) :
    ∀ s, 0 < s → c sstar / sstar ≤ c s / s := by
  intro s hs'
  have hq : 0 ≤ qstar * sstar / s := (div_pos hpos hs').le
  have h := hmax _ s hq hs'
  rw [claim_2_2_1_1_a hs', claim_2_2_1_1_a hs, div_mul_cancel₀ _ hs'.ne'] at h
  have := le_of_mul_le_mul_right (by linarith : c sstar / sstar * (qstar * sstar) ≤
    c s / s * (qstar * sstar)) hpos
  exact this

/-- **Claim** (Tirole, §2.2.1.1, p. 102). The monopolist's profit is
`Πᵐ = qP(q, s) − c(s)q = q̃(P̃(q̃) − c(s)/s)` with `q̃ = qs`. -/
theorem claim_2_2_1_1_c {Pt c : ℝ → ℝ} {q s : ℝ} (hs : 0 < s) :
    monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s =
      q * s * (Pt (q * s) - c s / s) := by
  unfold monoProfit
  field_simp

/-- **Claim** (Tirole, §2.2.1.1, p. 102). The monopolist also minimises the unit cost of
durability: monopoly power introduces no distortion in the choice of durability. -/
theorem claim_2_2_1_1_d {Pt c : ℝ → ℝ} {qstar sstar : ℝ} (hs : 0 < sstar)
    (hpos : 0 < qstar * sstar)
    (hmax : ∀ q s, 0 ≤ q → 0 < s →
      monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s ≤
        monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') qstar sstar) :
    ∀ s, 0 < s → c sstar / sstar ≤ c s / s := by
  intro s hs'
  have hq : 0 ≤ qstar * sstar / s := (div_pos hpos hs').le
  have h := hmax _ s hq hs'
  rw [claim_2_2_1_1_c hs', claim_2_2_1_1_c hs, div_mul_cancel₀ _ hs'.ne'] at h
  nlinarith

/-- **Swan's invariance theorem** (Tirole, §2.2.1.1, p. 102): with `q̃ = qs` and constant returns
to scale, the durability chosen by the planner and by the monopolist both minimise `c(s)/s`; the
choice of durability is independent of the market structure. -/
theorem swan_invariance {Pt c : ℝ → ℝ} {qw sw qm sm : ℝ} (hsw : 0 < sw) (hsm : 0 < sm)
    (hw : 0 < qw * sw) (hm : 0 < qm * sm)
    (hW : ∀ q s, 0 ≤ q → 0 < s →
      planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s ≤
        planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') qw sw)
    (hM : ∀ q s, 0 ≤ q → 0 < s →
      monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s ≤
        monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') qm sm) :
    c sw / sw = c sm / sm :=
  le_antisymm (claim_2_2_1_1_b hsw hw hW sm hsm) (claim_2_2_1_1_d hsm hm hM sw hsw)

/-- **Footnote 6** (Tirole, p. 102). A representative consumer with gross surplus `U(qs)` who
maximises `U(qs) − pq` consumes where `sU'(qs) = p`. -/
theorem footnote_2_6 {U U' : ℝ → ℝ} {q s p : ℝ} (hU : HasDerivAt U (U' (q * s)) (q * s))
    (hmax : IsLocalMax (fun q' => U (q' * s) - p * q') q) : s * U' (q * s) = p := by
  have hd : HasDerivAt (fun q' => U (q' * s) - p * q') (U' (q * s) * s - p * 1) q := by
    have h1 : HasDerivAt (fun q' => q' * s) s q := by simpa using (hasDerivAt_id q).mul_const s
    exact (hU.comp q h1).sub ((hasDerivAt_id q).const_mul p)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-! ### The Dorfman–Steiner condition -/

/-- The profit with advertising `Πᵐ(p, s) = pD(p, s) − C(D(p, s)) − s` (Tirole, p. 103). -/
def adProfit (D : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (p s : ℝ) : ℝ := p * D p s - C (D p s) - s

/-- **Claim** (Tirole, §2.2.1.1, p. 103). In quantities, the advertising conditions are (2.3) and
(2.4) with `C(q, s) = C(q) + s`: `P + qP_q = C_q` and `qP_s = 1`. -/
theorem claim_2_2_1_1_e {P : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {q s Pq Ps Cq : ℝ}
    (hPq : HasDerivAt (fun q' => P q' s) Pq q) (hPs : HasDerivAt (fun s' => P q s') Ps s)
    (hC : HasDerivAt C Cq q)
    (hmax : IsLocalMax (fun z : ℝ × ℝ => monoProfit P (fun q' s' => C q' + s') z.1 z.2) (q, s)) :
    P q s + q * Pq = Cq ∧ q * Ps = 1 := by
  constructor
  · have hd : HasDerivAt (fun q' => C q' + s) Cq q := hC.add_const s
    apply eq_2_3 (C := fun q' s' => C q' + s') hPq hd
    have hc : Continuous (fun q' : ℝ => (q', s)) := by fun_prop
    exact hmax.comp_continuous (g := fun q' : ℝ => (q', s)) (b := q) hc.continuousAt
  · have hd : HasDerivAt (fun s' => C q + s') 1 s := by
      simpa using (hasDerivAt_id s).const_add (C q)
    have := eq_2_4 (C := fun q' s' => C q' + s') hPs hd (by
      have hc : Continuous (fun s' : ℝ => (q, s')) := by fun_prop
      exact hmax.comp_continuous hc.continuousAt)
    linarith

/-- **Claim** (Tirole, §2.2.1.1, p. 103). The first-order conditions in price and advertising:
`D + pD_p = C'(D)D_p` and `pD_s − C'(D)D_s = 1`. -/
theorem claim_2_2_1_1_f {D : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {p s Dp Ds C' : ℝ}
    (hDp : HasDerivAt (fun p' => D p' s) Dp p) (hDs : HasDerivAt (fun s' => D p s') Ds s)
    (hC : HasDerivAt C C' (D p s))
    (hmax : IsLocalMax (fun z : ℝ × ℝ => adProfit D C z.1 z.2) (p, s)) :
    D p s + p * Dp = C' * Dp ∧ p * Ds - C' * Ds = 1 := by
  have h1 : IsLocalMax (fun p' => adProfit D C p' s) p := by
    have hc : Continuous (fun p' : ℝ => (p', s)) := by fun_prop
    exact hmax.comp_continuous (g := fun p' : ℝ => (p', s)) (b := p) hc.continuousAt
  have h2 : IsLocalMax (fun s' => adProfit D C p s') s := by
    have hc : Continuous (fun s' : ℝ => (p, s')) := by fun_prop
    exact hmax.comp_continuous hc.continuousAt
  have d1 : HasDerivAt (fun p' => adProfit D C p' s) (1 * D p s + p * Dp - C' * Dp - 0) p :=
    (((hasDerivAt_id p).mul hDp).sub (hC.comp p hDp)).sub (hasDerivAt_const p s)
  have d2 : HasDerivAt (fun s' => adProfit D C p s') (p * Ds - C' * Ds - 1) s :=
    ((hDs.const_mul p).sub (hC.comp s hDs)).sub (hasDerivAt_id s)
  have e1 := h1.hasDerivAt_eq_zero d1
  have e2 := h2.hasDerivAt_eq_zero d2
  constructor <;> linarith

/-- The price elasticity `ε_p = −(∂D/∂p)(p/q)` (Tirole, p. 103). -/
noncomputable def elastP (Dp p q : ℝ) : ℝ := -Dp * p / q

/-- The advertising elasticity `ε_s = (∂D/∂s)(s/q)` (Tirole, p. 103). -/
noncomputable def elastS (Ds s q : ℝ) : ℝ := Ds * s / q

/-- **The Dorfman–Steiner condition** (Tirole, §2.2.1.1, p. 103): rearranging the two
first-order conditions, the optimal advertising/sales ratio equals the ratio of the elasticities
of demand with respect to advertising and to price, `s/pq = ε_s/ε_p`. -/
theorem claim_2_2_1_1_g {q p s Dp Ds C' : ℝ} (hq : 0 < q) (hp : 0 < p) (hDp : Dp ≠ 0)
    (h1 : q + p * Dp = C' * Dp) (h2 : p * Ds - C' * Ds = 1) :
    s / (p * q) = elastS Ds s q / elastP Dp p q := by
  unfold elastS elastP
  have hm : (p - C') * Dp = -q := by linarith
  have hD : Ds = -Dp / q := by
    have : (p - C') * Ds = 1 := by linarith
    have hpc : p - C' = -q / Dp := by field_simp; linarith
    rw [hpc] at this
    field_simp at this ⊢
    linarith
  rw [hD]
  field_simp

/-- **Dorfman–Steiner** (alias of `claim_2_2_1_1_g`). -/
theorem dorfman_steiner {q p s Dp Ds C' : ℝ} (hq : 0 < q) (hp : 0 < p) (hDp : Dp ≠ 0)
    (h1 : q + p * Dp = C' * Dp) (h2 : p * Ds - C' * Ds = 1) :
    s / (p * q) = elastS Ds s q / elastP Dp p q :=
  claim_2_2_1_1_g hq hp hDp h1 h2

/-- **Exercise 2.1** (Tirole, p. 103; Answers, p. 126). With Cobb–Douglas demand
`q = p^{-α} s^β`, `α, β > 0`, the elasticities are `ε_s = β` and `ε_p = α`; at any optimum of
`pD(p, s) − C(D(p, s)) − s`, for any differentiable cost `C`, the advertising/sales ratio is the
constant `β/α`: it is independent of the cost structure. -/
theorem exercise_2_1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {C : ℝ → ℝ} {p s C' : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hC : HasDerivAt C C' (p ^ (-α) * s ^ β))
    (hmax : IsLocalMax (fun z : ℝ × ℝ => adProfit (fun p s => p ^ (-α) * s ^ β) C z.1 z.2)
      (p, s)) :
    elastS (p ^ (-α) * β * s ^ (β - 1)) s (p ^ (-α) * s ^ β) = β ∧
      elastP (-α * p ^ (-α - 1) * s ^ β) p (p ^ (-α) * s ^ β) = α ∧
      s / (p * (p ^ (-α) * s ^ β)) = β / α := by
  have hpa : 0 < p ^ (-α) := rpow_pos_of_pos hp _
  have hsb : 0 < s ^ β := rpow_pos_of_pos hs _
  have es : elastS (p ^ (-α) * β * s ^ (β - 1)) s (p ^ (-α) * s ^ β) = β := by
    unfold elastS
    rw [rpow_sub_one hs.ne']
    field_simp
  have ep : elastP (-α * p ^ (-α - 1) * s ^ β) p (p ^ (-α) * s ^ β) = α := by
    unfold elastP
    rw [rpow_sub_one hp.ne']
    field_simp
  refine ⟨es, ep, ?_⟩
  have hDp : HasDerivAt (fun p' => p' ^ (-α) * s ^ β) (-α * p ^ (-α - 1) * s ^ β) p := by
    have := (hasDerivAt_rpow_const (p := -α) (Or.inl hp.ne')).mul_const (s ^ β)
    simpa using this
  have hDs : HasDerivAt (fun s' => p ^ (-α) * s' ^ β) (p ^ (-α) * (β * s ^ (β - 1))) s :=
    (hasDerivAt_rpow_const (p := β) (Or.inl hs.ne')).const_mul _
  obtain ⟨h1, h2⟩ := claim_2_2_1_1_f (D := fun p s => p ^ (-α) * s ^ β) hDp hDs hC hmax
  have h2' : p * (p ^ (-α) * β * s ^ (β - 1)) - C' * (p ^ (-α) * β * s ^ (β - 1)) = 1 := by
    rw [show p ^ (-α) * β * s ^ (β - 1) = p ^ (-α) * (β * s ^ (β - 1)) by ring]; exact h2
  have hne : -α * p ^ (-α - 1) * s ^ β ≠ 0 := by
    have : 0 < p ^ (-α - 1) := rpow_pos_of_pos hp _
    have : 0 < α * p ^ (-α - 1) * s ^ β := by positivity
    intro h; linarith
  rw [claim_2_2_1_1_g (by positivity) hp hne h1 h2', ep, es]

/-- **Footnote 8** (Tirole, p. 103), the inequality: the probability `(1 − 1/N)^s` that a
consumer gets none of `s` ads is at most `e^{-s/N}`. -/
theorem footnote_2_8_a {N : ℝ} (hN : 1 ≤ N) (s : ℕ) : (1 - 1 / N) ^ s ≤ exp (-(s / N)) := by
  have h0 : 0 ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hN
  have h1 : 1 - 1 / N ≤ exp (-(1 / N)) := by
    have := add_one_le_exp (-(1 / N)); linarith
  calc (1 - 1 / N) ^ s ≤ exp (-(1 / N)) ^ s := pow_le_pow_left₀ h0 h1 s
    _ = exp (-(s / N)) := by rw [← exp_nat_mul]; ring_nf

/-- **Footnote 8** (Tirole, p. 103), the approximation: with `k` ads per consumer (`s = kN`),
`(1 − 1/N)^{kN} → e^{-k}` as the number of consumers `N` grows. -/
theorem footnote_2_8_b (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) ^ (k * N)) Filter.atTop
      (nhds (exp (-(k : ℝ)))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).pow k
  rw [← exp_nat_mul, mul_neg_one] at h
  refine h.congr fun N => ?_
  rw [← pow_mul, mul_comm N k]
  ring_nf

/-! ### Underprovision and overprovision of quality at a given output -/

/-- The average of a strictly increasing function over `[0, q]` is below its value at `q`. -/
theorem avg_lt_of_strictMonoOn {g : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hg : StrictMonoOn g (Set.Icc 0 q)) : (∫ x in (0 : ℝ)..q, g x) / q < g q := by
  have hint : IntervalIntegrable g volume 0 q := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hq.le]; exact hg.monotoneOn
  have hpos : 0 < ∫ x in (0 : ℝ)..q, (g q - g x) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_const.sub hint) _ hq
    intro x hx
    exact sub_pos.2 (hg ⟨hx.1.le, hx.2.le⟩ ⟨hq.le, le_rfl⟩ hx.2)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hpos
  rw [div_lt_iff₀ hq]
  linarith

/-- The average of a strictly decreasing function over `[0, q]` exceeds its value at `q`. -/
theorem lt_avg_of_strictAntiOn {g : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hg : StrictAntiOn g (Set.Icc 0 q)) : g q < (∫ x in (0 : ℝ)..q, g x) / q := by
  have h := avg_lt_of_strictMonoOn hq (g := fun x => -g x) (fun a ha b hb hab => by
    simp only; linarith [hg ha hb hab])
  rw [intervalIntegral.integral_neg, neg_div] at h
  linarith

/-- **Claim** (Tirole, §2.2.1.1, p. 103): "an example of underprovision". In the vertical model
with `N = 1`, the demand `q = 1 − F(p/s)` gives `P(q, s) = sF⁻¹(1 − q)`; with `F⁻¹` strictly
increasing, the average marginal valuation `(1/q)∫₀^q F⁻¹(1 − x) dx` strictly exceeds the marginal
consumer's `P_s(q, s) = F⁻¹(1 − q)`, so (`claim_2_2_1_a`) the monopolist undersupplies quality at a
given output. -/
theorem claim_2_2_1_1_h {F Finv : ℝ → ℝ} {q s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 < s)
    (hinv : ∀ y ∈ Set.Icc (0 : ℝ) 1, F (Finv y) = y) (hmono : StrictMonoOn Finv (Set.Icc 0 1)) :
    q = 1 - F (s * Finv (1 - q) / s) ∧
      HasDerivAt (fun s' => s' * Finv (1 - q)) (Finv (1 - q)) s ∧
      Finv (1 - q) < (∫ x in (0 : ℝ)..q, Finv (1 - x)) / q := by
  refine ⟨?_, by simpa using (hasDerivAt_id s).mul_const (Finv (1 - q)), ?_⟩
  · rw [mul_div_cancel_left₀ _ hs.ne', hinv _ ⟨by linarith, by linarith⟩]; ring
  · apply lt_avg_of_strictAntiOn hq
    intro a ha b hb hab
    exact hmono ⟨by linarith [hb.2], by linarith [ha.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
      (by linarith)

/-- Profit in Exercise 2.2: `P(q, s) = s(1 − q)`, `C(q, s) = (cs²/2)q`. -/
noncomputable def ex22Profit (c q s : ℝ) : ℝ :=
  monoProfit (fun x s' => s' * (1 - x)) (fun q' s' => c * s' ^ 2 / 2 * q') q s

/-- Welfare in Exercise 2.2. -/
noncomputable def ex22Welfare (c q s : ℝ) : ℝ :=
  planWelfare (fun x s' => s' * (1 - x)) (fun q' s' => c * s' ^ 2 / 2 * q') q s

theorem ex22Welfare_eq (c q s : ℝ) :
    ex22Welfare c q s = s * (q - q ^ 2 / 2) - c * s ^ 2 / 2 * q := by
  unfold ex22Welfare planWelfare
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul, sub_zero, mul_one]
  ring

/-- **Exercise 2.2 (i)** (Tirole, p. 104; Answers, p. 126). With `θ` uniform on `[0, 1]`,
`P(q, s) = s(1 − q)` and, at any output `q ∈ (0, 1]`,
`(1/q)∫₀^q P_s(x, s) dx = 1 − q/2 > P_s(q, s) = 1 − q`. -/
theorem exercise_2_2_i {q : ℝ} (hq : 0 < q) :
    (∫ x in (0 : ℝ)..q, (1 - x)) / q = 1 - q / 2 ∧ 1 - q < 1 - q / 2 := by
  refine ⟨?_, by linarith⟩
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  field_simp
  ring

/-- **Exercise 2.2 (ii)**, monopoly (Tirole, p. 104; Answers, p. 126). For `c > 0`, the unique
maximiser of `Πᵐ(q, s) = qs(1 − q) − (cs²/2)q` over `q ∈ [0, 1]`, `s ∈ ℝ` is `q = 1/3`,
`s = 2/(3c)` (output independent of `c`). -/
theorem exercise_2_2_ii_monopoly {c : ℝ} (hc : 0 < c) :
    (∀ q s, 0 ≤ q → q ≤ 1 → ex22Profit c q s ≤ ex22Profit c (1 / 3) (2 / (3 * c))) ∧
      ∀ q s, 0 ≤ q → q ≤ 1 → ex22Profit c q s = ex22Profit c (1 / 3) (2 / (3 * c)) →
        q = 1 / 3 ∧ s = 2 / (3 * c) := by
  have key : ∀ q s, ex22Profit c (1 / 3) (2 / (3 * c)) - ex22Profit c q s =
      (q * (c * s - (1 - q)) ^ 2 + (q - 1 / 3) ^ 2 * (4 / 3 - q)) / (2 * c) := by
    intro q s
    unfold ex22Profit monoProfit
    field_simp
    ring
  refine ⟨fun q s h0 h1 => ?_, fun q s h0 h1 heq => ?_⟩
  · have := key q s
    have : 0 ≤ (q * (c * s - (1 - q)) ^ 2 + (q - 1 / 3) ^ 2 * (4 / 3 - q)) / (2 * c) := by
      apply div_nonneg _ (by positivity)
      have : 0 ≤ (q - 1 / 3) ^ 2 * (4 / 3 - q) := mul_nonneg (sq_nonneg _) (by linarith)
      have : 0 ≤ q * (c * s - (1 - q)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      linarith
    linarith
  · have h := key q s
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · have ha : 0 ≤ q * (c * s - (1 - q)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      have hb : 0 ≤ (q - 1 / 3) ^ 2 * (4 / 3 - q) := mul_nonneg (sq_nonneg _) (by linarith)
      have hb0 : (q - 1 / 3) ^ 2 * (4 / 3 - q) = 0 := by linarith
      have hq3 : q = 1 / 3 := by
        rcases mul_eq_zero.1 hb0 with h' | h'
        · nlinarith [sq_nonneg (q - 1 / 3)]
        · linarith
      subst hq3
      have : (c * s - (1 - 1 / 3)) ^ 2 = 0 := by nlinarith
      have : c * s = 2 / 3 := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
      refine ⟨rfl, ?_⟩
      field_simp
      linarith
    · linarith

/-- **Exercise 2.2 (ii)**, the planner (Tirole, p. 104; Answers, p. 126). The unique maximiser
of `W(q, s) = ∫₀^q s(1 − x) dx − (cs²/2)q` over `q ∈ [0, 1]`, `s ∈ ℝ` is `q = 2/3`, `s = 2/(3c)`:
taking the difference in output into account, the monopoly and the planner choose the same
quality. -/
theorem exercise_2_2_ii_planner {c : ℝ} (hc : 0 < c) :
    (∀ q s, 0 ≤ q → q ≤ 1 → ex22Welfare c q s ≤ ex22Welfare c (2 / 3) (2 / (3 * c))) ∧
      ∀ q s, 0 ≤ q → q ≤ 1 → ex22Welfare c q s = ex22Welfare c (2 / 3) (2 / (3 * c)) →
        q = 2 / 3 ∧ s = 2 / (3 * c) := by
  have key : ∀ q s, ex22Welfare c (2 / 3) (2 / (3 * c)) - ex22Welfare c q s =
      (q * (c * s - (1 - q / 2)) ^ 2 + (q - 2 / 3) ^ 2 * (8 / 3 - q) / 4) / (2 * c) := by
    intro q s
    rw [ex22Welfare_eq, ex22Welfare_eq]
    field_simp
    ring
  refine ⟨fun q s h0 h1 => ?_, fun q s h0 h1 heq => ?_⟩
  · have := key q s
    have : 0 ≤ (q * (c * s - (1 - q / 2)) ^ 2 + (q - 2 / 3) ^ 2 * (8 / 3 - q) / 4) / (2 * c) := by
      apply div_nonneg _ (by positivity)
      have : 0 ≤ (q - 2 / 3) ^ 2 * (8 / 3 - q) := mul_nonneg (sq_nonneg _) (by linarith)
      have : 0 ≤ q * (c * s - (1 - q / 2)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      linarith
    linarith
  · have h := key q s
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · have ha : 0 ≤ q * (c * s - (1 - q / 2)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      have hb : 0 ≤ (q - 2 / 3) ^ 2 * (8 / 3 - q) := mul_nonneg (sq_nonneg _) (by linarith)
      have hb0 : (q - 2 / 3) ^ 2 * (8 / 3 - q) = 0 := by linarith
      have hq3 : q = 2 / 3 := by
        rcases mul_eq_zero.1 hb0 with h' | h'
        · nlinarith [sq_nonneg (q - 2 / 3)]
        · linarith
      subst hq3
      have : (c * s - (1 - 2 / 3 / 2)) ^ 2 = 0 := by nlinarith
      have : c * s = 2 / 3 := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
      refine ⟨rfl, ?_⟩
      field_simp
      linarith
    · linarith

/-- A quadratic `k + as − bs²` with `b ≥ 0` is concave. -/
theorem concaveOn_quadratic {k a b : ℝ} (hb : 0 ≤ b) :
    ConcaveOn ℝ Set.univ (fun s => k + a * s - b * s ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  have hv' : v = 1 - u := by linarith
  subst hv'
  nlinarith [mul_nonneg (mul_nonneg hu hv) (mul_nonneg hb (sq_nonneg (x - y)))]

/-- **Claim** (Tirole, §2.2.1, p. 101), a concrete instance of `claim_2_2_1_a` (Exercise 2.2 with
`c = 1` at the monopoly output `q = 1/3`): the monopolist's quality `sᵐ = 2/3` satisfies (2.4),
the average valuation `5/6` exceeds the marginal `2/3`, and the planner's quality at that output,
`5/6`, is strictly higher. -/
theorem claim_2_2_1_a_instance :
    ConcaveOn ℝ Set.univ (fun s => ex22Welfare 1 (1 / 3) s) ∧
      HasDerivAt (fun s => ex22Welfare 1 (1 / 3) s) (5 / 18 - 2 / 9) (2 / 3) ∧
      (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 ∧ (1 - 1 / 3 : ℝ) < 5 / 18 / (1 / 3) ∧
      (∀ s, ex22Welfare 1 (1 / 3) s ≤ ex22Welfare 1 (1 / 3) (5 / 6)) ∧
      (2 / 3 : ℝ) < 5 / 6 := by
  have hW : (fun s => ex22Welfare 1 (1 / 3) s) =
      fun s => 0 + (5 / 18) * s - (1 / 6) * s ^ 2 := by
    funext s; rw [ex22Welfare_eq]; ring
  refine ⟨?_, ?_, by norm_num, by norm_num, fun s => ?_, by norm_num⟩
  · rw [hW]; exact concaveOn_quadratic (by norm_num)
  · rw [hW]
    have := (((hasDerivAt_id (2 / 3 : ℝ)).const_mul (5 / 18)).const_add 0).sub
      (((hasDerivAt_pow 2 (2 / 3 : ℝ))).const_mul (1 / 6))
    convert this using 1
    · funext s; simp
    · norm_num
  · rw [ex22Welfare_eq, ex22Welfare_eq]
    nlinarith [sq_nonneg (s - 5 / 6)]

/-- **Claim** (Tirole, §2.2.1.1, p. 104): "an example of overprovision". A consumer of type `θ`
gets `θ + (α − θ)s − p`, `s < 1`: willingness to pay `αs + θ(1 − s)` increases in `θ`, so the
`x`-th highest consumer has `θ = F⁻¹(1 − x)` and `P(x, s) = αs + F⁻¹(1 − x)(1 − s)`. The
valuation of services `P_s(x, s) = α − F⁻¹(1 − x)` increases in `x`, so the marginal consumer
values services more than the average buyer: there is overprovision at a given output
(`claim_2_2_1_b`). -/
theorem claim_2_2_1_1_i {Finv : ℝ → ℝ} {α q s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hmono : StrictMonoOn Finv (Set.Icc 0 1)) :
    HasDerivAt (fun s' => α * s' + Finv (1 - q) * (1 - s')) (α - Finv (1 - q)) s ∧
      (∫ x in (0 : ℝ)..q, (α - Finv (1 - x))) / q < α - Finv (1 - q) := by
  refine ⟨?_, ?_⟩
  · have h : HasDerivAt (fun s' => α * s' + Finv (1 - q) * (1 - s'))
        (α * 1 + Finv (1 - q) * (0 - 1)) s :=
      ((hasDerivAt_id' s).const_mul α).add
        (((hasDerivAt_const s 1).sub (hasDerivAt_id' s)).const_mul _)
    convert h using 1
    ring
  · apply avg_lt_of_strictMonoOn hq
    intro a ha b hb hab
    simp only
    have := hmono ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
      (by linarith : 1 - b < 1 - a)
    linarith

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Too many or too few products?

Tirole, §2.2.2, pp. 104-105, with Exercise 2.3 (Answers, pp. 126-127).

* Nonappropriability of the social surplus (§2.2.2.1): with a fixed cost `f` of introducing a
  product, the monopolist introduces it only if `Πᵐ > f` and the planner iff `W > f`; since
  `W ≥ Πᵐ` (`claim_2_2_2_1_a`, strictly when consumer surplus is positive), monopoly never
  introduces too many single products (`claim_2_2_2_1_b`) but may introduce too few
  (`claim_2_2_2_1_c`, a linear-demand instance). `claim_2_2_2_1_d` is Remark 2 (a perfectly
  discriminating monopolist appropriates the whole surplus) and `claim_2_2_2_1_e` is Remark 4
  (constant elasticity: the appropriable fraction rises with the elasticity, imported from
  `TIO.Monopoly.exercise_1_1_iii_profit`).
* Exercise 2.3 (§2.2.2.2, the linear city with shops at the two ends): if `t/2 > f > t/4` and
  `s̄ ≥ 2t`, the monopolist sets up two shops while the planner sets up only one
  (`exercise_2_3_monopoly`, `exercise_2_3_planner`).
-/

namespace TIO.ProductSelection

open MeasureTheory TIO.Monopoly

/-! ### Nonappropriability of the social surplus (§2.2.2.1) -/

/-- **Claim** (Tirole, §2.2.2.1, p. 104). `W > Πᵐ`: with a nonincreasing inverse demand, the
maximal total surplus `W = TS(q_w)` is at least the monopoly profit `Πᵐ = qᵐP(qᵐ) − C(qᵐ)`; it
is strictly larger when the inverse demand is strictly decreasing and `qᵐ > 0` (the consumer
surplus at the monopoly output is positive). -/
theorem claim_2_2_2_1_a {P C : ℝ → ℝ} {qm qw : ℝ} (hqm : 0 ≤ qm)
    (hP : AntitoneOn P (Set.Icc 0 qm))
    (hW : totalSurplus P C qm ≤ totalSurplus P C qw) :
    MWG.MarketPower.monopolyProfit P C qm ≤ totalSurplus P C qw ∧
      (StrictAntiOn P (Set.Icc 0 qm) → 0 < qm →
        MWG.MarketPower.monopolyProfit P C qm < totalSurplus P C qw) := by
  have hint : IntervalIntegrable P volume 0 qm := by
    apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hqm]
  have hCS : 0 ≤ consumerSurplus P qm := by
    unfold consumerSurplus grossUtility
    have : P qm * qm = ∫ _ in (0 : ℝ)..qm, P qm := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [this, sub_nonneg]
    apply intervalIntegral.integral_mono_on hqm intervalIntegrable_const hint
    intro x hx
    exact hP hx ⟨hqm, le_rfl⟩ hx.2
  have hsplit := claim_1_1_1_2_a P C qm
  refine ⟨by linarith, fun hstrict hq => ?_⟩
  have hCS' : 0 < consumerSurplus P qm := by
    have := lt_avg_of_strictAntiOn hq hstrict
    unfold consumerSurplus grossUtility
    rw [lt_div_iff₀ hq] at this
    linarith
  linarith

/-- **Claim** (Tirole, §2.2.2.1, p. 104): monopoly never entails "too many products". If the
monopolist introduces the product (`Πᵐ > f`) then so does the planner (`W > f`). -/
theorem claim_2_2_2_1_b {P C : ℝ → ℝ} {qm qw f : ℝ} (hqm : 0 ≤ qm)
    (hP : AntitoneOn P (Set.Icc 0 qm))
    (hW : totalSurplus P C qm ≤ totalSurplus P C qw)
    (hintro : f < MWG.MarketPower.monopolyProfit P C qm) : f < totalSurplus P C qw :=
  lt_of_lt_of_le hintro (claim_2_2_2_1_a hqm hP hW).1

/-- **Claim** (Tirole, §2.2.2.1, p. 104): monopoly may imply "too few products". With
`P(q) = 1 − q`, no variable cost and `f = 1/3`: the monopoly profit is at most `1/4 < f` at every
output, while the planner's surplus at `q = 1` is `1/2 > f`. `W − Πᵐ` is the dead-weight loss plus
the consumer surplus at the monopoly output. -/
theorem claim_2_2_2_1_c :
    (∀ q, MWG.MarketPower.monopolyProfit (fun q => 1 - q) (fun _ => 0) q ≤ 1 / 4) ∧
      (1 / 4 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < totalSurplus (fun q => 1 - q) (fun _ => 0) 1 ∧
      totalSurplus (fun q => 1 - q) (fun _ => 0) 1 -
          MWG.MarketPower.monopolyProfit (fun q => 1 - q) (fun _ => 0) (1 / 2) =
        (totalSurplus (fun q => 1 - q) (fun _ => 0) 1 -
            totalSurplus (fun q => 1 - q) (fun _ => 0) (1 / 2)) +
          consumerSurplus (fun q => 1 - q) (1 / 2) := by
  have hTS : totalSurplus (fun q => 1 - q) (fun _ => 0) 1 = 1 / 2 := by
    unfold totalSurplus grossUtility
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  refine ⟨fun q => ?_, by norm_num, by rw [hTS]; norm_num, ?_⟩
  · unfold MWG.MarketPower.monopolyProfit
    nlinarith [sq_nonneg (q - 1 / 2)]
  · rw [claim_1_1_1_2_a (fun q => 1 - q) (fun _ => 0) (1 / 2)]; ring

/-- **Remark 2** (Tirole, §2.2.2.1, p. 105). A perfectly discriminating monopolist who charges
the `x`-th consumer (with unit demand) his willingness to pay `P(x)` earns `∫₀^q P − C(q)`, the
total surplus: he introduces the product exactly when the planner does. -/
theorem claim_2_2_2_1_d (P C : ℝ → ℝ) (q f : ℝ) :
    ((∫ x in (0 : ℝ)..q, P x) - C q = totalSurplus P C q) ∧
      (f < (∫ x in (0 : ℝ)..q, P x) - C q ↔ f < totalSurplus P C q) :=
  ⟨rfl, Iff.rfl⟩

/-- **Remark 4** (Tirole, §2.2.2.1, p. 105). For the constant-elasticity demand `p^{-ε}` and
constant marginal cost `c`, the fraction of the potential surplus that the monopolist
appropriates, `Πᵐ/Wᶜ = ((ε − 1)/ε)^ε`, increases with `ε` (Exercise 1.1, imported); hence, for a
given potential surplus `Wᶜ > 0` and fixed cost `f`, a product introduced by the monopolist at
elasticity `ε₁` would also be introduced at any higher elasticity: underprovision occurs more
frequently for low-elasticity products. -/
theorem claim_2_2_2_1_e {c ε₁ ε₂ Wc f : ℝ} (hc : 0 < c) (hε₁ : 1 < ε₁) (hlt : ε₁ < ε₂)
    (hWc : 0 < Wc) (hintro : f < ((ε₁ - 1) / ε₁) ^ ε₁ * Wc) :
    (ceProfit ε₁ c / ceWelfare ε₁ c c = ((ε₁ - 1) / ε₁) ^ ε₁) ∧
      f < ((ε₂ - 1) / ε₂) ^ ε₂ * Wc := by
  obtain ⟨h1, h2⟩ := exercise_1_1_iii_profit hc
  refine ⟨((h1 ε₁ hε₁).1.trans (h1 ε₁ hε₁).2), ?_⟩
  have := h2 (Set.mem_Ioi.2 hε₁) (Set.mem_Ioi.2 (hε₁.trans hlt)) hlt
  have := mul_lt_mul_of_pos_right this hWc
  simp only at this
  linarith

/-! ### Exercise 2.3: two shops or one? -/

/-- The monopolist's demand with one site (at `0`) and price `p`: the length of
`{x ∈ [0, 1] : s̄ − p − tx ≥ 0}` (Tirole, Exercise 2.3, p. 105). -/
noncomputable def oneSiteDemand (sbar t p : ℝ) : ℝ :=
  volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ sbar - p - t * x}

/-- The monopolist's demand with sites at `0` and `1`, both charging `p`. -/
noncomputable def twoSiteDemand (sbar t p : ℝ) : ℝ :=
  volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ sbar - p - t * min x (1 - x)}

/-- The planner's welfare with one site (covered market, inelastic consumption):
`∫₀¹ (s̄ − tx) dx − f`. -/
noncomputable def oneSiteWelfare (sbar t f : ℝ) : ℝ := (∫ x in (0 : ℝ)..1, (sbar - t * x)) - f

/-- The planner's welfare with two sites: `∫₀¹ (s̄ − t min(x, 1 − x)) dx − 2f`. -/
noncomputable def twoSiteWelfare (sbar t f : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (sbar - t * min x (1 - x))) - 2 * f

theorem oneSiteDemand_le {sbar t p : ℝ} (ht : 0 < t) (h2t : 2 * t ≤ sbar) :
    p * oneSiteDemand sbar t p ≤ sbar - t := by
  unfold oneSiteDemand
  rcases le_or_gt p (sbar - t) with hp | hp
  · have : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ sbar - p - t * x} = Set.Icc 0 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hx; nlinarith [hx.2]
    rw [this, Real.volume_real_Icc_of_le zero_le_one]
    linarith
  · rcases le_or_gt p sbar with hp' | hp'
    · have hb0 : 0 ≤ (sbar - p) / t := div_nonneg (by linarith) ht.le
      have : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ sbar - p - t * x} = Set.Icc 0 ((sbar - p) / t) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_Icc]
        rw [le_div_iff₀ ht]
        constructor
        · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, by linarith⟩
        · rintro ⟨h0, h⟩
          refine ⟨⟨h0, ?_⟩, by linarith⟩
          nlinarith
      rw [this, Real.volume_real_Icc_of_le hb0, sub_zero, mul_div_assoc', div_le_iff₀ ht]
      nlinarith
    · have : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ sbar - p - t * x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro hx; nlinarith [hx.1]
      rw [this, measureReal_empty, mul_zero]
      linarith

theorem oneSiteDemand_cover {sbar t : ℝ} (ht : 0 < t) :
    oneSiteDemand sbar t (sbar - t) = 1 := by
  unfold oneSiteDemand
  have : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ sbar - (sbar - t) - t * x} = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hx; nlinarith [hx.2]
  rw [this, Real.volume_real_Icc_of_le zero_le_one, sub_zero]

theorem twoSiteDemand_cover {sbar t : ℝ} (ht : 0 < t) :
    twoSiteDemand sbar t (sbar - t / 2) = 1 := by
  unfold twoSiteDemand
  have : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ sbar - (sbar - t / 2) - t * min x (1 - x)} =
      Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    have : min x (1 - x) ≤ 1 / 2 := by
      rcases le_total x (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    nlinarith
  rw [this, Real.volume_real_Icc_of_le zero_le_one, sub_zero]

/-- **Exercise 2.3**, the monopolist (Tirole, p. 105; Answers, pp. 126-127). With one site the
monopolist's best price is `s̄ − t` (profit `s̄ − t`, covering the market, when `s̄ ≥ 2t`); with two
sites he can charge `s̄ − t/2` and still cover the market. Since `t/2 > f`, every one-site
strategy, and staying out, earns strictly less than two sites: `ΔΠᵐ = t/2 − f > 0`. -/
theorem exercise_2_3_monopoly {sbar t f : ℝ} (ht : 0 < t) (h2t : 2 * t ≤ sbar) (hf : f < t / 2) :
    (sbar - t) * oneSiteDemand sbar t (sbar - t) = sbar - t ∧
      (∀ p, p * oneSiteDemand sbar t p ≤ sbar - t) ∧
      (sbar - t / 2) * twoSiteDemand sbar t (sbar - t / 2) = sbar - t / 2 ∧
      (∀ p, p * oneSiteDemand sbar t p - f <
        (sbar - t / 2) * twoSiteDemand sbar t (sbar - t / 2) - 2 * f) ∧
      0 < (sbar - t / 2) * twoSiteDemand sbar t (sbar - t / 2) - 2 * f := by
  refine ⟨by rw [oneSiteDemand_cover ht, mul_one], fun p => oneSiteDemand_le ht h2t,
    by rw [twoSiteDemand_cover ht, mul_one], fun p => ?_, ?_⟩
  · rw [twoSiteDemand_cover ht, mul_one]
    linarith [oneSiteDemand_le (p := p) ht h2t]
  · rw [twoSiteDemand_cover ht, mul_one]
    linarith

/-- **Exercise 2.3**, the planner (Tirole, p. 105; Answers, p. 127). Consumer gross surplus is
given (inelastic consumption) and only transport costs depend on the number of sites: one site
gives `s̄ − t/2 − f`, two give `s̄ − t/4 − 2f`, so `ΔW = t/4 − f < 0` and the planner sets up one
site (which beats none when `s̄ > t/2 + f`). -/
theorem exercise_2_3_planner {sbar t f : ℝ} (hf : t / 4 < f) :
    oneSiteWelfare sbar t f = sbar - t / 2 - f ∧ twoSiteWelfare sbar t f = sbar - t / 4 - 2 * f ∧
      twoSiteWelfare sbar t f - oneSiteWelfare sbar t f = t / 4 - f ∧
      twoSiteWelfare sbar t f < oneSiteWelfare sbar t f := by
  have h1 : oneSiteWelfare sbar t f = sbar - t / 2 - f := by
    unfold oneSiteWelfare
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul t), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    ring
  have hmin : ∫ x in (0 : ℝ)..1, t * min x (1 - x) = t / 4 := by
    have hc : Continuous fun x : ℝ => t * min x (1 - x) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have e1 : ∫ x in (0 : ℝ)..1 / 2, t * min x (1 - x) = ∫ x in (0 : ℝ)..1 / 2, t * x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only
      rw [min_eq_left (by linarith [hx.2])]
    have e2 : ∫ x in (1 / 2 : ℝ)..1, t * min x (1 - x) = ∫ x in (1 / 2 : ℝ)..1, t * (1 - x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only
      rw [min_eq_right (by linarith [hx.1])]
    rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have h2 : twoSiteWelfare sbar t f = sbar - t / 4 - 2 * f := by
    unfold twoSiteWelfare
    have hc : Continuous fun x : ℝ => t * min x (1 - x) := by fun_prop
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, hmin]
    simp only [smul_eq_mul]
    ring
  refine ⟨h1, h2, by rw [h1, h2]; ring, by rw [h1, h2]; linarith⟩

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# One-shot relationships: moral hazard

Tirole, §2.3.1.1, pp. 107-108, with Exercise 2.4 (Answers, p. 127) and §2.3.3.1 (p. 113).

Identical consumers value quality `s ∈ {0, 1}` at `θs`; the monopolist chooses a price `p` and
then a quality, at unit cost `c₁` (high) or `c₀ ∈ [0, c₁)` (low), with `θ > c₁`.

* Without informed consumers (`MHEquilibrium`): in every equilibrium a good that sells has low
  quality (`claim_2_3_1_1_a`); with `c₀ = 0` the equilibrium is `s = 0`, `p = 0`
  (`claim_2_3_1_1_b`); with `c₀ > 0` the market disappears (`claim_2_3_1_1_c`).
* With a fraction `α ∈ (0, 1)` of informed consumers, at a price `p` the continuation play is a
  mixed quality `β` and a fraction `γ` of uninformed buyers (`IsContEq`). The uninformed cannot
  all stay out (`claim_2_3_1_1_d`); if they all buy, the high quality is chosen iff
  `αp ≥ c₁ − (1 − α)c₀` (`claim_2_3_1_1_e`). If `θα ≥ c₁ − (1 − α)c₀`, there is an equilibrium with
  `p = θ` and high quality (`claim_2_3_1_1_f`, with a continuation equilibrium at every price,
  `contEq_exists`), and no equilibrium does better for the monopolist. `footnote_2_11`,
  `footnote_2_12`, `footnote_2_13`; `claim_2_3_1_1_g`: the condition holds exactly for `α` above
  the threshold `(c₁ − c₀)/(θ − c₀)`.
* Exercise 2.4: if `αp < c₁ − (1 − α)c₀` (at `c₁ < p < θ`), the unique continuation equilibrium has
  a fraction `γ = α(p − c₁)/((1 − α)(c₁ − c₀)) ∈ (0, 1)` of uninformed buyers, increasing in `α`,
  and the monopolist randomises with probability `β = p/θ` of high quality.
* §2.3.3.1, imperfect information: below the threshold no continuation equilibrium at any price
  gives the efficient outcome (high quality, everybody buys), above it the efficient outcome is an
  equilibrium; informed consumers exert a positive externality (`claim_2_3_3_1_a`).
-/

namespace TIO.ProductSelection

/-! ### No informed consumers -/

/-- The unit cost of quality `s` (`true` = high): `c₁` or `c₀`. -/
def qualCost (c₀ c₁ : ℝ) (s : Bool) : ℝ := if s then c₁ else c₀

/-- The value `θs` of quality `s` to a consumer. -/
def qualValue (θ : ℝ) (s : Bool) : ℝ := if s then θ else 0

/-- The monopolist's profit at price `p`, quality `s`, when consumers buy (`b`) or not
(Tirole, p. 107; the number of consumers is normalised to one). -/
def mhProfit (c₀ c₁ p : ℝ) (s : Bool) (b : Prop) [Decidable b] : ℝ :=
  if b then p - qualCost c₀ c₁ s else 0

variable (θ c₀ c₁ : ℝ) (p : ℝ) (σ : ℝ → Bool) (b : ℝ → Prop) [DecidablePred b] in
/-- An equilibrium of the one-shot experience-good game without informed consumers
(Tirole, §2.3.1.1, p. 107): a price `p`, a quality `σ(p')` after each price `p'`, and a
purchase rule `b(p')` such that (i) the quality is optimal given the purchase decision,
(ii) consumers buy iff `θE[s] − p' ≥ 0` with rational expectations `E[s] = σ(p')`, and
(iii) `p` is an optimal price. -/
structure MHEquilibrium : Prop where
  quality : ∀ p' s, mhProfit c₀ c₁ p' s (b p') ≤ mhProfit c₀ c₁ p' (σ p') (b p')
  buy : ∀ p', b p' ↔ p' ≤ qualValue θ (σ p')
  price : ∀ p', mhProfit c₀ c₁ p' (σ p') (b p') ≤ mhProfit c₀ c₁ p (σ p) (b p)

/-- **Claim** (Tirole, §2.3.1.1, p. 107). An equilibrium in which the monopolist sells and provides
high quality cannot exist: at any price at which consumers buy, the quality is low (it saves
`c₁ − c₀` without reducing demand), and consumers then buy exactly at the prices `p ≤ 0`. -/
theorem claim_2_3_1_1_a {θ c₀ c₁ p : ℝ} {σ : ℝ → Bool} {b : ℝ → Prop} [DecidablePred b]
    (hθ : 0 ≤ θ) (hc : c₀ < c₁) (he : MHEquilibrium θ c₀ c₁ p σ b) :
    (∀ p', b p' → σ p' = false) ∧ ∀ p', b p' ↔ p' ≤ 0 := by
  have h1 : ∀ p', b p' → σ p' = false := by
    intro p' hb
    by_contra h
    have hs : σ p' = true := by simpa using h
    have := he.quality p' false
    simp only [mhProfit, hb, ↓reduceIte, qualCost, hs, Bool.false_eq_true] at this
    linarith
  refine ⟨h1, fun p' => ⟨fun hb => ?_, fun hp => ?_⟩⟩
  · have := (he.buy p').1 hb
    rwa [h1 p' hb, qualValue] at this
  · apply (he.buy p').2
    unfold qualValue
    split_ifs <;> linarith

/-- **Claim** (Tirole, §2.3.1.1, p. 107). If `c₀ = 0`, the equilibrium consists of `s = 0` and
`p = 0`: such an equilibrium exists, and in every equilibrium the profit is `0` and any sale is of
the low quality at a price `p ≤ 0`. -/
theorem claim_2_3_1_1_b {θ c₁ : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c₁) :
    MHEquilibrium θ 0 c₁ 0 (fun _ => false) (fun p' => p' ≤ 0) ∧
      ∀ p (σ : ℝ → Bool) (b : ℝ → Prop) [DecidablePred b], MHEquilibrium θ 0 c₁ p σ b →
        mhProfit 0 c₁ p (σ p) (b p) = 0 ∧ (b p → σ p = false ∧ p ≤ 0) := by
  refine ⟨⟨fun p' s => ?_, fun p' => ?_, fun p' => ?_⟩, fun p σ b _ he => ?_⟩
  · cases s <;> simp only [mhProfit, qualCost, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> linarith
  · simp [qualValue]
  · unfold mhProfit qualCost
    simp only [Bool.false_eq_true, ↓reduceIte, le_refl, sub_zero]
    split_ifs <;> linarith
  · obtain ⟨h1, h2⟩ := claim_2_3_1_1_a hθ hc he
    have hle : mhProfit 0 c₁ p (σ p) (b p) ≤ 0 := by
      unfold mhProfit
      split_ifs with hb
      · rw [h1 p hb, qualCost]; simpa using (h2 p).1 hb
      · exact le_rfl
    have hge : 0 ≤ mhProfit 0 c₁ p (σ p) (b p) := by
      have := he.price 0
      have hb0 : b 0 := (h2 0).2 le_rfl
      unfold mhProfit at this
      simp only [hb0, ↓reduceIte, h1 0 hb0, qualCost, Bool.false_eq_true, sub_self] at this
      exact this
    exact ⟨le_antisymm hle hge, fun hb => ⟨h1 p hb, (h2 p).1 hb⟩⟩

/-- **Claim** (Tirole, §2.3.1.1, p. 107). If `c₀ > 0` the market disappears: consumers are
unwilling to pay for quality `0`, the monopolist cannot recover costs, and in every equilibrium
nothing is sold. Such an equilibrium exists. -/
theorem claim_2_3_1_1_c {θ c₀ c₁ : ℝ} (hθ : 0 ≤ θ) (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    MHEquilibrium θ c₀ c₁ 1 (fun _ => false) (fun p' => p' ≤ 0) ∧
      ∀ p (σ : ℝ → Bool) (b : ℝ → Prop) [DecidablePred b], MHEquilibrium θ c₀ c₁ p σ b → ¬ b p := by
  refine ⟨⟨fun p' s => ?_, fun p' => ?_, fun p' => ?_⟩, fun p σ b _ he hb => ?_⟩
  · cases s <;> simp only [mhProfit, qualCost, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> linarith
  · simp [qualValue]
  · unfold mhProfit qualCost
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> linarith
  · obtain ⟨h1, h2⟩ := claim_2_3_1_1_a hθ hc he
    have hp := (h2 p).1 hb
    have := he.price 1
    have hb1 : ¬ b 1 := fun h => by linarith [(h2 1).1 h]
    unfold mhProfit at this
    simp only [hb1, hb, ↓reduceIte, h1 p hb, qualCost, Bool.false_eq_true] at this
    linarith

/-! ### A fraction `α` of informed consumers -/

/-- Profit from the high quality at price `p` when a fraction `γ` of the uninformed buy: informed
consumers buy iff `p ≤ θ` (Tirole, §2.3.1.1, p. 107). -/
noncomputable def highProfit (θ c₁ α p γ : ℝ) : ℝ :=
  ((if p ≤ θ then α else 0) + (1 - α) * γ) * (p - c₁)

/-- Profit from the low quality: informed consumers buy only if `p ≤ 0` (p. 108). -/
noncomputable def lowProfit (c₀ α p γ : ℝ) : ℝ :=
  ((if p ≤ 0 then α else 0) + (1 - α) * γ) * (p - c₀)

/-- A continuation equilibrium at price `p`: the monopolist provides the high quality with
probability `β` and a fraction `γ` of the uninformed consumers buy; each mixes only between best
responses, and the uninformed are rational, `θβ` being the expected value of the good
(Tirole, pp. 107-108; Answers to Exercise 2.4, p. 127). -/
structure IsContEq (θ c₀ c₁ α p β γ : ℝ) : Prop where
  β_mem : β ∈ Set.Icc (0 : ℝ) 1
  γ_mem : γ ∈ Set.Icc (0 : ℝ) 1
  high : 0 < β → lowProfit c₀ α p γ ≤ highProfit θ c₁ α p γ
  low : β < 1 → highProfit θ c₁ α p γ ≤ lowProfit c₀ α p γ
  buy : 0 < γ → p ≤ θ * β
  stay : γ < 1 → θ * β ≤ p

/-- The monopolist's expected profit in a continuation equilibrium. -/
noncomputable def contProfit (θ c₀ c₁ α p β γ : ℝ) : ℝ :=
  β * highProfit θ c₁ α p γ + (1 - β) * lowProfit c₀ α p γ

/-- An equilibrium with informed consumers: a continuation equilibrium `(β(p'), γ(p'))` after
every price and an optimal price `p` (Tirole, §2.3.1.1, pp. 107-108). -/
structure InfEquilibrium (θ c₀ c₁ α : ℝ) (p : ℝ) (β γ : ℝ → ℝ) : Prop where
  cont : ∀ p', IsContEq θ c₀ c₁ α p' (β p') (γ p')
  price : ∀ p', contProfit θ c₀ c₁ α p' (β p') (γ p') ≤ contProfit θ c₀ c₁ α p (β p) (γ p)

/-- **Claim** (Tirole, §2.3.1.1, p. 107). Suppose the uninformed consumers do not buy at a price
`p ∈ (c₁, θ)`. Then the only demand comes from the informed, the monopolist's optimal choice is
the high quality, so the uninformed should expect high quality and buy: a contradiction. -/
theorem claim_2_3_1_1_d {θ c₀ c₁ α p β γ : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (hp : c₁ < p)
    (hpθ : p < θ)
    (h : IsContEq θ c₀ c₁ α p β γ) : 0 < γ := by
  by_contra hγ
  have hγ0 : γ = 0 := le_antisymm (not_lt.1 hγ) h.γ_mem.1
  have hβ : β = 1 := by
    by_contra hβ
    have := h.low (lt_of_le_of_ne h.β_mem.2 hβ)
    simp only [highProfit, lowProfit, hγ0, hpθ.le, ↓reduceIte, mul_zero, add_zero] at this
    have hp0 : ¬ p ≤ 0 := fun h => by linarith
    simp only [hp0, ↓reduceIte, zero_mul] at this
    nlinarith
  have := h.stay (by rw [hγ0]; norm_num)
  rw [hβ] at this
  linarith

/-- **Claim** (Tirole, §2.3.1.1, p. 108). If the uninformed consumers buy, the monopolist earns
`p − c₁` from the high quality and `(1 − α)(p − c₀)` from the low one, and provides the high
quality iff `p − c₁ ≥ (1 − α)(p − c₀)`, i.e. `αp ≥ c₁ − (1 − α)c₀`. -/
theorem claim_2_3_1_1_e {θ c₀ c₁ α p : ℝ} (hp0 : 0 < p) (hpθ : p ≤ θ) :
    highProfit θ c₁ α p 1 = p - c₁ ∧ lowProfit c₀ α p 1 = (1 - α) * (p - c₀) ∧
      (lowProfit c₀ α p 1 ≤ highProfit θ c₁ α p 1 ↔ c₁ - (1 - α) * c₀ ≤ α * p) := by
  have hp0' : ¬ p ≤ 0 := not_le.2 hp0
  have hh : highProfit θ c₁ α p 1 = p - c₁ := by simp [highProfit, hpθ]
  have hl : lowProfit c₀ α p 1 = (1 - α) * (p - c₀) := by simp [lowProfit, hp0']
  refine ⟨hh, hl, ?_⟩
  rw [hh, hl]
  constructor <;> intro h <;> linarith

/-- Any continuation equilibrium yields at most `θ − c₁` (when `θ > c₁ > c₀ ≥ 0`). -/
theorem contProfit_le {θ c₀ c₁ α p β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hc₀ : 0 ≤ c₀)
    (hc : c₀ < c₁) (hθ : c₁ < θ) (h : IsContEq θ c₀ c₁ α p β γ) :
    contProfit θ c₀ c₁ α p β γ ≤ θ - c₁ := by
  obtain ⟨⟨hβ0, hβ1⟩, ⟨hγ0, hγ1⟩, hhigh, hlow, hbuy, hstay⟩ := h
  have hw : 0 ≤ (1 - α) * γ := mul_nonneg (by linarith) hγ0
  -- the high-quality profit is at most `θ − c₁`
  have hH : highProfit θ c₁ α p γ ≤ θ - c₁ := by
    unfold highProfit
    split_ifs with hpθ
    · rcases le_or_gt c₁ p with hp | hp
      · have : α + (1 - α) * γ ≤ 1 := by nlinarith
        nlinarith
      · nlinarith
    · -- `p > θ`: the uninformed do not buy
      have : γ = 0 := by
        by_contra hne
        have := hbuy (lt_of_le_of_ne hγ0 (Ne.symm hne))
        nlinarith
      subst this
      simp only [mul_zero, add_zero, zero_mul]
      linarith
  -- the low-quality profit is at most `θ − c₁`
  have hL : lowProfit c₀ α p γ ≤ θ - c₁ ∨ β = 1 := by
    rcases eq_or_lt_of_le hβ0 with hb | hb
    · left
      have hp : p ≤ 0 ∨ γ = 0 := by
        by_cases hγ : γ = 0
        · exact Or.inr hγ
        · left; have := hbuy (lt_of_le_of_ne hγ0 (Ne.symm hγ)); rw [← hb] at this; linarith
      unfold lowProfit
      rcases hp with hp | hγ
      · have : 0 ≤ (if p ≤ 0 then α else 0) + (1 - α) * γ := by split_ifs; linarith
        nlinarith
      · subst hγ
        split_ifs with hp0
        · nlinarith
        · simp only [mul_zero, add_zero, zero_mul]; linarith
    · by_cases hb1 : β = 1
      · exact Or.inr hb1
      · left; exact (hhigh hb).trans hH
  unfold contProfit
  rcases hL with hL | hb1
  · nlinarith
  · rw [hb1]; linarith

/-- **Claim** (Tirole, §2.3.1.1, p. 108). If `θα ≥ c₁ − (1 − α)c₀`, there is an equilibrium in which
the monopolist charges `p = θ` and provides the high quality, everybody buying; no equilibrium
gives the monopolist more than `θ − c₁`. The continuation play off the equilibrium price is
constructed explicitly. -/
theorem claim_2_3_1_1_f {θ c₀ c₁ α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc₀ : 0 ≤ c₀)
    (hc : c₀ < c₁) (hθ : c₁ < θ) (hcond : c₁ - (1 - α) * c₀ ≤ θ * α) :
    ∃ β γ : ℝ → ℝ, InfEquilibrium θ c₀ c₁ α θ β γ ∧ β θ = 1 ∧ γ θ = 1 ∧
      contProfit θ c₀ c₁ α θ (β θ) (γ θ) = θ - c₁ := by
  -- continuation play: high quality and purchases on `(c₁, θ]` when the condition holds there;
  -- the mixed equilibrium of Exercise 2.4 otherwise; low quality and no uninformed purchases at
  -- prices in `(0, c₁]` or above `θ`; low quality and purchases at `p ≤ 0`
  let thr : ℝ → Prop := fun p => c₁ - (1 - α) * c₀ ≤ α * p
  let β : ℝ → ℝ := fun p =>
    if p ≤ 0 then 0 else if p ≤ c₁ then 0 else if p ≤ θ then (if thr p then 1 else p / θ) else 0
  let γ : ℝ → ℝ := fun p =>
    if p ≤ 0 then 1 else if p ≤ c₁ then 0 else if p ≤ θ then
      (if thr p then 1 else α * (p - c₁) / ((1 - α) * (c₁ - c₀))) else 0
  have hθ0 : 0 < θ := by linarith
  have hcθ : ¬ θ ≤ c₁ := not_le.2 hθ
  have hθn : ¬ θ ≤ 0 := not_le.2 hθ0
  have ht : thr θ := by simp only [thr]; linarith
  have hβθ : β θ = 1 := by simp only [β, hθn, hcθ, le_refl, ht, ↓reduceIte]
  have hγθ : γ θ = 1 := by simp only [γ, hθn, hcθ, le_refl, ht, ↓reduceIte]
  have hval : contProfit θ c₀ c₁ α θ (β θ) (γ θ) = θ - c₁ := by
    rw [hβθ, hγθ, contProfit]; simp [highProfit]
  have hce : ∀ p, IsContEq θ c₀ c₁ α p (β p) (γ p) := by
    intro p
    have hd : 0 < (1 - α) * (c₁ - c₀) := mul_pos (by linarith) (by linarith)
    by_cases h0 : p ≤ 0
    · have hb : β p = 0 := by simp [β, h0]
      have hg : γ p = 1 := by simp [γ, h0]
      rw [hb, hg]
      refine ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, fun h => absurd h (lt_irrefl 0),
        fun _ => ?_, fun _ => by linarith, fun h => absurd h (lt_irrefl 1)⟩
      simp only [highProfit, lowProfit, h0, ↓reduceIte, h0.trans hθ0.le]
      nlinarith
    by_cases h1 : p ≤ c₁
    · have hb : β p = 0 := by simp [β, h0, h1]
      have hg : γ p = 0 := by simp [γ, h0, h1]
      rw [hb, hg]
      refine ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0),
        fun _ => ?_, fun h => absurd h (lt_irrefl 0), fun _ => by linarith⟩
      simp only [highProfit, lowProfit, h0, ↓reduceIte, mul_zero, add_zero, zero_mul]
      split_ifs <;> nlinarith
    by_cases h2 : p ≤ θ
    · push Not at h0 h1
      by_cases ht : thr p
      · have hb : β p = 1 := by simp [β, h0.not_ge, h1.not_ge, h2, ht]
        have hg : γ p = 1 := by simp [γ, h0.not_ge, h1.not_ge, h2, ht]
        rw [hb, hg]
        refine ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, fun _ => ?_,
          fun h => absurd h (lt_irrefl 1), fun _ => by linarith, fun h => absurd h (lt_irrefl 1)⟩
        exact (claim_2_3_1_1_e h0 h2).2.2.2 ht
      · have hb : β p = p / θ := by simp [β, h0.not_ge, h1.not_ge, h2, ht]
        have hg : γ p = α * (p - c₁) / ((1 - α) * (c₁ - c₀)) := by
          simp [γ, h0.not_ge, h1.not_ge, h2, ht]
        have ht' : α * p < c₁ - (1 - α) * c₀ := not_le.1 ht
        rw [hb, hg]
        have hγ1 : α * (p - c₁) / ((1 - α) * (c₁ - c₀)) < 1 := by
          rw [div_lt_one hd]; nlinarith
        have hγ0 : 0 < α * (p - c₁) / ((1 - α) * (c₁ - c₀)) :=
          div_pos (mul_pos hα (by linarith)) hd
        have heq : highProfit θ c₁ α p (α * (p - c₁) / ((1 - α) * (c₁ - c₀))) =
            lowProfit c₀ α p (α * (p - c₁) / ((1 - α) * (c₁ - c₀))) := by
          simp only [highProfit, lowProfit, h2, h0.not_ge, ↓reduceIte, zero_add]
          have h1α : 1 - α ≠ 0 := by linarith
          have hcc : c₁ - c₀ ≠ 0 := by linarith
          field_simp
          ring
        refine ⟨⟨div_nonneg (by linarith) hθ0.le, (div_le_one hθ0).2 h2⟩, ⟨hγ0.le, hγ1.le⟩,
          fun _ => heq.ge, fun _ => heq.le, fun _ => ?_, fun _ => ?_⟩ <;>
          rw [mul_div_cancel₀ _ hθ0.ne']
    · push Not at h0 h1 h2
      have hb : β p = 0 := by simp [β, h0.not_ge, h1.not_ge, h2.not_ge]
      have hg : γ p = 0 := by simp [γ, h0.not_ge, h1.not_ge, h2.not_ge]
      rw [hb, hg]
      refine ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0),
        fun _ => ?_, fun h => absurd h (lt_irrefl 0), fun _ => by linarith⟩
      simp [highProfit, lowProfit, h2.not_ge, h0.not_ge]
  refine ⟨β, γ, ⟨hce, fun p' => ?_⟩, hβθ, hγθ, hval⟩
  rw [hval]
  exact contProfit_le hα.le hα1.le hc₀ hc hθ (hce p')

/-- **Footnote 11** (Tirole, p. 108). The condition `θα ≥ c₁ − (1 − α)c₀` says
`θ − c₁ ≥ (1 − α)(θ − c₀)`; and `p = θ` is an upper bound on the price informed consumers pay for
the high quality. -/
theorem footnote_2_11 {θ c₀ c₁ α : ℝ} :
    (c₁ - (1 - α) * c₀ ≤ θ * α ↔ (1 - α) * (θ - c₀) ≤ θ - c₁) ∧
      ∀ γ p, θ < p → highProfit θ c₁ α p γ = (1 - α) * γ * (p - c₁) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun γ p hp => ?_⟩
  simp [highProfit, not_le.2 hp]

/-- **Footnote 12** (Tirole, p. 108). With `0 < α < 1` and `c₀ < c₁`, the condition
`αp ≥ c₁ − (1 − α)c₀` requires `p > c₁`, which implies `p > c₀`. -/
theorem footnote_2_12 {c₀ c₁ α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc : c₀ < c₁)
    (h : c₁ - (1 - α) * c₀ ≤ α * p) : c₁ < p ∧ c₀ < p := by
  have : c₁ < p := by
    by_contra hp
    push Not at hp
    nlinarith
  exact ⟨this, hc.trans this⟩

/-- **Footnote 13** (Tirole, p. 108). In this simple model the producer realises all the efficiency
gains by charging `θ` for the high quality: consumers' surplus `θ − p` is zero and the monopolist's
profit `θ − c₁` is the maximal total surplus `max(θ − c₁, −c₀, 0)`. -/
theorem footnote_2_13 {θ c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hθ : c₁ < θ) :
    θ - θ = 0 ∧ max (θ - c₁) (max (0 - c₀) 0) = θ - c₁ := by
  refine ⟨sub_self θ, ?_⟩
  rw [max_eq_left]
  exact max_le (by linarith) (by linarith)

/-- **Claim** (Tirole, §2.3.1.1, p. 108). The condition is more likely to be satisfied the higher
the
fraction of informed customers: `θα ≥ c₁ − (1 − α)c₀` iff `α ≥ (c₁ − c₀)/(θ − c₀)`, a threshold in
`(0, 1)`. -/
theorem claim_2_3_1_1_g {θ c₀ c₁ α : ℝ} (hc : c₀ < c₁) (hθ : c₁ < θ) :
    (c₁ - (1 - α) * c₀ ≤ θ * α ↔ (c₁ - c₀) / (θ - c₀) ≤ α) ∧
      0 < (c₁ - c₀) / (θ - c₀) ∧ (c₁ - c₀) / (θ - c₀) < 1 := by
  have hd : 0 < θ - c₀ := by linarith
  refine ⟨?_, div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- **Exercise 2.4** (Tirole, p. 108; Answers, p. 127). If `αp < c₁ − (1 − α)c₀` at a price
`c₁ < p < θ`, the continuation equilibrium is unique: only a fraction
`γ = α(p − c₁)/((1 − α)(c₁ − c₀)) ∈ (0, 1)` of the uninformed customers purchase, and the monopolist
randomises, providing the high quality with probability `β = p/θ ∈ (0, 1)`. The monopolist is
indifferent: `αp = c₁ − (1 − α)[(1 − γ)c₁ + γc₀]`. -/
theorem exercise_2_4 {θ c₀ c₁ α p β γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc₁ : 0 < c₁)
    (hc : c₀ < c₁) (hp : c₁ < p) (hpθ : p < θ) (hcond : α * p < c₁ - (1 - α) * c₀) :
    (IsContEq θ c₀ c₁ α p β γ ↔
      β = p / θ ∧ γ = α * (p - c₁) / ((1 - α) * (c₁ - c₀))) ∧
      0 < α * (p - c₁) / ((1 - α) * (c₁ - c₀)) ∧ α * (p - c₁) / ((1 - α) * (c₁ - c₀)) < 1 ∧
      0 < p / θ ∧ p / θ < 1 ∧
      α * p = c₁ - (1 - α) * ((1 - α * (p - c₁) / ((1 - α) * (c₁ - c₀))) * c₁ +
        α * (p - c₁) / ((1 - α) * (c₁ - c₀)) * c₀) := by
  have hd : 0 < (1 - α) * (c₁ - c₀) := mul_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  have h1α : 1 - α ≠ 0 := by linarith
  have hcc : c₁ - c₀ ≠ 0 := by linarith
  have hθ0 : 0 < θ := hp0.trans hpθ
  have hγ0 : 0 < α * (p - c₁) / ((1 - α) * (c₁ - c₀)) := div_pos (mul_pos hα (by linarith)) hd
  have hγ1 : α * (p - c₁) / ((1 - α) * (c₁ - c₀)) < 1 := by rw [div_lt_one hd]; nlinarith
  have hp0' : ¬ p ≤ 0 := not_le.2 hp0
  -- the two profits as functions of `γ`
  have hH : ∀ g, highProfit θ c₁ α p g = (α + (1 - α) * g) * (p - c₁) := by
    intro g; simp [highProfit, hpθ.le]
  have hL : ∀ g, lowProfit c₀ α p g = (1 - α) * g * (p - c₀) := by
    intro g; simp [lowProfit, hp0']
  refine ⟨⟨fun h => ?_, fun ⟨hb, hg⟩ => ?_⟩, hγ0, hγ1, div_pos hp0 hθ0,
    (div_lt_one hθ0).2 hpθ, by field_simp; ring⟩
  · have hγpos := claim_2_3_1_1_d hα hc₁ hp hpθ h
    -- `γ < 1`: otherwise the high quality is not chosen and the uninformed would not buy
    have hγlt : γ < 1 := by
      by_contra h1
      have hg1 : γ = 1 := le_antisymm h.γ_mem.2 (not_lt.1 h1)
      have hb0 : β = 0 := by
        by_contra hb
        have := h.high (lt_of_le_of_ne h.β_mem.1 (Ne.symm hb))
        rw [hH, hL, hg1] at this
        nlinarith
      have := h.buy hγpos
      rw [hb0] at this
      linarith
    -- the uninformed are indifferent: `θβ = p`
    have hβ : β = p / θ := by
      rw [eq_div_iff hθ0.ne']
      linarith [h.buy hγpos, h.stay hγlt]
    have hβpos : 0 < β := by rw [hβ]; exact div_pos hp0 hθ0
    have hβlt : β < 1 := by rw [hβ]; exact (div_lt_one hθ0).2 hpθ
    -- the monopolist is indifferent, which pins down `γ`
    have heq := le_antisymm (h.low hβlt) (h.high hβpos)
    rw [hH, hL] at heq
    refine ⟨hβ, ?_⟩
    rw [eq_div_iff hd.ne']
    nlinarith
  · have heq : highProfit θ c₁ α p γ = lowProfit c₀ α p γ := by
      rw [hH, hL, hg]
      field_simp
      ring
    rw [hb, hg]
    refine ⟨⟨(div_pos hp0 hθ0).le, ((div_lt_one hθ0).2 hpθ).le⟩, ⟨hγ0.le, hγ1.le⟩,
      fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [← hg]; exact heq.ge
    · rw [← hg]; exact heq.le
    · rw [mul_div_cancel₀ _ hθ0.ne']
    · rw [mul_div_cancel₀ _ hθ0.ne']

/-- **Answers to Exercise 2.4** (Tirole, p. 127): "`γ` grows with `α`". -/
theorem exercise_2_4_mono {c₀ c₁ p : ℝ} (hc : c₀ < c₁) (hp : c₁ < p) :
    StrictMonoOn (fun α : ℝ => α * (p - c₁) / ((1 - α) * (c₁ - c₀))) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  simp only
  have hda : 0 < (1 - a) * (c₁ - c₀) := mul_pos (by linarith [ha.2]) (by linarith)
  have hdb : 0 < (1 - b) * (c₁ - c₀) := mul_pos (by linarith [hb.2]) (by linarith)
  rw [div_lt_div_iff₀ hda hdb]
  have : 0 < (p - c₁) * (c₁ - c₀) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- **Claim** (Tirole, §2.3.3.1, p. 113; §2.3.1.1, p. 108). Informed consumers exert a positive
externality: below the threshold `(c₁ − c₀)/(θ − c₀)` there is no continuation equilibrium at any
price `p ∈ (0, θ]` in which the high quality is supplied for sure and everybody buys (the efficient
outcome), while at or above it the efficient outcome is an equilibrium. A subsidy that raises `α`
past the threshold improves welfare. -/
theorem claim_2_3_3_1_a {θ c₀ c₁ α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc₀ : 0 ≤ c₀)
    (hc : c₀ < c₁) (hθ : c₁ < θ) :
    (α < (c₁ - c₀) / (θ - c₀) → ∀ p, 0 < p → p ≤ θ → ¬ IsContEq θ c₀ c₁ α p 1 1) ∧
      ((c₁ - c₀) / (θ - c₀) ≤ α →
        ∃ β γ : ℝ → ℝ, InfEquilibrium θ c₀ c₁ α θ β γ ∧ β θ = 1 ∧ γ θ = 1) := by
  refine ⟨fun hlt p hp hpθ h => ?_, fun hge => ?_⟩
  · have h1 := h.high one_pos
    rw [(claim_2_3_1_1_e hp hpθ).2.2] at h1
    have h2 : ¬ (c₁ - (1 - α) * c₀ ≤ θ * α) := by
      rw [(claim_2_3_1_1_g hc hθ).1]; exact not_le.2 hlt
    apply h2
    nlinarith
  · obtain ⟨β, γ, h, hb, hg, -⟩ :=
      claim_2_3_1_1_f hα hα1 hc₀ hc hθ ((claim_2_3_1_1_g hc hθ).1.2 hge)
    exact ⟨β, γ, h, hb, hg⟩

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The lemons problem: Robinson Crusoe and Friday

Tirole, §2.3.1.2, pp. 108-109, with footnote 16.

Robinson owns a goat of quality `s` (daily milk), worth `θ₁s` to him and `θ₂s` to Friday,
`θ₂ > θ₁ > 0`; Friday knows only that `s` is uniform on `[0, s_max]`. Robinson sells at `p` iff
`p ≥ θ₁s`, which is MWG's acceptance set `Θ(w) = {θ : r(θ) ≤ w}` with `r(s) = θ₁s`; the average
quality offered is MWG's conditional mean `E[s | θ₁s ≤ p]` under the uniform distribution
(`MWG.AdverseSelection.condMean`, `unifMeas`, imported from MWG Chapter 13).

* `claim_2_3_1_2_a`: trading is Pareto optimal whatever `s`.
* `claim_2_3_1_2_b`: `sᵃ(p) = p/(2θ₁)` for `0 < p ≤ θ₁s_max`; `claim_2_3_1_2_c`: `sᵃ(p) ≤ s_max/2`
  (adverse selection biases the average quality downward).
* `claim_2_3_1_2_d`: Friday buys at such a price iff `θ₂ ≥ 2θ₁`; `footnote_2_16`: at
  `p ≥ θ₁s_max` the seller always sells, the average quality is `s_max/2`, and again `θ₂ < 2θ₁`
  rules out trade; `claim_2_3_1_2_e`: if `θ₂ < 2θ₁` the market breaks down at every positive price.
-/

namespace TIO.ProductSelection

open MeasureTheory MWG.AdverseSelection

/-- Robinson's reservation value `θ₁s`: he sells at `p` iff `θ₁s ≤ p` (Tirole, p. 109). -/
def robinsonValue (θ₁ : ℝ) : ℝ → ℝ := fun s => θ₁ * s

/-- The average quality `sᵃ(p)` of a goat offered for sale at `p` (Tirole, p. 109): the mean of
the uniform distribution on `[0, s_max]` conditional on `θ₁s ≤ p` (MWG's `condMean`). -/
noncomputable def avgOffered (θ₁ smax p : ℝ) : ℝ :=
  condMean (unifMeas 0 smax) 0 smax (acceptSet (robinsonValue θ₁) p)

/-- **Claim** (Tirole, §2.3.1.2, p. 109). Trading is Pareto optimal regardless of `s ≥ 0`:
`θ₂s ≥ θ₁s`. -/
theorem claim_2_3_1_2_a {θ₁ θ₂ s : ℝ} (hθ : θ₁ < θ₂) (hs : 0 ≤ s) : θ₁ * s ≤ θ₂ * s :=
  mul_le_mul_of_nonneg_right hθ.le hs

theorem acceptSet_robinson {θ₁ : ℝ} (hθ₁ : 0 < θ₁) (p : ℝ) :
    acceptSet (robinsonValue θ₁) p = Set.Iic (p / θ₁) := by
  ext s
  simp only [acceptSet, robinsonValue, Set.mem_ofPred_eq, Set.mem_Iic]
  rw [le_div_iff₀ hθ₁, mul_comm]

/-- **Claim** (Tirole, §2.3.1.2, p. 109). Robinson sells iff `s ∈ [0, p/θ₁]`; the average quality
given that the goat is offered for sale is `sᵃ(p) = p/(2θ₁)`, for `0 < p ≤ θ₁s_max`. -/
theorem claim_2_3_1_2_b {θ₁ smax p : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax) (hp : 0 < p)
    (hp' : p ≤ θ₁ * smax) : avgOffered θ₁ smax p = p / (2 * θ₁) := by
  have hc0 : 0 ≤ p / θ₁ := (div_pos hp hθ₁).le
  have hc1 : p / θ₁ ≤ smax := by rw [div_le_iff₀ hθ₁]; linarith
  have hμ := unifMeas_Iic (a := 0) (b := smax) hsmax hc0 hc1
  simp only [sub_zero] at hμ
  have hpos : 0 < unifMeas 0 smax (Set.Iic (p / θ₁)) := by
    rw [hμ]; exact ENNReal.ofReal_pos.2 (by positivity)
  unfold avgOffered
  rw [acceptSet_robinson hθ₁]
  simp only [condMean, hpos, ↓reduceIte]
  rw [unifMeas_setIntegral_Iic hsmax hc0 hc1, hμ, ENNReal.toReal_ofReal (by positivity)]
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp

/-- **Claim** (Tirole, §2.3.1.2, p. 109): the lemons problem. The average quality is biased
downward by the decision to put the goat on the market: `sᵃ(p) ≤ s_max/2` for
`0 < p ≤ θ₁s_max`. -/
theorem claim_2_3_1_2_c {θ₁ smax p : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax) (hp : 0 < p)
    (hp' : p ≤ θ₁ * smax) : avgOffered θ₁ smax p ≤ smax / 2 := by
  rw [claim_2_3_1_2_b hθ₁ hsmax hp hp', div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- **Claim** (Tirole, §2.3.1.2, p. 109). Friday, risk neutral, agrees to buy at `p` iff his
expected
surplus is nonnegative, `θ₂sᵃ(p) ≥ p`, i.e. iff `θ₂ ≥ 2θ₁` (for `0 < p ≤ θ₁s_max`). -/
theorem claim_2_3_1_2_d {θ₁ θ₂ smax p : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax) (hp : 0 < p)
    (hp' : p ≤ θ₁ * smax) : p ≤ θ₂ * avgOffered θ₁ smax p ↔ 2 * θ₁ ≤ θ₂ := by
  rw [claim_2_3_1_2_b hθ₁ hsmax hp hp', mul_div_assoc', le_div_iff₀ (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Footnote 16** (Tirole, p. 109). A price `p ≥ θ₁s_max` always induces the seller to sell; the
average quality is then `s_max/2`, and if `θ₂ < 2θ₁` the buyer does not buy. -/
theorem footnote_2_16 {θ₁ θ₂ smax p : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax)
    (hp : θ₁ * smax ≤ p) :
    Set.Icc 0 smax ⊆ acceptSet (robinsonValue θ₁) p ∧ avgOffered θ₁ smax p = smax / 2 ∧
      (θ₂ < 2 * θ₁ → θ₂ * avgOffered θ₁ smax p < p) := by
  have hsub : Set.Icc 0 smax ⊆ acceptSet (robinsonValue θ₁) p := by
    intro s hs
    simp only [acceptSet, robinsonValue, Set.mem_ofPred_eq]
    nlinarith [hs.2]
  have hc : smax ≤ p / θ₁ := by rw [le_div_iff₀ hθ₁]; linarith
  have hmean : avgOffered θ₁ smax p = smax / 2 := by
    have hμ := unifMeas_Iic (a := 0) (b := smax) hsmax hsmax.le le_rfl
    have hfull : unifMeas 0 smax (Set.Iic (p / θ₁)) = 1 := by
      have h1 : unifMeas 0 smax (Set.Iic smax) ≤ unifMeas 0 smax (Set.Iic (p / θ₁)) :=
        measure_mono (Set.Iic_subset_Iic.2 hc)
      rw [hμ, sub_zero, div_self hsmax.ne', ENNReal.ofReal_one] at h1
      have := unifMeas_isProb hsmax
      exact le_antisymm prob_le_one h1
    have hint : ∫ s in Set.Iic (p / θ₁), s ∂(unifMeas 0 smax) = smax / 2 := by
      have hm := unifMeas_mean hsmax
      rw [zero_add] at hm
      rw [← hm, meanType]
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      have hs : ∀ᵐ s ∂(unifMeas 0 smax), s ∈ Set.Icc 0 smax :=
        measure_eq_zero_iff_ae_notMem.1 (unifMeas_compl hsmax) |>.mono fun _ hx => by simpa using hx
      filter_upwards [hs] with s hs' hsc
      exact absurd (Set.mem_Iic.2 (hs'.2.trans hc)) hsc
    unfold avgOffered
    rw [acceptSet_robinson hθ₁]
    simp only [condMean, hfull, zero_lt_one, ↓reduceIte, hint, ENNReal.toReal_one, div_one]
  refine ⟨hsub, hmean, fun hlt => ?_⟩
  rw [hmean]
  nlinarith

/-- **Claim** (Tirole, §2.3.1.2, p. 109). If tastes do not differ too much, `θ₂ < 2θ₁`, there is no
positive price at which Robinson is willing to sell and Friday is willing to buy: the market breaks
down completely, and a socially desirable transaction does not occur, whatever `s`. -/
theorem claim_2_3_1_2_e {θ₁ θ₂ smax : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax) (hlt : θ₂ < 2 * θ₁) :
    ∀ p, 0 < p → θ₂ * avgOffered θ₁ smax p < p := by
  intro p hp
  rcases le_or_gt p (θ₁ * smax) with h | h
  · by_contra hc
    exact absurd ((claim_2_3_1_2_d hθ₁ hsmax hp h).1 (not_lt.1 hc)) (not_le.2 hlt)
  · exact (footnote_2_16 hθ₁ hsmax h.le).2.2 hlt

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 2.5: Wilson's used-car market

Tirole, Exercise 2.5, p. 110 (Answers, p. 127).

Sellers keep a car of quality `s` for `θ₀s` or sell it at `p`; buyers of taste `θ` get `θs − p`.

* (i) The efficient volume and mix, in a finite economy of `n` sellers and `n` buyers
  (`exercise_2_5_i_exists`, `exercise_2_5_i_volume`, `exercise_2_5_i_count`, `exercise_2_5_i_mix`):
  every efficient assignment trades exactly with the buyers with `θ > θ₀` (`N[1 − G(θ₀)]`), and
  higher-`θ` buyers get higher-quality cars.
* (ii) Supply `O(p) = NF(p/θ₀)`, average quality `sᵃ(p) = (∫_{s_min}^{p/θ₀} x f(x) dx)/F(p/θ₀)`,
  demand `D(p) = N(1 − G(p/sᵃ(p)))`; `dsᵃ/dp > 0` (`exercise_2_5_ii_deriv`) and the demand curve
  can slope upward (`exercise_2_5_ii_upward`).
* (iii) Uniform `f` and `g` on `[0, 1]`: no trade if `θ₀ ≥ 1/2`; otherwise the unique competitive
  equilibrium is `p = θ₀ − 2θ₀²` with volume `N(1 − 2θ₀) < N(1 − θ₀)` (`exercise_2_5_iii`).
* (iv) Multiple equilibria exist (`exercise_2_5_iv_multiple`); a higher-price equilibrium makes
  every buyer who trades at the lower price strictly better off (`exercise_2_5_iv`). The Answers'
  "for all `θ`" fails for non-buyers (`exercise_2_5_iv_counterexample`, docs/corrections.md).
* (v) A minimum quality standard `s₀ > 0` restores trade at `p = √(s₀ + s₀²)/2` when `θ₀ = 1/2`,
  with positive gains from trade (`exercise_2_5_v`).
-/

namespace TIO.ProductSelection

open MeasureTheory

/-! ### (i) The efficient volume and mix of trade -/

/-- A (partial) assignment of cars to buyers: buyer `j` gets car `m j`, no car twice. -/
def IsAssignment {n : ℕ} (m : Fin n → Option (Fin n)) : Prop :=
  ∀ j k i, m j = some i → m k = some i → j = k

/-- The gain `(θⱼ − θ₀)sᵢ` when buyer `j` gets car `i` (and `0` if she gets none). -/
def pairGain {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) (j : Fin n) : Option (Fin n) → ℝ
  | none => 0
  | some i => (θ j - θ₀) * s i

/-- Total surplus of an assignment, net of the sellers' value `Σᵢ θ₀sᵢ` of keeping all cars. -/
def tradeSurplus {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) (m : Fin n → Option (Fin n)) : ℝ :=
  ∑ j, pairGain θ₀ θ s j (m j)

/-- An efficient assignment (trade under symmetric information): it maximises total surplus. -/
def IsEfficientAssignment {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) (m : Fin n → Option (Fin n)) :
    Prop :=
  IsAssignment m ∧ ∀ m', IsAssignment m' → tradeSurplus θ₀ θ s m' ≤ tradeSurplus θ₀ θ s m

/-- **Exercise 2.5 (i)**, existence (Tirole, p. 110): an efficient assignment exists. -/
theorem exercise_2_5_i_exists {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) :
    ∃ m, IsEfficientAssignment θ₀ θ s m := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun m : Fin n → Option (Fin n) => IsAssignment m))
    (tradeSurplus θ₀ θ s) ⟨fun _ => none, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun j k i h _ => by simp at h⟩⟩
  exact ⟨m, (Finset.mem_filter.1 hm).2, fun m' hm' => hmax m' (by simp [hm'])⟩

theorem tradeSurplus_update {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) (m : Fin n → Option (Fin n))
    (j : Fin n) (x : Option (Fin n)) :
    tradeSurplus θ₀ θ s (Function.update m j x) =
      tradeSurplus θ₀ θ s m + (pairGain θ₀ θ s j x - pairGain θ₀ θ s j (m j)) := by
  unfold tradeSurplus
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Function.update_of_ne hb]
  · simp

/-- If buyer `j` has no car, some car is unassigned (`n` cars, `n` buyers). -/
theorem exists_free_car {n : ℕ} {m : Fin n → Option (Fin n)} {j : Fin n}
    (hj : m j = none) : ∃ i, ∀ k, m k ≠ some i := by
  by_contra h
  push Not at h
  choose g hg using h
  have hinj : Function.Injective g := by
    intro a b hab
    have h1 := hg a
    have h2 := hg b
    rw [hab, h2] at h1
    exact (Option.some_injective _ h1).symm
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj j
  have := hg i
  rw [hi, hj] at this
  simp at this

/-- **Exercise 2.5 (i)**, the efficient volume (Tirole, p. 110; Answers, p. 127): when all cars
have positive quality, an efficient assignment gives a car to every buyer with `θ > θ₀` and to no
buyer with `θ < θ₀`. -/
theorem exercise_2_5_i_volume {n : ℕ} {θ₀ : ℝ} {θ s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    {m : Fin n → Option (Fin n)} (he : IsEfficientAssignment θ₀ θ s m) :
    (∀ j, θ₀ < θ j → m j ≠ none) ∧ ∀ j, θ j < θ₀ → m j = none := by
  obtain ⟨hm, hmax⟩ := he
  refine ⟨fun j hj hnone => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi⟩ := exists_free_car hnone
    have hm' : IsAssignment (Function.update m j (some i)) := by
      intro a b c ha hb
      by_cases haj : a = j <;> by_cases hbj : b = j
      · rw [haj, hbj]
      · rw [haj, Function.update_self] at ha
        rw [Function.update_of_ne hbj] at hb
        cases ha; exact absurd hb (hi b)
      · rw [hbj, Function.update_self] at hb
        rw [Function.update_of_ne haj] at ha
        cases hb; exact absurd ha (hi a)
      · rw [Function.update_of_ne haj] at ha
        rw [Function.update_of_ne hbj] at hb
        exact hm a b c ha hb
    have := hmax _ hm'
    rw [tradeSurplus_update, hnone] at this
    simp only [pairGain, sub_zero] at this
    nlinarith [hs i]
  · by_contra hsome
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hsome
    have hm' : IsAssignment (Function.update m j none) := by
      intro a b c ha hb
      by_cases haj : a = j
      · rw [haj, Function.update_self] at ha; simp at ha
      by_cases hbj : b = j
      · rw [hbj, Function.update_self] at hb; simp at hb
      rw [Function.update_of_ne haj] at ha
      rw [Function.update_of_ne hbj] at hb
      exact hm a b c ha hb
    have := hmax _ hm'
    rw [tradeSurplus_update, hi] at this
    simp only [pairGain, zero_sub] at this
    nlinarith [hs i]

/-- **Exercise 2.5 (i)**: the efficient volume of trade is the number of buyers with `θ > θ₀`
(the book's `N[1 − G(θ₀)]`), when no buyer has exactly `θ = θ₀`. -/
theorem exercise_2_5_i_count {n : ℕ} {θ₀ : ℝ} {θ s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hθ : ∀ j, θ j ≠ θ₀) {m : Fin n → Option (Fin n)} (he : IsEfficientAssignment θ₀ θ s m) :
    (Finset.univ.filter (fun j => m j ≠ none)).card =
      (Finset.univ.filter (fun j => θ₀ < θ j)).card := by
  obtain ⟨h1, h2⟩ := exercise_2_5_i_volume hs he
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro hj
    rcases lt_or_gt_of_ne (hθ j) with h | h
    · exact absurd (h2 j h) hj
    · exact h
  · exact h1 j

/-- **Exercise 2.5 (i)**, the efficient mix (Tirole, p. 110; Answers, p. 127): "high `θ`'s should
get
high `s`'s". In an efficient assignment, if buyer `j` has a higher taste than buyer `k`, she gets a
car of at least the same quality. -/
theorem exercise_2_5_i_mix {n : ℕ} {θ₀ : ℝ} {θ s : Fin n → ℝ}
    {m : Fin n → Option (Fin n)} (he : IsEfficientAssignment θ₀ θ s m) {j k i i' : Fin n}
    (hj : m j = some i) (hk : m k = some i') (hθ : θ k < θ j) : s i' ≤ s i := by
  obtain ⟨hm, hmax⟩ := he
  have hjk : j ≠ k := fun h => by rw [h] at hθ; exact lt_irrefl _ hθ
  have hii : i ≠ i' := fun h => hjk (hm j k i hj (h ▸ hk))
  by_contra hlt
  push Not at hlt
  set m₁ := Function.update m j (some i') with hm₁
  set m₂ := Function.update m₁ k (some i) with hm₂
  have hm₂a : IsAssignment m₂ := by
    have e : ∀ l, m₂ l = if l = k then some i else if l = j then some i' else m l := by
      intro l
      simp only [hm₂, hm₁, Function.update_apply]
    intro a b c ha hb
    rw [e] at ha hb
    split_ifs at ha hb with h1 h2 h3 h4 h5 h6 <;> subst_vars <;> first
      | rfl
      | (exact absurd (Option.some_injective _ (ha.trans hb.symm)) hii)
      | (exact absurd (Option.some_injective _ (hb.trans ha.symm)) hii)
      | (exact absurd (hm _ _ _ hb hj) (by assumption))
      | (exact absurd (hm _ _ _ hb hk) (by assumption))
      | (exact absurd (hm _ _ _ ha hj) (by assumption))
      | (exact absurd (hm _ _ _ ha hk) (by assumption))
      | (cases ha; exact absurd (hm _ _ _ hb hj) (by assumption))
      | (cases ha; exact absurd (hm _ _ _ hb hk) (by assumption))
      | (cases hb; exact absurd (hm _ _ _ ha hj) (by assumption))
      | (cases hb; exact absurd (hm _ _ _ ha hk) (by assumption))
      | exact hm a b c ha hb
  have := hmax _ hm₂a
  rw [hm₂, tradeSurplus_update, hm₁, tradeSurplus_update, Function.update_of_ne hjk.symm, hk,
    hj] at this
  simp only [pairGain] at this
  nlinarith

/-! ### (ii) Supply, average quality and demand -/

/-- The distribution `F(x) = ∫_{s_min}^x f` of qualities among potential sellers. -/
noncomputable def carCDF (f : ℝ → ℝ) (smin x : ℝ) : ℝ := ∫ s in smin..x, f s

/-- The average quality of the cars with `s ≤ x`: `(∫_{s_min}^x s f(s) ds)/F(x)`. -/
noncomputable def carAvg (f : ℝ → ℝ) (smin x : ℝ) : ℝ := (∫ s in smin..x, s * f s) / carCDF f smin x

/-- The marginal seller's quality at price `p`: `min(p/θ₀, s_max)` (a seller sells iff `θ₀s ≤ p`).
-/
noncomputable def carCut (θ₀ smax p : ℝ) : ℝ := min (p / θ₀) smax

/-- Supply `O(p) = NF(p/θ₀)` (Tirole, Answers, p. 127). -/
noncomputable def carSupply (N θ₀ smin smax : ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  N * carCDF f smin (carCut θ₀ smax p)

/-- Average quality on the market `sᵃ(p)` (Tirole, Answers, p. 127). -/
noncomputable def carAvgQ (θ₀ smin smax : ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  carAvg f smin (carCut θ₀ smax p)

/-- Demand `D(p) = N(1 − G(p/sᵃ(p)))`: a buyer buys iff `θsᵃ(p) ≥ p` (Tirole, Answers, p. 127). -/
noncomputable def carDemand (N θ₀ smin smax : ℝ) (f G : ℝ → ℝ) (p : ℝ) : ℝ :=
  N * (1 - G (p / carAvgQ θ₀ smin smax f p))

/-- A competitive equilibrium price: `O(p) = D(p)` at `p > 0` (Tirole, Answers, p. 127). -/
def IsCarEq (N θ₀ smin smax : ℝ) (f G : ℝ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ carSupply N θ₀ smin smax f p = carDemand N θ₀ smin smax f G p

/-- **Exercise 2.5 (ii)** (Tirole, p. 110; Answers, p. 127): "a crucial check is that
`dsᵃ(p)/dp > 0`". With `f` continuous and positive on `(s_min, s_max)` and `p/θ₀` in that interval,
`sᵃ` is differentiable at `p` with positive derivative `f(x)(x − sᵃ(p))/(θ₀F(x))`, `x = p/θ₀`. -/
theorem exercise_2_5_ii_deriv {f : ℝ → ℝ} {θ₀ smin smax p : ℝ} (hθ₀ : 0 < θ₀)
    (hf : Continuous f) (hpos : ∀ s ∈ Set.Ioo smin smax, 0 < f s)
    (hx : p / θ₀ ∈ Set.Ioo smin smax) :
    ∃ d, 0 < d ∧ HasDerivAt (fun p' => carAvg f smin (p' / θ₀)) d p := by
  set x := p / θ₀ with hxdef
  set A := ∫ s in smin..x, s * f s with hA
  set B := carCDF f smin x with hB
  have hgc : Continuous fun s => s * f s := continuous_id.mul hf
  have hdA : HasDerivAt (fun y => ∫ s in smin..y, s * f s) (x * f x) x :=
    (hgc.integral_hasStrictDerivAt smin x).hasDerivAt
  have hdB : HasDerivAt (fun y => carCDF f smin y) (f x) x :=
    (hf.integral_hasStrictDerivAt smin x).hasDerivAt
  have hBpos : 0 < B := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _) _ hx.1
    intro s hs; exact hpos s ⟨hs.1, hs.2.trans hx.2⟩
  have hgap : 0 < x * B - A := by
    have : x * B - A = ∫ s in smin..x, (x - s) * f s := by
      rw [hB, carCDF, hA, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hf.const_mul x).intervalIntegrable _ _)
          (hgc.intervalIntegrable _ _)]
      congr 1; funext s; ring
    rw [this]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun s => (x - s) * f s)
      ((by fun_prop : Continuous fun s => (x - s) * f s).intervalIntegrable _ _) _ hx.1
    intro s hs
    exact mul_pos (by linarith [hs.2]) (hpos s ⟨hs.1, hs.2.trans hx.2⟩)
  have hfx : 0 < f x := hpos x hx
  have hq : HasDerivAt (fun y => (∫ s in smin..y, s * f s) / carCDF f smin y)
      ((x * f x * B - A * f x) / B ^ 2) x := hdA.div hdB hBpos.ne'
  have hlin : HasDerivAt (fun p' : ℝ => p' / θ₀) (1 / θ₀) p := by
    simpa using (hasDerivAt_id p).div_const θ₀
  refine ⟨(x * f x * B - A * f x) / B ^ 2 * (1 / θ₀), ?_, ?_⟩
  · have : x * f x * B - A * f x = f x * (x * B - A) := by ring
    rw [this]
    positivity
  · exact hq.comp p hlin

/-- The uniform distribution function on `[0, 1]`, `G(y) = max(0, min(y, 1))`. -/
noncomputable def unifCDF (y : ℝ) : ℝ := max 0 (min y 1)

/-- The density `f(s) = (1 + 2s)/2` on `[0, 1]` used in the examples. -/
noncomputable def rampDensity (s : ℝ) : ℝ := (1 + 2 * s) / 2

theorem carCDF_ramp (x : ℝ) : carCDF rampDensity 0 x = (x + x ^ 2) / 2 := by
  unfold carCDF rampDensity
  have : (fun s : ℝ => (1 + 2 * s) / 2) = fun s => 1 / 2 + s := by funext s; ring
  rw [this, intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

theorem carMoment_ramp (x : ℝ) :
    ∫ s in (0 : ℝ)..x, s * rampDensity s = x ^ 2 / 4 + x ^ 3 / 3 := by
  unfold rampDensity
  have : (fun s : ℝ => s * ((1 + 2 * s) / 2)) = fun s => (1 / 2) * s + s ^ 2 := by
    funext s; ring
  rw [this, intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_id.const_mul _)
    (intervalIntegral.intervalIntegrable_pow 2), intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  ring

/-- **Exercise 2.5 (ii)** (Tirole, p. 110): "explain why the demand curve is not necessarily
downward sloping (in spite of the absence of income effects)". With `f(s) = (1 + 2s)/2` on `[0, 1]`,
`θ₀ = 1/2` and `G` uniform on `[0, 1]`, a price increase from `1/4` to `1/2` raises the average
quality from `5/18` to `7/12` so much that demand rises from `N/10` to `N/7`. -/
theorem exercise_2_5_ii_upward {N : ℝ} (hN : 0 < N) :
    carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) = 5 / 18 ∧
      carAvgQ (1 / 2) 0 1 rampDensity (1 / 2) = 7 / 12 ∧
      carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 4) = N / 10 ∧
      carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 2) = N / 7 ∧
      carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 4) <
        carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 2) := by
  have h1 : carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) = 5 / 18 := by
    unfold carAvgQ carAvg carCut
    rw [carCDF_ramp, carMoment_ramp]; norm_num
  have h2 : carAvgQ (1 / 2) 0 1 rampDensity (1 / 2) = 7 / 12 := by
    unfold carAvgQ carAvg carCut
    rw [carCDF_ramp, carMoment_ramp]; norm_num
  have d1 : carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 4) = N / 10 := by
    unfold carDemand unifCDF; rw [h1]; norm_num; ring
  have d2 : carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 2) = N / 7 := by
    unfold carDemand unifCDF; rw [h2]; norm_num; ring
  refine ⟨h1, h2, d1, d2, ?_⟩
  rw [d1, d2]; linarith

/-! ### (iii) Uniform distributions -/

theorem carCDF_one (x : ℝ) : carCDF (fun _ => 1) 0 x = x := by
  simp [carCDF]

theorem carAvg_one {x : ℝ} (hx : 0 < x) : carAvg (fun _ => 1) 0 x = x / 2 := by
  unfold carAvg
  rw [carCDF_one]
  simp only [mul_one, integral_id]
  field_simp
  ring

/-- **Exercise 2.5 (iii)** (Tirole, p. 110; Answers, p. 127). With `f` and `g` uniform on `[0, 1]`,
`O(p) = Np/θ₀`, `sᵃ(p) = p/2θ₀` and `D(p) = N(1 − 2θ₀)` for `p ≤ θ₀`. If `θ₀ ≥ 1/2` there is no
trade (no competitive equilibrium at a positive price); if `θ₀ < 1/2` the unique competitive
equilibrium is `p = θ₀ − 2θ₀²`, with volume `N(1 − 2θ₀) < N(1 − θ₀)`, the efficient volume: trade is
suboptimal. -/
theorem exercise_2_5_iii {N θ₀ : ℝ} (hN : 0 < N) (hθ₀ : 0 < θ₀) :
    (1 / 2 ≤ θ₀ → ∀ p, ¬ IsCarEq N θ₀ 0 1 (fun _ => 1) unifCDF p) ∧
      (θ₀ < 1 / 2 → ∀ p, IsCarEq N θ₀ 0 1 (fun _ => 1) unifCDF p ↔ p = θ₀ - 2 * θ₀ ^ 2) ∧
      (θ₀ < 1 / 2 → carSupply N θ₀ 0 1 (fun _ => 1) (θ₀ - 2 * θ₀ ^ 2) = N * (1 - 2 * θ₀) ∧
        N * (1 - 2 * θ₀) < N * (1 - θ₀)) := by
  -- supply and demand in closed form
  have hS : ∀ p, 0 < p → carSupply N θ₀ 0 1 (fun _ => 1) p = N * min (p / θ₀) 1 := by
    intro p _; rw [carSupply, carCut, carCDF_one]
  have hA : ∀ p, 0 < p → carAvgQ θ₀ 0 1 (fun _ => 1) p = min (p / θ₀) 1 / 2 := by
    intro p hp
    rw [carAvgQ, carCut, carAvg_one (lt_min (div_pos hp hθ₀) one_pos)]
  have hDlow : ∀ p, 0 < p → p ≤ θ₀ →
      carDemand N θ₀ 0 1 (fun _ => 1) unifCDF p = N * (1 - unifCDF (2 * θ₀)) := by
    intro p hp hpθ
    rw [carDemand, hA p hp, min_eq_left ((div_le_one hθ₀).2 hpθ)]
    congr 3
    field_simp
  have hDhigh : ∀ p, θ₀ < p →
      carDemand N θ₀ 0 1 (fun _ => 1) unifCDF p = N * (1 - unifCDF (2 * p)) := by
    intro p hp
    rw [carDemand, hA p (hθ₀.trans hp), min_eq_right ((one_le_div hθ₀).2 hp.le)]
    congr 3
    field_simp
  refine ⟨fun hθ p ⟨hp, heq⟩ => ?_, fun hθ p => ⟨fun ⟨hp, heq⟩ => ?_, fun hpeq => ?_⟩,
    fun hθ => ⟨?_, by nlinarith⟩⟩
  · have hG : ∀ y, 1 ≤ y → unifCDF y = 1 := fun y hy => by
      unfold unifCDF; rw [min_eq_right hy, max_eq_right zero_le_one]
    have hm : 0 < min (p / θ₀) 1 := lt_min (div_pos hp hθ₀) one_pos
    rcases le_or_gt p θ₀ with hpθ | hpθ
    · rw [hS p hp, hDlow p hp hpθ, hG _ (by linarith), sub_self, mul_zero] at heq
      nlinarith
    · rw [hS p hp, hDhigh p hpθ, hG _ (by linarith), sub_self, mul_zero] at heq
      nlinarith
  · rcases le_or_gt p θ₀ with hpθ | hpθ
    · have hmin : min (p / θ₀) 1 = p / θ₀ := min_eq_left ((div_le_one hθ₀).2 hpθ)
      have hG : unifCDF (2 * θ₀) = 2 * θ₀ := by
        unfold unifCDF; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [hS p hp, hDlow p hp hpθ, hG, hmin] at heq
      have := mul_left_cancel₀ hN.ne' heq
      field_simp at this
      linarith
    · exfalso
      rw [hS p hp, hDhigh p hpθ, min_eq_right ((one_le_div hθ₀).2 hpθ.le)] at heq
      have hG : 2 * θ₀ < unifCDF (2 * p) ∨ unifCDF (2 * p) = 1 := by
        unfold unifCDF
        rcases le_or_gt (2 * p) 1 with h | h
        · left; rw [min_eq_left h, max_eq_right (by linarith)]; linarith
        · right; rw [min_eq_right h.le, max_eq_right zero_le_one]
      have : 0 ≤ unifCDF (2 * p) := le_max_left _ _
      rcases hG with hG | hG <;> nlinarith
  · have hp : 0 < θ₀ - 2 * θ₀ ^ 2 := by nlinarith
    have hpθ : θ₀ - 2 * θ₀ ^ 2 ≤ θ₀ := by nlinarith
    refine ⟨hpeq ▸ hp, ?_⟩
    have hmin : min ((θ₀ - 2 * θ₀ ^ 2) / θ₀) 1 = (θ₀ - 2 * θ₀ ^ 2) / θ₀ :=
      min_eq_left ((div_le_one hθ₀).2 hpθ)
    have hG : unifCDF (2 * θ₀) = 2 * θ₀ := by
      unfold unifCDF; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [hpeq, hS _ hp, hDlow _ hp hpθ, hG, hmin]
    field_simp
  · have hp : 0 < θ₀ - 2 * θ₀ ^ 2 := by nlinarith
    have hpθ : θ₀ - 2 * θ₀ ^ 2 ≤ θ₀ := by nlinarith
    rw [hS _ hp, min_eq_left ((div_le_one hθ₀).2 hpθ)]
    field_simp

/-! ### (iv) Multiple equilibria and their Pareto ranking -/

/-- **Exercise 2.5 (iv)** (Tirole, p. 110; Answers, p. 127). Let `p₁ < p₂` be two competitive
equilibrium prices with strictly increasing supply, `G` monotone and `0 < sᵃ(p₁) ≤ sᵃ(p₂)`. Then
`p₂/sᵃ(p₂) < p₁/sᵃ(p₁)` and every buyer who trades at `p₁` is strictly better off at `p₂`
(suppliers are too: their payoff `max(p, θ₀s)` rises). The higher-price equilibrium Pareto
dominates. -/
theorem exercise_2_5_iv {N θ₀ smin smax : ℝ} {f G : ℝ → ℝ} {p₁ p₂ : ℝ} (hN : 0 < N)
    (hG : Monotone G) (h₁ : IsCarEq N θ₀ smin smax f G p₁) (h₂ : IsCarEq N θ₀ smin smax f G p₂)
    (hO : carSupply N θ₀ smin smax f p₁ < carSupply N θ₀ smin smax f p₂)
    (ha₁ : 0 < carAvgQ θ₀ smin smax f p₁)
    (ha : carAvgQ θ₀ smin smax f p₁ ≤ carAvgQ θ₀ smin smax f p₂) (hp : p₁ < p₂) :
    p₂ / carAvgQ θ₀ smin smax f p₂ < p₁ / carAvgQ θ₀ smin smax f p₁ ∧
      (∀ θ, p₁ ≤ θ * carAvgQ θ₀ smin smax f p₁ →
        θ * carAvgQ θ₀ smin smax f p₁ - p₁ < θ * carAvgQ θ₀ smin smax f p₂ - p₂) ∧
      ∀ s, max p₁ (θ₀ * s) ≤ max p₂ (θ₀ * s) := by
  set a₁ := carAvgQ θ₀ smin smax f p₁
  set a₂ := carAvgQ θ₀ smin smax f p₂
  have hD : carDemand N θ₀ smin smax f G p₁ < carDemand N θ₀ smin smax f G p₂ := by
    rw [← h₁.2, ← h₂.2]; exact hO
  have hr : p₂ / a₂ < p₁ / a₁ := by
    by_contra hc
    push Not at hc
    have := hG hc
    unfold carDemand at hD
    nlinarith
  refine ⟨hr, fun θ hθ => ?_, fun s => max_le_max hp.le le_rfl⟩
  have ha₂ : 0 < a₂ := ha₁.trans_le ha
  have hθr : p₁ / a₁ ≤ θ := by rw [div_le_iff₀ ha₁]; linarith
  have e₁ : θ * a₁ - p₁ = a₁ * (θ - p₁ / a₁) := by field_simp
  have e₂ : θ * a₂ - p₂ = a₂ * (θ - p₂ / a₂) := by field_simp
  rw [e₁, e₂]
  have : 0 < θ - p₂ / a₂ := by linarith
  calc a₁ * (θ - p₁ / a₁) < a₁ * (θ - p₂ / a₂) := by
        exact mul_lt_mul_of_pos_left (by linarith) ha₁
    _ ≤ a₂ * (θ - p₂ / a₂) := mul_le_mul_of_nonneg_right ha this.le

/-- The buyers' distribution of the multiple-equilibrium example: piecewise linear through
`(0, 0)`, `(7/8, 11/32)`, `(9/10, 5/8)`, `(1, 1)`. -/
noncomputable def twoEqCDF (θ : ℝ) : ℝ :=
  if θ ≤ 7 / 8 then 11 / 28 * θ else if θ ≤ 9 / 10 then 11 / 32 + 45 / 4 * (θ - 7 / 8)
  else 5 / 8 + 15 / 4 * (θ - 9 / 10)

theorem twoEqCDF_mono : Monotone twoEqCDF := by
  intro a b hab
  unfold twoEqCDF
  split_ifs <;> linarith

/-- **Exercise 2.5 (iv)** (Tirole, p. 110; Answers, p. 127): "by varying `F` and `G`, one can easily
obtain multiple intersections". With `f(s) = (1 + 2s)/2` on `[0, 1]`, `θ₀ = 1/2` and the
distribution `twoEqCDF` on `[0, 1]` (so `θ_min = 0 < θ₀ < θ_max = 1`), both `p₁ = 1/4` and
`p₂ = 3/8` are competitive equilibrium prices, with average qualities `5/18 < 3/7`; supply rises
from `3N/8` to `21N/32`. -/
theorem exercise_2_5_iv_multiple {N : ℝ} (hN : 0 < N) :
    IsCarEq N (1 / 2) 0 1 rampDensity twoEqCDF (1 / 4) ∧
      IsCarEq N (1 / 2) 0 1 rampDensity twoEqCDF (3 / 8) ∧
      carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) = 5 / 18 ∧
      carAvgQ (1 / 2) 0 1 rampDensity (3 / 8) = 3 / 7 ∧
      carSupply N (1 / 2) 0 1 rampDensity (1 / 4) < carSupply N (1 / 2) 0 1 rampDensity (3 / 8) ∧
      twoEqCDF 0 = 0 ∧ twoEqCDF 1 = 1 := by
  have a1 : carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) = 5 / 18 := by
    unfold carAvgQ carAvg carCut; rw [carCDF_ramp, carMoment_ramp]; norm_num
  have a2 : carAvgQ (1 / 2) 0 1 rampDensity (3 / 8) = 3 / 7 := by
    unfold carAvgQ carAvg carCut; rw [carCDF_ramp, carMoment_ramp]; norm_num
  have s1 : carSupply N (1 / 2) 0 1 rampDensity (1 / 4) = 3 * N / 8 := by
    unfold carSupply carCut; rw [carCDF_ramp]; norm_num; ring
  have s2 : carSupply N (1 / 2) 0 1 rampDensity (3 / 8) = 21 * N / 32 := by
    unfold carSupply carCut; rw [carCDF_ramp]; norm_num; ring
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, a1, a2, by rw [s1, s2]; linarith,
    by norm_num [twoEqCDF], by norm_num [twoEqCDF]⟩
  · rw [s1, carDemand, a1]; norm_num [twoEqCDF]; ring
  · rw [s2, carDemand, a2]; norm_num [twoEqCDF]; ring

/-- **Correction to the Answers to Exercise 2.5 (iv)** (Tirole, p. 127). The Answers conclude
`θsᵃ(p₂) − p₂ > θsᵃ(p₁) − p₁` "for all `θ`"; this fails for buyers who do not trade, e.g. `θ = 0`
(in the support `[0, 1]`) in the two-equilibrium example. -/
theorem exercise_2_5_iv_counterexample :
    ¬ ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      θ * carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) - 1 / 4 <
        θ * carAvgQ (1 / 2) 0 1 rampDensity (3 / 8) - 3 / 8 := by
  intro h
  have := h 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

/-! ### (v) A minimum quality standard -/

/-- Gains from trade when the volume `vol` of cars of average quality `sᵃ` is randomly matched with
the buyers `θ ≥ r` of a uniform population on `[0, 1]`: `vol·sᵃ·(E[θ | θ ≥ r] − θ₀)`. -/
noncomputable def tradeGains (vol sa r θ₀ : ℝ) : ℝ := vol * sa * ((1 + r) / 2 - θ₀)

/-- **Exercise 2.5 (v)** (Tirole, p. 110; Answers, p. 127). With `f`, `g` uniform on `[0, 1]` and
`θ₀ = 1/2`, there is no trade without a standard (part iii). Under an enforceable minimum quality
standard `s₀ > 0` (with `s₀ + s₀² ≤ 1`) the average quality at price `p` is `(p/θ₀ + s₀)/2`, and
trade
occurs at `p = √(s₀ + s₀²)/2`: supply `N(2p − s₀)` equals demand `N(1 − p/sᵃ(p))`, both positive,
and the
gains from trade are positive. The standard improves welfare. -/
theorem exercise_2_5_v {N s₀ : ℝ} (hN : 0 < N) (hs₀ : 0 < s₀) (hs₁ : s₀ + s₀ ^ 2 ≤ 1) :
    (∀ p, ¬ IsCarEq N (1 / 2) 0 1 (fun _ => 1) unifCDF p) ∧
      let p := Real.sqrt (s₀ + s₀ ^ 2) / 2
      carAvgQ (1 / 2) s₀ 1 (fun _ => 1) p = (p / (1 / 2) + s₀) / 2 ∧
      IsCarEq N (1 / 2) s₀ 1 (fun _ => 1) unifCDF p ∧
      0 < carSupply N (1 / 2) s₀ 1 (fun _ => 1) p ∧
      0 < tradeGains (carSupply N (1 / 2) s₀ 1 (fun _ => 1) p)
        (carAvgQ (1 / 2) s₀ 1 (fun _ => 1) p) (p / carAvgQ (1 / 2) s₀ 1 (fun _ => 1) p)
        (1 / 2) := by
  refine ⟨(exercise_2_5_iii hN (by norm_num)).1 le_rfl, ?_⟩
  intro p
  have hq : 0 < s₀ + s₀ ^ 2 := by positivity
  have hsq : Real.sqrt (s₀ + s₀ ^ 2) ^ 2 = s₀ + s₀ ^ 2 := Real.sq_sqrt hq.le
  have hsqpos : 0 < Real.sqrt (s₀ + s₀ ^ 2) := Real.sqrt_pos.2 hq
  have hp : p = Real.sqrt (s₀ + s₀ ^ 2) / 2 := rfl
  have hp0 : 0 < p := by rw [hp]; positivity
  -- the marginal seller `x = 2p` lies in `(s₀, 1]`
  have hx1 : 2 * p ≤ 1 := by
    rw [hp]
    have : Real.sqrt (s₀ + s₀ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hs₁
    linarith
  have hxs : s₀ < 2 * p := by
    rw [hp]
    have : s₀ < Real.sqrt (s₀ + s₀ ^ 2) := by
      rw [Real.lt_sqrt hs₀.le]; linarith
    linarith
  have hcut : carCut (1 / 2) 1 p = 2 * p := by
    rw [carCut, min_eq_left (by rw [div_le_one (by norm_num)]; linarith)]; ring
  have hcdf : carCDF (fun _ => 1) s₀ (2 * p) = 2 * p - s₀ := by simp [carCDF]
  have havg : carAvgQ (1 / 2) s₀ 1 (fun _ => 1) p = (2 * p + s₀) / 2 := by
    rw [carAvgQ, hcut, carAvg, hcdf]
    simp only [mul_one, integral_id]
    have : 2 * p - s₀ ≠ 0 := by linarith
    field_simp
    ring
  have hsup : carSupply N (1 / 2) s₀ 1 (fun _ => 1) p = N * (2 * p - s₀) := by
    rw [carSupply, hcut, hcdf]
  have hr0 : 0 < p / ((2 * p + s₀) / 2) := div_pos hp0 (by linarith)
  have hr1 : p / ((2 * p + s₀) / 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr2 : 1 / 2 < p / ((2 * p + s₀) / 2) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  refine ⟨by rw [havg]; ring, ⟨hp0, ?_⟩, by rw [hsup]; nlinarith, ?_⟩
  · rw [hsup, carDemand, havg, unifCDF, min_eq_left hr1.le, max_eq_right hr0.le]
    congr 1
    have hp2 : p ^ 2 = (s₀ + s₀ ^ 2) / 4 := by rw [hp, div_pow, hsq]; ring
    field_simp
    nlinarith
  · rw [tradeGains, hsup, havg]
    have : 0 < (1 + p / ((2 * p + s₀) / 2)) / 2 - 1 / 2 := by linarith
    have : 0 < N * (2 * p - s₀) := by nlinarith
    positivity

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Goodwill and introductory offers

Tirole, §2.6.1.1, pp. 116-118, with Exercise 2.6 (Answers, pp. 127-128) and footnote 39.

A consumer of taste `θ` (distribution `F`) likes the good with probability `x ∈ (0, 1)`, worth `θ`
when liked; the unit cost is `c`. In period 1 the expected surplus is `xθ − p₁`, so period-1 demand
is
the vertical-differentiation demand with quality `x` (`claim_2_6_1_1_a`), and the profit is
`x(p̃₁ − c̃)[1 − F(p̃₁)]` with `p̃₁ = p₁/x`, `c̃ = c/x` (`claim_2_6_1_1_b`). Monopoly prices are
those of
Chapter 1 (`TIO.Monopoly.IsMonopolyPrice` for demand `1 − F` and unit cost `γ`).

* `claim_2_6_1_1_c`: `p̃₁ = pᵐ(c̃) ≥ pᵐ(c)`, i.e. `p₁ ≥ xpᵐ(c)` (Chapter 1's monotonicity,
  `TIO.Monopoly.claim_1_1_1_1_g`).
* Period 2 (Figure 2.3, `gwDemand2`): the myopic monopolist caters exactly to its goodwill,
  `p₂ = p̃₁ = p₁/x` (`claim_2_6_1_1_d`, `footnote_2_39`); reaching new customers is strictly
  dominated (`claim_2_6_1_1_e`); the second-period price is higher and there is no introductory
  offer in Farrell's sense (`claim_2_6_1_1_f`).
* Nonmyopic parties: with `p₂ = p̃₁` the period-1 marginal consumer is myopic (`claim_2_6_1_1_g`);
the
  monopolist does not cater to part of its goodwill (`claim_2_6_1_1_h`).
* Exercise 2.6: the intertemporal profit is that of a monopolist with unit cost
  `c(δ) = (c̃ + δc)/(1 + δ)`, decreasing in `δ` and tending to `c`; both prices decrease with `δ`.
* `gwExpInstance`: with `F(θ) = 1 − e^{-θ}` the monopoly price at unit cost `γ` is `1 + γ`, an
  instance of the hypotheses.
-/

namespace TIO.ProductSelection

open MeasureTheory Set TIO.Monopoly

/-- **Claim** (Tirole, §2.6.1.1, p. 116). In period 1 a myopic consumer buys iff
`E(θs) − p₁ = xθ − p₁ ≥ 0`, i.e. `θ ≥ p₁/x`: the demand `1 − F(p₁/x)` is the vertical demand with
quality `x`; equivalently a price `p₁` is a price `p₁/x` paid only when satisfied. -/
theorem claim_2_6_1_1_a (μ : Measure ℝ) [IsProbabilityMeasure μ] {x p₁ θ : ℝ} (hx : 0 < x) :
    vertDemand μ 1 x p₁ = 1 - tasteCDF μ (p₁ / x) ∧ θ * x - p₁ = x * (θ - p₁ / x) := by
  refine ⟨by rw [claim_2_1_1_b μ hx, one_mul], by field_simp⟩

/-- **Claim** (Tirole, §2.6.1.1, p. 116). The first-period profit `(p₁ − c)[1 − F(p₁/x)]` equals
`x(p̃₁ − c̃)[1 − F(p̃₁)]` with `p̃₁ = p₁/x` and `c̃ = c/x`: the full-information profit with the
cost
"per satisfied customer". -/
theorem claim_2_6_1_1_b (F : ℝ → ℝ) {x c p₁ : ℝ} (hx : 0 < x) :
    (p₁ - c) * (1 - F (p₁ / x)) = x * (p₁ / x - c / x) * (1 - F (p₁ / x)) := by
  field_simp

/-- **Claim** (Tirole, §2.6.1.1, p. 117). With costs `0 < c < c̃` (`c̃ = c/x` for `x < 1`) and a
demand `1 − F` strictly decreasing and nonnegative on `(0, ∞)`, any monopoly price `p̃₁ = pᵐ(c̃)`
weakly exceeds any `pᵐ(c)` (Chapter 1); hence `p₁ = xp̃₁ ≥ xpᵐ(c)`. -/
theorem claim_2_6_1_1_c {F : ℝ → ℝ} {x c ct pt pm : ℝ} (hx : 0 < x) (hc : c < ct)
    (hF1 : ∀ p, 0 < p → F p ≤ 1) (hF : StrictMonoOn F (Ioi 0))
    (h₁ : IsMonopolyPrice (fun p => 1 - F p) (fun q => c * q) pm)
    (h₂ : IsMonopolyPrice (fun p => 1 - F p) (fun q => ct * q) pt) :
    pm ≤ pt ∧ x * pm ≤ x * pt := by
  have h := claim_1_1_1_1_g (D := fun p => 1 - F p) (C₁' := fun _ => c) (C₂' := fun _ => ct)
    (by fun_prop) (by fun_prop) (fun q _ => by simpa using (hasDerivAt_id q).const_mul c)
    (fun q _ => by simpa using (hasDerivAt_id q).const_mul ct) (fun _ _ => hc)
    (fun p hp => by simp only [sub_nonneg]; exact hF1 p hp)
    (fun a ha b hb hab => by simp only; linarith [hF ha hb hab]) h₁ h₂
  exact ⟨h, mul_le_mul_of_nonneg_left h hx.le⟩

/-- Second-period demand (Figure 2.3, p. 117) when period-1 buyers are those with `θ ≥ p̃₁`: at
`p₂ ≥ p̃₁` only satisfied goodwill customers with `θ ≥ p₂`; at `xp̃₁ ≤ p₂ ≤ p̃₁` all satisfied
goodwill
customers `x[1 − F(p̃₁)]`; at `p₂ ≤ xp̃₁` also new customers with `xθ ≥ p₂`. -/
noncomputable def gwDemand2 (F : ℝ → ℝ) (x pt p₂ : ℝ) : ℝ :=
  if pt ≤ p₂ then x * (1 - F p₂)
  else if x * pt ≤ p₂ then x * (1 - F pt)
  else x * (1 - F pt) + F pt - F (p₂ / x)

/-- Monopoly profit at unit cost `γ` for the demand `1 − F` is nonnegative at an optimum. -/
theorem gw_profit_nonneg {F : ℝ → ℝ} {γ pt : ℝ} (hγ : 0 ≤ γ)
    (hF1 : ∀ p, 0 < p → F p ≤ 1)
    (h : IsMonopolyPrice (fun p => 1 - F p) (fun q => γ * q) pt) :
    0 ≤ (pt - γ) * (1 - F pt) := by
  have := h.2 (γ + 1) (by linarith)
  simp only [priceProfit] at this
  have h1 : 0 ≤ 1 - F (γ + 1) := by linarith [hF1 (γ + 1) (by linarith)]
  nlinarith

/-- **Claim** (Tirole, §2.6.1.1, p. 117) and **footnote 39**. With myopic parties, let
`p̃₁ = pᵐ(c̃)`, `c̃ = c/x`. The second-period profit `(p₂ − c)D₂(p₂)` is maximised at `p₂ = p̃₁`:
above
`p̃₁` the profit is that of the first period with the lower cost `c ≤ c̃`, so the price cannot
exceed
`p̃₁` (footnote 39); between `xp̃₁` and `p̃₁` demand is the goodwill clientele; below `xp̃₁` the
strategy is dominated. The monopolist charges `p₂ = p̃₁ = p₁/x`. -/
theorem claim_2_6_1_1_d {F : ℝ → ℝ} {x c pt : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hc : 0 ≤ c) (hF : MonotoneOn F (Ioi 0)) (hF1 : ∀ p, 0 < p → F p ≤ 1)
    (h : IsMonopolyPrice (fun p => 1 - F p) (fun q => c / x * q) pt) :
    ∀ p₂, 0 < p₂ → (p₂ - c) * gwDemand2 F x pt p₂ ≤ (pt - c) * gwDemand2 F x pt pt := by
  intro p₂ hp₂
  have hpt := h.1
  have hct : c ≤ c / x := by rw [le_div_iff₀ hx]; nlinarith
  have hopt : ∀ p, 0 < p → (p - c / x) * (1 - F p) ≤ (pt - c / x) * (1 - F pt) := by
    intro p hp
    have := h.2 p hp
    simp only [priceProfit] at this
    linarith
  have hnn := gw_profit_nonneg (div_nonneg hc hx.le) hF1 h
  have hFpt := hF1 pt hpt
  have hval : gwDemand2 F x pt pt = x * (1 - F pt) := by simp [gwDemand2]
  rw [hval]
  unfold gwDemand2
  split_ifs with h1 h2
  · -- `p₂ ≥ p̃₁`: revealed preference, the cost being lower
    have h3 := hopt p₂ hp₂
    have hFm : F pt ≤ F p₂ := hF hpt hp₂ h1
    have h4 : (p₂ - c) * (1 - F p₂) ≤ (pt - c) * (1 - F pt) := by nlinarith
    nlinarith
  · -- `x p̃₁ ≤ p₂ ≤ p̃₁`
    push Not at h1
    have : 0 ≤ x * (1 - F pt) := mul_nonneg hx.le (by linarith)
    nlinarith
  · -- new customers: dominated
    push Not at h1 h2
    have hp₂x : 0 < p₂ / x := div_pos hp₂ hx
    have hle : p₂ / x ≤ pt := by rw [div_le_iff₀ hx]; linarith
    have hFle : F (p₂ / x) ≤ F pt := hF hp₂x hpt hle
    have hFq := hF1 _ hp₂x
    have e : (p₂ - c) * (x * (1 - F pt) + F pt - F (p₂ / x)) =
        x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) := by field_simp
    have e2 : (pt - c) * (x * (1 - F pt)) ≥ x * ((pt - c / x) * (1 - F pt)) := by
      have : x * (pt - c / x) ≤ x * (pt - c) := by
        rw [mul_sub, mul_div_cancel₀ _ hx.ne']; nlinarith
      nlinarith
    rw [e]
    rcases le_or_gt (p₂ / x) (c / x) with hq | hq
    · have h5 : x * (p₂ / x - c / x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith)
      have hb : 0 ≤ x * (1 - F pt) + F pt - F (p₂ / x) := by nlinarith
      have h6 : x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h5 hb
      nlinarith
    · have hb : x * (1 - F pt) + F pt - F (p₂ / x) ≤ 1 - F (p₂ / x) := by nlinarith
      have h7 : x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) ≤
          x * (p₂ / x - c / x) * (1 - F (p₂ / x)) :=
        mul_le_mul_of_nonneg_left hb (by nlinarith)
      have h8 := mul_le_mul_of_nonneg_left (hopt (p₂ / x) hp₂x) hx.le
      nlinarith

/-- **Footnote 39** (Tirole, p. 117). For prices above `p̃₁` the second-period profit is the
first-period one with unit cost `c` instead of `c̃ ≥ c`, so the second-period price cannot exceed
the
first-period `p̃₁`: with `0 < c < c̃` and `1 − F` strictly decreasing, every monopoly price at cost
`c` is at most every monopoly price at `c̃`. -/
theorem footnote_2_39 {F : ℝ → ℝ} {c ct pt p₂ : ℝ} (hc : c < ct)
    (hF1 : ∀ p, 0 < p → F p ≤ 1) (hF : StrictMonoOn F (Ioi 0))
    (h₁ : IsMonopolyPrice (fun p => 1 - F p) (fun q => c * q) p₂)
    (h₂ : IsMonopolyPrice (fun p => 1 - F p) (fun q => ct * q) pt) : p₂ ≤ pt :=
  (claim_2_6_1_1_c (x := 1) one_pos hc hF1 hF h₁ h₂).1

/-- **Claim** (Tirole, §2.6.1.1, p. 117). Reaching new customers (`p₂ ≤ xp̃₁`) is strictly dominated
by catering to the goodwill only, when `x < 1`, `F(p̃₁) < 1` and the price covers the cost per
satisfied customer: `x(p̃₂ − c̃){x[1 − F(p̃₁)] + F(p̃₁) − F(p̃₂)} < x(p̃₂ − c̃)[1 − F(p̃₂)]`,
`p̃₂ = p₂/x`. -/
theorem claim_2_6_1_1_e {F : ℝ → ℝ} {x c pt p₂ : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hFpt : F pt < 1) (hp : c / x < p₂ / x) :
    (p₂ - c) * (x * (1 - F pt) + F pt - F (p₂ / x)) =
        x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) ∧
      x * (p₂ / x - c / x) * (x * (1 - F pt) + F pt - F (p₂ / x)) <
        x * (p₂ / x - c / x) * (1 - F (p₂ / x)) := by
  refine ⟨by field_simp, ?_⟩
  apply mul_lt_mul_of_pos_left _ (mul_pos hx (by linarith))
  nlinarith

/-- **Claim** (Tirole, §2.6.1.1, p. 117). With myopic consumers and monopolist, `p₂ = p₁/x`: the
second-period price is higher than the first-period one (for `x < 1`), and there is no
introductory offer in Farrell's sense (`p₁ < x p₂` fails: `p₁ = x p₂`). -/
theorem claim_2_6_1_1_f {x pt : ℝ} (hx1 : x < 1) (hpt : 0 < pt) :
    x * pt < pt ∧ ¬ (x * pt < x * pt) :=
  ⟨by nlinarith, lt_irrefl _⟩

/-- **Claim** (Tirole, §2.6.1.1, p. 118). Nonmyopic consumers with discount factor `δ ≥ 0` facing
`p₁ = xp̃₁` and `p₂ = p̃₁`: buying in period 1 yields `x(θ − p̃₁) + δx·max(θ − p̃₁, 0)`, nonnegative
iff `θ ≥ p̃₁`. The marginal consumer decides myopically, and the demand at `p₁ = xp̃₁` is
`1 − F(p̃₁)`. -/
theorem claim_2_6_1_1_g {x δ pt θ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) :
    0 ≤ θ * x - x * pt + δ * (x * max (θ - pt) 0) ↔ pt ≤ θ := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [max_eq_right (by linarith)] at h
    nlinarith
  · intro h
    rw [max_eq_left (by linarith)]
    have : 0 ≤ x * (θ - pt) := mul_nonneg hx.le (by linarith)
    have : 0 ≤ δ * (x * (θ - pt)) := mul_nonneg hδ this
    nlinarith

/-- **Claim** (Tirole, §2.6.1.1, p. 118). Even with a dynamic perspective the monopolist does not
cater to only part of its goodwill. If it charged `p₂ > p̃₁`, the period-1 marginal consumer would
be
myopic, period-1 profit `x(p̃₁ − c̃)[1 − F(p̃₁)]` and period-2 profit `x(p₂ − c)[1 − F(p₂)]` would
be
maximised separately, at costs `c̃` and `c < c̃`; Chapter 1 then gives `p₂ ≤ p̃₁`. -/
theorem claim_2_6_1_1_h {F : ℝ → ℝ} {c ct pt p₂ : ℝ} (hc : c < ct)
    (hF1 : ∀ p, 0 < p → F p ≤ 1) (hF : StrictMonoOn F (Ioi 0))
    (h₁ : IsMonopolyPrice (fun p => 1 - F p) (fun q => c * q) p₂)
    (h₂ : IsMonopolyPrice (fun p => 1 - F p) (fun q => ct * q) pt) : ¬ pt < p₂ :=
  not_lt.2 (footnote_2_39 hc hF1 hF h₁ h₂)

/-- The average discounted cost `c(δ) = (c̃ + δc)/(1 + δ)` (Tirole, Answers, p. 127). -/
noncomputable def gwCost (ct c δ : ℝ) : ℝ := (ct + δ * c) / (1 + δ)

/-- **Exercise 2.6** (Tirole, p. 118; Answers, pp. 127-128), the reduction. When the monopolist
caters to its goodwill (`p₂ = p̃₁`), the intertemporal profit
`x(p̃₁ − c̃)[1 − F(p̃₁)] + δx(p̃₁ − c)[1 − F(p̃₁)]` equals `(1 + δ)x[p̃₁ − c(δ)][1 − F(p̃₁)]`: that
of a
monopolist with unit cost `c(δ)`, which decreases strictly with `δ` (for `c < c̃`) and tends to `c`
as
`δ → ∞`. -/
theorem exercise_2_6_reduction {F : ℝ → ℝ} {x c ct δ pt : ℝ} (hδ : 0 ≤ δ) :
    x * (pt - ct) * (1 - F pt) + δ * (x * (pt - c) * (1 - F pt)) =
      (1 + δ) * x * (pt - gwCost ct c δ) * (1 - F pt) := by
  unfold gwCost
  have : (1 + δ) ≠ 0 := by linarith
  field_simp
  ring

theorem gwCost_strictAnti {c ct : ℝ} (hc : c < ct) : StrictAntiOn (gwCost ct c) (Ici 0) := by
  intro a ha b hb hab
  unfold gwCost
  rw [div_lt_div_iff₀ (by linarith [hb.out]) (by linarith [ha.out])]
  nlinarith

theorem gwCost_tendsto (c ct : ℝ) :
    Filter.Tendsto (gwCost ct c) Filter.atTop (nhds c) := by
  have h : ∀ δ : ℝ, 0 < δ → gwCost ct c δ = (ct / δ + c) / (1 / δ + 1) := by
    intro δ hδ
    unfold gwCost
    field_simp
  have hlim : Filter.Tendsto (fun δ : ℝ => (ct / δ + c) / (1 / δ + 1)) Filter.atTop
      (nhds ((0 + c) / (0 + 1))) := by
    apply Filter.Tendsto.div _ _ (by norm_num)
    · exact (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
    · exact (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
  rw [zero_add, zero_add, div_one] at hlim
  exact hlim.congr' (Filter.eventually_gt_atTop 0 |>.mono fun δ hδ => (h δ hδ).symm)

/-- **Exercise 2.6** (Tirole, p. 118; Answers, pp. 127-128). A dynamic perspective leads to a
greater
goodwill: for `0 ≤ δ < δ'`, every optimal `p̃₁` at `δ'` (a monopoly price at unit cost `c(δ')`) is
at
most every optimal one at `δ`; so the second-period price `p₂ = p̃₁` and the first-period price
`p₁ = xp̃₁` decrease with the discount factor. (Intuition: the cost of building goodwill is offset
more and more by its second-period benefit.) -/
theorem exercise_2_6 {F : ℝ → ℝ} {x c ct δ δ' p p' : ℝ} (hx : 0 < x) (hc : c < ct)
    (hδ : 0 ≤ δ) (hδδ : δ < δ') (hF1 : ∀ p, 0 < p → F p ≤ 1) (hF : StrictMonoOn F (Ioi 0))
    (h : IsMonopolyPrice (fun p => 1 - F p) (fun q => gwCost ct c δ * q) p)
    (h' : IsMonopolyPrice (fun p => 1 - F p) (fun q => gwCost ct c δ' * q) p') :
    p' ≤ p ∧ x * p' ≤ x * p :=
  claim_2_6_1_1_c hx (gwCost_strictAnti hc hδ (le_of_lt (hδ.trans_lt hδδ)) hδδ) hF1 hF h' h

/-- An instance of the hypotheses: with `F(θ) = 1 − e^{-θ}` (so `1 − F = e^{-θ}`, strictly
decreasing, at most `1`), the monopoly price at unit cost `γ ≥ 0` is `1 + γ`. -/
theorem gwExpInstance {γ : ℝ} (hγ : 0 ≤ γ) :
    IsMonopolyPrice (fun p => 1 - (1 - Real.exp (-p))) (fun q => γ * q) (1 + γ) ∧
      (∀ p, 0 < p → 1 - Real.exp (-p) ≤ 1) ∧ StrictMonoOn (fun p => 1 - Real.exp (-p)) (Ioi 0) := by
  refine ⟨⟨by linarith, fun p _ => ?_⟩, fun p _ => by linarith [Real.exp_pos (-p)],
    fun a _ b _ hab => by simp only; linarith [Real.exp_lt_exp.2 (neg_lt_neg hab)]⟩
  simp only [priceProfit, sub_sub_cancel]
  have h1 : p * Real.exp (-p) - γ * Real.exp (-p) = (p - γ) * Real.exp (-p) := by ring
  have h2 : (1 + γ) * Real.exp (-(1 + γ)) - γ * Real.exp (-(1 + γ)) = Real.exp (-(1 + γ)) := by
    ring
  rw [h1, h2]
  -- `(p − γ) e^{-p} ≤ e^{-(1+γ)}` from `1 + t ≤ eᵗ` with `t = p − 1 − γ`
  have := Real.add_one_le_exp (p - 1 - γ)
  have he : Real.exp (-(1 + γ)) = Real.exp (p - 1 - γ) * Real.exp (-p) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signaling an existing quality

Tirole, §2.6.1.2, pp. 118-121, with footnotes 42 and 44 and the Remark on wasteful expenditures.

Identical consumers value the good at `θ` if its quality is high and at `0` if low; the monopolist
knows the quality (prior probability `x` of high quality, `xθ < c₀`), unit costs `c₁` (high) and
`c₀`
(low), discount factor `δ`; only period-1 buyers can buy in period 2, when the quality is known
(the high-quality monopolist then charges `θ`). In period 1 the monopolist chooses a price `p₁` and
a
wasteful expenditure `A ≥ 0`.

* `IsRevealingEq`: a revealing (separating) equilibrium in which the high-quality monopolist sells
  at `(p₁, A)` and the low-quality one does not sell; consumers believe the quality is high only at
  `(p₁, A)`.
* `claim_2_6_1_2_a`: if `δ(θ − c₁) < c₁ − c₀` (the Schmalensee effect dominates the Nelson effect)
no
  revealing equilibrium exists; `claim_2_6_1_2_b`: if `δ(θ − c₁) ≥ c₁ − c₀` the high-quality
monopolist
  reveals itself by charging `p₁ = c₀`, below marginal cost: an introductory offer
  (`claim_2_6_1_2_c`); with `c₁ < c₀` a revealing equilibrium always exists (`claim_2_6_1_2_d`).
* `claim_2_6_1_2_e`: in a pooling configuration the highest price is `xθ`, and the high-quality
  monopolist produces only if `(xθ − c₁) + δ(θ − c₁) ≥ 0`; `footnote_2_42`: if this fails, there is
no
  equilibrium in which the monopolist sells (Bayes' rule argument).
* `remark_2_6_1_2`: wasteful expenditures and introductory prices are perfect substitutes as long as
  `A ≤ θ − c₀`; the equilibrium without wasteful expenditure Pareto dominates.
* `claim_2_6_1_2_f`: when both qualities are profitable under full information, every type charges
  the highest acceptable price: the first-period price is uninformative.
-/

namespace TIO.ProductSelection

/-- Consumers' acceptance at `(p, A)`: they believe the quality is high exactly at the revealing
pair `(p₁, A₁)` and pay at most `θ` then, and `0` otherwise. -/
def RevAccept (θ p₁ A₁ p A : ℝ) : Prop := p ≤ (if p = p₁ ∧ A = A₁ then θ else 0)

open Classical in
/-- The high-quality monopolist's payoff from `(p, A)`: if consumers buy, `p − A − c₁` now and
`δ(θ − c₁)` from repeat purchases at `p₂ = θ`; `0` if they do not buy (Tirole, p. 119). -/
noncomputable def highPayoff (θ c₁ δ p₁ A₁ p A : ℝ) : ℝ :=
  if RevAccept θ p₁ A₁ p A then (p - A - c₁) + δ * (θ - c₁) else 0

open Classical in
/-- The low-quality monopolist's payoff from `(p, A)`: `p − A − c₀`, with no repeat purchase. -/
noncomputable def lowPayoff (θ c₀ p₁ A₁ p A : ℝ) : ℝ :=
  if RevAccept θ p₁ A₁ p A then p - A - c₀ else 0

/-- A revealing equilibrium (Tirole, §2.6.1.2, pp. 119-120): the high-quality monopolist sells at
`(p₁, A₁)` (consumers believing the quality is high buy, `p₁ ≤ θ`) and no `(p, A)` with `A ≥ 0` does
better; the low-quality monopolist does not sell, and no `(p, A)` gives it a positive profit (in
particular it does not duplicate `(p₁, A₁)`); off the path consumers believe the quality is low. -/
structure IsRevealingEq (θ c₀ c₁ δ p₁ A₁ : ℝ) : Prop where
  nonneg : 0 ≤ A₁
  accept : p₁ ≤ θ
  high : ∀ p A, 0 ≤ A → highPayoff θ c₁ δ p₁ A₁ p A ≤ highPayoff θ c₁ δ p₁ A₁ p₁ A₁
  low : ∀ p A, 0 ≤ A → lowPayoff θ c₀ p₁ A₁ p A ≤ 0

theorem highPayoff_self {θ c₁ δ p₁ A₁ : ℝ} (h : p₁ ≤ θ) :
    highPayoff θ c₁ δ p₁ A₁ p₁ A₁ = (p₁ - A₁ - c₁) + δ * (θ - c₁) := by
  simp [highPayoff, RevAccept, h]

/-- **Claim** (Tirole, §2.6.1.2, p. 119). In a revealing equilibrium the high-quality monopolist
earns
`Π₁ = (p₁ − A − c₁) + δ(θ − c₁)`; the low-quality one must not want to duplicate, `p₁ − A ≤ c₀`, so
`Π₁ ≤ δ(θ − c₁) − (c₁ − c₀)`. If `δ(θ − c₁) < c₁ − c₀`, then `Π₁ < 0` and there is no revealing
equilibrium. -/
theorem claim_2_6_1_2_a {θ c₀ c₁ δ p₁ A₁ : ℝ} (hlt : δ * (θ - c₁) < c₁ - c₀) :
    ¬ IsRevealingEq θ c₀ c₁ δ p₁ A₁ := by
  intro h
  have hL := h.low p₁ A₁ h.nonneg
  simp only [lowPayoff, RevAccept, and_self, ↓reduceIte, h.accept] at hL
  -- staying out (a price nobody accepts) gives `0`
  have hH := h.high (max θ 0 + 1) 0 le_rfl
  rw [highPayoff_self h.accept] at hH
  have hno : ¬ RevAccept θ p₁ A₁ (max θ 0 + 1) 0 := by
    unfold RevAccept
    split_ifs <;> linarith [le_max_left θ 0, le_max_right θ 0]
  simp only [highPayoff, hno, ↓reduceIte] at hH
  linarith

/-- Sufficient conditions for a revealing equilibrium at `(p₁, A₁)`: consumers accept, the
low-quality monopolist does not gain by duplicating (`p₁ − A₁ ≤ c₀`), the high-quality one
participates, and its net price `p₁ − A₁` is nonnegative (deviations are believed to be low quality,
so they sell only at prices `p ≤ 0`). -/
theorem isRevealingEq_of {θ c₀ c₁ δ p₁ A₁ : ℝ} (hA₁ : 0 ≤ A₁) (hθ : p₁ ≤ θ) (hc₀ : 0 ≤ c₀)
    (hdup : p₁ - A₁ ≤ c₀) (hnet : 0 ≤ p₁ - A₁) (hpart : 0 ≤ (p₁ - A₁ - c₁) + δ * (θ - c₁)) :
    IsRevealingEq θ c₀ c₁ δ p₁ A₁ := by
  refine ⟨hA₁, hθ, fun p A hA => ?_, fun p A hA => ?_⟩
  · rw [highPayoff_self hθ]
    unfold highPayoff RevAccept
    by_cases hpa : p = p₁ ∧ A = A₁
    · obtain ⟨rfl, rfl⟩ := hpa
      simp [hθ]
    · simp only [hpa, ↓reduceIte]
      split_ifs <;> linarith
  · unfold lowPayoff RevAccept
    by_cases hpa : p = p₁ ∧ A = A₁
    · obtain ⟨rfl, rfl⟩ := hpa
      simp only [and_self, ↓reduceIte, hθ]
      linarith
    · simp only [hpa, ↓reduceIte]
      split_ifs <;> linarith

/-- **Claim** (Tirole, §2.6.1.2, p. 120). If `δ(θ − c₁) ≥ c₁ − c₀` (with `0 ≤ c₀ ≤ θ`), there is a
revealing equilibrium in which the high-quality monopolist charges `p₁ = c₀` (and wastes nothing);
the low-quality monopolist does not sell. -/
theorem claim_2_6_1_2_b {θ c₀ c₁ δ : ℝ} (hc₀ : 0 ≤ c₀) (hθ : c₀ ≤ θ)
    (hge : c₁ - c₀ ≤ δ * (θ - c₁)) : IsRevealingEq θ c₀ c₁ δ c₀ 0 :=
  isRevealingEq_of le_rfl hθ hc₀ (by linarith) (by linarith) (by linarith)

/-- **Claim** (Tirole, §2.6.1.2, p. 120). In the revealing equilibrium the high-quality monopolist
charges below marginal cost in the first period (`p₁ = c₀ < c₁`) and makes an introductory offer:
`p₁` is strictly below the second-period price `θ` times the probability (one) that consumers like
the
good. -/
theorem claim_2_6_1_2_c {θ c₀ c₁ : ℝ} (hc : c₀ < c₁) (hθ : c₁ < θ) : c₀ < c₁ ∧ c₀ < 1 * θ :=
  ⟨hc, by linarith⟩

/-- **Claim** (Tirole, §2.6.1.2, p. 120). If `c₁ < c₀` the revealing equilibrium always exists. -/
theorem claim_2_6_1_2_d {θ c₀ c₁ δ : ℝ} (hc₀ : 0 ≤ c₀) (hθ : c₀ ≤ θ) (hc : c₁ < c₀)
    (hδ : 0 ≤ δ) : IsRevealingEq θ c₀ c₁ δ c₀ 0 :=
  claim_2_6_1_2_b hc₀ hθ (by nlinarith)

/-- **Claim** (Tirole, §2.6.1.2, p. 119). In a pooling configuration (both types charge `p₁`, the
posterior equals the prior `x`), consumers accept iff `p₁ ≤ xθ`, so the highest price is `xθ`, and
the
high-quality monopolist's payoff `(p₁ − c₁) + δ(θ − c₁)` is at most `(xθ − c₁) + δ(θ − c₁)`: it
produces
only if this is nonnegative. -/
theorem claim_2_6_1_2_e {θ c₁ δ x p₁ : ℝ} (hacc : p₁ ≤ x * θ) :
    (p₁ - c₁) + δ * (θ - c₁) ≤ (x * θ - c₁) + δ * (θ - c₁) := by linarith

/-- **Footnote 42** (Tirole, p. 119). Suppose `xθ < c₀` and `(xθ − c₁) + δ(θ − c₁) < 0`. Consider
any
candidate equilibrium in which the monopolist sells: a finite set `S` of prices charged with
probabilities `w(p) > 0` summing to one, posteriors `x'(p) ∈ [0, 1]` satisfying Bayes' rule
`x = Σ x'(p)w(p)`, every equilibrium price accepted (`p ≤ x'(p)θ`), the high-quality monopolist
charging `p` (`x'(p) > 0`) only if `(p − c₁) + δ(θ − c₁) ≥ 0`, the low-quality one (`x'(p) < 1`)
only if
`p ≥ c₀`. No such configuration exists: some equilibrium price has `x'(p) ≤ x`, so the high type
does
not charge it, so `x'(p) = 0` and consumers pay at most `0 < c₀`. -/
theorem footnote_2_42 {ι : Type*} {S : Finset ι} {θ c₀ c₁ δ x : ℝ} (price w post : ι → ℝ)
    (hθ : 0 ≤ θ) (hx0 : 0 ≤ x) (hxc : x * θ < c₀)
    (hpool : (x * θ - c₁) + δ * (θ - c₁) < 0)
    (hw : ∀ i ∈ S, 0 < w i) (hsum : ∑ i ∈ S, w i = 1)
    (hbayes : ∑ i ∈ S, post i * w i = x)
    (hacc : ∀ i ∈ S, price i ≤ post i * θ)
    (hhigh : ∀ i ∈ S, 0 < post i → 0 ≤ (price i - c₁) + δ * (θ - c₁))
    (hlow : ∀ i ∈ S, post i < 1 → c₀ ≤ price i) (hpost : ∀ i ∈ S, 0 ≤ post i ∧ post i ≤ 1) :
    False := by
  -- some equilibrium price has posterior at most the prior
  have hex : ∃ i ∈ S, post i ≤ x := by
    by_contra h
    push Not at h
    have hne : S.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      simp [he] at hsum
    have : ∑ i ∈ S, x * w i < ∑ i ∈ S, post i * w i :=
      Finset.sum_lt_sum_of_nonempty hne fun i hi => mul_lt_mul_of_pos_right (h i hi) (hw i hi)
    rw [← Finset.mul_sum, hsum, mul_one, hbayes] at this
    exact lt_irrefl _ this
  obtain ⟨i, hi, hle⟩ := hex
  have hc₀ : 0 < c₀ := lt_of_le_of_lt (mul_nonneg hx0 hθ) hxc
  -- the high type does not charge this price
  have hp0 : post i = 0 := by
    by_contra hne
    have hpos : 0 < post i := lt_of_le_of_ne (hpost i hi).1 (Ne.symm hne)
    have h1 := hhigh i hi hpos
    have h2 := hacc i hi
    have : post i * θ ≤ x * θ := mul_le_mul_of_nonneg_right hle hθ
    linarith
  -- so consumers pay at most `0`, and the low type does not charge it either
  have h3 := hacc i hi
  rw [hp0, zero_mul] at h3
  have h4 := hlow i hi (by rw [hp0]; exact one_pos)
  linarith

/-- **Remark** (Tirole, §2.6.1.2, p. 120). With wasteful expenditures `A`, every pair with
`p₁ − A = c₀` and `0 ≤ A ≤ θ − c₀` forms a revealing equilibrium (when `δ(θ − c₁) ≥ c₁ − c₀`):
wasteful
expenditures and introductory prices are perfect substitutes for the monopolist (same payoffs to
both
types), but consumers' surplus `θ − p₁ = θ − c₀ − A` is highest at `A = 0`: the equilibrium without
wasteful expenditure Pareto dominates. -/
theorem remark_2_6_1_2 {θ c₀ c₁ δ A : ℝ} (hc₀ : 0 ≤ c₀) (hA : 0 ≤ A) (hAθ : A ≤ θ - c₀)
    (hge : c₁ - c₀ ≤ δ * (θ - c₁)) :
    IsRevealingEq θ c₀ c₁ δ (c₀ + A) A ∧
      highPayoff θ c₁ δ (c₀ + A) A (c₀ + A) A = highPayoff θ c₁ δ c₀ 0 c₀ 0 ∧
      θ - (c₀ + A) ≤ θ - c₀ := by
  have hθ : c₀ + A ≤ θ := by linarith
  refine ⟨isRevealingEq_of hA hθ hc₀ (by linarith) (by linarith) (by linarith), ?_,
    by linarith⟩
  rw [highPayoff_self hθ, highPayoff_self (by linarith)]
  ring

/-- **Claim** (Tirole, §2.6.1.2, p. 120). When both qualities are profitable under full information,
both types sell, and every equilibrium price is accepted by all consumers, a type's continuation
payoff `V` does not depend on the first-period price (consumers learn the quality by consuming);
each
type then charges the highest equilibrium price `p̄`: the price is independent of the quality and
uninformative. -/
theorem claim_2_6_1_2_f {P : Set ℝ} {pbar c V : ℝ} (hmax : IsGreatest P pbar) :
    (∀ p ∈ P, (p - c) + V ≤ (pbar - c) + V) ∧
      ∀ p ∈ P, (p - c) + V = (pbar - c) + V → p = pbar := by
  refine ⟨fun p hp => by linarith [hmax.2 hp], fun p _ h => by linarith⟩

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 2.7: high or low prices as signals of quality

Tirole, Exercise 2.7, p. 121 (Answers, p. 128).

Two types of consumers, `θ₁ > θ₀`, in proportions `q₁` and `1 − q₁`; the high quality `s₁` costs
`c₁` per unit, the low quality `s₀` costs `c₀ ≤ c₁`. Parameter sets
`S₁ = {c₁ = 1/2, c₀ = 0, θ₁ = 2, θ₀ = 1, s₁ = 1, s₀ = 1/2, δ = 1, 1/3 ≤ q₁ ≤ 1/2}` and
`S₂ = {c₁ = c₀ = 1, θ₁ = 2, θ₀ = 1, s₁ = 2, s₀ = 1, δ = 1, q₁ ≤ 1/3}`.

* (i) Full information: the monopoly profit with both consumer types available is
  `max(θ₀s − c, q₁(θ₁s − c))` (selling to all at `θ₀s` or to the `θ₁` consumers at `θ₁s`,
  `twoTypeProfit_le`). Under `S₁` the high-quality monopolist sells only to the `θ₁` consumers and
  the low-quality one to all; under `S₂` the conclusion is reversed (`exercise_2_7_i_S1`,
  `exercise_2_7_i_S2`); at the boundary values of `q₁` the monopolist is indifferent
  (docs/corrections.md).
* (ii) Consumers learn the quality in period 1, and only period-1 buyers buy in period 2, when the
  monopolist sets the full-information price for those buyers. `IsTwoTypeSepEq` is a revealing
  equilibrium: on-path purchases are optimal for consumers, neither type mimics the other, and no
  other price (believed to signal low quality) is profitable. Under `S₁` there is a revealing
  equilibrium where the high-quality monopolist charges `θ₀s₁ = 1 > θ₀s₀ = 1/2`, the low-quality
  price (`exercise_2_7_ii_S1`); under `S₂` one where it charges `1 + q₁ < θ₁s₀ = 2`
  (`exercise_2_7_ii_S2`).

Consumers are taken to decide period by period (as in the Answers' computations), and indifferent
consumers on the equilibrium path act as the equilibrium prescribes.
-/

namespace TIO.ProductSelection

/-! ### (i) Full-information monopoly pricing with two consumer types -/

/-- One-period profit at price `p` for quality `s` at unit cost `c`, both consumer types available:
everybody buys if `p ≤ θ₀s`, only the `θ₁` consumers if `θ₀s < p ≤ θ₁s`. -/
noncomputable def twoTypeProfit (θ₀ θ₁ q₁ s c p : ℝ) : ℝ :=
  (p - c) * (if p ≤ θ₀ * s then 1 else if p ≤ θ₁ * s then q₁ else 0)

/-- One-period profit when only the `θ₁` consumers are available. -/
noncomputable def highOnlyProfit (θ₁ q₁ s c p : ℝ) : ℝ := (p - c) * (if p ≤ θ₁ * s then q₁ else 0)

/-- The full-information monopoly profit with both types: `max(θ₀s − c, q₁(θ₁s − c), 0)`. -/
noncomputable def v2All (θ₀ θ₁ q₁ s c : ℝ) : ℝ := max (max (θ₀ * s - c) (q₁ * (θ₁ * s - c))) 0

/-- The monopoly profit when only the `θ₁` consumers are available: `max(q₁(θ₁s − c), 0)`. -/
noncomputable def v2High (θ₁ q₁ s c : ℝ) : ℝ := max (q₁ * (θ₁ * s - c)) 0

/-- The full-information monopoly profit: no price earns more than
`max(θ₀s − c, q₁(θ₁s − c), 0)` (with `0 ≤ q₁ ≤ 1`). -/
theorem twoTypeProfit_le {θ₀ θ₁ q₁ s c : ℝ} (hq : 0 ≤ q₁) (p : ℝ) :
    twoTypeProfit θ₀ θ₁ q₁ s c p ≤ v2All θ₀ θ₁ q₁ s c := by
  unfold twoTypeProfit v2All
  split_ifs with h1 h2
  · rw [mul_one]
    exact (le_max_left _ _).trans' ((sub_le_sub_right h1 c).trans (le_max_left _ _))
  · push Not at h1
    have : (p - c) * q₁ ≤ q₁ * (θ₁ * s - c) := by nlinarith
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [mul_zero]; exact le_max_right _ _

theorem highOnlyProfit_le {θ₁ q₁ s c : ℝ} (hq : 0 ≤ q₁) (p : ℝ) :
    highOnlyProfit θ₁ q₁ s c p ≤ v2High θ₁ q₁ s c := by
  unfold highOnlyProfit v2High
  split_ifs with h1
  · have : (p - c) * q₁ ≤ q₁ * (θ₁ * s - c) := by nlinarith
    exact this.trans (le_max_left _ _)
  · rw [mul_zero]; exact le_max_right _ _

/-- **Exercise 2.7 (i)**, `S₁` (Tirole, p. 121; Answers, p. 128). With full information, for
`1/3 ≤ q₁ ≤ 1/2`: the low-quality monopolist's best profit `1/2` is reached by selling to all at
`θ₀s₀ = 1/2`, and the high-quality monopolist's `3q₁/2` by selling to the `θ₁` consumers only at
`θ₁s₁ = 2`; for `1/3 < q₁ < 1/2` each strictly prefers this to the other option. -/
theorem exercise_2_7_i_S1 {q₁ : ℝ} (hq : 1 / 3 ≤ q₁) (hq' : q₁ ≤ 1 / 2) :
    (∀ p, twoTypeProfit 1 2 q₁ (1 / 2) 0 p ≤ twoTypeProfit 1 2 q₁ (1 / 2) 0 (1 / 2)) ∧
      twoTypeProfit 1 2 q₁ (1 / 2) 0 (1 / 2) = 1 / 2 ∧
      (∀ p, twoTypeProfit 1 2 q₁ 1 (1 / 2) p ≤ twoTypeProfit 1 2 q₁ 1 (1 / 2) 2) ∧
      twoTypeProfit 1 2 q₁ 1 (1 / 2) 2 = 3 * q₁ / 2 ∧
      (q₁ < 1 / 2 → twoTypeProfit 1 2 q₁ (1 / 2) 0 1 < twoTypeProfit 1 2 q₁ (1 / 2) 0 (1 / 2)) ∧
      (1 / 3 < q₁ → twoTypeProfit 1 2 q₁ 1 (1 / 2) 1 < twoTypeProfit 1 2 q₁ 1 (1 / 2) 2) := by
  have hq0 : 0 ≤ q₁ := by linarith
  have eL : twoTypeProfit 1 2 q₁ (1 / 2) 0 (1 / 2) = 1 / 2 := by norm_num [twoTypeProfit]
  have eH : twoTypeProfit 1 2 q₁ 1 (1 / 2) 2 = 3 * q₁ / 2 := by
    norm_num [twoTypeProfit]; ring
  refine ⟨fun p => ?_, eL, fun p => ?_, eH, fun h => ?_, fun h => ?_⟩
  · rw [eL]
    refine (twoTypeProfit_le hq0 p).trans ?_
    unfold v2All
    exact max_le (max_le (by norm_num) (by nlinarith)) (by norm_num)
  · rw [eH]
    refine (twoTypeProfit_le hq0 p).trans ?_
    unfold v2All
    exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)
  · rw [eL]; norm_num [twoTypeProfit]; linarith
  · rw [eH]; norm_num [twoTypeProfit]; linarith

/-- **Exercise 2.7 (i)**, `S₂` (Tirole, p. 121; Answers, p. 128). The conclusion is reversed: for
`0 < q₁ ≤ 1/3`, the low-quality monopolist sells only to the `θ₁` consumers (at `θ₁s₀ = 2`, profit
`q₁ > 0` versus `0` from selling to all) and the high-quality one sells to all at `θ₀s₁ = 2`
(profit `1 ≥ 3q₁`, strictly for `q₁ < 1/3`). -/
theorem exercise_2_7_i_S2 {q₁ : ℝ} (hq : 0 < q₁) (hq' : q₁ ≤ 1 / 3) :
    (∀ p, twoTypeProfit 1 2 q₁ 1 1 p ≤ twoTypeProfit 1 2 q₁ 1 1 2) ∧
      twoTypeProfit 1 2 q₁ 1 1 2 = q₁ ∧ twoTypeProfit 1 2 q₁ 1 1 1 < twoTypeProfit 1 2 q₁ 1 1 2 ∧
      (∀ p, twoTypeProfit 1 2 q₁ 2 1 p ≤ twoTypeProfit 1 2 q₁ 2 1 2) ∧
      twoTypeProfit 1 2 q₁ 2 1 2 = 1 ∧
      (q₁ < 1 / 3 → twoTypeProfit 1 2 q₁ 2 1 4 < twoTypeProfit 1 2 q₁ 2 1 2) := by
  have eL : twoTypeProfit 1 2 q₁ 1 1 2 = q₁ := by norm_num [twoTypeProfit]
  have eH : twoTypeProfit 1 2 q₁ 2 1 2 = 1 := by norm_num [twoTypeProfit]
  refine ⟨fun p => ?_, eL, by rw [eL]; norm_num [twoTypeProfit]; exact hq, fun p => ?_, eH,
    fun h => ?_⟩
  · rw [eL]
    refine (twoTypeProfit_le hq.le p).trans ?_
    unfold v2All
    exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)
  · rw [eH]
    refine (twoTypeProfit_le hq.le p).trans ?_
    unfold v2All
    exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)
  · rw [eH]; norm_num [twoTypeProfit]; linarith

/-! ### (ii) Revealing equilibria -/

/-- Period-1 profit at price `p` for unit cost `c`, when everybody buys (`all`) or only the `θ₁`
consumers buy. -/
noncomputable def period1 (q₁ p c : ℝ) (all : Bool) : ℝ := (p - c) * (if all then 1 else q₁)

/-- Period-2 profit: the full-information monopoly profit on the period-1 buyers. -/
noncomputable def period2 (θ₀ θ₁ q₁ s c : ℝ) (all : Bool) : ℝ :=
  if all then v2All θ₀ θ₁ q₁ s c else v2High θ₁ q₁ s c

/-- The payoff from a price `p` that consumers take as a signal of low quality `s₀`, for a
monopolist with true quality `s` and cost `c`: everybody buys if `p ≤ θ₀s₀`, the `θ₁` consumers if
`p ≤ θ₁s₀` (indifferent consumers buy, which favours the deviation). -/
noncomputable def devPayoff (θ₀ θ₁ q₁ δ s₀ s c p : ℝ) : ℝ :=
  if p ≤ θ₀ * s₀ then (p - c) + δ * v2All θ₀ θ₁ q₁ s c
  else if p ≤ θ₁ * s₀ then q₁ * (p - c) + δ * v2High θ₁ q₁ s c else 0

/-- Consumer `θ`'s purchase at price `p` of a good believed of quality `ŝ` is consistent: a buyer
has `θŝ ≥ p`, a non-buyer `θŝ ≤ p`. -/
def BuyConsistent (θ ŝ p : ℝ) (buys : Bool) : Prop := if buys then p ≤ θ * ŝ else θ * ŝ ≤ p

/-- A revealing equilibrium of Exercise 2.7 (ii): the high-quality monopolist charges `pH`, sold to
everybody iff `aH`; the low-quality one charges `pL ≠ pH`, sold to everybody iff `aL` (the `θ₁`
consumers always buy on the path). Consumers' purchases are consistent with the revealed quality;
neither type gains by mimicking the other; and every other price, which consumers take as a signal
of low quality, earns at most the equilibrium payoff. -/
structure IsTwoTypeSepEq (θ₀ θ₁ q₁ δ s₀ s₁ c₀ c₁ pH pL : ℝ) (aH aL : Bool) : Prop where
  ne : pH ≠ pL
  buyH₁ : pH ≤ θ₁ * s₁
  buyH₀ : BuyConsistent θ₀ s₁ pH aH
  buyL₁ : pL ≤ θ₁ * s₀
  buyL₀ : BuyConsistent θ₀ s₀ pL aL
  noMimicL : period1 q₁ pH c₀ aH + δ * period2 θ₀ θ₁ q₁ s₀ c₀ aH ≤
    period1 q₁ pL c₀ aL + δ * period2 θ₀ θ₁ q₁ s₀ c₀ aL
  noMimicH : period1 q₁ pL c₁ aL + δ * period2 θ₀ θ₁ q₁ s₁ c₁ aL ≤
    period1 q₁ pH c₁ aH + δ * period2 θ₀ θ₁ q₁ s₁ c₁ aH
  devH : ∀ p, p ≠ pH → p ≠ pL → devPayoff θ₀ θ₁ q₁ δ s₀ s₁ c₁ p ≤
    period1 q₁ pH c₁ aH + δ * period2 θ₀ θ₁ q₁ s₁ c₁ aH
  devL : ∀ p, p ≠ pH → p ≠ pL → devPayoff θ₀ θ₁ q₁ δ s₀ s₀ c₀ p ≤
    period1 q₁ pL c₀ aL + δ * period2 θ₀ θ₁ q₁ s₀ c₀ aL

/-- **Exercise 2.7 (ii)**, `S₁` (Tirole, p. 121; Answers, p. 128). Under `S₁` there is a revealing
equilibrium in which the high-quality monopolist charges `p₁ = θ₀s₁ = 1` and sells to the `θ₁`
consumers only (payoff `2q₁`), while the low-quality monopolist charges its full-information price
`θ₀s₀ = 1/2` to all (payoff `(θ₀s₀ − c₀)(1 + δ) = 1`): the high-quality monopolist charges the
higher
price. -/
theorem exercise_2_7_ii_S1 {q₁ : ℝ} (hq : 1 / 3 ≤ q₁) (hq' : q₁ ≤ 1 / 2) :
    IsTwoTypeSepEq 1 2 q₁ 1 (1 / 2) 1 0 (1 / 2) 1 (1 / 2) false true ∧ (1 / 2 : ℝ) < 1 := by
  have hq0 : 0 ≤ q₁ := by linarith
  have vAL : v2All 1 2 q₁ (1 / 2) 0 = 1 / 2 := by
    unfold v2All
    rw [max_eq_left (by nlinarith : q₁ * (2 * (1 / 2) - 0) ≤ 1 * (1 / 2) - 0),
      max_eq_left (by norm_num)]
    norm_num
  have vHL : v2High 2 q₁ (1 / 2) 0 = q₁ := by
    unfold v2High; rw [max_eq_left (by nlinarith)]; ring
  have vAH : v2All 1 2 q₁ 1 (1 / 2) = 3 * q₁ / 2 := by
    unfold v2All
    rw [max_eq_right (by nlinarith : 1 * 1 - 1 / 2 ≤ q₁ * (2 * 1 - 1 / 2)),
      max_eq_left (by nlinarith)]
    ring
  have vHH : v2High 2 q₁ 1 (1 / 2) = 3 * q₁ / 2 := by
    unfold v2High; rw [max_eq_left (by nlinarith)]; ring
  refine ⟨⟨by norm_num, by norm_num, by norm_num [BuyConsistent], by norm_num,
    by norm_num [BuyConsistent], ?_, ?_, fun p _ _ => ?_, fun p _ _ => ?_⟩, by norm_num⟩
  · simp only [period1, period2, Bool.false_eq_true, ↓reduceIte, vHL, vAL]; nlinarith
  · simp only [period1, period2, Bool.false_eq_true, ↓reduceIte, vHH, vAH]; nlinarith
  · simp only [devPayoff, period1, period2, Bool.false_eq_true, ↓reduceIte, vAH, vHH]
    split_ifs <;> nlinarith
  · simp only [devPayoff, period1, period2, ↓reduceIte, vAL, vHL]
    split_ifs <;> nlinarith

/-- **Exercise 2.7 (ii)**, `S₂` (Tirole, p. 121). Under `S₂` (with `0 < q₁ ≤ 1/3`) there is a
revealing equilibrium in which the high-quality monopolist charges `1 + q₁` to all consumers and the
low-quality one its full-information price `θ₁s₀ = 2` to the `θ₁` consumers: the high-quality
monopolist charges the lower price. -/
theorem exercise_2_7_ii_S2 {q₁ : ℝ} (hq : 0 < q₁) (hq' : q₁ ≤ 1 / 3) :
    IsTwoTypeSepEq 1 2 q₁ 1 1 2 1 1 (1 + q₁) 2 true false ∧ 1 + q₁ < 2 := by
  have vAL : v2All 1 2 q₁ 1 1 = q₁ := by
    unfold v2All
    rw [max_eq_right (by nlinarith : 1 * 1 - 1 ≤ q₁ * (2 * 1 - 1)), max_eq_left (by nlinarith)]
    ring
  have vHL : v2High 2 q₁ 1 1 = q₁ := by
    unfold v2High; rw [max_eq_left (by nlinarith)]; ring
  have vAH : v2All 1 2 q₁ 2 1 = 1 := by
    unfold v2All
    rw [max_eq_left (by nlinarith : q₁ * (2 * 2 - 1) ≤ 1 * 2 - 1), max_eq_left (by norm_num)]
    norm_num
  have vHH : v2High 2 q₁ 2 1 = 3 * q₁ := by
    unfold v2High; rw [max_eq_left (by nlinarith)]; ring
  refine ⟨⟨by intro h; linarith, by linarith, ?_, by norm_num, by norm_num [BuyConsistent], ?_, ?_,
    fun p _ _ => ?_, fun p _ _ => ?_⟩, by linarith⟩
  · simp only [BuyConsistent, ↓reduceIte]; linarith
  · simp only [period1, period2, Bool.false_eq_true, ↓reduceIte, vHL, vAL]; nlinarith
  · simp only [period1, period2, Bool.false_eq_true, ↓reduceIte, vHH, vAH]; nlinarith
  · simp only [devPayoff, period1, period2, ↓reduceIte, vAH, vHH]
    split_ifs <;> nlinarith
  · simp only [devPayoff, period1, period2, Bool.false_eq_true, ↓reduceIte, vAL, vHL]
    split_ifs <;> nlinarith

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Quality premia and bootstrap equilibria

Tirole, §2.6.2.1, pp. 122-123 (Klein–Leffler–Shapiro), with footnotes 48-50.

Identical consumers value quality `s ∈ {0, 1}` at `θs`; the monopolist chooses a price and a quality
every period, at unit cost `c₁` (high) or `c₀ < c₁` (low), and discounts with `δ = 1/(1 + r)`.
Consumers learn the quality chosen at `t` at the beginning of `t + 1`; the reputation `R_t` is the
last observed quality, `R₁ = 1`, and consumers expect `s_t = R_t` (they buy iff `p_t ≤ θR_t`).

* `kpPayoff`: the discounted profit of any plan over `T` periods. `claim_2_6_2_1_a`: if the
  no-milking condition `p₁ − c₁ ≥ r(c₁ − c₀)` and the no-rebuilding condition `p₁ − c₁ ≤ rc₁` hold
at
  `p₁ = θ`, no plan earns more than `V(R) = R(θ − c₁)(1 + r)/r` from reputation `R`, and the
  prescribed plan (high quality at `θ`, after a cut no sales) attains it; `claim_2_6_2_1_b` gives
the
  book's displays (`(p₁ − c₁)/(1 − δ) = ((1 + r)/r)(p₁ − c₁)`, the reputation rent `(p₁ − c₁)/r`).
* Necessity: milking (`claim_2_6_2_1_c`) and rebuilding (`claim_2_6_2_1_d`) are profitable when
  the respective conditions fail; and with consumers' expectations independent of the price, any
  prescribed price `p₁ < θ` is beaten by charging `θ` (`claim_2_6_2_1_e`): the premium price must be
  `θ` (docs/corrections.md).
* `claim_2_6_2_1_f`: the minimum premium `r(c₁ − c₀)` increases with the interest rate.
* `claim_2_6_2_1_g`: the bootstrap equilibrium in which consumers always expect low quality and
  nothing is sold.
* `claim_2_6_2_1_h`: with a finite horizon, in every Markov equilibrium with rational expectations
  consumers expect (and the monopolist produces) the lowest quality in every period: the lemons
  problem folds back.
* `claim_2_6_2_1_i`: with a probability `y` that the market disappears each period, the relevant
  discount factor is `(1 − y)/(1 + r)`.
-/

namespace TIO.ProductSelection

/-- Consumers buy at price `p` in reputation state `R` iff `p ≤ θR` (Tirole, p. 122). -/
def kpBuys (θ : ℝ) (R : Bool) (p : ℝ) : Prop := p ≤ qualValue θ R

open Classical in
/-- One-period profit of the action `a = (p, s)` in state `R`. -/
noncomputable def kpReward (θ c₀ c₁ : ℝ) (R : Bool) (a : ℝ × Bool) : ℝ :=
  if kpBuys θ R a.1 then a.1 - qualCost c₀ c₁ a.2 else 0

open Classical in
/-- Next reputation: the quality just observed if consumers bought, unchanged otherwise. -/
noncomputable def kpNext (θ : ℝ) (R : Bool) (a : ℝ × Bool) : Bool :=
  if kpBuys θ R a.1 then a.2 else R

/-- The reputation path of a plan `a : ℕ → ℝ × Bool` from `R₀`. -/
noncomputable def kpState (θ : ℝ) (R₀ : Bool) (a : ℕ → ℝ × Bool) : ℕ → Bool
  | 0 => R₀
  | n + 1 => kpNext θ (kpState θ R₀ a n) (a n)

/-- Discounted profit of a plan over the first `T` periods. -/
noncomputable def kpPayoff (θ c₀ c₁ δ : ℝ) (R₀ : Bool) (a : ℕ → ℝ × Bool) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, δ ^ t * kpReward θ c₀ c₁ (kpState θ R₀ a t) (a t)

/-- The equilibrium value `V(1) = (θ − c₁)/(1 − δ)`, `V(0) = 0`. -/
noncomputable def kpValue (θ c₁ δ : ℝ) (R : Bool) : ℝ := if R then (θ - c₁) / (1 - δ) else 0

/-- The Bellman inequality behind `claim_2_6_2_1_a`. -/
theorem kp_bellman {θ c₀ c₁ δ : ℝ} (hδ1 : δ < 1) (hc₀ : 0 ≤ c₀) (hθ : c₁ ≤ θ)
    (hmilk : (1 - δ) * (θ - c₀) ≤ θ - c₁) (hreb : δ * (θ - c₁) ≤ (1 - δ) * c₁)
    (R : Bool) (a : ℝ × Bool) :
    kpReward θ c₀ c₁ R a + δ * kpValue θ c₁ δ (kpNext θ R a) ≤ kpValue θ c₁ δ R := by
  have h1δ : 0 < 1 - δ := by linarith
  have hV : 0 ≤ (θ - c₁) / (1 - δ) := div_nonneg (by linarith) h1δ.le
  have hVeq : (θ - c₁) + δ * ((θ - c₁) / (1 - δ)) = (θ - c₁) / (1 - δ) := by
    field_simp; ring
  have hreb' : δ * ((θ - c₁) / (1 - δ)) ≤ c₁ := by
    rw [mul_div_assoc', div_le_iff₀ h1δ]; linarith
  have hmilk' : θ - c₀ ≤ (θ - c₁) / (1 - δ) := by
    rw [le_div_iff₀ h1δ]; nlinarith
  obtain ⟨p, s⟩ := a
  cases R
  · by_cases hb : p ≤ 0
    · cases s
      · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, qualCost, hb]; linarith
      · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, qualCost, hb]; linarith
    · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, hb]
  · by_cases hb : p ≤ θ
    · cases s
      · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, qualCost, hb]; linarith
      · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, qualCost, hb]; linarith
    · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, hb]; nlinarith

/-- **Claim** (Tirole, §2.6.2.1, pp. 122-123). With `0 < δ < 1`, `0 ≤ c₀`, `c₁ ≤ θ`, if neither
milking
(`(1 − δ)(θ − c₀) ≤ θ − c₁`) nor rebuilding (`δ(θ − c₁) ≤ (1 − δ)c₁`) pays at the premium price
`p₁ = θ`, then no plan earns more than `V(R₀)` over any horizon: the prescribed strategy is optimal
from every reputation, and the consumers' expectations `s_t = R_t` are fulfilled on the path. -/
theorem claim_2_6_2_1_a {θ c₀ c₁ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hc₀ : 0 ≤ c₀) (hθ : c₁ ≤ θ)
    (hmilk : (1 - δ) * (θ - c₀) ≤ θ - c₁) (hreb : δ * (θ - c₁) ≤ (1 - δ) * c₁)
    (R₀ : Bool) (a : ℕ → ℝ × Bool) (T : ℕ) :
    kpPayoff θ c₀ c₁ δ R₀ a T ≤ kpValue θ c₁ δ R₀ := by
  have hV : ∀ R, 0 ≤ kpValue θ c₁ δ R := by
    intro R; unfold kpValue; split_ifs
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have key : ∀ T, kpPayoff θ c₀ c₁ δ R₀ a T + δ ^ T * kpValue θ c₁ δ (kpState θ R₀ a T) ≤
      kpValue θ c₁ δ R₀ := by
    intro T
    induction T with
    | zero => simp [kpPayoff, kpState]
    | succ n ih =>
      have hb := kp_bellman hδ1 hc₀ hθ hmilk hreb (kpState θ R₀ a n) (a n)
      have hpow : 0 ≤ δ ^ n := pow_nonneg hδ.le n
      rw [kpPayoff, Finset.sum_range_succ, ← kpPayoff, kpState, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hb hpow]
  have := key T
  have : 0 ≤ δ ^ T * kpValue θ c₁ δ (kpState θ R₀ a T) := mul_nonneg (pow_nonneg hδ.le T) (hV _)
  linarith

/-- The prescribed plan: high quality at `θ` every period. -/
def kpPrescribed (θ : ℝ) : ℕ → ℝ × Bool := fun _ => (θ, true)

/-- **Claim** (Tirole, §2.6.2.1, p. 122). From a good reputation the prescribed plan earns
`(θ − c₁)(1 + δ + δ² + ⋯) = (θ − c₁)/(1 − δ)`: its `T`-period payoff is `(θ − c₁)(1 − δᵀ)/(1 − δ)`,
which tends to `V(1)`; with `δ = 1/(1 + r)` this is `((1 + r)/r)(p₁ − c₁)`, and the reputation rent
lost by cutting quality is `(p₁ − c₁)(δ + δ² + ⋯) = (p₁ − c₁)/r`. -/
theorem claim_2_6_2_1_b {θ c₀ c₁ r p₁ : ℝ} (hr : 0 < r) :
    (∀ T, kpPayoff θ c₀ c₁ (1 / (1 + r)) true (kpPrescribed θ) T =
      (θ - c₁) * (1 - (1 / (1 + r)) ^ T) / (1 - 1 / (1 + r))) ∧
      Filter.Tendsto (fun T => kpPayoff θ c₀ c₁ (1 / (1 + r)) true (kpPrescribed θ) T)
        Filter.atTop (nhds (kpValue θ c₁ (1 / (1 + r)) true)) ∧
      (p₁ - c₁) / (1 - 1 / (1 + r)) = (1 + r) / r * (p₁ - c₁) ∧
      ∑' t : ℕ, (p₁ - c₁) * (1 / (1 + r)) ^ (t + 1) = (p₁ - c₁) / r := by
  set δ := 1 / (1 + r) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδdef, div_lt_one (by linarith)]; linarith
  have h1δ : 1 - δ ≠ 0 := by linarith
  have hδ1' : δ - 1 ≠ 0 := by linarith
  have hr0 : r ≠ 0 := hr.ne'
  have h1r : 1 + r ≠ 0 := by linarith
  have hstate : ∀ t, kpState θ true (kpPrescribed θ) t = true := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      simp only [kpState, ih, kpNext, kpPrescribed, kpBuys, qualValue, ↓reduceIte, le_refl]
  have hpay : ∀ T, kpPayoff θ c₀ c₁ δ true (kpPrescribed θ) T =
      (θ - c₁) * (1 - δ ^ T) / (1 - δ) := by
    intro T
    have : ∀ t, δ ^ t * kpReward θ c₀ c₁ (kpState θ true (kpPrescribed θ) t) (kpPrescribed θ t) =
        (θ - c₁) * δ ^ t := by
      intro t
      simp only [hstate, kpReward, kpPrescribed, kpBuys, qualValue, qualCost, ↓reduceIte, le_refl]
      ring
    rw [kpPayoff, Finset.sum_congr rfl (fun t _ => this t), ← Finset.mul_sum,
      geom_sum_eq hδ1.ne]
    field_simp
    ring
  refine ⟨hpay, ?_, ?_, ?_⟩
  · simp only [hpay, kpValue, ↓reduceIte]
    have hlim : Filter.Tendsto (fun T : ℕ => (θ - c₁) * (1 - δ ^ T) / (1 - δ)) Filter.atTop
        (nhds ((θ - c₁) * (1 - 0) / (1 - δ))) :=
      ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1)).const_mul
        _).div_const _
    simpa using hlim
  · have e : (1 : ℝ) - 1 / (1 + r) = r / (1 + r) := by
      rw [eq_div_iff h1r, sub_mul, one_div_mul_cancel h1r]; ring
    rw [e, div_div_eq_mul_div]; ring
  · have hs : ∑' t : ℕ, δ ^ t = (1 - δ)⁻¹ := tsum_geometric_of_lt_one hδ0.le hδ1
    have : ∀ t : ℕ, (p₁ - c₁) * δ ^ (t + 1) = (p₁ - c₁) * δ * δ ^ t := by
      intro t; ring
    simp_rw [this]
    have e : (1 : ℝ) - 1 / (1 + r) = r / (1 + r) := by
      rw [eq_div_iff h1r, sub_mul, one_div_mul_cancel h1r]; ring
    rw [tsum_mul_left, hs, hδdef, e, inv_div]
    field_simp

/-- **Claim** (Tirole, §2.6.2.1, p. 122). A necessary condition: the "fly by night" strategy must be
unprofitable. If `((1 + r)/r)(θ − c₁) < θ − c₀`, i.e. `θ − c₁ < r(c₁ − c₀)`, cutting quality once
at the
premium price `θ` (and then selling nothing) beats the prescribed plan over long horizons. -/
theorem claim_2_6_2_1_c {θ c₀ c₁ r : ℝ} (hr : 0 < r) :
    ((1 + r) / r * (θ - c₁) < θ - c₀ ↔ θ - c₁ < r * (c₁ - c₀)) ∧
      kpPayoff θ c₀ c₁ (1 / (1 + r)) true (fun t => if t = 0 then (θ, false) else (1, false)) 1 =
        θ - c₀ := by
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
    constructor <;> intro h <;> nlinarith
  · simp [kpPayoff, kpState, kpReward, kpBuys, qualValue, qualCost]

/-- **Claim** (Tirole, §2.6.2.1, p. 123). The monopolist must not want to rebuild a lost reputation:
selling one period at a zero price with high quality costs `c₁` and brings back the reputation rent
`(p₁ − c₁)/r`; this is unprofitable iff `p₁ − c₁ ≤ rc₁` (and the book adds `p₁ ≤ θ`). In terms of
the
discount factor: `δ(θ − c₁) ≤ (1 − δ)c₁` iff `θ − c₁ ≤ rc₁`. -/
theorem claim_2_6_2_1_d {θ c₁ r p₁ : ℝ} (hr : 0 < r) :
    (-c₁ + (p₁ - c₁) / r ≤ 0 ↔ p₁ - c₁ ≤ r * c₁) ∧
      (1 / (1 + r) * (θ - c₁) ≤ (1 - 1 / (1 + r)) * c₁ ↔ θ - c₁ ≤ r * c₁) := by
  have h1r : 0 < 1 + r := by linarith
  refine ⟨?_, ?_⟩
  · rw [neg_add_le_iff_le_add, add_zero, div_le_iff₀ hr]
    constructor <;> intro h <;> linarith
  · have e : (1 - 1 / (1 + r)) * c₁ = r * c₁ / (1 + r) := by field_simp; ring
    rw [e, one_div_mul_eq_div, div_le_div_iff_of_pos_right h1r]

/-- **Claim** (Tirole, §2.6.2.1, p. 122). With consumers' expectations `s_t = R_t` independent of
the
price, a prescribed premium price `p₁ < θ` cannot be part of an equilibrium: charging `θ` with high
quality in the first period, and following the prescribed plan afterwards, earns strictly more
(`θ − p₁` more) over every horizon. -/
theorem claim_2_6_2_1_e {θ c₀ c₁ δ p₁ : ℝ} (hp : p₁ < θ) (hp' : p₁ ≤ θ) (T : ℕ) :
    kpPayoff θ c₀ c₁ δ true (fun t => if t = 0 then (θ, true) else (p₁, true)) (T + 1) =
      kpPayoff θ c₀ c₁ δ true (fun _ => (p₁, true)) (T + 1) + (θ - p₁) ∧ 0 < θ - p₁ := by
  refine ⟨?_, by linarith⟩
  have hs1 : ∀ t, kpState θ true (fun t => if t = 0 then (θ, true) else (p₁, true)) t = true := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      simp only [kpState, ih, kpNext, kpBuys, qualValue, ↓reduceIte]
      split_ifs <;> simp_all
  have hs2 : ∀ t, kpState θ true (fun _ => (p₁, true)) t = true := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih => simp only [kpState, ih, kpNext, kpBuys, qualValue, ↓reduceIte, hp']
  unfold kpPayoff
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun t => δ ^ t * kpReward θ c₀ c₁ _ _)]
  simp only [hs1, hs2, kpReward, kpBuys, qualValue, qualCost, ↓reduceIte, hp', le_refl,
    Nat.add_one_ne_zero, pow_zero, one_mul]
  ring

/-- **Claim** (Tirole, §2.6.2.1, p. 123). The minimum quality premium `r(c₁ − c₀)` increases with
the
rate of interest per period. -/
theorem claim_2_6_2_1_f {c₀ c₁ : ℝ} (hc : c₀ < c₁) : StrictMono (fun r : ℝ => r * (c₁ - c₀)) :=
  fun _ _ h => mul_lt_mul_of_pos_right h (by linarith)

/-- **Claim** (Tirole, §2.6.2.1, p. 123): the bootstrap equilibrium. If consumers believe the
monopolist will supply the low quality whatever the past (they buy only at `p ≤ 0`), no plan earns
more than `0` (with `c₀ ≥ 0`), which is earned by never selling: the monopolist has no incentive to
sustain quality and the expectations are fulfilled. -/
theorem claim_2_6_2_1_g {θ c₀ c₁ δ : ℝ} (hδ : 0 ≤ δ) (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (a : ℕ → ℝ × Bool) (T : ℕ) :
    ∑ t ∈ Finset.range T, δ ^ t * kpReward θ c₀ c₁ false (a t) ≤ 0 := by
  apply Finset.sum_nonpos
  intro t _
  apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hδ t)
  unfold kpReward kpBuys qualValue
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h1
  · unfold qualCost; split_ifs <;> linarith
  · exact le_rfl

/-- The monopolist's value with `n` periods to go in a finite-horizon economy where consumers
expect quality `e n R` in state `R` (they pay up to `θ` if `e n R`, else `0`): the best of not
selling and selling at the highest acceptable price with either quality. -/
noncomputable def fhValue (θ c₀ c₁ δ : ℝ) (e : ℕ → Bool → Bool) : ℕ → Bool → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun R =>
      max (δ * fhValue θ c₀ c₁ δ e n R)
        (max (qualValue θ (e (n + 1) R) - c₁ + δ * fhValue θ c₀ c₁ δ e n true)
          (qualValue θ (e (n + 1) R) - c₀ + δ * fhValue θ c₀ c₁ δ e n false))

/-- Rational expectations in the finite-horizon game: consumers expect high quality with `n` periods
to go in state `R` only if selling the high quality there is optimal for the monopolist. -/
def FHRational (θ c₀ c₁ δ : ℝ) (e : ℕ → Bool → Bool) (T : ℕ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ T → ∀ R, e n R = true →
    qualValue θ true - c₁ + δ * fhValue θ c₀ c₁ δ e (n - 1) true = fhValue θ c₀ c₁ δ e n R

/-- **Claim** (Tirole, §2.6.2.1, p. 123). With a finite horizon `T` the monopolist has a dominant
strategy in the last period, the lowest quality, so consumers expect it whatever the past; quality
at `T` does not depend on what happens at `T − 1`, so the decision at `T − 1` is again the
one-period one, and so on: by backward induction, in every (Markov) equilibrium with rational
expectations consumers expect the lowest quality in every period, and the value does not depend on
reputation. -/
theorem claim_2_6_2_1_h {θ c₀ c₁ δ : ℝ} (hc : c₀ < c₁) {e : ℕ → Bool → Bool} {T : ℕ}
    (he : FHRational θ c₀ c₁ δ e T) :
    ∀ n, n ≤ T → (∀ R, 1 ≤ n → e n R = false) ∧
      fhValue θ c₀ c₁ δ e n true = fhValue θ c₀ c₁ δ e n false := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ h => absurd h (by norm_num), rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨-, hv⟩ := ih (by omega)
    have hfalse : ∀ R, e (m + 1) R = false := by
      intro R
      by_contra hR
      have hR' : e (m + 1) R = true := by simpa using hR
      have h := he (m + 1) (by omega) hm R hR'
      simp only [Nat.add_sub_cancel] at h
      have hle : qualValue θ (e (m + 1) R) - c₀ + δ * fhValue θ c₀ c₁ δ e m false ≤
          fhValue θ c₀ c₁ δ e (m + 1) R := by
        simp only [fhValue]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      rw [← h, hR', hv] at hle
      linarith
    refine ⟨fun R _ => hfalse R, ?_⟩
    simp only [fhValue, hfalse, hv]

/-- **Claim** (Tirole, §2.6.2.1, p. 123). If the market disappears with probability `y ∈ (0, 1)`
each
period, the expected discounted value of a flow `π` is `π/(1 − δ)` with the modified discount factor
`δ = (1/(1 + r))(1 − y)`. -/
theorem claim_2_6_2_1_i {r y π' : ℝ} (hr : 0 < r) (hy : 0 < y) (hy1 : y < 1) :
    ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - y) ^ t * π' = π' / (1 - 1 / (1 + r) * (1 - y)) := by
  have hδ0 : 0 ≤ 1 / (1 + r) * (1 - y) := by
    apply mul_nonneg (by positivity) (by linarith)
  have hδ1 : 1 / (1 + r) * (1 - y) < 1 := by
    have : 1 / (1 + r) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  have : ∀ t : ℕ, (1 / (1 + r)) ^ t * (1 - y) ^ t * π' = π' * (1 / (1 + r) * (1 - y)) ^ t := by
    intro t; rw [mul_pow]; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1]
  ring

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Asymmetric information and reputation: the two-period model

Tirole, §2.6.2.2, pp. 123-125, with footnote 54 and Exercise 2.8 (Answers, p. 128).

Two periods, qualities `s ∈ {0, 1}` at unit costs `c₁ > c₀ ≥ 0`, identical consumers with per-period
utility `θs_t − p_t`, `θ > c₁`. The monopolist is honest (always high quality) with probability
`x₁ ∈ (0, 1)`, dishonest otherwise; the dishonest one supplies the low quality in period 2. If the
product is bought in period 1, the dishonest monopolist supplies the high quality with probability
`α`; consumers who observe the high quality hold the posterior `x₂ = x₁/(x₁ + (1 − x₁)α)` and pay
`θx₂` in period 2, so the dishonest monopolist's gain from high quality is
`δ·max(θx₂ − c₀, 0) − (c₁ − c₀)` (`repGain`).

* `claim_2_6_2_2_a`: if `c₁ − c₀ > δ(θ − c₀)` the low quality is dominant (`α = 0`) and the
first-period
  price is `θx₁`.
* `claim_2_6_2_2_b`: if `c₁ − c₀ < δ(θx₁ − c₀)` the unique equilibrium has `α = 1` (investment in
  reputation) and first-period price `θ`.
* `claim_2_6_2_2_c` and Exercise 2.8: if `δ(θ − c₀) > c₁ − c₀ > δ(θx₁ − c₀)` the unique equilibrium
has
  the dishonest monopolist randomise with
  `α = x₁[δ(θ − c₀) − (c₁ − c₀)]/((1 − x₁)(c₁ − c₀ + δc₀))`, the posterior solving
  `c₁ − c₀ = δ(θx₂ − c₀)`, and the price `θ[x₁ + (1 − x₁)α]`; `exercise_2_8_limit`: `α → 0` as `x₁
→ 0`.
* `claim_2_6_2_2_d`: the equilibrium probability is `α = min(1, max(0, α*))` in all three regimes,
and
  the first-period price decreases with the cost saving `c₁ − c₀`.
-/

namespace TIO.ProductSelection

/-- Posterior probability of honesty after observing high quality: `x₁/(x₁ + (1 − x₁)α)`. -/
noncomputable def repPosterior (x₁ α : ℝ) : ℝ := x₁ / (x₁ + (1 - x₁) * α)

/-- The dishonest monopolist's gain from supplying the high quality in period 1:
`δ·max(θx₂ − c₀, 0) − (c₁ − c₀)` (a low quality reveals dishonesty and yields `0` in period 2). -/
noncomputable def repGain (θ c₀ c₁ δ x₁ α : ℝ) : ℝ :=
  δ * max (θ * repPosterior x₁ α - c₀) 0 - (c₁ - c₀)

/-- An equilibrium mixing probability: `α ∈ [0, 1]`, and the dishonest monopolist mixes only when
indifferent. -/
def IsRepEq (θ c₀ c₁ δ x₁ α : ℝ) : Prop :=
  α ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < repGain θ c₀ c₁ δ x₁ α → α = 1) ∧
    (repGain θ c₀ c₁ δ x₁ α < 0 → α = 0)

/-- The first-period price `E(θs₁) = θ[x₁ + (1 − x₁)α]`. -/
def repPrice (θ x₁ α : ℝ) : ℝ := θ * (x₁ + (1 - x₁) * α)

/-- The closed-form mixing probability of Exercise 2.8. -/
noncomputable def repAlpha (θ c₀ c₁ δ x₁ : ℝ) : ℝ :=
  x₁ * (δ * (θ - c₀) - (c₁ - c₀)) / ((1 - x₁) * (c₁ - c₀ + δ * c₀))

theorem repPosterior_mem {x₁ α : ℝ} (hx : 0 < x₁) (hx1 : x₁ < 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    x₁ ≤ repPosterior x₁ α ∧ repPosterior x₁ α ≤ 1 := by
  have hd : 0 < x₁ + (1 - x₁) * α := by nlinarith [hα.1]
  unfold repPosterior
  constructor
  · rw [le_div_iff₀ hd]
    have : x₁ + (1 - x₁) * α ≤ 1 := by nlinarith [hα.2, hα.1]
    exact mul_le_of_le_one_right hx.le this
  · rw [div_le_one hd]; nlinarith [hα.1]

/-- **Claim** (Tirole, §2.6.2.2, p. 125). If `c₁ − c₀ > δ(θ − c₀)` the dishonest monopolist has a
dominant strategy, the low quality in the first period: in every equilibrium `α = 0`, and the
first-period price is `θx₁`. -/
theorem claim_2_6_2_2_a {θ c₀ c₁ δ x₁ α : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ < c₁) (hδ : 0 ≤ δ)
    (hx : 0 < x₁) (hx1 : x₁ < 1) (hdom : δ * (θ - c₀) < c₁ - c₀) :
    (∀ a ∈ Set.Icc (0 : ℝ) 1, repGain θ c₀ c₁ δ x₁ a < 0) ∧
      (IsRepEq θ c₀ c₁ δ x₁ α ↔ α = 0) ∧ repPrice θ x₁ 0 = θ * x₁ := by
  have hbound : δ * max (θ - c₀) 0 < c₁ - c₀ := by
    rcases le_total c₀ θ with h | h
    · rw [max_eq_left (by linarith)]; exact hdom
    · rw [max_eq_right (by linarith), mul_zero]; linarith
  have hneg : ∀ a ∈ Set.Icc (0 : ℝ) 1, repGain θ c₀ c₁ δ x₁ a < 0 := by
    intro a ha
    have hp := (repPosterior_mem hx hx1 ha).2
    have hp0 : 0 ≤ repPosterior x₁ a := hx.le.trans (repPosterior_mem hx hx1 ha).1
    have : max (θ * repPosterior x₁ a - c₀) 0 ≤ max (θ - c₀) 0 := by
      rcases le_total 0 θ with h | h
      · exact max_le_max (by nlinarith) le_rfl
      · exact max_le (le_max_of_le_right (by nlinarith)) (le_max_right _ _)
    unfold repGain
    nlinarith [mul_le_mul_of_nonneg_left this hδ]
  refine ⟨hneg, ⟨fun h => h.2.2 (hneg α h.1), fun h => ?_⟩, by simp [repPrice]⟩
  subst h
  refine ⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h (not_lt.2 (hneg 0 ⟨le_rfl, zero_le_one⟩).le),
    fun _ => rfl⟩

/-- **Claim** (Tirole, §2.6.2.2, p. 125): investment in reputation. If `c₁ − c₀ < δ(θx₁ − c₀)` the
unique equilibrium has both types supply the high quality (`α = 1`): the posterior is still `x₁`,
consumers pay `θx₁` in period 2, which makes the high quality worthwhile; the first-period price
is `θ`. -/
theorem claim_2_6_2_2_b {θ c₀ c₁ δ x₁ α : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hx : 0 < x₁)
    (hx1 : x₁ < 1) (hpool : c₁ - c₀ < δ * (θ * x₁ - c₀)) :
    (∀ a ∈ Set.Icc (0 : ℝ) 1, 0 < repGain θ c₀ c₁ δ x₁ a) ∧
      (IsRepEq θ c₀ c₁ δ x₁ α ↔ α = 1) ∧ repPrice θ x₁ 1 = θ ∧
      repPosterior x₁ 1 = x₁ := by
  have hpos : ∀ a ∈ Set.Icc (0 : ℝ) 1, 0 < repGain θ c₀ c₁ δ x₁ a := by
    intro a ha
    have hp := (repPosterior_mem hx hx1 ha).1
    have : θ * x₁ - c₀ ≤ max (θ * repPosterior x₁ a - c₀) 0 :=
      le_max_of_le_left (by nlinarith)
    unfold repGain
    nlinarith [mul_le_mul_of_nonneg_left this hδ]
  refine ⟨hpos, ⟨fun h => h.2.1 (hpos α h.1), fun h => ?_⟩, by simp [repPrice],
    by simp [repPosterior]⟩
  subst h
  exact ⟨⟨zero_le_one, le_rfl⟩, fun _ => rfl,
    fun h => absurd h (not_lt.2 (hpos 1 ⟨zero_le_one, le_rfl⟩).le)⟩

/-- **Claim** (Tirole, §2.6.2.2, p. 125) and **Exercise 2.8** (Answers, p. 128). If
`δ(θ − c₀) > c₁ − c₀ > δ(θx₁ − c₀)`, the unique equilibrium has the dishonest monopolist randomise
between the high and the low quality: it chooses the high quality with probability
`α = x₁[δ(θ − c₀) − (c₁ − c₀)]/((1 − x₁)(c₁ − c₀ + δc₀)) ∈ (0, 1)`, the posterior `x₂` satisfying
the
indifference `c₁ − c₀ = δ(θx₂ − c₀)`; consumers pay `θ[x₁ + (1 − x₁)α]` in period 1. -/
theorem claim_2_6_2_2_c {θ c₀ c₁ δ x₁ α : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ < c₁) (hδ : 0 < δ)
    (hx : 0 < x₁) (hx1 : x₁ < 1) (hhi : c₁ - c₀ < δ * (θ - c₀))
    (hlo : δ * (θ * x₁ - c₀) < c₁ - c₀) :
    (IsRepEq θ c₀ c₁ δ x₁ α ↔ α = repAlpha θ c₀ c₁ δ x₁) ∧
      0 < repAlpha θ c₀ c₁ δ x₁ ∧ repAlpha θ c₀ c₁ δ x₁ < 1 ∧
      c₁ - c₀ = δ * (θ * repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) - c₀) := by
  have hD : 0 < c₁ - c₀ + δ * c₀ := by nlinarith
  have hd : 0 < (1 - x₁) * (c₁ - c₀ + δ * c₀) := mul_pos (by linarith) hD
  have hθ : 0 < θ := by nlinarith
  have hA0 : 0 < repAlpha θ c₀ c₁ δ x₁ := div_pos (mul_pos hx (by linarith)) hd
  have hA1 : repAlpha θ c₀ c₁ δ x₁ < 1 := by
    unfold repAlpha
    rw [div_lt_one hd]
    nlinarith
  -- the posterior after high quality at `α*`
  have hpost : repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) = (c₁ - c₀ + δ * c₀) / (δ * θ) := by
    have h1x : 1 - x₁ ≠ 0 := by linarith
    have e1 : (1 - x₁) * repAlpha θ c₀ c₁ δ x₁ =
        x₁ * (δ * (θ - c₀) - (c₁ - c₀)) / (c₁ - c₀ + δ * c₀) := by
      unfold repAlpha
      rw [mul_div_assoc', div_eq_div_iff hd.ne' hD.ne']
      ring
    have e2 : x₁ + (1 - x₁) * repAlpha θ c₀ c₁ δ x₁ = x₁ * (δ * θ) / (c₁ - c₀ + δ * c₀) := by
      rw [e1, eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']
      ring
    unfold repPosterior
    rw [e2, div_div_eq_mul_div, mul_div_mul_left _ _ hx.ne']
  have hind : c₁ - c₀ = δ * (θ * repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) - c₀) := by
    rw [hpost]; field_simp; ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hA0, hA1, hind⟩
  · obtain ⟨hmem, h1, h0⟩ := h
    -- `α = 0` would make the high quality strictly profitable, `α = 1` strictly unprofitable
    have hα0 : α ≠ 0 := by
      intro h'
      have : 0 < repGain θ c₀ c₁ δ x₁ α := by
        rw [h']
        simp only [repGain, repPosterior, mul_zero, add_zero, div_self hx.ne', mul_one]
        have : c₀ < θ := by
          by_contra hcon; push Not at hcon; nlinarith
        rw [max_eq_left (by linarith)]
        linarith
      have := h1 this
      linarith
    have hα1 : α ≠ 1 := by
      intro h'
      have : repGain θ c₀ c₁ δ x₁ α < 0 := by
        rw [h']
        simp only [repGain, repPosterior, mul_one]
        rw [show x₁ + (1 - x₁) = 1 by ring, div_one]
        rcases le_total (θ * x₁ - c₀) 0 with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      have := h0 this
      linarith
    -- hence indifference
    have hg : repGain θ c₀ c₁ δ x₁ α = 0 := by
      rcases lt_trichotomy (repGain θ c₀ c₁ δ x₁ α) 0 with hl | he | hg
      · exact absurd (h0 hl) hα0
      · exact he
      · exact absurd (h1 hg) hα1
    have hαpos : 0 < α := lt_of_le_of_ne hmem.1 (Ne.symm hα0)
    have hden : 0 < x₁ + (1 - x₁) * α := by nlinarith [hmem.2]
    unfold repGain at hg
    have hmax : max (θ * repPosterior x₁ α - c₀) 0 = θ * repPosterior x₁ α - c₀ := by
      rcases le_total (θ * repPosterior x₁ α - c₀) 0 with hle | hle
      · rw [max_eq_right hle] at hg; linarith
      · exact max_eq_left hle
    rw [hmax] at hg
    unfold repPosterior at hg
    unfold repAlpha
    rw [eq_div_iff hd.ne']
    field_simp at hg
    nlinarith
  · subst h
    have hval : max (θ * repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) - c₀) 0 = (c₁ - c₀) / δ := by
      have e : θ * repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) - c₀ = (c₁ - c₀) / δ := by
        rw [hind]; field_simp
      rw [e, max_eq_left (div_nonneg (by linarith) hδ.le)]
    have hg : repGain θ c₀ c₁ δ x₁ (repAlpha θ c₀ c₁ δ x₁) = 0 := by
      unfold repGain; rw [hval]; field_simp; ring
    refine ⟨⟨hA0.le, hA1.le⟩, fun h => ?_, fun h => ?_⟩ <;> linarith

/-- **Exercise 2.8** (Tirole, p. 125): "note that `lim_{x₁→0} α = 0`. Interpret." When the initial
probability of honesty is small, the dishonest type cannot choose the high quality with
non-negligible probability: otherwise consumers would put most of the weight on him, lowering the
benefits from reputation. -/
theorem exercise_2_8_limit {θ c₀ c₁ δ : ℝ} (hD : 0 < c₁ - c₀ + δ * c₀) :
    Filter.Tendsto (repAlpha θ c₀ c₁ δ) (nhds 0) (nhds 0) := by
  have hc : ContinuousAt (repAlpha θ c₀ c₁ δ) 0 := by
    unfold repAlpha
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [sub_zero, one_mul]; exact hD.ne'
  have h0 : repAlpha θ c₀ c₁ δ 0 = 0 := by simp [repAlpha]
  have := hc.tendsto
  rwa [h0] at this

/-- The equilibrium probability `min(1, max(0, α*))` of the three regimes. -/
noncomputable def repAlphaClamp (θ c₀ c₁ δ x₁ : ℝ) : ℝ := min 1 (max 0 (repAlpha θ c₀ c₁ δ x₁))

/-- **Claim** (Tirole, §2.6.2.2, p. 125). Outside the borderline cases, the equilibrium probability
of high quality is `min(1, max(0, α*))` in all three regimes; as `α*` decreases with the cost saving
`c₁ − c₀ > 0`, the first-period price `θ[x₁ + (1 − x₁)α]` decreases with it: the higher the
incentive
to keep a reputation, the higher the first-period price. -/
theorem claim_2_6_2_2_d {θ c₀ δ x₁ : ℝ} (hθ : 0 < θ) (hc₀ : 0 ≤ c₀) (hδ : 0 < δ)
    (hx : 0 < x₁) (hx1 : x₁ < 1) :
    AntitoneOn (fun c₁ => repPrice θ x₁ (repAlphaClamp θ c₀ c₁ δ x₁)) (Set.Ioi c₀) ∧
      ∀ c₁ α, c₀ < c₁ → c₁ - c₀ ≠ δ * (θ - c₀) → c₁ - c₀ ≠ δ * (θ * x₁ - c₀) →
        IsRepEq θ c₀ c₁ δ x₁ α → α = repAlphaClamp θ c₀ c₁ δ x₁ := by
  have hx1' : 0 < 1 - x₁ := by linarith
  have hanti : AntitoneOn (fun c₁ => repAlpha θ c₀ c₁ δ x₁) (Set.Ioi c₀) := by
    intro a ha b hb hab
    simp only [repAlpha]
    have ha' : 0 < a - c₀ + δ * c₀ := by have := ha.out; nlinarith
    have hb' : 0 < b - c₀ + δ * c₀ := by have := hb.out; nlinarith
    rw [div_le_div_iff₀ (mul_pos hx1' hb') (mul_pos hx1' ha')]
    have key : x₁ * (δ * (θ - c₀) - (a - c₀)) * ((1 - x₁) * (b - c₀ + δ * c₀)) -
        x₁ * (δ * (θ - c₀) - (b - c₀)) * ((1 - x₁) * (a - c₀ + δ * c₀)) =
        x₁ * (1 - x₁) * (δ * θ) * (b - a) := by ring
    have : 0 ≤ x₁ * (1 - x₁) * (δ * θ) * (b - a) :=
      mul_nonneg (mul_nonneg (mul_pos hx hx1').le (mul_pos hδ hθ).le) (sub_nonneg.2 hab)
    linarith
  refine ⟨fun a ha b hb hab => ?_, fun c₁ α hc hne1 hne2 heq => ?_⟩
  · simp only [repPrice, repAlphaClamp]
    have := hanti ha hb hab
    have : min 1 (max 0 (repAlpha θ c₀ b δ x₁)) ≤ min 1 (max 0 (repAlpha θ c₀ a δ x₁)) :=
      min_le_min le_rfl (max_le_max le_rfl this)
    apply mul_le_mul_of_nonneg_left _ hθ.le
    linarith [mul_le_mul_of_nonneg_left this hx1'.le]
  · have hD : 0 < c₁ - c₀ + δ * c₀ := by nlinarith
    have hd : 0 < (1 - x₁) * (c₁ - c₀ + δ * c₀) := mul_pos hx1' hD
    rcases lt_or_gt_of_ne hne1 with h1 | h1
    · rcases lt_or_gt_of_ne hne2 with h2 | h2
      · -- `c₁ − c₀ < δ(θx₁ − c₀)`: `α = 1` and `α* ≥ 1`
        have := (claim_2_6_2_2_b hθ.le hδ.le hx hx1 h2).2.1.1 heq
        rw [this, repAlphaClamp, min_eq_left]
        apply le_max_of_le_right
        unfold repAlpha
        rw [le_div_iff₀ hd]
        have key : x₁ * (δ * (θ - c₀) - (c₁ - c₀)) - 1 * ((1 - x₁) * (c₁ - c₀ + δ * c₀)) =
            δ * (θ * x₁ - c₀) - (c₁ - c₀) := by ring
        linarith
      · -- the mixing regime
        have hcc := claim_2_6_2_2_c (α := α) hc₀ hc hδ hx hx1 h1 h2
        rw [hcc.1.1 heq, repAlphaClamp, max_eq_right hcc.2.1.le, min_eq_right hcc.2.2.1.le]
    · -- `c₁ − c₀ > δ(θ − c₀)`: `α = 0` and `α* ≤ 0`
      have := (claim_2_6_2_2_a (α := α) hc₀ hc hδ.le hx hx1 h1).2.1.1 heq
      rw [this, repAlphaClamp, max_eq_left, min_eq_right zero_le_one]
      unfold repAlpha
      apply div_nonpos_of_nonpos_of_nonneg _ hd.le
      nlinarith

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 2.9: reputation in the `T`-period model

Tirole, Exercise 2.9, p. 126 (Answers, pp. 128-129), and the discussion on pp. 125-126.

The two-period model of §2.6.2.2 repeated `T` periods, with equilibria in which prices do not act
as signals. With `m` periods still to come after the current one and belief `x` that the monopolist
is honest, a dishonest monopolist choosing the high quality with probability `α` faces the price
`θρ`, `ρ = x + (1 − x)α`, and the posterior `x/ρ` after a high quality. The low quality reveals
dishonesty and yields `θρ − c₀` and nothing afterwards; the high quality yields
`θρ − c₁ + δV_{m−1}(x/ρ)` (`kmrwLow`, `kmrwHigh`). `KMRWEq` collects the equilibrium conditions
(mixing only when indifferent, `V` the value).

* `exercise_2_9_K`: `K = θδ/(c₁ − c₀ + δc₀) ≤ 1` iff `δ(θ − c₀) ≤ c₁ − c₀`.
* `exercise_2_9_reveal`: if `K ≤ 1`, every equilibrium has the dishonest monopolist supply the low
  quality in every period whatever the belief (the type is revealed in the first period), with value
  `θx − c₀`; `exercise_2_9_reveal_exists`: this equilibrium exists.
* `exercise_2_9_pool`: if `K > 1`, the profile built by backward induction in the Answers is an
  equilibrium: with `m` periods to come the dishonest monopolist pools (supplies the high quality
  with probability one) iff `x ≥ x̄ = 1/K^m`, and is otherwise semi-revealing, with value
  `θK^m x − c₀`. With `m = T − t` this is the book's cutoff `x̄_t = 1/K^{T−t}`.
* `exercise_2_9_long`: `x̄ → 0` as the horizon grows; for any initial belief `x₁ > 0` and any `t`,
if
  `T` is large enough, beliefs stay in the pooling region up to `t`, so the dishonest monopolist
  supplies the high quality with probability one at least until `t`.
-/

namespace TIO.ProductSelection

/-- The payoff from the low quality: `θρ − c₀` and `0` afterwards. -/
def kmrwLow (θ c₀ x a : ℝ) : ℝ := θ * (x + (1 - x) * a) - c₀

/-- The payoff from the high quality: `θρ − c₁ + δW`, with `W` the continuation value at the
posterior. -/
def kmrwHigh (θ c₁ δ x a W : ℝ) : ℝ := θ * (x + (1 - x) * a) - c₁ + δ * W

/-- The continuation value after a high quality: `0` in the last period, `V_{m−1}(x/ρ)` before. -/
noncomputable def kmrwCont (V : ℕ → ℝ → ℝ) (m : ℕ) (x a : ℝ) : ℝ :=
  if m = 0 then 0 else V (m - 1) (x / (x + (1 - x) * a))

/-- A (Markov) equilibrium of the `T`-period reputation game: for every number `m` of periods to
come and belief `x ∈ (0, 1]`, the dishonest monopolist's probability of high quality `α m x` is in
`[0, 1]`, it mixes only between best replies, and `V m x` is its value. -/
def KMRWEq (θ c₀ c₁ δ : ℝ) (α V : ℕ → ℝ → ℝ) : Prop :=
  ∀ m x, x ∈ Set.Ioc (0 : ℝ) 1 →
    α m x ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < α m x → kmrwLow θ c₀ x (α m x) ≤ kmrwHigh θ c₁ δ x (α m x) (kmrwCont V m x (α m x))) ∧
      (α m x < 1 → kmrwHigh θ c₁ δ x (α m x) (kmrwCont V m x (α m x)) ≤ kmrwLow θ c₀ x (α m x)) ∧
      V m x = max (kmrwLow θ c₀ x (α m x)) (kmrwHigh θ c₁ δ x (α m x) (kmrwCont V m x (α m x)))

/-- `K = θδ/(c₁ − c₀ + δc₀)` (Tirole, Exercise 2.9, p. 126). -/
noncomputable def kmrwK (θ c₀ c₁ δ : ℝ) : ℝ := θ * δ / (c₁ - c₀ + δ * c₀)

/-- **Exercise 2.9** (Tirole, p. 126): `K ≤ 1` iff `δ(θ − c₀) ≤ c₁ − c₀` (the condition under which
the two-period model has no investment in reputation). -/
theorem exercise_2_9_K {θ c₀ c₁ δ : ℝ} (hD : 0 < c₁ - c₀ + δ * c₀) :
    kmrwK θ c₀ c₁ δ ≤ 1 ↔ δ * (θ - c₀) ≤ c₁ - c₀ := by
  unfold kmrwK
  rw [div_le_one hD]
  constructor <;> intro h <;> linarith

/-- **Exercise 2.9** (Tirole, p. 126; Answers, p. 128): if `K ≤ 1` the equilibrium behaviour reveals
the monopolist's type in the first period. In every equilibrium the dishonest monopolist supplies
the low quality with probability one in every period and for every belief `x ∈ (0, 1)`, and its
value is `θx − c₀`. -/
theorem exercise_2_9_reveal {θ c₀ c₁ δ : ℝ} (hθ : 0 < θ) (hc : c₀ < c₁) (hδ : 0 < δ)
    (hK : δ * (θ - c₀) ≤ c₁ - c₀) {α V : ℕ → ℝ → ℝ} (he : KMRWEq θ c₀ c₁ δ α V) :
    ∀ m, (∀ x ∈ Set.Ioo (0 : ℝ) 1, α m x = 0) ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, V m x = θ * x - c₀ := by
  intro m
  induction m with
  | zero =>
    have hα : ∀ x ∈ Set.Ioc (0 : ℝ) 1, α 0 x = 0 := by
      intro x hx
      obtain ⟨hmem, hhigh, -, -⟩ := he 0 x hx
      by_contra hne
      have := hhigh (lt_of_le_of_ne hmem.1 (Ne.symm hne))
      simp only [kmrwLow, kmrwHigh, kmrwCont, ↓reduceIte, mul_zero, add_zero] at this
      linarith
    refine ⟨fun x hx => hα x ⟨hx.1, hx.2.le⟩, fun x hx => ?_⟩
    obtain ⟨-, -, -, hV⟩ := he 0 x hx
    rw [hV, hα x hx]
    simp only [kmrwLow, kmrwHigh, kmrwCont, ↓reduceIte, mul_zero, add_zero]
    exact max_eq_left (by linarith)
  | succ n ih =>
    obtain ⟨-, ihV⟩ := ih
    -- the continuation value at any posterior is at most `θ − c₀`, strictly below it if `x' < 1`
    have hcont : ∀ x a, x ∈ Set.Ioc (0 : ℝ) 1 → a ∈ Set.Icc (0 : ℝ) 1 →
        kmrwCont V (n + 1) x a = θ * (x / (x + (1 - x) * a)) - c₀ ∧
          x / (x + (1 - x) * a) ≤ 1 := by
      intro x a hx ha
      have hρ : 0 < x + (1 - x) * a := by nlinarith [hx.1, hx.2, ha.1]
      have hle : x / (x + (1 - x) * a) ≤ 1 := by
        rw [div_le_one hρ]; nlinarith [hx.2, ha.1]
      refine ⟨?_, hle⟩
      simp only [kmrwCont, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact ihV _ ⟨div_pos hx.1 hρ, hle⟩
    have hα : ∀ x ∈ Set.Ioo (0 : ℝ) 1, α (n + 1) x = 0 := by
      intro x hx
      obtain ⟨hmem, hhigh, -, -⟩ := he (n + 1) x ⟨hx.1, hx.2.le⟩
      by_contra hne
      have hpos : 0 < α (n + 1) x := lt_of_le_of_ne hmem.1 (Ne.symm hne)
      have h := hhigh hpos
      obtain ⟨hc', -⟩ := hcont x (α (n + 1) x) ⟨hx.1, hx.2.le⟩ hmem
      have hρ : x < x + (1 - x) * α (n + 1) x := by nlinarith [hx.2]
      have hlt : x / (x + (1 - x) * α (n + 1) x) < 1 := by
        rw [div_lt_one (by linarith [hx.1])]; exact hρ
      rw [hc'] at h
      simp only [kmrwLow, kmrwHigh] at h
      nlinarith [mul_lt_mul_of_pos_left hlt hθ]
    refine ⟨hα, fun x hx => ?_⟩
    obtain ⟨hmem, -, hlow, hV⟩ := he (n + 1) x hx
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · -- `x = 1`: the price is `θ` whatever `α`
      subst h1
      rw [hV]
      obtain ⟨hc', -⟩ := hcont 1 (α (n + 1) 1) hx hmem
      rw [hc']
      simp only [kmrwLow, kmrwHigh, sub_self, zero_mul, add_zero, div_one, mul_one]
      exact max_eq_left (by linarith)
    · rw [hV, hα x ⟨hx.1, h1⟩]
      obtain ⟨hc', -⟩ := hcont x 0 hx ⟨le_rfl, zero_le_one⟩
      rw [hc']
      simp only [kmrwLow, kmrwHigh, mul_zero, add_zero, div_self hx.1.ne', mul_one]
      exact max_eq_left (by linarith)

/-- **Exercise 2.9** (Tirole, p. 126): when `K ≤ 1` the revealing profile (low quality always, value
`θx − c₀`) is an equilibrium. -/
theorem exercise_2_9_reveal_exists {θ c₀ c₁ δ : ℝ} (hc : c₀ < c₁)
    (hK : δ * (θ - c₀) ≤ c₁ - c₀) :
    KMRWEq θ c₀ c₁ δ (fun _ _ => 0) (fun _ x => θ * x - c₀) := by
  intro m x hx
  have hHL : kmrwHigh θ c₁ δ x 0 (kmrwCont (fun _ x => θ * x - c₀) m x 0) ≤ kmrwLow θ c₀ x 0 := by
    simp only [kmrwLow, kmrwHigh, kmrwCont, mul_zero, add_zero]
    split_ifs
    · linarith
    · rw [div_self hx.1.ne', mul_one]; linarith
  refine ⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0), fun _ => hHL, ?_⟩
  rw [max_eq_left hHL]
  simp [kmrwLow]

/-- The value in the equilibrium of the Answers (`K > 1`): `θK^m x − c₀` in the semi-revealing
region
`x ≤ 1/K^m`, `θ − c₁ + δV_{m−1}(x)` in the pooling region (`m` periods to come). -/
noncomputable def kmrwV (θ c₀ c₁ δ K : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => θ * x - c₀
  | m + 1 => fun x => if x ≤ 1 / K ^ (m + 1) then θ * K ^ (m + 1) * x - c₀
      else θ - c₁ + δ * kmrwV θ c₀ c₁ δ K m x

/-- The equilibrium probability of high quality: `0` in the last period; with `m ≥ 1` periods to
come, `(xKᵐ − x)/(1 − x)` (posterior `1/Kᵐ`) below the cutoff `1/Kᵐ`, and `1` (pooling) above. -/
noncomputable def kmrwα (K : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun x => if x < 1 / K ^ (m + 1) then (x * K ^ (m + 1) - x) / (1 - x) else 1

theorem kmrwV_cut {θ c₀ c₁ δ K : ℝ} (hK : 1 < K) (m : ℕ) :
    kmrwV θ c₀ c₁ δ K m (1 / K ^ (m + 1)) = θ / K - c₀ := by
  have hK0 : 0 < K := by linarith
  cases m with
  | zero => simp [kmrwV]; ring
  | succ n =>
    have hle : 1 / K ^ (n + 2) ≤ 1 / K ^ (n + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hK.le (by omega))
    simp only [kmrwV, hle, ↓reduceIte]
    field_simp
    ring

theorem kmrwV_mono {θ c₀ c₁ δ K : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hK : 1 < K)
    (hKdef : δ * (θ / K - c₀) = c₁ - c₀) (m : ℕ) :
    MonotoneOn (kmrwV θ c₀ c₁ δ K m) (Set.Ioc 0 1) := by
  have hK0 : 0 < K := by linarith
  induction m with
  | zero => intro a _ b _ hab; simp only [kmrwV]; nlinarith
  | succ n ih =>
    intro a ha b hb hab
    have hKp : 0 < K ^ (n + 1) := by positivity
    have hcut : kmrwV θ c₀ c₁ δ K n (1 / K ^ (n + 1)) = θ / K - c₀ := kmrwV_cut hK n
    have hcut1 : 1 / K ^ (n + 1) ≤ 1 := by
      rw [div_le_one hKp]; exact one_le_pow₀ hK.le
    have hcutpos : 0 < 1 / K ^ (n + 1) := by positivity
    simp only [kmrwV]
    split_ifs with h1 h2 h2
    · exact sub_le_sub_right (mul_le_mul_of_nonneg_left hab (by positivity)) _
    · push Not at h2
      have hm := ih ⟨hcutpos, hcut1⟩ hb h2.le
      rw [hcut] at hm
      have : θ * K ^ (n + 1) * a ≤ θ := by
        have h3 : a * K ^ (n + 1) ≤ 1 := by rwa [le_div_iff₀ hKp] at h1
        nlinarith [mul_le_mul_of_nonneg_left h3 hθ.le]
      nlinarith [mul_le_mul_of_nonneg_left hm hδ.le]
    · push Not at h1; linarith
    · linarith [mul_le_mul_of_nonneg_left (ih ha hb hab) hδ.le]

/-- **Exercise 2.9** (Tirole, p. 126; Answers, pp. 128-129): if `K > 1`, the profile of the Answers
is
an equilibrium. With `m ≥ 1` periods to come, the dishonest monopolist pools (supplies the high
quality with probability one) iff the current belief satisfies `x ≥ 1/Kᵐ`; below the cutoff it is
semi-revealing, the posterior after a high quality is exactly `1/Kᵐ`, and its value is `θKᵐx − c₀`.
In
the last period it supplies the low quality. -/
theorem exercise_2_9_pool {θ c₀ c₁ δ : ℝ} (hθ : 0 < θ) (hc₀ : 0 ≤ c₀) (hc : c₀ < c₁) (hδ : 0 < δ)
    (hK : 1 < kmrwK θ c₀ c₁ δ) :
    KMRWEq θ c₀ c₁ δ (kmrwα (kmrwK θ c₀ c₁ δ)) (kmrwV θ c₀ c₁ δ (kmrwK θ c₀ c₁ δ)) ∧
      ∀ m x, x ∈ Set.Ioc (0 : ℝ) 1 →
        (kmrwα (kmrwK θ c₀ c₁ δ) (m + 1) x = 1 ↔ 1 / kmrwK θ c₀ c₁ δ ^ (m + 1) ≤ x) := by
  set K := kmrwK θ c₀ c₁ δ with hKdef
  have hD : 0 < c₁ - c₀ + δ * c₀ := by nlinarith
  have hK0 : 0 < K := by linarith
  have hKrel : δ * (θ / K - c₀) = c₁ - c₀ := by
    rw [hKdef, kmrwK]
    field_simp
    ring
  refine ⟨fun m x hx => ?_, fun m x hx => ?_⟩
  · cases m with
    | zero =>
      simp only [kmrwα, kmrwV, kmrwLow, kmrwHigh, kmrwCont, ↓reduceIte, mul_zero, add_zero]
      refine ⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0), fun _ => by linarith,
        (max_eq_left (by linarith)).symm⟩
    | succ n =>
      have hKp : 1 ≤ K ^ (n + 1) := one_le_pow₀ hK.le
      have hKp0 : 0 < K ^ (n + 1) := by positivity
      have hcut1 : 1 / K ^ (n + 1) ≤ 1 := by rw [div_le_one hKp0]; exact hKp
      have hcutpos : 0 < 1 / K ^ (n + 1) := by positivity
      have hcutV : kmrwV θ c₀ c₁ δ K n (1 / K ^ (n + 1)) = θ / K - c₀ := kmrwV_cut hK n
      by_cases hx1 : x < 1 / K ^ (n + 1)
      · -- semi-revealing region
        have hxlt1 : x < 1 := lt_of_lt_of_le hx1 hcut1
        have h1x : 0 < 1 - x := by linarith
        have hαeq : kmrwα K (n + 1) x = (x * K ^ (n + 1) - x) / (1 - x) := by
          simp only [kmrwα, hx1, ↓reduceIte]
        have hρ : x + (1 - x) * ((x * K ^ (n + 1) - x) / (1 - x)) = x * K ^ (n + 1) := by
          field_simp; ring
        have hxK : x * K ^ (n + 1) < 1 := by
          rw [lt_div_iff₀ hKp0] at hx1; linarith
        have hpost : x / (x * K ^ (n + 1)) = 1 / K ^ (n + 1) := by
          field_simp [hx.1.ne']
        have hW : kmrwCont (kmrwV θ c₀ c₁ δ K) (n + 1) x (kmrwα K (n + 1) x) = θ / K - c₀ := by
          simp only [kmrwCont, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hαeq, hρ,
            hpost, hcutV]
        have hHL : kmrwHigh θ c₁ δ x (kmrwα K (n + 1) x)
            (kmrwCont (kmrwV θ c₀ c₁ δ K) (n + 1) x (kmrwα K (n + 1) x)) =
            kmrwLow θ c₀ x (kmrwα K (n + 1) x) := by
          simp only [kmrwHigh, kmrwLow, hW]; linarith [hKrel]
        refine ⟨⟨?_, ?_⟩, fun _ => hHL.ge, fun _ => hHL.le, ?_⟩
        · rw [hαeq]; apply div_nonneg _ h1x.le
          nlinarith [mul_le_mul_of_nonneg_left hKp hx.1.le]
        · rw [hαeq, div_le_one h1x]; linarith
        · rw [hHL, max_self, kmrwLow, hαeq, hρ]
          simp only [kmrwV, hx1.le, ↓reduceIte]
          ring
      · -- pooling region
        push Not at hx1
        have hαeq : kmrwα K (n + 1) x = 1 := by simp only [kmrwα, not_lt.2 hx1, ↓reduceIte]
        have hW : kmrwCont (kmrwV θ c₀ c₁ δ K) (n + 1) x (kmrwα K (n + 1) x) =
            kmrwV θ c₀ c₁ δ K n x := by
          simp only [kmrwCont, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hαeq]
          rw [show x + (1 - x) * 1 = 1 by ring, div_one]
        have hmono := kmrwV_mono hθ hδ hK hKrel n ⟨hcutpos, hcut1⟩ hx hx1
        rw [hcutV] at hmono
        have hLH : kmrwLow θ c₀ x (kmrwα K (n + 1) x) ≤ kmrwHigh θ c₁ δ x (kmrwα K (n + 1) x)
            (kmrwCont (kmrwV θ c₀ c₁ δ K) (n + 1) x (kmrwα K (n + 1) x)) := by
          rw [hW, kmrwHigh, kmrwLow, hαeq]
          nlinarith [mul_le_mul_of_nonneg_left hmono hδ.le]
        refine ⟨by rw [hαeq]; exact ⟨zero_le_one, le_rfl⟩, fun _ => hLH,
          fun h => absurd h (by rw [hαeq]; exact lt_irrefl 1), ?_⟩
        rw [max_eq_right hLH, hW, kmrwHigh, hαeq]
        simp only [kmrwV]
        split_ifs with hle
        · -- `x = 1/K^{n+1}`: both formulas give `θ − c₀`
          have hxeq : x = 1 / K ^ (n + 1) := le_antisymm hle hx1
          have e1 : θ * K ^ (n + 1) * (1 / K ^ (n + 1)) = θ := by field_simp
          have e2 : θ * (1 / K ^ (n + 1) + (1 - 1 / K ^ (n + 1)) * 1) = θ := by ring
          rw [hxeq, hcutV, e1, e2]
          linarith [hKrel]
        · ring
  · have hKp0 : 0 < K ^ (m + 1) := by positivity
    have hcut1 : 1 / K ^ (m + 1) ≤ 1 := by rw [div_le_one hKp0]; exact one_le_pow₀ hK.le
    simp only [kmrwα]
    split_ifs with h
    · constructor
      · intro h'
        have h1x : 1 - x ≠ 0 := by intro h0; linarith
        rw [div_eq_one_iff_eq h1x] at h'
        have : x * K ^ (m + 1) = 1 := by linarith
        rw [lt_div_iff₀ hKp0] at h
        linarith
      · intro h'; linarith
    · exact ⟨fun _ => not_lt.1 h, fun _ => rfl⟩

/-- **Exercise 2.9** (Tirole, p. 126; Answers, p. 129): "for any fixed `t`, `x̄_t` tends to zero
when `T`
goes to infinity." For any initial belief `x₁ > 0` and any date `t`, if the horizon `T` is large
enough
then `x₁ ≥ x̄_s = 1/K^{T−s}` for every `s ≤ t`: the belief stays at `x₁` in the pooling region, and
the
dishonest monopolist supplies the high quality with probability one at least until `t`. -/
theorem exercise_2_9_long {K x₁ : ℝ} (hK : 1 < K) (hx : 0 < x₁) (t : ℕ) :
    Filter.Tendsto (fun m : ℕ => 1 / K ^ m) Filter.atTop (nhds 0) ∧
      ∃ T₀, ∀ T, T₀ ≤ T → ∀ s, s ≤ t → 1 / K ^ (T - s) ≤ x₁ := by
  have hlim : Filter.Tendsto (fun m : ℕ => 1 / K ^ m) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / K)
      ((div_lt_one (by linarith)).2 hK)
    simpa [one_div, inv_pow] using h
  refine ⟨hlim, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hx))
  refine ⟨N + t, fun T hT s hs => ?_⟩
  have h1 := (hN (T - s) (by omega)).le
  exact h1

end TIO.ProductSelection

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises 7, 8 and 9

Tirole, Review Exercises, pp. 462-463: the three exercises whose first tag is `[2]`.

* Review Exercise 7 (`[2, 3, 7]`), the railroad. (i) With a fixed building cost, the private
  company builds only if the planner would, and the planner may build when the company does not
  (`review_exercise_7_i`, the nonappropriability of §2.2.2.1). (ii) If the company also runs an
  alternative, differentiated mode, its incremental profit can exceed the incremental social
  surplus (`review_exercise_7_ii`, Exercise 2.3's linear city). The case of an alternative mode
  run by another company is chapter 7's business stealing and is listed as verbal here.
* Review Exercise 8 (`[2, 5]`), Kahn's example. (i) Monopoly: the path `p₁ = v + 1` with high
  quality, then `p₂ = v + x` with high quality only for the honest type, is optimal for both
  types given the consumers' beliefs (`review_exercise_8_i`), and the expected welfare is
  `(v − c)(1 + δ) + x(1 + δ) + (1 − x)(1 − c')` (`review_exercise_8_i_welfare`).
  (ii) Duopoly: with equal reputations, every pure Nash equilibrium of the period-2 Bertrand game
  gives zero profits (`review_exercise_8_ii_bertrand`), so both firms cannot supply the high
  quality for sure in period 1 (`review_exercise_8_ii`); if `c'/2 > δ(1 − x)` the dishonest type
  produces the low quality in period 1 (`review_exercise_8_ii_low`), and welfare is lower than
  under monopoly iff `xδ < 1 − c'` (`review_exercise_8_ii_welfare`, with an instance where all
  three conditions hold, `review_exercise_8_instance`).
* Review Exercise 9 (`[2, 5, 7]`), linear demands `qᵢ = a − bpᵢ + dpⱼ`, `|d| < b`, zero cost:
  (i) the goods are differentiated (`review_exercise_9_i`); (ii) the multiproduct monopoly price
  is `a/(2(b − d))`, with Lerner index `1` against inverse elasticity `(b − d)/b`
  (`review_exercise_9_ii`); (iii) strategic complements iff `d > 0` (`review_exercise_9_iii`);
  (iv) the unique Nash equilibrium price is `a/(2b − d)`, below the monopoly price iff `d > 0`
  (`review_exercise_9_iv`).

Departures (docs/corrections.md): in Exercise 8 consumers' expected period-2 quality of a firm
is its posterior (period-2 prices are not used as signals), ties in quality-adjusted price go to
the firm with the better reputation (split when reputations are equal), and the period-1 price
in the duopoly is left open (the welfare does not depend on it).
-/

namespace TIO.ProductSelection

/-! ### Review Exercise 7: the railroad -/

/-- **Review Exercise 7 (i)** (Tirole, p. 462). The railroad is a single product with a fixed
building cost `f` (alternative modes are competitive, so the railroad's residual demand is all
that matters). The private company builds only if `Πᵐ > f`, which implies `W > f`: it never
builds when the planner would not. Conversely the planner may build when the company does not
(`P(q) = 1 − q`, `f = 1/3`): the company's incentive is too small, because it cannot appropriate
the consumer surplus. -/
theorem review_exercise_7_i :
    (∀ {P C : ℝ → ℝ} {qm qw f : ℝ}, 0 ≤ qm → AntitoneOn P (Set.Icc 0 qm) →
      TIO.Monopoly.totalSurplus P C qm ≤ TIO.Monopoly.totalSurplus P C qw →
      f < MWG.MarketPower.monopolyProfit P C qm → f < TIO.Monopoly.totalSurplus P C qw) ∧
    ((∀ q, MWG.MarketPower.monopolyProfit (fun q => 1 - q) (fun _ => 0) q < 1 / 3) ∧
      (1 / 3 : ℝ) < TIO.Monopoly.totalSurplus (fun q => 1 - q) (fun _ => 0) 1) := by
  refine ⟨fun hqm hP hW hf => claim_2_2_2_1_b hqm hP hW hf, ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := claim_2_2_2_1_c
  exact ⟨fun q => (h1 q).trans_lt h2, h3⟩

/-- **Review Exercise 7 (ii)** (Tirole, p. 462). If the railway company already runs a
differentiated alternative mode (the shop at `0` of Exercise 2.3's linear city) and the railroad
is a second site at `1`, then with `t/2 > f > t/4` and `s̄ ≥ 2t` the incremental profit from the
railroad, `t/2 − f`, is positive while the incremental social surplus, `t/4 − f`, is negative:
the conclusion of (i) is reversed (multiproduct overprovision, §2.2.2.2). -/
theorem review_exercise_7_ii {sbar t f : ℝ} (ht : 0 < t) (h2t : 2 * t ≤ sbar) (hf : f < t / 2)
    (hf' : t / 4 < f) :
    ((sbar - t / 2) * twoSiteDemand sbar t (sbar - t / 2) - 2 * f) -
        ((sbar - t) * oneSiteDemand sbar t (sbar - t) - f) = t / 2 - f ∧ 0 < t / 2 - f ∧
      twoSiteWelfare sbar t f - oneSiteWelfare sbar t f = t / 4 - f ∧ t / 4 - f < 0 := by
  obtain ⟨h1, -, h3, -, -⟩ := exercise_2_3_monopoly ht h2t hf
  obtain ⟨-, -, h4, -⟩ := exercise_2_3_planner (sbar := sbar) hf'
  refine ⟨by rw [h1, h3]; ring, by linarith, h4, by linarith⟩

/-! ### Review Exercise 8: price competition and reputation (Kahn) -/

/-- The consumers' expected first-period quality after the price `p` in the monopoly path of
Review Exercise 8 (i): `1` on the path `p = v + 1`, `0` after any other price. -/
noncomputable def re8Expect (v p : ℝ) : ℝ := if p = v + 1 then 1 else 0

/-- The consumers' period-2 belief that the firm is honest after a period-1 price `p` and
quality `s` (`true` = high): the prior `x` after the path `(v + 1, high)`, `0` otherwise. -/
noncomputable def re8Posterior (v x p : ℝ) (s : Bool) : ℝ :=
  if p = v + 1 ∧ s = true then x else 0

/-- A firm's period-2 profit when consumers believe it honest with probability `μ` (so they pay
up to `v + μ`), at price `p₂` and quality `s₂`, with extra cost `k` of high quality. -/
noncomputable def re8Period2 (v c k μ p₂ : ℝ) (s₂ : Bool) : ℝ :=
  if p₂ ≤ v + μ then p₂ - c - (if s₂ then k else 0) else 0

/-- The monopolist's two-period payoff (Review Exercise 8 (i)) for a type with extra cost `k`
of high quality (`k = c'` dishonest, `k = 0` honest), period-1 price `p` and quality `s`,
followed by the optimal period-2 play (profit `v + μ − c`, see `review_exercise_8_period2`). -/
noncomputable def re8Pay (v c k x δ p : ℝ) (s : Bool) : ℝ :=
  (if p ≤ v + re8Expect v p then p - c - (if s then k else 0) else 0) +
    δ * (v + re8Posterior v x p s - c)

/-- **Review Exercise 8**, period 2 (Tirole, p. 462). In the last period a firm believed honest
with probability `μ` (with `c ≤ v + μ`) earns at most `v + μ − c`, attained by charging `v + μ`
with the low quality; a type for which the high quality is dearer (`k > 0`) strictly prefers the
low quality at that price, and for the honest type (`k = 0`) the high quality is also optimal. -/
theorem review_exercise_8_period2 {v c k μ : ℝ} (hk : 0 ≤ k) (hc : c ≤ v + μ) :
    (∀ p₂ s₂, re8Period2 v c k μ p₂ s₂ ≤ v + μ - c) ∧
      re8Period2 v c k μ (v + μ) false = v + μ - c ∧
      (0 < k → re8Period2 v c k μ (v + μ) true < v + μ - c) ∧
      re8Period2 v c 0 μ (v + μ) true = v + μ - c := by
  refine ⟨fun p₂ s₂ => ?_, ?_, fun hk' => ?_, ?_⟩
  · unfold re8Period2
    split_ifs <;> linarith
  · simp [re8Period2]
  · simp only [re8Period2, le_refl, ↓reduceIte]; linarith
  · simp [re8Period2]

/-- **Review Exercise 8 (i)** (Tirole, p. 462). Monopoly, with `δx > c' > 0`, `c ≤ v`,
`0 < δ`, `0 < x < 1`: given the consumers' beliefs (pay `v + 1` on the path, expect the low
quality after any other price or after a low quality), both the dishonest type (`k = c'`) and
the honest type (`k = 0`) maximise their two-period payoff by charging `p₁ = v + 1` with the
high quality; they then charge `p₂ = v + x` (`review_exercise_8_period2`). -/
theorem review_exercise_8_i {v c c' x δ : ℝ} (hc' : 0 < c') (hδx : c' < δ * x) (hcv : c ≤ v)
    (hδ : 0 < δ) (hx : 0 < x) :
    (∀ p s, re8Pay v c c' x δ p s ≤ re8Pay v c c' x δ (v + 1) true) ∧
      (∀ p s, re8Pay v c 0 x δ p s ≤ re8Pay v c 0 x δ (v + 1) true) ∧
      re8Pay v c c' x δ (v + 1) false < re8Pay v c c' x δ (v + 1) true := by
  have key : ∀ k, 0 ≤ k → k < δ * x → ∀ p s,
      re8Pay v c k x δ p s ≤ re8Pay v c k x δ (v + 1) true := by
    intro k hk hkx p s
    have hon : re8Pay v c k x δ (v + 1) true = v + 1 - c - k + δ * (v + x - c) := by
      simp only [re8Pay, re8Expect, re8Posterior, and_self, ↓reduceIte, le_refl]
    rw [hon]
    by_cases hp : p = v + 1
    · subst hp
      cases s
      · simp only [re8Pay, re8Expect, re8Posterior, ↓reduceIte, le_refl, Bool.false_eq_true,
          and_false]
        nlinarith
      · simp only [re8Pay, re8Expect, re8Posterior, and_self, ↓reduceIte, le_refl]
    · simp only [re8Pay, re8Expect, re8Posterior, hp, false_and, ↓reduceIte, add_zero]
      split_ifs <;> nlinarith
  refine ⟨key c' hc'.le hδx, key 0 le_rfl (by positivity), ?_⟩
  simp only [re8Pay, re8Expect, re8Posterior, ↓reduceIte, le_refl, Bool.false_eq_true,
    and_false, and_self]
  nlinarith

/-- The expected welfare on the monopoly path of Review Exercise 8 (i): in period 1 every type
supplies the high quality (the dishonest type at extra cost `c'`); in period 2 the honest type
(probability `x`) supplies high quality and the dishonest type low quality. -/
def re8MonoWelfare (v c c' x δ : ℝ) : ℝ :=
  (v + 1 - c - (1 - x) * c') + δ * (x * (v + 1 - c) + (1 - x) * (v - c))

/-- **Review Exercise 8 (i)**, welfare (Tirole, p. 462): the expected welfare on the monopoly
path is `(v − c)(1 + δ) + x(1 + δ) + (1 − x)(1 − c')`. -/
theorem review_exercise_8_i_welfare (v c c' x δ : ℝ) :
    re8MonoWelfare v c c' x δ = (v - c) * (1 + δ) + x * (1 + δ) + (1 - x) * (1 - c') := by
  unfold re8MonoWelfare; ring

/-- Period-2 duopoly market share of firm `i` (Review Exercise 8 (ii)): consumers (mass one,
unit demands, valuation `v + μ` for a firm with reputation `μ`) buy from the firm offering the
higher net surplus `v + μ − p`, provided it is nonnegative; ties go to the firm with the better
reputation and are split when reputations are equal. -/
noncomputable def re8Share (v μi μj pi pj : ℝ) : ℝ :=
  if v + μi < pi then 0
  else if μj - pj < μi - pi then 1
  else if μi - pi < μj - pj then (if v + μj < pj then 1 else 0)
  else if μj < μi then 1 else if μi < μj then 0 else 1 / 2

/-- Firm `i`'s period-2 duopoly profit at unit cost `c` (both types produce at cost `c` in the
last period: the dishonest type chooses the low quality, the honest type's high quality costs
`c`). -/
noncomputable def re8Profit2 (v c μi μj pi pj : ℝ) : ℝ := (pi - c) * re8Share v μi μj pi pj

/-- A pure-strategy Nash equilibrium `(p₁, p₂)` of the period-2 Bertrand game between firms with
reputations `μ₁`, `μ₂`. -/
def IsRe8NE (v c μ₁ μ₂ p₁ p₂ : ℝ) : Prop :=
  (∀ q, re8Profit2 v c μ₁ μ₂ q p₂ ≤ re8Profit2 v c μ₁ μ₂ p₁ p₂) ∧
    ∀ q, re8Profit2 v c μ₂ μ₁ q p₁ ≤ re8Profit2 v c μ₂ μ₁ p₂ p₁

theorem re8_profit_nonneg {v c μi μj pi pj : ℝ}
    (h : ∀ q, re8Profit2 v c μi μj q pj ≤ re8Profit2 v c μi μj pi pj) :
    0 ≤ re8Profit2 v c μi μj pi pj := by
  have h1 := h (v + μi + 1)
  have : re8Share v μi μj (v + μi + 1) pj = 0 := by
    simp only [re8Share, show v + μi < v + μi + 1 by linarith, ↓reduceIte]
  rw [re8Profit2, this, mul_zero] at h1
  exact h1

theorem re8_profit_le_zero {v c μ p₁ p₂ : ℝ} (hNE : IsRe8NE v c μ μ p₁ p₂) :
    re8Profit2 v c μ μ p₁ p₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  rcases lt_or_ge (v + μ) p₁ with hv | hv
  · simp only [re8Profit2, re8Share, hv, ↓reduceIte, mul_zero, lt_self_iff_false] at hpos
  rcases lt_trichotomy p₁ p₂ with h12 | h12 | h12
  · -- firm 1 serves the market; firm 2 undercuts
    have hs : re8Share v μ μ p₁ p₂ = 1 := by
      simp only [re8Share, not_lt.2 hv, show μ - p₂ < μ - p₁ by linarith, ↓reduceIte]
    rw [re8Profit2, hs, mul_one] at hpos
    have h2 : re8Profit2 v c μ μ p₂ p₁ = 0 := by
      unfold re8Profit2 re8Share
      split_ifs <;> linarith
    have hdev := hNE.2 ((c + p₁) / 2)
    have hs' : re8Share v μ μ ((c + p₁) / 2) p₁ = 1 := by
      simp only [re8Share, show ¬ v + μ < (c + p₁) / 2 by linarith,
        show μ - p₁ < μ - (c + p₁) / 2 by linarith, ↓reduceIte]
    rw [h2, re8Profit2, hs'] at hdev
    linarith
  · subst h12
    have hs : re8Share v μ μ p₁ p₁ = 1 / 2 := by
      simp only [re8Share, not_lt.2 hv, lt_self_iff_false, ↓reduceIte]
    rw [re8Profit2, hs] at hpos
    have hdev := hNE.1 ((3 * p₁ + c) / 4)
    have hs' : re8Share v μ μ ((3 * p₁ + c) / 4) p₁ = 1 := by
      simp only [re8Share, show ¬ v + μ < (3 * p₁ + c) / 4 by linarith,
        show μ - p₁ < μ - (3 * p₁ + c) / 4 by linarith, ↓reduceIte]
    rw [re8Profit2, re8Profit2, hs', hs] at hdev
    linarith
  · have hs : re8Share v μ μ p₁ p₂ = 0 := by
      simp only [re8Share, not_lt.2 hv, show ¬ μ - p₂ < μ - p₁ by linarith,
        show μ - p₁ < μ - p₂ by linarith, show ¬ v + μ < p₂ by linarith, ↓reduceIte]
    rw [re8Profit2, hs, mul_zero] at hpos
    exact lt_irrefl _ hpos

/-- **Review Exercise 8 (ii)**, the hint (Tirole, p. 462): with equal reputations, Bertrand
competition in period 2 leaves both firms with zero profit in every pure Nash equilibrium, and
such an equilibrium exists (`p₁ = p₂ = c`). -/
theorem review_exercise_8_ii_bertrand {v c μ : ℝ} :
    (∀ p₁ p₂, IsRe8NE v c μ μ p₁ p₂ →
      re8Profit2 v c μ μ p₁ p₂ = 0 ∧ re8Profit2 v c μ μ p₂ p₁ = 0) ∧ IsRe8NE v c μ μ c c := by
  refine ⟨fun p₁ p₂ h => ⟨le_antisymm (re8_profit_le_zero h) (re8_profit_nonneg h.1),
    le_antisymm (re8_profit_le_zero ⟨h.2, h.1⟩) (re8_profit_nonneg h.2)⟩, ?_⟩
  have hc0 : re8Profit2 v c μ μ c c = 0 := by simp [re8Profit2]
  have hbr : ∀ q, re8Profit2 v c μ μ q c ≤ 0 := by
    intro q
    unfold re8Profit2 re8Share
    split_ifs <;> nlinarith
  exact ⟨fun q => hc0 ▸ hbr q, fun q => hc0 ▸ hbr q⟩

/-- **Review Exercise 8 (ii)** (Tirole, p. 462). In the duopoly, at any period-1 prices, both
firms cannot supply the high quality with probability one. If they did, quality in period 1
would reveal nothing, both reputations would stay at `x`, and every period-2 equilibrium gives
zero profit (`review_exercise_8_ii_bertrand`). A dishonest firm selling `q > 0` units in period
1 at price `p` that deviates to the low quality saves `qc'` and, best-responding to any rival
price in period 2, earns at least zero then: the deviation gains at least `qc' > 0`. -/
theorem review_exercise_8_ii {v c c' x δ q p pA pB pA' pB' : ℝ} (hc' : 0 < c') (hq : 0 < q)
    (hδ : 0 ≤ δ) (hNE : IsRe8NE v c x x pA pB)
    (hBR : ∀ r, re8Profit2 v c 0 x r pB' ≤ re8Profit2 v c 0 x pA' pB') :
    q * (p - c - c') + δ * re8Profit2 v c x x pA pB <
      q * (p - c) + δ * re8Profit2 v c 0 x pA' pB' := by
  have h0 : re8Profit2 v c x x pA pB = 0 :=
    le_antisymm (re8_profit_le_zero hNE) (re8_profit_nonneg hNE.1)
  have h1 := re8_profit_nonneg hBR
  rw [h0]
  nlinarith

/-- The hypotheses of `review_exercise_8_ii` have an instance: `p = c` for both firms is a
period-2 equilibrium with equal reputations, and after the deviation the price `c` is a best
response to a rival charging `c + x` (ties go to the rival's better reputation). -/
theorem review_exercise_8_ii_instance {v c x : ℝ} (hx : 0 ≤ x) :
    IsRe8NE v c x x c c ∧ ∀ r, re8Profit2 v c 0 x r (c + x) ≤ re8Profit2 v c 0 x c (c + x) := by
  refine ⟨review_exercise_8_ii_bertrand.2, fun r => ?_⟩
  have hc0 : re8Profit2 v c 0 x c (c + x) = 0 := by simp [re8Profit2]
  rw [hc0]
  unfold re8Profit2 re8Share
  split_ifs <;> nlinarith

/-- **Review Exercise 8 (ii)**, the period-2 equilibrium after separation: if firm `i` has
reputation `1` and firm `j` reputation `0` (and `c ≤ v`), then `(c + 1, c)` is a Nash
equilibrium with profits `1` and `0`. -/
theorem review_exercise_8_ii_separated {v c : ℝ} (hcv : c ≤ v) :
    IsRe8NE v c 1 0 (c + 1) c ∧ re8Profit2 v c 1 0 (c + 1) c = 1 ∧
      re8Profit2 v c 0 1 c (c + 1) = 0 := by
  have hi : re8Profit2 v c 1 0 (c + 1) c = 1 := by
    simp only [re8Profit2, re8Share, show ¬ v + 1 < c + 1 by linarith,
      show ¬ (0 : ℝ) - c < 1 - (c + 1) by linarith, show ¬ (1 : ℝ) - (c + 1) < 0 - c by linarith,
      zero_lt_one, ↓reduceIte]
    ring
  have hj : re8Profit2 v c 0 1 c (c + 1) = 0 := by simp [re8Profit2]
  refine ⟨⟨fun r => ?_, fun r => ?_⟩, hi, hj⟩
  · rw [hi]; unfold re8Profit2 re8Share
    split_ifs <;> nlinarith
  · rw [hj]; unfold re8Profit2 re8Share
    split_ifs <;> nlinarith

/-- The period-2 profit of a firm with reputation `μ` facing a rival with reputation `μ'`, both
in `{0, 1}`, in the equilibria of `review_exercise_8_ii_bertrand` and
`review_exercise_8_ii_separated`: `1` for the better reputation, `0` otherwise. -/
def re8Cont (μ μ' : ℝ) : ℝ := max (μ - μ') 0

/-- A firm's two-period payoff in the symmetric duopoly candidate of Review Exercise 8 (ii):
both firms charge the same period-1 price `p` (so each sells `1/2`), the type with extra cost
`k` chooses period-1 quality `s`; the rival is honest (reputation `1`) with probability `x` and
dishonest (reputation `0`, low quality) otherwise; the firm's own reputation becomes `1` after
the high quality and `0` after the low quality. -/
noncomputable def re8DuoPay (c k x δ p : ℝ) (s : Bool) : ℝ :=
  (1 / 2) * (p - c - (if s then k else 0)) +
    δ * (x * re8Cont (if s then 1 else 0) 1 + (1 - x) * re8Cont (if s then 1 else 0) 0)

/-- **Review Exercise 8 (ii)**, the symmetric equilibrium (Tirole, p. 462): if `c'/2 > δ(1 − x)`,
the dishonest type produces the low quality in period 1 (mimicking the honest type would cost
`c'/2` and gain the reputation rent `1` only against a dishonest rival, probability `1 − x`),
while the honest type strictly prefers the high quality when `x < 1`. -/
theorem review_exercise_8_ii_low {c c' x δ p : ℝ} (hlow : δ * (1 - x) < c' / 2) (hδ : 0 < δ)
    (hx1 : x < 1) :
    re8DuoPay c c' x δ p true < re8DuoPay c c' x δ p false ∧
      re8DuoPay c 0 x δ p false < re8DuoPay c 0 x δ p true := by
  have h11 : re8Cont 1 1 = 0 := by simp [re8Cont]
  have h10 : re8Cont 1 0 = 1 := by simp [re8Cont]
  have h01 : re8Cont 0 1 = 0 := by norm_num [re8Cont]
  have h00 : re8Cont 0 0 = 0 := by simp [re8Cont]
  simp only [re8DuoPay, ↓reduceIte, Bool.false_eq_true, h11, h10, h01, h00]
  constructor <;> nlinarith

/-- The expected welfare in the symmetric duopoly equilibrium of Review Exercise 8 (ii): in
period 1 consumers get the expected quality `x` and no extra cost is incurred (the dishonest type
supplies the low quality); in period 2 they buy from the better reputation, so the quality is
high unless both firms are dishonest (probability `(1 − x)²`). -/
def re8DuoWelfare (v c x δ : ℝ) : ℝ := (v - c + x) + δ * (v - c + (1 - (1 - x) ^ 2))

/-- **Review Exercise 8 (ii)**, welfare (Tirole, pp. 462-463): monopoly welfare minus duopoly
welfare is `(1 − x)(1 − c' − δx)`; hence, for `x < 1`, welfare is lower in duopoly than in
monopoly iff `xδ < 1 − c'`. -/
theorem review_exercise_8_ii_welfare (v c c' x δ : ℝ) (hx1 : x < 1) :
    re8MonoWelfare v c c' x δ - re8DuoWelfare v c x δ = (1 - x) * (1 - c' - δ * x) ∧
      (re8DuoWelfare v c x δ < re8MonoWelfare v c c' x δ ↔ x * δ < 1 - c') := by
  have hd : re8MonoWelfare v c c' x δ - re8DuoWelfare v c x δ = (1 - x) * (1 - c' - δ * x) := by
    unfold re8MonoWelfare re8DuoWelfare; ring
  refine ⟨hd, ?_⟩
  rw [← sub_pos, hd]
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).1 (by linarith)
    linarith
  · intro h
    exact mul_pos (by linarith) (by linarith)

/-- **Review Exercise 8**, instance (Tirole, pp. 462-463): `δ = 1/2`, `x = 9/10`, `c' = 1/5`
satisfy `δx > c'`, `c'/2 > δ(1 − x)` and `xδ < 1 − c'`, so the duopoly lowers welfare. -/
theorem review_exercise_8_instance (v c : ℝ) :
    (1 / 5 : ℝ) < 1 / 2 * (9 / 10) ∧ (1 / 2 : ℝ) * (1 - 9 / 10) < (1 / 5) / 2 ∧
      re8DuoWelfare v c (9 / 10) (1 / 2) < re8MonoWelfare v c (1 / 5) (9 / 10) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [(review_exercise_8_ii_welfare v c (1 / 5) (9 / 10) (1 / 2) (by norm_num)).2]
  norm_num

/-! ### Review Exercise 9: linear demands for two goods -/

/-- Demand for good `i` in Review Exercise 9: `qᵢ = a − bpᵢ + dpⱼ`. -/
def re9Demand (a b d pi pj : ℝ) : ℝ := a - b * pi + d * pj

/-- Profit of the producer of good `i` (zero cost). -/
def re9Profit (a b d pi pj : ℝ) : ℝ := pi * re9Demand a b d pi pj

/-- Joint (multiproduct monopoly) profit. -/
def re9Joint (a b d p₁ p₂ : ℝ) : ℝ := re9Profit a b d p₁ p₂ + re9Profit a b d p₂ p₁

/-- **Review Exercise 9 (i)** (Tirole, p. 463). The goods are differentiated: at equal prices
with positive demand `q`, a firm that raises its price by `ε < q/b` keeps a positive demand (no
Bertrand-like loss of the whole market); they are substitutes when `d > 0` (a rise in the rival's
price raises demand), complements when `d < 0`. -/
theorem review_exercise_9_i {a b d p ε : ℝ}
    (hq : b * ε < re9Demand a b d p p) :
    0 < re9Demand a b d (p + ε) p ∧
      ∀ p₁ p₂ h, re9Demand a b d p₁ (p₂ + h) - re9Demand a b d p₁ p₂ = d * h := by
  refine ⟨?_, fun p₁ p₂ h => by unfold re9Demand; ring⟩
  unfold re9Demand at *
  nlinarith

/-- **Review Exercise 9 (ii)** (Tirole, p. 463). With `a, b > 0` and `|d| < b`, the
multiproduct monopoly price `pᵐ = a/(2(b − d))` for both goods is the unique maximiser of the
joint profit; each good's demand there is `a/2`; the Lerner index is `1` while the inverse
own-price elasticity `qᵢ/(bpᵢ)` is `(b − d)/b`, smaller than the Lerner index iff `d > 0`
(substitutes: the monopolist internalises that a higher price of one good raises the demand for
the other) and larger iff `d < 0`. -/
theorem review_exercise_9_ii {a b d : ℝ} (ha : 0 < a) (hd : |d| < b) :
    (∀ p₁ p₂, re9Joint a b d p₁ p₂ ≤ re9Joint a b d (a / (2 * (b - d))) (a / (2 * (b - d)))) ∧
      (∀ p₁ p₂, re9Joint a b d p₁ p₂ =
          re9Joint a b d (a / (2 * (b - d))) (a / (2 * (b - d))) →
        p₁ = a / (2 * (b - d)) ∧ p₂ = a / (2 * (b - d))) ∧
      re9Demand a b d (a / (2 * (b - d))) (a / (2 * (b - d))) = a / 2 ∧
      re9Demand a b d (a / (2 * (b - d))) (a / (2 * (b - d))) /
          (b * (a / (2 * (b - d)))) = (b - d) / b ∧
      ((b - d) / b < 1 ↔ 0 < d) ∧ (1 < (b - d) / b ↔ d < 0) := by
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  have hb : 0 < b := by linarith
  have hbd : 0 < b - d := by linarith
  set P := a / (2 * (b - d)) with hP
  have hPa : a = 2 * (b - d) * P := by rw [hP]; field_simp
  have hPpos : 0 < P := by positivity
  have hgap : ∀ p₁ p₂, re9Joint a b d p₁ p₂ - re9Joint a b d P P =
      -((b - d) / 2 * ((p₁ - P) + (p₂ - P)) ^ 2 + (b + d) / 2 * ((p₁ - P) - (p₂ - P)) ^ 2) := by
    intro p₁ p₂
    unfold re9Joint re9Profit re9Demand
    rw [hPa]; ring
  have hdem : re9Demand a b d P P = a / 2 := by unfold re9Demand; rw [hPa]; ring
  refine ⟨fun p₁ p₂ => ?_, fun p₁ p₂ h => ?_, hdem, ?_, ?_, ?_⟩
  · have := hgap p₁ p₂
    have h1 : 0 ≤ (b - d) / 2 * ((p₁ - P) + (p₂ - P)) ^ 2 := by positivity
    have h2 : 0 ≤ (b + d) / 2 * ((p₁ - P) - (p₂ - P)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have := hgap p₁ p₂
    rw [h, sub_self] at this
    have h1 : 0 ≤ (b - d) / 2 * ((p₁ - P) + (p₂ - P)) ^ 2 := by positivity
    have h2 : 0 ≤ (b + d) / 2 * ((p₁ - P) - (p₂ - P)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have e1 : (b - d) / 2 * ((p₁ - P) + (p₂ - P)) ^ 2 = 0 := by linarith
    have e2 : (b + d) / 2 * ((p₁ - P) - (p₂ - P)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 e1 with h3 | h3
    · linarith
    rcases mul_eq_zero.1 e2 with h4 | h4
    · linarith
    have h3' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    have h4' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
    constructor <;> linarith
  · rw [hdem, hPa]; field_simp
  · rw [div_lt_one hb]; constructor <;> intro h <;> linarith
  · rw [one_lt_div hb]; constructor <;> intro h <;> linarith

/-- The best response of firm `i` to the rival's price `pⱼ`: `(a + dpⱼ)/(2b)`. -/
noncomputable def re9BR (a b d pj : ℝ) : ℝ := (a + d * pj) / (2 * b)

/-- **Review Exercise 9 (iii)** (Tirole, p. 463). Firm `i`'s profit is uniquely maximised at
`(a + dpⱼ)/(2b)`; the profit has increasing differences `d(pᵢ' − pᵢ)(pⱼ' − pⱼ)`, so the prices
are strategic complements (increasing best response) iff `d > 0` and strategic substitutes
(decreasing best response) iff `d < 0`. -/
theorem review_exercise_9_iii {a b d : ℝ} (hb : 0 < b) :
    (∀ pi pj, re9Profit a b d pi pj ≤ re9Profit a b d (re9BR a b d pj) pj) ∧
      (∀ pi pj, re9Profit a b d pi pj = re9Profit a b d (re9BR a b d pj) pj →
        pi = re9BR a b d pj) ∧
      (∀ pi pi' pj pj', re9Profit a b d pi' pj' - re9Profit a b d pi pj' -
          (re9Profit a b d pi' pj - re9Profit a b d pi pj) = d * (pi' - pi) * (pj' - pj)) ∧
      (0 < d → StrictMono (re9BR a b d)) ∧ (d < 0 → StrictAnti (re9BR a b d)) := by
  have hgap : ∀ pi pj, re9Profit a b d (re9BR a b d pj) pj - re9Profit a b d pi pj =
      b * (pi - re9BR a b d pj) ^ 2 := by
    intro pi pj
    unfold re9Profit re9Demand re9BR
    field_simp; ring
  refine ⟨fun pi pj => ?_, fun pi pj h => ?_, fun pi pi' pj pj' => ?_, fun hd x y hxy => ?_,
    fun hd x y hxy => ?_⟩
  · have := hgap pi pj; nlinarith [sq_nonneg (pi - re9BR a b d pj)]
  · have := hgap pi pj
    rw [h, sub_self] at this
    have h2 : (pi - re9BR a b d pj) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · linarith
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    linarith
  · unfold re9Profit re9Demand; ring
  · unfold re9BR
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith
  · unfold re9BR
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith

/-- **Review Exercise 9 (iv)** (Tirole, p. 463). With `a, b > 0` and `|d| < b`, the price
`pᴺ = a/(2b − d)` for both firms is a Nash equilibrium, and it is the unique one; it is below the
monopoly price `a/(2(b − d))` iff `d > 0` (substitutes: the monopolist internalises the positive
externality of a price rise on the other good), equal iff `d = 0`, above iff `d < 0`. -/
theorem review_exercise_9_iv {a b d : ℝ} (ha : 0 < a) (hd : |d| < b) :
    (∀ q, re9Profit a b d q (a / (2 * b - d)) ≤
        re9Profit a b d (a / (2 * b - d)) (a / (2 * b - d))) ∧
      (∀ p₁ p₂, (∀ q, re9Profit a b d q p₂ ≤ re9Profit a b d p₁ p₂) →
        (∀ q, re9Profit a b d q p₁ ≤ re9Profit a b d p₂ p₁) →
        p₁ = a / (2 * b - d) ∧ p₂ = a / (2 * b - d)) ∧
      (a / (2 * b - d) < a / (2 * (b - d)) ↔ 0 < d) ∧
      (a / (2 * b - d) = a / (2 * (b - d)) ↔ d = 0) := by
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  have hb : 0 < b := by linarith
  have h2bd : 0 < 2 * b - d := by linarith
  have hbd : 0 < 2 * (b - d) := by linarith
  have hBR : re9BR a b d (a / (2 * b - d)) = a / (2 * b - d) := by
    unfold re9BR; field_simp; ring
  have hiii := review_exercise_9_iii (a := a) (d := d) hb
  refine ⟨fun q => ?_, fun p₁ p₂ h1 h2 => ?_, ?_, ?_⟩
  · have := hiii.1 q (a / (2 * b - d))
    rwa [hBR] at this
  · have e1 : p₁ = re9BR a b d p₂ :=
      hiii.2.1 p₁ p₂ (le_antisymm (hiii.1 p₁ p₂) (h1 _))
    have e2 : p₂ = re9BR a b d p₁ :=
      hiii.2.1 p₂ p₁ (le_antisymm (hiii.1 p₂ p₁) (h2 _))
    unfold re9BR at e1 e2
    rw [eq_div_iff (by positivity)] at e1 e2
    have hsum : p₁ = p₂ := by nlinarith
    subst hsum
    refine ⟨?_, ?_⟩ <;> rw [eq_div_iff h2bd.ne'] <;> linarith
  · rw [div_lt_div_iff_of_pos_left ha h2bd hbd]
    constructor <;> intro h <;> linarith
  · rw [div_eq_div_iff h2bd.ne' hbd.ne']
    constructor
    · intro h
      have : a * d = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · exact h'
    · intro h; subst h; ring

end TIO.ProductSelection

set_option linter.style.longLine false
#print axioms TIO.ProductSelection.tasteCDF
#print axioms TIO.ProductSelection.vertDemand
#print axioms TIO.ProductSelection.claim_2_1_1_a
#print axioms TIO.ProductSelection.footnote_2_1
#print axioms TIO.ProductSelection.claim_2_1_1_b
#print axioms TIO.ProductSelection.BuysHigh
#print axioms TIO.ProductSelection.BuysLow
#print axioms TIO.ProductSelection.demandHigh
#print axioms TIO.ProductSelection.demandLow
#print axioms TIO.ProductSelection.claim_2_1_1_c
#print axioms TIO.ProductSelection.claim_2_1_1_d
#print axioms TIO.ProductSelection.claim_2_1_1_e
#print axioms TIO.ProductSelection.cityU₁
#print axioms TIO.ProductSelection.cityU₂
#print axioms TIO.ProductSelection.BuysShop₁
#print axioms TIO.ProductSelection.BuysShop₂
#print axioms TIO.ProductSelection.cityD₁
#print axioms TIO.ProductSelection.cityD₂
#print axioms TIO.ProductSelection.xTilde
#print axioms TIO.ProductSelection.claim_2_1_2_a
#print axioms TIO.ProductSelection.claim_2_1_2_b
#print axioms TIO.ProductSelection.claim_2_1_2_c
#print axioms TIO.ProductSelection.claim_2_1_2_d
#print axioms TIO.ProductSelection.claim_2_1_2_e
#print axioms TIO.ProductSelection.claim_2_1_2_f
#print axioms TIO.ProductSelection.figure_2_2d
#print axioms TIO.ProductSelection.claim_2_1_3_a
#print axioms TIO.ProductSelection.cesIndex
#print axioms TIO.ProductSelection.claim_2_1_4_a
#print axioms TIO.ProductSelection.planWelfare
#print axioms TIO.ProductSelection.monoProfit
#print axioms TIO.ProductSelection.eq_2_1
#print axioms TIO.ProductSelection.hasDerivAt_grossSurplus_quality
#print axioms TIO.ProductSelection.eq_2_2
#print axioms TIO.ProductSelection.eq_2_3
#print axioms TIO.ProductSelection.eq_2_4
#print axioms TIO.ProductSelection.concave_max_gt_of_deriv_pos
#print axioms TIO.ProductSelection.concave_max_lt_of_deriv_neg
#print axioms TIO.ProductSelection.claim_2_2_1_a
#print axioms TIO.ProductSelection.claim_2_2_1_b
#print axioms TIO.ProductSelection.claim_2_2_1_c
#print axioms TIO.ProductSelection.claim_2_2_1_1_a
#print axioms TIO.ProductSelection.claim_2_2_1_1_b
#print axioms TIO.ProductSelection.claim_2_2_1_1_c
#print axioms TIO.ProductSelection.claim_2_2_1_1_d
#print axioms TIO.ProductSelection.swan_invariance
#print axioms TIO.ProductSelection.footnote_2_6
#print axioms TIO.ProductSelection.adProfit
#print axioms TIO.ProductSelection.claim_2_2_1_1_e
#print axioms TIO.ProductSelection.claim_2_2_1_1_f
#print axioms TIO.ProductSelection.elastP
#print axioms TIO.ProductSelection.elastS
#print axioms TIO.ProductSelection.claim_2_2_1_1_g
#print axioms TIO.ProductSelection.dorfman_steiner
#print axioms TIO.ProductSelection.exercise_2_1
#print axioms TIO.ProductSelection.footnote_2_8_a
#print axioms TIO.ProductSelection.footnote_2_8_b
#print axioms TIO.ProductSelection.avg_lt_of_strictMonoOn
#print axioms TIO.ProductSelection.lt_avg_of_strictAntiOn
#print axioms TIO.ProductSelection.claim_2_2_1_1_h
#print axioms TIO.ProductSelection.ex22Profit
#print axioms TIO.ProductSelection.ex22Welfare
#print axioms TIO.ProductSelection.ex22Welfare_eq
#print axioms TIO.ProductSelection.exercise_2_2_i
#print axioms TIO.ProductSelection.exercise_2_2_ii_monopoly
#print axioms TIO.ProductSelection.exercise_2_2_ii_planner
#print axioms TIO.ProductSelection.concaveOn_quadratic
#print axioms TIO.ProductSelection.claim_2_2_1_a_instance
#print axioms TIO.ProductSelection.claim_2_2_1_1_i
#print axioms TIO.ProductSelection.claim_2_2_2_1_a
#print axioms TIO.ProductSelection.claim_2_2_2_1_b
#print axioms TIO.ProductSelection.claim_2_2_2_1_c
#print axioms TIO.ProductSelection.claim_2_2_2_1_d
#print axioms TIO.ProductSelection.claim_2_2_2_1_e
#print axioms TIO.ProductSelection.oneSiteDemand
#print axioms TIO.ProductSelection.twoSiteDemand
#print axioms TIO.ProductSelection.oneSiteWelfare
#print axioms TIO.ProductSelection.twoSiteWelfare
#print axioms TIO.ProductSelection.oneSiteDemand_le
#print axioms TIO.ProductSelection.oneSiteDemand_cover
#print axioms TIO.ProductSelection.twoSiteDemand_cover
#print axioms TIO.ProductSelection.exercise_2_3_monopoly
#print axioms TIO.ProductSelection.exercise_2_3_planner
#print axioms TIO.ProductSelection.qualCost
#print axioms TIO.ProductSelection.qualValue
#print axioms TIO.ProductSelection.mhProfit
#print axioms TIO.ProductSelection.MHEquilibrium
#print axioms TIO.ProductSelection.MHEquilibrium.mk
#print axioms TIO.ProductSelection.MHEquilibrium.quality
#print axioms TIO.ProductSelection.MHEquilibrium.buy
#print axioms TIO.ProductSelection.MHEquilibrium.price
#print axioms TIO.ProductSelection.claim_2_3_1_1_a
#print axioms TIO.ProductSelection.claim_2_3_1_1_b
#print axioms TIO.ProductSelection.claim_2_3_1_1_c
#print axioms TIO.ProductSelection.highProfit
#print axioms TIO.ProductSelection.lowProfit
#print axioms TIO.ProductSelection.IsContEq
#print axioms TIO.ProductSelection.IsContEq.mk
#print axioms TIO.ProductSelection.IsContEq.β_mem
#print axioms TIO.ProductSelection.IsContEq.γ_mem
#print axioms TIO.ProductSelection.IsContEq.high
#print axioms TIO.ProductSelection.IsContEq.low
#print axioms TIO.ProductSelection.IsContEq.buy
#print axioms TIO.ProductSelection.IsContEq.stay
#print axioms TIO.ProductSelection.contProfit
#print axioms TIO.ProductSelection.InfEquilibrium
#print axioms TIO.ProductSelection.InfEquilibrium.mk
#print axioms TIO.ProductSelection.InfEquilibrium.cont
#print axioms TIO.ProductSelection.InfEquilibrium.price
#print axioms TIO.ProductSelection.claim_2_3_1_1_d
#print axioms TIO.ProductSelection.claim_2_3_1_1_e
#print axioms TIO.ProductSelection.contProfit_le
#print axioms TIO.ProductSelection.claim_2_3_1_1_f
#print axioms TIO.ProductSelection.footnote_2_11
#print axioms TIO.ProductSelection.footnote_2_12
#print axioms TIO.ProductSelection.footnote_2_13
#print axioms TIO.ProductSelection.claim_2_3_1_1_g
#print axioms TIO.ProductSelection.exercise_2_4
#print axioms TIO.ProductSelection.exercise_2_4_mono
#print axioms TIO.ProductSelection.claim_2_3_3_1_a
#print axioms TIO.ProductSelection.robinsonValue
#print axioms TIO.ProductSelection.avgOffered
#print axioms TIO.ProductSelection.claim_2_3_1_2_a
#print axioms TIO.ProductSelection.acceptSet_robinson
#print axioms TIO.ProductSelection.claim_2_3_1_2_b
#print axioms TIO.ProductSelection.claim_2_3_1_2_c
#print axioms TIO.ProductSelection.claim_2_3_1_2_d
#print axioms TIO.ProductSelection.footnote_2_16
#print axioms TIO.ProductSelection.claim_2_3_1_2_e
#print axioms TIO.ProductSelection.IsAssignment
#print axioms TIO.ProductSelection.pairGain
#print axioms TIO.ProductSelection.tradeSurplus
#print axioms TIO.ProductSelection.IsEfficientAssignment
#print axioms TIO.ProductSelection.exercise_2_5_i_exists
#print axioms TIO.ProductSelection.tradeSurplus_update
#print axioms TIO.ProductSelection.exists_free_car
#print axioms TIO.ProductSelection.exercise_2_5_i_volume
#print axioms TIO.ProductSelection.exercise_2_5_i_count
#print axioms TIO.ProductSelection.exercise_2_5_i_mix
#print axioms TIO.ProductSelection.carCDF
#print axioms TIO.ProductSelection.carAvg
#print axioms TIO.ProductSelection.carCut
#print axioms TIO.ProductSelection.carSupply
#print axioms TIO.ProductSelection.carAvgQ
#print axioms TIO.ProductSelection.carDemand
#print axioms TIO.ProductSelection.IsCarEq
#print axioms TIO.ProductSelection.exercise_2_5_ii_deriv
#print axioms TIO.ProductSelection.unifCDF
#print axioms TIO.ProductSelection.rampDensity
#print axioms TIO.ProductSelection.carCDF_ramp
#print axioms TIO.ProductSelection.carMoment_ramp
#print axioms TIO.ProductSelection.exercise_2_5_ii_upward
#print axioms TIO.ProductSelection.carCDF_one
#print axioms TIO.ProductSelection.carAvg_one
#print axioms TIO.ProductSelection.exercise_2_5_iii
#print axioms TIO.ProductSelection.exercise_2_5_iv
#print axioms TIO.ProductSelection.twoEqCDF
#print axioms TIO.ProductSelection.twoEqCDF_mono
#print axioms TIO.ProductSelection.exercise_2_5_iv_multiple
#print axioms TIO.ProductSelection.exercise_2_5_iv_counterexample
#print axioms TIO.ProductSelection.tradeGains
#print axioms TIO.ProductSelection.exercise_2_5_v
#print axioms TIO.ProductSelection.claim_2_6_1_1_a
#print axioms TIO.ProductSelection.claim_2_6_1_1_b
#print axioms TIO.ProductSelection.claim_2_6_1_1_c
#print axioms TIO.ProductSelection.gwDemand2
#print axioms TIO.ProductSelection.gw_profit_nonneg
#print axioms TIO.ProductSelection.claim_2_6_1_1_d
#print axioms TIO.ProductSelection.footnote_2_39
#print axioms TIO.ProductSelection.claim_2_6_1_1_e
#print axioms TIO.ProductSelection.claim_2_6_1_1_f
#print axioms TIO.ProductSelection.claim_2_6_1_1_g
#print axioms TIO.ProductSelection.claim_2_6_1_1_h
#print axioms TIO.ProductSelection.gwCost
#print axioms TIO.ProductSelection.exercise_2_6_reduction
#print axioms TIO.ProductSelection.gwCost_strictAnti
#print axioms TIO.ProductSelection.gwCost_tendsto
#print axioms TIO.ProductSelection.exercise_2_6
#print axioms TIO.ProductSelection.gwExpInstance
#print axioms TIO.ProductSelection.RevAccept
#print axioms TIO.ProductSelection.highPayoff
#print axioms TIO.ProductSelection.lowPayoff
#print axioms TIO.ProductSelection.IsRevealingEq
#print axioms TIO.ProductSelection.IsRevealingEq.mk
#print axioms TIO.ProductSelection.IsRevealingEq.nonneg
#print axioms TIO.ProductSelection.IsRevealingEq.accept
#print axioms TIO.ProductSelection.IsRevealingEq.high
#print axioms TIO.ProductSelection.IsRevealingEq.low
#print axioms TIO.ProductSelection.highPayoff_self
#print axioms TIO.ProductSelection.claim_2_6_1_2_a
#print axioms TIO.ProductSelection.isRevealingEq_of
#print axioms TIO.ProductSelection.claim_2_6_1_2_b
#print axioms TIO.ProductSelection.claim_2_6_1_2_c
#print axioms TIO.ProductSelection.claim_2_6_1_2_d
#print axioms TIO.ProductSelection.claim_2_6_1_2_e
#print axioms TIO.ProductSelection.footnote_2_42
#print axioms TIO.ProductSelection.remark_2_6_1_2
#print axioms TIO.ProductSelection.claim_2_6_1_2_f
#print axioms TIO.ProductSelection.twoTypeProfit
#print axioms TIO.ProductSelection.highOnlyProfit
#print axioms TIO.ProductSelection.v2All
#print axioms TIO.ProductSelection.v2High
#print axioms TIO.ProductSelection.twoTypeProfit_le
#print axioms TIO.ProductSelection.highOnlyProfit_le
#print axioms TIO.ProductSelection.exercise_2_7_i_S1
#print axioms TIO.ProductSelection.exercise_2_7_i_S2
#print axioms TIO.ProductSelection.period1
#print axioms TIO.ProductSelection.period2
#print axioms TIO.ProductSelection.devPayoff
#print axioms TIO.ProductSelection.BuyConsistent
#print axioms TIO.ProductSelection.IsTwoTypeSepEq
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.mk
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.ne
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.buyH₁
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.buyH₀
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.buyL₁
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.buyL₀
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.noMimicL
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.noMimicH
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.devH
#print axioms TIO.ProductSelection.IsTwoTypeSepEq.devL
#print axioms TIO.ProductSelection.exercise_2_7_ii_S1
#print axioms TIO.ProductSelection.exercise_2_7_ii_S2
#print axioms TIO.ProductSelection.kpBuys
#print axioms TIO.ProductSelection.kpReward
#print axioms TIO.ProductSelection.kpNext
#print axioms TIO.ProductSelection.kpState
#print axioms TIO.ProductSelection.kpPayoff
#print axioms TIO.ProductSelection.kpValue
#print axioms TIO.ProductSelection.kp_bellman
#print axioms TIO.ProductSelection.claim_2_6_2_1_a
#print axioms TIO.ProductSelection.kpPrescribed
#print axioms TIO.ProductSelection.claim_2_6_2_1_b
#print axioms TIO.ProductSelection.claim_2_6_2_1_c
#print axioms TIO.ProductSelection.claim_2_6_2_1_d
#print axioms TIO.ProductSelection.claim_2_6_2_1_e
#print axioms TIO.ProductSelection.claim_2_6_2_1_f
#print axioms TIO.ProductSelection.claim_2_6_2_1_g
#print axioms TIO.ProductSelection.fhValue
#print axioms TIO.ProductSelection.FHRational
#print axioms TIO.ProductSelection.claim_2_6_2_1_h
#print axioms TIO.ProductSelection.claim_2_6_2_1_i
#print axioms TIO.ProductSelection.repPosterior
#print axioms TIO.ProductSelection.repGain
#print axioms TIO.ProductSelection.IsRepEq
#print axioms TIO.ProductSelection.repPrice
#print axioms TIO.ProductSelection.repAlpha
#print axioms TIO.ProductSelection.repPosterior_mem
#print axioms TIO.ProductSelection.claim_2_6_2_2_a
#print axioms TIO.ProductSelection.claim_2_6_2_2_b
#print axioms TIO.ProductSelection.claim_2_6_2_2_c
#print axioms TIO.ProductSelection.exercise_2_8_limit
#print axioms TIO.ProductSelection.repAlphaClamp
#print axioms TIO.ProductSelection.claim_2_6_2_2_d
#print axioms TIO.ProductSelection.kmrwLow
#print axioms TIO.ProductSelection.kmrwHigh
#print axioms TIO.ProductSelection.kmrwCont
#print axioms TIO.ProductSelection.KMRWEq
#print axioms TIO.ProductSelection.kmrwK
#print axioms TIO.ProductSelection.exercise_2_9_K
#print axioms TIO.ProductSelection.exercise_2_9_reveal
#print axioms TIO.ProductSelection.exercise_2_9_reveal_exists
#print axioms TIO.ProductSelection.kmrwV
#print axioms TIO.ProductSelection.kmrwα
#print axioms TIO.ProductSelection.kmrwV_cut
#print axioms TIO.ProductSelection.kmrwV_mono
#print axioms TIO.ProductSelection.exercise_2_9_pool
#print axioms TIO.ProductSelection.exercise_2_9_long
#print axioms TIO.ProductSelection.review_exercise_7_i
#print axioms TIO.ProductSelection.review_exercise_7_ii
#print axioms TIO.ProductSelection.re8Expect
#print axioms TIO.ProductSelection.re8Posterior
#print axioms TIO.ProductSelection.re8Period2
#print axioms TIO.ProductSelection.re8Pay
#print axioms TIO.ProductSelection.review_exercise_8_period2
#print axioms TIO.ProductSelection.review_exercise_8_i
#print axioms TIO.ProductSelection.re8MonoWelfare
#print axioms TIO.ProductSelection.review_exercise_8_i_welfare
#print axioms TIO.ProductSelection.re8Share
#print axioms TIO.ProductSelection.re8Profit2
#print axioms TIO.ProductSelection.IsRe8NE
#print axioms TIO.ProductSelection.re8_profit_nonneg
#print axioms TIO.ProductSelection.re8_profit_le_zero
#print axioms TIO.ProductSelection.review_exercise_8_ii_bertrand
#print axioms TIO.ProductSelection.review_exercise_8_ii
#print axioms TIO.ProductSelection.review_exercise_8_ii_instance
#print axioms TIO.ProductSelection.review_exercise_8_ii_separated
#print axioms TIO.ProductSelection.re8Cont
#print axioms TIO.ProductSelection.re8DuoPay
#print axioms TIO.ProductSelection.review_exercise_8_ii_low
#print axioms TIO.ProductSelection.re8DuoWelfare
#print axioms TIO.ProductSelection.review_exercise_8_ii_welfare
#print axioms TIO.ProductSelection.review_exercise_8_instance
#print axioms TIO.ProductSelection.re9Demand
#print axioms TIO.ProductSelection.re9Profit
#print axioms TIO.ProductSelection.re9Joint
#print axioms TIO.ProductSelection.review_exercise_9_i
#print axioms TIO.ProductSelection.review_exercise_9_ii
#print axioms TIO.ProductSelection.re9BR
#print axioms TIO.ProductSelection.review_exercise_9_iii
#print axioms TIO.ProductSelection.review_exercise_9_iv
