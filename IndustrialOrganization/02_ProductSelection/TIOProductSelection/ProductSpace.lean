/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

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
