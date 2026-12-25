/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.SingleAgent
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The seller's expected revenue and posted prices

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 7-8 and 14-17).

The type is distributed on `[lo, hi]`, `0 ≤ lo`, with a law `m`. The book's `F` has a strictly
positive density on `[lo, hi]`; this is `MWG.MechanismDesign.TypeDensity`, with law `D.measure` and
distribution function `D.cdf`. Most results here hold for every probability measure `m` with
`m [lo, hi]ᶜ = 0`; then `1 - F(p)` is replaced by the probability `m [p, ∞)` of a value of at
least `p`.

* `DirectMechanism.revenue`, `DirectMechanism.IsFeasible` (allocation in `[0, 1]`, IC and IR) and
  `DirectMechanism.IsOptimal` (maximal revenue among all feasible mechanisms).
* `postedPrice p x`: the price `p`, where the indifferent type `p` buys with probability `x`.
  `claim_2_2_posted_price_revenue`: its revenue is `p (1 - F(p))`.
* `exists_optimal_price`, `claim_2_2_optimal_price_exists`: an optimal price exists.
* `lemma_2_5`: at an optimum the participation constraint of the lowest type binds.
* `ruleRevenue`: the revenue (2.15) from an increasing `q` if the lowest type gets zero.
* `claim_2_2_nonstochastic`: increasing `{0, 1}`-valued allocations are thresholds.
-/

namespace Borgers.Screening

open MeasureTheory Filter Topology MWG.MechanismDesign

/-- An increasing function on `[lo, hi]` is integrable for every finite law on `[lo, hi]`. -/
theorem integrable_of_monotoneOn_Icc {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ}
    (hle : lo ≤ hi) (hm : m (Set.Icc lo hi)ᶜ = 0) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc lo hi)) : Integrable f m := by
  have h1 : IntegrableOn f (Set.Icc lo hi) m :=
    hf.integrableOn_of_measure_ne_top (isLeast_Icc hle) (isGreatest_Icc hle)
      (measure_ne_top _ _) measurableSet_Icc
  have h2 : ∀ᵐ x ∂m, x ∈ Set.Icc lo hi := mem_ae_iff.2 hm
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h2] at h1

namespace DirectMechanism

/-- The seller's expected revenue when the type has the law `m` and the buyer tells the truth. -/
noncomputable def revenue (K : DirectMechanism) (m : Measure ℝ) : ℝ := ∫ θ, K.t θ ∂m

/-- The mechanisms from which the seller chooses: the allocation is a probability, and the
mechanism is incentive compatible and individually rational. -/
def IsFeasible (K : DirectMechanism) (T : Set ℝ) : Prop :=
  K.IsUnitAlloc T ∧ K.IsIC T ∧ K.IsIR T

/-- The mechanism maximises expected revenue among all feasible mechanisms. -/
def IsOptimal (K : DirectMechanism) (m : Measure ℝ) (T : Set ℝ) : Prop :=
  K.IsFeasible T ∧ ∀ K' : DirectMechanism, K'.IsFeasible T → K'.revenue m ≤ K.revenue m

theorem revenue_congr {K K' : DirectMechanism} {m : Measure ℝ} {T : Set ℝ} (hm : m Tᶜ = 0)
    (h : ∀ θ ∈ T, K.t θ = K'.t θ) : K.revenue m = K'.revenue m :=
  integral_congr_ae (by filter_upwards [mem_ae_iff.2 hm] with θ hθ using h θ hθ)

end DirectMechanism

/-! ### Posted prices -/

/-- The posted price `p` as a direct mechanism: types above `p` buy, types below `p` do not, and the
indifferent type `p` buys with probability `x`. -/
noncomputable def postedPrice (p x : ℝ) : DirectMechanism where
  q θ := if p < θ then 1 else if θ = p then x else 0
  t θ := p * (if p < θ then 1 else if θ = p then x else 0)

theorem postedPrice_t (p x θ : ℝ) : (postedPrice p x).t θ = p * (postedPrice p x).q θ := rfl

theorem postedPrice_of_gt {p x θ : ℝ} (h : p < θ) :
    (postedPrice p x).q θ = 1 ∧ (postedPrice p x).t θ = p := by simp [postedPrice, h]

theorem postedPrice_of_lt {p x θ : ℝ} (h : θ < p) :
    (postedPrice p x).q θ = 0 ∧ (postedPrice p x).t θ = 0 := by
  simp [postedPrice, h.le, h.ne]

theorem postedPrice_self (p x : ℝ) :
    (postedPrice p x).q p = x ∧ (postedPrice p x).t p = p * x := by simp [postedPrice]

theorem postedPrice_payoff (p x θ : ℝ) :
    (postedPrice p x).payoff θ = (θ - p) * (postedPrice p x).q θ := by
  rw [DirectMechanism.payoff, postedPrice_t]
  ring

theorem postedPrice_mem {p x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    (postedPrice p x).q θ ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [postedPrice]
  split_ifs
  exacts [⟨zero_le_one, le_rfl⟩, hx, ⟨le_rfl, zero_le_one⟩]

/-- A posted price is incentive compatible and individually rational on every set of types. -/
theorem postedPrice_isFeasible {p x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (T : Set ℝ) :
    (postedPrice p x).IsFeasible T := by
  refine ⟨fun θ _ => postedPrice_mem hx θ, fun θ _ r _ => ?_, fun θ _ => ?_⟩
  · have hr := postedPrice_mem (p := p) hx r
    rw [postedPrice_payoff, postedPrice_t, ← sub_mul]
    rcases lt_trichotomy θ p with h | h | h
    · rw [(postedPrice_of_lt h).1]
      nlinarith [hr.1]
    · simp [h]
    · rw [(postedPrice_of_gt h).1]
      nlinarith [hr.2]
  · rw [postedPrice_payoff]
    rcases lt_trichotomy θ p with h | h | h
    · simp [(postedPrice_of_lt (x := x) h).1]
    · simp [h]
    · rw [(postedPrice_of_gt h).1]
      linarith

/-- The probability that the good is sold at the price `p`, and the revenue. -/
theorem postedPrice_revenue (m : Measure ℝ) [IsFiniteMeasure m] (p x : ℝ) :
    ∫ θ, (postedPrice p x).q θ ∂m = m.real (Set.Ioi p) + x * m.real {p} ∧
      (postedPrice p x).revenue m = p * (m.real (Set.Ioi p) + x * m.real {p}) := by
  have e : (postedPrice p x).q = fun θ =>
      (Set.Ioi p).indicator (fun _ => (1 : ℝ)) θ + ({p} : Set ℝ).indicator (fun _ => x) θ := by
    funext θ
    rcases lt_trichotomy θ p with h | h | h
    · simp [(postedPrice_of_lt (x := x) h).1, h.le, h.ne]
    · simp [h, (postedPrice_self p x).1]
    · simp [(postedPrice_of_gt (x := x) h).1, h, h.ne']
  have h1 : ∫ θ, (postedPrice p x).q θ ∂m = m.real (Set.Ioi p) + x * m.real {p} := by
    rw [e, integral_add ((integrable_const _).indicator measurableSet_Ioi)
      ((integrable_const _).indicator (measurableSet_singleton p)),
      integral_indicator_const _ measurableSet_Ioi,
      integral_indicator_const _ (measurableSet_singleton p)]
    simp [mul_comm]
  refine ⟨h1, ?_⟩
  rw [← h1, DirectMechanism.revenue, ← integral_const_mul]
  rfl

/-- If the indifferent type buys, the price `p` is paid with probability `m [p, ∞)`. -/
theorem postedPrice_one_revenue (m : Measure ℝ) [IsFiniteMeasure m] (p : ℝ) :
    (postedPrice p 1).revenue m = p * m.real (Set.Ici p) := by
  rw [(postedPrice_revenue m p 1).2, one_mul, add_comm,
    ← measureReal_union (by simp) measurableSet_Ioi, Set.singleton_union, Set.Ioi_insert]

/-- Without an atom at `p` the decision of the indifferent type does not matter for revenue. -/
theorem postedPrice_revenue_of_noAtom (m : Measure ℝ) [IsFiniteMeasure m] {p : ℝ}
    (hp : m {p} = 0) (x : ℝ) : (postedPrice p x).revenue m = p * m.real (Set.Ici p) := by
  rw [← postedPrice_one_revenue, (postedPrice_revenue m p x).2, (postedPrice_revenue m p 1).2]
  simp [measureReal_def, hp]

/-- Börgers, pp. 7-8. If the value has the distribution function `F` with a positive density on
`[lo, hi]`, it is at most `p` with probability `F(p)`, the price `p` is accepted with probability
`1 - F(p)`, and expected revenue is `p (1 - F(p))`; what the indifferent type does is irrelevant. -/
theorem claim_2_2_posted_price_revenue (D : TypeDensity) {p : ℝ} (hp : p ∈ Set.Icc D.lo D.hi)
    (x : ℝ) : D.measure.real (Set.Iic p) = D.cdf p ∧
      ∫ θ, (postedPrice p x).q θ ∂D.measure = 1 - D.cdf p ∧
      (postedPrice p x).revenue D.measure = p * (1 - D.cdf p) := by
  have := D.isProbabilityMeasure
  refine ⟨D.measureReal_Iic hp, ?_, ?_⟩
  · have h0 : D.measure.real {p} = 0 := by simp [measureReal_def, D.measure_singleton p]
    rw [(postedPrice_revenue D.measure p x).1, h0, mul_zero, add_zero, ← D.measureReal_Ici hp,
      ← Set.Ioi_insert, ← Set.singleton_union, measureReal_union (by simp) measurableSet_Ioi, h0,
      zero_add]
  · rw [postedPrice_revenue_of_noAtom _ (D.measure_singleton p), D.measureReal_Ici hp]

/-- For every finite law `m` and every interval of nonnegative prices, some price maximises
`p · m [p, ∞)`. -/
theorem exists_optimal_price (m : Measure ℝ) [IsFiniteMeasure m] {lo hi : ℝ} (h0 : 0 ≤ lo)
    (hle : lo ≤ hi) : ∃ p ∈ Set.Icc lo hi, ∀ p' ∈ Set.Icc lo hi,
      p' * m.real (Set.Ici p') ≤ p * m.real (Set.Ici p) := by
  have husc : UpperSemicontinuousOn (fun p => p * m.real (Set.Ici p)) (Set.Icc lo hi) := by
    intro p _ y hy
    have hlim : Tendsto (fun n : ℕ => p * m.real (Set.Ici (p - 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (p * m.real (Set.Ici p))) := by
      have h1 : Antitone fun n : ℕ => Set.Ici (p - 1 / ((n : ℝ) + 1)) := by
        intro a b hab
        refine Set.Ici_subset_Ici.2 (sub_le_sub_left ?_ _)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
      have h2 : ⋂ n : ℕ, Set.Ici (p - 1 / ((n : ℝ) + 1)) = Set.Ici p := by
        ext z
        simp only [Set.mem_iInter, Set.mem_Ici]
        refine ⟨fun h => ?_, fun h n => ?_⟩
        · have h' : Tendsto (fun n : ℕ => p - 1 / ((n : ℝ) + 1)) atTop (𝓝 p) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub p
          exact le_of_tendsto h' (Eventually.of_forall h)
        · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have h3 := tendsto_measure_iInter_atTop (μ := m)
        (fun n : ℕ => (measurableSet_Ici (a := p - 1 / ((n : ℝ) + 1))).nullMeasurableSet) h1
        ⟨0, measure_ne_top _ _⟩
      rw [h2] at h3
      exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3).const_mul p
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hy)).exists
    set a := p - 1 / ((n : ℝ) + 1) with ha
    have hap : a < p := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hc : Tendsto (fun p' => p' * m.real (Set.Ici a)) (𝓝 p) (𝓝 (p * m.real (Set.Ici a))) :=
      (continuous_id.mul continuous_const).tendsto p
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hn)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hap), self_mem_nhdsWithin] with p' h1 h2 h3
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (h0.trans h3.1)) h1
    exact measureReal_mono (Set.Ici_subset_Ici.2 (le_of_lt h2))
  obtain ⟨p, hp, hmax⟩ := husc.exists_isMaxOn
    (Set.nonempty_Icc.2 hle) isCompact_Icc
  exact ⟨p, hp, fun p' hp' => hmax hp'⟩

/-- Börgers, p. 8: some price maximises `p (1 - F(p))`, so the argmax in Proposition 2.5 is not
empty. -/
theorem claim_2_2_optimal_price_exists (D : TypeDensity) (h0 : 0 ≤ D.lo) :
    ∃ p ∈ Set.Icc D.lo D.hi, ∀ p' ∈ Set.Icc D.lo D.hi,
      p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p) := by
  have := D.isProbabilityMeasure
  obtain ⟨p, hp, h⟩ := exists_optimal_price D.measure h0 D.lo_lt_hi.le
  refine ⟨p, hp, fun p' hp' => ?_⟩
  rw [← D.measureReal_Ici hp, ← D.measureReal_Ici hp']
  exact h p' hp'

/-! ### The lowest type's payment and formula (2.15) -/

variable {m : Measure ℝ} {lo hi : ℝ}

/-- **Lemma 2.5** (Börgers, pp. 14-15), for every law of types on `[lo, hi]`. If a feasible
mechanism maximises expected revenue, then `t(lo) = lo q(lo)`. -/
theorem lemma_2_5 [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {K : DirectMechanism} (hK : K.IsOptimal m (Set.Icc lo hi)) :
    K.t lo = lo * K.q lo := by
  obtain ⟨⟨hq, hic, hir⟩, hopt⟩ := hK
  have h1 : K.t lo ≤ lo * K.q lo := (proposition_2_3 hle hic hq).2.1 hir
  -- raise all payments by the utility of the lowest type
  let K' : DirectMechanism := ⟨K.q, fun θ => K.t θ + (lo * K.q lo - K.t lo)⟩
  have hic' : K'.IsIC (Set.Icc lo hi) := fun θ hθ r hr => by
    have := hic θ hθ r hr
    simp only [K', DirectMechanism.payoff] at this ⊢
    linarith
  have hir' : K'.IsIR (Set.Icc lo hi) :=
    (proposition_2_3 hle hic' hq).1.2 (by simp [K', DirectMechanism.payoff])
  have h2 := hopt K' ⟨hq, hic', hir'⟩
  have hint := integrable_of_monotoneOn_Icc hle hm (hic.monotoneOn_t fun θ hθ => h0.trans hθ.1)
  have h3 : K'.revenue m = K.revenue m + (lo * K.q lo - K.t lo) := by
    simp only [DirectMechanism.revenue, K']
    rw [integral_add hint (integrable_const _)]
    simp
  linarith

/-- The expected value of the payments (2.15), `θ q(θ) - ∫_{lo}^{θ} q(x) dx` (Börgers, p. 15): the
seller's objective as a function of the allocation `q`. -/
noncomputable def ruleRevenue (m : Measure ℝ) (lo : ℝ) (q : ℝ → ℝ) : ℝ :=
  ∫ θ, (θ * q θ - ∫ x in lo..θ, q x) ∂m

/-- The mechanism with allocation `q` and the payments (2.15). -/
noncomputable def rentMechanism (lo : ℝ) (q : ℝ → ℝ) : DirectMechanism where
  q := q
  t θ := θ * q θ - ∫ x in lo..θ, q x

/-- **(2.15)** (Börgers, p. 15). For every increasing `q` with values in `[0, 1]` the payments
(2.15) give a feasible mechanism; the lowest type has utility zero, and the utility of type `θ`, his
information rent, is `∫_{lo}^{θ} q(x) dx`. -/
theorem claim_2_2_equation_2_15 (hle : lo ≤ hi) {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Icc lo hi))
    (hq1 : ∀ θ ∈ Set.Icc lo hi, q θ ∈ Set.Icc (0 : ℝ) 1) :
    (rentMechanism lo q).IsFeasible (Set.Icc lo hi) ∧ (rentMechanism lo q).payoff lo = 0 ∧
      (∀ θ, (rentMechanism lo q).payoff θ = ∫ x in lo..θ, q x) ∧
      (rentMechanism lo q).revenue m = ruleRevenue m lo q := by
  have hu : ∀ θ, (rentMechanism lo q).payoff θ = ∫ x in lo..θ, q x := fun θ => by
    simp [DirectMechanism.payoff, rentMechanism]
  have hlo : (rentMechanism lo q).payoff lo = 0 := by simp [hu]
  have hic : (rentMechanism lo q).IsIC (Set.Icc lo hi) :=
    DirectMechanism.isIC_iff_payoff.2 ⟨hq, fun θ _ => by rw [hlo, hu, zero_add]; rfl⟩
  exact ⟨⟨hq1, hic, (proposition_2_3 hle hic hq1).1.2 hlo.ge⟩, hlo, hu, rfl⟩

/-- The payment (2.15) is integrable, and so are its two parts. -/
theorem integrable_rent [IsFiniteMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Icc lo hi))
    (hq1 : ∀ θ ∈ Set.Icc lo hi, q θ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun θ => θ * q θ - ∫ x in lo..θ, q x) m ∧ Integrable (fun θ => θ * q θ) m ∧
      Integrable (fun θ => ∫ x in lo..θ, q x) m := by
  have h1 : MonotoneOn (fun θ => θ * q θ) (Set.Icc lo hi) := fun x hx y hy hxy =>
    mul_le_mul hxy (hq hx hy hxy) (hq1 x hx).1 (h0.trans hy.1)
  have hf := claim_2_2_equation_2_15 (m := m) hle hq hq1
  have h2 : MonotoneOn (fun θ => ∫ x in lo..θ, q x) (Set.Icc lo hi) := by
    have := hf.1.2.1.monotoneOn_payoff fun θ hθ => (hq1 θ hθ).1
    exact this.congr fun θ _ => hf.2.2.1 θ
  have i1 := integrable_of_monotoneOn_Icc hle hm h1
  have i2 := integrable_of_monotoneOn_Icc hle hm h2
  exact ⟨i1.sub i2, i1, i2⟩

/-- Börgers, p. 15. The revenue of a feasible mechanism is the value of (2.15) at its allocation
minus the utility of the lowest type, so it is at most the value of (2.15). -/
theorem revenue_eq_ruleRevenue [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {K : DirectMechanism} (hK : K.IsFeasible (Set.Icc lo hi)) :
    K.revenue m = ruleRevenue m lo K.q - K.payoff lo ∧ K.revenue m ≤ ruleRevenue m lo K.q := by
  obtain ⟨hq, hic, hir⟩ := hK
  have h1 : K.revenue m = ruleRevenue m lo K.q - K.payoff lo := by
    have hi1 := (integrable_rent h0 hle hm hic.monotoneOn_q hq).1
    have : ruleRevenue m lo K.q - K.payoff lo =
        ∫ θ, ((θ * K.q θ - ∫ x in lo..θ, K.q x) - K.payoff lo) ∂m := by
      rw [integral_sub hi1 (integrable_const _)]
      simp [ruleRevenue]
    rw [this]
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hm] with θ hθ
    have := hic.payoff_eq hθ
    unfold DirectMechanism.payoff at this ⊢
    linarith
  have h2 := hir lo ⟨le_rfl, hle⟩
  exact ⟨h1, by linarith⟩

/-- Only the values of `q` on `[lo, hi]` matter for (2.15). -/
theorem ruleRevenue_congr (hm : m (Set.Icc lo hi)ᶜ = 0) {q q' : ℝ → ℝ}
    (h : ∀ θ ∈ Set.Icc lo hi, q θ = q' θ) : ruleRevenue m lo q = ruleRevenue m lo q' := by
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 hm] with θ hθ
  rw [h θ hθ]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hθ.1] at hx
  exact h x ⟨hx.1, hx.2.trans hθ.2⟩

/-- For a posted price `p ∈ [lo, hi]` the payments (2.15) are those of the posted price. -/
theorem rent_postedPrice {p x θ : ℝ} (hp : p ∈ Set.Icc lo hi) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc lo hi) :
    θ * (postedPrice p x).q θ - ∫ y in lo..θ, (postedPrice p x).q y = (postedPrice p x).t θ := by
  rw [((postedPrice_isFeasible hx (Set.Icc lo hi)).2.1).t_eq hθ, postedPrice_t]
  rcases hp.1.eq_or_lt with h | h
  · rw [h]; ring
  · rw [(postedPrice_of_lt h).1]; ring

theorem ruleRevenue_postedPrice (hm : m (Set.Icc lo hi)ᶜ = 0) {p x : ℝ}
    (hp : p ∈ Set.Icc lo hi) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ruleRevenue m lo (postedPrice p x).q = (postedPrice p x).revenue m :=
  integral_congr_ae (by
    filter_upwards [mem_ae_iff.2 hm] with θ hθ using rent_postedPrice hp hx hθ)

/-- Börgers, p. 17. A nonstochastic allocation, `q(θ) ∈ {0, 1}` for all `θ`, is increasing on
`[lo, hi]` iff there is some `p ∈ [lo, hi]` with `q(θ) = 0` for `θ < p` and `q(θ) = 1` for
`θ > p`. -/
theorem claim_2_2_nonstochastic (hle : lo ≤ hi) {q : ℝ → ℝ}
    (hq : ∀ θ ∈ Set.Icc lo hi, q θ = 0 ∨ q θ = 1) :
    MonotoneOn q (Set.Icc lo hi) ↔ ∃ p ∈ Set.Icc lo hi,
      ∀ θ ∈ Set.Icc lo hi, (θ < p → q θ = 0) ∧ (p < θ → q θ = 1) := by
  constructor
  · intro hmono
    by_cases hne : ∃ θ ∈ Set.Icc lo hi, q θ = 1
    · set A := {θ | θ ∈ Set.Icc lo hi ∧ q θ = 1}
      have hA : A.Nonempty := hne
      have hb : BddBelow A := ⟨lo, fun θ hθ => hθ.1.1⟩
      have hpm : sInf A ∈ Set.Icc lo hi := by
        obtain ⟨a, ha⟩ := hA
        exact ⟨le_csInf ⟨a, ha⟩ fun θ hθ => hθ.1.1, (csInf_le hb ha).trans ha.1.2⟩
      refine ⟨sInf A, hpm, fun θ hθ => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact (hq θ hθ).resolve_right fun h1 => absurd (csInf_le hb ⟨hθ, h1⟩) (not_le.2 h)
      · obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hA h
        refine (hq θ hθ).resolve_left fun h1 => ?_
        have := hmono ha.1 hθ hlt.le
        rw [ha.2, h1] at this
        linarith
    · push Not at hne
      exact ⟨hi, ⟨hle, le_rfl⟩, fun θ hθ => ⟨fun _ => (hq θ hθ).resolve_right (hne θ hθ),
        fun h => absurd hθ.2 (not_le.2 h)⟩⟩
  · rintro ⟨p, _, h⟩ x hx y hy hxy
    rcases lt_or_ge x p with h1 | h1
    · rw [(h x hx).1 h1]
      rcases hq y hy with h2 | h2 <;> simp [h2]
    · rcases h1.eq_or_lt with h1 | h1
      · rcases hxy.eq_or_lt with h2 | h2
        · rw [h2]
        · rw [(h y hy).2 (h1 ▸ h2)]
          rcases hq x hx with h3 | h3 <;> simp [h3]
      · rw [(h x hx).2 h1, (h y hy).2 (h1.trans_le hxy)]

/-- An allocation that is `0` below `p`, `1` above `p` and in `[0, 1]` at `p` is the allocation of
the posted price `p`. -/
theorem eq_postedPrice_of_threshold {p : ℝ} {q : ℝ → ℝ} {T : Set ℝ}
    (h : ∀ θ ∈ T, (θ < p → q θ = 0) ∧ (p < θ → q θ = 1)) :
    ∀ θ ∈ T, q θ = (postedPrice p (q p)).q θ := by
  intro θ hθ
  rcases lt_trichotomy θ p with h1 | h1 | h1
  · rw [(h θ hθ).1 h1, (postedPrice_of_lt h1).1]
  · rw [h1, (postedPrice_self _ _).1]
  · rw [(h θ hθ).2 h1, (postedPrice_of_gt h1).1]

/-- An increasing nonstochastic allocation is a posted price `p`, and its revenue (2.15) is at most
`p · m [p, ∞)`. -/
theorem ruleRevenue_nonstochastic_le [IsFiniteMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ} (hmono : MonotoneOn q (Set.Icc lo hi))
    (hq : ∀ θ ∈ Set.Icc lo hi, q θ = 0 ∨ q θ = 1) :
    ∃ p ∈ Set.Icc lo hi, (∀ θ ∈ Set.Icc lo hi, (θ < p → q θ = 0) ∧ (p < θ → q θ = 1)) ∧
      ruleRevenue m lo q ≤ p * m.real (Set.Ici p) := by
  obtain ⟨p, hp, h⟩ := (claim_2_2_nonstochastic hle hq).1 hmono
  have hx : q p ∈ Set.Icc (0 : ℝ) 1 := by rcases hq p hp with h | h <;> simp [h]
  refine ⟨p, hp, h, ?_⟩
  rw [ruleRevenue_congr hm (eq_postedPrice_of_threshold h), ruleRevenue_postedPrice hm hp hx,
    ← postedPrice_one_revenue, (postedPrice_revenue m p _).2, (postedPrice_revenue m p _).2]
  refine mul_le_mul_of_nonneg_left ?_ (h0.trans hp.1)
  gcongr
  exact hx.2

/-- The revenue (2.15) as a linear functional of `q`:
`∫ θ q(θ) dm - ∫_{lo}^{hi} q(x) m[x, ∞) dx`. -/
theorem ruleRevenue_eq [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Icc lo hi))
    (hq1 : ∀ θ ∈ Set.Icc lo hi, q θ ∈ Set.Icc (0 : ℝ) 1) :
    ruleRevenue m lo q = ∫ θ, θ * q θ ∂m - ∫ x in lo..hi, q x * m.real (Set.Ici x) := by
  obtain ⟨-, i1, i2⟩ := integrable_rent h0 hle hm hq hq1
  rw [ruleRevenue, integral_sub i1 i2, td_integral_integral_eq m hle hm]
  rw [← Set.uIcc_of_le hle] at hq
  exact hq.intervalIntegrable

end Borgers.Screening
