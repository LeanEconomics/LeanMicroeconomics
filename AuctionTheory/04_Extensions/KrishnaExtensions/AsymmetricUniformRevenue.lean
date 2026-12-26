/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricUniform
import KrishnaExtensions.AsymmetricRevenue

/-!
# Revenue with asymmetric uniform distributions

Krishna, *Auction Theory*, §4.3.2, Example 4.3 (pp. 51-52): the first-price auction can bring a
higher expected revenue than the second-price auction. The revenues are those of the auction formats
at the equilibria `uniformBid` and truthful bidding, computed from the distributions of the actual
selling prices.

* `claim_4_3_d`: the remark at the end of the example, for all `ω_1 ≠ ω_2`: the expected revenue of
  the first-price auction is higher. For `ω_1 = ω_2` the two are equal (`claim_4_3_d_symmetric`).
* `example_4_3_second_cdf`, `example_4_3_first_cdf`: the price distributions for
  `ω_1 = 1/(1-α)`, `ω_2 = 1/(1+α)`; they are increasing and decreasing in `α`.
* `example_4_3`, `example_4_3_monotone`: the revenue comparison, and the revenues as functions of
  `α ∈ [0, 1)`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {w : Fin 2 → ℝ}

/-- The laws of the two uniformly distributed values. -/
noncomputable def uniformLaws (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (i : Fin 2) : Measure ℝ :=
  (uniformPair w hw i).law

theorem uniformLaws_prob (hw : ∀ i, 0 < w i) (i : Fin 2) :
    IsProbabilityMeasure (uniformLaws w hw i) := (uniformPair w hw i).isProbabilityMeasure_law

theorem uniformLaws_ae (hw : ∀ i, 0 < w i) (i : Fin 2) :
    ∀ᵐ t ∂(uniformLaws w hw i), t ∈ Set.Ioo 0 (w i) := ae_mem_Ioo (uniformPair_ω hw) i

theorem uniformLaws_cdf (hw : ∀ i, 0 < w i) (i : Fin 2) {p : ℝ} (hp : p ∈ Set.Icc 0 (w i)) :
    (uniformLaws w hw i).real (Set.Iic p) = p / w i := by
  rw [uniformLaws, ← ValueDist.F_eq_measureReal, uniformPair, ValueDist.uniformDist_F _ hp]

theorem uniformBid_aemeasurable (hw : ∀ i, 0 < w i) (i : Fin 2) :
    AEMeasurable (uniformBid w i) (uniformLaws w hw i) := by
  unfold uniformBid
  exact (measurable_id.div (measurable_const.add
    ((measurable_const.sub (measurable_const.mul (measurable_id.pow_const 2))).sqrt))).aemeasurable

/-- The bids are between `0` and `b̄`. -/
theorem uniformBid_ae_mem (hw : ∀ i, 0 < w i) (i : Fin 2) :
    ∀ᵐ t ∂(uniformLaws w hw i), 0 ≤ uniformBid w i t ∧ uniformBid w i t ≤ uniformTop w := by
  filter_upwards [uniformLaws_ae hw i] with t ht
  refine ⟨uniformBid_nonneg w i ht.1.le, ?_⟩
  rw [← uniformBid_top hw i]
  exact ((equation_4_27_equilibrium hw).1 i).monotoneOn ⟨ht.1.le, ht.2.le⟩
    ⟨(hw i).le, le_rfl⟩ ht.2.le

/-- **The distribution of the equilibrium bids**: `H_i(p) = F_i(φ_i(p)) = φ_i(p) / ω_i`. -/
theorem uniformBid_cdf (hw : ∀ i, 0 < w i) (i : Fin 2) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (uniformTop w)) :
    (uniformLaws w hw i).real {t | uniformBid w i t ≤ p} = uniformInverse w i p / w i := by
  have hs := (equation_4_27_equilibrium hw).1 i
  have hmem : uniformInverse w i p ∈ Set.Icc 0 (w i) := by
    rcases hp.1.eq_or_lt with h | h
    · rw [← h, uniformInverse_zero]; exact ⟨le_rfl, (hw i).le⟩
    rcases hp.2.eq_or_lt with h2 | h2
    · rw [h2, uniformInverse_top hw]; exact ⟨(hw i).le, le_rfl⟩
    · have := uniformInverse_bounds hw i ⟨h, h2⟩
      exact ⟨(h.trans this.1).le, this.2.le⟩
  rw [← uniformLaws_cdf hw i hmem]
  refine measureReal_congr ?_
  filter_upwards [uniformLaws_ae hw i] with t ht
  refine propext ?_
  change uniformBid w i t ≤ p ↔ t ≤ uniformInverse w i p
  rw [← hs.le_iff_le ⟨ht.1.le, ht.2.le⟩ hmem, uniformBid_inverse hw i hp]

/-- `H_1(p) H_2(p) = 4p² / (ω_1 ω_2 (1 - k² p⁴))`. -/
theorem uniform_price_product (hw : ∀ i, 0 < w i) {p : ℝ} (hp : p ∈ Set.Icc 0 (uniformTop w)) :
    uniformInverse w 0 p / w 0 * (uniformInverse w 1 p / w 1) =
      4 * p ^ 2 / (w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4)) := by
  have h0 := uniformK_add_pos hw 0 hp
  have h1 := uniformK_add_pos hw 1 hp
  have hk : uniformK w 1 = -uniformK w 0 := by rw [← uniformK_rival, rival_zero]
  rw [hk] at h1
  rw [uniformInverse, uniformInverse, hk, div_div, div_div, div_mul_div_comm]
  congr 1
  · ring
  · ring

/-- The expected revenue of the first-price auction as an integral. -/
theorem uniform_first_revenue (hw : ∀ i, 0 < w i) :
    (firstPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (uniformBid w) =
      ∫ p in (0 : ℝ)..uniformTop w,
        (1 - 4 * p ^ 2 / (w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4))) := by
  have := uniformLaws_prob hw
  have hB := (uniformTop_pos hw).le
  rw [expRevenue_first (uniformBid_aemeasurable hw) hB (uniformBid_ae_mem hw)]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le hB] at hp
  simp only [uniformBid_cdf hw _ hp, uniform_price_product hw hp]

/-- The expected revenue of the second-price auction: `ω_j/2 - ω_j²/(6 ω_i)` if `ω_j ≤ ω_i`. -/
theorem uniform_second_revenue (hw : ∀ i, 0 < w i) {j : Fin 2} (hj : w j ≤ w (rival j)) :
    (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) =
      w j / 2 - w j ^ 2 / (6 * w (rival j)) := by
  have := uniformLaws_prob hw
  have h1 := hw j
  have h2 := hw (rival j)
  have h3 : (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) =
      ∫ p in (0 : ℝ)..w j, (1 - (1 / w j + 1 / w (rival j)) * p +
        1 / (w j * w (rival j)) * p ^ 2) := by
    rw [expRevenue_second h1.le (fun i => (uniformLaws_ae hw i).mono fun t ht => ht.1.le) j
      ((uniformLaws_ae hw j).mono fun t ht => ht.2.le)]
    refine intervalIntegral.integral_congr fun p hp => ?_
    rw [Set.uIcc_of_le h1.le] at hp
    have h4 := uniformLaws_cdf hw j hp
    have h5 := uniformLaws_cdf hw (rival j) ⟨hp.1, hp.2.trans hj⟩
    have h6 : ∀ F : Fin 2 → ℝ, F 0 + F 1 - F 0 * F 1 =
        F j + F (rival j) - F j * F (rival j) := fun F => by
      rcases eq_or_eq_rival 0 j with h | h
      · rw [h, rival_zero]
      · rw [h, rival_rival, rival_zero]; ring
    have h7 := h6 fun i => (uniformLaws w hw i).real (Set.Iic p)
    beta_reduce at h7 ⊢
    rw [h7, h4, h5]
    field_simp
    ring
  rw [h3, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- `1 - k² b̄⁴ = 4 b̄² / (ω_1 ω_2)`. -/
theorem uniformK_top (hw : ∀ i, 0 < w i) :
    w 0 * w 1 * (1 - uniformK w 0 ^ 2 * uniformTop w ^ 4) = 4 * uniformTop w ^ 2 := by
  have h0 := hw 0
  have h1 := hw 1
  simp only [uniformK, uniformTop, rival_zero]
  field_simp
  ring

theorem uniformK_ne_zero (hw : ∀ i, 0 < w i) (hne : w 0 ≠ w 1) : uniformK w 0 ≠ 0 := by
  intro h
  rw [uniformK, rival_zero, sub_eq_zero, one_div, one_div, inv_inj,
    pow_left_inj₀ (hw 0).le (hw 1).le (by norm_num)] at h
  exact hne h

theorem uniform_denominator_pos (hw : ∀ i, 0 < w i) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (uniformTop w)) : 0 < 1 - uniformK w 0 ^ 2 * p ^ 4 := by
  have h0 := uniformK_add_pos hw 0 hp
  have h1 := uniformK_mul_lt hw 0 hp
  nlinarith [mul_pos h0 (sub_pos.2 h1)]

/-- **The remark on p. 52** (Krishna): with asymmetric uniform distributions the expected revenue in
the first-price auction exceeds that in the second-price auction for all `ω_1 ≠ ω_2`. -/
theorem claim_4_3_d (hw : ∀ i, 0 < w i) (hne : w 0 ≠ w 1) :
    (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) <
      (firstPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (uniformBid w) := by
  have h0 := hw 0
  have h1 := hw 1
  have hB := uniformTop_pos hw
  have hk := uniformK_ne_zero hw hne
  -- the first-price revenue is above `2 b̄ / 3`
  have hfirst : 2 * uniformTop w / 3 <
      (firstPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (uniformBid w) := by
    rw [uniform_first_revenue hw]
    have h2 : 2 * uniformTop w / 3 =
        ∫ p in (0 : ℝ)..uniformTop w, (1 - 1 / uniformTop w ^ 2 * p ^ 2) := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        integral_pow, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      field_simp
      ring
    have hle : ∀ p ∈ Set.Icc 0 (uniformTop w), 0 < p → p < uniformTop w →
        1 - 1 / uniformTop w ^ 2 * p ^ 2 <
          1 - 4 * p ^ 2 / (w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4)) := by
      intro p hp hp0 hpB
      have h3 := uniform_denominator_pos hw hp
      have h4 := uniformK_top hw
      have h5 : p ^ 4 < uniformTop w ^ 4 := pow_lt_pow_left₀ hpB hp0.le (by norm_num)
      have h6 : 4 * uniformTop w ^ 2 < w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4) := by
        rw [← h4]
        refine mul_lt_mul_of_pos_left ?_ (mul_pos h0 h1)
        have := mul_lt_mul_of_pos_left h5 (pow_pos (abs_pos.2 hk) 2)
        rw [sq_abs] at this
        linarith
      have h7 : 4 * p ^ 2 / (w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4)) <
          1 / uniformTop w ^ 2 * p ^ 2 := by
        rw [div_lt_iff₀ (mul_pos (mul_pos h0 h1) h3), div_mul_eq_mul_div, one_mul,
          div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hB 2)]
        nlinarith [mul_lt_mul_of_pos_left h6 (pow_pos hp0 2)]
      linarith
    rw [h2]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hB
      (by fun_prop) ?_ (fun p hp => ?_)
      ⟨uniformTop w / 2, ⟨by linarith, by linarith⟩,
        hle _ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)⟩
    · refine continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
      exact (mul_pos (mul_pos h0 h1) (uniform_denominator_pos hw hp)).ne'
    · rcases hp.2.eq_or_lt with h3 | h3
      · rw [h3, uniformK_top hw]
        have := hB.ne'
        apply le_of_eq
        field_simp
      · exact (hle p ⟨hp.1.le, hp.2⟩ hp.1 h3).le
  -- the second-price revenue is below
  have hsecond : ∀ j, w j ≤ w (rival j) →
      (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) ≤
        2 * uniformTop w / 3 := fun j hj => by
    have hj0 := hw j
    have hj1 := hw (rival j)
    rw [uniform_second_revenue hw hj, uniformTop_eq w j, ← sub_nonneg]
    have : 2 * (w j * w (rival j) / (w j + w (rival j))) / 3 -
        (w j / 2 - w j ^ 2 / (6 * w (rival j))) =
        w j * (w (rival j) - w j) ^ 2 / (6 * w (rival j) * (w j + w (rival j))) := by
      field_simp
      ring
    rw [this]
    positivity
  refine lt_of_le_of_lt ?_ hfirst
  rcases le_total (w 0) (w 1) with h | h
  · exact hsecond 0 (by rwa [rival_zero])
  · exact hsecond 1 (by rwa [rival_one])

/-- In the symmetric case the two expected revenues are the same. -/
theorem claim_4_3_d_symmetric (hw : ∀ i, 0 < w i) (h : w 0 = w 1) :
    (firstPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (uniformBid w) = w 0 / 3 ∧
      (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) = w 0 / 3 := by
  have h0 := hw 0
  have hk : uniformK w 0 = 0 := by rw [uniformK, rival_zero, ← h, sub_self]
  have hT : uniformTop w = w 0 / 2 := by rw [uniformTop, ← h]; field_simp; ring
  constructor
  · rw [uniform_first_revenue hw, hk, hT, ← h]
    have h1 : ∀ p : ℝ, 1 - 4 * p ^ 2 / (w 0 * w 0 * (1 - 0 ^ 2 * p ^ 4)) =
        1 - 4 / w 0 ^ 2 * p ^ 2 := fun p => by field_simp; ring
    simp only [h1]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_pow, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    ring
  · rw [uniform_second_revenue hw (j := 0) (by rw [rival_zero, h]), rival_zero, ← h]
    field_simp
    ring

/-! ### Example 4.3 -/

/-- The supports in Example 4.3: `ω_1 = 1/(1-α)` and `ω_2 = 1/(1+α)`. -/
noncomputable def alphaWidths (α : ℝ) : Fin 2 → ℝ := ![1 / (1 - α), 1 / (1 + α)]

theorem alphaWidths_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) : ∀ i, 0 < alphaWidths α i := by
  have h1 : 0 < 1 - α := sub_pos.2 hα.2
  have h2 : 0 < 1 + α := by linarith [hα.1]
  intro i
  fin_cases i
  · exact one_div_pos.2 h1
  · exact one_div_pos.2 h2

theorem alphaWidths_zero (α : ℝ) : alphaWidths α 0 = 1 / (1 - α) := rfl

theorem alphaWidths_one (α : ℝ) : alphaWidths α 1 = 1 / (1 + α) := rfl

/-- **p. 52** (Krishna): the constants `b̄ = 1/2`, `k_1 = -4α`, `k_2 = 4α`, and the inverse bidding
strategies. -/
theorem example_4_3_constants {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    uniformTop (alphaWidths α) = 1 / 2 ∧ uniformK (alphaWidths α) 0 = -4 * α ∧
      uniformK (alphaWidths α) 1 = 4 * α ∧
      (∀ b, uniformInverse (alphaWidths α) 0 b = 2 * b / (1 - 4 * α * b ^ 2)) ∧
      ∀ b, uniformInverse (alphaWidths α) 1 b = 2 * b / (1 + 4 * α * b ^ 2) := by
  have h1 : (1 : ℝ) - α ≠ 0 := (sub_pos.2 hα.2).ne'
  have h2 : (1 : ℝ) + α ≠ 0 := by linarith [hα.1]
  have hk0 : uniformK (alphaWidths α) 0 = -4 * α := by
    rw [uniformK, rival_zero, alphaWidths_zero, alphaWidths_one]; field_simp; ring
  have hk1 : uniformK (alphaWidths α) 1 = 4 * α := by
    have := uniformK_rival (alphaWidths α) 0
    rw [rival_zero, hk0] at this
    linarith
  refine ⟨?_, hk0, hk1, fun b => ?_, fun b => ?_⟩
  · have h3 : (1 : ℝ) / (1 - α) + 1 / (1 + α) ≠ 0 := by
      have := add_pos (one_div_pos.2 (sub_pos.2 hα.2)) (one_div_pos.2
        (show (0 : ℝ) < 1 + α by linarith [hα.1]))
      exact this.ne'
    rw [uniformTop, alphaWidths_zero, alphaWidths_one, div_eq_iff h3]
    field_simp
    ring
  · rw [uniformInverse, hk0]; ring_nf
  · rw [uniformInverse, hk1]

/-- **The price distribution in the second-price auction of Example 4.3** (Krishna, p. 51):
`L(p) = 2p - (1 - α²) p²` on `[0, 1/(1+α)]`. -/
theorem example_4_3_second_cdf {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (1 / (1 + α))) :
    (Measure.pi (uniformLaws (alphaWidths α) (alphaWidths_pos hα))).real
      {y | min (y 0) (y 1) ≤ p} = 2 * p - (1 - α ^ 2) * p ^ 2 := by
  have := uniformLaws_prob (alphaWidths_pos hα)
  have h1 : 0 < 1 - α := sub_pos.2 hα.2
  have h2 : 0 < 1 + α := by linarith [hα.1]
  have h3 : p ≤ 1 / (1 - α) := hp.2.trans (one_div_le_one_div_of_le h1 (by linarith [hα.1]))
  rw [priceCdf_second, uniformLaws_cdf _ 0 ⟨hp.1, h3⟩, uniformLaws_cdf _ 1 hp,
    alphaWidths_zero, alphaWidths_one]
  field_simp
  ring

/-- **The price distribution in the first-price auction of Example 4.3** (Krishna, p. 52):
`L(p) = (1 - α²)(2p)² / (1 - α²(2p)⁴)` on `[0, 1/2]`. -/
theorem example_4_3_first_cdf {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (Measure.pi (uniformLaws (alphaWidths α) (alphaWidths_pos hα))).real
      {y | max (uniformBid (alphaWidths α) 0 (y 0)) (uniformBid (alphaWidths α) 1 (y 1)) ≤ p} =
      (1 - α ^ 2) * (2 * p) ^ 2 / (1 - α ^ 2 * (2 * p) ^ 4) := by
  have hw := alphaWidths_pos hα
  have := uniformLaws_prob hw
  obtain ⟨hB, hk, -, -, -⟩ := example_4_3_constants hα
  have hp' : p ∈ Set.Icc 0 (uniformTop (alphaWidths α)) := by rwa [hB]
  have h1 : (0 : ℝ) < 1 - α := sub_pos.2 hα.2
  have h2 : (0 : ℝ) < 1 + α := by linarith [hα.1]
  have h3 := uniform_denominator_pos hw hp'
  rw [priceCdf_first, uniformBid_cdf hw 0 hp', uniformBid_cdf hw 1 hp',
    uniform_price_product hw hp']
  rw [hk] at h3 ⊢
  rw [alphaWidths_zero, alphaWidths_one]
  have h4 : 1 - α ^ 2 * (2 * p) ^ 4 = 1 - (-4 * α) ^ 2 * p ^ 4 := by ring
  rw [h4]
  have h5 := h3.ne'
  rw [div_eq_div_iff (mul_pos (mul_pos (one_div_pos.2 h1) (one_div_pos.2 h2)) h3).ne' h5]
  field_simp
  ring

/-- The price distribution of the second-price auction is increasing in `α`, and that of the
first-price auction is decreasing (Krishna, p. 52). -/
theorem example_4_3_cdf_monotone {α γ : ℝ} (hα : 0 ≤ α) (hαγ : α < γ) (hγ : γ < 1) :
    (∀ p, 0 < p → 2 * p - (1 - α ^ 2) * p ^ 2 < 2 * p - (1 - γ ^ 2) * p ^ 2) ∧
      ∀ p, 0 < p → p < 1 / 2 → (1 - γ ^ 2) * (2 * p) ^ 2 / (1 - γ ^ 2 * (2 * p) ^ 4) <
        (1 - α ^ 2) * (2 * p) ^ 2 / (1 - α ^ 2 * (2 * p) ^ 4) := by
  have h1 : α ^ 2 < γ ^ 2 := pow_lt_pow_left₀ hαγ hα (by norm_num)
  have h2 : γ ^ 2 < 1 := pow_lt_one₀ (hα.trans hαγ.le) hγ (by norm_num)
  refine ⟨fun p hp => by nlinarith [pow_pos hp 2], fun p hp hp2 => ?_⟩
  have h3 : 0 < (2 * p) ^ 2 := by positivity
  have h4 : (2 * p) ^ 4 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by norm_num)
  have h5 : 0 < (2 * p) ^ 4 := by positivity
  have h6 : 0 < 1 - γ ^ 2 * (2 * p) ^ 4 := by nlinarith [sq_nonneg γ]
  have h7 : 0 < 1 - α ^ 2 * (2 * p) ^ 4 := by nlinarith [sq_nonneg α]
  rw [div_lt_div_iff₀ h6 h7]
  have h8 : (1 - α ^ 2) * (2 * p) ^ 2 * (1 - γ ^ 2 * (2 * p) ^ 4) -
      (1 - γ ^ 2) * (2 * p) ^ 2 * (1 - α ^ 2 * (2 * p) ^ 4) =
      (2 * p) ^ 2 * ((γ ^ 2 - α ^ 2) * (1 - (2 * p) ^ 4)) := by ring
  have h9 := mul_pos h3 (mul_pos (sub_pos.2 h1) (sub_pos.2 h4))
  linarith

/-- The expected revenue in the second-price auction of Example 4.3. -/
theorem example_4_3_second_revenue {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (secondPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths α) (alphaWidths_pos hα))
      (fun _ x => x) = (1 + 2 * α) / (3 * (1 + α) ^ 2) := by
  have h1 : (0 : ℝ) < 1 - α := sub_pos.2 hα.2
  have h2 : (0 : ℝ) < 1 + α := by linarith [hα.1]
  rw [uniform_second_revenue (alphaWidths_pos hα) (j := 1) (by
    rw [rival_one, alphaWidths_zero, alphaWidths_one]
    exact one_div_le_one_div_of_le h1 (by linarith [hα.1])), rival_one, alphaWidths_zero,
    alphaWidths_one]
  field_simp
  ring

/-- The expected revenue in the first-price auction of Example 4.3. -/
theorem example_4_3_first_revenue {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (firstPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths α) (alphaWidths_pos hα))
      (uniformBid (alphaWidths α)) =
      ∫ p in (0 : ℝ)..1 / 2, (1 - (1 - α ^ 2) * (2 * p) ^ 2 / (1 - α ^ 2 * (2 * p) ^ 4)) := by
  have hw := alphaWidths_pos hα
  have := uniformLaws_prob hw
  obtain ⟨hB, -⟩ := example_4_3_constants hα
  rw [expRevenue_first (uniformBid_aemeasurable hw) (uniformTop_pos hw).le (uniformBid_ae_mem hw),
    hB]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hp
  simp only [← priceCdf_first, example_4_3_first_cdf hα hp]

/-- **p. 52** (Krishna): an increase in `α` leads to a lower expected price in the second-price
auction and to a higher expected price in the first-price auction. -/
theorem example_4_3_monotone {α γ : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hαγ : α < γ) :
    (secondPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths γ) (alphaWidths_pos hγ))
        (fun _ x => x) <
      (secondPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths α) (alphaWidths_pos hα))
        (fun _ x => x) ∧
    (firstPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths α) (alphaWidths_pos hα))
        (uniformBid (alphaWidths α)) <
      (firstPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths γ) (alphaWidths_pos hγ))
        (uniformBid (alphaWidths γ)) := by
  have hα0 := hα.1
  constructor
  · rw [example_4_3_second_revenue hα, example_4_3_second_revenue hγ,
      div_lt_div_iff₀ (by have := hγ.1; positivity) (by positivity)]
    nlinarith [mul_nonneg hα0 hγ.1, mul_pos (sub_pos.2 hαγ) (sub_pos.2 hαγ),
      mul_nonneg hα0 (sub_pos.2 hαγ).le, mul_nonneg hγ.1 (sub_pos.2 hαγ).le,
      mul_nonneg (mul_nonneg hα0 hγ.1) (sub_pos.2 hαγ).le]
  · rw [example_4_3_first_revenue hα, example_4_3_first_revenue hγ]
    have hc : ∀ δ ∈ Set.Ico (0 : ℝ) 1, ContinuousOn (fun p : ℝ => 1 - (1 - δ ^ 2) *
        (2 * p) ^ 2 / (1 - δ ^ 2 * (2 * p) ^ 4)) (Set.Icc 0 (1 / 2)) := fun δ hδ => by
      refine continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
      have h1 : δ ^ 2 < 1 := pow_lt_one₀ hδ.1 hδ.2 (by norm_num)
      have h2 : (2 * p) ^ 4 ≤ 1 := pow_le_one₀ (by linarith [hp.1]) (by linarith [hp.2])
      have h3 : 0 ≤ (2 * p) ^ 4 := by have := hp.1; positivity
      have h4 : 0 < 1 - δ ^ 2 * (2 * p) ^ 4 := by nlinarith [sq_nonneg δ]
      exact h4.ne'
    obtain ⟨-, hmono⟩ := example_4_3_cdf_monotone hα0 hαγ hγ.2
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      (hc α hα) (hc γ hγ) (fun p hp => ?_) ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    · rcases hp.2.eq_or_lt with h1 | h1
      · have h2 : ∀ δ ∈ Set.Ico (0 : ℝ) 1, 1 - (1 - δ ^ 2) * (2 * p) ^ 2 /
            (1 - δ ^ 2 * (2 * p) ^ 4) = 0 := fun δ hδ => by
          have h3 : δ ^ 2 < 1 := pow_lt_one₀ hδ.1 hδ.2 (by norm_num)
          rw [h1]
          norm_num
          rw [div_self (sub_pos.2 h3).ne', sub_self]
        rw [h2 α hα, h2 γ hγ]
      · linarith [hmono p hp.1 h1]
    · linarith [hmono (1 / 4) (by norm_num) (by norm_num)]

/-- **Example 4.3** (Krishna, pp. 51-52). For `α ∈ (0, 1)` let the values be uniformly distributed
on `[0, 1/(1-α)]` and `[0, 1/(1+α)]`. The expected revenue of the first-price auction is above `1/3`
and that of the second-price auction below `1/3`. For `α = 0` both are `1/3`. -/
theorem example_4_3 :
    (∀ α, ∀ hα : α ∈ Set.Ioo (0 : ℝ) 1,
      (secondPrice (Fin 2) 0).expRevenue
        (uniformLaws (alphaWidths α) (alphaWidths_pos ⟨hα.1.le, hα.2⟩)) (fun _ x => x) < 1 / 3 ∧
      1 / 3 < (firstPrice (Fin 2) 0).expRevenue
        (uniformLaws (alphaWidths α) (alphaWidths_pos ⟨hα.1.le, hα.2⟩))
          (uniformBid (alphaWidths α))) ∧
    (secondPrice (Fin 2) 0).expRevenue
      (uniformLaws (alphaWidths 0) (alphaWidths_pos ⟨le_rfl, one_pos⟩)) (fun _ x => x) = 1 / 3 ∧
    (firstPrice (Fin 2) 0).expRevenue
      (uniformLaws (alphaWidths 0) (alphaWidths_pos ⟨le_rfl, one_pos⟩))
        (uniformBid (alphaWidths 0)) = 1 / 3 := by
  have h0 : alphaWidths 0 0 = 1 := by rw [alphaWidths_zero]; norm_num
  have h1 : alphaWidths 0 1 = 1 := by rw [alphaWidths_one]; norm_num
  obtain ⟨h2, h3⟩ := claim_4_3_d_symmetric (alphaWidths_pos (α := 0) ⟨le_rfl, one_pos⟩)
    (h0.trans h1.symm)
  rw [h0] at h2 h3
  refine ⟨fun α hα => ?_, h3, h2⟩
  have h4 := example_4_3_monotone (α := 0) (γ := α) ⟨le_rfl, one_pos⟩ ⟨hα.1.le, hα.2⟩ hα.1
  rwa [h2, h3] at h4

end Krishna.Extensions
