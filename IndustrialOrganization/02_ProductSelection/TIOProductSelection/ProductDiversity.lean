/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductSelection.QualityApplications
import TIOMonopoly.PricingExercises
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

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
