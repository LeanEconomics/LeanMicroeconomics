/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.FirmPriceDecision

/-!
# What is special about Theorem 3.3.2

Topkis, *Supermodularity and Complementarity*, pp. 111-113: the examples and remarks on the model
with a variable unit cost and the price as a decision variable.

The example of p. 112 has prices in `[0, 99]`, decisions `x` in `[1/2, 50]`, demand `(100 - p) x`,
unit cost `0` and other costs `x²`, so that profit is `p (100 - p) x - x²`. The book gives the
optimal `x` at the price `p` as `p (100 - p) / 2`, which leaves `[1/2, 50]` for most prices (it is
`1250` at `p = 50`). The optimum is this number moved to the nearest point of `[1/2, 50]`
(`claim_3_3_price_parameter_optimum`), and the book's conclusion holds for it.

* `claim_3_3_price_parameter`: with the price as a parameter, the optimal `x` is neither increasing
  nor decreasing.
* `claim_3_3_no_transformation`: no strictly increasing transformation of profit is supermodular,
  whether the price enters as `p` or as `-p`.
* `claim_3_3_not_monotone_in_prices`: part (e) does not extend to the set of prices.
* `claim_3_3_price_above_cost_needed`: part (b) needs a price above the unit cost.
* `claim_3_3_giffen`: the hypotheses allow a demand that increases with the price.
* `claim_3_3_supermodular_not_enough`: a supermodular demand does not suffice.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

/-! ### Lemmas for the examples -/

/-- Positive demand on two chains is log-supermodular if the cross products are ordered. -/
theorem demand_log_of_cross {τ : Type*} [Lattice τ] {ν : ℝ → τ → ℝ} {U : Set ℝ} {T : Set τ}
    (hT : IsChain (· ≤ ·) T) (hpos : ∀ u ∈ U, ∀ t ∈ T, 0 < ν u t)
    (h : ∀ u ∈ U, ∀ v ∈ U, ∀ s ∈ T, ∀ t ∈ T, u ≤ v → s ≤ t → ν u t * ν v s ≤ ν v t * ν u s) :
    LogSupermodularOn (fun q : ℝ × τ => ν q.1 q.2) (U ×ˢ T) := by
  have hTs : IsSublattice T := by
    constructor
    · intro s hs t ht
      rcases hT.total hs ht with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · intro s hs t ht
      rcases hT.total hs ht with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
  refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice U).prod hTs)).2
    ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
  rintro ⟨u, s⟩ ⟨hu, hs⟩ ⟨v, t⟩ ⟨hv, ht⟩
  simp only at hu hs hv ht
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total u v with h1 | h1 <;> rcases hT.total hs ht with h2 | h2 <;>
    simp only [sup_eq_right.2 h1, inf_eq_left.2 h1, sup_eq_left.2 h1, inf_eq_right.2 h1,
      sup_eq_right.2 h2, inf_eq_left.2 h2, sup_eq_left.2 h2, inf_eq_right.2 h2]
  · exact (mul_comm _ _).le
  · exact h u hu v hv t ht s hs h1 h2
  · rw [mul_comm]
    exact h v hv u hu s hs t ht h1 h2
  · exact le_rfl

/-- The maximizer of the parabola `2 m y - y²` over `[a, b]` is the point of `[a, b]` nearest to
`m`. -/
theorem demand_parabola_argmax {a b m : ℝ} (hab : a ≤ b) :
    argmaxOn (fun y : ℝ => 2 * m * y - y ^ 2) (Set.Icc a b) = {max a (min b m)} := by
  set s := max a (min b m) with hs
  have hsm : s ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have key : ∀ y ∈ Set.Icc a b, 0 ≤ (s - y) * (m - s) := by
    rintro y ⟨h1, h2⟩
    rcases le_total b m with h3 | h3
    · have h4 : s = b := by rw [hs, min_eq_left h3, max_eq_right hab]
      rw [h4]
      exact mul_nonneg (by linarith) (by linarith)
    · rcases le_total a m with h5 | h5
      · have h4 : s = m := by rw [hs, min_eq_right h3, max_eq_right h5]
        rw [h4, sub_self, mul_zero]
      · have h4 : s = a := by rw [hs, min_eq_right h3, max_eq_left h5]
        rw [h4]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  ext y
  simp only [mem_argmaxOn, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 s hsm
    have h4 := key y h1
    have h5 : (s - y) ^ 2 ≤ 0 := by nlinarith
    have h6 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg _))
    linarith
  · rintro rfl
    exact ⟨hsm, fun z hz => by nlinarith [key z hz, sq_nonneg (s - z)]⟩

/-! ### The example of p. 112 -/

/-- The demand `(100 - p) x` of the example of Topkis, p. 112. It does not depend on `t`. -/
def anomalyDemand (p x _t : ℝ) : ℝ := (100 - p) * x

/-- The other costs `x²` of the example of Topkis, p. 112. -/
def anomalyCost (_c x _t : ℝ) : ℝ := x ^ 2

/-- Profit in the example of Topkis, p. 112. -/
theorem anomaly_profit (p x t : ℝ) :
    profitVariableCost anomalyDemand anomalyCost p 0 x t = p * (100 - p) * x - x ^ 2 := by
  simp only [profitVariableCost, anomalyDemand, anomalyCost]
  ring

/-- **The example of p. 112 satisfies the hypotheses of Theorem 3.3.2**, for each set `P` of prices
in `[0, 99]` that contains a positive price. -/
theorem claim_3_3_anomaly_conditions {P : Set ℝ} (hP : P ⊆ Set.Icc 0 99) (h0 : ∃ p ∈ P, 0 < p) :
    PriceDecisionConditions anomalyDemand anomalyCost P {0} (Set.Icc (1 / 2) 50) Set.univ where
  exists_price c hc := by
    rw [Set.mem_singleton_iff.1 hc]
    exact h0
  demand_mono p hp q _ r _ hqr :=
    mul_le_mul_of_nonneg_left hqr.1 (by linarith [(hP hp).2])
  demand_log := by
    refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice _).prod
      ((LinearOrder.isSublattice _).prod isSublattice_univ))).2 ⟨?_, ?_⟩
    · rintro ⟨u, x, t⟩ ⟨h1, h2, -⟩
      have h3 := (hP h1).2
      have h4 := h2.1
      simp only at h3 h4
      exact mul_pos (by linarith) (by linarith)
    · rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, anomalyDemand]
      apply le_of_eq
      rcases le_total u v with h | h <;> rcases le_total x y with h' | h' <;>
        simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
          sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
        ring
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, anomalyCost]
    rcases le_total x y with h' | h' <;>
      simp only [sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      linarith

/-- **The optimal `x` at a given price** in the example of p. 112: the point of `[1/2, 50]` nearest
to `p (100 - p) / 2`. In particular it is `p (100 - p) / 2` when this number is feasible. -/
theorem claim_3_3_price_parameter_optimum (p t : ℝ) :
    argmaxOn (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t)
      (Set.Icc (1 / 2) 50) = {max (1 / 2) (min 50 (p * (100 - p) / 2))} := by
  rw [← demand_parabola_argmax (by norm_num)]
  congr 1
  funext x
  rw [anomaly_profit]
  ring

/-- The formula for the optimum printed on p. 112 fails: at the price `50` it gives `1250`, which is
not in `[1/2, 50]`. -/
theorem claim_3_3_price_parameter_optimum_printed_false :
    ¬ ∀ p ∈ Set.Icc (0 : ℝ) 99, ∀ t, argmaxOn
      (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t) (Set.Icc (1 / 2) 50) =
        {p * (100 - p) / 2} := by
  intro h
  have h1 := h 50 ⟨by norm_num, by norm_num⟩ 0
  rw [claim_3_3_price_parameter_optimum, Set.singleton_eq_singleton_iff] at h1
  norm_num at h1

/-- The optimum of the example at the prices `1`, `50` and `99`. -/
theorem anomaly_values :
    max (1 / 2 : ℝ) (min 50 (1 * (100 - 1) / 2)) = 99 / 2 ∧
      max (1 / 2 : ℝ) (min 50 (50 * (100 - 50) / 2)) = 50 ∧
      max (1 / 2 : ℝ) (min 50 (99 * (100 - 99) / 2)) = 99 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [min_eq_right (by norm_num), max_eq_right (by norm_num)]; norm_num
  · rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
  · rw [min_eq_right (by norm_num), max_eq_right (by norm_num)]; norm_num

/-- **The price as a parameter** (Topkis, p. 112): under the hypotheses of Theorem 3.3.2
(`claim_3_3_anomaly_conditions`), the optimal `x` at a given price is neither increasing nor
decreasing in the price. So Theorem 3.3.2 has no version with the price as a variable parameter. -/
theorem claim_3_3_price_parameter (t : ℝ) {x : ℝ → ℝ}
    (hx : ∀ p ∈ Set.Icc (0 : ℝ) 99, x p ∈ argmaxOn
      (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t) (Set.Icc (1 / 2) 50)) :
    ¬ MonotoneOn x (Set.Icc 0 99) ∧ ¬ AntitoneOn x (Set.Icc 0 99) := by
  simp only [claim_3_3_price_parameter_optimum, Set.mem_singleton_iff] at hx
  obtain ⟨h1, h2, h3⟩ := anomaly_values
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have m2 : (50 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have m3 : (99 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  constructor
  · intro h
    have := h m2 m3 (by norm_num)
    rw [hx _ m2, hx _ m3, h2, h3] at this
    norm_num at this
  · intro h
    have := h m1 m2 (by norm_num)
    rw [hx _ m1, hx _ m2, h1, h2] at this
    norm_num at this

/-- **Part (e) of Theorem 3.3.2 does not extend to the set of prices** (Topkis, p. 112): in the
example the price sets `{50}` and `{1}` satisfy `-{50} ⊑ -{1}` and all hypotheses, but the joint
optima `(-p, x)` are `(-50, 50)` and `(-1, 99/2)`, which are not ordered. -/
theorem claim_3_3_not_monotone_in_prices (t : ℝ) :
    InducedLE (-({50} : Set ℝ)) (-{1}) ∧
      PriceDecisionConditions anomalyDemand anomalyCost {50} {0} (Set.Icc (1 / 2) 50) Set.univ ∧
      PriceDecisionConditions anomalyDemand anomalyCost {1} {0} (Set.Icc (1 / 2) 50) Set.univ ∧
      argmaxOn (fun q : ℝ × ℝ => profitVariableCost anomalyDemand anomalyCost (-q.1) 0 q.2 t)
        ((-{50}) ×ˢ Set.Icc (1 / 2) 50) = {(-50, 50)} ∧
      argmaxOn (fun q : ℝ × ℝ => profitVariableCost anomalyDemand anomalyCost (-q.1) 0 q.2 t)
        ((-{1}) ×ˢ Set.Icc (1 / 2) 50) = {(-1, 99 / 2)} ∧
      ¬ InducedLE ({(-50, 50)} : Set (ℝ × ℝ)) {(-1, 99 / 2)} := by
  have key : ∀ p y : ℝ, max (1 / 2 : ℝ) (min 50 (p * (100 - p) / 2)) = y →
      argmaxOn (fun q : ℝ × ℝ => profitVariableCost anomalyDemand anomalyCost (-q.1) 0 q.2 t)
        ((-{p}) ×ˢ Set.Icc (1 / 2) 50) = {(-p, y)} := by
    intro p y hy
    have h1 := claim_3_3_price_parameter_optimum p t
    rw [hy] at h1
    ext ⟨u, x⟩
    rw [Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hx⟩, ho⟩
      have hu' : u = -p := by
        have : -u = p := hu
        linarith
      subst hu'
      refine ⟨rfl, ?_⟩
      have h2 : x ∈ argmaxOn (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t)
          (Set.Icc (1 / 2) 50) := ⟨hx, fun z hz => by
        have := ho (-p, z) ⟨by simp, hz⟩
        simpa using this⟩
      rw [h1] at h2
      exact h2
    · rintro ⟨rfl, rfl⟩
      have h2 : x ∈ argmaxOn (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t)
          (Set.Icc (1 / 2) 50) := by
        rw [h1]
        exact Set.mem_singleton x
      refine ⟨⟨by simp, h2.1⟩, ?_⟩
      rintro ⟨v, z⟩ ⟨hv, hz⟩
      have hv' : -v = p := hv
      have := h2.2 z hz
      simpa [hv'] using this
  have hsub : ∀ p : ℝ, 0 < p → p ≤ 99 → PriceDecisionConditions anomalyDemand anomalyCost {p} {0}
      (Set.Icc (1 / 2) 50) Set.univ := fun p h1 h2 =>
    claim_3_3_anomaly_conditions (by rintro _ rfl; exact ⟨h1.le, h2⟩) ⟨p, rfl, h1⟩
  refine ⟨?_, hsub 50 (by norm_num) (by norm_num), hsub 1 (by norm_num) (by norm_num),
    key 50 50 anomaly_values.2.1, key 1 _ anomaly_values.1, ?_⟩
  · rw [Set.neg_singleton, Set.neg_singleton, claim_2_4_singleton]
    norm_num
  · rw [claim_2_4_singleton]
    rintro ⟨-, h⟩
    norm_num at h

/-- **No strictly increasing transformation of profit is supermodular** (Topkis, p. 111), under the
hypotheses of Theorem 3.3.2 (`claim_3_3_anomaly_conditions`): not in `(-p, -c, x, t)` and not in
`(p, -c, x, t)`. With the identity this is the remark that profit need not be supermodular. The
function `φ` only has to increase on the values of profit. -/
theorem claim_3_3_no_transformation {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ ((fun q : ℝ × ℝ × ℝ × ℝ => profitVariableCost anomalyDemand anomalyCost
      q.1 (-q.2.1) q.2.2.1 q.2.2.2) ''
        (Set.Icc 0 99 ×ˢ (-{0}) ×ˢ Set.Icc (1 / 2) 50 ×ˢ Set.univ))) :
    ¬ SupermodularOn (fun q : ℝ × ℝ × ℝ × ℝ => φ (profitVariableCost anomalyDemand anomalyCost
        (-q.1) (-q.2.1) q.2.2.1 q.2.2.2))
        ((-Set.Icc 0 99) ×ˢ (-{0}) ×ˢ Set.Icc (1 / 2) 50 ×ˢ Set.univ) ∧
      ¬ SupermodularOn (fun q : ℝ × ℝ × ℝ × ℝ => φ (profitVariableCost anomalyDemand anomalyCost
        q.1 (-q.2.1) q.2.2.1 q.2.2.2))
        (Set.Icc 0 99 ×ˢ (-{0}) ×ˢ Set.Icc (1 / 2) 50 ×ˢ Set.univ) := by
  have hm : ∀ p x : ℝ, p ∈ Set.Icc (0 : ℝ) 99 → x ∈ Set.Icc (1 / 2 : ℝ) 50 →
      p * (100 - p) * x - x ^ 2 ∈ (fun q : ℝ × ℝ × ℝ × ℝ => profitVariableCost anomalyDemand
        anomalyCost q.1 (-q.2.1) q.2.2.1 q.2.2.2) ''
          (Set.Icc 0 99 ×ˢ (-{0}) ×ˢ Set.Icc (1 / 2) 50 ×ˢ Set.univ) := fun p x hp hx =>
    ⟨(p, 0, x, 0), ⟨hp, by simp, hx, trivial⟩, by simp [anomaly_profit]⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have m2 : (50 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have m3 : (99 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have n1 : (99 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 50 := by constructor <;> norm_num
  have n2 : (50 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 50 := by constructor <;> norm_num
  have h1 := hφ (hm 1 50 m1 n2) (hm 1 (99 / 2) m1 n1) (by norm_num)
  have h2 := hφ (hm 50 (99 / 2) m2 n1) (hm 50 50 m2 n2) (by norm_num)
  have h3 := hφ (hm 99 50 m3 n2) (hm 99 (99 / 2) m3 n1) (by norm_num)
  have s1 : (99 / 2 : ℝ) ⊔ 50 = 50 := sup_eq_right.2 (by norm_num)
  have s2 : (99 / 2 : ℝ) ⊓ 50 = 99 / 2 := inf_eq_left.2 (by norm_num)
  constructor
  · intro h
    have h4 := h (x := (-1, 0, 99 / 2, 0)) ⟨by simp, by simp, n1, trivial⟩
      (y := (-50, 0, 50, 0)) ⟨by simpa using m2, by simp, n2, trivial⟩
    have s3 : (-1 : ℝ) ⊔ -50 = -1 := sup_eq_left.2 (by norm_num)
    have s4 : (-1 : ℝ) ⊓ -50 = -50 := inf_eq_right.2 (by norm_num)
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, s3, s4, s1, s2,
      sup_idem, inf_idem, neg_neg, neg_zero, anomaly_profit] at h4
    linarith
  · intro h
    have h4 := h (x := (99, 0, 99 / 2, 0)) ⟨m3, by simp, n1, trivial⟩
      (y := (50, 0, 50, 0)) ⟨m2, by simp, n2, trivial⟩
    have s3 : (99 : ℝ) ⊔ 50 = 99 := sup_eq_left.2 (by norm_num)
    have s4 : (99 : ℝ) ⊓ 50 = 50 := inf_eq_right.2 (by norm_num)
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, s3, s4, s1, s2, sup_idem, inf_idem, neg_zero,
      anomaly_profit] at h4
    linarith

/-! ### The remaining remarks -/

/-- **Part (b) of Theorem 3.3.2 needs a price above the unit cost.** Take the prices `{1, 2}`, the
unit cost `3`, the parameters `{0, 1}` and the demand `(2p - 1)(1 - t) + 4t`. It is positive,
increasing in `t` and log-supermodular in `(-p, t)`, but the optimal price rises from `1` to `2`
when `t` rises from `0` to `1`. -/
theorem claim_3_3_price_above_cost_needed :
    (∀ p ∈ ({1, 2} : Set ℝ), MonotoneOn (fun t : ℝ => (2 * p - 1) * (1 - t) + 4 * t) {0, 1}) ∧
      LogSupermodularOn (fun q : ℝ × ℝ => (2 * -q.1 - 1) * (1 - q.2) + 4 * q.2)
        ((-{1, 2}) ×ˢ {0, 1}) ∧
      argmaxOn (fun p : ℝ => (p - 3) * ((2 * p - 1) * (1 - 0) + 4 * 0)) {1, 2} = {1} ∧
      argmaxOn (fun p : ℝ => (p - 3) * ((2 * p - 1) * (1 - 1) + 4 * 1)) {1, 2} = {2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p (rfl | rfl) s (rfl | rfl) t (rfl | rfl) hst <;> norm_num at *
  · refine demand_log_of_cross (ν := fun u t : ℝ => (2 * -u - 1) * (1 - t) + 4 * t)
      (fun s _ t _ _ => le_total s t) ?_ ?_
    · intro u hu t ht
      rcases hu with hu | hu <;> rcases ht with rfl | rfl <;> (rw [hu]; norm_num)
    · intro u hu v hv s hs t ht huv hst
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hs with rfl | rfl <;>
        rcases ht with rfl | rfl <;>
        first | (rw [hu, hv]; done) | (rw [hu, hv]; norm_num at * <;> linarith)
  · ext p
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · have := h 1 (.inl rfl)
        norm_num at this
    · rintro rfl
      refine ⟨.inl rfl, ?_⟩
      rintro q (rfl | rfl) <;> norm_num
  · ext p
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · have := h 2 (.inr rfl)
        norm_num at this
      · rfl
    · rintro rfl
      refine ⟨.inr rfl, ?_⟩
      rintro q (rfl | rfl) <;> norm_num

/-- **A demand that increases with the price is permitted** (the Giffen case; Topkis, p. 112): the
hypotheses of Theorem 3.3.2 hold for the demand `p x t` on `[1, 2]³`, with unit costs in
`[0, 1]` and no other costs. -/
theorem claim_3_3_giffen :
    PriceDecisionConditions (fun p (x t : ℝ) => p * (x * t)) (fun _ _ _ => 0) (Set.Icc 1 2)
        (Set.Icc 0 1) (Set.Icc 1 2) (Set.Icc 1 2) ∧
      ∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ t ∈ Set.Icc (1 : ℝ) 2,
        StrictMonoOn (fun p => p * (x * t)) (Set.Icc 1 2) := by
  constructor
  · refine ⟨fun c hc => ⟨2, by norm_num, by linarith [hc.2]⟩, fun p hp => ?_, ?_,
      fun q _ r _ => le_rfl⟩
    · rintro ⟨x, s⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ⟨y, t⟩ ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ ⟨h9, h10⟩
      simp only at *
      exact mul_le_mul_of_nonneg_left (mul_le_mul h9 h10 (by linarith) (by linarith))
        (by linarith [hp.1])
    · refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice _).prod
        ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _)))).2 ⟨?_, ?_⟩
      · rintro ⟨u, x, t⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
        simp only at *
        exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
      · rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
        simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
        apply le_of_eq
        rcases le_total u v with h | h <;> rcases le_total x y with h' | h' <;>
          rcases le_total s t with h'' | h'' <;>
          simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
            sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
            sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
          ring
  · intro x hx t ht p _ q _ hpq
    exact mul_lt_mul_of_pos_right hpq (mul_pos (by linarith [hx.1]) (by linarith [ht.1]))

/-- **Supermodular demand is not enough** (Topkis, p. 113, on Milgrom and Roberts 1990b): the
separable demand `10 - p + t` is positive, decreasing in the price, increasing in `t` and
supermodular in `(-p, t)`, but with unit cost `0` the optimal price is `(10 + t) / 2`, which
increases with `t`. So the conclusion of Theorem 3.3.2(b) needs log-supermodularity. -/
theorem claim_3_3_supermodular_not_enough :
    (∀ p ∈ Set.Icc (0 : ℝ) 9, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 10 - p + t) ∧
      (∀ t : ℝ, StrictAnti fun p : ℝ => 10 - p + t) ∧
      (∀ p : ℝ, StrictMono fun t : ℝ => 10 - p + t) ∧
      SupermodularOn (fun q : ℝ × ℝ => 10 - -q.1 + q.2) Set.univ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        argmaxOn (fun p : ℝ => (p - 0) * (10 - p + t)) (Set.Icc 0 9) = {(10 + t) / 2} := by
  refine ⟨fun p hp t ht => by linarith [hp.2, ht.1], fun t p q h => by simp only; linarith,
    fun p s t h => by simp only; linarith, fun q _ r _ => ?_, fun t ht => ?_⟩
  · simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    linarith [max_add_min q.1 r.1, max_add_min q.2 r.2]
  · have h1 := demand_parabola_argmax (a := 0) (b := 9) (m := (10 + t) / 2) (by norm_num)
    rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])] at h1
    rw [← h1]
    congr 1
    funext p
    ring

end Topkis.MatchingFirm
