/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.BundlingBound

/-!
# Bundling: the optimal prices

Börgers, Section 2.4, pp. 27-29 and Problem (f), p. 30. The seller quotes prices `pA`, `pB` for
the single goods and `pAB` for the bundle; the buyer can also buy the two goods separately. Any real
prices are allowed, so the bundle price may exceed the sum of the single prices or lie
below one of them.

The prices `pA = pB = 2/3`, `pAB = (4 - √2)/3` of (2.42) maximise expected revenue, and they are the
only maximisers. The proof does not use the calculus of the exercise: it compares with
the bound for all mechanisms in `BundlingBound`.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The price of each purchase; the components say whether good `A` and good `B` are bought. Both
goods cost `pAB` or `pA + pB`, whichever is less, because the seller cannot prevent the buyer from
buying them separately (Börgers, p. 28). -/
noncomputable def bundlingPrice (pA pB pAB : ℝ) : Bool × Bool → ℝ
  | (false, false) => 0
  | (true, false) => pA
  | (false, true) => pB
  | (true, true) => min pAB (pA + pB)

/-- The buyer's utility (2.41) from a purchase at the quoted prices. -/
noncomputable def bundlingPayoff (pA pB pAB : ℝ) (v : ℝ × ℝ) (o : Bool × Bool) : ℝ :=
  (if o.1 then v.1 else 0) + (if o.2 then v.2 else 0) - bundlingPrice pA pB pAB o

/-- An optimal (measurable) buying behaviour `d` at the quoted prices. Ties may be broken in
any way. -/
structure BundlingDemand (pA pB pAB : ℝ) (d : ℝ × ℝ → Bool × Bool) : Prop where
  meas : Measurable d
  best : ∀ v ∈ bundlingSquare, ∀ o, bundlingPayoff pA pB pAB v o ≤ bundlingPayoff pA pB pAB v (d v)

/-- Expected revenue from the quoted prices when the buyer behaves according to `d`. -/
noncomputable def bundlingMenuRevenue (pA pB pAB : ℝ) (d : ℝ × ℝ → Bool × Bool) : ℝ :=
  ∫ v in bundlingSquare, bundlingPrice pA pB pAB (d v)

/-- Optimal buying behaviour exists at every triple of prices. -/
theorem bundlingDemand_exists (pA pB pAB : ℝ) : ∃ d, BundlingDemand pA pB pAB d := by
  classical
  have hm : ∀ o, Measurable fun v => bundlingPayoff pA pB pAB v o := by
    rintro ⟨a, b⟩
    unfold bundlingPayoff
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  let P := bundlingPayoff pA pB pAB
  refine ⟨fun v => if P v (true, false) ≤ P v (true, true) ∧ P v (false, true) ≤ P v (true, true) ∧
      P v (false, false) ≤ P v (true, true) then (true, true)
    else if P v (false, true) ≤ P v (true, false) ∧ P v (false, false) ≤ P v (true, false) then
      (true, false)
    else if P v (false, false) ≤ P v (false, true) then (false, true) else (false, false), ?_, ?_⟩
  · refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
      (Measurable.ite ?_ measurable_const measurable_const))
    · exact (measurableSet_le (hm _) (hm _)).inter
        ((measurableSet_le (hm _) (hm _)).inter (measurableSet_le (hm _) (hm _)))
    · exact (measurableSet_le (hm _) (hm _)).inter (measurableSet_le (hm _) (hm _))
    · exact measurableSet_le (hm _) (hm _)
  · intro v _
    change ∀ o, P v o ≤ P v _
    have key : ∀ z : ℝ, P v (true, true) ≤ z → P v (true, false) ≤ z → P v (false, true) ≤ z →
        P v (false, false) ≤ z → ∀ o, P v o ≤ z := by
      rintro z h1 h2 h3 h4 ⟨a, b⟩
      cases a <;> cases b <;> assumption
    split_ifs with h1 h2 h3
    · exact key _ le_rfl h1.1 h1.2.1 h1.2.2
    · refine key _ ?_ le_rfl h2.1 h2.2
      by_contra hc
      push Not at hc
      exact h1 ⟨hc.le, h2.1.trans hc.le, h2.2.trans hc.le⟩
    · have h4 : P v (true, false) ≤ P v (false, true) := by
        by_contra hc
        push Not at hc
        exact h2 ⟨hc.le, h3.trans hc.le⟩
      refine key _ ?_ h4 le_rfl h3
      by_contra hc
      push Not at hc
      exact h1 ⟨h4.trans hc.le, hc.le, h3.trans hc.le⟩
    · push Not at h3
      have h4 : P v (true, false) ≤ P v (false, false) := by
        by_contra hc
        push Not at hc
        exact h2 ⟨(h3.trans hc).le, hc.le⟩
      refine key _ ?_ h4 h3.le le_rfl
      by_contra hc
      push Not at hc
      exact h1 ⟨h4.trans hc.le, (h3.trans hc).le, hc.le⟩

/-- The direct mechanism that the quoted prices and the behaviour `d` implement. -/
noncomputable def bundlingMenuMechanism (pA pB pAB : ℝ) (d : ℝ × ℝ → Bool × Bool)
    (hd : Measurable d) : BundlingMechanism where
  qA v := if (d v).1 then 1 else 0
  qB v := if (d v).2 then 1 else 0
  t v := bundlingPrice pA pB pAB (d v)
  qA_mem v _ := by split_ifs <;> simp
  qB_mem v _ := by split_ifs <;> simp
  qA_meas := ((measurable_of_finite fun o : Bool × Bool => if o.1 then (1 : ℝ) else 0).comp
    hd).aestronglyMeasurable
  qB_meas := ((measurable_of_finite fun o : Bool × Bool => if o.2 then (1 : ℝ) else 0).comp
    hd).aestronglyMeasurable

/-- The buyer's utility in the implemented mechanism is the payoff from the purchase. -/
theorem bundlingMenuMechanism_u (pA pB pAB : ℝ) (d : ℝ × ℝ → Bool × Bool) (hd : Measurable d)
    (v : ℝ × ℝ) : (bundlingMenuMechanism pA pB pAB d hd).u v =
      bundlingPayoff pA pB pAB v (d v) := by
  simp [BundlingMechanism.u, bundlingMenuMechanism, bundlingPayoff]

/-- Quoting prices implements an incentive-compatible, individually rational direct mechanism. -/
theorem bundlingMenuMechanism_ic {pA pB pAB : ℝ} {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand pA pB pAB d) : (bundlingMenuMechanism pA pB pAB d hd.meas).IC ∧
      (bundlingMenuMechanism pA pB pAB d hd.meas).IR := by
  constructor
  · intro v hv v' _
    rw [bundlingMenuMechanism_u]
    refine le_trans (le_of_eq ?_) (hd.best v hv (d v'))
    simp [bundlingMenuMechanism, bundlingPayoff]
  · intro v hv
    rw [bundlingMenuMechanism_u]
    refine le_trans (le_of_eq ?_) (hd.best v hv (false, false))
    simp [bundlingPayoff, bundlingPrice]

/-- **Ties do not matter.** At given prices, all optimal behaviours of the buyer give the seller the
same expected revenue. -/
theorem claim_2_4_ties {pA pB pAB : ℝ} {d d' : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand pA pB pAB d) (hd' : BundlingDemand pA pB pAB d') :
    bundlingMenuRevenue pA pB pAB d = bundlingMenuRevenue pA pB pAB d' := by
  have hu : ∀ v ∈ bundlingSquare, (bundlingMenuMechanism pA pB pAB d hd.meas).u v =
      (bundlingMenuMechanism pA pB pAB d' hd'.meas).u v := fun v hv => by
    rw [bundlingMenuMechanism_u, bundlingMenuMechanism_u]
    exact le_antisymm (hd'.best v hv _) (hd.best v hv _)
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e3 : ∫ v in bundlingSquare, (bundlingMenuMechanism pA pB pAB d hd.meas).u v =
      ∫ v in bundlingSquare, (bundlingMenuMechanism pA pB pAB d' hd'.meas).u v :=
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hu
  have e1 := bundling_revenue_eq (bundlingMenuMechanism_ic hd).1
  have e2 := bundling_revenue_eq (bundlingMenuMechanism_ic hd').1
  rw [setIntegral_congr_fun measurableSet_Icc fun y hy => hu (1, y) ⟨h1m, hy⟩,
    setIntegral_congr_fun measurableSet_Icc fun x hx => hu (x, 1) ⟨hx, h1m⟩,
    e3, ← e2] at e1
  exact e1

/-- (Börgers, p. 28.) A bundle price above the sum of the single prices has no effect: every
purchase costs the same as with `pAB = pA + pB`. -/
theorem claim_2_4_no_effect {pA pB pAB : ℝ} (h : pA + pB ≤ pAB) :
    bundlingPrice pA pB pAB = bundlingPrice pA pB (pA + pB) := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [bundlingPrice, h]

/-- At the prices (2.42) both goods together cost the bundle price. -/
theorem bundlingPrice_optimal :
    bundlingPrice (2 / 3) (2 / 3) bundlingBundlePrice (true, true) = bundlingBundlePrice := by
  have := bundlingBundlePrice_bounds
  exact min_eq_left (by linarith)

/-- At the prices (2.42) every optimal behaviour gives the buyer the utility
`bundlingOptimalUtility`. -/
theorem bundlingDemand_optimal_utility {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand (2 / 3) (2 / 3) bundlingBundlePrice d) {v : ℝ × ℝ}
    (hv : v ∈ bundlingSquare) :
    bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (d v) =
      bundlingOptimalUtility v.1 v.2 := by
  have h4 := bundlingPrice_optimal
  have p0 : bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (false, false) = 0 := by
    simp [bundlingPayoff, bundlingPrice]
  have p1 : bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (true, false) =
      v.1 - 2 / 3 := by
    simp [bundlingPayoff, bundlingPrice]
  have p2 : bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (false, true) =
      v.2 - 2 / 3 := by
    simp [bundlingPayoff, bundlingPrice]
  have p3 : bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (true, true) =
      v.1 + v.2 - bundlingBundlePrice := by
    rw [bundlingPayoff, h4]
    simp
  have hb := hd.best v hv
  unfold bundlingOptimalUtility
  apply le_antisymm
  · rcases hdv : d v with ⟨a, b⟩
    cases a <;> cases b
    · rw [p0]
      exact le_max_left _ _
    · rw [p2]
      exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [p1]
      exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
    · rw [p3]
      exact le_max_of_le_right (le_max_right _ _)
  · refine max_le (p0 ▸ hb _) (max_le (max_le (p1 ▸ hb _) (p2 ▸ hb _)) (p3 ▸ hb _))

/-- The expected revenue at the prices (2.42) is `(12 + 2√2)/27`, about `0.549` (not stated in the
book), for every optimal behaviour of the buyer. -/
theorem claim_2_4_optimal_revenue {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand (2 / 3) (2 / 3) bundlingBundlePrice d) :
    bundlingMenuRevenue (2 / 3) (2 / 3) bundlingBundlePrice d = (12 + 2 * √2) / 27 := by
  obtain ⟨h1, h2⟩ := bundlingMenuMechanism_ic hd
  refine (claim_2_4_optimal_all_mechanisms h1 h2).2.2 fun v hv => ?_
  rw [bundlingMenuMechanism_u]
  exact bundlingDemand_optimal_utility hd hv

/-- **Equation (2.42)** (Börgers, p. 28, stated without proof). The prices `pA = pB = 2/3` and
`pAB = (4 - √2)/3` maximise the seller's expected revenue over all triples of real prices, and they
are the only maximisers. The buyer chooses optimally, with ties broken in any way. -/
theorem equation_2_42 {d₀ : ℝ × ℝ → Bool × Bool}
    (hd₀ : BundlingDemand (2 / 3) (2 / 3) ((4 - √2) / 3) d₀) {pA pB pAB : ℝ}
    {d : ℝ × ℝ → Bool × Bool} (hd : BundlingDemand pA pB pAB d) :
    bundlingMenuRevenue pA pB pAB d ≤ bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d₀ ∧
    (bundlingMenuRevenue pA pB pAB d = bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d₀ →
      pA = 2 / 3 ∧ pB = 2 / 3 ∧ pAB = (4 - √2) / 3) := by
  have hs := bundlingBundlePrice_bounds
  have hopt := claim_2_4_optimal_revenue hd₀
  change bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d₀ = _ at hopt
  obtain ⟨h1, h2⟩ := bundlingMenuMechanism_ic hd
  obtain ⟨h3, h4⟩ := claim_2_4_optimal_all_mechanisms h1 h2
  rw [hopt]
  refine ⟨h3, fun he => ?_⟩
  have hu := h4.1 he
  change pA = 2 / 3 ∧ pB = 2 / 3 ∧ pAB = bundlingBundlePrice
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have u10 : bundlingOptimalUtility 1 0 = 1 / 3 := by
    rw [bundlingOptimalUtility_A (by norm_num) (by linarith)]
    norm_num
  have u01 : bundlingOptimalUtility 0 1 = 1 / 3 := by rw [bundlingOptimalUtility_symm, u10]
  have u11 : bundlingOptimalUtility 1 1 = 2 - bundlingBundlePrice := by
    rw [bundlingOptimalUtility_both (by linarith) (by linarith) (by linarith)]
    ring
  have key : ∀ v ∈ bundlingSquare, ∀ o, bundlingPayoff pA pB pAB v o ≤
      bundlingOptimalUtility v.1 v.2 := fun v hv o => by
    rw [← hu v hv, bundlingMenuMechanism_u]
    exact hd.best v hv o
  have key2 : ∀ v ∈ bundlingSquare, ∃ o, bundlingPayoff pA pB pAB v o =
      bundlingOptimalUtility v.1 v.2 := fun v hv => ⟨d v, by
    rw [← hu v hv, bundlingMenuMechanism_u]⟩
  have a1 := key (1, 0) ⟨m1, m0⟩ (true, false)
  have a2 := key (0, 1) ⟨m0, m1⟩ (false, true)
  have a3 := key (1, 1) ⟨m1, m1⟩ (true, true)
  simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, u10, u01, u11]
    at a1 a2 a3
  have b1 : pA = 2 / 3 := by
    obtain ⟨⟨a, b⟩, h⟩ := key2 (1, 0) ⟨m1, m0⟩
    cases a <;> cases b <;>
      simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, u10] at h <;>
      linarith
  have b2 : pB = 2 / 3 := by
    obtain ⟨⟨a, b⟩, h⟩ := key2 (0, 1) ⟨m0, m1⟩
    cases a <;> cases b <;>
      simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, u01] at h <;>
      linarith
  refine ⟨b1, b2, ?_⟩
  obtain ⟨⟨a, b⟩, h⟩ := key2 (1, 1) ⟨m1, m1⟩
  cases a <;> cases b <;>
    simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, u11] at h
  · linarith
  · linarith
  · linarith
  · rcases min_choice pAB (pA + pB) with h5 | h5 <;> rw [h5] at h <;> linarith

/-- **Problem 2.6 (f)** (Börgers, p. 30): the prices (2.42) maximise the seller's expected profit,
as a maximum over all triples of prices together with any optimal behaviour of the buyer. -/
theorem problem_2_f :
    IsGreatest {r | ∃ pA pB pAB d, BundlingDemand pA pB pAB d ∧
      r = bundlingMenuRevenue pA pB pAB d} ((12 + 2 * √2) / 27) ∧
    ∃ d, BundlingDemand (2 / 3) (2 / 3) ((4 - √2) / 3) d ∧
      bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d = (12 + 2 * √2) / 27 := by
  obtain ⟨d, hd⟩ := bundlingDemand_exists (2 / 3) (2 / 3) ((4 - √2) / 3)
  have hopt : bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d = _ :=
    claim_2_4_optimal_revenue hd
  refine ⟨⟨⟨_, _, _, d, hd, hopt.symm⟩, ?_⟩, d, hd, hopt⟩
  rintro r ⟨pA, pB, pAB, d', hd', rfl⟩
  exact hopt ▸ (equation_2_42 hd hd').1

/-- **The bundle discount** (Börgers, p. 28). The optimal bundle price is strictly below the sum of
the optimal single prices, and it is `0.862` to three decimals. -/
theorem claim_2_4_discount :
    (4 - √2) / 3 < (2 / 3 : ℝ) + 2 / 3 ∧ |(4 - √2) / 3 - 0.862| < 0.0005 := by
  have h : 0.8619 < (4 - √2) / 3 ∧ (4 - √2) / 3 < 0.862 := bundlingBundlePrice_bounds
  refine ⟨by linarith [h.2], ?_⟩
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- (Börgers, p. 29.) Although the goods are unrelated for the buyer, offering no discount on the
bundle is strictly worse than the prices (2.42), whatever the single prices are. -/
theorem claim_2_4_no_discount_worse {pA pB pAB : ℝ} (h : pA + pB ≤ pAB)
    {d : ℝ × ℝ → Bool × Bool} (hd : BundlingDemand pA pB pAB d) :
    bundlingMenuRevenue pA pB pAB d < (12 + 2 * √2) / 27 := by
  obtain ⟨d₀, hd₀⟩ := bundlingDemand_exists (2 / 3) (2 / 3) ((4 - √2) / 3)
  obtain ⟨h1, h2⟩ := equation_2_42 hd₀ hd
  have hopt : bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d₀ = _ :=
    claim_2_4_optimal_revenue hd₀
  rw [hopt] at h1 h2
  refine lt_of_le_of_ne h1 fun he => ?_
  obtain ⟨e1, e2, e3⟩ := h2 he
  have := claim_2_4_discount.1
  linarith

/-- **Figure 2.3** (Börgers, pp. 28-29): the buyer's demand at the prices (2.42), for any optimal
behaviour. Off the boundaries of the regions, the buyer buys only `A` if `v_A > 2/3` and
`v_B < pAB - 2/3`, only `B` in the symmetric case, both goods if both values exceed `pAB - 2/3` and
their sum exceeds `pAB`, and nothing if both values are below `2/3` and their sum is below `pAB`. -/
theorem claim_2_4_figure {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand (2 / 3) (2 / 3) bundlingBundlePrice d) {v : ℝ × ℝ}
    (hv : v ∈ bundlingSquare) :
    (2 / 3 < v.1 → v.2 < bundlingBundlePrice - 2 / 3 → d v = (true, false)) ∧
    (2 / 3 < v.2 → v.1 < bundlingBundlePrice - 2 / 3 → d v = (false, true)) ∧
    (bundlingBundlePrice - 2 / 3 < v.1 → bundlingBundlePrice - 2 / 3 < v.2 →
      bundlingBundlePrice < v.1 + v.2 → d v = (true, true)) ∧
    (v.1 < 2 / 3 → v.2 < 2 / 3 → v.1 + v.2 < bundlingBundlePrice → d v = (false, false)) := by
  have hs := bundlingBundlePrice_bounds
  have hb := hd.best v hv
  have p0 := hb (false, false)
  have p1 := hb (true, false)
  have p2 := hb (false, true)
  have p3 := hb (true, true)
  have hm : min bundlingBundlePrice (2 / 3 + 2 / 3) = bundlingBundlePrice :=
    min_eq_left (by linarith)
  rcases hdv : d v with ⟨a, b⟩
  rw [hdv] at p0 p1 p2 p3
  cases a <;> cases b <;>
    simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, hm]
      at p0 p1 p2 p3 <;>
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩ <;>
    first
      | rfl
      | (exfalso; linarith)

/-- **Efficiency** (Börgers, p. 28). The seller values the goods at zero, so the surplus from an
allocation is the value of the goods to the buyer. It is largest exactly when every good with a
positive value is transferred. -/
theorem claim_2_4_efficiency {v : ℝ × ℝ} (hv : v ∈ bundlingSquare) (o : Bool × Bool) :
    (if o.1 then v.1 else 0) + (if o.2 then v.2 else 0) ≤ v.1 + v.2 ∧
    ((if o.1 then v.1 else 0) + (if o.2 then v.2 else 0) = v.1 + v.2 ↔
      (0 < v.1 → o.1 = true) ∧ (0 < v.2 → o.2 = true)) := by
  have h1 : 0 ≤ v.1 := hv.1.1
  have h2 : 0 ≤ v.2 := hv.2.1
  rcases o with ⟨a, b⟩
  refine ⟨?_, fun h => ?_, fun ⟨h3, h4⟩ => ?_⟩
  · cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩ <;>
      first
        | rfl
        | (exfalso; linarith)
  · have e1 : (if (a, b).1 then v.1 else 0) = v.1 := by
      rcases h1.eq_or_lt with z | z
      · rw [← z, ite_self]
      · rw [h3 z]
        rfl
    have e2 : (if (a, b).2 then v.2 else 0) = v.2 := by
      rcases h2.eq_or_lt with z | z
      · rw [← z, ite_self]
      · rw [h4 z]
        rfl
    rw [e1, e2]

/-- **Distortions of efficiency** (Börgers, p. 28). At the optimal prices, all buyers with positive
values below `2/3` whose sum is below the bundle price get nothing, and buyers of a single
good do not get the other good even if its value is positive. -/
theorem claim_2_4_distortions {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand (2 / 3) (2 / 3) bundlingBundlePrice d) :
    d (1 / 4, 1 / 4) = (false, false) ∧ d (3 / 4, 1 / 10) = (true, false) ∧
      d (1 / 10, 3 / 4) = (false, true) := by
  have hs := bundlingBundlePrice_bounds
  refine ⟨(claim_2_4_figure hd ?_).2.2.2 ?_ ?_ ?_, (claim_2_4_figure hd ?_).1 ?_ ?_,
    (claim_2_4_figure hd ?_).2.1 ?_ ?_⟩
  all_goals first
    | (simp only; linarith)
    | (constructor <;> constructor <;> norm_num)

/-- **The optimal allocation among all mechanisms.** In an incentive-compatible and individually
rational mechanism, random or not, with the largest expected revenue, the allocation and the
transfer are those of Figure 2.3 with the prices (2.42), at every valuation off the boundaries of
the regions. -/
theorem claim_2_4_optimal_allocation {m : BundlingMechanism} (h : m.IC) (hIR : m.IR)
    (hopt : m.revenue = (12 + 2 * √2) / 27) {v : ℝ × ℝ} (hv : v ∈ bundlingSquare) :
    (2 / 3 < v.1 → v.2 < bundlingBundlePrice - 2 / 3 →
      m.qA v = 1 ∧ m.qB v = 0 ∧ m.t v = 2 / 3) ∧
    (2 / 3 < v.2 → v.1 < bundlingBundlePrice - 2 / 3 →
      m.qA v = 0 ∧ m.qB v = 1 ∧ m.t v = 2 / 3) ∧
    (bundlingBundlePrice - 2 / 3 < v.1 → bundlingBundlePrice - 2 / 3 < v.2 →
      bundlingBundlePrice < v.1 + v.2 →
      m.qA v = 1 ∧ m.qB v = 1 ∧ m.t v = bundlingBundlePrice) ∧
    (v.1 < 2 / 3 → v.2 < 2 / 3 → v.1 + v.2 < bundlingBundlePrice →
      m.qA v = 0 ∧ m.qB v = 0 ∧ m.t v = 0) := by
  have hs := bundlingBundlePrice_bounds
  have hu := (claim_2_4_optimal_all_mechanisms h hIR).2.1 hopt
  obtain ⟨x, y⟩ := v
  obtain ⟨hx, hy⟩ := hv
  simp only at hx hy ⊢
  have hv : (x, y) ∈ bundlingSquare := ⟨hx, hy⟩
  obtain ⟨a0, a1⟩ := m.qA_mem _ hv
  obtain ⟨b0, b1⟩ := m.qB_mem _ hv
  have ht : m.t (x, y) = x * m.qA (x, y) + y * m.qB (x, y) - bundlingOptimalUtility x y := by
    rw [← hu _ hv]
    simp only [BundlingMechanism.u]
    ring
  -- comparisons with another valuation in the same row or column
  have A0 : ∀ x', x < x' → x' ≤ 1 →
      bundlingOptimalUtility x' y = bundlingOptimalUtility x y → m.qA (x, y) = 0 := by
    intro x' h1 h2 h3
    have hx' : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans h1.le, h2⟩
    have h4 := (h.slopeA hx hx' hy).1
    rw [hu (x', y) ⟨hx', hy⟩, hu _ hv, h3, sub_self] at h4
    exact le_antisymm (nonpos_of_mul_nonpos_right h4 (sub_pos.2 h1)) a0
  have A1 : ∀ x', x' < x → 0 ≤ x' →
      bundlingOptimalUtility x y - bundlingOptimalUtility x' y = x - x' → m.qA (x, y) = 1 := by
    intro x' h1 h2 h3
    have hx' : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨h2, h1.le.trans hx.2⟩
    have h4 := (h.slopeA hx' hx hy).2
    rw [hu (x', y) ⟨hx', hy⟩, hu _ hv, h3] at h4
    exact le_antisymm a1 (le_of_mul_le_mul_left (by linarith) (sub_pos.2 h1))
  have B0 : ∀ y', y < y' → y' ≤ 1 →
      bundlingOptimalUtility x y' = bundlingOptimalUtility x y → m.qB (x, y) = 0 := by
    intro y' h1 h2 h3
    have hy' : y' ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.trans h1.le, h2⟩
    have h4 := (h.slopeB hx hy hy').1
    rw [hu (x, y') ⟨hx, hy'⟩, hu _ hv, h3, sub_self] at h4
    exact le_antisymm (nonpos_of_mul_nonpos_right h4 (sub_pos.2 h1)) b0
  have B1 : ∀ y', y' < y → 0 ≤ y' →
      bundlingOptimalUtility x y - bundlingOptimalUtility x y' = y - y' → m.qB (x, y) = 1 := by
    intro y' h1 h2 h3
    have hy' : y' ∈ Set.Icc (0 : ℝ) 1 := ⟨h2, h1.le.trans hy.2⟩
    have h4 := (h.slopeB hx hy' hy).2
    rw [hu (x, y') ⟨hx, hy'⟩, hu _ hv, h3] at h4
    exact le_antisymm b1 (le_of_mul_le_mul_left (by linarith) (sub_pos.2 h1))
  -- the utility on the closed regions
  have rA : ∀ a b, 2 / 3 ≤ a → b ≤ bundlingBundlePrice - 2 / 3 →
      bundlingOptimalUtility a b = a - 2 / 3 := fun a b => bundlingOptimalUtility_A
  have rAB : ∀ a b, bundlingBundlePrice - 2 / 3 ≤ a → bundlingBundlePrice - 2 / 3 ≤ b →
      bundlingBundlePrice ≤ a + b → bundlingOptimalUtility a b = a + b - bundlingBundlePrice :=
    fun a b => bundlingOptimalUtility_both
  have rN : ∀ a b, a ≤ 2 / 3 → b ≤ 2 / 3 → a + b ≤ bundlingBundlePrice →
      bundlingOptimalUtility a b = 0 := fun a b => bundlingOptimalUtility_none
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
  · have e0 := rA x y h1.le h2.le
    have q1 := A1 ((x + 2 / 3) / 2) (by linarith) (by linarith) (by
      rw [e0, rA _ y (by linarith) h2.le]
      ring)
    have q2 := B0 ((y + (bundlingBundlePrice - 2 / 3)) / 2) (by linarith) (by linarith) (by
      rw [e0, rA x _ h1.le (by linarith)])
    refine ⟨q1, q2, ?_⟩
    rw [ht, q1, q2, e0]
    ring
  · have e0 : bundlingOptimalUtility x y = y - 2 / 3 := by
      rw [bundlingOptimalUtility_symm, rA y x h1.le h2.le]
    have q1 := A0 ((x + (bundlingBundlePrice - 2 / 3)) / 2) (by linarith) (by linarith) (by
      rw [e0, bundlingOptimalUtility_symm, rA y _ h1.le (by linarith)])
    have q2 := B1 ((y + 2 / 3) / 2) (by linarith) (by linarith) (by
      rw [e0, bundlingOptimalUtility_symm x, rA _ x (by linarith) h2.le]
      ring)
    refine ⟨q1, q2, ?_⟩
    rw [ht, q1, q2, e0]
    ring
  · have e0 := rAB x y h1.le h2.le h3.le
    have k1 := le_max_left (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - y)
    have k2 := le_max_right (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - y)
    have k3 : max (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - y) < x :=
      max_lt h1 (by linarith)
    have l1 := le_max_left (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - x)
    have l2 := le_max_right (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - x)
    have l3 : max (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - x) < y :=
      max_lt h2 (by linarith)
    have q1 := A1 _ k3 (by linarith) (by
      rw [e0, rAB _ y k1 h2.le (by linarith)]
      ring)
    have q2 := B1 _ l3 (by linarith) (by
      rw [e0, rAB x _ h1.le l1 (by linarith)]
      ring)
    refine ⟨q1, q2, ?_⟩
    rw [ht, q1, q2, e0]
    ring
  · have e0 := rN x y h1.le h2.le h3.le
    have k1 := min_le_left (2 / 3) (bundlingBundlePrice - y)
    have k2 := min_le_right (2 / 3) (bundlingBundlePrice - y)
    have k3 : x < min (2 / 3) (bundlingBundlePrice - y) := lt_min h1 (by linarith)
    have l1 := min_le_left (2 / 3) (bundlingBundlePrice - x)
    have l2 := min_le_right (2 / 3) (bundlingBundlePrice - x)
    have l3 : y < min (2 / 3) (bundlingBundlePrice - x) := lt_min h2 (by linarith)
    have q1 := A0 _ k3 (by linarith) (by rw [e0, rN _ y k1 h2.le (by linarith)])
    have q2 := B0 _ l3 (by linarith) (by rw [e0, rN x _ h1.le l1 (by linarith)])
    refine ⟨q1, q2, ?_⟩
    rw [ht, q1, q2, e0]
    ring

/-- **Uniqueness of the optimal mechanism.** Two incentive-compatible and individually rational
mechanisms with the largest expected revenue have the same allocation and the same transfer at
almost every valuation. -/
theorem claim_2_4_optimal_unique {m m' : BundlingMechanism} (h : m.IC) (hIR : m.IR)
    (hopt : m.revenue = (12 + 2 * √2) / 27) (h' : m'.IC) (hIR' : m'.IR)
    (hopt' : m'.revenue = (12 + 2 * √2) / 27) :
    ∀ᵐ v ∂(volume.restrict bundlingSquare),
      m.qA v = m'.qA v ∧ m.qB v = m'.qB v ∧ m.t v = m'.t v := by
  have hs := bundlingBundlePrice_bounds
  have hne : ∀ᵐ v : ℝ × ℝ, v.1 ≠ 2 / 3 ∧ v.1 ≠ bundlingBundlePrice - 2 / 3 ∧ v.2 ≠ 2 / 3 ∧
      v.2 ≠ bundlingBundlePrice - 2 / 3 ∧ v.1 + v.2 ≠ bundlingBundlePrice := by
    rw [Measure.volume_eq_prod]
    have hf : ∀ c : ℝ, ∀ᵐ v : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), v.1 ≠ c := fun c =>
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume c)
    have hg : ∀ c : ℝ, ∀ᵐ v : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), v.2 ≠ c := fun c =>
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume c)
    have hd : ∀ᵐ v : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
        v.1 + v.2 ≠ bundlingBundlePrice := by
      have hms : MeasurableSet {v : ℝ × ℝ | v.1 + v.2 ≠ bundlingBundlePrice} :=
        (measurableSet_eq_fun (by fun_prop) measurable_const).compl
      refine (Measure.ae_prod_iff_ae_ae hms).2 (Filter.Eventually.of_forall fun x => ?_)
      filter_upwards [Measure.ae_ne volume (bundlingBundlePrice - x)] with y hy h
      exact hy (by linarith)
    filter_upwards [hf (2 / 3), hf (bundlingBundlePrice - 2 / 3), hg (2 / 3),
      hg (bundlingBundlePrice - 2 / 3), hd] with v h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [ae_restrict_of_ae hne,
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with v ⟨n1, n2, n3, n4, n5⟩ hv
  obtain ⟨a1, a2, a3, a4⟩ := claim_2_4_optimal_allocation h hIR hopt hv
  obtain ⟨b1, b2, b3, b4⟩ := claim_2_4_optimal_allocation h' hIR' hopt' hv
  have fin : ∀ {x y z : ℝ}, (m.qA v = x ∧ m.qB v = y ∧ m.t v = z) →
      (m'.qA v = x ∧ m'.qB v = y ∧ m'.t v = z) →
      m.qA v = m'.qA v ∧ m.qB v = m'.qB v ∧ m.t v = m'.t v := fun p q =>
    ⟨p.1.trans q.1.symm, p.2.1.trans q.2.1.symm, p.2.2.trans q.2.2.symm⟩
  rcases lt_or_gt_of_ne n1 with c1 | c1
  · rcases lt_or_gt_of_ne n3 with c3 | c3
    · rcases lt_or_gt_of_ne n5 with c5 | c5
      · exact fin (a4 c1 c3 c5) (b4 c1 c3 c5)
      · exact fin (a3 (by linarith) (by linarith) c5) (b3 (by linarith) (by linarith) c5)
    · rcases lt_or_gt_of_ne n2 with c2 | c2
      · exact fin (a2 c3 c2) (b2 c3 c2)
      · exact fin (a3 c2 (by linarith) (by linarith)) (b3 c2 (by linarith) (by linarith))
  · rcases lt_or_gt_of_ne n4 with c4 | c4
    · exact fin (a1 c1 c4) (b1 c1 c4)
    · exact fin (a3 (by linarith) c4 (by linarith)) (b3 (by linarith) c4 (by linarith))

end Borgers.Screening
