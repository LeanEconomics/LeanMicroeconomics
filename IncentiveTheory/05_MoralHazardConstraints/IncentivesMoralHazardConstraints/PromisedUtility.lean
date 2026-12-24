/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.OverProvision
import IncentivesMoralHazard.InsuranceContracts

/-!
# The second-best cost as a function of the promised utility

The least cost of inducing an effort, as a function of the reservation utility `R` of the agent.
This is the function that a dynamic contract uses, where `R` is a promise.

* `SecondBest.*`: two efforts and two outcomes, for the function `B.secondBestCost U` of Chapter 4:
  strictly increasing, convex, strictly convex under risk aversion, continuous, and differentiable
  with the derivative `E[1/u'(t)]`, the multiplier of the participation constraint.
* `EffortTable.promise_*`: the same for finitely many outcomes and any set of efforts, for any
  selection `v R` of optimal profiles. Where the participation constraint is slack the cost is
  constant, so that strict monotonicity and strict convexity need it to bind.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

namespace SecondBest

variable {B : Binary} {U : Utility}

/-- The promises for which the utility levels (4.32)-(4.33) are available. -/
def promises (B : Binary) (U : Utility) : Set ℝ := {R | (B.binding R).InSet U.levels}

theorem promises_convex (B : Binary) (U : Utility) : Convex ℝ (promises B U) := by
  intro x hx y hy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  constructor
  · have := U.levels_convex hx.1 hy.1 ha hb hab
    convert this using 1
    simp only [Binary.binding, smul_eq_mul, hb']; ring
  · have := U.levels_convex hx.2 hy.2 ha hb hab
    convert this using 1
    simp only [Binary.binding, smul_eq_mul, hb']; ring

/-- If every utility level is available, every promise is. -/
theorem promises_univ (B : Binary) {U : Utility} (h : U.levels = Set.univ) :
    promises B U = Set.univ := by
  ext R; simp [promises, Pair.InSet, h]

/-- The function is the least cost: for every promise the binding contract induces effort, and no
incentive-feasible contract costs less. -/
theorem cost_isLeast {R : ℝ} (hR : R ∈ promises B U) :
    IsLeast {c | ∃ t, B.IncentiveFeasible U R t ∧ c = t.mean B.p1} (B.secondBestCost U R) := by
  have h := Binary.binding_isCostMin hR
  refine ⟨⟨_, h.1, rfl⟩, ?_⟩
  rintro c ⟨t, ht, rfl⟩
  exact h.2 t ht

theorem cost_strictMonoOn : StrictMonoOn (B.secondBestCost U) (promises B U) :=
  fun _ hx _ hy h => secondBestCost_strictMono h hx hy

/-- The binding levels are affine in the promise. -/
theorem binding_mix (B : Binary) (x y : ℝ) {a b : ℝ} (hab : a + b = 1) :
    (B.binding (a * x + b * y)).hi = a * (B.binding x).hi + b * (B.binding y).hi ∧
      (B.binding (a * x + b * y)).lo = a * (B.binding x).lo + b * (B.binding y).lo := by
  have hb' : b = 1 - a := by linarith
  constructor <;> simp only [Binary.binding, hb'] <;> ring

/-- The cost is convex for every convex inverse utility. -/
theorem cost_convexOn : ConvexOn ℝ (promises B U) (B.secondBestCost U) := by
  refine ⟨promises_convex B U, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨e1, e2⟩ := binding_mix B x y hab
  have h1 : U.h (a * (B.binding x).hi + b * (B.binding y).hi) ≤
      a * U.h (B.binding x).hi + b * U.h (B.binding y).hi := U.h_convex.2 hx.1 hy.1 ha hb hab
  have h2 : U.h (a * (B.binding x).lo + b * (B.binding y).lo) ≤
      a * U.h (B.binding x).lo + b * U.h (B.binding y).lo := U.h_convex.2 hx.2 hy.2 ha hb hab
  have k1 := mul_le_mul_of_nonneg_left h1 B.p1_pos.le
  have k2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 B.p1_lt_one).le
  change B.p1 * U.h (B.binding (a * x + b * y)).hi + (1 - B.p1) * U.h (B.binding (a * x + b * y)).lo
    ≤ a * (B.p1 * U.h (B.binding x).hi + (1 - B.p1) * U.h (B.binding x).lo) +
      b * (B.p1 * U.h (B.binding y).hi + (1 - B.p1) * U.h (B.binding y).lo)
  rw [e1, e2]; linarith

/-- The cost is strictly convex for a risk-averse agent. -/
theorem cost_strictConvexOn (hU : U.RiskAverse) :
    StrictConvexOn ℝ (promises B U) (B.secondBestCost U) := by
  refine ⟨promises_convex B U, fun x hx y hy hne a b ha hb hab => ?_⟩
  obtain ⟨e1, e2⟩ := binding_mix B x y hab
  have hne' : (B.binding x).hi ≠ (B.binding y).hi := fun h => hne (by
    simp only [Binary.binding] at h; linarith)
  have h1 : U.h (a * (B.binding x).hi + b * (B.binding y).hi) <
      a * U.h (B.binding x).hi + b * U.h (B.binding y).hi := hU.2 hx.1 hy.1 hne' ha hb hab
  have h2 : U.h (a * (B.binding x).lo + b * (B.binding y).lo) ≤
      a * U.h (B.binding x).lo + b * U.h (B.binding y).lo := U.h_convex.2 hx.2 hy.2 ha.le hb.le hab
  have k1 := mul_lt_mul_of_pos_left h1 B.p1_pos
  have k2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 B.p1_lt_one).le
  change B.p1 * U.h (B.binding (a * x + b * y)).hi + (1 - B.p1) * U.h (B.binding (a * x + b * y)).lo
    < a * (B.p1 * U.h (B.binding x).hi + (1 - B.p1) * U.h (B.binding x).lo) +
      b * (B.p1 * U.h (B.binding y).hi + (1 - B.p1) * U.h (B.binding y).lo)
  rw [e1, e2]; linarith

theorem cost_continuousOn : ContinuousOn (B.secondBestCost U) (promises B U) :=
  (continuousOn_const.mul (U.h_continuousOn.comp (f := fun R => (B.binding R).hi)
    (by unfold Binary.binding; fun_prop) fun _ hR => hR.1)).add
    (continuousOn_const.mul (U.h_continuousOn.comp (f := fun R => (B.binding R).lo)
      (by unfold Binary.binding; fun_prop) fun _ hR => hR.2))

/-- **The derivative of the cost** is `π₁/u'(t̄) + (1 - π₁)/u'(t̲) > 0`, the multiplier of the
participation constraint. -/
theorem cost_hasDerivAt {du : ℝ → ℝ} (hdu : U.HasMarginal du) {R : ℝ}
    (hR : (B.binding R).InSet (interior U.levels)) :
    HasDerivAt (B.secondBestCost U) (B.p1 * (1 / du (B.bindingContract U R).hi) +
      (1 - B.p1) * (1 / du (B.bindingContract U R).lo)) R ∧
      0 < B.p1 * (1 / du (B.bindingContract U R).hi) +
        (1 - B.p1) * (1 / du (B.bindingContract U R).lo) := by
  have g1 : HasDerivAt (fun R => (B.binding R).hi) 1 R := by
    unfold Binary.binding
    exact ((hasDerivAt_id R).add_const _).add_const _
  have g2 : HasDerivAt (fun R => (B.binding R).lo) 1 R := by
    unfold Binary.binding
    exact ((hasDerivAt_id R).add_const _).sub_const _
  have k1 := (U.hasDerivAt_h hdu hR.1).comp R g1
  have k2 := (U.hasDerivAt_h hdu hR.2).comp R g2
  refine ⟨((k1.const_mul B.p1).add (k2.const_mul (1 - B.p1))).congr_deriv
    (by simp only [mul_one]; rfl), ?_⟩
  exact add_pos (mul_pos B.p1_pos (one_div_pos.2 (hdu _ (U.h_mem_interior hR.1)).2))
    (mul_pos (sub_pos.2 B.p1_lt_one) (one_div_pos.2 (hdu _ (U.h_mem_interior hR.2)).2))

/-- For `u(t) = log(1 + t)` all the results hold on the whole line. -/
theorem cost_log_instance (B : Binary) :
    StrictMono (B.secondBestCost logUtility) ∧
      StrictConvexOn ℝ Set.univ (B.secondBestCost logUtility) ∧
      Differentiable ℝ (B.secondBestCost logUtility) := by
  have h : promises B logUtility = Set.univ := promises_univ B rfl
  have h1 := cost_strictMonoOn (B := B) (U := logUtility)
  have h2 := cost_strictConvexOn (B := B) logUtility_riskAverse
  rw [h] at h1 h2
  refine ⟨fun x y hxy => h1 (Set.mem_univ x) (Set.mem_univ y) hxy, h2, fun R => ?_⟩
  exact (cost_hasDerivAt logUtility_marginal (R := R)
    ⟨by change _ ∈ interior Set.univ; simp, by change _ ∈ interior Set.univ; simp⟩).1
    |>.differentiableAt

end SecondBest

namespace EffortTable

variable {κ ι : Type*} [Fintype ι] {E : EffortTable κ ι} {U : Utility} {k : κ}

/-- The promises for which effort `k` can be induced form a convex set, closed downwards. -/
theorem promise_domain (E : EffortTable κ ι) (U : Utility) (k : κ) :
    Convex ℝ {R | ∃ v, E.LevelFeasible U R k v} ∧
      ∀ R R', R ≤ R' → (∃ v, E.LevelFeasible U R' k v) → ∃ v, E.LevelFeasible U R k v := by
  refine ⟨?_, fun R R' h => ?_⟩
  · rintro x ⟨v, hv⟩ y ⟨w, hw⟩ a b ha hb hab
    exact ⟨_, hv.mix hw ha hb hab⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, hv.1, hv.2.1, h.trans hv.2.2⟩

/-- An optimal profile exists for every promise in the domain, for a risk-averse agent. -/
theorem promise_selection (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hp : ∀ i, 0 < E.p k i) :
    ∃ v : ℝ → ι → ℝ, ∀ R, (∃ w, E.LevelFeasible U R k w) → E.IsLevelMin U R k (v R) := by
  classical
  refine ⟨fun R => if h : ∃ w, E.LevelFeasible U R k w then
    (exists_isLevelMin hU hcl hp h).choose else 0, fun R h => ?_⟩
  simp only [h, ↓reduceDIte]
  exact (exists_isLevelMin hU hcl hp h).choose_spec

variable {S : Set ℝ} {v : ℝ → ι → ℝ}

/-- The least cost does not decrease in the promise. -/
theorem promise_monotoneOn (hv : ∀ R ∈ S, E.IsLevelMin U R k (v R)) :
    MonotoneOn (fun R => E.mean k fun i => U.h (v R i)) S := fun R hR R' hR' h =>
  (hv R hR).2 _ ⟨(hv R' hR').1.1, (hv R' hR').1.2.1, h.trans (hv R' hR').1.2.2⟩

/-- The least cost is convex in the promise, for every convex inverse utility. -/
theorem promise_convexOn (hS : Convex ℝ S) (hv : ∀ R ∈ S, E.IsLevelMin U R k (v R)) :
    ConvexOn ℝ S (fun R => E.mean k fun i => U.h (v R i)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  exact ((hv _ (hS hx hy ha hb hab)).2 _ ((hv x hx).1.mix (hv y hy).1 ha hb hab)).trans
    (levelCost_mix_le k (hv x hx).1.1 (hv y hy).1.1 ha hb hab)

/-- Where the participation constraint binds, the least cost is strictly convex and strictly
increasing in the promise, for a risk-averse agent. -/
theorem promise_strict (hU : U.RiskAverse) (hp : ∀ i, 0 < E.p k i) (hS : Convex ℝ S)
    (hv : ∀ R ∈ S, E.IsLevelMin U R k (v R)) (hbind : ∀ R ∈ S, E.mean k (v R) - E.psi k = R) :
    StrictConvexOn ℝ S (fun R => E.mean k fun i => U.h (v R i)) ∧
      StrictMonoOn (fun R => E.mean k fun i => U.h (v R i)) S := by
  have hne : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → v x ≠ v y := fun x hx y hy h h2 => h (by
    rw [← hbind x hx, ← hbind y hy, h2])
  refine ⟨⟨hS, fun x hx y hy h a b ha hb hab => ?_⟩, fun x hx y hy h => ?_⟩
  · exact ((hv _ (hS hx hy ha.le hb.le hab)).2 _
      ((hv x hx).1.mix (hv y hy).1 ha.le hb.le hab)).trans_lt
      (levelCost_mix_lt hU hp (hv x hx).1.1 (hv y hy).1.1 (hne x hx y hy h) ha hb hab)
  · refine lt_of_le_of_ne (promise_monotoneOn hv hx hy h.le) fun heq => hne x hx y hy h.ne ?_
    have hf : E.LevelFeasible U x k (v y) :=
      ⟨(hv y hy).1.1, (hv y hy).1.2.1, h.le.trans (hv y hy).1.2.2⟩
    have heq : E.mean k (fun i => U.h (v x i)) = E.mean k fun i => U.h (v y i) := heq
    exact isLevelMin_unique hU hp (hv x hx) ⟨hf, fun w hw => heq ▸ (hv x hx).2 w hw⟩

/-- **The derivative of the least cost** in the promise is `E[1/u'(t)]` at the optimal contract,
wherever its utility levels are interior: adding a constant to all levels keeps the incentive
constraints, so the cost lies between two functions with this derivative. The participation
constraint then binds. -/
theorem promise_hasDerivAt {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hS : Convex ℝ S)
    (hv : ∀ R ∈ S, E.IsLevelMin U R k (v R)) {R : ℝ} (hR : R ∈ interior S)
    (hint : ∀ i, v R i ∈ interior U.levels) :
    HasDerivAt (fun R => E.mean k fun i => U.h (v R i))
      (E.mean k fun i => 1 / du (U.h (v R i))) R := by
  have hRS := interior_subset hR
  set V : ℝ → ℝ := fun R => E.mean k fun i => U.h (v R i) with hV
  set d := E.mean k fun i => 1 / du (U.h (v R i)) with hd
  -- the cost of the optimal profile shifted by a constant
  set W : ℝ → ℝ := fun x => E.mean k fun i => U.h (v R i + (x - R)) with hW
  have hWd : HasDerivAt W d R := by
    have : ∀ i ∈ Finset.univ, HasDerivAt (fun x => E.p k i * U.h (v R i + (x - R)))
        (E.p k i * (1 / du (U.h (v R i)))) R := by
      intro i _
      have g : HasDerivAt (fun x : ℝ => v R i + (x - R)) 1 R :=
        ((hasDerivAt_id R).sub_const R).const_add _
      have h1 := U.hasDerivAt_h hdu (hint i)
      have e : v R i + (R - R) = v R i := by ring
      rw [← e] at h1
      have h2 := (h1.comp R g).const_mul (E.p k i)
      refine h2.congr_deriv ?_
      rw [mul_one, e]
    exact HasDerivAt.fun_sum this
  have hWR : W R = V R := by simp only [hW, hV, sub_self, add_zero]
  -- near `R` the shifted profile is feasible for the shifted promise
  have hev : ∀ᶠ x in nhds R, x ∈ S ∧ V x ≤ W x := by
    have h1 : ∀ᶠ x in nhds R, ∀ i, v R i + (x - R) ∈ U.levels := by
      refine Filter.eventually_all.2 fun i => ?_
      have hc : ContinuousAt (fun x : ℝ => v R i + (x - R)) R := by fun_prop
      have hn : U.levels ∈ nhds (v R i + (R - R)) := by
        rw [sub_self, add_zero]; exact mem_interior_iff_mem_nhds.1 (hint i)
      exact hc hn
    filter_upwards [h1, mem_interior_iff_mem_nhds.1 hR] with x hx hxS
    refine ⟨hxS, (hv x hxS).2 _ ⟨hx, fun k' => ?_, ?_⟩⟩
    · have := (hv R hRS).1.2.1 k'
      rw [mean_add, mean_add, mean_const, mean_const]; linarith
    · have := (hv R hRS).1.2.2
      rw [mean_add, mean_const]; linarith
  have hrefl : Filter.Tendsto (fun x : ℝ => 2 * R - x) (nhds R) (nhds R) := by
    have : ContinuousAt (fun x : ℝ => 2 * R - x) R := by fun_prop
    have h2 := this.tendsto
    rwa [show 2 * R - R = R by ring] at h2
  have hev2 := hrefl.eventually hev
  have hconv := promise_convexOn hS hv
  have hLd : HasDerivAt (fun x => 2 * V R - W (2 * R - x)) d R := by
    have g : HasDerivAt (fun x : ℝ => 2 * R - x) (-1) R := (hasDerivAt_id R).const_sub _
    have h1 : HasDerivAt W d (2 * R - R) := by rw [show 2 * R - R = R by ring]; exact hWd
    exact ((h1.comp R g).const_sub (2 * V R)).congr_deriv (by ring)
  have hlow : ∀ᶠ x in nhds R, 2 * V R - W (2 * R - x) ≤ V x := by
    filter_upwards [hev, hev2] with x hx hx2
    have h1 := hconv.2 hx.1 hx2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h1
    rw [show 1 / 2 * x + 1 / 2 * (2 * R - x) = R by ring] at h1
    have h2 := hx2.2
    simp only [hV] at h1 h2 ⊢
    linarith
  -- squeeze
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hWd hLd ⊢
  intro c hc
  filter_upwards [hWd hc, hLd hc, hev, hlow] with x h1 h2 h3 h4
  have e : 2 * V R - W (2 * R - R) = V R := by
    rw [show 2 * R - R = R by ring, hWR]; ring
  rw [e] at h2
  rw [hWR] at h1
  rw [Real.norm_eq_abs, abs_le] at h1 h2 ⊢
  exact ⟨by linarith [h2.1], by linarith [h1.2, h3.2]⟩

/-- **All the properties together** when every utility level is available, as for the logarithm or
the exponential on the whole line: if some contract induces effort `k`, every promise can be kept,
the participation constraint always binds, and the least cost is a strictly increasing, strictly
convex and differentiable function on the whole line, with derivative `E[1/u'(t)]`. -/
theorem promise_univ [Finite κ] (hL : U.levels = Set.univ) (hU : U.RiskAverse)
    (hcl : U.ClosedSublevels) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ i, 0 < E.p k i)
    (hf : ∃ R w, E.LevelFeasible U R k w) :
    ∃ v : ℝ → ι → ℝ, (∀ R, E.IsLevelMin U R k (v R) ∧ E.mean k (v R) - E.psi k = R) ∧
      StrictMono (fun R => E.mean k fun i => U.h (v R i)) ∧
      StrictConvexOn ℝ Set.univ (fun R => E.mean k fun i => U.h (v R i)) ∧
      ∀ R, HasDerivAt (fun R => E.mean k fun i => U.h (v R i))
        (E.mean k fun i => 1 / du (U.h (v R i))) R := by
  have := Fintype.ofFinite κ
  obtain ⟨v, hv⟩ := promise_selection (E := E) (k := k) hU hcl hp
  obtain ⟨R0, w, hw⟩ := hf
  have hall : ∀ R, ∃ w, E.LevelFeasible U R k w := fun R => by
    refine ⟨fun i => w i + (R - R0), fun i => by rw [hL]; exact Set.mem_univ _, fun k' => ?_, ?_⟩
    · have := hw.2.1 k'
      rw [mean_add, mean_add, mean_const, mean_const]; linarith
    · have := hw.2.2
      rw [mean_add, mean_const]; linarith
  have hint : ∀ R i, v R i ∈ interior U.levels := fun R i => by simp [hL]
  have hmin : ∀ R, E.IsLevelMin U R k (v R) := fun R => hv R (hall R)
  have hbind : ∀ R, E.mean k (v R) - E.psi k = R := fun R => by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := equation_5_3 hdu hp (hmin R) (hint R)
    exact h
  obtain ⟨h1, h2⟩ := promise_strict hU hp convex_univ (fun R _ => hmin R) fun R _ => hbind R
  exact ⟨v, fun R => ⟨hmin R, hbind R⟩, fun x y h => h2 (Set.mem_univ x) (Set.mem_univ y) h, h1,
    fun R => promise_hasDerivAt hdu convex_univ (fun R _ => hmin R) (by simp) (hint R)⟩

end EffortTable

/-- An instance of `EffortTable.promise_univ` with three efforts: the highest effort of the
technology of Proposition 5.1, with `u(t) = log(1 + t)`. -/
theorem promise_univ_instance :
    ∃ v : ℝ → Bool → ℝ, (∀ R, overExample.table.IsLevelMin logUtility R 2 (v R)) ∧
      StrictMono (fun R => overExample.table.mean 2 fun i => logUtility.h (v R i)) ∧
      StrictConvexOn ℝ Set.univ
        (fun R => overExample.table.mean 2 fun i => logUtility.h (v R i)) := by
  obtain ⟨v, h1, h2, h3, -⟩ := EffortTable.promise_univ (E := overExample.table) (k := 2)
    (U := logUtility) rfl logUtility_riskAverse logUtility_closed logUtility_marginal
    (fun i => by
      cases i
      · norm_num [ThreeEfforts.table, ThreeEfforts.prob, overExample, Matrix.cons_val_two]
      · norm_num [ThreeEfforts.table, ThreeEfforts.prob, overExample, Matrix.cons_val_two])
    ⟨0, fun i => if i then 3 else 0, ThreeEfforts.levelFeasible_iff.2 (by
      simp only [ThreeEfforts.table, ThreeEfforts.prob, overExample]
      refine ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
        norm_num [Matrix.cons_val_two])⟩
  exact ⟨v, fun R => (h1 R).1, h2, h3⟩

end Incentives.MoralHazardConstraints
