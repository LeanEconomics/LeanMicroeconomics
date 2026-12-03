/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.Redistribution

/-!
# An efficient allocation that no redistribution makes Walrasian

Kreps I, Problem 15.4, p. 384, and the qualification on p. 366. The two-good, two-consumer
exchange example has utilities `sqrt(x₁) + x₂` and `x₁`, total endowment `(1,1)` and
allocation `((0,1),(1,0))`. The construction follows MWG Figure 16.D.2 as previously
formalized in `QuasiExample.lean` at commit `1d3b13b`; proofs are adapted to Kreps's
inequality feasibility and arbitrary private endowment redistribution.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand

/-- The first consumer has an infinite right marginal utility for the first good at zero. -/
noncomputable def boundaryUtility (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0) + x 1

/-- A two-person pure-exchange economy with social endowment `(1,1)`. -/
noncomputable def quasiOnlyEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => nonnegOrthant 2
  utility := ![boundaryUtility, fun x => x 0]
  endowment := ![![0, 1], ![1, 0]]
  endowment_mem := by intro h i; fin_cases h <;> fin_cases i <;> norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The Pareto-efficient boundary allocation under consideration. -/
def quasiOnlyAllocation : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

/-- The example satisfies the orthant, continuity and technology standing assumptions. -/
theorem quasiOnly_standing : Standing quasiOnlyEconomy := by
  refine ⟨fun _ => rfl, ?_, fun f => nomatch f⟩
  intro h
  fin_cases h
  · exact ((continuous_apply 0).sqrt.add (continuous_apply 1)).continuousOn
  · exact (continuous_apply 0).continuousOn

/-- Concavity of square roots on the nonnegative axis, proved directly by the square identity. -/
theorem sqrt_mixture_bound {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
  have hleft : 0 ≤ a * Real.sqrt x + b * Real.sqrt y := by positivity
  have hright := Real.sqrt_nonneg (a * x + b * y)
  have hr := Real.sq_sqrt (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  have hid : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 +
      a * b * (Real.sqrt x - Real.sqrt y) ^ 2 =
        (a + b) * (a * (Real.sqrt x) ^ 2 + b * (Real.sqrt y) ^ 2) := by ring
  rw [hab, one_mul, Real.sq_sqrt hx, Real.sq_sqrt hy] at hid
  have hnonneg : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
  have hsquare : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤
      (Real.sqrt (a * x + b * y)) ^ 2 := by linarith
  exact (sq_le_sq₀ hleft hright).mp hsquare

/-- Both consumers have concave, hence convex-represented preferences. -/
theorem quasiOnly_concave : ∀ h,
    ConcaveOn ℝ (nonnegOrthant 2) (quasiOnlyEconomy.utility h) := by
  intro h
  fin_cases h
  · refine ⟨convex_nonnegOrthant 2, ?_⟩
    intro x hx y hy a b ha hb hab
    have hs := sqrt_mixture_bound (hx 0) (hy 0) ha hb hab
    change a * (Real.sqrt (x 0) + x 1) + b * (Real.sqrt (y 0) + y 1) ≤
      Real.sqrt (a * x 0 + b * y 0) + (a * x 1 + b * y 1)
    linarith
  · refine ⟨convex_nonnegOrthant 2, ?_⟩
    intro x hx y hy a b ha hb hab
    exact le_rfl

/-- Primitive convex preferences for the counterexample, matching Proposition 15.6. -/
theorem quasiOnly_convex_preferences : ∀ h,
    PrefConvex (quasiOnlyEconomy.consumption h) (utilityPref (quasiOnlyEconomy.utility h)) := by
  intro h x hx
  exact (quasiOnly_concave h).quasiconcaveOn (quasiOnlyEconomy.utility h x)

/-- Strictly increasing utility in one coordinate implies metric local insatiability. -/
theorem locallyInsatiable_of_coordinate {k : ℕ} {u : (Fin k → ℝ) → ℝ} (j : Fin k)
    (hu : ∀ x ∈ nonnegOrthant k, ∀ c : ℝ, 0 < c → u x < u (x + Pi.single j c)) :
    LocallyInsatiableOn (nonnegOrthant k) u := by
  intro x hx ε hε
  refine ⟨x + Pi.single j (ε / 2), ?_, ?_, hu x hx _ (half_pos hε)⟩
  · intro i
    by_cases hi : i = j
    · subst i; simp; linarith [hx j]
    · simpa [hi] using hx i
  · apply (dist_pi_lt_iff hε).mpr
    intro i
    by_cases hi : i = j
    · subst i
      simpa [Real.dist_eq, abs_of_pos hε] using half_lt_self hε
    · simpa [hi] using hε

/-- Both consumers in the example are locally insatiable, including at the boundary. -/
theorem quasiOnly_locally_insatiable : ∀ h,
    LocallyInsatiableOn (quasiOnlyEconomy.consumption h) (quasiOnlyEconomy.utility h) := by
  intro h
  fin_cases h
  · apply locallyInsatiable_of_coordinate 1
    intro x hx c hc
    simp [quasiOnlyEconomy, boundaryUtility]
    linarith
  · apply locallyInsatiable_of_coordinate 0
    intro x hx c hc
    simpa [quasiOnlyEconomy] using hc

/-- The boundary allocation constructed for Problem 15.4 is feasible. -/
theorem quasiOnly_feasible : SociallyFeasible quasiOnlyEconomy quasiOnlyAllocation := by
  refine ⟨?_, Empty.elim, (fun f => nomatch f), ?_⟩
  · intro h i
    fin_cases h <;> fin_cases i <;> norm_num [quasiOnlyEconomy, quasiOnlyAllocation]
  · intro i
    fin_cases i <;> norm_num [quasiOnlyEconomy, quasiOnlyAllocation, Fin.sum_univ_two]

/-- The boundary allocation is Pareto efficient: preserving the second consumer's first
good leaves no first good for the first consumer, who already has all the second good. -/
theorem quasiOnly_pareto : ParetoEfficient quasiOnlyEconomy quasiOnlyAllocation := by
  refine ⟨quasiOnly_feasible, fun y hy hd => ?_⟩
  obtain ⟨hym, z, hz, hc⟩ := hy
  obtain ⟨hw, h, hh⟩ := hd
  have hc0 := hc 0
  have hc1 := hc 1
  norm_num [quasiOnlyEconomy, Fin.sum_univ_two] at hc0 hc1
  have h10 : 1 ≤ y 1 0 := by simpa [quasiOnlyEconomy, quasiOnlyAllocation] using hw 1
  have h00 : y 0 0 = 0 := by linarith [hym 0 0]
  fin_cases h
  · simp [quasiOnlyEconomy, quasiOnlyAllocation, boundaryUtility, h00] at hh
    linarith [hym 1 1]
  · simp [quasiOnlyEconomy, quasiOnlyAllocation] at hh
    linarith [hym 0 0]

/-- Prices `(1,0)` support a genuine quasi-equilibrium at the boundary allocation. -/
theorem quasiOnly_quasi :
    QuasiEquilibrium quasiOnlyEconomy ![1, 0] quasiOnlyAllocation Empty.elim := by
  refine ⟨?_, quasiOnly_feasible.1, (fun f => nomatch f), (fun f => nomatch f), ?_, ?_, ?_⟩
  · intro h
    have hh := congrFun h 0
    norm_num at hh
  · intro h
    fin_cases h <;>
      norm_num [wealth, quasiOnlyEconomy, quasiOnlyAllocation, dotProduct, Fin.sum_univ_two]
  · intro h y hy hi
    fin_cases h
    · simpa [wealth, quasiOnlyEconomy, dotProduct, Fin.sum_univ_two] using hy 0
    · have hbetter : 1 < y 0 := by simpa [quasiOnlyEconomy, quasiOnlyAllocation] using hi
      simpa [wealth, quasiOnlyEconomy, dotProduct, Fin.sum_univ_two] using hbetter.le
  · intro i
    fin_cases i <;> norm_num [quasiOnlyEconomy, quasiOnlyAllocation, Fin.sum_univ_two]

/-- For every real price vector, a bundle better than `(0,1)` costs no more than `(0,1)`.
This is the obstruction that cannot be repaired by any redistribution of endowments. -/
theorem boundary_better_affordable (p : Fin 2 → ℝ) :
    ∃ y ∈ nonnegOrthant 2, p ⬝ᵥ y ≤ p ⬝ᵥ ![0, 1] ∧
      boundaryUtility ![0, 1] < boundaryUtility y := by
  by_cases hp : p 1 ≤ 0
  · refine ⟨![0, 2], (fun i => by fin_cases i <;> norm_num), ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_two]
      linarith
    · norm_num [boundaryUtility]
  · have hp1 : 0 < p 1 := lt_of_not_ge hp
    let t := min 1 (p 1 / (4 * (|p 0| + 1)))
    have ht0 : 0 < t := lt_min one_pos (div_pos hp1 (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htbound : t ≤ p 1 / (4 * (|p 0| + 1)) := min_le_right _ _
    have hprod : p 0 * t < p 1 / 2 := by
      calc p 0 * t ≤ |p 0| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
        _ ≤ |p 0| * (p 1 / (4 * (|p 0| + 1))) :=
          mul_le_mul_of_nonneg_left htbound (abs_nonneg _)
        _ < p 1 / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg (p 0)]
    refine ⟨![t ^ 2, 1 - t / 2], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change 0 ≤ t ^ 2; positivity
      · change 0 ≤ 1 - t / 2; linarith
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hm := mul_lt_mul_of_pos_right hprod ht0
      nlinarith
    · simp only [boundaryUtility, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_zero]
      rw [Real.sqrt_sq ht0.le]
      linarith

/-- **Problem 15.4:** no redistribution of endowments can make this efficient allocation
Walrasian; the conclusion even allows arbitrary new wealth and arbitrary real prices. -/
theorem problem_15_4_no_redistribution (E' : Economy (Fin 2) Empty 2)
    (hX : E'.consumption = quasiOnlyEconomy.consumption)
    (hu : E'.utility = quasiOnlyEconomy.utility) (p : Fin 2 → ℝ) (z : Empty → Fin 2 → ℝ) :
    ¬ WalrasianEquilibrium E' p quasiOnlyAllocation z := by
  intro he
  obtain ⟨y, hy, hcost, hbetter⟩ := boundary_better_affordable p
  have hmem : y ∈ E'.consumption 0 := by rw [hX]; exact hy
  have hb : p ⬝ᵥ y ≤ wealth E' p z 0 := hcost.trans (he.budget 0)
  have ho := he.consumer_optimal 0 y hmem hb
  rw [hu] at ho
  exact (not_lt_of_ge ho) hbetter

end Kreps.EfficiencyAndCore
