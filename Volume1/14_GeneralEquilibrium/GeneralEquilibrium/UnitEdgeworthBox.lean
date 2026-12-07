/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExchangeWelfare

/-!
# Unit Edgeworth boxes and global welfare certificates

Kreps I, Problem 14.1(a), p. 355. The economy has one aggregate unit of each good
and nonnegative consumption. Global supporting inequalities certify efficiency,
including boundary allocations, without assuming an interior tangency condition.
-/

namespace Kreps.GeneralEquilibrium

/-- A two-person exchange economy with equal half-unit endowments and prescribed utilities. -/
noncomputable def unitBoxEconomy (u : Fin 2 → (Fin 2 → ℝ) → ℝ) :
    Economy (Fin 2) Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := u
  endowment := fun _ _ => 1 / 2
  endowment_mem := fun _ _ => by norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The first consumer's bundle locates a no-waste allocation in the unit box. -/
def unitBoxAllocation (q : Fin 2 → ℝ) (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then q else fun i => 1 - q i

/-- Feasibility in this economy is exactly coordinate nonnegativity and the unit resource bound. -/
theorem unitBox_feasible_iff (u : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    SociallyFeasible (unitBoxEconomy u) x ↔
      (∀ h i, 0 ≤ x h i) ∧ ∀ i, x 0 i + x 1 i ≤ 1 := by
  constructor
  · rintro ⟨hm, z, hz, hc⟩
    refine ⟨hm, fun i => ?_⟩
    have hh := hc i
    norm_num [unitBoxEconomy, Fin.sum_univ_two] at hh
    exact hh
  · rintro ⟨hm, hc⟩
    refine ⟨hm, Empty.elim, (fun f => nomatch f), fun i => ?_⟩
    simpa [unitBoxEconomy, Fin.sum_univ_two] using hc i

/-- Every closed-box coordinate defines a feasible allocation without waste. -/
theorem unitBoxAllocation_feasible (u : Fin 2 → (Fin 2 → ℝ) → ℝ) {q : Fin 2 → ℝ}
    (hq : q ∈ Set.Icc 0 1) : SociallyFeasible (unitBoxEconomy u) (unitBoxAllocation q) := by
  apply (unitBox_feasible_iff u _).mpr
  constructor
  · intro h i
    fin_cases h
    · exact hq.1 i
    · exact sub_nonneg.mpr (hq.2 i)
  · intro i
    simp [unitBoxAllocation]

/-- A positive weighted global welfare maximum is Pareto efficient. -/
theorem unitBox_efficiency_of_welfare {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → Fin 2 → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : SociallyFeasible (unitBoxEconomy u) x)
    (hw : ∀ y, SociallyFeasible (unitBoxEconomy u) y →
      a * (u 0 (y 0) - u 0 (x 0)) + (u 1 (y 1) - u 1 (x 1)) ≤ 0) :
    ExchangeEfficient (unitBoxEconomy u) x := by
  refine ⟨hx, fun y hy hg h => ?_⟩
  have hw' := hw y hy
  have h0 : 0 ≤ u 0 (y 0) - u 0 (x 0) := sub_nonneg.mpr (hg 0)
  have h1 : 0 ≤ u 1 (y 1) - u 1 (x 1) := sub_nonneg.mpr (hg 1)
  have hm := mul_nonneg ha.le h0
  have hu0 : u 0 (y 0) ≤ u 0 (x 0) := by
    have hh : a * (u 0 (y 0) - u 0 (x 0)) ≤ 0 := by linarith
    apply sub_nonpos.mp
    by_contra hn
    exact not_lt_of_ge hh (mul_pos ha (lt_of_not_ge hn))
  have hu1 : u 1 (y 1) ≤ u 1 (x 1) := by linarith
  fin_cases h
  · exact hu0
  · exact hu1

/-- Two consumers with equal positive-weighted supporting gradients share a global
supporting price and therefore form an efficient no-waste allocation. -/
theorem unitBox_efficiency_of_common_support {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    {q p : Fin 2 → ℝ} {a : ℝ} (ha : 0 < a) (hq : q ∈ Set.Icc 0 1)
    (hp : ∀ i, 0 ≤ p i)
    (h0 : ∀ y, 0 ≤ y → a * (u 0 y - u 0 q) ≤ p ⬝ᵥ (y - q))
    (h1 : ∀ y, 0 ≤ y → u 1 y - u 1 (fun i => 1 - q i) ≤
      p ⬝ᵥ (y - (fun i => 1 - q i))) :
    ExchangeEfficient (unitBoxEconomy u) (unitBoxAllocation q) := by
  apply unitBox_efficiency_of_welfare ha (unitBoxAllocation_feasible u hq)
  intro y hy
  obtain ⟨hy, hc⟩ := (unitBox_feasible_iff u y).mp hy
  have hu0 := h0 (y 0) (hy 0)
  have hu1 := h1 (y 1) (hy 1)
  have hb : p ⬝ᵥ (y 0 - q) + p ⬝ᵥ (y 1 - (fun i => 1 - q i)) ≤ 0 := by
    have he : p ⬝ᵥ (y 0 - q) + p ⬝ᵥ (y 1 - (fun i => 1 - q i)) =
        ∑ i, p i * (y 0 i + y 1 i - 1) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, Pi.sub_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i)
      (sub_nonpos.mpr (hc i)))
  change a * (u 0 (y 0) - u 0 q) + (u 1 (y 1) - u 1 (fun i => 1 - q i)) ≤ 0
  linarith

/-- A pair of global supporting gradients certifies the southeast corner whenever
the first consumer's willingness to exchange good two for good one is at least the second's. -/
theorem unitBox_corner_of_support {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    {g0 g1 : Fin 2 → ℝ} (hg00 : 0 < g0 0) (hg10 : 0 < g1 0) (hg11 : 0 ≤ g1 1)
    (hr : g1 0 * g0 1 ≤ g1 1 * g0 0)
    (h0 : ∀ y, 0 ≤ y → u 0 y - u 0 ![1, 0] ≤ g0 0 * (y 0 - 1) + g0 1 * y 1)
    (h1 : ∀ y, 0 ≤ y → u 1 y - u 1 ![0, 1] ≤ g1 0 * y 0 + g1 1 * (y 1 - 1)) :
    ExchangeEfficient (unitBoxEconomy u) (unitBoxAllocation ![1, 0]) := by
  let a := g1 0 / g0 0
  have ha : 0 < a := div_pos hg10 hg00
  have ha0 : a * g0 0 = g1 0 := div_mul_cancel₀ _ hg00.ne'
  have ha1 : a * g0 1 ≤ g1 1 := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ hg00]
    exact hr
  apply unitBox_efficiency_of_common_support ha
    (by constructor <;> intro i <;> fin_cases i <;> norm_num)
    (p := g1) (by
      intro i
      fin_cases i
      · exact hg10.le
      · exact hg11)
  · intro y hy
    have hh := mul_le_mul_of_nonneg_left (h0 y hy) ha.le
    have hm := mul_le_mul_of_nonneg_right ha1 (hy 1)
    have he : a * (g0 0 * (y 0 - 1) + g0 1 * y 1) =
        g1 0 * (y 0 - 1) + (a * g0 1) * y 1 := by rw [← ha0]; ring
    rw [he] at hh
    norm_num [dotProduct, Fin.sum_univ_two]
    linarith
  · intro y hy
    have hh := h1 y hy
    have hv : (fun i : Fin 2 => 1 - (![1, 0] : Fin 2 → ℝ) i) = ![0, 1] := by
      funext i
      fin_cases i <;> norm_num
    rw [hv]
    convert hh using 1
    simp [dotProduct, Fin.sum_univ_two]

end Kreps.GeneralEquilibrium
