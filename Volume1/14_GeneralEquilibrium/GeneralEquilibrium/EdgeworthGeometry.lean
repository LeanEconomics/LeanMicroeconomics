/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExchangeWelfare
import GeneralEquilibrium.PriceProperties

/-!
# The general Edgeworth-box coordinates and joint budget line

Kreps I, §14.3, Figures 14.1--14.2, pp. 335--338. The box represents precisely
nonnegative divisions without waste. Reflection in the aggregate endowment gives
Bob's coordinates. The two endowment budget lines coincide under this reflection;
opposite excess demands follow from budget exhaustion at positive prices.
-/

namespace Kreps.GeneralEquilibrium

/-- A general two-person, two-good pure-exchange economy on the full orthant. -/
def edgeworthEconomy (e : Fin 2 → Fin 2 → ℝ) (he : ∀ h, 0 ≤ e h)
    (u : Fin 2 → (Fin 2 → ℝ) → ℝ) : Economy (Fin 2) Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := u
  endowment := e
  endowment_mem := he
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The aggregate endowment, locating Bob's origin in Alice's coordinates. -/
def edgeworthTotal (e : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ := e 0 + e 1

/-- Reflection gives the second consumer everything not assigned to the first. -/
def edgeworthAllocation (e : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![q, edgeworthTotal e - q]

/-- Reflection through the aggregate endowment is its own inverse. -/
theorem edgeworth_reflection_involutive (e : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    edgeworthTotal e - (edgeworthTotal e - q) = q := by abel

/-- Both initial endowments have the same location in the superimposed coordinate systems. -/
theorem edgeworth_endowment_location (e : Fin 2 → Fin 2 → ℝ) :
    edgeworthTotal e - e 1 = e 0 ∧ edgeworthAllocation e (e 0) = e := by
  constructor
  · simp [edgeworthTotal]
  · funext h
    fin_cases h <;> simp [edgeworthAllocation, edgeworthTotal]

/-- The reflected allocation is nonnegative exactly when its first bundle lies in the box. -/
theorem edgeworth_nonnegative_iff (e : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    (∀ h, 0 ≤ edgeworthAllocation e q h) ↔ q ∈ Set.Icc 0 (edgeworthTotal e) := by
  constructor
  · intro hh
    exact ⟨hh 0, sub_nonneg.mp (hh 1)⟩
  · rintro ⟨h0, h1⟩ h
    fin_cases h
    · exact h0
    · exact sub_nonneg.mpr h1

/-- Reflection allocates every unit of every good without waste. -/
theorem edgeworth_allocation_no_waste (e : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    edgeworthAllocation e q 0 + edgeworthAllocation e q 1 = edgeworthTotal e := by
  change q + (edgeworthTotal e - q) = _
  abel

/-- Every allocation without waste is represented by its first consumer's bundle. -/
theorem edgeworth_no_waste_iff (e : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    x 0 + x 1 = edgeworthTotal e ↔ x = edgeworthAllocation e (x 0) := by
  constructor
  · intro hh
    funext h
    fin_cases h
    · rfl
    · change x 1 = edgeworthTotal e - x 0
      rw [← hh]
      abel
  · intro hh
    calc
      x 0 + x 1 = edgeworthAllocation e (x 0) 0 + edgeworthAllocation e (x 0) 1 :=
        congrArg (fun y : Fin 2 → Fin 2 → ℝ => y 0 + y 1) hh
      _ = _ := edgeworth_allocation_no_waste e (x 0)

/-- General social feasibility permits disposal and therefore is larger than the box diagram. -/
theorem edgeworth_feasible_iff (e : Fin 2 → Fin 2 → ℝ) (he : ∀ h, 0 ≤ e h)
    (u : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    SociallyFeasible (edgeworthEconomy e he u) x ↔
      (∀ h, 0 ≤ x h) ∧ x 0 + x 1 ≤ edgeworthTotal e := by
  constructor
  · rintro ⟨hm, z, hz, hc⟩
    refine ⟨hm, fun i => ?_⟩
    simpa [edgeworthEconomy, edgeworthTotal, Fin.sum_univ_two] using hc i
  · rintro ⟨hm, hc⟩
    refine ⟨hm, Empty.elim, (fun f => nomatch f), fun i => ?_⟩
    simpa [edgeworthEconomy, edgeworthTotal, Fin.sum_univ_two] using hc i

/-- Every box point is a socially feasible allocation with exact resource exhaustion. -/
theorem edgeworth_box_feasible (e : Fin 2 → Fin 2 → ℝ) (he : ∀ h, 0 ≤ e h)
    (u : Fin 2 → (Fin 2 → ℝ) → ℝ) {q : Fin 2 → ℝ}
    (hq : q ∈ Set.Icc 0 (edgeworthTotal e)) :
    SociallyFeasible (edgeworthEconomy e he u) (edgeworthAllocation e q) :=
  (edgeworth_feasible_iff e he u _).mpr
    ⟨(edgeworth_nonnegative_iff e q).mpr hq, (edgeworth_allocation_no_waste e q).le⟩

/-- The first and reflected second endowment iso-cost lines coincide exactly. -/
theorem edgeworth_joint_budget_line (e : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ) :
    p ⬝ᵥ q = p ⬝ᵥ e 0 ↔ p ⬝ᵥ (edgeworthTotal e - q) = p ⬝ᵥ e 1 := by
  rw [dotProduct_sub, edgeworthTotal, dotProduct_add]
  constructor <;> intro hh <;> linarith

/-- In the common box coordinates, Bob's affordable half-plane faces the opposite direction. -/
theorem edgeworth_reflected_budget (e : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ) :
    p ⬝ᵥ (edgeworthTotal e - q) ≤ p ⬝ᵥ e 1 ↔ p ⬝ᵥ e 0 ≤ p ⬝ᵥ q := by
  rw [dotProduct_sub, edgeworthTotal, dotProduct_add]
  constructor <;> intro hh <;> linarith

/-- A no-waste division is affordable to both consumers exactly on the common budget line. -/
theorem edgeworth_both_budgets (e : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ) :
    (∀ h, p ⬝ᵥ edgeworthAllocation e q h ≤ p ⬝ᵥ e h) ↔ p ⬝ᵥ q = p ⬝ᵥ e 0 := by
  constructor
  · intro hh
    exact le_antisymm (hh 0) ((edgeworth_reflected_budget e p q).mp (hh 1))
  · intro hh h
    fin_cases h
    · exact hh.le
    · exact ((edgeworth_joint_budget_line e p q).mp hh).le

/-- The common budget line has slope minus the relative price when the second price is nonzero. -/
theorem edgeworth_budget_slope (e : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ)
    (hp1 : p 1 ≠ 0) :
    p ⬝ᵥ q = p ⬝ᵥ e 0 ↔ q 1 = e 0 1 - (p 0 / p 1) * (q 0 - e 0 0) := by
  simp only [dotProduct, Fin.sum_univ_two]
  constructor
  · intro hh
    field_simp [hp1]
    nlinarith [hh]
  · intro hh
    field_simp [hp1] at hh
    nlinarith [hh]

/-- Budget exhaustion makes excess demand for one good accompany excess supply of the other. -/
theorem edgeworth_opposite_excess (e : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ)
    (x : Fin 2 → Fin 2 → ℝ) (hp : ∀ i, 0 < p i)
    (hb : ∀ h, p ⬝ᵥ x h = p ⬝ᵥ e h) :
    edgeworthTotal e 0 < x 0 0 + x 1 0 ↔ x 0 1 + x 1 1 < edgeworthTotal e 1 := by
  have h0 := hb 0
  have h1 := hb 1
  simp only [dotProduct, Fin.sum_univ_two] at h0 h1
  change e 0 0 + e 1 0 < x 0 0 + x 1 0 ↔ x 0 1 + x 1 1 < e 0 1 + e 1 1
  constructor
  · intro hh
    have hm := mul_pos (hp 0) (sub_pos.mpr hh)
    by_contra hn
    have hm' := mul_nonneg (hp 1).le (sub_nonneg.mpr (le_of_not_gt hn))
    nlinarith
  · intro hh
    have hm := mul_pos (hp 1) (sub_pos.mpr hh)
    by_contra hn
    have hm' := mul_nonneg (hp 0).le (sub_nonneg.mpr (le_of_not_gt hn))
    nlinarith

/-- In Figure 14.2(c), horizontal separation of the two reflected demands is excess demand. -/
theorem edgeworth_demand_separation (e : Fin 2 → Fin 2 → ℝ)
    (x : Fin 2 → Fin 2 → ℝ) :
    edgeworthTotal e 0 < x 0 0 + x 1 0 ↔ x 0 0 > (edgeworthTotal e - x 1) 0 := by
  change _ ↔ edgeworthTotal e 0 - x 1 0 < x 0 0
  constructor <;> intro hh <;> linarith

end Kreps.GeneralEquilibrium
