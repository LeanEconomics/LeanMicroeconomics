/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.EdgeworthTangency

/-!
# Equilibrium and supporting slopes in the Edgeworth box

Kreps I, §14.3, Figure 14.2(d), pp. 337--338. Local insatiability rules out a
cheaper weakly preferred bundle, proving efficiency of equilibrium allocations.
At a regular interior optimum the budget slope equals the indifference slope.
No assertion of sufficiency for arbitrary stationary points is made.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A weakly preferred bundle costs at least endowment wealth under local insatiability. -/
theorem edgeworth_weak_preferred_cost {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) {h : Fin 2}
    (hu : LocallyInsatiableOn (Set.Ici 0) (u h)) {y : Fin 2 → ℝ}
    (hy : 0 ≤ y) (hg : u h (x h) ≤ u h y) : p ⬝ᵥ e h ≤ p ⬝ᵥ y := by
  by_contra hn
  have ho : IsOpen {v : Fin 2 → ℝ | p ⬝ᵥ v < p ⬝ᵥ e h} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho y (lt_of_not_ge hn)
  obtain ⟨v, hv, hd, hbetter⟩ := hu y hy ε hε
  have hcost : p ⬝ᵥ v < p ⬝ᵥ e h := hb hd
  have hvb : p ⬝ᵥ v ≤ wealth (edgeworthEconomy e he u) p z h := by
    simpa [wealth, edgeworthEconomy] using hcost.le
  exact not_lt_of_ge (hw.consumer_optimal h v hv hvb) (hg.trans_lt hbetter)

/-- Figure 14.2(d): equilibrium is efficient with locally insatiable consumers and
nonnegative prices; this conclusion does not require convex preferences. -/
theorem edgeworth_equilibrium_efficient {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (Set.Ici 0) (u h)) :
    ExchangeEfficient (edgeworthEconomy e he u) x := by
  refine ⟨hw.sociallyFeasible, fun y hy hg h => ?_⟩
  have hf := (edgeworth_feasible_iff e he u y).mp hy
  have hc0 := edgeworth_weak_preferred_cost hw (hu 0) (hf.1 0) (hg 0)
  have hc1 := edgeworth_weak_preferred_cost hw (hu 1) (hf.1 1) (hg 1)
  have htotal : p ⬝ᵥ y 0 + p ⬝ᵥ y 1 ≤ p ⬝ᵥ e 0 + p ⬝ᵥ e 1 := by
    rw [← dotProduct_add, ← dotProduct_add]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf.2 i) (hp i)
  apply hw.consumer_optimal h (y h) (hf.1 h)
  simp only [wealth, edgeworthEconomy, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases h
  · change p ⬝ᵥ y 0 ≤ p ⬝ᵥ e 0
    linarith
  · change p ⬝ᵥ y 1 ≤ p ⬝ᵥ e 1
    linarith

/-- Each consumer can retain her endowment, so equilibrium lies in the individually rational set. -/
theorem edgeworth_equilibrium_individually_rational {e : Fin 2 → Fin 2 → ℝ}
    {he : ∀ h, 0 ≤ e h} {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) (h : Fin 2) :
    u h (e h) ≤ u h (x h) :=
  hw.consumer_optimal h (e h) (he h) (by simp [wealth, edgeworthEconomy])

/-- Under monotonicity and local insatiability, the equilibrium belongs to the depicted core arc. -/
theorem edgeworth_equilibrium_core {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (Set.Ici 0) (u h))
    (hm : ∀ h, MonotoneOn (u h) (Set.Ici 0)) : ExchangeCore (edgeworthEconomy e he u) x :=
  (edgeworth_core_iff hm x).mpr
    ⟨edgeworth_equilibrium_efficient hw hp hu, edgeworth_equilibrium_individually_rational hw⟩

/-- Exhausting wealth puts the equilibrium box point on the common endowment budget line. -/
theorem edgeworth_equilibrium_joint_line {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z)
    (hu : LocallyInsatiableOn (Set.Ici 0) (u 0)) : p ⬝ᵥ x 0 = p ⬝ᵥ e 0 := by
  simpa [wealth, edgeworthEconomy] using proposition_14_4b hw hu

/-- At an interior consumer optimum, a budget-neutral direction cannot have positive derivative. -/
theorem interior_optimum_direction_nonpositive {u : (Fin 2 → ℝ) → ℝ}
    {p x d : Fin 2 → ℝ} {w : ℝ} {g : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivAt u g x) (hx : ∀ i, 0 < x i) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → u y ≤ u x) (hd : p ⬝ᵥ d = 0) : g d ≤ 0 := by
  by_contra hn
  have hg := positive_directional_improvement hu (lt_of_not_ge hn)
  have hf : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ x + t • d :=
    (interior_trade_feasible hx d).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hgain, hfeas⟩ := (hg.and hf).exists
  have hbudget : p ⬝ᵥ (x + t • d) ≤ w := by
    simpa [dotProduct_add, dotProduct_smul, hd] using hb
  exact not_lt_of_ge (ho _ hfeas hbudget) hgain

/-- The derivative vanishes in a budget-neutral direction because both trade signs are feasible. -/
theorem interior_optimum_budget_derivative {u : (Fin 2 → ℝ) → ℝ}
    {p x d : Fin 2 → ℝ} {w : ℝ} {g : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivAt u g x) (hx : ∀ i, 0 < x i) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → u y ≤ u x) (hd : p ⬝ᵥ d = 0) : g d = 0 := by
  have hpos := interior_optimum_direction_nonpositive hu hx hb ho hd
  have hneg := interior_optimum_direction_nonpositive hu hx hb ho
    (d := -d) (by simp [hd])
  rw [map_neg] at hneg
  linarith

/-- At a regular interior optimum, the marginal rate of substitution equals the price ratio. -/
theorem interior_optimum_price_slope {u : (Fin 2 → ℝ) → ℝ}
    {p x : Fin 2 → ℝ} {w : ℝ} {g : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivAt u g x) (hx : ∀ i, 0 < x i) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → u y ≤ u x)
    (hp1 : p 1 ≠ 0) (hg1 : g ![0, 1] ≠ 0) :
    g ![1, 0] / g ![0, 1] = p 0 / p 1 := by
  have hh := interior_optimum_budget_derivative hu hx hb ho
    (d := ![p 1, -p 0]) (by simp [dotProduct, Fin.sum_univ_two]; ring)
  rw [two_coordinate_functional] at hh
  apply (div_eq_div_iff hg1 hp1).mpr
  nlinarith [hh]

/-- Figure 14.2(d)'s price line is tangent to each regular interior consumer indifference curve. -/
theorem edgeworth_equilibrium_price_tangency {e : Fin 2 → Fin 2 → ℝ}
    {he : ∀ h, 0 ≤ e h} {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) {h : Fin 2}
    {g : (Fin 2 → ℝ) →L[ℝ] ℝ} (hu : HasFDerivAt (u h) g (x h))
    (hx : ∀ i, 0 < x h i) (hp1 : p 1 ≠ 0) (hg1 : g ![0, 1] ≠ 0) :
    g ![1, 0] / g ![0, 1] = p 0 / p 1 :=
  interior_optimum_price_slope hu hx (hw.budget h) (hw.consumer_optimal h) hp1 hg1

end Kreps.GeneralEquilibrium
