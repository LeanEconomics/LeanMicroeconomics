/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.EdgeworthGeometry

/-!
# Efficiency, individual rationality and waste in the Edgeworth box

Kreps I, §14.3, pp. 336--338. If each good is strictly desirable to at least one
consumer, efficiency excludes waste. For monotone preferences the two-person core
is precisely the efficient, individually rational set. The diagram of no-waste
divisions still need not depict every Pareto improvement on the initial endowment.
-/

namespace Kreps.GeneralEquilibrium

/-- Giving discarded goods to one household changes the aggregate by exactly that amount. -/
theorem edgeworth_update_sum (x : Fin 2 → Fin 2 → ℝ) (h : Fin 2) (v : Fin 2 → ℝ) :
    Function.update x h (x h + v) 0 + Function.update x h (x h + v) 1 = x 0 + x 1 + v := by
  fin_cases h <;> simp [Function.update] <;> abel

/-- Desirability by either consumer suffices to rule out waste of each commodity at efficiency. -/
theorem edgeworth_efficient_no_waste {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeEfficient (edgeworthEconomy e he u) x)
    (hd : ∀ i, ∃ h, StrictlyDesirableGood (Set.Ici 0) (u h) i) :
    x 0 + x 1 = edgeworthTotal e := by
  classical
  have hf := (edgeworth_feasible_iff e he u x).mp hx.1
  funext i
  apply le_antisymm (hf.2 i)
  by_contra hn
  have ht : 0 < edgeworthTotal e i - (x 0 i + x 1 i) := sub_pos.mpr (lt_of_not_ge hn)
  let t := edgeworthTotal e i - (x 0 i + x 1 i)
  obtain ⟨h, hd⟩ := hd i
  obtain ⟨hm, hg⟩ := hd (x h) (hf.1 h) t ht
  let y := Function.update x h (x h + t • Pi.single i 1)
  have hy : SociallyFeasible (edgeworthEconomy e he u) y := by
    apply (edgeworth_feasible_iff e he u y).mpr
    constructor
    · intro j
      by_cases hj : j = h
      · subst j
        simpa [y] using hm
      · simpa [y, hj] using hf.1 j
    · rw [show y 0 + y 1 = x 0 + x 1 + t • Pi.single i 1 from edgeworth_update_sum x h _]
      intro j
      by_cases hj : j = i
      · subst j
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
      · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj] using hf.2 j
  have hw : ∀ j, (edgeworthEconomy e he u).utility j (x j) ≤
      (edgeworthEconomy e he u).utility j (y j) := by
    intro j
    by_cases hj : j = h
    · subst j
      simpa [edgeworthEconomy, y] using hg.le
    · simp [edgeworthEconomy, y, hj]
  have hh := hx.2 y hy hw h
  exact not_lt_of_ge hh (by simpa [edgeworthEconomy, y] using hg)

/-- Efficient allocations therefore appear in the box whenever each good is desirable. -/
theorem edgeworth_efficient_in_box {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeEfficient (edgeworthEconomy e he u) x)
    (hd : ∀ i, ∃ h, StrictlyDesirableGood (Set.Ici 0) (u h) i) :
    x = edgeworthAllocation e (x 0) ∧ x 0 ∈ Set.Icc 0 (edgeworthTotal e) := by
  have heq := (edgeworth_no_waste_iff e x).mp (edgeworth_efficient_no_waste hx hd)
  refine ⟨heq, (edgeworth_nonnegative_iff e (x 0)).mp ?_⟩
  rw [← heq]
  exact (edgeworth_feasible_iff e he u x).mp hx.1 |>.1

/-- A singleton can retain its endowment, so every core allocation is individually rational. -/
theorem edgeworth_core_individually_rational {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeCore (edgeworthEconomy e he u) x) (h : Fin 2) : u h (e h) ≤ u h (x h) := by
  by_contra hn
  have hg : u h (x h) < u h (e h) := lt_of_not_ge hn
  have hf : ExchangeCoalitionFeasible (edgeworthEconomy e he u) {h} e := by
    constructor
    · intro j hj
      exact he j
    · intro i
      rfl
  have hh := hx.2 {h} (Finset.singleton_nonempty h) e hf (fun j hj => by
    have hj' := Finset.mem_singleton.mp hj
    subst j
    exact hg.le) h (Finset.mem_singleton_self h)
  exact not_lt_of_ge hh hg

/-- With two consumers and monotone preferences, efficiency and individual rationality exhaust
all coalition constraints: the core is the individually rational part of the efficient set. -/
theorem edgeworth_core_iff {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} (hm : ∀ h, MonotoneOn (u h) (Set.Ici 0))
    (x : Fin 2 → Fin 2 → ℝ) :
    ExchangeCore (edgeworthEconomy e he u) x ↔
      ExchangeEfficient (edgeworthEconomy e he u) x ∧ ∀ h, u h (e h) ≤ u h (x h) := by
  constructor
  · intro hx
    exact ⟨exchangeCore_efficient hx, edgeworth_core_individually_rational hx⟩
  · rintro ⟨hx, hir⟩
    refine ⟨hx.1, fun S hS y hy hg h hh => ?_⟩
    have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
      exact (show ∀ T : Finset (Fin 2),
        T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = Finset.univ from by decide) S
    rcases hcases with rfl | rfl | rfl | rfl
    · exact False.elim (Finset.notMem_empty h hh)
    · have heq : h = 0 := Finset.mem_singleton.mp hh
      subst h
      have hbound : y 0 ≤ e 0 := by
        intro i
        simpa [edgeworthEconomy] using hy.2 i
      exact (hm 0 (hy.1 0 (by simp)) (he 0) hbound).trans (hir 0)
    · have heq : h = 1 := Finset.mem_singleton.mp hh
      subst h
      have hbound : y 1 ≤ e 1 := by
        intro i
        simpa [edgeworthEconomy] using hy.2 i
      exact (hm 1 (hy.1 1 (by simp)) (he 1) hbound).trans (hir 1)
    · apply hx.2 y _ (fun j => hg j (Finset.mem_univ j)) h
      exact ⟨fun j => hy.1 j (Finset.mem_univ j), Empty.elim, (fun f => nomatch f), by
        simpa using hy.2⟩

end Kreps.GeneralEquilibrium
