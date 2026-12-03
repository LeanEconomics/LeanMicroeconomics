/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.Welfare

/-!
# Lindahl equilibrium with consumption externalities

Kreps I, Section 15.5 and Proposition 15.13, pp. 380–383.
Each consumer chooses the entire activity plan. The printed budget evaluates firm profits
and transfer receipts at that candidate plan. Summing these budgets cancels all transfers.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- A full activity plan records everyone's consumption and every firm's production. -/
abbrev ActivityPlan (H F : Type*) (k : ℕ) := (H → Fin k → ℝ) × (F → Fin k → ℝ)

/-- Individual consumption and technological feasibility, before aggregate market clearing. -/
def AdmissiblePlan (E : Economy H F k) : Set (ActivityPlan H F k) :=
  {v | (∀ h, v.1 h ∈ E.consumption h) ∧ ∀ f, v.2 f ∈ E.production f}

/-- A socially feasible activity plan additionally respects the aggregate resource inequality. -/
def FeasiblePlan (E : Economy H F k) (v : ActivityPlan H F k) : Prop :=
  v ∈ AdmissiblePlan E ∧
    ∀ i, ∑ h, v.1 h i ≤ (∑ h, E.endowment h i) + ∑ f, v.2 f i

/-- A firm's profit net of its transfer payments to consumers, p. 381. -/
noncomputable def lindahlProfit (p : Fin k → ℝ) (q : F → H → Fin k → ℝ)
    (f : F) (z : Fin k → ℝ) : ℝ := p ⬝ᵥ z - ∑ h, q f h ⬝ᵥ z

/-- Consumer `h`'s printed Lindahl budget, moved to the left-hand side. Nonpositive
balance means affordability. Self-transfers are excluded as in the book. -/
noncomputable def lindahlBalance (E : Economy H F k) (p : Fin k → ℝ)
    (q : F → H → Fin k → ℝ) (r : H → H → Fin k → ℝ)
    (h : H) (v : ActivityPlan H F k) : ℝ := by
  classical
  exact p ⬝ᵥ v.1 h + (∑ j, if j = h then 0 else r h j ⬝ᵥ v.1 h) -
    p ⬝ᵥ E.endowment h - (∑ f, E.share h f * lindahlProfit p q f (v.2 f)) -
      (∑ f, q f h ⬝ᵥ v.2 f) - ∑ j, if j = h then 0 else r j h ⬝ᵥ v.1 j

variable (E : Economy H F k) (u : H → ActivityPlan H F k → ℝ) (p : Fin k → ℝ)
  (q : F → H → Fin k → ℝ) (r : H → H → Fin k → ℝ) (v : ActivityPlan H F k)

/-- Lindahl equilibrium: consumers agree on their optimal full activity plan, firms maximize
net profits, and physical markets clear with disposal, p. 382. -/
structure LindahlEquilibrium : Prop where
  /-- Agreed consumption and production plans are admissible and jointly feasible. -/
  feasible : FeasiblePlan E v
  /-- Each consumer can afford the agreed full activity plan. -/
  budget : ∀ h, lindahlBalance E p q r h v ≤ 0
  /-- Each consumer chooses the full vector, rather than only her own consumption. -/
  optimal : ∀ h w, w ∈ AdmissiblePlan E → lindahlBalance E p q r h w ≤ 0 → u h w ≤ u h v
  /-- Each firm maximizes its profit net of transfers. -/
  firm_optimal : ∀ f z, z ∈ E.production f →
    lindahlProfit p q f z ≤ lindahlProfit p q f (v.2 f)

variable {E u p q r v}

/-- Local insatiability of utilities on the full individually admissible activity space. -/
def PlanLocallyInsatiable (E : Economy H F k) (u : ActivityPlan H F k → ℝ) : Prop :=
  ∀ v ∈ AdmissiblePlan E, ∀ ε > 0, ∃ w ∈ AdmissiblePlan E, dist w v < ε ∧ u v < u w

/-- All transfer-budget balances are continuous affine functions of the full activity plan. -/
theorem continuous_lindahlBalance (E : Economy H F k) (p q r) (h : H) :
    Continuous (lindahlBalance E p q r h) := by
  classical
  have hout : Continuous (fun v : ActivityPlan H F k =>
      ∑ j, if j = h then (0 : ℝ) else r h j ⬝ᵥ v.1 h) := by
    apply continuous_finsetSum
    intro j _
    by_cases hj : j = h <;> simp only [hj, ite_true, ite_false] <;> fun_prop
  have hin : Continuous (fun v : ActivityPlan H F k =>
      ∑ j, if j = h then (0 : ℝ) else r j h ⬝ᵥ v.1 j) := by
    apply continuous_finsetSum
    intro j _
    by_cases hj : j = h <;> simp only [hj, ite_true, ite_false] <;> fun_prop
  unfold lindahlBalance lindahlProfit
  fun_prop

/-- Bilateral consumer transfers cancel on summation, even with arbitrary signed prices. -/
theorem lindahl_consumer_transfers_cancel [DecidableEq H] (r : H → H → Fin k → ℝ) (x : H → Fin k
    → ℝ) :
    (∑ h, ∑ j, if j = h then 0 else r h j ⬝ᵥ x h) =
      ∑ h, ∑ j, if j = h then 0 else r j h ⬝ᵥ x j := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : h = j
  · simp [hj]
  · simp [hj, Ne.symm hj]

/-- The aggregate Lindahl budget reduces exactly to the physical resource-value deficit. -/
theorem sum_lindahlBalance (E : Economy H F k) (p q r) (v : ActivityPlan H F k) :
    (∑ h, lindahlBalance E p q r h v) =
      (∑ h, p ⬝ᵥ v.1 h) - (∑ h, p ⬝ᵥ E.endowment h) - ∑ f, p ⬝ᵥ v.2 f := by
  classical
  have hshare : (∑ h, ∑ f, E.share h f * lindahlProfit p q f (v.2 f)) =
      ∑ f, lindahlProfit p q f (v.2 f) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul, E.share_sum, one_mul]
  simp only [lindahlBalance, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hshare, lindahl_consumer_transfers_cancel]
  simp only [lindahlProfit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun h f => q f h ⬝ᵥ v.2 f)]
  ring

/-- A plan weakly preferred by a locally insatiable consumer has nonnegative budget balance. -/
theorem lindahl_weakly_preferred_balance {E : Economy H F k} {u p q r v}
    (he : LindahlEquilibrium E u p q r v) {h : H}
    (hu : PlanLocallyInsatiable E (u h)) {w : ActivityPlan H F k}
    (hw : w ∈ AdmissiblePlan E) (hworse : u h v ≤ u h w) :
    0 ≤ lindahlBalance E p q r h w := by
  by_contra hn
  have ho : IsOpen {a | lindahlBalance E p q r h a < 0} :=
    isOpen_lt (continuous_lindahlBalance E p q r h) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho w (lt_of_not_ge hn)
  obtain ⟨a, ha, hd, hi⟩ := hu w hw ε hε
  exact (not_lt_of_ge (he.optimal h a ha (hb hd).le)) (hworse.trans_lt hi)

/-- A strictly preferred full activity plan is strictly unaffordable. -/
theorem lindahl_strictly_preferred_balance {E : Economy H F k} {u p q r v}
    (he : LindahlEquilibrium E u p q r v) {h : H} {w : ActivityPlan H F k}
    (hw : w ∈ AdmissiblePlan E) (hi : u h v < u h w) :
    0 < lindahlBalance E p q r h w := by
  by_contra hn
  exact (not_lt_of_ge (he.optimal h w hw (le_of_not_gt hn))) hi

/-- **Proposition 15.13:** nonnegative-price Lindahl equilibrium is Pareto efficient among
all socially feasible activity plans, even when utility depends on everyone else's activities. -/
theorem proposition_15_13 {E : Economy H F k} {u p q r v}
    (he : LindahlEquilibrium E u p q r v) (hp : 0 ≤ p)
    (hu : ∀ h, PlanLocallyInsatiable E (u h)) :
    FeasiblePlan E v ∧ ∀ w, FeasiblePlan E w →
      ¬ ((∀ h, u h v ≤ u h w) ∧ ∃ h, u h v < u h w) := by
  refine ⟨he.feasible, fun w hw hd => ?_⟩
  obtain ⟨hworse, h, hbetter⟩ := hd
  have hsum : 0 < ∑ h, lindahlBalance E p q r h w := by
    exact Finset.sum_pos' (fun h _ => lindahl_weakly_preferred_balance he (hu h) hw.1
      (hworse h)) ⟨h, Finset.mem_univ h, lindahl_strictly_preferred_balance he hw.1 hbetter⟩
  rw [sum_lindahlBalance] at hsum
  have hphysical : (∑ h, w.1 h) ≤ (∑ h, E.endowment h) + ∑ f, w.2 f := by
    intro i
    simpa using hw.2 i
  have hvalue := dot_mono hp hphysical
  simp only [dotProduct_add, dotProduct_sum] at hvalue
  linarith

end Kreps.EfficiencyAndCore
