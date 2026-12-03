/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
Attributed whole-file copy of Volume1/14_GeneralEquilibrium/GeneralEquilibrium/Basic.lean
at repository commit `e95204fd561029e4aaabf3cdb3360ef1af226b77`.

# Economies and Walrasian equilibrium

Kreps I, Definitions 14.2–14.3 and Proposition 14.4, pp. 329–334.
Prices are unrestricted real vectors. Market clearing and social feasibility permit disposal.
Consumption spaces are arbitrary sets; the orthant assumption is explicit where needed.
-/

namespace Kreps.TimeAndUncertainty.GeneralEquilibrium

open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- The primitives of a finite private-ownership economy, pp. 329–330. -/
structure Economy (H F : Type*) [Fintype H] [Fintype F] (k : ℕ) where
  /-- Consumption spaces. -/
  consumption : H → Set (Fin k → ℝ)
  /-- Utility functions, restricted to the consumption spaces. -/
  utility : H → (Fin k → ℝ) → ℝ
  /-- Consumers' commodity endowments. -/
  endowment : H → Fin k → ℝ
  /-- Each consumer owns a bundle in her consumption space. -/
  endowment_mem : ∀ h, endowment h ∈ consumption h
  /-- Firms' production possibility sets. -/
  production : F → Set (Fin k → ℝ)
  /-- A firm has some available production plan. -/
  production_nonempty : ∀ f, (production f).Nonempty
  /-- Consumer ownership shares of firms. -/
  share : H → F → ℝ
  /-- Shares are nonnegative. -/
  share_nonneg : ∀ h f, 0 ≤ share h f
  /-- Consumers jointly own each entire firm. -/
  share_sum : ∀ f, ∑ h, share h f = 1

/-- Endogenous wealth from endowment and distributed profits, p. 331. -/
noncomputable def wealth (E : Economy H F k) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) : ℝ :=
  p ⬝ᵥ E.endowment h + ∑ f, E.share h f * (p ⬝ᵥ z f)

variable (E : Economy H F k) (p : Fin k → ℝ)
  (x : H → Fin k → ℝ) (z : F → Fin k → ℝ)

/-- Definition 14.2: consumer optimality, firm optimality, and market clearing with disposal. -/
structure WalrasianEquilibrium : Prop where
  /-- Consumption feasibility. -/
  consumption_mem : ∀ h, x h ∈ E.consumption h
  /-- Endogenous budget constraints. -/
  budget : ∀ h, p ⬝ᵥ x h ≤ wealth E p z h
  /-- Consumers maximize utility subject to their budgets. -/
  consumer_optimal : ∀ h y, y ∈ E.consumption h →
    p ⬝ᵥ y ≤ wealth E p z h → E.utility h y ≤ E.utility h (x h)
  /-- Production feasibility. -/
  production_mem : ∀ f, z f ∈ E.production f
  /-- Firms maximize profit at the same prices. -/
  firm_optimal : ∀ f y, y ∈ E.production f → p ⬝ᵥ y ≤ p ⬝ᵥ z f
  /-- Free disposal of aggregate excess supply. -/
  clearing : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

/-- Definition 14.3: an allocation is socially feasible if some production plans support it. -/
def SociallyFeasible (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  (∀ h, x h ∈ E.consumption h) ∧ ∃ z : F → Fin k → ℝ,
    (∀ f, z f ∈ E.production f) ∧
      ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

/-- Every equilibrium allocation is socially feasible. -/
theorem WalrasianEquilibrium.sociallyFeasible {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) : SociallyFeasible E x :=
  ⟨he.consumption_mem, z, he.production_mem, he.clearing⟩

/-- Endogenous wealth scales linearly with prices. -/
theorem wealth_scale (E : Economy H F k) (a : ℝ) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) : wealth E (a • p) z h = a * wealth E p z h := by
  simp only [wealth, smul_dotProduct, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- Proposition 14.4(a): multiplying equilibrium prices by a positive scalar preserves it. -/
theorem proposition_14_4a {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {a : ℝ} (ha : 0 < a) :
    WalrasianEquilibrium E (a • p) x z := by
  refine ⟨he.consumption_mem, ?_, ?_, he.production_mem, ?_, he.clearing⟩
  · intro h
    simpa only [smul_dotProduct, smul_eq_mul, wealth_scale] using
      mul_le_mul_of_nonneg_left (he.budget h) ha.le
  · intro h y hy hb
    apply he.consumer_optimal h y hy
    simpa only [smul_dotProduct, smul_eq_mul, wealth_scale, mul_le_mul_iff_right₀ ha] using hb
  · intro f y hy
    simpa only [smul_dotProduct, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (he.firm_optimal f y hy) ha.le

/-- Local insatiability on a consumption space, with the ambient metric. -/
def LocallyInsatiableOn (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ ε > 0, ∃ y ∈ X, dist y x < ε ∧ u x < u y

/-- Global insatiability on a consumption space. -/
def GloballyInsatiableOn (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∃ y ∈ X, u x < u y

/-- Local insatiability implies global insatiability. -/
theorem LocallyInsatiableOn.globally {X : Set (Fin k → ℝ)} {u}
    (hu : LocallyInsatiableOn X u) : GloballyInsatiableOn X u := by
  intro x hx
  obtain ⟨y, hy, _, hbetter⟩ := hu x hx 1 zero_lt_one
  exact ⟨y, hy, hbetter⟩

/-- Proposition 14.4(b): a locally insatiable consumer exhausts endogenous wealth.
The neighborhood argument of Proposition 3.1(d) works for arbitrary real prices. -/
theorem proposition_14_4b {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    p ⬝ᵥ x h = wealth E p z h := by
  apply le_antisymm (he.budget h)
  by_contra hn
  have hslack : p ⬝ᵥ x h < wealth E p z h := lt_of_not_ge hn
  have hc : Continuous (fun y : Fin k → ℝ => p ⬝ᵥ y) := by fun_prop
  have hopen : IsOpen {y : Fin k → ℝ | p ⬝ᵥ y < wealth E p z h} :=
    isOpen_lt hc continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen (x h) hslack
  obtain ⟨y, hy, hd, hu'⟩ := hu (x h) (he.consumption_mem h) ε hε
  exact (not_lt_of_ge (he.consumer_optimal h y hy (hb hd).le)) hu'

/-- Proposition 14.4(c): global insatiability excludes the zero price vector. -/
theorem proposition_14_4c {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : GloballyInsatiableOn (E.consumption h) (E.utility h)) : p ≠ 0 := by
  intro hp
  obtain ⟨y, hy, hbetter⟩ := hu (x h) (he.consumption_mem h)
  have hb : p ⬝ᵥ y ≤ wealth E p z h := by simp [hp, wealth]
  exact (not_lt_of_ge (he.consumer_optimal h y hy hb)) hbetter

/-- Profit maximizers earn nonnegative profits when doing nothing is feasible. -/
theorem equilibrium_profit_nonneg {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} (h0 : 0 ∈ E.production f) :
    0 ≤ p ⬝ᵥ z f := by simpa using he.firm_optimal f 0 h0

/-- Nonnegative profits make a consumer's initial endowment affordable, p. 331. -/
theorem endowment_affordable {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (h0 : ∀ f, 0 ∈ E.production f) (h : H) :
    p ⬝ᵥ E.endowment h ≤ wealth E p z h := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun f _ =>
    mul_nonneg (E.share_nonneg h f) (equilibrium_profit_nonneg he (h0 f)))

/-- Aggregate wealth is aggregate endowment value plus aggregate profit. -/
theorem aggregate_wealth (E : Economy H F k) (p : Fin k → ℝ) (z : F → Fin k → ℝ) :
    ∑ h, wealth E p z h = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  simp only [wealth, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_mul, E.share_sum, one_mul]

/-- Proposition 14.4(e), aggregate Walras' law. -/
theorem proposition_14_4e_walras {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    (∑ h, p ⬝ᵥ x h) = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  calc (∑ h, p ⬝ᵥ x h) = ∑ h, wealth E p z h :=
      Finset.sum_congr rfl fun h _ => proposition_14_4b he (hu h)
    _ = _ := aggregate_wealth E p z

end Kreps.TimeAndUncertainty.GeneralEquilibrium
