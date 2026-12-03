/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.DynamicEconomy

/-!
# Viability and the one-consumer supporting economy

Kreps I, Definition 16.7(c) and Proposition 16.8(b), pp. 406–407.
The witness has one consumer, one good at each contingency, endowment one,
spot price one, and strictly positive linear utility. No equilibrium is assumed.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*} [Fintype N] [Fintype S]

/-- Local insatiability on the nonnegative contingent-consumption domain. -/
def BundleLNS {K : Type*} [Fintype K] (u : (N → K → ℝ) → ℝ) : Prop :=
  ∀ x, NonnegativeBundle x → ∀ ε > 0, ∃ z, NonnegativeBundle z ∧
    dist z x < ε ∧ u x < u z

/-- The strict-radius convention is equivalent to the book's weak-radius convention. -/
theorem bundleLNS_iff_le {K : Type*} [Fintype K] (u : (N → K → ℝ) → ℝ) :
    BundleLNS u ↔ ∀ x, NonnegativeBundle x → ∀ ε > 0, ∃ z, NonnegativeBundle z ∧
      dist z x ≤ ε ∧ u x < u z := by
  constructor
  · intro h x hx ε hε
    obtain ⟨z, hz, hd, hu⟩ := h x hx ε hε
    exact ⟨z, hz, hd.le, hu⟩
  · intro h x hx ε hε
    obtain ⟨z, hz, hd, hu⟩ := h x hx (ε / 2) (half_pos hε)
    exact ⟨z, hz, hd.trans_lt (by linarith), hu⟩

/-- Assumption 16.1' (p.399), retained throughout financial-securities §16.4. -/
def RegularConsumers {H K : Type*} [Fintype K]
    (u : H → (N → K → ℝ) → ℝ) : Prop :=
  (∀ h, ContinuousOn (u h) {x | NonnegativeBundle x} ∧
    MonotoneOn (u h) {x | NonnegativeBundle x} ∧ BundleLNS (u h)) ∧
  ∀ n, ∃ h, ContingencyInsatiable (u h) n

/-- Definition 16.7(c): the securities occur in some full pure-exchange equilibrium. -/
def Viable (A : Securities N S) : Prop :=
  ∃ (H K : ℕ), 0 < H ∧ 0 < K ∧
    ∃ (u : Fin H → (N → Fin K → ℝ) → ℝ) (e : Fin H → N → Fin K → ℝ)
      (r : N → Fin K → ℝ) (x : Fin H → N → Fin K → ℝ) (y : Fin H → N → S → ℝ),
      (∀ h, NonnegativeBundle (e h)) ∧ RegularConsumers u ∧ EPPPE A u e r x y

/-- The linear utility of the supporting one-good economy. -/
def pricingUtility (π : N → ℝ) (x : N → Fin 1 → ℝ) : ℝ :=
  ∑ n, π n * x n 0

/-- The supporting utility is continuous on the whole coordinate space. -/
theorem pricingUtility_continuous (π : N → ℝ) : Continuous (pricingUtility π) := by
  unfold pricingUtility
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul ((continuous_apply 0).comp (continuous_apply n))

/-- Positive linear utility is nondecreasing. -/
theorem pricingUtility_monotone {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    Monotone (pricingUtility π) := by
  intro x z hxz
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hxz n 0) (hπ n).le

/-- Adding the same small amount in every contingency strictly improves utility. -/
theorem pricingUtility_lns [Nonempty N] {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    BundleLNS (pricingUtility π) := by
  intro x hx ε hε
  let z : N → Fin 1 → ℝ := fun n k => x n k + ε / 2
  refine ⟨z, fun n k => add_nonneg (hx n k) (by linarith), ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro n
    apply (dist_pi_lt_iff hε).mpr
    intro k
    simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · unfold pricingUtility
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty
    · intro n _
      exact mul_lt_mul_of_pos_left (by dsimp [z]; linarith) (hπ n)

/-- The supporting consumer is globally insatiable separately in each contingency. -/
theorem pricingUtility_contingency {π : N → ℝ} (hπ : ∀ n, 0 < π n) (n : N) :
    ContingencyInsatiable (pricingUtility π) n := by
  classical
  intro x hx
  let z : N → Fin 1 → ℝ := fun m k => x m k + if m = n then 1 else 0
  refine ⟨z, fun m k => ?_, fun m hm => ?_, ?_⟩
  · dsimp [z]
    split_ifs <;> linarith [hx m k]
  · funext k
    simp [z, hm]
  · have he : pricingUtility π z = pricingUtility π x + π n := by
      simp [pricingUtility, z, mul_add, Finset.sum_add_distrib]
    rw [he]
    linarith [hπ n]

/-- **Proposition 16.8(b), supporting economy:** positive state prices construct an
actual equilibrium satisfying all the consumer assumptions in the book. -/
theorem viable_of_pricing [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) : Viable A := by
  refine ⟨1, 1, by decide, by decide, (fun _ => pricingUtility π), (fun _ _ _ => 1),
    (fun _ _ => 1), (fun _ _ _ => 1), (fun _ => 0), ?_, ?_, ?_⟩
  · intro _ _ _
    norm_num
  · refine ⟨fun _ => ⟨(pricingUtility_continuous π).continuousOn,
        (pricingUtility_monotone hπ.1).monotoneOn _, pricingUtility_lns hπ.1⟩,
      fun n => ⟨0, pricingUtility_contingency hπ.1 n⟩⟩
  · refine ⟨fun _ _ => by norm_num, fun _ => ?_, fun _ z v hv => ?_,
      fun _ _ => le_rfl, fun _ _ => by simp⟩
    · refine ⟨legitimate_zero A, fun _ _ => by norm_num, fun n => ?_⟩
      have hz := congrFun (transferLinear A).map_zero n
      change transfer A 0 n = 0 at hz
      rw [hz, add_zero]
    · have hval : π ⬝ᵥ transfer A v = 0 :=
        hπ.2 _ ((mem_transferSpace A _).mpr ⟨v, hv.1, rfl⟩)
      have hb : ∀ n, z n 0 ≤ 1 + transfer A v n := by
        intro n
        simpa [dotProduct, Fin.sum_univ_one] using hv.2.2 n
      calc
        pricingUtility π z ≤ ∑ n, π n * (1 + transfer A v n) :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hb n) (hπ.1 n).le
        _ = pricingUtility π (fun _ _ => 1) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, pricingUtility]
          change (∑ n, π n) + π ⬝ᵥ transfer A v = ∑ n, π n
          rw [hval, add_zero]

/-- Viability rules out arbitrage through the full equilibrium definition. -/
theorem noArbitrage_of_viable {A : Securities N S} (h : Viable A) :
    NoArbitrage (transferSpace A) := by
  obtain ⟨H, K, _, _, u, e, r, x, y, _, hu, he⟩ := h
  exact epppe_noArbitrage he hu.2

/-- **Proposition 16.8(b):** viability, no arbitrage and strictly positive state prices
are equivalent, for an arbitrary finite collection of contingencies and securities. -/
theorem proposition_16_8b [Nonempty N] (A : Securities N S) :
    (Viable A ↔ NoArbitrage (transferSpace A)) ∧
      (NoArbitrage (transferSpace A) ↔ (PricingVectors (transferSpace A)).Nonempty) := by
  refine ⟨⟨noArbitrage_of_viable, fun h => ?_⟩, proposition_16_8b_noArbitrage _⟩
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ h
  exact viable_of_pricing hπ

end Kreps.TimeAndUncertainty
