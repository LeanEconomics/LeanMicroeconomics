/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ExpectedUtility

/-!
# Exact expected-utility insatiability conditions

Kreps I, Problem 16.3, p. 433. For nondecreasing path utility and nonnegative
subjective probabilities, contingency-specific insatiability is equivalent to positive
probability of that information cell and date-specific insatiability of path utility.
With a nonempty finite state space, insatiability at every contingency is equivalent
to full support of probabilities and insatiability at every date of the common path utility.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {Ω K : Type*} [Fintype Ω] {T : ℕ}

open Classical in
/-- Testing a common path extracts a strictly improving date replacement weighted by cell mass. -/
theorem expected_common_improvement (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) {n : Contingency I}
    (hi : ContingencyInsatiable (expectedUtility I p U) n)
    (b : Fin (T + 1) → K → ℝ) (hb : NonnegativeBundle b) :
    ∃ v : K → ℝ, (∀ k, 0 ≤ v k) ∧
      0 < cellProbability I p n * (U (Function.update b n.1 v) - U b) := by
  classical
  obtain ⟨z, hz, hs, hu⟩ := hi (commonHistory I b) (fun m k => hb m.1 k)
  have he := eq_replaceContingency I hs
  refine ⟨z n, hz n, ?_⟩
  rw [← expectedUtility_common_replacement I p U b n (z n), ← he]
  exact sub_pos.mpr hu

/-- Insatiability at a contingency requires positive cell probability and date insatiability. -/
theorem expected_insatiability_necessary (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (U : (Fin (T + 1) → K → ℝ) → ℝ) {n : Contingency I}
    (hi : ContingencyInsatiable (expectedUtility I p U) n) :
    0 < cellProbability I p n ∧ ContingencyInsatiable U n.1 := by
  classical
  obtain ⟨v, _, hv⟩ := expected_common_improvement I p U hi 0 (fun _ _ => le_rfl)
  have hm : 0 < cellProbability I p n := by
    by_contra hn
    have hz : cellProbability I p n = 0 :=
      le_antisymm (le_of_not_gt hn) (cellProbability_nonnegative I hp n)
    rw [hz, zero_mul] at hv
    exact lt_irrefl _ hv
  refine ⟨hm, fun b hb => ?_⟩
  obtain ⟨v, hv, hbetter⟩ := expected_common_improvement I p U hi b hb
  refine ⟨Function.update b n.1 v, ?_, fun t ht => Function.update_of_ne ht v b, ?_⟩
  · intro t k
    by_cases ht : t = n.1
    · subst t
      simpa using hv k
    · simpa [Function.update_of_ne ht] using hb t k
  · exact sub_pos.mp ((mul_pos_iff_of_pos_left hm).mp hbetter)

/-- Positive cell probability and date-specific path insatiability suffice. Monotonicity
allows the improvement in a positive-probability state to weakly improve all other states. -/
theorem expected_insatiability_sufficient (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {U : (Fin (T + 1) → K → ℝ) → ℝ}
    (hm : MonotoneOn U {b | NonnegativeBundle b}) {n : Contingency I}
    (hn : 0 < cellProbability I p n) (hi : ContingencyInsatiable U n.1) :
    ContingencyInsatiable (expectedUtility I p U) n := by
  classical
  intro x hx
  obtain ⟨ω, hc, hpω⟩ := positive_state_in_cell I hp hn
  obtain ⟨b, hb, hs, hu⟩ := hi (statePath I x ω) (fun t k => hx _ k)
  let v : K → ℝ := fun k => max (x n k) (b n.1 k)
  let z := replaceContingency I x n v
  have hxz : x ≤ z := by
    intro m k
    by_cases hmn : m = n
    · subst m
      change x n k ≤ Function.update x n v n k
      simpa only [Function.update_self] using le_max_left (x n k) (b n.1 k)
    · simp [z, replaceContingency, hmn]
  have hz : NonnegativeBundle z := fun m k => (hx m k).trans (hxz m k)
  have hzpath : statePath I z ω = Function.update (statePath I x ω) n.1 v := by
    simpa only [z, hc, ite_true] using statePath_replaceContingency I x n v ω
  have hble : b ≤ statePath I z ω := by
    rw [hzpath]
    intro t k
    by_cases ht : t = n.1
    · subst t
      simpa only [Function.update_self] using le_max_right (x n k) (b n.1 k)
    · rw [Function.update_of_ne ht, hs t ht]
  have hstrict : U (statePath I x ω) < U (statePath I z ω) :=
    hu.trans_le (hm hb (fun t k => hz _ k) hble)
  refine ⟨z, hz, fun m hmn => by simp [z, replaceContingency, hmn], ?_⟩
  apply Finset.sum_lt_sum
  · intro ν _
    exact mul_le_mul_of_nonneg_left
      (hm (fun t k => hx _ k) (fun t k => hz _ k) (fun t k => hxz _ k)) (hp ν)
  · exact ⟨ω, Finset.mem_univ ω, mul_lt_mul_of_pos_left hstrict hpω⟩

/-- The exact one-contingency expected-utility criterion. Probability normalization is
unnecessary for this stronger statement, which in particular covers the source's beliefs. -/
theorem expected_insatiability_iff (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {U : (Fin (T + 1) → K → ℝ) → ℝ}
    (hm : MonotoneOn U {b | NonnegativeBundle b}) (n : Contingency I) :
    ContingencyInsatiable (expectedUtility I p U) n ↔
      0 < cellProbability I p n ∧ ContingencyInsatiable U n.1 :=
  ⟨expected_insatiability_necessary I hp U,
    fun h => expected_insatiability_sufficient I hp hm h.1 h.2⟩

omit [Fintype Ω] in
/-- Every date-tagged information cell contains a state. -/
theorem state_in_cell (I : InformationStructure Ω T) (n : Contingency I) :
    ∃ ω, InCell I n ω := by
  rcases n with ⟨t, c⟩
  induction c using Quotient.inductionOn with
  | h ω => exact ⟨ω, rfl⟩

/-- Full support gives positive probability to every information cell. -/
theorem cellProbability_positive_of_fullSupport (I : InformationStructure Ω T)
    {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (n : Contingency I) : 0 < cellProbability I p n := by
  classical
  obtain ⟨ω, hc⟩ := state_in_cell I n
  have hle : (if InCell I n ω then p ω else 0) ≤ cellProbability I p n := by
    unfold cellProbability
    apply Finset.single_le_sum (s := Finset.univ)
      (f := fun ν => if InCell I n ν then p ν else 0) (a := ω)
    · intro ν _
      split_ifs
      · exact (hp ν).le
      · exact le_rfl
    · exact Finset.mem_univ ω
  simp only [hc, ite_true] at hle
  exact (hp ω).trans_le hle

/-- Terminal information reveals the state, so its cell probability is its state probability. -/
theorem terminal_cellProbability (I : InformationStructure Ω T) (p : Ω → ℝ) (ω : Ω) :
    cellProbability I p (stateContingency I ω (Fin.last T)) = p ω := by
  classical
  have hc : ∀ ν, InCell I (stateContingency I ω (Fin.last T)) ν ↔ ν = ω := by
    intro ν
    constructor
    · intro he
      change (⟨Fin.last T, Quotient.mk _ ν⟩ : Contingency I) =
        ⟨Fin.last T, Quotient.mk _ ω⟩ at he
      have hq : Quotient.mk (I.information (Fin.last T)) ν = Quotient.mk _ ω :=
        eq_of_heq (Sigma.mk.inj he).2
      exact (I.terminal ν ω).mp (Quotient.exact hq)
    · rintro rfl
      rfl
  simp [cellProbability, hc]

/-- **Problem 16.3:** for nondecreasing path utility, insatiability at every contingency
holds exactly when subjective probabilities have full support and path utility is
globally insatiable separately at every date. -/
theorem problem_16_3 [Nonempty Ω] (I : InformationStructure Ω T) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {U : (Fin (T + 1) → K → ℝ) → ℝ}
    (hm : MonotoneOn U {b | NonnegativeBundle b}) :
    (∀ n, ContingencyInsatiable (expectedUtility I p U) n) ↔
      (∀ ω, 0 < p ω) ∧ ∀ t, ContingencyInsatiable U t := by
  constructor
  · intro hi
    refine ⟨fun ω => ?_, fun t => ?_⟩
    · have h := (expected_insatiability_iff I hp hm _).mp
        (hi (stateContingency I ω (Fin.last T)))
      simpa only [terminal_cellProbability] using h.1
    · obtain ⟨ω⟩ := ‹Nonempty Ω›
      exact ((expected_insatiability_iff I hp hm _).mp (hi (stateContingency I ω t))).2
  · rintro ⟨hpos, hu⟩ n
    exact (expected_insatiability_iff I hp hm n).mpr
      ⟨cellProbability_positive_of_fullSupport I hpos n, hu n.1⟩

end Kreps.TimeAndUncertainty
