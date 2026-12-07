/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProductionProperties

/-!
# Additive production

Kreps, Problem 9.5, p. 230. Neither additivity nor increasing returns implies
the other. Profit is nonpositive or infinite; shutdown strengthens this to zero or infinity.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand

/-- Problem 9.5: feasible plans can be operated together by adding their netputs. -/
def AdditiveTechnology {k : ℕ} (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ w ∈ Z, z + w ∈ Z

/-- Additivity permits every positive integer number of copies of a feasible plan. -/
theorem additive_nat_succ_smul {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hZ : AdditiveTechnology Z) {z : Fin k → ℝ} (hz : z ∈ Z) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) • z ∈ Z := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have h := hZ _ ih z hz
    simpa only [Nat.cast_add, Nat.cast_one, add_smul, one_smul] using h

/-- A profitable feasible plan can be replicated to yield infinite profit. -/
theorem additive_positive_profit_top {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hZ : AdditiveTechnology Z) {z p : Fin k → ℝ} (hz : z ∈ Z) (hp : 0 < p ⬝ᵥ z) :
    profitFn Z p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (p ⬝ᵥ z))
  refine ⟨p ⬝ᵥ (((n + 1 : ℕ) : ℝ) • z),
    ⟨_, additive_nat_succ_smul hZ hz n, rfl⟩, ?_⟩
  rw [dotProduct_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h := (div_lt_iff₀ hp).mp hn
  nlinarith

/-- Additive technology has nonpositive profit or infinite profit, without assuming shutdown. -/
theorem problem_9_5b {k : ℕ} {Z : Set (Fin k → ℝ)} (hZ : AdditiveTechnology Z)
    (p : Fin k → ℝ) : profitFn Z p ≤ 0 ∨ profitFn Z p = ⊤ := by
  by_cases h : ∀ z ∈ Z, p ⬝ᵥ z ≤ 0
  · left
    exact profitFn_le fun z hz => by exact_mod_cast h z hz
  · push Not at h
    obtain ⟨z, hz, hp⟩ := h
    exact Or.inr (additive_positive_profit_top hZ hz hp)

/-- With shutdown feasible, additive technology has zero or infinite profit. -/
theorem additive_shutdown_profit {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hZ : AdditiveTechnology Z) (h0 : (0 : Fin k → ℝ) ∈ Z) (p : Fin k → ℝ) :
    profitFn Z p = 0 ∨ profitFn Z p = ⊤ := by
  rcases problem_9_5b hZ p with h | h
  · left
    exact le_antisymm h (by simpa using le_profitFn (p := p) h0)
  · exact Or.inr h

/-- Integer nonnegative outputs, an additive technology with indivisible scale. -/
def IntegerOutputTechnology : Set (Fin 1 → ℝ) := {z | ∃ n : ℕ, z 0 = n}

/-- Integer outputs are additive. -/
theorem integerOutput_additive : AdditiveTechnology IntegerOutputTechnology := by
  rintro z ⟨n, hn⟩ w ⟨m, hm⟩
  exact ⟨n + m, by simp only [Pi.add_apply, hn, hm, Nat.cast_add]⟩

/-- Problem 9.5(a): additivity does not imply increasing returns. -/
theorem integerOutput_not_increasingReturns : ¬IncreasingReturns IntegerOutputTechnology := by
  intro h
  have hz : (fun _ : Fin 1 => (1 : ℝ)) ∈ IntegerOutputTechnology := ⟨1, by norm_num⟩
  obtain ⟨n, hn⟩ := h _ hz (3 / 2) (by norm_num)
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hn
  have ha : (1 : ℝ) < n := by linarith
  have hb : (n : ℝ) < 2 := by linarith
  have ha' : 1 < n := by exact_mod_cast ha
  have hb' : n < 2 := by exact_mod_cast hb
  omega

/-- The two coordinate axes, admitting scaling but not joint operation across axes. -/
def AxesTechnology : Set (Fin 2 → ℝ) := {z | z 0 = 0 ∨ z 1 = 0}

/-- The union of the axes has increasing returns. -/
theorem axes_increasingReturns : IncreasingReturns AxesTechnology := by
  intro z hz a _
  rcases hz with h | h
  · left; simp only [Pi.smul_apply, smul_eq_mul, h, mul_zero]
  · right; simp only [Pi.smul_apply, smul_eq_mul, h, mul_zero]

/-- Problem 9.5(a): increasing returns does not imply additivity. -/
theorem axes_not_additive : ¬AdditiveTechnology AxesTechnology := by
  intro h
  have hz : (![1, 0] : Fin 2 → ℝ) ∈ AxesTechnology := Or.inr (by simp)
  have hw : (![0, 1] : Fin 2 → ℝ) ∈ AxesTechnology := Or.inl (by simp)
  have hc := h _ hz _ hw
  norm_num [AxesTechnology] at hc

/-- Strictly negative finite profit is possible without shutdown, even with additivity. -/
theorem additive_strictly_negative_profit :
    AdditiveTechnology (Set.Iic (fun _ : Fin 1 => (-1 : ℝ))) ∧
      profitFn (Set.Iic (fun _ : Fin 1 => (-1 : ℝ))) (fun _ => 1) = -1 := by
  constructor
  · intro z hz w hw i
    have hz' := hz i
    have hw' := hw i
    change z i + w i ≤ -1
    linarith
  · have hs : (fun _ : Fin 1 => (-1 : ℝ)) ∈
        supply (Set.Iic (fun _ : Fin 1 => (-1 : ℝ))) (fun _ => 1) := by
      refine ⟨fun _ => le_rfl, ?_⟩
      intro z hz
      simpa only [dotProduct, Fin.sum_univ_one, one_mul] using hz 0
    simpa only [dotProduct, Fin.sum_univ_one, one_mul, EReal.coe_neg,
      EReal.coe_one] using profitFn_eq_of_mem_supply hs

end Kreps.CompetitiveFirms
