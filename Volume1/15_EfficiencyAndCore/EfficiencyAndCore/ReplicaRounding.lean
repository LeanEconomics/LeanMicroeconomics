/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.Replicas
import EfficiencyAndCore.SeparationSupport

/-!
# Integer approximation for replica coalitions

Two selected prerequisite proofs from MWG Chapter 18 `DebreuScarf.lean`, commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. Used for Kreps I, pp. 375–377.
Rounding applies to arbitrary finitely many trade occurrences, not only consumer types;
this distinction permits nonconvex preferences in Proposition 15.12.
-/

namespace Kreps.EfficiencyAndCore

open scoped BigOperators
variable {L : ℕ}

/-- Rounding: given weights `a ≥ 0` with `∑ aₕ = 1`, vectors `zₕ` and `n ≪ 0`, there are `N ≥ 1`
and integers `kₕ = ⌊N aₕ⌋ ≤ N`, at least one of them positive, `kₕ > 0` only if `aₕ > 0`, such that
`N (∑ₕ aₕ zₕ - n) - ∑ₕ kₕ zₕ ≫ 0`. -/
theorem exists_rounding {H : Type*} [Fintype H] (a : H → ℝ) (z : H → Fin L → ℝ)
    (ha0 : ∀ h, 0 ≤ a h) (ha1 : ∑ h, a h = 1) {n : Fin L → ℝ} (hn : ∀ l, n l < 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ k : H → ℕ, (∀ h, k h ≤ N) ∧ (∀ h, 0 < k h → 0 < a h) ∧
      (∃ h₀, 0 < k h₀) ∧ ∀ l, 0 < ((N : ℝ) • (∑ h, a h • z h - n) - ∑ h, (k h : ℝ) • z h) l := by
  classical
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, 0 < a h₀ := by
    by_contra hall
    push Not at hall
    have : ∑ h, a h ≤ 0 := Finset.sum_nonpos fun h _ => hall h
    linarith
  -- a scale making `-N n` dominate the rounding errors, with `N a_{h₀} ≥ 1`
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ l, ∑ h, |z h l| < (N₁ : ℝ) * -n l := by
    have hex : ∀ l, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∑ h, |z h l| < (m : ℝ) * -n l := by
      intro l
      obtain ⟨N, hN⟩ := exists_nat_gt ((∑ h, |z h l|) / -n l)
      refine ⟨N, fun m hm => ?_⟩
      have hm' : (∑ h, |z h l|) / -n l < m := lt_of_lt_of_le hN (by exact_mod_cast hm)
      rwa [div_lt_iff₀ (by linarith [hn l])] at hm'
    choose Nl hNl using hex
    exact ⟨Finset.univ.sup Nl, fun l => hNl l _ (Finset.le_sup (Finset.mem_univ l))⟩
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / a h₀)
  set N := max (max N₁ N₂) 1 with hN
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNN₁ : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hNN₂ : (N₂ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  have hale : ∀ h, a h ≤ 1 := fun h => by
    rw [← ha1]
    exact Finset.single_le_sum (fun h _ => ha0 h) (Finset.mem_univ h)
  refine ⟨N, hN1, fun h => ⌊(N : ℝ) * a h⌋₊, fun h => ?_, fun h hk => ?_, ⟨h₀, ?_⟩, fun l => ?_⟩
  · apply Nat.floor_le_of_le
    calc (N : ℝ) * a h ≤ N * 1 := mul_le_mul_of_nonneg_left (hale h) (Nat.cast_nonneg N)
      _ = N := mul_one _
  · rcases (ha0 h).lt_or_eq with hpos | hzero
    · exact hpos
    · have : a h = 0 := hzero.symm
      simp [this] at hk
  · apply Nat.floor_pos.mpr
    rw [div_lt_iff₀ hh₀] at hN₂
    nlinarith
  · have hterm : ∀ h, -|z h l| ≤ ((N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊) * z h l := by
      intro h
      have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (ha0 h))
      have h2 := Nat.lt_floor_add_one ((N : ℝ) * a h)
      have h3 : 0 ≤ (N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊ := by linarith
      have h4 : (N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊ ≤ 1 := by linarith
      have h5 := neg_abs_le (z h l)
      have h6 := le_abs_self (z h l)
      nlinarith [abs_nonneg (z h l)]
    have hsum : -∑ h, |z h l| ≤ ∑ h, ((N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊) * z h l := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun h _ => hterm h
    have heq : ((N : ℝ) • (∑ h, a h • z h - n) - ∑ h, (⌊(N : ℝ) * a h⌋₊ : ℝ) • z h) l =
        ∑ h, ((N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊) * z h l - N * n l := by
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
        Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
      ring
    rw [heq]
    have := hN₁ l
    have : (N₁ : ℝ) * -n l ≤ N * -n l := mul_le_mul_of_nonneg_right hNN₁ (by linarith [hn l])
    linarith

/-- In the `N`-replica, the coalition with the first `kₕ ≤ N` members of every type `h`: summing
a function of the type over it gives `∑ₕ kₕ fₕ`. -/
theorem sum_replica_filter {H : Type*} [Fintype H] {N : ℕ} (k : H → ℕ) (hk : ∀ h, k h ≤ N)
    (f : H → Fin L → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : H × Fin N => (i.2 : ℕ) < k i.1), f i.1 =
      ∑ h, (k h : ℝ) • f h := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right (hk h),
    Nat.cast_smul_eq_nsmul]

end Kreps.EfficiencyAndCore
