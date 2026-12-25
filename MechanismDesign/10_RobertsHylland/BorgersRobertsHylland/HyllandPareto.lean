/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandConsequences

/-!
# The unanimity conditions and ex post Pareto efficiency

Börgers, p. 195: positive and negative unanimity are implied by, but weaker than, ex post Pareto
efficiency. The second part uses the random dictatorship with equal weights and a candidate that
both agents rank second, close to their best candidates.
-/

namespace Borgers.RobertsHylland

variable {I C : Type*}

/-- No other lottery gives every agent at least the same and some agent more expected utility. -/
def IsParetoLottery [Fintype C] (u : I → StrictUtility C) (p : CandidateLottery C) : Prop :=
  ¬ ∃ q : CandidateLottery C, (∀ i, lotteryUtility (u i).1 p.1 ≤ lotteryUtility (u i).1 q.1) ∧
    ∃ i, lotteryUtility (u i).1 p.1 < lotteryUtility (u i).1 q.1

/-- Ex post Pareto efficiency implies positive and negative unanimity (Börgers, p. 195). -/
theorem claim_10_11_pareto_unanimity [Fintype C] [Nontrivial C] [Nonempty I]
    {φ : DecisionScheme I C} (h : ∀ u, IsParetoLottery u (φ u)) :
    HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ := by
  classical
  have i₀ : I := Classical.arbitrary I
  refine ⟨fun u x hx => ?_, fun u x hx => ?_⟩ <;> obtain ⟨y, hy⟩ := exists_ne x
  · have hle : ∀ i, lotteryUtility (u i).1 (φ u).1 ≤
        lotteryUtility (u i).1 (pointLottery x).1 := by
      intro i
      have := lotteryUtility_le (u := (u i).1) (φ u) (b := x) fun z _ => hx i z
      rw [pointLottery_utility]
      linarith
    have h1 : lotteryUtility (u i₀).1 (pointLottery x).1 ≤ lotteryUtility (u i₀).1 (φ u).1 :=
      not_lt.1 fun hlt => h u ⟨pointLottery x, hle, i₀, hlt⟩
    rw [pointLottery_utility] at h1
    rw [pairLottery_unique (u i₀).2 hy.symm (hx i₀) (α := 1)
      (by linarith [lottery_nonneg (φ u) y]) (by linarith), pairLottery_left hy.symm]
  · by_contra hne
    have hpos : 0 < (φ u).1 x := lt_of_le_of_ne (lottery_nonneg _ x) (Ne.symm hne)
    let q : CandidateLottery C := ⟨fun z => (φ u).1 z +
      ((φ u).1 x * (if z = y then 1 else 0) - (φ u).1 x * (if z = x then 1 else 0)), fun z => by
        have h1 := lottery_nonneg (φ u) z
        rcases eq_or_ne z x with rfl | hz
        · simp [hy.symm]
        · simp only [hz, ↓reduceIte, mul_zero, sub_zero]
          split_ifs <;> linarith, by
        simp [Finset.sum_add_distrib, lottery_sum]⟩
    have hq : ∀ i, lotteryUtility (u i).1 q.1 = lotteryUtility (u i).1 (φ u).1 +
        (φ u).1 x * ((u i).1 y - (u i).1 x) := by
      intro i
      simp only [q, lotteryUtility, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    have hlt : ∀ i, 0 < (φ u).1 x * ((u i).1 y - (u i).1 x) := fun i =>
      mul_pos hpos (sub_pos.2 (lt_of_le_of_ne (hx i y) fun e => hy ((u i).2 e).symm))
    exact h u ⟨q, fun i => by linarith [hq i, hlt i], i₀, by linarith [hq i₀, hlt i₀]⟩

/-- The unanimity conditions are weaker than ex post Pareto efficiency (Börgers, p. 195): the
random dictatorship with equal weights satisfies both, and is not Pareto efficient when both agents
rank candidate 2 second and nearly as high as their different best candidates. -/
theorem claim_10_11_pareto_stronger : ∃ φ : DecisionScheme (Fin 2) (Fin 3),
    HyllandDSIC φ ∧ HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ ∧
      ∃ u, ¬ IsParetoLottery u (φ u) := by
  have hr := randomDictatorship_isRandomDictatorship (C := Fin 3) (p := fun _ : Fin 2 => 1 / 2)
    (fun _ => by norm_num) (by norm_num)
  obtain ⟨p, -, -, hp⟩ := randomDictatorship_two_iff.1 hr
  have h1 : Function.Injective (![10, 0, 9] : Fin 3 → ℝ) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first | rfl | norm_num at h
  have h2 : Function.Injective (![0, 10, 9] : Fin 3 → ℝ) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first | rfl | norm_num at h
  have hb1 : IsBestCandidate (![10, 0, 9] : Fin 3 → ℝ) 0 := by
    intro y
    fin_cases y <;> norm_num
  have hb2 : IsBestCandidate (![0, 10, 9] : Fin 3 → ℝ) 1 := by
    intro y
    fin_cases y <;> norm_num
  have hval : ∀ v : Fin 3 → ℝ, lotteryUtility v (randomDictatorship (C := Fin 3)
      (fun _ : Fin 2 => 1 / 2) (fun _ => by norm_num) (by norm_num)
      ![⟨_, h1⟩, ⟨_, h2⟩]).1 = 1 / 2 * v 0 + 1 / 2 * v 1 := by
    intro v
    have h3 := dictatorshipProb_utility (fun _ : Fin 2 => (1 / 2 : ℝ))
      (![⟨_, h1⟩, ⟨_, h2⟩] : Fin 2 → StrictUtility (Fin 3)) (t := ![0, 1]) (fun i => by
        fin_cases i
        · exact hb1
        · exact hb2) v
    rw [Fin.sum_univ_two] at h3
    exact h3
  refine ⟨_, hylland_converse_dsic hr, hylland_converse_positive hr,
    hylland_converse_negative hr, ![⟨_, h1⟩, ⟨_, h2⟩], fun hP => hP ⟨pointLottery 2, ?_, 0, ?_⟩⟩
  · intro i
    rw [hval, pointLottery_utility]
    fin_cases i <;> norm_num
  · rw [hval, pointLottery_utility]
    norm_num

end Borgers.RobertsHylland
