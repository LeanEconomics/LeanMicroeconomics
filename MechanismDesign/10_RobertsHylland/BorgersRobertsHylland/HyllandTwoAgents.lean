/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandPairWeights

/-!
# Hylland's theorem for two agents

Börgers, Proposition 10.12 (p. 196), for two agents, any finite set of at least three candidates
and a rule `ψ u v` (`hylland_two_agents`): there is a weight `α` such that the lottery is
`pairLottery a b α` whenever agent 1 ranks `a` and agent 2 ranks `b` first.

By `HyllandPairWeights` each agent can secure the expected utility of this lottery. To see that
agent 1 cannot get more, let `c` be the second best candidate of agent 2, and move `c` just
above `a` in the utility function of agent 1. Then agent 2 can secure a lottery in which `b` has
probability at least `1 - α`, so agent 1 gets at most `pairLottery c b α`, which is worth the same
to agent 1 up to the small change (`pair_upper_bound`). The probability of `b` follows by lowering
the value of `b`.
-/

namespace Borgers.RobertsHylland

variable {C : Type*} [Fintype C]
  {ψ : StrictUtility C → StrictUtility C → CandidateLottery C}

/-- With best candidates `a ≠ b`, agent 1 gets at most the expected utility of the lottery with
the common weight `α`. -/
theorem pair_upper_bound (hψ : IsHyllandPair ψ) {α : ℝ}
    (h : ∀ a b, a ≠ b → IsPairCorner ψ a b α) {a b : C} (hab : a ≠ b) {u v : StrictUtility C}
    (hu : IsBestCandidate u.1 a) (hv : IsBestCandidate v.1 b) :
    lotteryUtility u.1 (ψ u v).1 ≤ α * u.1 a + (1 - α) * u.1 b := by
  classical
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image (Finset.univ.erase b) v.1
    ⟨a, Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩⟩
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hvc : v.1 c < v.1 b := lt_of_le_of_ne (hv c) fun e => hcb (v.2 e)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hinj : Function.Injective (Function.update u.1 c (u.1 a + ε)) :=
    update_injective_of_ne u.2 fun y _ => (lt_of_le_of_lt (hu y) (by linarith)).ne
  have hval : ∀ y, Function.update u.1 c (u.1 a + ε) y ≤ u.1 a + ε := by
    intro y
    rcases eq_or_ne y c with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy]
      linarith [hu y]
  have hbest : IsBestCandidate (Function.update u.1 c (u.1 a + ε)) c := by
    intro y
    rw [Function.update_self]
    exact hval y
  set P' := ψ ⟨_, hinj⟩ v with hP'
  have h1 := (h c b hcb).2.2.2 ⟨_, hinj⟩ v hbest
  rw [← hP'] at h1
  have h2 := lotteryUtility_le P' (b := b) fun x hx =>
    hcmax x (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)
  have h3 : 1 - α ≤ P'.1 b := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h4 := lotteryUtility_le P' (b := b) fun x _ => hval x
  rw [Function.update_of_ne hcb.symm] at h4
  have h5 := hψ.1 ⟨_, hinj⟩ v u
  rw [← hP'] at h5
  have h6 : lotteryUtility u.1 (ψ u v).1 ≤
      lotteryUtility (Function.update u.1 c (u.1 a + ε)) (ψ u v).1 := by
    refine lotteryUtility_mono _ fun x => ?_
    rcases eq_or_ne x c with rfl | hx
    · rw [Function.update_self]
      linarith [hu x]
    · rw [Function.update_of_ne hx]
  have h7 := hu b
  have h8 : α ≤ 1 := (h a b hab).2.1
  dsimp only at h5
  nlinarith

/-- **Hylland's theorem for two agents** (Börgers, Proposition 10.12, p. 196), any finite set of
at least three candidates. There is one weight `α` such that the chosen lottery gives probability
`α` to the best candidate of agent 1 and `1 - α` to the best candidate of agent 2. -/
theorem hylland_two_agents [DecidableEq C] (hψ : IsHyllandPair ψ) (hC : 3 ≤ Fintype.card C) :
    ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ ∀ (u v : StrictUtility C) (a b : C), IsBestCandidate u.1 a →
      IsBestCandidate v.1 b → (ψ u v).1 = pairLottery a b α := by
  obtain ⟨α, h0, h1, h⟩ := exists_common_corner hψ hC
  refine ⟨α, h0, h1, fun u v a b hu hv => ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · have h2 := hψ.2.2 u v a hu hv
    funext x
    rcases eq_or_ne x a with rfl | hx
    · rw [h2]
      simp [pairLottery]
    · rw [lottery_eq_zero_of_eq_one h2 hx, pairLottery_other hx hx]
  refine pairLottery_unique u.2 hab hu ?_ ((h a b hab).2.2.1 u v hv)
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, m < u.1 x := by
    have : Nonempty C := ⟨a⟩
    obtain ⟨z, -, hz⟩ := Finset.exists_min_image Finset.univ u.1 Finset.univ_nonempty
    exact ⟨u.1 z - 1, fun x => by linarith [hz x (Finset.mem_univ x)]⟩
  have hinj : Function.Injective (Function.update u.1 b m) :=
    update_injective_of_ne u.2 fun y _ => (hm y).ne'
  have hbest : IsBestCandidate (Function.update u.1 b m) a := by
    intro y
    rw [Function.update_of_ne hab]
    rcases eq_or_ne y b with rfl | hy
    · rw [Function.update_self]
      exact (hm a).le
    · rw [Function.update_of_ne hy]
      exact hu y
  have h2 := hψ.1 ⟨_, hinj⟩ v u
  have h3 := pair_upper_bound hψ h hab (u := ⟨_, hinj⟩) hbest hv
  have h4 := (h a b hab).2.2.1 u v hv
  have h5 : lotteryUtility (Function.update u.1 b m) (ψ u v).1 =
      lotteryUtility u.1 (ψ u v).1 - (u.1 b - m) * (ψ u v).1 b := by
    have h6 : ∀ x, Function.update u.1 b m x = u.1 x - (u.1 b - m) * (if x = b then 1 else 0) := by
      intro x
      rcases eq_or_ne x b with rfl | hx
      · simp
      · simp [hx]
    generalize u.1 b - m = k at h6 ⊢
    unfold lotteryUtility
    simp only [h6, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only at h2 h3
  rw [Function.update_self, Function.update_of_ne hab] at h3
  have h7 := hm b
  have h8 : (u.1 b - m) * (1 - α) ≤ (u.1 b - m) * (ψ u v).1 b := by linarith
  exact le_of_mul_le_mul_left h8 (sub_pos.2 h7)

end Borgers.RobertsHylland
