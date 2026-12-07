/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.StatewiseSharing

/-!
# Transfers and zero welfare weights

Kreps I, pp. 188–189 and Problem 8.8(a–b). A transfer from a zero-weight household
to a positive-weight household strictly improves the weighted objective. This proves
nonexistence in the unrestricted problem and zero shares for zero-weight households
in the problem with nonnegative consumption.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S]

/-- Move `t` units from household `j` to household `i` in one state. -/
noncomputable def SharingTransfer (v : H → ℝ) (i j : H) (t : ℝ) : H → ℝ :=
  by classical exact Function.update (Function.update v i (v i + t)) j (v j - t)

omit [Fintype S] in
/-- A transfer conserves the total amount available in the state. -/
theorem sharingTransfer_sum (v : H → ℝ) {i j : H} (hij : i ≠ j) (t : ℝ) :
    (∑ h, SharingTransfer v i j t h) = ∑ h, v h := by
  classical
  unfold SharingTransfer
  rw [state_sum_update (fun (_ : H) (z : ℝ) => z), state_sum_update (fun (_ : H) (z : ℝ) => z)]
  simp only [Function.update_of_ne hij.symm]
  ring

omit [Fintype S] in
/-- The two coordinate changes give the exact change in a weighted objective. -/
theorem sharingTransfer_welfare (U : H → ℝ → ℝ) (c : H → ℝ)
    (v : H → ℝ) {i j : H} (hij : i ≠ j) (t : ℝ) :
    (∑ h, c h * U h (SharingTransfer v i j t h)) = (∑ h, c h * U h (v h)) +
      c i * (U i (v i + t) - U i (v i)) + c j * (U j (v j - t) - U j (v j)) := by
  classical
  unfold SharingTransfer
  rw [state_sum_update (fun h z => c h * U h z),
    state_sum_update (fun h z => c h * U h z)]
  rw [Function.update_of_ne hij.symm]
  ring

omit [Fintype H] [Fintype S] in
/-- A nonnegative transfer no larger than the donor's holding preserves nonnegative shares. -/
theorem sharingTransfer_nonnegative {v : H → ℝ} (hv : ∀ h, 0 ≤ v h)
    {i j : H} {t : ℝ} (ht : 0 ≤ t) (htj : t ≤ v j) :
    ∀ h, 0 ≤ SharingTransfer v i j t h := by
  classical
  intro h
  by_cases hhj : h = j
  · subst hhj
    simpa [SharingTransfer] using sub_nonneg.mpr htj
  · by_cases hhi : h = i
    · subst hhi
      simpa [SharingTransfer, hhj] using add_nonneg (hv h) ht
    · simpa [SharingTransfer, hhj, hhi] using hv h

omit [Fintype S] in
/-- A positive coefficient receives resources from a zero coefficient at a strict welfare gain. -/
theorem zero_weight_transfer_improves (U : H → ℝ → ℝ) {c : H → ℝ}
    {i j : H} (hi : 0 < c i) (hj : c j = 0) (hU : StrictMono (U i))
    (v : H → ℝ) {t : ℝ} (ht : 0 < t) :
    (∑ h, c h * U h (v h)) < ∑ h, c h * U h (SharingTransfer v i j t h) := by
  have hij : i ≠ j := by intro he; subst he; simp [hj] at hi
  rw [sharingTransfer_welfare U c v hij t, hj, zero_mul, add_zero]
  exact lt_add_of_pos_right _ (mul_pos hi (sub_pos.mpr (hU (lt_add_of_pos_right _ ht))))

omit [Fintype H] [Fintype S] in
/-- Nonnegative nonzero welfare weights have at least one strictly positive component. -/
theorem nonzero_weights_positive {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0) :
    ∃ i, 0 < a i := by
  by_contra hn
  push Not at hn
  apply hne
  funext i
  exact le_antisymm (hn i) (ha i)

/-- **Problem 8.8(a)**, zero weights preclude unrestricted optimal sharing. -/
theorem problem_8_8a [Nonempty S] (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s)
    {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0) {j : H} (hj : a j = 0)
    {x : SyndicateAllocation H S} (hx : ∀ s, x s ∈ StateFeasible (w s) False) :
    ¬∀ y : SyndicateAllocation H S, (∀ s, y s ∈ StateFeasible (w s) False) →
      SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x := by
  classical
  intro hm
  obtain ⟨i, hi⟩ := nonzero_weights_positive ha hne
  have hij : i ≠ j := by intro he; subst he; simp [hj] at hi
  let s := Classical.arbitrary S
  have hs := (proposition_8_12 w U π a False hx).mp hm s (SharingTransfer (x s) i j 1)
    ⟨by rw [sharingTransfer_sum (x s) hij 1]; exact (hx s).1, False.elim⟩
  exact (not_lt_of_ge hs) (zero_weight_transfer_improves U
    (mul_pos hi (hπ i s)) (by simp [hj]) (hU i) (x s) zero_lt_one)

/-- At a nonnegative optimum, each zero-weight household receives zero in every state. -/
theorem zero_weight_zero_consumption (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s)
    {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0) {j : H} (hj : a j = 0)
    {x : SyndicateAllocation H S} (hx : ∀ s, x s ∈ StateFeasible (w s) True)
    (hm : ∀ y : SyndicateAllocation H S, (∀ s, y s ∈ StateFeasible (w s) True) →
      SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x) (s : S) : x s j = 0 := by
  classical
  obtain ⟨i, hi⟩ := nonzero_weights_positive ha hne
  have hij : i ≠ j := by intro he; subst he; simp [hj] at hi
  have hxj : 0 ≤ x s j := (hx s).2 trivial j
  by_contra hn
  have hjpos : 0 < x s j := lt_of_le_of_ne hxj (Ne.symm hn)
  have hs := (proposition_8_12 w U π a True hx).mp hm s
    (SharingTransfer (x s) i j (x s j))
    ⟨by rw [sharingTransfer_sum (x s) hij (x s j)]; exact (hx s).1,
      fun _ => sharingTransfer_nonnegative ((hx s).2 trivial) hxj le_rfl⟩
  exact (not_lt_of_ge hs) (zero_weight_transfer_improves U
    (mul_pos hi (hπ i s)) (by simp [hj]) (hU i) (x s) hjpos)

/-- **Problem 8.8(b)**, nonnegative optimal shares are efficient even with zero welfare weights. -/
theorem problem_8_8b (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s)
    {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0)
    {x : SyndicateAllocation H S} (hx : ∀ s, x s ∈ StateFeasible (w s) True)
    (hm : ∀ y : SyndicateAllocation H S, (∀ s, y s ∈ StateFeasible (w s) True) →
      SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x) :
    ParetoEfficient (fun h => UtilityPref (SyndicateUtility U π h))
      {y | ∀ s, y s ∈ StateFeasible (w s) True} x := by
  refine ⟨hx, fun y hy hdom => ?_⟩
  have hle : SyndicateWelfare U π a x ≤ SyndicateWelfare U π a y :=
    Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hdom.1 h) (ha h)
  have hym : ∀ z : SyndicateAllocation H S,
      (∀ s, z s ∈ StateFeasible (w s) True) →
      SyndicateWelfare U π a z ≤ SyndicateWelfare U π a y :=
    fun z hz => (hm z hz).trans hle
  obtain ⟨j, hj⟩ := hdom.2
  by_cases haz : a j = 0
  · have he : SyndicateUtility U π j x = SyndicateUtility U π j y := by
      unfold SyndicateUtility
      apply Finset.sum_congr rfl
      intro s _
      rw [zero_weight_zero_consumption w U π hU hπ ha hne haz hx hm s,
        zero_weight_zero_consumption w U π hU hπ ha hne haz hy hym s]
    exact hj.2 he.ge
  · have hpos : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm haz)
    have hstrict : SyndicateWelfare U π a x < SyndicateWelfare U π a y :=
      Finset.sum_lt_sum (fun h _ => mul_le_mul_of_nonneg_left (hdom.1 h) (ha h))
        ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (lt_of_not_ge hj.2) hpos⟩
    exact (not_lt_of_ge (hm y hy)) hstrict

end Kreps.SocialChoiceEfficiency
