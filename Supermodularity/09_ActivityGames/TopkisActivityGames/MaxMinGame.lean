/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TopkisConvexGames.CoreBasics

/-!
# The max-min game

Topkis, *Supermodularity and Complementarity*, Section 5.6.2 (pp. 261-262).

Player `i` has the strategies `X i` and the return `g i x` from the joint strategy `x`, and the
returns sum to zero. Coalition `S` (player I) chooses the strategies of its members, and the other
players (player II) then choose theirs to minimize the return of `S`.

* `coalitionReturn g S a b`: the return of player I; `claim_5_6_maxmin_opponent`: player II receives
  its negative.
* `securityLevel g S a`: the minimum over the strategies of player II; `maxMinGame g S`: its maximum
  over the strategies of player I, the book's `f(S)`.
* `claim_5_6_maxmin_attained`: for finite sets of strategies both are attained.
* `claim_5_6_maxmin_cooperative`: `f ∅ = 0` and `f` is superadditive (Von Neumann and Morgenstern).

The book takes finite sets `X i`. The theorems need only bounded returns, so they apply also to the
strategies in `[0, 1]` and to the mixed strategies of p. 262.
-/

namespace Topkis.ActivityGames

open Topkis.ConvexGames

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-- The joint strategy with the strategies `a` of the players in `S` and the strategies `b` of the
other players (Topkis, p. 262). -/
def joinStrategies (S : Finset ι) (a : ∀ i : {i // i ∈ S}, X i) (b : ∀ i : {i // i ∉ S}, X i) :
    ∀ i, X i :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else b ⟨i, h⟩

/-- The return of coalition `S`, player I (Topkis, p. 262). -/
def coalitionReturn (g : ι → (∀ i, X i) → ℝ) (S : Finset ι) (a : ∀ i : {i // i ∈ S}, X i)
    (b : ∀ i : {i // i ∉ S}, X i) : ℝ :=
  ∑ i ∈ S, g i (joinStrategies S a b)

/-- The least return of coalition `S` with the strategies `a`, over the strategies of the other
players. -/
noncomputable def securityLevel (g : ι → (∀ i, X i) → ℝ) (S : Finset ι)
    (a : ∀ i : {i // i ∈ S}, X i) : ℝ :=
  ⨅ b, coalitionReturn g S a b

/-- The characteristic function `f(S)` of the **max-min game** (Topkis, pp. 261-262). -/
noncomputable def maxMinGame (g : ι → (∀ i, X i) → ℝ) (S : Finset ι) : ℝ :=
  ⨆ a, securityLevel g S a

omit [DecidableEq ι] in
/-- The assumptions of the max-min game (Topkis, p. 261): the returns sum to zero, and they are
bounded, which holds if the sets of strategies are finite. -/
structure IsZeroSumGame [Fintype ι] (g : ι → (∀ i, X i) → ℝ) : Prop where
  bounded : ∀ i, ∃ M, ∀ x, |g i x| ≤ M
  zero_sum : ∀ x, ∑ i, g i x = 0

omit [DecidableEq ι] in
/-- With finite sets of strategies only the zero-sum condition is needed. -/
theorem isZeroSumGame_of_finite [Fintype ι] [∀ i, Finite (X i)] {g : ι → (∀ i, X i) → ℝ}
    (h : ∀ x, ∑ i, g i x = 0) : IsZeroSumGame g where
  bounded i := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun x => |g i x|).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  zero_sum := h

variable {g : ι → (∀ i, X i) → ℝ} {S T : Finset ι}

/-- The players in `S` use `a`. -/
theorem joinStrategies_mem (a : ∀ i : {i // i ∈ S}, X i) (b : ∀ i : {i // i ∉ S}, X i) {i : ι}
    (h : i ∈ S) : joinStrategies S a b i = a ⟨i, h⟩ := by
  simp only [joinStrategies, h, ↓reduceDIte]

/-- The players outside `S` use `b`. -/
theorem joinStrategies_notMem (a : ∀ i : {i // i ∈ S}, X i) (b : ∀ i : {i // i ∉ S}, X i) {i : ι}
    (h : i ∉ S) : joinStrategies S a b i = b ⟨i, h⟩ := by
  simp only [joinStrategies, h, ↓reduceDIte]

/-- Each joint strategy `x` comes from strategies of the two players. -/
theorem joinStrategies_restrict (S : Finset ι) (x : ∀ i, X i) :
    joinStrategies S (fun i => x i) (fun i => x i) = x := by
  funext i
  by_cases h : i ∈ S
  · rw [joinStrategies_mem _ _ h]
  · rw [joinStrategies_notMem _ _ h]

/-- **Topkis, p. 262**: the return of player II is the negative of the return of player I. -/
theorem claim_5_6_maxmin_opponent [Fintype ι] (hg : IsZeroSumGame g) (S : Finset ι)
    (a : ∀ i : {i // i ∈ S}, X i) (b : ∀ i : {i // i ∉ S}, X i) :
    ∑ i ∈ Finset.univ \ S, g i (joinStrategies S a b) = -coalitionReturn g S a b := by
  have h := Finset.sum_sdiff (f := fun i => g i (joinStrategies S a b)) (Finset.subset_univ S)
  rw [hg.zero_sum] at h
  unfold coalitionReturn
  linarith

/-- The returns of a coalition are bounded. -/
theorem coalitionReturn_bounded [Fintype ι] (hg : IsZeroSumGame g) (S : Finset ι) :
    ∃ M, ∀ a b, |coalitionReturn g S a b| ≤ M := by
  choose M hM using hg.bounded
  exact ⟨∑ i ∈ S, M i, fun a b => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hM i _)⟩

/-- Against any strategies of the other players the coalition receives at least its level. -/
theorem securityLevel_le [Fintype ι] (hg : IsZeroSumGame g) (a : ∀ i : {i // i ∈ S}, X i)
    (b : ∀ i : {i // i ∉ S}, X i) : securityLevel g S a ≤ coalitionReturn g S a b := by
  obtain ⟨M, hM⟩ := coalitionReturn_bounded hg S
  exact ciInf_le ⟨-M, by rintro _ ⟨b, rfl⟩; exact (abs_le.1 (hM a b)).1⟩ b

/-- A lower bound for the returns against all strategies is a lower bound for the level. -/
theorem le_securityLevel [∀ i, Nonempty (X i)] {a : ∀ i : {i // i ∈ S}, X i} {c : ℝ}
    (h : ∀ b, c ≤ coalitionReturn g S a b) : c ≤ securityLevel g S a :=
  le_ciInf h

/-- The value is at least the level of each choice of the coalition. -/
theorem securityLevel_le_maxMinGame [Fintype ι] [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (a : ∀ i : {i // i ∈ S}, X i) : securityLevel g S a ≤ maxMinGame g S := by
  obtain ⟨M, hM⟩ := coalitionReturn_bounded hg S
  refine le_ciSup (f := securityLevel g S) ⟨M, ?_⟩ a
  rintro _ ⟨a', rfl⟩
  have b : ∀ i : {i // i ∉ S}, X i := fun i => Classical.arbitrary _
  exact (securityLevel_le hg a' b).trans (abs_le.1 (hM a' b)).2

/-- The value of the game for `S` is `c` if some choice of `S` guarantees `c` and the other players
can hold each choice of `S` down to `c`. -/
theorem maxMinGame_eq [Fintype ι] [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) {c : ℝ}
    (h1 : ∃ a, ∀ b, c ≤ coalitionReturn g S a b) (h2 : ∀ a, ∃ b, coalitionReturn g S a b ≤ c) :
    maxMinGame g S = c := by
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    obtain ⟨b, hb⟩ := h2 a
    exact (securityLevel_le hg a b).trans hb
  · obtain ⟨a, ha⟩ := h1
    exact (le_securityLevel ha).trans (securityLevel_le_maxMinGame hg a)

/-- **Topkis, p. 262**: with finite sets of strategies player II has a best reply to each choice of
player I, and player I has a choice that maximizes the resulting return. -/
theorem claim_5_6_maxmin_attained [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (g : ι → (∀ i, X i) → ℝ) (S : Finset ι) [Finite ι] :
    (∀ a, IsLeast (Set.range (coalitionReturn g S a)) (securityLevel g S a)) ∧
      IsGreatest (Set.range (securityLevel g S)) (maxMinGame g S) := by
  refine ⟨fun a => ?_, ?_⟩
  · have h := Set.finite_range (coalitionReturn g S a)
    exact ⟨(Set.range_nonempty _).csInf_mem h, fun _ hx => csInf_le h.bddBelow hx⟩
  · have h := Set.finite_range (securityLevel g S)
    exact ⟨(Set.range_nonempty _).csSup_mem h, fun _ hx => le_csSup h.bddAbove hx⟩

/-- The empty coalition has value `0`. -/
theorem maxMinGame_empty [∀ i, Nonempty (X i)] (g : ι → (∀ i, X i) → ℝ) :
    maxMinGame g ∅ = 0 := by
  simp [maxMinGame, securityLevel, coalitionReturn]

/-- The coalition of all players has value `0`, since the returns sum to zero. -/
theorem claim_5_6_maxmin_univ [Fintype ι] [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    maxMinGame g Finset.univ = 0 :=
  maxMinGame_eq hg ⟨fun _ => Classical.arbitrary _, fun _ => (hg.zero_sum _).ge⟩
    fun _ => ⟨fun _ => Classical.arbitrary _, (hg.zero_sum _).le⟩

/-- The joint strategy of `S ∪ T` made of strategies `a` of `S` and `a'` of `T`. -/
def unionStrategies (a : ∀ i : {i // i ∈ S}, X i) (a' : ∀ i : {i // i ∈ T}, X i) :
    ∀ i : {i // i ∈ S ∪ T}, X i :=
  fun i => if h : i.1 ∈ S then a ⟨i, h⟩ else a' ⟨i, (Finset.mem_union.1 i.2).resolve_left h⟩

/-- The strategies of the players outside `S` do not depend on the choice of `S`. -/
theorem joinUnion_congr_left (a₀ a : ∀ i : {i // i ∈ S}, X i) (a' : ∀ i : {i // i ∈ T}, X i)
    (b : ∀ i : {i // i ∉ S ∪ T}, X i) {i : ι} (hi : i ∉ S) :
    joinStrategies (S ∪ T) (unionStrategies a₀ a') b i =
      joinStrategies (S ∪ T) (unionStrategies a a') b i := by
  simp only [joinStrategies, unionStrategies, hi, ↓reduceDIte]

/-- The strategies of the players outside `T` do not depend on the choice of `T`. -/
theorem joinUnion_congr_right (a : ∀ i : {i // i ∈ S}, X i)
    (a₀ a' : ∀ i : {i // i ∈ T}, X i) (b : ∀ i : {i // i ∉ S ∪ T}, X i) {i : ι} (hi : i ∉ T) :
    joinStrategies (S ∪ T) (unionStrategies a a₀) b i =
      joinStrategies (S ∪ T) (unionStrategies a a') b i := by
  by_cases h : i ∈ S
  · simp only [joinStrategies, unionStrategies, h, ↓reduceDIte]
  · have h' : i ∉ S ∪ T := by simp [h, hi]
    simp only [joinStrategies, h', ↓reduceDIte]

/-- The return of the union of two disjoint coalitions is the sum of the returns of the two, each
against the choices of the other one and of the players outside. -/
theorem coalitionReturn_union (hST : Disjoint S T) (a : ∀ i : {i // i ∈ S}, X i)
    (a' : ∀ i : {i // i ∈ T}, X i) (b : ∀ i : {i // i ∉ S ∪ T}, X i) :
    coalitionReturn g (S ∪ T) (unionStrategies a a') b =
      coalitionReturn g S a (fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) +
        coalitionReturn g T a' (fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) := by
  have h1 : joinStrategies S a (fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) =
      joinStrategies (S ∪ T) (unionStrategies a a') b := by
    funext i
    by_cases h : i ∈ S
    · rw [joinStrategies_mem _ _ h, joinStrategies_mem _ _ (Finset.mem_union_left T h)]
      simp only [unionStrategies, h, ↓reduceDIte]
    · rw [joinStrategies_notMem _ _ h]
  have h2 : joinStrategies T a' (fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) =
      joinStrategies (S ∪ T) (unionStrategies a a') b := by
    funext i
    by_cases h : i ∈ T
    · have h' : i ∉ S := fun hi => Finset.disjoint_left.1 hST hi h
      rw [joinStrategies_mem _ _ h, joinStrategies_mem _ _ (Finset.mem_union_right S h)]
      simp only [unionStrategies, h', ↓reduceDIte]
    · rw [joinStrategies_notMem _ _ h]
  unfold coalitionReturn
  rw [h1, h2, Finset.sum_union hST]

/-- **Topkis, p. 262** (Von Neumann and Morgenstern): the characteristic function of the max-min
game is superadditive, and `f ∅ = 0`; so the max-min game is a cooperative game. -/
theorem claim_5_6_maxmin_cooperative [Fintype ι] [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    IsCooperativeGame (maxMinGame g) where
  empty := maxMinGame_empty g
  superadditive S T hST := by
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun a => ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine ciSup_le fun a' => ?_
    rw [le_sub_iff_add_le']
    refine le_trans (le_securityLevel fun b => ?_)
      (securityLevel_le_maxMinGame hg (unionStrategies a a'))
    rw [coalitionReturn_union hST]
    exact add_le_add (securityLevel_le hg a _) (securityLevel_le hg a' _)

/-- A coalition and its complement together cannot have more than `0`. -/
theorem maxMinGame_add_compl_le [Fintype ι] {f : Finset ι → ℝ} (hf : IsCooperativeGame f)
    (h0 : f Finset.univ = 0) (S : Finset ι) : f S + f Sᶜ ≤ 0 := by
  have h := hf.superadditive S Sᶜ disjoint_compl_right
  rwa [Finset.union_compl, h0] at h

/-- If `f(S) + f(N \ S) = 0` for all `S`, then no superadditive function that is `0` for all players
is larger than `f`. It is used for the mixed strategies. -/
theorem maxMinGame_eq_of_ge [Fintype ι] {f h : Finset ι → ℝ} (hf : ∀ S, f S + f Sᶜ = 0)
    (hh : IsCooperativeGame h) (h0 : h Finset.univ = 0) (hle : ∀ S, f S ≤ h S) : h = f := by
  funext S
  have h1 := maxMinGame_add_compl_le hh h0 S
  linarith [hf S, hle S, hle Sᶜ]

end Topkis.ActivityGames
