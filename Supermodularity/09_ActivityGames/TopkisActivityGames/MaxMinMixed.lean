/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sion
import TopkisActivityGames.MaxMinGame

/-!
# The max-min game with mixed strategies

Topkis, *Supermodularity and Complementarity*, Section 5.6.2 (p. 262, last paragraph).

The book remarks that its example does not change if the players may use mixed strategies. There are
two readings, and this module treats both, for finite sets of strategies.

* `mixedReturn g`: each player randomizes independently, and `maxMinGame (mixedReturn g)` is the
  max-min game with the expected returns.
* `jointMixedGame g`: player I uses a probability distribution on the joint strategies of the
  coalition, and player II one on the joint strategies of the others, as in the theory of
  two-player zero-sum games.

Both games are cooperative games (`claim_5_6_mixed_cooperative`, `claim_5_6_jointMixed_cooperative`)
and give each coalition at least as much as the game with pure strategies. They are equal to it if
`f(S) + f(N \ S) = 0` for all `S` (`claim_5_6_mixed_eq`, `claim_5_6_jointMixed_eq`), which is the
case in the example. `claim_5_6_jointMixed_value`: for the second game the max-min problem has a
saddle point, so its value is also the min-max value.
-/

namespace Topkis.ActivityGames

open Topkis.ConvexGames

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-! ### Expectations -/

/-- The probability distributions on a finite set `A`, the mixed strategies if `A` is the set of the
pure ones. -/
def mixedSimplex (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

/-- A pure strategy as a mixed strategy. -/
theorem single_mem_mixedSimplex {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    Pi.single a 1 ∈ mixedSimplex A := by
  refine ⟨fun b => ?_, by simp⟩
  by_cases h : b = a
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- There are mixed strategies. -/
theorem mixedSimplex_nonempty (A : Type*) [Fintype A] [Nonempty A] : Nonempty (mixedSimplex A) := by
  classical
  exact ⟨⟨Pi.single (Classical.arbitrary A) 1, single_mem_mixedSimplex _⟩⟩

/-- The mixed strategies are a convex set. -/
theorem mixedSimplex_convex (A : Type*) [Fintype A] : Convex ℝ (mixedSimplex A) := by
  intro p hp q hq s t hs ht hst
  refine ⟨fun a => add_nonneg (mul_nonneg hs (hp.1 a)) (mul_nonneg ht (hq.1 a)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2, mul_one, mul_one, hst]

/-- The mixed strategies are a compact set. -/
theorem mixedSimplex_isCompact (A : Type*) [Fintype A] : IsCompact (mixedSimplex A) := by
  have h1 : IsCompact (Set.univ.pi fun _ : A => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun p hp a _ => ⟨hp.1 a, ?_⟩
  · have h2 : mixedSimplex A = (⋂ a, {p | 0 ≤ p a}) ∩ {p | ∑ a, p a = 1} := by
      ext p
      simp [mixedSimplex]
    rw [h2]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
  · rw [← hp.2]
    exact Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)

/-- An average of numbers that are at least `c` where the weight is positive is at least `c`. -/
theorem le_average {A : Type*} [Fintype A] {p : A → ℝ} (hp : p ∈ mixedSimplex A) {F : A → ℝ}
    {c : ℝ} (h : ∀ a, p a ≠ 0 → c ≤ F a) : c ≤ ∑ a, p a * F a := by
  calc c = ∑ a, p a * c := by rw [← Finset.sum_mul, hp.2, one_mul]
    _ ≤ ∑ a, p a * F a := Finset.sum_le_sum fun a _ => by
      by_cases ha : p a = 0
      · simp [ha]
      · exact mul_le_mul_of_nonneg_left (h a ha) (hp.1 a)

/-- An average of numbers with absolute value at most `M` has absolute value at most `M`. -/
theorem abs_average_le {A : Type*} [Fintype A] {p : A → ℝ} (hp : p ∈ mixedSimplex A) {F : A → ℝ}
    {M : ℝ} (h : ∀ a, |F a| ≤ M) : |∑ a, p a * F a| ≤ M := by
  have h1 := le_average hp (F := F) (c := -M) fun a _ => (abs_le.1 (h a)).1
  have h2 := le_average hp (F := fun a => -F a) (c := -M) fun a _ =>
    neg_le_neg (abs_le.1 (h a)).2
  simp only [mul_neg, Finset.sum_neg_distrib] at h2
  exact abs_le.2 ⟨h1, by linarith⟩

/-! ### Independent mixed strategies -/

variable [Fintype ι] [∀ i, Fintype (X i)]

/-- The expected return of player `i` if each player `k` uses the mixed strategy `m k`,
independently of the others. -/
noncomputable def mixedReturn (g : ι → (∀ i, X i) → ℝ) (i : ι) (m : ∀ k, mixedSimplex (X k)) : ℝ :=
  ∑ x : ∀ k, X k, (∏ k, (m k).1 (x k)) * g i x

/-- The probabilities of the joint strategies. -/
theorem mixed_weights (m : ∀ k, mixedSimplex (X k)) :
    (fun x : ∀ k, X k => ∏ k, (m k).1 (x k)) ∈ mixedSimplex (∀ k, X k) := by
  refine ⟨fun x => Finset.prod_nonneg fun k _ => (m k).2.1 _, ?_⟩
  have h := Finset.prod_univ_sum (fun k => (Finset.univ : Finset (X k))) fun k a => (m k).1 a
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_one fun k _ => (m k).2.2

variable {g : ι → (∀ i, X i) → ℝ}

/-- The game with mixed strategies is again a zero-sum game. -/
theorem claim_5_6_mixed_zeroSum (hg : IsZeroSumGame g) : IsZeroSumGame (mixedReturn g) where
  bounded i := by
    obtain ⟨M, hM⟩ := hg.bounded i
    exact ⟨M, fun m => abs_average_le (mixed_weights m) hM⟩
  zero_sum m := by
    unfold mixedReturn
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum, hg.zero_sum, mul_zero]

/-- The max-min game with mixed strategies is a cooperative game. -/
theorem claim_5_6_mixed_cooperative [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    IsCooperativeGame (maxMinGame (mixedReturn g)) := by
  have := fun i => mixedSimplex_nonempty (X i)
  exact claim_5_6_maxmin_cooperative (claim_5_6_mixed_zeroSum hg)

/-- With mixed strategies each coalition has at least its value with pure strategies. -/
theorem claim_5_6_mixed_ge [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) (S : Finset ι) :
    maxMinGame g S ≤ maxMinGame (mixedReturn g) S := by
  classical
  have := fun i => mixedSimplex_nonempty (X i)
  refine ciSup_le fun a => ?_
  refine le_trans (le_securityLevel fun b => ?_) (securityLevel_le_maxMinGame
    (claim_5_6_mixed_zeroSum hg) fun i => ⟨Pi.single (a i) 1, single_mem_mixedSimplex _⟩)
  unfold coalitionReturn mixedReturn
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine le_average (mixed_weights _) fun x hx => ?_
  have h1 : joinStrategies S a (fun i => x i) = x := by
    funext i
    by_cases hi : i ∈ S
    · rw [joinStrategies_mem _ _ hi]
      by_contra hne
      refine hx (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [joinStrategies_mem _ _ hi]
      exact Pi.single_eq_of_ne (Ne.symm hne) _
    · rw [joinStrategies_notMem _ _ hi]
  have h2 := securityLevel_le hg a (fun i => x i)
  unfold coalitionReturn at h2
  rwa [h1] at h2

/-- If the values of each coalition and of its complement sum to zero with pure strategies, then
mixed strategies do not change the characteristic function. -/
theorem claim_5_6_mixed_eq [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (h : ∀ S, maxMinGame g S + maxMinGame g Sᶜ = 0) :
    maxMinGame (mixedReturn g) = maxMinGame g := by
  have := fun i => mixedSimplex_nonempty (X i)
  exact maxMinGame_eq_of_ge h (claim_5_6_mixed_cooperative hg)
    (claim_5_6_maxmin_univ (claim_5_6_mixed_zeroSum hg)) (claim_5_6_mixed_ge hg)

/-! ### Joint mixed strategies of the coalitions -/

omit [Fintype ι] [∀ i, Fintype (X i)] in
/-- The expected return of player I if player I uses the distribution `p` on the joint strategies of
`S` and player II the distribution `q` on those of the other players. -/
noncomputable def jointReturn (g : ι → (∀ i, X i) → ℝ) (S : Finset ι)
    [Fintype (∀ i : {i // i ∈ S}, X i)] [Fintype (∀ i : {i // i ∉ S}, X i)]
    (p : (∀ i : {i // i ∈ S}, X i) → ℝ) (q : (∀ i : {i // i ∉ S}, X i) → ℝ) : ℝ :=
  ∑ a, p a * ∑ b, q b * coalitionReturn g S a b

/-- The characteristic function of the max-min game if players I and II use mixed strategies. -/
noncomputable def jointMixedGame (g : ι → (∀ i, X i) → ℝ) (S : Finset ι) : ℝ :=
  ⨆ p : mixedSimplex (∀ i : {i // i ∈ S}, X i),
    ⨅ q : mixedSimplex (∀ i : {i // i ∉ S}, X i), jointReturn g S p.1 q.1

variable {S T : Finset ι}

/-- The expected returns of a coalition are bounded. -/
theorem jointReturn_bounded (hg : IsZeroSumGame g) (S : Finset ι) :
    ∃ M, ∀ (p : mixedSimplex (∀ i : {i // i ∈ S}, X i))
      (q : mixedSimplex (∀ i : {i // i ∉ S}, X i)), |jointReturn g S p.1 q.1| ≤ M := by
  obtain ⟨M, hM⟩ := coalitionReturn_bounded hg S
  exact ⟨M, fun p q => abs_average_le p.2 fun a => abs_average_le q.2 fun b => hM a b⟩

/-- A mixed strategy of player I that guarantees `c` shows that the value is at least `c`. -/
theorem le_jointMixedGame [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (p : mixedSimplex (∀ i : {i // i ∈ S}, X i)) {c : ℝ}
    (h : ∀ q : mixedSimplex (∀ i : {i // i ∉ S}, X i), c ≤ jointReturn g S p.1 q.1) :
    c ≤ jointMixedGame g S := by
  have := mixedSimplex_nonempty (∀ i : {i // i ∉ S}, X i)
  obtain ⟨M, hM⟩ := jointReturn_bounded hg S
  refine (le_ciInf h).trans (le_ciSup (f := fun p : mixedSimplex (∀ i : {i // i ∈ S}, X i) =>
    ⨅ q : mixedSimplex (∀ i : {i // i ∉ S}, X i), jointReturn g S p.1 q.1) ⟨M, ?_⟩ p)
  rintro _ ⟨p', rfl⟩
  obtain ⟨q⟩ := this
  refine (ciInf_le ⟨-M, ?_⟩ q).trans (abs_le.1 (hM p' q)).2
  rintro _ ⟨q', rfl⟩
  exact (abs_le.1 (hM p' q')).1

/-- A mixed strategy of player II that holds player I down to `c` shows that the value is at most
`c`. -/
theorem jointMixedGame_le [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (q : mixedSimplex (∀ i : {i // i ∉ S}, X i)) {c : ℝ}
    (h : ∀ p : mixedSimplex (∀ i : {i // i ∈ S}, X i), jointReturn g S p.1 q.1 ≤ c) :
    jointMixedGame g S ≤ c := by
  have := mixedSimplex_nonempty (∀ i : {i // i ∈ S}, X i)
  obtain ⟨M, hM⟩ := jointReturn_bounded hg S
  refine ciSup_le fun p => (ciInf_le ⟨-M, ?_⟩ q).trans (h p)
  rintro _ ⟨q', rfl⟩
  exact (abs_le.1 (hM p q')).1

/-- The least expected return of a mixed strategy of player I is attained at pure strategies. -/
theorem iInf_jointReturn_le (hg : IsZeroSumGame g) (p : mixedSimplex (∀ i : {i // i ∈ S}, X i))
    (b : ∀ i : {i // i ∉ S}, X i) :
    ⨅ q : mixedSimplex (∀ i : {i // i ∉ S}, X i), jointReturn g S p.1 q.1 ≤
      ∑ a, p.1 a * coalitionReturn g S a b := by
  classical
  obtain ⟨M, hM⟩ := jointReturn_bounded hg S
  refine (ciInf_le ⟨-M, ?_⟩ ⟨Pi.single b 1, single_mem_mixedSimplex b⟩).trans (le_of_eq ?_)
  · rintro _ ⟨q', rfl⟩
    exact (abs_le.1 (hM p q')).1
  · unfold jointReturn
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb
      simp [Pi.single_eq_of_ne hb]
    · exact fun h => absurd (Finset.mem_univ b) h

/-- The expected return may be computed first over the strategies of player I. -/
theorem jointReturn_comm (g : ι → (∀ i, X i) → ℝ) (S : Finset ι)
    (p : (∀ i : {i // i ∈ S}, X i) → ℝ) (q : (∀ i : {i // i ∉ S}, X i) → ℝ) :
    jointReturn g S p q = ∑ b, q b * ∑ a, p a * coalitionReturn g S a b := by
  unfold jointReturn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- With mixed strategies of the coalitions each coalition has at least its value with pure
strategies. -/
theorem claim_5_6_jointMixed_ge [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) (S : Finset ι) :
    maxMinGame g S ≤ jointMixedGame g S := by
  classical
  refine ciSup_le fun a => ?_
  refine le_jointMixedGame hg ⟨Pi.single a 1, single_mem_mixedSimplex a⟩ fun q => ?_
  refine le_average (single_mem_mixedSimplex a) fun a' ha' => ?_
  have h1 : a' = a := by
    by_contra h
    exact ha' (Pi.single_eq_of_ne h _)
  rw [h1]
  exact le_average q.2 fun b _ => securityLevel_le hg a b

omit [Fintype ι] in
/-- The mixed strategy of `S ∪ T` if `S` uses `p` and `T` uses `p'` independently. -/
theorem union_mixed (p : mixedSimplex (∀ i : {i // i ∈ S}, X i))
    (p' : mixedSimplex (∀ i : {i // i ∈ T}, X i)) :
    ∃ P ∈ mixedSimplex (∀ i : {i // i ∈ S ∪ T}, X i), ∀ F : (∀ i : {i // i ∈ S ∪ T}, X i) → ℝ,
      ∑ c, P c * F c = ∑ a, p.1 a * ∑ a', p'.1 a' * F (unionStrategies a a') := by
  classical
  let P : (∀ i : {i // i ∈ S ∪ T}, X i) → ℝ := fun c =>
    ∑ a, p.1 a * ∑ a', p'.1 a' * if unionStrategies a a' = c then 1 else 0
  have hF : ∀ F : (∀ i : {i // i ∈ S ∪ T}, X i) → ℝ,
      ∑ c, P c * F c = ∑ a, p.1 a * ∑ a', p'.1 a' * F (unionStrategies a a') := fun F => by
    simp only [P, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single (unionStrategies a a')]
    · simp [mul_assoc]
    · intro c _ hc
      simp [Ne.symm hc]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨P, ⟨fun c => ?_, ?_⟩, hF⟩
  · refine Finset.sum_nonneg fun a _ => mul_nonneg (p.2.1 a) (Finset.sum_nonneg fun a' _ =>
      mul_nonneg (p'.2.1 a') ?_)
    split_ifs
    exacts [zero_le_one, le_rfl]
  · have h := hF fun _ => 1
    simp only [mul_one, p'.2.2, p.2.2] at h
    exact h

/-- The max-min game with mixed strategies of the coalitions is a cooperative game: `f ∅ = 0` and
`f` is superadditive (Von Neumann and Morgenstern; Topkis, p. 262). -/
theorem claim_5_6_jointMixed_cooperative [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    IsCooperativeGame (jointMixedGame g) where
  empty := by
    have h1 := mixedSimplex_nonempty (∀ i : {i // i ∈ (∅ : Finset ι)}, X i)
    have h2 := mixedSimplex_nonempty (∀ i : {i // i ∉ (∅ : Finset ι)}, X i)
    simp [jointMixedGame, jointReturn, coalitionReturn]
  superadditive S T hST := by
    have h1 := mixedSimplex_nonempty (∀ i : {i // i ∈ S}, X i)
    have h2 := mixedSimplex_nonempty (∀ i : {i // i ∈ T}, X i)
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun p => ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine ciSup_le fun p' => ?_
    rw [le_sub_iff_add_le']
    obtain ⟨P, hP, hF⟩ := union_mixed (S := S) (T := T) p p'
    refine le_jointMixedGame hg ⟨P, hP⟩ fun q => ?_
    rw [jointReturn_comm]
    refine le_average q.2 fun b _ => ?_
    rw [hF]
    simp only [coalitionReturn_union hST, mul_add, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h3 : ∀ a' : ∀ i : {i // i ∈ T}, X i, ∑ a, p.1 a * (p'.1 a' * coalitionReturn g S a
          fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) =
          p'.1 a' * ∑ a, p.1 a * coalitionReturn g S a
            fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i := fun a' => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [h3]
      refine le_average p'.2 fun a' _ => ?_
      obtain ⟨a₀⟩ : Nonempty (∀ i : {i // i ∈ S}, X i) := inferInstance
      refine (iInf_jointReturn_le hg p fun i =>
        joinStrategies (S ∪ T) (unionStrategies a₀ a') b i).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      funext i
      exact joinUnion_congr_left a₀ a a' b i.2
    · refine le_average p.2 fun a _ => ?_
      obtain ⟨a₀⟩ : Nonempty (∀ i : {i // i ∈ T}, X i) := inferInstance
      refine (iInf_jointReturn_le hg p' fun i =>
        joinStrategies (S ∪ T) (unionStrategies a a₀) b i).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a' _ => ?_
      congr 2
      funext i
      exact joinUnion_congr_right a a₀ a' b i.2

/-- The coalition of all players has value `0`. -/
theorem jointMixedGame_univ [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    jointMixedGame g Finset.univ = 0 := by
  have h1 := mixedSimplex_nonempty (∀ i : {i // i ∈ (Finset.univ : Finset ι)}, X i)
  have h2 := mixedSimplex_nonempty (∀ i : {i // i ∉ (Finset.univ : Finset ι)}, X i)
  have h3 : ∀ a b, coalitionReturn g Finset.univ a b = 0 := fun a b => hg.zero_sum _
  simp [jointMixedGame, jointReturn, h3]

/-- If the values of each coalition and of its complement sum to zero with pure strategies, then
mixed strategies of the coalitions do not change the characteristic function. -/
theorem claim_5_6_jointMixed_eq [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (h : ∀ S, maxMinGame g S + maxMinGame g Sᶜ = 0) : jointMixedGame g = maxMinGame g :=
  maxMinGame_eq_of_ge h (claim_5_6_jointMixed_cooperative hg) (jointMixedGame_univ hg)
    (claim_5_6_jointMixed_ge hg)

/-- **The value of the two-player zero-sum game** (Topkis, pp. 261-262): with mixed strategies the
max-min problem has a saddle point `(p, q)`, and `f(S)` is the expected return there. So `p`
guarantees `f(S)` to player I, and `q` holds player I down to `f(S)`. -/
theorem claim_5_6_jointMixed_value [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) (S : Finset ι) :
    ∃ p ∈ mixedSimplex (∀ i : {i // i ∈ S}, X i), ∃ q ∈ mixedSimplex (∀ i : {i // i ∉ S}, X i),
      jointReturn g S p q = jointMixedGame g S ∧
      (∀ q' ∈ mixedSimplex (∀ i : {i // i ∉ S}, X i),
        jointMixedGame g S ≤ jointReturn g S p q') ∧
      ∀ p' ∈ mixedSimplex (∀ i : {i // i ∈ S}, X i),
        jointReturn g S p' q ≤ jointMixedGame g S := by
  obtain ⟨⟨p₀, hp₀⟩⟩ := mixedSimplex_nonempty (∀ i : {i // i ∈ S}, X i)
  obtain ⟨⟨q₀, hq₀⟩⟩ := mixedSimplex_nonempty (∀ i : {i // i ∉ S}, X i)
  have hlin1 : ∀ q, IsLinearMap ℝ fun p => jointReturn g S p q := fun q =>
    ⟨fun x y => by simp only [jointReturn, Pi.add_apply, add_mul, Finset.sum_add_distrib],
      fun c x => by
        simp only [jointReturn, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]⟩
  have hlin2 : ∀ p, IsLinearMap ℝ fun q => jointReturn g S p q := fun p => by
    simp only [jointReturn_comm]
    exact ⟨fun x y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib],
      fun c x => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]⟩
  have hc1 : ∀ q, Continuous fun p => jointReturn g S p q := fun q => by
    unfold jointReturn
    fun_prop
  have hc2 : ∀ p, Continuous fun q => jointReturn g S p q := fun p => by
    unfold jointReturn
    fun_prop
  have hs1 := mixedSimplex_convex (∀ i : {i // i ∈ S}, X i)
  have hs2 := mixedSimplex_convex (∀ i : {i // i ∉ S}, X i)
  obtain ⟨q, hq, p, hp, hpq⟩ := Sion.exists_isSaddlePointOn (f := fun q p => jointReturn g S p q)
    ⟨q₀, hq₀⟩ hs2 (mixedSimplex_isCompact _)
    (fun p _ => (hc2 p).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun p _ => ((hlin2 p).mk' _).convexOn hs2 |>.quasiconvexOn)
    hs1 ⟨p₀, hp₀⟩ (mixedSimplex_isCompact _)
    (fun q _ => (hc1 q).upperSemicontinuous.upperSemicontinuousOn _)
    (fun q _ => ((hlin1 q).mk' _).concaveOn hs1 |>.quasiconcaveOn)
  have h1 : jointMixedGame g S = jointReturn g S p q := by
    apply le_antisymm
    · exact jointMixedGame_le hg ⟨q, hq⟩ fun p' => hpq q hq p'.1 p'.2
    · exact le_jointMixedGame hg ⟨p, hp⟩ fun q' => hpq q'.1 q'.2 p hp
  refine ⟨p, hp, q, hq, h1.symm, fun q' hq' => ?_, fun p' hp' => ?_⟩
  · rw [h1]
    exact hpq q' hq' p hp
  · rw [h1]
    exact hpq q hq p' hp'

end Topkis.ActivityGames
