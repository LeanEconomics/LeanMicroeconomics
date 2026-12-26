/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.Sum
import TopkisConvexGames.CoreExtremePoints
import TopkisConvexGames.ExampleTools

/-!
# Example: the trading game

Topkis, *Supermodularity and Complementarity*, Section 5.3.4 (pp. 243-244), from Deng and
Papadimitriou. The countries in each set `Q k` receive the joint return `r k ≥ 0` when all of them
belong to the same trading block, so a block `S` receives `f S = ∑ (r k : Q k ⊆ S)`
(`tradingGame`).

* `claim_5_3_trading_convex`: the game is convex.
* `claim_5_3_trading_greedy`: in a permutation, a country receives the returns of the sets of which
  it is the last member (`IsLastIn`).
* `claim_5_3_trading_last_fraction`: a member of `Q` is the last one for the fraction `1 / |Q|` of
  all permutations. `claim_5_3_trading_shapley`: the Shapley value divides each return equally.
* `claim_5_3_trading_selection`: a block receives the maximum of the returns that it can select.
* `claim_5_3_trading_min_cut`: membership in the core is a minimum cut problem. The network has a
  source, a node for each `k`, a node for each country, and a sink; the edges are source to `k` with
  capacity `r k`, `k` to the members of `Q k` with a capacity above the sum of all returns, and `i`
  to the sink with capacity `y i`. The book only says that there is such a network.
-/

namespace Topkis.ConvexGames

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-! ### The game -/

/-- The **trading game** (Topkis, p. 243): a block receives the returns `r k` of all sets `Q k` that
it contains. -/
def tradingGame (Q : κ → Finset ι) (r : κ → ℝ) (S : Finset ι) : ℝ :=
  ∑ k ∈ Finset.univ.filter fun k => Q k ⊆ S, r k

/-- The trading game is a sum of multiples of unanimity games. -/
theorem tradingGame_eq (Q : κ → Finset ι) (r : κ → ℝ) (S : Finset ι) :
    tradingGame Q r S = ∑ k, r k * unanimityGame (Q k) S := by
  rw [tradingGame, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by simp [unanimityGame]

/-- **Topkis, p. 243**: the trading game is a convex game. -/
theorem claim_5_3_trading_convex {Q : κ → Finset ι} {r : κ → ℝ} (hQ : ∀ k, (Q k).Nonempty)
    (hr : ∀ k, 0 ≤ r k) : IsConvexGame (tradingGame Q r) := by
  constructor
  · rw [tradingGame_eq]
    exact Finset.sum_eq_zero fun k _ => (unanimityGame_isConvexGame (hQ k) (hr k)).empty
  · intro S _ T _
    change tradingGame Q r S + tradingGame Q r T ≤ tradingGame Q r (S ∪ T) + tradingGame Q r (S ∩ T)
    simp only [tradingGame_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ =>
      convexGame_union_inter (unanimityGame_isConvexGame (hQ k) (hr k)) S T

/-- **Topkis, p. 244**, the view as an activity selection game: the return of a block is the maximum
total return over all collections of sets `Q k` contained in the block. -/
theorem claim_5_3_trading_selection {Q : κ → Finset ι} {r : κ → ℝ} (hr : ∀ k, 0 ≤ r k)
    (S : Finset ι) :
    IsGreatest ((fun K : Finset κ => ∑ k ∈ K, r k) '' {K | ∀ k ∈ K, Q k ⊆ S})
      (tradingGame Q r S) := by
  refine ⟨⟨Finset.univ.filter fun k => Q k ⊆ S, fun k hk => (Finset.mem_filter.1 hk).2, rfl⟩, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k, hK k hk⟩) fun k _ _ => hr k

variable [Fintype ι]

/-- All countries together receive all returns. -/
theorem tradingGame_univ (Q : κ → Finset ι) (r : κ → ℝ) :
    tradingGame Q r Finset.univ = ∑ k, r k := by
  simp [tradingGame]

/-! ### Greedy payoffs -/

/-- Country `i` is the last member of `Q` in the permutation `π`. -/
def IsLastIn (Q : Finset ι) (π : Fin (Fintype.card ι) ≃ ι) (i : ι) : Prop :=
  i ∈ Q ∧ ∀ k ∈ Q, π.symm k ≤ π.symm i

omit [DecidableEq ι] in
/-- Country `i` is the last member of `Q` when `Q` contains `i` and is contained in the set of the
countries up to `i`. -/
theorem isLastIn_iff {Q : Finset ι} {π : Fin (Fintype.card ι) ≃ ι} {i : ι} :
    IsLastIn Q π i ↔ i ∈ Q ∧ Q ⊆ ahead π (π.symm i + 1) := by
  refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
  rw [mem_ahead, Nat.lt_succ_iff, Fin.le_def]

open Classical in
/-- In the game in which a coalition earns `1` when it contains `Q`, the greedy algorithm gives `1`
to the last member of `Q`. -/
theorem greedy_unanimity (Q : Finset ι) (π : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    greedy (unanimityGame Q) π i = if IsLastIn Q π i then 1 else 0 := by
  have h1 := notMem_ahead π (π.symm i)
  have h2 := ahead_succ π (π.symm i)
  rw [Equiv.apply_symm_apply] at h1 h2
  simp only [isLastIn_iff, greedy, unanimityGame]
  rw [h2]
  by_cases hi : i ∈ Q
  · have h3 : ¬ Q ⊆ ahead π (π.symm i) := fun h => h1 (h hi)
    simp [hi, h3]
  · simp [hi, Finset.subset_insert_iff_of_notMem hi]

open Classical in
/-- **Topkis, p. 243**: the greedy algorithm gives the country `π(j)` the sum of the returns of the
sets `Q k` that contain `π(j)` and are contained in `S(π, j)`; these are the sets of which `π(j)` is
the last member in the permutation. -/
theorem claim_5_3_trading_greedy (Q : κ → Finset ι) (r : κ → ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) (j : Fin (Fintype.card ι)) :
    greedy (tradingGame Q r) π (π j) =
      tradingGame Q r (ahead π (j + 1)) - tradingGame Q r (ahead π j) ∧
      greedy (tradingGame Q r) π (π j) =
        ∑ k ∈ Finset.univ.filter fun k => π j ∈ Q k ∧ Q k ⊆ ahead π (j + 1), r k ∧
      greedy (tradingGame Q r) π (π j) =
        ∑ k ∈ Finset.univ.filter fun k => IsLastIn (Q k) π (π j), r k := by
  have h1 : greedy (tradingGame Q r) π (π j) =
      ∑ k ∈ Finset.univ.filter fun k => IsLastIn (Q k) π (π j), r k := by
    rw [Finset.sum_filter, greedy, tradingGame_eq, tradingGame_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := greedy_unanimity (Q k) π (π j)
    rw [greedy] at h2
    rw [← mul_sub, h2, mul_ite, mul_one, mul_zero]
  refine ⟨greedy_apply _ _ _, ?_, h1⟩
  rw [h1]
  refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
  rw [isLastIn_iff, Equiv.symm_apply_apply]

/-- **Topkis, p. 243**, with Theorem 5.2.4(a): the extreme points of the core of the trading game
are the payoff vectors that give each return to the last member of its set in some permutation. -/
theorem claim_5_3_trading_extremePoints {Q : κ → Finset ι} {r : κ → ℝ}
    (hQ : ∀ k, (Q k).Nonempty) (hr : ∀ k, 0 ≤ r k) (y : ι → ℝ) :
    y ∈ (core (tradingGame Q r)).extremePoints ℝ ↔ ∃ π : Fin (Fintype.card ι) ≃ ι,
      ∀ j, y (π j) =
        ∑ k ∈ Finset.univ.filter fun k => π j ∈ Q k ∧ Q k ⊆ ahead π (j + 1), r k := by
  classical
  rw [theorem_5_2_4_a (claim_5_3_trading_convex hQ hr)]
  refine exists_congr fun π => ⟨fun h j => ?_, fun h => funext fun i => ?_⟩
  · rw [← h]
    exact (claim_5_3_trading_greedy Q r π j).2.1
  · obtain ⟨j, rfl⟩ := π.surjective i
    rw [h j]
    exact (claim_5_3_trading_greedy Q r π j).2.1

/-! ### The Shapley value -/

open Classical in
/-- **Topkis, p. 244**: a member `i` of `Q` is the last member of `Q` for the fraction `1 / |Q|` of
the `n!` permutations. -/
theorem claim_5_3_trading_last_fraction {Q : Finset ι} {i : ι} (hi : i ∈ Q) :
    ((Finset.univ.filter fun π : Fin (Fintype.card ι) ≃ ι => IsLastIn Q π i).card : ℝ) /
      (Fintype.card ι).factorial = 1 / Q.card := by
  have h1 := shapley_unanimity ⟨i, hi⟩ 1 i
  rw [ite_eq_left hi] at h1
  simp only [one_mul] at h1
  rw [← h1, claim_5_1_shapley_average]
  have h2 : ∀ π : Fin (Fintype.card ι) ≃ ι, greedy (fun S => unanimityGame Q S) π i =
      if IsLastIn Q π i then 1 else 0 := fun π => greedy_unanimity Q π i
  simp only [h2, Finset.sum_boole]
  ring

/-- **Topkis, p. 244** (Deng and Papadimitriou): the Shapley value of the trading game gives country
`i` the amount `∑ (r k / |Q k| : i ∈ Q k)`. -/
theorem claim_5_3_trading_shapley {Q : κ → Finset ι} (hQ : ∀ k, (Q k).Nonempty) (r : κ → ℝ)
    (i : ι) : shapley (tradingGame Q r) i =
      ∑ k ∈ Finset.univ.filter fun k => i ∈ Q k, r k / (Q k).card := by
  rw [funext (tradingGame_eq Q r), shapley_sum_games, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => shapley_unanimity (hQ k) (r k) i

/-- The equal division of each return is in the core of the trading game. -/
theorem claim_5_3_trading_shapley_core {Q : κ → Finset ι} {r : κ → ℝ} (hQ : ∀ k, (Q k).Nonempty)
    (hr : ∀ k, 0 ≤ r k) :
    (fun i => ∑ k ∈ Finset.univ.filter fun k => i ∈ Q k, r k / (Q k).card) ∈
      core (tradingGame Q r) := by
  rw [← funext (claim_5_3_trading_shapley hQ r)]
  exact theorem_5_2_1_c (claim_5_3_trading_convex hQ hr)

/-! ### Membership in the core as a minimum cut problem -/

/-- The nodes of the network: the sets `Q k`, the countries, and the source (`true`) and the sink
(`false`). -/
abbrev TradingNode (κ ι : Type*) : Type _ := κ ⊕ (ι ⊕ Bool)

omit [Fintype ι] in
/-- The capacities of the network for the payoff vector `y`. -/
def tradingCapacity (Q : κ → Finset ι) (r : κ → ℝ) (y : ι → ℝ) :
    TradingNode κ ι → TradingNode κ ι → ℝ
  | .inr (.inr true), .inl k => r k
  | .inl k, .inr (.inl i) => if i ∈ Q k then 1 + ∑ l, r l else 0
  | .inr (.inl i), .inr (.inr false) => y i
  | _, _ => 0

/-- A cut: a set of nodes with the source and without the sink. -/
def IsTradingCut (X : Finset (TradingNode κ ι)) : Prop :=
  Sum.inr (Sum.inr true) ∈ X ∧ Sum.inr (Sum.inr false) ∉ X

/-- The capacity of a set `X` of nodes: the capacity of all edges that leave `X`. -/
def tradingCutCapacity [DecidableEq κ] (Q : κ → Finset ι) (r : κ → ℝ) (y : ι → ℝ)
    (X : Finset (TradingNode κ ι)) : ℝ :=
  ∑ a ∈ X, ∑ b ∈ Xᶜ, tradingCapacity Q r y a b

omit [Fintype ι] in
/-- The capacities are not negative when the returns and the payoffs are not negative. -/
theorem tradingCapacity_nonneg {Q : κ → Finset ι} {r : κ → ℝ} {y : ι → ℝ} (hr : ∀ k, 0 ≤ r k)
    (hy : ∀ i, 0 ≤ y i) (a b : TradingNode κ ι) : 0 ≤ tradingCapacity Q r y a b := by
  have h : 0 ≤ ∑ l, r l := Finset.sum_nonneg fun l _ => hr l
  rcases a with k | i | _ | _ <;> rcases b with l | j | _ | _ <;> simp only [tradingCapacity] <;>
    first
    | exact le_rfl
    | exact hr _
    | exact hy _
    | (split_ifs <;> linarith)

/-- The capacity of a cut: the returns of the sets outside the cut, the edges from the sets in the
cut to countries outside it, and the payoffs of the countries in the cut. -/
theorem tradingCutCapacity_eq [DecidableEq κ] (Q : κ → Finset ι) (r : κ → ℝ) (y : ι → ℝ)
    {X : Finset (TradingNode κ ι)} (hX : IsTradingCut X) : tradingCutCapacity Q r y X =
      (∑ k, if Sum.inl k ∈ X then 0 else r k) +
        (∑ k, ∑ i, if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then 1 + ∑ l, r l else 0) +
          ∑ i, if Sum.inr (Sum.inl i) ∈ X then y i else 0 := by
  have h1 : tradingCutCapacity Q r y X =
      ∑ a, if a ∈ X then ∑ b, if b ∈ X then 0 else tradingCapacity Q r y a b else 0 := by
    rw [tradingCutCapacity, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∈ X))
      fun b hb => ite_eq_left (Finset.mem_filter.1 hb).2, zero_add]
    refine Finset.sum_congr (by ext; simp) fun b hb => ?_
    rw [ite_eq_right (by simpa using hb)]
  rw [h1]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, hX.1, hX.2, tradingCapacity, ↓reduceIte,
    ite_self, Finset.sum_const_zero, add_zero, zero_add]
  have h2 : ∀ k, (if Sum.inl k ∈ X then ∑ i, (if Sum.inr (Sum.inl i) ∈ X then 0 else
      if i ∈ Q k then 1 + ∑ l, r l else 0) else 0) =
      ∑ i, if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then 1 + ∑ l, r l else 0 := by
    intro k
    by_cases hk : Sum.inl k ∈ X
    · rw [ite_eq_left hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : Sum.inr (Sum.inl i) ∈ X <;> simp [hk, hi]
    · simp [hk]
  rw [Finset.sum_congr rfl fun k _ => h2 k]
  ring

/-- **Topkis, p. 244** (Deng and Papadimitriou): membership in the core of the trading game is a
minimum cut problem. The payoff vector `y` is in the core if and only if it is not negative, adds up
to the sum of all returns, and in the network with the capacities `tradingCapacity Q r y` the cut
that consists of the source only is a minimum cut. -/
theorem claim_5_3_trading_min_cut [DecidableEq κ] {Q : κ → Finset ι} {r : κ → ℝ}
    (hr : ∀ k, 0 ≤ r k) (y : ι → ℝ) :
    y ∈ core (tradingGame Q r) ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = ∑ k, r k ∧
      ∀ X : Finset (TradingNode κ ι), IsTradingCut X →
        tradingCutCapacity Q r y {Sum.inr (Sum.inr true)} ≤ tradingCutCapacity Q r y X := by
  have hs : IsTradingCut ({Sum.inr (Sum.inr true)} : Finset (TradingNode κ ι)) := by
    simp [IsTradingCut]
  have hs' : tradingCutCapacity Q r y {Sum.inr (Sum.inr true)} = ∑ k, r k := by
    rw [tradingCutCapacity_eq Q r y hs]
    simp
  have hsplit : ∀ S : Finset ι,
      ∑ k, r k = tradingGame Q r S + ∑ k, if Q k ⊆ S then 0 else r k := fun S => by
    rw [tradingGame, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [mem_core, tradingGame_univ, hs']
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : ∀ i, 0 ≤ y i := fun i => by
      have h3 := h2 {i}
      rw [Finset.sum_singleton] at h3
      exact (Finset.sum_nonneg fun k _ => hr k).trans h3
    refine ⟨h0, h1, fun X hX => ?_⟩
    rw [tradingCutCapacity_eq Q r y hX]
    have hR : 0 ≤ ∑ l, r l := Finset.sum_nonneg fun l _ => hr l
    have p1 : 0 ≤ ∑ k, if Sum.inl k ∈ X then 0 else r k :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hr k]
    have p2 : ∀ k i, 0 ≤ if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then
        1 + ∑ l, r l else 0 := fun k i => by split_ifs <;> linarith
    have p2' : 0 ≤ ∑ k, ∑ i, if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then
        1 + ∑ l, r l else 0 :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => p2 k i
    have p3 : 0 ≤ ∑ i, if Sum.inr (Sum.inl i) ∈ X then y i else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [h0 i]
    by_cases hbad : ∃ k i, Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k
    · obtain ⟨k, i, hki⟩ := hbad
      have q1 := Finset.single_le_sum (fun i _ => p2 k i) (Finset.mem_univ i)
      have q2 := Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => p2 k i) (Finset.mem_univ k)
      rw [ite_eq_left hki] at q1
      linarith
    · set S : Finset ι := Finset.univ.filter fun i => Sum.inr (Sum.inl i) ∈ X with hS
      have q1 : ∑ k, (if Q k ⊆ S then 0 else r k) ≤ ∑ k, if Sum.inl k ∈ X then 0 else r k := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : Sum.inl k ∈ X
        · have : Q k ⊆ S := fun i hi => by
            rw [hS, Finset.mem_filter]
            refine ⟨Finset.mem_univ i, ?_⟩
            by_contra hiX
            exact hbad ⟨k, i, hk, hiX, hi⟩
          rw [ite_eq_left this, ite_eq_left hk]
        · rw [ite_eq_right hk]
          split_ifs
          · exact hr k
          · exact le_rfl
      have q2 := h2 S
      have q3 := hsplit S
      rw [hS, Finset.sum_filter, ← hS] at q2
      linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h1, fun S => ?_⟩
    classical
    let X : Finset (TradingNode κ ι) := Finset.univ.filter fun a =>
      Sum.elim (fun k => Q k ⊆ S) (Sum.elim (fun i => i ∈ S) fun b => b = true) a
    have mk : ∀ k, Sum.inl k ∈ X ↔ Q k ⊆ S := fun k => by simp [X]
    have mi : ∀ i, Sum.inr (Sum.inl i) ∈ X ↔ i ∈ S := fun i => by simp [X]
    have hX : IsTradingCut X := by simp [IsTradingCut, X]
    have h3 := h2 X hX
    rw [tradingCutCapacity_eq Q r y hX] at h3
    have q2 : ∑ k, ∑ i, (if Sum.inl k ∈ X ∧ Sum.inr (Sum.inl i) ∉ X ∧ i ∈ Q k then
        1 + ∑ l, r l else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ite_eq_right ?_
      rintro ⟨a, b, d⟩
      exact b ((mi i).2 ((mk k).1 a d))
    rw [q2] at h3
    simp only [mk, mi] at h3
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at h3
    linarith [hsplit S]

/-! ### An instance -/

/-- An instance: three countries, with the return `6` for all three together and the return `2` for
the countries `0` and `1`. The Shapley value is `(3, 3, 2)`. -/
theorem claim_5_3_trading_instance :
    IsConvexGame (tradingGame (![{0, 1, 2}, {0, 1}] : Fin 2 → Finset (Fin 3)) ![6, 2]) ∧
      shapley (tradingGame (![{0, 1, 2}, {0, 1}] : Fin 2 → Finset (Fin 3)) ![6, 2]) =
        ![3, 3, 2] := by
  have hQ : ∀ k, ((![{0, 1, 2}, {0, 1}] : Fin 2 → Finset (Fin 3)) k).Nonempty := by decide
  refine ⟨claim_5_3_trading_convex hQ fun k => by fin_cases k <;> simp, funext fun i => ?_⟩
  have c1 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  have c2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [claim_5_3_trading_shapley hQ, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases i <;> simp [c1] <;> norm_num

end Topkis.ConvexGames
