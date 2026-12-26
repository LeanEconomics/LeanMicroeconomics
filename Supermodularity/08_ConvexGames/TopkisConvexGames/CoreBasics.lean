/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TopkisSupermodularFunctions.Algebra
import TopkisConvexGames.GreedyAlgorithm

/-!
# Cooperative games, convex games and the core

Topkis, *Supermodularity and Complementarity*, Section 5.1 (pp. 208-210): what the text says about
convex games, subgames and the core.

* `claim_5_1_convex_iff_marginal`: a game is convex exactly when marginal values increase.
* `claim_5_1_convex_superadditive`: supermodular with `f ∅ = 0` implies superadditive.
* `restrictGame f N`, the function `S ↦ f (S ∩ N)`, turns statements about the subgame on `N` into
  statements about a game with all players (`mem_coreOn_of_mem_core_restrict`,
  `mem_core_restrict_of_mem_coreOn`).
* `core_convex`, `core_isCompact`: the core is a compact convex set, for every function `f`.
* `claim_5_1_large_core`: the remark on upper bounds for the payoffs.
* `claim_5_1_cost_game`, `claim_5_1_cost_game_cooperative`: cost games; the game `-c` is
  superadditive only if the cost function `c` is subadditive.
* `unanimityGame`, `squareGame`: instances of convex games, the second strictly supermodular.
* `majorityGame`, `claim_5_1_core_empty`: a cooperative game with an empty core.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-! ### Convex games -/

/-- **Topkis, p. 209** (from Theorem 2.6.1 and Corollary 2.6.1): a game is convex exactly when the
marginal value of every player increases with the coalition that the player joins. -/
theorem claim_5_1_convex_iff_marginal [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0) :
    IsConvexGame f ↔ ∀ i : ι, ∀ ⦃S T : Finset ι⦄, S ⊆ T → i ∉ T →
      f (insert i S) - f S ≤ f (insert i T) - f T :=
  ⟨fun h i _ _ hST hi => supermodularOn_finset_iff_marginal.1 h.supermodular hST i hi,
    fun h => ⟨h0, supermodularOn_finset_iff_marginal.2 fun _ _ hST i hi => h i hST hi⟩⟩

/-- **Topkis, p. 209**: a supermodular function with `f ∅ = 0` is superadditive, so a convex game is
a cooperative game. -/
theorem claim_5_1_convex_superadditive [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    IsCooperativeGame f where
  empty := h.empty
  superadditive S T hST := by
    have h1 := h.supermodular (Set.mem_univ S) (Set.mem_univ T)
    have h2 : S ⊓ T = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hST
    rw [h2, h.empty, add_zero] at h1
    exact h1

/-- The inequality of a convex game for unions and intersections of coalitions. -/
theorem convexGame_union_inter [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (S T : Finset ι) : f S + f T ≤ f (S ∪ T) + f (S ∩ T) :=
  h.supermodular (Set.mem_univ S) (Set.mem_univ T)

/-! ### Subgames -/

/-- The subgame on `N`, as a function of all coalitions: the players outside `N` contribute
nothing. -/
def restrictGame [DecidableEq ι] (f : Finset ι → ℝ) (N S : Finset ι) : ℝ :=
  f (S ∩ N)

/-- **Topkis, p. 208**: a subgame of a cooperative game is a cooperative game. -/
theorem claim_5_1_subgame [DecidableEq ι] {f : Finset ι → ℝ} (h : IsCooperativeGame f)
    (N : Finset ι) : IsCooperativeGame (restrictGame f N) where
  empty := by simp [restrictGame, h.empty]
  superadditive S T hST := by
    simp only [restrictGame, Finset.union_inter_distrib_right]
    exact h.superadditive _ _ (hST.mono Finset.inter_subset_left Finset.inter_subset_left)

/-- **Topkis, p. 220** (proof of Theorem 5.2.6): a subgame of a convex game is a convex game. -/
theorem claim_5_2_subgame_convex [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (N : Finset ι) : IsConvexGame (restrictGame f N) where
  empty := by simp [restrictGame, h.empty]
  supermodular S _ T _ := by
    change f (S ∩ N) + f (T ∩ N) ≤ f ((S ∪ T) ∩ N) + f ((S ∩ T) ∩ N)
    rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]
    exact convexGame_union_inter h _ _

variable [Fintype ι]

/-- Membership in the core. -/
theorem mem_core {f : Finset ι → ℝ} {y : ι → ℝ} :
    y ∈ core f ↔ ∑ i, y i = f Finset.univ ∧ ∀ S : Finset ι, f S ≤ ∑ i ∈ S, y i :=
  ⟨fun h => ⟨h.1, fun S => h.2 S (Finset.subset_univ S)⟩, fun h => ⟨h.1, fun S _ => h.2 S⟩⟩

/-- A payoff vector in the core of `S ↦ f (S ∩ N)` is in the core of the subgame on `N`. -/
theorem mem_coreOn_of_mem_core_restrict [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0)
    {N : Finset ι} {y : ι → ℝ} (h : y ∈ core (restrictGame f N)) : y ∈ coreOn f N := by
  rw [mem_core] at h
  obtain ⟨h1, h2⟩ := h
  have hacc : AcceptableOn f N y := fun S hS => by
    have := h2 S
    rwa [restrictGame, Finset.inter_eq_left.2 hS] at this
  refine ⟨le_antisymm ?_ (hacc N subset_rfl), hacc⟩
  have h3 := h2 Nᶜ
  have h4 := Finset.sum_add_sum_compl N y
  simp only [restrictGame, Finset.univ_inter] at h1
  rw [restrictGame, Finset.inter_comm, Finset.inter_compl, h0] at h3
  linarith

/-- A payoff vector in the core of the subgame on `N`, with payoff `0` for the other players, is in
the core of `S ↦ f (S ∩ N)`. -/
theorem mem_core_restrict_of_mem_coreOn [DecidableEq ι] {f : Finset ι → ℝ} {N : Finset ι}
    {y : ι → ℝ} (h : y ∈ coreOn f N) :
    (fun i => if i ∈ N then y i else 0) ∈ core (restrictGame f N) := by
  rw [mem_core]
  refine ⟨?_, fun S => ?_⟩
  · simp only [restrictGame, Finset.univ_inter, Finset.sum_ite_mem]
    exact h.1
  · rw [Finset.sum_ite_mem]
    exact h.2 _ Finset.inter_subset_right

/-! ### The core as a compact convex set -/

/-- The core is convex. -/
theorem core_convex (f : Finset ι → ℝ) : Convex ℝ (core f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_core] at hx hy ⊢
  have hs : ∀ S : Finset ι,
      ∑ i ∈ S, (a • x + b • y) i = a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i := fun S => by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨?_, fun S => ?_⟩
  · rw [hs, hx.1, hy.1, ← add_mul, hab, one_mul]
  · rw [hs]
    calc f S = a * f S + b * f S := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 S) ha)
        (mul_le_mul_of_nonneg_left (hy.2 S) hb)

/-- The core is closed. -/
theorem core_isClosed (f : Finset ι → ℝ) : IsClosed (core f) := by
  have h : core f = {y | ∑ i, y i = f Finset.univ} ∩ ⋂ S : Finset ι, {y | f S ≤ ∑ i ∈ S, y i} := by
    ext y
    simp only [mem_core, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [h]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun S => isClosed_le continuous_const (by fun_prop))

/-- In the core each player receives at least the value of the player alone and at most the marginal
value to the coalition of all others. -/
theorem core_bounds [DecidableEq ι] {f : Finset ι → ℝ} {y : ι → ℝ} (h : y ∈ core f) (i : ι) :
    f {i} ≤ y i ∧ y i ≤ f Finset.univ - f (Finset.univ.erase i) := by
  rw [mem_core] at h
  have h1 := h.2 {i}
  have h2 := h.2 (Finset.univ.erase i)
  have h3 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
  rw [Finset.sum_singleton] at h1
  exact ⟨h1, by linarith [h.1]⟩

/-- The core is compact. -/
theorem core_isCompact (f : Finset ι → ℝ) : IsCompact (core f) := by
  classical
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := fun i => f {i})
    (b := fun i => f Finset.univ - f (Finset.univ.erase i))) (core_isClosed f) fun y hy => ?_
  exact ⟨fun i => (core_bounds hy i).1, fun i => (core_bounds hy i).2⟩

omit [Fintype ι] in
/-- **Topkis, p. 209**: when the payoffs may not exceed `y`, no such vector of the core exists if
`y` is not acceptable; and one exists for all acceptable `y` exactly when the core is large. -/
theorem claim_5_1_large_core (f : Finset ι → ℝ) (N : Finset ι) :
    (∀ y, ¬ AcceptableOn f N y → ¬ ∃ z ∈ coreOn f N, ∀ i ∈ N, z i ≤ y i) ∧
      ((∀ y, AcceptableOn f N y → ∃ z ∈ coreOn f N, ∀ i ∈ N, z i ≤ y i) ↔ LargeCoreOn f N) := by
  refine ⟨fun y hy ⟨z, hz, hzy⟩ => hy fun S hS => ?_, Iff.rfl⟩
  exact (hz.2 S hS).trans (Finset.sum_le_sum fun i hi => hzy i (hS hi))

/-- **Topkis, p. 209**: the cost game with cost function `c` is the cooperative game `-c`. A vector
`y` is in the core of `-c` exactly when the cost shares `-y` add up to the total cost and charge no
coalition more than its own cost; the game `-c` is convex exactly when `c` is submodular. -/
theorem claim_5_1_cost_game [DecidableEq ι] {c : Finset ι → ℝ} (h0 : c ∅ = 0) :
    (∀ x : ι → ℝ, (fun i => -x i) ∈ core (fun S => -c S) ↔
      ∑ i, x i = c Finset.univ ∧ ∀ S : Finset ι, ∑ i ∈ S, x i ≤ c S) ∧
      (IsConvexGame (fun S => -c S) ↔ SubmodularOn c Set.univ) := by
  refine ⟨fun x => ?_, fun h => h.supermodular, fun h => ⟨by simp [h0], h⟩⟩
  rw [mem_core]
  simp only [Finset.sum_neg_distrib, neg_inj, neg_le_neg_iff]

omit [Fintype ι] in
/-- The game `-c` of a cost function `c` is a cooperative game in the sense of p. 208 exactly when
`c ∅ = 0` and `c` is subadditive. The book assumes only `c ∅ = 0`. -/
theorem claim_5_1_cost_game_cooperative [DecidableEq ι] {c : Finset ι → ℝ} :
    IsCooperativeGame (fun S => -c S) ↔
      c ∅ = 0 ∧ ∀ S T : Finset ι, Disjoint S T → c (S ∪ T) ≤ c S + c T := by
  constructor
  · exact fun h => ⟨neg_eq_zero.1 h.empty, fun S T hST => by
      linarith [h.superadditive S T hST]⟩
  · exact fun h => ⟨neg_eq_zero.2 h.1, fun S T hST => by linarith [h.2 S T hST]⟩

/-! ### Instances -/

omit [Fintype ι] in
/-- The unanimity game of a coalition `R`: a coalition earns `1` when it contains `R`. -/
noncomputable def unanimityGame [DecidableEq ι] (R S : Finset ι) : ℝ :=
  if R ⊆ S then 1 else 0

omit [Fintype ι] in
/-- Nonnegative multiples of the unanimity game of a nonempty coalition are convex games. -/
theorem unanimityGame_isConvexGame [DecidableEq ι] {R : Finset ι} (hR : R.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) : IsConvexGame fun S => c * unanimityGame R S where
  empty := by simp [unanimityGame, hR.ne_empty]
  supermodular S _ T _ := by
    change c * unanimityGame R S + c * unanimityGame R T ≤
      c * unanimityGame R (S ∪ T) + c * unanimityGame R (S ∩ T)
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc
    simp only [unanimityGame, Finset.subset_inter_iff]
    by_cases h1 : R ⊆ S <;> by_cases h2 : R ⊆ T
    · simp [h1, h2, h1.trans Finset.subset_union_left]
    · simp [h1, h2, h1.trans Finset.subset_union_left]
    · simp [h1, h2, h2.trans Finset.subset_union_right]
    · simp only [h1, h2, ↓reduceIte, and_self, add_zero]
      split_ifs <;> norm_num

omit [Fintype ι] in
/-- The game in which a coalition earns the square of its size. -/
def squareGame (S : Finset ι) : ℝ :=
  (S.card : ℝ) ^ 2

omit [Fintype ι] in
/-- An instance: `S ↦ |S|²` is a strictly supermodular convex game, for any players. -/
theorem squareGame_isConvexGame [DecidableEq ι] :
    IsConvexGame (squareGame (ι := ι)) ∧ StrictSupermodularOn (squareGame (ι := ι)) Set.univ := by
  have key : ∀ S T : Finset ι, squareGame (S ∪ T) + squareGame (S ∩ T) -
      squareGame S - squareGame T = 2 * ((S \ T).card : ℝ) * ((T \ S).card : ℝ) := by
    intro S T
    have h1 : ((S ∪ T).card : ℝ) = (S ∩ T).card + (S \ T).card + (T \ S).card := by
      have e1 := Finset.card_union_add_card_inter S T
      have e2 := Finset.card_sdiff_add_card_inter S T
      have e3 := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm T S] at e3
      exact_mod_cast (by omega : (S ∪ T).card = (S ∩ T).card + (S \ T).card + (T \ S).card)
    have h2 : (S.card : ℝ) = (S ∩ T).card + (S \ T).card := by
      rw [← Finset.card_sdiff_add_card_inter S T]; push_cast; ring
    have h3 : (T.card : ℝ) = (S ∩ T).card + (T \ S).card := by
      rw [← Finset.card_sdiff_add_card_inter T S, Finset.inter_comm T S]; push_cast; ring
    simp only [squareGame, h1, h2, h3]
    ring
  refine ⟨⟨by simp [squareGame], fun S _ T _ => ?_⟩, fun S _ T _ hST hTS => ?_⟩
  · have : (0 : ℝ) ≤ 2 * ((S \ T).card : ℝ) * ((T \ S).card : ℝ) := by positivity
    change _ ≤ squareGame (S ∪ T) + squareGame (S ∩ T)
    linarith [key S T]
  · have h1 : 0 < (S \ T).card := Finset.card_pos.2 (Finset.sdiff_nonempty.2 hST)
    have h2 : 0 < (T \ S).card := Finset.card_pos.2 (Finset.sdiff_nonempty.2 hTS)
    have : (0 : ℝ) < 2 * ((S \ T).card : ℝ) * ((T \ S).card : ℝ) := by positivity
    change _ < squareGame (S ∪ T) + squareGame (S ∩ T)
    linarith [key S T]

/-- **Topkis, p. 209**, as printed: for every cost function with `c ∅ = 0` the pair `(N, -c)` would
be a cooperative game. This is false: for `c S = |S|²` with two players `-c` is not
superadditive. -/
theorem claim_5_1_cost_game_printed_false :
    ¬ ∀ c : Finset (Fin 2) → ℝ, c ∅ = 0 → IsCooperativeGame fun S => -c S := by
  intro h
  have h1 := (claim_5_1_cost_game_cooperative.1 (h squareGame (by simp [squareGame]))).2 {0} {1}
    (by decide)
  have h2 : (({0} : Finset (Fin 2)) ∪ {1}).card = 2 := by decide
  simp only [squareGame, h2, Finset.card_singleton] at h1
  norm_num at h1

/-- The majority game with three players: a coalition earns `1` when it has two members. -/
def majorityGame (S : Finset (Fin 3)) : ℝ :=
  ((if 2 ≤ S.card then 1 else 0 : ℕ) : ℝ)

/-- **Topkis, p. 209**: the core of a cooperative game can be empty. -/
theorem claim_5_1_core_empty : IsCooperativeGame majorityGame ∧ core majorityGame = ∅ := by
  refine ⟨⟨by simp [majorityGame], fun S T hST => ?_⟩, Set.eq_empty_of_forall_notMem fun y hy => ?_⟩
  · have h : ∀ S T : Finset (Fin 3), Disjoint S T →
        (if 2 ≤ S.card then 1 else 0 : ℕ) + (if 2 ≤ T.card then 1 else 0 : ℕ) ≤
          (if 2 ≤ (S ∪ T).card then 1 else 0 : ℕ) := by decide
    simp only [majorityGame]
    exact_mod_cast h S T hST
  · rw [mem_core] at hy
    have h0 := hy.1
    have h1 := hy.2 {0, 1}
    have h2 := hy.2 {0, 2}
    have h3 := hy.2 {1, 2}
    simp [majorityGame, Fin.sum_univ_three] at h0 h1 h2 h3
    linarith

end Topkis.ConvexGames
