/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisActivityGames.ProcurementGame
import TopkisNetworksPlanning.SelectionProblem

/-!
# The activity selection game

Topkis, *Supermodularity and Complementarity*, Section 5.5.4 (pp. 253-255); the membership problem
of the same section is in `CoreMembership`.

A coalition selects activities among the public ones and those of its members. Activity `j` has the
return `r j`, of any sign, and `b j k ≥ 0` is paid if `j` is selected and `k` is not. Activity
levels are vectors of zeros and ones; `levels X` is the vector of the selection `X`. The costs
`b j j` play no role. With the notation of project 05, the return is `selectionProfit r b X`.

* `selectionLevels`, `selectionReturn`, `IsSelectionModel`: the model. `claim_5_5_4_selections` is
  the correspondence of vectors and selections, `claim_5_5_4_charFn` and `claim_5_5_4_optimal` the
  relation to the selection problem of Section 3.7.3.
* `claim_5_5_4_game`, `claim_5_5_4_playable`, `claim_5_5_4_complementarity`, `claim_5_5_4_statics`.
* `claim_5_5_4_min_cut`: the selection problem of a coalition as a minimum cut problem.
* `claim_5_5_4_parameter` and later theorems: returns that depend on a parameter. The vectors of
  returns that satisfy the assumptions need not be a lattice, `claim_5_5_4_returns_not_lattice`;
  `claim_5_5_4_returns` has the conclusions for all vectors of returns.
* `claim_5_5_4_trading`: the trading game of Section 5.3.4 is an activity selection game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames
open Topkis.NetworksPlanning

variable {ι A T : Type*}

/-! ### Selections and vectors of zeros and ones -/

/-- The vectors of zeros and ones, the set `L` of the activity selection game (Topkis, p. 254). -/
def selectionLevels (A : Type*) : Set (A → ℝ) := Set.univ.pi fun _ => {0, 1}

/-- The vector of activity levels of a selection `X`: `1` for the selected activities. -/
def levels [DecidableEq A] (X : Finset A) (a : A) : ℝ := if a ∈ X then 1 else 0

/-- The activities that are available to coalition `S` (Topkis, p. 254). -/
def available [Fintype A] [DecidableEq ι] (o : A → Option ι) (S : Finset ι) : Finset A :=
  Finset.univ.filter fun a => ∀ i ∈ o a, i ∈ S

/-- The profit `g(x)` in the activity selection game (Topkis, p. 254). It does not depend on the
coalition. -/
def selectionReturn [Fintype A] (r : A → ℝ) (b : A → A → ℝ) (x : A → ℝ) (_S : Finset ι) : ℝ :=
  ∑ j, r j * x j - ∑ j, ∑ k, b j k * x j * (1 - x k)

/-- The assumptions on the **activity selection game** (Topkis, p. 254): the costs are nonnegative,
and the public activities alone earn no positive profit. -/
structure IsSelectionModel [Fintype A] (o : A → Option ι) (r : A → ℝ) (b : A → A → ℝ) : Prop where
  cost_nonneg : ∀ j k, 0 ≤ b j k
  public_profit : ∀ x ∈ coalitionSet o (selectionLevels A) ∅,
    selectionReturn r b x (∅ : Finset ι) ≤ 0

variable {o : A → Option ι} {r : A → ℝ} {b : A → A → ℝ}

/-- Membership in the set of available activities. -/
theorem mem_available [Fintype A] [DecidableEq ι] {S : Finset ι} {a : A} :
    a ∈ available o S ↔ ∀ i, o a = some i → i ∈ S := by
  simp [available]

/-- More activities are available to a larger coalition. -/
theorem available_mono [Fintype A] [DecidableEq ι] {S S' : Finset ι} (h : S ⊆ S') :
    available o S ⊆ available o S' :=
  fun _ ha => mem_available.2 fun i hi => h (mem_available.1 ha i hi)

/-- The activities available to `S ∩ S'` are those available to both coalitions. -/
theorem available_inter [Fintype A] [DecidableEq A] [DecidableEq ι] (S S' : Finset ι) :
    available o (S ∩ S') = available o S ∩ available o S' := by
  ext a
  simp only [Finset.mem_inter, mem_available]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

/-- The activities available to `S ∪ S'` are those available to one of the coalitions, since each
activity has at most one owner. -/
theorem available_union [Fintype A] [DecidableEq A] [DecidableEq ι] (S S' : Finset ι) :
    available o (S ∪ S') = available o S ∪ available o S' := by
  ext a
  simp only [Finset.mem_union, mem_available]
  cases h : o a with
  | none => simp
  | some i => simp

variable [DecidableEq A]

/-- The vector of the empty selection. -/
theorem levels_empty : levels (∅ : Finset A) = 0 := funext fun a => by simp [levels]

/-- The vector of a selection consists of zeros and ones. -/
theorem levels_mem (X : Finset A) : levels X ∈ selectionLevels A := fun a _ => by
  by_cases h : a ∈ X <;> simp [levels, h]

/-- The join of the vectors of two selections. -/
theorem levels_sup (X Y : Finset A) : levels X ⊔ levels Y = levels (X ∪ Y) := funext fun a => by
  by_cases h : a ∈ X <;> by_cases h' : a ∈ Y <;> simp [levels, h, h']

/-- The meet of the vectors of two selections. -/
theorem levels_inf (X Y : Finset A) : levels X ⊓ levels Y = levels (X ∩ Y) := funext fun a => by
  by_cases h : a ∈ X <;> by_cases h' : a ∈ Y <;> simp [levels, h, h']

/-- The vectors of selections are ordered as the selections. -/
theorem levels_le {X Y : Finset A} : levels X ≤ levels Y ↔ X ⊆ Y := by
  constructor
  · intro h a ha
    by_contra h'
    have := h a
    simp only [levels, ha, h', ↓reduceIte] at this
    linarith
  · intro h a
    by_cases ha : a ∈ X
    · simp [levels, ha, h ha]
    · simp only [levels, ha, ↓reduceIte]
      split_ifs <;> norm_num

variable [Fintype A]

omit [Fintype A] in
/-- Each vector of zeros and ones belongs to a selection. -/
theorem exists_levels [Finite A] {x : A → ℝ} (hx : x ∈ selectionLevels A) :
    ∃ X : Finset A, x = levels X := by
  classical
  cases nonempty_fintype A
  refine ⟨Finset.univ.filter fun a => x a = 1, funext fun a => ?_⟩
  rcases hx a trivial with h | h
  · simp [levels, h]
  · simp only [Set.mem_singleton_iff] at h
    simp [levels, h]

omit [Fintype A] in
/-- **Vectors and selections** (Topkis, p. 254): the vectors in `L` correspond one-to-one to the
selections of activities. -/
theorem claim_5_5_4_selections [Finite A] :
    Set.BijOn (levels : Finset A → A → ℝ) Set.univ (selectionLevels A) :=
  ⟨fun X _ => levels_mem X, fun _ _ _ _ h => subset_antisymm (levels_le.1 h.le) (levels_le.1 h.ge),
    fun _ hx => (exists_levels hx).imp fun _ h => ⟨trivial, h.symm⟩⟩

/-- A selection is feasible for a coalition when all selected activities are available to it. -/
theorem levels_mem_coalitionSet [DecidableEq ι] {S : Finset ι} {X : Finset A} :
    levels X ∈ coalitionSet o (selectionLevels A) S ↔ X ⊆ available o S := by
  constructor
  · intro h a ha
    rw [mem_available]
    intro i hi
    by_contra hS
    have := h.2 a i hi hS
    simp [levels, ha] at this
  · refine fun h => ⟨levels_mem X, fun a i ha hi => ?_⟩
    have : a ∉ X := fun hX => hi (mem_available.1 (h hX) i ha)
    simp [levels, this]

/-- The profit of the vector of a selection is the profit in the selection problem of Section
3.7.3. -/
theorem selectionReturn_levels (r : A → ℝ) (b : A → A → ℝ) (X : Finset A) (S : Finset ι) :
    selectionReturn r b (levels X) S = selectionProfit r b X := by
  have h1 : ∑ j, r j * levels X j = ∑ j ∈ X, r j := by
    simp [levels]
  have h2 : ∀ j, ∑ k, b j k * levels X j * (1 - levels X k) =
      if j ∈ X then ∑ k ∈ Xᶜ, b j k else 0 := fun j => by
    by_cases hj : j ∈ X
    · rw [← Finset.sum_add_sum_compl X]
      have h3 : ∑ k ∈ X, b j k * levels X j * (1 - levels X k) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [levels, hk]
      have h4 : ∑ k ∈ Xᶜ, b j k * levels X j * (1 - levels X k) = ∑ k ∈ Xᶜ, b j k :=
        Finset.sum_congr rfl fun k hk => by simp [levels, hj, Finset.mem_compl.1 hk]
      rw [h3, h4, zero_add]
      simp [hj]
    · simp [levels, hj]
  rw [selectionReturn, h1, Finset.sum_congr rfl fun j _ => h2 j, selectionProfit, edgeCapacity]
  simp

variable [DecidableEq ι]

/-! ### The game -/

/-- **The optimal activity levels of a coalition are the optimal selections** from its available
activities (Topkis, p. 254). -/
theorem claim_5_5_4_optimal (S : Finset ι) (X : Finset A) :
    levels X ∈ optimalLevels o (selectionReturn r b) (selectionLevels A) S ↔
      X ∈ optimalSelections r b (available o S) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨levels_mem_coalitionSet.1 h1, fun Y hY => ?_⟩
    have := h2 _ (levels_mem_coalitionSet.2 hY)
    simpa only [selectionReturn_levels] using this
  · rintro ⟨h1, h2⟩
    refine ⟨levels_mem_coalitionSet.2 h1, fun y hy => ?_⟩
    obtain ⟨Y, rfl⟩ := exists_levels hy.1
    simpa only [selectionReturn_levels] using h2 Y (levels_mem_coalitionSet.1 hy)

/-- **The value of a coalition is the maximum profit** in the selection problem with its available
activities (Topkis, p. 254). -/
theorem claim_5_5_4_charFn (S : Finset ι) :
    charFn o (selectionReturn r b) (selectionLevels A) S = maxProfit r b (available o S) := by
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b (available o S)
  rw [maxProfit_eq hX, charFn_eq_of_optimal ((claim_5_5_4_optimal S X).2 hX),
    selectionReturn_levels]

omit [Fintype A] [DecidableEq A] [DecidableEq ι] in
/-- The set of the vectors of zeros and ones is compact. -/
theorem selectionLevels_isCompact : IsCompact (selectionLevels A) :=
  isCompact_univ_pi fun _ => (Set.toFinite _).isCompact

omit [DecidableEq A] [DecidableEq ι] in
/-- **The activity selection game is playable** (Topkis, p. 254). -/
theorem claim_5_5_4_playable : IsPlayable o (selectionReturn r b) (selectionLevels A) := by
  refine ⟨selectionLevels_isCompact, fun S => ContinuousOn.upperSemicontinuousOn ?_⟩
  unfold selectionReturn
  fun_prop

omit [DecidableEq A] [DecidableEq ι] in
/-- **The activity selection game is an activity optimization game** (Topkis, p. 254). -/
theorem claim_5_5_4_game (h : IsSelectionModel o r b) :
    IsActivityGame o (selectionReturn r b) (selectionLevels A) where
  zero_mem := fun _ _ => Or.inl rfl
  nonneg := fun x hx a => by
    rcases hx a trivial with h | h
    · exact h.ge
    · exact (h : x a = 1) ▸ zero_le_one
  bddAbove := claim_5_5_4_playable.bddAbove
  zero_return := by simp [selectionReturn]
  public_return := h.public_profit

omit [DecidableEq A] [DecidableEq ι] in
/-- **The profit is supermodular** in the vector of activity levels, so the activities are
complementary (Topkis, p. 254). -/
theorem claim_5_5_4_profit_supermodular (hb : ∀ j k, 0 ≤ b j k) (S : Finset ι) :
    SupermodularOn (fun x => selectionReturn r b x S) (selectionLevels A) := by
  classical
  intro x hx y hy
  obtain ⟨X, rfl⟩ := exists_levels hx
  obtain ⟨Y, rfl⟩ := exists_levels hy
  simp only [levels_sup, levels_inf, selectionReturn_levels]
  exact lemma_3_7_4 r hb (Set.mem_univ X) (Set.mem_univ Y)

omit [DecidableEq A] in
/-- **Complementarity** (Topkis, p. 254): the activity selection game is an activity optimization
game with complementarity. -/
theorem claim_5_5_4_complementarity (h : IsSelectionModel o r b) :
    IsComplementaryActivityGame o (selectionReturn r b) (selectionLevels A) :=
  ⟨claim_5_5_4_game h, tool_box_sublattice _, fun _ hp _ hq =>
    claim_5_5_4_profit_supermodular h.cost_nonneg (∅ : Finset ι) hp.1 hq.1⟩

omit [DecidableEq A] in
/-- **Consequences** (Topkis, p. 254): the game is convex, the values are attained, and the optimal
selections increase with the coalition, as do the greatest and the least one. -/
theorem claim_5_5_4_statics (h : IsSelectionModel o r b) :
    IsConvexGame (charFn o (selectionReturn r b) (selectionLevels A)) ∧
      (∀ S, IsGreatest ((fun x => selectionReturn r b x S) ''
        coalitionSet o (selectionLevels A) S)
          (charFn o (selectionReturn r b) (selectionLevels A) S)) ∧
        IncreasingCorrOn (optimalLevels o (selectionReturn r b) (selectionLevels A)) Set.univ ∧
          IncreasingExtremes (optimalLevels o (selectionReturn r b) (selectionLevels A))
            Set.univ :=
  claim_5_4_statics (claim_5_5_4_complementarity h) claim_5_5_4_playable

/-! ### Minimum cuts for the selection problems of the coalitions -/

omit [DecidableEq A] in
/-- The sum of the returns of a selection is at most the sum of all positive returns. -/
theorem sum_le_positive (r : A → ℝ) (X : Finset A) : ∑ j ∈ X, r j ≤ ∑ j with 0 < r j, r j := by
  classical
  rw [Finset.sum_filter]
  calc ∑ j ∈ X, r j ≤ ∑ j ∈ X, if 0 < r j then r j else 0 := Finset.sum_le_sum fun j _ => by
        split_ifs with h
        · exact le_rfl
        · exact not_lt.1 h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun j _ _ => by
        split_ifs with h
        · exact h.le
        · exact le_rfl

omit [DecidableEq A] [Fintype A] in
/-- The total cost of a selection is nonnegative. -/
theorem edgeCapacity_nonneg (hb : ∀ j k, 0 ≤ b j k) (X Y : Finset A) : 0 ≤ edgeCapacity b X Y :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hb j k

/-- The returns in which the activities outside `M` are given the return `-K`. -/
def penalizedReturns (r : A → ℝ) (M : Finset A) (K : ℝ) (a : A) : ℝ := if a ∈ M then r a else -K

/-- If `K` exceeds the sum of the positive returns, the selection problem with all activities and
the returns `-K` outside `M` has the optimal selections and the maximum profit of the problem with
the activities in `M` only. -/
theorem penalized_optimal (hb : ∀ j k, 0 ≤ b j k) {M : Finset A} {K : ℝ}
    (hK : ∑ j with 0 < r j, r j < K) :
    optimalSelections (penalizedReturns r M K) b Finset.univ = optimalSelections r b M ∧
      maxProfit (penalizedReturns r M K) b Finset.univ = maxProfit r b M := by
  have h1 : ∀ X ⊆ M, selectionProfit (penalizedReturns r M K) b X = selectionProfit r b X :=
    fun X hX => by
      have h : ∀ j ∈ X, penalizedReturns r M K j = r j := fun j hj => by
        simp only [penalizedReturns, hX hj, ↓reduceIte]
      rw [selectionProfit, selectionProfit, Finset.sum_congr rfl h]
  have h2 : ∀ X, ¬X ⊆ M → selectionProfit (penalizedReturns r M K) b X < 0 := fun X hX => by
    obtain ⟨a, ha, haM⟩ := Finset.not_subset.1 hX
    have hpos : 0 ≤ ∑ j with 0 < r j, r j :=
      Finset.sum_nonneg fun j hj => (Finset.mem_filter.1 hj).2.le
    have h3 : ∑ j ∈ X.erase a, penalizedReturns r M K j ≤
        ∑ j ∈ (X.erase a).filter (· ∈ M), r j := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ M <;> simp only [penalizedReturns, hj, ↓reduceIte, le_refl]
      linarith
    have h4 := sum_le_positive r ((X.erase a).filter (· ∈ M))
    have h5 := Finset.add_sum_erase X (penalizedReturns r M K) ha
    have h6 := edgeCapacity_nonneg hb X Xᶜ
    have h7 : penalizedReturns r M K a = -K := by simp [penalizedReturns, haM]
    rw [selectionProfit]
    linarith
  have h0 : ∀ ρ : A → ℝ, selectionProfit ρ b ∅ = 0 := fun ρ => by
    simp [selectionProfit, edgeCapacity]
  have hopt : optimalSelections (penalizedReturns r M K) b Finset.univ =
      optimalSelections r b M := by
    ext X
    constructor
    · rintro ⟨-, hX⟩
      have hXM : X ⊆ M := by
        by_contra h
        have h8 := hX ∅ (Finset.empty_subset _)
        rw [h0] at h8
        exact absurd (h2 X h) (not_lt.2 h8)
      refine ⟨hXM, fun Y hY => ?_⟩
      have := hX Y (Finset.subset_univ Y)
      rwa [h1 X hXM, h1 Y hY] at this
    · rintro ⟨hXM, hX⟩
      refine ⟨Finset.subset_univ X, fun Y _ => ?_⟩
      rw [h1 X hXM]
      by_cases hY : Y ⊆ M
      · rw [h1 Y hY]
        exact hX Y hY
      · refine (h2 Y hY).le.trans ?_
        rw [← h0 r]
        exact hX ∅ (Finset.empty_subset _)
  refine ⟨hopt, ?_⟩
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b M
  rw [maxProfit_eq hX, maxProfit_eq (hopt ▸ hX), h1 X hX.1]

/-- **Minimum cut problems for the coalitions** (Topkis, p. 254): for each coalition `S` the optimal
selections and the value of the characteristic function are found from a minimum cut problem as in
Lemma 3.7.5. Here the activities that are not available to `S` stay in the network with the return
`-K`, where `K` exceeds the sum of the positive returns. For the greedy algorithm with `n` players
the values of `n` nonempty coalitions are needed, hence `n` such problems. -/
theorem claim_5_5_4_min_cut (hb : ∀ j k, 0 ≤ b j k) {K : ℝ} (hK : ∑ j with 0 < r j, r j < K)
    (S : Finset ι) :
    (∀ X : Finset A, levels X ∈ optimalLevels o (selectionReturn r b) (selectionLevels A) S ↔
      addSource X ∈ minCuts (selectionNetwork (penalizedReturns r (available o S) K) b)
        (Sum.inr false) (Sum.inr true)) ∧
      charFn o (selectionReturn r b) (selectionLevels A) S =
        ∑ j with 0 < penalizedReturns r (available o S) K j,
          penalizedReturns r (available o S) K j -
            minCutValue (selectionNetwork (penalizedReturns r (available o S) K) b)
              (Sum.inr false) (Sum.inr true) := by
  obtain ⟨h1, h2⟩ := penalized_optimal (M := available o S) hb hK
  refine ⟨fun X => ?_, ?_⟩
  · rw [claim_5_5_4_optimal, ← h1, lemma_3_7_5]
  · rw [claim_5_5_4_charFn, ← h2, lemma_3_7_5_value]

/-! ### Returns with a parameter -/

variable {R : T → A → ℝ}

omit [DecidableEq A] [DecidableEq ι] in
/-- **Complementary parameter** (Topkis, p. 254): the parameter is complementary if each return
increases with it. -/
theorem claim_5_5_4_parameter [Preorder T] (hR : ∀ j, Monotone fun t => R t j) :
    IsActivityParameter o (fun t => selectionReturn (R t) b) (selectionLevels A) := by
  rw [activityParameter_iff]
  intro S S' x y t t' _ hxy ht _ _
  have h1 : ∑ j, (R t' j - R t j) * x j ≤ ∑ j, (R t' j - R t j) * y j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (sub_nonneg.2 (hR j ht))
  simp only [sub_mul, Finset.sum_sub_distrib] at h1
  simp only [selectionReturn]
  linarith

omit [DecidableEq A] in
/-- **Consequences for the parameter** (Topkis, pp. 254-255): optimal selections, the extreme points
of the core and the Shapley value increase with the parameter. -/
theorem claim_5_5_4_parameter_statics [Preorder T] [Fintype ι]
    (h : ∀ t, IsSelectionModel o (R t) b) (hR : ∀ j, Monotone fun t => R t j)
    (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn o (selectionReturn (R t) b) (selectionLevels A)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels o (selectionReturn (R t) b)
      (selectionLevels A) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  exact claim_5_4_parameter_statics (fun t => claim_5_5_4_complementarity (h t))
    (claim_5_5_4_parameter hR)

omit [DecidableEq ι] [DecidableEq A] in
/-- **Supermodular parameter** (Topkis, p. 255): the parameter is supermodular if each return is
supermodular in it. -/
theorem claim_5_5_4_supermodular [Lattice T]
    (hR : ∀ j, SupermodularOn (fun t => R t j) Set.univ) :
    IsSupermodularParameter o (fun t => selectionReturn (R t) b) (selectionLevels A) := by
  intro S x hx t _ t' _
  have h1 : ∑ j, (R t j + R t' j) * x j ≤ ∑ j, (R (t ⊔ t') j + R (t ⊓ t') j) * x j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (hR j (Set.mem_univ t) (Set.mem_univ t')) (by
        rcases hx.1 j trivial with h | h
        · exact h.ge
        · exact (h : x j = 1) ▸ zero_le_one)
  simp only [add_mul, Finset.sum_add_distrib] at h1
  simp only [selectionReturn]
  linarith

omit [DecidableEq A] [DecidableEq ι] in
/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 255). -/
theorem claim_5_5_4_supermodular_charFn [Lattice T] (h : ∀ t, IsSelectionModel o (R t) b)
    (hR : ∀ j, Monotone fun t => R t j) (hR' : ∀ j, SupermodularOn (fun t => R t j) Set.univ)
    (S : Finset ι) :
    SupermodularOn (fun t => charFn o (selectionReturn (R t) b) (selectionLevels A) S)
      Set.univ := by
  classical
  exact theorem_5_4_5 (fun t => claim_5_5_4_complementarity (h t)) (claim_5_5_4_parameter hR)
    (claim_5_5_4_supermodular hR') S

omit [DecidableEq ι] [DecidableEq A] in
/-- **Parameters with one component for each activity** (Topkis, p. 255): the parameter is
supermodular if `T` is a sublattice of `ℝ^m` and the return of activity `j` depends only on the
component `j`. If each return increases with its component, the parameter is also complementary. -/
theorem claim_5_5_4_separate_components (P : Sublattice (A → ℝ)) (ρ : A → ℝ → ℝ) :
    IsSupermodularParameter o (fun t : P => selectionReturn (fun j => ρ j (t.1 j)) b)
      (selectionLevels A) ∧ ((∀ j, Monotone (ρ j)) → IsActivityParameter o
        (fun t : P => selectionReturn (fun j => ρ j (t.1 j)) b) (selectionLevels A)) :=
  ⟨claim_5_5_4_supermodular fun j => (tool_component (ρ j) P j).1,
    fun h => claim_5_5_4_parameter fun j _ _ ht => h j (ht j)⟩

omit [DecidableEq A] in
/-- **The vector of returns as the parameter** (Topkis, p. 255). For all vectors `r` of returns,
also those for which the public activities alone earn a profit, the optimal selections of each
coalition increase with `r`, the parameter `r` is complementary for the characteristic function, so
the greedy payoffs and the Shapley value increase with `r`, and the characteristic function is
supermodular in `r`. -/
theorem claim_5_5_4_returns [Fintype ι] (o : A → Option ι) (hb : ∀ j k, 0 ≤ b j k)
    (f : (A → ℝ) → Finset ι → ℝ)
    (hf : f = fun r => charFn o (selectionReturn r b) (selectionLevels A)) :
    (∀ S, IncreasingCorrOn (fun r => optimalLevels o (selectionReturn r b)
      (selectionLevels A) S) Set.univ) ∧ IsComplementaryParameter f ∧
        (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun r => greedy (f r) π) ∧
          (Monotone fun r => shapley (f r)) ∧
            ∀ S, SupermodularOn (fun r => f r S) Set.univ := by
  classical
  have hfv : ∀ r S, f r S = maxProfit r b (available o S) := fun r S => by
    rw [hf]
    exact claim_5_5_4_charFn S
  have hc : IsComplementaryParameter f := by
    rw [claim_5_2_complementary_iff]
    intro S S' hS r r' hr
    have h1 := maxProfit_supermodular hb r r' (available o S') (available o S)
    rw [sup_eq_right.2 hr, inf_eq_left.2 hr, Finset.union_eq_left.2 (available_mono hS),
      Finset.inter_eq_right.2 (available_mono hS)] at h1
    simp only [hfv]
    linarith
  refine ⟨fun S r _ r' _ hr x hx y hy => ?_, hc, theorem_5_2_7_a hc, theorem_5_2_7_b hc,
    fun S r _ r' _ => ?_⟩
  · obtain ⟨X, rfl⟩ := exists_levels hx.1.1
    obtain ⟨Y, rfl⟩ := exists_levels hy.1.1
    have h1 := optimalSelections_inducedLE hb hr (subset_refl (available o S))
      ((claim_5_5_4_optimal S X).1 hx) ((claim_5_5_4_optimal S Y).1 hy)
    rw [levels_inf, levels_sup]
    exact ⟨(claim_5_5_4_optimal S _).2 h1.1, (claim_5_5_4_optimal S _).2 h1.2⟩
  · have h1 := maxProfit_supermodular hb r r' (available o S) (available o S)
    rw [Finset.union_self, Finset.inter_self] at h1
    simpa only [hfv] using h1

omit [DecidableEq ι] in
/-- **The admissible vectors of returns need not be a lattice.** The book takes the vector of all
returns as a complementary and supermodular parameter (Topkis, p. 255). The parameter set of a
family of activity selection games contains only vectors for which the public activities alone earn
no positive profit. With two public activities and all costs `1`, the returns `(1, -1)` and
`(-1, 1)` have this property, but their join `(1, 1)` does not. Hence Theorem 5.4.5 applies to
sublattices of the set of admissible vectors, and `claim_5_5_4_returns` does without this set. -/
theorem claim_5_5_4_returns_not_lattice :
    ¬IsSublattice {r : Fin 2 → ℝ |
      IsSelectionModel (fun _ => (none : Option ι)) r fun _ _ => 1} := by
  intro h
  have hval : ∀ (r : Fin 2 → ℝ) (x : Fin 2 → ℝ), selectionReturn r (fun _ _ => 1) x
      (∅ : Finset ι) = r 0 * x 0 + r 1 * x 1 - (x 0 * (1 - x 0) + x 0 * (1 - x 1) +
        (x 1 * (1 - x 0) + x 1 * (1 - x 1))) := fun r x => by
    simp [selectionReturn, Fin.sum_univ_two]
  have h1 : ∀ s : ℝ, s = 1 ∨ s = -1 → IsSelectionModel (fun _ => (none : Option ι))
      ![s, -s] fun _ _ => 1 := fun s hs => by
    refine ⟨fun _ _ => zero_le_one, fun x hx => ?_⟩
    have h0 : x 0 = 0 ∨ x 0 = 1 := hx.1 0 trivial
    have h0' : x 1 = 0 ∨ x 1 = 1 := hx.1 1 trivial
    rw [hval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h0 with h0 | h0 <;> rcases h0' with h0' | h0' <;> rw [h0, h0'] <;>
      rcases hs with rfl | rfl <;> norm_num
  have h2 := (h.supClosed (h1 1 (Or.inl rfl)) (h1 (-1) (Or.inr rfl))).public_profit
    (levels Finset.univ) ⟨levels_mem _, fun _ _ hi => absurd hi (by simp)⟩
  rw [hval] at h2
  simp [levels] at h2
  norm_num at h2

/-! ### The trading game -/

/-- The activities of the trading game: a public activity for each set `Q k` of countries with a
joint return, and one private activity for each country. -/
def tradingOwner {κ : Type*} : κ ⊕ ι → Option ι
  | Sum.inl _ => none
  | Sum.inr i => some i

/-- The returns: `ρ k` for the trade of the countries in `Q k`, and `0` for the participation of a
country. -/
def tradingReturns {κ : Type*} (ρ : κ → ℝ) : κ ⊕ ι → ℝ
  | Sum.inl k => ρ k
  | Sum.inr _ => 0

/-- The costs: `ρ k` is lost for each country of `Q k` that does not participate. -/
def tradingCosts {κ : Type*} (Q : κ → Finset ι) (ρ : κ → ℝ) : κ ⊕ ι → κ ⊕ ι → ℝ
  | Sum.inl k, Sum.inr i => if i ∈ Q k then ρ k else 0
  | _, _ => 0

omit [DecidableEq A] in
/-- The profit in the trading game as an activity selection game. -/
theorem tradingReturn_eq {κ : Type*} [Fintype κ] [Fintype ι] (Q : κ → Finset ι) (ρ : κ → ℝ)
    (x : κ ⊕ ι → ℝ) (S : Finset ι) :
    selectionReturn (tradingReturns ρ) (tradingCosts Q ρ) x S = ∑ k, (ρ k * x (Sum.inl k) -
      ∑ i ∈ Q k, ρ k * x (Sum.inl k) * (1 - x (Sum.inr i))) := by
  simp only [selectionReturn, Fintype.sum_sum_type, tradingReturns, tradingCosts, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- One term of the profit in the trading game: trade among the countries of `Q k` earns at most
`ρ k`, and nothing if a country of `Q k` does not participate. -/
theorem trading_term_le {κ : Type*} {Q : κ → Finset ι} {ρ : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {S : Finset ι} {x : κ ⊕ ι → ℝ}
    (hx : x ∈ coalitionSet tradingOwner (selectionLevels (κ ⊕ ι)) S) (k : κ) :
    ρ k * x (Sum.inl k) - ∑ i ∈ Q k, ρ k * x (Sum.inl k) * (1 - x (Sum.inr i)) ≤
      if Q k ⊆ S then ρ k else 0 := by
  have h01 : ∀ a, 0 ≤ x a ∧ x a ≤ 1 := fun a => by
    rcases hx.1 a trivial with h | h
    · rw [show x a = 0 from h]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [show x a = 1 from h]
      exact ⟨zero_le_one, le_rfl⟩
  have h1 : 0 ≤ ρ k * x (Sum.inl k) := mul_nonneg (hρ k) (h01 _).1
  have h2 : ∀ i ∈ Q k, 0 ≤ ρ k * x (Sum.inl k) * (1 - x (Sum.inr i)) := fun i _ =>
    mul_nonneg h1 (sub_nonneg.2 (h01 _).2)
  split_ifs with h
  · have h3 := Finset.sum_nonneg h2
    have h4 := mul_le_mul_of_nonneg_left (h01 (Sum.inl k)).2 (hρ k)
    linarith
  · obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 h
    have h3 := Finset.single_le_sum h2 hi
    rw [hx.2 (Sum.inr i) i rfl hiS, sub_zero, mul_one] at h3
    linarith

/-- **The trading game is an activity selection game** (Topkis, pp. 244 and 253). In the trading
game of Section 5.3.4 (p. 243) the countries in each nonempty set `Q k` earn `ρ k ≥ 0` together if
all of them belong to the coalition. This is the characteristic function of the activity selection
game with a public activity for each `k`, a private activity for each country, and a cost `ρ k` for
each country of `Q k` that does not take part. In particular it is an instance of the model. -/
theorem claim_5_5_4_trading {κ : Type*} [Fintype κ] [Fintype ι]
    {Q : κ → Finset ι} (hQ : ∀ k, (Q k).Nonempty) {ρ : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) :
    IsSelectionModel tradingOwner (tradingReturns ρ) (tradingCosts Q ρ) ∧
      ∀ S, charFn tradingOwner (selectionReturn (tradingReturns ρ) (tradingCosts Q ρ))
        (selectionLevels (κ ⊕ ι)) S = ∑ k with Q k ⊆ S, ρ k := by
  refine ⟨⟨fun j k => ?_, fun x hx => ?_⟩, fun S => ?_⟩
  · rcases j with j | j <;> rcases k with k | k <;> simp only [tradingCosts, le_refl]
    split_ifs
    · exact hρ j
    · exact le_rfl
  · rw [tradingReturn_eq]
    refine Finset.sum_nonpos fun k _ => (trading_term_le hρ hx k).trans ?_
    have h : ¬Q k ⊆ ∅ := fun h => (hQ k).ne_empty (Finset.subset_empty.1 h)
    simp only [h, ↓reduceIte, le_refl]
  · let z : κ ⊕ ι → ℝ := Sum.elim (fun k => if Q k ⊆ S then 1 else 0) fun i =>
      if i ∈ S then 1 else 0
    have hz : z ∈ coalitionSet tradingOwner (selectionLevels (κ ⊕ ι)) S := by
      refine ⟨fun a _ => ?_, fun a i ha hi => ?_⟩
      · rcases a with k | i
        · by_cases h : Q k ⊆ S <;> simp [z, h]
        · by_cases h : i ∈ S <;> simp [z, h]
      · rcases a with k | j
        · exact absurd ha (by simp [tradingOwner])
        · obtain rfl : j = i := Option.some.inj ha
          simp [z, hi]
    have h2 : selectionReturn (tradingReturns ρ) (tradingCosts Q ρ) z S =
        ∑ k with Q k ⊆ S, ρ k := by
      rw [tradingReturn_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : Q k ⊆ S
      · have h3 : ∑ i ∈ Q k, ρ k * z (Sum.inl k) * (1 - z (Sum.inr i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [z, h hi]
        rw [h3]
        simp [z, h]
      · simp [z, h]
    rw [charFn_eq_of_optimal (x := z) ⟨hz, fun y hy => ?_⟩, h2]
    simp only
    rw [h2, tradingReturn_eq, Finset.sum_filter]
    exact Finset.sum_le_sum fun k _ => trading_term_le hρ hy k

end Topkis.ActivityGames
