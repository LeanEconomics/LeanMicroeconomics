/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.NNReal.Basic
import TopkisConvexGames.CoreExtremePoints

/-!
# Games with a parameter and population monotonic allocation schemes

Topkis, *Supermodularity and Complementarity*, Section 5.2.2 (pp. 221-223).

* `IsComplementaryParameter F`: the characteristic function `F t S` has increasing differences in
  `(S, t)`; `claim_5_2_complementary_iff` and `claim_5_2_complementary_marginal_iff` give the two
  descriptions in the text. The parameter set is a preordered set, so in particular any partially
  ordered set.
* `theorem_5_2_7_a`, `theorem_5_2_7_b`, `theorem_5_2_7_c`: greedy payoffs, the Shapley value and
  convex combinations of greedy payoffs increase with the parameter.
* `claim_5_2_core_selection`: every vector in the core for one parameter belongs to an increasing
  family of vectors in the cores for all parameters.
* `IsPopulationMonotonic f y`: `y N i` is the payoff of player `i` in the subgame on `N`;
  `claim_5_2_populationMonotonic_core`: the payoffs are in the core of each subgame.
* `theorem_5_2_8_a`, `theorem_5_2_8_b`: the greedy payoffs and the Shapley values of the subgames of
  a convex game are population monotonic allocation schemes.

The proof of Theorem 5.2.8(b) is not the one in the book, which compares the permutations of two
sets of players. Here one player is added at a time and the weights of the coalitions are split.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι T : Type*} [Preorder T]

/-! ### Complementary parameters -/

/-- A family of games `F t` has a **complementary parameter** `t` (Topkis, p. 221): `F t S` has
increasing differences in `(S, t)`. -/
def IsComplementaryParameter (F : T → Finset ι → ℝ) : Prop :=
  IncreasingDiffOn (fun (S : Finset ι) t => F t S) Set.univ

/-- **Topkis, p. 221**: the parameter is complementary when `F t S'' - F t S'` increases with `t`
for all coalitions `S' ⊆ S''`. -/
theorem claim_5_2_complementary_iff {F : T → Finset ι → ℝ} : IsComplementaryParameter F ↔
    ∀ S' S'' : Finset ι, S' ⊆ S'' → Monotone fun t => F t S'' - F t S' := by
  constructor
  · intro h S' S'' hS s t hst
    have := h hS hst trivial trivial trivial trivial
    simp only at this ⊢
    linarith
  · intro h S' S'' s t hS hst _ _ _ _
    have := h S' S'' hS hst
    simp only at this ⊢
    linarith

/-- **Topkis, p. 221**: with a complementary parameter the marginal value of every player to every
coalition increases with the parameter; this is also sufficient. -/
theorem claim_5_2_complementary_marginal_iff [DecidableEq ι] {F : T → Finset ι → ℝ} :
    IsComplementaryParameter F ↔
      ∀ (S : Finset ι) (i : ι), i ∉ S → Monotone fun t => F t (insert i S) - F t S := by
  rw [claim_5_2_complementary_iff]
  constructor
  · exact fun h S i _ => h S _ (Finset.subset_insert i S)
  · intro h S' S'' hS
    have key : ∀ D : Finset ι, Monotone fun t => F t (S' ∪ D) - F t S' := by
      intro D
      induction D using Finset.induction_on with
      | empty => simpa using monotone_const
      | insert i D _ ih =>
        rw [Finset.union_insert]
        by_cases hi : i ∈ S' ∪ D
        · rwa [Finset.insert_eq_of_mem hi]
        · intro s t hst
          have h1 := ih hst
          have h2 := h (S' ∪ D) i hi hst
          simp only at h1 h2 ⊢
          linarith
    have := key S''
    rwa [Finset.union_eq_right.2 hS] at this

/-- An instance: `F t S = t |S|²` for `t ≥ 0` is a family of convex games with a complementary
parameter. -/
theorem complementaryParameter_instance [DecidableEq ι] :
    IsComplementaryParameter (fun (t : NNReal) (S : Finset ι) => (t : ℝ) * squareGame S) ∧
      ∀ t : NNReal, IsConvexGame fun S : Finset ι => (t : ℝ) * squareGame S := by
  refine ⟨claim_5_2_complementary_iff.2 fun S' S'' hS s t hst => ?_, fun t => ⟨by simp [squareGame],
    fun S _ U _ => ?_⟩⟩
  · have h1 : squareGame S' ≤ squareGame S'' := by
      have : (S'.card : ℝ) ≤ S''.card := by exact_mod_cast Finset.card_le_card hS
      simp only [squareGame]
      gcongr
    have h2 : (s : ℝ) ≤ t := hst
    simp only [← mul_sub]
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h1)
  · have := mul_le_mul_of_nonneg_left
      (convexGame_union_inter (squareGame_isConvexGame (ι := ι)).1 S U) t.2
    change (t : ℝ) * squareGame S + t * squareGame U ≤
      t * squareGame (S ∪ U) + t * squareGame (S ∩ U)
    rw [← mul_add, ← mul_add]
    exact this

variable [Fintype ι]

/-! ### Theorem 5.2.7 -/

/-- **Theorem 5.2.7(a)** (Topkis, p. 221): with a complementary parameter the greedy payoff vector
of each permutation increases with the parameter. -/
theorem theorem_5_2_7_a {F : T → Finset ι → ℝ} (h : IsComplementaryParameter F)
    (π : Fin (Fintype.card ι) ≃ ι) : Monotone fun t => greedy (F t) π :=
  fun _ _ hst i => claim_5_2_complementary_iff.1 h _ _
    (ahead_mono π (Nat.le_succ (π.symm i))) hst

/-- **Theorem 5.2.7(b)** (Topkis, p. 221): with a complementary parameter the Shapley value
increases with the parameter. -/
theorem theorem_5_2_7_b [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) : Monotone fun t => shapley (F t) := by
  intro s t hst i
  simp only [shapley_eq]
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (claim_5_2_complementary_iff.1 h _ _ (Finset.subset_insert i S) hst)
    ((claim_5_1_shapley_weights i).1 _).le

/-- The set of the weights on the permutations of the players: `α ≥ 0` with `∑ α(π) = 1`. -/
def permutationWeights (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set ((Fin (Fintype.card ι) ≃ ι) → ℝ) :=
  {α | (∀ π, 0 ≤ α π) ∧ ∑ π, α π = 1}

/-- The set of the weights is convex. -/
theorem permutationWeights_convex [DecidableEq ι] : Convex ℝ (permutationWeights ι) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun π => add_nonneg (mul_nonneg ha (hα.1 π)) (mul_nonneg hb (hβ.1 π)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hα.2, hβ.2, mul_one, mul_one, hab]

/-- The linear map that sends weights `α` on the permutations to `∑ α(π) y(π)`. -/
noncomputable def greedyCombination [DecidableEq ι] (f : Finset ι → ℝ) :
    ((Fin (Fintype.card ι) ≃ ι) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  ∑ π, (LinearMap.proj π).smulRight (greedy f π)

/-- The value of `greedyCombination`. -/
theorem greedyCombination_apply [DecidableEq ι] (f : Finset ι → ℝ)
    (α : (Fin (Fintype.card ι) ≃ ι) → ℝ) :
    greedyCombination f α = ∑ π, α π • greedy f π := by
  simp [greedyCombination]

omit [Preorder T] in
/-- **Theorem 5.2.7(c)**, first statement (Topkis, p. 221): for a convex game `α ↦ ∑ α(π) y(π)` is a
linear function, and it maps the weights `α ≥ 0` with `∑ α(π) = 1` onto the core. -/
theorem theorem_5_2_7_c_onto [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : ∀ t, IsConvexGame (F t)) (t : T) :
    greedyCombination (F t) '' permutationWeights ι = core (F t) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨α, hα, rfl⟩
    rw [greedyCombination_apply]
    exact greedy_combination_mem_core (h t) (fun π _ => hα.1 π) hα.2
  · rw [← convexHull_greedy (h t)]
    refine convexHull_min ?_ (permutationWeights_convex.linear_image _)
    rintro _ ⟨π, rfl⟩
    refine ⟨Pi.single π 1, ⟨fun ρ => ?_, by simp⟩, ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> simp
    rw [greedyCombination_apply, Finset.sum_eq_single π]
    · simp
    · intro ρ _ hρ
      simp [Pi.single_eq_of_ne hρ]
    · simp

/-- **Theorem 5.2.7(c)**, second statement (Topkis, p. 221): with a complementary parameter
`∑ α(π) y(π)` increases with the parameter for all fixed weights `α ≥ 0`. This does not need the
games to be convex. -/
theorem theorem_5_2_7_c_monotone [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) {α : (Fin (Fintype.card ι) ≃ ι) → ℝ} (hα : ∀ π, 0 ≤ α π) :
    Monotone fun t => ∑ π, α π • greedy (F t) π := by
  intro s t hst i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun π _ =>
    mul_le_mul_of_nonneg_left (theorem_5_2_7_a h π hst i) (hα π)

/-- **Theorem 5.2.7(c)** (Topkis, p. 221), both statements. -/
theorem theorem_5_2_7_c [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) (hF : ∀ t, IsConvexGame (F t)) :
    (∀ t, greedyCombination (F t) '' permutationWeights ι = core (F t)) ∧
      ∀ α : (Fin (Fintype.card ι) ≃ ι) → ℝ, (∀ π, 0 ≤ α π) →
        Monotone fun t => ∑ π, α π • greedy (F t) π :=
  ⟨theorem_5_2_7_c_onto hF, fun _ hα => theorem_5_2_7_c_monotone h hα⟩

/-- **Topkis, p. 222**: for convex games with a complementary parameter, each vector in the core for
a parameter `t'` extends to a family of vectors `Y t` in the cores for all parameters `t` that
increases with `t`. -/
theorem claim_5_2_core_selection [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) (hF : ∀ t, IsConvexGame (F t)) {t' : T} {y : ι → ℝ}
    (hy : y ∈ core (F t')) :
    ∃ Y : T → ι → ℝ, Monotone Y ∧ Y t' = y ∧ ∀ t, Y t ∈ core (F t) := by
  rw [← theorem_5_2_7_c_onto hF t'] at hy
  obtain ⟨α, hα, rfl⟩ := hy
  refine ⟨fun t => ∑ π, α π • greedy (F t) π, theorem_5_2_7_c_monotone h hα.1,
    (greedyCombination_apply _ _).symm, fun t => ?_⟩
  exact greedy_combination_mem_core (hF t) (fun π _ => hα.1 π) hα.2

/-- **Topkis, p. 222**, for two parameters `t' ≤ t''`: each vector in the core for `t'` is below a
vector in the core for `t''`, and each vector in the core for `t''` is above a vector in the core
for `t'`. -/
theorem claim_5_2_core_comparison [DecidableEq ι] {F : T → Finset ι → ℝ}
    (h : IsComplementaryParameter F) (hF : ∀ t, IsConvexGame (F t)) {t' t'' : T} (ht : t' ≤ t'') :
    (∀ y ∈ core (F t'), ∃ z ∈ core (F t''), y ≤ z) ∧
      ∀ z ∈ core (F t''), ∃ y ∈ core (F t'), y ≤ z := by
  constructor
  · intro y hy
    obtain ⟨Y, h1, h2, h3⟩ := claim_5_2_core_selection h hF hy
    exact ⟨Y t'', h3 t'', h2 ▸ h1 ht⟩
  · intro z hz
    obtain ⟨Y, h1, h2, h3⟩ := claim_5_2_core_selection h hF hz
    exact ⟨Y t', h3 t', h2 ▸ h1 ht⟩

/-! ### Population monotonic allocation schemes -/

omit [Fintype ι] in
/-- A **population monotonic allocation scheme** (Topkis, p. 222): `y N i` is a payoff for each
coalition `N` and each `i ∈ N`. The payoffs in the subgame on `N` add up to `f N`, and the payoff of
a player does not fall when the set of players grows. The values `y N i` with `i ∉ N` play no
role. -/
def IsPopulationMonotonic (f : Finset ι → ℝ) (y : Finset ι → ι → ℝ) : Prop :=
  (∀ N, ∑ i ∈ N, y N i = f N) ∧ ∀ N' N'' : Finset ι, N' ⊆ N'' → ∀ i ∈ N', y N' i ≤ y N'' i

omit [Fintype ι] in
/-- **Topkis, p. 222**: a population monotonic allocation scheme gives a payoff vector in the core
of each subgame. -/
theorem claim_5_2_populationMonotonic_core {f : Finset ι → ℝ} {y : Finset ι → ι → ℝ}
    (h : IsPopulationMonotonic f y) (N : Finset ι) : y N ∈ coreOn f N :=
  ⟨h.1 N, fun S hS => (h.1 S).symm.trans_le (Finset.sum_le_sum fun i hi => h.2 S N hS i hi)⟩

/-- **Theorem 5.2.8(a)** (Topkis, p. 223): in a convex game the payoffs
`f (S(π, j) ∩ N) - f (S(π, j - 1) ∩ N)` of the players `π(j) ∈ N` are a population monotonic
allocation scheme. They are the greedy payoffs of the subgame on `N`. -/
theorem theorem_5_2_8_a [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) :
    (∀ N j, greedy (restrictGame f N) π (π j) =
      f (ahead π (j + 1) ∩ N) - f (ahead π j ∩ N)) ∧
      IsPopulationMonotonic f fun N => greedy (restrictGame f N) π := by
  refine ⟨fun N j => greedy_apply _ π j, fun N => ?_, fun N' N'' hN i hi => ?_⟩
  · exact (mem_coreOn_of_mem_core_restrict h.empty
      (theorem_5_2_1_a (claim_5_2_subgame_convex h N) π)).1
  · have hi0 : i ∉ ahead π (π.symm i) := by simp [mem_ahead]
    simp only [greedy_eq_marginal, restrictGame]
    rw [Finset.insert_inter_of_mem hi, Finset.insert_inter_of_mem (hN hi)]
    exact supermodularOn_finset_iff_marginal.1 h.supermodular
      (Finset.inter_subset_inter subset_rfl hN) i fun h => hi0 (Finset.mem_inter.1 h).1

omit [Fintype ι] in
/-- The Shapley value of the subgame on `N`: the formula of p. 210 with `N` as set of players. -/
noncomputable def shapleyOn [DecidableEq ι] (f : Finset ι → ℝ) (N : Finset ι) (i : ι) : ℝ :=
  ∑ S ∈ (N.erase i).powerset, shapleyWeight N.card S.card * (f (insert i S) - f S)

/-- With all players this is the Shapley value. -/
theorem shapleyOn_univ [DecidableEq ι] (f : Finset ι → ℝ) (i : ι) :
    shapleyOn f Finset.univ i = shapley f i := by
  rw [shapleyOn, shapley_eq, Finset.card_univ]

omit [Fintype ι] [Preorder T] in
/-- One more player: the weight of a coalition is split between the coalition without and with the
new player. -/
theorem shapleyWeight_split {n s : ℕ} (h : s < n) :
    shapleyWeight n s = shapleyWeight (n + 1) s + shapleyWeight (n + 1) (s + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = s + 1 + m := ⟨n - (s + 1), by omega⟩
  have e1 : s + 1 + m - s - 1 = m := by omega
  have e2 : s + 1 + m + 1 - s - 1 = m + 1 := by omega
  have e3 : s + 1 + m + 1 - (s + 1) - 1 = m := by omega
  have h1 : ((s + 1 + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((s + 1 + m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [shapleyWeight, shapleyWeight, shapleyWeight, e1, e2, e3, Nat.factorial_succ (s + 1 + m),
    Nat.factorial_succ m, Nat.factorial_succ s, ← add_div, div_eq_div_iff h1 (by
      push_cast at h2 ⊢; exact mul_ne_zero h2 h1)]
  push_cast
  ring

omit [Fintype ι] in
/-- The Shapley value of a player after a new player `k` joins: the marginal values to the
coalitions with and without `k`, with the weights for the larger number of players. -/
theorem shapleyOn_insert [DecidableEq ι] (f : Finset ι → ℝ) {N : Finset ι} {i k : ι}
    (hi : i ∈ N) (hk : k ∉ N) : shapleyOn f (insert k N) i =
      ∑ S ∈ (N.erase i).powerset, (shapleyWeight (N.card + 1) S.card * (f (insert i S) - f S) +
        shapleyWeight (N.card + 1) (S.card + 1) *
          (f (insert i (insert k S)) - f (insert k S))) := by
  have hki : k ≠ i := fun e => hk (e ▸ hi)
  have hk' : k ∉ N.erase i := fun h => hk (Finset.mem_of_mem_erase h)
  rw [shapleyOn, Finset.card_insert_of_notMem hk, Finset.erase_insert_of_ne hki,
    Finset.sum_powerset_insert hk', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.card_insert_of_notMem fun h => hk' (Finset.mem_powerset.1 hS h)]

omit [Fintype ι] in
/-- The size of a coalition without player `i`. -/
theorem card_lt_of_mem_powerset_erase [DecidableEq ι] {N S : Finset ι} {i : ι} (hi : i ∈ N)
    (hS : S ∈ (N.erase i).powerset) : S.card < N.card :=
  (Finset.card_le_card (Finset.mem_powerset.1 hS)).trans_lt (Finset.card_erase_lt_of_mem hi)

omit [Fintype ι] in
/-- The Shapley value of a player does not fall when a player joins a convex game. -/
theorem shapleyOn_le_insert [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {N : Finset ι} {i k : ι} (hi : i ∈ N) (hk : k ∉ N) :
    shapleyOn f N i ≤ shapleyOn f (insert k N) i := by
  rw [shapleyOn_insert f hi hk, shapleyOn]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [shapleyWeight_split (card_lt_of_mem_powerset_erase hi hS), add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine supermodularOn_finset_iff_marginal.1 h.supermodular (Finset.subset_insert k S) i ?_
    rw [Finset.mem_insert, not_or]
    exact ⟨fun e => hk (e ▸ hi), fun h' =>
      Finset.notMem_erase i N (Finset.mem_powerset.1 hS h')⟩
  · unfold shapleyWeight; positivity

omit [Fintype ι] in
/-- The Shapley value of a player does not change when players join who contribute nothing. -/
theorem shapleyOn_union_of_null [DecidableEq ι] {f : Finset ι → ℝ} {N : Finset ι} {i : ι}
    (hi : i ∈ N) (D : Finset ι) (h : ∀ S : Finset ι, f (S ∩ N) = f S) :
    shapleyOn f (N ∪ D) i = shapleyOn f N i := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert k D _ ih =>
    rw [Finset.union_insert]
    by_cases hk : k ∈ N ∪ D
    · rwa [Finset.insert_eq_of_mem hk]
    · have hkN : k ∉ N := fun h => hk (Finset.mem_union_left D h)
      have hf : ∀ S, f (insert k S) = f S := fun S => by
        rw [← h (insert k S), Finset.insert_inter_of_notMem hkN, h]
      rw [shapleyOn_insert f (Finset.mem_union_left D hi) hk, ← ih, shapleyOn]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [shapleyWeight_split (card_lt_of_mem_powerset_erase (Finset.mem_union_left D hi) hS),
        Finset.insert_comm i k, hf, hf]
      ring

/-- The Shapley value of the subgame on `N` is the Shapley value of the game `S ↦ f (S ∩ N)` with
all players. -/
theorem shapleyOn_eq_shapley_restrict [DecidableEq ι] (f : Finset ι → ℝ) {N : Finset ι} {i : ι}
    (hi : i ∈ N) : shapleyOn f N i = shapley (restrictGame f N) i := by
  have h1 := shapleyOn_union_of_null (f := restrictGame f N) hi Finset.univ fun S => by
    simp [restrictGame, Finset.inter_assoc]
  rw [Finset.union_eq_right.2 (Finset.subset_univ N), shapleyOn_univ] at h1
  rw [h1, shapleyOn, shapleyOn]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ N := (Finset.mem_powerset.1 hS).trans (Finset.erase_subset i N)
  rw [restrictGame, restrictGame, Finset.inter_eq_left.2 hS',
    Finset.inter_eq_left.2 (Finset.insert_subset hi hS')]

omit [Fintype ι] in
/-- **Theorem 5.2.8(b)** (Topkis, p. 223): the Shapley values of the subgames of a convex game are a
population monotonic allocation scheme. -/
theorem theorem_5_2_8_b [Finite ι] [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    IsPopulationMonotonic f (shapleyOn f) := by
  have := Fintype.ofFinite ι
  refine ⟨fun N => ?_, fun N' N'' hN i hi => ?_⟩
  · rw [Finset.sum_congr rfl fun i hi => shapleyOn_eq_shapley_restrict f hi]
    exact (mem_coreOn_of_mem_core_restrict h.empty
      (theorem_5_2_1_c (claim_5_2_subgame_convex h N))).1
  · have key : ∀ D : Finset ι, shapleyOn f N' i ≤ shapleyOn f (N' ∪ D) i := by
      intro D
      induction D using Finset.induction_on with
      | empty => rw [Finset.union_empty]
      | insert k D _ ih =>
        rw [Finset.union_insert]
        by_cases hk : k ∈ N' ∪ D
        · rwa [Finset.insert_eq_of_mem hk]
        · exact ih.trans (shapleyOn_le_insert h (Finset.mem_union_left D hi) hk)
    have := key N''
    rwa [Finset.union_eq_right.2 hN] at this

end Topkis.ConvexGames
