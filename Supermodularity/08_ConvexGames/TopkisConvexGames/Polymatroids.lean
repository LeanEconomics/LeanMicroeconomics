/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisConvexGames.CoreExtremePoints

/-!
# Polymatroids

Topkis, *Supermodularity and Complementarity*, p. 210, and the remarks on polymatroids on
pp. 215-217, which the book states without proof.

* `IsPolymatroidRank`, `polymatroid`, `polymatroidBase`: the definitions of p. 210, with (5.1.1).
* `claim_5_1_base_eq_core`, `claim_5_1_core_eq_base`: the relation of bases and cores. The base of
  the polymatroid of `g` is the core of the convex game `dualGame g S = g M - g (M \ S)`, and the
  core of an increasing convex game is the base of a polymatroid.
* `claim_5_1_core_translate`: the core of any convex game is a translate of the base of a
  polymatroid.
* `truncatedGreedy g π k`: the greedy algorithm for a polymatroid (Edmonds), where the players after
  the first `k` receive `0`.
* `claim_5_2_polymatroid_linear_max` (p. 215), `claim_5_2_polymatroid_lex_max` (p. 215): it solves
  linear and lexicographic linear programs over a polymatroid.
* `claim_5_2_polymatroid_extremePoints` (p. 217): it generates the extreme points.
* `claim_5_2_polymatroid_converse` (p. 216, Dunstan and Welsh): if for all positive coefficients a
  greedy payoff vector solves the linear program over the set (5.1.1), then `g` is submodular.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-- A **polymatroid rank function** (Topkis, p. 210). -/
structure IsPolymatroidRank [DecidableEq ι] (g : Finset ι → ℝ) : Prop where
  empty : g ∅ = 0
  monotone : Monotone g
  submodular : SubmodularOn g Set.univ

omit [Fintype ι] in
/-- The **polymatroid** (5.1.1) of `g` (Topkis, p. 210). -/
def polymatroid (g : Finset ι → ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∀ S : Finset ι, ∑ i ∈ S, y i ≤ g S}

/-- The **base** of the polymatroid of `g` (Topkis, p. 210). -/
def polymatroidBase (g : Finset ι → ℝ) : Set (ι → ℝ) :=
  {y | y ∈ polymatroid g ∧ ∑ i, y i = g Finset.univ}

omit [Fintype ι] in
/-- An instance: the function `min |S| 1` is a polymatroid rank function. -/
theorem isPolymatroidRank_instance [DecidableEq ι] :
    IsPolymatroidRank fun S : Finset ι => if S = ∅ then (0 : ℝ) else 1 where
  empty := by simp
  monotone S T hST := by
    by_cases hS : S = ∅
    · simp only [hS, ↓reduceIte]
      split_ifs <;> norm_num
    · have hT : T ≠ ∅ := fun e => hS (Finset.subset_empty.1 (e ▸ hST))
      simp [hS, hT]
  submodular S _ T _ := by
    change -(if S = ∅ then (0 : ℝ) else 1) + -(if T = ∅ then (0 : ℝ) else 1) ≤
      -(if S ∪ T = ∅ then (0 : ℝ) else 1) + -(if S ∩ T = ∅ then (0 : ℝ) else 1)
    by_cases hS : S = ∅ <;> by_cases hT : T = ∅
    · simp [hS, hT]
    · simp [hS, hT]
    · simp [hS, hT]
    · simp only [hS, hT, Finset.union_eq_empty, and_self, ↓reduceIte]
      split_ifs <;> norm_num

/-! ### Bases and cores -/

/-- The dual of a set function: `S ↦ g M - g (M \ S)`. -/
def dualGame [DecidableEq ι] (g : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  g Finset.univ - g Sᶜ

/-- The dual of the dual of a function with `g ∅ = 0` is the function. -/
theorem dualGame_dualGame [DecidableEq ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0) :
    dualGame (dualGame g) = g := by
  funext S
  simp [dualGame, h0]

/-- **Topkis, p. 210** (Shapley): for a polymatroid rank function `g` the game `dualGame g` is an
increasing convex game, and its core is the base of the polymatroid. -/
theorem claim_5_1_base_eq_core [DecidableEq ι] {g : Finset ι → ℝ} (h : IsPolymatroidRank g) :
    IsConvexGame (dualGame g) ∧ Monotone (dualGame g) ∧
      polymatroidBase g = core (dualGame g) := by
  have hmono : Monotone (dualGame g) := fun S T hST =>
    sub_le_sub_left (h.monotone (Finset.compl_subset_compl.2 hST)) _
  have h0 : dualGame g ∅ = 0 := by simp [dualGame]
  refine ⟨⟨h0, fun S _ T _ => ?_⟩, hmono, ?_⟩
  · have := h.submodular (Set.mem_univ Sᶜ) (Set.mem_univ Tᶜ)
    change -g Sᶜ + -g Tᶜ ≤ -g (Sᶜ ∪ Tᶜ) + -g (Sᶜ ∩ Tᶜ) at this
    change dualGame g S + dualGame g T ≤ dualGame g (S ∪ T) + dualGame g (S ∩ T)
    simp only [dualGame, Finset.compl_union, Finset.compl_inter]
    linarith
  · ext y
    rw [mem_core]
    have hN : dualGame g Finset.univ = g Finset.univ := by simp [dualGame, h.empty]
    rw [hN]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      refine ⟨h2, fun S => ?_⟩
      have h3 := h1 Sᶜ
      have h4 := Finset.sum_add_sum_compl S y
      rw [dualGame]
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun i => ?_, fun S => ?_⟩, h1⟩
      · have h3 := h2 {i}
        have h4 := hmono (Finset.empty_subset {i})
        rw [Finset.sum_singleton] at h3
        rw [h0] at h4
        exact h4.trans h3
      · have h3 := h2 Sᶜ
        have h4 := Finset.sum_add_sum_compl S y
        rw [dualGame, compl_compl] at h3
        linarith

/-- **Topkis, p. 210** (Shapley): the core of an increasing convex game `f` is the base of the
polymatroid with rank function `S ↦ f N - f (N \ S)`. -/
theorem claim_5_1_core_eq_base [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hm : Monotone f) :
    IsPolymatroidRank (dualGame f) ∧ core f = polymatroidBase (dualGame f) := by
  have h1 : IsPolymatroidRank (dualGame f) := by
    refine ⟨by simp [dualGame], fun S T hST =>
      sub_le_sub_left (hm (Finset.compl_subset_compl.2 hST)) _, fun S _ T _ => ?_⟩
    have := convexGame_union_inter h Sᶜ Tᶜ
    change -dualGame f S + -dualGame f T ≤ -dualGame f (S ∪ T) + -dualGame f (S ∩ T)
    simp only [dualGame, Finset.compl_union, Finset.compl_inter]
    linarith
  refine ⟨h1, ?_⟩
  rw [(claim_5_1_base_eq_core h1).2.2, dualGame_dualGame h.empty]

/-- **Topkis, p. 210**, for every convex game: after subtracting the payoffs `f {i}` that the
players earn alone, the game is convex and increasing, so the core is a translate of the base of a
polymatroid. -/
theorem claim_5_1_core_translate [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    IsPolymatroidRank (dualGame fun S => f S - ∑ i ∈ S, f {i}) ∧ ∀ y : ι → ℝ, y ∈ core f ↔
      (fun i => y i - f {i}) ∈ polymatroidBase (dualGame fun S => f S - ∑ i ∈ S, f {i}) := by
  have hc : IsConvexGame fun S => f S - ∑ i ∈ S, f {i} := by
    refine ⟨by simp [h.empty], fun S _ T _ => ?_⟩
    change f S - ∑ i ∈ S, f {i} + (f T - ∑ i ∈ T, f {i}) ≤
      f (S ∪ T) - ∑ i ∈ S ∪ T, f {i} + (f (S ∩ T) - ∑ i ∈ S ∩ T, f {i})
    have h1 := convexGame_union_inter h S T
    have h2 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun i => f {i})
    linarith
  have hm : Monotone fun S => f S - ∑ i ∈ S, f {i} := by
    intro S T hST
    have key : ∀ D : Finset ι, f S - ∑ i ∈ S, f {i} ≤ f (S ∪ D) - ∑ i ∈ S ∪ D, f {i} := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | insert k D _ ih =>
        rw [Finset.union_insert]
        by_cases hk : k ∈ S ∪ D
        · rwa [Finset.insert_eq_of_mem hk]
        · have h1 := supermodularOn_finset_iff_marginal.1 h.supermodular
            (Finset.empty_subset (S ∪ D)) k hk
          rw [insert_empty_eq, h.empty] at h1
          rw [Finset.sum_insert hk]
          linarith
    have := key T
    rwa [Finset.union_eq_right.2 hST] at this
  obtain ⟨h1, h2⟩ := claim_5_1_core_eq_base hc hm
  refine ⟨h1, fun y => ?_⟩
  rw [← h2, mem_core, mem_core]
  simp only [Finset.sum_sub_distrib, sub_left_inj, sub_le_sub_iff_right]

/-! ### The greedy algorithm for a polymatroid -/

/-- The payoffs of the greedy algorithm for a polymatroid: the first `k` players of `π` receive
their marginal values, the others `0`. -/
def truncatedGreedy (g : Finset ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ) (i : ι) : ℝ :=
  if (π.symm i : ℕ) < k then greedy g π i else 0

/-- The greedy payoffs for an increasing function are not negative. -/
theorem greedy_nonneg {g : Finset ι → ℝ} (h : Monotone g) (π : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    0 ≤ greedy g π i :=
  sub_nonneg.2 (h (ahead_mono π (Nat.le_succ _)))

/-- For a submodular function the greedy payoffs of a coalition are at most its value. -/
theorem greedy_sum_le [DecidableEq ι] {g : Finset ι → ℝ} (h : SubmodularOn g Set.univ)
    (π : Fin (Fintype.card ι) ≃ ι) (S : Finset ι) : ∑ i ∈ S, greedy g π i ≤ g S - g ∅ := by
  have h1 := greedy_acceptable h π S
  have h2 : ∀ i, greedy (fun S => -g S) π i = -greedy g π i := fun i => by
    simp only [greedy]; ring
  simp only [h2, Finset.sum_neg_distrib] at h1
  linarith

/-- The payoffs of the greedy algorithm are in the polymatroid. -/
theorem truncatedGreedy_mem [DecidableEq ι] {g : Finset ι → ℝ} (h : IsPolymatroidRank g)
    (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ) : truncatedGreedy g π k ∈ polymatroid g := by
  constructor
  · intro i
    rw [truncatedGreedy]
    split_ifs
    · exact greedy_nonneg h.monotone π i
    · exact le_rfl
  · intro S
    have h1 := greedy_sum_le h.submodular π S
    rw [h.empty, sub_zero] at h1
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
    rw [truncatedGreedy]
    split_ifs
    · exact le_rfl
    · exact greedy_nonneg h.monotone π i

/-- Without truncation the greedy payoffs are in the base. -/
theorem greedy_mem_polymatroidBase [DecidableEq ι] {g : Finset ι → ℝ} (h : IsPolymatroidRank g)
    (π : Fin (Fintype.card ι) ≃ ι) : greedy g π ∈ polymatroidBase g := by
  have h1 := truncatedGreedy_mem h π (Fintype.card ι)
  have h2 : truncatedGreedy g π (Fintype.card ι) = greedy g π := funext fun i => by
    simp [truncatedGreedy]
  rw [h2] at h1
  exact ⟨h1, by rw [greedy_sum_univ, h.empty, sub_zero]⟩

/-- The truncated greedy payoffs maximize `∑ yᵢ • rᵢ` over the polymatroid, for weights in an
ordered real vector space that decrease along `π`, are `≥ 0` for the first `k` players and `≤ 0`
for the others. -/
theorem polymatroid_weighted_max {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    {π : Fin (Fintype.card ι) ≃ ι} {k : ℕ} {r : ι → E} (hr : Antitone fun j => r (π j))
    (hpos : ∀ i, (π.symm i : ℕ) < k → 0 ≤ r i) (hneg : ∀ i, k ≤ (π.symm i : ℕ) → r i ≤ 0)
    {y : ι → ℝ} (hy : y ∈ polymatroid g) :
    ∑ i, y i • r i ≤ ∑ i, truncatedGreedy g π k i • r i := by
  have h1 := perm_weighted_sum_nonneg (π := π)
    (r := fun i => if (π.symm i : ℕ) < k then r i else 0) (x := fun i => greedy g π i - y i)
    (fun a b hab => by
      simp only [Equiv.symm_apply_apply]
      have hab' : (a : ℕ) ≤ b := hab
      split_ifs with h1 h2 h2
      · exact hr hab
      · omega
      · exact hpos _ (by simpa using h2)
      · exact le_rfl)
    (fun j hj => by
      rw [Finset.sum_sub_distrib, greedy_sum_ahead g π hj, h0, sub_zero]
      exact sub_nonneg.2 (hy.2 _))
    (Or.inr fun i => by
      split_ifs with h1
      · exact hpos i h1
      · exact le_rfl)
  refine sub_nonneg.1 (h1.trans ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [truncatedGreedy]
  split_ifs with h2
  · exact le_of_eq (sub_smul _ _ _)
  · rw [smul_zero, zero_smul, zero_sub, ← smul_neg]
    exact smul_nonneg (hy.1 i) (neg_nonneg.2 (hneg i (not_lt.1 h2)))

/-- There are a permutation and a number `k` as needed in `polymatroid_weighted_max`, for weights in
a linearly ordered space. -/
theorem exists_perm_truncation {E : Type*} [AddCommGroup E] [LinearOrder E] (r : ι → E) :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧ (Antitone fun j => r (π j)) ∧
      (∀ i, (π.symm i : ℕ) < k → 0 ≤ r i) ∧ ∀ i, k ≤ (π.symm i : ℕ) → r i ≤ 0 := by
  obtain ⟨π, hπ⟩ := exists_perm_monotone fun i => OrderDual.toDual (r i)
  have hanti : Antitone fun j => r (π j) := fun a b hab => hπ hab
  have hA : ahead π (Finset.univ.filter fun i => 0 ≤ r i).card =
      Finset.univ.filter fun i => 0 ≤ r i := by
    refine ahead_eq_of_before fun a ha b hb => ?_
    by_contra hlt
    have h1 := hanti (not_lt.1 hlt)
    simp only [Equiv.apply_symm_apply] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hb (ha.trans h1)
  refine ⟨π, (Finset.univ.filter fun i => 0 ≤ r i).card, Finset.card_le_univ _, hanti,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [← mem_ahead, hA] at hi
    exact (Finset.mem_filter.1 hi).2
  · rw [← not_lt, ← mem_ahead, hA] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (not_le.1 hi).le

/-- **Topkis, p. 215** (Edmonds): the greedy algorithm with a suitable permutation maximizes any
linear function over a polymatroid. The permutation lists the players by decreasing coefficient, and
the players with negative coefficients receive `0`. -/
theorem claim_5_2_polymatroid_linear_max [DecidableEq ι] {g : Finset ι → ℝ}
    (h : IsPolymatroidRank g) (c : ι → ℝ) :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧
      truncatedGreedy g π k ∈ argmaxOn (fun y => ∑ i, c i * y i) (polymatroid g) := by
  obtain ⟨π, k, hk, h1, h2, h3⟩ := exists_perm_truncation c
  exact ⟨π, k, hk, truncatedGreedy_mem h π k, fun y hy => by
    simpa only [smul_eq_mul, mul_comm] using polymatroid_weighted_max h.empty h1 h2 h3 hy⟩

/-- **Topkis, p. 215**: the result for polymatroids that corresponds to Theorem 5.2.2. The greedy
algorithm with a suitable permutation maximizes `(r^{(1)} · y, …, r^{(m)} · y)` lexicographically
over a polymatroid. -/
theorem claim_5_2_polymatroid_lex_max [DecidableEq ι] {g : Finset ι → ℝ}
    (h : IsPolymatroidRank g) {m : ℕ} (r : Fin m → ι → ℝ) :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧
      truncatedGreedy g π k ∈
        argmaxOn (fun y => toLex fun l => ∑ i, r l i * y i) (polymatroid g) := by
  have := lex_posSMulMono m
  obtain ⟨π, k, hk, h1, h2, h3⟩ := exists_perm_truncation fun i => toLex fun l => r l i
  refine ⟨π, k, hk, truncatedGreedy_mem h π k, fun y hy => ?_⟩
  simp only [toLex_linear_eq]
  exact polymatroid_weighted_max h.empty h1 h2 h3 hy

omit [Fintype ι] in
/-- A polymatroid is a convex set. -/
theorem polymatroid_convex (g : Finset ι → ℝ) : Convex ℝ (polymatroid g) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun S => ?_⟩
  have hs : ∑ i ∈ S, (a • x + b • y) i = a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hs]
  calc a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i ≤ a * g S + b * g S :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 S) ha)
          (mul_le_mul_of_nonneg_left (hy.2 S) hb)
    _ = g S := by rw [← add_mul, hab, one_mul]

/-- The payoffs of the greedy algorithm are extreme points of the polymatroid. -/
theorem truncatedGreedy_mem_extremePoints [DecidableEq ι] {g : Finset ι → ℝ}
    (h : IsPolymatroidRank g) (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ) :
    truncatedGreedy g π k ∈ (polymatroid g).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨truncatedGreedy_mem h π k, fun y hy z hz hyz => ?_⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := hyz
  have he' : ∀ i, a * y i + b * z i = truncatedGreedy g π k i := fun i => congrFun he i
  have hzero : ∀ i, k ≤ (π.symm i : ℕ) → y i = 0 := fun i hi => by
    have h1 := he' i
    rw [truncatedGreedy, ite_eq_right (not_lt.2 hi)] at h1
    have h2 := mul_nonneg ha.le (hy.1 i)
    have h3 := mul_nonneg hb.le (hz.1 i)
    exact (mul_eq_zero.1 (by linarith : a * y i = 0)).resolve_left ha.ne'
  have hsum : ∀ j ≤ Fintype.card ι, j ≤ k →
      ∑ i ∈ ahead π j, y i = ∑ i ∈ ahead π j, greedy g π i := by
    intro j hj hjk
    have h1 : ∑ i ∈ ahead π j, greedy g π i =
        a * ∑ i ∈ ahead π j, y i + b * ∑ i ∈ ahead π j, z i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he', truncatedGreedy, ite_eq_left ((mem_ahead.1 hi).trans_le hjk)]
    have h2 := greedy_sum_ahead g π hj
    rw [h.empty, sub_zero] at h2
    have h3 := hy.2 (ahead π j)
    have h4 := hz.2 (ahead π j)
    rw [← h2] at h3 h4
    refine le_antisymm h3 ?_
    by_contra hlt
    have h5 := mul_lt_mul_of_pos_left (not_le.1 hlt) ha
    have h6 := mul_le_mul_of_nonneg_left h4 hb.le
    have h7 : a * ∑ i ∈ ahead π j, greedy g π i + b * ∑ i ∈ ahead π j, greedy g π i =
        ∑ i ∈ ahead π j, greedy g π i := by rw [← add_mul, hab, one_mul]
    linarith
  funext i
  rw [truncatedGreedy]
  split_ifs with hi
  · have h1 := hsum _ (π.symm i).2 hi
    have h2 := hsum _ (π.symm i).2.le hi.le
    have h3 := ahead_succ π (π.symm i)
    rw [Nat.succ_eq_add_one, h3, Finset.sum_insert (notMem_ahead π _),
      Finset.sum_insert (notMem_ahead π _), h2, Equiv.apply_symm_apply] at h1
    exact add_right_cancel h1
  · exact hzero i (not_lt.1 hi)

/-- **Topkis, p. 217** (Edmonds): the extreme points of a polymatroid are the payoffs that the
greedy algorithm generates with the different permutations `π` and numbers `k ≤ n`. -/
theorem claim_5_2_polymatroid_extremePoints [DecidableEq ι] {g : Finset ι → ℝ}
    (h : IsPolymatroidRank g) : (polymatroid g).extremePoints ℝ =
      {y | ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧
        y = truncatedGreedy g π k} := by
  refine subset_antisymm ?_ ?_
  · have hfin : {y | ∃ (π : Fin (Fintype.card ι) ≃ ι) (k : ℕ), k ≤ Fintype.card ι ∧
        y = truncatedGreedy g π k}.Finite := by
      refine (Set.finite_range fun p : (Fin (Fintype.card ι) ≃ ι) × Fin (Fintype.card ι + 1) =>
        truncatedGreedy g p.1 p.2).subset ?_
      rintro _ ⟨π, k, hk, rfl⟩
      exact ⟨(π, ⟨k, Nat.lt_succ_of_le hk⟩), rfl⟩
    have hhull := convexHull_eq_of_linear_max hfin (polymatroid_convex g) (by
        rintro _ ⟨π, k, _, rfl⟩
        exact truncatedGreedy_mem h π k) fun c => by
      obtain ⟨π, k, hk, hmax⟩ := claim_5_2_polymatroid_linear_max h c
      exact ⟨_, ⟨π, k, hk, rfl⟩, hmax.2⟩
    rw [← hhull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨π, k, _, rfl⟩
    exact truncatedGreedy_mem_extremePoints h π k

/-- **Topkis, p. 216** (Dunstan and Welsh): let `g ∅ = 0`. If for all positive coefficients `c` the
greedy algorithm with some permutation that lists the players by decreasing coefficient generates a
maximum of `c · y` over the set (5.1.1), then `g` is submodular (and increasing). -/
theorem claim_5_2_polymatroid_converse [DecidableEq ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (h : ∀ c : ι → ℝ, (∀ i, 0 < c i) → ∃ π : Fin (Fintype.card ι) ≃ ι,
      (Antitone fun j => c (π j)) ∧
        greedy g π ∈ argmaxOn (fun y => ∑ i, c i * y i) (polymatroid g)) :
    IsPolymatroidRank g := by
  have key : ∀ {A B C : Finset ι}, A ⊆ B → B ⊆ C → ∃ x ∈ polymatroid g,
      ∑ i ∈ A, x i = g A ∧ ∑ i ∈ B, x i = g B ∧ ∑ i ∈ C, x i = g C := by
    intro A B C hAB hBC
    obtain ⟨ρ, hA, hB, hC⟩ := exists_perm_of_subset hAB hBC
    obtain ⟨π, hπ, hmax⟩ := h (fun i => (Fintype.card ι : ℝ) - (ρ.symm i : ℕ)) fun i =>
      sub_pos.2 (Nat.cast_lt.2 (ρ.symm i).2)
    have hah : ∀ D : Finset ι, ahead ρ D.card = D → ahead π D.card = D := fun D hD => by
      refine ahead_eq_of_before fun a ha b hb => ?_
      by_contra hlt
      have h1 := hπ (not_lt.1 hlt)
      simp only [Equiv.apply_symm_apply, sub_le_sub_iff_left, Nat.cast_le] at h1
      rw [← hD, mem_ahead] at ha hb
      omega
    have hs : ∀ D : Finset ι, ahead ρ D.card = D → ∑ i ∈ D, greedy g π i = g D := fun D hD => by
      have := lemma_5_2_1_a h0 π (Finset.card_le_univ D)
      rwa [hah D hD] at this
    exact ⟨_, hmax.1, hs A hA, hs B hB, hs C hC⟩
  refine ⟨h0, fun S T hST => ?_, fun S _ T _ => ?_⟩
  · obtain ⟨x, hx, h1, h2, _⟩ := key hST (subset_refl T)
    rw [← h1, ← h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ => hx.1 i
  · change -g S + -g T ≤ -g (S ∪ T) + -g (S ∩ T)
    obtain ⟨x, hx, h1, h2, h3⟩ := key (Finset.inter_subset_left (s₁ := S) (s₂ := T))
      (Finset.subset_union_left (s₁ := S) (s₂ := T))
    have h4 := hx.2 T
    have h5 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := x)
    linarith

end Topkis.ConvexGames
