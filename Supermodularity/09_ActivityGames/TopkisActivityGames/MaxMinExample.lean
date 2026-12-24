/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisActivityGames.DesignComparison
import TopkisActivityGames.MaxMinMixed

/-!
# The max-min game need not be convex and its core may be empty

Topkis, *Supermodularity and Complementarity*, Example 5.6.2 (p. 262).

The players `1, 2, 3` of the book are `0, 1, 2 : Fin 3`, and the returns are `0`, `x₁` and `-x₁`.

* `exampleValue`: the characteristic function, computed for all coalitions.
* `exampleGame_eq`: it is the same for all sets of strategies such that the strategies of the first
  player are in `[0, 1]` and include `0` and `1`. The book's finite sets (`example_5_6_2_values`)
  and the sets `[0, 1]` (`claim_5_6_example_interval`) are special cases.
* `example_5_6_2_not_convex`, `example_5_6_2_core_empty`: the conclusions of the example.
* `claim_5_6_example_mixed`, `claim_5_6_example_jointMixed`: mixed strategies change nothing.
-/

namespace Topkis.ActivityGames

open Topkis.SupermodularFunctions Topkis.ConvexGames

/-- The returns of **Example 5.6.2** (Topkis, p. 262), as functions on `ℝ³`: `g₁ = 0`, `g₂ = x₁`
and `g₃ = -x₁`. -/
def exampleReturn (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := (![0, 1, -1] : Fin 3 → ℝ) i * x 0

/-- The three returns in the form of the book. -/
theorem exampleReturn_apply (x : Fin 3 → ℝ) :
    exampleReturn 0 x = 0 ∧ exampleReturn 1 x = x 0 ∧ exampleReturn 2 x = -x 0 := by
  simp [exampleReturn]

/-- **Example 5.6.2** (Topkis, p. 262): each `g i` and each `-g i` is concave, convex, supermodular
and submodular on `ℝ³`. -/
theorem example_5_6_2_well_behaved (i : Fin 3) :
    (ConcaveOn ℝ Set.univ (exampleReturn i) ∧ ConvexOn ℝ Set.univ (exampleReturn i) ∧
      SupermodularOn (exampleReturn i) Set.univ ∧ SubmodularOn (exampleReturn i) Set.univ) ∧
    ConcaveOn ℝ Set.univ (fun x => -exampleReturn i x) ∧
      ConvexOn ℝ Set.univ (fun x => -exampleReturn i x) ∧
      SupermodularOn (fun x => -exampleReturn i x) Set.univ ∧
      SubmodularOn (fun x => -exampleReturn i x) Set.univ := by
  have h1 : ConcaveOn ℝ Set.univ (exampleReturn i) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by simp [exampleReturn]; ring)⟩
  have h2 : ConvexOn ℝ Set.univ (exampleReturn i) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by simp [exampleReturn]; ring)⟩
  have h3 : ∀ x y, exampleReturn i x + exampleReturn i y =
      exampleReturn i (x ⊔ y) + exampleReturn i (x ⊓ y) := fun x y => by
    simp only [exampleReturn, Pi.sup_apply, Pi.inf_apply, ← mul_add, max_add_min]
  have h4 : SupermodularOn (exampleReturn i) Set.univ := fun x _ y _ => (h3 x y).le
  have h5 : SubmodularOn (exampleReturn i) Set.univ := fun x _ y _ => by
    linarith [h3 x y]
  refine ⟨⟨h1, h2, h4, h5⟩, h2.neg, h1.neg, h5, fun x _ y _ => ?_⟩
  linarith [h3 x y]

/-- The max-min game of Example 5.6.2 with the sets of strategies `A i`. -/
def exampleGame (A : Fin 3 → Set ℝ) (i : Fin 3) (x : ∀ k, A k) : ℝ :=
  exampleReturn i fun k => (x k : ℝ)

/-- The characteristic function of Example 5.6.2: `1` for `{1, 2}`, `-1` for `{3}`, and `0` for the
other coalitions. -/
def exampleValue (S : Finset (Fin 3)) : ℝ :=
  if S = {0, 1} then 1 else if S = {2} then -1 else 0

/-- The assumptions on the sets of strategies in the example: they are nonempty, and those of the
first player are in `[0, 1]` and include `0` and `1`. -/
structure IsExampleStrategies (A : Fin 3 → Set ℝ) : Prop where
  nonempty : ∀ i, (A i).Nonempty
  zero_mem : (0 : ℝ) ∈ A 0
  one_mem : (1 : ℝ) ∈ A 0
  bounds : ∀ x ∈ A 0, 0 ≤ x ∧ x ≤ 1

variable {A : Fin 3 → Set ℝ}

/-- The example is a zero-sum game with bounded returns. -/
theorem exampleGame_isZeroSumGame (hA : IsExampleStrategies A) :
    IsZeroSumGame (exampleGame A) where
  bounded i := by
    refine ⟨1, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := hA.bounds _ (x 0).2
    unfold exampleGame exampleReturn
    fin_cases i
    · simp
    · simpa [abs_of_nonneg h1] using h2
    · simpa [abs_of_nonneg h1] using h2
  zero_sum x := by
    simp [exampleGame, exampleReturn, Fin.sum_univ_three]

/-- The return of a coalition is a multiple of the strategy of the first player. -/
theorem exampleGame_return (S : Finset (Fin 3)) (a : ∀ i : {i // i ∈ S}, A i)
    (b : ∀ i : {i // i ∉ S}, A i) : coalitionReturn (exampleGame A) S a b =
      ((if 1 ∈ S then 1 else 0) - if 2 ∈ S then 1 else 0) *
        (joinStrategies (X := fun i => A i) S a b 0 : ℝ) := by
  unfold coalitionReturn exampleGame exampleReturn
  rw [← Finset.sum_mul]
  congr 1
  have h : ∀ T : Finset (Fin 3), ∑ i ∈ T, (![0, 1, -1] : Fin 3 → ℝ) i =
      ∑ i, if i ∈ T then (![0, 1, -1] : Fin 3 → ℝ) i else 0 := fun T => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fin.sum_univ_three]
  by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h1, h2]

/-- The value of a coalition with the first player: the best multiple. -/
theorem exampleValue_mem {S : Finset (Fin 3)} (h : 0 ∈ S) : exampleValue S =
    max ((if 1 ∈ S then (1 : ℝ) else 0) - if 2 ∈ S then 1 else 0) 0 := by
  have h0 : S ≠ {2} := fun h' => by
    rw [h'] at h
    revert h
    decide
  have h3 : S = {0, 1} ↔ 1 ∈ S ∧ 2 ∉ S := by
    revert S
    decide
  unfold exampleValue
  by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h3, h1, h2, h0]

/-- The value of a coalition without the first player: the worst multiple. -/
theorem exampleValue_notMem {S : Finset (Fin 3)} (h : 0 ∉ S) : exampleValue S =
    min ((if 1 ∈ S then (1 : ℝ) else 0) - if 2 ∈ S then 1 else 0) 0 := by
  have h0 : S ≠ {0, 1} := fun h' => by
    rw [h'] at h
    revert h
    decide
  have h3 : S = {2} ↔ 1 ∉ S ∧ 2 ∈ S := by
    revert S
    decide
  unfold exampleValue
  by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h3, h1, h2, h0]

/-- **Example 5.6.2** (Topkis, p. 262), general form: the characteristic function is the same for
all sets of strategies that satisfy `IsExampleStrategies`. -/
theorem exampleGame_eq (hA : IsExampleStrategies A) :
    maxMinGame (exampleGame A) = exampleValue := by
  have : ∀ i, Nonempty (A i) := fun i => (hA.nonempty i).to_subtype
  have hmax : ∀ c : ℝ, ∃ z : A 0, c * (z : ℝ) = max c 0 := fun c => by
    rcases le_total 0 c with h | h
    · exact ⟨⟨1, hA.one_mem⟩, by simp [h]⟩
    · exact ⟨⟨0, hA.zero_mem⟩, by simp [h]⟩
  have hmin : ∀ c : ℝ, ∃ z : A 0, c * (z : ℝ) = min c 0 := fun c => by
    rcases le_total 0 c with h | h
    · exact ⟨⟨0, hA.zero_mem⟩, by simp [h]⟩
    · exact ⟨⟨1, hA.one_mem⟩, by simp [h]⟩
  have hle : ∀ (c : ℝ) (z : A 0), min c 0 ≤ c * (z : ℝ) ∧ c * (z : ℝ) ≤ max c 0 := fun c z => by
    obtain ⟨h1, h2⟩ := hA.bounds _ z.2
    rcases le_total 0 c with h | h
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨mul_nonneg h h1, mul_le_of_le_one_right h h2⟩
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg h h1⟩
  have hx : ∀ z : A 0, ∃ x : ∀ i, A i, x 0 = z := fun z =>
    ⟨Function.update (fun i => Classical.arbitrary (A i)) 0 z, Function.update_self ..⟩
  funext S
  refine maxMinGame_eq (exampleGame_isZeroSumGame hA) ?_ ?_
  · by_cases h : 0 ∈ S
    · obtain ⟨z, hz⟩ := hmax ((if 1 ∈ S then (1 : ℝ) else 0) - if 2 ∈ S then 1 else 0)
      obtain ⟨x, hxz⟩ := hx z
      refine ⟨fun i => x i, fun b => ?_⟩
      rw [exampleGame_return, joinStrategies_mem _ _ h, exampleValue_mem h, hxz, hz]
    · refine ⟨fun i => Classical.arbitrary _, fun b => ?_⟩
      rw [exampleGame_return, exampleValue_notMem h]
      exact (hle _ _).1
  · intro a
    by_cases h : 0 ∈ S
    · refine ⟨fun i => Classical.arbitrary _, ?_⟩
      rw [exampleGame_return, exampleValue_mem h]
      exact (hle _ _).2
    · obtain ⟨z, hz⟩ := hmin ((if 1 ∈ S then (1 : ℝ) else 0) - if 2 ∈ S then 1 else 0)
      obtain ⟨x, hxz⟩ := hx z
      refine ⟨fun i => x i, ?_⟩
      rw [exampleGame_return, joinStrategies_notMem _ _ h, exampleValue_notMem h, hxz, hz]

/-- The values of a coalition and of its complement sum to zero. -/
theorem exampleValue_compl (S : Finset (Fin 3)) : exampleValue S + exampleValue Sᶜ = 0 := by
  have h1 : Sᶜ = {0, 1} ↔ S = {2} := by
    revert S
    decide
  have h2 : Sᶜ = {2} ↔ S = {0, 1} := by
    revert S
    decide
  have h3 : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  unfold exampleValue
  simp only [h1, h2]
  by_cases h4 : S = {0, 1}
  · simp [h4, h3.symm]
  · by_cases h5 : S = {2}
    · simp [h5, h3]
    · simp [h4, h5]

/-! ### The finite sets of the book -/

/-- The finite sets of strategies of Example 5.6.2: `X₁ = {0, 1}` and `X₂ = X₃ = {0}`. -/
noncomputable def exampleFinite : Fin 3 → Finset ℝ := ![{0, 1}, {0}, {0}]

/-- The sets of the book satisfy the assumptions of the general form. -/
theorem exampleFinite_isExampleStrategies : IsExampleStrategies fun i => ↑(exampleFinite i) where
  nonempty i := by fin_cases i <;> simp [exampleFinite]
  zero_mem := by simp [exampleFinite]
  one_mem := by simp [exampleFinite]
  bounds x hx := by
    have h : x = 0 ∨ x = 1 := by simpa [exampleFinite] using hx
    rcases h with h | h <;> simp [h]

/-- The characteristic function of Example 5.6.2, with the finite sets of strategies. -/
noncomputable abbrev exampleFiniteGame : Finset (Fin 3) → ℝ :=
  maxMinGame (exampleGame fun i => ↑(exampleFinite i))

/-- **Example 5.6.2** (Topkis, p. 262): `f({1}) = 0`, `f({1, 2}) = 1`, `f({1, 3}) = 0`,
`f({2, 3}) = 0` and `f({1, 2, 3}) = 0`; also `f({2}) = 0` and `f({3}) = -1`. -/
theorem example_5_6_2_values :
    exampleFiniteGame {0} = 0 ∧ exampleFiniteGame {1} = 0 ∧ exampleFiniteGame {2} = -1 ∧
      exampleFiniteGame {0, 1} = 1 ∧ exampleFiniteGame {0, 2} = 0 ∧
      exampleFiniteGame {1, 2} = 0 ∧ exampleFiniteGame {0, 1, 2} = 0 := by
  have h : exampleFiniteGame = exampleValue := exampleGame_eq exampleFinite_isExampleStrategies
  have e1 : ({0} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0} : Finset (Fin 3)) ≠ {2} := by decide
  have e2 : ({1} : Finset (Fin 3)) ≠ {0, 1} ∧ ({1} : Finset (Fin 3)) ≠ {2} := by decide
  have e3 : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have e4 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0, 2} : Finset (Fin 3)) ≠ {2} := by decide
  have e5 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} ∧ ({1, 2} : Finset (Fin 3)) ≠ {2} := by decide
  have e6 : ({0, 1, 2} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0, 1, 2} : Finset (Fin 3)) ≠ {2} := by
    decide
  rw [h]
  unfold exampleValue
  simp only [e1.1, e1.2, e2.1, e2.2, e3, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2, ↓reduceIte, and_self]

/-- **Example 5.6.2** (Topkis, p. 262):
`f({1, 2, 3}) + f({1}) - f({1, 2}) - f({1, 3}) = -1 < 0`. -/
theorem example_5_6_2_difference : exampleFiniteGame {0, 1, 2} + exampleFiniteGame {0} -
    exampleFiniteGame {0, 1} - exampleFiniteGame {0, 2} = -1 := by
  obtain ⟨h1, _, _, h2, h3, _, h4⟩ := example_5_6_2_values
  rw [h1, h2, h3, h4]
  norm_num

/-- **Example 5.6.2** (Topkis, p. 262): the characteristic function is not supermodular. -/
theorem example_5_6_2_not_supermodular : ¬ SupermodularOn exampleFiniteGame Set.univ := fun h => by
  have h2 := h (Set.mem_univ {0, 1}) (Set.mem_univ {0, 2})
  have e1 : (({0, 1} : Finset (Fin 3)) ⊔ {0, 2}) = {0, 1, 2} := by decide
  have e2 : (({0, 1} : Finset (Fin 3)) ⊓ {0, 2}) = {0} := by decide
  rw [e1, e2] at h2
  linarith [example_5_6_2_difference]

/-- **Example 5.6.2** (Topkis, p. 262): the max-min game is a cooperative game but need not be a
convex game. -/
theorem example_5_6_2_not_convex :
    IsCooperativeGame exampleFiniteGame ∧ ¬ IsConvexGame exampleFiniteGame := by
  have : ∀ i, Nonempty ((fun i => ↑(exampleFinite i) : Fin 3 → Set ℝ) i) := fun i =>
    (exampleFinite_isExampleStrategies.nonempty i).to_subtype
  exact ⟨claim_5_6_maxmin_cooperative
    (exampleGame_isZeroSumGame exampleFinite_isExampleStrategies),
    fun h => example_5_6_2_not_supermodular h.supermodular⟩

/-- **Example 5.6.2** (Topkis, p. 262): the core is empty. -/
theorem example_5_6_2_core_empty : core exampleFiniteGame = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  obtain ⟨_, _, _, h01, h02, h12, h⟩ := example_5_6_2_values
  have h2 := hy.2 {0, 1} (Finset.subset_univ _)
  have h3 := hy.2 {0, 2} (Finset.subset_univ _)
  have h4 := hy.2 {1, 2} (Finset.subset_univ _)
  have h5 := hy.1
  have e : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [Fin.sum_univ_three, e, h] at h5
  rw [h01, Finset.sum_pair (by decide)] at h2
  rw [h02, Finset.sum_pair (by decide)] at h3
  rw [h12, Finset.sum_pair (by decide)] at h4
  linarith

/-- **Topkis, p. 258**, for Example 5.6.2: the max-min game is not an activity optimization game
with complementarity, for any lattice of activity vectors. -/
theorem example_5_6_2_no_activity_form {B : Type*} [Lattice B] (g : B × Finset (Fin 3) → ℝ)
    (D : Set (B × Finset (Fin 3))) : ¬ HasComplementaryForm exampleFiniteGame g D :=
  claim_5_6_no_activity_form example_5_6_2_not_convex.1.empty example_5_6_2_not_supermodular g D

/-! ### Other sets of strategies -/

/-- **Topkis, p. 262**: the characteristic function is the same if `X₁ = X₂ = X₃ = [0, 1]`. -/
theorem claim_5_6_example_interval :
    maxMinGame (exampleGame fun _ => Set.Icc 0 1) = exampleFiniteGame := by
  have h : IsExampleStrategies fun _ => Set.Icc (0 : ℝ) 1 :=
    ⟨fun _ => ⟨0, by simp⟩, by simp, by simp, fun _ hx => hx⟩
  exact (exampleGame_eq h).trans (exampleGame_eq exampleFinite_isExampleStrategies).symm

/-- **Topkis, p. 262**: the characteristic function is the same if each player may use a mixed
strategy, independently of the others. -/
theorem claim_5_6_example_mixed :
    maxMinGame (mixedReturn (exampleGame fun i => ↑(exampleFinite i))) = exampleFiniteGame := by
  have : ∀ i, Nonempty ((fun i => ↑(exampleFinite i) : Fin 3 → Set ℝ) i) := fun i =>
    (exampleFinite_isExampleStrategies.nonempty i).to_subtype
  refine claim_5_6_mixed_eq (exampleGame_isZeroSumGame exampleFinite_isExampleStrategies)
    fun S => ?_
  rw [exampleGame_eq exampleFinite_isExampleStrategies]
  exact exampleValue_compl S

/-- **Topkis, p. 262**: the characteristic function is the same if players I and II may use mixed
strategies, that is, distributions on the joint strategies of their members. -/
theorem claim_5_6_example_jointMixed :
    jointMixedGame (exampleGame fun i => ↑(exampleFinite i)) = exampleFiniteGame := by
  have : ∀ i, Nonempty ((fun i => ↑(exampleFinite i) : Fin 3 → Set ℝ) i) := fun i =>
    (exampleFinite_isExampleStrategies.nonempty i).to_subtype
  refine claim_5_6_jointMixed_eq (exampleGame_isZeroSumGame exampleFinite_isExampleStrategies)
    fun S => ?_
  rw [exampleGame_eq exampleFinite_isExampleStrategies]
  exact exampleValue_compl S

end Topkis.ActivityGames
