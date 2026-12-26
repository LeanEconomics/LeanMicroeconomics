import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TopkisSupermodularFunctions.Definitions
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TopkisSupermodularFunctions.Maximizers
import TopkisComparativeStatics.ProductConditions
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination
import TopkisSupermodularFunctions.IncreasingDifferences
import TopkisComparativeStatics.IncreasingSelections
import TopkisSupermodularFunctions.MaximizerConverses
import TopkisComparativeStatics.IncreasingSolutions
import TopkisSupermodularFunctions.Preservation
import TopkisSupermodularFunctions.GeneralizedComposition
import TopkisSupermodularFunctions.Algebra
import TopkisSupermodularFunctions.LogSupermodular
import TopkisComparativeStatics.ParameterizedProblems
import TopkisComparativeStatics.NecessaryConditions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TopkisSupermodularFunctions.ConvexComposition
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Labour markets and matchings

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 95-97. There are `m` firms
`j : Fin m` and a finite set of types `i : ι` of workers. The available workers of type `i` are
given by the multiset `X i` of their qualities, because different workers may have the same quality.
A matching gives each firm one worker of each type, and no worker to two firms; it is represented by
the qualities `x j i`.

* `IsMatching`, `claim_3_2_matching_iff_assignment`: the multiset condition holds exactly when the
  qualities come from an assignment of distinct workers.
* `claim_3_2_matching_exists`, `claim_3_2_finitely_many`: there are matchings, finitely many.
* `IsTight`, `IsLoose` and what they mean: `claim_3_2_tight_all_hired`, `claim_3_2_loose_iff`.
* `IsIncreasingMatching`, `IsOrderedMatching`: `claim_3_2_tight_increasing_unique`,
  `claim_3_2_tight_jth_best`, `claim_3_2_ordered_permutation`, `claim_3_2_tight_ordered_iff`.

Departure: p. 96 gives the `j`-th best worker of an increasing matching to firm `n - j + 1`; with
`m` firms this must be `m - j + 1`, see `claim_3_2_tight_jth_best_printed_false`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-- An assignment `x` of qualities to the `m` firms is a **matching** for the labour market `X` when
the multiset `{x¹ᵢ, …, xᵐᵢ}` is contained in `X i` for each type `i` (Topkis, p. 96). -/
def IsMatching {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (x : Fin m → ι → ℝ) : Prop :=
  ∀ i, (Finset.univ.val.map fun j => x j i) ≤ X i

/-- The set `×ᵢ Xᵢ` of the vectors of qualities of available workers (Topkis, p. 98). -/
def qualityBox {ι : Type*} (X : ι → Multiset ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun i => {z | z ∈ X i}

/-- The labour market is **tight** for `m` firms: exactly `m` workers of each type
(Topkis, p. 96). -/
def IsTight {ι : Type*} (m : ℕ) (X : ι → Multiset ℝ) : Prop := ∀ i, (X i).card = m

/-- The labour market is **loose** for `m` firms: at least `m` workers of each type and quality for
which there is at least one worker (Topkis, p. 96). -/
def IsLoose {ι : Type*} (m : ℕ) (X : ι → Multiset ℝ) : Prop :=
  ∀ i, ∀ z ∈ X i, m ≤ (X i).count z

/-- A matching is **increasing** when `xʲ ≤ xʲ⁺¹` for all `j`, that is, when `xʲ` is increasing in
`j` (Topkis, p. 96). -/
def IsIncreasingMatching {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (x : Fin m → ι → ℝ) : Prop :=
  IsMatching X x ∧ Monotone x

/-- A matching is **ordered** when the vectors of any two distinct firms are ordered
(Topkis, p. 97). -/
def IsOrderedMatching {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (x : Fin m → ι → ℝ) : Prop :=
  IsMatching X x ∧ ∀ j k, j ≠ k → x j ≤ x k ∨ x k ≤ x j

/-- Membership in the set of vectors of available qualities. -/
theorem mem_qualityBox {ι : Type*} {X : ι → Multiset ℝ} {x : ι → ℝ} :
    x ∈ qualityBox X ↔ ∀ i, x i ∈ X i := by simp [qualityBox]

/-- The set of vectors of available qualities is a sublattice. -/
theorem qualityBox_isSublattice {ι : Type*} (X : ι → Multiset ℝ) :
    IsSublattice (qualityBox X) := by
  constructor
  · intro x hx y hy
    rw [mem_qualityBox] at *
    intro i
    rcases le_total (x i) (y i) with h | h
    · simpa [h] using hy i
    · simpa [h] using hx i
  · intro x hx y hy
    rw [mem_qualityBox] at *
    intro i
    rcases le_total (x i) (y i) with h | h
    · simpa [h] using hx i
    · simpa [h] using hy i

/-- There are finitely many vectors of available qualities. -/
theorem qualityBox_finite {ι : Type*} [Finite ι] (X : ι → Multiset ℝ) : (qualityBox X).Finite :=
  Set.Finite.pi' (fun i => (X i).finite_toSet) |>.subset fun _ hx => mem_qualityBox.1 hx

/-- The definition of an increasing matching by consecutive firms (Topkis, p. 96). -/
theorem claim_3_2_increasing_iff_succ {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {x : Fin (m + 1) → ι → ℝ} : IsIncreasingMatching X x ↔
      IsMatching X x ∧ ∀ j : Fin m, x j.castSucc ≤ x j.succ :=
  and_congr_right fun _ => Fin.monotone_iff_le_succ

/-- A matching in numbers of workers: no quality is used more often than it is available. -/
theorem isMatching_iff_count {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {x : Fin m → ι → ℝ} :
    IsMatching X x ↔
      ∀ i z, (Finset.univ.filter fun j => z = x j i).card ≤ (X i).count z := by
  refine forall_congr' fun i => ?_
  rw [Multiset.le_iff_count]
  refine forall_congr' fun z => ?_
  rw [Multiset.count_map]
  rfl

/-- In a matching each firm has available workers. -/
theorem IsMatching.mem_box {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {x : Fin m → ι → ℝ}
    (hx : IsMatching X x) (j : Fin m) : x j ∈ qualityBox X :=
  mem_qualityBox.2 fun i => Multiset.mem_of_le (hx i)
    (Multiset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩)

/-- The representation by qualities (Topkis, p. 96). Let the workers of type `i` be the elements of
a finite type `W i` with qualities `q i`, and let `X i` be the multiset of these qualities. Then `x`
is a matching exactly when there is an assignment of workers to firms, with no worker assigned to
two firms, that has the qualities `x`. -/
theorem claim_3_2_matching_iff_assignment {ι : Type*} {m : ℕ} {W : ι → Type*}
    [∀ i, Fintype (W i)] (q : ∀ i, W i → ℝ) (x : Fin m → ι → ℝ) :
    IsMatching (fun i => Finset.univ.val.map (q i)) x ↔
      ∃ a : ∀ i, Fin m ↪ W i, ∀ j i, x j i = q i (a i j) := by
  classical
  constructor
  · intro h
    rw [isMatching_iff_count] at h
    have h1 : ∀ i z, Nonempty ({j // z = x j i} ↪ {w // z = q i w}) := fun i z => by
      have h2 := h i z
      rw [Multiset.count_map] at h2
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact h2
    let b : ∀ i, Fin m → W i := fun i j => ((h1 i (x j i)).some ⟨j, rfl⟩ : W i)
    have hb : ∀ j i, x j i = q i (b i j) := fun j i => ((h1 i (x j i)).some ⟨j, rfl⟩).2
    refine ⟨fun i => ⟨b i, fun j k hjk => ?_⟩, hb⟩
    have h3 : x j i = x k i := by rw [hb j i, hb k i, hjk]
    have h4 : ∀ (z : ℝ) (h5 : z = x j i) (h6 : z = x k i),
        ((h1 i z).some ⟨j, h5⟩ : W i) = (h1 i z).some ⟨k, h6⟩ → j = k := fun z h5 h6 h7 =>
      congrArg Subtype.val ((h1 i z).some.injective (Subtype.ext h7))
    refine h4 (x j i) rfl h3 (hjk.trans ?_)
    have h8 : ∀ (z : ℝ) (h6 : z = x k i),
        ((h1 i (x k i)).some ⟨k, rfl⟩ : W i) = (h1 i z).some ⟨k, h6⟩ := by
      rintro z rfl
      rfl
    exact h8 _ h3
  · rintro ⟨a, ha⟩ i
    have h1 : (Finset.univ.val.map fun j => x j i) =
        ((Finset.univ.map (a i)).val).map (q i) := by
      rw [Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun j _ => ha j i
    rw [h1]
    exact Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ _))

/-! ### Existence -/

/-- If there are at least `m` workers of each type there is an increasing matching. -/
theorem matching_exists_increasing {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    (hX : ∀ i, m ≤ (X i).card) : ∃ x : Fin m → ι → ℝ, IsIncreasingMatching X x := by
  have h1 : ∀ i, m ≤ ((X i).sort (· ≤ ·)).length := fun i => by
    rw [Multiset.length_sort]
    exact hX i
  have h2 : ∀ i, List.ofFn (fun j : Fin m => ((X i).sort (· ≤ ·))[j.1]'(j.2.trans_le (h1 i))) =
      ((X i).sort (· ≤ ·)).take m := fun i => by
    refine List.ext_getElem (by simpa using hX i) fun k _ _ => ?_
    simp
  refine ⟨fun j i => ((X i).sort (· ≤ ·))[j.1]'(j.2.trans_le (h1 i)), fun i => ?_, ?_⟩
  · rw [Fin.univ_val_map, h2 i]
    conv_rhs => rw [← Multiset.sort_eq (X i) (· ≤ ·)]
    exact Multiset.coe_le.2 (List.take_sublist _ _).subperm
  · intro j k hjk i
    exact List.pairwise_iff_getElem.1 (Multiset.pairwise_sort (X i) (· ≤ ·))
      |> fun h => (hjk.eq_or_lt).elim (fun e => by subst e; exact le_rfl)
        fun e => h j.1 k.1 _ _ e

/-- There are at least `m` workers of each type, so some matching exists (Topkis, p. 96). -/
theorem claim_3_2_matching_exists {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    (hX : ∀ i, m ≤ (X i).card) : {x : Fin m → ι → ℝ | IsMatching X x}.Nonempty :=
  let ⟨x, hx⟩ := matching_exists_increasing hX
  ⟨x, hx.1⟩

/-- Conversely, a matching needs at least `m` workers of each type. -/
theorem claim_3_2_matching_exists_iff {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} :
    {x : Fin m → ι → ℝ | IsMatching X x}.Nonempty ↔ ∀ i, m ≤ (X i).card :=
  ⟨fun ⟨_, hx⟩ i => by simpa using Multiset.card_le_card (hx i), claim_3_2_matching_exists⟩

/-- There are finitely many matchings (Topkis, p. 97). -/
theorem claim_3_2_finitely_many {ι : Type*} [Finite ι] {m : ℕ} (X : ι → Multiset ℝ) :
    {x : Fin m → ι → ℝ | IsMatching X x}.Finite :=
  (Set.Finite.pi' fun _ : Fin m => qualityBox_finite X).subset fun _ hx j => IsMatching.mem_box hx j

/-! ### Tight labour markets -/

/-- In a tight labour market each matching has each worker hired by some firm (Topkis, p. 96). -/
theorem claim_3_2_tight_all_hired {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} (hT : IsTight m X)
    {x : Fin m → ι → ℝ} (hx : IsMatching X x) (i : ι) :
    (Finset.univ.val.map fun j => x j i) = X i :=
  Multiset.eq_of_le_of_card_le (hx i) (by simp [hT i])

/-- A tight labour market has at least `m` workers of each type. -/
theorem IsTight.le_card {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} (hT : IsTight m X) (i : ι) :
    m ≤ (X i).card := (hT i).ge

/-- In a tight labour market the qualities of an increasing matching are the qualities of the
workers of each type from the worst to the best. -/
theorem tight_increasing_eq_sort {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} (hT : IsTight m X)
    {x : Fin m → ι → ℝ} (hx : IsIncreasingMatching X x) (i : ι) :
    List.ofFn (fun j => x j i) = (X i).sort (· ≤ ·) := by
  refine List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.2 fun j k h => hx.2 h i)
    (Multiset.pairwise_sort (X i) (· ≤ ·)).sortedLE (Multiset.coe_eq_coe.1 ?_)
  rw [Multiset.sort_eq, ← Fin.univ_val_map]
  exact claim_3_2_tight_all_hired hT hx.1 i

/-- In a tight labour market an increasing matching gives the `j`-th best worker of each type to
firm `m - j + 1`, here `Fin.rev` (Topkis, p. 96, where the firm is misprinted as `n - j + 1`): the
qualities at the firms `m, m - 1, …, 1` are the qualities of the workers from best to worst. -/
theorem claim_3_2_tight_jth_best {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} (hT : IsTight m X)
    {x : Fin m → ι → ℝ} (hx : IsIncreasingMatching X x) (i : ι) :
    List.ofFn (fun j : Fin m => x j.rev i) = (X i).sort (· ≥ ·) := by
  refine List.Perm.eq_of_sortedGE
    (List.sortedGE_ofFn_iff.2 fun j k h => hx.2 (Fin.rev_le_rev.2 h) i)
    (Multiset.pairwise_sort (X i) (· ≥ ·)).sortedGE (Multiset.coe_eq_coe.1 ?_)
  rw [Multiset.sort_eq, ← Fin.univ_val_map, ← claim_3_2_tight_all_hired hT hx.1 i]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (Fin.revPerm (n := m)), Multiset.map_map]
  rfl

/-- In a tight labour market the representation of an increasing matching is unique
(Topkis, p. 96). -/
theorem claim_3_2_tight_increasing_unique {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    (hT : IsTight m X) : ∃! x : Fin m → ι → ℝ, IsIncreasingMatching X x := by
  obtain ⟨x, hx⟩ := matching_exists_increasing hT.le_card
  refine ⟨x, hx, fun y hy => ?_⟩
  funext j i
  exact congrFun (List.ofFn_injective
    ((tight_increasing_eq_sort hT hy i).trans (tight_increasing_eq_sort hT hx i).symm)) j

/-- The printed index `n - j + 1` of the firm that gets the `j`-th best worker is wrong. With one
type of workers (`n = 1`), two firms and the qualities `1` and `2`, the increasing matching gives
the best worker (`j = 1`) to the second firm, not to firm `n - j + 1 = 1`. -/
theorem claim_3_2_tight_jth_best_printed_false :
    ∃ (X : Fin 1 → Multiset ℝ) (x : Fin 2 → Fin 1 → ℝ), IsTight 2 X ∧ IsIncreasingMatching X x ∧
      IsGreatest {z | z ∈ X 0} 2 ∧ x 0 0 ≠ 2 ∧ x 1 0 = 2 := by
  refine ⟨fun _ => {1, 2}, fun j _ => ![1, 2] j, fun _ => by simp, ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Fin.univ_val_map]
    exact le_refl ({1, 2} : Multiset ℝ)
  · refine Fin.monotone_iff_le_succ.2 fun j => ?_
    fin_cases j
    intro _
    norm_num
  · constructor
    · simp
    · intro z hz
      rcases (by simpa using hz : z = 1 ∨ z = 2) with rfl | rfl <;> norm_num
  · norm_num
  · norm_num

/-! ### Loose labour markets -/

/-- In a loose labour market the hiring opportunities of a firm do not depend on the decisions of
the others: every assignment of available qualities is a matching (Topkis, p. 96). -/
theorem claim_3_2_loose_matching_iff {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} (hL : IsLoose m X)
    {x : Fin m → ι → ℝ} : IsMatching X x ↔ ∀ j, x j ∈ qualityBox X := by
  refine ⟨fun h => h.mem_box, fun h => isMatching_iff_count.2 fun i z => ?_⟩
  by_cases hz : z ∈ X i
  · exact ((Finset.card_le_univ _).trans (Fintype.card_fin m).le).trans (hL i z hz)
  · have h1 : (Finset.univ.filter fun j => z = x j i) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ e => hz (e ▸ mem_qualityBox.1 (h j) i)
    simp [h1]

/-- If the labour market is not loose, the hiring opportunities of a firm depend on the decisions of
the others (Topkis, p. 96): with at least one worker of each type, the market is loose exactly when
every assignment of available qualities is a matching. -/
theorem claim_3_2_loose_iff {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} (hX : ∀ i, X i ≠ 0) :
    IsLoose m X ↔
      ∀ x : Fin m → ι → ℝ, (∀ j, x j ∈ qualityBox X) → IsMatching X x := by
  classical
  refine ⟨fun hL x hx => (claim_3_2_loose_matching_iff hL).2 hx, fun h i z hz => ?_⟩
  choose y hy using fun i => Multiset.exists_mem_of_ne_zero (hX i)
  have h1 := isMatching_iff_count.1 (h (fun _ => Function.update y i z) fun _ =>
    mem_qualityBox.2 fun k => ?_) i z
  · simpa using h1
  · by_cases hk : k = i
    · subst hk
      simpa using hz
    · simpa [hk] using hy k

/-- A loose labour market with workers of each type has at least `m` workers of each type. -/
theorem IsLoose.le_card {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} (hL : IsLoose m X)
    (hX : ∀ i, X i ≠ 0) (i : ι) : m ≤ (X i).card :=
  let ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (hX i)
  (hL i z hz).trans (Multiset.count_le_card z (X i))

/-! ### Ordered matchings -/

/-- An increasing matching is ordered. -/
theorem IsIncreasingMatching.isOrdered {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {x : Fin m → ι → ℝ} (hx : IsIncreasingMatching X x) : IsOrderedMatching X x :=
  ⟨hx.1, fun j k _ => (le_total j k).imp (fun h => hx.2 h) fun h => hx.2 h⟩

/-- A permutation of the firms does not change that an assignment is a matching. -/
theorem IsMatching.comp_perm {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {x : Fin m → ι → ℝ}
    (hx : IsMatching X x) (σ : Equiv.Perm (Fin m)) : IsMatching X (x ∘ σ) := fun i => by
  have h1 : (Finset.univ.val.map fun j => (x ∘ σ) j i) = Finset.univ.val.map fun j => x j i := by
    conv_rhs => rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    rfl
  exact h1 ▸ hx i

/-- A matching is ordered exactly when it is a permutation of an increasing matching. This needs no
assumption on the labour market. -/
theorem claim_3_2_ordered_permutation {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {x : Fin m → ι → ℝ} : IsOrderedMatching X x ↔
      ∃ σ : Equiv.Perm (Fin m), IsIncreasingMatching X (x ∘ σ) := by
  have := Fintype.ofFinite ι
  constructor
  · intro hx
    have h1 := Tuple.monotone_sort fun j => ∑ i, x j i
    refine ⟨Tuple.sort fun j => ∑ i, x j i, hx.1.comp_perm _, fun j k hjk => ?_⟩
    have h2 := h1 hjk
    simp only [Function.comp_apply] at h2 ⊢
    generalize Tuple.sort (fun j => ∑ i, x j i) j = a at h2 ⊢
    generalize Tuple.sort (fun j => ∑ i, x j i) k = b at h2 ⊢
    by_cases hab : a = b
    · rw [hab]
    rcases hx.2 a b hab with h | h
    · exact h
    · have h3 : ∑ i, x b i = ∑ i, x a i := le_antisymm (Finset.sum_le_sum fun i _ => h i) h2
      have h4 := (Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 h3
      exact fun i => (h4 i (Finset.mem_univ i)).ge
  · rintro ⟨σ, hσ⟩
    have h1 : x = (x ∘ σ) ∘ σ.symm := by
      funext j
      simp
    refine ⟨h1 ▸ hσ.1.comp_perm σ.symm, fun j k hjk => ?_⟩
    have h2 := hσ.isOrdered.2 (σ.symm j) (σ.symm k) fun e => hjk (σ.symm.injective e)
    simpa using h2

/-- In a tight labour market the ordered matchings are the permutations of the unique increasing
matching (Topkis, p. 97). -/
theorem claim_3_2_tight_ordered_iff {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    (hT : IsTight m X) {x y : Fin m → ι → ℝ} (hy : IsIncreasingMatching X y) :
    IsOrderedMatching X x ↔ ∃ σ : Equiv.Perm (Fin m), x = y ∘ σ := by
  rw [claim_3_2_ordered_permutation]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.symm, ?_⟩
    rw [(claim_3_2_tight_increasing_unique hT).unique hy hσ]
    funext j
    simp
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.symm, ?_⟩
    have h1 : (y ∘ σ) ∘ σ.symm = y := by
      funext j
      simp
    rwa [h1]

/-- In a tight labour market an ordered matching gives the `j`-th best workers of all types to the
same firm, here `σ j` (Topkis, p. 97). -/
theorem claim_3_2_tight_ordered_jth_best {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    (hT : IsTight m X) {x : Fin m → ι → ℝ} (hx : IsOrderedMatching X x) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, List.ofFn (fun j => x (σ j) i) = (X i).sort (· ≥ ·) := by
  obtain ⟨σ, hσ⟩ := claim_3_2_ordered_permutation.1 hx
  exact ⟨Fin.revPerm.trans σ, fun i => claim_3_2_tight_jth_best hT hσ i⟩

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exchanges of workers between two firms

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 97 and 99-101: the matching problem
(3.2.1) and the exchange used in the proofs of Theorems 3.2.3-3.2.5. For firms `j < k` the exchange
gives the better worker of each type to firm `k` and the other one to firm `j`.

* `totalProfit`, `optimalMatchings`, `claim_3_2_optimal_exists`: problem (3.2.1) has a solution.
* `exchange_totalProfit_le`: an exchange does not lower the total profit if `f x j` is supermodular
  in `(x, j)`; `exchange_totalProfit_lt_unordered`, `exchange_totalProfit_lt`: strict versions.
* `claim_3_2_exchange_lexicographic`: the step of the book's proof of Theorem 3.2.3. An exchange at
  the lexicographically greatest pair (firm, type) that violates monotonicity makes the pair
  smaller.
* `claim_3_2_exchange_algorithm`: finitely many exchanges turn any matching into an increasing
  matching, and the total profit never falls. Theorem 3.2.3 follows from this.

The general lemmas are for a set `M` of assignments that is closed under exchanges, which also
covers models where several types of workers come from one pool.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-- The total profit of the `m` firms when firm `j` hires workers with the qualities `x j`, the
objective of (3.2.1) (Topkis, p. 97). -/
def totalProfit {ι : Type*} {m : ℕ} (f : (ι → ℝ) → Fin m → ℝ) (x : Fin m → ι → ℝ) : ℝ :=
  ∑ j, f (x j) j

/-- The **optimal** matchings, the solutions of the matching problem (3.2.1) (Topkis, p. 97). -/
def optimalMatchings {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (f : (ι → ℝ) → Fin m → ℝ) :
    Set (Fin m → ι → ℝ) :=
  argmaxOn (totalProfit f) {x | IsMatching X x}

/-- An optimal matching exists, because there are finitely many matchings and at least one
(Topkis, p. 97). -/
theorem claim_3_2_optimal_exists {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    (hX : ∀ i, m ≤ (X i).card) (f : (ι → ℝ) → Fin m → ℝ) : (optimalMatchings X f).Nonempty :=
  maximizers_nonempty_of_finite (claim_3_2_finitely_many X) (claim_3_2_matching_exists hX)

/-- The exchange between the firms `j` and `k`: firm `k` gets the better worker of each type and
firm `j` the other one (Topkis, p. 99). -/
def exchange {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) (j k : Fin m) : Fin m → ι → ℝ :=
  Function.update (Function.update x j (x j ⊓ x k)) k (x j ⊔ x k)

/-- The firm that gets the better workers. -/
theorem exchange_right {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) (j k : Fin m) :
    exchange x j k k = x j ⊔ x k := by simp [exchange]

/-- The firm that gets the other workers. -/
theorem exchange_left {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) {j k : Fin m} (h : j ≠ k) :
    exchange x j k j = x j ⊓ x k := by simp [exchange, h]

/-- The other firms keep their workers. -/
theorem exchange_of_ne {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) {j k l : Fin m} (hj : l ≠ j)
    (hk : l ≠ k) : exchange x j k l = x l := by simp [exchange, hj, hk]

/-- Type by type an exchange does nothing or swaps the workers of the two firms. -/
theorem exchange_apply_cases {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) {j k : Fin m} (h : j ≠ k)
    (i : ι) : (∀ l, exchange x j k l i = x l i) ∨
      ∀ l, exchange x j k l i = x (Equiv.swap j k l) i := by
  rcases le_total (x j i) (x k i) with hi | hi
  · refine Or.inl fun l => ?_
    by_cases hk : l = k
    · rw [hk, exchange_right, Pi.sup_apply, sup_eq_right.2 hi]
    by_cases hj : l = j
    · rw [hj, exchange_left x h, Pi.inf_apply, inf_eq_left.2 hi]
    · rw [exchange_of_ne x hj hk]
  · refine Or.inr fun l => ?_
    by_cases hk : l = k
    · rw [hk, exchange_right, Pi.sup_apply, sup_eq_left.2 hi, Equiv.swap_apply_right]
    by_cases hj : l = j
    · rw [hj, exchange_left x h, Pi.inf_apply, inf_eq_right.2 hi, Equiv.swap_apply_left]
    · rw [exchange_of_ne x hj hk, Equiv.swap_apply_of_ne_of_ne hj hk]

/-- An exchange does not change the hired workers of any type. -/
theorem exchange_map_eq {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) {j k : Fin m} (h : j ≠ k)
    (i : ι) : (Finset.univ.val.map fun l => exchange x j k l i) =
      Finset.univ.val.map fun l => x l i := by
  rcases exchange_apply_cases x h i with h1 | h1
  · simp only [h1]
  · simp only [h1]
    conv_rhs => rw [← Multiset.map_univ_val_equiv (Equiv.swap j k), Multiset.map_map]
    rfl

/-- An exchange in a matching gives a matching. -/
theorem IsMatching.exchange {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {x : Fin m → ι → ℝ}
    (hx : IsMatching X x) {j k : Fin m} (h : j ≠ k) : IsMatching X (exchange x j k) := fun i =>
  (exchange_map_eq x h i).trans_le (hx i)

/-- The change of a sum over the firms by an exchange. -/
theorem exchange_sum_sub {ι : Type*} {m : ℕ} (F : (ι → ℝ) → Fin m → ℝ) (x : Fin m → ι → ℝ)
    {j k : Fin m} (h : j ≠ k) : totalProfit F (exchange x j k) - totalProfit F x =
      F (x j ⊓ x k) j + F (x j ⊔ x k) k - F (x j) j - F (x k) k := by
  have h1 : ∑ l, (F (exchange x j k l) l - F (x l) l) =
      ∑ l ∈ {j, k}, (F (exchange x j k l) l - F (x l) l) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [exchange_of_ne x hl.1 hl.2, sub_self]
  rw [totalProfit, totalProfit, ← Finset.sum_sub_distrib, h1, Finset.sum_pair h,
    exchange_right, exchange_left x h]
  ring

/-- If `f x j` is supermodular in `(x, j)`, an exchange that gives the better workers to the firm
with the larger index does not lower the total profit, inequality (3.2.3) (Topkis, p. 100). -/
theorem exchange_totalProfit_le {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ} {A : Set (ι → ℝ)}
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A) {j k : Fin m} (h : j < k) :
    totalProfit f x ≤ totalProfit f (exchange x j k) := by
  have h1 := exchange_sum_sub f x h.ne
  have h2 := @hf (x j, j) ⟨hx j, trivial⟩ (x k, k) ⟨hx k, trivial⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h.le, inf_eq_left.2 h.le] at h2
  linarith

/-- If moreover `f x j` is strictly supermodular in `x`, an exchange between firms with unordered
workers raises the total profit (Topkis, p. 100). -/
theorem exchange_totalProfit_lt_unordered {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ}
    {A : Set (ι → ℝ)} (hA : IsSublattice A)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ))
    (hs : ∀ j, StrictSupermodularOn (fun x => f x j) A)
    {x : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A) {j k : Fin m} (h : j < k) (h1 : ¬x j ≤ x k)
    (h2 : ¬x k ≤ x j) : totalProfit f x < totalProfit f (exchange x j k) := by
  have h3 := exchange_sum_sub f x h.ne
  have h4 := hs j (hx j) (hx k) h1 h2
  have h5 := @hf (x k, k) ⟨hx k, trivial⟩ (x j ⊔ x k, j) ⟨hA.supClosed (hx j) (hx k), trivial⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h.le, inf_eq_right.2 h.le,
    sup_eq_right.2 (le_sup_right : x k ≤ x j ⊔ x k),
    inf_eq_left.2 (le_sup_right : x k ≤ x j ⊔ x k)] at h5
  dsimp only at h4
  linarith

/-- If `f x j` is strictly supermodular in `(x, j)`, an exchange raises the total profit whenever
the workers of the firm with the larger index are not already the better ones (Topkis, p. 101). -/
theorem exchange_totalProfit_lt {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ} {A : Set (ι → ℝ)}
    (hf : StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A) {j k : Fin m} (h : j < k) (h1 : ¬x j ≤ x k) :
    totalProfit f x < totalProfit f (exchange x j k) := by
  have h3 := exchange_sum_sub f x h.ne
  have h2 := @hf (x j, j) ⟨hx j, trivial⟩ (x k, k) ⟨hx k, trivial⟩ (fun e => h1 e.1)
    fun e => not_le.2 h e.2
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h.le, inf_eq_left.2 h.le] at h2
  linarith

/-! ### Exchanges lead to an increasing matching -/

/-- The assignment `y` comes from `x` by one exchange between firms `j < k` for which `xʲ ≤ xᵏ`
fails. -/
def ExchangeStep {ι : Type*} {m : ℕ} (x y : Fin m → ι → ℝ) : Prop :=
  ∃ j k, j < k ∧ ¬x j ≤ x k ∧ y = exchange x j k

/-- An assignment without a possible exchange is increasing. -/
theorem exchange_monotone_of_no_step {ι : Type*} {m : ℕ} {x : Fin m → ι → ℝ}
    (h : ∀ y, ¬ExchangeStep x y) : Monotone x := fun j k hjk => by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_contra hc
    exact h _ ⟨j, k, hlt, hc, rfl⟩

/-- An exchange raises `∑ⱼ j ∑ᵢ xʲᵢ`. -/
theorem exchange_potential_lt {ι : Type*} [Fintype ι] {m : ℕ} {x y : Fin m → ι → ℝ}
    (h : ExchangeStep x y) : totalProfit (fun z j => (j : ℝ) * ∑ i, z i) x <
      totalProfit (fun z j => (j : ℝ) * ∑ i, z i) y := by
  obtain ⟨j, k, hjk, hc, rfl⟩ := h
  have h1 := exchange_sum_sub (fun z j => ((j : Fin m) : ℝ) * ∑ i, z i) x hjk.ne
  have h2 : ∑ i, (x j ⊓ x k) i + ∑ i, (x j ⊔ x k) i = ∑ i, x j i + ∑ i, x k i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => inf_add_sup (x j i) (x k i)
  have h3 : ∑ i, x k i < ∑ i, (x j ⊔ x k) i := by
    obtain ⟨i, hi⟩ := not_forall.1 hc
    exact Finset.sum_lt_sum (fun i _ => le_sup_right) ⟨i, Finset.mem_univ i, by
      rw [Pi.sup_apply]
      exact lt_sup_of_lt_left (not_le.1 hi)⟩
  have h4 : (j : ℝ) < k := by exact_mod_cast hjk
  have h5 := mul_pos (sub_pos.2 h4) (sub_pos.2 h3)
  have h6 : ∑ i, (x j ⊓ x k) i = ∑ i, x j i + ∑ i, x k i - ∑ i, (x j ⊔ x k) i := by linarith
  rw [h6] at h1
  linarith

/-- In a finite set `M` of assignments that is closed under exchanges, finitely many exchanges lead
from any `x` to an increasing assignment. -/
theorem exchange_reaches_monotone {ι : Type*} [Finite ι] {m : ℕ} {M : Set (Fin m → ι → ℝ)}
    (hfin : M.Finite) (hM : ∀ x ∈ M, ∀ y, ExchangeStep x y → y ∈ M) {x : Fin m → ι → ℝ}
    (hx : x ∈ M) : ∃ y ∈ M, Relation.ReflTransGen ExchangeStep x y ∧ Monotone y := by
  have := Fintype.ofFinite ι
  obtain ⟨y, ⟨hy, hxy⟩, hmax⟩ := maximizers_nonempty_of_finite
    (f := totalProfit fun z j => (j : ℝ) * ∑ i, z i)
    (S := {y | y ∈ M ∧ Relation.ReflTransGen ExchangeStep x y})
    (hfin.subset fun _ h => h.1) ⟨x, hx, .refl⟩
  refine ⟨y, hy, hxy, exchange_monotone_of_no_step fun z hz => ?_⟩
  exact not_le.2 (exchange_potential_lt hz) (hmax z ⟨hM y hy z hz, hxy.tail hz⟩)

/-- Exchanges do not lower the total profit if `f x j` is supermodular in `(x, j)`. -/
theorem exchange_totalProfit_le_of_reaches {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ}
    {A : Set (ι → ℝ)} (hA : IsSublattice A)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ))
    {x y : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A) (h : Relation.ReflTransGen ExchangeStep x y) :
    (∀ j, y j ∈ A) ∧ totalProfit f x ≤ totalProfit f y := by
  induction h with
  | refl => exact ⟨hx, le_rfl⟩
  | tail _ h2 ih =>
    obtain ⟨j, k, hjk, _, rfl⟩ := h2
    refine ⟨fun l => ?_, ih.2.trans (exchange_totalProfit_le hf ih.1 hjk)⟩
    by_cases hk : l = k
    · rw [hk, exchange_right]
      exact hA.supClosed (ih.1 j) (ih.1 k)
    by_cases hj : l = j
    · rw [hj, exchange_left _ hjk.ne]
      exact hA.infClosed (ih.1 j) (ih.1 k)
    · rw [exchange_of_ne _ hj hk]
      exact ih.1 l

/-- The exchange argument as an algorithm (Topkis, pp. 99-100). Starting from any matching, finitely
many exchanges between two firms lead to an increasing matching. If `f x j` is supermodular in
`(x, j)`, the total profit at the end is at least the total profit at the start. -/
theorem claim_3_2_exchange_algorithm {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ}
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : IsMatching X x) :
    ∃ y, IsIncreasingMatching X y ∧ Relation.ReflTransGen ExchangeStep x y ∧
      totalProfit f x ≤ totalProfit f y := by
  obtain ⟨y, hy, hxy, hmono⟩ := exchange_reaches_monotone (claim_3_2_finitely_many X)
    (fun z hz w ⟨j, k, hjk, _, hw⟩ => hw ▸ IsMatching.exchange hz hjk.ne) hx
  exact ⟨y, ⟨hy, hmono⟩, hxy,
    (exchange_totalProfit_le_of_reaches (qualityBox_isSublattice X) hf hx.mem_box hxy).2⟩

/-! ### The lexicographic argument -/

/-- The pair of firm `j` and type `i` **violates** monotonicity when a firm with a smaller index has
a better worker of type `i`, that is, `xʲᵢ < max_{k < j} xᵏᵢ` (Topkis, p. 99). -/
def ViolatesAt {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) (j : Fin m) (i : ι) : Prop :=
  ∃ k < j, x j i < x k i

/-- An assignment is increasing exactly when there is no violating pair. -/
theorem claim_3_2_monotone_iff_no_violation {ι : Type*} {m : ℕ} {x : Fin m → ι → ℝ} :
    Monotone x ↔ ∀ j i, ¬ViolatesAt x j i := by
  constructor
  · rintro h j i ⟨k, hk, hlt⟩
    exact not_le.2 hlt (h hk.le i)
  · intro h k j hkj i
    rcases hkj.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact not_lt.1 fun hc => h j i ⟨k, hlt, hc⟩

/-- The step of the proof of Theorem 3.2.3 (Topkis, pp. 99-100). Order the types of workers. Let
`(j, i)` be the lexicographically greatest pair that violates monotonicity, and let firm `k < j`
have the best worker of type `i` among the firms before `j`. After the exchange between `k` and `j`
every violating pair is lexicographically smaller than `(j, i)`. -/
theorem claim_3_2_exchange_lexicographic {ι : Type*} [LinearOrder ι] {m : ℕ}
    {x : Fin m → ι → ℝ} {j k : Fin m} {i : ι} (hkj : k < j)
    (hk : ∀ l < j, x l i ≤ x k i)
    (hmax : ∀ j' i', ViolatesAt x j' i' → j' < j ∨ j' = j ∧ i' ≤ i) :
    ∀ j' i', ViolatesAt (exchange x k j) j' i' → j' < j ∨ j' = j ∧ i' < i := by
  rintro j' i' ⟨l, hl, hlt⟩
  rcases lt_trichotomy j' j with h | rfl | h
  · exact Or.inl h
  · refine Or.inr ⟨rfl, not_le.1 fun hi => ?_⟩
    rw [exchange_right, Pi.sup_apply] at hlt
    have h1 : exchange x k j' l i' ≤ x l i' := by
      by_cases hlk : l = k
      · rw [hlk, exchange_left x hkj.ne]
        exact inf_le_left
      · rw [exchange_of_ne x hlk hl.ne]
    have h2 : x l i' ≤ x k i' ⊔ x j' i' := by
      rcases hi.eq_or_lt with rfl | hi
      · exact (hk l hl).trans le_sup_left
      · refine le_sup_of_le_right (not_lt.1 fun hc => ?_)
        rcases hmax j' i' ⟨l, hl, hc⟩ with h3 | h3
        · exact lt_irrefl _ h3
        · exact not_le.2 hi h3.2
    exact not_le.2 hlt (h1.trans h2)
  · exfalso
    have h0 : ∀ l' < j', x l' i' ≤ x j' i' := fun l' hl' => not_lt.1 fun hc => by
      rcases hmax j' i' ⟨l', hl', hc⟩ with h3 | h3
      · exact lt_asymm h h3
      · exact h.ne' h3.1
    rw [exchange_of_ne x (hkj.trans h).ne' h.ne'] at hlt
    refine not_le.2 hlt ?_
    rcases exchange_apply_cases x hkj.ne i' with h1 | h1
    · rw [h1]
      exact h0 l hl
    · rw [h1]
      refine h0 _ ?_
      by_cases hlk : l = k
      · rw [hlk, Equiv.swap_apply_left]
        exact h
      by_cases hlj : l = j
      · rw [hlj, Equiv.swap_apply_right]
        exact hkj.trans h
      · rwa [Equiv.swap_apply_of_ne_of_ne hlk hlj]

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complementarity in the matching model

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 98, 100 and 101-102: what the
hypotheses of the theorems on matchings say about pairs of variables.

* `claim_3_2_complementarity_iff`, `claim_3_2_complementarity_iff_strict`: `f x j` is (strictly)
  supermodular in `(x, j)` exactly when the qualities of each two types of workers, and the quality
  of each type and the index of the firm, are complements.
* `claim_3_2_hypotheses_iff`: the remark before Theorem 3.2.4.
* `claim_3_2_operational_complementarity_iff`: the same for `g z x j`, with the operational
  decisions `z` in a product set that does not depend on `(x, j)`. The book states the equivalence
  (p. 102) for a general sublattice; there it fails, see
  `claim_3_2_operational_complementarity_printed_false`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- A function that is supermodular in `(x, t)` is supermodular in `x`. -/
theorem complementarity_section_left {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} (h : SupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T)) {t : τ}
    (ht : t ∈ T) : SupermodularOn (fun x => f x t) A := fun x hx y hy => by
  simpa using @h (x, t) ⟨hx, ht⟩ (y, t) ⟨hy, ht⟩

/-- A function that is supermodular in `(x, t)` is supermodular in `t`. -/
theorem complementarity_section_right {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} (h : SupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T)) {x : α}
    (hx : x ∈ A) : SupermodularOn (fun t => f x t) T := fun s hs t ht => by
  simpa using @h (x, s) ⟨hx, hs⟩ (x, t) ⟨hx, ht⟩

/-- A function that is strictly supermodular in `(x, t)` is strictly supermodular in `x`. -/
theorem complementarity_section_left_strict {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} (h : StrictSupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T))
    {t : τ} (ht : t ∈ T) : StrictSupermodularOn (fun x => f x t) A := fun x hx y hy h1 h2 => by
  simpa using @h (x, t) ⟨hx, ht⟩ (y, t) ⟨hy, ht⟩ (fun e => h1 e.1) fun e => h2 e.1

/-- Increasing differences in a vector `x` and `t` are increasing differences of each component of
`x` with `t`. -/
theorem complementarity_diff_iff {ι τ : Type*} [Finite ι] [DecidableEq ι] {Y : ι → Type*}
    [∀ i, Preorder (Y i)] [Preorder τ] {f : (∀ i, Y i) → τ → ℝ} {A : ∀ i, Set (Y i)} {T : Set τ} :
    IncreasingDiffOn f (Set.univ.pi A ×ˢ T) ↔ ∀ i, ∀ x ∈ Set.univ.pi A,
      IncreasingDiffOn (fun a t => f (Function.update x i a) t) (A i ×ˢ T) := by
  constructor
  · intro h i x hx a b s t hab hst h1 h2 h3 h4
    exact h (Function.update_mono hab) hst ⟨update_mem_box hx h1.1, h1.2⟩
      ⟨update_mem_box hx h2.1, h2.2⟩ ⟨update_mem_box hx h3.1, h3.2⟩
      ⟨update_mem_box hx h4.1, h4.2⟩
  · intro h x y s t hxy hst h1 h2 h3 _
    exact conditions_monotoneOn_box (g := fun z => f z t - f z s)
      (fun i z hz a ha a' ha' haa =>
        h i z hz haa hst ⟨ha, h1.2⟩ ⟨ha', h1.2⟩ ⟨ha, h3.2⟩ ⟨ha', h3.2⟩) h1.1 h2.1 hxy

/-- Strictly increasing differences in a vector `x` and `t` are strictly increasing differences of
each component of `x` with `t`. -/
theorem complementarity_diff_iff_strict {ι τ : Type*} [Finite ι] [DecidableEq ι] {Y : ι → Type*}
    [∀ i, PartialOrder (Y i)] [PartialOrder τ] {f : (∀ i, Y i) → τ → ℝ} {A : ∀ i, Set (Y i)}
    {T : Set τ} : StrictIncreasingDiffOn f (Set.univ.pi A ×ˢ T) ↔ ∀ i, ∀ x ∈ Set.univ.pi A,
      StrictIncreasingDiffOn (fun a t => f (Function.update x i a) t) (A i ×ˢ T) := by
  constructor
  · intro h i x hx a b s t hab hst h1 h2 h3 h4
    exact h (Function.update_strictMono hab) hst ⟨update_mem_box hx h1.1, h1.2⟩
      ⟨update_mem_box hx h2.1, h2.2⟩ ⟨update_mem_box hx h3.1, h3.2⟩
      ⟨update_mem_box hx h4.1, h4.2⟩
  · intro h x y s t hxy hst h1 h2 h3 _
    have hw := complementarity_diff_iff.2 fun i x hx => (h i x hx).increasingDiffOn
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
    have hz : Function.update x i (y i) ∈ Set.univ.pi A :=
      update_mem_box h1.1 (h2.1 i (Set.mem_univ i))
    have h4 := h i x h1.1 hi hst ⟨h1.1 i (Set.mem_univ i), h1.2⟩
      ⟨h2.1 i (Set.mem_univ i), h1.2⟩ ⟨h1.1 i (Set.mem_univ i), h3.2⟩
      ⟨h2.1 i (Set.mem_univ i), h3.2⟩
    have h5 := hw (update_le_iff.2 ⟨le_rfl, fun k _ => hle k⟩) hst.le ⟨hz, h1.2⟩
      ⟨h2.1, h1.2⟩ ⟨hz, h3.2⟩ ⟨h2.1, h3.2⟩
    simp only [Function.update_eq_self] at h4
    exact h4.trans_le h5

/-- The key hypothesis (Topkis, p. 98): `f x j` is supermodular in `(x, j)` on
`(×ᵢ Xᵢ) × {1, …, m}` exactly when it has increasing differences in the qualities of each pair of
distinct types of workers, and in the quality of each type and the index `j` of the firm. -/
theorem claim_3_2_complementarity_iff {ι : Type*} [Finite ι] [DecidableEq ι] {m : ℕ}
    {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ} :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) ↔
      (∀ j, IncreasingDiffPiOn (fun x => f x j) (qualityBox X)) ∧
        ∀ i, ∀ x ∈ qualityBox X, IncreasingDiffOn (fun a j => f (Function.update x i a) j)
          ({z | z ∈ X i} ×ˢ Set.univ) := by
  constructor
  · intro h
    exact ⟨fun j => theorem_2_6_1 (complementarity_section_left h (Set.mem_univ j)),
      complementarity_diff_iff.1 (theorem_2_6_1_prod h)⟩
  · rintro ⟨h1, h2⟩
    exact theorem_2_6_2_prod (qualityBox_isSublattice X)
      ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (complementarity_diff_iff.2 h2)
      (fun j _ => corollary_2_6_1_box.2 (h1 j))
      fun x _ => (strictSupermodularOn_of_linearOrder _ _).supermodularOn

/-- The strict version of the key hypothesis, as used in Theorem 3.2.5. -/
theorem claim_3_2_complementarity_iff_strict {ι : Type*} [Finite ι] [DecidableEq ι] {m : ℕ}
    {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ} :
    StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) ↔
      (∀ j, StrictIncreasingDiffPiOn (fun x => f x j) (qualityBox X)) ∧
        ∀ i, ∀ x ∈ qualityBox X, StrictIncreasingDiffOn (fun a j => f (Function.update x i a) j)
          ({z | z ∈ X i} ×ˢ Set.univ) := by
  constructor
  · intro h
    exact ⟨fun j => theorem_2_6_1_strict (complementarity_section_left_strict h (Set.mem_univ j)),
      complementarity_diff_iff_strict.1 (theorem_2_6_1_prod_strict h)⟩
  · rintro ⟨h1, h2⟩
    exact theorem_2_6_2_prod_strict (qualityBox_isSublattice X)
      ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (complementarity_diff_iff_strict.2 h2)
      (fun j _ => corollary_2_6_1_box_strict.2 (h1 j))
      fun x _ => strictSupermodularOn_of_linearOrder _ _

/-- The remark before Theorem 3.2.4 (Topkis, p. 100): `f x j` is supermodular in `(x, j)` and
strictly supermodular in `x` exactly when it has increasing differences in `(x, j)` and is strictly
supermodular in `x`. -/
theorem claim_3_2_hypotheses_iff {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} :
    (SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) ∧
        ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) ↔
      IncreasingDiffOn f (qualityBox X ×ˢ Set.univ) ∧
        ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X) :=
  and_congr_left fun hs => ⟨theorem_2_6_1_prod, fun h =>
    theorem_2_6_2_prod (qualityBox_isSublattice X)
      ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ h (fun j _ => (hs j).supermodularOn)
      fun _ _ => (strictSupermodularOn_of_linearOrder _ _).supermodularOn⟩

/-- The key hypothesis of Theorem 3.2.6 (Topkis, pp. 101-102) when the operational decision `z`
ranges over a product set `×ₖ Cₖ` that does not depend on `(x, j)`: `g z x j` is supermodular in
`(z, x, j)` exactly when each pair of components of `(z, x, j)` has increasing differences. -/
theorem claim_3_2_operational_complementarity_iff {ι κ : Type*} [Finite ι] [Finite κ]
    [DecidableEq ι] [DecidableEq κ] {m : ℕ} {X : ι → Multiset ℝ} {C : κ → Set ℝ}
    {g : (κ → ℝ) → (ι → ℝ) → Fin m → ℝ} :
    SupermodularOn (fun p : (κ → ℝ) × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
        (Set.univ.pi C ×ˢ (qualityBox X ×ˢ Set.univ)) ↔
      (∀ x ∈ qualityBox X, ∀ j, IncreasingDiffPiOn (fun z => g z x j) (Set.univ.pi C)) ∧
      (∀ z ∈ Set.univ.pi C, ∀ j, IncreasingDiffPiOn (fun x => g z x j) (qualityBox X)) ∧
      (∀ k i, ∀ z ∈ Set.univ.pi C, ∀ x ∈ qualityBox X, ∀ j, IncreasingDiffOn
        (fun a b => g (Function.update z k a) (Function.update x i b) j)
        (C k ×ˢ {b | b ∈ X i})) ∧
      (∀ k, ∀ z ∈ Set.univ.pi C, ∀ x ∈ qualityBox X, IncreasingDiffOn
        (fun a j => g (Function.update z k a) x j) (C k ×ˢ Set.univ)) ∧
      ∀ i, ∀ z ∈ Set.univ.pi C, ∀ x ∈ qualityBox X, IncreasingDiffOn
        (fun b j => g z (Function.update x i b) j) ({b | b ∈ X i} ×ˢ Set.univ) := by
  constructor
  · intro h
    have h1 := theorem_2_6_1_prod (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2) h
    have h2 : ∀ z ∈ Set.univ.pi C, _ := fun z hz => claim_3_2_complementarity_iff.1
      (complementarity_section_right (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2) h hz)
    refine ⟨fun x hx j => theorem_2_6_1 (complementarity_section_left
      (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2) h (t := (x, j)) ⟨hx, trivial⟩),
      fun z hz => (h2 z hz).1, fun k i z hz x hx j => ?_, fun k => ?_,
      fun i z hz => (h2 z hz).2 i⟩
    · have h3 : IncreasingDiffOn (fun z x => g z x j) (Set.univ.pi C ×ˢ qualityBox X) := fun
        z z' x x' hz hx h3 h4 h5 h6 => h1 hz (Prod.mk_le_mk.2 ⟨hx, le_rfl⟩)
        ⟨h3.1, h3.2, trivial⟩ ⟨h4.1, h4.2, trivial⟩ ⟨h5.1, h5.2, trivial⟩ ⟨h6.1, h6.2, trivial⟩
      exact conditions_increasingDiff_box_iff.1 h3 k i z hz x hx
    · intro z hz x hx
      have h3 : IncreasingDiffOn (fun z j => g z x j) (Set.univ.pi C ×ˢ Set.univ) := fun
        z z' s t hz hst h3 h4 h5 h6 => h1 hz (Prod.mk_le_mk.2 ⟨le_rfl, hst⟩)
        ⟨h3.1, hx, trivial⟩ ⟨h4.1, hx, trivial⟩ ⟨h5.1, hx, trivial⟩ ⟨h6.1, hx, trivial⟩
      exact complementarity_diff_iff.1 h3 k z hz
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine theorem_2_6_2_prod (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2)
      ⟨fun x hx y hy i hi => ?_, fun x hx y hy i hi => ?_⟩ ?_ ?_
      (fun p hp => corollary_2_6_1_box.2 (h1 p.1 hp.1 p.2))
      fun z hz => claim_3_2_complementarity_iff.2 ⟨h2 z hz, fun i => h5 i z hz⟩
    · rcases le_total (x i) (y i) with h | h
      · simpa [h] using hy i hi
      · simpa [h] using hx i hi
    · rcases le_total (x i) (y i) with h | h
      · simpa [h] using hx i hi
      · simpa [h] using hy i hi
    · have h := qualityBox_isSublattice X
      exact ⟨fun p hp q hq => ⟨h.supClosed hp.1 hq.1, trivial⟩,
        fun p hp q hq => ⟨h.infClosed hp.1 hq.1, trivial⟩⟩
    · rintro z z' ⟨x, s⟩ ⟨x', t⟩ hz hp h6 h7 h8 -
      have h9 : IncreasingDiffOn (fun z x => g z x s) (Set.univ.pi C ×ˢ qualityBox X) :=
        conditions_increasingDiff_box_iff.2 fun k i z hz x hx => h3 k i z hz x hx s
      have h10 : IncreasingDiffOn (fun z j => g z x' j) (Set.univ.pi C ×ˢ Set.univ) :=
        complementarity_diff_iff.2 fun k z hz => h4 k z hz x' h8.2.1
      have h9 := h9 hz (Prod.mk_le_mk.1 hp).1
        ⟨h6.1, h6.2.1⟩ ⟨h7.1, h6.2.1⟩ ⟨h6.1, h8.2.1⟩ ⟨h7.1, h8.2.1⟩
      have h10 := h10 hz (Prod.mk_le_mk.1 hp).2
        ⟨h6.1, trivial⟩ ⟨h7.1, trivial⟩ ⟨h6.1, trivial⟩ ⟨h7.1, trivial⟩
      dsimp only at h9 h10 ⊢
      linarith

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Increasing and ordered optimal matchings

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 97-101.

* `theorem_3_2_3`, `theorem_3_2_3_tight`: if `f x j` is supermodular in `(x, j)` there is an
  increasing optimal matching, and in a tight labour market every increasing matching is optimal.
* `theorem_3_2_4`: if `f x j` is also strictly supermodular in `x`, every optimal matching is
  ordered.
* `theorem_3_2_5`, `claim_3_2_tight_optimal_iff_increasing`: if `f x j` is strictly supermodular in
  `(x, j)`, every optimal matching is increasing; in a tight labour market these are the same.
* Homogeneous firms: the earlier results of Becker (`claim_3_2_becker`), Lin
  (`claim_3_2_lin_ordered_optimal`, `claim_3_2_lin_optimal_ordered`) and Kremer
  (`claim_3_2_kremer`).

The proof of Theorem 3.2.3 uses the book's exchange of workers between two firms. It is stopped by
the increase of `∑ⱼ j ∑ᵢ xʲᵢ` instead of the lexicographic choice; the lexicographic step itself is
`claim_3_2_exchange_lexicographic`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-- **Theorem 3.2.3**, first part (Topkis, p. 99). Let there be at least `m` workers of each type.
If `f x j` is supermodular in `(x, j)` on `(×ᵢ Xᵢ) × {1, …, m}`, there is an increasing optimal
matching. -/
theorem theorem_3_2_3 {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hX : ∀ i, m ≤ (X i).card)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ)) :
    ∃ x ∈ optimalMatchings X f, IsIncreasingMatching X x := by
  obtain ⟨x, hx⟩ := claim_3_2_optimal_exists hX f
  obtain ⟨y, hy, _, hxy⟩ := claim_3_2_exchange_algorithm hf hx.1
  exact ⟨y, ⟨hy.1, fun z hz => (hx.2 z hz).trans hxy⟩, hy⟩

/-- **Theorem 3.2.3**, second part (Topkis, p. 99). If in addition the labour market is tight, every
increasing matching is optimal. -/
theorem theorem_3_2_3_tight {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hT : IsTight m X)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : IsIncreasingMatching X x) : x ∈ optimalMatchings X f := by
  obtain ⟨y, hy, hy'⟩ := theorem_3_2_3 hT.le_card hf
  rwa [(claim_3_2_tight_increasing_unique hT).unique hx hy']

/-- **Theorem 3.2.4** (Topkis, p. 100). If `f x j` is supermodular in `(x, j)` on
`(×ᵢ Xᵢ) × {1, …, m}` and strictly supermodular in `x` on `×ᵢ Xᵢ` for each `j`, every optimal
matching is ordered. -/
theorem theorem_3_2_4 {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ))
    (hs : ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X))
    {x : Fin m → ι → ℝ} (hx : x ∈ optimalMatchings X f) : IsOrderedMatching X x := by
  have key : ∀ j k, j < k → x j ≤ x k ∨ x k ≤ x j := fun j k hjk => by
    by_contra hc
    rw [not_or] at hc
    exact not_le.2 (exchange_totalProfit_lt_unordered (qualityBox_isSublattice X) hf hs
      (IsMatching.mem_box hx.1) hjk hc.1 hc.2) (hx.2 _ (IsMatching.exchange hx.1 hjk.ne))
  refine ⟨hx.1, fun j k hjk => ?_⟩
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h
  · exact (key k j h).symm

/-- **Theorem 3.2.5** (Topkis, p. 101). If `f x j` is strictly supermodular in `(x, j)` on
`(×ᵢ Xᵢ) × {1, …, m}`, every optimal matching is increasing. -/
theorem theorem_3_2_5 {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hf : StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2)
      (qualityBox X ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : x ∈ optimalMatchings X f) : IsIncreasingMatching X x := by
  refine ⟨hx.1, exchange_monotone_of_no_step ?_⟩
  rintro y ⟨j, k, hjk, hc, rfl⟩
  exact not_le.2 (exchange_totalProfit_lt hf (IsMatching.mem_box hx.1) hjk hc)
    (hx.2 _ (IsMatching.exchange hx.1 hjk.ne))

/-- Under the hypotheses of Theorem 3.2.5 a matching in a tight labour market is optimal if and only
if it is increasing (Topkis, p. 101). -/
theorem claim_3_2_tight_optimal_iff_increasing {ι : Type*} [Finite ι] {m : ℕ}
    {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ} (hT : IsTight m X)
    (hf : StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2)
      (qualityBox X ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} : x ∈ optimalMatchings X f ↔ IsIncreasingMatching X x :=
  ⟨theorem_3_2_5 hf, theorem_3_2_3_tight hT hf.supermodularOn⟩

/-! ### Homogeneous firms -/

/-- The firms are **homogeneous** when `f x j` does not depend on `j` (Topkis, p. 97), here for
vectors `x` in a set `A`. -/
def HomogeneousOn {ι : Type*} {m : ℕ} (f : (ι → ℝ) → Fin m → ℝ) (A : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ A, ∀ j k, f x j = f x k

/-- With homogeneous firms supermodularity in `x` is supermodularity in `(x, j)`. -/
theorem HomogeneousOn.supermodularOn {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ}
    {A : Set (ι → ℝ)} (hA : IsSublattice A) (h : HomogeneousOn f A)
    (hf : ∀ j, SupermodularOn (fun x => f x j) A) :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ) := by
  rintro ⟨x, j⟩ hx ⟨y, k⟩ hy
  have h1 := hf j hx.1 hy.1
  have h2 := h y hy.1 j k
  have h3 := h (x ⊔ y) (hA.supClosed hx.1 hy.1) j (j ⊔ k)
  have h4 := h (x ⊓ y) (hA.infClosed hx.1 hy.1) j (j ⊓ k)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h1 ⊢
  linarith

/-- With homogeneous firms the total profit does not change when the firms are permuted. -/
theorem HomogeneousOn.totalProfit_perm {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ}
    {A : Set (ι → ℝ)} (h : HomogeneousOn f A) {x : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A)
    (σ : Equiv.Perm (Fin m)) : totalProfit f (x ∘ σ) = totalProfit f x := by
  rw [totalProfit, totalProfit, ← Equiv.sum_comp σ fun j => f (x j) j]
  exact Finset.sum_congr rfl fun j _ => h _ (hx (σ j)) j (σ j)

/-- The result of Lin (1992), first part (Topkis, pp. 97-98): with homogeneous firms, a tight labour
market and `f x j` supermodular in `x`, every ordered matching is optimal. -/
theorem claim_3_2_lin_ordered_optimal {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hT : IsTight m X) (hh : HomogeneousOn f (qualityBox X))
    (hf : ∀ j, SupermodularOn (fun x => f x j) (qualityBox X)) {x : Fin m → ι → ℝ}
    (hx : IsOrderedMatching X x) : x ∈ optimalMatchings X f := by
  obtain ⟨σ, hσ⟩ := claim_3_2_ordered_permutation.1 hx
  have h1 := theorem_3_2_3_tight hT (hh.supermodularOn (qualityBox_isSublattice X) hf) hσ
  exact ⟨hx.1, fun y hy => (h1.2 y hy).trans (hh.totalProfit_perm hx.1.mem_box σ).le⟩

/-- The result of Lin (1992), second part (Topkis, p. 98): with homogeneous firms and `f x j`
strictly supermodular in `x`, every optimal matching is ordered. The labour market need not be
tight. -/
theorem claim_3_2_lin_optimal_ordered {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hh : HomogeneousOn f (qualityBox X))
    (hf : ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) {x : Fin m → ι → ℝ}
    (hx : x ∈ optimalMatchings X f) : IsOrderedMatching X x :=
  theorem_3_2_4 (hh.supermodularOn (qualityBox_isSublattice X) fun j => (hf j).supermodularOn)
    hf hx

/-- With homogeneous firms, a tight labour market and `f x j` strictly supermodular in `x`, the
optimal matchings are the ordered matchings. -/
theorem claim_3_2_lin_optimal_iff_ordered {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hT : IsTight m X) (hh : HomogeneousOn f (qualityBox X))
    (hf : ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) {x : Fin m → ι → ℝ} :
    x ∈ optimalMatchings X f ↔ IsOrderedMatching X x :=
  ⟨claim_3_2_lin_optimal_ordered hh hf,
    claim_3_2_lin_ordered_optimal hT hh fun j => (hf j).supermodularOn⟩

/-- Assortative matching, the result of Becker (1973) and Brock (Topkis, p. 97): with two types of
workers, homogeneous firms, a tight labour market and `f x j` strictly supermodular in `x`, every
optimal matching is ordered, and some numbering `σ` of the firms gives the `j`-th best worker of the
first type and the `j`-th best worker of the second type to the same firm `σ j`. -/
theorem claim_3_2_becker {m : ℕ} {X : Fin 2 → Multiset ℝ} {f : (Fin 2 → ℝ) → Fin m → ℝ}
    (hT : IsTight m X) (hh : HomogeneousOn f (qualityBox X))
    (hf : ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) {x : Fin m → Fin 2 → ℝ}
    (hx : x ∈ optimalMatchings X f) : IsOrderedMatching X x ∧
      ∃ σ : Equiv.Perm (Fin m), List.ofFn (fun j => x (σ j) 0) = (X 0).sort (· ≥ ·) ∧
        List.ofFn (fun j => x (σ j) 1) = (X 1).sort (· ≥ ·) := by
  have h1 := claim_3_2_lin_optimal_ordered hh hf hx
  obtain ⟨σ, hσ⟩ := claim_3_2_tight_ordered_jth_best hT h1
  exact ⟨h1, σ, hσ 0, hσ 1⟩

/-! ### The production function of Kremer -/

/-- The product of the components is strictly increasing on the vectors with positive
components. -/
theorem prod_strictMonoOn {ι : Type*} [Fintype ι] :
    StrictMonoOn (fun x : ι → ℝ => ∏ i, x i) {x | ∀ i, 0 < x i} := fun x hx y _ hxy => by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
  exact Finset.prod_lt_prod₀ (fun i _ => hx i) (fun i _ => hle i) ⟨i, Finset.mem_univ i, hi⟩

/-- The Cobb-Douglas function with all exponents equal to `1` is strictly supermodular on the
vectors with positive components. -/
theorem prod_strictSupermodularOn {ι : Type*} [Fintype ι] :
    StrictSupermodularOn (fun x : ι → ℝ => ∏ i, x i) {x | ∀ i, 0 < x i} := by
  intro x hx y hy h1 h2
  have hm : ∀ i, 0 < (x ⊓ y) i := fun i => lt_inf_iff.2 ⟨hx i, hy i⟩
  have h3 : ∏ i, (x ⊓ y) i < ∏ i, x i := prod_strictMonoOn hm hx (inf_lt_left.2 h1)
  have h4 : ∏ i, (x ⊓ y) i < ∏ i, y i := prod_strictMonoOn hm hy (inf_lt_right.2 h2)
  have h5 : (∏ i, (x ⊓ y) i) * ∏ i, (x ⊔ y) i = (∏ i, x i) * ∏ i, y i := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => min_mul_max (x i) (y i)
  have h6 : 0 < ∏ i, (x ⊓ y) i := Finset.prod_pos fun i _ => hm i
  have h7 := mul_pos (sub_pos.2 h3) (sub_pos.2 h4)
  have h8 : 0 < (∏ i, (x ⊓ y) i) *
      (∏ i, (x ⊔ y) i + ∏ i, (x ⊓ y) i - ∏ i, x i - ∏ i, y i) := by
    linear_combination h7 - h5
  have h9 := pos_of_mul_pos_right h8 h6.le
  dsimp only
  linarith

/-- The result of Kremer (1993) (Topkis, p. 98). All firms have the Cobb-Douglas production function
`c ∏ᵢ xᵢ` with exponents `1` and `c > 0`, and pay the wage `w i z` to a worker of type `i` with
quality `z`. If all qualities are positive, every optimal matching is ordered. Kremer has a loose
labour market; this is not needed. -/
theorem claim_3_2_kremer {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    (hX : ∀ i, ∀ z ∈ X i, 0 < z) {c : ℝ} (hc : 0 < c) (w : ι → ℝ → ℝ) {x : Fin m → ι → ℝ}
    (hx : x ∈ optimalMatchings X fun x _ => c * ∏ i, x i - ∑ i, w i (x i)) :
    IsOrderedMatching X x := by
  refine claim_3_2_lin_optimal_ordered (fun _ _ _ _ => rfl) (fun _ => ?_) hx
  intro x hx y hy h1 h2
  have h3 := mul_lt_mul_of_pos_left (prod_strictSupermodularOn
    (fun i => hX i _ (mem_qualityBox.1 hx i)) (fun i => hX i _ (mem_qualityBox.1 hy i)) h1 h2) hc
  have h4 : ∑ i, w i ((x ⊔ y) i) + ∑ i, w i ((x ⊓ y) i) = ∑ i, w i (x i) + ∑ i, w i (y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (x i) (y i) with h | h
    · simp [h, add_comm]
    · simp [h]
  dsimp only at h3 ⊢
  linarith

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Loose labour markets and wages

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 98-99.

* `claim_3_2_loose_optimal_iff`: in a loose labour market a matching is optimal exactly when each
  firm maximizes its own profit, problem (3.2.2).
* `theorem_3_2_1`: if `f x j` is supermodular in `(x, j)`, the sets of optimal hiring decisions are
  increasing in `j` for the induced set order, and there is an increasing optimal matching.
* `theorem_3_2_2`: if the sets of optimal hiring decisions are increasing in `j` for all wage
  functions, the profit before wages is supermodular in `(x, j)`; `claim_3_2_wages_iff` has both
  directions.

Departure: p. 99 adds the wages to the profit, `f x j = g x j + ∑ᵢ wᵢ (xᵢ)`. For all real functions
`wᵢ` the sign does not matter. `theorem_3_2_2_net` subtracts them, and nonnegative wages suffice.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The set of optimal hiring decisions of firm `j` when it can choose from the entire labour
market, the solutions of problem (3.2.2) (Topkis, p. 98). -/
def hiringDecisions {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (f : (ι → ℝ) → Fin m → ℝ)
    (j : Fin m) : Set (ι → ℝ) :=
  argmaxOn (fun x => f x j) (qualityBox X)

/-- In a loose labour market a matching is optimal if and only if the workers of each firm `j` are
an optimal solution of the problem (3.2.2) of this firm (Topkis, p. 98). -/
theorem claim_3_2_loose_optimal_iff {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hL : IsLoose m X) {x : Fin m → ι → ℝ} :
    x ∈ optimalMatchings X f ↔ ∀ j, x j ∈ hiringDecisions X f j := by
  constructor
  · intro hx j
    refine ⟨IsMatching.mem_box hx.1 j, fun y hy => not_lt.1 fun hlt => ?_⟩
    have h1 : IsMatching X (Function.update x j y) :=
      (claim_3_2_loose_matching_iff hL).2 fun k => by
        by_cases hk : k = j
        · rw [hk, Function.update_self]
          exact hy
        · rw [Function.update_of_ne hk]
          exact IsMatching.mem_box hx.1 k
    refine not_le.2 ?_ (hx.2 _ h1)
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hk : k = j
      · rw [hk, Function.update_self]
        exact hlt.le
      · rw [Function.update_of_ne hk]
    · rw [Function.update_self]
      exact hlt
  · intro h
    exact ⟨(claim_3_2_loose_matching_iff hL).2 fun j => (h j).1, fun y hy =>
      Finset.sum_le_sum fun j _ => (h j).2 _ (IsMatching.mem_box hy j)⟩

/-- If `f x j` is supermodular in `(x, j)`, the sets of optimal hiring decisions of problem (3.2.2)
are increasing in `j`, whatever the labour market. -/
theorem hiringDecisions_increasing {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ}
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ)) :
    IncreasingCorrOn (hiringDecisions X f) Set.univ := by
  have hS := qualityBox_isSublattice X
  intro s _ t _ hst a ha b hb
  exact theorem_2_8_1 (S := fun _ : Fin m => qualityBox X) (D := Set.univ)
    (fun _ _ _ _ _ a ha b hb => ⟨hS.infClosed ha hb, hS.supClosed ha hb⟩)
    (fun _ _ => subset_rfl) (fun j hj => complementarity_section_left hf hj)
    (theorem_2_6_1_prod hf) ⟨trivial, a, ha⟩ ⟨trivial, b, hb⟩ hst ha hb

/-- **Theorem 3.2.1** (Topkis, p. 98). Let the labour market be loose, with at least `m` workers of
each type. If `f x j` is supermodular in `(x, j)` on `(×ᵢ Xᵢ) × {1, …, m}`, the set of optimal
hiring decisions of firm `j` is increasing in `j` for the induced set order, and there is an
increasing optimal matching. -/
theorem theorem_3_2_1 {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hL : IsLoose m X) (hX : ∀ i, m ≤ (X i).card)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ)) :
    IncreasingCorrOn (hiringDecisions X f) Set.univ ∧
      ∃ x ∈ optimalMatchings X f, IsIncreasingMatching X x := by
  have h1 := hiringDecisions_increasing hf
  have hne : ∀ j : Fin m, (qualityBox X).Nonempty := fun j =>
    let ⟨x, hx⟩ := claim_3_2_matching_exists hX
    ⟨x j, IsMatching.mem_box hx j⟩
  have h2 := extremes_of_finite (f := f) (S := fun _ => qualityBox X) (D := Set.univ)
    (h1.mono fun _ _ => trivial) (fun j _ => hne j) fun _ _ => qualityBox_finite X
  choose x hx using fun j => h2.exists_isGreatest j trivial
  have h3 : x ∈ optimalMatchings X f := (claim_3_2_loose_optimal_iff hL).2 fun j => (hx j).1
  exact ⟨h1, x, h3, h3.1, fun j k hjk =>
    h2.monotone_greatest x (fun j _ => hx j) trivial trivial hjk⟩

/-! ### Wages -/

/-- Wages that make only the vectors `x` with component `i` equal to `a` or `b` attractive: `0` for
the quality `a` of type `i`, `-c` for its quality `b`, and a large loss `-K` for the qualities of
other types that differ from `x`, and for the other qualities of type `i`. -/
theorem wages_confine {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) {a b : ℝ}
    (hab : a ≠ b) (c : ℝ) {K : ℝ} (hK : 0 ≤ K) : ∃ w : ι → ℝ → ℝ,
      ∑ k, w k (Function.update x i a k) = 0 ∧ ∑ k, w k (Function.update x i b k) = -c ∧
        ∀ y, y ≠ Function.update x i a → y ≠ Function.update x i b →
          ∑ k, w k (y k) ≤ |c| - K := by
  let w : ι → ℝ → ℝ := fun k z =>
    if k = i then (if z = a then 0 else if z = b then -c else -K) else if z = x k then 0 else -K
  have hw : ∀ d, ∑ k, w k (Function.update x i d k) = w i d := fun d => by
    rw [Finset.sum_eq_single i]
    · rw [Function.update_self]
    · intro k _ hk
      simp [w, hk]
    · simp
  refine ⟨w, ?_, ?_, fun y h1 h2 => ?_⟩
  · rw [hw]
    simp [w]
  · rw [hw]
    simp [w, hab.symm]
  · have h3 : ∃ k₀, w k₀ (y k₀) = -K := by
      by_contra hc
      rw [not_exists] at hc
      have h4 : ∀ k, k ≠ i → y k = x k := fun k hk => by
        by_contra hk'
        exact hc k (by simp [w, hk, hk'])
      have h5 : y i = a ∨ y i = b := by
        by_contra hi
        rw [not_or] at hi
        exact hc i (by simp [w, hi.1, hi.2])
      rcases h5 with h5 | h5
      · exact h1 (Function.eq_update_iff.2 ⟨h5, h4⟩)
      · exact h2 (Function.eq_update_iff.2 ⟨h5, h4⟩)
    obtain ⟨k₀, hk₀⟩ := h3
    have h6 : ∀ k ∈ Finset.univ,
        w k (y k) ≤ (if k = k₀ then -K else 0) + if k = i then |c| else 0 := fun k _ => by
      have h7 := abs_nonneg c
      have h8 := neg_abs_le c
      by_cases hk : k = k₀
      · rw [hk, hk₀]
        split_ifs <;> linarith
      · by_cases hi : k = i
        · subst hi
          simp only [w, hk, ↓reduceIte]
          split_ifs <;> linarith
        · simp only [w, hk, hi, ↓reduceIte]
          split_ifs <;> linarith
    refine (Finset.sum_le_sum h6).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring

/-- **Theorem 3.2.2** (Topkis, p. 99). Let `g x j` be the profit of firm `j` before wages and let
the profit with the wage functions `w` be `f x j = g x j + ∑ᵢ wᵢ (xᵢ)`. If for every `w` the set of
optimal hiring decisions, the maximizers of `f x j` over `×ᵢ Xᵢ`, is increasing in `j` for the
induced set order, then `g x j` is supermodular in `(x, j)` on `(×ᵢ Xᵢ) × {1, …, m}`. The book
states this for a loose labour market, where these sets describe the optimal matchings; the
implication holds for every labour market. -/
theorem theorem_3_2_2 {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    {g : (ι → ℝ) → Fin m → ℝ}
    (h : ∀ w : ι → ℝ → ℝ,
      IncreasingCorrOn (hiringDecisions X fun x j => g x j + ∑ i, w i (x i)) Set.univ) :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => g p.1 p.2) (qualityBox X ×ˢ Set.univ) := by
  classical
  have hbd : ∀ j, ∃ M, ∀ x ∈ qualityBox X, |g x j| ≤ M := fun j => by
    obtain ⟨M, hM⟩ := ((qualityBox_finite X).image fun x => |g x j|).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  refine theorem_2_6_2_prod (qualityBox_isSublattice X)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (complementarity_diff_iff.2 ?_) ?_
    fun x _ => (strictSupermodularOn_of_linearOrder _ _).supermodularOn
  · intro i x hx a b s t hab hst h1 h2 _ _
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    by_contra hcon
    rw [not_le] at hcon
    dsimp only at hcon
    obtain ⟨M, hM⟩ := hbd s
    obtain ⟨N, hN⟩ := hbd t
    have hu : Function.update x i a ∈ qualityBox X := update_mem_box hx h1.1
    have hv : Function.update x i b ∈ qualityBox X := update_mem_box hx h2.1
    have hle : Function.update x i a ≤ Function.update x i b := Function.update_mono hab.le
    generalize hc : (g (Function.update x i b) s - g (Function.update x i a) s +
      (g (Function.update x i b) t - g (Function.update x i a) t)) / 2 = c
    have hM0 := (abs_nonneg _).trans (hM _ hu)
    have hN0 := (abs_nonneg _).trans (hN _ hu)
    have hc0 := abs_nonneg c
    obtain ⟨w, hw1, hw2, hw3⟩ := wages_confine x i hab.ne c
      (K := 2 * M + 2 * N + 2 * |c|) (by linarith)
    have hc1 := le_abs_self c
    have hus := abs_le.1 (hM _ hu)
    have hvs := abs_le.1 (hM _ hv)
    have hut := abs_le.1 (hN _ hu)
    have hvt := abs_le.1 (hN _ hv)
    have h3 : Function.update x i b ∈
        hiringDecisions X (fun x j => g x j + ∑ i, w i (x i)) s := by
      refine ⟨hv, fun y hy => ?_⟩
      dsimp only
      by_cases hy1 : y = Function.update x i a
      · rw [hy1, hw1, hw2]
        linarith
      by_cases hy2 : y = Function.update x i b
      · rw [hy2]
      · have h4 := hw3 y hy1 hy2
        have h5 := abs_le.1 (hM _ hy)
        rw [hw2]
        linarith [h5.2, hvs.1]
    have h4 : Function.update x i a ∈
        hiringDecisions X (fun x j => g x j + ∑ i, w i (x i)) t := by
      refine ⟨hu, fun y hy => ?_⟩
      dsimp only
      by_cases hy1 : y = Function.update x i a
      · rw [hy1]
      by_cases hy2 : y = Function.update x i b
      · rw [hy2, hw1, hw2]
        linarith
      · have h4 := hw3 y hy1 hy2
        have h5 := abs_le.1 (hN _ hy)
        rw [hw1]
        linarith [h5.2, hut.1]
    have h5 := (h w trivial trivial hst h3 h4).2
    rw [sup_eq_left.2 hle] at h5
    have h6 := h5.2 _ hu
    dsimp only at h6
    rw [hw1, hw2] at h6
    linarith
  · intro j _
    obtain ⟨M, hM⟩ := hbd j
    refine theorem_2_7_4 (qualityBox_isSublattice X) ⟨4 * M + 2, fun x hx y hy => ?_⟩ ?_
    · have h1 := abs_le.1 (hM x hx)
      have h2 := abs_le.1 (hM y hy)
      linarith [h1.1, h2.2]
    · rintro w ⟨w', hw⟩
      have h1 := (h w').isSublattice (Set.mem_univ j)
      simpa only [hiringDecisions, ← hw] using h1

/-- **Theorem 3.2.2** with the wages subtracted from the profit, `f x j = g x j - ∑ᵢ wᵢ (xᵢ)`. It is
enough that the sets of optimal hiring decisions are increasing for nonnegative wage functions. -/
theorem theorem_3_2_2_net {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    {g : (ι → ℝ) → Fin m → ℝ}
    (h : ∀ w : ι → ℝ → ℝ, (∀ i z, 0 ≤ w i z) →
      IncreasingCorrOn (hiringDecisions X fun x j => g x j - ∑ i, w i (x i)) Set.univ) :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => g p.1 p.2) (qualityBox X ×ˢ Set.univ) := by
  refine theorem_3_2_2 fun w => ?_
  have hbd : ∀ i, ∃ M, ∀ z ∈ X i, w i z ≤ M := fun i => by
    obtain ⟨M, hM⟩ := ((X i).finite_toSet.image (w i)).bddAbove
    exact ⟨M, fun z hz => hM ⟨z, hz, rfl⟩⟩
  choose M hM using hbd
  have h1 : ∀ x ∈ qualityBox X,
      ∑ i, |M i - w i (x i)| = ∑ i, M i - ∑ i, w i (x i) := fun x hx => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      abs_of_nonneg (sub_nonneg.2 (hM i _ (mem_qualityBox.1 hx i)))
  have h2 : (hiringDecisions X fun x j => g x j + ∑ i, w i (x i)) =
      hiringDecisions X fun x j => g x j - ∑ i, |M i - w i (x i)| := by
    funext j
    ext x
    refine and_congr_right fun hx => forall₂_congr fun y hy => ?_
    dsimp only
    rw [h1 x hx, h1 y hy]
    constructor <;> intro h3 <;> linarith
  rw [h2]
  exact h (fun i z => |M i - w i z|) fun i z => abs_nonneg _

/-- Theorems 3.2.1 and 3.2.2 together (Topkis, pp. 98-99): the profit `g x j` before wages is
supermodular in `(x, j)` exactly when the sets of optimal hiring decisions are increasing in `j` for
all wage functions. -/
theorem claim_3_2_wages_iff {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    {g : (ι → ℝ) → Fin m → ℝ} :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => g p.1 p.2) (qualityBox X ×ˢ Set.univ) ↔
      ∀ w : ι → ℝ → ℝ,
        IncreasingCorrOn (hiringDecisions X fun x j => g x j + ∑ i, w i (x i)) Set.univ := by
  refine ⟨fun h w => hiringDecisions_increasing ?_, theorem_3_2_2⟩
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
  have h1 := h hx hy
  have h2 := converses_separable_eq (X := fun _ : ι => ℝ) (w := fun x => ∑ i, w i (x i))
    ⟨w, fun _ => rfl⟩ x y
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h1 ⊢
  linarith

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Matching with operational decisions within the firms

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 101-102. After workers with
qualities `x` are assigned to firm `j`, the firm chooses an operational decision `z` in a set
`Sx x j` to maximize `g z x j`. The maximum `f x j` is the profit function of the matching problem.

* `IsOperationalProfit`: equation (3.2.4); each maximization problem has an optimal solution, as the
  book assumes.
* `operationalSet`: the set `S` of all `(z, x, j)`.
* `theorem_3_2_6_a`, `theorem_3_2_6_b`, `theorem_3_2_6_c`: `S` a sublattice, `g` supermodular.
* `theorem_3_2_7_a`, `theorem_3_2_7_b`, `theorem_3_2_7_c`: `g` strictly supermodular.

The operational decisions are in a general lattice; in the book this is `ℝᵏ`, here `Fin k → ℝ`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Equation (3.2.4) (Topkis, p. 101): `f x j` is the attained maximum of `g z x j` over the
operational decisions `z` in `Sx x j`, for all available `x` and all firms `j`. -/
def IsOperationalProfit {ι α : Type*} {m : ℕ} (X : ι → Multiset ℝ)
    (Sx : (ι → ℝ) → Fin m → Set α) (g : α → (ι → ℝ) → Fin m → ℝ) (f : (ι → ℝ) → Fin m → ℝ) :
    Prop :=
  ∀ x ∈ qualityBox X, ∀ j, IsGreatest ((fun z => g z x j) '' Sx x j) (f x j)

/-- The set `S` of all `(z, x, j)` with `x` available and `z` in `Sx x j` (Topkis, p. 101). -/
def operationalSet {ι α : Type*} {m : ℕ} (X : ι → Multiset ℝ) (Sx : (ι → ℝ) → Fin m → Set α) :
    Set (α × (ι → ℝ) × Fin m) :=
  {p | p.2.1 ∈ qualityBox X ∧ p.1 ∈ Sx p.2.1 p.2.2}

/-- The optimal operational decisions of firm `j` with the workers `x`. -/
def operationalDecisions {ι α : Type*} {m : ℕ} (Sx : (ι → ℝ) → Fin m → Set α)
    (g : α → (ι → ℝ) → Fin m → ℝ) (x : ι → ℝ) (j : Fin m) : Set α :=
  argmaxOn (fun z => g z x j) (Sx x j)

/-- If each problem has an optimal solution, there is a profit function that satisfies (3.2.4). -/
theorem operationalProfit_exists {ι α : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ}
    (h : ∀ x ∈ qualityBox X, ∀ j, (operationalDecisions Sx g x j).Nonempty) :
    ∃ f, IsOperationalProfit X Sx g f := by
  classical
  choose z hz using h
  refine ⟨fun x j => if hx : x ∈ qualityBox X then g (z x hx j) x j else 0, fun x hx j => ?_⟩
  simp only [hx, ↓reduceDIte]
  refine ⟨⟨_, (hz x hx j).1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hz x hx j).2 y hy

/-- The section of `S` at `(x, j)` is the set of operational decisions of firm `j` with the
workers `x`. -/
theorem sectionAt_operationalSet {ι α : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    (Sx : (ι → ℝ) → Fin m → Set α) {x : ι → ℝ} (hx : x ∈ qualityBox X) (j : Fin m) :
    sectionAt (operationalSet X Sx) (x, j) = Sx x j := by
  ext z
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- The projection of `S` on the pairs `(x, j)`. -/
theorem snd_image_operationalSet {ι α : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) :
    Prod.snd '' operationalSet X Sx = qualityBox X ×ˢ Set.univ := by
  ext ⟨x, j⟩
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨hp.1, trivial⟩
  · rintro ⟨hx, _⟩
    obtain ⟨z, hz, _⟩ := (hg x hx j).1
    exact ⟨(z, x, j), ⟨hx, hz⟩, rfl⟩

/-- The maxima over the sections of `S`. -/
theorem isGreatest_operationalSet {ι α : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) :
    ∀ t ∈ Prod.snd '' operationalSet X Sx, IsGreatest ((fun z => g z t.1 t.2) ''
      sectionAt (operationalSet X Sx) t) (f t.1 t.2) := by
  rintro ⟨x, j⟩ ht
  rw [snd_image_operationalSet hg] at ht
  rw [sectionAt_operationalSet Sx ht.1 j]
  exact hg x ht.1 j

/-- **Theorem 3.2.6(a)** (Topkis, p. 102). If `S` is a sublattice and `g z x j` is supermodular in
`(z, x, j)` on `S`, the profit function `f x j` is supermodular in `(x, j)` on
`(×ᵢ Xᵢ) × {1, …, m}`. -/
theorem theorem_3_2_6_a {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) (hS : IsSublattice (operationalSet X Sx))
    (hgs : SupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx)) :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) := by
  rw [← snd_image_operationalSet hg]
  exact theorem_2_7_6_max hS hgs (isGreatest_operationalSet hg)

/-- **Theorem 3.2.6(b)** (Topkis, p. 102). Under the hypotheses of part (a) there is an increasing
optimal matching. -/
theorem theorem_3_2_6_b {ι α : Type*} [Finite ι] [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hX : ∀ i, m ≤ (X i).card) (hg : IsOperationalProfit X Sx g f)
    (hS : IsSublattice (operationalSet X Sx))
    (hgs : SupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx)) :
    ∃ x ∈ optimalMatchings X f, IsIncreasingMatching X x :=
  theorem_3_2_3 hX (theorem_3_2_6_a hg hS hgs)

/-- **Theorem 3.2.6(c)** (Topkis, p. 102). Under the hypotheses of part (a), for each increasing
matching `x` the set of optimal operational decisions of firm `j` with the workers `x j` is
increasing in `j` for the induced set order. -/
theorem theorem_3_2_6_c {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ}
    (hS : IsSublattice (operationalSet X Sx))
    (hgs : SupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx))
    {x : Fin m → ι → ℝ} (hx : IsIncreasingMatching X x) :
    IncreasingCorrOn (fun j => operationalDecisions Sx g (x j) j) Set.univ := by
  intro s _ t _ hst a ha b hb
  have h1 : ∀ j, optimalSolutions (fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2)
      (sectionAt (operationalSet X Sx)) (x j, j) = operationalDecisions Sx g (x j) j := fun j => by
    rw [optimalSolutions, sectionAt_operationalSet Sx (hx.1.mem_box j) j, operationalDecisions]
  have h2 := theorem_2_8_2 (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2) hS hgs
    (s := (x s, s)) ⟨a, (h1 s).symm ▸ ha⟩ (t := (x t, t)) ⟨b, (h1 t).symm ▸ hb⟩
    (Prod.mk_le_mk.2 ⟨hx.2 hst, hst⟩)
  rw [h1 s, h1 t] at h2
  exact h2 ha hb

/-- **Theorem 3.2.7(a)** (Topkis, p. 102). If `S` is a sublattice and `g z x j` is strictly
supermodular in `(z, x, j)` on `S`, the profit function `f x j` is strictly supermodular in `(x, j)`
on `(×ᵢ Xᵢ) × {1, …, m}`. -/
theorem theorem_3_2_7_a {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) (hS : IsSublattice (operationalSet X Sx))
    (hgs : StrictSupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx)) :
    StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) := by
  rw [← snd_image_operationalSet hg]
  exact theorem_2_7_7 hS hgs (isGreatest_operationalSet hg)

/-- **Theorem 3.2.7(b)** (Topkis, p. 102). Under the hypotheses of part (a) every optimal matching
is increasing. -/
theorem theorem_3_2_7_b {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) (hS : IsSublattice (operationalSet X Sx))
    (hgs : StrictSupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx))
    {x : Fin m → ι → ℝ} (hx : x ∈ optimalMatchings X f) : IsIncreasingMatching X x :=
  theorem_3_2_5 (theorem_3_2_7_a hg hS hgs) hx

/-- **Theorem 3.2.7(c)** (Topkis, p. 102). Under the hypotheses of part (a), for each optimal
matching `x` the set of optimal operational decisions of firm `j` with the workers `x j` is
increasing in `j` for the induced set order. -/
theorem theorem_3_2_7_c {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) (hS : IsSublattice (operationalSet X Sx))
    (hgs : StrictSupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx))
    {x : Fin m → ι → ℝ} (hx : x ∈ optimalMatchings X f) :
    IncreasingCorrOn (fun j => operationalDecisions Sx g (x j) j) Set.univ :=
  theorem_3_2_6_c hS hgs.supermodularOn (theorem_3_2_7_b hg hS hgs hx)

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hiring no worker or several workers of a type

Topkis, *Supermodularity and Complementarity*, Section 3.2, p. 97: the model covers firms that hire
no worker of some type, or several workers of one type.

* `claim_3_2_no_worker`, `claim_3_2_no_worker_optimal`: add `m` artificial workers to each type,
  with a quality below all others. The matchings of the larger market are the assignments in which a
  firm may hire no worker of a type, and the optimal ones correspond.
* `IsPooledMatching`: several types of workers come from the same pool, as when a type is
  replicated. The constraint of (3.2.1) must be changed (`claim_3_2_pooled_differs`), and with the
  changed constraint there still is an increasing optimal assignment
  (`claim_3_2_pooled_increasing`).
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### No worker of a type -/

/-- An assignment in which a firm may hire no worker of a type: `p j i = none` when firm `j` hires
no worker of type `i`, and no quality is used more often than it is available. -/
def IsPartialMatching {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (p : Fin m → ι → Option ℝ) :
    Prop :=
  ∀ i z, (Finset.univ.filter fun j => some z = p j i).card ≤ (X i).count z

/-- The labour market with `m` artificial workers of quality `a i` added to each type `i`
(Topkis, p. 97). -/
def withArtificial {ι : Type*} (m : ℕ) (a : ι → ℝ) (X : ι → Multiset ℝ) : ι → Multiset ℝ :=
  fun i => X i + Multiset.replicate m (a i)

/-- Hiring no worker of type `i` is written as hiring an artificial worker, of quality `a i`. -/
def encodeHiring {ι : Type*} (a : ι → ℝ) (p : ι → Option ℝ) : ι → ℝ := fun i => (p i).getD (a i)

/-- Hiring an artificial worker of type `i` is read as hiring no worker of this type. -/
noncomputable def decodeHiring {ι : Type*} (a : ι → ℝ) (x : ι → ℝ) : ι → Option ℝ :=
  fun i => if x i = a i then none else some (x i)

/-- The hired workers of a partial matching are available. -/
theorem IsPartialMatching.mem {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {p : Fin m → ι → Option ℝ}
    (hp : IsPartialMatching X p) {j : Fin m} {i : ι} {z : ℝ} (h : p j i = some z) : z ∈ X i :=
  Multiset.count_pos.1 ((Finset.card_pos.2 ⟨j, by simp [h]⟩).trans_le (hp i z))

/-- Decoding is a left inverse of encoding for the hired workers of a partial matching. -/
theorem decode_encodeHiring {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {a : ι → ℝ}
    (ha : ∀ i, ∀ z ∈ X i, a i < z) {p : Fin m → ι → Option ℝ} (hp : IsPartialMatching X p)
    (j : Fin m) : decodeHiring a (encodeHiring a (p j)) = p j := by
  funext i
  rcases h : p j i with _ | z
  · simp [decodeHiring, encodeHiring, h]
  · simp [decodeHiring, encodeHiring, h, (ha i z (hp.mem h)).ne']

/-- Encoding is a left inverse of decoding. -/
theorem encode_decodeHiring {ι : Type*} (a x : ι → ℝ) :
    encodeHiring a (decodeHiring a x) = x := by
  funext i
  by_cases h : x i = a i <;> simp [decodeHiring, encodeHiring, h]

/-- Permitting a firm to hire no worker of a type (Topkis, p. 97). Add `m` artificial workers to
each type, with a quality strictly below all other qualities. Then the assignments in which a firm
may hire no worker of a type correspond one-to-one to the matchings of the larger labour market. -/
theorem claim_3_2_no_worker {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {a : ι → ℝ}
    (ha : ∀ i, ∀ z ∈ X i, a i < z) :
    Set.BijOn (fun (p : Fin m → ι → Option ℝ) j => encodeHiring a (p j))
      {p | IsPartialMatching X p} {x | IsMatching (withArtificial m a X) x} := by
  refine ⟨fun p hp => isMatching_iff_count.2 fun i z => ?_, fun p hp q hq hpq => ?_,
    fun x hx => ⟨fun j => decodeHiring a (x j), fun i z => ?_, ?_⟩⟩
  · rw [withArtificial, Multiset.count_add, Multiset.count_replicate]
    by_cases hz : a i = z
    · simp only [hz, ↓reduceIte]
      exact ((Finset.card_le_univ _).trans (Fintype.card_fin m).le).trans (Nat.le_add_left _ _)
    · simp only [hz, ↓reduceIte, add_zero]
      refine (Finset.card_le_card fun j hj => ?_).trans (hp i z)
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have h1 := hj.2
      rcases h : p j i with _ | y
      · simp only [encodeHiring, h, Option.getD_none] at h1
        exact absurd h1.symm hz
      · simp only [encodeHiring, h, Option.getD_some] at h1
        rw [h1]
  · funext j
    rw [← decode_encodeHiring ha hp j, ← decode_encodeHiring ha hq j]
    exact congrArg (decodeHiring a) (congrFun hpq j)
  · by_cases hz : a i = z
    · have h1 : (Finset.univ.filter fun j => some z = decodeHiring a (x j) i) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun j _ h => ?_
        by_cases h2 : x j i = a i
        · simp [decodeHiring, h2] at h
        · simp only [decodeHiring, h2, ↓reduceIte, Option.some.injEq] at h
          exact h2 (h.symm.trans hz.symm)
      rw [h1, Finset.card_empty]
      exact Nat.zero_le _
    · have h1 := isMatching_iff_count.1 hx i z
      rw [withArtificial, Multiset.count_add, Multiset.count_replicate] at h1
      simp only [hz, ↓reduceIte, add_zero] at h1
      refine (Finset.card_le_card fun j hj => ?_).trans h1
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have h := hj.2
      by_cases h2 : x j i = a i
      · simp [decodeHiring, h2] at h
      · simpa only [decodeHiring, h2, ↓reduceIte, Option.some.injEq] using h
  · funext j
    exact encode_decodeHiring a (x j)

/-- The matching problem of the larger labour market solves the problem in which a firm may hire no
worker of a type (Topkis, p. 97). Let `G q j` be the profit of firm `j` with the hired workers `q`,
and let `f` be a profit function for which an artificial worker has the same effect as no worker.
Then an assignment is optimal exactly when the corresponding matching is. -/
theorem claim_3_2_no_worker_optimal {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {a : ι → ℝ}
    (ha : ∀ i, ∀ z ∈ X i, a i < z) {G : (ι → Option ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hf : ∀ p : Fin m → ι → Option ℝ, IsPartialMatching X p →
      ∀ j, f (encodeHiring a (p j)) j = G (p j) j)
    {p : Fin m → ι → Option ℝ} (hp : IsPartialMatching X p) :
    p ∈ argmaxOn (fun q : Fin m → ι → Option ℝ => ∑ j, G (q j) j) {q | IsPartialMatching X q} ↔
      (fun j => encodeHiring a (p j)) ∈ optimalMatchings (withArtificial m a X) f := by
  have hB := claim_3_2_no_worker (m := m) ha
  have h1 : ∀ q : Fin m → ι → Option ℝ, IsPartialMatching X q →
      totalProfit f (fun j => encodeHiring a (q j)) = ∑ j, G (q j) j := fun q hq =>
    Finset.sum_congr rfl fun j _ => hf q hq j
  constructor
  · intro h
    refine ⟨hB.mapsTo hp, fun x hx => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hB.surjOn hx
    dsimp only
    rw [h1 q hq, h1 p hp]
    exact h.2 q hq
  · intro h
    refine ⟨hp, fun q hq => ?_⟩
    have h2 := h.2 _ (hB.mapsTo hq)
    dsimp only at h2 ⊢
    rwa [h1 q hq, h1 p hp] at h2

/-- For each profit function `G` of the hired workers there is a profit function `f` for which an
artificial worker has the same effect as no worker. -/
theorem claim_3_2_no_worker_profit {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {a : ι → ℝ}
    (ha : ∀ i, ∀ z ∈ X i, a i < z) (G : (ι → Option ℝ) → Fin m → ℝ) :
    ∃ f : (ι → ℝ) → Fin m → ℝ, ∀ p : Fin m → ι → Option ℝ, IsPartialMatching X p →
      ∀ j, f (encodeHiring a (p j)) j = G (p j) j :=
  ⟨fun x j => G (decodeHiring a x) j, fun p hp j => by
    dsimp only
    rw [decode_encodeHiring ha hp j]⟩

/-! ### Several workers from one pool -/

/-- The workers of type `i` come from the pool `pool i`, and `Y k` is the multiset of qualities in
the pool `k`. An assignment is a **pooled matching** when, over all types with the same pool, no
quality is used more often than it is available. -/
def IsPooledMatching {ι κ : Type*} [Fintype ι] [DecidableEq κ] {m : ℕ} (pool : ι → κ)
    (Y : κ → Multiset ℝ) (x : Fin m → ι → ℝ) : Prop :=
  ∀ k z, ∑ i with pool i = k, (Finset.univ.filter fun j => z = x j i).card ≤ (Y k).count z

/-- With one pool for each type the pooled matchings are the matchings. -/
theorem claim_3_2_pooled_id {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {X : ι → Multiset ℝ}
    {x : Fin m → ι → ℝ} : IsPooledMatching id X x ↔ IsMatching X x := by
  rw [isMatching_iff_count]
  refine forall₂_congr fun i z => ?_
  have h1 : (Finset.univ.filter fun k : ι => id k = i) = {i} := by
    ext k
    simp
  rw [h1, Finset.sum_singleton]

/-- Each type of a pooled matching satisfies the constraint of (3.2.1) for its pool. -/
theorem IsPooledMatching.isMatching {ι κ : Type*} [Fintype ι] [DecidableEq κ] {m : ℕ}
    {pool : ι → κ} {Y : κ → Multiset ℝ} {x : Fin m → ι → ℝ} (hx : IsPooledMatching pool Y x) :
    IsMatching (fun i => Y (pool i)) x := by
  refine isMatching_iff_count.2 fun i z => le_trans ?_ (hx (pool i) z)
  exact Finset.single_le_sum
    (f := fun i => (Finset.univ.filter fun j => z = x j i).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)

/-- When a type of workers is replicated, problem (3.2.1) has to be modified, because the types come
from the same pool (Topkis, p. 97). With one firm, two types and a pool of one worker, (3.2.1) for
the two types separately would let the firm hire this worker twice. -/
theorem claim_3_2_pooled_differs :
    ∃ (pool : Fin 2 → Fin 1) (Y : Fin 1 → Multiset ℝ) (x : Fin 1 → Fin 2 → ℝ),
      IsMatching (fun i => Y (pool i)) x ∧ ¬IsPooledMatching pool Y x := by
  refine ⟨fun _ => 0, fun _ => {1}, fun _ _ => 1, fun i => by simp, fun h => ?_⟩
  have h1 := h 0 1
  simp at h1

/-- An exchange keeps an assignment a pooled matching. -/
theorem IsPooledMatching.exchange {ι κ : Type*} [Fintype ι] [DecidableEq κ] {m : ℕ}
    {pool : ι → κ} {Y : κ → Multiset ℝ} {x : Fin m → ι → ℝ} (hx : IsPooledMatching pool Y x)
    {j k : Fin m} (h : j ≠ k) : IsPooledMatching pool Y (exchange x j k) := fun l z => by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) (hx l z)
  have h1 := congrArg (Multiset.count z) (exchange_map_eq x h i)
  rw [Multiset.count_map, Multiset.count_map] at h1
  exact h1

/-- Theorem 3.2.3 when several types of workers come from one pool: if there is a pooled matching
and `f x j` is supermodular in `(x, j)`, some optimal pooled matching is increasing. -/
theorem claim_3_2_pooled_increasing {ι κ : Type*} [Fintype ι] [DecidableEq κ] {m : ℕ}
    {pool : ι → κ} {Y : κ → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hne : {x : Fin m → ι → ℝ | IsPooledMatching pool Y x}.Nonempty)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2)
      (qualityBox (fun i => Y (pool i)) ×ˢ Set.univ)) :
    ∃ x ∈ argmaxOn (totalProfit f) {x : Fin m → ι → ℝ | IsPooledMatching pool Y x},
      Monotone x := by
  have hfin : {x : Fin m → ι → ℝ | IsPooledMatching pool Y x}.Finite :=
    (claim_3_2_finitely_many fun i => Y (pool i)).subset fun x hx => hx.isMatching
  obtain ⟨x, hx⟩ := maximizers_nonempty_of_finite (f := totalProfit f) hfin hne
  obtain ⟨y, hy, hxy, hmono⟩ := exchange_reaches_monotone hfin
    (fun z hz w ⟨j, k, hjk, _, hw⟩ => hw ▸ IsPooledMatching.exchange hz hjk.ne) hx.1
  exact ⟨y, ⟨hy, fun z hz => (hx.2 z hz).trans (exchange_totalProfit_le_of_reaches
    (qualityBox_isSublattice _) hf (IsPooledMatching.isMatching hx.1).mem_box hxy).2⟩, hmono⟩

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples and counterexamples for matchings

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 95-102.

* Instances of the hypotheses: `matching_markets_instance`, `matching_instance_3_2_1`,
  `matching_instance_3_2_2`, `matching_instance_3_2_5`, `matching_instance_3_2_7`.
* The hypotheses of the theorems cannot be weakened to those of the preceding ones:
  `claim_3_2_strict_needed_for_ordered`, `claim_3_2_strict_needed_for_increasing`,
  `claim_3_2_supermodular_needed`, `claim_3_2_tight_needed`.
* `claim_3_2_operational_complementarity_printed_false`: on a sublattice that is not a product set,
  complementarity of each pair of components of `(z, x, j)` does not give supermodularity.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Two types of workers with one worker of quality `1` and one of quality `2` of each type. -/
def twoWorkers : Fin 2 → Multiset ℝ := fun _ => {1, 2}

/-- All qualities of `twoWorkers` are positive. -/
theorem twoWorkers_pos (i : Fin 2) (z : ℝ) (hz : z ∈ twoWorkers i) : 0 < z := by
  rcases (by simpa [twoWorkers] using hz : z = 1 ∨ z = 2) with rfl | rfl <;> norm_num

/-- `twoWorkers` is tight for two firms. -/
theorem twoWorkers_tight : IsTight 2 twoWorkers := fun _ => by simp [twoWorkers]

/-- For two firms the labour market `{1, 2}` for each type is tight and not loose, `{1, 1, 2, 2}` is
loose and not tight, and `{1, 2, 3}` is neither. -/
theorem matching_markets_instance :
    (IsTight 2 twoWorkers ∧ ¬IsLoose 2 twoWorkers) ∧
      (IsLoose 2 (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ)) ∧
        ¬IsTight 2 (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ))) ∧
      ¬IsTight 2 (fun _ : Fin 2 => ({1, 2, 3} : Multiset ℝ)) ∧
        ¬IsLoose 2 (fun _ : Fin 2 => ({1, 2, 3} : Multiset ℝ)) := by
  refine ⟨⟨twoWorkers_tight, fun h => ?_⟩, ⟨fun i z hz => ?_, fun h => ?_⟩, fun h => ?_,
    fun h => ?_⟩
  · have h1 := h 0 1 (by simp [twoWorkers])
    simp [twoWorkers] at h1
  · rcases (by simpa using hz : z = 1 ∨ z = 2) with rfl | rfl <;> simp
  · have h1 := h 0
    simp at h1
  · have h1 := h 0
    simp at h1
  · have h1 := h 0 1 (by simp)
    simp at h1

/-! ### Strictly supermodular profit functions -/

/-- The product of a function of `x` and a function of `t`, both positive, strictly increasing and
strictly supermodular, is strictly supermodular in `(x, t)`. -/
theorem mul_strictSupermodularOn {α τ : Type*} [Lattice α] [Lattice τ] {u : α → ℝ} {v : τ → ℝ}
    {A : Set α} {T : Set τ} (hA : IsSublattice A) (hT : IsSublattice T) (hu0 : ∀ x ∈ A, 0 < u x)
    (hv0 : ∀ t ∈ T, 0 < v t) (hu : StrictMonoOn u A) (hv : StrictMonoOn v T)
    (hus : StrictSupermodularOn u A) (hvs : StrictSupermodularOn v T) :
    StrictSupermodularOn (fun p : α × τ => u p.1 * v p.2) (A ×ˢ T) := by
  refine theorem_2_6_2_prod_strict (f := fun x t => u x * v t) hA hT ?_ (fun t ht => ?_)
    fun x hx => ?_
  · intro x y s t hxy hst h1 h2 h3 _
    have h4 := mul_pos (sub_pos.2 (hu h1.1 h2.1 hxy)) (sub_pos.2 (hv h1.2 h3.2 hst))
    dsimp only
    linarith
  · intro x hx y hy h1 h2
    have h3 := mul_lt_mul_of_pos_right (hus hx hy h1 h2) (hv0 t ht)
    dsimp only
    linarith
  · intro s hs t ht h1 h2
    have h3 := mul_lt_mul_of_pos_left (hvs hs ht h1 h2) (hu0 x hx)
    dsimp only
    linarith

/-- Such a product is strictly increasing. -/
theorem mul_strictMonoOn {α τ : Type*} [PartialOrder α] [PartialOrder τ] {u : α → ℝ} {v : τ → ℝ}
    {A : Set α} {T : Set τ} (hu0 : ∀ x ∈ A, 0 < u x) (hv0 : ∀ t ∈ T, 0 < v t)
    (hu : StrictMonoOn u A) (hv : StrictMonoOn v T) :
    StrictMonoOn (fun p : α × τ => u p.1 * v p.2) (A ×ˢ T) := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy hxy
  rcases Prod.lt_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_lt_mul (hu hx.1 hy.1 h1) (hv.monotoneOn hx.2 hy.2 h2) (hv0 s hx.2) (hu0 y hy.1).le
  · exact mul_lt_mul' (hu.monotoneOn hx.1 hy.1 h1) (hv hx.2 hy.2 h2) (hv0 s hx.2).le (hu0 y hy.1)

/-- The profit function `(∏ᵢ xᵢ) j` of firms `j = 1, …, m` with a Cobb-Douglas technology and
efficiency `j`. -/
def cobbDouglasProfit {ι : Type*} [Fintype ι] {m : ℕ} (x : ι → ℝ) (j : Fin m) : ℝ :=
  (∏ i, x i) * ((j : ℝ) + 1)

/-- The efficiencies of the firms are strictly increasing. -/
theorem efficiency_strictMono {m : ℕ} : StrictMono fun j : Fin m => (j : ℝ) + 1 := fun j k h => by
  have h1 : (j : ℝ) < k := by exact_mod_cast h
  dsimp only
  linarith

/-- With positive qualities `cobbDouglasProfit` is strictly supermodular in `(x, j)`. -/
theorem cobbDouglasProfit_strict {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    (hX : ∀ i, ∀ z ∈ X i, 0 < z) :
    StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => cobbDouglasProfit p.1 p.2)
      (qualityBox X ×ˢ Set.univ) := by
  have h1 : qualityBox X ⊆ {x | ∀ i, 0 < x i} := fun x hx i => hX i _ (mem_qualityBox.1 hx i)
  exact mul_strictSupermodularOn (T := (Set.univ : Set (Fin m))) (qualityBox_isSublattice X)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    (fun x hx => Finset.prod_pos fun i _ => h1 hx i) (fun j _ => by positivity)
    (prod_strictMonoOn.mono h1) (efficiency_strictMono.strictMonoOn _)
    (prod_strictSupermodularOn.mono h1) (strictSupermodularOn_of_linearOrder _ _)

/-- An instance of Theorem 3.2.1: the loose labour market `{1, 1, 2, 2}` with two firms and
`cobbDouglasProfit`. -/
theorem matching_instance_3_2_1 :
    IsLoose 2 (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ)) ∧
      (∀ i, 2 ≤ ((fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ)) i).card) ∧
      SupermodularOn (fun p : (Fin 2 → ℝ) × Fin 2 => cobbDouglasProfit p.1 p.2)
        (qualityBox (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ)) ×ˢ Set.univ) := by
  refine ⟨matching_markets_instance.2.1.1, fun i => by simp,
    (cobbDouglasProfit_strict fun i z hz => ?_).supermodularOn⟩
  rcases (by simpa using hz : z = 1 ∨ z = 2) with rfl | rfl <;> norm_num

/-- An instance of Theorem 3.2.2: with `cobbDouglasProfit` before wages the sets of optimal hiring
decisions are increasing in the firm for all wage functions. -/
theorem matching_instance_3_2_2 (w : Fin 2 → ℝ → ℝ) :
    IncreasingCorrOn (hiringDecisions (m := 2) (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ))
      fun x j => cobbDouglasProfit x j + ∑ i, w i (x i)) Set.univ :=
  claim_3_2_wages_iff.1 matching_instance_3_2_1.2.2 w

/-- The increasing matching of `twoWorkers`. -/
theorem twoWorkers_increasing :
    IsIncreasingMatching twoWorkers (fun j _ => ![1, 2] j : Fin 2 → Fin 2 → ℝ) := by
  refine ⟨fun i => ?_, Fin.monotone_iff_le_succ.2 fun j => ?_⟩
  · rw [Fin.univ_val_map]
    exact le_refl ({1, 2} : Multiset ℝ)
  · fin_cases j
    intro _
    norm_num

/-- An instance of Theorems 3.2.3-3.2.5: for `twoWorkers`, two firms and `cobbDouglasProfit` the
hypotheses hold, and the only optimal matching gives the two better workers to the second firm. -/
theorem matching_instance_3_2_5 :
    StrictSupermodularOn (fun p : (Fin 2 → ℝ) × Fin 2 => cobbDouglasProfit p.1 p.2)
        (qualityBox twoWorkers ×ˢ Set.univ) ∧
      optimalMatchings twoWorkers cobbDouglasProfit =
        {(fun j _ => ![1, 2] j : Fin 2 → Fin 2 → ℝ)} := by
  have h1 := cobbDouglasProfit_strict (m := 2) twoWorkers_pos
  refine ⟨h1, Set.ext fun x => ?_⟩
  rw [claim_3_2_tight_optimal_iff_increasing twoWorkers_tight h1, Set.mem_singleton_iff]
  constructor
  · exact fun hx => (claim_3_2_tight_increasing_unique twoWorkers_tight).unique hx
      twoWorkers_increasing
  · rintro rfl
    exact twoWorkers_increasing

/-- An instance of Theorems 3.2.6 and 3.2.7: two operational decisions with levels `1` and `2`, and
the profit `(∏ₖ zₖ) (∏ᵢ xᵢ) j`. -/
theorem matching_instance_3_2_7 :
    ∃ (Sx : (Fin 2 → ℝ) → Fin 2 → Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ),
      IsOperationalProfit twoWorkers Sx (fun z x j => (∏ k, z k) * cobbDouglasProfit x j) f ∧
      IsSublattice (operationalSet twoWorkers Sx) ∧
      StrictSupermodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × Fin 2 =>
        (∏ k, p.1 k) * cobbDouglasProfit p.2.1 p.2.2) (operationalSet twoWorkers Sx) := by
  have hb := qualityBox_isSublattice twoWorkers
  have h1 : qualityBox twoWorkers ⊆ {x | ∀ i, 0 < x i} := fun x hx i =>
    twoWorkers_pos i _ (mem_qualityBox.1 hx i)
  have hne : (qualityBox twoWorkers).Nonempty :=
    ⟨fun _ => 1, mem_qualityBox.2 fun _ => by simp [twoWorkers]⟩
  obtain ⟨f, hf⟩ := operationalProfit_exists (X := twoWorkers) (m := 2)
    (Sx := fun _ _ => qualityBox twoWorkers)
    (g := fun z x j => (∏ k, z k) * cobbDouglasProfit x j)
    fun x _ j => maximizers_nonempty_of_finite (qualityBox_finite _) hne
  have hS : operationalSet twoWorkers (fun (_ : Fin 2 → ℝ) (_ : Fin 2) => qualityBox twoWorkers) =
      qualityBox twoWorkers ×ˢ (qualityBox twoWorkers ×ˢ Set.univ) := by
    ext p
    exact ⟨fun h => ⟨h.2, h.1, trivial⟩, fun h => ⟨h.2.1, h.1⟩⟩
  have h2 : IsSublattice (qualityBox twoWorkers ×ˢ (Set.univ : Set (Fin 2))) :=
    ⟨fun p hp q hq => ⟨hb.supClosed hp.1 hq.1, trivial⟩,
      fun p hp q hq => ⟨hb.infClosed hp.1 hq.1, trivial⟩⟩
  have h0 : ∀ x ∈ qualityBox twoWorkers, 0 < ∏ i, x i := fun x hx =>
    Finset.prod_pos fun i _ => h1 hx i
  refine ⟨_, f, hf, ?_, ?_⟩
  · rw [hS]
    exact ⟨fun p hp q hq => ⟨hb.supClosed hp.1 hq.1, h2.supClosed hp.2 hq.2⟩,
      fun p hp q hq => ⟨hb.infClosed hp.1 hq.1, h2.infClosed hp.2 hq.2⟩⟩
  · rw [hS]
    exact mul_strictSupermodularOn (v := fun p : (Fin 2 → ℝ) × Fin 2 => cobbDouglasProfit p.1 p.2)
      hb h2 h0 (fun p hp => mul_pos (h0 _ hp.1) (by positivity)) (prod_strictMonoOn.mono h1)
      (mul_strictMonoOn h0 (fun j _ => by positivity) (prod_strictMonoOn.mono h1)
        (efficiency_strictMono.strictMonoOn _))
      (prod_strictSupermodularOn.mono h1) (cobbDouglasProfit_strict twoWorkers_pos)

/-! ### Counterexamples -/

/-- The matching of `twoWorkers` in which each firm has one good worker. -/
theorem twoWorkers_mixed :
    IsMatching twoWorkers (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) := by
  intro i
  rw [Fin.univ_val_map]
  fin_cases i
  · exact le_refl ({1, 2} : Multiset ℝ)
  · exact (Multiset.cons_swap (2 : ℝ) 1 0).le

/-- The two vectors of `twoWorkers_mixed` are unordered. -/
theorem twoWorkers_mixed_not_ordered :
    ¬IsOrderedMatching twoWorkers (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) := by
  rintro ⟨-, h⟩
  rcases h 0 1 (by decide) with h1 | h1
  · have h2 := h1 1
    norm_num at h2
  · have h2 := h1 0
    norm_num at h2

/-- Theorem 3.2.4 needs strict supermodularity in `x`: with a constant profit function, which is
supermodular in `(x, j)`, a matching that is not ordered is optimal, also in a tight labour
market. -/
theorem claim_3_2_strict_needed_for_ordered :
    ∃ (X : Fin 2 → Multiset ℝ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      IsTight 2 X ∧ SupermodularOn (fun p : (Fin 2 → ℝ) × Fin 2 => f p.1 p.2)
        (qualityBox X ×ˢ Set.univ) ∧ x ∈ optimalMatchings X f ∧ ¬IsOrderedMatching X x :=
  ⟨twoWorkers, fun _ _ => 0, ![![1, 2], ![2, 1]], twoWorkers_tight, fun _ _ _ _ => by simp,
    ⟨twoWorkers_mixed, fun _ _ => by simp [totalProfit]⟩, twoWorkers_mixed_not_ordered⟩

/-- Theorem 3.2.5 needs strict supermodularity in `(x, j)`: under the hypotheses of Theorem 3.2.4,
here with homogeneous firms and the profit `x₁ x₂`, an optimal matching is ordered but need not be
increasing. -/
theorem claim_3_2_strict_needed_for_increasing :
    ∃ (X : Fin 2 → Multiset ℝ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      IsTight 2 X ∧ SupermodularOn (fun p : (Fin 2 → ℝ) × Fin 2 => f p.1 p.2)
        (qualityBox X ×ˢ Set.univ) ∧ (∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) ∧
      x ∈ optimalMatchings X f ∧ IsOrderedMatching X x ∧ ¬IsIncreasingMatching X x := by
  have h1 : ∀ _ : Fin 2, StrictSupermodularOn (fun x : Fin 2 → ℝ => ∏ i, x i)
      (qualityBox twoWorkers) := fun _ => prod_strictSupermodularOn.mono fun x hx i =>
    twoWorkers_pos i _ (mem_qualityBox.1 hx i)
  have hh : HomogeneousOn (fun (x : Fin 2 → ℝ) (_ : Fin 2) => ∏ i, x i) (qualityBox twoWorkers) :=
    fun _ _ _ _ => rfl
  have h2 := (claim_3_2_tight_ordered_iff twoWorkers_tight twoWorkers_increasing).2
    ⟨Equiv.swap 0 1, rfl⟩
  refine ⟨twoWorkers, fun x _ => ∏ i, x i, _, twoWorkers_tight,
    hh.supermodularOn (qualityBox_isSublattice _) fun j => (h1 j).supermodularOn, h1,
    claim_3_2_lin_ordered_optimal twoWorkers_tight hh (fun j => (h1 j).supermodularOn) h2, h2,
    fun h => ?_⟩
  have h3 := h.2 (Fin.zero_le 1) 0
  norm_num at h3

/-- Without supermodularity there may be no increasing, and no ordered, optimal matching: for
homogeneous firms with the submodular profit `-x₁ x₂` and `twoWorkers` no optimal matching is
ordered. -/
theorem claim_3_2_supermodular_needed :
    ∃ (X : Fin 2 → Multiset ℝ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ), IsTight 2 X ∧
      HomogeneousOn f (qualityBox X) ∧ (optimalMatchings X f).Nonempty ∧
        ∀ x ∈ optimalMatchings X f, ¬IsOrderedMatching X x := by
  have hh : HomogeneousOn (fun (x : Fin 2 → ℝ) (_ : Fin 2) => -(x 0 * x 1))
      (qualityBox twoWorkers) := fun _ _ _ _ => rfl
  refine ⟨twoWorkers, _, twoWorkers_tight, hh,
    claim_3_2_optimal_exists twoWorkers_tight.le_card _, fun x hx ho => ?_⟩
  obtain ⟨σ, rfl⟩ := (claim_3_2_tight_ordered_iff twoWorkers_tight twoWorkers_increasing).1 ho
  have h1 := hx.2 _ twoWorkers_mixed
  rw [hh.totalProfit_perm twoWorkers_increasing.1.mem_box σ] at h1
  norm_num [totalProfit, Fin.sum_univ_two] at h1

/-- The second part of Theorem 3.2.3 needs a tight labour market: with one firm, one type of
workers, the qualities `1` and `2` and the profit `x`, hiring the worse worker is an increasing
matching that is not optimal. -/
theorem claim_3_2_tight_needed :
    ∃ (X : Fin 1 → Multiset ℝ) (f : (Fin 1 → ℝ) → Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      (∀ i, 1 ≤ (X i).card) ∧ SupermodularOn (fun p : (Fin 1 → ℝ) × Fin 1 => f p.1 p.2)
        (qualityBox X ×ˢ Set.univ) ∧ IsIncreasingMatching X x ∧ x ∉ optimalMatchings X f := by
  refine ⟨fun _ => {1, 2}, fun x _ => x 0, fun _ _ => 1, fun _ => by simp, ?_,
    ⟨fun i => by simp, fun _ _ _ => le_rfl⟩, fun h => ?_⟩
  · rintro ⟨x, s⟩ _ ⟨y, t⟩ _
    have h1 := min_add_max (x 0) (y 0)
    have h2 : (x ⊔ y) 0 = max (x 0) (y 0) := rfl
    have h3 : (x ⊓ y) 0 = min (x 0) (y 0) := rfl
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, h2, h3]
    linarith
  · have h1 := h.2 (fun _ _ => 2) fun i => by simp
    norm_num [totalProfit] at h1

/-- The book says (p. 102) that the supermodularity of `g z x j` in `(z, x, j)` on the sublattice
`S` is equivalent to complementarities between each pair of components of `(z, x, j)`. This needs a
product set, as in `claim_3_2_operational_complementarity_iff`. If firm `j` with the worker `x` can
only choose `z = x`, no two components of `(z, x, j)` can vary with the third fixed unless one of
them is constant, so all pairs have increasing differences for every `g`, but `g z x j = -z j` is
not supermodular on `S`. -/
theorem claim_3_2_operational_complementarity_printed_false :
    ∃ (X : Fin 1 → Multiset ℝ) (Sx : (Fin 1 → ℝ) → Fin 2 → Set (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (f : (Fin 1 → ℝ) → Fin 2 → ℝ),
      IsOperationalProfit X Sx g f ∧ IsSublattice (operationalSet X Sx) ∧
      (∀ j, IncreasingDiffOn (fun z x => g z x j) {p | (p.1, p.2, j) ∈ operationalSet X Sx}) ∧
      (∀ x, IncreasingDiffOn (fun z j => g z x j) {p | (p.1, x, p.2) ∈ operationalSet X Sx}) ∧
      (∀ z, IncreasingDiffOn (fun x j => g z x j) {p | (z, p.1, p.2) ∈ operationalSet X Sx}) ∧
      ¬SupermodularOn (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × Fin 2 => g p.1 p.2.1 p.2.2)
        (operationalSet X Sx) := by
  have hb := qualityBox_isSublattice fun _ : Fin 1 => ({1, 2} : Multiset ℝ)
  refine ⟨fun _ => {1, 2}, fun x _ => {x}, fun z _ j => -(z 0 * (j : ℝ)),
    fun x j => -(x 0 * (j : ℝ)), fun x _ j => by simp, ⟨?_, ?_⟩, ?_, ?_, ?_, fun h => ?_⟩
  · rintro ⟨z, x, s⟩ ⟨h1, h2⟩ ⟨z', y, t⟩ ⟨h3, h4⟩
    obtain rfl : z = x := h2
    obtain rfl : z' = y := h4
    exact ⟨hb.supClosed h1 h3, rfl⟩
  · rintro ⟨z, x, s⟩ ⟨h1, h2⟩ ⟨z', y, t⟩ ⟨h3, h4⟩
    obtain rfl : z = x := h2
    obtain rfl : z' = y := h4
    exact ⟨hb.infClosed h1 h3, rfl⟩
  · intro j z z' x x' _ _ h1 h2 _ _
    obtain rfl : z = x := h1.2
    obtain rfl : z' = z := h2.2
    exact le_rfl
  · intro x z z' s t _ _ h1 h2 _ _
    obtain rfl : z = x := h1.2
    obtain rfl : z' = z := h2.2
    exact le_rfl
  · intro z x x' s t _ _ h1 h2 _ _
    exact le_rfl
  · have h1 := @h (fun _ => 2, fun _ => 2, 0) ⟨mem_qualityBox.2 fun _ => by simp, rfl⟩
      (fun _ => 1, fun _ => 1, 1) ⟨mem_qualityBox.2 fun _ => by simp, rfl⟩
    have h2 : ((fun _ => 2) ⊔ fun _ => 1 : Fin 1 → ℝ) 0 = 2 := by
      norm_num [Pi.sup_apply]
    have h3 : ((0 : Fin 2) ⊔ 1) = 1 := rfl
    have h4 : ((0 : Fin 2) ⊓ 1) = 0 := rfl
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, h2, h3, h4] at h1
    norm_num at h1

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The general model of the firm and the conventions of Section 3.3

Topkis, *Supermodularity and Complementarity*, Sections 3.3.1 and 3.3.2, pp. 103-106.

* `firmProfit`: the profit function (3.3.1), for a decision `x` and a parameter `t` in arbitrary
  types. The book has `x` in `ℝⁿ` and `t` in `ℝᵐ`; the theorems hold for all lattices.
* The profit functions (3.3.2), (3.3.4), (3.3.6), (3.3.7) and (3.3.8) of the five models, and the
  proofs that they are special cases of (3.3.1).
* `ForChains T H`: the convention of p. 106 that hypotheses `H` on the set of parameters are only
  required on each chain in `T`. `claim_3_3_chain_convention` says what this means.
* `firm_statics_max` and `firm_statics_argmax`: how parts (b) and (c) of the theorems follow from
  part (a). A set of optimal solutions that is "increasing in `(t, X)`" is increasing jointly in the
  parameter and in the feasible set, which is ordered by the induced set order.
* The conventions on existence and compactness of p. 106 are explicit hypotheses in the theorems;
  `claim_3_3_compact_convention` and `claim_3_3_regularity` say what they give.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### The profit functions -/

/-- **The profit function (3.3.1)** (Topkis, p. 104): revenue `p μ(p,x,t)` minus the production cost
`c(μ(p,x,t),x,t)` minus the other costs `k(x,t)`. -/
def firmProfit {α τ : Type*} (μ : ℝ → α → τ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ)
    (p : ℝ) (x : α) (t : τ) : ℝ :=
  p * μ p x t - c (μ p x t) x t - k x t

/-- The profit function (3.3.2) of Example 3.3.1 (Topkis, p. 106); the price `p` is constant. -/
def profitConstantPrice {α τ : Type*} (p : ℝ) (μ : α → τ → ℝ) (c : ℝ → α → τ → ℝ)
    (k : α → τ → ℝ) (x : α) (t : τ) : ℝ :=
  p * μ x t - c (μ x t) x t - k x t

/-- The profit function (3.3.4) of Example 3.3.3 (Topkis, p. 109); the unit production cost `c` is a
variable. -/
def profitVariableCost {α τ : Type*} (μ : ℝ → α → τ → ℝ) (k : ℝ → α → τ → ℝ) (p c : ℝ) (x : α)
    (t : τ) : ℝ :=
  p * μ p x t - c * μ p x t - k c x t

/-- The profit function (3.3.6) of Example 3.3.5 (Topkis, p. 115); the unit production cost `c` is
constant. -/
def profitVariablePrice {α τ : Type*} (c : ℝ) (μ : ℝ → α → τ → ℝ) (k : α → τ → ℝ) (p : ℝ) (x : α)
    (t : τ) : ℝ :=
  p * μ p x t - c * μ p x t - k x t

/-- The profit function (3.3.7) of Example 3.3.7 (Topkis, p. 117); demand depends on the price
only. -/
def profitPriceDemand {α τ : Type*} (μ : ℝ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ) (p : ℝ) (x : α)
    (t : τ) : ℝ :=
  p * μ p - c (μ p) x t - k x t

/-- The profit function (3.3.8) of Example 3.3.9 (Topkis, p. 119); demand and production cost depend
on one more variable `y`. -/
def profitExtraVariable {β α τ : Type*} (μ : ℝ → β → ℝ) (c : ℝ → β → ℝ) (k : β → α → τ → ℝ)
    (p : ℝ) (y : β) (x : α) (t : τ) : ℝ :=
  p * μ p y - c (μ p y) y - k y x t

/-- **Example 3.3.1** (Topkis, p. 106) is the general model with a demand that is considered at one
price only. -/
theorem example_3_3_1 {α τ : Type*} (p : ℝ) (μ : α → τ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ)
    (x : α) (t : τ) :
    profitConstantPrice p μ c k x t = firmProfit (fun _ => μ) c k p x t := rfl

/-- **Example 3.3.3** (Topkis, p. 109) is the general model with the linear production cost `c z`,
where the coefficient `c` is a decision variable. -/
theorem example_3_3_3 {α τ : Type*} (μ : ℝ → α → τ → ℝ) (k : ℝ → α → τ → ℝ) (p c : ℝ) (x : α)
    (t : τ) :
    profitVariableCost μ k p c x t = firmProfit (fun p (y : ℝ × α) t => μ p y.2 t)
      (fun z y _ => y.1 * z) (fun y t => k y.1 y.2 t) p (c, x) t := rfl

/-- **Example 3.3.3** (Topkis, p. 109), with the coefficient `c` as a variable parameter. -/
theorem example_3_3_3_parameter {α τ : Type*} (μ : ℝ → α → τ → ℝ) (k : ℝ → α → τ → ℝ) (p c : ℝ)
    (x : α) (t : τ) :
    profitVariableCost μ k p c x t = firmProfit (fun p x (s : ℝ × τ) => μ p x s.2)
      (fun z _ s => s.1 * z) (fun x s => k s.1 x s.2) p x (c, t) := rfl

/-- **Example 3.3.5** (Topkis, p. 115) is the general model with the linear production cost `c z`,
where `c` is a constant. -/
theorem example_3_3_5 {α τ : Type*} (c : ℝ) (μ : ℝ → α → τ → ℝ) (k : α → τ → ℝ) (p : ℝ) (x : α)
    (t : τ) :
    profitVariablePrice c μ k p x t = firmProfit μ (fun z _ _ => c * z) k p x t := rfl

/-- **Example 3.3.7** (Topkis, p. 117) is the general model with a demand that depends on the price
only. -/
theorem example_3_3_7 {α τ : Type*} (μ : ℝ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ) (p : ℝ) (x : α)
    (t : τ) :
    profitPriceDemand μ c k p x t = firmProfit (fun p _ _ => μ p) c k p x t := rfl

/-- **Example 3.3.9** (Topkis, p. 119) is the general model with a demand and a production cost that
depend on the component `y` of the decision `(y, x)` only. -/
theorem example_3_3_9 {β α τ : Type*} (μ : ℝ → β → ℝ) (c : ℝ → β → ℝ) (k : β → α → τ → ℝ) (p : ℝ)
    (y : β) (x : α) (t : τ) :
    profitExtraVariable μ c k p y x t = firmProfit (fun p (w : β × α) _ => μ p w.1)
      (fun z w _ => c z w.1) (fun w t => k w.1 w.2 t) p (y, x) t := rfl

/-- **Example 3.3.9** (Topkis, p. 119), with `y` as a variable parameter. -/
theorem example_3_3_9_parameter {β α τ : Type*} (μ : ℝ → β → ℝ) (c : ℝ → β → ℝ)
    (k : β → α → τ → ℝ) (p : ℝ) (y : β) (x : α) (t : τ) :
    profitExtraVariable μ c k p y x t = firmProfit (fun p _ (s : β × τ) => μ p s.1)
      (fun z _ s => c z s.1) (fun x s => k s.1 x s.2) p x (y, t) := rfl

/-! ### The convention on chains of parameters -/

/-- The hypotheses `H` hold for each chain in the set `T` of variable parameters. This is the
convention of Topkis, p. 106, for the statements that sets of optimal solutions are increasing. -/
def ForChains {τ : Type*} [LE τ] (T : Set τ) (H : Set τ → Prop) : Prop :=
  ∀ T' ⊆ T, IsChain (· ≤ ·) T' → H T'

/-- Two comparable parameters form a chain. -/
theorem firm_isChain_pair {τ : Type*} [Preorder τ] {t₁ t₂ : τ} (h : t₁ ≤ t₂) :
    IsChain (· ≤ ·) ({t₁, t₂} : Set τ) := by
  rintro a (rfl | rfl) b (rfl | rfl) hab
  exacts [absurd rfl hab, .inl h, .inr h, absurd rfl hab]

/-- Two comparable elements form a sublattice. -/
theorem firm_pair_isSublattice {α : Type*} [Lattice α] {x y : α} (h : x ≤ y) :
    IsSublattice ({x, y} : Set α) := by
  constructor
  · rintro a (rfl | rfl) b (rfl | rfl) <;> simp [h]
  · rintro a (rfl | rfl) b (rfl | rfl) <;> simp [h]

/-- Products of ordered sets are ordered. -/
theorem firm_inducedLE_prod {α β : Type*} [Lattice α] [Lattice β] {A₁ A₂ : Set α} {B₁ B₂ : Set β}
    (hA : InducedLE A₁ A₂) (hB : InducedLE B₁ B₂) : InducedLE (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) :=
  fun _ ha _ hb => ⟨⟨(hA ha.1 hb.1).1, (hB ha.2 hb.2).1⟩, ⟨(hA ha.1 hb.1).2, (hB ha.2 hb.2).2⟩⟩

/-- Hypotheses on chains hold for a pair of comparable parameters. -/
theorem ForChains.pair {τ : Type*} [Preorder τ] {T : Set τ} {H : Set τ → Prop} (h : ForChains T H)
    {t₁ t₂ : τ} (h₁ : t₁ ∈ T) (h₂ : t₂ ∈ T) (h12 : t₁ ≤ t₂) : H {t₁, t₂} :=
  h _ (by rintro t (rfl | rfl); exacts [h₁, h₂]) (firm_isChain_pair h12)

/-- **What the chain convention requires** (Topkis, p. 106): a function is supermodular in `(x, t)`
for each chain of parameters if and only if it is supermodular in `x` and has increasing differences
in `(x, t)`. These are the hypotheses of Theorem 2.8.1. -/
theorem claim_3_3_chain_convention {α τ : Type*} [Lattice α] [Lattice τ] {F : α → τ → ℝ}
    {X : Set α} (hX : IsSublattice X) {T : Set τ} :
    ForChains T (fun T' => SupermodularOn (fun q : α × τ => F q.1 q.2) (X ×ˢ T')) ↔
      (∀ t ∈ T, SupermodularOn (fun x => F x t) X) ∧ IncreasingDiffOn F (X ×ˢ T) := by
  constructor
  · intro h
    refine ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst h1 h2 h3 h4 => ?_⟩
    · have h1 := h.pair ht ht le_rfl (x := (x, t)) ⟨hx, .inl rfl⟩ (y := (y, t)) ⟨hy, .inl rfl⟩
      simpa using h1
    · exact theorem_2_6_1_prod (h.pair h1.2 h3.2 hst) hxy hst ⟨h1.1, .inl rfl⟩ ⟨h2.1, .inl rfl⟩
        ⟨h3.1, .inr rfl⟩ ⟨h4.1, .inr rfl⟩
  · rintro ⟨h1, h2⟩ T' hT hc
    have hj : ∀ s ∈ T', ∀ t ∈ T', s ≤ t ∨ t ≤ s := fun s hs t ht => hc.total hs ht
    refine theorem_2_6_2_prod hX ⟨fun s hs t ht => ?_, fun s hs t ht => ?_⟩
      (h2.mono (Set.prod_mono_right hT)) (fun t ht => h1 t (hT ht))
      fun x _ s hs t ht => (add_eq_of_comparable _ (hj s hs t ht)).le
    · rcases hj s hs t ht with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · rcases hj s hs t ht with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]

/-! ### Parts (b) and (c) of the theorems -/

/-- **Theorem 2.7.6 in the form used for the firm** (Topkis, p. 106): if profit is supermodular in
`(x, t)` on `X × T`, the maximal profit over `X` is supermodular in `t`. -/
theorem firm_statics_max {α τ : Type*} [Lattice α] [Lattice τ] {F : α → τ → ℝ} {X : Set α}
    {T : Set τ} (hF : SupermodularOn (fun q : α × τ => F q.1 q.2) (X ×ˢ T)) (hX : IsSublattice X)
    (hT : IsSublattice T) {V : τ → ℝ}
    (hV : ∀ t ∈ T, IsGreatest ((fun x => F x t) '' X) (V t)) : SupermodularOn V T := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · intro s hs
    obtain ⟨x, hx, -⟩ := (hV s hs).1
    exact hx.elim
  have h2 : Prod.snd '' (X ×ˢ T) = T := Set.snd_image_prod hne T
  have h1 := theorem_2_7_6_max (S := X ×ˢ T) (hX.prod hT) hF (g := V) (by
    intro t ht
    rw [h2] at ht
    have h3 : sectionAt (X ×ˢ T) t = X := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
    rw [h3]
    exact hV t ht)
  rwa [h2] at h1

/-- **Theorem 2.8.2 in the form used for the firm** (Topkis, p. 106): if profit is supermodular in
`(x, t)` on `X × T`, the set of optimal decisions is increasing in the parameter and in the feasible
set together. -/
theorem firm_statics_argmax {α τ : Type*} [Lattice α] [Lattice τ] {F : α → τ → ℝ} {X : Set α}
    {T : Set τ} (hF : SupermodularOn (fun q : α × τ => F q.1 q.2) (X ×ˢ T)) {S₁ S₂ : Set α}
    (h₁ : S₁ ⊆ X) (h₂ : S₂ ⊆ X) (hS : InducedLE S₁ S₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => F x t₁) S₁) (argmaxOn (fun x => F x t₂) S₂) := by
  refine problems_inducedLE hS fun x hx y hy => ?_
  have h := claim_2_8_inequality_of_supermodular hF ht x ⟨h₁ hx, ht₁⟩ y ⟨h₂ hy, ht₂⟩
  exact ⟨fun h1 => by linarith, fun h1 => by linarith⟩

/-! ### The conventions on compactness -/

/-- **The compactness convention** (Topkis, p. 106): if an increasing collection of sets has
nonempty compact members, then each has a greatest and a least element, and these are increasing.
The lattice may have any topology with closed rays, for example that of `ℝⁿ`. -/
theorem claim_3_3_compact_convention {α τ : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Preorder τ] {M : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn M D) (hne : ∀ t ∈ D, (M t).Nonempty) (hc : ∀ t ∈ D, IsCompact (M t)) :
    IncreasingExtremes M D :=
  extremes_of_subcomplete h hne fun t ht =>
    topology_isSubcomplete_of_isCompact (h.isSublattice ht) (hc t ht)

/-- The compactness convention for two sets. -/
theorem firm_extremes_pair {α : Type*} [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] {A B : Set α} (hA : IsSublattice A) (hB : IsSublattice B)
    (h : InducedLE A B) (hA' : A.Nonempty) (hB' : B.Nonempty) (hAc : IsCompact A)
    (hBc : IsCompact B) :
    (∃ a b, IsGreatest A a ∧ IsGreatest B b ∧ a ≤ b) ∧
      ∃ a b, IsLeast A a ∧ IsLeast B b ∧ a ≤ b := by
  have key : ∀ {S : Set α}, IsSublattice S → S.Nonempty → IsCompact S →
      (∃ a, IsGreatest S a) ∧ ∃ a, IsLeast S a := by
    intro S hS hne hc
    have h1 := topology_isSubcomplete_of_isCompact hS hc
    obtain ⟨a, ha, ha'⟩ := h1.exists_isLUB S subset_rfl hne
    obtain ⟨b, hb, hb'⟩ := h1.exists_isGLB S subset_rfl hne
    exact ⟨⟨a, ha, ha'.1⟩, ⟨b, hb, hb'.1⟩⟩
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := key hA hA' hAc
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := key hB hB' hBc
  exact ⟨⟨a, b, ha, hb, extremes_greatest_le h ha hb⟩,
    ⟨a', b', ha', hb', extremes_least_le h ha' hb'⟩⟩

/-- **When the conventions hold** (Topkis, p. 106): if the set of feasible decisions is nonempty and
compact and profit is upper semicontinuous in the decision, then an optimal decision exists and the
set of optimal decisions is compact. -/
theorem claim_3_3_regularity {α : Type*} [TopologicalSpace α] {F : α → ℝ} {X : Set α}
    (hne : X.Nonempty) (hc : IsCompact X) (hF : UpperSemicontinuousOn F X) :
    (argmaxOn F X).Nonempty ∧ IsCompact (argmaxOn F X) :=
  extremes_argmax_compact hc hne hF

/-- An optimal decision gives the maximal profit. -/
theorem firm_isGreatest_iff {α : Type*} {F : α → ℝ} {X : Set α} :
    (argmaxOn F X).Nonempty ↔ ∃ m, IsGreatest (F '' X) m := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨F x, ⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, fun y hy => h ⟨y, hy, rfl⟩⟩

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Linear production costs

Topkis, *Supermodularity and Complementarity*, Section 3.3.2, pp. 107, 117 and 120: what the
hypotheses of Theorems 3.3.1, 3.3.4 and 3.3.5 on the production cost mean when this cost is linear
in the level of production, with a unit cost that depends on the other variables. The results are
equivalences, for levels of production in `[0, ∞)`.

The lemmas `cost_linear_...` are for a unit cost on an arbitrary lattice; the book's statements are
in the modules of the three theorems.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-- A linear cost `c(w) z` is submodular in `(z, w)` for `z ≥ 0` exactly when the unit cost is
decreasing and submodular. -/
theorem cost_linear_submodular_iff {L : Type*} [Lattice L] {W : Set L} (hW : IsSublattice W)
    {c : L → ℝ} :
    SubmodularOn (fun q : ℝ × L => c q.2 * q.1) (Set.Ici 0 ×ˢ W) ↔
      AntitoneOn c W ∧ SubmodularOn c W := by
  simp only [submodularOn_iff]
  constructor
  · intro h
    refine ⟨fun v hv w hw hvw => ?_, fun v hv w hw => ?_⟩
    · have h1 := h (x := ((1 : ℝ), v)) ⟨by simp, hv⟩ (y := ((0 : ℝ), w)) ⟨by simp, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hvw, inf_eq_left.2 hvw,
        sup_eq_left.2 (zero_le_one' ℝ), inf_eq_right.2 (zero_le_one' ℝ)] at h1
      linarith
    · have h1 := h (x := ((1 : ℝ), v)) ⟨by simp, hv⟩ (y := ((1 : ℝ), w)) ⟨by simp, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] at h1
      linarith
  · rintro ⟨h1, h2⟩ ⟨y, v⟩ ⟨hy, hv⟩ ⟨z, w⟩ ⟨hz, hw⟩
    simp only [Set.mem_Ici] at hy hz hv hw
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h3 := h2 hv hw
    have hj := hW.supClosed hv hw
    have h4 := h1 hv hj le_sup_left
    have h5 := h1 hw hj le_sup_right
    rcases le_total y z with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h5), mul_nonneg hy (sub_nonneg.2 h3)]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h4), mul_nonneg hz (sub_nonneg.2 h3)]

/-- A linear cost `c(w) z` is submodular in `(-z, w)` for `z ≥ 0` exactly when the unit cost is
increasing and submodular. The first variable is `u = -z`. -/
theorem cost_linear_submodular_neg_iff {L : Type*} [Lattice L] {W : Set L} (hW : IsSublattice W)
    {c : L → ℝ} :
    SubmodularOn (fun q : ℝ × L => c q.2 * -q.1) (Set.Iic 0 ×ˢ W) ↔
      MonotoneOn c W ∧ SubmodularOn c W := by
  have h01 : (-1 : ℝ) ≤ 0 := by norm_num
  simp only [submodularOn_iff]
  constructor
  · intro h
    refine ⟨fun v hv w hw hvw => ?_, fun v hv w hw => ?_⟩
    · have h1 := h (x := ((0 : ℝ), v)) ⟨by simp, hv⟩ (y := ((-1 : ℝ), w)) ⟨by simp, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hvw, inf_eq_left.2 hvw,
        sup_eq_left.2 h01, inf_eq_right.2 h01] at h1
      linarith
    · have h1 := h (x := ((-1 : ℝ), v)) ⟨by simp, hv⟩ (y := ((-1 : ℝ), w)) ⟨by simp, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] at h1
      linarith
  · rintro ⟨h1, h2⟩ ⟨y, v⟩ ⟨hy, hv⟩ ⟨z, w⟩ ⟨hz, hw⟩
    simp only [Set.mem_Iic] at hy hz hv hw
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h3 := h2 hv hw
    have hj := hW.infClosed hv hw
    have h4 := h1 hj hv inf_le_left
    have h5 := h1 hj hw inf_le_right
    have hy' : 0 ≤ -y := neg_nonneg.2 hy
    have hz' : 0 ≤ -z := neg_nonneg.2 hz
    rcases le_total y z with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h4), mul_nonneg hz' (sub_nonneg.2 h3)]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h5), mul_nonneg hy' (sub_nonneg.2 h3)]

/-- A linear cost `c(y) z` with `y` in a chain is supermodular in `(z, y)` for `z ≥ 0` exactly when
the unit cost is increasing. -/
theorem cost_linear_supermodular_iff {β : Type*} [Lattice β] {Y : Set β}
    (hY : IsChain (· ≤ ·) Y) {c : β → ℝ} :
    SupermodularOn (fun q : ℝ × β => c q.2 * q.1) (Set.Ici 0 ×ˢ Y) ↔ MonotoneOn c Y := by
  constructor
  · intro h v hv w hw hvw
    have h1 := h (x := ((1 : ℝ), v)) ⟨by simp, hv⟩ (y := ((0 : ℝ), w)) ⟨by simp, hw⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hvw, inf_eq_left.2 hvw,
      sup_eq_left.2 (zero_le_one' ℝ), inf_eq_right.2 (zero_le_one' ℝ)] at h1
    linarith
  · rintro h ⟨y, v⟩ ⟨hy, hv⟩ ⟨z, w⟩ ⟨hz, hw⟩
    simp only [Set.mem_Ici] at hy hz hv hw
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases hY.total hv hw with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
      simp only [sup_eq_right.2 h1, inf_eq_left.2 h1, sup_eq_left.2 h1, inf_eq_right.2 h1,
        sup_eq_right.2 h2, inf_eq_left.2 h2, sup_eq_left.2 h2, inf_eq_right.2 h2] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (h ‹_› ‹_› h1))]

/-- With a linear production cost the operating profit `p z - c z` is increasing in `z ≥ 0` exactly
when the price is at least the unit cost. -/
theorem cost_linear_margin_iff {p c : ℝ} :
    MonotoneOn (fun z => p * z - c * z) (Set.Ici 0) ↔ c ≤ p := by
  constructor
  · intro h
    have h1 := h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (zero_le_one' ℝ)) zero_le_one
    simp only at h1
    linarith
  · intro h y _ z _ hyz
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hyz)]

/-- A linear cost is concave and convex in the level of production. -/
theorem cost_linear_concave_convex (c : ℝ) {Z : Set ℝ} (hZ : Convex ℝ Z) :
    ConcaveOn ℝ Z (fun z => c * z) ∧ ConvexOn ℝ Z fun z => c * z :=
  ⟨⟨hZ, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩,
    ⟨hZ, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩⟩

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The firm with a constant price

Topkis, *Supermodularity and Complementarity*, Example 3.3.1 and Theorem 3.3.1, pp. 106-107. The
price is a constant parameter; demand and the nonlinear production cost depend on the decision and
on the variable parameter.

`ConstantPriceConditions` collects the hypotheses of Theorem 3.3.1. They are stated for levels of
production in a convex set `Z` that contains all demands; with `Z = ℝ` the functions are defined for
every real number. `constantPrice_instance` is an example in which they hold.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- **The core of Theorem 3.3.1(a)** on one lattice of variables `w`: if demand `μ` is increasing
and supermodular, `p z - c(z, w)` is increasing in `z`, and `c` is concave in `z` and submodular in
`(z, w)`, then the operating profit is supermodular. By Lemma 2.6.4. -/
theorem profit_operating_supermodular {L : Type*} [Lattice L] {W : Set L} (hW : IsSublattice W)
    {p : ℝ} {μ : L → ℝ} {c : ℝ → L → ℝ} {Z : Set ℝ} (hZ : Convex ℝ Z) (hμZ : ∀ w ∈ W, μ w ∈ Z)
    (hμm : MonotoneOn μ W) (hμs : SupermodularOn μ W)
    (hm : ∀ w ∈ W, MonotoneOn (fun z => p * z - c z w) Z)
    (hcc : ∀ w ∈ W, ConcaveOn ℝ Z fun z => c z w)
    (hcs : SubmodularOn (fun q : ℝ × L => c q.1 q.2) (Z ×ˢ W)) :
    SupermodularOn (fun w => p * μ w - c (μ w) w) W := by
  refine lemma_2_6_4_one (g := fun z w => p * z - c z w) hW hμm hμs hZ hμZ ?_ hm fun w hw => ?_
  · refine SupermodularOn.sub (f := fun q : ℝ × L => p * q.1) (fun x _ y _ => ?_) hcs
    exact (example_2_6_2_a (fun z : ℝ => p * z) Set.univ).1 (Set.mem_univ x.1) (Set.mem_univ y.1)
  · exact (cost_linear_concave_convex p hZ).2.sub (hcc w hw)

variable {α τ : Type*} [Lattice α] [Lattice τ] (p : ℝ) (μ : α → τ → ℝ) (c : ℝ → α → τ → ℝ)
  (k : α → τ → ℝ) (Z : Set ℝ) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.1** (Topkis, p. 106), other than that `X` and `T` are
sublattices. The set `Z` of levels of production is convex and contains the demands. -/
structure ConstantPriceConditions : Prop where
  convex_levels : Convex ℝ Z
  demand_mem : ∀ x ∈ X, ∀ t ∈ T, μ x t ∈ Z
  demand_mono : MonotoneOn (fun q : α × τ => μ q.1 q.2) (X ×ˢ T)
  demand_super : SupermodularOn (fun q : α × τ => μ q.1 q.2) (X ×ˢ T)
  margin_mono : ∀ x ∈ X, ∀ t ∈ T, MonotoneOn (fun z => p * z - c z x t) Z
  cost_concave : ∀ x ∈ X, ∀ t ∈ T, ConcaveOn ℝ Z fun z => c z x t
  cost_sub : SubmodularOn (fun q : ℝ × α × τ => c q.1 q.2.1 q.2.2) (Z ×ˢ X ×ˢ T)
  other_sub : SubmodularOn (fun q : α × τ => k q.1 q.2) (X ×ˢ T)

/-- The hypotheses of Theorem 3.3.1 pass to subsets of decisions and parameters. -/
theorem ConstantPriceConditions.mono {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ} {μ : α → τ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z : Set ℝ} {X X' : Set α} {T T' : Set τ}
    (h : ConstantPriceConditions p μ c k Z X T) (hX : X' ⊆ X) (hT : T' ⊆ T) :
    ConstantPriceConditions p μ c k Z X' T' where
  convex_levels := h.convex_levels
  demand_mem x hx t ht := h.demand_mem x (hX hx) t (hT ht)
  demand_mono := h.demand_mono.mono (Set.prod_mono hX hT)
  demand_super := h.demand_super.mono (Set.prod_mono hX hT)
  margin_mono x hx t ht := h.margin_mono x (hX hx) t (hT ht)
  cost_concave x hx t ht := h.cost_concave x (hX hx) t (hT ht)
  cost_sub := h.cost_sub.mono (Set.prod_mono_right (Set.prod_mono hX hT))
  other_sub := h.other_sub.mono (Set.prod_mono hX hT)

/-- **Theorem 3.3.1(a)** (Topkis, p. 106): with a constant price, profit is supermodular in the
decision and the parameter. -/
theorem theorem_3_3_1_a {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ} {μ : α → τ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (hT : IsSublattice T) (h : ConstantPriceConditions p μ c k Z X T) :
    SupermodularOn (fun q : α × τ => profitConstantPrice p μ c k q.1 q.2) (X ×ˢ T) :=
  (profit_operating_supermodular (c := fun z (q : α × τ) => c z q.1 q.2) (hX.prod hT)
    h.convex_levels (fun _ hq => h.demand_mem _ hq.1 _ hq.2) h.demand_mono h.demand_super
    (fun _ hq => h.margin_mono _ hq.1 _ hq.2) (fun _ hq => h.cost_concave _ hq.1 _ hq.2)
    h.cost_sub).sub h.other_sub

/-- **Theorem 3.3.1(b)** (Topkis, p. 106): the maximal profit is supermodular in the parameter. The
maximum is assumed to be attained, as on p. 106. -/
theorem theorem_3_3_1_b {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ} {μ : α → τ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (hT : IsSublattice T) (h : ConstantPriceConditions p μ c k Z X T) {V : τ → ℝ}
    (hV : ∀ t ∈ T, IsGreatest ((fun x => profitConstantPrice p μ c k x t) '' X) (V t)) :
    SupermodularOn V T :=
  firm_statics_max (theorem_3_3_1_a hX hT h) hX hT hV

/-- **Theorem 3.3.1(c)** (Topkis, p. 106): the set of optimal decisions is increasing in `(t, X)`.
The hypotheses are only needed for each chain of parameters; the feasible sets `X₁` and `X₂` are
ordered by the induced set order. -/
theorem theorem_3_3_1_c {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ} {μ : α → τ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (ConstantPriceConditions p μ c k Z X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => profitConstantPrice p μ c k x t₁) X₁)
      (argmaxOn (fun x => profitConstantPrice p μ c k x t₂) X₂) :=
  firm_statics_argmax (theorem_3_3_1_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)) h₁ h₂ h12
    (.inl rfl) (.inr rfl) ht

/-- **The linear case of Theorem 3.3.1** (Topkis, p. 107): for a production cost `c(x,t) z` with
`z ≥ 0`, the three hypotheses on the production cost hold if and only if the price is at least the
unit cost and the unit cost is decreasing and submodular in `(x, t)`. -/
theorem claim_3_3_linear_cost_constant_price {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ}
    {c : α → τ → ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T) :
    ((∀ x ∈ X, ∀ t ∈ T, MonotoneOn (fun z => p * z - c x t * z) (Set.Ici 0)) ∧
      (∀ x ∈ X, ∀ t ∈ T, ConcaveOn ℝ (Set.Ici 0) fun z => c x t * z) ∧
      SubmodularOn (fun q : ℝ × α × τ => c q.2.1 q.2.2 * q.1) (Set.Ici 0 ×ˢ X ×ˢ T)) ↔
    (∀ x ∈ X, ∀ t ∈ T, c x t ≤ p) ∧ AntitoneOn (fun q : α × τ => c q.1 q.2) (X ×ˢ T) ∧
      SubmodularOn (fun q : α × τ => c q.1 q.2) (X ×ˢ T) := by
  have h1 := cost_linear_submodular_iff (hX.prod hT) (c := fun q : α × τ => c q.1 q.2)
  constructor
  · rintro ⟨h2, -, h3⟩
    exact ⟨fun x hx t ht => cost_linear_margin_iff.1 (h2 x hx t ht), h1.1 h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨fun x hx t ht => cost_linear_margin_iff.2 (h2 x hx t ht),
      fun x _ t _ => (cost_linear_concave_convex _ (convex_Ici 0)).1, h1.2 h3⟩

/-- **An instance of Theorem 3.3.1**: price `4`, demand `1 + x + t + x t` on `[0,1]²`, the strictly
concave production cost `(3 - x) z - z² / 10` for `z` in `[0, 5]`, other costs `x² - x t`. -/
theorem constantPrice_instance :
    ConstantPriceConditions 4 (fun x t : ℝ => 1 + x + t + x * t)
      (fun z x _ => (3 - x) * z - z ^ 2 / 10) (fun x t => x ^ 2 - x * t) (Set.Icc 0 5)
      (Set.Icc 0 1) (Set.Icc 0 1) where
  convex_levels := convex_Icc 0 5
  demand_mem x hx t ht := by
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := ht
    constructor <;> nlinarith [mul_nonneg h1 h3, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4)]
  demand_mono := by
    rintro ⟨x, s⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ⟨y, t⟩ ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ ⟨h9, h10⟩
    simp only at *
    nlinarith [mul_nonneg h1 (sub_nonneg.2 h10), mul_nonneg h7 (sub_nonneg.2 h9)]
  demand_super := by
    rintro ⟨x, s⟩ - ⟨y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  margin_mono x hx t _ y hy z hz hyz := by
    simp only
    nlinarith [mul_nonneg hx.1 (sub_nonneg.2 hyz), mul_nonneg (add_nonneg hy.1 hz.1)
      (sub_nonneg.2 hyz)]
  cost_concave x _ t _ := by
    refine ⟨convex_Icc 0 5, fun y _ z _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y - z))]
  cost_sub := by
    rw [submodularOn_iff]
    rintro ⟨y, x, s⟩ - ⟨z, x', t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total y z with h | h <;> rcases le_total x x' with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨x, s⟩ - ⟨y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Choosing the price when demand is log-supermodular

The algebra behind Theorem 3.3.2 and Corollary 3.3.2 of Topkis, *Supermodularity and
Complementarity*, pp. 109-115, on one lattice of variables.

The signs are such that everything increases: `u = -p` is minus the price, `d = -c` is minus the
unit production cost, `w` is the vector of the other variables, `ν u w` is the demand at price
`-u`. Revenue minus production cost is `priceMargin ν u d w = (d - u) ν(u, w)`; it is positive when
`u < d`, that is, when the price is above the unit cost.

* `priceMargin_exchange`: with a log-supermodular demand, the margin is log-supermodular where the
  price is above the cost.
* `priceMargin_max_...`: the maximum over the price is positive, increasing, log-supermodular, and
  so supermodular (Lemma 2.6.6(a)), and convex in `d`.
* `priceMargin_argmax_inducedLE`: the optimal `u` increases with `(d, w)` and the set of prices.
* `priceMargin_joint`: joint optimality of the price and other variables is preserved by meets and
  joins. This gives more than the book states in Theorem 3.3.2(e).
* `twoStage_...`: the two-stage argument of the book for part (e).
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Revenue minus linear production cost, `(p - c) ν`, in the variables `u = -p` and `d = -c`. -/
def priceMargin {L : Type*} (ν : ℝ → L → ℝ) (u d : ℝ) (w : L) : ℝ := (d - u) * ν u w

/-- The function `log (d - u)` is supermodular where `u < d`, in the product form. -/
theorem priceMargin_scalar {u₁ u₂ d₁ d₂ : ℝ} (h₁ : u₁ < d₁) (h₂ : u₂ < d₂) :
    0 < d₁ ⊔ d₂ - u₁ ⊔ u₂ ∧ 0 < d₁ ⊓ d₂ - u₁ ⊓ u₂ ∧
      (d₁ - u₁) * (d₂ - u₂) ≤ (d₁ ⊔ d₂ - u₁ ⊔ u₂) * (d₁ ⊓ d₂ - u₁ ⊓ u₂) := by
  rcases le_total u₁ u₂ with h | h <;> rcases le_total d₁ d₂ with h' | h' <;>
    simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
    refine ⟨by linarith, by linarith, ?_⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-- **The margin is log-supermodular where the price is above the cost.** -/
theorem priceMargin_exchange {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {U : Set ℝ} {N : Set L}
    (hN : IsSublattice N) (hν : LogSupermodularOn (fun q : ℝ × L => ν q.1 q.2) (U ×ˢ N))
    {u₁ u₂ d₁ d₂ : ℝ} {w₁ w₂ : L} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hw₁ : w₁ ∈ N) (hw₂ : w₂ ∈ N)
    (h₁ : u₁ < d₁) (h₂ : u₂ < d₂) :
    0 < priceMargin ν (u₁ ⊔ u₂) (d₁ ⊔ d₂) (w₁ ⊔ w₂) ∧
      0 < priceMargin ν (u₁ ⊓ u₂) (d₁ ⊓ d₂) (w₁ ⊓ w₂) ∧
      priceMargin ν u₁ d₁ w₁ * priceMargin ν u₂ d₂ w₂ ≤
        priceMargin ν (u₁ ⊔ u₂) (d₁ ⊔ d₂) (w₁ ⊔ w₂) *
          priceMargin ν (u₁ ⊓ u₂) (d₁ ⊓ d₂) (w₁ ⊓ w₂) := by
  have hU : IsSublattice U := LinearOrder.isSublattice U
  obtain ⟨hpos, hlog⟩ := (claim_2_6_logSupermodular_iff (hU.prod hN)).1 hν
  obtain ⟨h3, h4, h5⟩ := priceMargin_scalar h₁ h₂
  have h6 := hpos (u₁ ⊔ u₂, w₁ ⊔ w₂) ⟨hU.supClosed hu₁ hu₂, hN.supClosed hw₁ hw₂⟩
  have h7 := hpos (u₁ ⊓ u₂, w₁ ⊓ w₂) ⟨hU.infClosed hu₁ hu₂, hN.infClosed hw₁ hw₂⟩
  have h8 := hlog (x := (u₁, w₁)) ⟨hu₁, hw₁⟩ (y := (u₂, w₂)) ⟨hu₂, hw₂⟩
  have h9 := mul_pos (hpos (u₁, w₁) ⟨hu₁, hw₁⟩) (hpos (u₂, w₂) ⟨hu₂, hw₂⟩)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h6 h7 h8 h9
  refine ⟨mul_pos h3 h6, mul_pos h4 h7, ?_⟩
  unfold priceMargin
  calc (d₁ - u₁) * ν u₁ w₁ * ((d₂ - u₂) * ν u₂ w₂)
      = ((d₁ - u₁) * (d₂ - u₂)) * (ν u₁ w₁ * ν u₂ w₂) := by ring
    _ ≤ ((d₁ ⊔ d₂ - u₁ ⊔ u₂) * (d₁ ⊓ d₂ - u₁ ⊓ u₂)) *
        (ν (u₁ ⊔ u₂) (w₁ ⊔ w₂) * ν (u₁ ⊓ u₂) (w₁ ⊓ w₂)) :=
        mul_le_mul h5 h8 h9.le (mul_pos h3 h4).le
    _ = _ := by ring

/-- A margin at least as large as a positive one has the price above the cost. -/
theorem priceMargin_lt_of_pos {L : Type*} {ν : ℝ → L → ℝ} {u d : ℝ} {w : L} (hν : 0 < ν u w)
    (h : 0 < priceMargin ν u d w) : u < d :=
  sub_pos.1 (pos_of_mul_pos_left h hν.le)

/-- The margin is increasing in `(d, w)` where the price is above the cost. -/
theorem priceMargin_mono {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {N : Set L} {u d₁ d₂ : ℝ}
    {w₁ w₂ : L} (hν : ∀ w ∈ N, 0 < ν u w) (hm : MonotoneOn (ν u) N) (hw₁ : w₁ ∈ N) (hw₂ : w₂ ∈ N)
    (h : u < d₁) (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) : priceMargin ν u d₁ w₁ ≤ priceMargin ν u d₂ w₂ :=
  mul_le_mul (by linarith) (hm hw₁ hw₂ hw) (hν _ hw₁).le (by linarith)

/-- The maximal margin over the prices is positive. -/
theorem priceMargin_max_pos {L : Type*} {ν : ℝ → L → ℝ} {U : Set ℝ} {d m : ℝ} {w : L}
    (hν : ∀ u ∈ U, 0 < ν u w) (hd : ∃ u ∈ U, u < d)
    (hm : IsGreatest ((fun u => priceMargin ν u d w) '' U) m) : 0 < m := by
  obtain ⟨u, hu, hud⟩ := hd
  exact (mul_pos (sub_pos.2 hud) (hν u hu)).trans_le (hm.2 ⟨u, hu, rfl⟩)

/-- **The maximal margin over the prices** is increasing, log-supermodular and supermodular in
`(d, w)`: the proof of Theorem 3.3.2(a) (Topkis, p. 110). -/
theorem priceMargin_max_supermodular {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {U D : Set ℝ}
    {N : Set L} (hN : IsSublattice N)
    (hν : LogSupermodularOn (fun q : ℝ × L => ν q.1 q.2) (U ×ˢ N))
    (hm : ∀ u ∈ U, MonotoneOn (ν u) N) (hD : ∀ d ∈ D, ∃ u ∈ U, u < d) {W : ℝ → L → ℝ}
    (hW : ∀ d ∈ D, ∀ w ∈ N, IsGreatest ((fun u => priceMargin ν u d w) '' U) (W d w)) :
    MonotoneOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) ∧
      LogSupermodularOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) ∧
      SupermodularOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) := by
  have hDs : IsSublattice D := LinearOrder.isSublattice D
  have hpos : ∀ d ∈ D, ∀ w ∈ N, 0 < W d w := fun d hd w hw =>
    priceMargin_max_pos (fun u hu => hν.1 (u, w) ⟨hu, hw⟩) (hD d hd) (hW d hd w hw)
  have hopt : ∀ d ∈ D, ∀ w ∈ N, ∃ u ∈ U, u < d ∧ priceMargin ν u d w = W d w := by
    intro d hd w hw
    obtain ⟨u, hu, he⟩ := (hW d hd w hw).1
    simp only at he
    exact ⟨u, hu, priceMargin_lt_of_pos (hν.1 (u, w) ⟨hu, hw⟩) (he ▸ hpos d hd w hw), he⟩
  have h1 : MonotoneOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) := by
    rintro ⟨d, w⟩ ⟨hd, hw⟩ ⟨d', w'⟩ ⟨hd', hw'⟩ ⟨h1, h2⟩
    simp only at hd hw hd' hw' h1 h2 ⊢
    obtain ⟨u, hu, hud, he⟩ := hopt d hd w hw
    rw [← he]
    exact (priceMargin_mono (fun w hw => hν.1 (u, w) ⟨hu, hw⟩) (hm u hu) hw hw' hud h1 h2).trans
      ((hW d' hd' w' hw').2 ⟨u, hu, rfl⟩)
  have h2 : LogSupermodularOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) := by
    refine (claim_2_6_logSupermodular_iff (hDs.prod hN)).2
      ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
    rintro ⟨d, w⟩ ⟨hd, hw⟩ ⟨d', w'⟩ ⟨hd', hw'⟩
    simp only at hd hw hd' hw'
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    obtain ⟨u, hu, hud, he⟩ := hopt d hd w hw
    obtain ⟨u', hu', hud', he'⟩ := hopt d' hd' w' hw'
    obtain ⟨h3, h4, h5⟩ := priceMargin_exchange hN hν hu hu' hw hw' hud hud'
    have hU : IsSublattice U := LinearOrder.isSublattice U
    rw [← he, ← he']
    exact h5.trans (mul_le_mul
      ((hW _ (hDs.supClosed hd hd') _ (hN.supClosed hw hw')).2 ⟨_, hU.supClosed hu hu', rfl⟩)
      ((hW _ (hDs.infClosed hd hd') _ (hN.infClosed hw hw')).2 ⟨_, hU.infClosed hu hu', rfl⟩)
      h4.le (hpos _ (hDs.supClosed hd hd') _ (hN.supClosed hw hw')).le)
  exact ⟨h1, h2, lemma_2_6_6_a (hDs.prod hN) (.inl h1) h2⟩

/-- The maximal margin over the prices is convex in `d`, as a maximum of affine functions (Topkis,
p. 114). -/
theorem priceMargin_max_convex {L : Type*} {ν : ℝ → L → ℝ} {U D : Set ℝ} (hD : Convex ℝ D) {w : L}
    {W : ℝ → ℝ} (hW : ∀ d ∈ D, IsGreatest ((fun u => priceMargin ν u d w) '' U) (W d)) :
    ConvexOn ℝ D W := by
  refine ⟨hD, fun d hd d' hd' a b ha hb hab => ?_⟩
  obtain ⟨u, hu, he⟩ := (hW _ (hD hd hd' ha hb hab)).1
  have h1 := mul_le_mul_of_nonneg_left ((hW d hd).2 ⟨u, hu, rfl⟩) ha
  have h2 := mul_le_mul_of_nonneg_left ((hW d' hd').2 ⟨u, hu, rfl⟩) hb
  rw [← he]
  simp only [priceMargin, smul_eq_mul] at h1 h2 ⊢
  have h3 : (a * d + b * d' - u) * ν u w = a * ((d - u) * ν u w) + b * ((d' - u) * ν u w) := by
    obtain rfl : b = 1 - a := by linarith
    ring
  linarith

/-- **The optimal price** decreases, that is `u = -p` increases, with `(d, w)` and with the set of
prices, when some price is above the cost: Theorem 3.3.2(b) (Topkis, p. 110). -/
theorem priceMargin_argmax_inducedLE {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {U : Set ℝ} {N : Set L}
    (hN : IsSublattice N) (hν : LogSupermodularOn (fun q : ℝ × L => ν q.1 q.2) (U ×ˢ N))
    {U₁ U₂ : Set ℝ} (hU₁ : U₁ ⊆ U) (hU₂ : U₂ ⊆ U) (hU : InducedLE U₁ U₂) {d₁ d₂ : ℝ} {w₁ w₂ : L}
    (hw₁ : w₁ ∈ N) (hw₂ : w₂ ∈ N) (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) (h₁ : ∃ u ∈ U₁, u < d₁)
    (h₂ : ∃ u ∈ U₂, u < d₂) :
    InducedLE (argmaxOn (fun u => priceMargin ν u d₁ w₁) U₁)
      (argmaxOn (fun u => priceMargin ν u d₂ w₂) U₂) := by
  rintro u ⟨hu, hopt⟩ v ⟨hv, hopt'⟩
  have hp : 0 < priceMargin ν u d₁ w₁ := priceMargin_max_pos
    (fun u hu => hν.1 (u, w₁) ⟨hU₁ hu, hw₁⟩) h₁
    ⟨⟨u, hu, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hopt z hz⟩
  have hp' : 0 < priceMargin ν v d₂ w₂ := priceMargin_max_pos
    (fun u hu => hν.1 (u, w₂) ⟨hU₂ hu, hw₂⟩) h₂
    ⟨⟨v, hv, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hopt' z hz⟩
  obtain ⟨h3, h4, h5⟩ := priceMargin_exchange hN hν (hU₁ hu) (hU₂ hv) hw₁ hw₂
    (priceMargin_lt_of_pos (hν.1 (u, w₁) ⟨hU₁ hu, hw₁⟩) hp)
    (priceMargin_lt_of_pos (hν.1 (v, w₂) ⟨hU₂ hv, hw₂⟩) hp')
  rw [sup_eq_right.2 hd, inf_eq_left.2 hd, sup_eq_right.2 hw, inf_eq_left.2 hw] at *
  obtain ⟨hm, hj⟩ := hU hu hv
  have h6 := hopt _ hm
  have h7 := hopt' _ hj
  simp only at h6 h7
  have h8 : priceMargin ν (u ⊓ v) d₁ w₁ = priceMargin ν u d₁ w₁ :=
    le_antisymm h6 (by nlinarith)
  have h9 : priceMargin ν (u ⊔ v) d₂ w₂ = priceMargin ν v d₂ w₂ :=
    le_antisymm h7 (by nlinarith)
  exact ⟨⟨hm, fun z hz => (hopt z hz).trans_eq h8.symm⟩,
    ⟨hj, fun z hz => (hopt' z hz).trans_eq h9.symm⟩⟩

/-- Arithmetic for `priceMargin_joint`: `r₁`, `r₂` are the margins at two optima with other costs
`k₁`, `k₂`; `rm`, `rj` are the margins at the meet and the join, `q` the margin at a third point. -/
theorem priceMargin_arith {r₁ r₂ rj rm q k₁ k₂ kj km : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hm : 0 < rm)
    (hlog : r₁ * r₂ ≤ rj * rm) (hk : kj + km ≤ k₁ + k₂) (hoptm : rm - km ≤ r₁ - k₁)
    (hoptj : rj - kj ≤ r₂ - k₂) (hoptq : q - kj ≤ r₂ - k₂)
    (h : r₁ ≤ rj ∧ r₂ ≤ q ∨ r₂ ≤ rj ∧ r₁ ≤ q) : rm - km = r₁ - k₁ ∧ rj - kj = r₂ - k₂ := by
  have h3 : r₁ ≤ rj ∧ r₂ ≤ rj := by
    rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · refine ⟨h4, ?_⟩
      by_contra h6
      rw [not_le] at h6
      nlinarith [mul_lt_mul_of_pos_right h6 hm]
    · refine ⟨?_, h4⟩
      by_contra h6
      rw [not_le] at h6
      nlinarith [mul_lt_mul_of_pos_right h6 hm]
  have hj : 0 < rj := h₁.trans_le h3.1
  have h7 : r₁ + r₂ ≤ rj + rm := by
    by_contra h8
    rw [not_le] at h8
    nlinarith [mul_nonneg (sub_nonneg.2 h3.1) (sub_nonneg.2 h3.2), mul_lt_mul_of_pos_left h8 hj]
  constructor <;> linarith

/-- **Meets and joins of joint optima.** Let `(u₁, d₁, w₁)` and `(u₂, d₂, w₂)` be two points, the
first at least as good as every `(u, meet)` and every `(u, d₁, w₁)`, the second at least as good as
every `(u, join)` and every `(u, d₂, w₂)`, where profit is the margin minus a submodular cost `K`.
Then the meet of the two points is as good as the first and the join is as good as the second. -/
theorem priceMargin_joint {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {U D : Set ℝ} {N : Set L}
    (hN : IsSublattice N) (hν : LogSupermodularOn (fun q : ℝ × L => ν q.1 q.2) (U ×ˢ N))
    (hm : ∀ u ∈ U, MonotoneOn (ν u) N) (hD : ∀ d ∈ D, ∃ u ∈ U, u < d) {K : ℝ → L → ℝ}
    (hK : SubmodularOn (fun q : ℝ × L => K q.1 q.2) (D ×ˢ N)) {u₁ u₂ d₁ d₂ : ℝ} {w₁ w₂ : L}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (hw₁ : w₁ ∈ N) (hw₂ : w₂ ∈ N)
    (h1 : ∀ u ∈ U, priceMargin ν u d₁ w₁ ≤ priceMargin ν u₁ d₁ w₁)
    (h2 : ∀ u ∈ U, priceMargin ν u d₂ w₂ ≤ priceMargin ν u₂ d₂ w₂)
    (hmeet : ∀ u ∈ U, priceMargin ν u (d₁ ⊓ d₂) (w₁ ⊓ w₂) - K (d₁ ⊓ d₂) (w₁ ⊓ w₂) ≤
      priceMargin ν u₁ d₁ w₁ - K d₁ w₁)
    (hjoin : ∀ u ∈ U, priceMargin ν u (d₁ ⊔ d₂) (w₁ ⊔ w₂) - K (d₁ ⊔ d₂) (w₁ ⊔ w₂) ≤
      priceMargin ν u₂ d₂ w₂ - K d₂ w₂) :
    priceMargin ν (u₁ ⊓ u₂) (d₁ ⊓ d₂) (w₁ ⊓ w₂) - K (d₁ ⊓ d₂) (w₁ ⊓ w₂) =
        priceMargin ν u₁ d₁ w₁ - K d₁ w₁ ∧
      priceMargin ν (u₁ ⊔ u₂) (d₁ ⊔ d₂) (w₁ ⊔ w₂) - K (d₁ ⊔ d₂) (w₁ ⊔ w₂) =
        priceMargin ν u₂ d₂ w₂ - K d₂ w₂ := by
  have hU : IsSublattice U := LinearOrder.isSublattice U
  have hp₁ : 0 < priceMargin ν u₁ d₁ w₁ := priceMargin_max_pos
    (fun u hu => hν.1 (u, w₁) ⟨hu, hw₁⟩) (hD d₁ hd₁)
    ⟨⟨u₁, hu₁, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz⟩
  have hp₂ : 0 < priceMargin ν u₂ d₂ w₂ := priceMargin_max_pos
    (fun u hu => hν.1 (u, w₂) ⟨hu, hw₂⟩) (hD d₂ hd₂)
    ⟨⟨u₂, hu₂, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact h2 z hz⟩
  have hl₁ := priceMargin_lt_of_pos (hν.1 (u₁, w₁) ⟨hu₁, hw₁⟩) hp₁
  have hl₂ := priceMargin_lt_of_pos (hν.1 (u₂, w₂) ⟨hu₂, hw₂⟩) hp₂
  obtain ⟨-, h4, h5⟩ := priceMargin_exchange hN hν hu₁ hu₂ hw₁ hw₂ hl₁ hl₂
  have hk := submodularOn_iff.1 hK (x := (d₁, w₁)) ⟨hd₁, hw₁⟩ (y := (d₂, w₂)) ⟨hd₂, hw₂⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at hk
  have hj := hN.supClosed hw₁ hw₂
  have hr₁ := priceMargin_mono (fun w hw => hν.1 (u₁, w) ⟨hu₁, hw⟩) (hm u₁ hu₁) hw₁ hj hl₁
    (le_sup_left (b := d₂)) (le_sup_left (b := w₂))
  have hr₂ := priceMargin_mono (fun w hw => hν.1 (u₂, w) ⟨hu₂, hw⟩) (hm u₂ hu₂) hw₂ hj hl₂
    (le_sup_right (a := d₁)) (le_sup_right (a := w₁))
  rcases le_total u₁ u₂ with h | h
  · refine priceMargin_arith (q := priceMargin ν u₁ (d₁ ⊔ d₂) (w₁ ⊔ w₂)) hp₁ hp₂ h4 h5 hk
      (hmeet _ (hU.infClosed hu₁ hu₂)) (hjoin _ (hU.supClosed hu₁ hu₂)) (hjoin _ hu₁)
      (.inr ⟨?_, hr₁⟩)
    rw [sup_eq_right.2 h]
    exact hr₂
  · refine priceMargin_arith (q := priceMargin ν u₂ (d₁ ⊔ d₂) (w₁ ⊔ w₂)) hp₁ hp₂ h4 h5 hk
      (hmeet _ (hU.infClosed hu₁ hu₂)) (hjoin _ (hU.supClosed hu₁ hu₂)) (hjoin _ hu₂)
      (.inl ⟨?_, hr₂⟩)
    rw [sup_eq_left.2 h]
    exact hr₁

/-! ### Two-stage optimization -/

/-- A pair is a joint maximizer exactly when its second part maximizes the optimal value and its
first part is optimal given the second. -/
theorem twoStage_mem_iff {υ α : Type*} {G : υ → α → ℝ} {U : Set υ} {X : Set α} {V : α → ℝ}
    (hV : ∀ x ∈ X, IsGreatest ((fun u => G u x) '' U) (V x)) {u : υ} {x : α} :
    (u, x) ∈ argmaxOn (fun q : υ × α => G q.1 q.2) (U ×ˢ X) ↔
      x ∈ argmaxOn V X ∧ u ∈ argmaxOn (fun u => G u x) U := by
  constructor
  · rintro ⟨⟨hu, hx⟩, h⟩
    simp only at hu hx h
    have h1 : G u x = V x := by
      obtain ⟨v, hv, he⟩ := (hV x hx).1
      exact le_antisymm ((hV x hx).2 ⟨u, hu, rfl⟩) (he ▸ h (v, x) ⟨hv, hx⟩)
    refine ⟨⟨hx, fun y hy => ?_⟩, hu, fun v hv => h (v, x) ⟨hv, hx⟩⟩
    obtain ⟨v, hv, he⟩ := (hV y hy).1
    rw [← he, ← h1]
    exact h (v, y) ⟨hv, hy⟩
  · rintro ⟨⟨hx, h1⟩, hu, h2⟩
    refine ⟨⟨hu, hx⟩, fun q hq => ?_⟩
    obtain ⟨v, hv, he⟩ := (hV x hx).1
    calc G q.1 q.2 ≤ V q.2 := (hV q.2 hq.2).2 ⟨q.1, hq.1, rfl⟩
      _ ≤ V x := h1 _ hq.2
      _ ≤ G u x := he ▸ h2 v hv

/-- **The two-stage argument** (Topkis, proof of Theorem 3.3.2(e), p. 110). The optimal second
parts and, for each second part, the optimal first parts are increasing; the sets of joint optima
are nonempty and compact. Then the sets of joint optima have greatest and least elements, and these
are increasing. The indices `1` and `2` are two parameters, in this order. -/
theorem twoStage_extremes {α : Type*} [Lattice α] [TopologicalSpace α] [OrderClosedTopology α]
    {G₁ G₂ : ℝ → α → ℝ} {U : Set ℝ} {X₁ X₂ : Set α} {V₁ V₂ : α → ℝ}
    (hV₁ : ∀ x ∈ X₁, IsGreatest ((fun u => G₁ u x) '' U) (V₁ x))
    (hV₂ : ∀ x ∈ X₂, IsGreatest ((fun u => G₂ u x) '' U) (V₂ x))
    (h11 : InducedLE (argmaxOn V₁ X₁) (argmaxOn V₁ X₁))
    (h12 : InducedLE (argmaxOn V₁ X₁) (argmaxOn V₂ X₂))
    (h22 : InducedLE (argmaxOn V₂ X₂) (argmaxOn V₂ X₂))
    (g11 : ∀ x ∈ X₁, ∀ y ∈ X₁, x ≤ y →
      InducedLE (argmaxOn (fun u => G₁ u x) U) (argmaxOn (fun u => G₁ u y) U))
    (g12 : ∀ x ∈ X₁, ∀ y ∈ X₂, x ≤ y →
      InducedLE (argmaxOn (fun u => G₁ u x) U) (argmaxOn (fun u => G₂ u y) U))
    (g22 : ∀ x ∈ X₂, ∀ y ∈ X₂, x ≤ y →
      InducedLE (argmaxOn (fun u => G₂ u x) U) (argmaxOn (fun u => G₂ u y) U))
    (hne₁ : (argmaxOn (fun q : ℝ × α => G₁ q.1 q.2) (U ×ˢ X₁)).Nonempty)
    (hne₂ : (argmaxOn (fun q : ℝ × α => G₂ q.1 q.2) (U ×ˢ X₂)).Nonempty)
    (hc₁ : IsCompact (argmaxOn (fun q : ℝ × α => G₁ q.1 q.2) (U ×ˢ X₁)))
    (hc₂ : IsCompact (argmaxOn (fun q : ℝ × α => G₂ q.1 q.2) (U ×ˢ X₂))) :
    (∃ a b, IsGreatest (argmaxOn (fun q : ℝ × α => G₁ q.1 q.2) (U ×ˢ X₁)) a ∧
      IsGreatest (argmaxOn (fun q : ℝ × α => G₂ q.1 q.2) (U ×ˢ X₂)) b ∧ a ≤ b) ∧
    ∃ a b, IsLeast (argmaxOn (fun q : ℝ × α => G₁ q.1 q.2) (U ×ˢ X₁)) a ∧
      IsLeast (argmaxOn (fun q : ℝ × α => G₂ q.1 q.2) (U ×ˢ X₂)) b ∧ a ≤ b := by
  have key : ∀ {G : ℝ → α → ℝ} {X : Set α} {V : α → ℝ},
      (∀ x ∈ X, IsGreatest ((fun u => G u x) '' U) (V x)) →
      (argmaxOn (fun q : ℝ × α => G q.1 q.2) (U ×ˢ X)).Nonempty →
      IsCompact (argmaxOn (fun q : ℝ × α => G q.1 q.2) (U ×ˢ X)) →
      (argmaxOn V X).Nonempty ∧ IsCompact (argmaxOn V X) ∧ ∀ x ∈ argmaxOn V X,
        (∃ u, IsGreatest (argmaxOn (fun u => G u x) U) u) ∧
          ∃ u, IsLeast (argmaxOn (fun u => G u x) U) u := by
    intro G X V hV hne hc
    have him : argmaxOn V X = Prod.snd '' argmaxOn (fun q : ℝ × α => G q.1 q.2) (U ×ˢ X) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, hu, he⟩ := (hV x hx.1).1
        exact ⟨(u, x), (twoStage_mem_iff hV).2 ⟨hx, hu, fun v hv => by
          simp only at he ⊢
          rw [he]
          exact (hV x hx.1).2 ⟨v, hv, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨u, y⟩, h, rfl⟩
        exact ((twoStage_mem_iff hV).1 h).1
    refine ⟨him ▸ hne.image _, him ▸ hc.image continuous_snd, fun x hx => ?_⟩
    have hs : argmaxOn (fun u => G u x) U = (fun u => (u, x)) ⁻¹'
        argmaxOn (fun q : ℝ × α => G q.1 q.2) (U ×ˢ X) := by
      ext u
      exact ⟨fun h => (twoStage_mem_iff hV).2 ⟨hx, h⟩, fun h => ((twoStage_mem_iff hV).1 h).2⟩
    have hs1 : IsClosed (argmaxOn (fun u => G u x) U) :=
      hs ▸ hc.isClosed.preimage (Continuous.prodMk_left x)
    have hs2 : IsCompact (argmaxOn (fun u => G u x) U) :=
      (hc.image continuous_fst).of_isClosed_subset hs1 fun u hu =>
        ⟨(u, x), (twoStage_mem_iff hV).2 ⟨hx, hu⟩, rfl⟩
    have hs3 : (argmaxOn (fun u => G u x) U).Nonempty := by
      obtain ⟨u, hu, he⟩ := (hV x hx.1).1
      exact ⟨u, hu, fun v hv => by
        simp only at he ⊢
        rw [he]
        exact (hV x hx.1).2 ⟨v, hv, rfl⟩⟩
    exact ⟨hs2.exists_isGreatest hs3, hs2.exists_isLeast hs3⟩
  obtain ⟨m1, m2, m3⟩ := key hV₁ hne₁ hc₁
  obtain ⟨n1, n2, n3⟩ := key hV₂ hne₂ hc₂
  obtain ⟨⟨x, y, hx, hy, hxy⟩, ⟨x', y', hx', hy', hxy'⟩⟩ :=
    firm_extremes_pair (inducedLE_self_iff.1 h11) (inducedLE_self_iff.1 h22) h12 m1 n1 m2 n2
  constructor
  · obtain ⟨u, hu⟩ := (m3 x hx.1).1
    obtain ⟨v, hv⟩ := (n3 y hy.1).1
    refine ⟨(u, x), (v, y), ⟨(twoStage_mem_iff hV₁).2 ⟨hx.1, hu.1⟩, ?_⟩,
      ⟨(twoStage_mem_iff hV₂).2 ⟨hy.1, hv.1⟩, ?_⟩,
      ⟨extremes_greatest_le (g12 x hx.1.1 y hy.1.1 hxy) hu hv, hxy⟩⟩
    · rintro ⟨w, z⟩ h
      obtain ⟨h1, h2⟩ := (twoStage_mem_iff hV₁).1 h
      have h3 := hx.2 h1
      exact ⟨le_sup_left.trans (hu.2 (g11 z h1.1 x hx.1.1 h3 h2 hu.1).2), h3⟩
    · rintro ⟨w, z⟩ h
      obtain ⟨h1, h2⟩ := (twoStage_mem_iff hV₂).1 h
      have h3 := hy.2 h1
      exact ⟨le_sup_left.trans (hv.2 (g22 z h1.1 y hy.1.1 h3 h2 hv.1).2), h3⟩
  · obtain ⟨u, hu⟩ := (m3 x' hx'.1).2
    obtain ⟨v, hv⟩ := (n3 y' hy'.1).2
    refine ⟨(u, x'), (v, y'), ⟨(twoStage_mem_iff hV₁).2 ⟨hx'.1, hu.1⟩, ?_⟩,
      ⟨(twoStage_mem_iff hV₂).2 ⟨hy'.1, hv.1⟩, ?_⟩,
      ⟨extremes_least_le (g12 x' hx'.1.1 y' hy'.1.1 hxy') hu hv, hxy'⟩⟩
    · rintro ⟨w, z⟩ h
      obtain ⟨h1, h2⟩ := (twoStage_mem_iff hV₁).1 h
      have h3 := hx'.2 h1
      exact ⟨(hu.2 (g11 x' hx'.1.1 z h1.1 h3 hu.1 h2).1).trans inf_le_right, h3⟩
    · rintro ⟨w, z⟩ h
      obtain ⟨h1, h2⟩ := (twoStage_mem_iff hV₂).1 h
      have h3 := hy'.2 h1
      exact ⟨(hv.2 (g22 y' hy'.1.1 z h1.1 h3 hv.1 h2).1).trans inf_le_right, h3⟩

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The firm that chooses its price, with a variable unit cost

Topkis, *Supermodularity and Complementarity*, Example 3.3.3 and Theorem 3.3.2, pp. 109-112. The
price `p` is a decision variable, the production cost is `c z`, and the unit cost `c` is a decision
variable or a variable parameter.

The statements use the variables `-p` and `-c`, as the book does: sets `-P` and `-C` are Mathlib's
pointwise negatives, and a function of `-p` is written as a function of `u` evaluated at `-u`.

* `PriceDecisionConditions`: the hypotheses, with the assumption of Example 3.3.3 that for each
  unit cost some price is above it.
* `theorem_3_3_2_a` to `theorem_3_3_2_e`. Part (e) is obtained from
  `theorem_3_3_2_e_increasing_sets`, which is stronger than the book's statement: the sets of joint
  optima `(-p, x)` themselves are increasing, so no compactness is needed for the monotonicity.
* `priceDecision_instance`: an example in which the hypotheses hold.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

variable {α τ : Type*} [Lattice α] [Lattice τ] (μ : ℝ → α → τ → ℝ) (k : ℝ → α → τ → ℝ)
  (P C : Set ℝ) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.2** (Topkis, p. 109), other than that `X` and `T` are
sublattices: for each unit cost some price is above it (Example 3.3.3), demand is increasing in
`(x, t)`, positive and log-supermodular in `(-p, x, t)`, and the other costs are submodular in
`(-c, x, t)`. -/
structure PriceDecisionConditions : Prop where
  exists_price : ∀ c ∈ C, ∃ p ∈ P, c < p
  demand_mono : ∀ p ∈ P, MonotoneOn (fun q : α × τ => μ p q.1 q.2) (X ×ˢ T)
  demand_log : LogSupermodularOn (fun q : ℝ × α × τ => μ (-q.1) q.2.1 q.2.2) ((-P) ×ˢ X ×ˢ T)
  other_sub : SubmodularOn (fun q : ℝ × α × τ => k (-q.1) q.2.1 q.2.2) ((-C) ×ˢ X ×ˢ T)

/-- The hypotheses of Theorem 3.3.2 pass to subsets of the decisions other than the price, and of
the parameters. -/
theorem PriceDecisionConditions.mono {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C C' : Set ℝ} {X X' : Set α} {T T' : Set τ} (h : PriceDecisionConditions μ k P C X T)
    (hC : C' ⊆ C) (hX : X' ⊆ X) (hT : T' ⊆ T) : PriceDecisionConditions μ k P C' X' T' where
  exists_price c hc := h.exists_price c (hC hc)
  demand_mono p hp := (h.demand_mono p hp).mono (Set.prod_mono hX hT)
  demand_log := ⟨fun q hq => h.demand_log.1 q ⟨hq.1, hX hq.2.1, hT hq.2.2⟩,
    h.demand_log.2.mono (Set.prod_mono_right (Set.prod_mono hX hT))⟩
  other_sub := h.other_sub.mono (Set.prod_mono (Set.neg_subset_neg.2 hC) (Set.prod_mono hX hT))

/-- Profit (3.3.4) in the variables `u = -p` and `d = -c`. -/
theorem priceDecision_profit_eq {α τ : Type*} (μ k : ℝ → α → τ → ℝ) (u d : ℝ) (x : α) (t : τ) :
    profitVariableCost μ k (-u) (-d) x t =
      priceMargin (fun u (w : α × τ) => μ (-u) w.1 w.2) u d (x, t) - k (-d) x t := by
  simp only [profitVariableCost, priceMargin]
  ring

/-- The maximal profit over the price, in the variables of `priceMargin`. -/
theorem priceDecision_isGreatest {α τ : Type*} {μ k : ℝ → α → τ → ℝ} {P : Set ℝ} {d m : ℝ} {x : α}
    {t : τ} (h : IsGreatest ((fun p => profitVariableCost μ k p (-d) x t) '' P) m) :
    IsGreatest ((fun u => priceMargin (fun u (w : α × τ) => μ (-u) w.1 w.2) u d (x, t)) '' (-P))
      (m + k (-d) x t) := by
  obtain ⟨⟨p, hp, he⟩, h2⟩ := h
  refine ⟨⟨-p, by simpa using hp, ?_⟩, ?_⟩
  · have := priceDecision_profit_eq μ k (-p) d x t
    rw [neg_neg] at this
    simp only at he ⊢
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    have h3 := h2 ⟨-u, hu, rfl⟩
    simp only at h3 ⊢
    rw [priceDecision_profit_eq] at h3
    linarith

/-- **Theorem 3.3.2(a)** (Topkis, p. 109): the maximal profit over the price is supermodular in
`(-c, x, t)`. -/
theorem theorem_3_3_2_a {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PriceDecisionConditions μ k P C X T) {V : ℝ → α → τ → ℝ}
    (hV : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      IsGreatest ((fun p => profitVariableCost μ k p c x t) '' P) (V c x t)) :
    SupermodularOn (fun q : ℝ × α × τ => V (-q.1) q.2.1 q.2.2) ((-C) ×ˢ X ×ˢ T) := by
  have h1 := (priceMargin_max_supermodular (U := -P) (D := -C) (hX.prod hT) h.demand_log
    (fun u hu => h.demand_mono (-u) hu)
    (fun d hd => by
      obtain ⟨p, hp, hc⟩ := h.exists_price (-d) hd
      exact ⟨-p, by simpa using hp, by linarith⟩)
    (W := fun d w => V (-d) w.1 w.2 + k (-d) w.1 w.2)
    fun d hd w hw => priceDecision_isGreatest (hV (-d) hd _ hw.1 _ hw.2)).2.2
  intro q hq r hr
  have h2 := h1.sub h.other_sub hq hr
  simpa using h2

/-- **Theorem 3.3.2(b)** (Topkis, p. 109): the set of optimal values of `-p` is increasing in
`(-c, x, t, -P)`. For the two sets of prices the assumption of Example 3.3.3 is needed, that some
price is above the unit cost; `claim_3_3_price_above_cost_needed` shows this. -/
theorem theorem_3_3_2_b {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE (-P₁) (-P₂)) {c₁ c₂ : ℝ} {x₁ x₂ : α} {t₁ t₂ : τ}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hc : -c₁ ≤ -c₂) (hx : x₁ ≤ x₂)
    (ht : t₁ ≤ t₂) (hm₁ : ∃ p ∈ P₁, c₁ < p) (hm₂ : ∃ p ∈ P₂, c₂ < p) :
    InducedLE (argmaxOn (fun u => profitVariableCost μ k (-u) c₁ x₁ t₁) (-P₁))
      (argmaxOn (fun u => profitVariableCost μ k (-u) c₂ x₂ t₂) (-P₂)) := by
  have h1 := h.pair ht₁ ht₂ ht
  have h2 := priceMargin_argmax_inducedLE (ν := fun u (w : α × τ) => μ (-u) w.1 w.2)
    (hX.prod (firm_pair_isSublattice ht)) h1.demand_log
    (Set.neg_subset_neg.2 hP₁) (Set.neg_subset_neg.2 hP₂) hP (w₁ := (x₁, t₁)) (w₂ := (x₂, t₂))
    ⟨hx₁, .inl rfl⟩ ⟨hx₂, .inr rfl⟩ hc ⟨hx, ht⟩
    (by obtain ⟨p, hp, hcp⟩ := hm₁; exact ⟨-p, by simpa using hp, by linarith⟩)
    (by obtain ⟨p, hp, hcp⟩ := hm₂; exact ⟨-p, by simpa using hp, by linarith⟩)
  have h3 : ∀ (S : Set ℝ) (c : ℝ) (x : α) (t : τ),
      argmaxOn (fun u => profitVariableCost μ k (-u) c x t) S =
        argmaxOn (fun u => priceMargin (fun u (w : α × τ) => μ (-u) w.1 w.2) u (-c) (x, t)) S := by
    intro S c x t
    ext u
    have h4 := fun v => priceDecision_profit_eq μ k v (-c) x t
    simp only [neg_neg] at h4
    simp only [mem_argmaxOn, h4, sub_le_sub_iff_right]
  rw [h3, h3]
  exact h2

/-- **Theorem 3.3.2(c), first statement** (Topkis, p. 109): the maximal profit over `(p, x)` is
supermodular in `(-c, t)`. -/
theorem theorem_3_3_2_c {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PriceDecisionConditions μ k P C X T)
    (hatt : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      (argmaxOn (fun p => profitVariableCost μ k p c x t) P).Nonempty) {V : ℝ → τ → ℝ}
    (hV : ∀ c ∈ C, ∀ t ∈ T,
      IsGreatest ((fun q : ℝ × α => profitVariableCost μ k q.1 c q.2 t) '' (P ×ˢ X)) (V c t)) :
    SupermodularOn (fun q : ℝ × τ => V (-q.1) q.2) ((-C) ×ˢ T) := by
  classical
  choose! p hp hopt using hatt
  have h1 := theorem_3_3_2_a hX hT h (V := fun c x t => profitVariableCost μ k (p c x t) c x t)
    fun c hc x hx t ht => ⟨⟨_, hp c hc x hx t ht, rfl⟩, by
      rintro _ ⟨r, hr, rfl⟩; exact hopt c hc x hx t ht r hr⟩
  refine firm_statics_max (X := X) (F := fun x (s : ℝ × τ) =>
    profitVariableCost μ k (p (-s.1) x s.2) (-s.1) x s.2) (fun q hq r hr => ?_) hX
    ((LinearOrder.isSublattice _).prod hT) fun s hs => ?_
  · exact h1 (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩ (y := (r.2.1, r.1, r.2.2))
      ⟨hr.2.1, hr.1, hr.2.2⟩
  · obtain ⟨⟨⟨r, x⟩, ⟨hr, hx⟩, he⟩, h3⟩ := hV (-s.1) hs.1 s.2 hs.2
    simp only at hr hx he
    refine ⟨⟨x, hx, le_antisymm (h3 ⟨(_, x), ⟨hp _ hs.1 x hx _ hs.2, hx⟩, rfl⟩) ?_⟩, ?_⟩
    · rw [← he]
      exact hopt _ hs.1 x hx _ hs.2 r hr
    · rintro _ ⟨y, hy, rfl⟩
      exact h3 ⟨(_, y), ⟨hp _ hs.1 y hy _ hs.2, hy⟩, rfl⟩

/-- **Theorem 3.3.2(c), second statement** (Topkis, p. 109): the maximal profit over `(p, c, x)` is
supermodular in `t`. -/
theorem theorem_3_3_2_c_cost {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PriceDecisionConditions μ k P C X T)
    (hatt : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      (argmaxOn (fun p => profitVariableCost μ k p c x t) P).Nonempty) {V : τ → ℝ}
    (hV : ∀ t ∈ T, IsGreatest ((fun q : ℝ × ℝ × α => profitVariableCost μ k q.1 q.2.1 q.2.2 t) ''
      (P ×ˢ C ×ˢ X)) (V t)) : SupermodularOn V T := by
  classical
  choose! p hp hopt using hatt
  have h1 := theorem_3_3_2_a hX hT h (V := fun c x t => profitVariableCost μ k (p c x t) c x t)
    fun c hc x hx t ht => ⟨⟨_, hp c hc x hx t ht, rfl⟩, by
      rintro _ ⟨r, hr, rfl⟩; exact hopt c hc x hx t ht r hr⟩
  refine firm_statics_max (X := (-C) ×ˢ X) (F := fun (y : ℝ × α) t =>
    profitVariableCost μ k (p (-y.1) y.2 t) (-y.1) y.2 t) (fun q hq r hr => ?_)
    ((LinearOrder.isSublattice _).prod hX) hT fun t ht => ?_
  · exact h1 (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩ (y := (r.1.1, r.1.2, r.2))
      ⟨hr.1.1, hr.1.2, hr.2⟩
  · obtain ⟨⟨⟨r, c, x⟩, ⟨hr, hc, hx⟩, he⟩, h3⟩ := hV t ht
    simp only at hr hc hx he
    refine ⟨⟨(-c, x), ⟨by simpa using hc, hx⟩, le_antisymm ?_ ?_⟩, ?_⟩
    · simp only [neg_neg]
      exact h3 ⟨(_, c, x), ⟨hp _ hc x hx _ ht, hc, hx⟩, rfl⟩
    · simp only [neg_neg]
      rw [← he]
      exact hopt _ hc x hx _ ht r hr
    · rintro _ ⟨⟨d, y⟩, ⟨hd, hy⟩, rfl⟩
      exact h3 ⟨(_, -d, y), ⟨hp _ hd y hy _ ht, hd, hy⟩, rfl⟩

/-- **Theorem 3.3.2(d), first statement** (Topkis, p. 110): the set of maximizers over `x` of the
profit that is already optimized over the price is increasing in `(-c, t, X)`. -/
theorem theorem_3_3_2_d {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {V : ℝ → α → τ → ℝ}
    (hV : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      IsGreatest ((fun p => profitVariableCost μ k p c x t) '' P) (V c x t))
    {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {c₁ c₂ : ℝ} {t₁ t₂ : τ}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hc : -c₁ ≤ -c₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => V c₁ x t₁) X₁) (argmaxOn (fun x => V c₂ x t₂) X₂) := by
  have h1 := theorem_3_3_2_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)
    fun c hc x hx t ht => hV c hc x hx t (by rcases ht with rfl | rfl <;> assumption)
  have h2 := firm_statics_argmax (X := X) (T := (-C) ×ˢ {t₁, t₂})
    (F := fun x (s : ℝ × τ) => V (-s.1) x s.2)
    (fun q hq r hr => h1 (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩
      (y := (r.2.1, r.1, r.2.2)) ⟨hr.2.1, hr.1, hr.2.2⟩) h₁ h₂ h12
    (t₁ := (-c₁, t₁)) (t₂ := (-c₂, t₂)) ⟨by simpa using hc₁, .inl rfl⟩
    ⟨by simpa using hc₂, .inr rfl⟩ ⟨hc, ht⟩
  simpa using h2

/-- **Theorem 3.3.2(d), second statement** (Topkis, p. 110): the set of maximizers over `(-c, x)` of
the profit that is already optimized over the price is increasing in `(t, -C, X)`. -/
theorem theorem_3_3_2_d_cost {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {V : ℝ → α → τ → ℝ}
    (hV : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      IsGreatest ((fun p => profitVariableCost μ k p c x t) '' P) (V c x t))
    {C₁ C₂ : Set ℝ} (hC₁ : C₁ ⊆ C) (hC₂ : C₂ ⊆ C) (hC : InducedLE (-C₁) (-C₂)) {X₁ X₂ : Set α}
    (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun y : ℝ × α => V (-y.1) y.2 t₁) ((-C₁) ×ˢ X₁))
      (argmaxOn (fun y : ℝ × α => V (-y.1) y.2 t₂) ((-C₂) ×ˢ X₂)) := by
  have h1 := theorem_3_3_2_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)
    fun c hc x hx t ht => hV c hc x hx t (by rcases ht with rfl | rfl <;> assumption)
  refine firm_statics_argmax (X := (-C) ×ˢ X) (T := {t₁, t₂})
    (F := fun (y : ℝ × α) t => V (-y.1) y.2 t)
    (fun q hq r hr => h1 (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩
      (y := (r.1.1, r.1.2, r.2)) ⟨hr.1.1, hr.1.2, hr.2⟩)
    (Set.prod_mono (Set.neg_subset_neg.2 hC₁) h₁) (Set.prod_mono (Set.neg_subset_neg.2 hC₂) h₂)
    ?_ (.inl rfl) (.inr rfl) ht
  exact fun a ha b hb => ⟨⟨(hC ha.1 hb.1).1, (h12 ha.2 hb.2).1⟩, ⟨(hC ha.1 hb.1).2,
    (h12 ha.2 hb.2).2⟩⟩

/-- The common part of the two statements of Theorem 3.3.2(e): the meet and the join of two joint
optima `(-p, -c, x)`, for the parameters `t₁ ≤ t₂`. The sets `S₁` and `S₂` contain the feasible
pairs `(-c, x)`. -/
theorem priceDecision_joint {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {S₁ S₂ : Set (ℝ × α)}
    (hS₁ : S₁ ⊆ (-C) ×ˢ X) (hS₂ : S₂ ⊆ (-C) ×ˢ X) (hS : InducedLE S₁ S₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T)
    (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun q : ℝ × ℝ × α => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₁)
        ((-P) ×ˢ S₁))
      (argmaxOn (fun q : ℝ × ℝ × α => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₂)
        ((-P) ×ˢ S₂)) := by
  have h1 := h.pair ht₁ ht₂ ht
  rintro ⟨u₁, d₁, x₁⟩ ⟨⟨hu₁, hs₁⟩, ho₁⟩ ⟨u₂, d₂, x₂⟩ ⟨⟨hu₂, hs₂⟩, ho₂⟩
  simp only [priceDecision_profit_eq] at hu₁ hs₁ ho₁ hu₂ hs₂ ho₂
  obtain ⟨hm, hj⟩ := hS hs₁ hs₂
  have hU : IsSublattice (-P) := LinearOrder.isSublattice (-P)
  have h2 := priceMargin_joint (U := -P) (D := -C) (hX.prod (firm_pair_isSublattice ht))
    h1.demand_log (fun u hu => h1.demand_mono (-u) hu)
    (fun d hd => by
      obtain ⟨p, hp, hc⟩ := h1.exists_price (-d) hd
      exact ⟨-p, by simpa using hp, by linarith⟩)
    (K := fun d w => k (-d) w.1 w.2) h1.other_sub (w₁ := (x₁, t₁)) (w₂ := (x₂, t₂)) hu₁ hu₂
    (hS₁ hs₁).1 (hS₂ hs₂).1 ⟨(hS₁ hs₁).2, .inl rfl⟩ ⟨(hS₂ hs₂).2, .inr rfl⟩
    (fun u hu => by
      have := ho₁ (u, d₁, x₁) ⟨hu, hs₁⟩
      simp only at this
      linarith)
    (fun u hu => by
      have := ho₂ (u, d₂, x₂) ⟨hu, hs₂⟩
      simp only at this
      linarith)
    (fun u hu => by
      have := ho₁ (u, d₁ ⊓ d₂, x₁ ⊓ x₂) ⟨hu, hm⟩
      simpa only [Prod.mk_inf_mk, inf_eq_left.2 ht] using this)
    (fun u hu => by
      have := ho₂ (u, d₁ ⊔ d₂, x₁ ⊔ x₂) ⟨hu, hj⟩
      simpa only [Prod.mk_sup_mk, sup_eq_right.2 ht] using this)
  simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.2 ht, sup_eq_right.2 ht] at h2
  refine ⟨⟨⟨hU.infClosed hu₁ hu₂, hm⟩, fun q hq => ?_⟩,
    ⟨⟨hU.supClosed hu₁ hu₂, hj⟩, fun q hq => ?_⟩⟩
  · simp only [priceDecision_profit_eq, Prod.mk_inf_mk]
    rw [h2.1]
    exact ho₁ q hq
  · simp only [priceDecision_profit_eq, Prod.mk_sup_mk]
    rw [h2.2]
    exact ho₂ q hq

/-- **A stronger form of Theorem 3.3.2(e), first statement.** The set of joint optima `(-p, x)` is
increasing in `(-c, t, X)` in the induced set order. The book (p. 112) only states that the greatest
and least elements increase. -/
theorem theorem_3_3_2_e_increasing_sets {α τ : Type*} [Lattice α] [Lattice τ]
    {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {c₁ c₂ : ℝ} {t₁ t₂ : τ} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hc : -c₁ ≤ -c₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun q : ℝ × α => profitVariableCost μ k (-q.1) c₁ q.2 t₁) ((-P) ×ˢ X₁))
      (argmaxOn (fun q : ℝ × α => profitVariableCost μ k (-q.1) c₂ q.2 t₂) ((-P) ×ˢ X₂)) := by
  have h3 := priceDecision_joint hX h (S₁ := {-c₁} ×ˢ X₁) (S₂ := {-c₂} ×ˢ X₂)
    (Set.prod_mono (by simpa using hc₁) h₁) (Set.prod_mono (by simpa using hc₂) h₂) (by
      rintro ⟨a, x⟩ ⟨rfl, hx⟩ ⟨b, y⟩ ⟨rfl, hy⟩
      exact ⟨⟨inf_eq_left.2 hc, (h12 hx hy).1⟩, ⟨sup_eq_right.2 hc, (h12 hx hy).2⟩⟩) ht₁ ht₂ ht
  have key : ∀ (c : ℝ) (t : τ) (S : Set α) (u : ℝ) (x : α),
      (u, x) ∈ argmaxOn (fun q : ℝ × α => profitVariableCost μ k (-q.1) c q.2 t) ((-P) ×ˢ S) ↔
        (u, -c, x) ∈ argmaxOn (fun q : ℝ × ℝ × α =>
          profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t) ((-P) ×ˢ {-c} ×ˢ S) := by
    intro c t S u x
    constructor
    · rintro ⟨⟨hu, hx⟩, ho⟩
      refine ⟨⟨hu, rfl, hx⟩, ?_⟩
      rintro ⟨v, d, y⟩ ⟨hv, rfl, hy⟩
      simpa using ho (v, y) ⟨hv, hy⟩
    · rintro ⟨⟨hu, -, hx⟩, ho⟩
      refine ⟨⟨hu, hx⟩, ?_⟩
      rintro ⟨v, y⟩ ⟨hv, hy⟩
      simpa using ho (v, -c, y) ⟨hv, rfl, hy⟩
  rintro ⟨u, x⟩ hu ⟨v, y⟩ hv
  have h4 := h3 ((key _ _ _ _ _).1 hu) ((key _ _ _ _ _).1 hv)
  simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.2 hc, sup_eq_right.2 hc] at h4
  exact ⟨(key _ _ _ _ _).2 h4.1, (key _ _ _ _ _).2 h4.2⟩

/-- **A stronger form of Theorem 3.3.2(e), second statement.** The set of joint optima `(-p, -c, x)`
is increasing in `(t, -C, X)` in the induced set order. -/
theorem theorem_3_3_2_e_cost_increasing_sets {α τ : Type*} [Lattice α] [Lattice τ]
    {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {C₁ C₂ : Set ℝ} (hC₁ : C₁ ⊆ C)
    (hC₂ : C₂ ⊆ C) (hC : InducedLE (-C₁) (-C₂)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun q : ℝ × ℝ × α => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₁)
        ((-P) ×ˢ (-C₁) ×ˢ X₁))
      (argmaxOn (fun q : ℝ × ℝ × α => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₂)
        ((-P) ×ˢ (-C₂) ×ˢ X₂)) :=
  priceDecision_joint hX h (Set.prod_mono (Set.neg_subset_neg.2 hC₁) h₁)
    (Set.prod_mono (Set.neg_subset_neg.2 hC₂) h₂)
    (fun _ ha _ hb => ⟨⟨(hC ha.1 hb.1).1, (h12 ha.2 hb.2).1⟩, ⟨(hC ha.1 hb.1).2,
      (h12 ha.2 hb.2).2⟩⟩) ht₁ ht₂ ht

/-- **Theorem 3.3.2(e), first statement** (Topkis, p. 110): if the sets of joint optima `(-p, x)`
are nonempty and compact, as assumed on p. 106, they have greatest and least elements, and these are
increasing in `(-c, t, X)`. -/
theorem theorem_3_3_2_e {α τ : Type*} [Lattice α] [TopologicalSpace α] [OrderClosedTopology α]
    [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) (hX₁ : IsSublattice X₁) (hX₂ : IsSublattice X₂)
    {c₁ c₂ : ℝ} {t₁ t₂ : τ} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (hc : -c₁ ≤ -c₂) (ht : t₁ ≤ t₂) {A₁ A₂ : Set (ℝ × α)}
    (hA₁ : A₁ = argmaxOn (fun q => profitVariableCost μ k (-q.1) c₁ q.2 t₁) ((-P) ×ˢ X₁))
    (hA₂ : A₂ = argmaxOn (fun q => profitVariableCost μ k (-q.1) c₂ q.2 t₂) ((-P) ×ˢ X₂))
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hK₁ : IsCompact A₁) (hK₂ : IsCompact A₂) :
    (∃ a b, IsGreatest A₁ a ∧ IsGreatest A₂ b ∧ a ≤ b) ∧
      ∃ a b, IsLeast A₁ a ∧ IsLeast A₂ b ∧ a ≤ b := by
  subst hA₁ hA₂
  exact firm_extremes_pair
    (inducedLE_self_iff.1 (theorem_3_3_2_e_increasing_sets hX h h₁ h₁ (inducedLE_self_iff.2 hX₁)
      hc₁ hc₁ ht₁ ht₁ le_rfl le_rfl))
    (inducedLE_self_iff.1 (theorem_3_3_2_e_increasing_sets hX h h₂ h₂ (inducedLE_self_iff.2 hX₂)
      hc₂ hc₂ ht₂ ht₂ le_rfl le_rfl))
    (theorem_3_3_2_e_increasing_sets hX h h₁ h₂ h12 hc₁ hc₂ ht₁ ht₂ hc ht) hne₁ hne₂ hK₁ hK₂

/-- **Theorem 3.3.2(e), second statement** (Topkis, p. 110): if the sets of joint optima
`(-p, -c, x)` are nonempty and compact, they have greatest and least elements, and these are
increasing in `(t, -C, X)`. -/
theorem theorem_3_3_2_e_cost {α τ : Type*} [Lattice α] [TopologicalSpace α] [OrderClosedTopology α]
    [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {C₁ C₂ : Set ℝ} (hC₁ : C₁ ⊆ C)
    (hC₂ : C₂ ⊆ C) (hC : InducedLE (-C₁) (-C₂)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) (hX₁ : IsSublattice X₁) (hX₂ : IsSublattice X₂) {t₁ t₂ : τ}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) {A₁ A₂ : Set (ℝ × ℝ × α)}
    (hA₁ : A₁ = argmaxOn (fun q => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₁)
      ((-P) ×ˢ (-C₁) ×ˢ X₁))
    (hA₂ : A₂ = argmaxOn (fun q => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₂)
      ((-P) ×ˢ (-C₂) ×ˢ X₂))
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hK₁ : IsCompact A₁) (hK₂ : IsCompact A₂) :
    (∃ a b, IsGreatest A₁ a ∧ IsGreatest A₂ b ∧ a ≤ b) ∧
      ∃ a b, IsLeast A₁ a ∧ IsLeast A₂ b ∧ a ≤ b := by
  subst hA₁ hA₂
  exact firm_extremes_pair
    (inducedLE_self_iff.1 (theorem_3_3_2_e_cost_increasing_sets hX h hC₁ hC₁
      (inducedLE_self_iff.2 (LinearOrder.isSublattice _)) h₁ h₁ (inducedLE_self_iff.2 hX₁) ht₁ ht₁
      le_rfl))
    (inducedLE_self_iff.1 (theorem_3_3_2_e_cost_increasing_sets hX h hC₂ hC₂
      (inducedLE_self_iff.2 (LinearOrder.isSublattice _)) h₂ h₂ (inducedLE_self_iff.2 hX₂) ht₂ ht₂
      le_rfl))
    (theorem_3_3_2_e_cost_increasing_sets hX h hC₁ hC₂ hC h₁ h₂ h12 ht₁ ht₂ ht) hne₁ hne₂ hK₁ hK₂

/-- **The hypotheses of Theorem 3.3.2 are stronger than those of Theorem 3.3.1** (Topkis, p. 110),
apart from the price and the unit cost being variables: at a constant price `p` above all unit
costs, the model with the decision `(-c, x)` satisfies the hypotheses of Theorem 3.3.1. In
particular demand is supermodular in `(x, t)`. -/
theorem claim_3_3_stronger_conditions {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PriceDecisionConditions μ k P C X T) {p : ℝ} (hp : p ∈ P) (hpC : ∀ c ∈ C, c ≤ p) :
    ConstantPriceConditions p (fun (y : ℝ × α) t => μ p y.2 t) (fun z y _ => -y.1 * z)
      (fun y t => k (-y.1) y.2 t) (Set.Ici 0) ((-C) ×ˢ X) T := by
  have hpos : ∀ q ∈ X ×ˢ T, 0 < μ p q.1 q.2 := fun q hq => by
    have := h.demand_log.1 (-p, q) ⟨by simpa using hp, hq⟩
    simpa using this
  have hlog : LogSupermodularOn (fun q : α × τ => μ p q.1 q.2) (X ×ˢ T) := by
    refine ⟨hpos, fun q hq r hr => ?_⟩
    have := h.demand_log.2 (x := (-p, q)) ⟨by simpa using hp, hq⟩ (y := (-p, r))
      ⟨by simpa using hp, hr⟩
    simpa using this
  have hsup := lemma_2_6_6_a (hX.prod hT) (.inl (h.demand_mono p hp)) hlog
  have hCs : IsSublattice (-C) := LinearOrder.isSublattice _
  obtain ⟨h1, h2, h3⟩ := (claim_3_3_linear_cost_constant_price (p := p)
    (c := fun (y : ℝ × α) (_ : τ) => -y.1) (hCs.prod hX) hT).2 ⟨fun y hy _ _ => hpC _ hy.1,
      fun q _ r _ hqr => neg_le_neg hqr.1.1, submodularOn_iff.2 fun q _ r _ => by
        simp only [Prod.fst_sup, Prod.fst_inf]
        linarith [max_add_min q.1.1 r.1.1]⟩
  exact
    { convex_levels := convex_Ici 0
      demand_mem := fun y hy t ht => (hpos (y.2, t) ⟨hy.2, ht⟩).le
      demand_mono := fun q hq r hr hqr => h.demand_mono p hp (a := (q.1.2, q.2)) ⟨hq.1.2, hq.2⟩
        (b := (r.1.2, r.2)) ⟨hr.1.2, hr.2⟩ ⟨hqr.1.2, hqr.2⟩
      demand_super := fun q hq r hr => hsup (x := (q.1.2, q.2)) ⟨hq.1.2, hq.2⟩
        (y := (r.1.2, r.2)) ⟨hr.1.2, hr.2⟩
      margin_mono := h1
      cost_concave := h2
      cost_sub := h3
      other_sub := fun q hq r hr => h.other_sub (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩
        (y := (r.1.1, r.1.2, r.2)) ⟨hr.1.1, hr.1.2, hr.2⟩ }

/-- **An instance of Theorem 3.3.2**: prices in `[2, 4]`, unit costs in `[0, 1]`, demand
`(5 - p) x t` for `x` and `t` in `[1, 2]`, and other costs `x² + (1 - c) - x t`. All variables
matter for profit, and all sets are compact. -/
theorem priceDecision_instance :
    PriceDecisionConditions (fun p (x t : ℝ) => (5 - p) * (x * t))
      (fun c x t => x ^ 2 + (1 - c) - x * t) (Set.Icc 2 4) (Set.Icc 0 1) (Set.Icc 1 2)
      (Set.Icc 1 2) where
  exists_price c hc := ⟨2, by norm_num, by linarith [hc.2]⟩
  demand_mono p hp := by
    rintro ⟨x, s⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ⟨y, t⟩ ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ ⟨h9, h10⟩
    simp only at *
    exact mul_le_mul_of_nonneg_left (mul_le_mul h9 h10 (by linarith) (by linarith))
      (by linarith [hp.2])
  demand_log := by
    have hs : IsSublattice ((-Set.Icc (2 : ℝ) 4) ×ˢ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2) :=
      (LinearOrder.isSublattice _).prod
        ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _))
    refine (claim_2_6_logSupermodular_iff hs).2 ⟨?_, ?_⟩
    · rintro ⟨u, x, t⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
      simp only at *
      exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    · rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
      apply le_of_eq
      rcases le_total u v with h | h <;> rcases le_total x y with h' | h' <;>
        rcases le_total s t with h'' | h'' <;>
        simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
          sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
          sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
        ring
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨d, x, s⟩ - ⟨e, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h0 := max_add_min d e
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# What is special about Theorem 3.3.2

Topkis, *Supermodularity and Complementarity*, pp. 111-113: the examples and remarks on the model
with a variable unit cost and the price as a decision variable.

The example of p. 112 has prices in `[0, 99]`, decisions `x` in `[1/2, 50]`, demand `(100 - p) x`,
unit cost `0` and other costs `x²`, so that profit is `p (100 - p) x - x²`. The book gives the
optimal `x` at the price `p` as `p (100 - p) / 2`, which leaves `[1/2, 50]` for most prices (it is
`1250` at `p = 50`). The optimum is this number moved to the nearest point of `[1/2, 50]`
(`claim_3_3_price_parameter_optimum`), and the book's conclusion holds for it.

* `claim_3_3_price_parameter`: with the price as a parameter, the optimal `x` is neither increasing
  nor decreasing.
* `claim_3_3_no_transformation`: no strictly increasing transformation of profit is supermodular,
  whether the price enters as `p` or as `-p`.
* `claim_3_3_not_monotone_in_prices`: part (e) does not extend to the set of prices.
* `claim_3_3_price_above_cost_needed`: part (b) needs a price above the unit cost.
* `claim_3_3_giffen`: the hypotheses allow a demand that increases with the price.
* `claim_3_3_supermodular_not_enough`: a supermodular demand does not suffice.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

/-! ### Lemmas for the examples -/

/-- Positive demand on two chains is log-supermodular if the cross products are ordered. -/
theorem demand_log_of_cross {τ : Type*} [Lattice τ] {ν : ℝ → τ → ℝ} {U : Set ℝ} {T : Set τ}
    (hT : IsChain (· ≤ ·) T) (hpos : ∀ u ∈ U, ∀ t ∈ T, 0 < ν u t)
    (h : ∀ u ∈ U, ∀ v ∈ U, ∀ s ∈ T, ∀ t ∈ T, u ≤ v → s ≤ t → ν u t * ν v s ≤ ν v t * ν u s) :
    LogSupermodularOn (fun q : ℝ × τ => ν q.1 q.2) (U ×ˢ T) := by
  have hTs : IsSublattice T := by
    constructor
    · intro s hs t ht
      rcases hT.total hs ht with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · intro s hs t ht
      rcases hT.total hs ht with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
  refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice U).prod hTs)).2
    ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
  rintro ⟨u, s⟩ ⟨hu, hs⟩ ⟨v, t⟩ ⟨hv, ht⟩
  simp only at hu hs hv ht
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total u v with h1 | h1 <;> rcases hT.total hs ht with h2 | h2 <;>
    simp only [sup_eq_right.2 h1, inf_eq_left.2 h1, sup_eq_left.2 h1, inf_eq_right.2 h1,
      sup_eq_right.2 h2, inf_eq_left.2 h2, sup_eq_left.2 h2, inf_eq_right.2 h2]
  · exact (mul_comm _ _).le
  · exact h u hu v hv t ht s hs h1 h2
  · rw [mul_comm]
    exact h v hv u hu s hs t ht h1 h2
  · exact le_rfl

/-- The maximizer of the parabola `2 m y - y²` over `[a, b]` is the point of `[a, b]` nearest to
`m`. -/
theorem demand_parabola_argmax {a b m : ℝ} (hab : a ≤ b) :
    argmaxOn (fun y : ℝ => 2 * m * y - y ^ 2) (Set.Icc a b) = {max a (min b m)} := by
  set s := max a (min b m) with hs
  have hsm : s ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have key : ∀ y ∈ Set.Icc a b, 0 ≤ (s - y) * (m - s) := by
    rintro y ⟨h1, h2⟩
    rcases le_total b m with h3 | h3
    · have h4 : s = b := by rw [hs, min_eq_left h3, max_eq_right hab]
      rw [h4]
      exact mul_nonneg (by linarith) (by linarith)
    · rcases le_total a m with h5 | h5
      · have h4 : s = m := by rw [hs, min_eq_right h3, max_eq_right h5]
        rw [h4, sub_self, mul_zero]
      · have h4 : s = a := by rw [hs, min_eq_right h3, max_eq_left h5]
        rw [h4]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  ext y
  simp only [mem_argmaxOn, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 s hsm
    have h4 := key y h1
    have h5 : (s - y) ^ 2 ≤ 0 := by nlinarith
    have h6 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg _))
    linarith
  · rintro rfl
    exact ⟨hsm, fun z hz => by nlinarith [key z hz, sq_nonneg (s - z)]⟩

/-! ### The example of p. 112 -/

/-- The demand `(100 - p) x` of the example of Topkis, p. 112. It does not depend on `t`. -/
def anomalyDemand (p x _t : ℝ) : ℝ := (100 - p) * x

/-- The other costs `x²` of the example of Topkis, p. 112. -/
def anomalyCost (_c x _t : ℝ) : ℝ := x ^ 2

/-- Profit in the example of Topkis, p. 112. -/
theorem anomaly_profit (p x t : ℝ) :
    profitVariableCost anomalyDemand anomalyCost p 0 x t = p * (100 - p) * x - x ^ 2 := by
  simp only [profitVariableCost, anomalyDemand, anomalyCost]
  ring

/-- **The example of p. 112 satisfies the hypotheses of Theorem 3.3.2**, for each set `P` of prices
in `[0, 99]` that contains a positive price. -/
theorem claim_3_3_anomaly_conditions {P : Set ℝ} (hP : P ⊆ Set.Icc 0 99) (h0 : ∃ p ∈ P, 0 < p) :
    PriceDecisionConditions anomalyDemand anomalyCost P {0} (Set.Icc (1 / 2) 50) Set.univ where
  exists_price c hc := by
    rw [Set.mem_singleton_iff.1 hc]
    exact h0
  demand_mono p hp q _ r _ hqr :=
    mul_le_mul_of_nonneg_left hqr.1 (by linarith [(hP hp).2])
  demand_log := by
    refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice _).prod
      ((LinearOrder.isSublattice _).prod isSublattice_univ))).2 ⟨?_, ?_⟩
    · rintro ⟨u, x, t⟩ ⟨h1, h2, -⟩
      have h3 := (hP h1).2
      have h4 := h2.1
      simp only at h3 h4
      exact mul_pos (by linarith) (by linarith)
    · rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, anomalyDemand]
      apply le_of_eq
      rcases le_total u v with h | h <;> rcases le_total x y with h' | h' <;>
        simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
          sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
        ring
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, anomalyCost]
    rcases le_total x y with h' | h' <;>
      simp only [sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      linarith

/-- **The optimal `x` at a given price** in the example of p. 112: the point of `[1/2, 50]` nearest
to `p (100 - p) / 2`. In particular it is `p (100 - p) / 2` when this number is feasible. -/
theorem claim_3_3_price_parameter_optimum (p t : ℝ) :
    argmaxOn (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t)
      (Set.Icc (1 / 2) 50) = {max (1 / 2) (min 50 (p * (100 - p) / 2))} := by
  rw [← demand_parabola_argmax (by norm_num)]
  congr 1
  funext x
  rw [anomaly_profit]
  ring

/-- The formula for the optimum printed on p. 112 fails: at the price `50` it gives `1250`, which is
not in `[1/2, 50]`. -/
theorem claim_3_3_price_parameter_optimum_printed_false :
    ¬ ∀ p ∈ Set.Icc (0 : ℝ) 99, ∀ t, argmaxOn
      (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t) (Set.Icc (1 / 2) 50) =
        {p * (100 - p) / 2} := by
  intro h
  have h1 := h 50 ⟨by norm_num, by norm_num⟩ 0
  rw [claim_3_3_price_parameter_optimum, Set.singleton_eq_singleton_iff] at h1
  norm_num at h1

/-- The optimum of the example at the prices `1`, `50` and `99`. -/
theorem anomaly_values :
    max (1 / 2 : ℝ) (min 50 (1 * (100 - 1) / 2)) = 99 / 2 ∧
      max (1 / 2 : ℝ) (min 50 (50 * (100 - 50) / 2)) = 50 ∧
      max (1 / 2 : ℝ) (min 50 (99 * (100 - 99) / 2)) = 99 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [min_eq_right (by norm_num), max_eq_right (by norm_num)]; norm_num
  · rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
  · rw [min_eq_right (by norm_num), max_eq_right (by norm_num)]; norm_num

/-- **The price as a parameter** (Topkis, p. 112): under the hypotheses of Theorem 3.3.2
(`claim_3_3_anomaly_conditions`), the optimal `x` at a given price is neither increasing nor
decreasing in the price. So Theorem 3.3.2 has no version with the price as a variable parameter. -/
theorem claim_3_3_price_parameter (t : ℝ) {x : ℝ → ℝ}
    (hx : ∀ p ∈ Set.Icc (0 : ℝ) 99, x p ∈ argmaxOn
      (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t) (Set.Icc (1 / 2) 50)) :
    ¬ MonotoneOn x (Set.Icc 0 99) ∧ ¬ AntitoneOn x (Set.Icc 0 99) := by
  simp only [claim_3_3_price_parameter_optimum, Set.mem_singleton_iff] at hx
  obtain ⟨h1, h2, h3⟩ := anomaly_values
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have m2 : (50 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have m3 : (99 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  constructor
  · intro h
    have := h m2 m3 (by norm_num)
    rw [hx _ m2, hx _ m3, h2, h3] at this
    norm_num at this
  · intro h
    have := h m1 m2 (by norm_num)
    rw [hx _ m1, hx _ m2, h1, h2] at this
    norm_num at this

/-- **Part (e) of Theorem 3.3.2 does not extend to the set of prices** (Topkis, p. 112): in the
example the price sets `{50}` and `{1}` satisfy `-{50} ⊑ -{1}` and all hypotheses, but the joint
optima `(-p, x)` are `(-50, 50)` and `(-1, 99/2)`, which are not ordered. -/
theorem claim_3_3_not_monotone_in_prices (t : ℝ) :
    InducedLE (-({50} : Set ℝ)) (-{1}) ∧
      PriceDecisionConditions anomalyDemand anomalyCost {50} {0} (Set.Icc (1 / 2) 50) Set.univ ∧
      PriceDecisionConditions anomalyDemand anomalyCost {1} {0} (Set.Icc (1 / 2) 50) Set.univ ∧
      argmaxOn (fun q : ℝ × ℝ => profitVariableCost anomalyDemand anomalyCost (-q.1) 0 q.2 t)
        ((-{50}) ×ˢ Set.Icc (1 / 2) 50) = {(-50, 50)} ∧
      argmaxOn (fun q : ℝ × ℝ => profitVariableCost anomalyDemand anomalyCost (-q.1) 0 q.2 t)
        ((-{1}) ×ˢ Set.Icc (1 / 2) 50) = {(-1, 99 / 2)} ∧
      ¬ InducedLE ({(-50, 50)} : Set (ℝ × ℝ)) {(-1, 99 / 2)} := by
  have key : ∀ p y : ℝ, max (1 / 2 : ℝ) (min 50 (p * (100 - p) / 2)) = y →
      argmaxOn (fun q : ℝ × ℝ => profitVariableCost anomalyDemand anomalyCost (-q.1) 0 q.2 t)
        ((-{p}) ×ˢ Set.Icc (1 / 2) 50) = {(-p, y)} := by
    intro p y hy
    have h1 := claim_3_3_price_parameter_optimum p t
    rw [hy] at h1
    ext ⟨u, x⟩
    rw [Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hx⟩, ho⟩
      have hu' : u = -p := by
        have : -u = p := hu
        linarith
      subst hu'
      refine ⟨rfl, ?_⟩
      have h2 : x ∈ argmaxOn (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t)
          (Set.Icc (1 / 2) 50) := ⟨hx, fun z hz => by
        have := ho (-p, z) ⟨by simp, hz⟩
        simpa using this⟩
      rw [h1] at h2
      exact h2
    · rintro ⟨rfl, rfl⟩
      have h2 : x ∈ argmaxOn (fun x => profitVariableCost anomalyDemand anomalyCost p 0 x t)
          (Set.Icc (1 / 2) 50) := by
        rw [h1]
        exact Set.mem_singleton x
      refine ⟨⟨by simp, h2.1⟩, ?_⟩
      rintro ⟨v, z⟩ ⟨hv, hz⟩
      have hv' : -v = p := hv
      have := h2.2 z hz
      simpa [hv'] using this
  have hsub : ∀ p : ℝ, 0 < p → p ≤ 99 → PriceDecisionConditions anomalyDemand anomalyCost {p} {0}
      (Set.Icc (1 / 2) 50) Set.univ := fun p h1 h2 =>
    claim_3_3_anomaly_conditions (by rintro _ rfl; exact ⟨h1.le, h2⟩) ⟨p, rfl, h1⟩
  refine ⟨?_, hsub 50 (by norm_num) (by norm_num), hsub 1 (by norm_num) (by norm_num),
    key 50 50 anomaly_values.2.1, key 1 _ anomaly_values.1, ?_⟩
  · rw [Set.neg_singleton, Set.neg_singleton, claim_2_4_singleton]
    norm_num
  · rw [claim_2_4_singleton]
    rintro ⟨-, h⟩
    norm_num at h

/-- **No strictly increasing transformation of profit is supermodular** (Topkis, p. 111), under the
hypotheses of Theorem 3.3.2 (`claim_3_3_anomaly_conditions`): not in `(-p, -c, x, t)` and not in
`(p, -c, x, t)`. With the identity this is the remark that profit need not be supermodular. The
function `φ` only has to increase on the values of profit. -/
theorem claim_3_3_no_transformation {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ ((fun q : ℝ × ℝ × ℝ × ℝ => profitVariableCost anomalyDemand anomalyCost
      q.1 (-q.2.1) q.2.2.1 q.2.2.2) ''
        (Set.Icc 0 99 ×ˢ (-{0}) ×ˢ Set.Icc (1 / 2) 50 ×ˢ Set.univ))) :
    ¬ SupermodularOn (fun q : ℝ × ℝ × ℝ × ℝ => φ (profitVariableCost anomalyDemand anomalyCost
        (-q.1) (-q.2.1) q.2.2.1 q.2.2.2))
        ((-Set.Icc 0 99) ×ˢ (-{0}) ×ˢ Set.Icc (1 / 2) 50 ×ˢ Set.univ) ∧
      ¬ SupermodularOn (fun q : ℝ × ℝ × ℝ × ℝ => φ (profitVariableCost anomalyDemand anomalyCost
        q.1 (-q.2.1) q.2.2.1 q.2.2.2))
        (Set.Icc 0 99 ×ˢ (-{0}) ×ˢ Set.Icc (1 / 2) 50 ×ˢ Set.univ) := by
  have hm : ∀ p x : ℝ, p ∈ Set.Icc (0 : ℝ) 99 → x ∈ Set.Icc (1 / 2 : ℝ) 50 →
      p * (100 - p) * x - x ^ 2 ∈ (fun q : ℝ × ℝ × ℝ × ℝ => profitVariableCost anomalyDemand
        anomalyCost q.1 (-q.2.1) q.2.2.1 q.2.2.2) ''
          (Set.Icc 0 99 ×ˢ (-{0}) ×ˢ Set.Icc (1 / 2) 50 ×ˢ Set.univ) := fun p x hp hx =>
    ⟨(p, 0, x, 0), ⟨hp, by simp, hx, trivial⟩, by simp [anomaly_profit]⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have m2 : (50 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have m3 : (99 : ℝ) ∈ Set.Icc (0 : ℝ) 99 := by constructor <;> norm_num
  have n1 : (99 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 50 := by constructor <;> norm_num
  have n2 : (50 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 50 := by constructor <;> norm_num
  have h1 := hφ (hm 1 50 m1 n2) (hm 1 (99 / 2) m1 n1) (by norm_num)
  have h2 := hφ (hm 50 (99 / 2) m2 n1) (hm 50 50 m2 n2) (by norm_num)
  have h3 := hφ (hm 99 50 m3 n2) (hm 99 (99 / 2) m3 n1) (by norm_num)
  have s1 : (99 / 2 : ℝ) ⊔ 50 = 50 := sup_eq_right.2 (by norm_num)
  have s2 : (99 / 2 : ℝ) ⊓ 50 = 99 / 2 := inf_eq_left.2 (by norm_num)
  constructor
  · intro h
    have h4 := h (x := (-1, 0, 99 / 2, 0)) ⟨by simp, by simp, n1, trivial⟩
      (y := (-50, 0, 50, 0)) ⟨by simpa using m2, by simp, n2, trivial⟩
    have s3 : (-1 : ℝ) ⊔ -50 = -1 := sup_eq_left.2 (by norm_num)
    have s4 : (-1 : ℝ) ⊓ -50 = -50 := inf_eq_right.2 (by norm_num)
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, s3, s4, s1, s2,
      sup_idem, inf_idem, neg_neg, neg_zero, anomaly_profit] at h4
    linarith
  · intro h
    have h4 := h (x := (99, 0, 99 / 2, 0)) ⟨m3, by simp, n1, trivial⟩
      (y := (50, 0, 50, 0)) ⟨m2, by simp, n2, trivial⟩
    have s3 : (99 : ℝ) ⊔ 50 = 99 := sup_eq_left.2 (by norm_num)
    have s4 : (99 : ℝ) ⊓ 50 = 50 := inf_eq_right.2 (by norm_num)
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, s3, s4, s1, s2, sup_idem, inf_idem, neg_zero,
      anomaly_profit] at h4
    linarith

/-! ### The remaining remarks -/

/-- **Part (b) of Theorem 3.3.2 needs a price above the unit cost.** Take the prices `{1, 2}`, the
unit cost `3`, the parameters `{0, 1}` and the demand `(2p - 1)(1 - t) + 4t`. It is positive,
increasing in `t` and log-supermodular in `(-p, t)`, but the optimal price rises from `1` to `2`
when `t` rises from `0` to `1`. -/
theorem claim_3_3_price_above_cost_needed :
    (∀ p ∈ ({1, 2} : Set ℝ), MonotoneOn (fun t : ℝ => (2 * p - 1) * (1 - t) + 4 * t) {0, 1}) ∧
      LogSupermodularOn (fun q : ℝ × ℝ => (2 * -q.1 - 1) * (1 - q.2) + 4 * q.2)
        ((-{1, 2}) ×ˢ {0, 1}) ∧
      argmaxOn (fun p : ℝ => (p - 3) * ((2 * p - 1) * (1 - 0) + 4 * 0)) {1, 2} = {1} ∧
      argmaxOn (fun p : ℝ => (p - 3) * ((2 * p - 1) * (1 - 1) + 4 * 1)) {1, 2} = {2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p (rfl | rfl) s (rfl | rfl) t (rfl | rfl) hst <;> norm_num at *
  · refine demand_log_of_cross (ν := fun u t : ℝ => (2 * -u - 1) * (1 - t) + 4 * t)
      (fun s _ t _ _ => le_total s t) ?_ ?_
    · intro u hu t ht
      rcases hu with hu | hu <;> rcases ht with rfl | rfl <;> (rw [hu]; norm_num)
    · intro u hu v hv s hs t ht huv hst
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hs with rfl | rfl <;>
        rcases ht with rfl | rfl <;>
        first | (rw [hu, hv]; done) | (rw [hu, hv]; norm_num at * <;> linarith)
  · ext p
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · have := h 1 (.inl rfl)
        norm_num at this
    · rintro rfl
      refine ⟨.inl rfl, ?_⟩
      rintro q (rfl | rfl) <;> norm_num
  · ext p
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · have := h 2 (.inr rfl)
        norm_num at this
      · rfl
    · rintro rfl
      refine ⟨.inr rfl, ?_⟩
      rintro q (rfl | rfl) <;> norm_num

/-- **A demand that increases with the price is permitted** (the Giffen case; Topkis, p. 112): the
hypotheses of Theorem 3.3.2 hold for the demand `p x t` on `[1, 2]³`, with unit costs in
`[0, 1]` and no other costs. -/
theorem claim_3_3_giffen :
    PriceDecisionConditions (fun p (x t : ℝ) => p * (x * t)) (fun _ _ _ => 0) (Set.Icc 1 2)
        (Set.Icc 0 1) (Set.Icc 1 2) (Set.Icc 1 2) ∧
      ∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ t ∈ Set.Icc (1 : ℝ) 2,
        StrictMonoOn (fun p => p * (x * t)) (Set.Icc 1 2) := by
  constructor
  · refine ⟨fun c hc => ⟨2, by norm_num, by linarith [hc.2]⟩, fun p hp => ?_, ?_,
      fun q _ r _ => le_rfl⟩
    · rintro ⟨x, s⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ⟨y, t⟩ ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ ⟨h9, h10⟩
      simp only at *
      exact mul_le_mul_of_nonneg_left (mul_le_mul h9 h10 (by linarith) (by linarith))
        (by linarith [hp.1])
    · refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice _).prod
        ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _)))).2 ⟨?_, ?_⟩
      · rintro ⟨u, x, t⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
        simp only at *
        exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
      · rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
        simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
        apply le_of_eq
        rcases le_total u v with h | h <;> rcases le_total x y with h' | h' <;>
          rcases le_total s t with h'' | h'' <;>
          simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
            sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
            sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
          ring
  · intro x hx t ht p _ q _ hpq
    exact mul_lt_mul_of_pos_right hpq (mul_pos (by linarith [hx.1]) (by linarith [ht.1]))

/-- **Supermodular demand is not enough** (Topkis, p. 113, on Milgrom and Roberts 1990b): the
separable demand `10 - p + t` is positive, decreasing in the price, increasing in `t` and
supermodular in `(-p, t)`, but with unit cost `0` the optimal price is `(10 + t) / 2`, which
increases with `t`. So the conclusion of Theorem 3.3.2(b) needs log-supermodularity. -/
theorem claim_3_3_supermodular_not_enough :
    (∀ p ∈ Set.Icc (0 : ℝ) 9, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 10 - p + t) ∧
      (∀ t : ℝ, StrictAnti fun p : ℝ => 10 - p + t) ∧
      (∀ p : ℝ, StrictMono fun t : ℝ => 10 - p + t) ∧
      SupermodularOn (fun q : ℝ × ℝ => 10 - -q.1 + q.2) Set.univ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        argmaxOn (fun p : ℝ => (p - 0) * (10 - p + t)) (Set.Icc 0 9) = {(10 + t) / 2} := by
  refine ⟨fun p hp t ht => by linarith [hp.2, ht.1], fun t p q h => by simp only; linarith,
    fun p s t h => by simp only; linarith, fun q _ r _ => ?_, fun t ht => ?_⟩
  · simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    linarith [max_add_min q.1 r.1, max_add_min q.2 r.2]
  · have h1 := demand_parabola_argmax (a := 0) (b := 9) (m := (10 + t) / 2) (by norm_num)
    rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])] at h1
    rw [← h1]
    congr 1
    funext p
    ring

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The firm with a variable price: three models

Topkis, *Supermodularity and Complementarity*, pp. 115-120. The price is a decision variable or a
variable parameter, and the optimal price increases with the parameter.

* Example 3.3.5 and Theorem 3.3.3: general demand, linear production cost with a constant
  coefficient; `VariablePriceConditions`.
* Example 3.3.7 and Theorem 3.3.4: demand depends on the price only, general production cost;
  `PriceDemandConditions`.
* Example 3.3.9 and Theorem 3.3.5: demand and production cost depend on one more variable `y` in a
  chain; `ExtraVariableConditions`.

Each theorem has part (a), profit is supermodular in all variables; part (b), the maximal profit is
supermodular in the parameters; and part (c), the optimal decisions increase in the parameters and
the feasible sets. Parts (b) and (c) have one statement for each choice of the decision variables.
As on p. 106, in part (c) the hypotheses are required for each chain in the set `T` only.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### Theorem 3.3.3 -/

variable {α τ : Type*} [Lattice α] [Lattice τ] (c : ℝ) (μ : ℝ → α → τ → ℝ) (k : α → τ → ℝ)
  (P : Set ℝ) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.3** (Topkis, p. 115), other than that `X` and `T` are
sublattices. The first is part of Example 3.3.5: all prices are at least the unit cost `c`. -/
structure VariablePriceConditions : Prop where
  price_ge : ∀ p ∈ P, c ≤ p
  demand_mono : ∀ p ∈ P, MonotoneOn (fun q : α × τ => μ p q.1 q.2) (X ×ˢ T)
  demand_super : SupermodularOn (fun q : ℝ × α × τ => μ q.1 q.2.1 q.2.2) (P ×ˢ X ×ˢ T)
  other_sub : SubmodularOn (fun q : α × τ => k q.1 q.2) (X ×ˢ T)

/-- The hypotheses of Theorem 3.3.3 pass to subsets of the parameters. So they hold for each chain
of parameters if they hold for all parameters together. -/
theorem VariablePriceConditions.forChains {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ}
    {μ : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ}
    (h : VariablePriceConditions c μ k P X T) :
    ForChains T (VariablePriceConditions c μ k P X) := fun _ hT _ =>
  { price_ge := h.price_ge
    demand_mono := fun p hp => (h.demand_mono p hp).mono (Set.prod_mono_right hT)
    demand_super := h.demand_super.mono (Set.prod_mono_right (Set.prod_mono_right hT))
    other_sub := h.other_sub.mono (Set.prod_mono_right hT) }

/-- The function `(p - c) μ(p, w)` is supermodular for `p ≥ c` if `μ` is supermodular, and
increasing in `w`: the computation in the proof of Theorem 3.3.3 (Topkis, p. 115). Demand need not
be positive, and need not be monotone in the price. -/
theorem profit_margin_supermodular {L : Type*} [Lattice L] {c : ℝ} {ν : ℝ → L → ℝ} {P : Set ℝ}
    {W : Set L} (hW : IsSublattice W) (hc : ∀ p ∈ P, c ≤ p) (hm : ∀ p ∈ P, MonotoneOn (ν p) W)
    (hν : SupermodularOn (fun q : ℝ × L => ν q.1 q.2) (P ×ˢ W)) :
    SupermodularOn (fun q : ℝ × L => (q.1 - c) * ν q.1 q.2) (P ×ˢ W) := by
  rintro ⟨p, v⟩ ⟨hp, hv⟩ ⟨r, w⟩ ⟨hr, hw⟩
  simp only at hp hv hr hw
  have h1 := hν (x := (p, v)) ⟨hp, hv⟩ (y := (r, w)) ⟨hr, hw⟩
  have h2 := hc p hp
  have h3 := hc r hr
  have h4 := hW.supClosed hv hw
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h1 ⊢
  rcases le_total p r with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h] at *
    have h5 := hm r hr hw h4 le_sup_right
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h5)]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h] at *
    have h5 := hm p hp hv h4 le_sup_left
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h5)]

/-- **Theorem 3.3.3(a)** (Topkis, p. 115): profit is supermodular in `(p, x, t)`. -/
theorem theorem_3_3_3_a {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : VariablePriceConditions c μ k P X T) :
    SupermodularOn (fun q : ℝ × α × τ => profitVariablePrice c μ k q.1 q.2.1 q.2.2)
      (P ×ˢ X ×ˢ T) := by
  have h1 := profit_margin_supermodular (ν := fun p (w : α × τ) => μ p w.1 w.2) (hX.prod hT)
    h.price_ge h.demand_mono h.demand_super
  have h2 : SubmodularOn (fun q : ℝ × α × τ => k q.2.1 q.2.2) (P ×ˢ X ×ˢ T) := fun q hq r hr =>
    h.other_sub hq.2 hr.2
  intro q hq r hr
  have h3 := h1.sub h2 hq hr
  simp only [profitVariablePrice]
  linarith

/-- **Theorem 3.3.3(b), first statement** (Topkis, p. 115): the maximal profit over `x` is
supermodular in `(p, t)`. -/
theorem theorem_3_3_3_b {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : VariablePriceConditions c μ k P X T) {V : ℝ × τ → ℝ}
    (hV : ∀ s ∈ P ×ˢ T, IsGreatest ((fun x => profitVariablePrice c μ k s.1 x s.2) '' X) (V s)) :
    SupermodularOn V (P ×ˢ T) :=
  firm_statics_max (F := fun x (s : ℝ × τ) => profitVariablePrice c μ k s.1 x s.2)
    (fun q hq r hr => theorem_3_3_3_a hX hT h (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩
      (y := (r.2.1, r.1, r.2.2)) ⟨hr.2.1, hr.1, hr.2.2⟩)
    hX ((LinearOrder.isSublattice P).prod hT) hV

/-- **Theorem 3.3.3(b), second statement** (Topkis, p. 115): the maximal profit over `(p, x)` is
supermodular in `t`. -/
theorem theorem_3_3_3_b_price {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : VariablePriceConditions c μ k P X T) {V : τ → ℝ}
    (hV : ∀ t ∈ T,
      IsGreatest ((fun y : ℝ × α => profitVariablePrice c μ k y.1 y.2 t) '' (P ×ˢ X)) (V t)) :
    SupermodularOn V T :=
  firm_statics_max (F := fun (y : ℝ × α) t => profitVariablePrice c μ k y.1 y.2 t)
    (fun q hq r hr => theorem_3_3_3_a hX hT h (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩
      (y := (r.1.1, r.1.2, r.2)) ⟨hr.1.1, hr.1.2, hr.2⟩)
    ((LinearOrder.isSublattice P).prod hX) hT hV

/-- **Theorem 3.3.3(c), first statement** (Topkis, p. 115): with the price as a parameter, the set
of optimal `x` is increasing in `(p, t, X)`. -/
theorem theorem_3_3_3_c {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (VariablePriceConditions c μ k P X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {p₁ p₂ : ℝ} {t₁ t₂ : τ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P)
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hp : p₁ ≤ p₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => profitVariablePrice c μ k p₁ x t₁) X₁)
      (argmaxOn (fun x => profitVariablePrice c μ k p₂ x t₂) X₂) :=
  firm_statics_argmax (X := X) (T := P ×ˢ {t₁, t₂})
    (F := fun x (s : ℝ × τ) => profitVariablePrice c μ k s.1 x s.2)
    (fun q hq r hr => theorem_3_3_3_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)
      (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩ (y := (r.2.1, r.1, r.2.2))
      ⟨hr.2.1, hr.1, hr.2.2⟩)
    h₁ h₂ h12 (t₁ := (p₁, t₁)) (t₂ := (p₂, t₂)) ⟨hp₁, .inl rfl⟩ ⟨hp₂, .inr rfl⟩ ⟨hp, ht⟩

/-- **Theorem 3.3.3(c), second statement** (Topkis, p. 115): with the price as a decision variable,
the set of optimal `(p, x)` is increasing in `(t, P, X)`. -/
theorem theorem_3_3_3_c_price {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (VariablePriceConditions c μ k P X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun y : ℝ × α => profitVariablePrice c μ k y.1 y.2 t₁) (P₁ ×ˢ X₁))
      (argmaxOn (fun y : ℝ × α => profitVariablePrice c μ k y.1 y.2 t₂) (P₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := P ×ˢ X) (T := {t₁, t₂})
    (F := fun (y : ℝ × α) t => profitVariablePrice c μ k y.1 y.2 t)
    (fun q hq r hr => theorem_3_3_3_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)
      (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩ (y := (r.1.1, r.1.2, r.2))
      ⟨hr.1.1, hr.1.2, hr.2⟩)
    (Set.prod_mono hP₁ h₁) (Set.prod_mono hP₂ h₂) (firm_inducedLE_prod hP h12) (.inl rfl)
    (.inr rfl) ht

/-- **An instance of Theorem 3.3.3**: unit cost `1`, prices in `[1, 3]`, `x` and `t` in `[0, 1]`,
demand `5 - p + p x + t`, other costs `x² - x t`. Demand decreases in the price for `x < 1`. -/
theorem variablePrice_instance :
    VariablePriceConditions 1 (fun p x t : ℝ => 5 - p + p * x + t) (fun x t => x ^ 2 - x * t)
      (Set.Icc 1 3) (Set.Icc 0 1) (Set.Icc 0 1) where
  price_ge p hp := hp.1
  demand_mono p hp := by
    rintro ⟨x, s⟩ - ⟨y, t⟩ - ⟨h9, h10⟩
    simp only at *
    nlinarith [mul_nonneg (zero_le_one.trans hp.1) (sub_nonneg.2 h9)]
  demand_super := by
    rintro ⟨p, x, s⟩ - ⟨r, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h0 := max_add_min s t
    rcases le_total p r with h | h <;> rcases le_total x y with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨x, s⟩ - ⟨y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-! ### Theorem 3.3.4 -/

variable {α τ : Type*} [Lattice α] [Lattice τ] (μ : ℝ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ)
  (Z P : Set ℝ) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.4** (Topkis, p. 117), other than that `X` and `T` are
sublattices. The levels of production are in `Z`, which contains the demands; the production cost
is submodular in `(-z, x, t)`, so its first variable below is `u = -z`. -/
structure PriceDemandConditions : Prop where
  demand_mem : ∀ p ∈ P, μ p ∈ Z
  demand_anti : AntitoneOn μ P
  cost_sub : SubmodularOn (fun q : ℝ × α × τ => c (-q.1) q.2.1 q.2.2)
    ((Neg.neg ⁻¹' Z) ×ˢ X ×ˢ T)
  other_sub : SubmodularOn (fun q : α × τ => k q.1 q.2) (X ×ˢ T)

/-- The hypotheses of Theorem 3.3.4 for all parameters together give those for each chain. -/
theorem PriceDemandConditions.forChains {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (h : PriceDemandConditions μ c k Z P X T) :
    ForChains T (PriceDemandConditions μ c k Z P X) := fun _ hT _ =>
  { demand_mem := h.demand_mem
    demand_anti := h.demand_anti
    cost_sub := h.cost_sub.mono (Set.prod_mono_right (Set.prod_mono_right hT))
    other_sub := h.other_sub.mono (Set.prod_mono_right hT) }

/-- **Theorem 3.3.4(a)** (Topkis, p. 117): profit is supermodular in `(p, x, t)`. The set `P` may be
any set of prices. -/
theorem theorem_3_3_4_a {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ} {c : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (h : PriceDemandConditions μ c k Z P X T) :
    SupermodularOn (fun q : ℝ × α × τ => profitPriceDemand μ c k q.1 q.2.1 q.2.2)
      (P ×ˢ X ×ˢ T) := by
  rintro ⟨p, v⟩ ⟨hp, hv⟩ ⟨r, w⟩ ⟨hr, hw⟩
  simp only at hp hv hr hw
  have h1 := submodularOn_iff.1 h.other_sub hv hw
  have h2 := submodularOn_iff.1 h.cost_sub (x := (-μ p, v))
    ⟨by simpa using h.demand_mem p hp, hv⟩ (y := (-μ r, w)) ⟨by simpa using h.demand_mem r hr, hw⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, neg_neg] at h2
  simp only [profitPriceDemand, Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total p r with h3 | h3
  · have h4 := neg_le_neg (h.demand_anti hp hr h3)
    rw [sup_eq_right.2 h4, inf_eq_left.2 h4, neg_neg, neg_neg] at h2
    rw [sup_eq_right.2 h3, inf_eq_left.2 h3]
    linarith
  · have h4 := neg_le_neg (h.demand_anti hr hp h3)
    rw [sup_eq_left.2 h4, inf_eq_right.2 h4, neg_neg, neg_neg] at h2
    rw [sup_eq_left.2 h3, inf_eq_right.2 h3]
    linarith

/-- **Theorem 3.3.4(b), first statement** (Topkis, p. 117): the maximal profit over `x` is
supermodular in `(p, t)`. -/
theorem theorem_3_3_4_b {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ} {c : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (hT : IsSublattice T) (h : PriceDemandConditions μ c k Z P X T) {V : ℝ × τ → ℝ}
    (hV : ∀ s ∈ P ×ˢ T, IsGreatest ((fun x => profitPriceDemand μ c k s.1 x s.2) '' X) (V s)) :
    SupermodularOn V (P ×ˢ T) :=
  firm_statics_max (F := fun x (s : ℝ × τ) => profitPriceDemand μ c k s.1 x s.2)
    (fun q hq r hr => theorem_3_3_4_a h (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩
      (y := (r.2.1, r.1, r.2.2)) ⟨hr.2.1, hr.1, hr.2.2⟩)
    hX ((LinearOrder.isSublattice P).prod hT) hV

/-- **Theorem 3.3.4(b), second statement** (Topkis, p. 117): the maximal profit over `(p, x)` is
supermodular in `t`. -/
theorem theorem_3_3_4_b_price {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (hX : IsSublattice X) (hT : IsSublattice T) (h : PriceDemandConditions μ c k Z P X T)
    {V : τ → ℝ} (hV : ∀ t ∈ T,
      IsGreatest ((fun y : ℝ × α => profitPriceDemand μ c k y.1 y.2 t) '' (P ×ˢ X)) (V t)) :
    SupermodularOn V T :=
  firm_statics_max (F := fun (y : ℝ × α) t => profitPriceDemand μ c k y.1 y.2 t)
    (fun q hq r hr => theorem_3_3_4_a h (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩
      (y := (r.1.1, r.1.2, r.2)) ⟨hr.1.1, hr.1.2, hr.2⟩)
    ((LinearOrder.isSublattice P).prod hX) hT hV

/-- **Theorem 3.3.4(c), first statement** (Topkis, p. 117): with the price as a parameter, the set
of optimal `x` is increasing in `(p, t, X)`. -/
theorem theorem_3_3_4_c {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ} {c : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (h : ForChains T (PriceDemandConditions μ c k Z P X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {p₁ p₂ : ℝ} {t₁ t₂ : τ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P)
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hp : p₁ ≤ p₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => profitPriceDemand μ c k p₁ x t₁) X₁)
      (argmaxOn (fun x => profitPriceDemand μ c k p₂ x t₂) X₂) :=
  firm_statics_argmax (X := X) (T := P ×ˢ {t₁, t₂})
    (F := fun x (s : ℝ × τ) => profitPriceDemand μ c k s.1 x s.2)
    (fun q hq r hr => theorem_3_3_4_a (h.pair ht₁ ht₂ ht)
      (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩ (y := (r.2.1, r.1, r.2.2))
      ⟨hr.2.1, hr.1, hr.2.2⟩)
    h₁ h₂ h12 (t₁ := (p₁, t₁)) (t₂ := (p₂, t₂)) ⟨hp₁, .inl rfl⟩ ⟨hp₂, .inr rfl⟩ ⟨hp, ht⟩

/-- **Theorem 3.3.4(c), second statement** (Topkis, p. 117): with the price as a decision variable,
the set of optimal `(p, x)` is increasing in `(t, P, X)`. -/
theorem theorem_3_3_4_c_price {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (h : ForChains T (PriceDemandConditions μ c k Z P X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun y : ℝ × α => profitPriceDemand μ c k y.1 y.2 t₁) (P₁ ×ˢ X₁))
      (argmaxOn (fun y : ℝ × α => profitPriceDemand μ c k y.1 y.2 t₂) (P₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := P ×ˢ X) (T := {t₁, t₂})
    (F := fun (y : ℝ × α) t => profitPriceDemand μ c k y.1 y.2 t)
    (fun q hq r hr => theorem_3_3_4_a (h.pair ht₁ ht₂ ht)
      (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩ (y := (r.1.1, r.1.2, r.2))
      ⟨hr.1.1, hr.1.2, hr.2⟩)
    (Set.prod_mono hP₁ h₁) (Set.prod_mono hP₂ h₂) (firm_inducedLE_prod hP h12) (.inl rfl)
    (.inr rfl) ht

/-- **The linear case of Theorem 3.3.4** (Topkis, p. 117): for a production cost `c(x,t) z` with
`z ≥ 0`, the hypothesis on the production cost holds if and only if the unit cost is increasing and
submodular in `(x, t)`. -/
theorem claim_3_3_linear_cost_price_demand {α τ : Type*} [Lattice α] [Lattice τ] {c : α → τ → ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T) :
    SubmodularOn (fun q : ℝ × α × τ => c q.2.1 q.2.2 * -q.1)
        ((Neg.neg ⁻¹' Set.Ici 0) ×ˢ X ×ˢ T) ↔
      MonotoneOn (fun q : α × τ => c q.1 q.2) (X ×ˢ T) ∧
        SubmodularOn (fun q : α × τ => c q.1 q.2) (X ×ˢ T) := by
  have h : (Neg.neg ⁻¹' Set.Ici 0 : Set ℝ) = Set.Iic 0 := by
    ext z
    simp
  rw [h]
  exact cost_linear_submodular_neg_iff (hX.prod hT) (c := fun q : α × τ => c q.1 q.2)

/-- **An instance of Theorem 3.3.4**: demand `5 - p` for prices in `[0, 4]`, the strictly convex
production cost `z² + (x + t) z - x t` for `z ≥ 0`, other costs `x² - x t`, `x` and `t` in
`[0, 1]`. -/
theorem priceDemand_instance :
    PriceDemandConditions (fun p => 5 - p) (fun z x t : ℝ => z ^ 2 + (x + t) * z - x * t)
      (fun x t => x ^ 2 - x * t) (Set.Ici 0) (Set.Icc 0 4) (Set.Icc 0 1) (Set.Icc 0 1) where
  demand_mem p hp := by
    simp only [Set.mem_Ici]
    linarith [hp.2]
  demand_anti p _ r _ h := by
    simp only
    linarith
  cost_sub := by
    rw [submodularOn_iff]
    rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total u v with h | h <;> rcases le_total x y with h' | h' <;>
      rcases le_total s t with h'' | h'' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
        sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'),
        mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h''),
        mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'')]
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨x, s⟩ - ⟨y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-! ### Theorem 3.3.5 -/

variable {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ] (μ : ℝ → β → ℝ) (c : ℝ → β → ℝ)
  (k : β → α → τ → ℝ) (Z P : Set ℝ) (Y : Set β) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.5** (Topkis, p. 119), other than that `X` and `T` are
sublattices. The set `Y` is a chain, in `ℝʳ` in the book. The levels of production are in the convex
set `Z`, which contains the demands. -/
structure ExtraVariableConditions : Prop where
  chain : IsChain (· ≤ ·) Y
  convex_levels : Convex ℝ Z
  demand_mem : ∀ p ∈ P, ∀ y ∈ Y, μ p y ∈ Z
  demand_anti : ∀ y ∈ Y, AntitoneOn (fun p => μ p y) P
  demand_mono : ∀ p ∈ P, MonotoneOn (μ p) Y
  demand_super : SupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y)
  margin_mono : ∀ p ∈ P, ∀ y ∈ Y, MonotoneOn (fun z => p * z - c z y) Z
  cost_convex : ∀ y ∈ Y, ConvexOn ℝ Z fun z => c z y
  cost_super : SupermodularOn (fun q : ℝ × β => c q.1 q.2) (Z ×ˢ Y)
  other_sub : SubmodularOn (fun q : β × α × τ => k q.1 q.2.1 q.2.2) (Y ×ˢ X ×ˢ T)

/-- The hypotheses of Theorem 3.3.5 for all parameters together give those for each chain. -/
theorem ExtraVariableConditions.forChains {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ExtraVariableConditions μ c k Z P Y X T) :
    ForChains T (ExtraVariableConditions μ c k Z P Y X) := fun _ hT _ =>
  { h with
    other_sub := h.other_sub.mono (Set.prod_mono_right (Set.prod_mono_right hT)) }

/-- For a convex function the increment over `[a, b]` is at most that over an interval of the same
length further to the right. -/
theorem profit_convex_increment {Z : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ Z f) {a b d : ℝ}
    (ha : a ∈ Z) (hd : d ∈ Z) (h1 : a ≤ b) (h2 : b ≤ d) :
    f b + f (a + d - b) ≤ f a + f d := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  have hda : 0 < d - a := by linarith
  have hx : 0 ≤ (d - b) / (d - a) := div_nonneg (by linarith) hda.le
  have hy : 0 ≤ (b - a) / (d - a) := div_nonneg (by linarith) hda.le
  have h3 := hf.2 ha hd hx hy (by field_simp; ring)
  have h4 := hf.2 ha hd hy hx (by field_simp; ring)
  simp only [smul_eq_mul] at h3 h4
  have h5 : (d - b) / (d - a) * a + (b - a) / (d - a) * d = b := by field_simp; ring
  have h6 : (b - a) / (d - a) * a + (d - b) / (d - a) * d = a + d - b := by field_simp; ring
  rw [h5] at h3
  rw [h6] at h4
  have h7 : (d - b) / (d - a) + (b - a) / (d - a) = 1 := by field_simp; ring
  have h8 : ((d - b) / (d - a) + (b - a) / (d - a)) * (f a + f d) = f a + f d := by
    rw [h7, one_mul]
  linarith

/-- The inequality in the proof of **Theorem 3.3.5(a)** (Topkis, pp. 119-120): for `r ≤ p` and
`v ≤ w`, the operating profits satisfy the supermodular inequality. -/
theorem profit_extra_inequality {β : Type*} [Lattice β] {μ : ℝ → β → ℝ} {c : ℝ → β → ℝ}
    {Z P : Set ℝ} {Y : Set β} (hZ : Convex ℝ Z) (hμZ : ∀ p ∈ P, ∀ y ∈ Y, μ p y ∈ Z)
    (ha : ∀ y ∈ Y, AntitoneOn (fun p => μ p y) P) (hm : ∀ p ∈ P, MonotoneOn (μ p) Y)
    (hs : SupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y))
    (hpz : ∀ p ∈ P, ∀ y ∈ Y, MonotoneOn (fun z => p * z - c z y) Z)
    (hc : ∀ y ∈ Y, ConvexOn ℝ Z fun z => c z y)
    (hcs : SupermodularOn (fun q : ℝ × β => c q.1 q.2) (Z ×ˢ Y)) {p r : ℝ} {v w : β} (hp : p ∈ P)
    (hr : r ∈ P) (hv : v ∈ Y) (hw : w ∈ Y) (hrp : r ≤ p) (hvw : v ≤ w) :
    (p * μ p v - c (μ p v) v) + (r * μ r w - c (μ r w) w) ≤
      (p * μ p w - c (μ p w) w) + (r * μ r v - c (μ r v) v) := by
  have h1 := hs (x := (p, v)) ⟨hp, hv⟩ (y := (r, w)) ⟨hr, hw⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hrp, sup_eq_right.2 hvw,
    inf_eq_right.2 hrp, inf_eq_left.2 hvw] at h1
  have h2 := ha v hv hr hp hrp
  have h3 := hm r hr hv hw hvw
  simp only at h2
  have hpv := hμZ p hp v hv
  have hpw := hμZ p hp w hw
  have hrv := hμZ r hr v hv
  have hrw := hμZ r hr w hw
  have hz : μ p v + μ r w - μ r v ∈ Z :=
    hZ.ordConnected.out hpv hrw ⟨by linarith, by linarith⟩
  have h4 := hpz p hp w hw hz hpw (by linarith)
  have h5 := profit_convex_increment (hc w hw) hpv hrw h2 h3
  have h6 := hcs (x := (μ p v, w)) ⟨hpv, hw⟩ (y := (μ r v, v)) ⟨hrv, hv⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h2, inf_eq_left.2 h2,
    sup_eq_left.2 hvw, inf_eq_right.2 hvw] at h6
  simp only at h4 h5
  nlinarith [mul_nonneg (sub_nonneg.2 hrp) (sub_nonneg.2 h3)]

/-- **Theorem 3.3.5(a)** (Topkis, p. 119): profit is supermodular in `(p, y, x, t)`. -/
theorem theorem_3_3_5_a {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ] {μ c : ℝ → β → ℝ}
    {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ExtraVariableConditions μ c k Z P Y X T) :
    SupermodularOn (fun q : ℝ × β × α × τ => profitExtraVariable μ c k q.1 q.2.1 q.2.2.1 q.2.2.2)
      (P ×ˢ Y ×ˢ X ×ˢ T) := by
  rintro ⟨p, v, a⟩ ⟨hp, hv, ha⟩ ⟨r, w, b⟩ ⟨hr, hw, hb⟩
  simp only at hp hv ha hr hw hb
  have h1 := submodularOn_iff.1 h.other_sub (x := (v, a)) ⟨hv, ha⟩ (y := (w, b)) ⟨hw, hb⟩
  have key := @profit_extra_inequality β _ μ c Z P Y h.convex_levels h.demand_mem h.demand_anti
    h.demand_mono h.demand_super h.margin_mono h.cost_convex h.cost_super
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h1
  simp only [profitExtraVariable, Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total p r with h2 | h2 <;> rcases h.chain.total hv hw with h3 | h3
  · rw [sup_eq_right.2 h2, inf_eq_left.2 h2]
    rw [sup_eq_right.2 h3, inf_eq_left.2 h3] at h1 ⊢
    linarith
  · have h4 := key hr hp hw hv h2 h3
    rw [sup_eq_right.2 h2, inf_eq_left.2 h2]
    rw [sup_eq_left.2 h3, inf_eq_right.2 h3] at h1 ⊢
    linarith
  · have h4 := key hp hr hv hw h2 h3
    rw [sup_eq_left.2 h2, inf_eq_right.2 h2]
    rw [sup_eq_right.2 h3, inf_eq_left.2 h3] at h1 ⊢
    linarith
  · rw [sup_eq_left.2 h2, inf_eq_right.2 h2]
    rw [sup_eq_left.2 h3, inf_eq_right.2 h3] at h1 ⊢
    linarith

/-- A chain is a sublattice. -/
theorem firm_chain_isSublattice {β : Type*} [Lattice β] {Y : Set β} (h : IsChain (· ≤ ·) Y) :
    IsSublattice Y := by
  constructor
  · intro s hs t ht
    rcases h.total hs ht with h | h
    · rwa [sup_eq_right.2 h]
    · rwa [sup_eq_left.2 h]
  · intro s hs t ht
    rcases h.total hs ht with h | h
    · rwa [inf_eq_left.2 h]
    · rwa [inf_eq_right.2 h]

/-- **Theorem 3.3.5(b), first statement** (Topkis, p. 119): the maximal profit over `(y, x)` is
supermodular in `(p, t)`. -/
theorem theorem_3_3_5_b_parameter_price {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (hX : IsSublattice X) (hT : IsSublattice T) (h : ExtraVariableConditions μ c k Z P Y X T)
    {V : ℝ × τ → ℝ} (hV : ∀ s ∈ P ×ˢ T, IsGreatest
      ((fun d : β × α => profitExtraVariable μ c k s.1 d.1 d.2 s.2) '' (Y ×ˢ X)) (V s)) :
    SupermodularOn V (P ×ˢ T) :=
  firm_statics_max (F := fun (d : β × α) (s : ℝ × τ) =>
      profitExtraVariable μ c k s.1 d.1 d.2 s.2)
    (fun q hq r hr => theorem_3_3_5_a h (x := (q.2.1, q.1.1, q.1.2, q.2.2))
      ⟨hq.2.1, hq.1.1, hq.1.2, hq.2.2⟩ (y := (r.2.1, r.1.1, r.1.2, r.2.2))
      ⟨hr.2.1, hr.1.1, hr.1.2, hr.2.2⟩)
    ((firm_chain_isSublattice h.chain).prod hX) ((LinearOrder.isSublattice P).prod hT) hV

/-- **Theorem 3.3.5(b), second statement** (Topkis, p. 119): the maximal profit over `(p, x)` is
supermodular in `(y, t)`. -/
theorem theorem_3_3_5_b_parameter_extra {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (hX : IsSublattice X) (hT : IsSublattice T) (h : ExtraVariableConditions μ c k Z P Y X T)
    {V : β × τ → ℝ} (hV : ∀ s ∈ Y ×ˢ T, IsGreatest
      ((fun d : ℝ × α => profitExtraVariable μ c k d.1 s.1 d.2 s.2) '' (P ×ˢ X)) (V s)) :
    SupermodularOn V (Y ×ˢ T) :=
  firm_statics_max (F := fun (d : ℝ × α) (s : β × τ) =>
      profitExtraVariable μ c k d.1 s.1 d.2 s.2)
    (fun q hq r hr => theorem_3_3_5_a h (x := (q.1.1, q.2.1, q.1.2, q.2.2))
      ⟨hq.1.1, hq.2.1, hq.1.2, hq.2.2⟩ (y := (r.1.1, r.2.1, r.1.2, r.2.2))
      ⟨hr.1.1, hr.2.1, hr.1.2, hr.2.2⟩)
    ((LinearOrder.isSublattice P).prod hX) ((firm_chain_isSublattice h.chain).prod hT) hV

/-- **Theorem 3.3.5(b), third statement** (Topkis, p. 119): the maximal profit over `(p, y, x)` is
supermodular in `t`. -/
theorem theorem_3_3_5_b {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (hX : IsSublattice X) (hT : IsSublattice T) (h : ExtraVariableConditions μ c k Z P Y X T)
    {V : τ → ℝ} (hV : ∀ t ∈ T, IsGreatest ((fun d : ℝ × β × α =>
      profitExtraVariable μ c k d.1 d.2.1 d.2.2 t) '' (P ×ˢ Y ×ˢ X)) (V t)) :
    SupermodularOn V T :=
  firm_statics_max (F := fun (d : ℝ × β × α) t => profitExtraVariable μ c k d.1 d.2.1 d.2.2 t)
    (fun q hq r hr => theorem_3_3_5_a h (x := (q.1.1, q.1.2.1, q.1.2.2, q.2))
      ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2⟩ (y := (r.1.1, r.1.2.1, r.1.2.2, r.2))
      ⟨hr.1.1, hr.1.2.1, hr.1.2.2, hr.2⟩)
    ((LinearOrder.isSublattice P).prod ((firm_chain_isSublattice h.chain).prod hX)) hT hV

/-- **Theorem 3.3.5(c), first statement** (Topkis, p. 119): the set of optimal `(y, x)` is
increasing in `(p, t, Y, X)`. -/
theorem theorem_3_3_5_c_parameter_price {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ForChains T (ExtraVariableConditions μ c k Z P Y X)) {Y₁ Y₂ : Set β} (hY₁ : Y₁ ⊆ Y)
    (hY₂ : Y₂ ⊆ Y) (hY : InducedLE Y₁ Y₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {p₁ p₂ : ℝ} {t₁ t₂ : τ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (ht₁ : t₁ ∈ T)
    (ht₂ : t₂ ∈ T) (hp : p₁ ≤ p₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun d : β × α => profitExtraVariable μ c k p₁ d.1 d.2 t₁) (Y₁ ×ˢ X₁))
      (argmaxOn (fun d : β × α => profitExtraVariable μ c k p₂ d.1 d.2 t₂) (Y₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := Y ×ˢ X) (T := P ×ˢ {t₁, t₂})
    (F := fun (d : β × α) (s : ℝ × τ) => profitExtraVariable μ c k s.1 d.1 d.2 s.2)
    (fun q hq r hr => theorem_3_3_5_a (h.pair ht₁ ht₂ ht) (x := (q.2.1, q.1.1, q.1.2, q.2.2))
      ⟨hq.2.1, hq.1.1, hq.1.2, hq.2.2⟩ (y := (r.2.1, r.1.1, r.1.2, r.2.2))
      ⟨hr.2.1, hr.1.1, hr.1.2, hr.2.2⟩)
    (Set.prod_mono hY₁ h₁) (Set.prod_mono hY₂ h₂) (firm_inducedLE_prod hY h12)
    (t₁ := (p₁, t₁)) (t₂ := (p₂, t₂)) ⟨hp₁, .inl rfl⟩ ⟨hp₂, .inr rfl⟩ ⟨hp, ht⟩

/-- **Theorem 3.3.5(c), second statement** (Topkis, p. 119): the set of optimal `(p, x)` is
increasing in `(y, t, P, X)`. -/
theorem theorem_3_3_5_c_parameter_extra {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ForChains T (ExtraVariableConditions μ c k Z P Y X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {y₁ y₂ : β} {t₁ t₂ : τ} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (ht₁ : t₁ ∈ T)
    (ht₂ : t₂ ∈ T) (hy : y₁ ≤ y₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun d : ℝ × α => profitExtraVariable μ c k d.1 y₁ d.2 t₁) (P₁ ×ˢ X₁))
      (argmaxOn (fun d : ℝ × α => profitExtraVariable μ c k d.1 y₂ d.2 t₂) (P₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := P ×ˢ X) (T := Y ×ˢ {t₁, t₂})
    (F := fun (d : ℝ × α) (s : β × τ) => profitExtraVariable μ c k d.1 s.1 d.2 s.2)
    (fun q hq r hr => theorem_3_3_5_a (h.pair ht₁ ht₂ ht) (x := (q.1.1, q.2.1, q.1.2, q.2.2))
      ⟨hq.1.1, hq.2.1, hq.1.2, hq.2.2⟩ (y := (r.1.1, r.2.1, r.1.2, r.2.2))
      ⟨hr.1.1, hr.2.1, hr.1.2, hr.2.2⟩)
    (Set.prod_mono hP₁ h₁) (Set.prod_mono hP₂ h₂) (firm_inducedLE_prod hP h12)
    (t₁ := (y₁, t₁)) (t₂ := (y₂, t₂)) ⟨hy₁, .inl rfl⟩ ⟨hy₂, .inr rfl⟩ ⟨hy, ht⟩

/-- **Theorem 3.3.5(c), third statement** (Topkis, p. 119): the set of optimal `(p, y, x)` is
increasing in `(t, P, Y, X)`. -/
theorem theorem_3_3_5_c {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ForChains T (ExtraVariableConditions μ c k Z P Y X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {Y₁ Y₂ : Set β} (hY₁ : Y₁ ⊆ Y) (hY₂ : Y₂ ⊆ Y)
    (hY : InducedLE Y₁ Y₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂)
    {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun d : ℝ × β × α => profitExtraVariable μ c k d.1 d.2.1 d.2.2 t₁)
        (P₁ ×ˢ Y₁ ×ˢ X₁))
      (argmaxOn (fun d : ℝ × β × α => profitExtraVariable μ c k d.1 d.2.1 d.2.2 t₂)
        (P₂ ×ˢ Y₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := P ×ˢ Y ×ˢ X) (T := {t₁, t₂})
    (F := fun (d : ℝ × β × α) t => profitExtraVariable μ c k d.1 d.2.1 d.2.2 t)
    (fun q hq r hr => theorem_3_3_5_a (h.pair ht₁ ht₂ ht) (x := (q.1.1, q.1.2.1, q.1.2.2, q.2))
      ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2⟩ (y := (r.1.1, r.1.2.1, r.1.2.2, r.2))
      ⟨hr.1.1, hr.1.2.1, hr.1.2.2, hr.2⟩)
    (Set.prod_mono hP₁ (Set.prod_mono hY₁ h₁)) (Set.prod_mono hP₂ (Set.prod_mono hY₂ h₂))
    (firm_inducedLE_prod hP (firm_inducedLE_prod hY h12)) (.inl rfl) (.inr rfl) ht

/-- **The linear case of Theorem 3.3.5** (Topkis, p. 120): for a production cost `c(y) z` with
`z ≥ 0` and `y` in a chain, the hypotheses on the production cost hold if and only if each price is
at least each unit cost and the unit cost is increasing in `y`. -/
theorem claim_3_3_linear_cost_extra {β : Type*} [Lattice β] {c : β → ℝ} {P : Set ℝ} {Y : Set β}
    (hY : IsChain (· ≤ ·) Y) :
    ((∀ p ∈ P, ∀ y ∈ Y, MonotoneOn (fun z => p * z - c y * z) (Set.Ici 0)) ∧
      (∀ y ∈ Y, ConvexOn ℝ (Set.Ici 0) fun z => c y * z) ∧
      SupermodularOn (fun q : ℝ × β => c q.2 * q.1) (Set.Ici 0 ×ˢ Y)) ↔
    (∀ p ∈ P, ∀ y ∈ Y, c y ≤ p) ∧ MonotoneOn c Y := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨fun p hp y hy => cost_linear_margin_iff.1 (h1 p hp y hy),
      (cost_linear_supermodular_iff hY).1 h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp y hy => cost_linear_margin_iff.2 (h1 p hp y hy),
      fun y _ => (cost_linear_concave_convex _ (convex_Ici 0)).2,
      (cost_linear_supermodular_iff hY).2 h2⟩

/-- **An instance of Theorem 3.3.5**: prices in `[3, 4]`, `y`, `x` and `t` in `[0, 1]`, demand
`5 - p + y` in `[1, 3]`, the strictly convex production cost `z² / 4 + y z` with marginal cost at
most `5/2`, other costs `y² + x² - y t - x t`. -/
theorem extraVariable_instance :
    ExtraVariableConditions (fun p y : ℝ => 5 - p + y) (fun z y => z ^ 2 / 4 + y * z)
      (fun y x t : ℝ => y ^ 2 + x ^ 2 - y * t - x * t) (Set.Icc 1 3) (Set.Icc 3 4) (Set.Icc 0 1)
      (Set.Icc 0 1) (Set.Icc 0 1) where
  chain := fun _ _ _ _ _ => le_total _ _
  convex_levels := convex_Icc 1 3
  demand_mem p hp y hy := by
    constructor <;> linarith [hp.1, hp.2, hy.1, hy.2]
  demand_anti y _ p _ r _ h := by
    simp only
    linarith
  demand_mono p _ v _ w _ h := by
    simp only
    linarith
  demand_super := by
    rintro ⟨p, v⟩ - ⟨r, w⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    linarith [max_add_min p r, max_add_min v w]
  margin_mono p hp y hy v hv w hw h := by
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hp.1),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hy.2),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hv.2),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hw.2)]
  cost_convex y _ := by
    refine ⟨convex_Icc 1 3, fun v _ w _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v - w))]
  cost_super := by
    rintro ⟨u, v⟩ - ⟨z, w⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total u z with h | h <;> rcases le_total v w with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨v, x, s⟩ - ⟨w, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total v w with h | h <;> rcases le_total x y with h' | h' <;>
      rcases le_total s t with h'' | h'' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
        sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h''),
        mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'')]

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Applications: substitute products, production over time, price and quality

Topkis, *Supermodularity and Complementarity*, pp. 116-121.

* Example 3.3.6: price and quality when other firms sell substitute products.
* Example 3.3.8: price and technology over time, and the momentum property.
* The remark of p. 120 on Milgrom and Shannon (1994): with a production cost that depends only on
  the level of production, a log-supermodular demand is enough for the optimal price to increase,
  and the operating profit need not increase with the level of production.
* Example 3.3.10: price and quality of a single product.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

/-! ### Example 3.3.6: substitute products -/

variable {τ : Type*} [Lattice τ] (c : ℝ) (μ : ℝ → ℝ → τ → ℝ) (P Q : Set ℝ) (R : Set τ) in
/-- The hypotheses of **Example 3.3.6** (Topkis, p. 116) on the demand `μ(p, q, ρ)` at the price
`p`, the quality `q` and the prices `ρ` of the substitute products: increasing in `q` and in `ρ`,
supermodular in `(p, q)`, and with increasing differences in `((p, q), ρ)`. The prices `p` are at
least the unit cost `c`. -/
structure SubstituteProducts : Prop where
  price_ge : ∀ p ∈ P, c ≤ p
  mono_quality : ∀ p ∈ P, ∀ ρ ∈ R, MonotoneOn (fun q => μ p q ρ) Q
  mono_others : ∀ p ∈ P, ∀ q ∈ Q, MonotoneOn (fun ρ => μ p q ρ) R
  super : ∀ ρ ∈ R, SupermodularOn (fun y : ℝ × ℝ => μ y.1 y.2 ρ) (P ×ˢ Q)
  increasing_diff : IncreasingDiffOn (fun (y : ℝ × ℝ) ρ => μ y.1 y.2 ρ) ((P ×ˢ Q) ×ˢ R)

/-- **Example 3.3.6** (Topkis, p. 116): the optimal price and quality `(p, q)` increase with the
prices `ρ` of the substitute products, and with the sets of feasible prices and qualities. The cost
`k(q)` of quality is arbitrary. -/
theorem example_3_3_6 {τ : Type*} [Lattice τ] {c : ℝ} {μ : ℝ → ℝ → τ → ℝ} {k : ℝ → ℝ} {P Q : Set ℝ}
    {R : Set τ} (h : SubstituteProducts c μ P Q R) {P₁ P₂ Q₁ Q₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) (hQ₁ : Q₁ ⊆ Q) (hQ₂ : Q₂ ⊆ Q) (hQ : InducedLE Q₁ Q₂)
    {ρ₁ ρ₂ : τ} (h₁ : ρ₁ ∈ R) (h₂ : ρ₂ ∈ R) (h12 : ρ₁ ≤ ρ₂) :
    InducedLE
      (argmaxOn (fun y : ℝ × ℝ => profitVariablePrice c μ (fun q _ => k q) y.1 y.2 ρ₁) (P₁ ×ˢ Q₁))
      (argmaxOn (fun y : ℝ × ℝ => profitVariablePrice c μ (fun q _ => k q) y.1 y.2 ρ₂)
        (P₂ ×ˢ Q₂)) := by
  have hs : ∀ S : Set ℝ, IsSublattice S := fun S => LinearOrder.isSublattice S
  refine theorem_3_3_3_c_price (hs Q) (fun R' hR' hc => ?_) hP₁ hP₂ hP hQ₁ hQ₂ hQ h₁ h₂ h12
  have h1 := (claim_3_3_chain_convention ((hs P).prod (hs Q))).2 ⟨h.super, h.increasing_diff⟩ R'
    hR' hc
  exact
    { price_ge := h.price_ge
      demand_mono := fun p hp y hy z hz hyz =>
        (h.mono_quality p hp _ (hR' hy.2) hy.1 hz.1 hyz.1).trans
          (h.mono_others p hp _ hz.1 (hR' hy.2) (hR' hz.2) hyz.2)
      demand_super := fun y hy z hz => h1 (x := ((y.1, y.2.1), y.2.2)) ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩
        (y := ((z.1, z.2.1), z.2.2)) ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
      other_sub := submodularOn_iff.2 fun y _ z _ =>
        ((example_2_6_2_a k Set.univ).2 (Set.mem_univ y.1) (Set.mem_univ z.1) |>
          fun h => by simp only [Prod.fst_sup, Prod.fst_inf]; linarith) }

/-- **An instance of Example 3.3.6**, with one substitute product: demand
`10 - 2 p + p q + ρ (p + q) / 4` for prices in `[1, 2]`, and `q` and `ρ` in `[0, 1]`. -/
theorem example_3_3_6_instance :
    SubstituteProducts 1 (fun p q ρ : ℝ => 10 - 2 * p + p * q + ρ * (p + q) / 4) (Set.Icc 1 2)
      (Set.Icc 0 1) (Set.Icc 0 1) where
  price_ge p hp := hp.1
  mono_quality p hp ρ hρ q _ r _ h := by
    simp only
    nlinarith [mul_nonneg (zero_le_one.trans hp.1) (sub_nonneg.2 h),
      mul_nonneg hρ.1 (sub_nonneg.2 h)]
  mono_others p hp q hq ρ _ σ _ h := by
    simp only
    nlinarith [mul_nonneg (add_nonneg (zero_le_one.trans hp.1) hq.1) (sub_nonneg.2 h)]
  super ρ _ := by
    rintro ⟨p, q⟩ - ⟨r, s⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total p r with h | h <;> rcases le_total q s with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  increasing_diff := by
    rintro ⟨p, q⟩ ⟨r, s⟩ ρ σ ⟨h1, h2⟩ h3 - - - -
    simp only at *
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

/-! ### Example 3.3.8: technology and knowledge over time -/

/-- The profit of **Example 3.3.8** (Topkis, p. 118) in one period: the price `p`, the technology
`θ`, the knowledge `η` and the previous technology `ϑ`. -/
def technologyProfit (μ : ℝ → ℝ) (c k : ℝ → ℝ → ℝ → ℝ) (p θ : ℝ) (s : ℝ × ℝ) : ℝ :=
  p * μ p - c (μ p) θ s.1 - k θ s.1 s.2

/-- The profit of Example 3.3.8 is the profit (3.3.7) of Example 3.3.7. -/
theorem example_3_3_8_profit (μ : ℝ → ℝ) (c k : ℝ → ℝ → ℝ → ℝ) (p θ : ℝ) (s : ℝ × ℝ) :
    technologyProfit μ c k p θ s =
      profitPriceDemand μ (fun z θ s => c z θ s.1) (fun θ s => k θ s.1 s.2) p θ s := rfl

variable (μ : ℝ → ℝ) (c k : ℝ → ℝ → ℝ → ℝ) (Z P Θ : Set ℝ) (S : Set (ℝ × ℝ)) in
/-- The hypotheses of **Example 3.3.8** (Topkis, p. 118): demand is decreasing in the price, the
production cost `c(z, θ, η)` is submodular, and the cost `k(θ, η, ϑ)` of technology has decreasing
differences in `(θ, (η, ϑ))`. The set `S` contains the parameters `(η, ϑ)`. -/
structure TechnologyConditions : Prop where
  demand_mem : ∀ p ∈ P, μ p ∈ Z
  demand_anti : AntitoneOn μ P
  cost_sub : SubmodularOn (fun q : ℝ × ℝ × ℝ => c q.1 q.2.1 q.2.2) (Z ×ˢ Θ ×ˢ (Prod.fst '' S))
  other_diff : DecreasingDiffOn (fun θ (s : ℝ × ℝ) => k θ s.1 s.2) (Θ ×ˢ S)

/-- **Example 3.3.8, one period** (Topkis, p. 118): the optimal price decreases and the optimal
technology increases with the knowledge `η`, with the previous technology `ϑ`, and with the set of
feasible technologies. That is, the set of optimal `(-p, θ)` is increasing; it also increases with
the set of the feasible `-p`. -/
theorem example_3_3_8 {μ : ℝ → ℝ} {c k : ℝ → ℝ → ℝ → ℝ} {Z P Θ : Set ℝ} {S : Set (ℝ × ℝ)}
    (h : TechnologyConditions μ c k Z P Θ S) {P₁ P₂ Θ₁ Θ₂ : Set ℝ} (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P)
    (hP : InducedLE (-P₁) (-P₂)) (hΘ₁ : Θ₁ ⊆ Θ) (hΘ₂ : Θ₂ ⊆ Θ) (hΘ : InducedLE Θ₁ Θ₂)
    {s₁ s₂ : ℝ × ℝ} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (h12 : s₁ ≤ s₂) :
    InducedLE (argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2 s₁) ((-P₁) ×ˢ Θ₁))
      (argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2 s₂) ((-P₂) ×ˢ Θ₂)) := by
  refine problems_inducedLE (firm_inducedLE_prod hP hΘ) ?_
  rintro ⟨u, a⟩ ⟨hu, ha⟩ ⟨v, b⟩ ⟨hv, hb⟩
  simp only at hu ha hv hb
  have hu' : -u ∈ P := hP₁ hu
  have hv' : -v ∈ P := hP₂ hv
  have h3 := submodularOn_iff.1 h.cost_sub (x := (μ (-u), a, s₁.1))
    ⟨h.demand_mem _ hu', hΘ₁ ha, ⟨s₁, h₁, rfl⟩⟩ (y := (μ (-v), b, s₂.1))
    ⟨h.demand_mem _ hv', hΘ₂ hb, ⟨s₂, h₂, rfl⟩⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h12.1, inf_eq_left.2 h12.1] at h3
  have h4 : k (a ⊓ b) s₁.1 s₁.2 + k (a ⊔ b) s₂.1 s₂.2 ≤ k a s₁.1 s₁.2 + k b s₂.1 s₂.2 := by
    rcases le_total a b with h5 | h5
    · rw [sup_eq_right.2 h5, inf_eq_left.2 h5]
    · rw [sup_eq_left.2 h5, inf_eq_right.2 h5]
      have := decreasingDiffOn_iff.1 h.other_diff h5 h12 ⟨hΘ₂ hb, h₁⟩ ⟨hΘ₁ ha, h₁⟩ ⟨hΘ₂ hb, h₂⟩
        ⟨hΘ₁ ha, h₂⟩
      linarith
  have key : technologyProfit μ c k (-u) a s₁ + technologyProfit μ c k (-v) b s₂ ≤
      technologyProfit μ c k (-(u ⊓ v)) (a ⊓ b) s₁ +
        technologyProfit μ c k (-(u ⊔ v)) (a ⊔ b) s₂ := by
    simp only [technologyProfit]
    rcases le_total u v with h5 | h5
    · have h6 := h.demand_anti hv' hu' (neg_le_neg h5)
      rw [sup_eq_right.2 h6, inf_eq_left.2 h6] at h3
      rw [sup_eq_right.2 h5, inf_eq_left.2 h5]
      linarith
    · have h6 := h.demand_anti hu' hv' (neg_le_neg h5)
      rw [sup_eq_left.2 h6, inf_eq_right.2 h6] at h3
      rw [sup_eq_left.2 h5, inf_eq_right.2 h5]
      linarith
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  exact ⟨fun h5 => by linarith, fun h5 => by linarith⟩

/-- **The momentum property** (Topkis, p. 118), from the monotonicity of the chosen decisions. In
period `n` the parameters are `(η n, ϑ n)`, the decisions are `(p n, θ n)`; the previous technology
is `ϑ (n + 1) = θ n` and knowledge is `η (n + 1) = g(η n, θ n, p n)`, with `g` increasing in
`(η, θ, -p)`. -/
theorem momentum_of_monotone {p θ η ϑ : ℕ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ ⦃a a' b b' r r'⦄, a ≤ a' → b ≤ b' → r' ≤ r → g a b r ≤ g a' b' r')
    (hη : ∀ n, η (n + 1) = g (η n) (θ n) (p n)) (hϑ : ∀ n, ϑ (n + 1) = θ n)
    (hmono : ∀ n, η n ≤ η (n + 1) → ϑ n ≤ ϑ (n + 1) → p (n + 1) ≤ p n ∧ θ n ≤ θ (n + 1)) {n₀ : ℕ}
    (h1 : η n₀ ≤ η (n₀ + 1)) (h2 : ϑ n₀ ≤ ϑ (n₀ + 1)) :
    ∀ n, n₀ ≤ n → p (n + 1) ≤ p n ∧ θ n ≤ θ (n + 1) ∧ η n ≤ η (n + 1) ∧ ϑ n ≤ ϑ (n + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h3, h4⟩ := hmono n₀ h1 h2
    exact ⟨h3, h4, h1, h2⟩
  | succ n _ ih =>
    obtain ⟨h3, h4, h5, h6⟩ := ih
    have h7 : η (n + 1) ≤ η (n + 1 + 1) := by
      rw [hη (n + 1), hη n, ← hη n]
      calc η (n + 1) = g (η n) (θ n) (p n) := hη n
        _ ≤ _ := hg h5 h4 h3
    have h8 : ϑ (n + 1) ≤ ϑ (n + 1 + 1) := by
      rw [hϑ (n + 1), hϑ n]
      exact h4
    obtain ⟨h9, h10⟩ := hmono (n + 1) h7 h8
    exact ⟨h9, h10, h7, h8⟩

/-- **Example 3.3.8, the momentum property** (Topkis, p. 118). Each period has a unique optimal
solution. If from one period to the next knowledge and the previous technology have increased once,
then from then on the price decreases, and technology, knowledge, the previous technology, and sales
increase, from each period to the next. -/
theorem example_3_3_8_momentum {μ : ℝ → ℝ} {c k : ℝ → ℝ → ℝ → ℝ} {Z P Θ : Set ℝ} {S : Set (ℝ × ℝ)}
    (h : TechnologyConditions μ c k Z P Θ S) {p θ η ϑ : ℕ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ ⦃a a' b b' r r'⦄, a ≤ a' → b ≤ b' → r' ≤ r → g a b r ≤ g a' b' r')
    (hS : ∀ n, (η n, ϑ n) ∈ S) (hη : ∀ n, η (n + 1) = g (η n) (θ n) (p n))
    (hϑ : ∀ n, ϑ (n + 1) = θ n)
    (hopt : ∀ n, argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2 (η n, ϑ n))
      ((-P) ×ˢ Θ) = {(-p n, θ n)}) {n₀ : ℕ}
    (h1 : η n₀ ≤ η (n₀ + 1)) (h2 : ϑ n₀ ≤ ϑ (n₀ + 1)) :
    ∀ n, n₀ ≤ n → (p (n + 1) ≤ p n ∧ θ n ≤ θ (n + 1) ∧ η n ≤ η (n + 1) ∧ ϑ n ≤ ϑ (n + 1)) ∧
      μ (p n) ≤ μ (p (n + 1)) := by
  have hself : ∀ A : Set ℝ, InducedLE A A := fun A =>
    inducedLE_self_iff.2 (LinearOrder.isSublattice A)
  have h3 := momentum_of_monotone hg hη hϑ (fun n h3 h4 => by
    have h5 := example_3_3_8 h subset_rfl subset_rfl (hself _) subset_rfl subset_rfl (hself _)
      (hS n) (hS (n + 1)) ⟨h3, h4⟩
    rw [hopt, hopt, claim_2_4_singleton] at h5
    exact ⟨neg_le_neg_iff.1 h5.1, h5.2⟩) h1 h2
  have hp : ∀ n, p n ∈ P := fun n => by
    have h4 : (-p n, θ n) ∈ argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2
        (η n, ϑ n)) ((-P) ×ˢ Θ) := by
      rw [hopt n]
      exact Set.mem_singleton _
    have h5 : - -p n ∈ P := h4.1.1
    rwa [neg_neg] at h5
  exact fun n hn => ⟨h3 n hn, h.demand_anti (hp _) (hp _) (h3 n hn).1⟩

/-- **The momentum property without uniqueness** (Topkis, p. 118, the remark in parentheses): it is
enough that in each period the firm selects the greatest optimal `(-p, θ)`, or in each period the
least one. -/
theorem example_3_3_8_momentum_selection {μ : ℝ → ℝ} {c k : ℝ → ℝ → ℝ → ℝ} {Z P Θ : Set ℝ}
    {S : Set (ℝ × ℝ)} (h : TechnologyConditions μ c k Z P Θ S) {p θ η ϑ : ℕ → ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ ⦃a a' b b' r r'⦄, a ≤ a' → b ≤ b' → r' ≤ r → g a b r ≤ g a' b' r')
    (hS : ∀ n, (η n, ϑ n) ∈ S) (hη : ∀ n, η (n + 1) = g (η n) (θ n) (p n))
    (hϑ : ∀ n, ϑ (n + 1) = θ n)
    (hopt : (∀ n, IsGreatest (argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2
        (η n, ϑ n)) ((-P) ×ˢ Θ)) (-p n, θ n)) ∨
      ∀ n, IsLeast (argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2
        (η n, ϑ n)) ((-P) ×ˢ Θ)) (-p n, θ n)) {n₀ : ℕ}
    (h1 : η n₀ ≤ η (n₀ + 1)) (h2 : ϑ n₀ ≤ ϑ (n₀ + 1)) :
    ∀ n, n₀ ≤ n → p (n + 1) ≤ p n ∧ θ n ≤ θ (n + 1) ∧ η n ≤ η (n + 1) ∧ ϑ n ≤ ϑ (n + 1) := by
  have hself : ∀ A : Set ℝ, InducedLE A A := fun A =>
    inducedLE_self_iff.2 (LinearOrder.isSublattice A)
  refine momentum_of_monotone hg hη hϑ (fun n h3 h4 => ?_) h1 h2
  have h5 := example_3_3_8 h subset_rfl subset_rfl (hself _) subset_rfl subset_rfl (hself _)
    (hS n) (hS (n + 1)) ⟨h3, h4⟩
  have h6 : (-p n, θ n) ≤ (-p (n + 1), θ (n + 1)) := by
    rcases hopt with h6 | h6
    · exact extremes_greatest_le h5 (h6 n) (h6 (n + 1))
    · exact extremes_least_le h5 (h6 n) (h6 (n + 1))
  exact ⟨neg_le_neg_iff.1 h6.1, h6.2⟩

/-- **An instance of Example 3.3.8**: demand `4 - p` for prices in `[0, 4]`, production cost
`z - θ η`, cost of technology `θ² - θ ϑ` for `θ ≥ 0`. -/
theorem example_3_3_8_instance :
    TechnologyConditions (fun p => 4 - p) (fun z θ η => z - θ * η) (fun θ _ ϑ => θ ^ 2 - θ * ϑ)
      (Set.Ici 0) (Set.Icc 0 4) (Set.Ici 0) (Set.Ici 0 ×ˢ Set.Ici 0) where
  demand_mem p hp := by
    simp only [Set.mem_Ici]
    linarith [hp.2]
  demand_anti p _ r _ h := by
    simp only
    linarith
  cost_sub := by
    rw [submodularOn_iff]
    rintro ⟨z, a, s⟩ - ⟨w, b, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h0 := max_add_min z w
    rcases le_total a b with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  other_diff := by
    rw [decreasingDiffOn_iff]
    rintro a b ⟨s, s'⟩ ⟨t, t'⟩ h ⟨-, h'⟩ - - - -
    simp only at *
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-- The knowledge and the previous technology in the path of
`example_3_3_8_momentum_instance`. -/
noncomputable def momentumPath (n : ℕ) : ℝ × ℝ :=
  Nat.rec (1, 0) (fun _ s => (s.1 + (s.1 + s.2) / 2, (s.1 + s.2) / 2)) n

/-- **A path that satisfies the hypotheses of the momentum property**, for the data of
`example_3_3_8_instance` and knowledge `g(η, θ, p) = η + θ`: the unique optimum is `p = 5/2` and
`θ = (η + ϑ) / 2`, and the path starts at `η = 1` and `ϑ = 0`. -/
theorem example_3_3_8_momentum_instance :
    (∀ n, momentumPath n ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
      (∀ n, argmaxOn (fun y : ℝ × ℝ => technologyProfit (fun p => 4 - p) (fun z θ η => z - θ * η)
        (fun θ _ ϑ => θ ^ 2 - θ * ϑ) (-y.1) y.2 (momentumPath n)) ((-Set.Icc 0 4) ×ˢ Set.Ici 0) =
          {(-(5 / 2), ((momentumPath n).1 + (momentumPath n).2) / 2)}) ∧
      (∀ n, (momentumPath (n + 1)).1 =
        (momentumPath n).1 + ((momentumPath n).1 + (momentumPath n).2) / 2) ∧
      (∀ n, (momentumPath (n + 1)).2 = ((momentumPath n).1 + (momentumPath n).2) / 2) ∧
      (momentumPath 0).1 < (momentumPath 1).1 ∧ (momentumPath 0).2 < (momentumPath 1).2 := by
  have h0 : ∀ n, 0 ≤ (momentumPath n).1 ∧ 0 ≤ (momentumPath n).2 := by
    intro n
    induction n with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      exact ⟨by change 0 ≤ (momentumPath n).1 + ((momentumPath n).1 + (momentumPath n).2) / 2
                linarith,
        by change 0 ≤ ((momentumPath n).1 + (momentumPath n).2) / 2
           linarith⟩
  refine ⟨h0, fun n => ?_, fun n => rfl, fun n => rfl, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h0 n
    generalize (momentumPath n) = s at h1 h2 ⊢
    have hid : ∀ y : ℝ × ℝ, technologyProfit (fun p => 4 - p) (fun z θ η => z - θ * η)
        (fun θ _ ϑ => θ ^ 2 - θ * ϑ) (-y.1) y.2 s =
          9 / 4 + ((s.1 + s.2) / 2) ^ 2 - (y.1 + 5 / 2) ^ 2 - (y.2 - (s.1 + s.2) / 2) ^ 2 := by
      intro y
      simp only [technologyProfit]
      ring
    have hm : ((-(5 / 2), (s.1 + s.2) / 2) : ℝ × ℝ) ∈ (-Set.Icc (0 : ℝ) 4) ×ˢ Set.Ici (0 : ℝ) := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_neg, neg_neg]
        constructor <;> norm_num
      · simp only [Set.mem_Ici]
        linarith
    ext y
    simp only [mem_argmaxOn, hid, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h3⟩
      have h4 := h3 _ hm
      simp only [neg_add_cancel, sub_self] at h4
      have h5 : (y.1 + 5 / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (y.1 + 5 / 2), sq_nonneg (y.2 - (s.1 + s.2) / 2)]
      have h6 : (y.2 - (s.1 + s.2) / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (y.1 + 5 / 2), sq_nonneg (y.2 - (s.1 + s.2) / 2)]
      have h7 := pow_eq_zero_iff (two_ne_zero) |>.1 h5
      have h8 := pow_eq_zero_iff (two_ne_zero) |>.1 h6
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
    · rintro rfl
      refine ⟨hm, fun z _ => ?_⟩
      simp only [neg_add_cancel, sub_self]
      nlinarith [sq_nonneg (z.1 + 5 / 2), sq_nonneg (z.2 - (s.1 + s.2) / 2)]
  · change (1 : ℝ) < 1 + (1 + 0) / 2
    norm_num
  · change (0 : ℝ) < (1 + 0) / 2
    norm_num

/-! ### The remark on Milgrom and Shannon -/

/-- For a convex cost, the comparison of two prices passes from the demands `b ≤ a` (at the high
price `H` and at the low price `L`) to demands `b' ≤ a'` that are larger, with a larger ratio
`b' / a'`. -/
theorem demand_single_crossing {Z : Set ℝ} {c : ℝ → ℝ} (hc : ConvexOn ℝ Z c) {H L a b a' b' : ℝ}
    (hHL : L < H) (hb : b ∈ Z) (ha : a ∈ Z) (hb' : b' ∈ Z) (ha' : a' ∈ Z) (h0 : 0 < a)
    (hba : b ≤ a) (hba' : b' ≤ a') (haa : a ≤ a') (hbb : b ≤ b') (hlog : b * a' ≤ b' * a) :
    (L * a - c a ≤ H * b - c b → L * a' - c a' ≤ H * b' - c b') ∧
      (L * a - c a < H * b - c b → L * a' - c a' < H * b' - c b') := by
  have h0' : 0 < a' := h0.trans_le haa
  rcases hba'.eq_or_lt with h1 | h1
  · rw [h1]
    have := mul_lt_mul_of_pos_right hHL h0'
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have h2 : b < a := by
    rcases hba.eq_or_lt with h2 | h2
    · rw [h2] at hlog
      nlinarith
    · exact h2
  have h3 := hc.secant_mono hb ha ha' h2.ne' (h2.trans_le haa).ne' haa
  have h4 := hc.secant_mono ha' hb hb' (h2.trans_le haa).ne h1.ne hbb
  set m := (c a - c b) / (a - b) with hm
  have h5 : c a - c b = m * (a - b) := by
    rw [hm, div_mul_cancel₀ _ (sub_pos.2 h2).ne']
  have h6 : (c b - c a') / (b - a') = (c a' - c b) / (a' - b) := by
    rw [← neg_sub (c a'), ← neg_sub a', neg_div_neg_eq]
  have h7 : (c b' - c a') / (b' - a') = (c a' - c b') / (a' - b') := by
    rw [← neg_sub (c a'), ← neg_sub a', neg_div_neg_eq]
  rw [h6, h7] at h4
  have h8 := (le_div_iff₀ (sub_pos.2 h1)).1 (h3.trans h4)
  have key : a' * (H * b - c b - (L * a - c a)) ≤ a * (H * b' - c b' - (L * a' - c a')) ∨
      0 < a * (H * b' - c b' - (L * a' - c a')) := by
    have h9 : a * ((H - m) * b' + (m - L) * a') ≤ a * (H * b' - c b' - (L * a' - c a')) :=
      mul_le_mul_of_nonneg_left (by linarith) h0.le
    rcases le_total m H with h10 | h10
    · left
      have h11 := mul_le_mul_of_nonneg_left hlog (sub_nonneg.2 h10)
      have h12 : a' * (H * b - c b - (L * a - c a)) =
          (H - m) * (b * a') + (m - L) * (a * a') := by
        linear_combination a' * h5
      rw [h12]
      nlinarith
    · right
      have h11 := mul_nonneg (sub_nonneg.2 h10) (sub_nonneg.2 hba')
      have h12 : 0 < a * ((H - L) * a') := mul_pos h0 (mul_pos (sub_pos.2 hHL) h0')
      have h13 : a * ((H - L) * a') ≤ a * ((H - m) * b' + (m - L) * a') :=
        mul_le_mul_of_nonneg_left (by linarith) h0.le
      linarith
  constructor
  · intro h9
    have h10 : 0 ≤ a * (H * b' - c b' - (L * a' - c a')) := by
      rcases key with h11 | h11
      · exact (mul_nonneg h0'.le (sub_nonneg.2 h9)).trans h11
      · exact h11.le
    linarith [nonneg_of_mul_nonneg_right h10 h0]
  · intro h9
    have h10 : 0 < a * (H * b' - c b' - (L * a' - c a')) := by
      rcases key with h11 | h11
      · exact (mul_pos h0' (sub_pos.2 h9)).trans_le h11
      · exact h11
    linarith [pos_of_mul_pos_right h10 h0.le]

/-- **The result of Milgrom and Shannon (1994) quoted on p. 120 of Topkis**: let demand `μ(p, y)` be
positive, decreasing in the price, increasing in `y` and log-supermodular in `(p, y)`, with `y` in a
chain, and let the production cost `c(z)` be a convex function of the level of production alone.
Then the set of optimal prices is increasing in `y` and in the set of prices. Unlike in
Theorem 3.3.5, `p z - c(z)` need not be increasing in `z`. -/
theorem claim_3_3_milgrom_shannon {β : Type*} [Lattice β] {μ : ℝ → β → ℝ} {c : ℝ → ℝ}
    {Z P : Set ℝ} {Y : Set β} (hμZ : ∀ p ∈ P, ∀ y ∈ Y, μ p y ∈ Z) (hc : ConvexOn ℝ Z c)
    (ha : ∀ y ∈ Y, AntitoneOn (fun p => μ p y) P) (hm : ∀ p ∈ P, MonotoneOn (μ p) Y)
    (hlog : LogSupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y)) (hY : IsSublattice Y)
    {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {y₁ y₂ : β}
    (h₁ : y₁ ∈ Y) (h₂ : y₂ ∈ Y) (h12 : y₁ ≤ y₂) :
    InducedLE (argmaxOn (fun p => p * μ p y₁ - c (μ p y₁)) P₁)
      (argmaxOn (fun p => p * μ p y₂ - c (μ p y₂)) P₂) := by
  refine problems_inducedLE hP fun p hp r hr => ?_
  rcases le_total p r with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
  · rw [inf_eq_right.2 h, sup_eq_left.2 h]
    rcases h.eq_or_lt with rfl | h
    · exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
    have hp := hP₁ hp
    have hr := hP₂ hr
    obtain ⟨hpos, h3⟩ :=
      (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice P).prod hY)).1 hlog
    have h4 := h3 (x := (p, y₁)) ⟨hp, h₁⟩ (y := (r, y₂)) ⟨hr, h₂⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h.le, inf_eq_right.2 h.le,
      sup_eq_right.2 h12, inf_eq_left.2 h12] at h4
    exact demand_single_crossing hc h (hμZ p hp y₁ h₁) (hμZ r hr y₁ h₁) (hμZ p hp y₂ h₂)
      (hμZ r hr y₂ h₂) (hpos (r, y₁) ⟨hr, h₁⟩) (ha y₁ h₁ hr hp h.le) (ha y₂ h₂ hr hp h.le)
      (hm r hr h₁ h₂ h12) (hm p hp h₁ h₂ h12) h4

/-- **Log-supermodularity is the weaker assumption** (Topkis, p. 120): a positive demand that is
decreasing in the price, increasing in `y` and supermodular in `(p, y)`, with `y` in a chain, is
log-supermodular in `(p, y)`. -/
theorem claim_3_3_log_weaker {β : Type*} [Lattice β] {μ : ℝ → β → ℝ} {P : Set ℝ} {Y : Set β}
    (hY : IsChain (· ≤ ·) Y) (hpos : ∀ p ∈ P, ∀ y ∈ Y, 0 < μ p y)
    (ha : ∀ y ∈ Y, AntitoneOn (fun p => μ p y) P) (hm : ∀ p ∈ P, MonotoneOn (μ p) Y)
    (hs : SupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y)) :
    LogSupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y) := by
  refine (claim_2_6_logSupermodular_iff
    ((LinearOrder.isSublattice P).prod (firm_chain_isSublattice hY))).2
    ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
  have key : ∀ p ∈ P, ∀ r ∈ P, ∀ v ∈ Y, ∀ w ∈ Y, r ≤ p → v ≤ w →
      μ p v * μ r w ≤ μ p w * μ r v := by
    intro p hp r hr v hv w hw h h'
    have h1 := hs (x := (p, v)) ⟨hp, hv⟩ (y := (r, w)) ⟨hr, hw⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h'] at h1
    have h2 := hm p hp hv hw h'
    have h3 := ha w hw hr hp h
    simp only at h3
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
      mul_nonneg (hpos p hp w hw).le (sub_nonneg.2 h1)]
  rintro ⟨p, v⟩ ⟨hp, hv⟩ ⟨r, w⟩ ⟨hr, hw⟩
  simp only at hp hv hr hw
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total p r with h | h <;> rcases hY.total hv hw with h' | h' <;>
    simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h']
  · exact (mul_comm _ _).le
  · rw [mul_comm]
    exact key r hr p hp w hw v hv h h'
  · exact key p hp r hr v hv w hw h h'
  · exact le_rfl

/-- The converse of `claim_3_3_log_weaker` fails: on `{0, 1}²` the demand `(1 + y) / (1 + p)` is
positive, decreasing in `p`, increasing in `y` and log-supermodular, but not supermodular. -/
theorem claim_3_3_log_strictly_weaker :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + y) / (1 + p)) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, AntitoneOn (fun p : ℝ => (1 + y) / (1 + p)) (Set.Icc 0 1)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun y : ℝ => (1 + y) / (1 + p)) (Set.Icc 0 1)) ∧
      LogSupermodularOn (fun q : ℝ × ℝ => (1 + q.2) / (1 + q.1)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ¬ SupermodularOn (fun q : ℝ × ℝ => (1 + q.2) / (1 + q.1)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hpos : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + y) / (1 + p) :=
    fun p hp y hy => div_pos (by linarith [hy.1]) (by linarith [hp.1])
  refine ⟨hpos, fun y hy p hp r _ h => ?_, fun p hp y _ z _ h => ?_, ?_, fun h => ?_⟩
  · exact div_le_div_of_nonneg_left (by linarith [hy.1]) (by linarith [hp.1]) (by linarith)
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith [hp.1])
  · refine (claim_2_6_logSupermodular_iff
      ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _))).2
      ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
    rintro ⟨p, v⟩ - ⟨r, w⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    apply le_of_eq
    rcases le_total p r with h | h <;> rcases le_total v w with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      ring
  · have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h1 := h (x := (1, 0)) ⟨m1, m0⟩ (y := (0, 1)) ⟨m0, m1⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 (zero_le_one' ℝ),
      sup_eq_right.2 (zero_le_one' ℝ), inf_eq_left.2 (zero_le_one' ℝ),
      inf_eq_right.2 (zero_le_one' ℝ)] at h1
    norm_num at h1

/-! ### Example 3.3.10: price and quality -/

variable (μ c : ℝ → ℝ → ℝ) (Z P Q : Set ℝ) in
/-- The hypotheses of **Example 3.3.10** (Topkis, pp. 120-121) on the demand `μ(p, q)` at the price
`p` and the quality `q`, and on the production cost `c(z, q)`. -/
structure QualityConditions : Prop where
  convex_levels : Convex ℝ Z
  demand_mem : ∀ p ∈ P, ∀ q ∈ Q, μ p q ∈ Z
  demand_anti : ∀ q ∈ Q, AntitoneOn (fun p => μ p q) P
  demand_mono : ∀ p ∈ P, MonotoneOn (μ p) Q
  demand_super : SupermodularOn (fun y : ℝ × ℝ => μ y.1 y.2) (P ×ˢ Q)
  margin_mono : ∀ p ∈ P, ∀ q ∈ Q, MonotoneOn (fun z => p * z - c z q) Z
  cost_convex : ∀ q ∈ Q, ConvexOn ℝ Z fun z => c z q
  cost_super : SupermodularOn (fun y : ℝ × ℝ => c y.1 y.2) (Z ×ˢ Q)

/-- The model of Example 3.3.10 with a capital cost `k(q, t)` is a case of Example 3.3.9; there is
no decision `x`. -/
theorem QualityConditions.extraVariable {μ c : ℝ → ℝ → ℝ} {Z P Q T : Set ℝ} {k : ℝ → ℝ → ℝ}
    (h : QualityConditions μ c Z P Q)
    (hk : SubmodularOn (fun y : ℝ × ℝ => k y.1 y.2) (Q ×ˢ T)) :
    ExtraVariableConditions μ c (fun q (_ : Unit) t => k q t) Z P Q Set.univ T where
  chain := fun _ _ _ _ _ => le_total _ _
  convex_levels := h.convex_levels
  demand_mem := h.demand_mem
  demand_anti := h.demand_anti
  demand_mono := h.demand_mono
  demand_super := h.demand_super
  margin_mono := h.margin_mono
  cost_convex := h.cost_convex
  cost_super := h.cost_super
  other_sub := fun y hy z hz => hk (x := (y.1, y.2.2)) ⟨hy.1, hy.2.2⟩ (y := (z.1, z.2.2))
    ⟨hz.1, hz.2.2⟩

/-- **Example 3.3.10, third version** (Topkis, p. 121): if price and quality are decision variables,
and the capital cost `k(q, t)` of quality `q` at time `t` is submodular, then the set of optimal
`(p, q)` is increasing in time, and in the sets of prices and qualities. -/
theorem example_3_3_10_time {μ c : ℝ → ℝ → ℝ} {Z P Q T : Set ℝ} {k : ℝ → ℝ → ℝ}
    (h : QualityConditions μ c Z P Q) (hk : SubmodularOn (fun y : ℝ × ℝ => k y.1 y.2) (Q ×ˢ T))
    {P₁ P₂ Q₁ Q₂ : Set ℝ} (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) (hQ₁ : Q₁ ⊆ Q)
    (hQ₂ : Q₂ ⊆ Q) (hQ : InducedLE Q₁ Q₂) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun d : ℝ × ℝ => d.1 * μ d.1 d.2 - c (μ d.1 d.2) d.2 - k d.2 t₁)
        (P₁ ×ˢ Q₁))
      (argmaxOn (fun d : ℝ × ℝ => d.1 * μ d.1 d.2 - c (μ d.1 d.2) d.2 - k d.2 t₂)
        (P₂ ×ˢ Q₂)) :=
  firm_statics_argmax (X := P ×ˢ Q) (T := T)
    (F := fun (d : ℝ × ℝ) t => d.1 * μ d.1 d.2 - c (μ d.1 d.2) d.2 - k d.2 t)
    (fun y hy z hz => theorem_3_3_5_a (h.extraVariable hk) (x := (y.1.1, y.1.2, (), y.2))
      ⟨hy.1.1, hy.1.2, trivial, hy.2⟩ (y := (z.1.1, z.1.2, (), z.2))
      ⟨hz.1.1, hz.1.2, trivial, hz.2⟩)
    (Set.prod_mono hP₁ hQ₁) (Set.prod_mono hP₂ hQ₂) (firm_inducedLE_prod hP hQ) ht₁ ht₂ ht

/-- **Example 3.3.10, first version** (Topkis, p. 121): if quality is a parameter, the set of
optimal prices is increasing in the quality, and in the set of prices. -/
theorem example_3_3_10_price {μ c : ℝ → ℝ → ℝ} {Z P Q : Set ℝ} (h : QualityConditions μ c Z P Q)
    {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hq : q₁ ≤ q₂) :
    InducedLE (argmaxOn (fun p => p * μ p q₁ - c (μ p q₁) q₁) P₁)
      (argmaxOn (fun p => p * μ p q₂ - c (μ p q₂) q₂) P₂) := by
  have h1 := theorem_3_3_5_a (h.extraVariable (k := fun _ _ => 0) (T := {0}) fun _ _ _ _ => le_rfl)
  refine firm_statics_argmax (X := P) (T := Q) (F := fun p q => p * μ p q - c (μ p q) q)
    (fun y hy z hz => ?_) hP₁ hP₂ hP hq₁ hq₂ hq
  have h2 := h1 (x := (y.1, y.2, (), 0)) ⟨hy.1, hy.2, trivial, rfl⟩ (y := (z.1, z.2, (), 0))
    ⟨hz.1, hz.2, trivial, rfl⟩
  simpa [profitExtraVariable] using h2

/-- **Example 3.3.10, second version** (Topkis, p. 121): if the price is a parameter, the set of
optimal qualities is increasing in the price, and in the set of qualities. -/
theorem example_3_3_10_quality {μ c : ℝ → ℝ → ℝ} {Z P Q : Set ℝ} (h : QualityConditions μ c Z P Q)
    {Q₁ Q₂ : Set ℝ} (hQ₁ : Q₁ ⊆ Q) (hQ₂ : Q₂ ⊆ Q) (hQ : InducedLE Q₁ Q₂) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp : p₁ ≤ p₂) :
    InducedLE (argmaxOn (fun q => p₁ * μ p₁ q - c (μ p₁ q) q) Q₁)
      (argmaxOn (fun q => p₂ * μ p₂ q - c (μ p₂ q) q) Q₂) := by
  have h1 := theorem_3_3_5_a (h.extraVariable (k := fun _ _ => 0) (T := {0}) fun _ _ _ _ => le_rfl)
  refine firm_statics_argmax (X := Q) (T := P) (F := fun q p => p * μ p q - c (μ p q) q)
    (fun y hy z hz => ?_) hQ₁ hQ₂ hQ hp₁ hp₂ hp
  have h2 := h1 (x := (y.2, y.1, (), 0)) ⟨hy.2, hy.1, trivial, rfl⟩ (y := (z.2, z.1, (), 0))
    ⟨hz.2, hz.1, trivial, rfl⟩
  simpa [profitExtraVariable] using h2

/-- **An instance of Example 3.3.10**: the data of `extraVariable_instance`. -/
theorem example_3_3_10_instance :
    QualityConditions (fun p q => 5 - p + q) (fun z q => z ^ 2 / 4 + q * z) (Set.Icc 1 3)
      (Set.Icc 3 4) (Set.Icc 0 1) :=
  let h := extraVariable_instance
  ⟨h.convex_levels, h.demand_mem, h.demand_anti, h.demand_mono, h.demand_super, h.margin_mono,
    h.cost_convex, h.cost_super⟩

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The manufacturing firm with a constant price: Example 3.3.2 and Corollary 3.3.1

Topkis, *Supermodularity and Complementarity*, pp. 107-109; a version of the model of Milgrom and
Roberts (1990b).

The model has 14 variables. After the changes of sign on p. 108 they are the coordinates of a vector
`v : Fin 14 → ℝ`, in the order of the book:

`v = (η, q, α, σ, θ, γ, -r, -a, -b, -s, -w, -d, -e, τ)`.

Any subset `I` of the coordinates can be the decision variables; the others are parameters. The
vector with decision `x` and parameter `t` is `joinCoords I x t`, and `firmVectors I X T` is the set
of these vectors. The hypotheses are stated for the functions of `v`; on a sublattice of vectors
this is the same as to state them for the variables on which a function depends.

* `manufacturingProfit`: the profit (3.3.3) in the variables of the book.
* `ShrinkageConditions` and `shrinkage_supermodular`: the factor `δ(a + ω + b, τ)`, which is also
  used for Corollary 3.3.2.
* `ManufacturingConditions`, `corollary_3_3_1_a`, `_b`, `_c`, and `manufacturing_instance`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### Functions of the coordinates of a vector -/

/-- A function of one coordinate is a valuation. -/
theorem firm_coord_fun {ι : Type*} (f : ℝ → ℝ) (i : ι) (v w : ι → ℝ) :
    f ((v ⊔ w) i) + f ((v ⊓ w) i) = f (v i) + f (w i) := by
  rw [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (v i) (w i) with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- The product of two coordinates is supermodular. -/
theorem firm_coord_mul {ι : Type*} (i j : ι) (v w : ι → ℝ) :
    v i * v j + w i * w j ≤ (v ⊔ w) i * (v ⊔ w) j + (v ⊓ w) i * (v ⊓ w) j := by
  simp only [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (v i) (w i) with h | h <;> rcases le_total (v j) (w j) with h' | h' <;>
    simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-! ### Decision variables and parameters -/

/-- The vectors whose coordinates in `I`, the decision, are in `X`, and whose other coordinates, the
parameter, are in `T`. -/
def firmVectors {ι : Type*} (I : Set ι) (X : Set (I → ℝ)) (T : Set (↥Iᶜ → ℝ)) : Set (ι → ℝ) :=
  {v | coordProj I v ∈ X ∧ coordProj Iᶜ v ∈ T}

/-- A decision in `X` and a parameter in `T` form a vector in `firmVectors I X T`. -/
theorem firmVectors_join {ι : Type*} {I : Set ι} {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)} {x : I → ℝ}
    {t : ↥Iᶜ → ℝ} (hx : x ∈ X) (ht : t ∈ T) : joinCoords I x t ∈ firmVectors I X T :=
  ⟨by rwa [coordProj_joinCoords], by rwa [coordProj_compl_joinCoords]⟩

/-- `firmVectors I X T` is a sublattice if `X` and `T` are. -/
theorem firmVectors_isSublattice {ι : Type*} {I : Set ι} {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)}
    (hX : IsSublattice X) (hT : IsSublattice T) : IsSublattice (firmVectors I X T) :=
  ⟨fun _ hv _ hw => ⟨hX.supClosed hv.1 hw.1, hT.supClosed hv.2 hw.2⟩,
    fun _ hv _ hw => ⟨hX.infClosed hv.1 hw.1, hT.infClosed hv.2 hw.2⟩⟩

/-- A smaller set of parameters gives a smaller set of vectors. -/
theorem firmVectors_mono {ι : Type*} {I : Set ι} {X : Set (I → ℝ)} {T T' : Set (↥Iᶜ → ℝ)}
    (h : T' ⊆ T) : firmVectors I X T' ⊆ firmVectors I X T := fun _ hv => ⟨hv.1, h hv.2⟩

/-- Joining is monotone. -/
theorem firmVectors_join_mono {ι : Type*} {I : Set ι} {x y : I → ℝ} {s t : ↥Iᶜ → ℝ} (h : x ≤ y)
    (h' : s ≤ t) : joinCoords I x s ≤ joinCoords I y t := by
  rw [← sup_eq_right, ← joinCoords_sup, sup_eq_right.2 h, sup_eq_right.2 h']

/-- A function that is supermodular in the vector is supermodular in the decision and the
parameter. -/
theorem firmVectors_supermodular {ι : Type*} {I : Set ι} {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)}
    {F : (ι → ℝ) → ℝ} (h : SupermodularOn F (firmVectors I X T)) :
    SupermodularOn (fun q : (I → ℝ) × (↥Iᶜ → ℝ) => F (joinCoords I q.1 q.2)) (X ×ˢ T) := by
  intro q hq r hr
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, joinCoords_sup, joinCoords_inf]
  exact h (firmVectors_join hq.1 hq.2) (firmVectors_join hr.1 hr.2)

/-- A box of vectors is of the form `firmVectors I X T`, for each choice `I` of the decision
variables. -/
theorem firmVectors_Icc {ι : Type*} (I : Set ι) (l u : ι → ℝ) :
    firmVectors I (Set.Icc (coordProj I l) (coordProj I u))
      (Set.Icc (coordProj Iᶜ l) (coordProj Iᶜ u)) = Set.Icc l u := by
  ext v
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases h : i ∈ I
    exacts [h1 ⟨i, h⟩, h3 ⟨i, h⟩, h2 ⟨i, h⟩, h4 ⟨i, h⟩]
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i => h1 i, fun i => h2 i⟩, ⟨fun i => h1 i, fun i => h2 i⟩⟩

/-! ### The shrinkage factor and the costs that do not depend on production -/

variable (δ : ℝ → ℝ → ℝ) (Ω : (Fin 14 → ℝ) → ℝ) (D : Set ℝ) (V : Set (Fin 14 → ℝ)) in
/-- The hypotheses on the shrinkage function `δ(z, τ)` and on the time `ω` to manufacture an order,
here a function `Ω` of the vector of variables (Topkis, p. 108). The delays are in the convex set
`D`. -/
structure ShrinkageConditions : Prop where
  convex_delays : Convex ℝ D
  delay_mem : ∀ v ∈ V, -v 7 + Ω v + -v 8 ∈ D
  delta_nonneg : ∀ z ∈ D, ∀ v ∈ V, 0 ≤ δ z (v 13)
  delta_anti : ∀ v ∈ V, AntitoneOn (fun z => δ z (v 13)) D
  delta_convex : ∀ v ∈ V, ConvexOn ℝ D fun z => δ z (v 13)
  delta_mono : ∀ z ∈ D, MonotoneOn (fun v : Fin 14 → ℝ => δ z (v 13)) V
  delta_sub : SubmodularOn (fun q : ℝ × (Fin 14 → ℝ) => δ q.1 (q.2 13)) (D ×ˢ V)
  omega_anti : AntitoneOn Ω V
  omega_sub : SubmodularOn Ω V

/-- The hypotheses on the shrinkage factor pass to subsets. -/
theorem ShrinkageConditions.mono {δ : ℝ → ℝ → ℝ} {Ω : (Fin 14 → ℝ) → ℝ} {D : Set ℝ}
    {V V' : Set (Fin 14 → ℝ)} (h : ShrinkageConditions δ Ω D V) (hV : V' ⊆ V) :
    ShrinkageConditions δ Ω D V' where
  convex_delays := h.convex_delays
  delay_mem v hv := h.delay_mem v (hV hv)
  delta_nonneg z hz v hv := h.delta_nonneg z hz v (hV hv)
  delta_anti v hv := h.delta_anti v (hV hv)
  delta_convex v hv := h.delta_convex v (hV hv)
  delta_mono z hz := (h.delta_mono z hz).mono hV
  delta_sub := h.delta_sub.mono (Set.prod_mono_right hV)
  omega_anti := h.omega_anti.mono hV
  omega_sub := h.omega_sub.mono hV

/-- **The shrinkage factor `δ(a + ω + b, τ)` is nonnegative, increasing and supermodular** in the
vector of variables: the last step of the proof of Corollary 3.3.1 (Topkis, p. 109). -/
theorem shrinkage_supermodular {δ : ℝ → ℝ → ℝ} {Ω : (Fin 14 → ℝ) → ℝ} {D : Set ℝ}
    {V : Set (Fin 14 → ℝ)} (hV : IsSublattice V) (h : ShrinkageConditions δ Ω D V) :
    (∀ v ∈ V, 0 ≤ δ (-v 7 + Ω v + -v 8) (v 13)) ∧
      MonotoneOn (fun v => δ (-v 7 + Ω v + -v 8) (v 13)) V ∧
      SupermodularOn (fun v => δ (-v 7 + Ω v + -v 8) (v 13)) V := by
  refine ⟨fun v hv => h.delta_nonneg _ (h.delay_mem v hv) v hv, fun v hv w hw hvw => ?_, ?_⟩
  · have h1 := h.omega_anti hv hw hvw
    have h2 : -w 7 + Ω w + -w 8 ≤ -v 7 + Ω v + -v 8 := by linarith [hvw 7, hvw 8]
    exact (h.delta_anti v hv (h.delay_mem w hw) (h.delay_mem v hv) h2).trans
      (h.delta_mono _ (h.delay_mem w hw) hv hw hvw)
  · have key := lemma_2_6_4_one (X := V) (f := fun v => v 7 - Ω v + v 8) (Z := Neg.neg ⁻¹' D)
      (g := fun y v => δ (-y) (v 13)) hV (fun v hv w hw hvw => ?_) (fun v hv w hw => ?_) ?_
      (fun v hv => ?_) ?_ (fun v hv y hy z hz hyz => ?_) fun v hv => ?_
    · refine key.congr hV fun v _ => ?_
      congr 1
      ring
    · simp only
      linarith [hvw 7, hvw 8, h.omega_anti hv hw hvw]
    · have h1 := submodularOn_iff.1 h.omega_sub hv hw
      have h2 := firm_coord_fun id 7 v w
      have h3 := firm_coord_fun id 8 v w
      simp only [id] at h2 h3
      simp only
      linarith
    · intro y hy z hz a b ha hb hab
      have h1 := h.convex_delays hy hz ha hb hab
      simp only [smul_eq_mul, Set.mem_preimage] at h1 ⊢
      convert h1 using 1
      ring
    · have h1 := h.delay_mem v hv
      simp only [Set.mem_preimage]
      convert h1 using 1
      ring
    · rintro ⟨y, v⟩ ⟨hy, hv⟩ ⟨z, w⟩ ⟨hz, hw⟩
      simp only [Set.mem_preimage] at hy hz hv hw
      have h1 := submodularOn_iff.1 h.delta_sub (x := (-y, w)) ⟨hy, hw⟩ (y := (-z, v)) ⟨hz, hv⟩
      have h2 := submodularOn_iff.1 h.delta_sub (x := (-y, v)) ⟨hy, hv⟩ (y := (-z, w)) ⟨hz, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply, Pi.inf_apply] at h1 h2 ⊢
      rcases le_total y z with h3 | h3 <;> rcases le_total (v 13) (w 13) with h4 | h4 <;>
        simp only [sup_eq_right.2 h3, inf_eq_left.2 h3, sup_eq_left.2 h3, inf_eq_right.2 h3,
          sup_eq_right.2 h4, inf_eq_left.2 h4, sup_eq_left.2 h4, inf_eq_right.2 h4,
          sup_eq_right.2 (neg_le_neg h3), inf_eq_left.2 (neg_le_neg h3),
          sup_eq_left.2 (neg_le_neg h3), inf_eq_right.2 (neg_le_neg h3)] at h1 h2 ⊢ <;>
        linarith
    · exact h.delta_anti v hv hz hy (neg_le_neg hyz)
    · refine ⟨?_, fun y hy z hz a b ha hb hab => ?_⟩
      · intro y hy z hz a b ha hb hab
        have h1 := h.convex_delays hy hz ha hb hab
        simp only [smul_eq_mul, Set.mem_preimage] at h1 ⊢
        convert h1 using 1
        ring
      · have h1 := (h.delta_convex v hv).2 hy hz ha hb hab
        simp only [smul_eq_mul] at h1 ⊢
        convert h1 using 2
        ring

/-- The cost that does not depend on production, `γ (s + w) + q (d + e) + κ + α + ψ`, is submodular
in the vector of variables if the capital cost `κ` and the cost `ψ` of servicing the market are,
here as functions `K` and `Ψ` of the vector. -/
theorem fixedCost_submodular {K Ψ : (Fin 14 → ℝ) → ℝ} {V : Set (Fin 14 → ℝ)}
    (hK : SubmodularOn K V) (hΨ : SubmodularOn Ψ V) :
    SubmodularOn (fun v => v 5 * (-v 9 + -v 10) + v 1 * (-v 11 + -v 12) + K v + v 2 + Ψ v) V := by
  rw [submodularOn_iff] at hK hΨ ⊢
  intro v hv w hw
  have h1 := hK hv hw
  have h2 := hΨ hv hw
  have h3 := firm_coord_fun id 2 v w
  simp only [id] at h3
  linarith [firm_coord_mul 5 9 v w, firm_coord_mul 5 10 v w, firm_coord_mul 1 11 v w,
    firm_coord_mul 1 12 v w]

/-! ### Example 3.3.2 -/

/-- The data of **Example 3.3.2** (Topkis, pp. 107-108): the base demand `ν(η, q, α, σ, τ)`, the
shrinkage function `δ(z, τ)`, the time `ω(η, θ, γ, r)` to manufacture an order, the production cost
`lam(z, θ, τ)`, the capital cost `κ(η, θ, r, a, b, s, w, d, e, τ)`, the cost `ψ(σ, τ)` of servicing
the market, the price `p`, the repair cost `ρ` and the holding cost `h`. -/
structure ManufacturingModel where
  ν : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  δ : ℝ → ℝ → ℝ
  ω : ℝ → ℝ → ℝ → ℝ → ℝ
  lam : ℝ → ℝ → ℝ → ℝ
  κ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  ψ : ℝ → ℝ → ℝ
  p : ℝ
  ρ : ℝ
  h : ℝ

/-- **The profit function (3.3.3)** (Topkis, p. 108), in the original variables. -/
noncomputable def manufacturingProfit (M : ManufacturingModel)
    (η q α σ θ γ r a b s w d e τ : ℝ) : ℝ :=
  M.p * (M.ν η q α σ τ * M.δ (a + M.ω η θ γ r + b) τ) -
    M.lam (M.ν η q α σ τ * M.δ (a + M.ω η θ γ r + b) τ) θ τ -
    (M.ρ * r + M.h / γ) * (M.ν η q α σ τ * M.δ (a + M.ω η θ γ r + b) τ) -
    γ * (s + w) - q * (d + e) - M.κ η θ r a b s w d e τ - α - M.ψ σ τ

/-- The profit (3.3.3) as a function of the vector
`v = (η, q, α, σ, θ, γ, -r, -a, -b, -s, -w, -d, -e, τ)` of p. 108. -/
noncomputable def manufacturingValue (M : ManufacturingModel) (v : Fin 14 → ℝ) : ℝ :=
  manufacturingProfit M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (-v 6) (-v 7) (-v 8) (-v 9) (-v 10)
    (-v 11) (-v 12) (v 13)

variable (M : ManufacturingModel) (Z D : Set ℝ) (V : Set (Fin 14 → ℝ)) in
/-- The hypotheses of **Corollary 3.3.1** (Topkis, p. 108) on the set `V` of vectors of variables.
The convex sets `Z` and `D` contain the levels of production and the delays. The signs of `ρ`, `h`
and `γ`, which the book does not state, are needed for the costs of repair and inventory. -/
structure ManufacturingConditions : Prop where
  shrink : ShrinkageConditions M.δ (fun v => M.ω (v 0) (v 4) (v 5) (-v 6)) D V
  nu_nonneg : ∀ v ∈ V, 0 ≤ M.ν (v 0) (v 1) (v 2) (v 3) (v 13)
  nu_mono : MonotoneOn (fun v : Fin 14 → ℝ => M.ν (v 0) (v 1) (v 2) (v 3) (v 13)) V
  nu_super : SupermodularOn (fun v : Fin 14 → ℝ => M.ν (v 0) (v 1) (v 2) (v 3) (v 13)) V
  convex_levels : Convex ℝ Z
  levels_nonneg : ∀ z ∈ Z, 0 ≤ z
  demand_mem : ∀ v ∈ V, M.ν (v 0) (v 1) (v 2) (v 3) (v 13) *
    M.δ (-v 7 + M.ω (v 0) (v 4) (v 5) (-v 6) + -v 8) (v 13) ∈ Z
  margin_mono : ∀ v ∈ V, MonotoneOn
    (fun z => M.p * z - M.lam z (v 4) (v 13) - (M.ρ * -v 6 + M.h / v 5) * z) Z
  lam_concave : ∀ v ∈ V, ConcaveOn ℝ Z fun z => M.lam z (v 4) (v 13)
  lam_sub : SubmodularOn (fun q : ℝ × (Fin 14 → ℝ) => M.lam q.1 (q.2 4) (q.2 13)) (Z ×ˢ V)
  kappa_sub : SubmodularOn (fun v : Fin 14 → ℝ => M.κ (v 0) (v 4) (-v 6) (-v 7) (-v 8) (-v 9)
    (-v 10) (-v 11) (-v 12) (v 13)) V
  psi_sub : SubmodularOn (fun v : Fin 14 → ℝ => M.ψ (v 3) (v 13)) V
  repair_nonneg : 0 ≤ M.ρ
  holding_nonneg : 0 ≤ M.h
  setups_pos : ∀ v ∈ V, 0 < v 5

/-- The hypotheses of Corollary 3.3.1 pass to subsets. -/
theorem ManufacturingConditions.mono {M : ManufacturingModel} {Z D : Set ℝ}
    {V V' : Set (Fin 14 → ℝ)} (h : ManufacturingConditions M Z D V) (hV : V' ⊆ V) :
    ManufacturingConditions M Z D V' where
  shrink := h.shrink.mono hV
  nu_nonneg v hv := h.nu_nonneg v (hV hv)
  nu_mono := h.nu_mono.mono hV
  nu_super := h.nu_super.mono hV
  convex_levels := h.convex_levels
  levels_nonneg := h.levels_nonneg
  demand_mem v hv := h.demand_mem v (hV hv)
  margin_mono v hv := h.margin_mono v (hV hv)
  lam_concave v hv := h.lam_concave v (hV hv)
  lam_sub := h.lam_sub.mono (Set.prod_mono_right hV)
  kappa_sub := h.kappa_sub.mono hV
  psi_sub := h.psi_sub.mono hV
  repair_nonneg := h.repair_nonneg
  holding_nonneg := h.holding_nonneg
  setups_pos v hv := h.setups_pos v (hV hv)

/-- The unit cost `ρ r + h / γ` of repair and inventory is decreasing, and it is a valuation. -/
theorem unitCost_antitone {ρ h : ℝ} {V : Set (Fin 14 → ℝ)} (hρ : 0 ≤ ρ) (hh : 0 ≤ h)
    (hγ : ∀ v ∈ V, 0 < v 5) :
    AntitoneOn (fun v : Fin 14 → ℝ => ρ * -v 6 + h / v 5) V ∧
      ∀ v w : Fin 14 → ℝ, (ρ * -(v ⊔ w) 6 + h / (v ⊔ w) 5) + (ρ * -(v ⊓ w) 6 + h / (v ⊓ w) 5) =
        (ρ * -v 6 + h / v 5) + (ρ * -w 6 + h / w 5) := by
  refine ⟨fun v hv w _ hvw => ?_, fun v w => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (neg_le_neg (hvw 6)) hρ
    have h2 := div_le_div_of_nonneg_left hh (hγ v hv) (hvw 5)
    simp only
    linarith
  · have h1 := firm_coord_fun (fun y => ρ * -y) 6 v w
    have h2 := firm_coord_fun (fun y => h / y) 5 v w
    linarith

/-- **Corollary 3.3.1(a) in all variables**: the profit (3.3.3) is supermodular in the vector
`(η, q, α, σ, θ, γ, -r, -a, -b, -s, -w, -d, -e, τ)`. -/
theorem manufacturing_supermodular {M : ManufacturingModel} {Z D : Set ℝ} {V : Set (Fin 14 → ℝ)}
    (hV : IsSublattice V) (h : ManufacturingConditions M Z D V) :
    SupermodularOn (manufacturingValue M) V := by
  obtain ⟨h1, h2, h3⟩ := shrinkage_supermodular hV h.shrink
  obtain ⟨h4, h5⟩ := unitCost_antitone h.repair_nonneg h.holding_nonneg h.setups_pos
  have h6 := profit_operating_supermodular (p := M.p)
    (μ := fun v => M.ν (v 0) (v 1) (v 2) (v 3) (v 13) *
      M.δ (-v 7 + M.ω (v 0) (v 4) (v 5) (-v 6) + -v 8) (v 13))
    (c := fun z v => M.lam z (v 4) (v 13) + (M.ρ * -v 6 + M.h / v 5) * z) hV h.convex_levels
    h.demand_mem
    (fun v hv w hw hvw => mul_le_mul (h.nu_mono hv hw hvw) (h2 hv hw hvw) (h1 v hv)
      (h.nu_nonneg w hw))
    (SupermodularOn.mul hV h.nu_nonneg h1 (.inl ⟨h.nu_mono, h2⟩) h.nu_super h3)
    (fun v hv y hy z hz hyz => by
      have := h.margin_mono v hv hy hz hyz
      simp only at this ⊢
      linarith)
    (fun v hv => (h.lam_concave v hv).add (cost_linear_concave_convex _ h.convex_levels).1)
    (lemma_2_6_1_b_submodular h.lam_sub
      (((cost_linear_submodular_iff hV (c := fun v => M.ρ * -v 6 + M.h / v 5)).2
        ⟨h4, submodularOn_iff.2 fun v _ w _ => (h5 v w).le⟩).mono
          (Set.prod_mono_left h.levels_nonneg)))
  refine (h6.sub (fixedCost_submodular h.kappa_sub h.psi_sub)).congr hV fun v _ => ?_
  simp only [manufacturingValue, manufacturingProfit]
  ring

/-- **Corollary 3.3.1(a)** (Topkis, p. 108): for each choice `I` of the decision variables, the
profit is supermodular in the decision and the parameter. -/
theorem corollary_3_3_1_a {M : ManufacturingModel} {Z D : Set ℝ} {I : Set (Fin 14)}
    {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : ManufacturingConditions M Z D (firmVectors I X T)) :
    SupermodularOn (fun q : (I → ℝ) × (↥Iᶜ → ℝ) => manufacturingValue M (joinCoords I q.1 q.2))
      (X ×ˢ T) :=
  firmVectors_supermodular (manufacturing_supermodular (firmVectors_isSublattice hX hT) h)

/-- **Corollary 3.3.1(b)** (Topkis, p. 108): the maximal profit is supermodular in the
parameter. -/
theorem corollary_3_3_1_b {M : ManufacturingModel} {Z D : Set ℝ} {I : Set (Fin 14)}
    {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : ManufacturingConditions M Z D (firmVectors I X T)) {W : (↥Iᶜ → ℝ) → ℝ}
    (hW : ∀ t ∈ T, IsGreatest ((fun x => manufacturingValue M (joinCoords I x t)) '' X) (W t)) :
    SupermodularOn W T :=
  firm_statics_max (corollary_3_3_1_a hX hT h) hX hT hW

/-- **Corollary 3.3.1(c)** (Topkis, p. 108): the set of optimal decisions is increasing in the
parameter and in the set of decisions. -/
theorem corollary_3_3_1_c {M : ManufacturingModel} {Z D : Set ℝ} {I : Set (Fin 14)}
    {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X)
    (h : ForChains T fun T' => ManufacturingConditions M Z D (firmVectors I X T'))
    {X₁ X₂ : Set (I → ℝ)} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {t₁ t₂ : ↥Iᶜ → ℝ}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => manufacturingValue M (joinCoords I x t₁)) X₁)
      (argmaxOn (fun x => manufacturingValue M (joinCoords I x t₂)) X₂) :=
  firm_statics_argmax (F := fun x t => manufacturingValue M (joinCoords I x t))
    (corollary_3_3_1_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)) h₁ h₂ h12 (.inl rfl)
    (.inr rfl) ht

/-! ### An instance -/

/-- The least vector of the box in `manufacturing_instance`. -/
def manufacturingLower : Fin 14 → ℝ := ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1]

/-- The greatest vector of the box in `manufacturing_instance`. -/
def manufacturingUpper : Fin 14 → ℝ := ![2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The bounds on the coordinates that are used in `manufacturing_instance`. -/
theorem manufacturing_bounds {v : Fin 14 → ℝ}
    (hv : v ∈ Set.Icc manufacturingLower manufacturingUpper) :
    (1 ≤ v 0 ∧ v 0 ≤ 2) ∧ (1 ≤ v 1 ∧ v 1 ≤ 2) ∧ (1 ≤ v 2 ∧ v 2 ≤ 2) ∧ (1 ≤ v 3 ∧ v 3 ≤ 2) ∧
      (1 ≤ v 4 ∧ v 4 ≤ 2) ∧ (1 ≤ v 5 ∧ v 5 ≤ 2) ∧ (-1 ≤ v 6 ∧ v 6 ≤ 0) ∧ (-1 ≤ v 7 ∧ v 7 ≤ 0) ∧
      (-1 ≤ v 8 ∧ v 8 ≤ 0) ∧ (1 ≤ v 13 ∧ v 13 ≤ 2) :=
  ⟨⟨hv.1 0, hv.2 0⟩, ⟨hv.1 1, hv.2 1⟩, ⟨hv.1 2, hv.2 2⟩, ⟨hv.1 3, hv.2 3⟩, ⟨hv.1 4, hv.2 4⟩,
    ⟨hv.1 5, hv.2 5⟩, ⟨hv.1 6, hv.2 6⟩, ⟨hv.1 7, hv.2 7⟩, ⟨hv.1 8, hv.2 8⟩, ⟨hv.1 13, hv.2 13⟩⟩

/-- The data of `manufacturing_instance`: `ν = η q + α σ + τ`, `δ = (10 - z) τ`,
`ω = 6 + r - γ - η θ`, `lam = (6 - θ - τ) z - z² / 1000`, `κ = θ² + θ r - θ τ`, `ψ = σ² - σ τ`,
price `20`, `ρ = h = 1`. -/
noncomputable def manufacturingExample : ManufacturingModel where
  ν η q α σ τ := η * q + α * σ + τ
  δ z τ := (10 - z) * τ
  ω η θ γ r := 6 + r - γ - η * θ
  lam z θ τ := (6 - θ - τ) * z - z ^ 2 / 1000
  κ _ θ r _ _ _ _ _ _ τ := θ ^ 2 + θ * r - θ * τ
  ψ σ τ := σ ^ 2 - σ * τ
  p := 20
  ρ := 1
  h := 1

/-- **An instance of Corollary 3.3.1** in which all functions vary: the variables `η`, `q`, `α`,
`σ`, `θ`, `γ`, `τ` are in `[1, 2]` and `r`, `a`, `b`, `s`, `w`, `d`, `e` in `[0, 1]`. By
`firmVectors_Icc` it is an instance for each choice `I` of the decision variables. -/
theorem manufacturing_instance :
    ManufacturingConditions manufacturingExample (Set.Icc 0 200) (Set.Icc 0 10)
      (Set.Icc manufacturingLower manufacturingUpper) where
  shrink :=
    { convex_delays := convex_Icc 0 10
      delay_mem := fun v hv => by
        obtain ⟨h0, -, -, -, h4, h5, h6, h7, h8, -⟩ := manufacturing_bounds hv
        simp only [manufacturingExample]
        constructor <;>
          nlinarith [mul_nonneg (sub_nonneg.2 h0.1) (sub_nonneg.2 h4.1),
            mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h4.2),
            mul_nonneg (sub_nonneg.2 h0.1) (sub_nonneg.2 h4.2),
            mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h4.1)]
      delta_nonneg := fun z hz v hv => mul_nonneg (sub_nonneg.2 hz.2)
        (by linarith [(manufacturing_bounds hv).2.2.2.2.2.2.2.2.2.1])
      delta_anti := fun v hv y _ z _ hyz => mul_le_mul_of_nonneg_right (by linarith)
        (by linarith [(manufacturing_bounds hv).2.2.2.2.2.2.2.2.2.1])
      delta_convex := fun v _ => ⟨convex_Icc 0 10, fun y _ z _ a b _ _ hab => by
        obtain rfl : b = 1 - a := by linarith
        simp only [manufacturingExample, smul_eq_mul]
        linarith⟩
      delta_mono := fun z hz v _ w _ hvw => mul_le_mul_of_nonneg_left (hvw 13) (sub_nonneg.2 hz.2)
      delta_sub := by
        rw [submodularOn_iff]
        rintro ⟨y, v⟩ - ⟨z, w⟩ -
        simp only [manufacturingExample, Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply,
          Pi.inf_apply]
        rcases le_total y z with h | h <;> rcases le_total (v 13) (w 13) with h' | h' <;>
          simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
            sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
          nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
      omega_anti := fun v hv w hw hvw => by
        have h1 := manufacturing_bounds hv
        have h2 := manufacturing_bounds hw
        have h3 := mul_le_mul (hvw 0) (hvw 4) (by linarith [h1.2.2.2.2.1.1]) (by linarith [h2.1.1])
        simp only [manufacturingExample]
        linarith [hvw 5, hvw 6]
      omega_sub := submodularOn_iff.2 fun v _ w _ => by
        have h1 := firm_coord_mul 0 4 v w
        have h2 := firm_coord_fun id 5 v w
        have h3 := firm_coord_fun id 6 v w
        simp only [id] at h2 h3
        simp only [manufacturingExample]
        linarith }
  nu_nonneg v hv := by
    obtain ⟨h0, h1, h2, h3, -, -, -, -, -, h13⟩ := manufacturing_bounds hv
    have h4 := mul_nonneg (zero_le_one.trans h0.1) (zero_le_one.trans h1.1)
    have h5 := mul_nonneg (zero_le_one.trans h2.1) (zero_le_one.trans h3.1)
    simp only [manufacturingExample]
    linarith
  nu_mono v hv w hw hvw := by
    obtain ⟨h0, h1, h2, h3, -⟩ := manufacturing_bounds hv
    obtain ⟨k0, k1, k2, k3, -⟩ := manufacturing_bounds hw
    have h4 := mul_le_mul (hvw 0) (hvw 1) (by linarith) (by linarith)
    have h5 := mul_le_mul (hvw 2) (hvw 3) (by linarith) (by linarith)
    simp only [manufacturingExample]
    linarith [hvw 13]
  nu_super v _ w _ := by
    have h1 := firm_coord_fun id 13 v w
    simp only [id] at h1
    simp only [manufacturingExample]
    linarith [firm_coord_mul 0 1 v w, firm_coord_mul 2 3 v w]
  convex_levels := convex_Icc 0 200
  levels_nonneg z hz := hz.1
  demand_mem v hv := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h13⟩ := manufacturing_bounds hv
    simp only [manufacturingExample]
    have k1 := mul_le_mul h0.2 h1.2 (by linarith) (by norm_num)
    have k2 := mul_le_mul h2.2 h3.2 (by linarith) (by norm_num)
    have k3 := mul_nonneg (zero_le_one.trans h0.1) (zero_le_one.trans h1.1)
    have k4 := mul_nonneg (zero_le_one.trans h2.1) (zero_le_one.trans h3.1)
    have k5 := mul_le_mul h0.2 h4.2 (by linarith) (by norm_num)
    have k6 := mul_le_mul h0.1 h4.1 (by norm_num) (by linarith)
    have k7 : 0 ≤ 10 - (-v 7 + (6 + -v 6 - v 5 - v 0 * v 4) + -v 8) := by linarith
    have k8 : 10 - (-v 7 + (6 + -v 6 - v 5 - v 0 * v 4) + -v 8) ≤ 10 := by linarith
    have k9 := mul_nonneg k7 (zero_le_one.trans h13.1)
    have k10 := mul_le_mul k8 h13.2 (zero_le_one.trans h13.1) (by norm_num)
    have k11 : 0 ≤ v 0 * v 1 + v 2 * v 3 + v 13 := by linarith
    have k12 : v 0 * v 1 + v 2 * v 3 + v 13 ≤ 10 := by linarith
    refine ⟨mul_nonneg k11 k9, ?_⟩
    have k13 := mul_le_mul k12 k10 k9 (by norm_num)
    linarith
  margin_mono v hv y hy z hz hyz := by
    obtain ⟨-, -, -, -, h4, h5, h6, -, -, h13⟩ := manufacturing_bounds hv
    have h1 : 1 / v 5 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h5.1
    simp only [manufacturingExample]
    nlinarith [mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h4.1),
      mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h6.1),
      mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h13.1),
      mul_nonneg (sub_nonneg.2 hyz) (add_nonneg hy.1 hz.1)]
  lam_concave v _ := by
    refine ⟨convex_Icc 0 200, fun y _ z _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [manufacturingExample, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y - z))]
  lam_sub := by
    rw [submodularOn_iff]
    rintro ⟨y, v⟩ - ⟨z, w⟩ -
    simp only [manufacturingExample, Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply, Pi.inf_apply]
    rcases le_total y z with h | h <;> rcases le_total (v 13) (w 13) with h' | h' <;>
      rcases le_total (v 4) (w 4) with h'' | h'' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
        sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'),
        mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'')]
  kappa_sub := submodularOn_iff.2 fun v _ w _ => by
    have h1 := firm_coord_fun (fun y => y ^ 2) 4 v w
    simp only [manufacturingExample]
    linarith [firm_coord_mul 4 6 v w, firm_coord_mul 4 13 v w]
  psi_sub := submodularOn_iff.2 fun v _ w _ => by
    have h1 := firm_coord_fun (fun y => y ^ 2) 3 v w
    simp only [manufacturingExample]
    linarith [firm_coord_mul 3 13 v w]
  repair_nonneg := zero_le_one
  holding_nonneg := zero_le_one
  setups_pos v hv := by linarith [(manufacturing_bounds hv).2.2.2.2.2.1.1]

/-- The instance satisfies the hypotheses of Corollary 3.3.1 for each choice `I` of the decision
variables, for all parameters together and so also for each chain of parameters. -/
theorem manufacturing_instance_all (I : Set (Fin 14)) :
    ManufacturingConditions manufacturingExample (Set.Icc 0 200) (Set.Icc 0 10)
        (firmVectors I (Set.Icc (coordProj I manufacturingLower) (coordProj I manufacturingUpper))
          (Set.Icc (coordProj Iᶜ manufacturingLower) (coordProj Iᶜ manufacturingUpper))) ∧
      ForChains (Set.Icc (coordProj Iᶜ manufacturingLower) (coordProj Iᶜ manufacturingUpper))
        fun T' => ManufacturingConditions manufacturingExample (Set.Icc 0 200) (Set.Icc 0 10)
          (firmVectors I
            (Set.Icc (coordProj I manufacturingLower) (coordProj I manufacturingUpper)) T') := by
  have h := manufacturing_instance
  rw [← firmVectors_Icc I] at h
  exact ⟨h, fun T' hT' _ => h.mono (firmVectors_mono hT')⟩

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The manufacturing firm with price as a decision: Example 3.3.4 and Corollary 3.3.2

Topkis, *Supermodularity and Complementarity*, pp. 112-115; a version of the model of Milgrom and
Roberts (1990b), with the unit production cost `c` in place of the technology `θ`.

The variables other than the price `p`, after the changes of sign on p. 113, are the coordinates of
a vector `v : Fin 14 → ℝ`, in the order of the book:

`v = (η, q, α, σ, -c, γ, -r, -a, -b, -s, -w, -d, -e, τ)`.

The variable `u = -p` is separate. Any subset `I` of the coordinates of `v` can be decision
variables. So the two cases of the book, where `-c` is a parameter or a decision variable, are the
cases `4 ∉ I` and `4 ∈ I` of the same statements.

* `PrintedPricingConditions`: the hypotheses that the book states.
* `PricingConditions`: these, and the existence of an optimal price above the full unit cost
  `c + ρ r + h / γ`, for each value of this cost in a convex set. The book requires only a price
  above `c`; `corollary_3_3_2_a_printed_false` shows that this is not enough.
* `corollary_3_3_2_a` to `corollary_3_3_2_e`, and `pricing_instance`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

/-! ### The model -/

/-- The data of **Example 3.3.4** (Topkis, pp. 112-113): the base demand `ν(p, η, q, α, σ, τ)`, the
shrinkage function `δ(z, τ)`, the time `ω(η, c, γ, r)` to manufacture an order, the capital cost
`κ(η, c, r, a, b, s, w, d, e, τ)`, the cost `ψ(σ, τ)` of servicing the market, the repair cost `ρ`
and the holding cost `h`. -/
structure PricingModel where
  ν : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  δ : ℝ → ℝ → ℝ
  ω : ℝ → ℝ → ℝ → ℝ → ℝ
  κ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  ψ : ℝ → ℝ → ℝ
  ρ : ℝ
  h : ℝ

/-- **The profit function of Example 3.3.4** (Topkis, p. 113), in the original variables. -/
noncomputable def pricingProfit (M : PricingModel) (p η q α σ c γ r a b s w d e τ : ℝ) : ℝ :=
  p * (M.ν p η q α σ τ * M.δ (a + M.ω η c γ r + b) τ) -
    (c + M.ρ * r + M.h / γ) * (M.ν p η q α σ τ * M.δ (a + M.ω η c γ r + b) τ) -
    γ * (s + w) - q * (d + e) - M.κ η c r a b s w d e τ - α - M.ψ σ τ

/-- The profit as a function of `u = -p` and of the vector
`v = (η, q, α, σ, -c, γ, -r, -a, -b, -s, -w, -d, -e, τ)`. -/
noncomputable def pricingValue (M : PricingModel) (u : ℝ) (v : Fin 14 → ℝ) : ℝ :=
  pricingProfit M (-u) (v 0) (v 1) (v 2) (v 3) (-v 4) (v 5) (-v 6) (-v 7) (-v 8) (-v 9) (-v 10)
    (-v 11) (-v 12) (v 13)

/-- The base demand as a function of `u = -p` and `v`. -/
def pricingDemand (M : PricingModel) (u : ℝ) (v : Fin 14 → ℝ) : ℝ :=
  M.ν (-u) (v 0) (v 1) (v 2) (v 3) (v 13)

/-- The negative of the full unit cost, `-(c + ρ r + h / γ)`, as a function of `v`. -/
noncomputable def pricingCost (M : PricingModel) (v : Fin 14 → ℝ) : ℝ :=
  -(-v 4 + M.ρ * -v 6 + M.h / v 5)

/-- The shrinkage factor as a function of `v`. -/
def pricingShrinkage (M : PricingModel) (v : Fin 14 → ℝ) : ℝ :=
  M.δ (-v 7 + M.ω (v 0) (-v 4) (v 5) (-v 6) + -v 8) (v 13)

/-- The costs that do not depend on the level of production, as a function of `v`. -/
def pricingFixed (M : PricingModel) (v : Fin 14 → ℝ) : ℝ :=
  v 5 * (-v 9 + -v 10) + v 1 * (-v 11 + -v 12) +
    M.κ (v 0) (-v 4) (-v 6) (-v 7) (-v 8) (-v 9) (-v 10) (-v 11) (-v 12) (v 13) + v 2 +
    M.ψ (v 3) (v 13)

/-- The profit is the margin on the base demand times the shrinkage factor, minus the fixed
costs. -/
theorem pricingValue_eq (M : PricingModel) (u : ℝ) (v : Fin 14 → ℝ) :
    pricingValue M u v =
      priceMargin (pricingDemand M) u (pricingCost M v) v * pricingShrinkage M v -
        pricingFixed M v := by
  simp only [pricingValue, pricingProfit, priceMargin, pricingDemand, pricingCost,
    pricingShrinkage, pricingFixed]
  ring

/-! ### The hypotheses -/

variable (M : PricingModel) (P D : Set ℝ) (V : Set (Fin 14 → ℝ)) in
/-- The hypotheses that the book states for **Corollary 3.3.2** (Topkis, p. 114), on the set `V` of
vectors, with a price above the unit production cost `c` as in Example 3.3.3, and with the signs of
`ρ`, `h` and `γ`. The convex set `D` contains the delays. -/
structure PrintedPricingConditions : Prop where
  shrink : ShrinkageConditions M.δ (fun v => M.ω (v 0) (-v 4) (v 5) (-v 6)) D V
  delta_pos : ∀ z ∈ D, ∀ v ∈ V, 0 < M.δ z (v 13)
  demand_mono : ∀ u ∈ -P, MonotoneOn (pricingDemand M u) V
  demand_log : LogSupermodularOn (fun q : ℝ × (Fin 14 → ℝ) => pricingDemand M q.1 q.2) ((-P) ×ˢ V)
  price_above : ∀ v ∈ V, ∃ p ∈ P, -v 4 < p
  kappa_sub : SubmodularOn (fun v : Fin 14 → ℝ => M.κ (v 0) (-v 4) (-v 6) (-v 7) (-v 8) (-v 9)
    (-v 10) (-v 11) (-v 12) (v 13)) V
  psi_sub : SubmodularOn (fun v : Fin 14 → ℝ => M.ψ (v 3) (v 13)) V
  repair_nonneg : 0 ≤ M.ρ
  holding_nonneg : 0 ≤ M.h
  setups_pos : ∀ v ∈ V, 0 < v 5

variable (M : PricingModel) (P K D : Set ℝ) (V : Set (Fin 14 → ℝ)) in
/-- The hypotheses for **Corollary 3.3.2** (Topkis, p. 114) as proved here. The convex set `K`
contains the negatives of the full unit costs `c + ρ r + h / γ`; for each cost in it there is a
price above the cost, and an optimal price exists (the convention of p. 106). -/
structure PricingConditions : Prop where
  printed : PrintedPricingConditions M P D V
  convex_costs : Convex ℝ K
  cost_mem : ∀ v ∈ V, pricingCost M v ∈ K
  exists_price : ∀ d ∈ K, ∃ u ∈ -P, u < d
  attained : ∀ d ∈ K, ∀ v ∈ V, ∃ u ∈ -P, ∀ r ∈ -P,
    priceMargin (pricingDemand M) r d v ≤ priceMargin (pricingDemand M) u d v

/-- The printed hypotheses pass to subsets. -/
theorem PrintedPricingConditions.mono {M : PricingModel} {P D : Set ℝ} {V V' : Set (Fin 14 → ℝ)}
    (h : PrintedPricingConditions M P D V) (hV : V' ⊆ V) : PrintedPricingConditions M P D V' where
  shrink := h.shrink.mono hV
  delta_pos z hz v hv := h.delta_pos z hz v (hV hv)
  demand_mono u hu := (h.demand_mono u hu).mono hV
  demand_log := ⟨fun q hq => h.demand_log.1 q ⟨hq.1, hV hq.2⟩,
    h.demand_log.2.mono (Set.prod_mono_right hV)⟩
  price_above v hv := h.price_above v (hV hv)
  kappa_sub := h.kappa_sub.mono hV
  psi_sub := h.psi_sub.mono hV
  repair_nonneg := h.repair_nonneg
  holding_nonneg := h.holding_nonneg
  setups_pos v hv := h.setups_pos v (hV hv)

/-- The hypotheses of Corollary 3.3.2 pass to subsets. -/
theorem PricingConditions.mono {M : PricingModel} {P K D : Set ℝ} {V V' : Set (Fin 14 → ℝ)}
    (h : PricingConditions M P K D V) (hV : V' ⊆ V) : PricingConditions M P K D V' where
  printed := h.printed.mono hV
  convex_costs := h.convex_costs
  cost_mem v hv := h.cost_mem v (hV hv)
  exists_price := h.exists_price
  attained d hd v hv := h.attained d hd v (hV hv)

/-- For each vector there is an optimal price. -/
theorem PricingConditions.exists_optimal {M : PricingModel} {P K D : Set ℝ}
    {V : Set (Fin 14 → ℝ)} (h : PricingConditions M P K D V) {v : Fin 14 → ℝ} (hv : v ∈ V) :
    ∃ u ∈ -P, ∀ r ∈ -P, pricingValue M r v ≤ pricingValue M u v := by
  obtain ⟨u, hu, ho⟩ := h.attained _ (h.cost_mem v hv) v hv
  refine ⟨u, hu, fun r hr => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (ho r hr)
    (h.printed.delta_pos _ (h.printed.shrink.delay_mem v hv) v hv).le
  rw [pricingValue_eq, pricingValue_eq]
  exact sub_le_sub_right h1 _

/-! ### Corollary 3.3.2 -/

/-- **Corollary 3.3.2(a)** (Topkis, p. 114): the maximal profit over the price is supermodular in
the vector `(η, q, α, σ, -c, γ, -r, -a, -b, -s, -w, -d, -e, τ)` of all other variables. -/
theorem corollary_3_3_2_a {M : PricingModel} {P K D : Set ℝ} {V : Set (Fin 14 → ℝ)}
    (hV : IsSublattice V) (h : PricingConditions M P K D V) {W : (Fin 14 → ℝ) → ℝ}
    (hW : ∀ v ∈ V, IsGreatest ((fun u => pricingValue M u v) '' (-P)) (W v)) :
    SupermodularOn W V := by
  classical
  obtain ⟨h1, h2, h3⟩ := shrinkage_supermodular hV h.printed.shrink
  obtain ⟨h4, h5⟩ := unitCost_antitone h.printed.repair_nonneg h.printed.holding_nonneg
    h.printed.setups_pos
  have hatt := h.attained
  choose! o ho hopt using hatt
  have hG : ∀ d ∈ K, ∀ v ∈ V, IsGreatest ((fun u => priceMargin (pricingDemand M) u d v) '' (-P))
      (priceMargin (pricingDemand M) (o d v) d v) := fun d hd v hv =>
    ⟨⟨_, ho d hd v hv, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact hopt d hd v hv r hr⟩
  obtain ⟨m1, -, m3⟩ := priceMargin_max_supermodular (U := -P) (D := K) hV h.printed.demand_log
    h.printed.demand_mono h.exists_price
    (W := fun d v => priceMargin (pricingDemand M) (o d v) d v) hG
  have hcm : MonotoneOn (pricingCost M) V := fun v hv w hw hvw => by
    have h6 := h4 hv hw hvw
    simp only at h6
    simp only [pricingCost]
    linarith [hvw 4]
  have hcs : SupermodularOn (pricingCost M) V := fun v _ w _ => by
    have h6 := h5 v w
    have h7 := firm_coord_fun id 4 v w
    simp only [id] at h7
    simp only [pricingCost]
    linarith
  have h6 := lemma_2_6_4_one (g := fun d v => priceMargin (pricingDemand M) (o d v) d v) hV hcm hcs
    h.convex_costs h.cost_mem m3
    (fun v hv d hd e he hde => m1 (a := (d, v)) ⟨hd, hv⟩ (b := (e, v)) ⟨he, hv⟩ ⟨hde, le_rfl⟩)
    fun v hv => priceMargin_max_convex h.convex_costs fun d hd => hG d hd v hv
  have hpos : ∀ v ∈ V, 0 ≤ priceMargin (pricingDemand M) (o (pricingCost M v) v)
      (pricingCost M v) v := fun v hv =>
    (priceMargin_max_pos (fun u hu => h.printed.demand_log.1 (u, v) ⟨hu, hv⟩)
      (h.exists_price _ (h.cost_mem v hv)) (hG _ (h.cost_mem v hv) v hv)).le
  have h7 := SupermodularOn.mul hV hpos h1 (.inl ⟨fun v hv w hw hvw =>
    m1 (a := (_, v)) ⟨h.cost_mem v hv, hv⟩ (b := (_, w)) ⟨h.cost_mem w hw, hw⟩
      ⟨hcm hv hw hvw, hvw⟩, h2⟩) h6 h3
  refine (h7.sub (fixedCost_submodular h.printed.kappa_sub h.printed.psi_sub)).congr hV
    fun v hv => ?_
  have h8 : IsGreatest ((fun u => pricingValue M u v) '' (-P))
      (pricingValue M (o (pricingCost M v) v) v) := by
    refine ⟨⟨_, ho _ (h.cost_mem v hv) v hv, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h9 := mul_le_mul_of_nonneg_right (hopt _ (h.cost_mem v hv) v hv r hr) (h1 v hv)
    simp only [pricingValue_eq]
    exact sub_le_sub_right h9 _
  rw [(hW v hv).unique h8, pricingValue_eq]
  rfl

/-- **Corollary 3.3.2(b)** (Topkis, p. 114): the set of optimal values of `-p` is increasing in the
vector of all other variables and in `-P`. As in Theorem 3.3.2(b), each of the two sets of prices
has to contain a price above the full unit cost. -/
theorem corollary_3_3_2_b {M : PricingModel} {P D : Set ℝ} {V : Set (Fin 14 → ℝ)}
    (hV : IsSublattice V) (h : PrintedPricingConditions M P D V) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE (-P₁) (-P₂)) {v₁ v₂ : Fin 14 → ℝ} (h₁ : v₁ ∈ V) (h₂ : v₂ ∈ V)
    (h12 : v₁ ≤ v₂) (hm₁ : ∃ u ∈ -P₁, u < pricingCost M v₁)
    (hm₂ : ∃ u ∈ -P₂, u < pricingCost M v₂) :
    InducedLE (argmaxOn (fun u => pricingValue M u v₁) (-P₁))
      (argmaxOn (fun u => pricingValue M u v₂) (-P₂)) := by
  have hc : pricingCost M v₁ ≤ pricingCost M v₂ := by
    have h6 := (unitCost_antitone h.repair_nonneg h.holding_nonneg h.setups_pos).1 h₁ h₂ h12
    simp only at h6
    simp only [pricingCost]
    linarith [h12 4]
  have h3 := priceMargin_argmax_inducedLE hV h.demand_log (Set.neg_subset_neg.2 hP₁)
    (Set.neg_subset_neg.2 hP₂) hP h₁ h₂ hc h12 hm₁ hm₂
  have h4 : ∀ (S : Set ℝ), ∀ v ∈ V, argmaxOn (fun u => pricingValue M u v) S =
      argmaxOn (fun u => priceMargin (pricingDemand M) u (pricingCost M v) v) S := by
    intro S v hv
    ext u
    have h5 : 0 < pricingShrinkage M v := h.delta_pos _ (h.shrink.delay_mem v hv) v hv
    simp only [mem_argmaxOn, pricingValue_eq, sub_le_sub_iff_right, mul_le_mul_iff_left₀ h5]
  rw [h4 _ v₁ h₁, h4 _ v₂ h₂]
  exact h3

/-- Maximization in two stages gives the maximum over all variables. -/
theorem pricing_twoStage {υ α : Type*} {G : υ → α → ℝ} {U : Set υ} {X : Set α} {W : α → ℝ} {m : ℝ}
    (hW : ∀ x ∈ X, IsGreatest ((fun u => G u x) '' U) (W x))
    (hm : IsGreatest ((fun q : υ × α => G q.1 q.2) '' (U ×ˢ X)) m) : IsGreatest (W '' X) m := by
  obtain ⟨⟨⟨u, x⟩, ⟨hu, hx⟩, he⟩, h1⟩ := hm
  simp only at hu hx he
  have h2 : ∀ y ∈ X, W y ≤ m := fun y hy => by
    obtain ⟨r, hr, h3⟩ := (hW y hy).1
    exact h1 ⟨(r, y), ⟨hr, hy⟩, h3⟩
  refine ⟨⟨x, hx, le_antisymm (h2 x hx) ?_⟩, ?_⟩
  · rw [← he]
    exact (hW x hx).2 ⟨u, hu, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact h2 y hy

/-- **Corollary 3.3.2(c)** (Topkis, p. 114): the maximal profit over the price and the decision `x`
is supermodular in the parameter `t`. For `4 ∉ I` the unit cost `-c` is part of `t`, for `4 ∈ I` it
is part of `x`. -/
theorem corollary_3_3_2_c {M : PricingModel} {P K D : Set ℝ} {I : Set (Fin 14)} {X : Set (I → ℝ)}
    {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PricingConditions M P K D (firmVectors I X T)) {W : (↥Iᶜ → ℝ) → ℝ}
    (hW : ∀ t ∈ T, IsGreatest ((fun q : ℝ × (I → ℝ) => pricingValue M q.1 (joinCoords I q.2 t)) ''
      ((-P) ×ˢ X)) (W t)) :
    SupermodularOn W T := by
  classical
  have hex : ∀ v ∈ firmVectors I X T, ∃ m, IsGreatest ((fun u => pricingValue M u v) '' (-P)) m :=
    fun v hv => by
      obtain ⟨u, hu, ho⟩ := h.exists_optimal hv
      exact ⟨_, ⟨u, hu, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact ho r hr⟩
  choose! m hm using hex
  have h1 := corollary_3_3_2_a (firmVectors_isSublattice hX hT) h hm
  exact firm_statics_max (F := fun x t => m (joinCoords I x t)) (firmVectors_supermodular h1) hX hT
    fun t ht => pricing_twoStage (G := fun u x => pricingValue M u (joinCoords I x t))
      (fun x hx => hm _ (firmVectors_join hx ht)) (hW t ht)

/-- **Corollary 3.3.2(d)** (Topkis, p. 114): the set of maximizers over `x` of the profit that is
already optimized over the price is increasing in the parameter and in the set of decisions. The two
statements of the book are the cases `4 ∉ I` and `4 ∈ I`. -/
theorem corollary_3_3_2_d {M : PricingModel} {P K D : Set ℝ} {I : Set (Fin 14)} {X : Set (I → ℝ)}
    {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X)
    (h : ForChains T fun T' => PricingConditions M P K D (firmVectors I X T'))
    {W : (Fin 14 → ℝ) → ℝ}
    (hW : ∀ v ∈ firmVectors I X T, IsGreatest ((fun u => pricingValue M u v) '' (-P)) (W v))
    {X₁ X₂ : Set (I → ℝ)} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {t₁ t₂ : ↥Iᶜ → ℝ}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => W (joinCoords I x t₁)) X₁)
      (argmaxOn (fun x => W (joinCoords I x t₂)) X₂) := by
  have hs : ({t₁, t₂} : Set (↥Iᶜ → ℝ)) ⊆ T := by
    rintro t (rfl | rfl) <;> assumption
  have h3 := corollary_3_3_2_a (firmVectors_isSublattice hX (firm_pair_isSublattice ht))
    (h.pair ht₁ ht₂ ht) fun v hv => hW v (firmVectors_mono hs hv)
  exact firm_statics_argmax (F := fun x t => W (joinCoords I x t)) (firmVectors_supermodular h3)
    h₁ h₂ h12 (.inl rfl) (.inr rfl) ht

/-- **Corollary 3.3.2(e)** (Topkis, p. 114): if the sets of joint optima `(-p, x)` are nonempty and
compact, as assumed on p. 106, they have greatest and least elements, and these are increasing in
the parameter and in the set of decisions. The two statements of the book are the cases `4 ∉ I` and
`4 ∈ I`. -/
theorem corollary_3_3_2_e {M : PricingModel} {P K D : Set ℝ} {I : Set (Fin 14)} {X : Set (I → ℝ)}
    {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X)
    (h : ForChains T fun T' => PricingConditions M P K D (firmVectors I X T'))
    {X₁ X₂ : Set (I → ℝ)} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂)
    (hX₁ : IsSublattice X₁) (hX₂ : IsSublattice X₂) {t₁ t₂ : ↥Iᶜ → ℝ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) {A₁ A₂ : Set (ℝ × (I → ℝ))}
    (hA₁ : A₁ = argmaxOn (fun q => pricingValue M q.1 (joinCoords I q.2 t₁)) ((-P) ×ˢ X₁))
    (hA₂ : A₂ = argmaxOn (fun q => pricingValue M q.1 (joinCoords I q.2 t₂)) ((-P) ×ˢ X₂))
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hK₁ : IsCompact A₁) (hK₂ : IsCompact A₂) :
    (∃ a b, IsGreatest A₁ a ∧ IsGreatest A₂ b ∧ a ≤ b) ∧
      ∃ a b, IsLeast A₁ a ∧ IsLeast A₂ b ∧ a ≤ b := by
  classical
  subst hA₁ hA₂
  have h3 := h.pair ht₁ ht₂ ht
  have hV := firmVectors_isSublattice hX (firm_pair_isSublattice ht)
  have hex : ∀ v ∈ firmVectors I X T, ∃ m, IsGreatest ((fun u => pricingValue M u v) '' (-P)) m :=
    fun v hv => by
      have h4 := h.pair hv.2 hv.2 le_rfl
      obtain ⟨u, hu, ho⟩ := h4.exists_optimal ⟨hv.1, .inl rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact ho r hr⟩
  choose! m hm using hex
  have hself : ∀ {S : Set (I → ℝ)}, IsSublattice S → InducedLE S S := inducedLE_self_iff.2
  have key : ∀ {x y : I → ℝ} {s t : ↥Iᶜ → ℝ}, x ∈ X → y ∈ X → s ∈ ({t₁, t₂} : Set (↥Iᶜ → ℝ)) →
      t ∈ ({t₁, t₂} : Set (↥Iᶜ → ℝ)) → x ≤ y → s ≤ t →
      InducedLE (argmaxOn (fun u => pricingValue M u (joinCoords I x s)) (-P))
        (argmaxOn (fun u => pricingValue M u (joinCoords I y t)) (-P)) := by
    intro x y s t hx hy hs ht hxy hst
    have k1 := firmVectors_join hx hs
    have k2 := firmVectors_join hy ht
    exact corollary_3_3_2_b hV h3.printed subset_rfl subset_rfl
      (inducedLE_self_iff.2 (LinearOrder.isSublattice _)) k1 k2 (firmVectors_join_mono hxy hst)
      (h3.exists_price _ (h3.cost_mem _ k1)) (h3.exists_price _ (h3.cost_mem _ k2))
  exact twoStage_extremes (G₁ := fun u x => pricingValue M u (joinCoords I x t₁))
    (G₂ := fun u x => pricingValue M u (joinCoords I x t₂))
    (fun x hx => hm _ (firmVectors_join (h₁ hx) ht₁))
    (fun x hx => hm _ (firmVectors_join (h₂ hx) ht₂))
    (corollary_3_3_2_d hX h hm h₁ h₁ (hself hX₁) ht₁ ht₁ le_rfl)
    (corollary_3_3_2_d hX h hm h₁ h₂ h12 ht₁ ht₂ ht)
    (corollary_3_3_2_d hX h hm h₂ h₂ (hself hX₂) ht₂ ht₂ le_rfl)
    (fun x hx y hy hxy => key (h₁ hx) (h₁ hy) (.inl rfl) (.inl rfl) hxy le_rfl)
    (fun x hx y hy hxy => key (h₁ hx) (h₂ hy) (.inl rfl) (.inr rfl) hxy ht)
    (fun x hx y hy hxy => key (h₂ hx) (h₂ hy) (.inr rfl) (.inr rfl) hxy le_rfl) hne₁ hne₂ hK₁ hK₂

/-! ### The printed hypotheses are not enough -/

/-- The data of `corollary_3_3_2_a_printed_false`: demand `q α`, no shrinkage, repair cost `1`. -/
def pricingCounterexample : PricingModel where
  ν _ _ q α _ _ := q * α
  δ _ _ := 1
  ω _ _ _ _ := 0
  κ _ _ _ _ _ _ _ _ _ _ := 0
  ψ _ _ := 0
  ρ := 1
  h := 0

/-- The least vector in `corollary_3_3_2_a_printed_false`: `c = 1`, `r = 5`. -/
def pricingCounterLower : Fin 14 → ℝ := ![1, 1, 1, 1, -1, 1, -5, 0, 0, 0, 0, 0, 0, 1]

/-- The greatest vector in `corollary_3_3_2_a_printed_false`: `c = 1`, `r = 5`. -/
def pricingCounterUpper : Fin 14 → ℝ := ![1, 2, 2, 1, -1, 1, -5, 0, 0, 0, 0, 0, 0, 1]

/-- **Corollary 3.3.2(a) as printed is false.** All hypotheses of the book hold, but the maximal
profit is not supermodular. The only price is `2`, the unit production cost is `c = 1`, and the cost
of repair is `ρ r = 5`, so the full unit cost is above the price; demand is `q α` for `q` and `α` in
`[1, 2]`, and profit is `-4 q α - α`. -/
theorem corollary_3_3_2_a_printed_false :
    ∃ (M : PricingModel) (P D : Set ℝ) (V : Set (Fin 14 → ℝ)) (W : (Fin 14 → ℝ) → ℝ),
      IsSublattice V ∧ PrintedPricingConditions M P D V ∧
        (∀ v ∈ V, IsGreatest ((fun u => pricingValue M u v) '' (-P)) (W v)) ∧
        ¬ SupermodularOn W V := by
  have hb : ∀ v ∈ Set.Icc pricingCounterLower pricingCounterUpper,
      1 ≤ v 1 ∧ 1 ≤ v 2 ∧ v 4 = -1 ∧ v 5 = 1 ∧ v 6 = -5 ∧ v 9 = 0 ∧ v 10 = 0 ∧ v 11 = 0 ∧
        v 12 = 0 := fun v hv =>
    ⟨hv.1 1, hv.1 2, le_antisymm (hv.2 4) (hv.1 4), le_antisymm (hv.2 5) (hv.1 5),
      le_antisymm (hv.2 6) (hv.1 6), le_antisymm (hv.2 9) (hv.1 9), le_antisymm (hv.2 10) (hv.1 10),
      le_antisymm (hv.2 11) (hv.1 11), le_antisymm (hv.2 12) (hv.1 12)⟩
  have hV : IsSublattice (Set.Icc pricingCounterLower pricingCounterUpper) :=
    ⟨fun _ hv _ hw => ⟨hv.1.trans le_sup_left, sup_le hv.2 hw.2⟩,
      fun _ hv _ hw => ⟨le_inf hv.1 hw.1, inf_le_left.trans hv.2⟩⟩
  have hU : (-{2} : Set ℝ) = {-2} := by
    ext u
    simp
  have hval : ∀ v ∈ Set.Icc pricingCounterLower pricingCounterUpper,
      pricingValue pricingCounterexample (-2) v = -4 * (v 1 * v 2) - v 2 := by
    intro v hv
    obtain ⟨-, -, h4, h5, h6, h9, h10, h11, h12⟩ := hb v hv
    simp only [pricingValue, pricingProfit, pricingCounterexample, h4, h5, h6, h9, h10, h11, h12]
    ring
  refine ⟨pricingCounterexample, {2}, Set.univ, Set.Icc pricingCounterLower pricingCounterUpper,
    pricingValue pricingCounterexample (-2), hV, ?_, fun v _ => ?_, fun h => ?_⟩
  · exact
      { shrink :=
          { convex_delays := convex_univ
            delay_mem := fun _ _ => trivial
            delta_nonneg := fun _ _ _ _ => zero_le_one
            delta_anti := fun _ _ _ _ _ _ _ => le_rfl
            delta_convex := fun _ _ => convexOn_const 1 convex_univ
            delta_mono := fun _ _ _ _ _ _ _ => le_rfl
            delta_sub := fun _ _ _ _ => le_rfl
            omega_anti := fun _ _ _ _ _ => le_rfl
            omega_sub := fun _ _ _ _ => le_rfl }
        delta_pos := fun _ _ _ _ => zero_lt_one
        demand_mono := fun u _ v hv w hw hvw => mul_le_mul (hvw 1) (hvw 2)
          (zero_le_one.trans (hb v hv).2.1) (zero_le_one.trans (hb w hw).1)
        demand_log := by
          refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice _).prod hV)).2
            ⟨fun q hq => ?_, ?_⟩
          · obtain ⟨h1, h2, -⟩ := hb q.2 hq.2
            exact mul_pos (zero_lt_one.trans_le h1) (zero_lt_one.trans_le h2)
          · rintro ⟨u, v⟩ - ⟨r, w⟩ -
            simp only [pricingDemand, pricingCounterexample, Prod.mk_sup_mk, Prod.mk_inf_mk,
              Pi.sup_apply, Pi.inf_apply]
            apply le_of_eq
            rcases le_total (v 1) (w 1) with h | h <;> rcases le_total (v 2) (w 2) with h' | h' <;>
              simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
                sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
              ring
        price_above := fun v hv => ⟨2, rfl, by rw [(hb v hv).2.2.1]; norm_num⟩
        kappa_sub := fun _ _ _ _ => le_rfl
        psi_sub := fun _ _ _ _ => le_rfl
        repair_nonneg := zero_le_one
        holding_nonneg := le_rfl
        setups_pos := fun v hv => by rw [(hb v hv).2.2.2.1]; norm_num }
  · rw [hU, Set.image_singleton]
    exact isGreatest_singleton
  · have m1 : (![1, 2, 1, 1, -1, 1, -5, 0, 0, 0, 0, 0, 0, 1] : Fin 14 → ℝ) ∈
        Set.Icc pricingCounterLower pricingCounterUpper := by
      constructor <;> intro i <;> fin_cases i <;>
        simp [pricingCounterLower, pricingCounterUpper]
    have m2 : (![1, 1, 2, 1, -1, 1, -5, 0, 0, 0, 0, 0, 0, 1] : Fin 14 → ℝ) ∈
        Set.Icc pricingCounterLower pricingCounterUpper := by
      constructor <;> intro i <;> fin_cases i <;>
        simp [pricingCounterLower, pricingCounterUpper]
    have h1 := h m1 m2
    rw [hval _ m1, hval _ m2, hval _ (hV.supClosed m1 m2), hval _ (hV.infClosed m1 m2)] at h1
    simp only [Pi.sup_apply, Pi.inf_apply] at h1
    norm_num at h1

/-! ### An instance -/

/-- The least vector of the box in `pricing_instance`. -/
def pricingLower : Fin 14 → ℝ := ![1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1]

/-- The greatest vector of the box in `pricing_instance`. -/
def pricingUpper : Fin 14 → ℝ := ![2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The bounds on the coordinates that are used in `pricing_instance`. -/
theorem pricing_bounds {v : Fin 14 → ℝ} (hv : v ∈ Set.Icc pricingLower pricingUpper) :
    (1 ≤ v 0 ∧ v 0 ≤ 2) ∧ (1 ≤ v 1 ∧ v 1 ≤ 2) ∧ (1 ≤ v 2 ∧ v 2 ≤ 2) ∧ (-1 ≤ v 4 ∧ v 4 ≤ 0) ∧
      (1 ≤ v 5 ∧ v 5 ≤ 2) ∧ (-1 ≤ v 6 ∧ v 6 ≤ 0) ∧ (-1 ≤ v 7 ∧ v 7 ≤ 0) ∧ (-1 ≤ v 8 ∧ v 8 ≤ 0) ∧
      (1 ≤ v 13 ∧ v 13 ≤ 2) :=
  ⟨⟨hv.1 0, hv.2 0⟩, ⟨hv.1 1, hv.2 1⟩, ⟨hv.1 2, hv.2 2⟩, ⟨hv.1 4, hv.2 4⟩, ⟨hv.1 5, hv.2 5⟩,
    ⟨hv.1 6, hv.2 6⟩, ⟨hv.1 7, hv.2 7⟩, ⟨hv.1 8, hv.2 8⟩, ⟨hv.1 13, hv.2 13⟩⟩

/-- The data of `pricing_instance`: `ν = exp (q α + η + σ + τ - p)`, `δ = (10 - z) τ`,
`ω = 6 + r - γ - η (2 - c)`, `κ = c² + c τ`, `ψ = σ² - σ τ`, `ρ = h = 1`. -/
noncomputable def pricingExample : PricingModel where
  ν p η q α σ τ := Real.exp (q * α + η + σ + τ - p)
  δ z τ := (10 - z) * τ
  ω η c γ r := 6 + r - γ - η * (2 - c)
  κ _ c _ _ _ _ _ _ _ τ := c ^ 2 + c * τ
  ψ σ τ := σ ^ 2 - σ * τ
  ρ := 1
  h := 1

/-- **An instance of Corollary 3.3.2** in which all functions vary: prices in `[4, 5]`, the
variables `η`, `q`, `α`, `σ`, `γ`, `τ` in `[1, 2]` and `c`, `r`, `a`, `b`, `s`, `w`, `d`, `e` in
`[0, 1]`. The full unit costs are in `[0, 3]`. By `firmVectors_Icc` it is an instance for each
choice `I` of the decision variables. -/
theorem pricing_instance :
    PricingConditions pricingExample (Set.Icc 4 5) (Set.Icc (-3) 0) (Set.Icc 0 9)
      (Set.Icc pricingLower pricingUpper) where
  printed :=
    { shrink :=
        { convex_delays := convex_Icc 0 9
          delay_mem := fun v hv => by
            obtain ⟨h0, -, -, h4, h5, h6, h7, h8, -⟩ := pricing_bounds hv
            simp only [pricingExample]
            constructor <;>
              nlinarith [mul_nonneg (sub_nonneg.2 h0.1) (sub_nonneg.2 h4.1),
                mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h4.2),
                mul_nonneg (sub_nonneg.2 h0.1) (sub_nonneg.2 h4.2),
                mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h4.1)]
          delta_nonneg := fun z hz v hv => mul_nonneg (by linarith [hz.2])
            (by linarith [(pricing_bounds hv).2.2.2.2.2.2.2.2.1])
          delta_anti := fun v hv y _ z _ hyz => mul_le_mul_of_nonneg_right (by linarith)
            (by linarith [(pricing_bounds hv).2.2.2.2.2.2.2.2.1])
          delta_convex := fun v _ => ⟨convex_Icc 0 9, fun y _ z _ a b _ _ hab => by
            obtain rfl : b = 1 - a := by linarith
            simp only [pricingExample, smul_eq_mul]
            linarith⟩
          delta_mono := fun z hz v _ w _ hvw => mul_le_mul_of_nonneg_left (hvw 13)
            (by linarith [hz.2])
          delta_sub := by
            rw [submodularOn_iff]
            rintro ⟨y, v⟩ - ⟨z, w⟩ -
            simp only [pricingExample, Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply, Pi.inf_apply]
            rcases le_total y z with h | h <;> rcases le_total (v 13) (w 13) with h' | h' <;>
              simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
                sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
              nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
          omega_anti := fun v hv w hw hvw => by
            have h1 := pricing_bounds hv
            have h2 := pricing_bounds hw
            have h3 := mul_le_mul (hvw 0) (add_le_add_right (hvw 4) 2)
              (by linarith [h1.2.2.2.1.1]) (by linarith [h2.1.1])
            simp only [pricingExample]
            linarith [hvw 5, hvw 6]
          omega_sub := submodularOn_iff.2 fun v _ w _ => by
            have h0 := firm_coord_fun id 0 v w
            have h1 := firm_coord_mul 0 4 v w
            have h2 := firm_coord_fun id 5 v w
            have h3 := firm_coord_fun id 6 v w
            simp only [id] at h0 h2 h3
            simp only [pricingExample]
            linarith }
      delta_pos z hz v hv := mul_pos (by linarith [hz.2])
        (by linarith [(pricing_bounds hv).2.2.2.2.2.2.2.2.1])
      demand_mono u _ v hv w hw hvw := by
        obtain ⟨-, h1, h2, -⟩ := pricing_bounds hv
        obtain ⟨-, k1, k2, -⟩ := pricing_bounds hw
        have h3 := mul_le_mul (hvw 1) (hvw 2) (by linarith) (by linarith)
        exact Real.exp_le_exp.2 (by linarith [hvw 0, hvw 3, hvw 13])
      demand_log := by
        refine ⟨fun q _ => Real.exp_pos _, ?_⟩
        rintro ⟨u, v⟩ - ⟨r, w⟩ -
        have h1 := firm_coord_mul 1 2 v w
        have h2 := firm_coord_fun id 0 v w
        have h3 := firm_coord_fun id 3 v w
        have h4 := firm_coord_fun id 13 v w
        have h5 := max_add_min u r
        simp only [id] at h2 h3 h4
        simp only [pricingDemand, pricingExample, Real.log_exp, Prod.mk_sup_mk,
          Prod.mk_inf_mk]
        linarith
      price_above v hv := ⟨4, by norm_num, by linarith [(pricing_bounds hv).2.2.2.1.1]⟩
      kappa_sub := submodularOn_iff.2 fun v _ w _ => by
        have h1 := firm_coord_fun (fun y => (-y) ^ 2) 4 v w
        simp only [pricingExample]
        linarith [firm_coord_mul 4 13 v w]
      psi_sub := submodularOn_iff.2 fun v _ w _ => by
        have h1 := firm_coord_fun (fun y => y ^ 2) 3 v w
        simp only [pricingExample]
        linarith [firm_coord_mul 3 13 v w]
      repair_nonneg := zero_le_one
      holding_nonneg := zero_le_one
      setups_pos v hv := by linarith [(pricing_bounds hv).2.2.2.2.1.1] }
  convex_costs := convex_Icc (-3) 0
  cost_mem v hv := by
    obtain ⟨-, -, -, h4, h5, h6, -⟩ := pricing_bounds hv
    have h1 : 1 / v 5 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h5.1
    have h2 : 0 ≤ 1 / v 5 := div_nonneg zero_le_one (by linarith)
    simp only [pricingCost, pricingExample]
    constructor <;> linarith
  exists_price d hd := ⟨-4, by simp only [Set.mem_neg, neg_neg]; norm_num, by linarith [hd.1]⟩
  attained d _ v _ := by
    have hc : ContinuousOn (fun u => priceMargin (pricingDemand pricingExample) u d v)
        (-Set.Icc 4 5) := by
      apply Continuous.continuousOn
      simp only [priceMargin, pricingDemand, pricingExample]
      fun_prop
    obtain ⟨u, hu, ho⟩ := (isCompact_Icc.neg).exists_isMaxOn
      ⟨-4, by simp only [Set.mem_neg, neg_neg]; norm_num⟩ hc
    exact ⟨u, hu, fun r hr => ho hr⟩

/-- The instance satisfies the hypotheses of Corollary 3.3.2 for each choice `I` of the decision
variables, for all parameters together and so also for each chain of parameters. -/
theorem pricing_instance_all (I : Set (Fin 14)) :
    PricingConditions pricingExample (Set.Icc 4 5) (Set.Icc (-3) 0) (Set.Icc 0 9)
        (firmVectors I (Set.Icc (coordProj I pricingLower) (coordProj I pricingUpper))
          (Set.Icc (coordProj Iᶜ pricingLower) (coordProj Iᶜ pricingUpper))) ∧
      ForChains (Set.Icc (coordProj Iᶜ pricingLower) (coordProj Iᶜ pricingUpper))
        fun T' => PricingConditions pricingExample (Set.Icc 4 5) (Set.Icc (-3) 0) (Set.Icc 0 9)
          (firmVectors I (Set.Icc (coordProj I pricingLower) (coordProj I pricingUpper)) T') := by
  have h := pricing_instance
  rw [← firmVectors_Icc I] at h
  exact ⟨h, fun T' hT' _ => h.mono (firmVectors_mono hT')⟩

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Necessary conditions for the firm: Theorem 3.3.6

Topkis, *Supermodularity and Complementarity*, pp. 121-123. The hypotheses of the theorems of
Section 3.3.2 are necessary for increasing optimal solutions, if these are required for a class of
linear perturbations of the profit.

* `ArgmaxIncreasing`: the set of optimal decisions is increasing in `(t, X)`, where the sets of
  feasible decisions are the sublattices of a given set. `necessity_iff` characterizes the functions
  for which this holds for all linear perturbations.
* `theorem_3_3_6_a`, `_b`, `_e`: these parts are proved as equivalences, so the hypotheses can be
  satisfied.
* `theorem_3_3_6_c`, `_d`: demand has increasing differences, and it is increasing in the decision
  (the parameter) at each price other than the least one. At the least price it need not be:
  `theorem_3_3_6_c_printed_false`, `theorem_3_3_6_d_printed_false`.
* `theorem_3_3_6_f`: the production cost is concave if the parameters fill an orthant or the whole
  space; for two parameters only this is false: `theorem_3_3_6_f_printed_false`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### Linear perturbations -/

/-- The set of optimal decisions is increasing in `(t, X)`: in the parameter `t` in `T` and in the
set of feasible decisions, which may be any sublattice contained in `X`. Nothing is required where
there is no optimal decision. -/
def ArgmaxIncreasing {α τ : Type*} [Lattice α] [LE τ] (F : α → τ → ℝ) (X : Set α) (T : Set τ) :
    Prop :=
  ∀ X₁ ⊆ X, ∀ X₂ ⊆ X, IsSublattice X₁ → IsSublattice X₂ → InducedLE X₁ X₂ → ∀ t₁ ∈ T, ∀ t₂ ∈ T,
    t₁ ≤ t₂ → InducedLE (argmaxOn (fun x => F x t₁) X₁) (argmaxOn (fun x => F x t₂) X₂)

/-- A linear function of one variable is a valuation. -/
theorem firm_max_add_min_mul (d a b : ℝ) : d * (a ⊔ b) + d * (a ⊓ b) = d * a + d * b := by
  rw [← mul_add, max_add_min, mul_add]

/-- A constant does not change the set of maximizers. -/
theorem necessity_argmax_congr {α : Type*} {F G : α → ℝ} {S : Set α} (C : ℝ)
    (h : ∀ x ∈ S, F x = G x + C) : argmaxOn F S = argmaxOn G S := by
  ext x
  constructor
  · rintro ⟨hx, ho⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := ho y hy
    rw [h x hx, h y hy] at this
    linarith
  · rintro ⟨hx, ho⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [h x hx, h y hy]
    linarith [ho y hy]

/-- **Theorems 2.8.10 and 2.8.11 with their converse, as used for Theorem 3.3.6**: the sets of
maximizers of `f x t + q · x` are increasing in `(t, X)` for each vector `q` if and only if `f` is
supermodular in `x` and has increasing differences in `(x, t)`. -/
theorem necessity_iff {ι τ : Type*} [Fintype ι] [Lattice τ] {f : (ι → ℝ) → τ → ℝ}
    {X : Set (ι → ℝ)} {T : Set τ} (hX : IsSublattice X) :
    (∀ q : ι → ℝ, ArgmaxIncreasing (fun x t => f x t + ∑ i, q i * x i) X T) ↔
      (∀ t ∈ T, SupermodularOn (fun x => f x t) X) ∧ IncreasingDiffOn f (X ×ˢ T) := by
  constructor
  · intro h
    refine ⟨fun t ht => theorem_2_8_10_solutions hX fun q S hSX _ hS s _ r _ hsr => ?_,
      theorem_2_8_11_solutions fun q X' hX' hs _ s hs' r hr hsr => ?_⟩
    · exact h q (S s) (hSX s) (S r) (hSX r)
        (inducedLE_self_iff.1 (hS (Set.mem_univ s) (Set.mem_univ s) le_rfl))
        (inducedLE_self_iff.1 (hS (Set.mem_univ r) (Set.mem_univ r) le_rfl))
        (hS (Set.mem_univ s) (Set.mem_univ r) hsr) t ht t ht le_rfl
    · exact h q X' hX' X' hX' hs hs (inducedLE_self_iff.2 hs) s hs'.1 r hr.1 hsr
  · rintro ⟨h1, h2⟩ q X₁ h₁ X₂ h₂ - - h12 t₁ ht₁ t₂ ht₂ ht
    have h3 := (claim_3_3_chain_convention (F := fun x t => f x t + ∑ i, q i * x i) hX
      (T := T)).2 ⟨fun t ht => converses_add_separable (h1 t ht) (claim_2_7_linear_separable q),
        fun x y s t hxy hst a b c d => by
          have := h2 hxy hst a b c d
          simp only
          linarith⟩
    exact firm_statics_argmax (F := fun x t => f x t + ∑ i, q i * x i) (h3.pair ht₁ ht₂ ht) h₁ h₂
      h12 (.inl rfl) (.inr rfl) ht

/-! ### Parts (a), (b) and (e) -/

/-- **Theorem 3.3.6(a)** (Topkis, p. 122), as an equivalence: let the production cost be `c z` with
`c ≠ p`, and let demand be `μ(p, t) + q · x`. The set of optimal decisions is increasing in `(t, X)`
for each vector `q` if and only if the cost `k(x, t)` is submodular in `x` and has decreasing
differences in `(x, t)`. The theorem in the book is the implication from left to right. -/
theorem theorem_3_3_6_a {ι τ : Type*} [Fintype ι] [Lattice τ] {μ : ℝ → τ → ℝ}
    {k : (ι → ℝ) → τ → ℝ} {p c : ℝ} (hc : c ≠ p) {X : Set (ι → ℝ)} {T : Set τ}
    (hX : IsSublattice X) :
    (∀ q : ι → ℝ, ArgmaxIncreasing (fun x t => firmProfit (fun p x t => μ p t + ∑ i, q i * x i)
      (fun z _ _ => c * z) k p x t) X T) ↔
      (∀ t ∈ T, SubmodularOn (fun x => k x t) X) ∧ DecreasingDiffOn k (X ×ˢ T) := by
  have hpc : p - c ≠ 0 := sub_ne_zero.2 hc.symm
  have h1 : ∀ q : ι → ℝ, (fun (x : ι → ℝ) t => firmProfit (fun p x t => μ p t + ∑ i, q i * x i)
      (fun z _ _ => c * z) k p x t) =
        fun x t => ((p - c) * μ p t - k x t) + ∑ i, ((p - c) * q i) * x i := by
    intro q
    funext x t
    simp only [firmProfit, mul_assoc, ← Finset.mul_sum]
    ring
  have h2 := necessity_iff (f := fun x t => (p - c) * μ p t - k x t) (T := T) hX
  simp only [h1]
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h2.1 fun q => by
      have h5 := h fun i => q i / (p - c)
      simpa only [mul_div_cancel₀ _ hpc] using h5
    refine ⟨fun t ht => submodularOn_iff.2 fun x hx y hy => ?_,
      decreasingDiffOn_iff.2 fun x y s t hxy hst a b c d => ?_⟩
    · have := h3 t ht hx hy
      simp only at this
      linarith
    · have := h4 hxy hst a b c d
      simp only at this
      linarith
  · rintro ⟨h3, h4⟩ q
    refine h2.2 ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst a b c d => ?_⟩ _
    · have := submodularOn_iff.1 (h3 t ht) hx hy
      simp only
      linarith
    · have := decreasingDiffOn_iff.1 h4 hxy hst a b c d
      simp only
      linarith

/-- **Theorem 3.3.6(b)** (Topkis, p. 122), as an equivalence: let the production cost be `c z` with
`c < p`, and let the other costs be `k(t) + q · x`. The set of optimal decisions is increasing in
`(t, X)` for each vector `q` if and only if demand is supermodular in `x` and has increasing
differences in `(x, t)`. -/
theorem theorem_3_3_6_b {ι τ : Type*} [Fintype ι] [Lattice τ] {μ : ℝ → (ι → ℝ) → τ → ℝ}
    {k : τ → ℝ} {p c : ℝ} (hc : c < p) {X : Set (ι → ℝ)} {T : Set τ} (hX : IsSublattice X) :
    (∀ q : ι → ℝ, ArgmaxIncreasing (fun x t => firmProfit μ (fun z _ _ => c * z)
      (fun x t => k t + ∑ i, q i * x i) p x t) X T) ↔
      (∀ t ∈ T, SupermodularOn (fun x => μ p x t) X) ∧
        IncreasingDiffOn (fun x t => μ p x t) (X ×ˢ T) := by
  have hpc : 0 < p - c := sub_pos.2 hc
  have h1 : ∀ q : ι → ℝ, (fun (x : ι → ℝ) t => firmProfit μ (fun z _ _ => c * z)
      (fun x t => k t + ∑ i, q i * x i) p x t) =
        fun x t => ((p - c) * μ p x t - k t) + ∑ i, (-q i) * x i := by
    intro q
    funext x t
    simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
    ring
  have h2 := necessity_iff (f := fun x t => (p - c) * μ p x t - k t) (T := T) hX
  simp only [h1]
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h2.1 fun q => by
      have h5 := h fun i => -q i
      simpa only [neg_neg] using h5
    refine ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst a b c d => ?_⟩
    · have := h3 t ht hx hy
      simp only at this
      exact le_of_mul_le_mul_left (by linarith) hpc
    · have := h4 hxy hst a b c d
      simp only at this
      exact le_of_mul_le_mul_left (by linarith) hpc
  · rintro ⟨h3, h4⟩ q
    refine h2.2 ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst a b c d => ?_⟩ _
    · have := mul_le_mul_of_nonneg_left (h3 t ht hx hy) hpc.le
      simp only at this ⊢
      linarith
    · have := mul_le_mul_of_nonneg_left (h4 hxy hst a b c d) hpc.le
      simp only at this ⊢
      linarith

/-- **Theorem 3.3.6(e)** (Topkis, p. 122), as an equivalence: let demand be a constant `u`, and let
the other costs be `k(t) + q · x`. The set of optimal decisions is increasing in `(t, X)` for each
vector `q` if and only if the production cost `c(u, x, t)` is submodular in `x` and has decreasing
differences in `(x, t)`. -/
theorem theorem_3_3_6_e {ι τ : Type*} [Fintype ι] [Lattice τ] {c : ℝ → (ι → ℝ) → τ → ℝ}
    {k : τ → ℝ} {p u : ℝ} {X : Set (ι → ℝ)} {T : Set τ} (hX : IsSublattice X) :
    (∀ q : ι → ℝ, ArgmaxIncreasing (fun x t => firmProfit (fun _ _ _ => u) c
      (fun x t => k t + ∑ i, q i * x i) p x t) X T) ↔
      (∀ t ∈ T, SubmodularOn (fun x => c u x t) X) ∧
        DecreasingDiffOn (fun x t => c u x t) (X ×ˢ T) := by
  have h1 : ∀ q : ι → ℝ, (fun (x : ι → ℝ) t => firmProfit (fun _ _ _ => u) c
      (fun x t => k t + ∑ i, q i * x i) p x t) =
        fun x t => (p * u - c u x t - k t) + ∑ i, (-q i) * x i := by
    intro q
    funext x t
    simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
    ring
  have h2 := necessity_iff (f := fun x t => p * u - c u x t - k t) (T := T) hX
  simp only [h1]
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h2.1 fun q => by
      have h5 := h fun i => -q i
      simpa only [neg_neg] using h5
    refine ⟨fun t ht => submodularOn_iff.2 fun x hx y hy => ?_,
      decreasingDiffOn_iff.2 fun x y s t hxy hst a b c d => ?_⟩
    · have := h3 t ht hx hy
      simp only at this
      linarith
    · have := h4 hxy hst a b c d
      simp only at this
      linarith
  · rintro ⟨h3, h4⟩ q
    refine h2.2 ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst a b c d => ?_⟩ _
    · have := submodularOn_iff.1 (h3 t ht) hx hy
      simp only
      linarith
    · have := decreasingDiffOn_iff.1 h4 hxy hst a b c d
      simp only at this ⊢
      linarith

/-! ### Parts (c) and (d) -/

/-- The step "letting `c` be sufficiently small" in the proof of Theorem 3.3.6(c) (Topkis, p. 123),
with `s` for `p' - c` and `g` for the difference of the two prices. -/
theorem necessity_scaling {g a b : ℝ} (hg : 0 < g) (h : ∀ s, 0 ≤ s → s * a ≤ (s + g) * b) :
    0 ≤ b ∧ a ≤ b := by
  have h0 : 0 ≤ b := by
    have h1 := h 0 le_rfl
    rw [zero_mul, zero_add] at h1
    exact nonneg_of_mul_nonneg_right h1 hg
  refine ⟨h0, ?_⟩
  by_contra hab
  rw [not_le] at hab
  have h1 : 0 < a - b := sub_pos.2 hab
  have h2 := h ((g * b + 1) / (a - b)) (div_nonneg (by nlinarith) h1.le)
  have h3 : (g * b + 1) / (a - b) * (a - b) = g * b + 1 := div_mul_cancel₀ _ h1.ne'
  nlinarith

/-- For two prices `p ≤ r` that are at least `c`, the increments `a` and `b` of demand at the two
prices give ordered increments of the operating profit. -/
theorem necessity_margin {p r c a b : ℝ} (hc : c ≤ p) (hpr : p ≤ r) (hb : 0 ≤ b) (hab : a ≤ b) :
    (p - c) * a ≤ (r - c) * b := by
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hab), mul_nonneg (sub_nonneg.2 hpr) hb]

/-- **Theorem 3.3.6(c), corrected** (Topkis, p. 122). Let the production cost be `c z` and let the
other costs be `k(t) + q · x`. Suppose that for each vector `q`, each unit cost `c` and each
sublattice of `X` the set of optimal decisions is increasing in the price, for the prices in `P`
that are at least `c`. Then demand has increasing differences in `(p, x)`, and it is increasing in
`x` at each price in `P` that is not the least one. -/
theorem theorem_3_3_6_c {ι τ : Type*} [Fintype ι] {μ : ℝ → (ι → ℝ) → τ → ℝ} {k : τ → ℝ}
    {P : Set ℝ} {X : Set (ι → ℝ)} {t : τ}
    (h : ∀ (q : ι → ℝ) (c : ℝ), ∀ X' ⊆ X, IsSublattice X' → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c ≤ p₁ →
      p₁ ≤ p₂ → InducedLE
        (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x t => k t + ∑ i, q i * x i)
          p₁ x t) X')
        (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x t => k t + ∑ i, q i * x i)
          p₂ x t) X')) :
    (∀ p ∈ P, (∃ r ∈ P, r < p) → MonotoneOn (fun x => μ p x t) X) ∧
      IncreasingDiffOn (fun p x => μ p x t) (P ×ˢ X) := by
  have h1 : ∀ c, IncreasingDiffOn (fun x p => (p - c) * μ p x t - k t) (X ×ˢ (P ∩ Set.Ici c)) := by
    intro c
    refine theorem_2_8_11_solutions fun q X' hX' hs _ p₁ hp₁ p₂ hp₂ hp => ?_
    have h2 := h (fun i => -q i) c X' hX' hs p₁ hp₁.1.1 p₂ hp₂.1.1 hp₁.1.2 hp
    have h3 : ∀ p : ℝ, (fun x : ι → ℝ => firmProfit μ (fun z _ _ => c * z)
        (fun x t => k t + ∑ i, -q i * x i) p x t) =
          fun x => (p - c) * μ p x t - k t + ∑ i, q i * x i := by
      intro p
      funext x
      simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [h3, h3] at h2
    exact h2
  have key : ∀ p ∈ P, ∀ r ∈ P, p < r → ∀ x ∈ X, ∀ y ∈ X, x ≤ y →
      0 ≤ μ r y t - μ r x t ∧ μ p y t - μ p x t ≤ μ r y t - μ r x t := by
    intro p hp r hr hpr x hx y hy hxy
    refine necessity_scaling (sub_pos.2 hpr) fun s hs => ?_
    have h2 := h1 (p - s) hxy hpr.le ⟨hx, hp, by simpa using hs⟩ ⟨hy, hp, by simpa using hs⟩
      ⟨hx, hr, by simp only [Set.mem_Ici]; linarith⟩ ⟨hy, hr, by simp only [Set.mem_Ici]; linarith⟩
    simp only at h2
    linarith
  refine ⟨fun p hp ⟨r, hr, hrp⟩ x hx y hy hxy => sub_nonneg.1 (key r hr p hp hrp x hx y hy hxy).1,
    fun p r x y hpr hxy a _ _ d => ?_⟩
  rcases hpr.eq_or_lt with rfl | hpr
  · exact le_rfl
  · exact (key p a.1 r d.1 hpr x a.2 y d.2 hxy).2

/-- **The converse of the corrected Theorem 3.3.6(c)**, for a demand that is supermodular in the
decision. So the hypotheses of `theorem_3_3_6_c` can be satisfied, and its conclusion cannot be
improved. -/
theorem theorem_3_3_6_c_converse {ι τ : Type*} [Fintype ι] {μ : ℝ → (ι → ℝ) → τ → ℝ} {k : τ → ℝ}
    {P : Set ℝ} {X : Set (ι → ℝ)} {t : τ} (hs : ∀ p ∈ P, SupermodularOn (fun x => μ p x t) X)
    (hm : ∀ p ∈ P, (∃ r ∈ P, r < p) → MonotoneOn (fun x => μ p x t) X)
    (hd : IncreasingDiffOn (fun p x => μ p x t) (P ×ˢ X)) (q : ι → ℝ) (c : ℝ) :
    ∀ X' ⊆ X, IsSublattice X' → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c ≤ p₁ → p₁ ≤ p₂ → InducedLE
      (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x t => k t + ∑ i, q i * x i)
        p₁ x t) X')
      (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x t => k t + ∑ i, q i * x i)
        p₂ x t) X') := by
  intro X' hX' hs' p₁ hp₁ p₂ hp₂ hc hp
  have h3 : ∀ p : ℝ, (fun x : ι → ℝ => firmProfit μ (fun z _ _ => c * z)
      (fun x t => k t + ∑ i, q i * x i) p x t) =
        fun x => (p - c) * μ p x t - k t + ∑ i, -q i * x i := by
    intro p
    funext x
    simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [h3, h3]
  have hsub : ({p₁, p₂} : Set ℝ) ⊆ P := by
    rintro p (rfl | rfl) <;> assumption
  have hcp : ∀ p ∈ ({p₁, p₂} : Set ℝ), c ≤ p := by
    rintro p (rfl | rfl)
    exacts [hc, hc.trans hp]
  refine (necessity_iff (f := fun x p => (p - c) * μ p x t - k t) (T := {p₁, p₂}) hs').2
    ⟨fun p hp' x hx y hy => ?_, fun x y p r hxy hpr a _ _ d => ?_⟩ (fun i => -q i) X' subset_rfl X'
    subset_rfl hs' hs' (inducedLE_self_iff.2 hs') p₁ (.inl rfl) p₂ (.inr rfl) hp
  · have h1 := mul_le_mul_of_nonneg_left (hs p (hsub hp') (hX' hx) (hX' hy))
      (sub_nonneg.2 (hcp p hp'))
    simp only at h1 ⊢
    linarith
  · rcases hpr.eq_or_lt with rfl | hpr
    · exact le_of_eq (by ring)
    have h1 := hm r (hsub d.2) ⟨p, hsub a.2, hpr⟩ (hX' a.1) (hX' d.1) hxy
    have h2 := hd hpr.le hxy ⟨hsub a.2, hX' a.1⟩ ⟨hsub d.2, hX' a.1⟩ ⟨hsub a.2, hX' d.1⟩
      ⟨hsub d.2, hX' d.1⟩
    simp only at h1 h2
    have h3 := necessity_margin (hcp p a.2) hpr.le (sub_nonneg.2 h1)
      (a := μ p y t - μ p x t) (by linarith)
    simp only
    linarith

/-- **Theorem 3.3.6(c) as printed is false**: demand need not be increasing in the decision at the
least price. For the prices `0` and `1`, one decision variable in `[0, 1]`, and the positive demand
`5 + (2 p - 1) x`, all hypotheses hold, but at the price `0` demand decreases in `x`. -/
theorem theorem_3_3_6_c_printed_false :
    ∃ (μ : ℝ → (Fin 1 → ℝ) → Unit → ℝ) (P : Set ℝ) (X : Set (Fin 1 → ℝ)),
      (∀ p ∈ P, ∀ x ∈ X, 0 < μ p x ()) ∧
      (∀ (q : Fin 1 → ℝ) (c : ℝ), ∀ X' ⊆ X, IsSublattice X' → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c ≤ p₁ →
        p₁ ≤ p₂ → InducedLE
          (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x _ => 0 + ∑ i, q i * x i)
            p₁ x ()) X')
          (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x _ => 0 + ∑ i, q i * x i)
            p₂ x ()) X')) ∧
      ¬ ∀ p ∈ P, MonotoneOn (fun x => μ p x ()) X := by
  refine ⟨fun p x _ => 5 + (2 * p - 1) * x 0, {0, 1}, Set.Icc 0 1, ?_, ?_, fun h => ?_⟩
  · rintro p (rfl | rfl) x hx
    · linarith [hx.2 0, show (1 : Fin 1 → ℝ) 0 = 1 from rfl]
    · linarith [hx.1 0, show (0 : Fin 1 → ℝ) 0 = 0 from rfl]
  · refine theorem_3_3_6_c_converse (k := fun _ => 0) (fun p _ x _ y _ => ?_) ?_ ?_
    · have h1 := firm_max_add_min_mul (2 * p - 1) (x 0) (y 0)
      simp only [Pi.sup_apply, Pi.inf_apply]
      linarith
    · rintro p (rfl | rfl) ⟨r, rfl | rfl, hr⟩ x _ y _ hxy
      · exact absurd hr (lt_irrefl _)
      · exact absurd hr (by norm_num)
      · simp only
        linarith [hxy 0]
      · exact absurd hr (lt_irrefl _)
    · intro p r x y hpr hxy _ _ _ _
      simp only
      nlinarith [mul_nonneg (sub_nonneg.2 hpr) (sub_nonneg.2 (hxy 0))]
  · have h1 := h 0 (.inl rfl) (a := 0) ⟨le_rfl, zero_le_one⟩ (b := 1) ⟨zero_le_one, le_rfl⟩
      zero_le_one
    simp only [Pi.zero_apply, Pi.one_apply] at h1
    norm_num at h1

/-- Two prices suffice for increasing differences: if for each linear perturbation `q p` the sets of
maximizers on `{a, b}` are ordered, then so are the increments. -/
theorem necessity_two_prices {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ q : ℝ, InducedLE (argmaxOn (fun p => f p + q * p) {a, b})
      (argmaxOn (fun p => g p + q * p) {a, b})) : f b - f a ≤ g b - g a := by
  by_contra hcon
  rw [not_le] at hcon
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : (f b - f a) / (b - a) * (b - a) = f b - f a := div_mul_cancel₀ _ hba.ne'
  have h2 := h (-((f b - f a) / (b - a)))
  set s := (f b - f a) / (b - a)
  have h3 : b ∈ argmaxOn (fun p => f p + -s * p) {a, b} := by
    refine ⟨.inr rfl, ?_⟩
    rintro p (rfl | rfl)
    · simp only
      linarith
    · exact le_rfl
  have h4 : a ∈ argmaxOn (fun p => g p + -s * p) {a, b} := by
    refine ⟨.inl rfl, ?_⟩
    rintro p (rfl | rfl)
    · exact le_rfl
    · simp only
      linarith
  have h5 := (h2 h3 h4).2.2 a (.inl rfl)
  rw [sup_eq_left.2 hab.le] at h5
  simp only at h5
  linarith

/-- **Theorem 3.3.6(d), corrected** (Topkis, p. 122), as an equivalence. Let the production cost be
`c z` and let demand be `μ(p, x, t) + q`. For each number `q`, each unit cost `c` and each set `P'`
of prices in `P` that are at least `c`, the set of optimal prices is increasing in `t`, if and only
if `μ` has increasing differences in `(p, t)` and is increasing in `t` at each price in `P` that is
not the least one. -/
theorem theorem_3_3_6_d {α τ : Type*} [Lattice τ] {μ : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {P : Set ℝ}
    {T : Set τ} {x : α} :
    (∀ q c : ℝ, ∀ P' ⊆ P, (∀ p ∈ P', c ≤ p) → ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≤ t₂ → InducedLE
      (argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z) k p x t₁) P')
      (argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z) k p x t₂)
        P')) ↔
      (∀ p ∈ P, (∃ r ∈ P, r < p) → MonotoneOn (fun t => μ p x t) T) ∧
        IncreasingDiffOn (fun p t => μ p x t) (P ×ˢ T) := by
  have h0 : ∀ (q c : ℝ) (P' : Set ℝ) (t : τ),
      argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z) k p x t) P' =
        argmaxOn (fun p => (p - c) * μ p x t + q * p) P' := fun q c P' t =>
    necessity_argmax_congr (-(q * c) - k x t) fun p _ => by
      simp only [firmProfit]
      ring
  simp only [h0]
  constructor
  · intro h
    have key : ∀ p ∈ P, ∀ r ∈ P, p < r → ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
        0 ≤ μ r x t - μ r x s ∧ μ p x t - μ p x s ≤ μ r x t - μ r x s := by
      intro p hp r hr hpr s hs t ht hst
      refine necessity_scaling (sub_pos.2 hpr) fun u hu => ?_
      have h1 := necessity_two_prices (f := fun y => (y - (p - u)) * μ y x s)
        (g := fun y => (y - (p - u)) * μ y x t) hpr fun q => h q (p - u) {p, r}
          (by rintro y (rfl | rfl) <;> assumption)
          (by rintro y (rfl | rfl) <;> linarith) s hs t ht hst
      linarith
    refine ⟨fun p hp ⟨r, hr, hrp⟩ s hs t ht hst =>
      sub_nonneg.1 (key r hr p hp hrp s hs t ht hst).1, fun p r s t hpr hst a _ _ d => ?_⟩
    rcases hpr.eq_or_lt with rfl | hpr
    · exact le_rfl
    · exact (key p a.1 r d.1 hpr s a.2 t d.2 hst).2
  · rintro ⟨hm, hd⟩ q c P' hP' hc t₁ ht₁ t₂ ht₂ ht
    refine problems_inducedLE (inducedLE_self_iff.2 (LinearOrder.isSublattice P'))
      fun p hp r hr => ?_
    rcases le_total p r with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]
      exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
    · rw [inf_eq_right.2 h, sup_eq_left.2 h]
      rcases h.eq_or_lt with rfl | h
      · exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
      have h1 := hm p (hP' hp) ⟨r, hP' hr, h⟩ ht₁ ht₂ ht
      have h2 := hd h.le ht ⟨hP' hr, ht₁⟩ ⟨hP' hp, ht₁⟩ ⟨hP' hr, ht₂⟩ ⟨hP' hp, ht₂⟩
      simp only at h1 h2
      have h3 := necessity_margin (hc r hr) h.le (sub_nonneg.2 h1)
        (a := μ r x t₂ - μ r x t₁) (by linarith)
      exact ⟨fun h4 => by linarith, fun h4 => by linarith⟩

/-- **Theorem 3.3.6(d) as printed is false**: demand need not be increasing in the parameter at the
least price. For the prices `0` and `1` and the positive demand `5 + (2 p - 1) t`, `t` in `[0, 1]`,
all hypotheses hold, but at the price `0` demand decreases in `t`. -/
theorem theorem_3_3_6_d_printed_false :
    ∃ (μ : ℝ → Unit → ℝ → ℝ) (P T : Set ℝ),
      (∀ p ∈ P, ∀ t ∈ T, 0 < μ p () t) ∧
      (∀ q c : ℝ, ∀ P' ⊆ P, (∀ p ∈ P', c ≤ p) → ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≤ t₂ → InducedLE
        (argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z)
          (fun _ _ => 0) p () t₁) P')
        (argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z)
          (fun _ _ => 0) p () t₂) P')) ∧
      ¬ ∀ p ∈ P, MonotoneOn (fun t => μ p () t) T := by
  refine ⟨fun p _ t => 5 + (2 * p - 1) * t, {0, 1}, Set.Icc 0 1, ?_, theorem_3_3_6_d.2 ⟨?_, ?_⟩,
    fun h => ?_⟩
  · rintro p (rfl | rfl) t ht
    · linarith [ht.2]
    · linarith [ht.1]
  · rintro p (rfl | rfl) ⟨r, rfl | rfl, hr⟩ s _ t _ hst
    · exact absurd hr (lt_irrefl _)
    · exact absurd hr (by norm_num)
    · simp only
      linarith
    · exact absurd hr (lt_irrefl _)
  · intro p r s t hpr hst _ _ _ _
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 hpr) (sub_nonneg.2 hst)]
  · have h1 := h 0 (.inl rfl) (a := 0) ⟨le_rfl, zero_le_one⟩ (b := 1) ⟨zero_le_one, le_rfl⟩
      zero_le_one
    norm_num at h1

/-! ### Part (f) -/

/-- The linear demand of Theorem 3.3.6(f) (Topkis, p. 123). -/
def linearDemand {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (e : ℝ)
    (x : ι → ℝ) (t : κ → ℝ) : ℝ :=
  ∑ i, a i * x i + ∑ j, b j * t j + e

/-- A change of one coordinate of the vector in a linear form. -/
theorem necessity_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a x : ι → ℝ) (i : ι) (s : ℝ) :
    ∑ j, a j * (x + Pi.single i s : ι → ℝ) j = ∑ j, a j * x j + a i * s := by
  simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]

/-- **Theorem 3.3.6(f) on orthants** (Topkis, p. 123), as an equivalence. Let demand be linear and
strictly increasing in `(x, t)`, and let the production cost `c(z)` be continuous. The decision and
the parameter have the lower bounds `x₀` and `t₀` only. The set of optimal decisions is increasing
in `t` for each sublattice of feasible decisions and for each vector `q` if and only if the
production cost is concave on the set of all levels of demand. -/
theorem theorem_3_3_6_f {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {a : ι → ℝ}
    {b : κ → ℝ} {e p : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {c : ℝ → ℝ} {k : (κ → ℝ) → ℝ}
    {x₀ : ι → ℝ} {t₀ : κ → ℝ} (hc : ContinuousOn c (Set.Ici (linearDemand a b e x₀ t₀))) :
    (∀ q : ι → ℝ, ∀ X' ⊆ Set.Ici x₀, IsSublattice X' → X'.Nonempty → ∀ t₁ ∈ Set.Ici t₀,
      ∀ t₂ ∈ Set.Ici t₀, t₁ ≤ t₂ → InducedLE
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand a b e) (fun z _ _ => c z)
          (fun x t => k t + ∑ i, q i * x i) p x t₁) X')
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand a b e) (fun z _ _ => c z)
          (fun x t => k t + ∑ i, q i * x i) p x t₂) X')) ↔
      ConcaveOn ℝ (Set.Ici (linearDemand a b e x₀ t₀)) c := by
  classical
  have h1 : ∀ (q : ι → ℝ) (t : κ → ℝ), (fun x : ι → ℝ => firmProfit (fun _ => linearDemand a b e)
      (fun z _ _ => c z) (fun x t => k t + ∑ i, q i * x i) p x t) =
        fun x => (p * linearDemand a b e x t - c (linearDemand a b e x t) - k t) +
          ∑ i, -q i * x i := by
    intro q t
    funext x
    simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
    ring
  simp only [h1]
  constructor
  · intro h
    have h2 : IncreasingDiffOn (fun x t => p * linearDemand a b e x t -
        c (linearDemand a b e x t) - k t) (Set.Ici x₀ ×ˢ Set.Ici t₀) :=
      theorem_2_8_11_solutions fun q X' hX' hs hne t₁ ht₁ t₂ ht₂ ht => by
        have h3 := h (fun i => -q i) X' hX' hs hne t₁ ht₁.1 t₂ ht₂.1 ht
        simpa only [neg_neg] using h3
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨j⟩ := ‹Nonempty κ›
    have h4 : ConvexOn ℝ (Set.Ici (linearDemand a b e x₀ t₀)) fun z => -c z := by
      refine convexOn_of_midpoint (convex_Ici _) (hc.neg.mono interior_subset)
        fun y hy z _ hyz => ?_
      set m := linearDemand a b e x₀ t₀ with hm
      have hy : m ≤ y := hy
      have hs : 0 ≤ (y - m) / a i := div_nonneg (sub_nonneg.2 hy) (ha i).le
      have hu : 0 ≤ (z - y) / 2 / a i := div_nonneg (by linarith) (ha i).le
      have hv : 0 ≤ (z - y) / 2 / b j := div_nonneg (by linarith) (hb j).le
      have k1 : a i * ((y - m) / a i) = y - m := mul_div_cancel₀ _ (ha i).ne'
      have k2 : a i * ((z - y) / 2 / a i) = (z - y) / 2 := mul_div_cancel₀ _ (ha i).ne'
      have k3 : b j * ((z - y) / 2 / b j) = (z - y) / 2 := mul_div_cancel₀ _ (hb j).ne'
      have l1 : x₀ ≤ x₀ + Pi.single i ((y - m) / a i) :=
        le_add_of_nonneg_right (Pi.single_nonneg.2 hs)
      have l2 : x₀ + Pi.single i ((y - m) / a i) ≤
          x₀ + Pi.single i ((y - m) / a i) + Pi.single i ((z - y) / 2 / a i) :=
        le_add_of_nonneg_right (Pi.single_nonneg.2 hu)
      have l3 : t₀ ≤ t₀ + Pi.single j ((z - y) / 2 / b j) :=
        le_add_of_nonneg_right (Pi.single_nonneg.2 hv)
      have h5 := h2 l2 l3 ⟨l1, Set.mem_Ici.2 le_rfl⟩
        ⟨l1.trans l2, Set.mem_Ici.2 le_rfl⟩ ⟨l1, l3⟩ ⟨l1.trans l2, l3⟩
      have e1 : linearDemand a b e (x₀ + Pi.single i ((y - m) / a i)) t₀ = y := by
        simp only [linearDemand, necessity_sum_single, k1] at hm ⊢
        linarith
      have e2 : linearDemand a b e (x₀ + Pi.single i ((y - m) / a i) +
          Pi.single i ((z - y) / 2 / a i)) t₀ = (y + z) / 2 := by
        simp only [linearDemand, necessity_sum_single, k1, k2] at hm ⊢
        linarith
      have e3 : linearDemand a b e (x₀ + Pi.single i ((y - m) / a i))
          (t₀ + Pi.single j ((z - y) / 2 / b j)) = (y + z) / 2 := by
        simp only [linearDemand, necessity_sum_single, k1, k3] at hm ⊢
        linarith
      have e4 : linearDemand a b e (x₀ + Pi.single i ((y - m) / a i) +
          Pi.single i ((z - y) / 2 / a i)) (t₀ + Pi.single j ((z - y) / 2 / b j)) = z := by
        simp only [linearDemand, necessity_sum_single, k1, k2, k3] at hm ⊢
        linarith
      simp only [e1, e2, e3, e4] at h5
      linarith
    exact neg_convexOn_iff.1 h4
  · intro h q X' hX' hs _ t₁ ht₁ t₂ ht₂ ht
    have mono : ∀ x y : ι → ℝ, ∀ s t : κ → ℝ, x ≤ y → s ≤ t →
        linearDemand a b e x s ≤ linearDemand a b e y t := by
      intro x y s t hxy hst
      have h3 : ∑ i, a i * x i ≤ ∑ i, a i * y i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (ha i).le
      have h4 : ∑ j, b j * s j ≤ ∑ j, b j * t j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hst j) (hb j).le
      simp only [linearDemand]
      linarith
    have sumv : ∀ {ν : Type _} [Fintype ν] (d v w : ν → ℝ),
        ∑ i, d i * (v ⊔ w) i + ∑ i, d i * (v ⊓ w) i = ∑ i, d i * v i + ∑ i, d i * w i := by
      intro ν _ d v w
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := firm_max_add_min_mul (d i) (v i) (w i)
      simpa only [Pi.sup_apply, Pi.inf_apply] using this
    refine (necessity_iff (f := fun x t => p * linearDemand a b e x t -
      c (linearDemand a b e x t) - k t) (T := Set.Ici t₀) hs).2 ⟨fun t ht' x hx y hy => ?_,
        fun x y s t hxy hst k1 _ _ k4 => ?_⟩ (fun i => -q i) X' subset_rfl X' subset_rfl hs hs
        (inducedLE_self_iff.2 hs) t₁ ht₁ t₂ ht₂ ht
    · have h3 := sumv a x y
      have h4 := profit_convex_increment h.neg (a := linearDemand a b e (x ⊓ y) t)
        (b := linearDemand a b e x t) (d := linearDemand a b e (x ⊔ y) t)
        (mono _ _ _ _ (hX' (hs.infClosed hx hy)) ht') (mono _ _ _ _ (hX' (hs.supClosed hx hy)) ht')
        (mono _ _ _ _ inf_le_left le_rfl) (mono _ _ _ _ le_sup_left le_rfl)
      have h5 : linearDemand a b e (x ⊓ y) t + linearDemand a b e (x ⊔ y) t -
          linearDemand a b e x t = linearDemand a b e y t := by
        simp only [linearDemand]
        linarith
      rw [h5] at h4
      simp only [Pi.neg_apply] at h4
      have h6 : p * (linearDemand a b e (x ⊓ y) t + linearDemand a b e (x ⊔ y) t) =
          p * (linearDemand a b e x t + linearDemand a b e y t) := by
        rw [← h5]
        ring
      linarith
    · have h4 := profit_convex_increment h.neg (a := linearDemand a b e x s)
        (b := linearDemand a b e y s) (d := linearDemand a b e y t)
        (mono _ _ _ _ (hX' k1.1) k1.2) (mono _ _ _ _ (hX' k4.1) k4.2)
        (mono _ _ _ _ hxy le_rfl) (mono _ _ _ _ le_rfl hst)
      have h5 : linearDemand a b e x s + linearDemand a b e y t - linearDemand a b e y s =
          linearDemand a b e x t := by
        simp only [linearDemand]
        ring
      have h6 : p * (linearDemand a b e x s + linearDemand a b e y t) =
          p * (linearDemand a b e x t + linearDemand a b e y s) := by
        rw [← h5]
        ring
      rw [h5] at h4
      simp only [Pi.neg_apply] at h4
      simp only
      linarith

/-- **Theorem 3.3.6(f)** (Topkis, p. 123) for all vectors `x` in `ℝⁿ` and `t` in `ℝᵐ`: if demand is
linear and strictly increasing in `(x, t)`, the production cost `c(z)` is continuous, and the set of
optimal decisions is increasing in `t` for each nonempty sublattice of feasible decisions and for
each vector `q`, then `c` is concave. -/
theorem theorem_3_3_6_f_univ {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {a : ι → ℝ} {b : κ → ℝ} {e p : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {c : ℝ → ℝ}
    {k : (κ → ℝ) → ℝ} (hc : Continuous c)
    (h : ∀ q : ι → ℝ, ∀ X' : Set (ι → ℝ), IsSublattice X' → X'.Nonempty → ∀ t₁ t₂ : κ → ℝ,
      t₁ ≤ t₂ → InducedLE
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand a b e) (fun z _ _ => c z)
          (fun x t => k t + ∑ i, q i * x i) p x t₁) X')
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand a b e) (fun z _ _ => c z)
          (fun x t => k t + ∑ i, q i * x i) p x t₂) X')) :
    ConcaveOn ℝ Set.univ c := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have key : ∀ m : ℝ, ConcaveOn ℝ (Set.Ici m) c := by
    intro m
    have h1 : linearDemand a b e (0 + Pi.single i ((m - e) / a i)) 0 = m := by
      have k1 : a i * ((m - e) / a i) = m - e := mul_div_cancel₀ _ (ha i).ne'
      simp only [linearDemand, necessity_sum_single, k1, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero]
      ring
    have h2 := (theorem_3_3_6_f (p := p) (k := k) ha hb (e := e) (c := c)
      (x₀ := 0 + Pi.single i ((m - e) / a i)) (t₀ := 0) hc.continuousOn).1
        fun q X' _ hs hne t₁ _ t₂ _ ht => h q X' hs hne t₁ t₂ ht
    rwa [h1] at h2
  refine ⟨convex_univ, fun y _ z _ α β hα hβ hαβ => ?_⟩
  exact (key (y ⊓ z)).2 (Set.mem_Ici.2 inf_le_left) (Set.mem_Ici.2 inf_le_right) hα hβ hαβ

/-- **An instance of Theorem 3.3.6(f)** with a strictly concave cost: one decision, one parameter,
demand `x + t`, and `c(z) = -z²`. -/
theorem theorem_3_3_6_f_instance :
    ∀ q : Fin 1 → ℝ, ∀ X' ⊆ Set.Ici (0 : Fin 1 → ℝ), IsSublattice X' → X'.Nonempty →
      ∀ t₁ ∈ Set.Ici (0 : Fin 1 → ℝ), ∀ t₂ ∈ Set.Ici (0 : Fin 1 → ℝ), t₁ ≤ t₂ → InducedLE
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
          (fun z _ _ => -z ^ 2) (fun x _ => 0 + ∑ i, q i * x i) 1 x t₁) X')
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
          (fun z _ _ => -z ^ 2) (fun x _ => 0 + ∑ i, q i * x i) 1 x t₂) X') := by
  refine (theorem_3_3_6_f (c := fun z => -z ^ 2) (k := fun _ => 0) (fun _ => one_pos)
    (fun _ => one_pos) (by fun_prop)).2 ⟨convex_Ici _, fun y _ z _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y - z))]

/-- **Theorem 3.3.6(f) as printed is false** if the set `T` of parameters may be any set, as in the
model of p. 103. For the two parameters `0` and `1`, demand `x + t`, and the production cost
`cos (2 π z)`, the set of optimal decisions does not depend on the parameter, so it is increasing;
the cost is continuous but not concave. -/
theorem theorem_3_3_6_f_printed_false :
    ∃ (c : ℝ → ℝ) (T : Set (Fin 1 → ℝ)), Continuous c ∧ T.Nontrivial ∧
      (∀ (p : ℝ) (q : Fin 1 → ℝ) (X' : Set (Fin 1 → ℝ)), IsSublattice X' → X'.Nonempty →
        ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≤ t₂ → InducedLE
          (argmaxOn (fun x => firmProfit (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
            (fun z _ _ => c z) (fun x _ => 0 + ∑ i, q i * x i) p x t₁) X')
          (argmaxOn (fun x => firmProfit (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
            (fun z _ _ => c z) (fun x _ => 0 + ∑ i, q i * x i) p x t₂) X')) ∧
      ¬ ConcaveOn ℝ Set.univ c := by
  refine ⟨fun z => Real.cos (z * (2 * Real.pi)), {0, 1}, by fun_prop,
    ⟨0, .inl rfl, 1, .inr rfl, zero_ne_one⟩, fun p q X' _ _ t₁ ht₁ t₂ ht₂ _ => ?_, fun h => ?_⟩
  · have hsub : ∀ S : Set (Fin 1 → ℝ), InducedLE S S := by
      intro S x hx y hy
      rcases le_total (x 0) (y 0) with h | h
      · have h' : x ≤ y := fun i => by rwa [Subsingleton.elim i 0]
        exact ⟨by rwa [inf_eq_left.2 h'], by rwa [sup_eq_right.2 h']⟩
      · have h' : y ≤ x := fun i => by rwa [Subsingleton.elim i 0]
        exact ⟨by rwa [inf_eq_right.2 h'], by rwa [sup_eq_left.2 h']⟩
    have key : ∀ t ∈ ({0, 1} : Set (Fin 1 → ℝ)), argmaxOn (fun x => firmProfit
        (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
          (fun z _ _ => Real.cos (z * (2 * Real.pi))) (fun x _ => 0 + ∑ i, q i * x i) p x t) X' =
        argmaxOn (fun x => p * x 0 - Real.cos (x 0 * (2 * Real.pi)) - q 0 * x 0) X' := by
      rintro t (rfl | rfl)
      · refine necessity_argmax_congr 0 fun x _ => ?_
        simp [firmProfit, linearDemand]
      · refine necessity_argmax_congr p fun x _ => ?_
        have h1 : (x 0 + 1) * (2 * Real.pi) = x 0 * (2 * Real.pi) + 2 * Real.pi := by ring
        simp only [firmProfit, linearDemand, Finset.univ_unique, Finset.sum_singleton,
          Fin.default_eq_zero, Fin.isValue, one_mul, Pi.one_apply, add_zero, zero_add, h1,
          Real.cos_add_two_pi]
        ring
    rw [key t₁ ht₁, key t₂ ht₂]
    exact hsub _
  · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 := h.2 (Set.mem_univ 0) (Set.mem_univ 1) h0 h0 (by norm_num)
    have h2 : ((1 : ℝ) / 2 * 0 + 1 / 2 * 1) * (2 * Real.pi) = Real.pi := by ring
    simp only [smul_eq_mul, h2, Real.cos_pi, zero_mul, one_mul, Real.cos_zero, Real.cos_two_pi]
      at h1
    norm_num at h1

end Topkis.MatchingFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Necessity of a log-supermodular demand, and the three degrees of generality

Topkis, *Supermodularity and Complementarity*, pp. 104-105 and 123-124.

* `theorem_3_3_7`: if the set of optimal prices decreases with the parameter for each unit cost and
  each set of prices, then demand is log-supermodular in `(-p, t)`. The hypothesis is used only for
  sets of prices that contain a price above the unit cost, and with this restriction
  `theorem_3_3_7_iff` gives an equivalence.
* `claim_3_3_three_degrees`: the remark on pp. 104-105 that the general model is not tractable with
  a variable price, a nonlinear production cost and a demand that depends on all variables. For the
  production costs `c(z)` that are continuous, profit is supermodular in `(p, x, t)` for each of the
  linear demands `β (1 - p) + x + t` if and only if the production cost is linear. With any two of
  the three degrees of generality there are Theorems 3.3.1, 3.3.3 and 3.3.4.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

/-! ### Theorem 3.3.7 -/

/-- The choice of the unit cost in (3.3.11) of the proof of Theorem 3.3.7 (Topkis, p. 124). For the
prices `p₂ < p₁` and the demands `a = μ(p₁, t)`, `d = μ(p₂, t)`, `e = μ(p₁, s)`, `b = μ(p₂, s)` with
`d e < a b`, there is a unit cost below `p₂` for which `p₁` is better at `t` and `p₂` at `s`. -/
theorem demand_unit_cost {p₁ p₂ a b d e : ℝ} (hp : p₂ < p₁) (ha : 0 < a) (he : 0 < e) (had : a ≤ d)
    (h : d * e < a * b) :
    ∃ c < p₂, (p₂ - c) * d < (p₁ - c) * a ∧ (p₁ - c) * e < (p₂ - c) * b := by
  have h1 : d / a < b / e := by
    rw [div_lt_div_iff₀ ha he]
    linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between h1
  have h2 : 1 < s := ((one_le_div ha).2 had).trans_lt hs1
  have h3 : d < s * a := (div_lt_iff₀ ha).1 hs1
  have h4 : s * e < b := (lt_div_iff₀ he).1 hs2
  have h5 : 0 < s - 1 := sub_pos.2 h2
  have h6 : 0 < (p₁ - p₂) / (s - 1) := div_pos (sub_pos.2 hp) h5
  have h7 : (p₁ - p₂) / (s - 1) * (s - 1) = p₁ - p₂ := div_mul_cancel₀ _ h5.ne'
  refine ⟨p₂ - (p₁ - p₂) / (s - 1), by linarith, ?_, ?_⟩
  · have h8 := mul_lt_mul_of_pos_left h3 h6
    have h9 : (p₁ - (p₂ - (p₁ - p₂) / (s - 1))) = (p₁ - p₂) / (s - 1) * s := by linarith
    rw [h9, sub_sub_cancel]
    linarith
  · have h8 := mul_lt_mul_of_pos_left h4 h6
    have h9 : (p₁ - (p₂ - (p₁ - p₂) / (s - 1))) = (p₁ - p₂) / (s - 1) * s := by linarith
    rw [h9, sub_sub_cancel]
    linarith

/-- **Theorem 3.3.7 from a weaker hypothesis**: the set of optimal prices has to decrease with the
parameter only for sets `P'` that contain a price above the unit cost `c`. -/
theorem demand_log_necessary {τ : Type*} [Lattice τ] {μ : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hT : IsChain (· ≤ ·) T) (hpos : ∀ p ∈ P, ∀ t ∈ T, 0 < μ p t)
    (ha : ∀ t ∈ T, AntitoneOn (fun p => μ p t) P)
    (h : ∀ c : ℝ, ∀ P' ⊆ P, (∃ p ∈ P', c < p) →
      DecreasingCorrOn (fun t => argmaxOn (fun p => (p - c) * μ p t) P') T) :
    LogSupermodularOn (fun q : ℝ × τ => μ (-q.1) q.2) ((-P) ×ˢ T) := by
  have hTs : IsSublattice T := by
    constructor
    · intro s hs t ht
      rcases hT.total hs ht with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · intro s hs t ht
      rcases hT.total hs ht with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
  have key : ∀ u ∈ -P, ∀ v ∈ -P, u ≤ v → ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      μ (-u) t * μ (-v) s ≤ μ (-v) t * μ (-u) s := by
    intro u hu v hv huv s hs t ht hst
    rcases huv.eq_or_lt with rfl | huv
    · exact le_rfl
    by_contra hcon
    rw [not_le] at hcon
    have hu' : -u ∈ P := hu
    have hv' : -v ∈ P := hv
    have hlt : -v < -u := neg_lt_neg huv
    obtain ⟨c, hc, h1, h2⟩ := demand_unit_cost hlt (hpos _ hu' t ht) (hpos _ hu' s hs)
      (ha t ht hv' hu' hlt.le) hcon
    have h3 := h c {-u, -v} (by rintro p (rfl | rfl) <;> assumption) ⟨-v, .inr rfl, hc⟩ hs ht hst
    have h4 : -u ∈ argmaxOn (fun p => (p - c) * μ p t) {-u, -v} := by
      refine ⟨.inl rfl, ?_⟩
      rintro p (rfl | rfl)
      exacts [le_rfl, h1.le]
    have h5 : -v ∈ argmaxOn (fun p => (p - c) * μ p s) {-u, -v} := by
      refine ⟨.inr rfl, ?_⟩
      rintro p (rfl | rfl)
      exacts [h2.le, le_rfl]
    have h6 := (h3 h4 h5).2.2 (-v) (.inr rfl)
    rw [sup_eq_left.2 hlt.le] at h6
    exact absurd h6 (not_le.2 h2)
  refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice (-P)).prod hTs)).2
    ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
  rintro ⟨u, s⟩ ⟨hu, hs⟩ ⟨v, t⟩ ⟨hv, ht⟩
  simp only at hu hs hv ht
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total u v with h1 | h1 <;> rcases hT.total hs ht with h2 | h2 <;>
    simp only [sup_eq_right.2 h1, inf_eq_left.2 h1, sup_eq_left.2 h1, inf_eq_right.2 h1,
      sup_eq_right.2 h2, inf_eq_left.2 h2, sup_eq_left.2 h2, inf_eq_right.2 h2]
  · exact (mul_comm _ _).le
  · exact key u hu v hv h1 t ht s hs h2
  · rw [mul_comm]
    exact key v hv u hu h1 s hs t ht h2
  · exact le_rfl

/-- **Theorem 3.3.7** (Topkis, p. 124). Let `T` be a chain, and let demand `μ(p, t)` be positive and
decreasing in the price. If for each unit cost `c` and each set `P'` of prices in `P` the set of
optimal prices is decreasing in `t`, then demand is log-supermodular in `(-p, t)`. -/
theorem theorem_3_3_7 {τ : Type*} [Lattice τ] {μ : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hT : IsChain (· ≤ ·) T) (hpos : ∀ p ∈ P, ∀ t ∈ T, 0 < μ p t)
    (ha : ∀ t ∈ T, AntitoneOn (fun p => μ p t) P)
    (h : ∀ c : ℝ, ∀ P' ⊆ P,
      DecreasingCorrOn (fun t => argmaxOn (fun p => (p - c) * μ p t) P') T) :
    LogSupermodularOn (fun q : ℝ × τ => μ (-q.1) q.2) ((-P) ×ˢ T) :=
  demand_log_necessary hT hpos ha fun c P' hP' _ => h c P' hP'

/-- **Theorem 3.3.7 as an equivalence**: for a positive demand that is decreasing in the price, and
a chain of parameters, demand is log-supermodular in `(-p, t)` if and only if the set of optimal
prices is decreasing in `t` for each unit cost and each set of prices with a price above the unit
cost. The other implication is Theorem 3.3.2(b). -/
theorem theorem_3_3_7_iff {τ : Type*} [Lattice τ] {μ : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hT : IsChain (· ≤ ·) T) (hTs : IsSublattice T) (hpos : ∀ p ∈ P, ∀ t ∈ T, 0 < μ p t)
    (ha : ∀ t ∈ T, AntitoneOn (fun p => μ p t) P) :
    LogSupermodularOn (fun q : ℝ × τ => μ (-q.1) q.2) ((-P) ×ˢ T) ↔
      ∀ c : ℝ, ∀ P' ⊆ P, (∃ p ∈ P', c < p) →
        DecreasingCorrOn (fun t => argmaxOn (fun p => (p - c) * μ p t) P') T := by
  refine ⟨fun hlog c P' hP' ⟨r, hr, hcr⟩ s hs t ht hst => ?_, demand_log_necessary hT hpos ha⟩
  have hm : ∃ u ∈ -P', u < -c := ⟨-r, by simpa using hr, by linarith⟩
  have h1 := priceMargin_argmax_inducedLE (ν := fun u t => μ (-u) t) hTs hlog
    (Set.neg_subset_neg.2 hP') (Set.neg_subset_neg.2 hP')
    (inducedLE_self_iff.2 (LinearOrder.isSublattice (-P'))) hs ht (le_refl (-c)) hst hm hm
  have key : ∀ (p : ℝ) (t : τ), p ∈ argmaxOn (fun p => (p - c) * μ p t) P' ↔
      -p ∈ argmaxOn (fun u => priceMargin (fun u t => μ (-u) t) u (-c) t) (-P') := by
    intro p t
    constructor
    · rintro ⟨hp, ho⟩
      refine ⟨by simpa using hp, fun u hu => ?_⟩
      have h2 := ho (-u) hu
      simp only [priceMargin, neg_neg]
      linarith
    · rintro ⟨hp, ho⟩
      have hp' : - -p ∈ P' := hp
      rw [neg_neg] at hp'
      refine ⟨hp', fun r hr => ?_⟩
      have h2 := ho (-r) (by simpa using hr)
      simp only [priceMargin, neg_neg] at h2
      linarith
  intro p hp r hr
  obtain ⟨h2, h3⟩ := h1 ((key r s).1 hr) ((key p t).1 hp)
  constructor
  · rw [key, inf_comm, neg_inf]
    exact h3
  · rw [key, sup_comm, neg_sup]
    exact h2

/-- **An instance of Theorem 3.3.7**, for the equivalence `theorem_3_3_7_iff`: demand `(5 - p) t`
for prices in `[0, 4]` and `t` in `[1, 2]`. -/
theorem theorem_3_3_7_instance :
    (∀ p ∈ Set.Icc (0 : ℝ) 4, ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 < (5 - p) * t) ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2, AntitoneOn (fun p => (5 - p) * t) (Set.Icc 0 4)) ∧
      ∀ c : ℝ, ∀ P' ⊆ Set.Icc (0 : ℝ) 4, (∃ p ∈ P', c < p) →
        DecreasingCorrOn (fun t : ℝ => argmaxOn (fun p => (p - c) * ((5 - p) * t)) P')
          (Set.Icc 1 2) := by
  have hpos : ∀ p ∈ Set.Icc (0 : ℝ) 4, ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 < (5 - p) * t :=
    fun p hp t ht => mul_pos (by linarith [hp.2]) (by linarith [ht.1])
  have ha : ∀ t ∈ Set.Icc (1 : ℝ) 2, AntitoneOn (fun p => (5 - p) * t) (Set.Icc 0 4) :=
    fun t ht p _ r _ h => mul_le_mul_of_nonneg_right (by linarith) (by linarith [ht.1])
  refine ⟨hpos, ha, (theorem_3_3_7_iff (μ := fun p t => (5 - p) * t)
    (fun _ _ _ _ _ => le_total _ _) (LinearOrder.isSublattice _) hpos ha).1 ?_⟩
  refine (claim_2_6_logSupermodular_iff
    ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _))).2
      ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
  rintro ⟨u, s⟩ - ⟨v, t⟩ -
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  apply le_of_eq
  rcases le_total u v with h | h <;> rcases le_total s t with h' | h' <;>
    simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
    ring

/-! ### The three degrees of generality -/

/-- The profit with the linear demand `β (1 - p) + x + t` and the production cost `c(z)`. -/
def degreesProfit (c : ℝ → ℝ) (β : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  q.1 * (β * (1 - q.1) + q.2.1 + q.2.2) - c (β * (1 - q.1) + q.2.1 + q.2.2)

/-- **The general model is not tractable with all three degrees of generality** (Topkis,
pp. 104-105), made precise. Let the production cost `c(z)` be continuous for `z ≥ 0`. Profit is
supermodular in `(p, x, t)`, for prices in `[0, 1]` and for `x, t ≥ 0`, with each of the linear and
nonnegative demands `β (1 - p) + x + t`, `β > 0`, if and only if the production cost is affine. -/
theorem claim_3_3_three_degrees {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Ici 0)) :
    (∀ β > 0, SupermodularOn (degreesProfit c β)
      (Set.Icc 0 1 ×ˢ Set.Ici 0 ×ˢ Set.Ici 0)) ↔ IsAffineOn c (Set.Ici 0) := by
  constructor
  · intro h
    have m0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
    have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine isAffineOn_of_convexOn_concaveOn ?_ (neg_convexOn_iff.1 ?_)
    · refine convexOn_of_midpoint (convex_Ici 0) (hc.mono interior_subset) fun y hy z _ hyz => ?_
      by_contra hcon
      rw [not_le] at hcon
      have hy : (0 : ℝ) ≤ y := hy
      set d := (z - y) / 2 with hd
      have hd0 : 0 < d := by linarith
      set g := 2 * c ((y + z) / 2) - (c y + c z) with hg
      have hg0 : 0 < g := by linarith
      set β := d + d ^ 2 / g + 1 with hβ
      have hdg : 0 ≤ d ^ 2 / g := div_nonneg (sq_nonneg d) hg0.le
      have hβ0 : 0 < β := by linarith
      have hdβ : d / β ≤ 1 := by
        rw [div_le_one hβ0]
        linarith
      have hdβ0 : 0 ≤ d / β := div_nonneg hd0.le hβ0.le
      have h1 := h β hβ0 (x := (1 - d / β, y + d, 0))
        ⟨⟨by linarith, by linarith⟩, Set.mem_Ici.2 (by linarith), m0⟩ (y := (1, y, 0))
        ⟨m1, hy, m0⟩
      have h2 : β * (1 - (1 - d / β)) = d := by
        rw [sub_sub_cancel]
        exact mul_div_cancel₀ _ hβ0.ne'
      have e1 : d + (y + z) / 2 = z := by linarith
      have e2 : d + y = (y + z) / 2 := by linarith
      have e3 : y + d = (y + z) / 2 := by linarith
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 (show 1 - d / β ≤ 1 by linarith),
        inf_eq_left.2 (show 1 - d / β ≤ 1 by linarith),
        sup_eq_left.2 (show y ≤ y + d by linarith), inf_eq_right.2 (show y ≤ y + d by linarith),
        sup_idem, inf_idem, degreesProfit, h2, sub_self, mul_zero, zero_add, add_zero] at h1
      simp only [e2, e3, e1] at h1
      have h3 : d * (d / β) < g := by
        have h4 : d ^ 2 / g < β := by linarith
        rw [div_lt_iff₀ hg0] at h4
        rw [← mul_div_assoc, div_lt_iff₀ hβ0]
        linarith
      have h5 : (1 - d / β) * z - (1 - d / β) * ((y + z) / 2) = d - d * (d / β) := by
        rw [hd]
        ring
      linarith
    · refine convexOn_of_midpoint (convex_Ici 0) (hc.neg.mono interior_subset)
        fun y hy z _ hyz => ?_
      have hy : (0 : ℝ) ≤ y := hy
      set d := (z - y) / 2 with hd
      have hd0 : 0 < d := by linarith
      have h1 := h 1 one_pos (x := (1, y + d, 0)) ⟨m1, Set.mem_Ici.2 (by linarith), m0⟩
        (y := (1, y, d)) ⟨m1, hy, hd0.le⟩
      have e1 : (y + z) / 2 + d = z := by linarith
      have e3 : y + d = (y + z) / 2 := by linarith
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 (show y ≤ y + d by linarith),
        inf_eq_right.2 (show y ≤ y + d by linarith), sup_eq_right.2 hd0.le, inf_eq_left.2 hd0.le,
        sup_idem, inf_idem, degreesProfit, sub_self, mul_zero, zero_add, add_zero] at h1
      simp only [e3, e1] at h1
      simp only [Pi.neg_apply]
      linarith
  · rintro ⟨m, b, hmb⟩ β hβ
    have hF : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
        degreesProfit c β q = (q.1 - m) * (β * (1 - q.1) + q.2.1 + q.2.2) - b := by
      rintro ⟨p, x, s⟩ ⟨⟨_, hp⟩, hx, hs⟩
      have h1 := mul_nonneg hβ.le (sub_nonneg.2 hp)
      have h2 := hmb (β * (1 - p) + x + s) (add_nonneg (add_nonneg h1 hx) hs)
      simp only [degreesProfit, h2]
      ring
    refine SupermodularOn.congr (f := fun q => (q.1 - m) * (β * (1 - q.1) + q.2.1 + q.2.2) - b) ?_
      ((LinearOrder.isSublattice _).prod
        ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _)))
      fun q hq => (hF q hq).symm
    rintro ⟨p, x, s⟩ - ⟨r, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total p r with h1 | h1 <;> rcases le_total x y with h2 | h2 <;>
      rcases le_total s t with h3 | h3 <;>
      simp only [sup_eq_right.2 h1, inf_eq_left.2 h1, sup_eq_left.2 h1, inf_eq_right.2 h1,
        sup_eq_right.2 h2, inf_eq_left.2 h2, sup_eq_left.2 h2, inf_eq_right.2 h2,
        sup_eq_right.2 h3, inf_eq_left.2 h3, sup_eq_left.2 h3, inf_eq_right.2 h3] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]

end Topkis.MatchingFirm

set_option linter.style.longLine false
#print axioms Topkis.MatchingFirm.IsMatching
#print axioms Topkis.MatchingFirm.qualityBox
#print axioms Topkis.MatchingFirm.IsTight
#print axioms Topkis.MatchingFirm.IsLoose
#print axioms Topkis.MatchingFirm.IsIncreasingMatching
#print axioms Topkis.MatchingFirm.IsOrderedMatching
#print axioms Topkis.MatchingFirm.mem_qualityBox
#print axioms Topkis.MatchingFirm.qualityBox_isSublattice
#print axioms Topkis.MatchingFirm.qualityBox_finite
#print axioms Topkis.MatchingFirm.claim_3_2_increasing_iff_succ
#print axioms Topkis.MatchingFirm.isMatching_iff_count
#print axioms Topkis.MatchingFirm.IsMatching.mem_box
#print axioms Topkis.MatchingFirm.claim_3_2_matching_iff_assignment
#print axioms Topkis.MatchingFirm.matching_exists_increasing
#print axioms Topkis.MatchingFirm.claim_3_2_matching_exists
#print axioms Topkis.MatchingFirm.claim_3_2_matching_exists_iff
#print axioms Topkis.MatchingFirm.claim_3_2_finitely_many
#print axioms Topkis.MatchingFirm.claim_3_2_tight_all_hired
#print axioms Topkis.MatchingFirm.IsTight.le_card
#print axioms Topkis.MatchingFirm.tight_increasing_eq_sort
#print axioms Topkis.MatchingFirm.claim_3_2_tight_jth_best
#print axioms Topkis.MatchingFirm.claim_3_2_tight_increasing_unique
#print axioms Topkis.MatchingFirm.claim_3_2_tight_jth_best_printed_false
#print axioms Topkis.MatchingFirm.claim_3_2_loose_matching_iff
#print axioms Topkis.MatchingFirm.claim_3_2_loose_iff
#print axioms Topkis.MatchingFirm.IsLoose.le_card
#print axioms Topkis.MatchingFirm.IsIncreasingMatching.isOrdered
#print axioms Topkis.MatchingFirm.IsMatching.comp_perm
#print axioms Topkis.MatchingFirm.claim_3_2_ordered_permutation
#print axioms Topkis.MatchingFirm.claim_3_2_tight_ordered_iff
#print axioms Topkis.MatchingFirm.claim_3_2_tight_ordered_jth_best
#print axioms Topkis.MatchingFirm.totalProfit
#print axioms Topkis.MatchingFirm.optimalMatchings
#print axioms Topkis.MatchingFirm.claim_3_2_optimal_exists
#print axioms Topkis.MatchingFirm.exchange
#print axioms Topkis.MatchingFirm.exchange_right
#print axioms Topkis.MatchingFirm.exchange_left
#print axioms Topkis.MatchingFirm.exchange_of_ne
#print axioms Topkis.MatchingFirm.exchange_apply_cases
#print axioms Topkis.MatchingFirm.exchange_map_eq
#print axioms Topkis.MatchingFirm.IsMatching.exchange
#print axioms Topkis.MatchingFirm.exchange_sum_sub
#print axioms Topkis.MatchingFirm.exchange_totalProfit_le
#print axioms Topkis.MatchingFirm.exchange_totalProfit_lt_unordered
#print axioms Topkis.MatchingFirm.exchange_totalProfit_lt
#print axioms Topkis.MatchingFirm.ExchangeStep
#print axioms Topkis.MatchingFirm.exchange_monotone_of_no_step
#print axioms Topkis.MatchingFirm.exchange_potential_lt
#print axioms Topkis.MatchingFirm.exchange_reaches_monotone
#print axioms Topkis.MatchingFirm.exchange_totalProfit_le_of_reaches
#print axioms Topkis.MatchingFirm.claim_3_2_exchange_algorithm
#print axioms Topkis.MatchingFirm.ViolatesAt
#print axioms Topkis.MatchingFirm.claim_3_2_monotone_iff_no_violation
#print axioms Topkis.MatchingFirm.claim_3_2_exchange_lexicographic
#print axioms Topkis.MatchingFirm.complementarity_section_left
#print axioms Topkis.MatchingFirm.complementarity_section_right
#print axioms Topkis.MatchingFirm.complementarity_section_left_strict
#print axioms Topkis.MatchingFirm.complementarity_diff_iff
#print axioms Topkis.MatchingFirm.complementarity_diff_iff_strict
#print axioms Topkis.MatchingFirm.claim_3_2_complementarity_iff
#print axioms Topkis.MatchingFirm.claim_3_2_complementarity_iff_strict
#print axioms Topkis.MatchingFirm.claim_3_2_hypotheses_iff
#print axioms Topkis.MatchingFirm.claim_3_2_operational_complementarity_iff
#print axioms Topkis.MatchingFirm.theorem_3_2_3
#print axioms Topkis.MatchingFirm.theorem_3_2_3_tight
#print axioms Topkis.MatchingFirm.theorem_3_2_4
#print axioms Topkis.MatchingFirm.theorem_3_2_5
#print axioms Topkis.MatchingFirm.claim_3_2_tight_optimal_iff_increasing
#print axioms Topkis.MatchingFirm.HomogeneousOn
#print axioms Topkis.MatchingFirm.HomogeneousOn.supermodularOn
#print axioms Topkis.MatchingFirm.HomogeneousOn.totalProfit_perm
#print axioms Topkis.MatchingFirm.claim_3_2_lin_ordered_optimal
#print axioms Topkis.MatchingFirm.claim_3_2_lin_optimal_ordered
#print axioms Topkis.MatchingFirm.claim_3_2_lin_optimal_iff_ordered
#print axioms Topkis.MatchingFirm.claim_3_2_becker
#print axioms Topkis.MatchingFirm.prod_strictMonoOn
#print axioms Topkis.MatchingFirm.prod_strictSupermodularOn
#print axioms Topkis.MatchingFirm.claim_3_2_kremer
#print axioms Topkis.MatchingFirm.hiringDecisions
#print axioms Topkis.MatchingFirm.claim_3_2_loose_optimal_iff
#print axioms Topkis.MatchingFirm.hiringDecisions_increasing
#print axioms Topkis.MatchingFirm.theorem_3_2_1
#print axioms Topkis.MatchingFirm.wages_confine
#print axioms Topkis.MatchingFirm.theorem_3_2_2
#print axioms Topkis.MatchingFirm.theorem_3_2_2_net
#print axioms Topkis.MatchingFirm.claim_3_2_wages_iff
#print axioms Topkis.MatchingFirm.IsOperationalProfit
#print axioms Topkis.MatchingFirm.operationalSet
#print axioms Topkis.MatchingFirm.operationalDecisions
#print axioms Topkis.MatchingFirm.operationalProfit_exists
#print axioms Topkis.MatchingFirm.sectionAt_operationalSet
#print axioms Topkis.MatchingFirm.snd_image_operationalSet
#print axioms Topkis.MatchingFirm.isGreatest_operationalSet
#print axioms Topkis.MatchingFirm.theorem_3_2_6_a
#print axioms Topkis.MatchingFirm.theorem_3_2_6_b
#print axioms Topkis.MatchingFirm.theorem_3_2_6_c
#print axioms Topkis.MatchingFirm.theorem_3_2_7_a
#print axioms Topkis.MatchingFirm.theorem_3_2_7_b
#print axioms Topkis.MatchingFirm.theorem_3_2_7_c
#print axioms Topkis.MatchingFirm.IsPartialMatching
#print axioms Topkis.MatchingFirm.withArtificial
#print axioms Topkis.MatchingFirm.encodeHiring
#print axioms Topkis.MatchingFirm.decodeHiring
#print axioms Topkis.MatchingFirm.IsPartialMatching.mem
#print axioms Topkis.MatchingFirm.decode_encodeHiring
#print axioms Topkis.MatchingFirm.encode_decodeHiring
#print axioms Topkis.MatchingFirm.claim_3_2_no_worker
#print axioms Topkis.MatchingFirm.claim_3_2_no_worker_optimal
#print axioms Topkis.MatchingFirm.claim_3_2_no_worker_profit
#print axioms Topkis.MatchingFirm.IsPooledMatching
#print axioms Topkis.MatchingFirm.claim_3_2_pooled_id
#print axioms Topkis.MatchingFirm.IsPooledMatching.isMatching
#print axioms Topkis.MatchingFirm.claim_3_2_pooled_differs
#print axioms Topkis.MatchingFirm.IsPooledMatching.exchange
#print axioms Topkis.MatchingFirm.claim_3_2_pooled_increasing
#print axioms Topkis.MatchingFirm.twoWorkers
#print axioms Topkis.MatchingFirm.twoWorkers_pos
#print axioms Topkis.MatchingFirm.twoWorkers_tight
#print axioms Topkis.MatchingFirm.matching_markets_instance
#print axioms Topkis.MatchingFirm.mul_strictSupermodularOn
#print axioms Topkis.MatchingFirm.mul_strictMonoOn
#print axioms Topkis.MatchingFirm.cobbDouglasProfit
#print axioms Topkis.MatchingFirm.efficiency_strictMono
#print axioms Topkis.MatchingFirm.cobbDouglasProfit_strict
#print axioms Topkis.MatchingFirm.matching_instance_3_2_1
#print axioms Topkis.MatchingFirm.matching_instance_3_2_2
#print axioms Topkis.MatchingFirm.twoWorkers_increasing
#print axioms Topkis.MatchingFirm.matching_instance_3_2_5
#print axioms Topkis.MatchingFirm.matching_instance_3_2_7
#print axioms Topkis.MatchingFirm.twoWorkers_mixed
#print axioms Topkis.MatchingFirm.twoWorkers_mixed_not_ordered
#print axioms Topkis.MatchingFirm.claim_3_2_strict_needed_for_ordered
#print axioms Topkis.MatchingFirm.claim_3_2_strict_needed_for_increasing
#print axioms Topkis.MatchingFirm.claim_3_2_supermodular_needed
#print axioms Topkis.MatchingFirm.claim_3_2_tight_needed
#print axioms Topkis.MatchingFirm.claim_3_2_operational_complementarity_printed_false
#print axioms Topkis.MatchingFirm.firmProfit
#print axioms Topkis.MatchingFirm.profitConstantPrice
#print axioms Topkis.MatchingFirm.profitVariableCost
#print axioms Topkis.MatchingFirm.profitVariablePrice
#print axioms Topkis.MatchingFirm.profitPriceDemand
#print axioms Topkis.MatchingFirm.profitExtraVariable
#print axioms Topkis.MatchingFirm.example_3_3_1
#print axioms Topkis.MatchingFirm.example_3_3_3
#print axioms Topkis.MatchingFirm.example_3_3_3_parameter
#print axioms Topkis.MatchingFirm.example_3_3_5
#print axioms Topkis.MatchingFirm.example_3_3_7
#print axioms Topkis.MatchingFirm.example_3_3_9
#print axioms Topkis.MatchingFirm.example_3_3_9_parameter
#print axioms Topkis.MatchingFirm.ForChains
#print axioms Topkis.MatchingFirm.firm_isChain_pair
#print axioms Topkis.MatchingFirm.firm_pair_isSublattice
#print axioms Topkis.MatchingFirm.firm_inducedLE_prod
#print axioms Topkis.MatchingFirm.ForChains.pair
#print axioms Topkis.MatchingFirm.claim_3_3_chain_convention
#print axioms Topkis.MatchingFirm.firm_statics_max
#print axioms Topkis.MatchingFirm.firm_statics_argmax
#print axioms Topkis.MatchingFirm.claim_3_3_compact_convention
#print axioms Topkis.MatchingFirm.firm_extremes_pair
#print axioms Topkis.MatchingFirm.claim_3_3_regularity
#print axioms Topkis.MatchingFirm.firm_isGreatest_iff
#print axioms Topkis.MatchingFirm.cost_linear_submodular_iff
#print axioms Topkis.MatchingFirm.cost_linear_submodular_neg_iff
#print axioms Topkis.MatchingFirm.cost_linear_supermodular_iff
#print axioms Topkis.MatchingFirm.cost_linear_margin_iff
#print axioms Topkis.MatchingFirm.cost_linear_concave_convex
#print axioms Topkis.MatchingFirm.profit_operating_supermodular
#print axioms Topkis.MatchingFirm.ConstantPriceConditions
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.mk
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.convex_levels
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.demand_mem
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.demand_mono
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.demand_super
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.margin_mono
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.cost_concave
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.cost_sub
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.other_sub
#print axioms Topkis.MatchingFirm.ConstantPriceConditions.mono
#print axioms Topkis.MatchingFirm.theorem_3_3_1_a
#print axioms Topkis.MatchingFirm.theorem_3_3_1_b
#print axioms Topkis.MatchingFirm.theorem_3_3_1_c
#print axioms Topkis.MatchingFirm.claim_3_3_linear_cost_constant_price
#print axioms Topkis.MatchingFirm.constantPrice_instance
#print axioms Topkis.MatchingFirm.priceMargin
#print axioms Topkis.MatchingFirm.priceMargin_scalar
#print axioms Topkis.MatchingFirm.priceMargin_exchange
#print axioms Topkis.MatchingFirm.priceMargin_lt_of_pos
#print axioms Topkis.MatchingFirm.priceMargin_mono
#print axioms Topkis.MatchingFirm.priceMargin_max_pos
#print axioms Topkis.MatchingFirm.priceMargin_max_supermodular
#print axioms Topkis.MatchingFirm.priceMargin_max_convex
#print axioms Topkis.MatchingFirm.priceMargin_argmax_inducedLE
#print axioms Topkis.MatchingFirm.priceMargin_arith
#print axioms Topkis.MatchingFirm.priceMargin_joint
#print axioms Topkis.MatchingFirm.twoStage_mem_iff
#print axioms Topkis.MatchingFirm.twoStage_extremes
#print axioms Topkis.MatchingFirm.PriceDecisionConditions
#print axioms Topkis.MatchingFirm.PriceDecisionConditions.mk
#print axioms Topkis.MatchingFirm.PriceDecisionConditions.exists_price
#print axioms Topkis.MatchingFirm.PriceDecisionConditions.demand_mono
#print axioms Topkis.MatchingFirm.PriceDecisionConditions.demand_log
#print axioms Topkis.MatchingFirm.PriceDecisionConditions.other_sub
#print axioms Topkis.MatchingFirm.PriceDecisionConditions.mono
#print axioms Topkis.MatchingFirm.priceDecision_profit_eq
#print axioms Topkis.MatchingFirm.priceDecision_isGreatest
#print axioms Topkis.MatchingFirm.theorem_3_3_2_a
#print axioms Topkis.MatchingFirm.theorem_3_3_2_b
#print axioms Topkis.MatchingFirm.theorem_3_3_2_c
#print axioms Topkis.MatchingFirm.theorem_3_3_2_c_cost
#print axioms Topkis.MatchingFirm.theorem_3_3_2_d
#print axioms Topkis.MatchingFirm.theorem_3_3_2_d_cost
#print axioms Topkis.MatchingFirm.priceDecision_joint
#print axioms Topkis.MatchingFirm.theorem_3_3_2_e_increasing_sets
#print axioms Topkis.MatchingFirm.theorem_3_3_2_e_cost_increasing_sets
#print axioms Topkis.MatchingFirm.theorem_3_3_2_e
#print axioms Topkis.MatchingFirm.theorem_3_3_2_e_cost
#print axioms Topkis.MatchingFirm.claim_3_3_stronger_conditions
#print axioms Topkis.MatchingFirm.priceDecision_instance
#print axioms Topkis.MatchingFirm.demand_log_of_cross
#print axioms Topkis.MatchingFirm.demand_parabola_argmax
#print axioms Topkis.MatchingFirm.anomalyDemand
#print axioms Topkis.MatchingFirm.anomalyCost
#print axioms Topkis.MatchingFirm.anomaly_profit
#print axioms Topkis.MatchingFirm.claim_3_3_anomaly_conditions
#print axioms Topkis.MatchingFirm.claim_3_3_price_parameter_optimum
#print axioms Topkis.MatchingFirm.claim_3_3_price_parameter_optimum_printed_false
#print axioms Topkis.MatchingFirm.anomaly_values
#print axioms Topkis.MatchingFirm.claim_3_3_price_parameter
#print axioms Topkis.MatchingFirm.claim_3_3_not_monotone_in_prices
#print axioms Topkis.MatchingFirm.claim_3_3_no_transformation
#print axioms Topkis.MatchingFirm.claim_3_3_price_above_cost_needed
#print axioms Topkis.MatchingFirm.claim_3_3_giffen
#print axioms Topkis.MatchingFirm.claim_3_3_supermodular_not_enough
#print axioms Topkis.MatchingFirm.VariablePriceConditions
#print axioms Topkis.MatchingFirm.VariablePriceConditions.mk
#print axioms Topkis.MatchingFirm.VariablePriceConditions.price_ge
#print axioms Topkis.MatchingFirm.VariablePriceConditions.demand_mono
#print axioms Topkis.MatchingFirm.VariablePriceConditions.demand_super
#print axioms Topkis.MatchingFirm.VariablePriceConditions.other_sub
#print axioms Topkis.MatchingFirm.VariablePriceConditions.forChains
#print axioms Topkis.MatchingFirm.profit_margin_supermodular
#print axioms Topkis.MatchingFirm.theorem_3_3_3_a
#print axioms Topkis.MatchingFirm.theorem_3_3_3_b
#print axioms Topkis.MatchingFirm.theorem_3_3_3_b_price
#print axioms Topkis.MatchingFirm.theorem_3_3_3_c
#print axioms Topkis.MatchingFirm.theorem_3_3_3_c_price
#print axioms Topkis.MatchingFirm.variablePrice_instance
#print axioms Topkis.MatchingFirm.PriceDemandConditions
#print axioms Topkis.MatchingFirm.PriceDemandConditions.mk
#print axioms Topkis.MatchingFirm.PriceDemandConditions.demand_mem
#print axioms Topkis.MatchingFirm.PriceDemandConditions.demand_anti
#print axioms Topkis.MatchingFirm.PriceDemandConditions.cost_sub
#print axioms Topkis.MatchingFirm.PriceDemandConditions.other_sub
#print axioms Topkis.MatchingFirm.PriceDemandConditions.forChains
#print axioms Topkis.MatchingFirm.theorem_3_3_4_a
#print axioms Topkis.MatchingFirm.theorem_3_3_4_b
#print axioms Topkis.MatchingFirm.theorem_3_3_4_b_price
#print axioms Topkis.MatchingFirm.theorem_3_3_4_c
#print axioms Topkis.MatchingFirm.theorem_3_3_4_c_price
#print axioms Topkis.MatchingFirm.claim_3_3_linear_cost_price_demand
#print axioms Topkis.MatchingFirm.priceDemand_instance
#print axioms Topkis.MatchingFirm.ExtraVariableConditions
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.mk
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.chain
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.convex_levels
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.demand_mem
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.demand_anti
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.demand_mono
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.demand_super
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.margin_mono
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.cost_convex
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.cost_super
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.other_sub
#print axioms Topkis.MatchingFirm.ExtraVariableConditions.forChains
#print axioms Topkis.MatchingFirm.profit_convex_increment
#print axioms Topkis.MatchingFirm.profit_extra_inequality
#print axioms Topkis.MatchingFirm.theorem_3_3_5_a
#print axioms Topkis.MatchingFirm.firm_chain_isSublattice
#print axioms Topkis.MatchingFirm.theorem_3_3_5_b_parameter_price
#print axioms Topkis.MatchingFirm.theorem_3_3_5_b_parameter_extra
#print axioms Topkis.MatchingFirm.theorem_3_3_5_b
#print axioms Topkis.MatchingFirm.theorem_3_3_5_c_parameter_price
#print axioms Topkis.MatchingFirm.theorem_3_3_5_c_parameter_extra
#print axioms Topkis.MatchingFirm.theorem_3_3_5_c
#print axioms Topkis.MatchingFirm.claim_3_3_linear_cost_extra
#print axioms Topkis.MatchingFirm.extraVariable_instance
#print axioms Topkis.MatchingFirm.SubstituteProducts
#print axioms Topkis.MatchingFirm.SubstituteProducts.mk
#print axioms Topkis.MatchingFirm.SubstituteProducts.price_ge
#print axioms Topkis.MatchingFirm.SubstituteProducts.mono_quality
#print axioms Topkis.MatchingFirm.SubstituteProducts.mono_others
#print axioms Topkis.MatchingFirm.SubstituteProducts.super
#print axioms Topkis.MatchingFirm.SubstituteProducts.increasing_diff
#print axioms Topkis.MatchingFirm.example_3_3_6
#print axioms Topkis.MatchingFirm.example_3_3_6_instance
#print axioms Topkis.MatchingFirm.technologyProfit
#print axioms Topkis.MatchingFirm.example_3_3_8_profit
#print axioms Topkis.MatchingFirm.TechnologyConditions
#print axioms Topkis.MatchingFirm.TechnologyConditions.mk
#print axioms Topkis.MatchingFirm.TechnologyConditions.demand_mem
#print axioms Topkis.MatchingFirm.TechnologyConditions.demand_anti
#print axioms Topkis.MatchingFirm.TechnologyConditions.cost_sub
#print axioms Topkis.MatchingFirm.TechnologyConditions.other_diff
#print axioms Topkis.MatchingFirm.example_3_3_8
#print axioms Topkis.MatchingFirm.momentum_of_monotone
#print axioms Topkis.MatchingFirm.example_3_3_8_momentum
#print axioms Topkis.MatchingFirm.example_3_3_8_momentum_selection
#print axioms Topkis.MatchingFirm.example_3_3_8_instance
#print axioms Topkis.MatchingFirm.momentumPath
#print axioms Topkis.MatchingFirm.example_3_3_8_momentum_instance
#print axioms Topkis.MatchingFirm.demand_single_crossing
#print axioms Topkis.MatchingFirm.claim_3_3_milgrom_shannon
#print axioms Topkis.MatchingFirm.claim_3_3_log_weaker
#print axioms Topkis.MatchingFirm.claim_3_3_log_strictly_weaker
#print axioms Topkis.MatchingFirm.QualityConditions
#print axioms Topkis.MatchingFirm.QualityConditions.mk
#print axioms Topkis.MatchingFirm.QualityConditions.convex_levels
#print axioms Topkis.MatchingFirm.QualityConditions.demand_mem
#print axioms Topkis.MatchingFirm.QualityConditions.demand_anti
#print axioms Topkis.MatchingFirm.QualityConditions.demand_mono
#print axioms Topkis.MatchingFirm.QualityConditions.demand_super
#print axioms Topkis.MatchingFirm.QualityConditions.margin_mono
#print axioms Topkis.MatchingFirm.QualityConditions.cost_convex
#print axioms Topkis.MatchingFirm.QualityConditions.cost_super
#print axioms Topkis.MatchingFirm.QualityConditions.extraVariable
#print axioms Topkis.MatchingFirm.example_3_3_10_time
#print axioms Topkis.MatchingFirm.example_3_3_10_price
#print axioms Topkis.MatchingFirm.example_3_3_10_quality
#print axioms Topkis.MatchingFirm.example_3_3_10_instance
#print axioms Topkis.MatchingFirm.firm_coord_fun
#print axioms Topkis.MatchingFirm.firm_coord_mul
#print axioms Topkis.MatchingFirm.firmVectors
#print axioms Topkis.MatchingFirm.firmVectors_join
#print axioms Topkis.MatchingFirm.firmVectors_isSublattice
#print axioms Topkis.MatchingFirm.firmVectors_mono
#print axioms Topkis.MatchingFirm.firmVectors_join_mono
#print axioms Topkis.MatchingFirm.firmVectors_supermodular
#print axioms Topkis.MatchingFirm.firmVectors_Icc
#print axioms Topkis.MatchingFirm.ShrinkageConditions
#print axioms Topkis.MatchingFirm.ShrinkageConditions.mk
#print axioms Topkis.MatchingFirm.ShrinkageConditions.convex_delays
#print axioms Topkis.MatchingFirm.ShrinkageConditions.delay_mem
#print axioms Topkis.MatchingFirm.ShrinkageConditions.delta_nonneg
#print axioms Topkis.MatchingFirm.ShrinkageConditions.delta_anti
#print axioms Topkis.MatchingFirm.ShrinkageConditions.delta_convex
#print axioms Topkis.MatchingFirm.ShrinkageConditions.delta_mono
#print axioms Topkis.MatchingFirm.ShrinkageConditions.delta_sub
#print axioms Topkis.MatchingFirm.ShrinkageConditions.omega_anti
#print axioms Topkis.MatchingFirm.ShrinkageConditions.omega_sub
#print axioms Topkis.MatchingFirm.ShrinkageConditions.mono
#print axioms Topkis.MatchingFirm.shrinkage_supermodular
#print axioms Topkis.MatchingFirm.fixedCost_submodular
#print axioms Topkis.MatchingFirm.ManufacturingModel
#print axioms Topkis.MatchingFirm.ManufacturingModel.mk
#print axioms Topkis.MatchingFirm.ManufacturingModel.ν
#print axioms Topkis.MatchingFirm.ManufacturingModel.δ
#print axioms Topkis.MatchingFirm.ManufacturingModel.ω
#print axioms Topkis.MatchingFirm.ManufacturingModel.lam
#print axioms Topkis.MatchingFirm.ManufacturingModel.κ
#print axioms Topkis.MatchingFirm.ManufacturingModel.ψ
#print axioms Topkis.MatchingFirm.ManufacturingModel.p
#print axioms Topkis.MatchingFirm.ManufacturingModel.ρ
#print axioms Topkis.MatchingFirm.ManufacturingModel.h
#print axioms Topkis.MatchingFirm.manufacturingProfit
#print axioms Topkis.MatchingFirm.manufacturingValue
#print axioms Topkis.MatchingFirm.ManufacturingConditions
#print axioms Topkis.MatchingFirm.ManufacturingConditions.mk
#print axioms Topkis.MatchingFirm.ManufacturingConditions.shrink
#print axioms Topkis.MatchingFirm.ManufacturingConditions.nu_nonneg
#print axioms Topkis.MatchingFirm.ManufacturingConditions.nu_mono
#print axioms Topkis.MatchingFirm.ManufacturingConditions.nu_super
#print axioms Topkis.MatchingFirm.ManufacturingConditions.convex_levels
#print axioms Topkis.MatchingFirm.ManufacturingConditions.levels_nonneg
#print axioms Topkis.MatchingFirm.ManufacturingConditions.demand_mem
#print axioms Topkis.MatchingFirm.ManufacturingConditions.margin_mono
#print axioms Topkis.MatchingFirm.ManufacturingConditions.lam_concave
#print axioms Topkis.MatchingFirm.ManufacturingConditions.lam_sub
#print axioms Topkis.MatchingFirm.ManufacturingConditions.kappa_sub
#print axioms Topkis.MatchingFirm.ManufacturingConditions.psi_sub
#print axioms Topkis.MatchingFirm.ManufacturingConditions.repair_nonneg
#print axioms Topkis.MatchingFirm.ManufacturingConditions.holding_nonneg
#print axioms Topkis.MatchingFirm.ManufacturingConditions.setups_pos
#print axioms Topkis.MatchingFirm.ManufacturingConditions.mono
#print axioms Topkis.MatchingFirm.unitCost_antitone
#print axioms Topkis.MatchingFirm.manufacturing_supermodular
#print axioms Topkis.MatchingFirm.corollary_3_3_1_a
#print axioms Topkis.MatchingFirm.corollary_3_3_1_b
#print axioms Topkis.MatchingFirm.corollary_3_3_1_c
#print axioms Topkis.MatchingFirm.manufacturingLower
#print axioms Topkis.MatchingFirm.manufacturingUpper
#print axioms Topkis.MatchingFirm.manufacturing_bounds
#print axioms Topkis.MatchingFirm.manufacturingExample
#print axioms Topkis.MatchingFirm.manufacturing_instance
#print axioms Topkis.MatchingFirm.manufacturing_instance_all
#print axioms Topkis.MatchingFirm.PricingModel
#print axioms Topkis.MatchingFirm.PricingModel.mk
#print axioms Topkis.MatchingFirm.PricingModel.ν
#print axioms Topkis.MatchingFirm.PricingModel.δ
#print axioms Topkis.MatchingFirm.PricingModel.ω
#print axioms Topkis.MatchingFirm.PricingModel.κ
#print axioms Topkis.MatchingFirm.PricingModel.ψ
#print axioms Topkis.MatchingFirm.PricingModel.ρ
#print axioms Topkis.MatchingFirm.PricingModel.h
#print axioms Topkis.MatchingFirm.pricingProfit
#print axioms Topkis.MatchingFirm.pricingValue
#print axioms Topkis.MatchingFirm.pricingDemand
#print axioms Topkis.MatchingFirm.pricingCost
#print axioms Topkis.MatchingFirm.pricingShrinkage
#print axioms Topkis.MatchingFirm.pricingFixed
#print axioms Topkis.MatchingFirm.pricingValue_eq
#print axioms Topkis.MatchingFirm.PrintedPricingConditions
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.mk
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.shrink
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.delta_pos
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.demand_mono
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.demand_log
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.price_above
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.kappa_sub
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.psi_sub
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.repair_nonneg
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.holding_nonneg
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.setups_pos
#print axioms Topkis.MatchingFirm.PricingConditions
#print axioms Topkis.MatchingFirm.PricingConditions.mk
#print axioms Topkis.MatchingFirm.PricingConditions.printed
#print axioms Topkis.MatchingFirm.PricingConditions.convex_costs
#print axioms Topkis.MatchingFirm.PricingConditions.cost_mem
#print axioms Topkis.MatchingFirm.PricingConditions.exists_price
#print axioms Topkis.MatchingFirm.PricingConditions.attained
#print axioms Topkis.MatchingFirm.PrintedPricingConditions.mono
#print axioms Topkis.MatchingFirm.PricingConditions.mono
#print axioms Topkis.MatchingFirm.PricingConditions.exists_optimal
#print axioms Topkis.MatchingFirm.corollary_3_3_2_a
#print axioms Topkis.MatchingFirm.corollary_3_3_2_b
#print axioms Topkis.MatchingFirm.pricing_twoStage
#print axioms Topkis.MatchingFirm.corollary_3_3_2_c
#print axioms Topkis.MatchingFirm.corollary_3_3_2_d
#print axioms Topkis.MatchingFirm.corollary_3_3_2_e
#print axioms Topkis.MatchingFirm.pricingCounterexample
#print axioms Topkis.MatchingFirm.pricingCounterLower
#print axioms Topkis.MatchingFirm.pricingCounterUpper
#print axioms Topkis.MatchingFirm.corollary_3_3_2_a_printed_false
#print axioms Topkis.MatchingFirm.pricingLower
#print axioms Topkis.MatchingFirm.pricingUpper
#print axioms Topkis.MatchingFirm.pricing_bounds
#print axioms Topkis.MatchingFirm.pricingExample
#print axioms Topkis.MatchingFirm.pricing_instance
#print axioms Topkis.MatchingFirm.pricing_instance_all
#print axioms Topkis.MatchingFirm.ArgmaxIncreasing
#print axioms Topkis.MatchingFirm.firm_max_add_min_mul
#print axioms Topkis.MatchingFirm.necessity_argmax_congr
#print axioms Topkis.MatchingFirm.necessity_iff
#print axioms Topkis.MatchingFirm.theorem_3_3_6_a
#print axioms Topkis.MatchingFirm.theorem_3_3_6_b
#print axioms Topkis.MatchingFirm.theorem_3_3_6_e
#print axioms Topkis.MatchingFirm.necessity_scaling
#print axioms Topkis.MatchingFirm.necessity_margin
#print axioms Topkis.MatchingFirm.theorem_3_3_6_c
#print axioms Topkis.MatchingFirm.theorem_3_3_6_c_converse
#print axioms Topkis.MatchingFirm.theorem_3_3_6_c_printed_false
#print axioms Topkis.MatchingFirm.necessity_two_prices
#print axioms Topkis.MatchingFirm.theorem_3_3_6_d
#print axioms Topkis.MatchingFirm.theorem_3_3_6_d_printed_false
#print axioms Topkis.MatchingFirm.linearDemand
#print axioms Topkis.MatchingFirm.necessity_sum_single
#print axioms Topkis.MatchingFirm.theorem_3_3_6_f
#print axioms Topkis.MatchingFirm.theorem_3_3_6_f_univ
#print axioms Topkis.MatchingFirm.theorem_3_3_6_f_instance
#print axioms Topkis.MatchingFirm.theorem_3_3_6_f_printed_false
#print axioms Topkis.MatchingFirm.demand_unit_cost
#print axioms Topkis.MatchingFirm.demand_log_necessary
#print axioms Topkis.MatchingFirm.theorem_3_3_7
#print axioms Topkis.MatchingFirm.theorem_3_3_7_iff
#print axioms Topkis.MatchingFirm.theorem_3_3_7_instance
#print axioms Topkis.MatchingFirm.degreesProfit
#print axioms Topkis.MatchingFirm.claim_3_3_three_degrees
