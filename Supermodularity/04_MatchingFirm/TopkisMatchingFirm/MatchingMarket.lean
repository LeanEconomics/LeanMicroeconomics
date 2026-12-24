/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TopkisSupermodularFunctions.Definitions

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
