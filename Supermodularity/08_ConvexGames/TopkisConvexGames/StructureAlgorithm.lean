/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.List.NodupEquivFin
import TopkisConvexGames.StructureOrder

/-!
# An algorithm for the extreme points of the core

Topkis, *Supermodularity and Complementarity*, Algorithm 5.2.1 and Theorem 5.2.11 (pp. 231-232), and
the certificate of p. 225 for vectors that are not extreme points.

The algorithm is a transition function `algStep` on states `AlgState`; one transition is one
iteration of step (d), or one iteration of step (b) with step (c). The state records the players
chosen so far (latest first), the finished sets `B₁, B₂, …` (latest first), the data of a running
step (d), and the numbers of iterations of the steps. The choice in step (b) is an arbitrary
function of the players chosen so far (`IsAdmissibleChoice`), so all runs are covered.

* `theorem_5_2_11_terminates`: every run stops, in step (b), and the numbers of iterations.
* `theorem_5_2_11`: the output is correct.
* `claim_5_2_step_b_count`: for an extreme point step (b) is executed `n + 1` times, not at most `n`
  times as the proof on p. 232 says (`claim_5_2_step_b_printed_false`).
* `claim_5_2_not_extreme_certificate`: the certificate of p. 225.

As printed, step (d) for `j = 1` starts with `k = 0` and refers to `π(0)`; here step (d) is skipped
for `j = 1`, in agreement with the count `n (n - 1) / 2` in the book.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-! ### The algorithm -/

/-- A state of Algorithm 5.2.1. The list `perm` is `[π(j), …, π(1)]`, so `D` is its set of members;
`sets` is `[B_j, …, B_1]`; `inner` is `some (B, π(k), [π(k - 1), …, π(1)])` while step (d) runs with
the current set `B` and index `k`; the three numbers count the iterations of the steps (b), (c),
(d). -/
structure AlgState (ι : Type*) where
  perm : List ι
  sets : List (Finset ι)
  inner : Option (Finset ι × ι × List ι)
  stopped : Bool
  countB : ℕ
  countC : ℕ
  countD : ℕ

/-- Step (a): the initial state. -/
def algStart (ι : Type*) : AlgState ι :=
  ⟨[], [], none, false, 0, 0, 0⟩

open Classical in
/-- The test in step (d): the player `k` is removed from `B` if the rest is tight. -/
noncomputable def algRemove [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) (B : Finset ι)
    (k : ι) : Finset ι :=
  if IsTight f y (B.erase k) then B.erase k else B

/-- One transition of Algorithm 5.2.1: an iteration of step (d) if one is due, and otherwise step
(b), followed by step (c) if a player is found. -/
noncomputable def algStep [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) : AlgState ι → AlgState ι
  | ⟨P, B, inn, true, b, c, d⟩ => ⟨P, B, inn, true, b, c, d⟩
  | ⟨P, B, some (A, k, []), false, b, c, d⟩ =>
      ⟨P, algRemove f y A k :: B, none, false, b, c, d + 1⟩
  | ⟨P, B, some (A, k, k' :: R), false, b, c, d⟩ =>
      ⟨P, B, some (algRemove f y A k, k', R), false, b, c, d + 1⟩
  | ⟨P, B, none, false, b, c, d⟩ =>
      match choose P, P with
      | none, _ => ⟨P, B, none, true, b + 1, c, d⟩
      | some i, [] => ⟨[i], {i} :: B, none, false, b + 1, c + 1, d⟩
      | some i, k :: R =>
          ⟨i :: k :: R, B, some (insert i (k :: R).toFinset, k, R), false, b + 1, c + 1, d⟩

/-- The choices allowed in step (b), as a function of the players chosen before: some player outside
`D` for which `D ∪ {i}` is tight if there is one, and otherwise none. -/
def IsAdmissibleChoice [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) : Prop :=
  ∀ L : List ι, (∀ i, choose L = some i → i ∉ L ∧ IsTight f y (insert i L.toFinset)) ∧
    (choose L = none → ∀ i, i ∉ L → ¬ IsTight f y (insert i L.toFinset))

/-- Admissible choices exist for all `f` and `y`. -/
theorem exists_admissibleChoice [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) :
    ∃ choose, IsAdmissibleChoice f y choose := by
  classical
  refine ⟨fun L => if h : ∃ i, i ∉ L ∧ IsTight f y (insert i L.toFinset) then some h.choose
    else none, fun L => ⟨fun i hi => ?_, fun hn i hi ht => ?_⟩⟩
  · simp only at hi
    split_ifs at hi with h
    rw [← Option.some_injective _ hi]
    exact h.choose_spec
  · simp only at hn
    split_ifs at hn with h
    exact h ⟨i, hi, ht⟩

/-! ### The result of step (d) -/

/-- All iterations of step (d) for one `j`: the players of the list are tested one by one. -/
noncomputable def algReduce [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) :
    Finset ι → List ι → Finset ι
  | B, [] => B
  | B, k :: R => algReduce f y (algRemove f y B k) R

/-- The list `[B_j, …, B_1]` for the players `[π(j), …, π(1)]`. -/
noncomputable def algSets [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) :
    List ι → List (Finset ι)
  | [] => []
  | i :: L => algReduce f y (insert i L.toFinset) L :: algSets f y L

/-- The state at the beginning of step (b) after the players of the list `L` have been chosen. -/
noncomputable def algOuter [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) (L : List ι) :
    AlgState ι :=
  ⟨L, algSets f y L, none, false, L.length, L.length, L.length * (L.length - 1) / 2⟩

/-- Step (d) needs one iteration for each player of the list. -/
theorem algStep_inner [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) (P : List ι) (B : List (Finset ι)) (b c : ℕ) (R : List ι) :
    ∀ (A : Finset ι) (k : ι) (d : ℕ),
      (algStep f y choose)^[R.length + 1] ⟨P, B, some (A, k, R), false, b, c, d⟩ =
        ⟨P, algReduce f y A (k :: R) :: B, none, false, b, c, d + (R.length + 1)⟩ := by
  induction R with
  | nil => intro A k d; rfl
  | cons k' R ih =>
    intro A k d
    rw [List.length_cons, Function.iterate_succ_apply]
    change (algStep f y choose)^[R.length + 1]
      ⟨P, B, some (algRemove f y A k, k', R), false, b, c, d + 1⟩ = _
    rw [ih]
    simp only [algReduce, AlgState.mk.injEq, true_and]
    omega

/-- From one iteration of step (b) to the next one. -/
theorem algStep_outer [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) (L : List ι) {i : ι} (hi : choose L = some i) :
    (algStep f y choose)^[L.length + 1] (algOuter f y L) = algOuter f y (i :: L) := by
  cases L with
  | nil =>
    simp [algStep, algOuter, hi, algSets, algReduce]
  | cons k R =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : algStep f y choose (algOuter f y (k :: R)) =
        ⟨i :: k :: R, algSets f y (k :: R), some (insert i (k :: R).toFinset, k, R), false,
          (k :: R).length + 1, (k :: R).length + 1,
          (k :: R).length * ((k :: R).length - 1) / 2⟩ := by
      simp only [algStep, algOuter, hi]
    rw [h1, algStep_inner]
    have h2 := Nat.triangle_succ (R.length + 1)
    simp only [algOuter, algSets, List.length_cons, AlgState.mk.injEq, true_and]
    exact h2.symm

/-- All sets `{π(1), …, π(j)}` of a list `[π(m), …, π(1)]` are tight. -/
def TightList [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) (L : List ι) : Prop :=
  ∀ L', L' <:+ L → IsTight f y L'.toFinset

variable [Fintype ι]

omit [Fintype ι] in
/-- Every run stops. The final state consists of the chosen players, and no further player can be
chosen. -/
theorem algorithm_terminates [Finite ι] [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0)
    {y : ι → ℝ} {choose : List ι → Option ι} (hc : IsAdmissibleChoice f y choose) :
    ∃ (t : ℕ) (L : List ι), (algStep f y choose)^[t] (algStart ι) =
        ⟨L, algSets f y L, none, true, L.length + 1, L.length, L.length * (L.length - 1) / 2⟩ ∧
      L.Nodup ∧ TightList f y L ∧ ∀ i, i ∉ L → ¬ IsTight f y (insert i L.toFinset) := by
  have := Fintype.ofFinite ι
  have key : ∀ (m : ℕ) (L : List ι), Fintype.card ι - L.length = m → L.Nodup →
      TightList f y L → ∃ (t : ℕ) (L' : List ι),
        (algStep f y choose)^[t] (algOuter f y L) = ⟨L', algSets f y L', none, true,
          L'.length + 1, L'.length, L'.length * (L'.length - 1) / 2⟩ ∧
        L'.Nodup ∧ TightList f y L' ∧ ∀ i, i ∉ L' → ¬ IsTight f y (insert i L'.toFinset) := by
    intro m
    induction m with
    | zero =>
      intro L hm hL ht
      have hall : ∀ i, i ∈ L := fun i => by
        by_contra hi
        have h1 := (List.nodup_cons.2 ⟨hi, hL⟩).length_le_card
        rw [List.length_cons] at h1
        omega
      have hn : choose L = none := by
        rcases h1 : choose L with _ | i
        · rfl
        · exact absurd (hall i) ((hc L).1 i h1).1
      refine ⟨1, L, ?_, hL, ht, fun i hi => absurd (hall i) hi⟩
      simp only [Function.iterate_one, algOuter, algStep, hn]
    | succ m ih =>
      intro L hm hL ht
      rcases h1 : choose L with _ | i
      · refine ⟨1, L, ?_, hL, ht, (hc L).2 h1⟩
        simp only [Function.iterate_one, algOuter, algStep, h1]
      · obtain ⟨h2, h3⟩ := (hc L).1 i h1
        obtain ⟨t, L', h4, h5⟩ := ih (i :: L) (by rw [List.length_cons]; omega)
          (List.nodup_cons.2 ⟨h2, hL⟩) (fun L'' hL'' => by
            rcases List.suffix_cons_iff.1 hL'' with rfl | h
            · rw [List.toFinset_cons]; exact h3
            · exact ht L'' h)
        refine ⟨t + (L.length + 1), L', ?_, h5⟩
        rw [Function.iterate_add_apply, algStep_outer f y choose L h1, h4]
  have hstart : algStart ι = algOuter f y [] := by simp [algStart, algOuter, algSets]
  rw [hstart]
  exact key _ [] rfl List.nodup_nil fun L' hL' => by
    rw [List.suffix_nil.1 hL']; exact isTight_empty h0 y

/-! ### The sets `B_j` -/

/-- Step (d) computes `B(y, i)` for a vector `y` of the core of a convex game: the players tested
are the earlier ones, the latest first. -/
theorem algReduce_eq_tightHull [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ core f) {i : ι} (R : List ι) (hR : TightList f y R) (hi : i ∉ R)
    (hnd : R.Nodup) : ∀ B : Finset ι, IsTight f y B → i ∈ B →
      B ⊆ tightHull f y i ∪ R.toFinset → algReduce f y B R = tightHull f y i := by
  induction R with
  | nil =>
    intro B hB hiB hsub
    refine (hsub.trans (by simp)).antisymm (tightHull_subset hiB hB)
  | cons k R ih =>
    intro B hB hiB hsub
    have hki : i ≠ k := fun e => hi (e ▸ List.mem_cons_self)
    have hkR := (List.nodup_cons.1 hnd).1
    have hR' : TightList f y R := fun L hL => hR L (hL.trans (List.suffix_cons k R))
    have hstep := ih hR' (fun hm => hi (List.mem_cons_of_mem k hm)) (List.nodup_cons.1 hnd).2
    rw [algReduce]
    have hsub' : ∀ a ∈ B, a ≠ k → a ∈ tightHull f y i ∪ R.toFinset := fun a ha hak => by
      have := hsub ha
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at this ⊢
      tauto
    by_cases hk : k ∈ tightHull f y i
    · have hno : ¬ IsTight f y (B.erase k) := fun ht =>
        absurd (tightHull_subset (Finset.mem_erase.2 ⟨hki, hiB⟩) ht hk) (Finset.notMem_erase k B)
      simp only [algRemove, hno, ↓reduceIte]
      refine hstep B hB hiB fun a ha => ?_
      by_cases hak : a = k
      · exact hak ▸ Finset.mem_union_left _ hk
      · exact hsub' a ha hak
    · have ht : IsTight f y (B.erase k) := by
        refine (isTight_iff_closed h hy).2 fun a ha l hl => ?_
        obtain ⟨hak, haB⟩ := Finset.mem_erase.1 ha
        refine Finset.mem_erase.2 ⟨fun e => ?_, tightHull_subset haB hB hl⟩
        rcases Finset.mem_union.1 (hsub' a haB hak) with h1 | h1
        · exact hk (e ▸ (tightLE_iff_mem hy).2 h1 hl)
        · have h2 := tightHull_subset h1 (hR' R (List.suffix_refl R)) hl
          exact hkR (List.mem_toFinset.1 (e ▸ h2))
      simp only [algRemove, ht, ↓reduceIte]
      refine hstep _ ht (Finset.mem_erase.2 ⟨hki, hiB⟩) fun a ha => ?_
      exact hsub' a (Finset.mem_erase.1 ha).2 (Finset.mem_erase.1 ha).1

/-- The sets that the algorithm computes for a vector of the core. -/
theorem algSets_eq_map [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ core f) (L : List ι) (hL : TightList f y L) (hnd : L.Nodup) :
    algSets f y L = L.map (tightHull f y) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hL' : TightList f y L := fun L' h' => hL L' (h'.trans (List.suffix_cons i L))
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd
    rw [algSets, List.map_cons, ih hL' h2, algReduce_eq_tightHull h hy L hL' h1 h2]
    · have := hL _ (List.suffix_refl _)
      rwa [List.toFinset_cons] at this
    · exact Finset.mem_insert_self i _
    · exact Finset.insert_subset (Finset.mem_union_left _ (claim_5_2_self_mem hy i))
        Finset.subset_union_right

/-! ### The permutation -/

/-- A list `[π(n), …, π(1)]` of all players, each once, is a permutation, and the sets of the first
players are the sets of members of its final segments. -/
theorem exists_perm_of_list [DecidableEq ι] {L : List ι} (hnd : L.Nodup) (hall : ∀ i, i ∈ L) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, L.reverse = List.ofFn π ∧
      ∀ j, ahead π j = (L.reverse.take j).toFinset := by
  have hlen : L.reverse.length = Fintype.card ι := by
    rw [List.length_reverse, ← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    ext i; simp [hall i]
  let e := List.Nodup.getEquivOfForallMemList L.reverse (List.nodup_reverse.2 hnd)
    fun i => List.mem_reverse.2 (hall i)
  let π : Fin (Fintype.card ι) ≃ ι := (finCongr hlen.symm).trans e
  have hπ : ∀ (k : ℕ) (hk : k < Fintype.card ι), π ⟨k, hk⟩ =
      L.reverse[k]'(by rw [hlen]; exact hk) :=
    fun k hk => rfl
  refine ⟨π, List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k h1 h2 => ?_, fun j => ?_⟩
  · rw [List.getElem_ofFn, hπ]
  · ext i
    rw [mem_ahead, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · intro hi
      refine ⟨π.symm i, lt_min hi (by rw [hlen]; exact (π.symm i).2), ?_⟩
      rw [← hπ _ (π.symm i).2]
      exact π.apply_symm_apply i
    · rintro ⟨k, hk, rfl⟩
      have h1 : k < Fintype.card ι := by rw [← hlen]; exact (lt_min_iff.1 hk).2
      rw [← hπ k h1, Equiv.symm_apply_apply]
      exact (lt_min_iff.1 hk).1

/-- If all sets of first players of a list of all players are tight, then the greedy algorithm
generates `y`. -/
theorem greedy_of_tightList [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0) {y : ι → ℝ}
    {L : List ι} (hL : TightList f y L) (hnd : L.Nodup) (hall : ∀ i, i ∈ L) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, L.reverse = List.ofFn π ∧ y = greedy f π := by
  obtain ⟨π, h1, h2⟩ := exists_perm_of_list hnd hall
  refine ⟨π, h1, eq_greedy_of_tight h0 fun j _ => ?_⟩
  rw [h2, List.take_reverse, List.toFinset_reverse]
  exact hL (L.drop (L.length - j)) (List.drop_suffix _ _)

/-! ### Theorem 5.2.11 -/

/-- **Topkis, p. 225**, one direction: if `S'` is a tight set of players, not all of them, and no
set `S' ∪ {i'}` with `i' ∉ S'` is tight, then `y` is not an extreme point of the core. -/
theorem not_extreme_of_tight_maximal [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} {D : Finset ι} (hD : IsTight f y D) (hne : D ≠ Finset.univ)
    (hmax : ∀ i, i ∉ D → ¬ IsTight f y (insert i D)) : y ∉ (core f).extremePoints ℝ := by
  intro hy
  obtain ⟨π, hπ⟩ := claim_5_2_exists_compatible (theorem_5_2_9_a h hy)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Dᶜ (fun i => π.symm i) (by
    rwa [← Finset.compl_ne_univ_iff_nonempty, compl_compl])
  rw [Finset.mem_compl] at hi
  refine hmax i hi ?_
  have h1 : insert i D = tightHull f y i ∪ D := by
    refine (Finset.insert_subset (Finset.mem_union_left _ (claim_5_2_self_mem hy.1 i))
      Finset.subset_union_right).antisymm (Finset.union_subset (fun l hl => ?_)
        (Finset.subset_insert i D))
    by_cases hli : l = i
    · exact hli ▸ Finset.mem_insert_self l D
    · by_contra hl'
      have h2 : l ∉ D := fun hm => hl' (Finset.mem_insert_of_mem hm)
      have h3 := hmin l (Finset.mem_compl.2 h2)
      exact absurd (isCompatible_iff.1 hπ l i ((tightLE_iff_mem hy.1).2 hl) hli) (not_lt.2 h3)
  rw [h1]
  exact (isTight_union_inter h hy.1 (claim_5_2_tightHull_tight h hy.1 i) hD).1

/-- **Theorem 5.2.11**, first statement, with the numbers of iterations in its proof (Topkis,
pp. 231-232). For every admissible choice in step (b) the algorithm stops, and it stops in step (b).
If `m` players have been chosen, then steps (b), (c) and (d) have been executed `m + 1`, `m` and
`m (m - 1) / 2` times, and `m ≤ n`. This does not need a convex game. -/
theorem theorem_5_2_11_terminates [DecidableEq ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0) (y : ι → ℝ)
    {choose : List ι → Option ι} (hc : IsAdmissibleChoice f y choose) :
    ∃ t : ℕ, ∃ s, (algStep f y choose)^[t] (algStart ι) = s ∧ s.stopped = true ∧
      s.inner = none ∧ s.perm.length ≤ Fintype.card ι ∧ s.countB = s.perm.length + 1 ∧
        s.countC = s.perm.length ∧ s.countD = s.perm.length * (s.perm.length - 1) / 2 := by
  obtain ⟨t, L, h1, h2, _⟩ := algorithm_terminates h0 hc
  exact ⟨t, _, h1, rfl, rfl, h2.length_le_card, rfl, rfl, rfl⟩

omit [Fintype ι] in
/-- A stopped state does not change. -/
theorem algStep_iterate_of_stopped [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ)
    (choose : List ι → Option ι) {s : AlgState ι} (hs : s.stopped = true) (t : ℕ) :
    (algStep f y choose)^[t] s = s := by
  obtain ⟨P, B, inn, st, b, c, d⟩ := s
  simp only at hs
  subst hs
  exact Function.iterate_fixed rfl t

omit [Fintype ι] in
/-- Two stopped states of the same run are equal. -/
theorem algorithm_final_unique [DecidableEq ι] {f : Finset ι → ℝ} {y : ι → ℝ}
    {choose : List ι → Option ι} {s : AlgState ι} {t u : ℕ}
    (ht : ((algStep f y choose)^[t] s).stopped = true)
    (hu : ((algStep f y choose)^[u] s).stopped = true) :
    (algStep f y choose)^[t] s = (algStep f y choose)^[u] s := by
  rcases le_total t u with h | h
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Function.iterate_add_apply, algStep_iterate_of_stopped f y choose ht]
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Function.iterate_add_apply, algStep_iterate_of_stopped f y choose hu]

/-- **Theorem 5.2.11** (Topkis, p. 231): the output of Algorithm 5.2.1 for a convex game and a
payoff vector `y`, for every admissible choice in step (b). Let `s` be the state in which the
algorithm stops and `D` the set of the chosen players. If `D ≠ N`, then `y` is not an extreme point
of the core. If `D = N`, then `y` is an extreme point of the core, the chosen players form a
permutation `π` with which the greedy algorithm generates `y`, and `B_j = B(y, π(j))` for each
`j`. -/
theorem theorem_5_2_11 [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) (y : ι → ℝ)
    {choose : List ι → Option ι} (hc : IsAdmissibleChoice f y choose) {t : ℕ} {s : AlgState ι}
    (hs : (algStep f y choose)^[t] (algStart ι) = s) (hstop : s.stopped = true) :
    (s.perm.toFinset ≠ Finset.univ → y ∉ (core f).extremePoints ℝ) ∧
      (s.perm.toFinset = Finset.univ → y ∈ (core f).extremePoints ℝ ∧
        ∃ π : Fin (Fintype.card ι) ≃ ι, s.perm.reverse = List.ofFn π ∧ y = greedy f π ∧
          s.sets.reverse = List.ofFn fun j => tightHull f y (π j)) := by
  obtain ⟨u, L, h1, h2, h3, h4⟩ := algorithm_terminates h.empty hc
  have h5 := algorithm_final_unique (t := t) (u := u) (by rw [hs]; exact hstop) (by rw [h1])
  rw [hs, h1] at h5
  subst h5
  refine ⟨fun hD => not_extreme_of_tight_maximal h (h3 L (List.suffix_refl L)) hD fun i hi =>
    h4 i fun hm => hi (List.mem_toFinset.2 hm), fun hD => ?_⟩
  have hall : ∀ i, i ∈ L := fun i => List.mem_toFinset.1 (hD ▸ Finset.mem_univ i)
  obtain ⟨π, h6, h7⟩ := greedy_of_tightList h.empty h3 h2 hall
  have hy : y ∈ (core f).extremePoints ℝ := h7 ▸ greedy_extreme h π
  refine ⟨hy, π, h6, h7, ?_⟩
  rw [algSets_eq_map h hy.1 L h3 h2, ← List.map_reverse, h6, List.map_ofFn]
  rfl

/-- The numbers of iterations for an extreme point of the core with `n` players: step (b) is
executed `n + 1` times, the last time to stop; step (c) `n` times and step (d) `n (n - 1) / 2`
times. -/
theorem claim_5_2_step_b_count [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) {choose : List ι → Option ι}
    (hc : IsAdmissibleChoice f y choose) : ∃ t : ℕ, ∃ s,
      (algStep f y choose)^[t] (algStart ι) = s ∧ s.stopped = true ∧
        s.countB = Fintype.card ι + 1 ∧ s.countC = Fintype.card ι ∧
          s.countD = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨t, L, h1, h2, _⟩ := algorithm_terminates h.empty hc
  have h3 := theorem_5_2_11 h y hc h1 rfl
  have h4 : L.toFinset = Finset.univ := by
    by_contra hne; exact h3.1 hne hy
  have h5 : L.length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup h2, h4, Finset.card_univ]
  exact ⟨t, _, h1, rfl, by rw [h5], h5, by rw [h5]⟩

/-- **Topkis, p. 232**, as printed: "there are at most `n` iterations of step (b)". This is false
for each extreme point of the core; here for one player and `f = 0`. -/
theorem claim_5_2_step_b_printed_false :
    ¬ ∀ (f : Finset (Fin 1) → ℝ) (y : Fin 1 → ℝ) (choose : List (Fin 1) → Option (Fin 1)),
      IsConvexGame f → IsAdmissibleChoice f y choose → ∀ t : ℕ,
        ((algStep f y choose)^[t] (algStart (Fin 1))).countB ≤ Fintype.card (Fin 1) := by
  intro h
  have hf : IsConvexGame (fun _ : Finset (Fin 1) => (0 : ℝ)) := ⟨rfl, fun _ _ _ _ => by simp⟩
  have hy := greedy_extreme hf (Fintype.equivFin (Fin 1)).symm
  obtain ⟨choose, hc⟩ := exists_admissibleChoice (fun _ : Finset (Fin 1) => (0 : ℝ))
    (greedy (fun _ => 0) (Fintype.equivFin (Fin 1)).symm)
  obtain ⟨t, s, h1, _, h2, _⟩ := claim_5_2_step_b_count hf hy hc
  have h3 := h _ _ choose hf hc t
  rw [h1, h2] at h3
  omega

/-- **Topkis, p. 225**: a payoff vector `y` is not an extreme point of the core of a convex game if
and only if there is a tight set `S'`, not the set of all players, such that no set `S' ∪ {i'}` with
`i' ∉ S'` is tight. -/
theorem claim_5_2_not_extreme_certificate [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (y : ι → ℝ) : y ∉ (core f).extremePoints ℝ ↔ ∃ S' : Finset ι, S' ≠ Finset.univ ∧
      f S' = ∑ i ∈ S', y i ∧ ∀ i', i' ∉ S' → f (S' ∪ {i'}) ≠ ∑ i ∈ S' ∪ {i'}, y i := by
  have e : ∀ (S : Finset ι) (i : ι), S ∪ {i} = insert i S := fun S i => by
    rw [Finset.union_comm, Finset.insert_eq]
  constructor
  · intro hy
    obtain ⟨choose, hc⟩ := exists_admissibleChoice f y
    obtain ⟨t, L, h1, h2, h3, h4⟩ := algorithm_terminates h.empty hc
    refine ⟨L.toFinset, fun hD => hy ((theorem_5_2_11 h y hc h1 rfl).2 hD).1,
      (h3 L (List.suffix_refl L)).symm, fun i hi he => ?_⟩
    rw [e] at he
    exact h4 i (fun hm => hi (List.mem_toFinset.2 hm)) he.symm
  · rintro ⟨S', h1, h2, h3⟩
    exact not_extreme_of_tight_maximal h h2.symm h1 fun i hi ht =>
      h3 i hi (by rw [e]; exact ht.symm)

/-- **Topkis, p. 225**: a payoff vector `y` is an extreme point of the core of a convex game if and
only if the greedy algorithm generates it with some permutation. -/
theorem claim_5_2_extreme_certificate [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (y : ι → ℝ) : y ∈ (core f).extremePoints ℝ ↔
      ∃ π : Fin (Fintype.card ι) ≃ ι, y = greedy f π :=
  ⟨fun hy => (exists_greedy_eq h hy).imp fun _ e => e.symm, fun ⟨π, e⟩ => e ▸ greedy_extreme h π⟩

end Topkis.ConvexGames
