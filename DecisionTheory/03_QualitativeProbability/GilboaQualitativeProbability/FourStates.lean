/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.QualitativeBasics
import Mathlib.Data.Fin.Tuple.Sort

/-!
# At most four states: every qualitative probability is represented

Gilboa, p. 159: de Finetti's conjecture, that a probability represents every qualitative
probability, is true if `S` has at most four elements. The book gives no proof.

`S` is cut into four events `E 0 ≿ E 1 ≿ E 2 ≿ E 3` with at most one state each. A subset `X` of
`{0, 1, 2, 3}` is coded by the number with binary digits `X`, so the relation becomes a table of
signs `cmpCode r E X Y` for `X, Y < 16`. By Cancellation the 40 pairs of disjoint subsets determine
the table. `search` runs through the possible signs of these pairs one after the other. It drops a
branch as soon as a listed instance of transitivity fails, and checks at the end that one of 99
listed weight vectors has exactly these signs. `search_eq_true` evaluates it in the kernel, and
`search_sound` transfers the outcome to every qualitative probability.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S : Type*} {r : Set S → Set S → Prop}

/-! ### The search -/

/-- The sign of a comparison of natural numbers: `2` for more, `1` for equal, `0` for less. -/
def natSign (x y : ℕ) : ℕ := if y < x then 2 else if x = y then 1 else 0

/-- The weight of a coded subset of `{0, 1, 2, 3}`. -/
def codeWeight (w : ℕ × ℕ × ℕ × ℕ) (X : ℕ) : ℕ :=
  (if X.testBit 0 then w.1 else 0) + (if X.testBit 1 then w.2.1 else 0) +
    (if X.testBit 2 then w.2.2.1 else 0) + if X.testBit 3 then w.2.2.2 else 0

/-- Transitivity for signs, in both directions. -/
def transSign (p q s : ℕ) : Bool :=
  (!(1 ≤ p && 1 ≤ q) || (if p = 2 || q = 2 then s = 2 else 1 ≤ s)) &&
    (!(p ≤ 1 && q ≤ 1) || (if p = 0 || q = 0 then s = 0 else s ≤ 1))

/-- Look up the sign of a pair in a table of signs of disjoint pairs, after cancelling the common
part; the larger code comes first in the table. -/
def signLookup (T : List ((ℕ × ℕ) × ℕ)) (X Y : ℕ) : Option ℕ :=
  let X' := X ^^^ (X &&& Y)
  let Y' := Y ^^^ (X &&& Y)
  if Y' ≤ X' then (T.find? fun e => e.1 == (X', Y')).map fun e => e.2
  else (T.find? fun e => e.1 == (Y', X')).map fun e => 2 - e.2

/-- An instance of transitivity holds in the table, or concerns pairs not yet in it. -/
def transOk (T : List ((ℕ × ℕ) × ℕ)) (t : ℕ × ℕ × ℕ) : Bool :=
  match signLookup T t.1 t.2.1, signLookup T t.2.1 t.2.2, signLookup T t.1 t.2.2 with
  | some p, some q, some s => transSign p q s
  | _, _, _ => true

/-- Search through all tables of signs. Each entry of the plan has a pair, the signs it may have,
and the instances of transitivity to test once its sign is known. -/
def search (W : List (ℕ × ℕ × ℕ × ℕ)) :
    List ((ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ)) → List ((ℕ × ℕ) × ℕ) → Bool
  | [], T => W.any fun w => T.all fun e =>
      natSign (codeWeight w e.1.1) (codeWeight w e.1.2) == e.2
  | (p, vals, ts) :: L, T => vals.all fun v =>
      !(ts.all fun t => transOk ((p, v) :: T) t) || search W L ((p, v) :: T)

/-- The 40 pairs of disjoint subsets, in the order of the search. -/
def searchPlan : List ((ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ)) :=
  [((2, 1), [0, 1], []),
    ((4, 2), [0, 1], []),
    ((8, 4), [0, 1], []),
    ((8, 0), [1, 2], []),
    ((1, 0), [0, 1, 2], []),
    ((2, 0), [0, 1, 2], [(0, 1, 2)]),
    ((4, 0), [0, 1, 2], [(0, 4, 8), (0, 2, 4)]),
    ((3, 0), [0, 1, 2], [(0, 1, 3)]),
    ((4, 1), [0, 1, 2], [(1, 2, 4)]),
    ((5, 0), [0, 1, 2], [(0, 1, 5)]),
    ((6, 0), [0, 1, 2], [(0, 2, 6)]),
    ((8, 1), [0, 1, 2], [(1, 4, 8)]),
    ((8, 2), [0, 1, 2], [(2, 4, 8)]),
    ((9, 0), [0, 1, 2], [(0, 1, 9)]),
    ((10, 0), [0, 1, 2], [(0, 2, 10)]),
    ((12, 0), [0, 1, 2], [(0, 4, 12)]),
    ((4, 3), [0, 1, 2], [(1, 3, 4)]),
    ((5, 2), [0, 1, 2], [(1, 2, 5)]),
    ((6, 1), [0, 1, 2], [(1, 2, 6)]),
    ((7, 0), [0, 1, 2], [(0, 1, 7)]),
    ((8, 3), [0, 1, 2], [(1, 3, 8)]),
    ((8, 5), [0, 1, 2], [(1, 5, 8)]),
    ((8, 6), [0, 1, 2], [(2, 6, 8)]),
    ((9, 2), [0, 1, 2], [(1, 2, 9)]),
    ((9, 4), [0, 1, 2], [(1, 4, 9)]),
    ((10, 1), [0, 1, 2], [(1, 6, 10), (1, 2, 10)]),
    ((10, 4), [0, 1, 2], [(2, 4, 10)]),
    ((11, 0), [0, 1, 2], [(0, 1, 11)]),
    ((12, 1), [0, 1, 2], [(1, 10, 12)]),
    ((12, 2), [0, 1, 2], [(2, 4, 12), (1, 2, 12)]),
    ((13, 0), [0, 1, 2], [(0, 1, 13)]),
    ((14, 0), [0, 1, 2], [(0, 2, 14)]),
    ((8, 7), [0, 1, 2], [(1, 7, 8)]),
    ((9, 6), [0, 1, 2], [(1, 6, 9), (5, 6, 9)]),
    ((10, 5), [0, 1, 2], [(5, 6, 10)]),
    ((11, 4), [0, 1, 2], [(1, 4, 11)]),
    ((12, 3), [0, 1, 2], [(3, 5, 12)]),
    ((13, 2), [0, 1, 2], [(1, 2, 13)]),
    ((14, 1), [0, 1, 2], [(1, 6, 14)]),
    ((15, 0), [2], [(0, 1, 15)])]

/-- One weight vector for each of the 99 tables of signs. -/
def searchWeights : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (2, 1, 0, 0), (1, 1, 1, 1), (2, 1, 1, 0),
    (2, 1, 1, 1), (2, 2, 1, 0), (3, 1, 1, 0), (2, 2, 1, 1), (3, 1, 1, 1), (3, 2, 1, 0),
    (2, 2, 2, 1), (3, 2, 1, 1), (3, 2, 2, 0), (4, 1, 1, 1), (4, 2, 1, 0), (3, 2, 2, 1),
    (3, 3, 1, 1), (4, 2, 1, 1), (3, 2, 2, 2), (3, 3, 2, 1), (4, 2, 2, 1), (4, 3, 1, 1),
    (4, 3, 2, 0), (5, 2, 1, 1), (3, 3, 2, 2), (4, 3, 2, 1), (5, 2, 2, 1), (5, 3, 1, 1),
    (4, 3, 2, 2), (4, 3, 3, 1), (4, 4, 2, 1), (5, 2, 2, 2), (5, 3, 2, 1), (6, 2, 2, 1),
    (6, 3, 1, 1), (4, 3, 3, 2), (5, 3, 2, 2), (5, 3, 3, 1), (5, 4, 2, 1), (6, 3, 2, 1),
    (4, 4, 3, 2), (5, 3, 3, 2), (5, 4, 2, 2), (5, 4, 3, 1), (6, 3, 2, 2), (6, 4, 2, 1),
    (7, 3, 2, 1), (5, 4, 3, 2), (6, 4, 3, 1), (7, 3, 2, 2), (7, 4, 2, 1), (5, 4, 3, 3),
    (5, 4, 4, 2), (6, 4, 3, 2), (6, 4, 4, 1), (6, 5, 2, 2), (6, 5, 3, 1), (7, 3, 3, 2),
    (7, 4, 2, 2), (8, 3, 2, 2), (8, 4, 2, 1), (6, 5, 3, 2), (7, 4, 3, 2), (7, 5, 3, 1),
    (6, 4, 4, 3), (6, 5, 4, 2), (7, 4, 4, 2), (7, 5, 3, 2), (7, 5, 4, 1), (8, 4, 3, 2),
    (8, 5, 2, 2), (6, 5, 4, 3), (7, 5, 3, 3), (7, 5, 4, 2), (7, 6, 3, 2), (9, 4, 3, 2),
    (7, 5, 4, 3), (7, 6, 4, 2), (8, 5, 4, 2), (8, 6, 3, 2), (8, 6, 4, 1), (9, 5, 3, 2),
    (10, 4, 3, 2), (7, 6, 5, 3), (8, 6, 4, 3), (8, 6, 5, 2), (8, 7, 4, 2), (9, 6, 4, 2),
    (10, 6, 3, 2), (9, 6, 5, 2), (8, 6, 5, 4), (9, 7, 4, 3), (10, 7, 4, 2), (9, 7, 5, 3),
    (10, 7, 6, 2), (10, 8, 4, 3), (10, 8, 6, 3)]

/-- The search succeeds: every table of signs that passes the tests comes from weights. -/
theorem search_eq_true : search searchWeights searchPlan [] = true := by decide +kernel

/-- A sign function that agrees with a table is found by `signLookup`. -/
theorem signLookup_sound {F : ℕ → ℕ → ℕ} (hF : ∀ X Y, F Y X = 2 - F X Y)
    (hc : ∀ X Y, F X Y = F (X ^^^ (X &&& Y)) (Y ^^^ (X &&& Y))) {T : List ((ℕ × ℕ) × ℕ)}
    (hT : ∀ e ∈ T, F e.1.1 e.1.2 = e.2) {X Y v : ℕ} (h : signLookup T X Y = some v) :
    F X Y = v := by
  unfold signLookup at h
  rw [hc]
  generalize X ^^^ (X &&& Y) = X' at h ⊢
  generalize Y ^^^ (X &&& Y) = Y' at h ⊢
  simp only at h
  split_ifs at h
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := hT e (List.mem_of_find?_eq_some he)
    have h2 : e.1 = (X', Y') := by simpa using List.find?_some he
    rwa [h2] at h1
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := hT e (List.mem_of_find?_eq_some he)
    have h2 : e.1 = (Y', X') := by simpa using List.find?_some he
    rw [h2] at h1
    rw [hF Y' X', h1]

/-- **Soundness of the search**: a transitive, antisymmetric and cancellative sign function with
allowed values agrees with one of the weight vectors on all listed pairs. -/
theorem search_sound {F : ℕ → ℕ → ℕ} (hF : ∀ X Y, F Y X = 2 - F X Y)
    (hc : ∀ X Y, F X Y = F (X ^^^ (X &&& Y)) (Y ^^^ (X &&& Y)))
    (ht : ∀ X Y Z, transSign (F X Y) (F Y Z) (F X Z) = true) {W : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ (L : List ((ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ))) (T : List ((ℕ × ℕ) × ℕ)),
      (∀ e ∈ T, F e.1.1 e.1.2 = e.2) → (∀ e ∈ L, F e.1.1 e.1.2 ∈ e.2.1) → search W L T = true →
      ∃ w ∈ W, (∀ e ∈ T, natSign (codeWeight w e.1.1) (codeWeight w e.1.2) = F e.1.1 e.1.2) ∧
        ∀ e ∈ L, natSign (codeWeight w e.1.1) (codeWeight w e.1.2) = F e.1.1 e.1.2 := by
  intro L
  induction L with
  | nil =>
    intro T hT _ hs
    obtain ⟨w, hw, hall⟩ := List.any_eq_true.1 hs
    refine ⟨w, hw, fun e he => ?_, by simp⟩
    rw [hT e he]
    simpa using List.all_eq_true.1 hall e he
  | cons a L ih =>
    obtain ⟨p, vals, ts⟩ := a
    intro T hT hL hs
    have hv : F p.1 p.2 ∈ vals := hL (p, vals, ts) (by simp)
    have h1 := List.all_eq_true.1 hs _ hv
    have hT' : ∀ e ∈ (p, F p.1 p.2) :: T, F e.1.1 e.1.2 = e.2 := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · exact hT e he
    have h2 : (ts.all fun t => transOk ((p, F p.1 p.2) :: T) t) = true := by
      rw [List.all_eq_true]
      intro t _
      unfold transOk
      split
      · rename_i u v s hu hv hs'
        rw [← signLookup_sound hF hc hT' hu, ← signLookup_sound hF hc hT' hv,
          ← signLookup_sound hF hc hT' hs']
        exact ht _ _ _
      · rfl
    rw [h2, Bool.not_true, Bool.false_or] at h1
    obtain ⟨w, hw, h3, h4⟩ := ih _ hT' (fun e he => hL e (by simp [he])) h1
    refine ⟨w, hw, fun e he => h3 e (by simp [he]), fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact h3 (p, F p.1 p.2) (by simp)
    · exact h4 e he

/-! ### Coding events -/

/-- The union of the events whose index is a binary digit of `X`. -/
def codeEvent (E : Fin 4 → Set S) (X : ℕ) : Set S := {s | ∃ i : Fin 4, X.testBit i ∧ s ∈ E i}

open Classical in
/-- The sign of a comparison: `2` for strictly more likely, `1` for equally likely, `0` for strictly
less likely. -/
noncomputable def cmpCode (r : Set S → Set S → Prop) (E : Fin 4 → Set S) (X Y : ℕ) : ℕ :=
  if r (codeEvent E X) (codeEvent E Y) then if r (codeEvent E Y) (codeEvent E X) then 1 else 2
  else 0

theorem cmpCode_swap (h : IsQualitativeProb Set.univ r) (E : Fin 4 → Set S) (X Y : ℕ) :
    cmpCode r E Y X = 2 - cmpCode r E X Y := by
  unfold cmpCode
  by_cases h1 : r (codeEvent E X) (codeEvent E Y) <;>
    by_cases h2 : r (codeEvent E Y) (codeEvent E X)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (h.of_not h1) h2

theorem codeEvent_cancel (E : Fin 4 → Set S) (hd : Pairwise (Function.onFun Disjoint E))
    (X Y : ℕ) : codeEvent E (X ^^^ (X &&& Y)) = codeEvent E X \ codeEvent E Y := by
  ext s
  simp only [codeEvent, Set.mem_ofPred_eq, Set.mem_sdiff, Nat.testBit_xor, Nat.testBit_and]
  constructor
  · rintro ⟨i, hi, hs⟩
    refine ⟨⟨i, by by_contra h0; simp [h0] at hi, hs⟩, ?_⟩
    rintro ⟨j, hj, hs'⟩
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) hs hs'
    subst hij
    simp [hj] at hi
  · rintro ⟨⟨i, hi, hs⟩, hn⟩
    refine ⟨i, ?_, hs⟩
    have : ¬ Y.testBit i := fun hj => hn ⟨i, hj, hs⟩
    simp [hi, this]

/-- Cancelling the common part does not change a comparison. -/
theorem sdiff_iff (h : IsQualitativeProb Set.univ r) (A B : Set S) :
    r (A \ B) (B \ A) ↔ r A B := by
  have h1 := h.can (A := A \ B) (B := B \ A) (C := A ∩ B)
    (Set.disjoint_left.2 fun x hx hy => hx.2 hy.2) (Set.disjoint_left.2 fun x hx hy => hx.2 hy.1)
  have e1 : A \ B ∪ A ∩ B = A := Set.sdiff_union_inter A B
  have e2 : B \ A ∪ A ∩ B = B := by
    rw [Set.inter_comm]
    exact Set.sdiff_union_inter B A
  rwa [e1, e2] at h1

theorem cmpCode_cancel (h : IsQualitativeProb Set.univ r) {E : Fin 4 → Set S}
    (hd : Pairwise (Function.onFun Disjoint E)) (X Y : ℕ) :
    cmpCode r E X Y = cmpCode r E (X ^^^ (X &&& Y)) (Y ^^^ (X &&& Y)) := by
  have h1 := codeEvent_cancel E hd X Y
  have h2 := codeEvent_cancel E hd Y X
  rw [Nat.and_comm] at h2
  have h3 := sdiff_iff h (codeEvent E X) (codeEvent E Y)
  have h4 := sdiff_iff h (codeEvent E Y) (codeEvent E X)
  unfold cmpCode
  rw [h1, h2]
  rw [propext h3, propext h4]

theorem cmpCode_trans (h : IsQualitativeProb Set.univ r) (E : Fin 4 → Set S) (X Y Z : ℕ) :
    transSign (cmpCode r E X Y) (cmpCode r E Y Z) (cmpCode r E X Z) = true := by
  unfold cmpCode
  generalize codeEvent E X = A
  generalize codeEvent E Y = B
  generalize codeEvent E Z = C
  have t1 : r A B → r B C → r A C := h.tr
  have t2 : r C B → r B A → r C A := h.tr
  have t3 : r B C → r C A → r B A := h.tr
  have t4 : r C A → r A B → r C B := h.tr
  have t5 : r A C → r C B → r A B := h.tr
  have t6 : r B A → r A C → r B C := h.tr
  have c1 := h.tot A B
  have c2 := h.tot B C
  have c3 := h.tot A C
  by_cases h1 : r A B <;> by_cases h2 : r B A <;> by_cases h3 : r B C <;> by_cases h4 : r C B <;>
    by_cases h5 : r A C <;> by_cases h6 : r C A <;> simp_all [transSign]

theorem codeWeight_cancel (w : ℕ × ℕ × ℕ × ℕ) (X Y : ℕ) :
    natSign (codeWeight w X) (codeWeight w Y) =
      natSign (codeWeight w (X ^^^ (X &&& Y))) (codeWeight w (Y ^^^ (X &&& Y))) := by
  have key : ∃ c, codeWeight w X = codeWeight w (X ^^^ (X &&& Y)) + c ∧
      codeWeight w Y = codeWeight w (Y ^^^ (X &&& Y)) + c := by
    refine ⟨codeWeight w (X &&& Y), ?_, ?_⟩ <;>
      (unfold codeWeight
       simp only [Nat.testBit_xor, Nat.testBit_and]
       cases X.testBit 0 <;> cases X.testBit 1 <;> cases X.testBit 2 <;> cases X.testBit 3 <;>
         cases Y.testBit 0 <;> cases Y.testBit 1 <;> cases Y.testBit 2 <;> cases Y.testBit 3 <;>
         simp <;> omega)
  obtain ⟨c, h1, h2⟩ := key
  rw [h1, h2]
  unfold natSign
  split_ifs <;> omega

/-- Every pair of codes below 16 reduces to a listed pair, to the reverse of one, or to `(0, 0)`. -/
theorem searchPlan_covers : ∀ X < 16, ∀ Y < 16,
    (X ^^^ (X &&& Y), Y ^^^ (X &&& Y)) ∈ searchPlan.map (fun e => e.1) ∨
      (Y ^^^ (X &&& Y), X ^^^ (X &&& Y)) ∈ searchPlan.map (fun e => e.1) ∨
      (X ^^^ (X &&& Y) = 0 ∧ Y ^^^ (X &&& Y) = 0) := by decide +kernel

/-- The signs allowed in the plan are all signs, except for the five comparisons known in
advance. -/
theorem searchPlan_values : ∀ e ∈ searchPlan, e.2.1 = [0, 1, 2] ∨
    (e.1 = (2, 1) ∨ e.1 = (4, 2) ∨ e.1 = (8, 4)) ∧ e.2.1 = [0, 1] ∨
    e.1 = (8, 0) ∧ e.2.1 = [1, 2] ∨ e.1 = (15, 0) ∧ e.2.1 = [2] := by decide +kernel

/-! ### Representation -/

/-- Four disjoint events in decreasing order of likelihood that cover `S`: there are weights that
order all unions of these events as the relation does. -/
theorem exists_weights (h : IsQualitativeProb Set.univ r) {E : Fin 4 → Set S}
    (hE : IsEventPartition E) (h1 : r (E 0) (E 1)) (h2 : r (E 1) (E 2)) (h3 : r (E 2) (E 3)) :
    ∃ w : ℕ × ℕ × ℕ × ℕ, ∀ X < 16, ∀ Y < 16,
      (r (codeEvent E X) (codeEvent E Y) ↔ codeWeight w Y ≤ codeWeight w X) := by
  have e0 : codeEvent E 0 = ∅ := by
    ext s
    simp [codeEvent]
  have e1 : codeEvent E 1 = E 0 := by
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have e2 : codeEvent E 2 = E 1 := by
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have e4 : codeEvent E 4 = E 2 := by
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have e8 : codeEvent E 8 = E 3 := by
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have e15 : codeEvent E 15 = Set.univ := by
    rw [← hE.iUnion_eq]
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have hF := cmpCode_swap h E
  have hc := cmpCode_cancel h hE.disjoint
  have hval : ∀ e ∈ searchPlan, cmpCode r E e.1.1 e.1.2 ∈ e.2.1 := by
    intro e he
    have hle : ∀ X Y, r (codeEvent E Y) (codeEvent E X) → cmpCode r E X Y ∈ [0, 1] := by
      intro X Y hr
      unfold cmpCode
      simp only [hr, ite_true]
      split_ifs <;> simp
    rcases searchPlan_values e he with hv | ⟨hp, hv⟩ | ⟨hp, hv⟩ | ⟨hp, hv⟩
    · rw [hv]
      unfold cmpCode
      split_ifs <;> simp
    · rw [hv]
      rcases hp with hp | hp | hp <;> rw [hp]
      · exact hle _ _ (by rwa [e1, e2])
      · exact hle _ _ (by rwa [e2, e4])
      · exact hle _ _ (by rwa [e4, e8])
    · rw [hv, hp]
      unfold cmpCode
      have : r (codeEvent E 8) (codeEvent E 0) := by
        rw [e0]
        exact h.nonneg _ (Set.mem_univ _)
      simp only [this, ite_true]
      split_ifs <;> simp
    · rw [hv, hp]
      unfold cmpCode
      simp only [e0, e15, h.nontrivial.1, h.nontrivial.2, ite_true, ite_false, List.mem_singleton]
  obtain ⟨w, -, -, hw⟩ := search_sound hF hc (cmpCode_trans h E) searchPlan [] (by simp) hval
    search_eq_true
  refine ⟨w, fun X hX Y hY => ?_⟩
  have key : natSign (codeWeight w X) (codeWeight w Y) = cmpCode r E X Y := by
    rw [codeWeight_cancel, hc]
    rcases searchPlan_covers X hX Y hY with hp | hp | ⟨hp1, hp2⟩
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hp
      have := hw e he
      rwa [hee] at this
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hp
      have := hw e he
      rw [hee] at this
      dsimp only at this
      rw [hF, ← this]
      unfold natSign
      split_ifs <;> omega
    · rw [hp1, hp2]
      unfold cmpCode natSign
      simp [h.refl]
  unfold natSign cmpCode at key
  by_cases hr : r (codeEvent E X) (codeEvent E Y)
  · refine ⟨fun _ => ?_, fun _ => hr⟩
    simp only [hr, ite_true] at key
    split_ifs at key <;> omega
  · refine ⟨fun h0 => absurd h0 hr, fun h0 => ?_⟩
    simp only [hr, ite_false] at key
    split_ifs at key
    omega

/-- A set with at most four elements is cut into four events with at most one state each, in
decreasing order of likelihood. -/
theorem exists_sorted_cells (h : IsQualitativeProb Set.univ r) (hS : Nat.card S ≤ 4) [Finite S] :
    ∃ E : Fin 4 → Set S, IsEventPartition E ∧ (∀ i, (E i).Subsingleton) ∧
      r (E 0) (E 1) ∧ r (E 1) (E 2) ∧ r (E 2) (E 3) := by
  classical
  let g : S → Fin 4 := fun s => Fin.castLE hS (Finite.equivFin S s)
  have hg : Function.Injective g := fun s t hst =>
    (Finite.equivFin S).injective (Fin.castLE_injective hS hst)
  let F : Fin 4 → Set S := fun i => g ⁻¹' {i}
  let u : Fin 4 → ℕ := fun i => (Finset.univ.filter fun j => r (F i) (F j)).card
  have hu : ∀ i j, u j ≤ u i → r (F i) (F j) := by
    intro i j hle
    by_contra hn
    refine absurd hle (not_le.2 (Finset.card_lt_card ⟨fun k hk => ?_, fun hs => ?_⟩))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact h.tr (h.of_not hn) hk
    · have := hs (Finset.mem_filter.2 ⟨Finset.mem_univ j, h.refl _⟩)
      exact hn (Finset.mem_filter.1 this).2
  let σ : Equiv.Perm (Fin 4) := Tuple.sort fun i => OrderDual.toDual (u i)
  have hσ : ∀ i j, i ≤ j → r (F (σ i)) (F (σ j)) := fun i j hij =>
    hu _ _ (Tuple.monotone_sort (fun i => OrderDual.toDual (u i)) hij)
  refine ⟨fun i => F (σ i), ⟨fun i j hij => ?_, ?_⟩, fun i s hs t ht => hg (hs.trans ht.symm),
    hσ 0 1 (by decide), hσ 1 2 (by decide), hσ 2 3 (by decide)⟩
  · exact Set.disjoint_left.2 fun s hs ht => hij (σ.injective (hs.symm.trans ht))
  · exact Set.eq_univ_of_forall fun s => Set.mem_iUnion.2 ⟨σ.symm (g s), by simp [F]⟩

/-- **At most four states** (Gilboa, p. 159): if `S` has at most four elements, then every
qualitative probability on all its subsets is represented by a probability. -/
theorem claim_11_7_at_most_four_states [Finite S] (hS : Nat.card S ≤ 4)
    (h : IsQualitativeProb Set.univ r) :
    ∃ μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ := by
  classical
  obtain ⟨E, hE, hsub, h1, h2, h3⟩ := exists_sorted_cells h hS
  obtain ⟨w, hw⟩ := exists_weights h hE h1 h2 h3
  let v : Fin 4 → ℕ := ![w.1, w.2.1, w.2.2.1, w.2.2.2]
  let m : Set S → ℕ := fun A => ∑ i, if (E i ∩ A).Nonempty then v i else 0
  -- every event is a union of the four cells
  have hcode : ∀ A : Set S, ∃ X < 16, codeEvent E X = A ∧ codeWeight w X = m A := by
    intro A
    let b : Fin 4 → Bool := fun i => decide (E i ∩ A).Nonempty
    have hX : ∀ b : Fin 4 → Bool, ∃ X < 16, ∀ i : Fin 4, X.testBit i = b i := by decide +kernel
    obtain ⟨X, hX16, hXb⟩ := hX b
    refine ⟨X, hX16, ?_, ?_⟩
    · ext s
      simp only [codeEvent, Set.mem_ofPred_eq, hXb, b, decide_eq_true_eq]
      constructor
      · rintro ⟨i, ⟨t, ht, htA⟩, hs⟩
        rwa [hsub i hs ht]
      · intro hs
        have : s ∈ ⋃ i, E i := hE.iUnion_eq ▸ Set.mem_univ s
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
        exact ⟨i, ⟨s, hi, hs⟩, hi⟩
    · have t0 := hXb 0
      have t1 := hXb 1
      have t2 := hXb 2
      have t3 := hXb 3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at t0 t1 t2
      change X.testBit 3 = b 3 at t3
      unfold codeWeight
      rw [t0, t1, t2, t3]
      simp [m, v, b, Fin.sum_univ_four]
  have hrep : ∀ A B, r A B ↔ m B ≤ m A := by
    intro A B
    obtain ⟨X, hX, rfl, hXw⟩ := hcode A
    obtain ⟨Y, hY, rfl, hYw⟩ := hcode B
    rw [hw X hX Y hY, hXw, hYw]
  have hm0 : m ∅ = 0 := by simp [m]
  have hmpos : 0 < m Set.univ := by
    have := h.nontrivial.2
    rw [hrep, hm0] at this
    omega
  have hmr : (0 : ℝ) < m Set.univ := by exact_mod_cast hmpos
  refine ⟨fun A => m A / m Set.univ, ⟨fun A _ => by positivity, fun A _ B _ hd => ?_,
    div_self hmr.ne'⟩, fun A _ B _ => ?_⟩
  · have hadd : m (A ∪ B) = m A + m B := by
      simp only [m]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu : (E i ∩ (A ∪ B)).Nonempty ↔ (E i ∩ A).Nonempty ∨ (E i ∩ B).Nonempty := by
        rw [Set.inter_union_distrib_left, Set.union_nonempty]
      have hn : ¬ ((E i ∩ A).Nonempty ∧ (E i ∩ B).Nonempty) := by
        rintro ⟨⟨s, hs, hsA⟩, ⟨t, ht, htB⟩⟩
        exact Set.disjoint_left.1 hd hsA (hsub i ht hs ▸ htB)
      by_cases hA : (E i ∩ A).Nonempty <;> by_cases hB : (E i ∩ B).Nonempty
      · exact (hn ⟨hA, hB⟩).elim
      all_goals simp [hu, hA, hB]
    rw [hadd]
    push_cast
    rw [add_div]
  · rw [hrep, div_le_div_iff_of_pos_right hmr, Nat.cast_le]

end Gilboa.QualitativeProbability
