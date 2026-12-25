/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.MatchingOrientation
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Theorem 10.9: which aggregate matchings are stable-rationalizable

Chambers and Echenique, *Revealed Preference Theory*, §10.4, p. 155: a matching is
stable-rationalizable iff its graph does not contain two connected distinct minimal cycles
(Echenique, Lee, Shum and Yenmez). The book omits the proof; the one here is complete.

*Necessity* is in `MatchingOrientation`. *Sufficiency*: by Hall's theorem an orientation exists
unless some set of nonzero entries has more elements than it has ends. A smallest such set is
connected and stays, after removing one entry of a minimal cycle in it, a set with at least as many
elements as ends; such a set contains a minimal cycle, which is different from the first.

With the printed definition of a minimal cycle the theorem is false
(`theorem_10_9_printed_false`, `theorem_10_9_printed_false_unoriented`).
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} {X : M → W → ℕ}

open Classical in
/-- The two ends of an entry as a finite set. -/
noncomputable def endSet (p : MatchVertex X) : Finset (M ⊕ W) := {Sum.inl p.1.1, Sum.inr p.1.2}

theorem mem_endSet {p : MatchVertex X} {v : M ⊕ W} : v ∈ endSet p ↔ IsEnd p v := by
  simp [endSet, IsEnd]

open Classical in
/-- The rows and columns met by a set of entries. -/
noncomputable def endsOf (T : Finset (MatchVertex X)) : Finset (M ⊕ W) := T.biUnion endSet

theorem mem_endsOf {T : Finset (MatchVertex X)} {v : M ⊕ W} :
    v ∈ endsOf T ↔ ∃ p ∈ T, IsEnd p v := by
  simp [endsOf, mem_endSet]

/-- **Construction of minimal cycles**: an infinite walk that alternates between rows and columns
and never stays at an entry contains a minimal cycle, if there are finitely many types. -/
theorem exists_minimalCycle_of_walk [Finite M] [Finite W] (p : ℕ → MatchVertex X)
    (v : ℕ → M ⊕ W) (h1 : ∀ t, IsEnd (p t) (v t)) (h2 : ∀ t, IsEnd (p (t + 1)) (v t))
    (h3 : ∀ t, v t ≠ v (t + 1)) (h4 : ∀ t, p t ≠ p (t + 1)) :
    ∃ (N : ℕ) (c : ZMod N → MatchVertex X), MinimalCycle (matchGraph X) c ∧
      ∀ a, ∃ t, c a = p t := by
  classical
  have hrep : ∃ L, 0 < L ∧ ∃ i, v i = v (i + L) := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨j - i, by omega, i, by rw [h]; congr 1; omega⟩
    · exact ⟨i - j, by omega, j, by rw [← h]; congr 1; omega⟩
  obtain ⟨hL0, i, hi⟩ := Nat.find_spec hrep
  have hmin := fun K (hK : K < Nat.find hrep) => Nat.find_min hrep hK
  set L := Nat.find hrep with hLdef
  clear_value L
  have hdist : ∀ s K, 0 < K → K < L → v s ≠ v (s + K) := fun s K h0 hK h =>
    hmin K hK ⟨h0, s, h⟩
  have hside : ∀ s K, (v (s + K)).isLeft = ((v s).isLeft ^^ decide (K % 2 = 1)) := by
    intro s K
    induction K with
    | zero => simp
    | succ K ih =>
      have := IsEnd.isLeft_ne (h2 (s + K)) (h1 (s + K + 1)) (h3 (s + K))
      rw [← add_assoc, this, ih]
      rcases Nat.mod_two_eq_zero_or_one K with hK | hK
      · have : (K + 1) % 2 = 1 := by omega
        simp [hK, this]
      · have : (K + 1) % 2 = 0 := by omega
        simp [hK, this]
  have heven : L % 2 = 0 := by
    have := hside i L
    rw [← hi] at this
    by_contra hodd
    have hodd' : L % 2 = 1 := by omega
    cases h : (v i).isLeft <;> simp [hodd', h] at this
  have hL2 : L ≠ 2 := by
    rintro rfl
    refine h4 (i + 1) (IsEnd.eq_of_two (h3 i) (h2 i) (h1 (i + 1)) ?_ (h2 (i + 1)))
    rw [hi]
    exact h1 (i + 2)
  have hL4 : 4 ≤ L := by omega
  have hNZ : NeZero L := ⟨by omega⟩
  let m : ZMod L → M ⊕ W := fun a => v (i + a.val)
  let c : ZMod L → MatchVertex X := fun a => p (i + a.val + 1)
  have hmsucc : ∀ a : ZMod L, m (a + 1) = v (i + a.val + 1) := by
    intro a
    rcases Nat.lt_or_ge (a.val + 1) L with h | h
    · simp only [m]
      rw [ZMod.val_add_of_lt (by rw [ZMod.val_one'' (by omega)]; exact h),
        ZMod.val_one'' (by omega), add_assoc]
    · have hv : a.val + 1 = L := le_antisymm (ZMod.val_lt a) h
      have h0 : a + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val a, ← Nat.cast_one, ← Nat.cast_add, hv, ZMod.natCast_self]
      simp only [m]
      rw [h0, ZMod.val_zero, add_zero, add_assoc, hv, hi]
  have hc1 : ∀ a, IsEnd (c a) (m a) := fun a => h2 _
  have hc2 : ∀ a, IsEnd (c a) (m (a + 1)) := fun a => by rw [hmsucc]; exact h1 _
  have hminj : Function.Injective m := by
    intro a b hab
    by_contra hne
    have hvne : a.val ≠ b.val := fun h => hne (ZMod.val_injective L h)
    rcases Nat.lt_or_gt_of_ne hvne with h | h
    · refine hdist (i + a.val) (b.val - a.val) (by omega) (by have := ZMod.val_lt b; omega) ?_
      rw [show i + a.val + (b.val - a.val) = i + b.val by omega]
      exact hab
    · refine hdist (i + b.val) (a.val - b.val) (by omega) (by have := ZMod.val_lt a; omega) ?_
      rw [show i + b.val + (a.val - b.val) = i + a.val by omega]
      exact hab.symm
  have h1' : (1 : ZMod L) ≠ 0 := by
    simpa using zmod_cast_ne_zero (N := L) (k := 1) one_pos (by omega)
  have h2' : (1 : ZMod L) + 1 ≠ 0 := by
    simpa [one_add_one_eq_two] using zmod_cast_ne_zero (N := L) (k := 2) two_pos (by omega)
  have hmne : ∀ a, m a ≠ m (a + 1) := fun a h => h1' (left_eq_add.1 (hminj h))
  have hshare : ∀ a b u, IsEnd (c a) u → IsEnd (c b) u → b = a ∨ b = a + 1 ∨ a = b + 1 := by
    intro a b u ha hb
    rcases (hc1 a).eq_or_eq (hc2 a) (hmne a) ha with rfl | rfl <;>
      rcases (hc1 b).eq_or_eq (hc2 b) (hmne b) hb with h | h
    · exact Or.inl (hminj h).symm
    · exact Or.inr (Or.inr (hminj h))
    · exact Or.inr (Or.inl (hminj h).symm)
    · exact Or.inl (add_right_cancel (hminj h)).symm
  have hcinj : Function.Injective c := by
    intro a b hab
    have ha := (hc1 b).eq_or_eq (hc2 b) (hmne b) (hab ▸ hc1 a)
    have hb := (hc1 b).eq_or_eq (hc2 b) (hmne b) (hab ▸ hc2 a)
    rcases ha with h | h
    · exact hminj h
    · rcases hb with h' | h'
      · exfalso
        have e1 := hminj h
        have e2 := hminj h'
        rw [e1, add_assoc] at e2
        exact h2' (add_eq_left.1 e2)
      · exact add_right_cancel (hminj h')
  refine ⟨L, c, minimalCycle_iff_chordless.2 ⟨hL4, hcinj, fun a b => ?_⟩, fun a => ⟨_, rfl⟩⟩
  rw [matchGraph_adj_iff]
  constructor
  · rintro ⟨hne, u, ha, hb⟩
    exact (hshare a b u ha hb).resolve_left fun h => hne (h ▸ rfl)
  · rintro (rfl | rfl)
    · exact ⟨fun h => h1' (left_eq_add.1 (hcinj h)), _, hc2 a, hc1 _⟩
    · exact ⟨fun h => h1' (left_eq_add.1 (hcinj h.symm)), _, hc1 _, hc2 b⟩

/-- A nonempty set of entries without an entry that is alone in its row or its column contains a
minimal cycle. -/
theorem exists_minimalCycle_of_noLeaf [Finite M] [Finite W] {D : Set (MatchVertex X)}
    (hne : D.Nonempty) (hD : ∀ p ∈ D, ∀ v, IsEnd p v → ∃ q ∈ D, q ≠ p ∧ IsEnd q v) :
    ∃ (N : ℕ) (c : ZMod N → MatchVertex X), MinimalCycle (matchGraph X) c ∧ ∀ a, c a ∈ D := by
  classical
  have hother : ∀ (p : MatchVertex X) (v : M ⊕ W), ∃ w, IsEnd p w ∧ v ≠ w := by
    intro p v
    by_cases h : v = Sum.inl p.1.1
    · exact ⟨Sum.inr p.1.2, Or.inr rfl, by rw [h]; exact Sum.inl_ne_inr⟩
    · exact ⟨Sum.inl p.1.1, Or.inl rfl, h⟩
  let S := {s : MatchVertex X × (M ⊕ W) // s.1 ∈ D ∧ IsEnd s.1 s.2}
  have hstep : ∀ s : S, ∃ t : S, s.1.1 ≠ t.1.1 ∧ IsEnd t.1.1 s.1.2 ∧ s.1.2 ≠ t.1.2 := by
    rintro ⟨⟨p, v⟩, hp, hv⟩
    obtain ⟨q, hq, hqp, hqv⟩ := hD p hp v hv
    obtain ⟨w, hw, hvw⟩ := hother q v
    exact ⟨⟨(q, w), hq, hw⟩, hqp.symm, hqv, hvw⟩
  choose f hf1 hf2 hf3 using hstep
  obtain ⟨p0, hp0⟩ := hne
  let s : ℕ → S := fun t => f^[t] ⟨(p0, Sum.inl p0.1.1), hp0, Or.inl rfl⟩
  have hs : ∀ t, s (t + 1) = f (s t) := fun t => Function.iterate_succ_apply' f t _
  obtain ⟨N, c, hc, hm⟩ := exists_minimalCycle_of_walk (fun t => (s t).1.1) (fun t => (s t).1.2)
    (fun t => (s t).2.2) (fun t => by rw [hs]; exact hf2 _) (fun t => by rw [hs]; exact hf3 _)
    (fun t => by rw [hs]; exact hf1 _)
  refine ⟨N, c, hc, fun a => ?_⟩
  obtain ⟨t, ht⟩ := hm a
  rw [ht]
  exact (s t).2.1

/-- A nonempty finite set of entries that has at least as many elements as ends contains a minimal
cycle. -/
theorem exists_minimalCycle_of_card [Finite M] [Finite W] (T : Finset (MatchVertex X))
    (hne : T.Nonempty) (hcard : (endsOf T).card ≤ T.card) :
    ∃ (N : ℕ) (c : ZMod N → MatchVertex X), MinimalCycle (matchGraph X) c ∧ ∀ a, c a ∈ T := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hleaf : ∀ p ∈ T, ∀ v, IsEnd p v → ∃ q ∈ T, q ≠ p ∧ IsEnd q v
    · exact exists_minimalCycle_of_noLeaf (D := {p | p ∈ T}) hne hleaf
    · push Not at hleaf
      obtain ⟨p, hp, v, hv, hq⟩ := hleaf
      have hsub : endsOf (T.erase p) ⊆ (endsOf T).erase v := by
        intro u hu
        obtain ⟨q, hqT, hqu⟩ := mem_endsOf.1 hu
        have hqT' := Finset.mem_erase.1 hqT
        refine Finset.mem_erase.2 ⟨?_, mem_endsOf.2 ⟨q, hqT'.2, hqu⟩⟩
        rintro rfl
        exact hq q hqT'.2 hqT'.1 hqu
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (mem_endsOf.2 ⟨p, hp, hv⟩)] at h1
      have h2 := Finset.card_erase_of_mem hp
      have hpos : 0 < T.card := Finset.card_pos.2 hne
      have hne' : (T.erase p).Nonempty := by
        rw [← Finset.card_pos]
        have h3 : 2 ≤ (endsOf T).card := by
          have h4 : endSet p ⊆ endsOf T := fun u hu => mem_endsOf.2 ⟨p, hp, mem_endSet.1 hu⟩
          have h5 : (endSet p).card = 2 := by
            unfold endSet
            exact Finset.card_pair Sum.inl_ne_inr
          rw [← h5]
          exact Finset.card_le_card h4
        omega
      obtain ⟨N, c, hc, hcT⟩ := ih (T.erase p).card (by omega) (T.erase p) hne' (by omega) rfl
      exact ⟨N, c, hc, fun a => Finset.mem_of_mem_erase (hcT a)⟩

/-- The two connected distinct minimal cycles of Theorem 10.9. -/
def HasTwoConnectedCycles (X : M → W → ℕ) : Prop :=
  ∃ (N N' : ℕ) (c : ZMod N → MatchVertex X) (c' : ZMod N' → MatchVertex X),
    MinimalCycle (matchGraph X) c ∧ MinimalCycle (matchGraph X) c' ∧ ¬ SameCycle c c' ∧
      CyclesConnected (matchGraph X) c c'

/-- **Theorem 10.9, sufficiency**: a set of entries with more elements than ends yields two
connected distinct minimal cycles. -/
theorem hasTwoConnectedCycles_of_card [Finite M] [Finite W] (S : Finset (MatchVertex X))
    (hS : (endsOf S).card < S.card) : HasTwoConnectedCycles X := by
  classical
  have hex : ∃ n, ∃ T : Finset (MatchVertex X), (endsOf T).card < T.card ∧ T.card = n :=
    ⟨_, S, hS, rfl⟩
  obtain ⟨T, hT, hTn⟩ := Nat.find_spec hex
  have hmin : ∀ T' : Finset (MatchVertex X), T'.card < T.card →
      T'.card ≤ (endsOf T').card := by
    intro T' h
    by_contra hcon
    exact Nat.find_min hex (hTn ▸ h) ⟨T', not_le.1 hcon, rfl⟩
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have hconn : ∀ p ∈ T, ∀ q ∈ T, (matchGraph X).Reachable p q := by
    intro p hp q hq
    by_contra hpq
    let T1 := T.filter fun r => (matchGraph X).Reachable p r
    let T2 := T.filter fun r => ¬ (matchGraph X).Reachable p r
    have hsum : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
    have h1 : 0 < T1.card :=
      Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, SimpleGraph.Reachable.refl _⟩⟩
    have h2 : 0 < T2.card := Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hq, hpq⟩⟩
    have hdisj : Disjoint (endsOf T1) (endsOf T2) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨r, hr, hru⟩ := mem_endsOf.1 hu1
      obtain ⟨s, hs, hsu⟩ := mem_endsOf.1 hu2
      have hr' := (Finset.mem_filter.1 hr).2
      have hs' := (Finset.mem_filter.1 hs).2
      by_cases hrs : r = s
      · exact hs' (hrs ▸ hr')
      · exact hs' (hr'.trans (matchGraph_adj_iff.2 ⟨hrs, u, hru, hsu⟩).reachable)
    have hun : endsOf T1 ∪ endsOf T2 ⊆ endsOf T := by
      intro u hu
      rcases Finset.mem_union.1 hu with h | h <;> obtain ⟨r, hr, hru⟩ := mem_endsOf.1 h <;>
        exact mem_endsOf.2 ⟨r, (Finset.mem_filter.1 hr).1, hru⟩
    have h3 := Finset.card_le_card hun
    rw [Finset.card_union_of_disjoint hdisj] at h3
    have h4 := hmin T1 (by omega)
    have h5 := hmin T2 (by omega)
    omega
  obtain ⟨N, c, hc, hcT⟩ := exists_minimalCycle_of_card T hTne hT.le
  have hsub : endsOf (T.erase (c 0)) ⊆ endsOf T := by
    intro u hu
    obtain ⟨r, hr, hru⟩ := mem_endsOf.1 hu
    exact mem_endsOf.2 ⟨r, Finset.mem_of_mem_erase hr, hru⟩
  have hcard := Finset.card_erase_of_mem (hcT 0)
  have hne' : (T.erase (c 0)).Nonempty :=
    ⟨c (0 + 1), Finset.mem_erase.2 ⟨(hc.2.1.2 0).ne.symm, hcT _⟩⟩
  obtain ⟨N', c', hc', hcT'⟩ := exists_minimalCycle_of_card (T.erase (c 0)) hne' (by
    have := Finset.card_le_card hsub
    omega)
  refine ⟨N, N', c, c', hc, hc', fun hsame => ?_, 0, 0, ?_⟩
  · have hr := (sameCycle_iff_range hc hc').1 hsame
    obtain ⟨b, hb⟩ : c 0 ∈ Set.range c' := hr ▸ Set.mem_range_self 0
    exact (Finset.mem_erase.1 (hcT' b)).1 hb
  · exact (reachable_iff_path _ _ _).1 (hconn _ (hcT 0) _ (Finset.mem_of_mem_erase (hcT' 0)))

/-- **Theorem 10.9** (Chambers-Echenique, p. 155; Echenique, Lee, Shum and Yenmez): an aggregate
matching is stable-rationalizable iff its graph does not contain two connected distinct minimal
cycles. "Minimal cycle" is the repaired notion `MinimalCycle`, and cycles that differ by a rotation
or a reversal are not distinct. -/
theorem theorem_10_9 [Finite M] [Finite W] (X : M → W → ℕ) :
    StableRationalizable X ↔ ¬ HasTwoConnectedCycles X := by
  classical
  rw [stableRationalizable_iff_orientation]
  constructor
  · rintro ⟨φ, hφ⟩ ⟨N, N', c, c', hc, hc', hne, hcon⟩
    exact hne ((sameCycle_iff_range hc hc').2 (hφ.range_eq hc hc' hcon))
  · intro h
    have hall := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (endSet : MatchVertex X → Finset (M ⊕ W))).1 fun S => by
        by_contra hcon
        refine h (hasTwoConnectedCycles_of_card S (not_le.1 fun hle => hcon (hle.trans ?_)))
        exact Finset.card_le_card fun u hu => by
          simpa [mem_endSet] using mem_endsOf.1 hu
    obtain ⟨φ, hinj, hφ⟩ := hall
    exact ⟨φ, hinj, fun p => mem_endSet.1 (hφ p)⟩

/-- The matching of the example on p. 155. -/
def exampleMatching : Fin 3 → Fin 3 → ℕ := ![![11, 9, 10], ![0, 22, 41], ![13, 91, 0]]

/-- A matching with more nonzero entries than types is not stable-rationalizable. -/
theorem not_stableRationalizable_of_card [Fintype M] [Fintype W] [Fintype (MatchVertex X)]
    (h : Fintype.card M + Fintype.card W < Fintype.card (MatchVertex X)) :
    ¬ StableRationalizable X := by
  intro hX
  obtain ⟨φ, hφ, -⟩ := hX.exists_orientation
  have := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_sum] at this
  omega

/-- The matching on p. 155 is not stable-rationalizable. -/
theorem claim_10_4_example_not_rationalizable : ¬ StableRationalizable exampleMatching := by
  have : Fintype.card (MatchVertex exampleMatching) = 7 := by decide
  exact not_stableRationalizable_of_card (by rw [this]; decide)

/-- **"In fact, it has more than one cycle, and they are connected"**, p. 155. -/
theorem claim_10_4_example_two_cycles : HasTwoConnectedCycles exampleMatching := by
  by_contra h
  exact claim_10_4_example_not_rationalizable ((theorem_10_9 _).2 h)

/-- The cycle through the entries 11, 9, 91 and 13 drawn on p. 155. -/
def exampleCycle : ZMod 4 → MatchVertex exampleMatching :=
  ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(2, 1), by decide⟩, ⟨(2, 0), by decide⟩]

/-- The cycle drawn on p. 155 is minimal. -/
theorem claim_10_4_example_cycle : MinimalCycle (matchGraph exampleMatching) exampleCycle := by
  rw [minimalCycle_iff_chordless]
  refine ⟨le_rfl, by decide, ?_⟩
  unfold matchGraph
  decide

/-- A matching with one type of men is stable-rationalizable. -/
theorem stableRationalizable_row : StableRationalizable (fun (_ : Fin 1) (_ : Fin 3) => 1) := by
  refine stableRationalizable_iff_orientation.2 ⟨fun p => Sum.inr p.1.2, fun p q h => ?_,
    fun p => Or.inr rfl⟩
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Sum.inr_injective h))

/-- **Theorem 10.9 is false with the printed definition of a minimal cycle**: one type of men and
three types of women, all matched, is stable-rationalizable, but `⟨a, b, a⟩` and `⟨a, c, a⟩` are
connected and distinct and satisfy the printed definition. -/
theorem theorem_10_9_printed_false :
    ¬ ∀ X : Fin 1 → Fin 3 → ℕ, StableRationalizable X ↔
      ¬ ∃ (N N' : ℕ) (c : ZMod N → MatchVertex X) (c' : ZMod N' → MatchVertex X),
        PrintedMinimalCycle (matchGraph X) c ∧ PrintedMinimalCycle (matchGraph X) c' ∧
          Set.range c ≠ Set.range c' ∧ CyclesConnected (matchGraph X) c c' := by
  intro h
  refine (h fun _ _ => 1).1 stableRationalizable_row ?_
  let x : Fin 3 → MatchVertex (fun (_ : Fin 1) (_ : Fin 3) => 1) := fun i => ⟨(0, i), one_pos⟩
  have hx : ∀ i j, x i = x j → i = j := fun i j h => congrArg (fun q => q.1.2) h
  have hadj : ∀ i j, i ≠ j → (matchGraph _).Adj (x i) (x j) := fun i j hij =>
    ⟨fun h => hij (hx i j h), Or.inl rfl⟩
  refine ⟨2, 2, _, _, claim_10_4_printed_minimal_cycle_of_adj (hadj 0 1 (by decide)),
    claim_10_4_printed_minimal_cycle_of_adj (hadj 0 2 (by decide)), fun hr => ?_,
      0, 0, fun _ => x 0, 0, fun n hn => absurd hn (Nat.not_lt_zero n), rfl, rfl⟩
  have h1 : x 1 ∈ Set.range (fun a : ZMod 2 => if a = 0 then x 0 else x 2) := by
    rw [← hr]
    exact ⟨1, rfl⟩
  obtain ⟨a, ha⟩ := h1
  simp only at ha
  split_ifs at ha
  · exact absurd (hx _ _ ha) (by decide)
  · exact absurd (hx _ _ ha) (by decide)

/-- **Theorem 10.9 is also false if a path and its reversal are not counted as distinct** in the
printed definition: then there are no minimal cycles at all, but the matching with all six entries
positive for two types of men and three types of women is not stable-rationalizable. -/
theorem theorem_10_9_printed_false_unoriented :
    ¬ ∀ X : Fin 2 → Fin 3 → ℕ, StableRationalizable X ↔
      ¬ ∃ (N N' : ℕ) (c : ZMod N → MatchVertex X) (c' : ZMod N' → MatchVertex X),
        PrintedMinimalCycleUnoriented (matchGraph X) c ∧
          PrintedMinimalCycleUnoriented (matchGraph X) c' ∧
            Set.range c ≠ Set.range c' ∧ CyclesConnected (matchGraph X) c c' := by
  intro h
  have hcard : Fintype.card (MatchVertex (fun (_ : Fin 2) (_ : Fin 3) => 1)) = 6 := by decide
  refine not_stableRationalizable_of_card (by rw [hcard]; decide) ((h fun _ _ => 1).2 ?_)
  rintro ⟨N, N', c, c', hc, -⟩
  exact claim_10_4_printed_minimal_cycle_unoriented c hc

end CE.Games
