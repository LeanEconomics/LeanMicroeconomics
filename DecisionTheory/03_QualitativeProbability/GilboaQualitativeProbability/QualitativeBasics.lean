/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import GilboaQualitativeProbability.NonAtomicity

/-!
# Qualitative probabilities

Gilboa, Section 11.7, pp. 158-160. A qualitative probability (de Finetti) is a relation "at least as
likely as" on an algebra of events that is a weak order, satisfies Cancellation, puts every event
weakly above the empty event, and puts `S` strictly above it.

The module has the definitions, the comparison of events by a finitely additive probability (which
is always a qualitative probability), and the calculus of qualitative probabilities on all subsets
of `S`: monotonicity, adding comparisons, complements, null events. It then treats the conditions
that Savage's axiom P6 imposes on events:

* `SmallAdditions`: if `B ≻ C` then `S` has a finite partition such that adding any one of its cells
  to `C` keeps `B` strictly more likely (Savage's P6');
* `SmallChanges`: the same, and also removing any one cell from `B` (this is P6 for two outcomes);
* `IsFine` and `IsTight`, Savage's two conditions, which the draft names without defining. The
  definitions are those of Savage, *The Foundations of Statistics*, Section 3.3.

`claim_11_7_fine_and_tight`: `SmallAdditions` holds iff the relation is fine and tight.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S : Type*} {𝒜 : Set (Set S)} {μ : Set S → ℝ} {r : Set S → Set S → Prop}

/-! ### Definitions -/

/-- **Qualitative probability** (de Finetti; Gilboa, p. 158, (i)-(iv)): a weak order on the events
that satisfies Cancellation, with `A ≿ ∅` for every event and `S ≻ ∅`. -/
structure IsQualitativeProb (𝒜 : Set (Set S)) (r : Set S → Set S → Prop) : Prop where
  complete : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B ∨ r B A
  trans : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ C ∈ 𝒜, r A B → r B C → r A C
  cancel : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ C ∈ 𝒜, (A ∪ B) ∩ C = ∅ → (r A B ↔ r (A ∪ C) (B ∪ C))
  nonneg : ∀ A ∈ 𝒜, r A ∅
  nontrivial : StrictPart r Set.univ ∅

/-- The probability `μ` represents the relation, condition (20) (Gilboa, p. 158). -/
def RepresentsEvents (𝒜 : Set (Set S)) (r : Set S → Set S → Prop) (μ : Set S → ℝ) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B ↔ μ B ≤ μ A

/-- The probability `μ` almost agrees with the relation, condition (21) (Gilboa, p. 160). -/
def AlmostAgrees (𝒜 : Set (Set S)) (r : Set S → Set S → Prop) (μ : Set S → ℝ) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B → μ B ≤ μ A

/-- The comparison of events by a set function. -/
def rankBy (μ : Set S → ℝ) (A B : Set S) : Prop := μ B ≤ μ A

/-- Savage's P6': if `B ≻ C`, then `S` has a finite partition such that `B ≻ C ∪ P i` for every
cell `P i`. -/
def SmallAdditions (r : Set S → Set S → Prop) : Prop :=
  ∀ B C, StrictPart r B C → ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, StrictPart r B (C ∪ P i)

/-- Axiom P6 for events: if `B ≻ C`, then `S` has a finite partition such that, for every cell
`P i`, both `B ≻ C ∪ P i` and `B \ P i ≻ C`. -/
def SmallChanges (r : Set S → Set S → Prop) : Prop :=
  ∀ B C, StrictPart r B C → ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, StrictPart r B (C ∪ P i) ∧ StrictPart r (B \ P i) C

/-- Savage's fineness (named in Gilboa, p. 160): for every event `B ≻ ∅` there is a finite partition
of `S` into events less likely than `B`. -/
def IsFine (r : Set S → Set S → Prop) : Prop :=
  ∀ B, StrictPart r B ∅ → ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, StrictPart r B (P i)

/-- Savage's almost equivalence: each of the two events, enlarged by any disjoint event that is
not null, is at least as likely as the other. -/
def AlmostEquivalent (r : Set S → Set S → Prop) (B C : Set S) : Prop :=
  (∀ G, StrictPart r G ∅ → Disjoint B G → r (B ∪ G) C) ∧
    ∀ G, StrictPart r G ∅ → Disjoint C G → r (C ∪ G) B

/-- Savage's tightness (named in Gilboa, p. 160): almost equivalent events are equivalent. -/
def IsTight (r : Set S → Set S → Prop) : Prop :=
  ∀ B C, AlmostEquivalent r B C → IndiffPart r B C

/-! ### Comparison by a probability -/

/-- **Every finitely additive probability gives a qualitative probability**, on every algebra of
events (Gilboa, p. 158). -/
theorem claim_11_7_probability_gives_qualitative (ha : IsSetAlgebra 𝒜) (h : IsFiniteProb 𝒜 μ) :
    IsQualitativeProb 𝒜 (rankBy μ) := by
  refine ⟨fun A _ B _ => le_total _ _, fun A _ B _ C _ h1 h2 => le_trans h2 h1,
    fun A hA B hB C hC hd => ?_, fun A hA => ?_, ?_, ?_⟩
  · have h1 : Disjoint A C := Set.disjoint_left.2 fun x hx hy =>
      Set.eq_empty_iff_forall_notMem.1 hd x ⟨Or.inl hx, hy⟩
    have h2 : Disjoint B C := Set.disjoint_left.2 fun x hx hy =>
      Set.eq_empty_iff_forall_notMem.1 hd x ⟨Or.inr hx, hy⟩
    unfold rankBy
    rw [h.add A hA C hC h1, h.add B hB C hC h2, add_le_add_iff_right]
  · unfold rankBy
    rw [h.empty ha]
    exact h.nonneg A hA
  · unfold rankBy
    rw [h.empty ha, h.univ_eq]
    exact zero_le_one
  · unfold rankBy
    rw [h.empty ha, h.univ_eq]
    exact not_le.2 zero_lt_one

/-- A relation represented by a finitely additive probability is a qualitative probability: the four
conditions are necessary. -/
theorem claim_11_7_conditions_necessary (ha : IsSetAlgebra 𝒜) (h : IsFiniteProb 𝒜 μ)
    (hr : RepresentsEvents 𝒜 r μ) : IsQualitativeProb 𝒜 r := by
  have q := claim_11_7_probability_gives_qualitative ha h
  have e : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B ↔ rankBy μ A B := hr
  refine ⟨fun A hA B hB => ?_, fun A hA B hB C hC => ?_, fun A hA B hB C hC hd => ?_,
    fun A hA => ?_, ?_⟩
  · rw [e A hA B hB, e B hB A hA]
    exact q.complete A hA B hB
  · rw [e A hA B hB, e B hB C hC, e A hA C hC]
    exact q.trans A hA B hB C hC
  · rw [e A hA B hB, e _ (ha.union_mem hA hC) _ (ha.union_mem hB hC)]
    exact q.cancel A hA B hB C hC hd
  · rw [e A hA _ ha.empty_mem]
    exact q.nonneg A hA
  · unfold StrictPart
    rw [e _ ha.univ_mem _ ha.empty_mem, e _ ha.empty_mem _ ha.univ_mem]
    exact q.nontrivial

/-- For a complete relation, representation means weak and strict preservation: (21) and its
converse for `≻` (Gilboa, p. 160). -/
theorem representsEvents_iff (hc : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B ∨ r B A) :
    RepresentsEvents 𝒜 r μ ↔
      AlmostAgrees 𝒜 r μ ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, StrictPart r A B → μ B < μ A := by
  constructor
  · intro h
    refine ⟨fun A hA B hB => (h A hA B hB).1, fun A hA B hB hs => ?_⟩
    exact not_le.1 fun hle => hs.2 ((h B hB A hA).2 hle)
  · rintro ⟨h1, h2⟩ A hA B hB
    refine ⟨h1 A hA B hB, fun hle => ?_⟩
    by_contra hn
    exact absurd (h2 B hB A hA ⟨(hc A hA B hB).resolve_left hn, hn⟩) (not_lt.2 hle)

/-! ### Calculus on all subsets -/

namespace IsQualitativeProb

theorem tot (h : IsQualitativeProb Set.univ r) (A B : Set S) : r A B ∨ r B A :=
  h.complete A (Set.mem_univ _) B (Set.mem_univ _)

theorem tr (h : IsQualitativeProb Set.univ r) {A B C : Set S} (h1 : r A B) (h2 : r B C) : r A C :=
  h.trans A (Set.mem_univ _) B (Set.mem_univ _) C (Set.mem_univ _) h1 h2

theorem refl (h : IsQualitativeProb Set.univ r) (A : Set S) : r A A := (h.tot A A).elim id id

theorem of_not (h : IsQualitativeProb Set.univ r) {A B : Set S} (hn : ¬ r A B) : r B A :=
  (h.tot A B).resolve_left hn

/-- On all subsets, a qualitative probability is a weak order in the sense of the Foundations
project. -/
theorem isPreference (h : IsQualitativeProb Set.univ r) : IsPreference r :=
  ⟨h.tot, fun _ _ _ => h.tr⟩

theorem strict_iff (h : IsQualitativeProb Set.univ r) {A B : Set S} :
    StrictPart r A B ↔ ¬ r B A := ⟨fun hs => hs.2, fun hn => ⟨h.of_not hn, hn⟩⟩

theorem can (h : IsQualitativeProb Set.univ r) {A B C : Set S} (h1 : Disjoint A C)
    (h2 : Disjoint B C) : r A B ↔ r (A ∪ C) (B ∪ C) :=
  h.cancel A (Set.mem_univ _) B (Set.mem_univ _) C (Set.mem_univ _)
    (Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_union_left.2 ⟨h1, h2⟩))

/-- A larger event is at least as likely. -/
theorem mono (h : IsQualitativeProb Set.univ r) {A B : Set S} (hs : A ⊆ B) : r B A := by
  have h1 := (h.can (A := B \ A) (B := ∅) (C := A) Set.disjoint_sdiff_left
    (Set.empty_disjoint _)).1 (h.nonneg _ (Set.mem_univ _))
  rwa [Set.sdiff_union_of_subset hs, Set.empty_union] at h1

/-- Adding a strict and a weak comparison: `A ≻ B`, `C ≿ D` and `A ∩ C = ∅` give
`A ∪ C ≻ B ∪ D`. -/
theorem strict_add (h : IsQualitativeProb Set.univ r) {A B C D : Set S} (h1 : ¬ r B A)
    (h2 : r C D) (hd : Disjoint A C) : ¬ r (B ∪ D) (A ∪ C) := by
  intro h3
  apply h1
  have hD : r C (D \ B) := h.tr h2 (h.mono Set.sdiff_subset)
  rw [h.can (C := C \ B) Set.disjoint_sdiff_right (hd.mono_right Set.sdiff_subset),
    Set.union_sdiff_self]
  have e1 : B ∪ C = C ∪ B \ C := by rw [Set.union_sdiff_self, Set.union_comm]
  rw [e1]
  refine h.tr ((h.can (C := B \ C) Set.disjoint_sdiff_right (B := D \ B)
    (Set.disjoint_left.2 fun x hx hy => hx.2 hy.1)).1 hD) ?_
  rw [h.can (C := B ∩ C)]
  · convert h3 using 1 <;> ext x <;> simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] <;>
      tauto
  · exact Set.disjoint_left.2 fun x hx hy => hx.elim (fun hx => hx.2 hy.1) fun hx => hx.2 hy.2
  · exact Set.disjoint_left.2 fun x hx hy => hx.elim (fun hx => Set.disjoint_left.1 hd hx hy.2)
      fun hx => hx.2 hy.1

/-- Adding weak comparisons: `A ≿ B`, `C ≿ D` and `A ∩ C = ∅` give `A ∪ C ≿ B ∪ D`. -/
theorem add (h : IsQualitativeProb Set.univ r) {A B C D : Set S} (h1 : r A B)
    (h2 : r C D) (hd : Disjoint A C) : r (A ∪ C) (B ∪ D) := by
  have hD : r C (D \ B) := h.tr h2 (h.mono Set.sdiff_subset)
  have e0 : B ∪ D = D \ B ∪ B \ C ∪ B ∩ C := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have e1 : A ∪ C = A ∪ C \ B ∪ B ∩ C ∪ A := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have e2 : A ∪ C \ B ∪ B ∩ C ∪ A = A ∪ C \ B ∪ B ∩ C := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [e0, e1, e2]
  rw [← h.can (C := B ∩ C)]
  · refine h.tr ((h.can (C := C \ B) (hd.mono_right Set.sdiff_subset)
      Set.disjoint_sdiff_right).1 h1) ?_
    rw [Set.union_sdiff_self]
    have e3 : B ∪ C = C ∪ B \ C := by rw [Set.union_sdiff_self, Set.union_comm]
    rw [e3]
    exact (h.can (C := B \ C) Set.disjoint_sdiff_right (B := D \ B)
      (Set.disjoint_left.2 fun x hx hy => hx.2 hy.1)).1 hD
  · exact Set.disjoint_left.2 fun x hx hy => hx.elim (fun hx => Set.disjoint_left.1 hd hx hy.2)
      fun hx => hx.2 hy.1
  · exact Set.disjoint_left.2 fun x hx hy => hx.elim (fun hx => hx.2 hy.1) fun hx => hx.2 hy.2

/-- Subtracting comparisons: if `A' ⊆ A`, `B' ⊆ B`, `A ≿ B` and `B' ≿ A'` then
`A \ A' ≿ B \ B'`. -/
theorem sub (h : IsQualitativeProb Set.univ r) {A B A' B' : Set S} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h1 : r A B) (h2 : r B' A') : r (A \ A') (B \ B') := by
  by_contra hn
  have := h.strict_add hn h2 Set.disjoint_sdiff_left
  rw [Set.sdiff_union_of_subset hA, Set.sdiff_union_of_subset hB] at this
  exact this h1

/-- Complements reverse the comparison. -/
theorem compl_iff (h : IsQualitativeProb Set.univ r) {A B : Set S} : r A B ↔ r Bᶜ Aᶜ := by
  have key : ∀ A B : Set S, r A B → r Bᶜ Aᶜ := fun A B h1 => by
    rw [Set.compl_eq_univ_sdiff, Set.compl_eq_univ_sdiff]
    exact h.sub (Set.subset_univ _) (Set.subset_univ _) (h.refl _) h1
  exact ⟨key A B, fun h1 => by simpa using key _ _ h1⟩

/-- Two events that are no more likely than `∅` have a union that is no more likely than `∅`. -/
theorem null_union (h : IsQualitativeProb Set.univ r) {A B : Set S} (h1 : r ∅ A) (h2 : r ∅ B) :
    r ∅ (A ∪ B) := by
  simpa using h.add h1 h2 (Set.empty_disjoint _)

/-- A finite union of null events is null (cf. Gilboa, p. 149). -/
theorem null_iUnion (h : IsQualitativeProb Set.univ r) {n : ℕ} (P : Fin n → Set S)
    (hP : ∀ i, r ∅ (P i)) : r ∅ (⋃ i, P i) := by
  induction n with
  | zero => simpa using h.refl ∅
  | succ n ih =>
    have : ⋃ i, P i = P 0 ∪ ⋃ i : Fin n, P i.succ := by
      ext x
      simp [Fin.exists_fin_succ]
    rw [this]
    exact h.null_union (hP 0) (ih _ fun i => hP _)

theorem not_null_univ (h : IsQualitativeProb Set.univ r) : ¬ r ∅ Set.univ := h.nontrivial.2

/-! ### Savage's fineness and tightness -/

/-- Under P6' a strict comparison `B ≻ C` leaves room for a disjoint event that is not null. -/
theorem exists_gap (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {B C : Set S}
    (hBC : ¬ r C B) : ∃ H, ¬ r ∅ H ∧ Disjoint C H ∧ ¬ r (C ∪ H) B := by
  obtain ⟨n, P, hP, hlt⟩ := hs B C (h.strict_iff.2 hBC)
  by_contra! hno
  have hnull : ∀ i, r ∅ (P i \ C) := by
    intro i
    by_contra hi
    refine (hlt i).2 ?_
    have := hno (P i \ C) hi Set.disjoint_sdiff_right
    rwa [Set.union_sdiff_self] at this
  have h1 := h.null_iUnion _ hnull
  have h2 : (⋃ i, P i \ C) = Cᶜ := by
    rw [← Set.iUnion_sdiff, hP.iUnion_eq, Set.compl_eq_univ_sdiff]
  rw [h2] at h1
  apply hBC
  have h3 := h.add (h.refl C) h1 (Set.disjoint_empty C)
  rw [Set.union_empty, Set.union_compl_self] at h3
  exact h.tr h3 (h.mono (Set.subset_univ B))

/-- P6' gives fineness. -/
theorem fine_of_smallAdditions (hs : SmallAdditions r) : IsFine r := by
  intro B hB
  obtain ⟨n, P, hP, hlt⟩ := hs B ∅ hB
  exact ⟨n, P, hP, fun i => by simpa using hlt i⟩

/-- P6' gives tightness. -/
theorem tight_of_smallAdditions (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) :
    IsTight r := by
  have key : ∀ B C : Set S, (∀ G, StrictPart r G ∅ → Disjoint C G → r (C ∪ G) B) → r C B := by
    intro B C hG
    by_contra hn
    obtain ⟨H, hH, hd, hlt⟩ := h.exists_gap hs hn
    exact hlt (hG H (h.strict_iff.2 hH) hd)
  exact fun B C hBC => ⟨key C B hBC.1, key B C hBC.2⟩

/-- Fineness and tightness together give P6'. -/
theorem smallAdditions_of_fine_tight (h : IsQualitativeProb Set.univ r) (hf : IsFine r)
    (ht : IsTight r) : SmallAdditions r := by
  intro B C hBC
  have h1 : ¬ AlmostEquivalent r B C := fun ha => hBC.2 (ht B C ha).2
  have h2 : ∃ H, StrictPart r H ∅ ∧ Disjoint C H ∧ ¬ r (C ∪ H) B := by
    by_contra! hno
    exact h1 ⟨fun G _ _ => h.tr (h.mono Set.subset_union_left) hBC.1, hno⟩
  obtain ⟨H, hH, hd, hlt⟩ := h2
  obtain ⟨n, P, hP, hs⟩ := hf H hH
  refine ⟨n, P, hP, fun i => h.strict_iff.2 fun hle => hlt ?_⟩
  exact h.tr (h.add (h.refl C) (hs i).1 hd) hle

/-- **P6 is fineness plus tightness** (Gilboa, p. 160): a qualitative probability on all subsets
satisfies the event form P6' of Savage's axiom iff it is fine and tight. The book states that P6
implies the two conditions. -/
theorem claim_11_7_fine_and_tight (h : IsQualitativeProb Set.univ r) :
    SmallAdditions r ↔ IsFine r ∧ IsTight r :=
  ⟨fun hs => ⟨fine_of_smallAdditions hs, h.tight_of_smallAdditions hs⟩,
    fun hft => h.smallAdditions_of_fine_tight hft.1 hft.2⟩

end IsQualitativeProb

end Gilboa.QualitativeProbability
