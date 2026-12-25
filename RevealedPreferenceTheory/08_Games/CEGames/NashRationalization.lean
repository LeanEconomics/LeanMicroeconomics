/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.JointChoice

/-!
# Nash rationalizable joint choice functions

Chambers and Echenique, *Revealed Preference Theory*, §10.1.1-10.1.2 (pp. 144-147).

* Theorem 10.5 (Galambos): on a line-closed domain, strong Nash rationalizability by preferences is
  equivalent to N-congruence. The proof uses the strict revealed relation of lines only; with the
  relation printed on p. 146 the order pair need not be acyclic (see `NashExamples`).
* Theorem 10.1 (Sprumont): with choice from all game forms, it is equivalent to persistence under
  expansion and under contraction. It is derived here from Theorem 10.5. Only the number of players
  has to be finite.
* Theorem 10.2: weak Nash rationalizability by strict preferences.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice Relation

variable {ι : Type*} {A : ι → Type*}

/-- `s ≽ᶜ_i t` (p. 146): `s` and `t` differ only for player `i`, and `s` is chosen from some
observed game form that contains `t`. -/
def NashRevealed (c : ChoiceFunction (∀ i, A i)) (i : ι) (s t : ∀ i, A i) : Prop :=
  Deviates i s t ∧ c.Revealed s t

/-- `s ≻ᶜ_i t` as printed on p. 146: `s` and `t` differ only for player `i`, and `s` is chosen
and `t` rejected from some observed game form. -/
def NashStrictlyRevealed (c : ChoiceFunction (∀ i, A i)) (i : ι) (s t : ∀ i, A i) : Prop :=
  Deviates i s t ∧ c.StrictlyRevealed s t

/-- The strict revealed relation restricted to lines of player `i`: this is what the proof of
Theorem 10.5 needs. -/
def LineStrictlyRevealed (c : ChoiceFunction (∀ i, A i)) (i : ι) (s t : ∀ i, A i) : Prop :=
  ∃ B ∈ c.budgets, (∀ u ∈ B, Deviates i s u) ∧ s ∈ B ∧ t ∈ B ∧ s ∈ c.choice B ∧ t ∉ c.choice B

/-- The domain is **line-closed** (p. 146). -/
def LineClosed (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, ∀ s ∈ B, ∀ i, lineThrough i s B ∈ c.budgets

/-- **N-congruence** (p. 146). -/
def NCongruent (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, ∀ s ∈ B,
    (∀ i, ∀ t ∈ B, Deviates i s t → TransGen (NashRevealed c i) s t) → s ∈ c.choice B

variable {c : ChoiceFunction (∀ i, A i)} {R : ι → (∀ i, A i) → (∀ i, A i) → Prop}

/-- The set of all game forms is line-closed (p. 146). -/
theorem ObservesAllForms.lineClosed (h : ObservesAllForms c) : LineClosed c :=
  fun _ _ _ hs _ => (h _).2 (isGameForm_lineThrough hs)

/-- `(≽ᶜ_i)ᵀ ⊆ ≽_i` for every strongly Nash rationalizing family of preferences (p. 146). -/
theorem StronglyNash.of_transGen (h : StronglyNash R c) (hR : ∀ i, IsPreference (R i)) {i : ι}
    {s t : ∀ i, A i} (hst : TransGen (NashRevealed c i) s t) : R i s t := by
  refine claim_1_3_transGen_eq_inter.1 hst _ (hR i).trans ?_
  rintro a b ⟨hd, B, hB, -, hb, hc⟩
  rw [h B hB] at hc
  exact hc.2 i b hb hd

/-- Under N-congruence the revealed pair of lines is acyclic (the corrected step in the proof of
Theorem 10.5). -/
theorem nCongruent_acyclic (hN : NCongruent c) (i : ι) :
    AcyclicPair (NashRevealed c i) (LineStrictlyRevealed c i) := by
  have hop : IsOrderPair (NashRevealed c i) (LineStrictlyRevealed c i) :=
    fun s t ⟨B, hB, hl, hs, ht, hc, _⟩ => ⟨hl t ht, B, hB, hs, ht, hc⟩
  rw [claim_1_3_acyclic_iff_transGen hop]
  rintro ⟨t, s, hts, B, hB, hl, hs, ht, hc, hn⟩
  refine hn (hN B hB t ht fun j u hu hd => ?_)
  by_cases hj : j = i
  · subst hj
    exact hts.tail ⟨hl u hu, B, hB, hs, hu, hc⟩
  · have hut : u = t := by
      refine Deviates.eq (i := i) ((hl t ht).symm.trans (hl u hu)) (hd i fun h => hj h.symm)
    obtain ⟨b, ⟨-, D, hD, h1, -, h3⟩, -⟩ := TransGen.head'_iff.1 hts
    rw [hut]
    exact TransGen.single ⟨Deviates.refl _ _, D, hD, h1, h1, h3⟩

/-- **Theorem 10.5** (Galambos; Chambers-Echenique, p. 146): on a line-closed domain a joint choice
function is strongly Nash rationalizable by preference relations iff it satisfies N-congruence. No
finiteness is needed. -/
theorem theorem_10_5 (hl : LineClosed c) :
    (∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ StronglyNash R c) ↔
      NCongruent c := by
  constructor
  · rintro ⟨R, hR, h⟩ B hB s hs hT
    rw [h B hB]
    exact ⟨hs, fun i t ht hd => h.of_transGen hR (hT i t ht hd)⟩
  · intro hN
    have hex : ∀ i, ∃ V, IsPreference V ∧ OrderPairExtends V (StrictPart V) (NashRevealed c i)
        (LineStrictlyRevealed c i) := fun i =>
      (theorem_1_5 fun s t ⟨B, hB, hl, hs, ht, hc, _⟩ => ⟨hl t ht, B, hB, hs, ht, hc⟩).2
        (nCongruent_acyclic hN i)
    choose R hR hE using hex
    refine ⟨R, hR, fun B hB => Set.Subset.antisymm (fun s hs => ?_) ?_⟩
    · exact ⟨c.choice_subset B hB hs, fun i t ht hd =>
        (hE i).1 _ _ ⟨hd, B, hB, c.choice_subset B hB hs, ht, hs⟩⟩
    · rintro s ⟨hs, hnash⟩
      refine hN B hB s hs fun i t ht hd => TransGen.single ⟨hd, lineThrough i s B, hl B hB s hs i,
        ⟨hs, Deviates.refl _ _⟩, ⟨ht, hd⟩, ?_⟩
      by_contra hn
      obtain ⟨u, hu⟩ := c.choice_nonempty _ (hl B hB s hs i)
      have hu' := c.choice_subset _ (hl B hB s hs i) hu
      exact ((hE i).2 u s ⟨_, hl B hB s hs i, fun v hv => hu'.2.symm.trans hv.2, hu',
        ⟨hs, Deviates.refl _ _⟩, hu, hn⟩).2 (hnash i u hu'.1 hu'.2)

/-! ### Theorem 10.1 -/

/-- Persistence under expansion is necessary (p. 144). -/
theorem claim_10_1_expansion_necessary (hc : ObservesAllForms c) (h : StronglyNash R c) :
    PersistentExpansion c := by
  rintro S S' hS hS' s ⟨h1, h2⟩
  rw [h _ ((hc _).2 (isGameForm_pi hS))] at h1
  rw [h _ ((hc _).2 (isGameForm_pi hS'))] at h2
  rw [h _ ((hc _).2 (isGameForm_pi fun i => (hS i).inl))]
  have m1 := Set.mem_univ_pi.1 h1.1
  have m2 := Set.mem_univ_pi.1 h2.1
  refine ⟨Set.mem_univ_pi.2 fun i => Or.inl (m1 i), fun i t ht hd => ?_⟩
  rcases Set.mem_univ_pi.1 ht i with hi | hi
  · refine h1.2 i t (Set.mem_univ_pi.2 fun j => ?_) hd
    by_cases hj : j = i
    · subst hj
      exact hi
    · rw [hd j hj]
      exact m1 j
  · refine h2.2 i t (Set.mem_univ_pi.2 fun j => ?_) hd
    by_cases hj : j = i
    · subst hj
      exact hi
    · rw [hd j hj]
      exact m2 j

/-- Persistence under contraction is necessary, on every domain. The first part needs no property
of the relations. -/
theorem claim_10_1_contraction_necessary (hR : ∀ i, IsPreference (R i)) (h : StronglyNash R c) :
    PersistentContraction c := by
  constructor
  · rintro B hB B' hB' hsub s ⟨hs, hsB⟩
    rw [h B' hB'] at hs
    rw [h B hB]
    exact ⟨hsB, fun i t ht hd => hs.2 i t (hsub ht) hd⟩
  · rintro B hB B' hB' ⟨i, hi⟩ hsub ⟨t, ht, htB⟩ s hs
    rw [h B' hB'] at ht ⊢
    rw [h B hB] at hs
    refine ⟨hsub hs.1, fun j u hu hd => ?_⟩
    by_cases hj : j = i
    · subst hj
      exact (hR j).trans _ _ _ (hs.2 j t htB (hi s (hsub hs.1) t ht.1))
        (ht.2 j u hu (hi t ht.1 u hu))
    · have : u = s := (hi s (hsub hs.1) u hu).eq (hd i fun h => hj h.symm)
      rw [this]
      exact (hR j).refl s

/-- A profile that is chosen against every unilateral deviation in pairs is chosen. This is the
inductive use of persistence under expansion on p. 145. -/
theorem mem_choice_of_pairs [Finite ι] (hc : ObservesAllForms c) (hE : PersistentExpansion c)
    (hC : PersistentContraction c) {B : Set (∀ i, A i)} (hB : IsGameForm B) {s : ∀ i, A i}
    (hs : s ∈ B) (h : ∀ i, ∀ t ∈ B, Deviates i s t → s ∈ c.choice {s, t}) : s ∈ c.choice B := by
  classical
  obtain ⟨S, hS, rfl⟩ := hB
  have hs' := Set.mem_univ_pi.1 hs
  have hline : ∀ i, s ∈ c.choice (lineThrough i s (Set.univ.pi S)) := by
    intro i
    have hL := (hc _).2 (isGameForm_lineThrough (i := i) hs)
    obtain ⟨t, ht⟩ := c.choice_nonempty _ hL
    have htL := c.choice_subset _ hL ht
    refine hC.2 {s, t} ((hc _).2 (isGameForm_pair htL.2)) _ hL
      (isLine_of_deviates fun _ hu => hu.2) ?_ ⟨t, ht, by simp⟩ (h i t htL.1 htL.2)
    rintro u (rfl | rfl)
    exacts [⟨hs, Deviates.refl _ _⟩, htL]
  have hne : ∀ (J : Finset ι) j, (if j ∈ J then S j else {s j} : Set (A j)).Nonempty := by
    intro J j
    split_ifs
    exacts [hS j, ⟨s j, rfl⟩]
  have hJ : ∀ J : Finset ι, s ∈ c.choice (Set.univ.pi fun j => if j ∈ J then S j else {s j}) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have hf := (hc _).2 (isGameForm_pi (hne ∅))
      obtain ⟨t, ht⟩ := c.choice_nonempty _ hf
      have : t = s := by
        funext j
        simpa using Set.mem_univ_pi.1 (c.choice_subset _ hf ht) j
      rwa [this] at ht
    | insert i J _ ih =>
      have hi := hline i
      rw [lineThrough_eq_pi hs'] at hi
      have hne' : ∀ j, (if j = i then S j else {s j} : Set (A j)).Nonempty := by
        intro j
        split_ifs
        exacts [hS j, ⟨s j, rfl⟩]
      have hset : (fun j => if j ∈ insert i J then S j else {s j}) = fun j =>
          (if j ∈ J then S j else {s j} : Set (A j)) ∪ if j = i then S j else {s j} := by
        funext j
        have gen : ∀ (p q : Prop) [Decidable p] [Decidable q],
            (if q ∨ p then S j else {s j} : Set (A j)) =
              (if p then S j else {s j}) ∪ if q then S j else {s j} := by
          intro p q _ _
          by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, hs' j]
        simpa only [Finset.mem_insert] using gen (j ∈ J) (j = i)
      rw [hset]
      exact hE _ _ (hne J) hne' ⟨ih, hi⟩
  cases nonempty_fintype ι
  simpa using hJ Finset.univ

/-- The revealed preference of p. 145, `s ∈ c({s_i, s_i'} × ∏ {s_j})`, is transitive. -/
theorem claim_10_1_pair_transitive (hc : ObservesAllForms c) (hC : PersistentContraction c) {i : ι}
    {s t u : ∀ i, A i} (hst : Deviates i s t) (h1 : s ∈ c.choice {s, t}) (htu : Deviates i t u)
    (h2 : t ∈ c.choice {t, u}) : s ∈ c.choice {s, u} := by
  have hd : ∀ v ∈ ({s, t, u} : Set (∀ i, A i)), Deviates i s v := by
    rintro v (rfl | rfl | rfl)
    exacts [Deviates.refl _ _, hst, hst.trans htu]
  have hT := (hc _).2 (isGameForm_of_deviates ⟨s, by simp⟩ hd)
  have hl := isLine_of_deviates hd
  have key : ∀ {a b}, Deviates i a b → a ∈ c.choice {a, b} →
      ({a, b} : Set (∀ i, A i)) ⊆ {s, t, u} → b ∈ c.choice {s, t, u} →
      a ∈ c.choice {s, t, u} := fun hab ha hsub hb =>
    hC.2 _ ((hc _).2 (isGameForm_pair hab)) _ hT hl hsub ⟨_, hb, by simp⟩ ha
  have hs : s ∈ c.choice {s, t, u} := by
    obtain ⟨v, hv⟩ := c.choice_nonempty _ hT
    rcases c.choice_subset _ hT hv with rfl | rfl | rfl
    · exact hv
    · exact key hst h1 (by grind) hv
    · exact key hst h1 (by grind) (key htu h2 (by grind) hv)
  exact hC.1 _ ((hc _).2 (isGameForm_pair (hst.trans htu))) _ hT (by grind) ⟨hs, by simp⟩

/-- With choice from all game forms, the two persistence axioms are together equivalent to
N-congruence. -/
theorem nCongruent_of_persistent [Finite ι] (hc : ObservesAllForms c) (hE : PersistentExpansion c)
    (hC : PersistentContraction c) : NCongruent c := by
  intro B hB s hs hT
  refine mem_choice_of_pairs hc hE hC ((hc B).1 hB) hs fun i t ht hd => ?_
  have : Deviates i s t ∧ s ∈ c.choice {s, t} := by
    refine claim_1_3_transGen_eq_inter.1 (hT i t ht hd)
      (fun s t => Deviates i s t ∧ s ∈ c.choice {s, t}) (fun x y z hxy hyz =>
        ⟨hxy.1.trans hyz.1, claim_10_1_pair_transitive hc hC hxy.1 hxy.2 hyz.1 hyz.2⟩) ?_
    rintro a b ⟨hab, D, hD, ha, hb, hca⟩
    exact ⟨hab, hC.1 _ ((hc _).2 (isGameForm_pair hab)) D hD (by
      rintro v (rfl | rfl)
      exacts [ha, hb]) ⟨hca, by simp⟩⟩
  exact this.2

/-- **Theorem 10.1** (Sprumont; Chambers-Echenique, p. 145): a joint choice function observed on
all game forms is strongly Nash rationalizable by preference relations iff it satisfies persistence
under expansion and persistence under contraction. -/
theorem theorem_10_1 [Finite ι] (hc : ObservesAllForms c) :
    (∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ StronglyNash R c) ↔
      PersistentExpansion c ∧ PersistentContraction c :=
  ⟨fun ⟨_, hR, h⟩ => ⟨claim_10_1_expansion_necessary hc h, claim_10_1_contraction_necessary hR h⟩,
    fun h => (theorem_10_5 hc.lineClosed).2 (nCongruent_of_persistent hc h.1 h.2)⟩

/-! ### Theorem 10.2 -/

/-- **Theorem 10.2** (Chambers-Echenique, p. 145; the book omits the proof): a joint choice function
observed on all game forms is weakly Nash rationalizable by strict preference relations iff every
chosen profile is the only choice from each pair formed with a unilateral deviation. The pair is the
form `{s_i', s_i} × ∏_{j ≠ i} {s_j}` (`pair_eq_pi`). No finiteness is needed. -/
theorem theorem_10_2 (hc : ObservesAllForms c) :
    (∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop,
      (∀ i, IsStrictPreference (R i)) ∧ WeaklyNash R c) ↔
      ∀ B ∈ c.budgets, ∀ s ∈ c.choice B, ∀ i, ∀ t ∈ B, Deviates i s t → c.choice {t, s} = {s} := by
  constructor
  · rintro ⟨R, hR, h⟩ B hB s hs i t ht hd
    have hp := (hc _).2 (isGameForm_pair hd.symm)
    have hst := (h B hB hs).2 i t ht hd
    have hsub : c.choice {t, s} ⊆ {s} := by
      intro u hu
      rcases c.choice_subset _ hp hu with rfl | hus
      · by_contra hne
        exact (hR i).antisymm u s hne ((h _ hp hu).2 i s (by simp) hd.symm) hst
      · exact hus
    exact (Set.subset_singleton_iff_eq.1 hsub).resolve_left (c.choice_nonempty _ hp).ne_empty
  · intro h
    let P : ι → (∀ i, A i) → (∀ i, A i) → Prop := fun i s t =>
      Deviates i s t ∧ s ≠ t ∧ c.choice {t, s} = {s}
    have hac : ∀ i, AcyclicRel (P i) := by
      intro i
      unfold AcyclicRel
      rw [claim_1_3_acyclic_iff_transGen fun _ _ => id]
      rintro ⟨y, x, hyx, hxy⟩
      have hxx : TransGen (P i) x x := TransGen.head hxy hyx
      have hdev : ∀ {t}, TransGen (P i) x t → Deviates i x t := fun ht =>
        claim_1_3_transGen_eq_inter.1 ht _ (fun _ _ _ => Deviates.trans) fun _ _ hab => hab.1
      let Z : Set (∀ i, A i) := {t | TransGen (P i) x t ∧ TransGen (P i) t x}
      have hZ := (hc Z).2 (isGameForm_of_deviates ⟨x, hxx, hxx⟩ fun t ht => hdev ht.1)
      obtain ⟨k, hk⟩ := c.choice_nonempty _ hZ
      have hkZ := c.choice_subset _ hZ hk
      obtain ⟨z, hxz, hzk⟩ := TransGen.tail'_iff.1 hkZ.1
      have hzZ : z ∈ Z := by
        refine ⟨?_, TransGen.head hzk hkZ.2⟩
        rcases reflTransGen_iff_eq_or_transGen.1 hxz with rfl | h'
        exacts [hxx, h']
      have h1 := h Z hZ k hk i z hzZ hzk.1.symm
      have h2 := hzk.2.2
      rw [Set.pair_comm, h1] at h2
      exact hzk.2.1 (Set.singleton_eq_singleton_iff.1 h2).symm
    choose R hR hP using fun i => exists_strictPreference_of_acyclicRel (hac i)
    refine ⟨R, hR, fun B hB s hs => ⟨c.choice_subset B hB hs, fun i t ht hd => ?_⟩⟩
    by_cases hst : s = t
    · rw [hst]
      exact (hR i).isPreference.refl t
    · exact (hP i s t ⟨hd, hst, h B hB s hs i t ht hd⟩).1

end CE.Games
