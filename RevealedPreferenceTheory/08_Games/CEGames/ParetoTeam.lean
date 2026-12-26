/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.TwoPlayerGrid

/-!
# Pareto and team rationalization

Chambers and Echenique, *Revealed Preference Theory*, pp. 145-146.

* Theorem 10.3: for single-valued choice, Pareto rationalizability and team rationalizability are
  equivalent. As the book notes, the product structure of the budgets plays no role:
  `theorem_10_3_general` is for any family of finite budgets (and at least one agent).
* Theorem 10.4, whose proof the book omits: with two players and single-valued choice from all game
  forms, strong Nash rationalizability implies Pareto rationalizability. The proof shows
  more: a strict team preference rationalizes `c`. Strategy sets may be infinite.
  `NashExamples` shows that the theorem fails for three players and for multi-valued choice.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice

/-- `s` **Pareto dominates** `t`: all agents weakly prefer `s`, and some agent strictly. -/
def ParetoDominates {ι X : Type*} (R : ι → X → X → Prop) (s t : X) : Prop :=
  (∀ i, R i s t) ∧ ∃ i, StrictPart (R i) s t

/-- `R` **Pareto rationalizes** `c` (p. 145): the chosen elements are the undominated ones. -/
def ParetoRationalizes {ι X : Type*} (R : ι → X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {s | s ∈ B ∧ ¬ ∃ t ∈ B, ParetoDominates R t s}

/-- `c` is **team rationalizable** (p. 145): one preference relation strongly rationalizes it. -/
def TeamRationalizable {X : Type*} (c : ChoiceFunction X) : Prop :=
  ∃ R, IsPreference R ∧ c.StronglyRationalizes R

/-- `c` is **Pareto rationalizable** by preference relations of the agents `ι` (p. 145). -/
def ParetoRationalizable (ι : Type*) {X : Type*} (c : ChoiceFunction X) : Prop :=
  ∃ R : ι → X → X → Prop, (∀ i, IsPreference (R i)) ∧ ParetoRationalizes R c

variable {ι X : Type*}

/-- Team rationalizable choice is Pareto rationalizable: give every agent the preference of the
team. Choice may be multi-valued. -/
theorem claim_10_1_team_pareto [Nonempty ι] {c : ChoiceFunction X} (h : TeamRationalizable c) :
    ParetoRationalizable ι c := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨fun _ => R, fun _ => hR, fun B hB => ?_⟩
  rw [h B hB]
  ext s
  refine and_congr_right fun _ => ⟨fun hs => ?_, fun hs t ht => ?_⟩
  · rintro ⟨t, ht, -, _, hst⟩
    exact hst.2 (hs t ht)
  · by_contra hn
    have hst := hR.complete.strictPart_iff.2 hn
    exact hs ⟨t, ht, fun _ => hst.1, Classical.arbitrary ι, hst⟩

/-- The relation `≽*` in the proof of Theorem 10.3 is complete and quasitransitive, and its strict
part is Pareto dominance (p. 146). -/
theorem claim_10_1_pareto_relation {R : ι → X → X → Prop} (hR : ∀ i, IsPreference (R i)) :
    CompleteRel (fun s t => ¬ ParetoDominates R t s) ∧
      Quasitransitive (fun s t => ¬ ParetoDominates R t s) ∧
      ∀ s t, StrictPart (fun s t => ¬ ParetoDominates R t s) s t ↔ ParetoDominates R s t := by
  have has : ∀ s t, ParetoDominates R s t → ¬ ParetoDominates R t s :=
    fun s t h ⟨h', _⟩ => h.2.elim fun i hi => hi.2 (h' i)
  have hs : ∀ s t, StrictPart (fun s t => ¬ ParetoDominates R t s) s t ↔ ParetoDominates R s t :=
    fun s t => ⟨fun h => not_not.1 h.2, fun h => ⟨has s t h, not_not.2 h⟩⟩
  refine ⟨fun s t => ?_, fun s t u h1 h2 => ?_, hs⟩
  · by_cases h : ParetoDominates R t s
    exacts [Or.inr (has _ _ h), Or.inl h]
  · rw [hs] at h1 h2 ⊢
    obtain ⟨i, hi⟩ := h1.2
    exact ⟨fun j => (hR j).trans _ _ _ (h1.1 j) (h2.1 j), i, (hR i).trans.strict_weak hi (h2.1 i)⟩

/-- **Theorem 10.3**, the general form announced on p. 146: any family of finite budgets, not
necessarily game forms, and any nonempty set of agents. -/
theorem theorem_10_3_general [Nonempty ι] {c : ChoiceFunction X} (hf : ∀ B ∈ c.budgets, B.Finite)
    (hs : c.SingleValued) : ParetoRationalizable ι c ↔ TeamRationalizable c := by
  refine ⟨?_, claim_10_1_team_pareto⟩
  rintro ⟨R, hR, h⟩
  obtain ⟨h1, h2, -⟩ := claim_10_1_pareto_relation hR
  have h12 : (∃ R, (CompleteRel R ∧ Quasitransitive R) ∧ c.StronglyRationalizes R) ↔
      ∃ R, IsPreference R ∧ c.StronglyRationalizes R := (proposition_2_7 hf hs).out 1 2
  refine h12.1 ⟨_, ⟨h1, h2⟩, fun B hB => ?_⟩
  rw [h B hB]
  ext s
  simp only [not_exists, not_and, Set.mem_ofPred_eq]

variable {A : ι → Type*}

/-- **Theorem 10.3** (Sprumont; Chambers-Echenique, p. 145): a single-valued joint choice function
is Pareto rationalizable iff it is team rationalizable. -/
theorem theorem_10_3 [Finite ι] [∀ i, Finite (A i)] {c : ChoiceFunction (∀ i, A i)}
    (hs : c.SingleValued) : ParetoRationalizable ι c ↔ TeamRationalizable c := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hall : ∀ B ∈ c.budgets, ∀ s ∈ B, s ∈ c.choice B := fun B hB s _ => by
      obtain ⟨t, ht⟩ := c.choice_nonempty B hB
      rwa [Subsingleton.elim s t]
    refine ⟨fun _ => ⟨fun _ _ => True, isPreference_true _, fun B hB => ?_⟩,
      fun _ => ⟨fun _ _ _ => True, fun _ => isPreference_true _, fun B hB => ?_⟩⟩
    · exact Set.Subset.antisymm (fun s h => ⟨c.choice_subset B hB h, fun _ _ => trivial⟩)
        fun s h => hall B hB s h.1
    · exact Set.Subset.antisymm (fun s h => ⟨c.choice_subset B hB h, fun ⟨_, _, _, i, _⟩ =>
        hι.elim i⟩) fun s h => hall B hB s h.1
  · exact theorem_10_3_general (fun B _ => Set.toFinite B) hs

/-- The stronger form of Theorem 10.4: the choice function is team rationalizable. -/
theorem theorem_10_4_team (h2 : Nat.card ι = 2) {c : ChoiceFunction (∀ i, A i)}
    (hc : ObservesAllForms c) (hs : c.SingleValued)
    (hN : ∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ StronglyNash R c) :
    TeamRationalizable c := by
  classical
  obtain ⟨i₀, i₁, hne, hall⟩ := exists_two_players h2
  obtain ⟨R, hR, h⟩ := hN
  have huniq : ∀ {B}, IsGameForm B → ∀ {s t}, IsNash R B s → IsNash R B t → s = t := by
    intro B hB s t h1 h2
    obtain ⟨x, hx⟩ := hs B ((hc B).2 hB)
    rw [h B ((hc B).2 hB)] at hx
    exact (hx.subset h1).trans (hx.subset h2).symm
  -- preferences are strict along lines
  have hline : ∀ {i s t}, Deviates i s t → R i s t → R i t s → s = t := by
    intro i s t hd h1 h2
    have gen : ∀ {s t}, Deviates i s t → R i s t → IsNash R {s, t} s := by
      rintro s t hd h1
      refine ⟨by simp, fun j u hu hj => ?_⟩
      rcases hu with rfl | rfl
      · exact (hR j).refl _
      · by_cases hij : j = i
        · rwa [hij]
        · rw [hd.eq_of_ne (fun h => hij h.symm) hj]
          exact (hR j).refl _
    refine huniq (isGameForm_pair hd) (gen hd h1) ?_
    rw [Set.pair_comm]
    exact gen hd.symm h2
  have hRc := fun i => (hR i).complete
  obtain ⟨V, hV, v0, v1⟩ := twoPlayer_preference (A := A) hne hall
    (U₀ := fun s t => R i₀ t s) (U₁ := fun s t => R i₁ t s)
    ⟨fun s t => (hR _).complete t s, fun s t u h h' => (hR _).trans _ _ _ h' h⟩
    ⟨fun s t => (hR _).complete t s, fun s t u h h' => (hR _).trans _ _ _ h' h⟩
    (fun a b d e hq x1 x2 x3 x4 => by
      obtain ⟨-, nb, -, ne⟩ := hq.isNash_iff hne hall hR
      obtain rfl := huniq (hq.isGameForm hne hall)
        (nb.2 ⟨(hRc _ _ _).resolve_left x1, (hRc _ _ _).resolve_left x4⟩)
        (ne.2 ⟨(hRc _ _ _).resolve_left x2, (hRc _ _ _).resolve_left x3⟩)
      rw [hq.ea.eq_of_ne hne hq.ab.symm] at x1
      exact x1 ((hR _).refl _))
    (fun a b d e hq x1 x2 x3 x4 => by
      have hB := (hc _).2 (hq.isGameForm hne hall)
      obtain ⟨na, nb, nd, ne⟩ := hq.isNash_iff hne hall hR
      obtain ⟨x, hx⟩ := c.choice_nonempty _ hB
      have hxB := c.choice_subset _ hB hx
      rw [h _ hB] at hx
      rcases hxB with rfl | rfl | rfl | rfl
      · obtain ⟨y1, y0⟩ := na.1 hx
        obtain rfl := hline hq.ab y1 x1
        obtain rfl := hq.de.eq_of_ne hne.symm (hq.bd.symm.trans hq.ea.symm)
        exact ⟨y1, x4⟩
      · obtain ⟨y1, y0⟩ := nb.1 hx
        obtain rfl := hline hq.bd y0 x2
        obtain rfl := hq.ea.eq_of_ne hne (hq.de.symm.trans hq.ab.symm)
        exact ⟨x3, y0⟩
      · obtain ⟨y1, y0⟩ := nd.1 hx
        obtain rfl := hline hq.de y1 x3
        obtain rfl := hq.ab.eq_of_ne hne.symm (hq.ea.symm.trans hq.bd.symm)
        exact ⟨(hR _).refl _, x4⟩
      · obtain ⟨y1, y0⟩ := ne.1 hx
        obtain rfl := hline hq.ea y0 x4
        obtain rfl := hq.bd.eq_of_ne hne (hq.ab.symm.trans hq.de.symm)
        exact ⟨x3, (hR _).refl _⟩)
  refine ⟨V, hV, fun B hB => ?_⟩
  obtain ⟨s, hsB⟩ := hs B hB
  have hsN : IsNash R B s := by
    have : s ∈ c.choice B := by simp [hsB]
    rwa [h B hB] at this
  -- `s` is strictly better for the team than any other profile of `B`
  have key : ∀ t ∈ B, t ≠ s → StrictPart V s t := by
    intro t ht hts
    obtain ⟨S, hS, rfl⟩ := (hc B).1 hB
    have ms := Set.mem_univ_pi.1 hsN.1
    have mt := Set.mem_univ_pi.1 ht
    have mem : ∀ (u v : ∀ i, A i) (i), u ∈ Set.univ.pi S → v ∈ Set.univ.pi S →
        Function.update u i (v i) ∈ Set.univ.pi S := fun u v i hu hv =>
      Set.mem_univ_pi.2 fun j => by
        by_cases hj : j = i
        · subst hj
          simpa using Set.mem_univ_pi.1 hv j
        · simpa [Function.update_of_ne hj] using Set.mem_univ_pi.1 hu j
    set m := Function.update s i₁ (t i₁) with hm
    set n := Function.update s i₀ (t i₀) with hn
    have mm : m ∈ Set.univ.pi S := mem _ _ _ hsN.1 ht
    have mn : n ∈ Set.univ.pi S := mem _ _ _ hsN.1 ht
    have dsm : Deviates i₁ s m := fun j hj => Function.update_of_ne hj _ _
    have dsn : Deviates i₀ s n := fun j hj => Function.update_of_ne hj _ _
    have dmt : Deviates i₀ m t := fun j hj => by
      obtain rfl := (hall j).resolve_left hj
      simp [hm]
    have dnt : Deviates i₁ n t := fun j hj => by
      obtain rfl := (hall j).resolve_right hj
      simp [hn]
    have hsm := hsN.2 _ _ mm dsm
    have hsn := hsN.2 _ _ mn dsn
    have comb : ∀ {k : ∀ i, A i}, (V s k ∧ (k ≠ s → ¬ V k s)) → (V k t ∧ (k ≠ t → ¬ V t k)) →
        StrictPart V s t := by
      rintro k ⟨h1, h2⟩ ⟨h3, h4⟩
      by_cases hk : k = s
      · subst hk
        exact ⟨h3, h4 hts.symm⟩
      · exact hV.trans.strict_weak ⟨h1, h2 hk⟩ h3
    have e1 : ∀ {u v}, Deviates i₁ u v → R i₁ u v → V u v ∧ (v ≠ u → ¬ V v u) := fun hd hu => by
      have := v1 _ _ hd.symm hu
      exact ⟨this.1, fun hne' => this.2 fun h' => hne' (hline hd hu h').symm⟩
    have e0 : ∀ {u v}, Deviates i₀ u v → R i₀ u v → V u v ∧ (v ≠ u → ¬ V v u) := fun hd hu => by
      have := v0 _ _ hd.symm hu
      exact ⟨this.1, fun hne' => this.2 fun h' => hne' (hline hd hu h').symm⟩
    by_cases h0 : R i₀ m t
    · exact comb (e1 dsm hsm) ⟨(e0 dmt h0).1, fun hk => (e0 dmt h0).2 hk.symm⟩
    by_cases h1 : R i₁ n t
    · exact comb (e0 dsn hsn) ⟨(e1 dnt h1).1, fun hk => (e1 dnt h1).2 hk.symm⟩
    · have hq : IsSquare i₀ i₁ s m t n := ⟨dsm, dmt, dnt.symm, dsn.symm⟩
      obtain ⟨ns, -, nt, -⟩ := hq.isNash_iff hne hall hR
      exact absurd (huniq (hq.isGameForm hne hall) (nt.2 ⟨(hRc _ _ _).resolve_left h1,
        (hRc _ _ _).resolve_left h0⟩) (ns.2 ⟨hsm, hsn⟩)) hts
  rw [hsB]
  ext t
  refine ⟨?_, fun ⟨ht, hb⟩ => ?_⟩
  · rintro rfl
    refine ⟨hsN.1, fun u hu => ?_⟩
    by_cases hut : u = t
    · rw [hut]
      exact hV.refl t
    · exact (key u hu hut).1
  · by_contra hts
    exact (key t ht hts).2 (hb s hsN.1)

/-- **Theorem 10.4** (Sprumont; Chambers-Echenique, p. 146): for two players and single-valued
choice from all game forms, a strongly Nash rationalizable choice function is Pareto
rationalizable. -/
theorem theorem_10_4 (h2 : Nat.card ι = 2) {c : ChoiceFunction (∀ i, A i)}
    (hc : ObservesAllForms c) (hs : c.SingleValued)
    (hN : ∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ StronglyNash R c) :
    ParetoRationalizable ι c := by
  have : Nonempty ι := (Nat.card_pos_iff.1 (by lia)).1
  exact claim_10_1_team_pareto (theorem_10_4_team h2 hc hs hN)

end CE.Games
