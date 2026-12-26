/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.MatchingTheorem

/-!
# The orientation of the graph of a stable matching by preferences

Chambers and Echenique, *Revealed Preference Theory*, §10.4, pp. 155-156: the claims made in the
discussion of Theorem 10.9. An edge of the graph is oriented so that it points to the entry that is
preferred by the type (of men or women) shared by its two entries.

* No entry is pointed at both from its row and from its column (`claim_10_4_right_angle`).
* A minimal cycle is oriented as a flow (`claim_10_4_flow`).
* The printed principle that any path leaving a cycle points away from it is false for a path that
  starts at an arbitrary vertex of the cycle (`claim_10_4_leaving_printed_false`): the starting
  vertex has to be chosen suitably (`claim_10_4_leaving_edge`).
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} {X : M → W → ℕ}

/-- The edge between `p` and `q` points to `q`: the common row, or the common column, strictly
prefers `q`, p. 155. -/
def PointsTo (RM : M → W → W → Prop) (RW : W → M → M → Prop) (p q : MatchVertex X) : Prop :=
  (p.1.1 = q.1.1 ∧ StrictPart (RM p.1.1) q.1.2 p.1.2) ∨
    (p.1.2 = q.1.2 ∧ StrictPart (RW p.1.2) q.1.1 p.1.1)

/-- Every edge has an orientation. -/
theorem pointsTo_total {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) {p q : MatchVertex X} (h : (matchGraph X).Adj p q) :
    PointsTo RM RW p q ∨ PointsTo RM RW q p := by
  obtain ⟨⟨m, w⟩, hp⟩ := p
  obtain ⟨⟨m', w'⟩, hq⟩ := q
  obtain ⟨hne, h | h⟩ := h
  · simp only at h
    subst h
    have hw : w ≠ w' := fun h => hne (by subst h; rfl)
    by_cases h1 : RM m w w'
    · exact Or.inr (Or.inl ⟨rfl, h1, (hP.1 m).antisymm _ _ hw h1⟩)
    · exact Or.inl (Or.inl ⟨rfl, strictPart_of_not (hP.1 m) h1⟩)
  · simp only at h
    subst h
    have hm : m ≠ m' := fun h => hne (by subst h; rfl)
    by_cases h1 : RW w m m'
    · exact Or.inr (Or.inr ⟨rfl, h1, (hP.2 w).antisymm _ _ hm h1⟩)
    · exact Or.inl (Or.inr ⟨rfl, strictPart_of_not (hP.2 w) h1⟩)

/-- An edge has only one orientation. -/
theorem PointsTo.asymm {RM : M → W → W → Prop} {RW : W → M → M → Prop} {p q : MatchVertex X}
    (hne : p ≠ q) (h : PointsTo RM RW p q) : ¬ PointsTo RM RW q p := by
  obtain ⟨⟨m, w⟩, hp⟩ := p
  obtain ⟨⟨m', w'⟩, hq⟩ := q
  rcases h with ⟨h, h1⟩ | ⟨h, h1⟩ <;> rintro (⟨h', h2⟩ | ⟨h', h2⟩) <;> simp only at h h' h1 h2
  · subst h
    exact h1.2 h2.1
  · exact hne (by subst h; subst h'; rfl)
  · exact hne (by subst h; subst h'; rfl)
  · subst h
    exact h1.2 h2.1

/-- **"For any two consecutive edges which form a right angle in the graph, one must be oriented to
point away from the other"**, p. 155: in a stable matching no entry `p` is pointed at both by an
entry `q` of one of its lines and by an entry `r` of the other. -/
theorem claim_10_4_right_angle {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hs : IsStableMatching RM RW X) {p q r : MatchVertex X} {u v : M ⊕ W} (huv : u ≠ v)
    (hpu : IsEnd p u) (hqu : IsEnd q u) (hpv : IsEnd p v) (hrv : IsEnd r v) (hqp : q ≠ p)
    (hrp : r ≠ p) : ¬ (PointsTo RM RW q p ∧ PointsTo RM RW r p) := by
  have key : ∀ {q r : MatchVertex X}, IsEnd q (Sum.inl p.1.1) → IsEnd r (Sum.inr p.1.2) → q ≠ p →
      r ≠ p → PointsTo RM RW q p → PointsTo RM RW r p → False := by
    intro q r hq hr hqp hrp h1 h2
    have hq' : q.1.1 = p.1.1 := (hq.resolve_right Sum.inl_ne_inr |> Sum.inl_injective).symm
    have hr' : r.1.2 = p.1.2 := (hr.resolve_left Sum.inr_ne_inl |> Sum.inr_injective).symm
    have h1' : StrictPart (RM p.1.1) p.1.2 q.1.2 := by
      rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
      · rwa [hq'] at h
      · exact absurd (Subtype.ext (Prod.ext hq' h)) hqp
    have h2' : StrictPart (RW p.1.2) p.1.1 r.1.1 := by
      rcases h2 with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd (Subtype.ext (Prod.ext h hr')) hrp
      · rwa [hr'] at h
    refine hs p.1.1 p.1.2 ⟨r.1.1, q.1.2, h2', h1', ?_, ?_⟩
    · have := q.2
      rwa [hq'] at this
    · have := r.2
      rwa [hr'] at this
  rintro ⟨h1, h2⟩
  rcases hpu with rfl | rfl <;> rcases hpv with rfl | rfl
  · exact huv rfl
  · exact key hqu hrv hqp hrp h1 h2
  · exact key hrv hqu hrp hqp h2 h1
  · exact huv rfl

/-- A path that points away keeps pointing away as long as it alternates between rows and columns,
p. 156: if `p` points to `q` and the next edge from `q` to `r` is on the other line of `q`, then `q`
points to `r`. -/
theorem claim_10_4_path_points_away {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) (hs : IsStableMatching RM RW X) {p q r : MatchVertex X}
    {u v : M ⊕ W} (huv : u ≠ v) (hqu : IsEnd q u) (hpu : IsEnd p u) (hqv : IsEnd q v)
    (hrv : IsEnd r v) (hpq : p ≠ q) (hrq : r ≠ q) (h : PointsTo RM RW p q) :
    PointsTo RM RW q r := by
  refine (pointsTo_total hP
    (matchGraph_adj_iff.2 ⟨hrq.symm, v, hqv, hrv⟩)).resolve_right fun h' => ?_
  exact claim_10_4_right_angle hs huv hqu hpu hqv hrv hpq hrq ⟨h, h'⟩

/-- **"A cycle must be oriented as a flow"**, p. 155: along a minimal cycle all edges point forward
or all edges point backward. -/
theorem claim_10_4_flow {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) (hs : IsStableMatching RM RW X) {N : ℕ}
    {c : ZMod N → MatchVertex X} (hc : MinimalCycle (matchGraph X) c) :
    (∀ a, PointsTo RM RW (c a) (c (a + 1))) ∨ ∀ a, PointsTo RM RW (c (a + 1)) (c a) := by
  obtain ⟨n, h1, h2, h3⟩ := hc.exists_nodes
  have hN : 0 < N := hc.2.1.1
  have hadj := hc.2.1.2
  by_cases h : ∃ a, PointsTo RM RW (c a) (c (a + 1))
  · left
    obtain ⟨a, ha⟩ := h
    have : ∀ k : ℕ, PointsTo RM RW (c (a + k)) (c (a + k + 1)) := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        have hk : a + ((k + 1 : ℕ) : ZMod N) = a + k + 1 := by push_cast; ring
        rw [hk]
        exact claim_10_4_path_points_away hP hs (h3 (a + k)) (h2 _) (h1 _) (h1 _) (h2 _)
          (hadj _).ne (hadj _).ne.symm ih
    intro b
    obtain ⟨k, -, rfl⟩ := zmod_exists_add hN a b
    exact this k
  · right
    push Not at h
    exact fun a => (pointsTo_total hP (hadj a)).resolve_left (h a)

/-- **Edges that leave a minimal cycle**, p. 156, corrected: if an entry `q` outside the cycle is
joined to the cycle, then some entry of the cycle on the same line points to `q`. -/
theorem claim_10_4_leaving_edge {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) (hs : IsStableMatching RM RW X) {N : ℕ}
    {c : ZMod N → MatchVertex X} (hc : MinimalCycle (matchGraph X) c) {q : MatchVertex X}
    (hq : q ∉ Set.range c) {a : ZMod N} (haq : (matchGraph X).Adj (c a) q) :
    ∃ b, (matchGraph X).Adj (c b) q ∧ PointsTo RM RW (c b) q := by
  obtain ⟨n, h1, h2, h3⟩ := hc.exists_nodes
  have hadj := hc.2.1.2
  have hne : ∀ b, q ≠ c b := fun b h => hq ⟨b, h.symm⟩
  obtain ⟨b, hb⟩ : ∃ b, IsEnd q (n b) := by
    obtain ⟨-, v, hv, hqv⟩ := matchGraph_adj_iff.1 haq
    have h4 := h2 (a - 1)
    have h5 := h3 (a - 1)
    rw [sub_add_cancel] at h4 h5
    rcases h4.eq_or_eq (h1 a) h5 hv with rfl | rfl
    · exact ⟨_, hqv⟩
    · exact ⟨_, hqv⟩
  rcases claim_10_4_flow hP hs hc with h | h
  · refine ⟨b, matchGraph_adj_iff.2 ⟨(hne b).symm, _, h1 b, hb⟩, ?_⟩
    have h4 := h2 (b - 1)
    have h5 := h3 (b - 1)
    have h6 := h (b - 1)
    have h7 := hadj (b - 1)
    rw [sub_add_cancel] at h4 h5 h6 h7
    exact claim_10_4_path_points_away hP hs h5 h4 (h1 _) (h1 b) hb h7.ne (hne b) h6
  · refine ⟨b + 1, matchGraph_adj_iff.2 ⟨(hne _).symm, _, h2 b, hb⟩, ?_⟩
    exact claim_10_4_path_points_away hP hs (h3 b).symm (h1 _) (h2 _) (h2 b) hb
      (hadj (b + 1)).ne.symm (hne _) (h (b + 1))

/-- The first step of the example on p. 155: if type 1 men prefer type 2 women to type 1 women, then
type 2 women prefer type 3 men to type 1 men. (Types are numbered from 0 here. The printed
explanation has "women of type 3" for the women of type 2.) -/
theorem claim_10_4_example_step {RM : Fin 3 → Fin 3 → Fin 3 → Prop}
    {RW : Fin 3 → Fin 3 → Fin 3 → Prop} (hP : IsMatchingProfile RM RW)
    (hs : IsStableMatching RM RW exampleMatching) (h : StrictPart (RM 0) 1 0) :
    StrictPart (RW 1) 2 0 := by
  refine strictPart_of_not (hP.2 1) fun h' => hs 0 1 ⟨2, 0, ?_, h, by decide, by decide⟩
  exact ⟨h', (hP.2 1).antisymm _ _ (by decide) h'⟩

/-- The edge that leaves the cycle of the example, pp. 155-156: if type 1 women prefer type 1 men to
type 3 men (the edge between `13` and `11` points up), then type 1 men prefer type 3 women to type 1
women (the edge between `11` and `10` points away from the cycle). -/
theorem claim_10_4_example_leaving {RM : Fin 3 → Fin 3 → Fin 3 → Prop}
    {RW : Fin 3 → Fin 3 → Fin 3 → Prop} (hP : IsMatchingProfile RM RW)
    (hs : IsStableMatching RM RW exampleMatching) (h : StrictPart (RW 0) 0 2) :
    StrictPart (RM 0) 2 0 := by
  refine strictPart_of_not (hP.1 0) fun h' => hs 0 0 ⟨2, 2, h, ?_, by decide, by decide⟩
  exact ⟨h', (hP.1 0).antisymm _ _ (by decide) h'⟩

/-- Two types of men, three types of women, and every pair but one matched. -/
def cornerMatching : Fin 2 → Fin 3 → ℕ := ![![1, 1, 1], ![1, 1, 0]]

/-- The cycle in the first two columns of `cornerMatching`. -/
def cornerCycle : ZMod 4 → MatchVertex cornerMatching :=
  ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(1, 0), by decide⟩]

/-- **The printed principle "any path leaving a cycle must point away from the cycle", p. 156, is
false** when the path may start at any vertex of the cycle. With two types of men, three types of
women and nonzero entries everywhere except in one corner, the edge from the entry `(1, 2)` of the
cycle to the entry `(1, 3)` outside the cycle can point into the cycle. -/
theorem claim_10_4_leaving_printed_false :
    ¬ ∀ (X : Fin 2 → Fin 3 → ℕ) (RM : Fin 2 → Fin 3 → Fin 3 → Prop)
      (RW : Fin 3 → Fin 2 → Fin 2 → Prop) (c : ZMod 4 → MatchVertex X), IsMatchingProfile RM RW →
        IsStableMatching RM RW X → MinimalCycle (matchGraph X) c → ∀ q ∉ Set.range c, ∀ a,
          (matchGraph X).Adj (c a) q → PointsTo RM RW (c a) q := by
  intro h
  let rM : Fin 2 → Fin 3 → ℕ := ![![0, 2, 1], ![2, 1, 0]]
  let rW : Fin 3 → Fin 2 → ℕ := ![![1, 0], ![0, 1], ![1, 0]]
  have hP : IsMatchingProfile (fun m w w' => rM m w' ≤ rM m w) (fun w m m' => rW w m' ≤ rW w m) :=
    ⟨fun m => isStrictPreference_of_injective (by revert m; decide),
      fun w => isStrictPreference_of_injective (by revert w; decide)⟩
  have hs : IsStableMatching (fun m w w' => rM m w' ≤ rM m w)
      (fun w m m' => rW w m' ≤ rW w m) cornerMatching := by
    unfold IsStableMatching BlockingPair StrictPart
    decide
  have hc : MinimalCycle (matchGraph cornerMatching) cornerCycle := by
    rw [minimalCycle_iff_chordless]
    refine ⟨le_rfl, by decide, ?_⟩
    unfold matchGraph
    decide
  have hq : ¬ ∃ y, cornerCycle y = ⟨(0, 2), by decide⟩ := by decide
  have := h cornerMatching _ _ cornerCycle hP hs hc ⟨(0, 2), by decide⟩ hq 1
    (by unfold matchGraph; decide)
  revert this
  unfold PointsTo StrictPart
  decide

end CE.Games
