/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.MatchingTransfers

/-!
# Optimal matchings for one side, and the equivalence with transfers

Chambers and Echenique, *Revealed Preference Theory*, p. 157 (chapter references). A matching is
rationalizable with transfers, iff it is rationalizable as a stable matching that is optimal for the
men, iff it is rationalizable as a stable matching that is optimal for the women, iff its graph has
no minimal cycle. The definitions, which the book does not give, are in `MatchingTransfers`.
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} [Fintype M] [Fintype W] {X Y : M → W → ℕ}

omit [Fintype M] [Fintype W] in
/-- Stability only depends on which entries are nonzero, and is inherited by matchings with fewer
nonzero entries. -/
theorem IsStableMatching.of_support {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hs : IsStableMatching RM RW X) (h : ∀ m w, 0 < Y m w → 0 < X m w) :
    IsStableMatching RM RW Y := by
  rintro m w ⟨m', w', h1, h2, h3, h4⟩
  exact hs m w ⟨m', w', h1, h2, h _ _ h3, h _ _ h4⟩

/-- A stable matching that is optimal for the men has no minimal cycle: moving one unit along the
flow of a cycle would be better for the men. -/
theorem MenOptimalRationalizable.noMinimalCycle (h : MenOptimalRationalizable X) :
    NoMinimalCycle X := by
  classical
  rintro ⟨N, c, hcyc⟩
  obtain ⟨RM, RW, hP, hs, hopt⟩ := h
  obtain ⟨h4, hinj, hadj⟩ := minimalCycle_iff_chordless.1 hcyc
  obtain ⟨n, h1, h2, h3⟩ := hcyc.exists_nodes
  obtain ⟨Z, hr, hc, hval, hsupp⟩ := exists_alternating hinj (by omega) h1 h2 h3
  obtain ⟨a, m, ham⟩ : ∃ a m, n a = Sum.inl m := by
    have h5 := IsEnd.isLeft_ne (h2 0) (h1 (0 + 1)) (h3 0)
    cases h6 : n 0 with
    | inl m => exact ⟨0, m, h6⟩
    | inr w =>
      cases h7 : n (0 + 1) with
      | inl m => exact ⟨_, m, h7⟩
      | inr w' => rw [h6, h7] at h5; simp at h5
  have hrow : ∀ x, IsEnd (c x) (Sum.inl m) → (c x).1.1 = m := fun x hx =>
    (hx.resolve_right Sum.inl_ne_inr |> Sum.inl_injective).symm
  have hma : (c a).1.1 = m := hrow a (ham ▸ h1 a)
  have hmb : (c (a + 1)).1.1 = m := hrow _ (ham ▸ h2 a)
  have hva : Z m (c a).1.2 = 1 := by
    have := hval a
    rw [hma, ham] at this
    simpa using this
  have hvb : Z m (c (a + 1)).1.2 = -1 := by
    have h5 := IsEnd.isLeft_ne (h2 a) (h1 (a + 1)) (h3 a)
    have := hval (a + 1)
    rw [hmb, h5, ham] at this
    simpa using this
  have honly : ∀ w, Z m w ≠ 0 → w = (c a).1.2 ∨ w = (c (a + 1)).1.2 := by
    intro w hw
    obtain ⟨x, hx⟩ := hsupp m w hw
    have hxe : IsEnd (c x) (n a) := by rw [ham]; exact Or.inl (by rw [hx])
    by_cases hxa : x = a
    · left; rw [← hxa, hx]
    by_cases hxb : x = a + 1
    · right; rw [← hxb, hx]
    exfalso
    have e1 := (hadj _ _).1 (matchGraph_adj_iff.2 ⟨fun h => hxa (hinj h), _, hxe, h1 a⟩)
    have e2 := (hadj _ _).1 (matchGraph_adj_iff.2 ⟨fun h => hxb (hinj h), _, hxe, h2 a⟩)
    have e3 : a = x + 1 := e1.resolve_right hxb
    rcases e2 with e2 | e2
    · exact hxa (add_right_cancel e2).symm
    · have h3' : ((3 : ℕ) : ZMod N) ≠ 0 := zmod_cast_ne_zero (by omega) (by omega)
      apply h3'
      have e5 : a + ((3 : ℕ) : ZMod N) = a := by
        conv_rhs => rw [e3, e2]
        push_cast; ring
      exact add_eq_left.1 e5
  obtain ⟨Z', g, b, hr', hc', hZ', hg, hgb, hzero⟩ : ∃ (Z' : M → W → ℤ) (g b : W),
      (∀ m, ∑ w, Z' m w = 0) ∧ (∀ w, ∑ m, Z' m w = 0) ∧
        (∀ m w, -(X m w : ℤ) ≤ Z' m w ∧ (X m w = 0 → Z' m w = 0)) ∧ Z' m g = 1 ∧
          StrictPart (RM m) g b ∧ ∀ w, Z' m w ≠ 0 → w = g ∨ w = b := by
    have hb : ∀ m w, (-(X m w : ℤ) ≤ Z m w ∧ -(X m w : ℤ) ≤ -Z m w) ∧ (X m w = 0 → Z m w = 0) := by
      intro m w
      by_cases h0 : Z m w = 0
      · rw [h0]; simp
      · obtain ⟨x, hx⟩ := hsupp m w h0
        have h5 := hval x
        have h6 := (c x).2
        rw [hx] at h5 h6
        simp only at h5 h6
        have : (1 : ℤ) ≤ X m w := by exact_mod_cast h6
        refine ⟨?_, fun h => absurd h h6.ne'⟩
        split_ifs at h5 <;> rw [h5] <;> constructor <;> linarith
    have hne : (c a).1.2 ≠ (c (a + 1)).1.2 := by
      intro h
      rw [h, hvb] at hva
      exact absurd hva (by decide)
    rcases claim_10_4_flow hP hs hcyc with hf | hf
    · refine ⟨fun m w => -Z m w, (c (a + 1)).1.2, (c a).1.2, fun m => ?_, fun w => ?_,
        fun m w => ⟨(hb m w).1.2, fun h => by simp [(hb m w).2 h]⟩, by simp [hvb], ?_,
          fun w hw => (honly w (by simpa using hw)).symm⟩
      · rw [Finset.sum_neg_distrib, hr, neg_zero]
      · rw [Finset.sum_neg_distrib, hc, neg_zero]
      · rcases hf a with ⟨-, h⟩ | ⟨h, -⟩
        · rwa [hma] at h
        · exact absurd h hne
    · refine ⟨Z, (c a).1.2, (c (a + 1)).1.2, hr, hc, fun m w => ⟨(hb m w).1.1, (hb m w).2⟩, hva,
        ?_, honly⟩
      rcases hf a with ⟨-, h⟩ | ⟨h, -⟩
      · rwa [hmb] at h
      · exact absurd h.symm hne
  obtain ⟨Y, hY, hYv⟩ := exists_shifted hr' hc' fun m w => (hZ' m w).1
  have hYs : IsStableMatching RM RW Y := hs.of_support fun m w h0 => by
    by_contra hcon
    have h5 : X m w = 0 := by omega
    have h6 := hYv m w
    rw [(hZ' m w).2 h5, h5] at h6
    simp only [Nat.cast_zero, add_zero] at h6
    omega
  have hle := hopt Y hY hYs m g
  have hsum : ((∑ w' with RM m w' g, Y m w' : ℕ) : ℤ) = (∑ w' with RM m w' g, X m w' : ℕ) + 1 := by
    push_cast
    simp only [hYv, Finset.sum_add_distrib]
    congr 1
    rw [← hg]
    refine Finset.sum_eq_single g (fun w hw hwg => ?_) fun hnot => ?_
    · by_contra h0
      rcases hzero w h0 with h | h
      · exact hwg h
      · exact hgb.2 (h ▸ (Finset.mem_filter.1 hw).2)
    · refine absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) hnot
      exact ((hP.1 m).complete g g).elim id id
  omega

omit [Fintype M] [Fintype W] in
/-- The rank of a partner is positive; it is `1` in the entry assigned to `m`, `2` otherwise. -/
theorem rowRank_eq {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) (p : MatchVertex X) :
    (φ p = Sum.inl p.1.1 ∧ rowRank φ p.1.1 p.1.2 = 1 ∧ colRank φ p.1.2 p.1.1 = 2) ∨
      (φ p = Sum.inr p.1.2 ∧ rowRank φ p.1.1 p.1.2 = 2 ∧ colRank φ p.1.2 p.1.1 = 1) := by
  obtain ⟨⟨m, w⟩, hp⟩ := p
  rcases hφ.2 ⟨(m, w), hp⟩ with h | h
  · left
    simp only at h hp
    simp [rowRank, colRank, hp, h]
  · right
    simp only at h hp
    simp [rowRank, colRank, hp, h]

omit [Fintype M] [Fintype W] in
/-- Women that are not partners of `m` have rank `0`. -/
theorem rowRank_eq_zero {φ : MatchVertex X → M ⊕ W} {m : M} {w : W} (h : ¬ 0 < X m w) :
    rowRank φ m w = 0 := by simp [rowRank, h]

omit [Fintype M] [Fintype W] in
/-- Men that are not partners of `w` have rank `0`. -/
theorem colRank_eq_zero {φ : MatchVertex X → M ⊕ W} {m : M} {w : W} (h : ¬ 0 < X m w) :
    colRank φ w m = 0 := by simp [colRank, h]

/-- Without minimal cycles, no stable matching with the same numbers of agents has more than `X` in
an entry that is assigned to its column: otherwise one could follow a walk that never ends. -/
theorem le_of_noMinimalCycle (h : NoMinimalCycle X) {φ : MatchVertex X → M ⊕ W}
    (hφ : IsOrientation X φ) {eW : W → ℕ} {eM : M → ℕ} (hY : SameMargins X Y)
    (hs : IsStableMatching (fun m => rankPref (rowRank φ m) eW)
      (fun w => rankPref (colRank φ w) eM) Y) (p : MatchVertex X) (hp : φ p = Sum.inr p.1.2) :
    Y p.1.1 p.1.2 ≤ X p.1.1 p.1.2 := by
  by_contra hcon
  let good : MatchVertex X → Prop := fun p =>
    (φ p = Sum.inr p.1.2 ∧ X p.1.1 p.1.2 < Y p.1.1 p.1.2) ∨
      (φ p = Sum.inl p.1.1 ∧ Y p.1.1 p.1.2 < X p.1.1 p.1.2 ∧
        ∃ m0, 0 < Y m0 p.1.2 ∧ colRank φ p.1.2 m0 < 2)
  have hstep : ∀ s : {p // good p}, ∃ t : {p // good p}, IsEnd t.1 (φ s.1) ∧ φ s.1 ≠ φ t.1 := by
    rintro ⟨⟨⟨m, w⟩, hp⟩, ⟨h1, h2⟩ | ⟨h1, h2, m0, h3, h4⟩⟩ <;> simp only at h1 h2 hp
    · obtain ⟨m', hm', h5⟩ := exists_lt_of_sum_eq (hY.2 w) h2
      have hq : 0 < X m' w := by omega
      have hφq : φ ⟨(m', w), hq⟩ ≠ Sum.inr w := fun h6 =>
        hm' (congrArg (fun q => q.1.1) (hφ.1 (h6.trans h1.symm)))
      refine ⟨⟨⟨(m', w), hq⟩, Or.inr ⟨(hφ.2 _).resolve_right hφq, h5, m, by simp only; omega, ?_⟩⟩,
        by rw [h1]; exact Or.inr rfl, by rw [h1]; exact hφq.symm⟩
      rcases rowRank_eq hφ ⟨(m, w), hp⟩ with h6 | h6
      · rw [h1] at h6
        exact absurd h6.1 Sum.inr_ne_inl
      · have := h6.2.2
        simp only at this ⊢
        omega
    · simp only at h3 h4
      obtain ⟨w', hw', h5⟩ := exists_lt_of_sum_eq (hY.1 m).symm h2
      have hranks : rowRank φ m w = 1 ∧ colRank φ w m = 2 := by
        rcases rowRank_eq hφ ⟨(m, w), hp⟩ with h6 | h6
        · exact h6.2
        · rw [h1] at h6
          exact absurd h6.1 Sum.inl_ne_inr
      have hq : 0 < X m w' := by
        by_contra h0
        refine hs m w ⟨m0, w', rankPref_of_lt ?_, rankPref_of_lt ?_, by omega, h3⟩
        · rw [hranks.2]; exact h4
        · rw [hranks.1, rowRank_eq_zero h0]; exact one_pos
      have hφq : φ ⟨(m, w'), hq⟩ ≠ Sum.inl m := fun h6 =>
        hw' (congrArg (fun q => q.1.2) (hφ.1 (h6.trans h1.symm)))
      exact ⟨⟨⟨(m, w'), hq⟩, Or.inl ⟨(hφ.2 _).resolve_left hφq, h5⟩⟩,
        by rw [h1]; exact Or.inl rfl, by rw [h1]; exact hφq.symm⟩
  choose f hf1 hf2 using hstep
  let s : ℕ → {p // good p} := fun t => f^[t] ⟨p, Or.inl ⟨hp, not_le.1 hcon⟩⟩
  have hsucc : ∀ t, s (t + 1) = f (s t) := fun t => Function.iterate_succ_apply' f t _
  obtain ⟨N, c, hc, -⟩ := exists_minimalCycle_of_walk (fun t => (s t).1) (fun t => φ (s t).1)
    (fun t => hφ.2 _) (fun t => by rw [hsucc]; exact hf1 _) (fun t => by rw [hsucc]; exact hf2 _)
    (fun t h5 => hf2 (s t) (by rw [← hsucc]; exact congrArg φ h5))
  exact h ⟨N, c, hc⟩

/-- A matching without minimal cycles is optimal for the men for a suitable profile. -/
theorem NoMinimalCycle.menOptimalRationalizable (h : NoMinimalCycle X) :
    MenOptimalRationalizable X := by
  classical
  obtain ⟨φ, hφ⟩ := ((theorem_10_9 X).2
    (by rintro ⟨N, -, c, -, hc, -⟩; exact h ⟨N, c, hc⟩)).exists_orientation
  obtain ⟨eM, heM⟩ := exists_injective_nat M
  obtain ⟨eW, heW⟩ := exists_injective_nat W
  refine ⟨fun m => rankPref (rowRank φ m) eW, fun w => rankPref (colRank φ w) eM,
    ⟨fun m => rankPref_isStrictPreference _ heW, fun w => rankPref_isStrictPreference _ heM⟩,
      hφ.isStable eW eM, fun Y hY hs m w => ?_⟩
  by_cases hall : ∀ w', 0 < X m w' → rankPref (rowRank φ m) eW w' w
  · calc ∑ w' with rankPref (rowRank φ m) eW w' w, Y m w' ≤ ∑ w', Y m w' :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ w', X m w' := (hY.1 m).symm
      _ = ∑ w' with rankPref (rowRank φ m) eW w' w, X m w' := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun w' _ hw' => ?_).symm
          by_contra h0
          exact hw' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hall w' (Nat.pos_of_ne_zero h0)⟩)
  · push Not at hall
    obtain ⟨w0, hw0, hnot⟩ := hall
    have hlt := rankPref_strict (strictPart_of_not (rankPref_isStrictPreference (rowRank φ m) heW)
      hnot)
    have h0 := rowRank_eq hφ ⟨(m, w0), hw0⟩
    have hw : 0 < X m w := by
      by_contra h1
      rw [rowRank_eq_zero h1] at hlt
      rcases h0 with h0 | h0 <;> have := h0.2.1 <;> simp only at this <;> omega
    have htwo : ∀ w', w' ≠ w0 → 0 < X m w' → φ ⟨(m, w0), hw0⟩ = Sum.inl m →
        rowRank φ m w' = 2 := by
      intro w' hne hw' h1
      rcases rowRank_eq hφ ⟨(m, w'), hw'⟩ with h2 | h2
      · exact absurd (congrArg (fun q => q.1.2) (hφ.1 (h2.1.trans h1.symm))) hne
      · exact h2.2.1
    have hw2 : rowRank φ m w = 2 := by
      rcases h0 with h0 | h0
      · exact htwo w hlt.2 hw h0.1
      · have h1 := h0.2.1
        simp only at h1
        rcases rowRank_eq hφ ⟨(m, w), hw⟩ with h2 | h2
        · have := h2.2.1
          simp only at this
          omega
        · exact h2.2.1
    refine Finset.sum_le_sum fun w' hw' => ?_
    have h1 := (Finset.mem_filter.1 hw').2
    have h2 : 2 ≤ rowRank φ m w' := by
      by_contra hcon
      have h3 : rowRank φ m w' < rowRank φ m w := by omega
      exact (rankPref_of_lt (e := eW) h3).2 h1
    have h3 : 0 < X m w' := by
      by_contra h4
      rw [rowRank_eq_zero h4] at h2
      omega
    refine le_of_noMinimalCycle h hφ hY hs ⟨(m, w'), h3⟩ ?_
    rcases rowRank_eq hφ ⟨(m, w'), h3⟩ with h4 | h4
    · have := h4.2.1
      simp only at this
      omega
    · exact h4.1

/-- Rationalizability with transfers treats the two sides alike. -/
theorem transferRationalizable_swap :
    TransferRationalizable (fun w m => X m w) ↔ TransferRationalizable X := by
  constructor
  · rintro ⟨α, h⟩
    refine ⟨fun m w => α w m, fun Y hY hne => ?_⟩
    have := h (fun w m => Y m w) ⟨hY.2, hY.1⟩ fun h' => hne (funext fun m => funext fun w =>
      congrFun (congrFun h' w) m)
    rw [Finset.sum_comm] at this
    rwa [Finset.sum_comm (f := fun w m => α w m * (X m w : ℝ))] at this
  · rintro ⟨α, h⟩
    refine ⟨fun w m => α m w, fun Y hY hne => ?_⟩
    have := h (fun m w => Y w m) ⟨hY.2, hY.1⟩ fun h' => hne (funext fun w => funext fun m =>
      congrFun (congrFun h' m) w)
    rw [Finset.sum_comm] at this
    rwa [Finset.sum_comm (f := fun m w => α m w * (X m w : ℝ))] at this

/-- Optimality for the women is optimality for the men after exchanging the two sides. -/
theorem womenOptimalRationalizable_iff_swap :
    WomenOptimalRationalizable X ↔ MenOptimalRationalizable (fun w m => X m w) := by
  have hst : ∀ (RM : M → W → W → Prop) (RW : W → M → M → Prop) (Y : M → W → ℕ),
      IsStableMatching RM RW Y ↔ IsStableMatching RW RM (fun w m => Y m w) := by
    intro RM RW Y
    constructor
    · rintro h w m ⟨w', m', h1, h2, h3, h4⟩
      exact h m w ⟨m', w', h2, h1, h4, h3⟩
    · rintro h m w ⟨m', w', h1, h2, h3, h4⟩
      exact h w m ⟨w', m', h2, h1, h4, h3⟩
  constructor
  · rintro ⟨RM, RW, hP, hs, h⟩
    exact ⟨RW, RM, ⟨hP.2, hP.1⟩, (hst _ _ _).1 hs, fun Y hY hYs =>
      h (fun m w => Y w m) ⟨hY.2, hY.1⟩ ((hst _ _ _).2 hYs)⟩
  · rintro ⟨RW, RM, hP, hs, h⟩
    exact ⟨RM, RW, ⟨hP.2, hP.1⟩, (hst _ _ _).2 hs, fun Y hY hYs =>
      h (fun w m => Y m w) ⟨hY.2, hY.1⟩ ((hst _ _ _).1 hYs)⟩

/-- **Matchings with transfers** (Chambers-Echenique, p. 157; Echenique, Lee, Shum and Yenmez): the
following are equivalent: the graph of `X` has no minimal cycle; `X` is rationalizable with
transfers; `X` is rationalizable as stable and optimal for the men; `X` is rationalizable as stable
and optimal for the women. -/
theorem claim_10_5_transfers (X : M → W → ℕ) :
    [NoMinimalCycle X, TransferRationalizable X, MenOptimalRationalizable X,
      WomenOptimalRationalizable X].TFAE := by
  tfae_have 1 ↔ 2 := ⟨fun h => h.transferRationalizable, fun h => h.noMinimalCycle⟩
  tfae_have 1 ↔ 3 := ⟨fun h => h.menOptimalRationalizable, fun h => h.noMinimalCycle⟩
  tfae_have 2 ↔ 4 := by
    rw [womenOptimalRationalizable_iff_swap, ← transferRationalizable_swap]
    exact ⟨fun h => h.noMinimalCycle.menOptimalRationalizable,
      fun h => h.noMinimalCycle.transferRationalizable⟩
  tfae_finish

/-- Two types on each side, all pairs matched. -/
def squareMatching : Fin 2 → Fin 2 → ℕ := fun _ _ => 1

/-- The cycle of `squareMatching`. -/
def squareCycle : ZMod 4 → MatchVertex squareMatching :=
  ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(1, 0), by decide⟩]

/-- The notions with transfers are strictly stronger than stable-rationalizability: with two types
on each side and all pairs matched there is one minimal cycle, so that the matching is
stable-rationalizable but not rationalizable with transfers. -/
theorem claim_10_5_transfers_strict :
    StableRationalizable squareMatching ∧ ¬ TransferRationalizable squareMatching := by
  constructor
  · refine stableRationalizable_iff_orientation.2
      ⟨fun p => if p.1.1 = p.1.2 then Sum.inl p.1.1 else Sum.inr p.1.2, ?_, ?_⟩
    · decide
    · unfold IsEnd
      decide
  · intro h
    refine h.noMinimalCycle ⟨4, squareCycle, ?_⟩
    rw [minimalCycle_iff_chordless]
    refine ⟨le_rfl, by decide, ?_⟩
    unfold matchGraph
    decide

/-- A concrete matching that is rationalizable with transfers: every type of men is matched to one
type of women. -/
theorem claim_10_5_transfers_instance :
    TransferRationalizable (fun (m w : Fin 2) => if m = w then 1 else 0) := by
  refine NoMinimalCycle.transferRationalizable ?_
  rintro ⟨N, c, hc⟩
  have h := (hc.2.1.2 0)
  have h1 : ∀ p : MatchVertex (fun (m w : Fin 2) => if m = w then 1 else 0), p.1.1 = p.1.2 := by
    decide
  obtain ⟨hne, h | h⟩ := h
  · exact hne (Subtype.ext (Prod.ext h (by rw [← h1, ← h1, h])))
  · exact hne (Subtype.ext (Prod.ext (by rw [h1, h1, h]) h))

end CE.Games
