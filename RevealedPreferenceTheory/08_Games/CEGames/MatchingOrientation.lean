/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.MatchingGraphs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Prod.Lex

/-!
# Stable matchings as orientations, and flows on minimal cycles

Chambers and Echenique, *Revealed Preference Theory*, §10.4, pp. 155-156: the necessity half of
Theorem 10.9 and the intuition given for it.

The rows and columns (types of men and women) are the elements of `M ⊕ W`; a nonzero entry `(m, w)`
has the two ends `m` and `w`. In a stable matching every nonzero entry `(m, w)` is the worst one
in its row for `m`, or the worst one in its column for `w`; otherwise `(m, w)` blocks. Hence a
matching is stable-rationalizable iff one can choose an end of every nonzero entry so that no end
is chosen twice (`stableRationalizable_iff_orientation`). On a minimal cycle such a choice is a
"flow" in one of the two directions, and it spreads along paths away from the cycle, so that two
connected minimal cycles have the same vertices.
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} {X : M → W → ℕ}

/-- The row and the column of a nonzero entry are its ends. -/
def IsEnd (p : MatchVertex X) (v : M ⊕ W) : Prop := v = Sum.inl p.1.1 ∨ v = Sum.inr p.1.2

/-- A choice of one end for every nonzero entry, no end being chosen twice. -/
def IsOrientation (X : M → W → ℕ) (φ : MatchVertex X → M ⊕ W) : Prop :=
  Function.Injective φ ∧ ∀ p, IsEnd p (φ p)

/-- An entry has only two ends. -/
theorem IsEnd.eq_or_eq {p : MatchVertex X} {u v w : M ⊕ W} (hu : IsEnd p u) (hv : IsEnd p v)
    (huv : u ≠ v) (hw : IsEnd p w) : w = u ∨ w = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- Two entries with the same two ends are equal. -/
theorem IsEnd.eq_of_two {p q : MatchVertex X} {u v : M ⊕ W} (huv : u ≠ v) (hu : IsEnd p u)
    (hv : IsEnd p v) (hu' : IsEnd q u) (hv' : IsEnd q v) : p = q := by
  apply Subtype.ext
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hu' with h | h <;>
    rcases hv' with h' | h' <;> simp_all [Prod.ext_iff]

/-- The two ends of an entry are on different sides of the market. -/
theorem IsEnd.isLeft_ne {p : MatchVertex X} {u v : M ⊕ W} (hu : IsEnd p u) (hv : IsEnd p v)
    (huv : u ≠ v) : v.isLeft = !u.isLeft := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

/-- Edges of the graph of a matching join different entries with a common end. -/
theorem matchGraph_adj_iff {p q : MatchVertex X} :
    (matchGraph X).Adj p q ↔ p ≠ q ∧ ∃ v, IsEnd p v ∧ IsEnd q v := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (h | h)
    · exact ⟨Sum.inl p.1.1, Or.inl rfl, Or.inl (congrArg _ h)⟩
    · exact ⟨Sum.inr p.1.2, Or.inr rfl, Or.inr (congrArg _ h)⟩
  · rintro ⟨v, rfl | rfl, h | h⟩
    · exact Or.inl (Sum.inl_injective h)
    · simp at h
    · simp at h
    · exact Or.inr (Sum.inr_injective h)

/-- An injection into a linear order gives a linear order in the sense of the book; its strict part
is the strict comparison. -/
theorem isStrictPreference_of_injective {Y L : Type*} [LinearOrder L] {f : Y → L}
    (hf : Function.Injective f) : IsStrictPreference (fun x y => f y ≤ f x) :=
  ⟨fun x y => le_total (f y) (f x), fun _ _ _ h1 h2 => h2.trans h1,
    fun _ _ hne h1 h2 => hne (hf (le_antisymm h2 h1))⟩

/-- For a linear order, not `x R y` means that `y` is strictly better. -/
theorem strictPart_of_not {Y : Type*} {R : Y → Y → Prop} (hR : IsStrictPreference R) {x y : Y}
    (h : ¬ R x y) : StrictPart R y x := ⟨(hR.complete x y).resolve_left h, h⟩

/-- In a stable matching every nonzero entry is the worst of its row or the worst of its column. -/
theorem IsStableMatching.worst {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) (hs : IsStableMatching RM RW X) {m : M} {w : W} :
    (∀ w', 0 < X m w' → RM m w' w) ∨ ∀ m', 0 < X m' w → RW w m' m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨w', hw', h1⟩, m', hm', h2⟩ := hcon
  exact hs m w ⟨m', w', strictPart_of_not (hP.2 w) h2, strictPart_of_not (hP.1 m) h1, hw', hm'⟩

/-- A stable-rationalizable matching has an orientation: every entry is assigned to its row if it is
the worst of the row, and to its column otherwise. -/
theorem StableRationalizable.exists_orientation (h : StableRationalizable X) :
    ∃ φ, IsOrientation X φ := by
  classical
  obtain ⟨RM, RW, hP, hs⟩ := h
  refine ⟨fun p => if ∀ w', 0 < X p.1.1 w' → RM p.1.1 w' p.1.2 then Sum.inl p.1.1
    else Sum.inr p.1.2, ?_, fun p => ?_⟩
  · rintro ⟨⟨m, w⟩, hp⟩ ⟨⟨m', w'⟩, hq⟩ hpq
    simp only at hpq hp hq
    split_ifs at hpq with h1 h2 h2
    · obtain rfl := Sum.inl_injective hpq
      by_contra hne
      have hw : w ≠ w' := fun h => hne (by subst h; rfl)
      exact (hP.1 m).antisymm _ _ hw (h2 _ hp) (h1 _ hq)
    · obtain rfl := Sum.inr_injective hpq
      by_contra hne
      have hm : m ≠ m' := fun h => hne (by subst h; rfl)
      exact (hP.2 w).antisymm _ _ hm ((hs.worst hP).resolve_left h2 _ hp)
        ((hs.worst hP).resolve_left h1 _ hq)
  · dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

open Classical in
/-- The rank of the woman `w` for the man `m` in the profile built from `φ`: women that are not
partners come last, just before them the partner in the entry assigned to `m`. -/
noncomputable def rowRank (φ : MatchVertex X → M ⊕ W) (m : M) (w : W) : ℕ :=
  if h : 0 < X m w then (if φ ⟨(m, w), h⟩ = Sum.inl m then 1 else 2) else 0

open Classical in
/-- The rank of the man `m` for the woman `w` in the profile built from `φ`. -/
noncomputable def colRank (φ : MatchVertex X → M ⊕ W) (w : W) (m : M) : ℕ :=
  if h : 0 < X m w then (if φ ⟨(m, w), h⟩ = Sum.inr w then 1 else 2) else 0

/-- The preference of type `y` with ranks `r` and ties broken by an enumeration `e`. -/
def rankPref {Y : Type*} (r : Y → ℕ) (e : Y → ℕ) (x y : Y) : Prop :=
  toLex (r y, e y) ≤ toLex (r x, e x)

/-- Preferences built from ranks are linear orders. -/
theorem rankPref_isStrictPreference {Y : Type*} (r : Y → ℕ) {e : Y → ℕ}
    (he : Function.Injective e) : IsStrictPreference (rankPref r e) :=
  isStrictPreference_of_injective (f := fun y => toLex (r y, e y)) fun _ _ h =>
    he (Prod.ext_iff.1 (toLex_inj.1 h)).2

/-- A strictly better alternative has a rank that is not smaller, and is different. -/
theorem rankPref_strict {Y : Type*} {r e : Y → ℕ} {x y : Y} (h : StrictPart (rankPref r e) x y) :
    r y ≤ r x ∧ x ≠ y := by
  refine ⟨?_, fun hxy => h.2 (hxy ▸ h.1)⟩
  have h1 := h.1
  unfold rankPref at h1
  rw [Prod.Lex.toLex_le_toLex] at h1
  rcases h1 with h1 | h1
  · exact h1.le
  · exact h1.1.le

/-- An alternative of a higher rank is strictly better. -/
theorem rankPref_of_lt {Y : Type*} {r e : Y → ℕ} {x y : Y} (h : r y < r x) :
    StrictPart (rankPref r e) x y := by
  unfold StrictPart rankPref
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  refine ⟨Or.inl h, ?_⟩
  simp only
  omega

/-- The profile built from an orientation makes the matching stable. -/
theorem IsOrientation.isStable {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) (eW : W → ℕ)
    (eM : M → ℕ) : IsStableMatching (fun m => rankPref (rowRank φ m) eW)
      (fun w => rankPref (colRank φ w) eM) X := by
  rintro m w ⟨m', w', h1, h2, hw', hm'⟩
  obtain ⟨h1, hm⟩ := rankPref_strict h1
  obtain ⟨h2, hw⟩ := rankPref_strict h2
  have hp : 0 < X m w := by
    by_contra h0
    simp only [rowRank, h0, hw', ↓reduceDIte] at h2
    split_ifs at h2 <;> omega
  rcases hφ.2 ⟨(m, w), hp⟩ with h | h
  · simp only at h
    simp only [rowRank, hp, hw', h, ↓reduceDIte, ↓reduceIte] at h2
    split_ifs at h2 with h3
    · have := congrArg (fun q => q.1.2) (hφ.1 (h.trans h3.symm))
      exact hw this
    · omega
  · simp only at h
    simp only [colRank, hp, hm', h, ↓reduceDIte, ↓reduceIte] at h1
    split_ifs at h1 with h3
    · have := congrArg (fun q => q.1.1) (hφ.1 (h.trans h3.symm))
      exact hm this
    · omega

/-- A matching is stable-rationalizable iff one can choose an end (row or column) of every nonzero
entry so that no end is chosen twice. -/
theorem stableRationalizable_iff_orientation [Countable M] [Countable W] :
    StableRationalizable X ↔ ∃ φ, IsOrientation X φ := by
  refine ⟨fun h => h.exists_orientation, ?_⟩
  rintro ⟨φ, hφ⟩
  obtain ⟨eM, heM⟩ := exists_injective_nat M
  obtain ⟨eW, heW⟩ := exists_injective_nat W
  exact ⟨_, _, ⟨fun m => rankPref_isStrictPreference _ heW,
    fun w => rankPref_isStrictPreference _ heM⟩, hφ.isStable eW eM⟩

/-- Consecutive entries of a minimal cycle have a common end, and these ends change along the
cycle: a minimal cycle alternates between rows and columns. -/
theorem MinimalCycle.exists_nodes {N : ℕ} {c : ZMod N → MatchVertex X}
    (hc : MinimalCycle (matchGraph X) c) :
    ∃ n : ZMod N → M ⊕ W, (∀ a, IsEnd (c a) (n a)) ∧ (∀ a, IsEnd (c (a + 1)) (n a)) ∧
      ∀ a, n a ≠ n (a + 1) := by
  obtain ⟨h4, hinj, hadj⟩ := minimalCycle_iff_chordless.1 hc
  have hex : ∀ a, ∃ v, IsEnd (c a) v ∧ IsEnd (c (a + 1)) v := fun a =>
    (matchGraph_adj_iff.1 (hc.2.1.2 a)).2
  choose n h1 h2 using hex
  refine ⟨n, h1, h2, fun a ha => ?_⟩
  have h2' : ((2 : ℕ) : ZMod N) ≠ 0 := zmod_cast_ne_zero (by omega) (by omega)
  have h3' : ((3 : ℕ) : ZMod N) ≠ 0 := zmod_cast_ne_zero (by omega) (by omega)
  have h1' : ((1 : ℕ) : ZMod N) ≠ 0 := zmod_cast_ne_zero (by omega) (by omega)
  have hne : c a ≠ c (a + 1 + 1) := fun h => by
    apply h2'
    have := hinj h
    rw [add_assoc, left_eq_add] at this
    rw [← this]; norm_num
  have := (hadj _ _).1 (matchGraph_adj_iff.2 ⟨hne, n a, h1 a, by rw [ha]; exact h2 _⟩)
  rcases this with h | h
  · apply h1'
    rw [Nat.cast_one]
    exact add_eq_left.1 h
  · apply h3'
    have h5 : a + ((3 : ℕ) : ZMod N) = a := by
      conv_rhs => rw [h]
      push_cast; ring
    exact add_eq_left.1 h5

/-- **"A cycle must be oriented as a flow"** (p. 155), in terms of ends: an orientation assigns to
every entry of a minimal cycle the end that it shares with the next entry, or to every entry the
end that it shares with the previous one. -/
theorem claim_10_4_flow_ends {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N : ℕ}
    {c : ZMod N → MatchVertex X} (hc : MinimalCycle (matchGraph X) c) {n : ZMod N → M ⊕ W}
    (h1 : ∀ a, IsEnd (c a) (n a)) (h2 : ∀ a, IsEnd (c (a + 1)) (n a))
    (h3 : ∀ a, n a ≠ n (a + 1)) : (∀ a, φ (c a) = n a) ∨ ∀ a, φ (c (a + 1)) = n a := by
  have hN : 0 < N := hc.2.1.1
  by_cases h : ∃ a, φ (c a) = n a
  · left
    obtain ⟨a, ha⟩ := h
    have : ∀ k : ℕ, φ (c (a + k)) = n (a + k) := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        have hk : a + ((k + 1 : ℕ) : ZMod N) = a + k + 1 := by push_cast; ring
        rw [hk]
        refine ((h2 (a + k)).eq_or_eq (h1 _) (h3 _) (hφ.2 _)).resolve_left fun h => ?_
        exact (hc.2.1.2 (a + k)).ne (hφ.1 (ih.trans h.symm))
    intro b
    obtain ⟨k, -, rfl⟩ := zmod_exists_add hN a b
    exact this k
  · right
    push Not at h
    intro a
    exact ((h2 a).eq_or_eq (h1 _) (h3 _) (hφ.2 _)).resolve_right (h _)

/-- After a reversal if necessary, a minimal cycle flows in the direction of increasing positions.
-/
theorem MinimalCycle.exists_flow {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N : ℕ}
    {c : ZMod N → MatchVertex X} (hc : MinimalCycle (matchGraph X) c) :
    ∃ (d : ZMod N → MatchVertex X) (n : ZMod N → M ⊕ W), Set.range d = Set.range c ∧
      (∀ a, φ (d a) = n a) ∧ (∀ a, IsEnd (d (a + 1)) (n a)) ∧ ∀ a, n a ≠ n (a + 1) := by
  obtain ⟨n, h1, h2, h3⟩ := hc.exists_nodes
  rcases claim_10_4_flow_ends hφ hc h1 h2 h3 with h | h
  · exact ⟨c, n, rfl, h, h2, h3⟩
  · refine ⟨fun a => c (-a), fun a => n (-a - 1), ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
    · exact (Equiv.neg (ZMod N)).surjective.range_comp c
    · have := h (-a - 1)
      rwa [sub_add_cancel] at this
    · have := h1 (-a - 1)
      change IsEnd (c (-(a + 1))) (n (-a - 1))
      rwa [show -a - 1 = -(a + 1) by ring] at this ⊢
    · have := h3 (-(a + 1) - 1)
      rw [sub_add_cancel, show -(a + 1) = -a - 1 by ring] at this
      change n (-a - 1) ≠ n (-(a + 1) - 1)
      rw [show -(a + 1) = -a - 1 by ring]
      exact this.symm

/-- `v` is entered from `u`: an entry with end `u` is assigned to `v`. -/
def FlowStep (φ : MatchVertex X → M ⊕ W) (u v : M ⊕ W) : Prop := ∃ p, φ p = v ∧ IsEnd p u

/-- The ends reached by the flow from the ends `n a` of a cycle. -/
def FlowReached (φ : MatchVertex X → M ⊕ W) {N : ℕ} (n : ZMod N → M ⊕ W) (v : M ⊕ W) : Prop :=
  ∃ a, Relation.ReflTransGen (FlowStep φ) (n a) v

/-- The flow out of a minimal cycle reaches, with one end of an entry, the other end too: it
spreads over the whole connected component. -/
theorem flowReached_closed {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N : ℕ}
    {d : ZMod N → MatchVertex X} {n : ZMod N → M ⊕ W} (h1 : ∀ a, φ (d a) = n a)
    (h2 : ∀ a, IsEnd (d (a + 1)) (n a)) (h3 : ∀ a, n a ≠ n (a + 1)) {p : MatchVertex X}
    {v w : M ⊕ W} (hv : FlowReached φ n v) (hpv : IsEnd p v) (hpw : IsEnd p w) :
    FlowReached φ n w := by
  by_cases hvw : v = w
  · exact hvw ▸ hv
  obtain ⟨a, ha⟩ := hv
  rcases hpv.eq_or_eq hpw hvw (hφ.2 p) with h | h
  · have key : ∀ v, Relation.ReflTransGen (FlowStep φ) (n a) v → ∀ p w, φ p = v → IsEnd p w →
        FlowReached φ n w := by
      intro v hv
      induction hv with
      | refl =>
        intro p w hp hw
        obtain rfl : p = d a := hφ.1 (hp.trans (h1 a).symm)
        have h4 := h2 (a - 1)
        have h5 := h3 (a - 1)
        rw [sub_add_cancel] at h4 h5
        rcases h4.eq_or_eq (hp ▸ hφ.2 (d a)) h5 hw with rfl | rfl
        · exact ⟨_, Relation.ReflTransGen.refl⟩
        · exact ⟨_, Relation.ReflTransGen.refl⟩
      | @tail b v hb hbv ih =>
        intro p w hp hw
        obtain ⟨q, hq, hqb⟩ := hbv
        obtain rfl : p = q := hφ.1 (hp.trans hq.symm)
        by_cases hbv' : b = v
        · exact ih p w (hp.trans hbv'.symm) hw
        · rcases hqb.eq_or_eq (hp ▸ hφ.2 p) hbv' hw with rfl | rfl
          · exact ⟨a, hb⟩
          · exact ⟨a, hb.tail ⟨p, hp, hqb⟩⟩
    exact key v ha p w h hpw
  · exact ⟨a, ha.tail ⟨p, h, hpv⟩⟩

/-- If the flow from one minimal cycle reaches another one, the two have a common end. -/
theorem exists_common_end {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N N' : ℕ}
    {n : ZMod N → M ⊕ W} {d' : ZMod N' → MatchVertex X} {n' : ZMod N' → M ⊕ W}
    (h1 : ∀ a, φ (d' a) = n' a) (h2 : ∀ a, IsEnd (d' (a + 1)) (n' a))
    (h3 : ∀ a, n' a ≠ n' (a + 1)) {b : ZMod N'} (hv : FlowReached φ n (n' b)) :
    ∃ a b, n a = n' b := by
  obtain ⟨a, ha⟩ := hv
  have key : ∀ v, Relation.ReflTransGen (FlowStep φ) (n a) v → ∀ b, v = n' b →
      ∃ a b, n a = n' b := by
    intro v hv
    induction hv with
    | refl => exact fun b hb => ⟨a, b, hb⟩
    | @tail u v _ huv ih =>
      rintro b rfl
      obtain ⟨q, hq, hqu⟩ := huv
      obtain rfl : q = d' b := hφ.1 (hq.trans (h1 b).symm)
      have h4 := h2 (b - 1)
      have h5 := h3 (b - 1)
      rw [sub_add_cancel] at h4 h5
      rcases h4.eq_or_eq (hq ▸ hφ.2 (d' b)) h5 hqu with h | h
      · exact ih _ h
      · exact ih _ h
  exact key _ ha b rfl

/-- Two flows with a common end run through the same entries. -/
theorem range_subset_of_common_end {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ)
    {N N' : ℕ} (hN : 0 < N) {d : ZMod N → MatchVertex X} {n : ZMod N → M ⊕ W}
    {d' : ZMod N' → MatchVertex X} {n' : ZMod N' → M ⊕ W} (h1 : ∀ a, φ (d a) = n a)
    (h2 : ∀ a, IsEnd (d (a + 1)) (n a)) (h3 : ∀ a, n a ≠ n (a + 1))
    (h1' : ∀ a, φ (d' a) = n' a) (h2' : ∀ a, IsEnd (d' (a + 1)) (n' a))
    (h3' : ∀ a, n' a ≠ n' (a + 1)) {a : ZMod N} {b : ZMod N'} (hab : n a = n' b) :
    Set.range d ⊆ Set.range d' := by
  have key : ∀ k : ℕ, n (a - k) = n' (b - k) := by
    intro k
    induction k with
    | zero => simpa using hab
    | succ k ih =>
      have hd : d (a - k) = d' (b - k) := hφ.1 (by rw [h1, h1', ih])
      have h4 := h2 (a - k - 1)
      have h5 := h3 (a - k - 1)
      have h4' := h2' (b - k - 1)
      have h5' := h3' (b - k - 1)
      rw [sub_add_cancel] at h4 h5 h4' h5'
      rw [← hd] at h4'
      rw [← ih] at h5'
      push_cast
      rw [← sub_sub, ← sub_sub]
      exact ((h4.eq_or_eq (h1 (a - k) ▸ hφ.2 _) h5 h4').resolve_right h5').symm
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, -, hk⟩ := zmod_exists_add hN x a
  refine ⟨b - k, hφ.1 ?_⟩
  rw [h1, h1', ← key k, hk]
  congr 1
  ring

/-- **Theorem 10.9, necessity**: under an orientation, two connected minimal cycles have the same
vertices. -/
theorem IsOrientation.range_eq {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N N' : ℕ}
    {c : ZMod N → MatchVertex X} {c' : ZMod N' → MatchVertex X}
    (hc : MinimalCycle (matchGraph X) c) (hc' : MinimalCycle (matchGraph X) c')
    (hcon : CyclesConnected (matchGraph X) c c') : Set.range c = Set.range c' := by
  obtain ⟨d, n, hr, h1, h2, h3⟩ := hc.exists_flow hφ
  obtain ⟨d', n', hr', h1', h2', h3'⟩ := hc'.exists_flow hφ
  obtain ⟨a, b, v, L, hv, h0, hL⟩ := hcon
  have hstart : ∀ w, IsEnd (v 0) w → FlowReached φ n w := by
    intro w hw
    obtain ⟨x, hx⟩ : v 0 ∈ Set.range d := by rw [hr, h0]; exact Set.mem_range_self a
    refine flowReached_closed hφ h1 h2 h3 (v := n x) ⟨x, Relation.ReflTransGen.refl⟩ ?_ hw
    rw [← hx, ← h1 x]
    exact hφ.2 _
  have hall : ∀ k ≤ L, ∀ w, IsEnd (v k) w → FlowReached φ n w := by
    intro k
    induction k with
    | zero => exact fun _ => hstart
    | succ k ih =>
      intro hk w hw
      obtain ⟨-, u, hu, hu'⟩ := matchGraph_adj_iff.1 (hv k (by omega))
      exact flowReached_closed hφ h1 h2 h3 (ih (by omega) u hu) hu' hw
  obtain ⟨y, hy⟩ : v L ∈ Set.range d' := by rw [hr', hL]; exact Set.mem_range_self b
  have hend := hall L le_rfl (n' y) (by rw [← hy, ← h1' y]; exact hφ.2 _)
  obtain ⟨x, y, hxy⟩ := exists_common_end hφ h1' h2' h3' hend
  rw [← hr, ← hr']
  exact Set.Subset.antisymm
    (range_subset_of_common_end hφ hc.2.1.1 h1 h2 h3 h1' h2' h3' hxy)
    (range_subset_of_common_end hφ hc'.2.1.1 h1' h2' h3' h1 h2 h3 hxy.symm)

end CE.Games
