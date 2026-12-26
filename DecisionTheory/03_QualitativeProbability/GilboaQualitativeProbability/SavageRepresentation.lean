/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.QualitativeBasics
import GilboaQualitativeProbability.UltrafilterDensity

/-!
# Savage's representation of a qualitative probability

Gilboa, Section 11.7, pp. 158-160. A relation on all subsets of `S` is a qualitative probability
that satisfies the event form of P6 iff it is represented by a finitely additive probability that is
non-atomic (every event has parts of every proportion). The probability is unique.

The book gives the strategy only. The proof here is complete and goes as follows.

1. There is a decreasing sequence of events `E n`, none of them null, each at most as likely as what
   is left of the previous one (`exists_halving_seq`). Every event that is not null is eventually
   more likely than `E n`, because finitely many events less likely than it cover `S`.
2. A squeeze between two sequences of events gives an intermediate value theorem: if `A ≿ B` then
   `A` has a part equivalent to `B` (`exists_equiv_part`).
3. `packNumber r E A` counts how many disjoint events at least as likely as `E` fit into `A`. It is
   additive up to an error of one. The probability of `A` is the limit of
   `packNumber r (E n) A / packNumber r (E n) S` along an ultrafilter.
4. P6 makes the comparison strict where the relation is strict, and gives non-atomicity.

The equivalent halves, the partitions into `2 ^ n` equivalent events and the bounds `k / 2 ^ n` of
the book's outline are proved in `RepresentationStrategy`.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory Filter Topology

variable {S : Type*} {r : Set S → Set S → Prop}

/-! ### Counting disjoint copies -/

/-- `n` disjoint events, each at least as likely as `E`, fit into `A`. -/
def Packs (r : Set S → Set S → Prop) (E : Set S) : ℕ → Set S → Prop
  | 0, _ => True
  | n + 1, A => ∃ X ⊆ A, r X E ∧ Packs r E n (A \ X)

/-- `A` is covered by `n` events, each at most as likely as `E`. -/
def CoveredBy (r : Set S → Set S → Prop) (E : Set S) : ℕ → Set S → Prop
  | 0, A => A = ∅
  | n + 1, A => ∃ X ⊆ A, r E X ∧ CoveredBy r E n (A \ X)

theorem Packs.of_succ {E : Set S} {n : ℕ} : ∀ {A : Set S}, Packs r E (n + 1) A → Packs r E n A := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    rintro A ⟨X, hX, hr, h⟩
    exact ⟨X, hX, hr, ih h⟩

theorem Packs.of_le {E : Set S} {m n : ℕ} (hmn : m ≤ n) {A : Set S} (h : Packs r E n A) :
    Packs r E m A := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.of_succ

theorem Packs.subset {E : Set S} {n : ℕ} : ∀ {A B : Set S}, Packs r E n A → A ⊆ B →
    Packs r E n B := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rintro A B ⟨X, hX, hr, h⟩ hs
    exact ⟨X, hX.trans hs, hr, ih h (Set.sdiff_subset_sdiff_left hs)⟩

/-- Copies in disjoint events add up. -/
theorem Packs.union {E : Set S} {m n : ℕ} : ∀ {A B : Set S}, Packs r E m A → Packs r E n B →
    Disjoint A B → Packs r E (m + n) (A ∪ B) := by
  induction m with
  | zero =>
    intro A B _ h _
    rw [Nat.zero_add]
    exact h.subset Set.subset_union_right
  | succ m ih =>
    rintro A B ⟨X, hX, hr, h⟩ hB hd
    rw [Nat.succ_add]
    refine ⟨X, hX.trans Set.subset_union_left, hr, ?_⟩
    have e : (A ∪ B) \ X = A \ X ∪ B := by
      rw [Set.union_sdiff_distrib, (hd.mono_left hX).symm.sdiff_eq_left]
    rw [e]
    exact ih h hB (hd.mono_left Set.sdiff_subset)

theorem CoveredBy.of_iUnion (h : IsQualitativeProb Set.univ r) {E : Set S} {n : ℕ} :
    ∀ P : Fin n → Set S, (∀ i, r E (P i)) → CoveredBy r E n (⋃ i, P i) := by
  induction n with
  | zero => exact fun P _ => Set.iUnion_of_empty P
  | succ n ih =>
    intro P hP
    refine ⟨P 0, Set.subset_iUnion P 0, hP 0, ?_⟩
    have : (⋃ i, P i) \ P 0 = ⋃ i : Fin n, P i.succ \ P 0 := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, Fin.exists_fin_succ]
      tauto
    rw [this]
    exact ih _ fun i => h.tr (hP _) (h.mono Set.sdiff_subset)

/-- `n` copies of `E` are at least as likely as `n` events no more likely than `E`. -/
theorem Packs.ge_coveredBy (h : IsQualitativeProb Set.univ r) {E : Set S} {n : ℕ} :
    ∀ {A B : Set S}, Packs r E n A → CoveredBy r E n B → r A B := by
  induction n with
  | zero =>
    intro A B _ hB
    rw [show B = ∅ from hB]
    exact h.nonneg A (Set.mem_univ _)
  | succ n ih =>
    rintro A B ⟨X, hX, hr, hA⟩ ⟨Y, hY, hs, hB⟩
    have := h.add (h.tr hr hs) (ih hA hB) Set.disjoint_sdiff_right
    rwa [Set.union_sdiff_cancel hX, Set.union_sdiff_cancel hY] at this

/-- If `n` events no more likely than `E` cover `S`, then `n + 1` copies of `E` do not fit. -/
theorem not_packs_of_coveredBy (h : IsQualitativeProb Set.univ r) {E : Set S} (hE : ¬ r ∅ E)
    {n : ℕ} (hc : CoveredBy r E n Set.univ) (A : Set S) : ¬ Packs r E (n + 1) A := by
  rintro ⟨X, hX, hr, hA⟩
  have h1 := hA.ge_coveredBy h hc
  have h2 : ¬ r (∅ ∪ A \ X) (X ∪ A \ X) := fun h3 =>
    hE (h.tr ((h.can (Set.empty_disjoint _) Set.disjoint_sdiff_right).2 h3) hr)
  rw [Set.empty_union] at h2
  exact h2 (h.tr h1 (h.mono (Set.subset_univ _)))

/-! ### Small events -/

/-- An event that is not null splits into two parts, the smaller of which is not null. -/
theorem exists_half (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {A : Set S}
    (hA : ¬ r ∅ A) : ∃ X, ¬ r ∅ X ∧ X ⊆ A ∧ r (A \ X) X := by
  obtain ⟨n, P, hP, hlt⟩ := hf A (h.strict_iff.2 hA)
  have hex : ∃ i, ¬ r ∅ (A ∩ P i) := by
    by_contra! hno
    have := h.null_iUnion _ hno
    rw [← Set.inter_iUnion, hP.iUnion_eq, Set.inter_univ] at this
    exact hA this
  obtain ⟨i, hi⟩ := hex
  have hY : ¬ r ∅ (A \ (A ∩ P i)) := by
    intro h0
    have h1 := h.add (h.mono (Set.inter_subset_right (s := A) (t := P i))) h0
      (Set.disjoint_empty _)
    rw [Set.union_sdiff_cancel Set.inter_subset_left, Set.union_empty] at h1
    exact (hlt i).2 h1
  rcases h.tot (A \ (A ∩ P i)) (A ∩ P i) with hle | hle
  · exact ⟨_, hi, Set.inter_subset_left, hle⟩
  · refine ⟨_, hY, Set.sdiff_subset, ?_⟩
    rwa [Set.sdiff_sdiff_cancel_left Set.inter_subset_left]

/-- A decreasing sequence of events, none null, each at most as likely as the rest of the previous
one. -/
theorem exists_halving_seq (h : IsQualitativeProb Set.univ r) (hf : IsFine r) :
    ∃ E : ℕ → Set S, E 0 = Set.univ ∧ (∀ n, ¬ r ∅ (E n)) ∧ (∀ n, E (n + 1) ⊆ E n) ∧
      ∀ n, r (E n \ E (n + 1)) (E (n + 1)) := by
  obtain ⟨E, h0, hE⟩ := exists_seq_of_step (p := fun A : Set S => ¬ r ∅ A)
    (q := fun A X => X ⊆ A ∧ r (A \ X) X) Set.univ h.not_null_univ
    fun A hA => (exists_half h hf hA).imp fun X hX => ⟨hX.1, hX.2⟩
  exact ⟨E, h0, fun n => (hE n).1, fun n => (hE n).2.1, fun n => (hE n).2.2⟩

/-- In a halving sequence the first event contains `n` copies of the `n`-th. -/
theorem packs_of_halving (h : IsQualitativeProb Set.univ r) {E : ℕ → Set S}
    (hs : ∀ n, E (n + 1) ⊆ E n) (hr : ∀ n, r (E n \ E (n + 1)) (E (n + 1))) (n : ℕ) :
    Packs r (E n) n (E 0) := by
  have hm : Antitone E := antitone_nat_of_succ_le hs
  have key : ∀ j i, Packs r (E (i + j)) j (E i) := by
    intro j
    induction j with
    | zero => exact fun _ => trivial
    | succ j ih =>
      intro i
      refine ⟨E i \ E (i + 1), Set.sdiff_subset, h.tr (hr i) (h.mono (hm (by omega))), ?_⟩
      rw [Set.sdiff_sdiff_cancel_left (hs i)]
      have := ih (i + 1)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this
  simpa using key n 0

/-- Every event that is not null is eventually more likely than the halving sequence. -/
theorem exists_halving_lt (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {E : ℕ → Set S}
    (hs : ∀ n, E (n + 1) ⊆ E n) (hr : ∀ n, r (E n \ E (n + 1)) (E (n + 1))) {F : Set S}
    (hF : ¬ r ∅ F) : ∃ n, r F (E n) := by
  by_contra! hno
  obtain ⟨m, P, hP, hlt⟩ := hf F (h.strict_iff.2 hF)
  have hc := CoveredBy.of_iUnion h P fun i => (hlt i).1
  rw [hP.iUnion_eq] at hc
  have mono : ∀ k (A : Set S), Packs r (E (m + 1)) k A → Packs r F k A := by
    intro k
    induction k with
    | zero => exact fun _ _ => trivial
    | succ k ih =>
      rintro A ⟨X, hX, hrX, hA⟩
      exact ⟨X, hX, h.tr hrX (h.of_not (hno _)), ih _ hA⟩
  exact not_packs_of_coveredBy h hF hc _ (mono _ _ (packs_of_halving h hs hr (m + 1)))

/-! ### The squeeze -/

/-- One step: the gap between a "low" event and a "high" event can be made as small as any event
that is not null. -/
theorem squeeze_step (h : IsQualitativeProb Set.univ r) {lo hi : Set S → Prop} {A F : Set S}
    (hlh : ∀ X, X ⊆ A → lo X ∨ hi X) (hF : ¬ r ∅ F) {n : ℕ} :
    ∀ (P : Fin n → Set S), (∀ i, r F (P i)) → ∀ L U : Set S, L ⊆ U → U ⊆ A → lo L → hi U →
      U ⊆ L ∪ ⋃ i, P i →
      ∃ L' U', L ⊆ L' ∧ L' ⊆ U' ∧ U' ⊆ U ∧ lo L' ∧ hi U' ∧ r F (U' \ L') := by
  induction n with
  | zero =>
    intro P _ L U hLU _ hl hh hs
    rw [Set.iUnion_of_empty, Set.union_empty] at hs
    refine ⟨L, U, subset_rfl, hLU, subset_rfl, hl, hh, ?_⟩
    rw [Set.sdiff_eq_empty.2 hs]
    exact h.of_not hF
  | succ n ih =>
    intro P hP L U hLU hUA hl hh hs
    have hX : L ∪ U ∩ P 0 ⊆ U := Set.union_subset hLU Set.inter_subset_left
    rcases hlh _ (hX.trans hUA) with hlX | hhX
    · obtain ⟨L', U', h1, h2, h3, h4⟩ := ih (fun i => P i.succ) (fun i => hP _) _ U hX hUA hlX hh
        (by
          intro x hx
          rcases hs hx with hx' | hx'
          · exact Or.inl (Or.inl hx')
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx'
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact Or.inl (Or.inr ⟨hx, hi⟩)
            · exact Or.inr (Set.mem_iUnion.2 ⟨j, hi⟩))
      exact ⟨L', U', Set.subset_union_left.trans h1, h2, h3, h4⟩
    · refine ⟨L, L ∪ U ∩ P 0, subset_rfl, Set.subset_union_left, hX, hl, hhX, ?_⟩
      refine h.tr (hP 0) (h.mono ?_)
      rintro x ⟨hx | hx, hn⟩
      · exact (hn hx).elim
      · exact hx.2

/-- **Squeeze.** If every part of `A` is "low" or "high", `∅` is low and `A` is high, then some part
`M` of `A` lies between a low event and a high event whose difference is as small as desired. -/
theorem exists_squeeze (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {lo hi : Set S → Prop}
    {A : Set S} (hlh : ∀ X, X ⊆ A → lo X ∨ hi X) (h0 : lo ∅) (h1 : hi A) :
    ∃ M ⊆ A, ∀ F, ¬ r ∅ F → ∃ L U, L ⊆ M ∧ M ⊆ U ∧ U ⊆ A ∧ lo L ∧ hi U ∧ r F (U \ L) := by
  obtain ⟨E, -, hE, hs, hr⟩ := exists_halving_seq h hf
  obtain ⟨f, hf0, hfn⟩ := exists_seq_of_step
    (p := fun x : ℕ × Set S × Set S => x.2.1 ⊆ x.2.2 ∧ x.2.2 ⊆ A ∧ lo x.2.1 ∧ hi x.2.2)
    (q := fun x y => y.1 = x.1 + 1 ∧ x.2.1 ⊆ y.2.1 ∧ y.2.2 ⊆ x.2.2 ∧ r (E x.1) (y.2.2 \ y.2.1))
    (0, ∅, A) ⟨Set.empty_subset _, subset_rfl, h0, h1⟩ (by
      rintro ⟨n, L, U⟩ ⟨hLU, hUA, hl, hh⟩
      obtain ⟨m, P, hP, hlt⟩ := hf (E n) (h.strict_iff.2 (hE n))
      obtain ⟨L', U', h1, h2, h3, h4, h5, h6⟩ := squeeze_step h hlh (hE n) P
        (fun i => (hlt i).1) L U hLU hUA hl hh (by
          rw [hP.iUnion_eq, Set.union_univ]
          exact Set.subset_univ _)
      exact ⟨(n + 1, L', U'), ⟨h2, h3.trans hUA, h4, h5⟩, rfl, h1, h3, h6⟩)
  have hidx : ∀ n, (f n).1 = n := by
    intro n
    induction n with
    | zero => rw [hf0]
    | succ n ih => rw [(hfn n).2.1, ih]
  have hLm : Monotone fun n => (f n).2.1 := monotone_nat_of_le_succ fun n => (hfn n).2.2.1
  have hUm : Antitone fun n => (f n).2.2 := antitone_nat_of_succ_le fun n => (hfn n).2.2.2.1
  have hMU : ∀ n, ⋃ k, (f k).2.1 ⊆ (f n).2.2 := by
    intro n x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    exact hUm (le_max_right k n) ((hfn (max k n)).1.1 (hLm (le_max_left k n) hk))
  refine ⟨⋃ n, (f n).2.1, (hMU 0).trans (hfn 0).1.2.1, fun F hF => ?_⟩
  obtain ⟨n, hn⟩ := exists_halving_lt h hf hs hr hF
  refine ⟨(f (n + 1)).2.1, (f (n + 1)).2.2, Set.subset_iUnion (fun n => (f n).2.1) (n + 1),
    hMU (n + 1), (hfn (n + 1)).1.2.1, (hfn (n + 1)).1.2.2.1, (hfn (n + 1)).1.2.2.2, ?_⟩
  have := (hfn n).2.2.2.2
  rw [hidx] at this
  exact h.tr hn this

/-- **Intermediate values.** Under P6', if `A ≿ B` then some part of `A` is equivalent to `B`. -/
theorem exists_equiv_part (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {A B : Set S}
    (hAB : r A B) : ∃ X ⊆ A, IndiffPart r X B := by
  obtain ⟨M, hMA, hM⟩ := exists_squeeze h (IsQualitativeProb.fine_of_smallAdditions hs)
    (lo := fun X => r B X) (hi := fun X => r X B) (A := A) (fun X _ => h.tot B X)
    (h.nonneg B (Set.mem_univ _)) hAB
  refine ⟨M, hMA, ?_, ?_⟩
  · by_contra hn
    obtain ⟨H, hH, hd, hlt⟩ := h.exists_gap hs hn
    obtain ⟨L, U, hLM, -, -, -, hU, hD⟩ := hM H hH
    refine hlt (h.tr (h.tr (h.add (h.refl M) hD hd) (h.mono ?_)) hU)
    exact fun x hx => or_iff_not_imp_left.2 fun hxM => ⟨hx, fun hxL => hxM (hLM hxL)⟩
  · by_contra hn
    obtain ⟨H, hH, hd, hlt⟩ := h.exists_gap hs hn
    obtain ⟨L, U, -, hMU, -, hL, -, hD⟩ := hM H hH
    refine hlt (h.tr (h.add hL hD hd) (h.mono ?_))
    exact fun x hx => or_iff_not_imp_left.2 fun hxL => ⟨hMU hx, hxL⟩

/-! ### The number of copies -/

/-- If `B ≿ A` then `B` has room for as many copies as `A`. -/
theorem Packs.of_ge (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E : Set S} {n : ℕ} :
    ∀ {A B : Set S}, Packs r E n A → r B A → Packs r E n B := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rintro A B ⟨X, hX, hr, hA⟩ hBA
    obtain ⟨Y, hY, hYX⟩ := exists_equiv_part h hs (h.tr hBA (h.mono hX))
    exact ⟨Y, hY, h.tr hYX.1 hr, ih hA (h.sub hY hX hBA hYX.2)⟩

/-- Removing an event no more likely than `E` costs at most one copy. -/
theorem Packs.remove (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E A X : Set S}
    {n : ℕ} (hA : Packs r E (n + 1) A) (hX : X ⊆ A) (hr : r E X) : Packs r E n (A \ X) := by
  obtain ⟨Y, hY, hYE, hAY⟩ := hA
  exact hAY.of_ge h hs (h.sub hX hY (h.refl A) (h.tr hYE hr))

/-- The number of copies is subadditive up to an error of one. -/
theorem packs_union_le (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E B : Set S}
    {j : ℕ} : ∀ {k m : ℕ} {A : Set S}, Disjoint A B → ¬ Packs r E (j + 1) A →
      ¬ Packs r E (k + 1) B → Packs r E m (A ∪ B) → m ≤ j + k + 1 := by
  induction j with
  | zero =>
    intro k m A hd hA hB hm
    rcases m with _ | m
    · omega
    · have h1 : r E A := h.of_not fun h2 => hA ⟨A, subset_rfl, h2, trivial⟩
      have h2 := hm.remove h hs Set.subset_union_left h1
      rw [Set.union_sdiff_left, hd.symm.sdiff_eq_left] at h2
      by_contra hlt
      exact hB (h2.of_le (by omega))
  | succ j ih =>
    intro k m A hd hA hB hm
    by_cases h1 : Packs r E (j + 1) A
    · rcases m with _ | m
      · omega
      · obtain ⟨X, hX, hXE, -⟩ := h1
        obtain ⟨Y, hY, hYE⟩ := exists_equiv_part h hs (h.tr (h.mono hX) hXE)
        have h2 := hm.remove h hs (hY.trans Set.subset_union_left) hYE.2
        rw [Set.union_sdiff_distrib, (hd.mono_left hY).symm.sdiff_eq_left] at h2
        have := ih (hd.mono_left Set.sdiff_subset) (fun h3 => hA ⟨Y, hY, hYE.1, h3⟩) hB h2
        omega
    · have := ih hd h1 hB hm
      omega

/-- The largest number of disjoint events at least as likely as `E` that fit into `A`. -/
noncomputable def packNumber (r : Set S → Set S → Prop) (E A : Set S) : ℕ :=
  sSup {k | Packs r E k A}

/-- For an event `E` that is not null the number of copies is bounded. -/
theorem packs_bddAbove (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {E : Set S}
    (hE : ¬ r ∅ E) (A : Set S) : BddAbove {k | Packs r E k A} := by
  obtain ⟨m, P, hP, hlt⟩ := hf E (h.strict_iff.2 hE)
  have hc := CoveredBy.of_iUnion h P fun i => (hlt i).1
  rw [hP.iUnion_eq] at hc
  refine ⟨m, fun k hk => ?_⟩
  by_contra hlt
  exact not_packs_of_coveredBy h hE hc A (Packs.of_le (by omega) hk)

theorem le_packNumber (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {E : Set S}
    (hE : ¬ r ∅ E) {A : Set S} {k : ℕ} : k ≤ packNumber r E A ↔ Packs r E k A := by
  have hb := packs_bddAbove h hf hE A
  constructor
  · intro hk
    exact Packs.of_le hk (Nat.sSup_mem (s := {k | Packs r E k A}) ⟨0, trivial⟩ hb)
  · exact fun hk => le_csSup hb hk

theorem packNumber_add_le (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {E : Set S}
    (hE : ¬ r ∅ E) {A B : Set S} (hd : Disjoint A B) :
    packNumber r E A + packNumber r E B ≤ packNumber r E (A ∪ B) := by
  rw [le_packNumber h hf hE]
  exact ((le_packNumber h hf hE).1 le_rfl).union ((le_packNumber h hf hE).1 le_rfl) hd

theorem packNumber_union_le (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E : Set S}
    (hE : ¬ r ∅ E) {A B : Set S} (hd : Disjoint A B) :
    packNumber r E (A ∪ B) ≤ packNumber r E A + packNumber r E B + 1 := by
  have hf := IsQualitativeProb.fine_of_smallAdditions hs
  refine packs_union_le h hs hd ?_ ?_ ((le_packNumber h hf hE).1 le_rfl)
  · rw [← le_packNumber h hf hE]
    omega
  · rw [← le_packNumber h hf hE]
    omega

theorem packNumber_mono (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E : Set S}
    (hE : ¬ r ∅ E) {A B : Set S} (hAB : r A B) : packNumber r E B ≤ packNumber r E A := by
  have hf := IsQualitativeProb.fine_of_smallAdditions hs
  rw [le_packNumber h hf hE]
  exact ((le_packNumber h hf hE).1 le_rfl).of_ge h hs hAB

/-! ### Existence -/

/-- **An almost agreeing probability exists** under P6' (Gilboa, p. 160, (21)). -/
theorem exists_almostAgrees (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) :
    ∃ μ, IsFiniteProb Set.univ μ ∧ AlmostAgrees Set.univ r μ := by
  have hf := IsQualitativeProb.fine_of_smallAdditions hs
  obtain ⟨E, h0, hE, hsub, hr⟩ := exists_halving_seq h hf
  let c : ℕ → Set S → ℕ := fun n A => packNumber r (E n) A
  let q : Set S → ℕ → ℝ := fun A n => (c n A : ℝ) / c n Set.univ
  have hcu : ∀ n, n ≤ c n Set.univ := fun n => by
    rw [le_packNumber h hf (hE n), ← h0]
    exact packs_of_halving h hsub hr n
  have hq : ∀ A n, q A n ∈ Set.Icc (0 : ℝ) 1 := fun A n =>
    ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 (packNumber_mono h hs (hE n)
      (h.mono (Set.subset_univ A)))) (Nat.cast_nonneg _)⟩
  have ht : ∀ A, Tendsto (q A) (hyperfilter ℕ : Filter ℕ) (𝓝 (ultraLim (q A))) := fun A =>
    tendsto_ultraLim (hq A)
  refine ⟨fun A => ultraLim (q A), ⟨fun A _ => ge_of_tendsto' (ht A) fun n => (hq A n).1,
    fun A _ B _ hd => ?_, ?_⟩, fun A _ B _ hAB => ?_⟩
  · have h1 := (ht (A ∪ B)).sub ((ht A).add (ht B))
    have h2 : Tendsto (fun n => q (A ∪ B) n - (q A n + q B n)) (hyperfilter ℕ : Filter ℕ)
        (𝓝 0) := by
      refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
      refine squeeze_zero' (g := fun n : ℕ => 1 / (n : ℝ)) ?_ ?_
        tendsto_one_div_atTop_nhds_zero_nat
      all_goals
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hc0 : (0 : ℝ) < c n Set.univ := by exact_mod_cast hn.trans_le (hcu n)
        have hle : ((c n A : ℝ) + c n B) ≤ c n (A ∪ B) := by
          exact_mod_cast packNumber_add_le h hf (hE n) hd
        have hge : (c n (A ∪ B) : ℝ) ≤ c n A + c n B + 1 := by
          exact_mod_cast packNumber_union_le h hs (hE n) hd
        have e : q (A ∪ B) n - (q A n + q B n) =
            (c n (A ∪ B) - (c n A + c n B)) / c n Set.univ := by
          change (_ / _ : ℝ) - (_ / _ + _ / _) = _
          ring
        rw [e]
      · exact div_nonneg (by linarith) hc0.le
      · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        have hcn : (n : ℝ) ≤ c n Set.univ := by exact_mod_cast hcu n
        exact div_le_div₀ zero_le_one (by linarith) hnr hcn
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  · refine ultraLim_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hc0 : (0 : ℝ) < c n Set.univ := by exact_mod_cast hn.trans_le (hcu n)
    exact (div_self hc0.ne').symm
  · refine le_of_tendsto_of_tendsto' (ht B) (ht A) fun n => ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (packNumber_mono h hs (hE n) hAB))
      (Nat.cast_nonneg _)

/-! ### From almost agreement to representation -/

/-- Under fineness an almost agreeing probability gives a positive value to every event that is not
null. -/
theorem AlmostAgrees.pos (hf : IsFine r) {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (ha : AlmostAgrees Set.univ r μ) {H : Set S} (hH : StrictPart r H ∅) : 0 < μ H := by
  obtain ⟨n, P, hP, hlt⟩ := hf H hH
  have h1 := hμ.iUnion isSetAlgebra_univ P (fun _ => Set.mem_univ _) hP.disjoint
  rw [hP.iUnion_eq, hμ.univ_eq] at h1
  refine lt_of_le_of_ne (hμ.nonneg H (Set.mem_univ _)) fun h0 => ?_
  have h2 : ∑ i, μ (P i) ≤ 0 := Finset.sum_nonpos fun i _ => by
    rw [h0]
    exact ha H (Set.mem_univ _) (P i) (Set.mem_univ _) (hlt i).1
  linarith

/-- **The converse of (21)** (Gilboa, p. 160): under P6 a finitely additive probability with
`B ≿ C → μ B ≥ μ C` also satisfies `B ≻ C → μ B > μ C`. The second inequality is misprinted in the
draft as `μ(B) > μ(B)`. -/
theorem claim_11_7_strict_agreement (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ) (ha : AlmostAgrees Set.univ r μ) {B C : Set S}
    (hBC : StrictPart r B C) : μ C < μ B := by
  obtain ⟨H, hH, hd, hlt⟩ := h.exists_gap hs hBC.2
  have h1 := ha.pos (IsQualitativeProb.fine_of_smallAdditions hs) hμ (h.strict_iff.2 hH)
  have h2 := ha B (Set.mem_univ _) (C ∪ H) (Set.mem_univ _) (h.of_not hlt)
  rw [hμ.add C (Set.mem_univ _) H (Set.mem_univ _) hd] at h2
  linarith

/-- Under P6 almost agreement, (21), is already representation, (20) (Gilboa, p. 160). -/
theorem claim_11_7_almostAgrees_represents (h : IsQualitativeProb Set.univ r)
    (hs : SmallAdditions r) {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (ha : AlmostAgrees Set.univ r μ) : RepresentsEvents Set.univ r μ :=
  (representsEvents_iff h.complete).2
    ⟨ha, fun _ _ _ _ hBC => claim_11_7_strict_agreement h hs hμ ha hBC⟩

/-- Under fineness every almost agreeing probability is non-atomic. -/
theorem AlmostAgrees.isNonAtomic (h : IsQualitativeProb Set.univ r) (hf : IsFine r)
    {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ) (ha : AlmostAgrees Set.univ r μ) :
    IsNonAtomic Set.univ μ := by
  rw [nonAtomic_iff_smallPartitions hμ isSigmaAlgebra_univ]
  intro ε hε
  obtain ⟨E, h0, hE, hsub, hr⟩ := exists_halving_seq h hf
  have key : ∀ (F : Set S) (n : ℕ) (A : Set S), Packs r F n A → n * μ F ≤ μ A := by
    intro F n
    induction n with
    | zero =>
      intro A _
      simpa using hμ.nonneg A (Set.mem_univ _)
    | succ n ih =>
      rintro A ⟨X, hX, hXF, hA⟩
      have h1 := ih _ hA
      have h2 := ha X (Set.mem_univ _) F (Set.mem_univ _) hXF
      rw [hμ.sdiff isSetAlgebra_univ (Set.mem_univ _) (Set.mem_univ _) hX] at h1
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h1 := key _ _ _ (packs_of_halving h hsub hr (n + 1))
  rw [h0, hμ.univ_eq] at h1
  have h2 : μ (E (n + 1)) ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast at h1
    linarith
  obtain ⟨m, P, hP, hlt⟩ := hf (E (n + 1)) (h.strict_iff.2 (hE (n + 1)))
  exact ⟨m, P, fun _ => Set.mem_univ _, hP, fun i =>
    ((ha _ (Set.mem_univ _) _ (Set.mem_univ _) (hlt i).1).trans h2).trans_lt hn⟩

/-! ### Uniqueness -/

/-- A finitely additive probability that weakly preserves the strict comparisons of a non-atomic one
is equal to it. -/
theorem IsNonAtomic.eq_of_weakly_monotone {𝒜 : Set (Set S)} (hσ : IsSetAlgebra 𝒜) {μ ν : Set S → ℝ}
    (hμ : IsFiniteProb 𝒜 μ) (hn : IsNonAtomic 𝒜 μ) (hν : IsFiniteProb 𝒜 ν)
    (hm : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, μ B < μ A → ν B ≤ ν A) : ∀ A ∈ 𝒜, ν A = μ A := by
  have small : ∀ (n : ℕ) (A : Set S), A ∈ 𝒜 → 0 < n → μ A < 1 / n → ν A ≤ 1 / n := by
    intro n A hA hn0 hlt
    obtain ⟨P, hP, hpart, hw⟩ := hn.exists_uniform_partition hμ hσ hn0
    have h1 := hν.iUnion hσ P hP hpart.disjoint
    rw [hpart.iUnion_eq, hν.univ_eq] at h1
    have h2 : ∑ _i : Fin n, ν A ≤ ∑ i, ν (P i) := Finset.sum_le_sum fun i _ =>
      hm _ (hP i) _ hA (by rw [hw]; exact hlt)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← h1] at h2
    rw [le_div_iff₀ (by exact_mod_cast hn0)]
    linarith
  have key : ∀ A ∈ 𝒜, ν A ≤ μ A := by
    intro A hA
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hlt⟩ := exists_nat_one_div_lt hε
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    -- cut `A` into `k` events of probability below `1 / (n + 1)`, where `k / (n + 1)` is near `μ A`
    let k := ⌊μ A * (n + 1 : ℕ)⌋₊
    have hk1 : (k : ℝ) ≤ μ A * (n + 1 : ℕ) :=
      Nat.floor_le (mul_nonneg (hμ.nonneg A hA) hn1.le)
    have hk2 : μ A * (n + 1 : ℕ) < k + 1 := Nat.lt_floor_add_one _
    obtain ⟨P, hP, hd, hU, hw⟩ := hn.exists_partition hμ hσ k hA (fun _ => μ A / (k + 1))
      (fun _ => div_nonneg (hμ.nonneg A hA) (by positivity)) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp)
    have h1 := hν.iUnion hσ P hP hd
    rw [hU] at h1
    have h2 : ∑ i, ν (P i) ≤ ∑ _i : Fin (k + 1), 1 / ((n + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum fun i _ => small (n + 1) _ (hP i) n.succ_pos (by
        rw [hw, div_lt_div_iff₀ (by positivity) hn1]
        linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ≤ μ A + 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [mul_one_div, div_le_iff₀ hn1, add_mul, div_mul_cancel₀ _ hn1.ne']
      push_cast at hk1 ⊢
      linarith
    push_cast at h2 h3
    linarith
  intro A hA
  have h1 := key A hA
  have h2 := key Aᶜ (hσ.compl_mem hA)
  rw [hν.compl hσ hA, hμ.compl hσ hA] at h2
  linarith

/-- Two finitely additive probabilities that represent the same relation are equal if one of them is
non-atomic. -/
theorem representsEvents_unique {𝒜 : Set (Set S)} (hσ : IsSetAlgebra 𝒜) {μ ν : Set S → ℝ}
    (hμ : IsFiniteProb 𝒜 μ) (hn : IsNonAtomic 𝒜 μ) (hr : RepresentsEvents 𝒜 r μ)
    (hν : IsFiniteProb 𝒜 ν) (ha : AlmostAgrees 𝒜 r ν) : ∀ A ∈ 𝒜, ν A = μ A :=
  hn.eq_of_weakly_monotone hσ hμ hν fun A hA B hB hlt => ha A hA B hB ((hr A hA B hB).2 hlt.le)

/-! ### The theorem -/

/-- **The relation of a non-atomic probability satisfies P6** in its event form. -/
theorem smallChanges_of_represents {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (hn : IsNonAtomic Set.univ μ) (hr : RepresentsEvents Set.univ r μ) : SmallChanges r := by
  have q := claim_11_7_conditions_necessary isSetAlgebra_univ hμ hr
  intro B C hBC
  have hlt : μ C < μ B := not_le.1 fun hle =>
    hBC.2 ((hr _ (Set.mem_univ _) _ (Set.mem_univ _)).2 hle)
  obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions hμ isSetAlgebra_univ (μ B - μ C) (sub_pos.2 hlt)
  refine ⟨n, P, hP, fun i => ⟨q.strict_iff.2 ?_, q.strict_iff.2 ?_⟩⟩
  · rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _), not_le]
    linarith [hs i, hμ.union_le isSetAlgebra_univ (Set.mem_univ C) (Set.mem_univ (P i))]
  · rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _), not_le]
    have h1 := hμ.sdiff_add_inter isSetAlgebra_univ (Set.mem_univ B) (Set.mem_univ (P i))
    have h2 := hμ.mono isSetAlgebra_univ (Set.mem_univ (B ∩ P i)) (Set.mem_univ (P i))
      Set.inter_subset_right
    linarith [hs i]

/-- **Savage's representation theorem for events** (Gilboa, pp. 159-160). A qualitative probability
on all subsets of `S` that satisfies the event form of P6 is represented by exactly one finitely
additive probability, and this probability is non-atomic: every event has parts of every
proportion. -/
theorem claim_11_7_representation (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) :
    ∃ μ, (IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ) ∧ IsNonAtomic Set.univ μ ∧
      ∀ ν, IsFiniteProb Set.univ ν → AlmostAgrees Set.univ r ν → ν = μ := by
  obtain ⟨μ, hμ, ha⟩ := exists_almostAgrees h hs
  have hr := claim_11_7_almostAgrees_represents h hs hμ ha
  have hn := ha.isNonAtomic h (IsQualitativeProb.fine_of_smallAdditions hs) hμ
  exact ⟨μ, ⟨hμ, hr⟩, hn, fun ν hν haν =>
    funext fun A => representsEvents_unique isSetAlgebra_univ hμ hn hr hν haν A (Set.mem_univ _)⟩

/-- The two event forms of P6 are equivalent for a qualitative probability on all subsets. -/
theorem smallChanges_iff_smallAdditions (h : IsQualitativeProb Set.univ r) :
    SmallChanges r ↔ SmallAdditions r := by
  constructor
  · intro hs B C hBC
    obtain ⟨n, P, hP, hi⟩ := hs B C hBC
    exact ⟨n, P, hP, fun i => (hi i).1⟩
  · intro hs
    obtain ⟨μ, ⟨hμ, hr⟩, hn, -⟩ := claim_11_7_representation h hs
    exact smallChanges_of_represents hμ hn hr

/-- **Characterization** (Gilboa, pp. 158-160): de Finetti's conditions and the event form of P6 are
necessary and sufficient for representation by a non-atomic finitely additive probability on all
subsets of `S`; and then the probability is unique. -/
theorem claim_11_7_representation_iff :
    (IsQualitativeProb Set.univ r ∧ SmallChanges r) ↔
      ∃! μ, IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧ RepresentsEvents Set.univ r μ := by
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨μ, ⟨hμ, hr⟩, hn, hu⟩ :=
      claim_11_7_representation h ((smallChanges_iff_smallAdditions h).1 hs)
    exact ⟨μ, ⟨hμ, hn, hr⟩, fun ν hν => hu ν hν.1 fun A hA B hB => (hν.2.2 A hA B hB).1⟩
  · rintro ⟨μ, ⟨hμ, hn, hr⟩, -⟩
    exact ⟨claim_11_7_conditions_necessary isSetAlgebra_univ hμ hr,
      smallChanges_of_represents hμ hn hr⟩

/-- **The theorem is not about an empty class**: on every infinite set there is a qualitative
probability on all subsets that satisfies the event form of P6. -/
theorem exists_qualitativeProb_smallChanges [Infinite S] :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧ SmallChanges r := by
  obtain ⟨μ, hμ, hn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  exact ⟨rankBy μ, claim_11_7_probability_gives_qualitative isSetAlgebra_univ hμ,
    smallChanges_of_represents hμ hn fun _ _ _ _ => Iff.rfl⟩

/-- A qualitative probability that satisfies the event form of P6 lives on an infinite set
(Gilboa, p. 159). -/
theorem claim_11_7_infinite (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) :
    Infinite S := by
  obtain ⟨μ, ⟨hμ, -⟩, hn, -⟩ := claim_11_7_representation h hs
  exact exists_nonAtomic_iff_infinite.1 ⟨μ, hμ, hn⟩

end Gilboa.QualitativeProbability
