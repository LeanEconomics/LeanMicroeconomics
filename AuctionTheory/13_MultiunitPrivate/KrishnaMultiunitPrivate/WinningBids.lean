/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DemandFunctions
import Mathlib.Algebra.BigOperators.Field

/-!
# The standard allocation of `K` units

Krishna, *Auction Theory*, §12.1 (pp. 175-178): in a standard auction the `K` highest of the `N K`
bids win, and a bidder gets as many units as he has winning bids.

* `IsWinning b S`: the set `S` of bids `(i, k)` consists of `K` bids none of which is lower than a
  bid outside `S`. If there are ties at the margin there are several such sets.
* `winningSets b`, `tieAverage b f`: **the tie rule**. Each set of `K` highest bids is equally
  likely; `tieAverage b f` is the expectation of `f S` over this draw. With one unit this gives
  each highest bidder the same chance, the rule of Chapter 2.
* `units S i`: the number of units that bidder `i` gets.
* `IsWinning.competing_le`, `IsWinning.le_competing`, `exists_isWinning_units`: the units that
  bidder `i` can get at the bids `b` are the numbers `n` with `b_k ≥ c_{K-k+1}` for `k ≤ n` and
  `b_k ≤ c_{K-k+1}` for `k > n`. `claim_12_units_iff`: he gets exactly `n` units for sure iff
  `b_n > c_{K-n+1}` and `b_{n+1} < c_{K-n}`.
* `claim_12_price_a`, `claim_12_price_b`: the two formulas for the highest losing bid.

Results that hold for every set of winning bids do not depend on the tie rule.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ}

/-! ### Winning bids -/

/-- Krishna, p. 175: `S` is a set of `K` winning bids at the bids `b`: no bid outside `S` is higher
than a bid in `S`. The pair `(i, k)` stands for bidder `i`'s bid for his unit `k`. -/
structure IsWinning (b : ι → Fin K → ℝ) (S : Finset (ι × Fin K)) : Prop where
  card : S.card = K
  le : ∀ s ∈ S, ∀ t, t ∉ S → b t.1 t.2 ≤ b s.1 s.2

/-- The number of units that bidder `i` gets when the winning bids are `S`. -/
def units [DecidableEq ι] (S : Finset (ι × Fin K)) (i : ι) : ℕ :=
  (S.filter fun c => c.1 = i).card

/-- If at most `K` bids exceed `q` and at least `K` bids reach it, the sets of winning bids are the
sets of `K` bids that contain all bids above `q` and no bid below `q`. -/
theorem isWinning_iff_of_threshold [Fintype ι] {b : ι → Fin K → ℝ} {q : ℝ}
    (h1 : (Finset.univ.filter fun c : ι × Fin K => q < b c.1 c.2).card ≤ K)
    (h2 : K ≤ (Finset.univ.filter fun c : ι × Fin K => q ≤ b c.1 c.2).card)
    (S : Finset (ι × Fin K)) :
    IsWinning b S ↔ S.card = K ∧ (∀ c, q < b c.1 c.2 → c ∈ S) ∧ ∀ c ∈ S, q ≤ b c.1 c.2 := by
  classical
  constructor
  · intro h
    refine ⟨h.card, fun c hc => ?_, fun c hc => ?_⟩
    · by_contra hcS
      have hsub : insert c S ⊆ Finset.univ.filter fun c : ι × Fin K => q < b c.1 c.2 := by
        intro s hs
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ s, ?_⟩
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact hc
        · exact hc.trans_le (h.le s hs c hcS)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hcS, h.card] at this
      omega
    · by_contra hcq
      rw [not_le] at hcq
      have hsub : (Finset.univ.filter fun c : ι × Fin K => q ≤ b c.1 c.2) ⊆ S.erase c := by
        intro s hs
        have hs' := (Finset.mem_filter.1 hs).2
        refine Finset.mem_erase.2 ⟨fun h' => ?_, ?_⟩
        · rw [h'] at hs'; exact absurd hs' (not_le.2 hcq)
        · by_contra hsS
          exact absurd (hs'.trans (h.le c hc s hsS)) (not_le.2 hcq)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hc, h.card] at this
      have := Finset.card_pos.2 ⟨c, hc⟩
      rw [h.card] at this
      omega
  · rintro ⟨hc, ha, hb⟩
    refine ⟨hc, fun s hs t ht => ?_⟩
    exact (not_lt.1 fun h' => ht (ha t h')).trans (hb s hs)

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem units_le (S : Finset (ι × Fin K)) (i : ι) : units S i ≤ K := by
  have h : (S.filter fun c => c.1 = i).card ≤ (Finset.univ : Finset (Fin K)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun c _ => Finset.mem_coe.2 (Finset.mem_univ _))
      fun c hc d hd hcd => ?_
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
    exact Prod.ext (h1.trans h2.symm) hcd
  simpa [units] using h

/-- All bids in `S` are somebody's. -/
theorem sum_units (S : Finset (ι × Fin K)) : ∑ i, units S i = S.card :=
  (Finset.card_eq_sum_card_fiberwise fun c _ => Finset.mem_coe.2 (Finset.mem_univ c.1)).symm

/-- The units on which bidder `i` wins. -/
def wonUnits (S : Finset (ι × Fin K)) (i : ι) : Finset (Fin K) :=
  Finset.univ.filter fun k => (i, k) ∈ S

omit [Fintype ι] in
theorem card_wonUnits (S : Finset (ι × Fin K)) (i : ι) : (wonUnits S i).card = units S i := by
  refine Finset.card_bij (fun k _ => (i, k)) (fun k hk => ?_) (fun k _ l _ h => ?_) fun c hc => ?_
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).2, rfl⟩
  · exact (Prod.ext_iff.1 h).2
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    subst h2
    exact ⟨c.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩

/-- The winning bids of the others. -/
def rivalWins (S : Finset (ι × Fin K)) (i : ι) : Finset ({j // j ≠ i} × Fin K) :=
  Finset.univ.filter fun c => (c.1.1, c.2) ∈ S

theorem card_rivalWins (S : Finset (ι × Fin K)) (i : ι) :
    (rivalWins S i).card + units S i = S.card := by
  have h : (rivalWins S i).card = (S.filter fun c => ¬ c.1 = i).card := by
    refine Finset.card_bij (fun c _ => (c.1.1, c.2)) (fun c hc => ?_) (fun c _ d _ h => ?_)
      fun c hc => ?_
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).2, c.1.2⟩
    · exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
      exact ⟨(⟨c.1, h2⟩, c.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [h, units, add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-! ### How many units a bidder can get -/

omit [Fintype ι] in
/-- If more than `k` units are won, some bid for a unit of rank at least `k` wins. -/
theorem exists_won_ge {S : Finset (ι × Fin K)} {i : ι} {k : Fin K} (h : (k : ℕ) < units S i) :
    ∃ l, k ≤ l ∧ (i, l) ∈ S := by
  by_contra hn
  push Not at hn
  have hsub : wonUnits S i ⊆ Finset.Iio k := fun l hl => by
    rw [Finset.mem_Iio]
    by_contra hkl
    exact hn l (not_lt.1 hkl) (Finset.mem_filter.1 hl).2
  have := Finset.card_le_card hsub
  rw [card_wonUnits, Fin.card_Iio] at this
  omega

omit [Fintype ι] in
/-- If at most `k` units are won, some bid for a unit of rank at most `k` loses. -/
theorem exists_lost_le {S : Finset (ι × Fin K)} {i : ι} {k : Fin K} (h : units S i ≤ k) :
    ∃ l, l ≤ k ∧ (i, l) ∉ S := by
  by_contra hn
  push Not at hn
  have hsub : Finset.Iic k ⊆ wonUnits S i := fun l hl =>
    Finset.mem_filter.2 ⟨Finset.mem_univ l, hn l (Finset.mem_Iic.1 hl)⟩
  have := Finset.card_le_card hsub
  rw [card_wonUnits, Fin.card_Iic] at this
  omega

variable [Nontrivial ι]

/-- **p. 177** (Krishna): a bidder who wins more than `k` units bids at least `c_{K-k}` for unit
`k` (from `0`): his bid for each unit he wins is at least the competing bid it must defeat. -/
theorem IsWinning.competing_le {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {k : Fin K} (h : (k : ℕ) < units S i) :
    competing b i (Fin.rev k) ≤ b i k := by
  by_contra hlt
  rw [not_le] at hlt
  have hc := (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids (K := K) i)
  have h1 := (le_orderStat_iff (by omega) hc _ _).1
    (show competing b i (Fin.rev k) ≤ orderStat ((Fin.rev k : ℕ) + 1) _ from le_rfl)
  have h2 := card_rivalWins S i
  rw [hS.card] at h2
  rw [Fin.val_rev] at h1
  have hk := k.2
  obtain ⟨t, ht, htS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := rivalWins S i) (lt_of_lt_of_le (by omega) h1)
  obtain ⟨l, hl, hlS⟩ := exists_won_ge h
  have h3 := hS.le _ hlS (t.1.1, t.2)
    fun h' => htS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
  have h4 := (Finset.mem_filter.1 ht).2
  have h5 := hb i hl
  simp only at h3
  linarith

/-- **p. 177** (Krishna): a bidder who wins at most `k` units bids at most `c_{K-k}` for unit `k`
(from `0`): no losing bid exceeds the competing bid it would have to defeat. -/
theorem IsWinning.le_competing {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {k : Fin K} (h : units S i ≤ k) :
    b i k ≤ competing b i (Fin.rev k) := by
  by_contra hlt
  rw [not_le] at hlt
  have hc := (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids (K := K) i)
  have h1 := (orderStat_le_iff (by omega) hc _ _).1
    (show orderStat ((Fin.rev k : ℕ) + 1) _ ≤ competing b i (Fin.rev k) from le_rfl)
  have h2 := card_rivalWins S i
  rw [hS.card] at h2
  rw [Fin.val_rev] at h1
  have hk := k.2
  obtain ⟨t, ht, htS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := rivalWins S i) (lt_of_lt_of_le h1 (by omega))
  obtain ⟨l, hl, hlS⟩ := exists_lost_le h
  have h3 := hS.le (t.1.1, t.2) (Finset.mem_filter.1 ht).2 _ hlS
  have h4 : b t.1 t.2 ≤ competing b i (Fin.rev k) := by
    by_contra h'
    exact htS (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h'⟩)
  have h5 := hb i hl
  simp only at h3
  linarith

/-- Every number `n` of units that is compatible with the competing bids is what bidder `i` gets at
some set of winning bids. -/
theorem exists_isWinning_units (b : ι → Fin K → ℝ) (hb : ∀ j, Antitone (b j)) (i : ι) {n : ℕ}
    (hn : n ≤ K) (h1 : ∀ k : Fin K, (k : ℕ) < n → competing b i (Fin.rev k) ≤ b i k)
    (h2 : ∀ k : Fin K, n ≤ (k : ℕ) → b i k ≤ competing b i (Fin.rev k)) :
    ∃ S, IsWinning b S ∧ units S i = n := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ({j // j ≠ i} × Fin K) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := exists_antitone_equiv hm fun c : {j // j ≠ i} × Fin K => b c.1 c.2
  have hcard : K ≤ m := hm ▸ le_card_rivalBids (K := K) i
  have hcomp : ∀ k : Fin K, competing b i k = b (e ⟨k, k.2.trans_le hcard⟩).1.1
      (e ⟨k, k.2.trans_le hcard⟩).2 := fun k =>
    orderStat_eq_of_antitone (x := fun c : {j // j ≠ i} × Fin K => b c.1 c.2) e he
      ⟨k, k.2.trans_le hcard⟩
  set S : Finset (ι × Fin K) := Finset.univ.filter fun c =>
    (c.1 = i ∧ (c.2 : ℕ) < n) ∨ ∃ h : c.1 ≠ i, (e.symm (⟨c.1, h⟩, c.2) : ℕ) < K - n with hSdef
  have hown : ∀ k, (i, k) ∈ S ↔ (k : ℕ) < n := fun k => by simp [hSdef]
  have hother : ∀ l : Fin m, ((e l).1.1, (e l).2) ∈ S ↔ (l : ℕ) < K - n := fun l => by
    have hne := (e l).1.2
    simp [hSdef, hne]
  have hrep : ∀ c : ι × Fin K, c.1 ≠ i → ∃ l : Fin m, c = ((e l).1.1, (e l).2) := fun c hc =>
    ⟨e.symm (⟨c.1, hc⟩, c.2), by simp⟩
  have hu : units S i = n := by
    rw [← card_wonUnits]
    have : wonUnits S i = Finset.univ.filter fun k : Fin K => (k : ℕ) < n := by
      ext k; simp only [wonUnits, Finset.mem_filter, hown]
    rw [this, Fin.card_filter_val_lt]
    omega
  have hr : (rivalWins S i).card = K - n := by
    have : (rivalWins S i).card = (Finset.univ.filter fun l : Fin m => (l : ℕ) < K - n).card := by
      refine (Finset.card_bij (fun l _ => e l) (fun l hl => ?_) (fun l _ l' _ h => e.injective h)
        fun c hc => ⟨e.symm c, ?_, e.apply_symm_apply c⟩).symm
      · exact Finset.mem_filter.2
          ⟨Finset.mem_univ _, (hother l).2 (Finset.mem_filter.1 hl).2⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hother (e.symm c)).1 ?_⟩
        rw [e.apply_symm_apply]
        exact (Finset.mem_filter.1 hc).2
    rw [this, Fin.card_filter_val_lt]
    omega
  refine ⟨S, ⟨?_, ?_⟩, hu⟩
  · have := card_rivalWins S i
    omega
  · -- `z` is a bid that separates winners and losers
    have hin : ∀ l : Fin m, (l : ℕ) < K - n → ∀ k : Fin K, (k : ℕ) + l + 1 = K →
        competing b i (Fin.rev k) = b (e l).1.1 (e l).2 := fun l hl k hk => by
      have : (⟨(Fin.rev k : Fin K), (Fin.rev k).2.trans_le hcard⟩ : Fin m) = l :=
        Fin.ext (by rw [Fin.val_rev]; omega)
      rw [hcomp, this]
    rintro ⟨j, k⟩ hs ⟨j', k'⟩ ht
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · subst hj hj'
      rw [hown] at hs ht
      have h3 : k ≤ k' := Fin.le_def.2 (by omega)
      exact hb _ h3
    · subst hj
      obtain ⟨l, hl⟩ := hrep (j', k') hj'
      rw [hl] at ht ⊢
      rw [hown] at hs
      rw [hother] at ht
      have hn0 : n - 1 < K := by omega
      have h3 := h1 ⟨n - 1, hn0⟩ (by simp only; omega)
      rw [hcomp] at h3
      have h4 : (⟨(Fin.rev ⟨n - 1, hn0⟩ : Fin K), (Fin.rev _).2.trans_le hcard⟩ : Fin m) ≤ l :=
        Fin.le_def.2 (by rw [Fin.val_rev]; simp only; omega)
      have h5 : k ≤ ⟨n - 1, hn0⟩ := Fin.le_def.2 (by simp only; omega)
      exact (he h4).trans (h3.trans (hb _ h5))
    · subst hj'
      obtain ⟨l, hl⟩ := hrep (j, k) hj
      rw [hl] at hs ⊢
      rw [hown] at ht
      rw [hother] at hs
      have hn0 : n < K := by omega
      have h3 := h2 ⟨n, hn0⟩ le_rfl
      rw [hcomp] at h3
      have h4 : l ≤ (⟨(Fin.rev ⟨n, hn0⟩ : Fin K), (Fin.rev _).2.trans_le hcard⟩ : Fin m) :=
        Fin.le_def.2 (by rw [Fin.val_rev]; simp only; omega)
      have h5 : (⟨n, hn0⟩ : Fin K) ≤ k' := Fin.le_def.2 (by simp only; omega)
      exact (hb _ h5).trans (h3.trans (he h4))
    · obtain ⟨l, hl⟩ := hrep (j, k) hj
      obtain ⟨l', hl'⟩ := hrep (j', k') hj'
      rw [hl] at hs ⊢
      rw [hl'] at ht ⊢
      rw [hother] at hs ht
      have h3 : l ≤ l' := Fin.le_def.2 (by omega)
      exact he h3

omit [DecidableEq ι] [Fintype ι] [Nontrivial ι] in
/-- There is always a set of winning bids. -/
theorem exists_isWinning [Finite ι] [Nonempty ι] (b : ι → Fin K → ℝ) : ∃ S, IsWinning b S := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := exists_antitone_equiv (rfl : Fintype.card (ι × Fin K) = _)
    fun c => b c.1 c.2
  have hK : K ≤ Fintype.card (ι × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K Fintype.card_pos
  refine ⟨(Finset.univ.filter fun l : Fin (Fintype.card (ι × Fin K)) => (l : ℕ) < K).map
    e.toEmbedding, ⟨?_, fun s hs t ht => ?_⟩⟩
  · rw [Finset.card_map, Fin.card_filter_val_lt]; omega
  · have hs' : (e.symm s : ℕ) < K := by simpa using hs
    have ht' : ¬ (e.symm t : ℕ) < K := by simpa using ht
    have := he (show e.symm s ≤ e.symm t from Fin.le_def.2 (by omega))
    simpa using this

/-- **p. 177** (Krishna): bidder `i` wins exactly `n` units, however ties are broken, iff
`b_n > c_{K-n+1}` and `b_{n+1} < c_{K-n}`. The first condition is void for `n = 0` and the second
for `n = K`. -/
theorem claim_12_units_iff (b : ι → Fin K → ℝ) (hb : ∀ j, Antitone (b j)) (i : ι) {n : ℕ}
    (hn : n ≤ K) :
    (∀ S, IsWinning b S → units S i = n) ↔
      (∀ k : Fin K, (k : ℕ) + 1 = n → competing b i (Fin.rev k) < b i k) ∧
        ∀ k : Fin K, (k : ℕ) = n → b i k < competing b i (Fin.rev k) := by
  have hc := competing_antitone b i
  constructor
  · intro h
    obtain ⟨S, hS⟩ := exists_isWinning b
    have hSn := h S hS
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have h1 := hS.competing_le hb (k := k) (i := i) (by omega)
      refine lt_of_le_of_ne h1 fun heq => ?_
      obtain ⟨T, hT, hTn⟩ := exists_isWinning_units b hb i (n := k) k.2.le
        (fun l hl => hS.competing_le hb (by omega)) fun l hl => by
          rcases Nat.eq_or_lt_of_le hl with h' | h'
          · rw [← Fin.ext h', heq]
          · exact hS.le_competing hb (by omega)
      have := h T hT
      omega
    · have h1 := hS.le_competing hb (k := k) (i := i) (by omega)
      refine lt_of_le_of_ne h1 fun heq => ?_
      obtain ⟨T, hT, hTn⟩ := exists_isWinning_units b hb i (n := k + 1) k.2
        (fun l hl => by
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hl) with h' | h'
          · rw [Fin.ext h', heq]
          · exact hS.competing_le hb (by omega))
        fun l hl => hS.le_competing hb (by omega)
      have := h T hT
      omega
  · rintro ⟨h1, h2⟩ S hS
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · have hu := units_le S i
      have h3 := h2 ⟨n, by omega⟩ rfl
      exact absurd (hS.competing_le hb (k := ⟨n, by omega⟩) h) (not_le.2 h3)
    · have h3 := h1 ⟨n - 1, by omega⟩ (by simp only; omega)
      exact absurd (hS.le_competing hb (k := ⟨n - 1, by omega⟩) (i := i)
        (by simp only; omega)) (not_le.2 h3)

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- At any set of winning bids, the losing bids are at most and the winning bids are at least the
clearing price. -/
theorem IsWinning.clearingPrice_spec (hK : 0 < K) {b : ι → Fin K → ℝ}
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) :
    (∀ c, c ∉ S → b c.1 c.2 ≤ clearingPrice b) ∧ (∀ c ∈ S, clearingPrice b ≤ b c.1 c.2) ∧
      ∃ c, c ∉ S ∧ b c.1 c.2 = clearingPrice b := by
  classical
  have h0 := succ_le_card_bids (ι := ι) hK
  have h1 := (orderStat_le_iff (by omega) h0 (fun c : ι × Fin K => b c.1 c.2) _).1 le_rfl
  have h2 := (le_orderStat_iff (by omega) h0 (fun c : ι × Fin K => b c.1 c.2) _).1 le_rfl
  obtain ⟨-, h3, h4⟩ := (isWinning_iff_of_threshold (q := clearingPrice b)
    (Nat.lt_succ_iff.1 h1) ((Nat.le_succ K).trans h2) S).1 hS
  have h5 : ∀ c, c ∉ S → b c.1 c.2 ≤ clearingPrice b := fun c hc =>
    not_lt.1 fun h => hc (h3 c h)
  refine ⟨h5, h4, ?_⟩
  obtain ⟨c, hc, hcS⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S)
    (t := Finset.univ.filter fun c : ι × Fin K => clearingPrice b ≤ b c.1 c.2)
    (by rw [hS.card]; exact h2)
  exact ⟨c, hcS, le_antisymm (h5 c hcS) (Finset.mem_filter.1 hc).2⟩

/-- **p. 178** (Krishna): if bidder `i` wins `n ≥ 1` units, the highest losing bid is
`max(b_{n+1}, c_{K-n+1})`. For `n = K` he has no losing bid, and it is `c_1`. The unit `k` below is
his last winning unit, so `n = k + 1` and `c_{K-n+1}` is `competing b i (Fin.rev k)`. -/
theorem claim_12_price_a {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {S : Finset (ι × Fin K)}
    (hS : IsWinning b S) {i : ι} {k : Fin K} (hk : units S i = k + 1) :
    (∀ l : Fin K, (l : ℕ) = k + 1 →
      clearingPrice b = max (b i l) (competing b i (Fin.rev k))) ∧
      ((k : ℕ) + 1 = K → clearingPrice b = competing b i (Fin.rev k)) := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) k.2
  obtain ⟨h1, h2, c, hcS, hc⟩ := hS.clearingPrice_spec hK
  have hcard := (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids (K := K) i)
  have hr := card_rivalWins S i
  rw [hS.card, hk] at hr
  have hkK := k.2
  -- the competing bid is a losing one, or not higher than one
  have hle : competing b i (Fin.rev k) ≤ clearingPrice b := by
    rw [competing, orderStat_le_iff (by omega) hcard, Fin.val_rev]
    refine lt_of_le_of_lt (Finset.card_le_card (t := rivalWins S i) fun t ht => ?_) (by omega)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra htS
    exact absurd (h1 _ htS) (not_le.2 (Finset.mem_filter.1 ht).2)
  -- a losing bid of a rival is at most the competing bid
  have hriv : ∀ d : ι × Fin K, d.1 ≠ i → d ∉ S → b d.1 d.2 ≤ competing b i (Fin.rev k) := by
    intro d hd hdS
    rw [competing, le_orderStat_iff (by omega) hcard, Fin.val_rev]
    have hsub : insert ((⟨d.1, hd⟩, d.2) : {j // j ≠ i} × Fin K) (rivalWins S i) ⊆
        Finset.univ.filter fun c : {j // j ≠ i} × Fin K => b d.1 d.2 ≤ b c.1 c.2 := by
      intro t ht
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact le_rfl
      · exact hS.le _ (Finset.mem_filter.1 ht).2 _ hdS
    have hnot : ((⟨d.1, hd⟩, d.2) : {j // j ≠ i} × Fin K) ∉ rivalWins S i :=
      fun h => hdS (Finset.mem_filter.1 h).2
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  have hown : ∀ l : Fin K, (l : ℕ) = k + 1 → b i l ≤ clearingPrice b := by
    intro l hl
    obtain ⟨l', hl', hl'S⟩ := exists_lost_le (S := S) (i := i) (k := l) (by omega)
    exact (hb i hl').trans (h1 _ hl'S)
  constructor
  · intro l hl
    refine le_antisymm ?_ (max_le (hown l hl) hle)
    by_cases hci : c.1 = i
    · rw [← hc]
      by_cases hcl : l ≤ c.2
      · exact le_max_of_le_left (by rw [hci]; exact hb i hcl)
      · -- a losing bid of `i` of rank at most `k` ties with a winning bid of rank above `k`
        obtain ⟨l', hl', hl'S⟩ : ∃ l', l ≤ l' ∧ (i, l') ∈ S := by
          by_contra hn
          push Not at hn
          have hsub : wonUnits S i ⊆ (Finset.Iic k).erase c.2 := fun m hm => by
            have hmS := (Finset.mem_filter.1 hm).2
            refine Finset.mem_erase.2 ⟨fun h' => hcS ?_, Finset.mem_Iic.2 ?_⟩
            · have : c = (i, m) := Prod.ext hci h'.symm
              rwa [this]
            · by_contra hkm
              exact hn m (Fin.le_def.2 (by have := Fin.lt_def.1 (not_le.1 hkm); omega)) hmS
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_Iic.2 (Fin.le_def.2 (by
            have := Fin.lt_def.1 (not_le.1 hcl); omega))), Fin.card_Iic, card_wonUnits] at this
          omega
        exact le_max_of_le_left ((hS.le _ hl'S c hcS).trans (hb i hl'))
    · rw [← hc]
      exact le_max_of_le_right (hriv c hci hcS)
  · intro hkK'
    refine le_antisymm ?_ hle
    have hci : c.1 ≠ i := fun hci => by
      obtain ⟨c1, c2⟩ := c
      simp only at hci
      subst hci
      have h3 : wonUnits S c1 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [card_wonUnits, hk, Fintype.card_fin, hkK'])
      have : c2 ∈ wonUnits S c1 := h3 ▸ Finset.mem_univ c2
      exact hcS (Finset.mem_filter.1 this).2
    rw [← hc]
    exact hriv c hci hcS

/-- **p. 178** (Krishna): if the bidders win `n_i` units, the highest losing bid is
`max_i b^i_{n_i + 1}`. A bidder who wins all `K` units has no losing bid and is left out of the
maximum. -/
theorem claim_12_price_b (hK : 0 < K) {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) :
    IsGreatest {p | ∃ i, ∃ k : Fin K, (k : ℕ) = units S i ∧ p = b i k} (clearingPrice b) := by
  obtain ⟨h1, h2, c, hcS, hc⟩ := hS.clearingPrice_spec hK
  have hub : ∀ i, ∀ k : Fin K, (k : ℕ) = units S i → b i k ≤ clearingPrice b := by
    intro i k hk
    obtain ⟨l', hl', hl'S⟩ := exists_lost_le (S := S) (i := i) (k := k) (by omega)
    exact (hb i hl').trans (h1 _ hl'S)
  refine ⟨?_, ?_⟩
  · have hlt : units S c.1 < K := by
      refine lt_of_le_of_ne (units_le S c.1) fun h => hcS ?_
      have h3 : wonUnits S c.1 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [card_wonUnits, h, Fintype.card_fin])
      have : c.2 ∈ wonUnits S c.1 := h3 ▸ Finset.mem_univ c.2
      exact (Finset.mem_filter.1 this).2
    refine ⟨c.1, ⟨units S c.1, hlt⟩, rfl, le_antisymm ?_ (hub c.1 _ rfl)⟩
    by_cases h : units S c.1 ≤ c.2
    · rw [← hc]; exact hb _ (Fin.le_def.2 h)
    · obtain ⟨l', hl', hl'S⟩ : ∃ l', (⟨units S c.1, hlt⟩ : Fin K) ≤ l' ∧ (c.1, l') ∈ S := by
        by_contra hn
        push Not at hn
        have hsub : wonUnits S c.1 ⊆ (Finset.Iio ⟨units S c.1, hlt⟩).erase c.2 := fun m hm => by
          have hmS := (Finset.mem_filter.1 hm).2
          refine Finset.mem_erase.2 ⟨fun h' => hcS ?_, Finset.mem_Iio.2 ?_⟩
          · have : c = (c.1, m) := Prod.ext rfl h'.symm
            rwa [this]
          · by_contra hkm
            exact hn m (not_lt.1 hkm) hmS
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_Iio.2 (Fin.lt_def.2 (not_le.1 h))),
          Fin.card_Iio, card_wonUnits] at this
        simp only at this
        omega
      rw [← hc]
      exact (hS.le _ hl'S c hcS).trans (hb _ hl')
  · rintro p ⟨i, k, hk, rfl⟩
    exact hub i k hk

/-! ### The tie rule -/

omit [DecidableEq ι] [Nontrivial ι] in
open Classical in
/-- All sets of winning bids at the bids `b`. -/
noncomputable def winningSets (b : ι → Fin K → ℝ) : Finset (Finset (ι × Fin K)) :=
  Finset.univ.filter fun S => IsWinning b S

omit [DecidableEq ι] [Nontrivial ι] in
theorem mem_winningSets {b : ι → Fin K → ℝ} {S : Finset (ι × Fin K)} :
    S ∈ winningSets b ↔ IsWinning b S := by
  simp [winningSets]

omit [DecidableEq ι] in
theorem winningSets_nonempty (b : ι → Fin K → ℝ) : (winningSets b).Nonempty :=
  let ⟨S, hS⟩ := exists_isWinning b
  ⟨S, mem_winningSets.2 hS⟩

omit [DecidableEq ι] [Nontrivial ι] in
/-- **The tie rule**: the expectation of `f S` when the set `S` of winning bids is drawn from all
sets of `K` highest bids with equal probability. -/
noncomputable def tieAverage (b : ι → Fin K → ℝ) (f : Finset (ι × Fin K) → ℝ) : ℝ :=
  ((winningSets b).card : ℝ)⁻¹ * ∑ S ∈ winningSets b, f S

omit [DecidableEq ι] in
theorem card_winningSets_pos (b : ι → Fin K → ℝ) : (0 : ℝ) < (winningSets b).card := by
  exact_mod_cast Finset.card_pos.2 (winningSets_nonempty b)

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_congr {b : ι → Fin K → ℝ} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S, IsWinning b S → f S = g S) : tieAverage b f = tieAverage b g := by
  unfold tieAverage
  rw [Finset.sum_congr rfl fun S hS => h S (mem_winningSets.1 hS)]

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- An outcome that does not depend on how ties are broken. -/
theorem tieAverage_eq {b : ι → Fin K → ℝ} {f : Finset (ι × Fin K) → ℝ} {a : ℝ}
    (h : ∀ S, IsWinning b S → f S = a) : tieAverage b f = a := by
  classical
  have := card_winningSets_pos b
  rw [tieAverage_congr h, tieAverage, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ this.ne', one_mul]

omit [DecidableEq ι] in
theorem tieAverage_const (b : ι → Fin K → ℝ) (a : ℝ) : tieAverage b (fun _ => a) = a :=
  tieAverage_eq fun _ _ => rfl

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_mono {b : ι → Fin K → ℝ} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S, IsWinning b S → f S ≤ g S) : tieAverage b f ≤ tieAverage b g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => h S (mem_winningSets.1 hS))
    (by positivity)

omit [DecidableEq ι] in
theorem tieAverage_le {b : ι → Fin K → ℝ} {f : Finset (ι × Fin K) → ℝ} {a : ℝ}
    (h : ∀ S, IsWinning b S → f S ≤ a) : tieAverage b f ≤ a :=
  (tieAverage_mono h).trans_eq (tieAverage_const b a)

omit [DecidableEq ι] in
theorem le_tieAverage {b : ι → Fin K → ℝ} {f : Finset (ι × Fin K) → ℝ} {a : ℝ}
    (h : ∀ S, IsWinning b S → a ≤ f S) : a ≤ tieAverage b f :=
  (tieAverage_const b a).symm.trans_le (tieAverage_mono h)

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_lt {b : ι → Fin K → ℝ} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S, IsWinning b S → f S ≤ g S) (h' : ∃ S, IsWinning b S ∧ f S < g S) :
    tieAverage b f < tieAverage b g := by
  obtain ⟨S, hS, hlt⟩ := h'
  have hpos : (0 : ℝ) < (winningSets b).card := by
    exact_mod_cast Finset.card_pos.2 ⟨S, mem_winningSets.2 hS⟩
  exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun S hS => h S (mem_winningSets.1 hS))
    ⟨S, mem_winningSets.2 hS, hlt⟩) (inv_pos.2 hpos)

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_add (b : ι → Fin K → ℝ) (f g : Finset (ι × Fin K) → ℝ) :
    tieAverage b (fun S => f S + g S) = tieAverage b f + tieAverage b g := by
  simp only [tieAverage, Finset.sum_add_distrib, mul_add]

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_sub (b : ι → Fin K → ℝ) (f g : Finset (ι × Fin K) → ℝ) :
    tieAverage b (fun S => f S - g S) = tieAverage b f - tieAverage b g := by
  simp only [tieAverage, Finset.sum_sub_distrib, mul_sub]

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_mul_const (b : ι → Fin K → ℝ) (f : Finset (ι × Fin K) → ℝ) (a : ℝ) :
    tieAverage b (fun S => f S * a) = tieAverage b f * a := by
  simp only [tieAverage, ← Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_sum {κ : Type*} (s : Finset κ) (b : ι → Fin K → ℝ)
    (f : κ → Finset (ι × Fin K) → ℝ) :
    tieAverage b (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, tieAverage b (f i) := by
  simp only [tieAverage]
  rw [Finset.sum_comm, Finset.mul_sum]

omit [DecidableEq ι] in
/-- `|E f| ≤ C` if `|f| ≤ C`. -/
theorem abs_tieAverage_le {b : ι → Fin K → ℝ} {f : Finset (ι × Fin K) → ℝ} {C : ℝ}
    (h : ∀ S, IsWinning b S → |f S| ≤ C) : |tieAverage b f| ≤ C :=
  abs_le.2 ⟨le_tieAverage fun S hS => (abs_le.1 (h S hS)).1,
    tieAverage_le fun S hS => (abs_le.1 (h S hS)).2⟩

omit [DecidableEq ι] in
/-- Some outcome is at least as good as the average. -/
theorem exists_tieAverage_le (b : ι → Fin K → ℝ) (f : Finset (ι × Fin K) → ℝ) :
    ∃ S, IsWinning b S ∧ tieAverage b f ≤ f S := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ f (winningSets_nonempty b)
  exact ⟨S, mem_winningSets.1 hS, tieAverage_le fun T hT => hmax T (mem_winningSets.2 hT)⟩

omit [DecidableEq ι] [Nontrivial ι] [Fintype ι] in
/-- The sets of winning bids depend only on the order of the bids. -/
theorem isWinning_congr {b b' : ι → Fin K → ℝ}
    (h : ∀ s t : ι × Fin K, b t.1 t.2 ≤ b s.1 s.2 ↔ b' t.1 t.2 ≤ b' s.1 s.2)
    (S : Finset (ι × Fin K)) : IsWinning b S ↔ IsWinning b' S :=
  ⟨fun hS => ⟨hS.card, fun s hs t ht => (h s t).1 (hS.le s hs t ht)⟩,
    fun hS => ⟨hS.card, fun s hs t ht => (h s t).2 (hS.le s hs t ht)⟩⟩

end Krishna.MultiunitPrivate
