/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.BidDominance

/-!
# The gain from reducing a truthful bid

Krishna, *Auction Theory*, §13.4 (pp. 191-194): why a bidder in a uniform-price auction shades his
bids for the units after the first one.

* `interim_eq_integral`: the interim payoff in a sealed-bid auction with independent signals as an
  integral over the signals.
* `shadeBid b v ε k`: the bids for the units from unit `k` on are lowered to at most `v - ε`.
* `shade_payoff_le`, `shade_payoff_gain`: if the bid for unit `k` is its value `v`, then this
  costs at most `ε` per unit, and only if a rival bid is in `[v - ε, v)`; it gains `ε` on each of
  the units before `k` if exactly `K - k` rival bids are above `v` and the others are below `v - ε`
  (units are numbered from `0`).
* `shading_profitable`: hence a truthful bid for a unit after the first is not optimal if the second
  event has positive probability.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-! ### Interim payoffs as integrals -/

omit [Fintype ι] in
/-- The bids of the others depend measurably on the signals. -/
theorem measurable_bidsWith {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {β : ∀ i, X i → BidVec K}
    (hβ : ∀ i, Measurable (β i)) (i : ι) (a : BidVec K) :
    Measurable fun x : ∀ j, X j => bidsWith (playAt β x) i a := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp only [bidsWith_self]
    exact measurable_const
  · simp only [bidsWith_of_ne _ hj]
    exact measurable_subtype_coe.comp ((hβ j).comp (measurable_pi_apply j))

/-- With independent signals, the interim payoff of a bidder of type `t` who bids `a` is the
expected value of his payoff over the signals of the others. -/
theorem interim_eq_integral {A : MultiunitFormat ι K} (hA : A.IsMeasurable) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K} (hval : ∀ i, Measurable (val i))
    {β : ∀ i, X i → BidVec K} (hβ : ∀ i, Measurable (β i)) (i : ι) (t : X i) (a : BidVec K) :
    (A.privateGame (SignalStructure.indep μ) val).interim β i t a =
      ∫ x, A.payoff (bidsWith (playAt β x) i a) i (totalValue (val i t).1) ∂(Measure.pi μ) := by
  have h1 : Measurable fun x : ∀ j, X j => (A.privateGame (SignalStructure.indep μ) val).payoff i
      (Function.update (playAt β x) i a) x :=
    hA.payoff i (measurable_bidsWith hβ i a) fun n => (measurable_totalValue n).comp
      (measurable_subtype_coe.comp ((hval i).comp (measurable_pi_apply i)))
  refine (IncompleteGame.interim_indep μ (A.privateGame (SignalStructure.indep μ) val).payoff
    β i t a h1).trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  change A.payoff _ i (totalValue (val i (Function.update x i t i)).1) = _
  rw [Function.update_self]
  rfl

/-! ### Shading a bid -/

/-- The bids for the units from unit `k` on are lowered to at most `v - ε`. -/
noncomputable def shadeBid (b : Fin K → ℝ) (v ε : ℝ) (k l : Fin K) : ℝ :=
  if k ≤ l then min (b l) (v - ε) else b l

theorem shadeBid_le (b : Fin K → ℝ) (v ε : ℝ) (k l : Fin K) : shadeBid b v ε k l ≤ b l := by
  unfold shadeBid
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem shadeBid_antitone {b : Fin K → ℝ} (hb : Antitone b) (v ε : ℝ) (k : Fin K) :
    Antitone (shadeBid b v ε k) := by
  intro l m hlm
  unfold shadeBid
  split_ifs with h1 h2 h2
  · exact min_le_min (hb hlm) le_rfl
  · exact (min_le_left _ _).trans (hb hlm)
  · exact absurd (h2.trans hlm) h1
  · exact hb hlm

/-- The bids of the others and the bidder's own bids above a level. -/
theorem card_filter_split (i : ι) (P : ι × Fin K → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter fun l : Fin K => P (i, l)).card +
      (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ P c).card := by
  have h1 : (Finset.univ.filter fun l : Fin K => P (i, l)).card =
      (Finset.univ.filter fun c : ι × Fin K => c.1 = i ∧ P c).card := by
    refine Finset.card_bij (fun l _ => (i, l)) (fun l hl => ?_) (fun _ _ _ _ h =>
      (Prod.ext_iff.1 h).2) fun c hc => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.1 hl).2⟩
    · obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hc
      exact ⟨c.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← h2]; exact h3⟩,
        Prod.ext h2.symm rfl⟩
  rw [h1, ← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  · exact Finset.disjoint_left.2 fun c h2 h3 =>
      (Finset.mem_filter.1 h3).2.1 (Finset.mem_filter.1 h2).2.1

variable [Nontrivial ι]

/-- If no rival bid is equal to the clearing price, the number of units won by bidder `i` does not
depend on how ties are broken: he wins the units not taken by the higher rival bids. -/
theorem units_of_no_tie (hK : 0 < K) {B : ι → Fin K → ℝ} {i : ι}
    (h : ∀ j, j ≠ i → ∀ l, B j l ≠ clearingPrice B) {S : Finset (ι × Fin K)} (hS : IsWinning B S) :
    (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ clearingPrice B < B c.1 c.2).card +
      units S i = K := by
  have hs := hS.clearingPrice_spec hK
  have h1 : (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ clearingPrice B < B c.1 c.2) =
      S.filter fun c => ¬ c.1 = i := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      by_contra h3
      exact absurd (hs.1 c h3) (not_le.2 h2)
    · rintro ⟨h1, h2⟩
      exact ⟨h2, lt_of_le_of_ne (hs.2.1 c h1) (h c.1 h2 c.2).symm⟩
  rw [h1, units, add_comm, Finset.card_filter_add_card_filter_not, hS.card]

/-- The situation of a bidder with the values `x` who bids his value `v` for unit `k` and never more
than his values, and who lowers his bids from unit `k` on to at most `v - ε`. -/
structure Shading (B B' : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) (v ε : ℝ) (k : Fin K) : Prop where
  anti : ∀ j, Antitone (B j)
  anti' : ∀ j, Antitone (B' j)
  values : Antitone x
  le : ∀ l, B i l ≤ x l
  bid : B i k = v
  value : x k = v
  pos : 0 < ε
  own : ∀ l, B i l < v → B i l < v - ε
  shade : B' i = shadeBid (B i) v ε k
  others : ∀ j, j ≠ i → B' j = B j
  noTie : ∀ j, j ≠ i → ∀ l, B j l ≠ v

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- An instance: a bidder with the values `(2, 1)` who faces the bids `(3/2, 0)` lowers the bid for
the second unit from `1` to `1/2`. -/
theorem shading_instance : Shading (ι := Fin 2) (fun j => if j = 0 then ![2, 1] else ![3 / 2, 0])
    (fun j => if j = 0 then shadeBid ![2, 1] 1 (1 / 2) 1 else ![3 / 2, 0]) 0 ![2, 1] 1
      (1 / 2) 1 := by
  have h1 : Antitone (![2, 1] : Fin 2 → ℝ) := Fin.antitone_iff_succ_le.2 fun i => by
    fin_cases i; norm_num
  have h2 : Antitone (![3 / 2, 0] : Fin 2 → ℝ) := Fin.antitone_iff_succ_le.2 fun i => by
    fin_cases i; norm_num
  refine ⟨fun j => ?_, fun j => ?_, h1, fun l => ?_, ?_, ?_, by norm_num, fun l => ?_, ?_,
    fun j hj => ?_, fun j hj l => ?_⟩
  · split_ifs
    exacts [h1, h2]
  · split_ifs
    exacts [shadeBid_antitone h1 _ _ _, h2]
  · simp
  · simp
  · simp
  · fin_cases l <;> norm_num
  · simp
  · simp [hj]
  · fin_cases l <;> simp [hj]; norm_num

/-- The loss from shading is at most `ε` for each unit, and there is a loss only if some rival bid
is in `[v - ε, v)`. -/
theorem Shading.payoff_le {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ} {v ε : ℝ} {k : Fin K}
    (h : Shading B B' i x v ε k) {e : ℝ} (he : 0 ≤ e)
    (hr : (∃ j, j ≠ i ∧ ∃ l, v - ε ≤ B j l ∧ B j l < v) → ε ≤ e) :
    (uniformPrice ι K).payoff B i (totalValue x) ≤
      (uniformPrice ι K).payoff B' i (totalValue x) + K * e := by
  have hK := Fin.pos k
  have hle : ∀ j l, B' j l ≤ B j l := fun j l => by
    by_cases hj : j = i
    · subst hj; rw [h.shade]; exact shadeBid_le _ _ _ _ _
    · rw [h.others j hj]
  have hB'x : ∀ l, B' i l ≤ x l := fun l => (hle i l).trans (h.le l)
  -- a changed bid was `v` and is now `v - ε`
  have hchg : ∀ l, B' i l = B i l ∨ k ≤ l ∧ B i l = v ∧ B' i l = v - ε := fun l => by
    rw [h.shade]
    unfold shadeBid
    split_ifs with hkl
    · rcases lt_or_ge (B i l) v with h1 | h1
      · exact Or.inl (min_eq_left (h.own l h1).le)
      · have h2 : B i l = v := le_antisymm ((h.anti i hkl).trans_eq h.bid) h1
        refine Or.inr ⟨hkl, h2, ?_⟩
        rw [h2]
        exact min_eq_right (by linarith [h.pos])
    · exact Or.inl rfl
  have hε := h.pos
  set p := clearingPrice B with hp
  have hpp : clearingPrice B' ≤ p := clearingPrice_mono hK hle
  have hK0 : (0 : ℝ) ≤ K * e := by positivity
  by_cases hsame : v < p ∨ p < v - ε
  · refine (uniformPrice_payoff_congr (p := p) hp.symm (fun j l => ?_) (fun j l => ?_)
      i x).2.2.ge.trans (le_add_of_nonneg_right hK0)
    · by_cases hj : j = i
      · subst hj
        rcases hchg l with h1 | ⟨-, h1, h2⟩
        · rw [h1]
        · rw [h1, h2]
          rcases hsame with h3 | h3
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · rw [h.others j hj]
    · by_cases hj : j = i
      · subst hj
        rcases hchg l with h1 | ⟨-, h1, h2⟩
        · rw [h1]
        · rw [h1, h2]
          rcases hsame with h3 | h3
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · rw [h.others j hj]
  push Not at hsame
  refine uniformPrice_payoff_le_of_units fun S S' hS hS' l => ?_
  rw [← hp]
  by_cases h' : (l : ℕ) < units S' i
  · simp only [h', ↓reduceIte]
    have h4 := (hS'.clearingPrice_le h.anti' h').trans (hB'x l)
    split_ifs <;> linarith
  · simp only [h', ↓reduceIte, zero_add]
    split_ifs with hw
    · have h4 := hS.clearingPrice_le h.anti hw
      have h5 := hS'.le_clearingPrice h.anti' (not_lt.1 h')
      rcases hchg l with h1 | ⟨h1, h2, h3⟩
      · -- an unchanged bid is tied: impossible unless a rival bid is close
        rw [h1] at h5
        have h6 : B i l = p := le_antisymm (h5.trans hpp) h4
        rcases hsame.1.eq_or_lt with h7 | h7
        · -- the price is `v` before and after the change
          have h8 : clearingPrice B' = v := le_antisymm (hpp.trans h7.le) (by
            rw [← h7, ← h6]; exact h5)
          have h9 := units_of_no_tie hK (fun j hj m => by rw [← hp, h7]; exact h.noTie j hj m) hS
          have h10 := units_of_no_tie hK (i := i) (fun j hj m => by
            rw [h8, h.others j hj]; exact h.noTie j hj m) hS'
          have h11 : (Finset.univ.filter fun c : ι × Fin K =>
              c.1 ≠ i ∧ clearingPrice B' < B' c.1 c.2) =
              Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ clearingPrice B < B c.1 c.2 := by
            refine Finset.filter_congr fun c _ => and_congr_right fun hc => ?_
            rw [h.others _ hc, h8, ← hp, h7]
          rw [h11] at h10
          omega
        · -- the bidder has no bid in `[v - ε, v)`
          exact absurd (h.own l (h6 ▸ h7)) (not_lt.2 (h6 ▸ hsame.2))
      · have h6 : x l ≤ v := (h.values h1).trans_eq h.value
        rcases hsame.1.eq_or_lt with h7 | h7
        · linarith
        · obtain ⟨j, m, hjm⟩ := exists_eq_clearingPrice hK B
          rw [← hp] at hjm
          have h8 : j ≠ i := fun hj => by
            rw [hj] at hjm
            exact absurd (h.own m (hjm ▸ h7)) (not_lt.2 (hjm ▸ hsame.2))
          have := hr ⟨j, h8, m, hjm ▸ hsame.2, hjm ▸ h7⟩
          linarith [hsame.2]
    · exact he

/-- If exactly `K - k` rival bids are above `v` and the others are below `v - ε`, shading reduces
the price by `ε`, and the bidder still wins the units before unit `k`. -/
theorem Shading.payoff_gain {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ} {v ε : ℝ} {k : Fin K}
    (h : Shading B B' i x v ε k)
    (hcard : (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ v < B c.1 c.2).card = K - k)
    (hr : ∀ j, j ≠ i → ∀ l, v - ε ≤ B j l → v < B j l) :
    (uniformPrice ι K).payoff B i (totalValue x) + k * ε ≤
      (uniformPrice ι K).payoff B' i (totalValue x) := by
  have hK := Fin.pos k
  have hkK : (k : ℕ) < K := k.2
  have hε := h.pos
  have hown : (Finset.univ.filter fun l : Fin K => l < k).card = k := by
    rw [← Fin.card_Iio k]
    congr 1
    ext l
    simp
  have hB'k : ∀ l, k ≤ l → B' i l ≤ v - ε := fun l hl => by
    rw [h.shade, shadeBid, ite_eq_left hl]
    exact min_le_right _ _
  have hB'l : ∀ l, l < k → B' i l = B i l := fun l hl => by
    rw [h.shade, shadeBid, ite_eq_right (not_le.2 hl)]
  have hBl : ∀ l, l ≤ k → v ≤ B i l := fun l hl => h.bid.ge.trans (h.anti i hl)
  have hp : clearingPrice B = v := by
    refine orderStat_eq_of_card (by omega) (succ_le_card_bids hK) ?_ (Nat.lt_succ_of_le ?_)
    · rw [card_filter_split i]
      dsimp only
      have h1 : (k : ℕ) + 1 ≤ (Finset.univ.filter fun l : Fin K => v ≤ B i l).card := by
        rw [← Fin.card_Iic k]
        exact Finset.card_le_card fun l hl =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hBl l (Finset.mem_Iic.1 hl)⟩
      have h2 : K - (k : ℕ) ≤
          (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ v ≤ B c.1 c.2).card := by
        rw [← hcard]
        exact Finset.card_le_card fun c hc => by
          obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hc
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4.le⟩
      omega
    · rw [card_filter_split i, hcard]
      dsimp only
      have h1 : (Finset.univ.filter fun l : Fin K => v < B i l).card ≤ k := by
        rw [← hown]
        refine Finset.card_le_card fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra h2
        exact absurd ((h.anti i (not_lt.1 h2)).trans_eq h.bid)
          (not_le.2 (Finset.mem_filter.1 hl).2)
      omega
  have hp' : clearingPrice B' ≤ v - ε := by
    refine not_lt.1 fun h1 => ?_
    rw [lt_clearingPrice_iff hK, bidsAbove, card_filter_split i] at h1
    dsimp only at h1
    have h2 : (Finset.univ.filter fun l : Fin K => v - ε < B' i l).card ≤ k := by
      rw [← hown]
      refine Finset.card_le_card fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra h2
      exact absurd (hB'k l (not_lt.1 h2)) (not_le.2 (Finset.mem_filter.1 hl).2)
    have h3 : (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ v - ε < B' c.1 c.2).card ≤
        K - k := by
      rw [← hcard]
      refine Finset.card_le_card fun c hc => ?_
      obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hc
      rw [h.others _ h4] at h5
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, hr _ h4 _ h5.le⟩
    omega
  have hB'x : ∀ l, B' i l ≤ x l := fun l => by
    rw [h.shade]; exact (shadeBid_le _ _ _ _ _).trans (h.le l)
  rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq, ← le_sub_iff_add_le]
  refine tieAverage_le fun S _ => ?_
  rw [le_sub_iff_add_le]
  refine le_tieAverage fun S' hS' => ?_
  have h1 : (k : ℝ) * ε = ∑ l : Fin K, if l < k then ε else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, hown, nsmul_eq_mul]
  rw [h1, totalValue, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [hp]
  by_cases hl : l < k
  · have h2 : (l : ℕ) < units S' i := by
      by_contra h2
      have := hS'.le_clearingPrice h.anti' (not_lt.1 h2)
      rw [hB'l l hl] at this
      linarith [hBl l hl.le]
    simp only [hl, h2, ↓reduceIte]
    have h3 := (hBl l hl.le).trans (h.le l)
    split_ifs <;> linarith
  · simp only [hl, ↓reduceIte, add_zero]
    have h2 : x l ≤ v := (h.values (not_lt.1 hl)).trans_eq h.value
    have h3 : (0 : ℝ) ≤ if (l : ℕ) < units S' i then x l - clearingPrice B' else 0 := by
      split_ifs with h4
      · exact sub_nonneg.2 ((hS'.clearingPrice_le h.anti' h4).trans (hB'x l))
      · exact le_rfl
    refine le_trans ?_ h3
    split_ifs <;> linarith

/-! ### Truthful bids for later units are not optimal -/

omit [Fintype ι] [Nontrivial ι] [DecidableEq ι] in
/-- The events in which some rival bid is in `[v - ε, v)` have small probability for small `ε`. -/
theorem exists_small_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Finite ι] {B : Ω → ι → Fin K → ℝ} (hB : Measurable B) (i : ι) (v : ℝ) {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ε < δ ∧
      P.real {w | ∃ j, j ≠ i ∧ ∃ l, v - ε ≤ B w j l ∧ B w j l < v} < η := by
  have := Fintype.ofFinite ι
  classical
  set E : ℕ → Set Ω := fun n => {w | ∃ j, j ≠ i ∧ ∃ l, v - 1 / ((n : ℝ) + 1) ≤ B w j l ∧
    B w j l < v} with hE
  have hm : ∀ n, MeasurableSet (E n) := fun n => by
    have : E n = ⋃ j, ⋃ (_ : j ≠ i), ⋃ l, {w | v - 1 / ((n : ℝ) + 1) ≤ B w j l} ∩
        {w | B w j l < v} := by
      ext w; simp [hE]
    rw [this]
    have h1 : ∀ j l, Measurable fun w => B w j l := fun j l => (measurable_bid j l).comp hB
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun l =>
      (measurableSet_le measurable_const (h1 j l)).inter (measurableSet_lt (h1 j l)
        measurable_const)
  have hanti : Antitone E := fun m n hmn w hw => by
    obtain ⟨j, hj, l, h1, h2⟩ := hw
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
    exact ⟨j, hj, l, by linarith, h2⟩
  have hempty : ⋂ n, E n = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
    rw [Set.mem_iInter] at hw
    -- the highest rival bid below `v`
    have h1 : ∀ c : ι × Fin K, ∃ n : ℕ, B w c.1 c.2 < v → B w c.1 c.2 < v - 1 / ((n : ℝ) + 1) :=
      fun c => by
        by_cases h : B w c.1 c.2 < v
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
          exact ⟨n, fun _ => by linarith⟩
        · exact ⟨0, fun h' => absurd h' h⟩
    choose N hN using h1
    obtain ⟨j, -, l, h2, h3⟩ := hw (Finset.univ.sup N)
    have h4 := hN (j, l) h3
    have h5 : N (j, l) ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
    have h6 : 1 / (((Finset.univ.sup N : ℕ) : ℝ) + 1) ≤ 1 / ((N (j, l) : ℝ) + 1) :=
      Nat.one_div_le_one_div h5
    dsimp only at h4
    linarith
  have hlim := tendsto_measure_iInter_atTop (μ := P) (fun n => (hm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  have h1 : ∀ᶠ n in Filter.atTop, P (E n) < ENNReal.ofReal η :=
    hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη))
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, h3, h4⟩ := (h1.and h2).exists
  exact ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, h4,
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h3⟩

/-- A bound for the payoffs in the uniform-price auction if all bids are at most `C`. -/
theorem abs_uniformPrice_payoff_le (hK : 0 < K) {b : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ} {C : ℝ}
    (h0 : ∀ j l, 0 ≤ b j l) (h1 : ∀ j l, b j l ≤ C) (hx : ∀ l, 0 ≤ x l ∧ x l ≤ C) :
    |(uniformPrice ι K).payoff b i (totalValue x)| ≤ K * C := by
  have hp0 := clearingPrice_nonneg hK h0
  have hp1 : clearingPrice b ≤ C := by
    obtain ⟨j, l, hjl⟩ := exists_eq_clearingPrice hK b
    exact hjl ▸ h1 j l
  have hC : 0 ≤ C := hp0.trans hp1
  rw [uniformPrice_payoff_eq]
  refine abs_tieAverage_le fun S _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l : Fin K, |if (l : ℕ) < units S i then x l - clearingPrice b else 0|
      ≤ ∑ _l : Fin K, C := Finset.sum_le_sum fun l _ => by
        split_ifs
        · rw [abs_le]
          constructor <;> linarith [(hx l).1, (hx l).2]
        · rw [abs_zero]; exact hC
    _ = K * C := by simp

/-- The payoffs of a bidder in the uniform-price auction are integrable if the rival bids are almost
surely bounded. -/
theorem integrable_uniformPrice_payoff {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {β : ∀ i, X i → BidVec K}
    (hβ : ∀ i, Measurable (β i)) {i : ι} {C : ℝ}
    (hC : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≤ C) (x₀ b : BidVec K) :
    Integrable (fun x => (uniformPrice ι K).payoff (bidsWith (playAt β x) i b) i
      (totalValue x₀.1)) (Measure.pi μ) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have h0 : ∀ B : ι → Fin 0 → ℝ, (uniformPrice ι 0).payoff B i (totalValue x₀.1) = 0 :=
      fun B => by
      rw [uniformPrice_payoff_eq]
      exact tieAverage_eq fun S _ => by simp [totalValue]
    simp only [h0]
    exact integrable_zero _ _ _
  have hs : ∀ y : BidVec K, ∀ l, y.1 l ≤ ∑ l, y.1 l := fun y l =>
    Finset.single_le_sum (fun m _ => y.2.2 m) (Finset.mem_univ l)
  have hs0 : ∀ y : BidVec K, 0 ≤ ∑ l, y.1 l := fun y => Finset.sum_nonneg fun m _ => y.2.2 m
  have hm : Measurable fun x : ∀ j, X j => (uniformPrice ι K).payoff (bidsWith (playAt β x) i b) i
      (totalValue x₀.1) :=
    uniformPrice_isMeasurable.payoff i (measurable_bidsWith hβ i b) fun n => measurable_const
  refine Integrable.of_bound (C := K * (max C 0 + ∑ l, b.1 l + ∑ l, x₀.1 l))
    hm.aestronglyMeasurable ?_
  filter_upwards [hC] with x hx
  refine abs_uniformPrice_payoff_le hK (bidsWith_nonneg _ _ _) (fun j l => ?_)
    fun l => ⟨x₀.2.2 l, ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [bidsWith_self]
      linarith [hs b l, hs0 x₀, le_max_right C 0]
    · rw [bidsWith_of_ne _ hj]
      have := hx j hj l
      change (β j (x j)).1 l ≤ _
      linarith [hs0 b, hs0 x₀, le_max_left C 0]
  · linarith [hs x₀ l, hs0 b, le_max_right C 0]

/-- **Demand reduction** (Krishna, pp. 192-194). Consider a uniform-price auction with independent
signals, and a bidder of type `t` who bids at most his marginal values, and whose bid for unit `k`,
not the first one, is equal to its value `v > 0`. If with positive probability exactly `K - k` rival
bids are above `v` (units are numbered from `0`), while almost surely no rival bid is equal to `v`,
then his bid vector is not optimal. -/
theorem shading_profitable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K} (hval : ∀ i, Measurable (val i))
    {β : ∀ i, X i → BidVec K} (hβ : ∀ i, Measurable (β i)) {i : ι} {t : X i}
    (hopt : ∀ a, ((uniformPrice ι K).privateGame (SignalStructure.indep μ) val).interim β i t a ≤
      ((uniformPrice ι K).privateGame (SignalStructure.indep μ) val).interim β i t (β i t))
    (hle : ∀ l, (β i t).1 l ≤ (val i t).1 l) {C : ℝ}
    (hC : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≤ C) {k : Fin K}
    (hk : (k : ℕ) ≠ 0) (htruth : (β i t).1 k = (val i t).1 k) (hpos : 0 < (val i t).1 k)
    (hatom : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≠ (val i t).1 k) :
    ∀ᵐ x ∂(Measure.pi μ), (Finset.univ.filter fun c : ι × Fin K =>
      c.1 ≠ i ∧ (val i t).1 k < (β c.1 (x c.1)).1 c.2).card ≠ K - k := by
  have hK := Fin.pos k
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hk' : (0 : ℝ) < (k : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  set x₀ := val i t with hx₀
  set v := x₀.1 k with hv
  set B : (∀ j, X j) → ι → Fin K → ℝ := fun x => bidsWith (playAt β x) i (β i t) with hB
  have hBm : Measurable B := measurable_bidsWith hβ i _
  have hBj : ∀ x j, j ≠ i → B x j = (β j (x j)).1 := fun x j hj => bidsWith_of_ne _ hj _
  have hBi : ∀ x, B x i = (β i t).1 := fun x => bidsWith_self _ _ _
  set A : Set (∀ j, X j) := {x | (Finset.univ.filter fun c : ι × Fin K =>
      c.1 ≠ i ∧ v < B x c.1 c.2).card = K - k} with hA
  have hAm : MeasurableSet A := by
    have h1 : Measurable fun x => (Finset.univ.filter fun c : ι × Fin K =>
        c.1 ≠ i ∧ v < B x c.1 c.2).card := by
      simp only [Finset.card_filter]
      refine Finset.measurable_sum _ fun c _ => Measurable.ite ?_ measurable_const measurable_const
      by_cases hc : c.1 = i
      · simp [hc]
      · simp only [hc, not_false_eq_true, true_and, ne_eq]
        exact measurableSet_lt measurable_const ((measurable_bid c.1 c.2).comp hBm)
    exact h1 (measurableSet_singleton _)
  by_contra hcon
  have hAeq : ∀ x, (Finset.univ.filter fun c : ι × Fin K =>
      c.1 ≠ i ∧ v < (β c.1 (x c.1)).1 c.2) = Finset.univ.filter fun c : ι × Fin K =>
      c.1 ≠ i ∧ v < B x c.1 c.2 := fun x => Finset.filter_congr fun c _ =>
    and_congr_right fun hc => by rw [hBj x _ hc]
  have hApos : 0 < (Measure.pi μ).real A := by
    refine (measureReal_nonneg).lt_of_ne fun h0 => hcon ?_
    rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at h0
    have h1 := h0.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx hc
    exact hx (by rw [hA, Set.mem_ofPred_eq, ← hAeq]; exact hc)
  -- the size of the reduction
  obtain ⟨δ, hδ0, hδv, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ v ∧ ∀ l, (β i t).1 l < v → (β i t).1 l < v - δ := by
    have h1 : ∀ l : Fin K, ∃ d > 0, (β i t).1 l < v → (β i t).1 l < v - d := fun l => by
      by_cases h : (β i t).1 l < v
      · exact ⟨(v - (β i t).1 l) / 2, by linarith, fun _ => by linarith⟩
      · exact ⟨1, one_pos, fun h' => absurd h' h⟩
    choose d hd0 hd using h1
    have : Nonempty (Fin K) := ⟨k⟩
    obtain ⟨m, hm⟩ := Finite.exists_min d
    refine ⟨min (d m) v, lt_min (hd0 m) hpos, min_le_right _ _, fun l hl => ?_⟩
    have := hd l hl
    linarith [hm l, min_le_left (d m) v]
  have hη : 0 < (k : ℕ) * (Measure.pi μ).real A / (2 * K) := by positivity
  obtain ⟨ε, hε0, hεδ, hεP⟩ := exists_small_gap (P := Measure.pi μ) hBm i v hη hδ0
  set E : Set (∀ j, X j) := {x | ∃ j, j ≠ i ∧ ∃ l, v - ε ≤ B x j l ∧ B x j l < v} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋃ j, ⋃ (_ : j ≠ i), ⋃ l, {x | v - ε ≤ B x j l} ∩ {x | B x j l < v} := by
      ext x; simp [hE]
    rw [this]
    have h1 : ∀ j l, Measurable fun x => B x j l := fun j l => (measurable_bid j l).comp hBm
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun l =>
      (measurableSet_le measurable_const (h1 j l)).inter (measurableSet_lt (h1 j l)
        measurable_const)
  -- the deviation
  set a : BidVec K := ⟨shadeBid (β i t).1 v ε k, shadeBid_antitone (β i t).2.1 _ _ _, fun l => by
    unfold shadeBid
    split_ifs
    · exact le_min ((β i t).2.2 l) (by linarith)
    · exact (β i t).2.2 l⟩ with ha
  set B' : (∀ j, X j) → ι → Fin K → ℝ := fun x => bidsWith (playAt β x) i a with hB'
  have hsh : ∀ x, (∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≠ v) → Shading (B x) (B' x) i x₀.1 v ε k :=
    fun x hx =>
      { anti := bidsWith_antitone _ _ _
        anti' := bidsWith_antitone _ _ _
        values := x₀.2.1
        le := fun l => by rw [hBi]; exact hle l
        bid := by rw [hBi]; exact htruth
        value := rfl
        pos := hε0
        own := fun l hl => by
          rw [hBi] at hl ⊢
          linarith [hδ l hl]
        shade := by rw [hBi]; exact bidsWith_self _ _ _
        others := fun j hj => by rw [hBj x j hj]; exact bidsWith_of_ne _ hj _
        noTie := fun j hj l => by rw [hBj x j hj]; exact hx j hj l }
  set f : (∀ j, X j) → ℝ := fun x => (uniformPrice ι K).payoff (B x) i (totalValue x₀.1) with hf
  set g : (∀ j, X j) → ℝ := fun x => (uniformPrice ι K).payoff (B' x) i (totalValue x₀.1) with hg
  have hpt : ∀ᵐ x ∂(Measure.pi μ), f x + A.indicator (fun _ => (k : ℕ) * ε) x ≤
      g x + E.indicator (fun _ => 2 * K * ε) x := by
    filter_upwards [hatom] with x hx
    have h1 := hsh x hx
    have hkK : ((k : ℕ) : ℝ) ≤ K := by exact_mod_cast k.2.le
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE]
      have h2 := h1.payoff_le hε0.le fun _ => le_rfl
      have h3 : A.indicator (fun _ => ((k : ℕ) : ℝ) * ε) x ≤ K * ε :=
        Set.indicator_le' (fun _ _ => mul_le_mul_of_nonneg_right hkK hε0.le)
          (fun _ _ => by positivity) x
      change f x ≤ g x + K * ε at h2
      linarith
    · rw [Set.indicator_of_notMem hxE, add_zero]
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        refine h1.payoff_gain hxA fun j hj l hjl => ?_
        by_contra h3
        refine hxE ⟨j, hj, l, hjl, lt_of_le_of_ne (not_lt.1 h3) ?_⟩
        rw [hBj x j hj]; exact hx j hj l
      · rw [Set.indicator_of_notMem hxA, add_zero]
        have h2 := h1.payoff_le le_rfl fun h => absurd h hxE
        simpa using h2
  -- integrability
  have hbd := fun b => integrable_uniformPrice_payoff μ hβ (i := i) hC x₀ b
  have hiA : Integrable (A.indicator fun _ => ((k : ℕ) : ℝ) * ε) (Measure.pi μ) :=
    (integrable_const _).indicator hAm
  have hiE : Integrable (E.indicator fun _ => 2 * (K : ℝ) * ε) (Measure.pi μ) :=
    (integrable_const _).indicator hEm
  have hint := integral_mono_ae ((hbd (β i t)).add hiA) ((hbd a).add hiE) hpt
  have e1 := integral_add (hbd (β i t)) hiA
  have e2 := integral_add (hbd a) hiE
  rw [integral_indicator_const _ hAm, smul_eq_mul] at e1
  rw [integral_indicator_const _ hEm, smul_eq_mul] at e2
  have h1 := hopt a
  rw [interim_eq_integral uniformPrice_isMeasurable μ hval hβ,
    interim_eq_integral uniformPrice_isMeasurable μ hval hβ] at h1
  have h2 := (e1.symm.trans_le hint).trans_eq e2
  have h3 : (Measure.pi μ).real A * ((k : ℕ) * ε) ≤ (Measure.pi μ).real E * (2 * K * ε) := by
    linarith
  have h4 : (Measure.pi μ).real E * (2 * K) < (k : ℕ) * (Measure.pi μ).real A :=
    (lt_div_iff₀ (by positivity)).1 hεP
  nlinarith [mul_lt_mul_of_pos_right h4 hε0]

end Krishna.MultiunitPrivate
