/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.ZeroPriceExample

/-!
# The uniform-price auction with single-unit demand

Krishna, *Auction Theory*, §13.4.2 (p. 196) and Problem 13.2 (p. 201).

* `single_payoff_le`, `single_payoff_truthful`: a bidder who has use for one unit gets at most
  `max {x_1 - c_K, 0}`, where `c_K` is the `K`-th highest competing bid, and truthful bidding gives
  him this payoff: "there is no possibility that a winning bidder will influence the price paid".
* `claim_13_single_dominant`: truthful bidding is a dominant strategy equilibrium of the
  uniform-price auction; `claim_13_single_efficient`: it is efficient.
* `problem_13_2`: the same with an uncertain number of units.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

/-! ### Payoffs with single-unit demand -/

/-- A bidder who wins at least `k` units pays for each of them at least the competing bid that he
defeats for his `k`-th unit. -/
theorem IsWinning.competing_le_price {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {l : Fin K} (hl : (l : ℕ) < units S i) :
    competing b i (Fin.rev l) ≤ clearingPrice b := by
  have hn := units_le S i
  have hn1 : units S i - 1 < K := by omega
  have h1 := claim_12_price_a hb hS (i := i)
    (k := ⟨units S i - 1, hn1⟩) (by change _ = units S i - 1 + 1; omega)
  have h2 : competing b i (Fin.rev l) ≤ competing b i (Fin.rev ⟨units S i - 1, hn1⟩) :=
    competing_antitone b i (Fin.rev_le_rev.2 (Fin.le_def.2 (by change _ ≤ units S i - 1; omega)))
  refine h2.trans ?_
  rcases hn.eq_or_lt with h3 | h3
  · exact (h1.2 (by change units S i - 1 + 1 = K; omega)).ge
  · rw [h1.1 ⟨units S i, h3⟩ (by change units S i = units S i - 1 + 1; omega)]
    exact le_max_right _ _

/-- With single-unit demand, winning at least one unit at the price `p ≥ 0` for each is worth at
most `x_1 - p`. -/
theorem single_sum_le {x : Fin K → ℝ} {f : Fin K} (hf : (f : ℕ) = 0)
    (hx : ∀ k : Fin K, (k : ℕ) ≠ 0 → x k = 0) {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : 0 < n) :
    totalValue (fun k => x k - p) n ≤ x f - p := by
  refine (Finset.sum_le_sum (g := fun k : Fin K => if k = f then x f - p else 0)
    fun k _ => ?_).trans_eq (by simp)
  by_cases h : k = f
  · subst h
    have h1 : (k : ℕ) < n := by omega
    simp only [h1, ↓reduceIte, le_refl]
  · have h1 : (k : ℕ) ≠ 0 := fun h' => h (Fin.ext (h'.trans hf.symm))
    simp only [h, ↓reduceIte, hx k h1]
    split_ifs
    · linarith
    · exact le_rfl

/-- **p. 196** (Krishna): with single-unit demand no bid vector gives more than
`max {x_1 - c_K, 0}`, where `c_K` is the `K`-th highest competing bid. -/
theorem single_payoff_le {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (h0 : ∀ j k, 0 ≤ b j k)
    (i : ι) {x : Fin K → ℝ} {f : Fin K} (hf : (f : ℕ) = 0)
    (hx : ∀ k : Fin K, (k : ℕ) ≠ 0 → x k = 0) :
    (uniformPrice ι K).payoff b i (totalValue x) ≤ max (x f - competing b i (Fin.rev f)) 0 := by
  rw [uniformPrice_payoff_eq]
  refine tieAverage_le fun S hS => ?_
  rcases Nat.eq_zero_or_pos (units S i) with h | h
  · rw [h, totalValue_zero]
    exact le_max_right _ _
  · refine (single_sum_le hf hx (clearingPrice_nonneg (Fin.pos f) h0) h).trans
      (le_max_of_le_left ?_)
    exact sub_le_sub_left (hS.competing_le_price hb (by omega)) _

/-- **p. 196** (Krishna): with single-unit demand, truthful bidding gives `max {x_1 - c_K, 0}`: the
price paid by a winner is a competing bid. -/
theorem single_payoff_truthful {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    (h0 : ∀ j k, 0 ≤ b j k) (i : ι) {f : Fin K} (hf : (f : ℕ) = 0)
    (hx : ∀ k : Fin K, (k : ℕ) ≠ 0 → b i k = 0) :
    (uniformPrice ι K).payoff b i (totalValue (b i)) =
      max (b i f - competing b i (Fin.rev f)) 0 := by
  refine le_antisymm (single_payoff_le hb h0 i hf hx)
    (max_le ?_ (uniformPrice_payoff_nonneg hb fun k => le_rfl))
  rcases le_or_gt (b i f) (competing b i (Fin.rev f)) with h | h
  · exact (sub_nonpos.2 h).trans (uniformPrice_payoff_nonneg hb fun k => le_rfl)
  rw [uniformPrice_payoff_eq]
  refine le_tieAverage fun S hS => ?_
  have hc0 := competing_nonneg h0 i (Fin.rev f)
  have h1 : (f : ℕ) < units S i := not_le.1 fun h' => absurd (hS.le_competing hb h') (not_le.2 h)
  have hp : clearingPrice b ≤ competing b i (Fin.rev f) := by
    rcases Nat.lt_or_ge 1 (units S i) with h2 | h2
    · have h3 : 1 < K := h2.trans_le (units_le S i)
      have h4 := hS.clearingPrice_le hb (i := i) (k := ⟨1, h3⟩) h2
      rw [hx _ one_ne_zero] at h4
      exact h4.trans hc0
    · have h3 := claim_12_price_a hb hS (i := i) (k := f) (by omega)
      rcases Nat.lt_or_ge 1 K with h4 | h4
      · rw [h3.1 ⟨1, h4⟩ (by change 1 = (f : ℕ) + 1; omega), hx _ one_ne_zero, max_eq_right hc0]
      · exact (h3.2 (by have := f.2; omega)).le
  have h2 : ∀ k : Fin K, 0 ≤ if (k : ℕ) < units S i then b i k - clearingPrice b else 0 :=
    fun k => by
      split_ifs with hk
      · exact sub_nonneg.2 (hS.clearingPrice_le hb hk)
      · exact le_rfl
  have h3 := Finset.single_le_sum (fun k _ => h2 k) (Finset.mem_univ f)
  simp only [h1, ↓reduceIte] at h3
  exact le_trans (by linarith) h3

/-- With single-unit demand, truthful bidding weakly dominates every other bid vector. -/
theorem single_bidDominates (i : ι) (x a : BidVec K) (hx : ∀ k : Fin K, (k : ℕ) ≠ 0 → x.1 k = 0)
    (ha : a ≠ x) : BidDominates (uniformPrice ι K) i x.1 x a := by
  have hle : ∀ c : ι → BidVec K, (uniformPrice ι K).payoff (bidsWith c i a) i (totalValue x.1) ≤
      (uniformPrice ι K).payoff (bidsWith c i x) i (totalValue x.1) := fun c => by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · exact absurd (Subtype.ext (funext fun k => absurd k.2 (by omega))) ha
    have h1 := single_payoff_le (bidsWith_antitone c i a) (bidsWith_nonneg c i a) i
      (f := ⟨0, hK⟩) rfl hx
    have h2 := single_payoff_truthful (bidsWith_antitone c i x) (bidsWith_nonneg c i x) i
      (f := ⟨0, hK⟩) rfl (by rw [bidsWith_self]; exact hx)
    rw [bidsWith_self] at h2
    rw [h2]
    refine h1.trans_eq ?_
    rw [competing_congr fun j hj => (bidsWith_of_ne c hj a).trans (bidsWith_of_ne c hj x).symm]
  refine ⟨hle, ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · exact absurd (Subtype.ext (funext fun k => absurd k.2 (by omega))) ha
    · exact hK
  set f : Fin K := ⟨0, hK⟩ with hf
  have hfl : ∀ l, f ≤ l := fun l => Fin.mk_le_of_le_val (Nat.zero_le _)
  rcases lt_trichotomy (a.1 f) (x.1 f) with h | h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_between h
    have hq := (a.2.2 f).trans hq1.le
    refine ⟨oneRival j q hq, ?_⟩
    rw [oneRival_payoff hj hq _ fun k => ((a.2.1 (hfl k)).trans_lt hq1).ne,
      oneRival_payoff hj hq _ fun k => ?_, Finset.sum_eq_zero fun k _ =>
        ite_eq_right (not_lt.2 ((a.2.1 (hfl k)).trans hq1.le))]
    · refine Finset.sum_pos' (fun k _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
      · split_ifs with h'
        exacts [(sub_pos.2 h').le, le_rfl]
      · simp only [hq2, ↓reduceIte, sub_pos]
    · by_cases hk : (k : ℕ) = 0
      · rw [show k = f from Fin.ext hk]; exact hq2.ne'
      · rw [hx k hk]; exact ((a.2.2 f).trans_lt hq1).ne
  · -- the first bids agree, so the second bid is positive
    obtain ⟨k, hk⟩ : ∃ k, a.1 k ≠ x.1 k := by
      by_contra h'
      push Not at h'
      exact ha (Subtype.ext (funext h'))
    have hk0 : (k : ℕ) ≠ 0 := fun h' => hk (by rw [show k = f from Fin.ext h']; exact h)
    have hK1 : 1 < K := by have := k.2; omega
    have h1 : 0 < a.1 ⟨1, hK1⟩ := by
      rw [hx k hk0] at hk
      exact ((a.2.2 k).lt_of_ne hk.symm).trans_le (a.2.1 (Fin.le_def.2 (by
        change 1 ≤ (k : ℕ); omega)))
    have hlt : ∀ l : Fin K, l < ⟨1, hK1⟩ → l = f := fun l hl => Fin.ext (by
      have : (l : ℕ) < 1 := hl
      change (l : ℕ) = 0; omega)
    have h2 : 0 < x.1 f := h ▸ h1.trans_le (a.2.1 (hfl _))
    have hM : 0 ≤ a.1 ⟨1, hK1⟩ + 1 := by linarith
    refine ⟨fun l => if l = j then stepBid K (K - ((⟨1, hK1⟩ : Fin K) : ℕ)) _ hM else
      flatBid K 0 le_rfl, ?_⟩
    rw [stepRival_payoff hj hM _ one_ne_zero (fun l hl => by rw [hlt l hl, h]; exact h2)
      (lt_add_one _), stepRival_payoff hj hM _ one_ne_zero (fun l hl => by rw [hlt l hl]; exact h2)
        (by rw [hx _ one_ne_zero]; linarith)]
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
    · split_ifs
      · rw [hx ⟨1, hK1⟩ one_ne_zero]; linarith
      · exact le_rfl
    · have h3 : f < ⟨1, hK1⟩ := Fin.mk_lt_mk.2 zero_lt_one
      simp only [h3, ↓reduceIte]
      rw [hx ⟨1, hK1⟩ one_ne_zero]; linarith
  · obtain ⟨q, hq1, hq2, hne⟩ : ∃ q, x.1 f < q ∧ q < a.1 f ∧ ∀ k, a.1 k ≠ q := by
      obtain ⟨q, hq, hn⟩ := (Set.Ioo_infinite h).exists_notMem_finset (Finset.univ.image a.1)
      exact ⟨q, hq.1, hq.2, fun k hk => hn (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)⟩
    have hq := (x.2.2 f).trans hq1.le
    refine ⟨oneRival j q hq, lt_of_lt_of_le ?_ (uniformPrice_payoff_nonneg
      (bidsWith_antitone _ _ _) fun k => by rw [bidsWith_self])⟩
    rw [oneRival_payoff hj hq _ hne]
    refine Finset.sum_neg' (fun k _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
    · split_ifs
      · linarith [x.2.1 (hfl k)]
      · exact le_rfl
    · simp only [hq2, ↓reduceIte, sub_neg]
      exact hq1

/-! ### Equilibrium and efficiency -/

/-- **p. 196** (Krishna), §13.4.2: if all bidders have single-unit demand, truthful bidding (that is
`b_1 = x_1` and `b_k = 0` for `k > 1`) is an equilibrium in dominant strategies of the uniform-price
auction, for any numbers of units and bidders and any joint distribution of the values. -/
theorem claim_13_single_dominant {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (val : ∀ i, X i → BidVec K)
    (hx : ∀ i t, ∀ k : Fin K, (k : ℕ) ≠ 0 → (val i t).1 k = 0) :
    ((uniformPrice ι K).privateGame S val).IsDominantEq val := by
  classical
  intro i α hα
  have := S.prior_prob
  obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  have hw : ∀ (t : X i) (a : BidVec K) (c : ι → BidVec K),
      (uniformPrice ι K).payoff (bidsWith c i a) i (totalValue (val i t).1) ≤
        (uniformPrice ι K).payoff (bidsWith c i (val i t)) i (totalValue (val i t).1) :=
    fun t a c => by
      by_cases ha : a = val i t
      · rw [ha]
      · exact (single_bidDominates i _ a (hx i t) ha).1 c
  refine ⟨fun x a => hw (x i) _ a, ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hα
  obtain ⟨c, hc⟩ := (single_bidDominates i (val i t) (α t) (hx i t) ht).2
  refine ⟨Function.update x₀ i t, c, ?_⟩
  change (uniformPrice ι K).payoff (bidsWith c i (α (Function.update _ i t i))) i
    (totalValue (val i (Function.update _ i t i)).1) < (uniformPrice ι K).payoff
      (bidsWith c i (val i (Function.update _ i t i))) i (totalValue (val i _).1)
  rw [Function.update_self]
  exact hc

omit [Nontrivial ι] in
/-- **p. 196** (Krishna), §13.4.2: "with single-unit demand the uniform-price auction is
efficient". (If all bidders bid truthfully, every standard auction is efficient.) -/
theorem claim_13_single_efficient {X : ι → Type*} (val : ∀ i, X i → BidVec K) (x : ∀ i, X i)
    {S : Finset (ι × Fin K)} (hS : IsWinning (fun j => (val j (x j)).1) S) :
    IsEfficientAlloc (fun j => (val j (x j)).1) (units S) :=
  hS.isEfficientAlloc (fun j => (val j (x j)).2.1) fun j => (val j (x j)).2.2

/-! ### Uncertain supply -/

/-- The bid vector of a bidder who bids `b` for one unit when `K` units are for sale. -/
noncomputable def oneUnitBid (K : ℕ) (b : {b : ℝ // 0 ≤ b}) : BidVec K := stepBid K 1 b.1 b.2

theorem oneUnitBid_first {f : Fin K} (hf : (f : ℕ) = 0) (b : {b : ℝ // 0 ≤ b}) :
    (oneUnitBid K b).1 f = b.1 := ite_eq_left (by omega)

theorem oneUnitBid_zero (b : {b : ℝ // 0 ≤ b}) (k : Fin K) (hk : (k : ℕ) ≠ 0) :
    (oneUnitBid K b).1 k = 0 := ite_eq_right (by omega)

/-- **Problem 13.2** (Krishna, p. 201), the model: every bidder has use for one unit and submits one
bid. The number of units is `m + 1` with the probability `p m`, for `m < K`; so it is between `1`
and `K`. The auction is a uniform-price auction for the units that turn out to be available. -/
noncomputable def uncertainSupply (p : Fin K → ℝ) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (v : ∀ i, X i → {b : ℝ // 0 ≤ b}) :
    IncompleteGame (fun _ : ι => {b : ℝ // 0 ≤ b}) X where
  signals := S
  payoff i b x := ∑ m : Fin K, p m * (uniformPrice ι (m + 1)).payoff
    (fun j => (oneUnitBid (m + 1) (b j)).1) i (totalValue (oneUnitBid (m + 1) (v i (x i))).1)

omit [Nontrivial ι] in
theorem uncertainSupply_payoff (p : Fin K → ℝ) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (v : ∀ i, X i → {b : ℝ // 0 ≤ b}) (i : ι) (b : ι → {b : ℝ // 0 ≤ b})
    (x : ∀ i, X i) : (uncertainSupply p S v).payoff i b x =
      ∑ m : Fin K, p m * (uniformPrice ι (m + 1)).payoff
        (fun j => (oneUnitBid (m + 1) (b j)).1) i (totalValue (oneUnitBid (m + 1) (v i (x i))).1) :=
  rfl

omit [Nontrivial ι] [Fintype ι] in
theorem oneUnitBid_update (a : ι → {b : ℝ // 0 ≤ b}) (i : ι) (b : {b : ℝ // 0 ≤ b}) :
    (fun j => (oneUnitBid K (Function.update a i b j)).1) =
      bidsWith (fun j => oneUnitBid K (a j)) i (oneUnitBid K b) := funext fun j => by
  by_cases hj : j = i
  · subst hj; rw [bidsWith_self, Function.update_self]
  · rw [bidsWith_of_ne _ hj, Function.update_of_ne hj]

/-- **Problem 13.2** (Krishna, p. 201), for a given number of units: whatever the number of units
turns out to be, no bid gives more than the bid `v`. -/
theorem problem_13_2_supply (a : ι → {b : ℝ // 0 ≤ b}) (i : ι) (b v : {b : ℝ // 0 ≤ b}) :
    (uniformPrice ι K).payoff (fun j => (oneUnitBid K (Function.update a i b j)).1) i
        (totalValue (oneUnitBid K v).1) ≤
      (uniformPrice ι K).payoff (fun j => (oneUnitBid K (Function.update a i v j)).1) i
        (totalValue (oneUnitBid K v).1) := by
  rw [oneUnitBid_update, oneUnitBid_update]
  by_cases h : oneUnitBid K b = oneUnitBid K v
  · rw [h]
  · exact (single_bidDominates i _ _ (oneUnitBid_zero v) h).1 _

/-- If there are more bidders than units and all rivals bid `q` for one unit, a bid on the wrong
side of `q` is worse than the bid `v`. -/
theorem problem_13_2_strict (hK : 0 < K) (hN : K < Fintype.card ι) (i : ι)
    {b v : {b : ℝ // 0 ≤ b}} (hbv : b ≠ v) : ∃ q : {b : ℝ // 0 ≤ b},
      (min b.1 v.1 < q.1 ∧ q.1 < max b.1 v.1) ∧ ∀ q : {b : ℝ // 0 ≤ b},
        min b.1 v.1 < q.1 → q.1 < max b.1 v.1 →
      (uniformPrice ι K).payoff (fun j => (oneUnitBid K (Function.update (fun _ => q) i b j)).1) i
        (totalValue (oneUnitBid K v).1) <
      (uniformPrice ι K).payoff (fun j => (oneUnitBid K (Function.update (fun _ => q) i v j)).1) i
        (totalValue (oneUnitBid K v).1) := by
  have hne : b.1 ≠ v.1 := fun h => hbv (Subtype.ext h)
  obtain ⟨q, hq1, hq2⟩ := exists_between (min_lt_max.2 hne)
  have hpos : ∀ q : ℝ, min b.1 v.1 < q → 0 < q := fun q h => (le_min b.2 v.2).trans_lt h
  refine ⟨⟨q, (hpos q hq1).le⟩, ⟨hq1, hq2⟩, fun q hq1 hq2 => ?_⟩
  rw [oneUnitBid_update, oneUnitBid_update]
  set f : Fin K := ⟨0, hK⟩ with hf
  have hq := hpos q.1 hq1
  have hcomp : ∀ a : BidVec K,
      competing (bidsWith (fun _ => oneUnitBid K q) i a) i (Fin.rev f) = q.1 := fun a => by
    have hcard := le_card_rivalBids (K := K) i
    have hr : ((Fin.rev f : Fin K) : ℕ) + 1 ≤ K := (Fin.rev f).2
    refine le_antisymm ?_ ?_
    · refine (orderStat_le_iff (by omega) (hr.trans hcard) _ _).2 (Nat.lt_succ_of_le ?_)
      rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ => not_lt.2 ?_)]
      · exact Nat.zero_le _
      · rw [bidsWith_of_ne _ c.1.2]
        change (if (c.2 : ℕ) < 1 then q.1 else 0) ≤ q.1
        split_ifs
        exacts [le_rfl, hq.le]
    · have h1 := cornerBids_competing hK hq (J := (Finset.univ : Finset ι)) i a f (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        change K - 0 ≤ _
        omega)
      have h2 : cornerBids hq (Finset.univ : Finset ι) = fun _ => oneUnitBid K q := funext fun j =>
        ite_eq_left (Finset.mem_univ j)
      rwa [h2] at h1
  have ht := single_payoff_truthful
    (bidsWith_antitone (fun _ : ι => oneUnitBid K q) i (oneUnitBid K v)) (bidsWith_nonneg _ _ _) i
      (f := f) rfl (by rw [bidsWith_self]; exact oneUnitBid_zero v)
  rw [hcomp, bidsWith_self, oneUnitBid_first rfl] at ht
  rw [ht]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le] at hq1
    rw [max_eq_right h.le] at hq2
    refine lt_of_le_of_lt (b := 0) ?_ (lt_max_of_lt_left (sub_pos.2 hq2))
    rw [uniformPrice_payoff_eq]
    refine tieAverage_le fun S hS => ?_
    have h1 : units S i = 0 := by
      by_contra h'
      have h2 := hS.competing_le (bidsWith_antitone _ _ _) (i := i) (k := f)
        (Nat.pos_of_ne_zero h')
      rw [hcomp, bidsWith_self, oneUnitBid_first rfl] at h2
      exact absurd h2 (not_le.2 hq1)
    rw [h1, totalValue_zero]
  · rw [min_eq_right h.le] at hq1
    rw [max_eq_left h.le] at hq2
    refine lt_of_lt_of_le (b := 0) ?_ (le_max_right _ _)
    rw [uniformPrice_payoff_eq]
    refine lt_of_le_of_lt (tieAverage_le (a := v.1 - q.1) fun S hS => ?_) (sub_neg.2 hq1)
    have h1 : 0 < units S i := by
      by_contra h'
      have h2 := hS.le_competing (bidsWith_antitone _ _ _) (i := i) (k := f) (by omega)
      rw [hcomp, bidsWith_self, oneUnitBid_first rfl] at h2
      exact absurd h2 (not_le.2 hq2)
    have h2 := single_sum_le (f := f) rfl (oneUnitBid_zero v)
      (clearingPrice_nonneg hK (bidsWith_nonneg (fun _ : ι => oneUnitBid K q) i
        (oneUnitBid K b))) h1
    rw [oneUnitBid_first rfl] at h2
    have h3 := hS.competing_le_price (bidsWith_antitone _ _ _) (i := i) (l := f) h1
    rw [hcomp] at h3
    linarith

/-- **Problem 13.2** (Krishna, p. 201): if every bidder has use for one unit and the number of units
is uncertain, between `1` and `K < N`, bidding one's value is a weakly dominant strategy, with a
strict gain against every other strategy for some bids of the others. The number of units has any
distribution that does not depend on the values. -/
theorem problem_13_2 (hN : K < Fintype.card ι) {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (hp1 : ∑ m, p m = 1) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (v : ∀ i, X i → {b : ℝ // 0 ≤ b}) :
    (uncertainSupply p S v).IsDominantEq v := by
  classical
  intro i α hα
  have := S.prior_prob
  obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  have hsum : ∀ (x : ∀ i, X i) (a : ι → {b : ℝ // 0 ≤ b}) (b : {b : ℝ // 0 ≤ b}),
      (uncertainSupply p S v).payoff i (Function.update a i b) x ≤
        (uncertainSupply p S v).payoff i (Function.update a i (v i (x i))) x := fun x a b => by
    rw [uncertainSupply_payoff, uncertainSupply_payoff]
    refine Finset.sum_le_sum fun m _ => ?_
    exact mul_le_mul_of_nonneg_left (problem_13_2_supply (K := (m : ℕ) + 1) a i b (v i (x i)))
      (hp m)
  refine ⟨fun x a => hsum x a _, ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hα
  obtain ⟨m, hm⟩ : ∃ m, 0 < p m := by
    by_contra h
    push Not at h
    have : ∑ m, p m ≤ 0 := Finset.sum_nonpos fun m _ => h m
    linarith
  obtain ⟨q, ⟨hq1, hq2⟩, -⟩ := problem_13_2_strict (K := K) (Fin.pos m) hN i ht
  refine ⟨Function.update x₀ i t, fun _ => q, ?_⟩
  rw [uncertainSupply_payoff, uncertainSupply_payoff]
  refine Finset.sum_lt_sum (fun (m : Fin K) _ =>
    mul_le_mul_of_nonneg_left (problem_13_2_supply (K := (m : ℕ) + 1) _ i _ _) (hp m))
      ⟨m, Finset.mem_univ _, ?_⟩
  have hm2 := m.2
  obtain ⟨-, -, h⟩ := problem_13_2_strict (K := (m : ℕ) + 1) (Nat.succ_pos _) (by omega) i ht
  refine mul_lt_mul_of_pos_left ?_ hm
  rw [Function.update_self]
  exact h q hq1 hq2

end Krishna.MultiunitPrivate
