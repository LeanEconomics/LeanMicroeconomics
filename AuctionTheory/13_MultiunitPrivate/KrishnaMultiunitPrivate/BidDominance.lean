/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.UniformPriceBids

/-!
# Weakly dominated bids in the uniform-price auction

Krishna, *Auction Theory*, §13.4 (pp. 191-192).

* `BidDominates`, `BidUndominated`: weak dominance between the bid vectors of a bidder with given
  marginal values; `isUndominated_iff_bids`: a strategy is undominated in the sense of Appendix F if
  and only if every type submits an undominated bid vector.
* `claim_13_overbid`: a bid `b_l > x_l` is weakly dominated, provided it is not equal to another
  bid of the same bidder that is below the value of its unit. The dominating bid vector lowers the
  excessive bids and leaves the others unchanged.
* `claim_13_first_unit`: a first bid `b_1 < x_1` is weakly dominated, under a similar proviso, by
  the bid vector with the first bid `x_1` and the other bids `min {b_k, x_k}`.
* `claim_13_undominated_of_le`: conversely, bid vectors with `b_1 = x_1` and `b_k ≤ x_k` are
  undominated. `claim_13_undominated_two`: with two units these are all undominated bid vectors.

The provisos matter only if a rival bid is tied with bids of the bidder: a lottery among tied bids
is won more often by somebody who holds many of the tied bids. The module `BidDominanceTies` shows
that they cannot be dropped.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-! ### Dominance between bid vectors -/

/-- The bid profile in which bidder `i` bids `b` and the others follow `c`. -/
def bidsWith (c : ι → BidVec K) (i : ι) (b : BidVec K) : ι → Fin K → ℝ :=
  fun j => (Function.update c i b j).1

omit [Fintype ι] in
theorem bidsWith_self (c : ι → BidVec K) (i : ι) (b : BidVec K) : bidsWith c i b i = b.1 := by
  simp [bidsWith]

omit [Fintype ι] in
theorem bidsWith_of_ne (c : ι → BidVec K) {i j : ι} (h : j ≠ i) (b : BidVec K) :
    bidsWith c i b j = (c j).1 := by simp [bidsWith, h]

omit [Fintype ι] in
theorem bidsWith_antitone (c : ι → BidVec K) (i : ι) (b : BidVec K) (j : ι) :
    Antitone (bidsWith c i b j) := (Function.update c i b j).2.1

omit [Fintype ι] in
theorem bidsWith_nonneg (c : ι → BidVec K) (i : ι) (b : BidVec K) (j : ι) (k : Fin K) :
    0 ≤ bidsWith c i b j k := (Function.update c i b j).2.2 k

/-- For bidder `i` with the marginal values `x`, the bid vector `b'` weakly dominates `b`: it is
never worse, whatever the others bid, and sometimes better. -/
def BidDominates (A : MultiunitFormat ι K) (i : ι) (x : Fin K → ℝ) (b' b : BidVec K) : Prop :=
  (∀ c : ι → BidVec K, A.payoff (bidsWith c i b) i (totalValue x) ≤
      A.payoff (bidsWith c i b') i (totalValue x)) ∧
    ∃ c : ι → BidVec K, A.payoff (bidsWith c i b) i (totalValue x) <
      A.payoff (bidsWith c i b') i (totalValue x)

/-- No bid vector weakly dominates `b`. -/
def BidUndominated (A : MultiunitFormat ι K) (i : ι) (x : Fin K → ℝ) (b : BidVec K) : Prop :=
  ¬ ∃ b', BidDominates A i x b' b

/-- A strategy is undominated in the sense of Appendix F if and only if the bid vector of every type
is undominated for the values of this type. -/
theorem isUndominated_iff_bids {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nonempty (X i)] (A : MultiunitFormat ι K) (S : SignalStructure X)
    (val : ∀ i, X i → BidVec K) (i : ι) (α : X i → BidVec K) :
    (A.privateGame S val).IsUndominated i α ↔ ∀ t, BidUndominated A i (val i t).1 (α t) := by
  classical
  constructor
  · rintro h t ⟨b', h1, c, h2⟩
    refine h ⟨Function.update α t b', fun x a => ?_, ?_⟩
    · by_cases hx : x i = t
      · rw [hx, Function.update_self]
        have := h1 a
        rw [← hx] at this
        rw [← hx]
        exact this
      · rw [Function.update_of_ne hx]
    · obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := inferInstance
      refine ⟨Function.update x₀ i t, c, ?_⟩
      rw [Function.update_self, Function.update_self]
      have h3 : (Function.update x₀ i t) i = t := Function.update_self _ _ _
      change A.payoff _ i (totalValue (val i (Function.update x₀ i t i)).1) <
        A.payoff _ i (totalValue (val i (Function.update x₀ i t i)).1)
      rw [h3]
      exact h2
  · rintro h ⟨α', h1, x, a, h2⟩
    refine h (x i) ⟨α' (x i), fun c => ?_, a, h2⟩
    exact h1 x c

/-! ### Bids above the marginal values -/

/-- The bid vector `b` with the bids above the marginal values lowered to these values, except for
bids that are equal to another bid of the bidder which is below the value of its unit. -/
noncomputable def lowerBid (b x : Fin K → ℝ) (k : Fin K) : ℝ :=
  open Classical in if ∃ j, b j = b k ∧ b k < x j then b k else min (b k) (x k)

theorem lowerBid_le (b x : Fin K → ℝ) (k : Fin K) : lowerBid b x k ≤ b k := by
  unfold lowerBid
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem lowerBid_eq_min {b x : Fin K → ℝ} {k : Fin K} (h : ∀ j, b j = b k → x j ≤ b k) :
    lowerBid b x k = min (b k) (x k) := by
  unfold lowerBid
  exact ite_eq_right fun ⟨j, h1, h2⟩ => absurd (h j h1) (not_le.2 h2)

theorem lowerBid_eq {b x : Fin K → ℝ} {j k : Fin K} (h1 : b j = b k) (h2 : b k < x j) :
    lowerBid b x k = b k := by
  unfold lowerBid
  exact ite_eq_left ⟨j, h1, h2⟩

/-- Bids at least as high as a bid that is below the value of its unit are not lowered below it. -/
theorem le_lowerBid {b x : Fin K → ℝ} (hb : Antitone b) (hx : Antitone x) {j k : Fin K}
    (h : b j < x j) : (b j < b k → b j < lowerBid b x k) ∧ (b j ≤ b k → b j ≤ lowerBid b x k) := by
  have key : b j < b k → b j < lowerBid b x k := fun hk => by
    unfold lowerBid
    split_ifs
    · exact hk
    · refine lt_min hk (h.trans_le (hx ?_))
      by_contra h'
      exact absurd (hb (not_le.1 h').le) (not_le.2 hk)
  refine ⟨key, fun hk => ?_⟩
  rcases hk.eq_or_lt with h1 | h1
  · rw [lowerBid_eq h1 (h1 ▸ h)]; exact hk
  · exact (key h1).le

theorem lowerBid_antitone {b x : Fin K → ℝ} (hb : Antitone b) (hx : Antitone x) :
    Antitone (lowerBid b x) := by
  intro k l hkl
  by_cases h : ∃ j, b j = b l ∧ b l < x j
  · obtain ⟨j, h1, h2⟩ := h
    rw [lowerBid_eq h1 h2, ← h1]
    exact (le_lowerBid hb hx (h1 ▸ h2)).2 (h1.trans_le (hb hkl))
  · push Not at h
    rw [lowerBid_eq_min h]
    refine (min_le_min (hb hkl) (hx hkl)).trans ?_
    unfold lowerBid
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

theorem lowerBid_nonneg {b x : Fin K → ℝ} (hb : ∀ k, 0 ≤ b k) (hx : ∀ k, 0 ≤ x k) (k : Fin K) :
    0 ≤ lowerBid b x k := by
  unfold lowerBid
  split_ifs
  · exact hb k
  · exact le_min (hb k) (hx k)

variable [Nontrivial ι]

/-- If the clearing price is not equal to a bid of bidder `i` that is below the value of its unit,
lowering the excessive bids does not reduce the gain on any unit. -/
theorem lowerBid_units {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ}
    (hB : ∀ j, Antitone (B j)) (hB' : ∀ j, Antitone (B' j)) (hx : Antitone x)
    (hi : B' i = lowerBid (B i) x) (hne : ∀ j, j ≠ i → B' j = B j)
    (hp : ∀ j, B i j = clearingPrice B → x j ≤ clearingPrice B)
    {S S' : Finset (ι × Fin K)} (hS : IsWinning B S) (hS' : IsWinning B' S') (k : Fin K) :
    (if (k : ℕ) < units S i then x k - clearingPrice B else 0) ≤
      if (k : ℕ) < units S' i then x k - clearingPrice B' else 0 := by
  have hK := Fin.pos k
  have hle : ∀ j l, B' j l ≤ B j l := fun j l => by
    by_cases hj : j = i
    · subst hj; rw [hi]; exact lowerBid_le _ _ _
    · rw [hne j hj]
  have hpp : clearingPrice B' ≤ clearingPrice B := clearingPrice_mono hK hle
  by_cases h' : (k : ℕ) < units S' i
  · simp only [h', ↓reduceIte]
    have h1 := hS'.clearingPrice_le hB' h'
    rw [hi] at h1
    split_ifs with h
    · linarith
    · have h2 := hS.le_clearingPrice hB (not_lt.1 h)
      -- the unit is won only after the change
      by_cases hm : ∃ j, B i j = B i k ∧ B i k < x j
      · exfalso
        obtain ⟨j, hj1, hj2⟩ := hm
        have h3 : B i k < clearingPrice B := lt_of_le_of_ne h2 fun he =>
          absurd (hp j (hj1.trans he)) (not_le.2 (he ▸ hj2))
        have h4 : B i k < clearingPrice B' := by
          rw [lt_clearingPrice_iff hK] at h3 ⊢
          refine h3.trans (Finset.card_le_card fun c hc => ?_)
          have hc1 := (Finset.mem_filter.1 hc).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          by_cases hci : c.1 = i
          · rw [hci] at hc1 ⊢
            rw [hi, ← hj1]
            exact (le_lowerBid (hB i) hx (hj1 ▸ hj2)).1 (hj1 ▸ hc1)
          · rwa [hne _ hci]
        exact absurd (h1.trans (lowerBid_le _ _ _)) (not_le.2 h4)
      · push Not at hm
        rw [lowerBid_eq_min hm] at h1
        linarith [min_le_right (B i k) (x k)]
  · simp only [h', ↓reduceIte]
    split_ifs with h
    · have h1 := hS.clearingPrice_le hB h
      have h2 := hS'.le_clearingPrice hB' (not_lt.1 h')
      rw [hi] at h2
      rcases h1.eq_or_lt with h3 | h3
      · linarith [hp k h3.symm]
      · have h4 : lowerBid (B i) x k < B i k := (h2.trans hpp).trans_lt h3
        have h5 : lowerBid (B i) x k = min (B i k) (x k) := by
          unfold lowerBid at h4 ⊢
          split_ifs at h4 ⊢ with h6
          · exact absurd h4 (lt_irrefl _)
          · rfl
        rw [h5] at h2 h4
        rcases min_choice (B i k) (x k) with h6 | h6
        · rw [h6] at h4; exact absurd h4 (lt_irrefl _)
        · rw [h6] at h2; linarith
    · exact le_rfl

/-- **p. 191** (Krishna): lowering the excessive bids never hurts. -/
theorem lowerBid_payoff_le {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ}
    (hB : ∀ j, Antitone (B j)) (hB' : ∀ j, Antitone (B' j)) (hx : Antitone x)
    (hi : B' i = lowerBid (B i) x) (hne : ∀ j, j ≠ i → B' j = B j) :
    (uniformPrice ι K).payoff B i (totalValue x) ≤
      (uniformPrice ι K).payoff B' i (totalValue x) := by
  by_cases hp : ∀ j, B i j = clearingPrice B → x j ≤ clearingPrice B
  · have := uniformPrice_payoff_le_of_units (e := 0) fun S S' hS hS' k =>
      (lowerBid_units hB hB' hx hi hne hp hS hS' k).trans_eq (add_zero _).symm
    simpa using this
  · push Not at hp
    obtain ⟨j, h1, h2⟩ := hp
    have h3 := fun k => le_lowerBid (hB i) hx (j := j) (k := k) (h1 ▸ h2)
    refine (uniformPrice_payoff_congr (p := clearingPrice B) rfl (fun l k => ?_) (fun l k => ?_)
      i x).2.2.ge
    · by_cases hl : l = i
      · subst hl
        rw [hi, ← h1]
        exact ⟨(h3 k).1, fun h => h.trans_le (lowerBid_le _ _ _)⟩
      · rw [hne l hl]
    · by_cases hl : l = i
      · subst hl
        rw [hi, ← h1]
        exact ⟨(h3 k).2, fun h => h.trans (lowerBid_le _ _ _)⟩
      · rw [hne l hl]

/-- The bid vector that offers `q` for every unit. -/
def flatBid (K : ℕ) (q : ℝ) (hq : 0 ≤ q) : BidVec K :=
  ⟨fun _ => q, fun _ _ _ => le_rfl, fun _ => hq⟩

/-- One rival, `j`, bids `q` for all units and the others bid `0`. -/
noncomputable def oneRival (j : ι) (q : ℝ) (hq : 0 ≤ q) : ι → BidVec K :=
  fun l => if l = j then flatBid K q hq else flatBid K 0 le_rfl

omit [Fintype ι] [Nontrivial ι] in
theorem oneRival_le (j : ι) {q : ℝ} (hq : 0 ≤ q) (l : ι) (k : Fin K) :
    ((oneRival j q hq : ι → BidVec K) l).1 k ≤ q := by
  unfold oneRival
  split_ifs
  · exact le_rfl
  · exact hq

/-- If a rival bids `q` for all units, the others bid `0`, and the first bid of `i` is at least `q`,
the clearing price is `q`. -/
theorem oneRival_price {i j : ι} (hij : j ≠ i) {q : ℝ} (hq : 0 ≤ q) {b : BidVec K} {k₀ : Fin K}
    (h : q ≤ b.1 k₀) : clearingPrice (bidsWith (oneRival j q hq) i b) = q := by
  have hK := Fin.pos k₀
  refine le_antisymm (not_lt.1 fun h1 => ?_) ?_
  · rw [lt_clearingPrice_iff hK] at h1
    refine absurd h1 (not_le.2 (Nat.lt_succ_of_le ?_))
    calc bidsAbove (bidsWith (oneRival j q hq) i b) q
        ≤ (Finset.univ.image fun k : Fin K => (i, k)).card := Finset.card_le_card fun c hc => by
          have hc1 := (Finset.mem_filter.1 hc).2
          refine Finset.mem_image.2 ⟨c.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩
          by_contra hci
          rw [bidsWith_of_ne _ (Ne.symm hci)] at hc1
          exact absurd (oneRival_le j hq _ _) (not_le.2 hc1)
      _ ≤ K := Finset.card_image_le.trans_eq (by simp)
  · rw [le_clearingPrice_iff hK]
    have h2 : (i, k₀) ∉ Finset.univ.image fun k : Fin K => (j, k) := fun h3 => by
      obtain ⟨k, -, h4⟩ := Finset.mem_image.1 h3
      exact hij (Prod.ext_iff.1 h4).1
    calc K + 1 = (insert (i, k₀) (Finset.univ.image fun k : Fin K => (j, k))).card := by
          rw [Finset.card_insert_of_notMem h2, Finset.card_image_of_injective _
            fun _ _ h => (Prod.ext_iff.1 h).2]
          simp
      _ ≤ _ := Finset.card_le_card fun c hc => by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.1 hc with rfl | hc
          · rw [bidsWith_self]; exact h
          · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
            rw [bidsWith_of_ne _ hij]
            simp [oneRival, flatBid]

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- There is a price between two given numbers that is none of the bids. -/
theorem exists_between_ne (b : Fin K → ℝ) {s t : ℝ} (h : s < t) :
    ∃ q, s < q ∧ q < t ∧ ∀ k, b k ≠ q := by
  obtain ⟨q, hq, hn⟩ := (Set.Ioo_infinite h).exists_notMem_finset (Finset.univ.image b)
  exact ⟨q, hq.1, hq.2, fun k hk => hn (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)⟩

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- Comparison of two tie averages at different profiles. -/
theorem tieAverage_lt_of_forall {b b' : ι → Fin K → ℝ} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S S', IsWinning b S → IsWinning b' S' → f S < g S') :
    tieAverage b f < tieAverage b' g := by
  classical
  obtain ⟨S, hS, hle⟩ := exists_tieAverage_le b f
  refine hle.trans_lt ?_
  rw [← tieAverage_const b' (f S)]
  obtain ⟨S', hS'⟩ := exists_isWinning b'
  exact tieAverage_lt (fun S' hS' => (h S S' hS hS').le) ⟨S', hS', h S S' hS hS'⟩

/-- **p. 191** (Krishna), made precise: "bids that exceed marginal values are weakly dominated".
Suppose that bidder `i` with the values `x` submits a bid vector `b` with `b_l > x_l`, and that no
bid of his that is equal to `b_l` is below the value of its unit. Then `b` is weakly dominated by a
bid vector that lowers excessive bids and changes nothing else. -/
theorem claim_13_overbid (i : ι) (x : BidVec K) (b : BidVec K) {l : Fin K} (hl : x.1 l < b.1 l)
    (hne : ∀ j, b.1 j = b.1 l → x.1 j ≤ b.1 l) :
    ∃ b' : BidVec K, BidDominates (uniformPrice ι K) i x.1 b' b ∧ b'.1 l = x.1 l ∧
      ∀ k, b'.1 k = b.1 k ∨ x.1 k < b.1 k ∧ b'.1 k = x.1 k := by
  set b' : BidVec K := ⟨lowerBid b.1 x.1, lowerBid_antitone b.2.1 x.2.1,
    lowerBid_nonneg b.2.2 x.2.2⟩ with hb'
  have hl' : b'.1 l = x.1 l := (lowerBid_eq_min hne).trans (min_eq_right hl.le)
  have hK := Fin.pos l
  have hi : ∀ c : ι → BidVec K, bidsWith c i b' i = lowerBid (bidsWith c i b i) x.1 :=
    fun c => by
    rw [bidsWith_self, bidsWith_self]
  have ho : ∀ c : ι → BidVec K, ∀ j, j ≠ i → bidsWith c i b' j = bidsWith c i b j :=
    fun c j hj => by
    rw [bidsWith_of_ne _ hj, bidsWith_of_ne _ hj]
  refine ⟨b', ⟨fun c => lowerBid_payoff_le (bidsWith_antitone c i b) (bidsWith_antitone c i b')
    x.2.1 (hi c) (ho c), ?_⟩, hl', fun k => ?_⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_between_ne b.1 hl
    have hq0 : 0 ≤ q := (x.2.2 l).trans hq1.le
    refine ⟨oneRival j q hq0, ?_⟩
    set c : ι → BidVec K := oneRival j q hq0
    have hpr : clearingPrice (bidsWith c i b) = q := oneRival_price hj hq0 (k₀ := ⟨0, hK⟩)
      (hq2.le.trans (b.2.1 (Fin.mk_le_of_le_val (Nat.zero_le _))))
    rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq]
    refine tieAverage_lt_of_forall fun S S' hS hS' => ?_
    refine Finset.sum_lt_sum (fun k _ => lowerBid_units (bidsWith_antitone c i b)
      (bidsWith_antitone c i b') x.2.1 (hi c) (ho c) (fun k hk => ?_) hS hS' k)
      ⟨l, Finset.mem_univ _, ?_⟩
    · rw [hpr, bidsWith_self] at hk
      exact absurd hk (hq3 k)
    · have h1 : (l : ℕ) < units S i := by
        by_contra h
        have := hS.le_clearingPrice (bidsWith_antitone c i b) (not_lt.1 h)
        rw [hpr, bidsWith_self] at this
        linarith
      simp only [h1, ↓reduceIte]
      rw [hpr]
      split_ifs with h2
      · have := hS'.clearingPrice_le (bidsWith_antitone c i b') h2
        rw [bidsWith_self, hl'] at this
        linarith
      · linarith
  · change lowerBid b.1 x.1 k = _ ∨ _ ∧ lowerBid b.1 x.1 k = _
    unfold lowerBid
    split_ifs
    · exact Or.inl rfl
    · rcases lt_or_ge (x.1 k) (b.1 k) with h | h
      · exact Or.inr ⟨h, min_eq_right h.le⟩
      · exact Or.inl (min_eq_left h)

end Krishna.MultiunitPrivate
