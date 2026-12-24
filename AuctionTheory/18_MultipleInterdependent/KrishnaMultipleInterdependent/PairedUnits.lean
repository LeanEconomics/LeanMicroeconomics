/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenStrategies
import KrishnaMultipleInterdependent.GeneralizedVCG

/-!
# Two bidders: break-even bids for each unit

Krishna, *Auction Theory*, §18.1.2, pp. 256-258.

With two bidders the `K`-unit Vickrey auction consists of `K` second-price auctions: the `k`-th unit
of bidder `i` is the unit `l = K - k + 1` of the other bidder `j`.

* `claim_18_decomposition`: this decomposition for arbitrary bids without ties across bidders.
* `pairedUnit V i k`: the two-bidder, single-unit valuations `(v_k^i, v_l^j)`. They inherit the
  single crossing condition, and Chapter 9 supplies the break-even path `(φ_k^i, φ_l^j)` of (18.3).
* `unitBid V i k t`: the bid `β_k^i(t) = (φ_k^i)⁻¹(t)`; `equation_18_3` collects its properties.
* `unitBid_antitone`: `β_{k+1}^i ≤ β_k^i`, so the bids of one bidder form a bid vector.
* `unitBid_wins`, `unitBid_loses`: at the bids of all the units, winning is profitable and efficient
  exactly for the units that are won.

The marginal values at the signals `0` are assumed to be `0`, as in Chapters 6 and 9. Otherwise the
equations (18.3) need not have a solution at low prices.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {K : ℕ}

/-- In a two-bidder auction the competing bids of `i` are the bids of the other bidder. -/
theorem competing_two {b : Fin 2 → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i j : Fin 2}
    (hij : i ≠ j) (k : Fin K) : competing b i k = b j k :=
  competing_of_two hb hij.symm (fun l => by omega) k

/-- **p. 256** (Krishna): with two bidders the `K`-unit Vickrey auction can be decomposed into `K`
second-price auctions. In the auction for his `k`-th unit bidder `i`, with the bid `b_k^i` and the
value `y k`, competes with bidder `j`, whose bid is `b_{K-k+1}^j`. If no two bids that compete in
this way are equal, the units won and the payoff are those of the `K` separate auctions together. If
there are ties, the Vickrey auction draws the units jointly, and the separate auctions draw them one
by one. -/
theorem claim_18_decomposition {b : Fin 2 → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    (h0 : ∀ j k, 0 ≤ b j k) {i j : Fin 2} (hij : i ≠ j) (hne : ∀ k, b i k ≠ b j (Fin.rev k))
    (y : Fin K → ℝ) :
    (∀ S, IsWinning b S → ∀ k : Fin K, (k : ℕ) < units S i ↔ b j (Fin.rev k) < b i k) ∧
      (vickrey (Fin 2) K).payoff b i (totalValue y) =
        ∑ k, (PrivateValues.secondPrice (Fin 2) 0).payoff
          (fun m => if m = i then b i k else b m (Fin.rev k)) i (y k) := by
  have hwin : ∀ S, IsWinning b S → ∀ k : Fin K, (k : ℕ) < units S i ↔
      b j (Fin.rev k) < b i k := by
    intro S hS k
    rw [← competing_two hb hij]
    constructor
    · intro h
      refine lt_of_le_of_ne (hS.competing_le hb h) ?_
      rw [competing_two hb hij]
      exact (hne k).symm
    · intro h
      by_contra hk
      exact absurd (hS.le_competing hb (not_lt.1 hk)) (not_le.2 h)
  refine ⟨hwin, ?_⟩
  rw [vickrey_payoff_eq]
  refine tieAverage_eq fun S hS => Finset.sum_congr rfl fun k _ => ?_
  set c : Fin 2 → ℝ := fun m => if m = i then b i k else b m (Fin.rev k) with hc
  have hci : c i = b i k := by simp [hc]
  have hcj : c j = b j (Fin.rev k) := by simp [hc, hij.symm]
  have hhr : PrivateValues.highestRival c i = b j (Fin.rev k) := by
    obtain ⟨m, hm, h⟩ := PrivateValues.exists_highestRival_eq c i
    obtain rfl : m = j := by omega
    rw [h, hcj]
  have hc0 : ∀ m, 0 ≤ c m := fun m => by
    simp only [hc]
    split_ifs
    exacts [h0 _ _, h0 _ _]
  have h2 := PrivateValues.claim_2_a c hc0 i (y k)
  rw [hhr, hci] at h2
  change (if (k : ℕ) < units S i then y k - competing b i (Fin.rev k) else 0) = _
  rw [competing_two hb hij]
  by_cases hk : (k : ℕ) < units S i
  · simp only [hk, ↓reduceIte]
    exact (h2.1 ((hwin S hS k).1 hk)).symm
  · simp only [hk, ↓reduceIte]
    exact (h2.2.1 (lt_of_le_of_ne (not_lt.1 fun h => hk ((hwin S hS k).2 h)) (hne k))).symm

/-! ### The paired units -/

variable (V : MultiunitValuations (Fin 2) K)

/-- The valuations in the second-price auction for the `k`-th unit of bidder `i`: he has the value
`v_k^i`, and the other bidder `j` has the value `v_{K-k+1}^j`. -/
def pairedUnit (i : Fin 2) (k : Fin K) : Valuations (Fin 2) :=
  V.slice fun j => if j = i then k else Fin.rev k

/-- The `k`-th unit of one bidder is the unit `K - k + 1` of the other one. -/
theorem pairedUnit_other {i j : Fin 2} (hij : i ≠ j) (k : Fin K) :
    pairedUnit V j (Fin.rev k) = pairedUnit V i k := by
  unfold pairedUnit
  congr 1
  funext m
  have : m = i ∨ m = j := by omega
  rcases this with rfl | rfl
  · simp [hij]
  · simp [hij.symm]

variable {V}

/-- The own value in the paired unit. -/
theorem pairedUnit_v_self (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2) (k : Fin K) (x : Fin 2 → ℝ) :
    (pairedUnit V i k).v i x = V.v i k x := by
  simp [pairedUnit, MultiunitValuations.slice, hzero]

/-- The other bidder's value in the paired unit. -/
theorem pairedUnit_v_other (hzero : ∀ i k, V.v i k 0 = 0) {i j : Fin 2} (hij : i ≠ j) (k : Fin K)
    (x : Fin 2 → ℝ) : (pairedUnit V i k).v j x = V.v j (Fin.rev k) x := by
  simp [pairedUnit, MultiunitValuations.slice, hzero, hij.symm]

/-- If `v_k^i = v_{K-k+1}^j`, these values are among the `K` highest: at most `k - 1` values of `i`
and at most `K - k` values of `j` are higher. -/
theorem amongHighest_of_paired {x : Fin 2 → ℝ} (hx : x ∈ V.box) {i j : Fin 2} (hij : i ≠ j)
    {k : Fin K} (h : V.v i k x = V.v j (Fin.rev k) x) :
    lowestWinningBid (V.marginals x) ≤ V.v i k x := by
  refine MultiunitValuations.amongHighest_of_competing hx le_rfl ?_
  rw [MultiunitValuations.competingValues, competing_two (V.marginals_antitone hx) hij]
  exact h.ge

/-- The multiunit single crossing condition gives the single crossing condition of Chapter 9 for
every pair of units. -/
theorem pairedUnit_singleCrossing (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (i : Fin 2) (k : Fin K) : (pairedUnit V i k).SingleCrossing := by
  intro m n hmn x hx hm hn
  have heq := le_antisymm (hn m) (hm n)
  have hor : m = i ∨ n = i := by omega
  rcases hor with rfl | rfl
  · rw [pairedUnit_v_self hzero, pairedUnit_v_other hzero hmn] at heq
    have := hV n m hmn (Fin.rev k) k x hx heq.symm (heq ▸ amongHighest_of_paired hx hmn heq)
    simpa [pairedUnit, MultiunitValuations.slice, hmn.symm] using this
  · rw [pairedUnit_v_self hzero, pairedUnit_v_other hzero hmn.symm] at heq
    have := hV n m hmn k (Fin.rev k) x hx heq.symm (amongHighest_of_paired hx hmn.symm heq.symm)
    simpa [pairedUnit, MultiunitValuations.slice, hmn] using this

/-- Break-even paths exist for every pair of units. -/
theorem pairedUnit_paths (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2)
    (k : Fin K) : HasBreakEvenPaths (pairedUnit V i k) :=
  averageCrossing_hasBreakEvenPaths ((averageCrossing_iff_singleCrossing (Fintype.card_fin 2)).2
    (pairedUnit_singleCrossing hV hzero i k))

variable (V) in
/-- **The bid `β_k^i(t)`** (Krishna, p. 257) of bidder `i` with the signal `t` for his `k`-th unit:
the price at which the break-even path of the paired unit reaches `t`. -/
noncomputable def unitBid (i : Fin 2) (k : Fin K) (t : ℝ) : ℝ :=
  exitTime (pairedUnit V i k) V.ω i t

/-- The bid of the other bidder in terms of the same paired unit. -/
theorem unitBid_other {i j : Fin 2} (hij : i ≠ j) (k : Fin K) (t : ℝ) :
    unitBid V j (Fin.rev k) t = exitTime (pairedUnit V i k) V.ω j t := by
  rw [unitBid, pairedUnit_other V hij]

theorem unitBid_nonneg (i : Fin 2) (k : Fin K) (t : ℝ) : 0 ≤ unitBid V i k t := exitTime_nonneg i t

/-- **(18.3)** (Krishna, p. 257). For bidder `i`, his unit `k` and the unit `l = K - k + 1` of
bidder `j` there are functions `φ_k^i` and `φ_l^j` of the price, the components of `φ`, that are
continuous, start at `0`, and satisfy `v_k^i(φ_k^i(p), φ_l^j(p)) = p = v_l^j(φ_k^i(p), φ_l^j(p))` at
all prices up to `min (β_k^i(ω_i), β_l^j(ω_j))`, where one of them reaches the highest signal (in
the book the upper bound is misprinted). They are increasing there, and the bids are their
inverses. -/
theorem equation_18_3 (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) {i j : Fin 2}
    (hij : i ≠ j) (k : Fin K) :
    ∃ φ : ℝ → Fin 2 → ℝ, φ 0 = 0 ∧ ContinuousOn φ (Set.Ici 0) ∧ (∀ p, 0 ≤ p → φ p ∈ V.box) ∧
      (∀ p, 0 ≤ p → p ≤ min (unitBid V i k (V.ω i)) (unitBid V j (Fin.rev k) (V.ω j)) →
        V.v i k (φ p) = p ∧ V.v j (Fin.rev k) (φ p) = p) ∧
      (∀ p q, 0 ≤ p → p < q →
        q ≤ min (unitBid V i k (V.ω i)) (unitBid V j (Fin.rev k) (V.ω j)) → ∀ m, φ p m < φ q m) ∧
      (∀ t ∈ Set.Icc 0 (V.ω i), φ (unitBid V i k t) i = t) ∧
      ∀ t ∈ Set.Icc 0 (V.ω j), φ (unitBid V j (Fin.rev k) t) j = t := by
  have H := pairedUnit_paths hV hzero i k
  have hA := (averageCrossing_iff_singleCrossing (Fintype.card_fin 2)).2
    (pairedUnit_singleCrossing hV hzero i k)
  have hω : V.ω ∈ (pairedUnit V i k).box := (pairedUnit V i k).omega_mem
  refine ⟨breakEvenPath (pairedUnit V i k) V.ω, breakEvenPath_zero H hω, breakEvenPath_cont H hω,
    fun p hp => breakEvenPath_mem H hω hp, fun p hp hle => ?_, fun p q hp hpq hq m => ?_,
    fun t ht => breakEvenPath_exitTime H hω ht.1 ht.2, fun t ht => ?_⟩
  · rw [le_min_iff, unitBid_other hij] at hle
    constructor
    · rw [← pairedUnit_v_self hzero]
      exact v_eq_of_le_exitTime H hω le_rfl hp hle.1
    · rw [← pairedUnit_v_other hzero hij]
      exact v_eq_of_le_exitTime H hω le_rfl hp hle.2
  · rw [le_min_iff, unitBid_other hij] at hq
    refine breakEvenPath_strict hA hω hp hpq ?_
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · exact (lt_exitTime_iff H hω le_rfl hp).1 (hpq.trans_le hq.1)
    · exact (lt_exitTime_iff H hω le_rfl hp).1 (hpq.trans_le hq.2)
  · rw [unitBid_other hij]
    exact breakEvenPath_exitTime H hω ht.1 ht.2

/-- The bids increase in the signal. -/
theorem unitBid_strictMono (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2)
    (k : Fin K) : StrictMonoOn (unitBid V i k) (Set.Icc 0 (V.ω i)) :=
  exitTime_strictMono (pairedUnit_paths hV hzero i k) (pairedUnit V i k).omega_mem i

/-- **p. 257** (Krishna): `β_{k+1}^i ≤ β_k^i`, so that `β^i(t)` is a bid vector. The book derives
this from `v_{k+1}^i ≤ v_k^i` and `v_{l-1}^j ≥ v_l^j`; the proof also uses the single crossing
condition. -/
theorem unitBid_antitone (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (V.ω i)) : Antitone fun k => unitBid V i k t := by
  intro k k' hkk
  obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := exists_ne i |>.imp fun _ h => h.symm
  have H := pairedUnit_paths hV hzero i k
  have H' := pairedUnit_paths hV hzero i k'
  have hω : V.ω ∈ (pairedUnit V i k).box := (pairedUnit V i k).omega_mem
  have hω' : V.ω ∈ (pairedUnit V i k').box := (pairedUnit V i k').omega_mem
  by_contra hlt
  simp only [not_le] at hlt
  set p := unitBid V i k t with hp
  have hp0 : 0 ≤ p := unitBid_nonneg i k t
  -- the two paths at the price `p`
  set z := breakEvenPath (pairedUnit V i k) V.ω p with hz
  set z' := breakEvenPath (pairedUnit V i k') V.ω p with hz'
  have hzb : z ∈ V.box := breakEvenPath_mem H hω hp0
  have hzb' : z' ∈ V.box := breakEvenPath_mem H' hω' hp0
  have hzi : z i = t := breakEvenPath_exitTime H hω ht.1 ht.2
  have hzi' : z' i < t := (lt_exitTime_iff H' hω' ht.2 hp0).1 hlt
  have hv : V.v i k z = p := by
    rw [← pairedUnit_v_self hzero]; exact v_exitTime H hω ht.2
  have hv' : V.v i k' z' = p := by
    rw [← pairedUnit_v_self hzero]; exact v_eq_of_le_exitTime H' hω' ht.2 hp0 hlt.le
  have hw' : V.v j (Fin.rev k') z' ≤ p := by
    rw [← pairedUnit_v_other hzero hij]; exact ((breakEvenPath_spec H' hω' hp0).2.2 j).1
  have h1 : p ≤ V.v i k z' := hv' ▸ V.decreasing i z' hzb' hkk
  have h2 : V.v j (Fin.rev k) z' ≤ p :=
    (V.decreasing j z' hzb' (Fin.rev_le_rev.2 hkk)).trans hw'
  have hzj : z j < z' j := by
    by_contra h
    have hle : z' ≤ z := by
      intro m
      have hm : m = i ∨ m = j := by omega
      rcases hm with rfl | rfl
      · exact hzi ▸ hzi'.le
      · exact not_lt.1 h
    exact absurd (V.v_strict i k hzb' hzb hle (hzi ▸ hzi')) (not_lt.2 (hv.trans_le h1))
  have hw : V.v j (Fin.rev k) z = p := by
    have := ((breakEvenPath_spec H hω hp0).2.2 j).2 (hzj.trans_le (hzb'.2 j))
    rwa [pairedUnit_v_other hzero hij] at this
  -- lower the signal of `i`, then raise the signal of `j`
  have hSC := pairedUnit_singleCrossing hV hzero i k
  set a := Function.update z i (z' i) with ha
  have hab : a ∈ V.box := Valuations.update_mem_Icc hzb ⟨hzb'.1 i, hzb'.2 i⟩
  have hlow : V.v i k a < V.v j (Fin.rev k) a := by
    by_contra h
    have hmax : IsMaximal (pairedUnit V i k).v a i := by
      intro m
      have hm : m = i ∨ m = j := by omega
      rcases hm with rfl | rfl
      · exact le_rfl
      · rw [pairedUnit_v_other hzero hij, pairedUnit_v_self hzero]; exact not_lt.1 h
    have := Valuations.singleCrossing_raise hSC hab hmax (t := z i) (by simpa [ha, hzi] using hzi')
      (hzb.2 i) hij.symm
    rw [ha, Function.update_idem, Function.update_eq_self, pairedUnit_v_other hzero hij,
      pairedUnit_v_self hzero, hv, hw] at this
    exact lt_irrefl _ this
  have hmax : IsMaximal (pairedUnit V i k).v a j := by
    intro m
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · rw [pairedUnit_v_other hzero hij, pairedUnit_v_self hzero]; exact hlow.le
    · exact le_rfl
  have := Valuations.singleCrossing_raise hSC hab hmax (t := z' j)
    (by simpa [ha, hij.symm] using hzj) (hzb'.2 j) hij
  have he : Function.update a j (z' j) = z' := by
    funext m
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · simp [ha, hij]
    · simp
  rw [he, pairedUnit_v_other hzero hij, pairedUnit_v_self hzero] at this
  exact absurd (this.trans_le h2) (not_lt.2 h1)

/-- **pp. 257-258** (Krishna). Suppose that bidder `i`'s bid for his unit `k` is at least the bid of
`j` for the paired unit, which is the price. Then at the true signals the unit is worth at least the
price to `i`, and at least as much as to `j`. Both inequalities are strict if the bids differ. -/
theorem unitBid_wins (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) {i j : Fin 2}
    (hij : i ≠ j) (k : Fin K) {x : Fin 2 → ℝ} (hx : x ∈ V.box) :
    (unitBid V j (Fin.rev k) (x j) ≤ unitBid V i k (x i) →
      unitBid V j (Fin.rev k) (x j) ≤ V.v i k x ∧ V.v j (Fin.rev k) x ≤ V.v i k x) ∧
    (unitBid V j (Fin.rev k) (x j) < unitBid V i k (x i) →
      unitBid V j (Fin.rev k) (x j) < V.v i k x ∧ V.v j (Fin.rev k) x < V.v i k x) := by
  have H := pairedUnit_paths hV hzero i k
  have hω : V.ω ∈ (pairedUnit V i k).box := (pairedUnit V i k).omega_mem
  rw [unitBid_other hij]
  set q := exitTime (pairedUnit V i k) V.ω j (x j) with hq
  have hq0 : 0 ≤ q := exitTime_nonneg _ _
  set z := breakEvenPath (pairedUnit V i k) V.ω q with hz
  have hzb : z ∈ V.box := breakEvenPath_mem H hω hq0
  have hzj : z j = x j := breakEvenPath_exitTime H hω (hx.1 j) (hx.2 j)
  have hvj : V.v j (Fin.rev k) z = q := by
    rw [← pairedUnit_v_other hzero hij]; exact v_exitTime H hω (hx.2 j)
  have hxz : Function.update z i (x i) = x := by
    funext m
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · simp
    · simp [hij.symm, hzj]
  have hstrict : q ≤ unitBid V i k (x i) → z i < x i →
      q < V.v i k x ∧ V.v j (Fin.rev k) x < V.v i k x := by
    intro hle hlt
    have hvi : V.v i k z = q := by
      rw [← pairedUnit_v_self hzero]; exact v_eq_of_le_exitTime H hω (hx.2 i) hq0 hle
    have hmax : IsMaximal (pairedUnit V i k).v z i := by
      intro m
      have hm : m = i ∨ m = j := by omega
      rcases hm with rfl | rfl
      · exact le_rfl
      · rw [pairedUnit_v_other hzero hij, pairedUnit_v_self hzero, hvi, hvj]
    have h1 := Valuations.singleCrossing_raise (pairedUnit_singleCrossing hV hzero i k) hzb hmax hlt
      (hx.2 i) hij.symm
    rw [hxz, pairedUnit_v_other hzero hij, pairedUnit_v_self hzero] at h1
    refine ⟨?_, h1⟩
    have h2 := V.v_strict i k hzb hx (fun m => ?_) hlt
    · rwa [hvi] at h2
    · have hm : m = i ∨ m = j := by omega
      rcases hm with rfl | rfl
      exacts [hlt.le, hzj.le]
  constructor
  · intro hle
    have hzx := breakEvenPath_mono H hω hq0 hle i
    rw [unitBid, breakEvenPath_exitTime H hω (hx.1 i) (hx.2 i)] at hzx
    rcases hzx.lt_or_eq with hlt | heq
    · exact ⟨(hstrict hle hlt).1.le, (hstrict hle hlt).2.le⟩
    · have : z = x := by rw [← hxz, ← heq, Function.update_eq_self]
      have hvi : V.v i k z = q := by
        rw [← pairedUnit_v_self hzero]; exact v_eq_of_le_exitTime H hω (hx.2 i) hq0 hle
      rw [← this, hvi, hvj]
      exact ⟨le_rfl, le_rfl⟩
  · intro hlt
    exact hstrict hlt.le ((lt_exitTime_iff H hω (hx.2 i) hq0).1 hlt)

/-- **p. 257** (Krishna). If bidder `i`'s bid for his unit `k` is at most the bid of `j` for the
paired unit, then the price that `i` would have to pay for it is at least its value to him. -/
theorem unitBid_loses (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) {i j : Fin 2}
    (hij : i ≠ j) (k : Fin K) {x : Fin 2 → ℝ} (hx : x ∈ V.box)
    (h : unitBid V i k (x i) ≤ unitBid V j (Fin.rev k) (x j)) :
    V.v i k x ≤ unitBid V j (Fin.rev k) (x j) := by
  have H := pairedUnit_paths hV hzero i k
  have hω : V.ω ∈ (pairedUnit V i k).box := (pairedUnit V i k).omega_mem
  rw [unitBid_other hij] at h ⊢
  set q := exitTime (pairedUnit V i k) V.ω j (x j) with hq
  have hq0 : 0 ≤ q := exitTime_nonneg _ _
  have hz := breakEvenPath_spec H hω hq0
  have h1 : x ≤ breakEvenPath (pairedUnit V i k) V.ω q := by
    intro m
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · exact (exitTime_le_iff H hω (hx.2 _) hq0).1 h
    · exact (breakEvenPath_exitTime H hω (hx.1 _) (hx.2 _)).ge
  refine (V.v_mono i k hx (breakEvenPath_mem H hω hq0) h1).trans ?_
  rw [← pairedUnit_v_self hzero]
  exact (hz.2.2 i).1

end Krishna.MultipleInterdependent
