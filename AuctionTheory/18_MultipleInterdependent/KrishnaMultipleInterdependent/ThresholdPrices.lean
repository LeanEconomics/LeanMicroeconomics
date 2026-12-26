/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.GeneralizedVCG
import KrishnaMultipleInterdependent.CompetingBids

/-!
# Winning signals and prices in the generalized VCG mechanism

Krishna, *Auction Theory*, §18.1.1, pp. 253-254. The signals of the others are fixed.

* `V.winningSignals x i k`: the signals of buyer `i` at which `v_k^i` is at least the competing bid
  that unit `k` must defeat, and `V.threshold x i k` their infimum, the book's `y_k^i(x^{-i})`.
* `V.price x i k`: the competing bid at the threshold, the book's `p_k^i`.
* `RaisesAbove`: the global form of the crossing condition that the mechanism needs. The multiunit
  single crossing condition implies it, `SingleCrossing.raisesAbove`.
* `threshold_isLeast`: the infimum is attained if buyer `i` can win unit `k` at all.
* `RaisesAbove.price_le` and `RaisesAbove.le_price`: buyer `i` values a unit at least at its price
  if it is efficient to give it to him, and at most at its price if it is not.
* `claim_18_thresholds_monotone`, `claim_18_next_threshold`, `claim_18_threshold_value`,
  `claim_18_surplus`: the statements of pp. 253-254 on thresholds and prices.

If buyer `i` cannot win unit `k` at any signal, there is no threshold; the definitions then give
irrelevant numbers, which never enter a payment.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

namespace MultiunitValuations

variable (V : MultiunitValuations ι K)

/-- The signals of buyer `i` with which his value for unit `k` is at least the competing bid that it
must defeat, `v_k^i(z, x^{-i}) ≥ c_{K-k+1}^{-i}(z, x^{-i})` (Krishna, p. 253). -/
def winningSignals (x : ι → ℝ) (i : ι) (k : Fin K) : Set ℝ :=
  {z ∈ Set.Icc 0 (V.ω i) | V.competingValues (Function.update x i z) i (Fin.rev k) ≤
    V.v i k (Function.update x i z)}

/-- `y_k^i(x^{-i})` (Krishna, p. 253): the smallest signal for `i` with which he wins `k` units. -/
noncomputable def threshold (x : ι → ℝ) (i : ι) (k : Fin K) : ℝ := sInf (V.winningSignals x i k)

/-- `p_k^i = c_{K-k+1}^{-i}(y_k^i(x^{-i}), x^{-i})` (Krishna, p. 253): the price of the `k`-th unit
for buyer `i`. -/
noncomputable def price (x : ι → ℝ) (i : ι) (k : Fin K) : ℝ :=
  V.competingValues (Function.update x i (V.threshold x i k)) i (Fin.rev k)

/-- **The global crossing condition**: if the value of buyer `i` for unit `k` is at least the
competing bid that it must defeat, then it is higher than that bid at every higher signal of `i`. -/
def RaisesAbove : Prop :=
  ∀ x ∈ V.box, ∀ i k, V.competingValues x i (Fin.rev k) ≤ V.v i k x → ∀ t, x i < t → t ≤ V.ω i →
    V.competingValues (Function.update x i t) i (Fin.rev k) < V.v i k (Function.update x i t)

variable {V}

/-- The multiunit single crossing condition implies the global crossing condition. -/
theorem SingleCrossing.raisesAbove [Nontrivial ι] (hV : V.SingleCrossing) : V.RaisesAbove :=
  fun _ hx _ _ h _ ht ht' => competing_raise hV hx le_rfl h ht ht'

/-- The winning signals do not depend on the own report. -/
theorem winningSignals_update (x : ι → ℝ) (i : ι) (z : ℝ) (k : Fin K) :
    V.winningSignals (Function.update x i z) i k = V.winningSignals x i k := by
  simp only [winningSignals, Function.update_idem]

/-- The threshold does not depend on the own report. -/
theorem threshold_update (x : ι → ℝ) (i : ι) (z : ℝ) (k : Fin K) :
    V.threshold (Function.update x i z) i k = V.threshold x i k := by
  rw [threshold, winningSignals_update, threshold]

/-- **p. 255** (Krishna): the prices that a buyer pays are independent of his own report. -/
theorem price_update (x : ι → ℝ) (i : ι) (z : ℝ) (k : Fin K) :
    V.price (Function.update x i z) i k = V.price x i k := by
  rw [price, threshold_update, Function.update_idem, price]

/-- The own signal is a winning signal for unit `k` iff `v_k^i(x) ≥ c_{K-k+1}^{-i}(x)`. -/
theorem mem_winningSignals_self {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) (k : Fin K) :
    x i ∈ V.winningSignals x i k ↔ V.competingValues x i (Fin.rev k) ≤ V.v i k x := by
  simp only [winningSignals, Set.mem_sep_iff, Function.update_eq_self]
  exact and_iff_right ⟨hx.1 i, hx.2 i⟩

/-- If buyer `i` can win unit `k`, there is a smallest signal with which he does: the infimum in the
definition of the threshold is a minimum. -/
theorem threshold_isLeast [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    (h : (V.winningSignals x i k).Nonempty) :
    IsLeast (V.winningSignals x i k) (V.threshold x i k) := by
  have hc : IsClosed (V.winningSignals x i k) :=
    isClosed_Icc.isClosed_le (V.competingValues_continuousOn hx i _)
      (V.continuousOn_update hx i i k)
  exact ⟨hc.csInf_mem h ⟨0, fun z hz => hz.1.1⟩, fun z hz => csInf_le ⟨0, fun z hz => hz.1.1⟩ hz⟩

/-- At a positive threshold the value for unit `k` is at most the competing bid: below the threshold
the unit is not won. -/
theorem le_competing_threshold [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    (h : (V.winningSignals x i k).Nonempty) (h0 : 0 < V.threshold x i k) :
    V.v i k (Function.update x i (V.threshold x i k)) ≤ V.price x i k := by
  have hy := threshold_isLeast hx h
  set y := V.threshold x i k with hydef
  have hle : nhdsWithin y (Set.Iio y) ≤ nhdsWithin y (Set.Icc 0 (V.ω i)) := by
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [Ico_mem_nhdsLT h0] with r hr
    exact ⟨hr.1, hr.2.le.trans hy.1.1.2⟩
  refine le_of_tendsto_of_tendsto ((V.continuousOn_update hx i i k y hy.1.1).mono_left hle)
    ((V.competingValues_continuousOn hx i _ y hy.1.1).mono_left hle) ?_
  filter_upwards [Ico_mem_nhdsLT h0] with r hr
  by_contra hr'
  exact absurd (hy.2 ⟨⟨hr.1, hr.2.le.trans hy.1.1.2⟩, (not_le.1 hr').le⟩) (not_le.2 hr.2)

/-- **p. 254** (Krishna): at a positive threshold the value for the unit equals the competing bid,
`v_k^i = c_{K-k+1}^{-i}`, and so does the price. -/
theorem claim_18_threshold_value [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    (h : (V.winningSignals x i k).Nonempty) (h0 : 0 < V.threshold x i k) :
    V.price x i k = V.v i k (Function.update x i (V.threshold x i k)) :=
  le_antisymm (threshold_isLeast hx h).1.2 (le_competing_threshold hx h h0)

/-- A marginal value does not decrease if the own signal alone increases. -/
theorem v_update_mono {x : ι → ℝ} (hx : x ∈ V.box) (i j : ι) (k : Fin K) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ V.ω i) :
    V.v j k (Function.update x i s) ≤ V.v j k (Function.update x i t) :=
  V.v_mono j k (Valuations.update_mem_Icc hx ⟨hs, hst.trans ht⟩)
    (Valuations.update_mem_Icc hx ⟨hs.trans hst, ht⟩) (update_le_update_iff.2
      ⟨hst, fun _ _ => le_rfl⟩)

/-- A marginal value increases if the own signal alone increases. -/
theorem v_update_strict {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) (k : Fin K) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ V.ω i) :
    V.v i k (Function.update x i s) < V.v i k (Function.update x i t) :=
  V.v_strict i k (Valuations.update_mem_Icc hx ⟨hs, hst.le.trans ht⟩)
    (Valuations.update_mem_Icc hx ⟨hs.trans hst.le, ht⟩) (update_le_update_iff.2
      ⟨hst.le, fun _ _ => le_rfl⟩) (by simpa using hst)

/-- **p. 255** (Krishna): if unit `k` goes to buyer `i` in an efficient allocation, its price is at
most its value to him. -/
theorem price_le [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    (h : V.competingValues x i (Fin.rev k) ≤ V.v i k x) : V.price x i k ≤ V.v i k x := by
  have hself := (mem_winningSignals_self hx i k).2 h
  have hy := threshold_isLeast hx ⟨_, hself⟩
  refine hy.1.2.trans ?_
  have := v_update_mono hx i i k hy.1.1.1 (hy.2 hself) (hx.2 i)
  rwa [Function.update_eq_self] at this

/-- **p. 255** (Krishna): if the value of unit `k` to buyer `i` is not above the competing bid, its
price is at least its value to him, provided that he can win the unit at some report. -/
theorem RaisesAbove.le_price [Nontrivial ι] (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box)
    {i : ι} {k : Fin K} (h : V.v i k x ≤ V.competingValues x i (Fin.rev k))
    (hne : (V.winningSignals x i k).Nonempty) : V.v i k x ≤ V.price x i k := by
  have hy := threshold_isLeast hx hne
  have hxy : x i ≤ V.threshold x i k := by
    by_contra hlt
    rw [not_le] at hlt
    have := hV _ (Valuations.update_mem_Icc hx hy.1.1) i k hy.1.2 (x i) (by simpa using hlt)
      (hx.2 i)
    rw [Function.update_idem, Function.update_eq_self] at this
    exact absurd h (not_le.2 this)
  rcases (hx.1 i).lt_or_eq with h0 | h0
  · refine le_trans ?_ (le_competing_threshold hx hne (h0.trans_le hxy))
    have := v_update_mono hx i i k (hx.1 i) hxy hy.1.1.2
    rwa [Function.update_eq_self] at this
  · rcases hxy.lt_or_eq with hlt | heq
    · refine le_trans ?_ (le_competing_threshold hx hne ((hx.1 i).trans_lt hlt))
      have := v_update_mono hx i i k (hx.1 i) hlt.le hy.1.1.2
      rwa [Function.update_eq_self] at this
    · rw [price, ← heq, Function.update_eq_self]
      exact h

/-- **p. 253** (Krishna): "if `l < k`, then `y_l^i(x^{-i}) ≤ y_k^i(x^{-i})`". Buyer `i` has to be
able to win unit `k`; otherwise `y_k^i` does not exist. -/
theorem claim_18_thresholds_monotone [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {l k : Fin K} (hlk : l ≤ k) (h : (V.winningSignals x i k).Nonempty) :
    (V.winningSignals x i l).Nonempty ∧ V.threshold x i l ≤ V.threshold x i k := by
  have hsub : V.winningSignals x i k ⊆ V.winningSignals x i l := fun z hz =>
    ⟨hz.1, (competing_antitone _ i (Fin.rev_le_rev.2 hlk)).trans (hz.2.trans
      (V.decreasing i _ (Valuations.update_mem_Icc hx hz.1) hlk))⟩
  exact ⟨h.mono hsub, (threshold_isLeast hx (h.mono hsub)).2
    (hsub (threshold_isLeast hx h).1)⟩

/-- Buyer `i` wins a unit in an efficient allocation only with a signal at or above its threshold.
With a signal above the threshold he wins it in every efficient allocation, and his surplus on the
unit is positive (Krishna, pp. 253-254). -/
theorem claim_18_surplus [Nontrivial ι] (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {k : Fin K} (h : (V.winningSignals x i k).Nonempty) :
    (V.competingValues x i (Fin.rev k) ≤ V.v i k x ↔ V.threshold x i k ≤ x i) ∧
      (V.threshold x i k < x i →
        V.competingValues x i (Fin.rev k) < V.v i k x ∧ V.price x i k < V.v i k x) := by
  have hy := threshold_isLeast hx h
  have key : V.threshold x i k < x i → V.competingValues x i (Fin.rev k) < V.v i k x ∧
      V.price x i k < V.v i k x := by
    intro hlt
    constructor
    · have := hV _ (Valuations.update_mem_Icc hx hy.1.1) i k hy.1.2 (x i) (by simpa using hlt)
        (hx.2 i)
      rwa [Function.update_idem, Function.update_eq_self] at this
    · refine hy.1.2.trans_lt ?_
      have := v_update_strict hx i k hy.1.1.1 hlt (hx.2 i)
      rwa [Function.update_eq_self] at this
  refine ⟨⟨fun hle => hy.2 ((mem_winningSignals_self hx i k).2 hle), fun hle => ?_⟩, key⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact (key hlt).1.le
  · rw [← mem_winningSignals_self hx, ← heq]
    exact hy.1

/-- **p. 253** (Krishna): "if buyer `i` wins `k^i` units when he reports his true signal `x^i`, then
`x^i ≤ y_{k^i+1}^i(x^{-i})`", for every way to break ties. -/
theorem claim_18_next_threshold [Nontrivial ι] (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box)
    {i : ι} {S : Finset (ι × Fin K)} (hS : IsWinning (V.marginals x) S) {k : Fin K}
    (hk : (k : ℕ) = units S i) (h : (V.winningSignals x i k).Nonempty) :
    x i ≤ V.threshold x i k := by
  by_contra hlt
  exact absurd (hS.le_competing (V.marginals_antitone hx) hk.ge)
    (not_le.2 ((claim_18_surplus hV hx h).2 (not_le.1 hlt)).1)

end MultiunitValuations

end Krishna.MultipleInterdependent
