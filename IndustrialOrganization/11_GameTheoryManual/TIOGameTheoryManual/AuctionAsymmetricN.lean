/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.AuctionAsymmetric

/-!
# Asymmetric equilibria of the `n`-bidder first-bid auction

Tirole, footnote 18 and Exercise 11.10 (p. 435) with `n ≥ 2` bidders who may use different
(pure or mixed) strategies; valuations i.i.d. `F(t) = t^α`, ties broken uniformly at random.

* **Winning probability against heterogeneous rivals** (`fbWinAsym`): the sum over the set `S` of
  tied rivals of `∏_{S} T_j ∏_{∉ S} G_j / (|S| + 1)`; bounds `∏ G ≤ W ≤ ∏ (G + T)`, equality
  without rival atoms, strict upper bound with one (`fbWinAsym_ge`, `_le`, `_eq`, `_lt`,
  `_pos`); with identical rivals it is the symmetric `fbWinN` (`fbWinAsym_const`,
  `fbPayAsym_const`).
* **Structure of an equilibrium** (`AsymEqN`): every positive type wins with positive
  probability, atoms allowed (`fb_asymN_pos`, via the bidder with the largest essential
  infimum of bids); no atoms (`fb_asymN_noatom`: overbidding a shared atom, and a gap of each
  other bidder just below a solo atom); against `∏_{j ≠ i} G_j` each bidder's bids are strictly
  increasing with own rank `G_i(b_i(t)) = t^α` (`fb_asymN_mono`, `_flat`, `_order`, `_rank`,
  `_lt`).
* **Pairwise comparison** (`fb_asymN_cmp`, `fb_asymN_prop`): for bidders `i ≠ k` the common
  factor `∏_{j ∉ {i, k}} G_j` cancels and the Maskin-Riley/Lebrun ratio argument applies; it
  needs no "no gaps" lemma (gaps of either bidder are handled at the supremum). Hence all bid
  distributions are equal (`fb_asymN_equal`) and the symmetric argument pins every bid
  (`fb_asymN_core`).
* **Results**: `exercise_11_10_asym` (pure, measurable strategies) and
  `exercise_11_10_mixed_asym` (Markov kernels): every equilibrium is the symmetric linear one on
  `(0, 1]`, type `0` bidding `≤ 0`; nonvacuous (`exercise_11_10_asym_instance`).
-/

namespace TIO.GameTheoryManual

open MeasureTheory Filter Topology Set ProbabilityTheory Finset

/-! ### Winning against heterogeneous rivals with random tie-breaking -/

/-- **Winning probability against heterogeneous rivals.** Bidder `i` bids `c` against the other
bidders `j ≠ i`, who independently bid below `c` with probability `G j c` and exactly `c` with
probability `T j c`; the object goes to a highest bidder and ties are broken uniformly at random.
Summing over the set `S` of rivals tied at `c` (all others below), the probability is
`∑_S ∏_{j ∈ S} T_j(c) ∏_{j ∉ S} G_j(c) / (|S| + 1)`. -/
noncomputable def fbWinAsym {n : ℕ} (G T : Fin n → ℝ → ℝ) (i : Fin n) (c : ℝ) : ℝ :=
  ∑ S ∈ (univ.erase i).powerset,
    (∏ j ∈ S, T j c) * (∏ j ∈ univ.erase i \ S, G j c) / (S.card + 1)

variable {n : ℕ} {α : ℝ} {G T : Fin n → ℝ → ℝ} {R : Fin n → BidRel}

/-- The winning probability is at least `∏_{j ≠ i} G_j(c)` (win when every rival bids below). -/
theorem fbWinAsym_ge (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ) :
    ∏ j ∈ univ.erase i, G j c ≤ fbWinAsym G T i c := by
  unfold fbWinAsym
  have h := Finset.single_le_sum (f := fun S : Finset (Fin n) =>
      (∏ j ∈ S, T j c) * (∏ j ∈ univ.erase i \ S, G j c) / (S.card + 1))
    (fun S _ => by
      have := Finset.prod_nonneg fun j (_ : j ∈ S) => hT j c
      have := Finset.prod_nonneg fun j (_ : j ∈ univ.erase i \ S) => hG j c
      positivity) (Finset.empty_mem_powerset (univ.erase i))
  simpa using h

/-- The winning probability is at most `∏_{j ≠ i} (G_j(c) + T_j(c))` (win every tie). -/
theorem fbWinAsym_le (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ) :
    fbWinAsym G T i c ≤ ∏ j ∈ univ.erase i, (G j c + T j c) := by
  have e : ∏ j ∈ univ.erase i, (G j c + T j c) =
      ∑ S ∈ (univ.erase i).powerset, (∏ j ∈ S, T j c) * ∏ j ∈ univ.erase i \ S, G j c := by
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun j _ => add_comm _ _
  rw [e]
  unfold fbWinAsym
  refine Finset.sum_le_sum fun S _ => ?_
  have h0 : 0 ≤ (∏ j ∈ S, T j c) * ∏ j ∈ univ.erase i \ S, G j c := by
    have := Finset.prod_nonneg fun j (_ : j ∈ S) => hT j c
    have := Finset.prod_nonneg fun j (_ : j ∈ univ.erase i \ S) => hG j c
    positivity
  exact div_le_self h0 (by have := (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card); linarith)

/-- The winning probability is nonnegative. -/
theorem fbWinAsym_nonneg (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ) :
    0 ≤ fbWinAsym G T i c :=
  (Finset.prod_nonneg fun j _ => hG j c).trans (fbWinAsym_ge hG hT i c)

/-- Without rival atoms at `c` the winning probability is `∏_{j ≠ i} G_j(c)`. -/
theorem fbWinAsym_eq (i : Fin n) (c : ℝ) (h : ∀ j ∈ univ.erase i, T j c = 0) :
    fbWinAsym G T i c = ∏ j ∈ univ.erase i, G j c := by
  unfold fbWinAsym
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro S hS hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
    rw [Finset.prod_eq_zero hj (h j (Finset.mem_powerset.1 hS hj)), zero_mul, zero_div]
  · intro h'
    exact absurd (Finset.empty_mem_powerset _) h'

/-- The term of the tied set `S* = {j ≠ i : T_j(c) > 0}` is positive when every rival bids at
most `c` with positive probability. -/
theorem fbWinAsym_term_pos (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ)
    (h : ∀ j ∈ univ.erase i, 0 < G j c + T j c) :
    0 < (∏ j ∈ (univ.erase i).filter (fun j => 0 < T j c), T j c) *
      ∏ j ∈ univ.erase i \ (univ.erase i).filter (fun j => 0 < T j c), G j c := by
  apply mul_pos
  · exact Finset.prod_pos fun j hj => (Finset.mem_filter.1 hj).2
  · refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_sdiff, Finset.mem_filter] at hj
    have hT0 : T j c = 0 := le_antisymm (not_lt.1 fun h' => hj.2 ⟨hj.1, h'⟩) (hT j c)
    have := h j hj.1
    linarith

/-- If every rival bids at most `c` with positive probability, the winning probability at `c` is
positive. -/
theorem fbWinAsym_pos (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ)
    (h : ∀ j ∈ univ.erase i, 0 < G j c + T j c) : 0 < fbWinAsym G T i c := by
  unfold fbWinAsym
  refine Finset.sum_pos' (fun S _ => ?_) ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _),
    div_pos (fbWinAsym_term_pos hT i c h) (by positivity)⟩
  have := Finset.prod_nonneg fun j (_ : j ∈ S) => hT j c
  have := Finset.prod_nonneg fun j (_ : j ∈ univ.erase i \ S) => hG j c
  positivity

/-- With a rival atom at `c` and `∏_{j ≠ i} (G_j + T_j)(c) > 0`, the winning probability at `c`
is strictly below `∏_{j ≠ i} (G_j + T_j)(c)`: overbidding wins the ties for sure. -/
theorem fbWinAsym_lt (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ)
    (hat : ∃ j ∈ univ.erase i, 0 < T j c) (hpos : 0 < ∏ j ∈ univ.erase i, (G j c + T j c)) :
    fbWinAsym G T i c < ∏ j ∈ univ.erase i, (G j c + T j c) := by
  have hfac : ∀ j ∈ univ.erase i, 0 < G j c + T j c := by
    intro j hj
    by_contra hle
    push Not at hle
    have h0 : G j c + T j c = 0 := le_antisymm hle (add_nonneg (hG j c) (hT j c))
    rw [Finset.prod_eq_zero hj h0] at hpos
    exact lt_irrefl _ hpos
  have e : ∏ j ∈ univ.erase i, (G j c + T j c) =
      ∑ S ∈ (univ.erase i).powerset, (∏ j ∈ S, T j c) * ∏ j ∈ univ.erase i \ S, G j c := by
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun j _ => add_comm _ _
  rw [e]
  unfold fbWinAsym
  set Sx := (univ.erase i).filter (fun j => 0 < T j c) with hSx
  refine Finset.sum_lt_sum (fun S _ => ?_) ⟨Sx, Finset.mem_powerset.2 (Finset.filter_subset _ _),
    ?_⟩
  · have h0 : 0 ≤ (∏ j ∈ S, T j c) * ∏ j ∈ univ.erase i \ S, G j c := by
      have := Finset.prod_nonneg fun j (_ : j ∈ S) => hT j c
      have := Finset.prod_nonneg fun j (_ : j ∈ univ.erase i \ S) => hG j c
      positivity
    exact div_le_self h0 (by have := (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card); linarith)
  · have hp := fbWinAsym_term_pos hT i c hfac
    obtain ⟨j, hj, hTj⟩ := hat
    have hcard : (1 : ℝ) ≤ Sx.card := by
      have : 0 < Sx.card := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hTj⟩⟩
      exact_mod_cast this
    exact div_lt_self hp (by linarith)

/-! ### Equilibria of the `n`-bidder auction with possibly different strategies -/

/-- The hypotheses of a (possibly asymmetric, possibly mixed) equilibrium of the `n`-bidder
auction: bidder `i` has bid distribution `(G i, T i)` with bids `R i` (`BidDist`), every type
uses some bid, and every bid is a best reply against the other bidders (`fbWinAsym`). -/
structure AsymEqN {n : ℕ} (α : ℝ) (G T : Fin n → ℝ → ℝ) (R : Fin n → BidRel) : Prop where
  /-- Each bidder's bid distribution. -/
  dist : ∀ i, BidDist α (G i) (T i) (R i)
  /-- Every type of every bidder uses some bid. -/
  uses : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, R i t c
  /-- Every bid is a best reply. -/
  best : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R i t c → ∀ d,
    (t - d) * fbWinAsym G T i d ≤ (t - c) * fbWinAsym G T i c

/-- Bidding above `c` wins with probability at least `∏_{j ≠ i} (G_j + T_j)(c)`. -/
theorem AsymEqN.jump (h : AsymEqN α G T R) (i : Fin n) {c d : ℝ} (hcd : c < d) :
    ∏ j ∈ univ.erase i, (G j c + T j c) ≤ fbWinAsym G T i d :=
  (Finset.prod_le_prod₀ (fun j _ => add_nonneg ((h.dist j).nonneg_G c) ((h.dist j).nonneg_T c))
    fun j _ => (h.dist j).add_le c d hcd).trans
    (fbWinAsym_ge (fun j => (h.dist j).nonneg_G) (fun j => (h.dist j).nonneg_T) i d)

/-- Bidding below `c` wins with probability at most `∏_{j ≠ i} G_j(c)`. -/
theorem AsymEqN.below (h : AsymEqN α G T R) (i : Fin n) {c d : ℝ} (hdc : d < c) :
    fbWinAsym G T i d ≤ ∏ j ∈ univ.erase i, G j c :=
  (fbWinAsym_le (fun j => (h.dist j).nonneg_G) (fun j => (h.dist j).nonneg_T) i d).trans
    (Finset.prod_le_prod₀ (fun j _ => add_nonneg ((h.dist j).nonneg_G d) ((h.dist j).nonneg_T d))
      fun j _ => (h.dist j).add_le d c hdc)

/-- The winning probability is nondecreasing in the bid. -/
theorem AsymEqN.mono (h : AsymEqN α G T R) (i : Fin n) {c d : ℝ} (hcd : c ≤ d) :
    fbWinAsym G T i c ≤ fbWinAsym G T i d := by
  rcases eq_or_lt_of_le hcd with e | hlt
  · rw [e]
  · exact (fbWinAsym_le (fun j => (h.dist j).nonneg_G) (fun j => (h.dist j).nonneg_T) i c).trans
      (h.jump i hlt)

/-- **Pigeonhole for products.** If a finite product of nonnegative nondecreasing functions
vanishes below `t`, one factor vanishes below `t`. -/
theorem fb_prod_zero_pigeon {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf0 : ∀ j c, 0 ≤ f j c) (hmono : ∀ j c c', c ≤ c' → f j c ≤ f j c') {t : ℝ}
    (h : ∀ c < t, ∏ j ∈ s, f j c = 0) : ∃ j ∈ s, ∀ c < t, f j c = 0 := by
  by_contra hne
  push Not at hne
  have hch : ∀ j, ∃ c, j ∈ s → c < t ∧ f j c ≠ 0 := fun j => by
    by_cases hj : j ∈ s
    · obtain ⟨c, hc, hfc⟩ := hne j hj
      exact ⟨c, fun _ => ⟨hc, hfc⟩⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose g hg using hch
  rcases s.eq_empty_or_nonempty with he | hs
  · have := h (t - 1) (by linarith)
    rw [he, Finset.prod_empty] at this
    exact one_ne_zero this
  · set c := s.sup' hs g with hc
    have hct : c < t := (Finset.sup'_lt_iff hs).2 fun j hj => (hg j hj).1
    have := h c hct
    rw [Finset.prod_eq_zero_iff] at this
    obtain ⟨j, hj, hfj⟩ := this
    have hle := hmono j (g j) c (Finset.le_sup' g hj)
    have := lt_of_le_of_ne (hf0 j (g j)) (Ne.symm (hg j hj).2)
    linarith

/-- A product over a finset of nonnegative numbers is positive only if every factor is. -/
theorem fb_prod_pos_factor {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hf : ∀ j ∈ s, 0 ≤ f j)
    (hp : 0 < ∏ j ∈ s, f j) : ∀ j ∈ s, 0 < f j := by
  intro j hj
  by_contra hle
  push Not at hle
  rw [Finset.prod_eq_zero hj (le_antisymm hle (hf j hj))] at hp
  exact lt_irrefl _ hp

/-- **Positivity** (`n` bidders, atoms allowed). Every type `t ∈ (0, 1]` of every bidder wins
with positive probability. Otherwise some rival bids at least `t` almost surely; among the
bidders `l` doing so take one with the largest essential infimum `e` of bids: a type below `t`
of any bidder never bids above `e` (he would win with probability zero only if some bidder bid
above his bid almost surely), so this bidder bids exactly `e` at some type below `t`, which
forces another such bidder to bid above `e` almost surely, and that bidder's low types bid at
most `e`, a contradiction. -/
theorem fb_asymN_pos (h : AsymEqN α G T R) :
    ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → 0 < fbWinAsym G T i c := by
  classical
  have hG := fun j => (h.dist j).nonneg_G
  have hT := fun j => (h.dist j).nonneg_T
  intro i t ht c0 hc0
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  by_contra hnot
  have hW0 : fbWinAsym G T i c0 = 0 := le_antisymm (not_lt.1 hnot) (fbWinAsym_nonneg hG hT i c0)
  have hbelow : ∀ c' < t, ∏ j ∈ univ.erase i, G j c' = 0 := by
    intro c' hc'
    have h1 := h.best i t htI c0 hc0 c'
    rw [hW0, mul_zero] at h1
    have h2 := fbWinAsym_ge hG hT i c'
    have h3 : 0 ≤ ∏ j ∈ univ.erase i, G j c' := Finset.prod_nonneg fun j _ => hG j c'
    have : fbWinAsym G T i c' = 0 := by
      by_contra hne
      have := mul_pos (by linarith : 0 < t - c')
        (lt_of_le_of_ne (fbWinAsym_nonneg hG hT i c') (Ne.symm hne))
      linarith
    linarith
  obtain ⟨k, hk, hk0⟩ := fb_prod_zero_pigeon _ hG (fun j c c' hcc => (h.dist j).mono hcc) hbelow
  set J := (univ : Finset (Fin n)).filter (fun l => ∀ c' < t, G l c' = 0) with hJ
  have hkJ : k ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩
  set e : Fin n → ℝ := fun l => sSup {c | G l c = 0} with he
  have hZne : ∀ l ∈ J, ({c | G l c = 0} : Set ℝ).Nonempty := fun l hl =>
    ⟨t - 1, (Finset.mem_filter.1 hl).2 _ (by linarith)⟩
  have hZbdd : ∀ l, BddAbove ({c | G l c = 0} : Set ℝ) := fun l => by
    obtain ⟨b, hb⟩ := (h.dist l).exists_pos
    refine ⟨b, fun c hc => ?_⟩
    by_contra hcb
    have := (h.dist l).mono (not_le.1 hcb).le
    rw [show G l c = 0 from hc] at this
    linarith
  have hZle : ∀ l c, G l c = 0 → c ≤ e l := fun l c hc => le_csSup (hZbdd l) hc
  have hGe : ∀ l ∈ J, G l (e l) = 0 := fun l hl => (h.dist l).left_cont fun c hc => by
    obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup (hZne l hl) hc
    exact le_antisymm (((h.dist l).mono hcc'.le).trans_eq hc') (hG l c)
  have hte : ∀ l ∈ J, t ≤ e l := fun l hl => by
    by_contra hlt
    push Not at hlt
    have := hZle l ((e l + t) / 2) ((Finset.mem_filter.1 hl).2 _ (by linarith))
    linarith
  obtain ⟨j, hjJ, hmax⟩ := J.exists_max_image e ⟨k, hkJ⟩
  -- a zero winning probability at `c` means some bidder bids above `c` almost surely
  have hzero : ∀ m c, fbWinAsym G T m c = 0 → t ≤ c → ∃ l ∈ J, G l c = 0 := by
    intro m c hWc htc
    by_contra hne
    push Not at hne
    have : ∀ l ∈ univ.erase m, 0 < G l c + T l c := by
      intro l _
      by_contra hle
      push Not at hle
      have hGl : G l c = 0 := le_antisymm (by linarith [hT l c]) (hG l c)
      refine hne l (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c' hc' => ?_⟩) hGl
      exact le_antisymm (((h.dist l).mono (by linarith : c' ≤ c)).trans_eq hGl) (hG l c')
    have := fbWinAsym_pos hG hT m c this
    linarith
  -- no type below `t` bids above `e j`
  have hKF : ∀ m, ∀ y ∈ Ioo (0 : ℝ) t, ∀ c, R m y c → e j < c → False := by
    intro m y hy c hc hlt
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans ht.2⟩
    have h1 := h.best m y hyI c hc y
    rw [sub_self, zero_mul] at h1
    have hyc : y < c := by linarith [hy.2, hte j hjJ]
    have hWc : fbWinAsym G T m c = 0 := by
      by_contra hne
      have := mul_neg_of_neg_of_pos (by linarith : y - c < 0)
        (lt_of_le_of_ne (fbWinAsym_nonneg hG hT m c) (Ne.symm hne))
      linarith
    obtain ⟨l, hlJ, hGl⟩ := hzero m c hWc (by linarith [hte j hjJ])
    have := hZle l c hGl
    have := hmax l hlJ
    linarith
  by_cases hex : ∃ y ∈ Ioo (0 : ℝ) t, R j y (e j)
  · obtain ⟨y, hy, hRy⟩ := hex
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans ht.2⟩
    have h1 := h.best j y hyI (e j) hRy y
    rw [sub_self, zero_mul] at h1
    have hye : y < e j := lt_of_lt_of_le hy.2 (hte j hjJ)
    have hWe : fbWinAsym G T j (e j) = 0 := by
      by_contra hne
      have := mul_neg_of_neg_of_pos (by linarith : y - e j < 0)
        (lt_of_le_of_ne (fbWinAsym_nonneg hG hT j (e j)) (Ne.symm hne))
      linarith
    -- some bidder `l` bids above `e j` almost surely; its low types bid at most `e j`
    have hpos' : ¬ ∀ l ∈ univ.erase j, 0 < G l (e j) + T l (e j) := fun hall => by
      have := fbWinAsym_pos hG hT j (e j) hall
      linarith
    push Not at hpos'
    obtain ⟨l, _, hl⟩ := hpos'
    have := (h.dist l).below_ge (e j) t ht.1.le ht.2 fun z hz c'' hc'' =>
      not_lt.1 fun hlt => hKF l z hz c'' hc'' hlt
    linarith [Real.rpow_pos_of_pos ht.1 α]
  · push Not at hex
    have := (h.dist j).below_ge_lt (e j) t ht.1.le ht.2 fun z hz c'' hc'' =>
      lt_of_le_of_ne (not_lt.1 fun hlt => hKF j z hz c'' hc'' hlt)
        fun e' => hex z hz (e' ▸ hc'')
    rw [hGe j hjJ] at this
    linarith [Real.rpow_pos_of_pos ht.1 α]

/-- Every type `t ∈ (0, 1]` of every bidder bids at most his valuation. -/
theorem fb_asymN_le (h : AsymEqN α G T R) :
    ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → c ≤ t := by
  intro i t ht c hc
  have h1 := h.best i t ⟨ht.1.le, ht.2⟩ c hc t
  rw [sub_self, zero_mul] at h1
  by_contra hlt
  push Not at hlt
  have := mul_neg_of_neg_of_pos (by linarith : t - c < 0) (fb_asymN_pos h i t ht c hc)
  linarith

/-- **No atoms** (`n` bidders). No bidder's bid distribution has an atom. If bidder `j` had an
atom at `c`, an atom type `x₀ > c` wins with positive probability (`fb_asymN_pos`); no other
bidder has an atom at `c` (else `x₀` overbids); every other bidder `k` leaves a gap just below
`c` (as in the two-bidder case, with the product of the remaining bidders' distributions as a
common factor), so `x₀` can lower his bid without lowering his probability of winning. -/
theorem fb_asymN_noatom (h : AsymEqN α G T R) : ∀ j c, T j c = 0 := by
  classical
  have hG := fun j => (h.dist j).nonneg_G
  have hT := fun j => (h.dist j).nonneg_T
  intro j c
  by_contra hne
  obtain ⟨x0, hx0, hx0c, hRx0⟩ := (h.dist j).witness c hne
  have hx0I : x0 ∈ Icc (0 : ℝ) 1 := ⟨hx0.1.le, hx0.2⟩
  have hτ : 0 < T j c := lt_of_le_of_ne (hT j c) (Ne.symm hne)
  have hown := h.best j x0 hx0I c hRx0
  have hw : 0 < fbWinAsym G T j c := fb_asymN_pos h j x0 hx0 c hRx0
  have hcx0 : c < x0 := lt_of_le_of_ne (fb_asymN_le h j x0 hx0 c hRx0) (Ne.symm hx0c)
  -- (1) no other bidder has an atom at `c`
  have hNA1 : ∀ k ∈ univ.erase j, T k c = 0 := by
    by_contra hex
    push Not at hex
    obtain ⟨k, hk, hTk⟩ := hex
    have hpos := lt_of_lt_of_le hw (fbWinAsym_le hG hT j c)
    exact fb_overbid (W := fun d => fbWinAsym G T j d) hcx0 hw.le
      (fbWinAsym_lt hG hT j c ⟨k, hk, lt_of_le_of_ne (hT k c) (Ne.symm hTk)⟩ hpos)
      (fun ε hε => h.jump j (by linarith)) hown
  have hweq := fbWinAsym_eq (G := G) (T := T) j c hNA1
  have hGpos : ∀ l ∈ univ.erase j, 0 < G l c :=
    fb_prod_pos_factor (fun l _ => hG l c) (hweq ▸ hw)
  -- (2) every other bidder leaves a gap just below `c`
  have hNA2 : ∀ k, ∃ g > 0, k ≠ j → G k (c - g) = G k c := by
    intro k
    by_cases hkj : k = j
    · exact ⟨1, one_pos, fun h' => absurd hkj h'⟩
    refine (fun hgap => ?_ : (∃ g > 0, G k (c - g) = G k c) → _) ?_
    · obtain ⟨g, hg, hgk⟩ := hgap
      exact ⟨g, hg, fun _ => hgk⟩
    have hjk : j ∈ univ.erase k := Finset.mem_erase.2 ⟨Ne.symm hkj, Finset.mem_univ _⟩
    set P := ∏ l ∈ (univ.erase k).erase j, G l c with hP
    have hPpos : 0 < P := Finset.prod_pos fun l hl => by
      have := Finset.mem_erase.1 hl
      exact hGpos l (Finset.mem_erase.2 ⟨this.1, Finset.mem_univ _⟩)
    set M := ∏ l ∈ univ.erase k, G l c with hM
    have hMeq : M = G j c * P := by
      rw [hM, hP]; exact (Finset.mul_prod_erase _ (fun l => G l c) hjk).symm
    have hAeq : ∏ l ∈ univ.erase k, (G l c + T l c) = M + T j c * P := by
      rw [← Finset.mul_prod_erase _ (fun l => G l c + T l c) hjk, hMeq, hP]
      have : ∏ l ∈ (univ.erase k).erase j, (G l c + T l c) = ∏ l ∈ (univ.erase k).erase j, G l c :=
        Finset.prod_congr rfl fun l hl => by
          rw [hNA1 l (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hl).1, Finset.mem_univ _⟩),
            add_zero]
      rw [this]
      ring
    have hjump : ∀ d, c < d → M + T j c * P ≤ fbWinAsym G T k d := fun d hd => by
      rw [← hAeq]; exact h.jump k hd
    have hbel : ∀ d, d < c → fbWinAsym G T k d ≤ M := fun d hd => h.below k hd
    have hτP : 0 < T j c * P := mul_pos hτ hPpos
    by_cases hα' : ∃ y0 ∈ Ioc (0 : ℝ) 1, c < y0 ∧ ∃ c0, R k y0 c0 ∧ c0 < c
    · obtain ⟨y0, hy0, hcy0, c0, hRc0, hc0c⟩ := hα'
      have hy0I : y0 ∈ Icc (0 : ℝ) 1 := ⟨hy0.1.le, hy0.2⟩
      have hown0 := h.best k y0 hy0I c0 hRc0
      have hW0 := fb_asymN_pos h k y0 hy0 c0 hRc0
      have hMpos : 0 < M := lt_of_lt_of_le hW0 (hbel c0 hc0c)
      have hbound : ∀ y ∈ Ioc (0 : ℝ) 1, c < y → ∀ c'', R k y c'' → c'' < c →
          (y - c) * (T j c * P) ≤ (c - c'') * M := by
        intro y hy hcy c'' hc'' hc''c
        by_contra hlt
        push Not at hlt
        have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
        have hWc'' := hbel c'' hc''c
        have hW''0 := fbWinAsym_nonneg hG hT k c''
        set ε := ((y - c) * (T j c * P) - (c - c'') * M) / (2 * (M + T j c * P)) with hε
        have hKτ : 0 < M + T j c * P := by linarith
        have hε0 : 0 < ε := by rw [hε]; apply div_pos <;> linarith
        have hεy : ε < y - c := by
          rw [hε, div_lt_iff₀ (by linarith)]
          nlinarith
        have h1 := h.best k y hyI c'' hc'' (c + ε)
        have h2 := hjump (c + ε) (by linarith)
        have h3 : (y - (c + ε)) * (M + T j c * P) ≤ (y - c'') * M := by
          calc (y - (c + ε)) * (M + T j c * P)
              ≤ (y - (c + ε)) * fbWinAsym G T k (c + ε) :=
                mul_le_mul_of_nonneg_left h2 (by linarith)
            _ ≤ (y - c'') * fbWinAsym G T k c'' := h1
            _ ≤ (y - c'') * M := mul_le_mul_of_nonneg_left hWc'' (by linarith)
        have h4 : ε * (2 * (M + T j c * P)) = (y - c) * (T j c * P) - (c - c'') * M := by
          rw [hε]; field_simp
        nlinarith
      set g := (y0 - c) * (T j c * P) / M with hg
      have hg0 : 0 < g := by rw [hg]; exact div_pos (mul_pos (by linarith) hτP) hMpos
      have hc0g : c0 ≤ c - g := by
        have := hbound y0 hy0 hcy0 c0 hRc0 hc0c
        have : g ≤ c - c0 := by
          rw [hg, div_le_iff₀ hMpos]
          nlinarith
        linarith
      have hgap : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ c'', R k x c'' → ¬(c - g / 2 ≤ c'' ∧ c'' < c) := by
        intro x hx c'' hc'' ⟨h1, h2⟩
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        rcases lt_or_ge x y0 with hxy | hxy
        · have hle : c'' ≤ c0 := by
            by_contra hlt
            push Not at hlt
            have hm := h.mono k hlt.le
            have e1 := hown0 c''
            have e2 := h.best k x hxI c'' hc'' c0
            have hle' : (y0 - x) * fbWinAsym G T k c'' ≤ (y0 - x) * fbWinAsym G T k c0 := by
              nlinarith
            have heq' : fbWinAsym G T k c'' = fbWinAsym G T k c0 :=
              le_antisymm (le_of_mul_le_mul_left hle' (by linarith)) hm
            rw [heq'] at e2
            have : c'' * fbWinAsym G T k c0 ≤ c0 * fbWinAsym G T k c0 := by nlinarith
            have := le_of_mul_le_mul_right this hW0
            linarith
          linarith
        · have hcx : c < x := lt_of_lt_of_le hcy0 hxy
          have hb := hbound x hx hcx c'' hc'' h2
          have : g ≤ c - c'' := by
            rw [hg, div_le_iff₀ hMpos]
            nlinarith
          linarith
      exact ⟨g / 2, by linarith, (h.dist k).gap (c - g / 2) c (by linarith) hgap⟩
    · push Not at hα'
      exfalso
      rcases le_or_gt c 0 with hc0 | hc0
      · have hG0 : G k c = 0 := (h.dist k).zero_of_ge c fun x hx c' hc' =>
          hα' x hx (by linarith [hx.1]) c' hc'
        have := hGpos k (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ _⟩)
        linarith
      have hc1 : c < 1 := lt_of_lt_of_le hcx0 hx0.2
      have hlow : ∀ c' < c, ∏ l ∈ univ.erase k, G l c' = 0 := by
        intro c' hc'
        by_contra hne'
        have hpos : 0 < ∏ l ∈ univ.erase k, G l c' :=
          lt_of_le_of_ne (Finset.prod_nonneg fun l _ => hG l c') (Ne.symm hne')
        set hh := min (1 - c) ((c - c') * (∏ l ∈ univ.erase k, G l c') / 2) with hhdef
        have hh0 : 0 < hh := lt_min (by linarith) (by have := sub_pos.2 hc'; positivity)
        have hmin := min_le_left (1 - c) ((c - c') * (∏ l ∈ univ.erase k, G l c') / 2)
        set y := c + hh with hy
        have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        obtain ⟨c'', hc''⟩ := h.uses k y hyI
        have hcc'' : c ≤ c'' := hα' y ⟨by linarith, hyI.2⟩ (by linarith) c'' hc''
        have h1 := h.best k y hyI c'' hc'' c'
        have hW1 : fbWinAsym G T k c'' ≤ 1 :=
          (fbWinAsym_le hG hT k c'').trans (Finset.prod_le_one₀
            (fun l _ => add_nonneg (hG l c'') (hT l c'')) fun l _ => (h.dist l).le_one c'')
        have hW0 := fbWinAsym_nonneg hG hT k c''
        have h2 : (y - c'') * fbWinAsym G T k c'' ≤ hh := by
          rcases le_or_gt (y - c'') 0 with hneg | hpos'
          · have := mul_nonpos_of_nonpos_of_nonneg hneg hW0
            linarith
          · have : (y - c'') * fbWinAsym G T k c'' ≤ (y - c'') * 1 :=
              mul_le_mul_of_nonneg_left hW1 hpos'.le
            linarith
        have h3 : (c - c') * ∏ l ∈ univ.erase k, G l c' ≤ (y - c') * fbWinAsym G T k c' := by
          have := fbWinAsym_ge hG hT k c'
          nlinarith
        have h4 : hh ≤ (c - c') * (∏ l ∈ univ.erase k, G l c') / 2 := min_le_right _ _
        have : 0 < (c - c') * ∏ l ∈ univ.erase k, G l c' := mul_pos (by linarith) hpos
        linarith
      obtain ⟨l, hl, hl0⟩ := fb_prod_zero_pigeon _ hG (fun j c c' hcc => (h.dist j).mono hcc)
        hlow
      have hGl : G l c = 0 := (h.dist l).left_cont hl0
      by_cases hlj : l = j
      · subst hlj
        have := (h.dist l).below_ge_lt c c hc0.le hc1.le fun z hz c''' hc''' =>
          lt_of_le_of_lt (fb_asymN_le h l z ⟨hz.1, hz.2.le.trans hc1.le⟩ c''' hc''') hz.2
        rw [hGl] at this
        linarith [Real.rpow_pos_of_pos hc0 α]
      · have := hGpos l (Finset.mem_erase.2 ⟨hlj, Finset.mem_univ _⟩)
        linarith
  -- (3) bidder `j`'s atom types lower their bid into the common gap
  choose g hg0 hgk using hNA2
  obtain ⟨k0, _, hk0⟩ := (univ : Finset (Fin n)).exists_min_image g ⟨j, Finset.mem_univ _⟩
  set δ := g k0 with hδ
  have hδ0 : 0 < δ := hg0 k0
  have hflat : ∀ k ∈ univ.erase j, G k (c - δ) = G k c := by
    intro k hk
    have hkj := (Finset.mem_erase.1 hk).1
    have h1 := (h.dist k).mono (show c - g k ≤ c - δ by linarith [hk0 k (Finset.mem_univ _)])
    have h2 := (h.dist k).mono (show c - δ ≤ c by linarith)
    rw [hgk k hkj] at h1
    linarith
  have hWlow : fbWinAsym G T j c ≤ fbWinAsym G T j (c - δ) := by
    rw [hweq]
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun k hk => (hflat k hk).symm)) ?_
    exact fbWinAsym_ge hG hT j (c - δ)
  have hdev := hown (c - δ)
  have : (x0 - c) * fbWinAsym G T j c < (x0 - (c - δ)) * fbWinAsym G T j c := by nlinarith
  have : (x0 - (c - δ)) * fbWinAsym G T j c ≤ (x0 - (c - δ)) * fbWinAsym G T j (c - δ) :=
    mul_le_mul_of_nonneg_left hWlow (by linarith)
  linarith

/-! ### Each bidder against the product of his rivals' distributions -/

/-- Without atoms bidder `i`'s type `t` maximises `(t − d) ∏_{j ≠ i} G_j(d)`. -/
theorem fb_asymN_best (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R i t c → ∀ d,
      (t - d) * ∏ j ∈ univ.erase i, G j d ≤ (t - c) * ∏ j ∈ univ.erase i, G j c := by
  intro i t ht c hc d
  have := h.best i t ht c hc d
  rwa [fbWinAsym_eq i d fun j _ => hT0 j d, fbWinAsym_eq i c fun j _ => hT0 j c] at this

/-- The product of the rivals' distributions is nondecreasing. -/
theorem fb_asymN_Hmono (h : AsymEqN α G T R) (i : Fin n) {c c' : ℝ} (hcc : c ≤ c') :
    ∏ j ∈ univ.erase i, G j c ≤ ∏ j ∈ univ.erase i, G j c' :=
  Finset.prod_le_prod₀ (fun j _ => (h.dist j).nonneg_G c) fun j _ => (h.dist j).mono hcc

/-- Every type in `(0, 1]` beats all rivals with positive probability. -/
theorem fb_asymN_Hpos (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) :
    ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → 0 < ∏ j ∈ univ.erase i, G j c := by
  intro i t ht c hc
  have := fb_asymN_pos h i t ht c hc
  rwa [fbWinAsym_eq i c fun j _ => hT0 j c] at this

/-- Revealed preference for bidder `i` against `H = ∏_{j ≠ i} G_j`. -/
theorem fb_asymN_mono (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) (i : Fin n) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R i x c → R i t c' →
      ∏ j ∈ univ.erase i, G j c ≤ ∏ j ∈ univ.erase i, G j c' := by
  intro x hx t ht hxt c c' hc hc'
  have h1 := fb_asymN_best h hT0 i t ht c' hc' c
  have h2 := fb_asymN_best h hT0 i x hx c hc c'
  have : (t - x) * ∏ j ∈ univ.erase i, G j c ≤ (t - x) * ∏ j ∈ univ.erase i, G j c' := by
    nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- No flat at a positive level for bidder `i` (it would be an atom). -/
theorem fb_asymN_flat (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    (i : Fin n) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R i x c → R i t c' →
      ∏ j ∈ univ.erase i, G j c = ∏ j ∈ univ.erase i, G j c' →
      0 < ∏ j ∈ univ.erase i, G j c' → False := by
  intro x hx t ht hxt c c' hc hc' hq hpos
  set x' := (2 * x + t) / 3 with hx'
  set t' := (x + 2 * t) / 3 with ht'
  have hz : ∀ z ∈ Icc x' t', ∀ c'', R i z c'' → c'' = c := by
    intro z hz c'' hc''
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1, hx.1], by linarith [hz.2, ht.2]⟩
    have hxz : x < z := by linarith [hz.1]
    have hzt : z < t := by linarith [hz.2]
    have hq'' : ∏ j ∈ univ.erase i, G j c'' = ∏ j ∈ univ.erase i, G j c' :=
      le_antisymm (fb_asymN_mono h hT0 i z hzI t ht hzt c'' c' hc'' hc')
        (hq ▸ fb_asymN_mono h hT0 i x hx z hzI hxz c c'' hc hc'')
    have h1 := fb_asymN_best h hT0 i z hzI c'' hc'' c
    have h2 := fb_asymN_best h hT0 i x hx c hc c''
    rw [hq'', ← hq] at h1 h2
    have hRc : 0 < ∏ j ∈ univ.erase i, G j c := by rwa [hq]
    have e1 : c'' * ∏ j ∈ univ.erase i, G j c ≤ c * ∏ j ∈ univ.erase i, G j c := by nlinarith
    have e2 : c * ∏ j ∈ univ.erase i, G j c ≤ c'' * ∏ j ∈ univ.erase i, G j c := by nlinarith
    exact le_antisymm (le_of_mul_le_mul_right e1 hRc) (le_of_mul_le_mul_right e2 hRc)
  have hge := (h.dist i).tie_ge c x' t' (by linarith [hx.1]) (by linarith) (by linarith [ht.2]) hz
  rw [hT0] at hge
  have := Real.rpow_lt_rpow (by linarith [hx.1] : (0 : ℝ) ≤ x') (by linarith : x' < t') hα
  linarith

/-- Strict ordering of bidder `i`'s bids: a lower type bids strictly less. -/
theorem fb_asymN_order (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    (i : Fin n) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R i x c' → R i t c → c' < c := by
  intro t ht x hx hxt c c' hc' hc
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hlt := lt_of_le_of_ne (fb_asymN_mono h hT0 i x hx t htI hxt c' c hc' hc)
    fun e => fb_asymN_flat hα h hT0 i x hx t htI hxt c' c hc' hc e
      (fb_asymN_Hpos h hT0 i t ht c hc)
  by_contra hge
  exact absurd (fb_asymN_Hmono h i (not_lt.1 hge)) (not_le.2 hlt)

/-- **Own rank**: at every bid `c` of bidder `i`'s type `t ∈ (0, 1]`, `G_i(c) = t^α`. -/
theorem fb_asymN_rank (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    (i : Fin n) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → G i c = t ^ α := by
  intro t ht c hc
  refine (h.dist i).rank c t ⟨ht.1.le, ht.2⟩ fun x hx hxt c' hc' => ?_
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  constructor
  · intro hlt
    by_contra hge
    have hgt : t < x := lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hxt)
    exact lt_asymm hlt (fb_asymN_order hα h hT0 i x hx t ⟨ht.1.le, ht.2⟩ hgt c' c hc hc')
  · intro hlt
    exact fb_asymN_order hα h hT0 i t ht x hxI hlt c c' hc' hc

/-- Every type `t ∈ (0, 1]` bids strictly below his valuation. -/
theorem fb_asymN_lt (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) :
    ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → c < t := by
  intro i t ht c hc
  rcases eq_or_lt_of_le (fb_asymN_le h i t ht c hc) with e | hlt
  · exfalso
    have hq := fb_asymN_Hpos h hT0 i t ht c hc
    have hcont : Continuous fun d => ∏ j ∈ univ.erase i, G j d :=
      continuous_finsetProd _ fun j _ => (h.dist j).continuous_of_noatom (hT0 j)
    obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hcont c ((∏ j ∈ univ.erase i, G j c) / 2)
      (by linarith)
    have hc' := hd (c - δ / 2) (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
    rw [Real.dist_eq, abs_lt] at hc'
    have h2 := fb_asymN_best h hT0 i t ⟨ht.1.le, ht.2⟩ c hc (c - δ / 2)
    rw [e, sub_self, zero_mul] at h2
    have : 0 < (t - (t - δ / 2)) * ∏ j ∈ univ.erase i, G j (t - δ / 2) :=
      mul_pos (by linarith) (by rw [← e]; linarith)
    linarith
  · exact hlt

/-! ### The pairwise comparison -/

/-- For `k ≠ i`, the product over bidder `i`'s rivals splits off bidder `k`; the remaining factor
`∏_{j ∉ {i, k}}` is common to bidders `i` and `k`. -/
theorem fb_prod_split {i k : Fin n} (hik : i ≠ k) (f : Fin n → ℝ) :
    ∏ j ∈ univ.erase i, f j = f k * ∏ j ∈ (univ.erase i).erase k, f j :=
  (Finset.mul_prod_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ _⟩)).symm

/-- **Comparison of two bidders.** If bidder `i`'s type `x` bids `s`, bidder `k`'s type `y ≤ x`
bids `c' > s`, then `G_i(s) G_k(c') ≤ G_i(c') G_k(s)`: revealed preference of both types, the
common factor `∏_{j ∉ {i, k}} G_j` cancelling. -/
theorem fb_asymN_cmp (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) {i k : Fin n}
    (hik : i ≠ k) {x y s c' : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1)
    (hRx : R i x s) (hRy : R k y c') (hsc : s < c') (hyx : y ≤ x) :
    G i s * G k c' ≤ G i c' * G k s := by
  have hG := fun j => (h.dist j).nonneg_G
  set Q : ℝ → ℝ := fun c => ∏ j ∈ (univ.erase i).erase k, G j c with hQ
  have hHi : ∀ c, ∏ j ∈ univ.erase i, G j c = G k c * Q c := fun c =>
    fb_prod_split hik fun j => G j c
  have hHk : ∀ c, ∏ j ∈ univ.erase k, G j c = G i c * Q c := fun c => by
    rw [fb_prod_split (Ne.symm hik) fun j => G j c, Finset.erase_right_comm]
  have hQ0 : ∀ c, 0 ≤ Q c := fun c => Finset.prod_nonneg fun j _ => hG j c
  have e1 := fb_asymN_best h hT0 i x ⟨hx.1.le, hx.2⟩ s hRx c'
  have e2 := fb_asymN_best h hT0 k y ⟨hy.1.le, hy.2⟩ c' hRy s
  rw [hHi, hHi] at e1
  rw [hHk, hHk] at e2
  have hpos := fb_asymN_Hpos h hT0 i x hx s hRx
  rw [hHi] at hpos
  have hQs : 0 < Q s := by
    rcases eq_or_lt_of_le (hQ0 s) with e | hlt
    · rw [← e, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact hlt
  have hQc' : Q s ≤ Q c' := Finset.prod_le_prod₀ (fun j _ => hG j s)
    fun j _ => (h.dist j).mono hsc.le
  have hyc := fb_asymN_lt h hT0 k y hy c' hRy
  have hxc : c' < x := lt_of_lt_of_le hyc hyx
  -- multiply the two revealed-preference inequalities
  have hprod : ((x - c') * G k c' * Q c') * ((y - s) * G i s * Q s) ≤
      ((x - s) * G k s * Q s) * ((y - c') * G i c' * Q c') := by
    apply mul_le_mul (by linarith) (by linarith)
    · have := hG i s; have := hQ0 s
      have : 0 ≤ y - s := by linarith
      positivity
    · have := hG k s; have := hQ0 s
      have : 0 ≤ x - s := by linarith
      positivity
  have hP : (x - s) * (y - c') ≤ (x - c') * (y - s) := by nlinarith
  have hBD : 0 ≤ G k s * G i c' * (Q s * Q c') := by
    have := hG k s; have := hG i c'; have := hQ0 s; have := hQ0 c'
    positivity
  have hPQ : 0 < (x - c') * (y - s) * (Q s * Q c') :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos hQs (lt_of_lt_of_le hQs hQc'))
  have : G k c' * G i s * ((x - c') * (y - s) * (Q s * Q c')) ≤
      G k s * G i c' * ((x - c') * (y - s) * (Q s * Q c')) := by
    have e3 : ((x - c') * G k c' * Q c') * ((y - s) * G i s * Q s) =
        G k c' * G i s * ((x - c') * (y - s) * (Q s * Q c')) := by ring
    have e4 : ((x - s) * G k s * Q s) * ((y - c') * G i c' * Q c') =
        G k s * G i c' * (Q s * Q c') * ((x - s) * (y - c')) := by ring
    have e5 : G k s * G i c' * (Q s * Q c') * ((x - s) * (y - c')) ≤
        G k s * G i c' * (Q s * Q c') * ((x - c') * (y - s)) :=
      mul_le_mul_of_nonneg_left hP hBD
    nlinarith
  have := le_of_mul_le_mul_right this hPQ
  linarith

/-- If bidder `k` does not bid in `(s, u)`, then `G_k` is constant on `[s, (s + u)/2]`. -/
theorem fb_asymN_flatk (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) (k : Fin n) {s u : ℝ}
    (hsu : s < u) (hno : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ c'', R k y c'' → ¬(s < c'' ∧ c'' < u)) :
    G k ((s + u) / 2) = G k s := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ((h.dist k).mono (by linarith))
  obtain ⟨δ, hδ, hle⟩ := (h.dist k).right_lim s ε hε
  rw [hT0, add_zero] at hle
  set s' := s + min δ ((u - s) / 4) with hs'
  have hm1 := min_le_left δ ((u - s) / 4)
  have hm2 := min_le_right δ ((u - s) / 4)
  have hm0 : 0 < min δ ((u - s) / 4) := lt_min hδ (by linarith)
  have hgap := (h.dist k).gap s' ((s + u) / 2) (by linarith) fun y hy c'' hc'' hmem =>
    hno y hy c'' hc'' ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [← hgap]
  exact ((h.dist k).mono (by linarith : s' ≤ s + δ)).trans hle

/-- **Propagation** (`n` bidders). For two bidders `i ≠ k`, if `G_k(c₀) > 0` and `η ≥ c₀` is a
bid above which both bid with probability one (`G_i(η) = G_k(η) = 1`), then
`G_i(c₀) ≤ G_k(c₀)`. Otherwise the ratio `r = G_i/G_k` exceeds `1` at `c₀`; let `s` be the last
bid in `[c₀, η]` with `r ≥ r(c₀)`, and `t` the type of bidder `i` with `G_i(s) = t^α`, above
bidder `k`'s types bidding just above `s`. If bidder `k` does not bid just above `s`, `G_k` is
flat there. Otherwise, if `t` bids at most `s`, the comparison of `t` with bidder `k`'s bids
just above `s` gives `r(c') ≥ r(s)`; if `t` bids above `s`, `G_i` is flat just above `s` and the
comparison of bidder `i`'s types just below `t` with any bid of bidder `k` just above `s` shows
`G_k(c') ≤ G_k(s)`. Either way some `c' > s` has `r(c') ≥ r(s)`. -/
theorem fb_asymN_prop (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    {b : ℝ → ℝ} {i k : Fin n} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R i t (b t)) (hik : i ≠ k)
    {c₀ η : ℝ} (hk0 : 0 < G k c₀) (hc₀η : c₀ ≤ η) (hiη : G i η = 1) (hkη : G k η = 1) :
    G i c₀ ≤ G k c₀ := by
  have Di := h.dist i
  have Dk := h.dist k
  by_contra hlt
  push Not at hlt
  have hkpos : ∀ c, c₀ ≤ c → 0 < G k c := fun c hc => lt_of_lt_of_le hk0 (Dk.mono hc)
  set r : ℝ → ℝ := fun c => G i c / G k c with hr
  have hrc : ContinuousOn r (Icc c₀ η) :=
    (Di.continuous_of_noatom (hT0 i)).continuousOn.div
      (Dk.continuous_of_noatom (hT0 k)).continuousOn fun c hc => (hkpos c hc.1).ne'
  have hr0 : 1 < r c₀ := by
    simp only [hr]
    rw [one_lt_div hk0]
    exact hlt
  have hrη : r η = 1 := by simp only [hr]; rw [hiη, hkη, div_one]
  set S := Icc c₀ η ∩ r ⁻¹' Ici (r c₀) with hS
  have hSc : IsClosed S := hrc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨c₀, ⟨le_rfl, hc₀η⟩, by change r c₀ ≤ r c₀; exact le_rfl⟩
  have hSbdd : BddAbove S := ⟨η, fun c hc => hc.1.2⟩
  set s := sSup S with hsdef
  have hsS : s ∈ S := hSc.csSup_mem hSne hSbdd
  have hrs : r c₀ ≤ r s := hsS.2
  have hsη : s < η := by
    rcases eq_or_lt_of_le hsS.1.2 with e | e
    · have := hrs; rw [e, hrη] at this; linarith
    · exact e
  have hks := hkpos s hsS.1.1
  have hGs : G k s < G i s := by
    have : 1 < G i s / G k s := lt_of_lt_of_le hr0 hrs
    rwa [one_lt_div hks] at this
  -- it suffices to find `c' ∈ (s, η]` with `G_i(s) G_k(c') ≤ G_i(c') G_k(s)`
  suffices hfind : ∃ c', s < c' ∧ c' ≤ η ∧ G i s * G k c' ≤ G i c' * G k s by
    obtain ⟨c', hsc', hc'η, hineq⟩ := hfind
    have hc'S : c' ∈ S := by
      refine ⟨⟨by linarith [hsS.1.1], hc'η⟩, ?_⟩
      change r c₀ ≤ r c'
      refine hrs.trans ?_
      simp only [hr]
      rw [div_le_div_iff₀ hks (hkpos c' (by linarith [hsS.1.1]))]
      linarith
    have := le_csSup hSbdd hc'S
    linarith
  -- continuity of `G_k` at `s`
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuous_iff.1 (Dk.continuous_of_noatom (hT0 k)) s
    (G i s - G k s) (by linarith)
  set u₀ := s + min (δ₀ / 2) (η - s) with hu₀
  have hm1 := min_le_left (δ₀ / 2) (η - s)
  have hm2 := min_le_right (δ₀ / 2) (η - s)
  have hm0 : 0 < min (δ₀ / 2) (η - s) := lt_min (by linarith) (by linarith)
  have hsu₀ : s < u₀ := by linarith
  have hu₀η : u₀ ≤ η := by linarith
  have hGk_lt : ∀ c, s < c → c ≤ u₀ → G k c < G i s := by
    intro c hc1 hc2
    have := hcont c (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  -- the type `t` of bidder `i` at `s`
  set A := {x | x ∈ Ioc (0 : ℝ) 1 ∧ b x < s} with hA
  have hAne : A.Nonempty := by
    by_contra hne
    have hz : G i s = 0 := Di.zero_of_ge s fun x hx c' hc' => by
      by_contra hlt'
      push Not at hlt'
      have hx2 : x / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have := fb_asymN_order hα h hT0 i x hx (x / 2) ⟨hx2.1.le, hx2.2⟩ (by linarith [hx.1])
        c' (b (x / 2)) (hb _ ⟨hx2.1.le, hx2.2⟩) hc'
      exact hne ⟨x / 2, hx2, by linarith⟩
    linarith
  have hAbdd : BddAbove A := ⟨1, fun x hx => hx.1.2⟩
  set t := sSup A with htdef
  obtain ⟨a₀, ha₀⟩ := hAne
  have ht0 : 0 < t := lt_of_lt_of_le ha₀.1.1 (le_csSup hAbdd ha₀)
  have ht1 : t ≤ 1 := csSup_le ⟨a₀, ha₀⟩ fun x hx => hx.1.2
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have htI' : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
  have hF1 : ∀ x ∈ Ioc (0 : ℝ) 1, x < t → ∀ c', R i x c' → c' < s := by
    intro x hx hxt c' hc'
    obtain ⟨a, ha, hxa⟩ := exists_lt_of_lt_csSup ⟨a₀, ha₀⟩ hxt
    have := fb_asymN_order hα h hT0 i a ha.1 x ⟨hx.1.le, hx.2⟩ hxa (b a) c' hc'
      (hb a ⟨ha.1.1.le, ha.1.2⟩)
    linarith [ha.2]
  have hF2 : ∀ x ∈ Ioc (0 : ℝ) 1, t < x → ∀ c', R i x c' → s < c' := by
    intro x hx htx c' hc'
    set x' := (t + x) / 2 with hx'
    have hx'I : x' ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
    have hx'A : ¬ b x' < s := fun hlt' => by
      have := le_csSup hAbdd ⟨hx'I, hlt'⟩
      linarith
    have := fb_asymN_order hα h hT0 i x hx x' ⟨hx'I.1.le, hx'I.2⟩ (by linarith) c' (b x')
      (hb x' ⟨hx'I.1.le, hx'I.2⟩) hc'
    linarith [not_lt.1 hx'A]
  have hGis : G i s = t ^ α := Di.rank s t htI' fun x hx hxt c' hc' => by
    rcases lt_or_gt_of_ne hxt with hlt' | hgt
    · exact ⟨fun _ => hlt', fun _ => hF1 x hx hlt' c' hc'⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 (hF2 x hx hgt c' hc').le), fun h' => by linarith⟩
  have hGit : G i (b t) = t ^ α := fb_asymN_rank hα h hT0 i t htI (b t) (hb t htI')
  -- bidder `k`'s types bidding just above `s` are below `t`
  have hylt : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ c'', R k y c'' → s < c'' → c'' ≤ u₀ → y < t := by
    intro y hy c'' hc'' h1 h2
    have e := fb_asymN_rank hα h hT0 k y hy c'' hc''
    have := hGk_lt c'' h1 h2
    rw [e, hGis] at this
    by_contra hge
    exact absurd (Real.rpow_le_rpow htI'.1 (not_lt.1 hge) hα.le) (not_le.2 this)
  rcases le_or_gt (b t) s with hbt | hbt
  · -- `t` bids at most `s`
    by_cases hex : ∃ y ∈ Ioc (0 : ℝ) 1, ∃ c'', R k y c'' ∧ s < c'' ∧ c'' < u₀
    · obtain ⟨y, hy, c'', hc'', h1, h2⟩ := hex
      have hyt := hylt y hy c'' hc'' h1 h2.le
      have hc := fb_asymN_cmp h hT0 hik htI hy (hb t htI') hc'' (by linarith) hyt.le
      rw [hGit, ← hGis] at hc
      have hmono := Dk.mono hbt
      refine ⟨c'', h1, by linarith, ?_⟩
      have := Di.nonneg_G c''
      nlinarith
    · push Not at hex
      refine ⟨(s + u₀) / 2, by linarith, by linarith, ?_⟩
      rw [fb_asymN_flatk h hT0 k hsu₀ fun y hy c'' hc'' hm => by
        linarith [hex y hy c'' hc'' hm.1, hm.2]]
      have := Di.mono (show s ≤ (s + u₀) / 2 by linarith)
      nlinarith
  · -- `t` bids above `s`: `G_i` is flat just above `s`
    set u := min u₀ (b t) with hu
    have hsu : s < u := lt_min hsu₀ hbt
    have hu1 := min_le_left u₀ (b t)
    have hu2 := min_le_right u₀ (b t)
    have hGi_flat : ∀ c, s < c → c ≤ u → G i c = t ^ α := by
      intro c hc1 hc2
      refine Di.rank c t htI' fun x hx hxt c' hc' => ?_
      rcases lt_or_gt_of_ne hxt with hlt' | hgt
      · exact ⟨fun _ => hlt', fun _ => by linarith [hF1 x hx hlt' c' hc']⟩
      · have := fb_asymN_order hα h hT0 i x hx t htI' hgt c' (b t) (hb t htI') hc'
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    by_cases hex : ∃ y ∈ Ioc (0 : ℝ) 1, ∃ c'', R k y c'' ∧ s < c'' ∧ c'' < u
    · obtain ⟨y, hy, c'', hc'', h1, h2⟩ := hex
      have hyt := hylt y hy c'' hc'' h1 (by linarith)
      -- `G_k(c'') ≤ G_k(s)`, from bidder `i`'s types just below `t`
      have hle : G k c'' ≤ G k s := by
        by_contra hgt
        push Not at hgt
        have hGc0 : 0 < G k c'' := lt_of_lt_of_le hks hgt.le
        have hlim : Tendsto (fun x : ℝ => x ^ α * G k c'') (𝓝[<] t) (𝓝 (t ^ α * G k c'')) :=
          (((Real.continuousAt_rpow_const t α (Or.inl ht0.ne')).tendsto).mul_const _).mono_left
            nhdsWithin_le_nhds
        have hev1 : ∀ᶠ x in 𝓝[<] t, t ^ α * G k s < x ^ α * G k c'' :=
          hlim.eventually_const_lt (by
            have := Real.rpow_pos_of_pos ht0 α
            nlinarith)
        have hev2 : ∀ᶠ x in 𝓝[<] t, x ∈ Ioo y t := Ioo_mem_nhdsLT hyt
        obtain ⟨x, hx1, hx2⟩ := (hev1.and hev2).exists
        have hxI : x ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans hy.1 hx2.1, hx2.2.le.trans ht1⟩
        have hbx := hF1 x hxI hx2.2 (b x) (hb x ⟨hxI.1.le, hxI.2⟩)
        have hc := fb_asymN_cmp h hT0 hik hxI hy (hb x ⟨hxI.1.le, hxI.2⟩) hc''
          (by linarith) hx2.1.le
        rw [fb_asymN_rank hα h hT0 i x hxI (b x) (hb x ⟨hxI.1.le, hxI.2⟩),
          hGi_flat c'' h1 h2.le] at hc
        have hmono := Dk.mono hbx.le
        have := Real.rpow_pos_of_pos ht0 α
        nlinarith
      refine ⟨c'', h1, by linarith, ?_⟩
      rw [hGi_flat c'' h1 h2.le, ← hGis]
      have := Di.nonneg_G s
      nlinarith
    · push Not at hex
      refine ⟨(s + u) / 2, by linarith, by linarith, ?_⟩
      rw [fb_asymN_flatk h hT0 k hsu fun y hy c'' hc'' hm => by
        linarith [hex y hy c'' hc'' hm.1, hm.2]]
      have := Di.mono (show s ≤ (s + u) / 2 by linarith)
      nlinarith

/-- Above his top bid every bidder bids below with probability one. -/
theorem fb_asymN_top (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) {b : ℝ → ℝ}
    {i : Fin n} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R i t (b t)) {c : ℝ} (hc : b 1 ≤ c) : G i c = 1 := by
  have h1 : G i (b 1) = 1 := by
    rw [fb_asymN_rank hα h hT0 i 1 ⟨one_pos, le_rfl⟩ (b 1) (hb 1 ⟨zero_le_one, le_rfl⟩),
      Real.one_rpow]
  have := (h.dist i).le_one c
  rw [hT0, add_zero] at this
  exact le_antisymm this (h1 ▸ (h.dist i).mono hc)

/-- If bidder `k` bids below `c` with probability zero, so does every other bidder `i`: a type
of `i` bidding below `c` would win with probability zero. -/
theorem fb_asymN_zero (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) {i k : Fin n}
    (hik : i ≠ k) {c : ℝ} (hk : G k c = 0) : G i c = 0 := by
  by_contra hne
  have hpos : 0 < G i c := lt_of_le_of_ne ((h.dist i).nonneg_G c) (Ne.symm hne)
  have hex : ¬ ∀ x ∈ Ioc (0 : ℝ) 1, ∀ c', R i x c' → c ≤ c' := fun hall => by
    rw [(h.dist i).zero_of_ge c hall] at hpos
    exact lt_irrefl 0 hpos
  push Not at hex
  obtain ⟨x, hx, c', hc', hlt⟩ := hex
  have := fb_prod_pos_factor (fun j _ => (h.dist j).nonneg_G c') (fb_asymN_Hpos h hT0 i x hx c' hc')
    k (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ _⟩)
  have := (h.dist k).mono hlt.le
  linarith

/-- **All bid distributions coincide** (`n` bidders): `G_i = G_k` for all bidders. -/
theorem fb_asymN_equal (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    {b : Fin n → ℝ → ℝ} (hb : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, R l t (b l t)) (i k : Fin n) :
    G i = G k := by
  by_cases hik : i = k
  · rw [hik]
  funext c
  set η := max (b i 1) (b k 1) with hη
  have hiη : ∀ c', η ≤ c' → G i c' = 1 := fun c' hc' =>
    fb_asymN_top hα h hT0 (hb i) ((le_max_left _ _).trans hc')
  have hkη : ∀ c', η ≤ c' → G k c' = 1 := fun c' hc' =>
    fb_asymN_top hα h hT0 (hb k) ((le_max_right _ _).trans hc')
  rcases le_or_gt η c with hc | hc
  · rw [hiη c hc, hkη c hc]
  rcases eq_or_lt_of_le ((h.dist k).nonneg_G c) with hk0 | hkpos
  · rw [← hk0, fb_asymN_zero h hT0 hik hk0.symm]
  rcases eq_or_lt_of_le ((h.dist i).nonneg_G c) with hi0 | hipos
  · rw [← hi0, fb_asymN_zero h hT0 (Ne.symm hik) hi0.symm]
  exact le_antisymm
    (fb_asymN_prop hα h hT0 (hb i) hik hkpos hc.le (hiη η le_rfl) (hkη η le_rfl))
    (fb_asymN_prop hα h hT0 (hb k) (Ne.symm hik) hipos hc.le (hkη η le_rfl) (hiη η le_rfl))

/-- **Uniqueness core, asymmetric `n`-bidder auction** (no regularity assumed). In every
equilibrium of the `n`-bidder auction (`n ≥ 2`) with `F(t) = t^α` and random tie-breaking
(`AsymEqN`, possibly different and mixed strategies), every type `t ∈ (0, 1]` of every bidder
bids only `(n − 1)αt/((n − 1)α + 1)`, and type `0` only bids `≤ 0`. No atoms
(`fb_asymN_noatom`, using positivity `fb_asymN_pos`), the pairwise comparison
(`fb_asymN_prop`) makes all bid distributions equal (`fb_asymN_equal`); each bidder then faces
`G^{n−1}` with `G` his own distribution, and the symmetric argument `fb_unique_core_rel`
applies. -/
theorem fb_asymN_core (hα : 0 < α) (hn : 2 ≤ n) (h : AsymEqN α G T R) (i : Fin n) :
    (∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → c = fbBidN α n * t) ∧ (∀ c, R i 0 c → c ≤ 0) := by
  have hT0 := fb_asymN_noatom h
  have hsel : ∀ l t, ∃ c, t ∈ Icc (0 : ℝ) 1 → R l t c := fun l t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := h.uses l t ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b hb using hsel
  have hEq := fb_asymN_equal hα h hT0 (b := b) (fun l t ht => hb l t ht)
  have hcard : (univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hH : ∀ d, ∏ j ∈ univ.erase i, G j d = G i d ^ (n - 1) := fun d => by
    rw [Finset.prod_congr rfl fun j _ => congrFun (hEq j i) d, Finset.prod_const, hcard]
  exact fb_unique_core_rel hα (m := n - 1) (by omega) (h.dist i) (h.uses i)
    fun t ht c hc d => by
      have e : ∀ x, fbWinN (n - 1) (G i x) (T i x) = G i x ^ (n - 1) := fun x => by
        rw [hT0, fbWinN_zero]
      have := fb_asymN_best h hT0 i t ht c hc d
      rw [e, e]
      rwa [hH, hH] at this

/-! ### Exercise 11.10: asymmetric equilibria with `n` bidders -/

/-- **Exercise 11.10** (`n` bidders, possibly different strategies). The expected payoff of
bidder `i` of valuation `t` bidding `d` when bidder `j` uses the bid function `b j`, valuations
i.i.d. `F(t) = t^α`, ties broken uniformly at random (`fbWinAsym`). -/
noncomputable def fbPayAsym {n : ℕ} (α : ℝ) (b : Fin n → ℝ → ℝ) (i : Fin n) (t d : ℝ) : ℝ :=
  (t - d) * fbWinAsym (fun j => fbBelow α (b j)) (fun j => fbTie α (b j)) i d

/-- The mixed-strategy version of `fbPayAsym`: bidder `j` uses the Markov kernel `κ j`. -/
noncomputable def fbPayAsymK {n : ℕ} (α : ℝ) (κ : Fin n → Kernel ℝ ℝ) (i : Fin n) (t d : ℝ) :
    ℝ :=
  (t - d) * fbWinAsym (fun j => fbBelowK α (κ j)) (fun j => fbTieK α (κ j)) i d

/-- **Definition.** A (possibly asymmetric) pure-strategy Bayesian equilibrium of an `n`-player
game with a continuum of types: player `i` uses `b i`, and every type `t ∈ T` of every player
maximises `U b i t` at his own action. -/
def IsTAsymBayesEq {n : ℕ} (U : (Fin n → ℝ → ℝ) → Fin n → ℝ → ℝ → ℝ) (T : Set ℝ)
    (b : Fin n → ℝ → ℝ) : Prop :=
  ∀ i, ∀ t ∈ T, ∀ d, U b i t d ≤ U b i t (b i t)

/-- **Definition.** A (possibly asymmetric) mixed-strategy Bayesian equilibrium: player `i`
uses the kernel `κ i`, and for every type `t ∈ T` almost every action of `κ i t` maximises
`U κ i t`. -/
def IsTAsymMixedEq {n : ℕ} (U : (Fin n → Kernel ℝ ℝ) → Fin n → ℝ → ℝ → ℝ) (T : Set ℝ)
    (κ : Fin n → Kernel ℝ ℝ) : Prop :=
  ∀ i, ∀ t ∈ T, ∀ᵐ c ∂(κ i t), ∀ d, U κ i t d ≤ U κ i t c

/-- With identical rivals, `fbWinAsym` is the symmetric winning probability `fbWinN`: grouping
the tied sets by size, `∑_k C(n − 1, k) L^{n−1−k} T^k/(k + 1)`. -/
theorem fbWinAsym_const {G T : Fin n → ℝ → ℝ} {G₀ T₀ : ℝ → ℝ} (hG : ∀ j, G j = G₀)
    (hT : ∀ j, T j = T₀) (i : Fin n) (c : ℝ) :
    fbWinAsym G T i c = fbWinN (n - 1) (G₀ c) (T₀ c) := by
  have hcard : (univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  unfold fbWinAsym fbWinN
  have e : ∀ S ∈ (univ.erase i).powerset,
      (∏ j ∈ S, T j c) * (∏ j ∈ univ.erase i \ S, G j c) / (S.card + 1) =
        (fun k : ℕ => T₀ c ^ k * G₀ c ^ (n - 1 - k) / (k + 1)) S.card := by
    intro S hS
    simp only [hG, hT, Finset.prod_const]
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hS), hcard]
  rw [Finset.sum_congr rfl e, Finset.sum_powerset_apply_card
    (fun k : ℕ => T₀ c ^ k * G₀ c ^ (n - 1 - k) / (k + 1)) (x := univ.erase i), hcard]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- With identical strategies the asymmetric payoff is the symmetric random-tie payoff
`fbPayNR`. -/
theorem fbPayAsym_const (α : ℝ) {b : Fin n → ℝ → ℝ} {b₀ : ℝ → ℝ} (hb : ∀ j, b j = b₀)
    (i : Fin n) (t d : ℝ) : fbPayAsym α b i t d = fbPayNR α n b₀ t d := by
  unfold fbPayAsym fbPayNR
  rw [fbWinAsym_const (G₀ := fbBelow α b₀) (T₀ := fbTie α b₀) (fun j => by rw [hb j])
    (fun j => by rw [hb j]) i d]

/-- **Exercise 11.10** (Tirole, p. 435), `n` bidders, asymmetric equilibria. With `n ≥ 2`
bidders, `F(t) = t^α` and random tie-breaking, every (possibly asymmetric) pure-strategy
Bayesian equilibrium `b` with measurable bid functions (no monotonicity, continuity or
differentiability assumed) is symmetric and linear: `b i t = (n − 1)αt/((n − 1)α + 1)` for every
bidder `i` and every type `t ∈ (0, 1]`, and `b i 0 ≤ 0`. -/
theorem exercise_11_10_asym {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℝ → ℝ}
    (hb : ∀ i, Measurable (b i)) (heq : IsTAsymBayesEq (fbPayAsym α) (Icc 0 1) b) :
    ∀ i, (∀ t ∈ Ioc (0 : ℝ) 1, b i t = fbBidN α n * t) ∧ b i 0 ≤ 0 := by
  have h : AsymEqN α (fun j => fbBelow α (b j)) (fun j => fbTie α (b j))
      (fun j x c => b j x = c) :=
    ⟨fun j => bidDist_pure hα (hb j), fun j t _ => ⟨b j t, rfl⟩, fun j t ht c hc d => by
      subst hc
      exact heq j t ht d⟩
  intro i
  obtain ⟨h1, h0⟩ := fb_asymN_core hα hn h i
  exact ⟨fun t ht => h1 t ht _ rfl, h0 _ rfl⟩

/-- **Exercise 11.10**, `n` bidders: the asymmetric hypotheses are met; every bidder using the
linear bid is an equilibrium in the sense of `IsTAsymBayesEq`. -/
theorem exercise_11_10_asym_instance {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTAsymBayesEq (fbPayAsym α) (Icc 0 1) (fun (_ : Fin n) t => fbBidN α n * t) := by
  intro i t ht d
  rw [fbPayAsym_const α (fun _ => rfl), fbPayAsym_const α (fun _ => rfl)]
  exact exercise_11_10_random_ties hα hn t ht d

/-- **Exercise 11.10** (Tirole, p. 435), `n` bidders, asymmetric mixed strategies. In every
(possibly asymmetric) mixed-strategy Bayesian equilibrium `κ` of the `n`-bidder auction with
`F(t) = t^α` and random tie-breaking, every bidder's type `t ∈ (0, 1]` bids the linear bid
`(n − 1)αt/((n − 1)α + 1)` with probability one, and type `0` bids `≤ 0` almost surely. -/
theorem exercise_11_10_mixed_asym {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n)
    (κ : Fin n → Kernel ℝ ℝ) [hκ : ∀ i, IsMarkovKernel (κ i)]
    (heq : IsTAsymMixedEq (fbPayAsymK α) (Icc 0 1) κ) :
    ∀ i, (∀ t ∈ Ioc (0 : ℝ) 1, κ i t = Measure.dirac (fbBidN α n * t)) ∧
      ∀ᵐ c ∂(κ i 0), c ≤ 0 := by
  set R : Fin n → BidRel := fun j x c => ∀ d, fbPayAsymK α κ j x d ≤ fbPayAsymK α κ j x c
  have h : AsymEqN α (fun j => fbBelowK α (κ j)) (fun j => fbTieK α (κ j)) R :=
    ⟨fun j => bidDist_kernel hα (κ j) fun x hx => heq j x ⟨hx.1.le, hx.2⟩,
      fun j t ht => (heq j t ht).exists, fun j t _ c hc d => hc d⟩
  intro i
  obtain ⟨h1, h0⟩ := fb_asymN_core hα hn h i
  exact ⟨fun t ht => fb_eq_dirac ((heq i t ⟨ht.1.le, ht.2⟩).mono fun c hc => h1 t ht c hc),
    (heq i 0 ⟨le_rfl, zero_le_one⟩).mono fun c hc => h0 c hc⟩

end TIO.GameTheoryManual
