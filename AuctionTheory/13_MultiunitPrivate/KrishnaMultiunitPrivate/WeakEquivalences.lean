/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.AusubelEquilibrium
import KrishnaPrivateValues.DutchAuction

/-!
# The open auctions are not strategically equivalent to the sealed-bid auctions

Krishna, *Auction Theory*, §12.2 and Figure 12.5 (pp. 180-182).

If all bidders follow bid vectors, each open auction has the same outcome as its sealed-bid
counterpart (`claim_12_dutch`, `claim_12_english`, `claim_12_ausubel`). But a strategy can react to
what the others have done. So with two units and two bidders none of the three pairs is
strategically equivalent, whatever the distribution of the signals, even if values are known:

* `claim_12_dutch_not_strategic`: a bidder can buy at half the price at which the first unit was
  sold; his profit then takes infinitely many values, while against a fixed bid vector of his own
  the discriminatory auction has finitely many outcomes.
* `claim_12_ausubel_not_strategic`: the same for the profit of the rival of a bidder who gives up a
  unit as soon as the rival does.
* `claim_12_english_not_strategic`: by one strategy a bidder can win two units at the price `5`
  against one opponent and one unit at the price `1` against another one.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Computing an event -/

/-- An event of the clock at the price `q`. -/
theorem clockStep_eq {ι : Type*} {K : ℕ} [Fintype ι] (plan : UnitClock ι K → ι × Fin K → ℝ)
    {s : UnitClock ι K} {q : ℝ} {c : ι × Fin K} (hc : c ∈ openClaims s)
    (hq : closingPlan plan s c = q) (h : ∀ d ∈ openClaims s, q ≤ closingPlan plan s d) :
    (clockStep plan s).price = q ∧
      (∀ d, d ∈ openClaims (clockStep plan s) ↔ d ∈ openClaims s ∧ q < closingPlan plan s d) ∧
        ∀ d ∈ openClaims s, closingPlan plan s d = q → (clockStep plan s).exit d = some q := by
  have hp := nextPrice_eq plan hc hq h
  refine ⟨hp, fun d => ?_, fun d hd hdq => ?_⟩
  · rw [mem_openClaims_step, hp]
    exact ⟨fun h1 => ⟨h1.1, lt_of_le_of_ne (h d h1.1) h1.2.symm⟩, fun h1 => ⟨h1.1, h1.2.ne'⟩⟩
  · rw [← hp]
    refine exit_step_of_closed plan hd fun h1 => ?_
    rw [mem_openClaims_step, hp] at h1
    exact h1.2 hdq

/-- The bid vector `(a, b)` for two units. -/
def pairBid (a b : ℝ) (hab : b ≤ a) (hb : 0 ≤ b) : BidVec 2 :=
  ⟨![a, b], by
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases k
    exact hab, fun k => by
    fin_cases k
    · exact hb.trans hab
    · exact hb⟩

theorem forall_claim {P : Fin 2 × Fin 2 → Prop} :
    (∀ c, P c) ↔ P (0, 0) ∧ P (0, 1) ∧ P (1, 0) ∧ P (1, 1) := by
  constructor
  · exact fun h => ⟨h _, h _, h _, h _⟩
  · rintro ⟨h1, h2, h3, h4⟩ ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> assumption

/-! ### Ascending auctions -/

open Classical in
/-- The strategy of a bidder in an ascending auction for two units who demands both units up to the
price `100`, but gives up the second unit as soon as his opponent has given up exactly one
unit. -/
noncomputable def followingStrategy : ClockStrategy (Fin 2) 2 := fun s =>
  if s.exit (1, 1) ≠ none ∧ s.exit (1, 0) = none then pairBid 100 0 (by norm_num) le_rfl
  else pairBid 100 100 le_rfl (by norm_num)

/-- The profile of the following strategy and a bid vector. -/
noncomputable def followingProfile (y : BidVec 2) : Fin 2 → ClockStrategy (Fin 2) 2 :=
  ![followingStrategy, constStrategy y]

/-- The course of the auction if the opponent follows the bids `(a, q)` with `q < a`: at the price
`q` he gives up one unit, and then so does the follower. Each wins one unit. -/
theorem following_path {a q : ℝ} (hq : 0 ≤ q) (hqa : q < a) (ha : a < 100) :
    let σ := followingProfile (pairBid a q hqa.le hq)
    ascendingEnd σ = 2 ∧ endPrice σ = q ∧ ascendingSales σ = {{(0, 0), (1, 0)}} ∧
      openClaims (ascendingPath σ 1) = {(0, 0), (0, 1), (1, 0)} := by
  intro σ
  set P := ascendingPlan σ with hP
  have hnone : (clockStart (Fin 2) 2 0).exit (1, 1) = none := rfl
  have c0 : ∀ k, closingPlan P (clockStart (Fin 2) 2 0) (0, k) = 100 := fun k => by
    have : P (clockStart (Fin 2) 2 0) (0, k) = 100 := by
      change (followingStrategy (clockStart (Fin 2) 2 0)).1 k = 100
      simp only [followingStrategy, hnone, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      fin_cases k <;> rfl
    rw [closingPlan, this]
    exact max_eq_right (by norm_num [clockStart])
  have c1 : closingPlan P (clockStart (Fin 2) 2 0) (1, 0) = a :=
    max_eq_right (hq.trans hqa.le)
  have c2 : closingPlan P (clockStart (Fin 2) 2 0) (1, 1) = q := max_eq_right hq
  have hall : ∀ c, c ∈ openClaims (clockStart (Fin 2) 2 0) := fun c => by
    rw [openClaims_start]; exact Finset.mem_univ c
  obtain ⟨hp1, ho1, he1⟩ := clockStep_eq P (hall (1, 1)) c2 (fun d hd => by
    clear hd
    revert d
    rw [forall_claim, c0, c0, c1, c2]
    exact ⟨by linarith, by linarith, hqa.le, le_rfl⟩)
  have hpath1 : ascendingPath σ 1 = clockStep P (clockStart (Fin 2) 2 0) := rfl
  have hopen1 : openClaims (ascendingPath σ 1) = {(0, 0), (0, 1), (1, 0)} := by
    ext c
    rw [hpath1, ho1]
    revert c
    rw [forall_claim, c0, c0, c1, c2]
    simp only [hall, true_and, lt_self_iff_false, false_iff]
    refine ⟨iff_of_true (by linarith) (by decide), iff_of_true (by linarith) (by decide),
      iff_of_true hqa (by decide), by decide⟩
  set s := ascendingPath σ 1 with hs
  have hprice : s.price = q := hp1
  have hx1 : s.exit (1, 1) = some q := he1 _ (hall _) c2
  have hx0 : s.exit (1, 0) = none := by
    rw [← mem_openClaims, hopen1]; decide
  have hfol : followingStrategy s = pairBid 100 0 (by norm_num) le_rfl := by
    simp [followingStrategy, hx1, hx0]
  have d0 : closingPlan P s (0, 0) = 100 := by
    change max s.price ((followingStrategy s).1 0) = 100
    rw [hfol, hprice]
    exact max_eq_right (by change q ≤ 100; linarith)
  have d1 : closingPlan P s (0, 1) = q := by
    change max s.price ((followingStrategy s).1 1) = q
    rw [hfol, hprice]
    exact max_eq_left hq
  have d2 : closingPlan P s (1, 0) = a := by
    change max s.price a = a
    rw [hprice]
    exact max_eq_right hqa.le
  obtain ⟨hp2, ho2, -⟩ := clockStep_eq P (s := s) (c := (0, 1)) (by rw [hopen1]; decide) d1
    (fun d hd => by
      rw [hopen1] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · rw [d0]; linarith
      · rw [d1]
      · rw [d2]; exact hqa.le)
  have hopen2 : openClaims (ascendingPath σ 2) = {(0, 0), (1, 0)} := by
    ext c
    change c ∈ openClaims (clockStep P s) ↔ _
    rw [ho2, hopen1]
    revert c
    rw [forall_claim, d0, d1, d2]
    refine ⟨iff_of_true ⟨by decide, by linarith⟩ (by decide), ?_,
      iff_of_true ⟨by decide, hqa⟩ (by decide), iff_of_false (fun h => ?_) (by decide)⟩
    · exact iff_of_false (fun h => lt_irrefl _ h.2) (by decide)
    · exact absurd h.1 (by decide)
  have hend : ascendingEnd σ = 2 := by
    refine stopRound_eq P (clockStart (Fin 2) 2 0) (t := 1) ?_ ?_
    · change 2 < (openClaims (ascendingPath σ 1)).card
      rw [hopen1]; decide
    · change (openClaims (ascendingPath σ 2)).card ≤ 2
      rw [hopen2]; decide
  refine ⟨hend, ?_, ?_, hopen1⟩
  · rw [endPrice, hend]
    exact hp2
  · ext T
    rw [mem_ascendingSales, hend, hopen2, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact (Finset.eq_of_subset_of_card_le h2 (by rw [h1]; decide)).symm
    · rintro rfl
      refine ⟨by decide, le_rfl, ?_⟩
      change _ ⊆ openClaims (ascendingPath σ 1)
      rw [hopen1]
      decide

/-- The course of the auction if the opponent gives up both units at the same price `c`: the
follower wins both units. -/
theorem following_path_equal {c : ℝ} (hc : 0 ≤ c) (hc' : c < 100) :
    let σ := followingProfile (pairBid c c le_rfl hc)
    endPrice σ = c ∧ ascendingSales σ = {{(0, 0), (0, 1)}} := by
  intro σ
  set P := ascendingPlan σ with hP
  have hnone : (clockStart (Fin 2) 2 0).exit (1, 1) = none := rfl
  have c0 : ∀ k, closingPlan P (clockStart (Fin 2) 2 0) (0, k) = 100 := fun k => by
    have : P (clockStart (Fin 2) 2 0) (0, k) = 100 := by
      change (followingStrategy (clockStart (Fin 2) 2 0)).1 k = 100
      simp only [followingStrategy, hnone, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      fin_cases k <;> rfl
    rw [closingPlan, this]
    exact max_eq_right (by norm_num [clockStart])
  have c1 : ∀ k, closingPlan P (clockStart (Fin 2) 2 0) (1, k) = c := fun k => by
    have : P (clockStart (Fin 2) 2 0) (1, k) = c := by
      change (pairBid c c le_rfl hc).1 k = c
      fin_cases k <;> rfl
    rw [closingPlan, this]
    exact max_eq_right hc
  have hall : ∀ c, c ∈ openClaims (clockStart (Fin 2) 2 0) := fun c => by
    rw [openClaims_start]; exact Finset.mem_univ c
  obtain ⟨hp1, ho1, -⟩ := clockStep_eq P (hall (1, 1)) (c1 1) (fun d hd => by
    clear hd
    revert d
    rw [forall_claim, c0, c0, c1, c1]
    exact ⟨hc'.le, hc'.le, le_rfl, le_rfl⟩)
  have hopen1 : openClaims (ascendingPath σ 1) = {(0, 0), (0, 1)} := by
    ext d
    change d ∈ openClaims (clockStep P (clockStart (Fin 2) 2 0)) ↔ _
    rw [ho1]
    revert d
    rw [forall_claim, c0, c0, c1, c1]
    simp only [hall, true_and]
    refine ⟨iff_of_true hc' (by decide), iff_of_true hc' (by decide),
      iff_of_false (lt_irrefl _) (by decide), iff_of_false (lt_irrefl _) (by decide)⟩
  have hend : ascendingEnd σ = 1 := by
    refine stopRound_eq P (clockStart (Fin 2) 2 0) (t := 0) ?_ ?_
    · change 2 < (openClaims (clockStart (Fin 2) 2 0)).card
      rw [openClaims_start]; decide
    · change (openClaims (ascendingPath σ 1)).card ≤ 2
      rw [hopen1]; decide
  refine ⟨?_, ?_⟩
  · rw [endPrice, hend]
    exact hp1
  · ext T
    rw [mem_ascendingSales, hend, hopen1, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact (Finset.eq_of_subset_of_card_le h2 (by rw [h1]; decide)).symm
    · rintro rfl
      refine ⟨by decide, le_rfl, ?_⟩
      change _ ⊆ openClaims (clockStart (Fin 2) 2 0)
      rw [openClaims_start]
      exact Finset.subset_univ _

/-- Every unit is worth `100` to bidder `0` and `10` to bidder `1`, whatever the signals are. -/
def knownValue {X : Fin 2 → Type*} (i : Fin 2) (_ : ∀ j, X j) (n : ℕ) : ℝ :=
  (![100, 10] : Fin 2 → ℝ) i * n

variable {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)]

/-- **p. 180 and Figure 12.5** (Krishna): the multiunit English auction is *not* strategically
equivalent to the uniform-price auction. This is shown for two units and two bidders with known
values. (The text gives the same reason as for a single unit, information; in this example it
is information on the demand of the opponent.) -/
theorem claim_12_english_not_strategic (S : SignalStructure X) :
    ¬ PrivateValues.StrategicallyEquivalent
      (englishGame (K := 2) S knownValue) ((uniformPrice (Fin 2) 2).game S knownValue) := by
  rintro ⟨R, hR⟩
  have := S.prior_prob
  obtain ⟨x⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  obtain ⟨a, ha⟩ := hR.left 0 followingStrategy
  -- the profits in the uniform-price auction in terms of the expected number of units and the price
  have hform : ∀ b : Fin 2 → BidVec 2, ∀ i, ((uniformPrice (Fin 2) 2).game S knownValue).payoff i b
      x = ((![100, 10] : Fin 2 → ℝ) i - clearingPrice fun j => (b j).1) *
        tieAverage (fun j => (b j).1) fun T => (units T i : ℝ) := by
    intro b i
    rw [mul_comm, ← tieAverage_mul_const]
    refine tieAverage_congr fun T _ => ?_
    simp only [knownValue, uniformPrice]
    ring
  have hsum : ∀ b : Fin 2 → BidVec 2, tieAverage (fun j => (b j).1) (fun T => (units T 0 : ℝ)) +
      tieAverage (fun j => (b j).1) (fun T => (units T 1 : ℝ)) = 2 := by
    intro b
    rw [← tieAverage_add]
    refine tieAverage_eq fun T hT => ?_
    have h1 := sum_units T
    rw [Fin.sum_univ_two, hT.card] at h1
    exact_mod_cast h1
  have hunits : ∀ T : Finset (Fin 2 × Fin 2), T = {(0, 0), (0, 1)} → units T 0 = 2 ∧ units T 1 = 0
    := by rintro T rfl; decide
  have hunits' : ∀ T : Finset (Fin 2 × Fin 2), T = {(0, 0), (1, 0)} →
      units T 0 = 1 ∧ units T 1 = 1 := by rintro T rfl; decide
  -- against the bids `(5, 5)` he wins both units at the price `5`
  obtain ⟨b, hb⟩ := hR.left 1 (constStrategy (pairBid 5 5 le_rfl (by norm_num)))
  have hmatch : ∀ j, R j (followingProfile (pairBid 5 5 le_rfl (by norm_num)) j) (![a, b] j) :=
    fun j => by fin_cases j <;> assumption
  obtain ⟨hp, hs⟩ := following_path_equal (c := 5) (by norm_num) (by norm_num)
  have h0 := hR.payoff 0 _ _ x hmatch
  have h1 := hR.payoff 1 _ _ x hmatch
  have e0 : (englishGame (K := 2) S knownValue).payoff 0
      (followingProfile (pairBid 5 5 le_rfl (by norm_num))) x = 190 := by
    refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs, Finset.mem_singleton] at hT
    rw [hp, (hunits T hT).1]
    norm_num [knownValue]
  have e1 : (englishGame (K := 2) S knownValue).payoff 1
      (followingProfile (pairBid 5 5 le_rfl (by norm_num))) x = 0 := by
    refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs, Finset.mem_singleton] at hT
    rw [hp, (hunits T hT).2]
    norm_num [knownValue]
  rw [e0, hform] at h0
  rw [e1, hform] at h1
  have h2 := hsum ![a, b]
  have hle : ∀ c : Fin 2 → BidVec 2, ∀ i,
      0 ≤ tieAverage (fun j => (c j).1) (fun T => (units T i : ℝ)) := fun c i =>
    le_tieAverage fun T _ => Nat.cast_nonneg _
  have hn0 := hle ![a, b] 0
  have hn1 := hle ![a, b] 1
  set p := clearingPrice fun j => ((![a, b] : Fin 2 → BidVec 2) j).1 with hpdef
  set m0 := tieAverage (fun j => ((![a, b] : Fin 2 → BidVec 2) j).1) (fun T => (units T 0 : ℝ))
    with hm0
  set m1 := tieAverage (fun j => ((![a, b] : Fin 2 → BidVec 2) j).1) (fun T => (units T 1 : ℝ))
    with hm1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hm1' : m1 = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exfalso
      have : p = 10 := by linarith
      rw [this] at h0
      linarith
    · exact h
  have hp5 : p = 5 := by
    have : m0 = 2 := by linarith
    rw [this] at h0
    linarith
  -- so his second bid is at least `5`
  have ha5 : 5 ≤ a.1 1 := by
    obtain ⟨T, hT⟩ := exists_isWinning fun j => ((![a, b] : Fin 2 → BidVec 2) j).1
    have h3 := (hT.clearingPrice_spec (by norm_num)).2.1
    by_contra hlt
    -- bidder 1 would win a unit in every winning set
    have : ∀ T, IsWinning (fun j => ((![a, b] : Fin 2 → BidVec 2) j).1) T →
        (1 : ℝ) ≤ units T 1 := by
      intro T hT
      have h3 := (hT.clearingPrice_spec (by norm_num)).2.1
      have h4 : (0, 1) ∉ T := fun h => hlt (by
        have := h3 _ h
        rw [← hpdef, hp5] at this
        exact this)
      have h5 := sum_units T
      rw [Fin.sum_univ_two, hT.card] at h5
      have h6 : units T 0 ≤ 1 := by
        by_contra h7
        obtain ⟨l, hl, hlT⟩ := exists_won_ge (S := T) (i := 0) (k := 1) (by
          simp only [Fin.val_one]; omega)
        obtain rfl : l = 1 := le_antisymm (Fin.le_last l) hl
        exact h4 hlT
      exact_mod_cast (show 1 ≤ units T 1 by omega)
    have h7 := le_tieAverage this
    rw [← hm1, hm1'] at h7
    linarith
  -- against the bids `(6, 1)` he wins one unit at the price `1`
  obtain ⟨b', hb'⟩ := hR.left 1 (constStrategy (pairBid 6 1 (by norm_num) (by norm_num)))
  have hmatch' : ∀ j, R j (followingProfile (pairBid 6 1 (by norm_num) (by norm_num)) j)
      (![a, b'] j) := fun j => by fin_cases j <;> assumption
  obtain ⟨-, hp', hs', -⟩ := following_path (a := 6) (q := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have k0 := hR.payoff 0 _ _ x hmatch'
  have k1 := hR.payoff 1 _ _ x hmatch'
  have f0 : (englishGame (K := 2) S knownValue).payoff 0
      (followingProfile (pairBid 6 1 (by norm_num) (by norm_num))) x = 99 := by
    refine saleAverage_eq (by rw [hs']; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs', Finset.mem_singleton] at hT
    rw [hp', (hunits' T hT).1]
    norm_num [knownValue]
  have f1 : (englishGame (K := 2) S knownValue).payoff 1
      (followingProfile (pairBid 6 1 (by norm_num) (by norm_num))) x = 9 := by
    refine saleAverage_eq (by rw [hs']; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs', Finset.mem_singleton] at hT
    rw [hp', (hunits' T hT).2]
    norm_num [knownValue]
  rw [f0, hform] at k0
  rw [f1, hform] at k1
  have k2 := hsum ![a, b']
  have k3 := hle ![a, b'] 1
  have k4 : 0 ≤ clearingPrice fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1 := by
    obtain ⟨T, hT⟩ := exists_isWinning fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1
    obtain ⟨c, -, hc⟩ := (hT.clearingPrice_spec (by norm_num)).2.2
    rw [← hc]
    exact ((![a, b'] : Fin 2 → BidVec 2) c.1).2.2 c.2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at k0 k1
  set p' := clearingPrice fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1 with hpdef'
  set n0 := tieAverage (fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1) (fun T => (units T 0 : ℝ))
    with hn0'
  set n1 := tieAverage (fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1) (fun T => (units T 1 : ℝ))
    with hn1'
  have hn1e : n1 = 1 := by
    have h3 : n0 = 2 - n1 := by linarith
    rw [h3] at k0
    have h4 : 5 * (n1 - 1) * (n1 * 5 + 1) * 9 = 0 := by nlinarith
    have h5 : n1 * 5 + 1 ≠ 0 := by linarith
    have h6 : (n1 - 1) = 0 := by
      by_contra h7
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h7) h5) (by norm_num)) h4
    linarith
  have hp1 : p' = 1 := by
    rw [hn1e] at k1
    linarith
  -- but he wins both units at this price
  have : n1 = 0 := by
    refine tieAverage_eq fun T hT => ?_
    have h3 := (hT.clearingPrice_spec (by norm_num)).1
    have h4 : (0, 1) ∈ T := by
      by_contra h
      have := h3 _ h
      rw [← hpdef', hp1] at this
      change a.1 1 ≤ 1 at this
      linarith
    have h5 : (0, 0) ∈ T := by
      by_contra h
      have := h3 _ h
      rw [← hpdef', hp1] at this
      change a.1 0 ≤ 1 at this
      have := a.2.1 (show (0 : Fin 2) ≤ 1 by decide)
      linarith
    have h6 : T = {(0, 0), (0, 1)} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hT.card]; decide)).symm
      simp [Finset.insert_subset_iff, h4, h5]
    rw [(hunits T h6).2]
    norm_num
  linarith

/-- **p. 180 and Figure 12.5** (Krishna): the Ausubel auction is *not* strategically equivalent to
the Vickrey auction. -/
theorem claim_12_ausubel_not_strategic (S : SignalStructure X) :
    ¬ PrivateValues.StrategicallyEquivalent
      (ausubelGame (K := 2) S knownValue) ((vickrey (Fin 2) 2).game S knownValue) := by
  rintro ⟨R, hR⟩
  have := S.prior_prob
  obtain ⟨x⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  obtain ⟨a, ha⟩ := hR.left 0 followingStrategy
  -- the possible profits of bidder 1 in the Vickrey auction
  let F : Finset (Finset (Fin 2 × Fin 2)) → ℝ := fun W => saleAverage W fun T =>
    knownValue 1 x (units T 1) - (vickrey (Fin 2) 2).pay (fun _ => a.1) 1 (units T 1)
  refine (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)) ?_
  refine Set.Finite.of_finite_image (f := fun q => 10 - q)
    ((Set.finite_range F).subset ?_) (fun q _ q' _ h => by simpa using h)
  rintro _ ⟨q, hq, rfl⟩
  have hq6 : q < 6 := by linarith [hq.2]
  obtain ⟨b, hb⟩ := hR.left 1 (constStrategy (pairBid 6 q hq6.le hq.1.le))
  have hmatch : ∀ j, R j (followingProfile (pairBid 6 q hq6.le hq.1.le) j) (![a, b] j) :=
    fun j => by fin_cases j <;> assumption
  refine ⟨winningSets fun j => ((![a, b] : Fin 2 → BidVec 2) j).1, ?_⟩
  have h1 := hR.payoff 1 _ _ x hmatch
  obtain ⟨hend, hp, hs, ho⟩ := following_path hq.1.le hq6 (by norm_num)
  have e1 : (ausubelGame (K := 2) S knownValue).payoff 1
      (followingProfile (pairBid 6 q hq6.le hq.1.le)) x = 10 - q := by
    refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs, Finset.mem_singleton] at hT
    have hu : units T 1 = 1 := by subst hT; decide
    have hc0 : clinched (ascendingPath (followingProfile (pairBid 6 q hq6.le hq.1.le)) 0) 1 = 0 :=
      clinched_start 0 1
    have hc1 : clinched (ascendingPath (followingProfile (pairBid 6 q hq6.le hq.1.le)) 1) 1 = 0 :=
      by rw [clinched, ho]; decide
    rw [ausubelPay, hend, hp, hu]
    simp [hc0, hc1, knownValue]
  rw [e1] at h1
  change _ = 10 - q
  rw [h1]
  refine saleAverage_congr fun T _ => ?_
  congr 1

/-! ### The Dutch auction -/

open Classical in
/-- The strategy of a bidder in the Dutch auction for two units who buys a unit at half the price
at which his opponent has bought the first one, and is not interested otherwise. -/
noncomputable def halfPriceStrategy : ClockStrategy (Fin 2) 2 := fun s =>
  pairBid (max (((s.exit (1, 0)).getD 0) / 2) 0) 0 (le_max_right _ _) le_rfl

/-- If the opponent buys the first unit at the price `p`, the bidder buys the other one at the price
`p / 2`. -/
theorem halfPrice_path {p : ℝ} (hp : 0 < p) (hp' : p < 20) :
    let σ : Fin 2 → ClockStrategy (Fin 2) 2 :=
      ![halfPriceStrategy, constStrategy (pairBid p 0 hp.le le_rfl)]
    dutchSales 20 σ = {{(0, 0), (1, 0)}} ∧ purchasePrice 20 σ (0, 0) = p / 2 := by
  intro σ
  set P := descendingPlan σ with hP
  have hall : ∀ c, c ∈ openClaims (clockStart (Fin 2) 2 (-20)) := fun c => by
    rw [openClaims_start]; exact Finset.mem_univ c
  have c0 : ∀ k, closingPlan P (clockStart (Fin 2) 2 (-20)) (0, k) = 0 := fun k => by
    have : P (clockStart (Fin 2) 2 (-20)) (0, k) = 0 := by
      change -(halfPriceStrategy (clockStart (Fin 2) 2 (-20)).mirror).1 k = 0
      simp only [halfPriceStrategy, UnitClock.mirror, clockStart, Option.map_none, Option.getD_none]
      fin_cases k <;> simp [pairBid]
    rw [closingPlan, this]
    exact max_eq_right (by norm_num [clockStart])
  have c1 : closingPlan P (clockStart (Fin 2) 2 (-20)) (1, 0) = -p :=
    max_eq_right (by change (-20 : ℝ) ≤ -p; linarith)
  have c2 : closingPlan P (clockStart (Fin 2) 2 (-20)) (1, 1) = 0 := by
    change max (-20) (-(0 : ℝ)) = 0
    norm_num
  obtain ⟨hp1, ho1, he1⟩ := clockStep_eq P (hall (1, 0)) c1 (fun d hd => by
    clear hd
    revert d
    rw [forall_claim, c0, c0, c1, c2]
    exact ⟨by linarith, by linarith, le_rfl, by linarith⟩)
  have hopen1 : openClaims (descendingPath 20 σ 1) = {(0, 0), (0, 1), (1, 1)} := by
    ext c
    change c ∈ openClaims (clockStep P (clockStart (Fin 2) 2 (-20))) ↔ _
    rw [ho1]
    revert c
    rw [forall_claim, c0, c0, c1, c2]
    simp only [hall, true_and]
    exact ⟨iff_of_true (by linarith) (by decide), iff_of_true (by linarith) (by decide),
      iff_of_false (lt_irrefl _) (by decide), iff_of_true (by linarith) (by decide)⟩
  set s := descendingPath 20 σ 1 with hs
  have hprice : s.price = -p := hp1
  have hx : s.exit (1, 0) = some (-p) := he1 _ (hall _) c1
  have hhalf : (halfPriceStrategy s.mirror).1 0 = p / 2 := by
    change max (((s.mirror.exit (1, 0)).getD 0) / 2) 0 = p / 2
    simp only [UnitClock.mirror, hx, Option.map_some, neg_neg, Option.getD_some]
    exact max_eq_left (by linarith)
  have d0 : closingPlan P s (0, 0) = -(p / 2) := by
    change max s.price (-(halfPriceStrategy s.mirror).1 0) = _
    rw [hhalf, hprice]
    exact max_eq_right (by linarith)
  have d1 : closingPlan P s (0, 1) = 0 := by
    change max s.price (-(0 : ℝ)) = _
    rw [hprice, neg_zero]
    exact max_eq_right (by linarith)
  have d2 : closingPlan P s (1, 1) = 0 := by
    change max s.price (-(0 : ℝ)) = _
    rw [hprice, neg_zero]
    exact max_eq_right (by linarith)
  obtain ⟨-, ho2, he2⟩ := clockStep_eq P (s := s) (c := (0, 0)) (by rw [hopen1]; decide) d0
    (fun d hd => by
      rw [hopen1] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · rw [d0]
      · rw [d1]; linarith
      · rw [d2]; linarith)
  have hopen2 : openClaims (descendingPath 20 σ 2) = {(0, 1), (1, 1)} := by
    ext c
    change c ∈ openClaims (clockStep P s) ↔ _
    rw [ho2, hopen1]
    revert c
    rw [forall_claim, d0, d1, d2]
    exact ⟨iff_of_false (fun h => lt_irrefl _ h.2) (by decide),
      iff_of_true ⟨by decide, by linarith⟩ (by decide),
      iff_of_false (fun h => absurd h.1 (by decide)) (by decide),
      iff_of_true ⟨by decide, by linarith⟩ (by decide)⟩
  have hend : descendingEnd 20 σ = 2 := by
    refine stopRound_eq P (clockStart (Fin 2) 2 (-20)) (t := 1) ?_ ?_
    · change 2 < (openClaims (descendingPath 20 σ 1)).card
      rw [hopen1]; decide
    · change (openClaims (descendingPath 20 σ 2)).card ≤ 2
      rw [hopen2]; decide
  refine ⟨?_, ?_⟩
  · ext T
    rw [mem_dutchSales, hend, hopen2, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -, h3⟩
      refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) (by rw [h1]; decide)
      have key : ∀ c : Fin 2 × Fin 2, c ∉ ({(0, 1), (1, 1)} : Finset (Fin 2 × Fin 2)) →
          c ∈ ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) := by decide
      exact key c (h3 c hc)
    · rintro rfl
      refine ⟨by decide, fun c hc => ?_, by decide⟩
      change c ∉ openClaims (descendingPath 20 σ 1) at hc
      rw [hopen1] at hc
      revert c
      decide
  · rw [purchasePrice, hend]
    have : (descendingPath 20 σ 2).exit (0, 0) = some (-(p / 2)) :=
      he2 _ (by rw [hopen1]; decide) d0
    rw [this, Option.getD_some, neg_neg]

/-- **p. 180** (Krishna): the multiunit Dutch auction is *not* strategically equivalent to the
discriminatory auction. The text explains this by interdependent values; it holds for known
values too, as strategies can react to the prices at which units are sold. -/
theorem claim_12_dutch_not_strategic (S : SignalStructure X) :
    ¬ PrivateValues.StrategicallyEquivalent
      (dutchGame (K := 2) 20 S knownValue) ((discriminatory (Fin 2) 2).game S knownValue) := by
  rintro ⟨R, hR⟩
  have := S.prior_prob
  obtain ⟨x⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  obtain ⟨a, ha⟩ := hR.left 0 halfPriceStrategy
  -- the possible profits of bidder 0 in the discriminatory auction
  let F : Finset (Finset (Fin 2 × Fin 2)) → ℝ := fun W => saleAverage W fun T =>
    knownValue 0 x (units T 0) - totalValue a.1 (units T 0)
  refine (Set.Ioo_infinite (show (0 : ℝ) < 20 by norm_num)) ?_
  refine Set.Finite.of_finite_image (f := fun p => 100 - p / 2)
    ((Set.finite_range F).subset ?_) (fun p _ p' _ h => by
      simp only at h
      linarith)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨b, hb⟩ := hR.left 1 (constStrategy (pairBid p 0 hp.1.le le_rfl))
  have hmatch : ∀ j, R j ((![halfPriceStrategy, constStrategy (pairBid p 0 hp.1.le le_rfl)] :
      Fin 2 → ClockStrategy (Fin 2) 2) j) (![a, b] j) :=
    fun j => by fin_cases j <;> assumption
  refine ⟨winningSets fun j => ((![a, b] : Fin 2 → BidVec 2) j).1, ?_⟩
  have h1 := hR.payoff 0 _ _ x hmatch
  obtain ⟨hs, hpp⟩ := halfPrice_path hp.1 hp.2
  have e1 : (dutchGame (K := 2) 20 S knownValue).payoff 0
      ![halfPriceStrategy, constStrategy (pairBid p 0 hp.1.le le_rfl)] x = 100 - p / 2 := by
    refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs, Finset.mem_singleton] at hT
    have hu : units T 0 = 1 := by subst hT; decide
    have hf : (T.filter fun c => c.1 = 0) = {(0, 0)} := by subst hT; decide
    rw [hu, dutchPay, hf, Finset.sum_singleton, hpp]
    norm_num [knownValue]
  rw [e1] at h1
  exact h1.symm

end Krishna.MultiunitPrivate
