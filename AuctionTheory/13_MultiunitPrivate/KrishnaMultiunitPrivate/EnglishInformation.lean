/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.WeakEquivalences

/-!
# The information in a multiunit English auction matters even with private values

Krishna, *Auction Theory*, p. 180: "with private values, this information is irrelevant", on the
information that becomes available in the course of a multiunit English auction.

`claim_12_english_information_printed_false`: two units, two bidders, independent private values.
Bidder `0` has the values `(100, 100)`. Bidder `1` has the values `(60, 1)` or `(60, 60)` with equal
probability. Truthful bidding is a Bayesian-Nash equilibrium of the uniform-price auction. But the
same behaviour is not an equilibrium of the English auction: if bidder `1` gives up exactly one unit
at the price `1`, then bidder `0` knows that he can stop the auction at this price by giving up a
unit too, and he is better off if he does so.

So behaviour according to equilibrium bid vectors of the sealed-bid auction need not be an
equilibrium of the open auction. (The statement does not exclude that the English auction has
some other equilibrium with the same outcomes.)
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- The two bidders' values: `(100, 100)`, and `(60, 1)` or `(60, 60)`. -/
noncomputable def englishInfoValue : Fin 2 → Bool → BidVec 2 := fun i t =>
  if i = 0 then pairBid 100 100 le_rfl (by norm_num)
  else if t then pairBid 60 1 (by norm_num) (by norm_num)
  else pairBid 60 60 le_rfl (by norm_num)

/-- A fair coin. -/
noncomputable def fairCoin : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

theorem isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [fairCoin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

theorem integral_fairCoin (g : Bool → ℝ) : ∫ t, g t ∂fairCoin = (g true + g false) / 2 := by
  have h : ∀ t, Integrable g ((2 : ENNReal)⁻¹ • Measure.dirac t) := fun t =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [fairCoin, integral_add_measure (h _) (h _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Independent signals, each given by a fair coin. -/
noncomputable def coinSignals : SignalStructure fun _ : Fin 2 => Bool :=
  haveI := isProbabilityMeasure_fairCoin
  SignalStructure.indep fun _ => fairCoin

/-- The expected payoff of bidder `0`, who has only to average over the two types of his
opponent. -/
theorem interim_coinSignals {A : Type*} (u : Fin 2 → (Fin 2 → A) → (Fin 2 → Bool) → ℝ)
    (α : Fin 2 → Bool → A) (t : Bool) (a : A) :
    IncompleteGame.interim (A := fun _ => A) ⟨coinSignals, u⟩ α 0 t a =
      (u 0 ![a, α 1 true] ![t, true] + u 0 ![a, α 1 false] ![t, false]) / 2 := by
  have := isProbabilityMeasure_fairCoin
  rw [coinSignals, IncompleteGame.interim_indep _ _ _ _ _ _ (measurable_of_finite _)]
  have h : ∀ x : Fin 2 → Bool, u 0 (Function.update (playAt α x) 0 a) (Function.update x 0 t) =
      (fun s => u 0 ![a, α 1 s] ![t, s]) (x 1) := fun x => by
    have h1 : Function.update (playAt α x) 0 a = ![a, α 1 (x 1)] := by
      funext j; fin_cases j <;> rfl
    have h2 : Function.update x 0 t = ![t, x 1] := by
      funext j; fin_cases j <;> rfl
    rw [h1, h2]
  simp only [h]
  have hmap := integral_map (μ := Measure.pi fun _ : Fin 2 => fairCoin)
    (measurable_pi_apply (1 : Fin 2)).aemeasurable
    (measurable_of_finite fun s => u 0 ![a, α 1 s] ![t, s]).aestronglyMeasurable
  rw [← integral_fairCoin fun s => u 0 ![a, α 1 s] ![t, s], ← hmap]
  exact congrArg (fun μ => ∫ s, u 0 ![a, α 1 s] ![t, s] ∂μ)
    (measurePreserving_eval (fun _ : Fin 2 => fairCoin) 1).map_eq

theorem totalValue_pair (a b : ℝ) (hab : b ≤ a) (hb : 0 ≤ b) :
    totalValue (pairBid a b hab hb).1 0 = 0 ∧ totalValue (pairBid a b hab hb).1 1 = a ∧
      totalValue (pairBid a b hab hb).1 2 = a + b := by
  simp [totalValue, pairBid, Fin.sum_univ_two]

/-- Bidder `0`'s payoff in the uniform-price auction against the bids `(60, c)`. If his second bid
is at least `60`, the payoff is at most `80`; otherwise it is at most `100 - c`. -/
theorem uniform_payoff_le (a : BidVec 2) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 60) :
    (60 ≤ a.1 1 → (uniformPrice (Fin 2) 2).payoff
      (fun j => ((![a, pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1) 0
        (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) ≤ 80) ∧
      (a.1 1 < 60 → (uniformPrice (Fin 2) 2).payoff
        (fun j => ((![a, pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1) 0
          (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) ≤ 100 - c) := by
  set b : Fin 2 → Fin 2 → ℝ := fun j => ((![a, pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1
    with hb
  have hbA : ∀ j, Antitone (b j) := fun j =>
    ((![a, pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).2.1
  obtain ⟨h0, h1, h2⟩ := totalValue_pair 100 100 le_rfl (by norm_num)
  have hcomp := fun k => competing_of_two hbA (i := 0) (j := 1) (by decide) (by decide) k
  have hc0 : competing b 0 0 = 60 := hcomp 0
  have hc1 : competing b 0 1 = c := hcomp 1
  constructor
  · intro ha
    refine tieAverage_le fun T hT => ?_
    have hu := units_le T 0
    change _ - ((units T 0 : ℕ) : ℝ) * clearingPrice b ≤ 80
    interval_cases hn : units T 0
    · rw [h0]; norm_num
    · have h3 := (claim_12_price_a hbA hT (i := 0) (k := 0) (by simpa using hn)).1 1 rfl
      have h4 : a.1 1 ≤ clearingPrice b := h3 ▸ le_max_left _ _
      rw [h1]; push_cast; linarith
    · have h3 := (claim_12_price_a hbA hT (i := 0) (k := 1) (by simpa using hn)).2 rfl
      have h4 : clearingPrice b = 60 := h3.trans hc0
      rw [h2, h4]; norm_num
  · intro ha
    refine tieAverage_le fun T hT => ?_
    have hu := units_le T 0
    change _ - ((units T 0 : ℕ) : ℝ) * clearingPrice b ≤ 100 - c
    interval_cases hn : units T 0
    · rw [h0]; norm_num; linarith
    · have h3 := (claim_12_price_a hbA hT (i := 0) (k := 0) (by simpa using hn)).1 1 rfl
      have h4 : c ≤ clearingPrice b := h3 ▸ (hc1 ▸ le_max_right _ _)
      rw [h1]; push_cast; linarith
    · exfalso
      have h3 := hT.competing_le hbA (i := 0) (k := 1) (by rw [hn]; decide)
      have h4 : (60 : ℝ) ≤ a.1 1 := hc0 ▸ h3
      linarith

/-- With truthful bidding bidder `0` wins both units at the price `60`. -/
theorem uniform_payoff_truthful {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 60) :
    (uniformPrice (Fin 2) 2).payoff
      (fun j => ((![pairBid 100 100 le_rfl (by norm_num), pairBid 60 c hc' hc] :
        Fin 2 → BidVec 2) j).1) 0 (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) = 80 := by
  set b : Fin 2 → Fin 2 → ℝ := fun j => ((![pairBid 100 100 le_rfl (by norm_num),
    pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1 with hb
  have hbA : ∀ j, Antitone (b j) := fun j =>
    ((![pairBid 100 100 le_rfl (by norm_num), pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).2.1
  have hc0 : competing b 0 0 = 60 :=
    competing_of_two hbA (i := 0) (j := 1) (by decide) (by decide) 0
  have hall : ∀ T, IsWinning b T → units T 0 = 2 := by
    rw [claim_12_units_iff b hbA 0 le_rfl]
    refine ⟨fun k hk => ?_, fun k hk => absurd hk k.2.ne⟩
    obtain rfl : k = 1 := Fin.ext (by simpa using hk)
    change competing b 0 0 < 100
    rw [hc0]; norm_num
  rw [MultiunitFormat.payoff_eq_of_units _ hall]
  obtain ⟨T, hT⟩ := exists_isWinning b
  have h3 := (claim_12_price_a hbA hT (i := 0) (k := 1) (by simpa using hall T hT)).2 rfl
  have h4 : clearingPrice b = 60 := h3.trans hc0
  change _ - ((2 : ℕ) : ℝ) * clearingPrice b = 80
  rw [(totalValue_pair 100 100 le_rfl (by norm_num)).2.2, h4]
  norm_num

/-- Against the bids `(100, 100)` a bidder with values of at most `60` cannot make a profit. -/
theorem uniform_payoff_rival (a : BidVec 2) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 60) :
    (uniformPrice (Fin 2) 2).payoff
      (fun j => ((![pairBid 100 100 le_rfl (by norm_num), a] : Fin 2 → BidVec 2) j).1) 1
        (totalValue (pairBid 60 c hc' hc).1) ≤ 0 := by
  set b : Fin 2 → Fin 2 → ℝ := fun j => ((![pairBid 100 100 le_rfl (by norm_num), a] :
    Fin 2 → BidVec 2) j).1 with hb
  obtain ⟨h0, h1, h2⟩ := totalValue_pair 60 c hc' hc
  refine tieAverage_le fun T hT => ?_
  have hu := units_le T 1
  have hsum := sum_units T
  rw [Fin.sum_univ_two, hT.card] at hsum
  have hprice : 0 < units T 1 → 100 ≤ clearingPrice b := fun h => by
    obtain ⟨k, -, hk⟩ := exists_lost_le (S := T) (i := 0) (k := 1)
      (by simp only [Fin.val_one]; omega)
    have h5 := (hT.clearingPrice_spec (by norm_num)).1 _ hk
    have h6 : b 0 k = 100 := by fin_cases k <;> rfl
    exact h6 ▸ h5
  change _ - ((units T 1 : ℕ) : ℝ) * clearingPrice b ≤ 0
  interval_cases hn : units T 1
  · rw [h0]; norm_num
  · have := hprice one_pos
    rw [h1]; push_cast; linarith
  · have := hprice two_pos
    rw [h2]; push_cast; linarith

/-- With truthful bidding bidder `1` gets nothing. -/
theorem uniform_payoff_rival_truthful {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 60) :
    0 ≤ (uniformPrice (Fin 2) 2).payoff
      (fun j => ((![pairBid 100 100 le_rfl (by norm_num), pairBid 60 c hc' hc] :
        Fin 2 → BidVec 2) j).1) 1 (totalValue (pairBid 60 c hc' hc).1) := by
  set b : Fin 2 → Fin 2 → ℝ := fun j => ((![pairBid 100 100 le_rfl (by norm_num),
    pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1 with hb
  have hbA : ∀ j, Antitone (b j) := fun j =>
    ((![pairBid 100 100 le_rfl (by norm_num), pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).2.1
  have hc1 : competing b 1 1 = 100 :=
    competing_of_two hbA (i := 1) (j := 0) (by decide) (by decide) 1
  have hall : ∀ T, IsWinning b T → units T 1 = 0 := by
    rw [claim_12_units_iff b hbA 1 (Nat.zero_le _)]
    refine ⟨fun k hk => absurd hk (Nat.succ_ne_zero _), fun k hk => ?_⟩
    obtain rfl : k = 0 := Fin.ext (by simpa using hk)
    change 60 < competing b 1 1
    rw [hc1]; norm_num
  rw [MultiunitFormat.payoff_eq_of_units _ hall, totalValue_zero, (pay_zero b 1).2.1]
  norm_num

/-- **p. 180** (Krishna): "with private values, this information is irrelevant", said of the
multiunit English auction, is false. With the independent private values `englishInfoValue`,
truthful bidding is an equilibrium of the uniform-price auction, but reducing one's demand in the
same way is not an equilibrium of the English auction: bidder `0` gains if he uses the
information that his opponent has given up one unit. -/
theorem claim_12_english_information_printed_false :
    ((uniformPrice (Fin 2) 2).privateGame coinSignals englishInfoValue).IsBNE englishInfoValue ∧
      ¬ (englishGame coinSignals (privateValue englishInfoValue)).IsBNE
        fun i t => constStrategy (englishInfoValue i t) := by
  have hv0 : ∀ t, englishInfoValue 0 t = pairBid 100 100 le_rfl (by norm_num) := fun t => rfl
  have hv1 : englishInfoValue 1 true = pairBid 60 1 (by norm_num) (by norm_num) := rfl
  have hv2 : englishInfoValue 1 false = pairBid 60 60 le_rfl (by norm_num) := rfl
  constructor
  · intro i t a
    fin_cases i
    · refine (interim_coinSignals _ _ t a).trans_le ?_
      refine le_trans ?_ (interim_coinSignals _ _ t _).ge
      have h1 := uniform_payoff_le a (c := 1) (by norm_num) (by norm_num)
      have h2 := uniform_payoff_le a (c := 60) (by norm_num) le_rfl
      have h3 := uniform_payoff_truthful (c := 1) (by norm_num) (by norm_num)
      have h4 := uniform_payoff_truthful (c := 60) (by norm_num) le_rfl
      change ((uniformPrice (Fin 2) 2).payoff _ 0 _ + (uniformPrice (Fin 2) 2).payoff _ 0 _) / 2 ≤
        ((uniformPrice (Fin 2) 2).payoff _ 0 _ + (uniformPrice (Fin 2) 2).payoff _ 0 _) / 2
      rw [hv1, hv2]
      refine le_trans ?_ (show (80 + 80 : ℝ) / 2 ≤ _ from ?_)
      · rcases le_or_gt 60 (a.1 1) with h | h
        · have h5 := h1.1 h
          have h6 := h2.1 h
          change _ ≤ _ at h5
          change _ ≤ _ at h6
          exact div_le_div_of_nonneg_right (add_le_add h5 h6) (by norm_num)
        · have h5 := h1.2 h
          have h6 := h2.2 h
          refine (div_le_div_of_nonneg_right (add_le_add h5 h6) (by norm_num)).trans ?_
          norm_num
      · exact div_le_div_of_nonneg_right (add_le_add h3.ge h4.ge) (by norm_num)
    · have hown := (coinSignals.post_spec 1).own t
      have hfin : ∀ g : (Fin 2 → Bool) → ℝ, Integrable g (coinSignals.post 1 t) := fun g => by
        have := ((coinSignals.post_spec 1).markov).isProbabilityMeasure t
        exact Integrable.of_finite
      refine integral_mono_ae (hfin _) (hfin _) ?_
      filter_upwards [hown] with x hx
      have h1 : ∀ a' : BidVec 2, Function.update (playAt englishInfoValue x) 1 a' =
          ![pairBid 100 100 le_rfl (by norm_num), a'] := fun a' => by
        funext j; fin_cases j <;> rfl
      change (uniformPrice (Fin 2) 2).payoff (fun j =>
        (Function.update (playAt englishInfoValue x) 1 a j).1) 1
          (totalValue (englishInfoValue 1 (x 1)).1) ≤ (uniformPrice (Fin 2) 2).payoff (fun j =>
            (Function.update (playAt englishInfoValue x) 1 (englishInfoValue 1 t) j).1) 1
              (totalValue (englishInfoValue 1 (x 1)).1)
      rw [h1, h1, hx]
      cases t
      · rw [hv2]
        exact (uniform_payoff_rival a (by norm_num) le_rfl).trans
          (uniform_payoff_rival_truthful (by norm_num) le_rfl)
      · rw [hv1]
        exact (uniform_payoff_rival a (by norm_num) (by norm_num)).trans
          (uniform_payoff_rival_truthful (by norm_num) (by norm_num))
  · intro h
    have h1 := h 0 true followingStrategy
    unfold englishGame at h1
    rw [interim_coinSignals, interim_coinSignals] at h1
    have hval : ∀ s, privateValue englishInfoValue 0 (![true, s] : Fin 2 → Bool) =
        totalValue (pairBid 100 100 le_rfl (by norm_num)).1 := fun s => rfl
    obtain ⟨-, v1, v2⟩ := totalValue_pair 100 100 le_rfl (by norm_num)
    -- the payoffs of the bidder who follows
    have f1 : englishPayoff ![followingStrategy, constStrategy (englishInfoValue 1 true)] 0
        (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) = 99 := by
      obtain ⟨-, hp, hs, -⟩ := following_path (a := 60) (q := 1) (by norm_num) (by norm_num)
        (by norm_num)
      change englishPayoff (followingProfile (pairBid 60 1 (by norm_num) (by norm_num))) 0 _ = 99
      refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
      rw [hs, Finset.mem_singleton] at hT
      have hu : units T 0 = 1 := by subst hT; decide
      rw [hp, hu, v1]
      norm_num
    have f2 : englishPayoff ![followingStrategy, constStrategy (englishInfoValue 1 false)] 0
        (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) = 80 := by
      obtain ⟨hp, hs⟩ := following_path_equal (c := 60) (by norm_num) (by norm_num)
      change englishPayoff (followingProfile (pairBid 60 60 le_rfl (by norm_num))) 0 _ = 80
      refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
      rw [hs, Finset.mem_singleton] at hT
      have hu : units T 0 = 2 := by subst hT; decide
      rw [hp, hu, v2]
      norm_num
    -- the payoffs of the bidder who does not react
    have g : ∀ s, englishPayoff ![constStrategy (englishInfoValue 0 true),
        constStrategy (englishInfoValue 1 s)] 0
          (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) = 80 := by
      intro s
      have h2 : (![constStrategy (englishInfoValue 0 true), constStrategy (englishInfoValue 1 s)] :
          Fin 2 → ClockStrategy (Fin 2) 2) = fun j => constStrategy
            ((![englishInfoValue 0 true, englishInfoValue 1 s] : Fin 2 → BidVec 2) j) := by
        funext j; fin_cases j <;> rfl
      rw [h2, claim_12_english (by norm_num)]
      cases s
      · exact uniform_payoff_truthful (c := 60) (by norm_num) le_rfl
      · exact uniform_payoff_truthful (c := 1) (by norm_num) (by norm_num)
    simp only [hval, f1, f2, g] at h1
    norm_num at h1

end Krishna.MultiunitPrivate
