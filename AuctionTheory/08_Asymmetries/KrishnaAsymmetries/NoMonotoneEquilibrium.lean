/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.SealedBidGames
import KrishnaPrivateValues.SecondPrice

/-!
# Problem 8.3: a second-price auction without a monotone equilibrium

Krishna, *Auction Theory*, p. 126. There are three bidders and each has a low or a high signal:
`X₁ ∈ {1, 2}`, `X₂ ∈ {0, 4}`, `X₃ ∈ {0, 3}`. The signals of bidders 1 and 3 are perfectly
correlated and equally likely to be low or high. Bidder 2's signal is independent of them and is low
with probability `p`. The values are `V₁ = X₁ + X₂`, `V₂ = X₂` and `V₃ = X₃`.

* `problem_8_3_affiliated`: the signals are affiliated.
* `problem_8_3`: for `2/3 < p < 1` no equilibrium in undominated strategies is increasing, even in
  the weak sense. Bidder 1 bids more than `4` with the low signal and less than `3` with the high
  one (`problem_8_3_bids`).
* `problem_8_3_equilibrium`: there are undominated equilibria, which are not increasing.
* `problem_8_3_sharp`: for `0 < p ≤ 2/3` there is an increasing one.

Signals are coded as `false` (low) and `true` (high). A negative bid means that the bidder stays
out.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### The signals -/

/-- The signal profile in which bidders 1 and 3 have the signal `s` and bidder 2 the signal `t`. -/
def pairedProfile (s t : Bool) : Fin 3 → Bool := ![s, t, s]

/-- The signals `X₁ ∈ {1, 2}`, `X₂ ∈ {0, 4}`, `X₃ ∈ {0, 3}` as numbers. -/
noncomputable def signalLevel (i : Fin 3) (s : Bool) : ℝ :=
  if i = 0 then if s then 2 else 1 else if i = 1 then if s then 4 else 0 else if s then 3 else 0

/-- The larger code is the larger signal. -/
theorem signalLevel_strictMono (i : Fin 3) : StrictMono (signalLevel i) := by
  intro s t h
  obtain ⟨rfl, rfl⟩ : s = false ∧ t = true := by revert s t; decide
  fin_cases i <;> norm_num [signalLevel]

/-- The probability of a signal profile. -/
noncomputable def pairedMass (p : ℝ) (x : Fin 3 → Bool) : ℝ :=
  if x 0 = x 2 then 1 / 2 * (if x 1 then 1 - p else p) else 0

/-- **Problem 8.3 (a)** (Krishna, p. 126): the signals are affiliated. -/
theorem problem_8_3_affiliated {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : Affiliated (pairedMass p) := by
  have h2 : 0 ≤ 1 - p := sub_nonneg.2 h1
  have h3 := mul_nonneg h0 h2
  intro x y
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = ![a, b, c] :=
    ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
  obtain ⟨a', b', c', rfl⟩ : ∃ a b c, y = ![a, b, c] :=
    ⟨y 0, y 1, y 2, by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp [pairedMass] <;> nlinarith

/-- The law that is `A` with probability `q` and `B` with probability `1 - q`. -/
noncomputable def coinLaw {α : Type*} [MeasurableSpace α] (q : ℝ) (A B : Measure α) : Measure α :=
  ENNReal.ofReal q • A + ENNReal.ofReal (1 - q) • B

theorem ofReal_add_compl {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ENNReal.ofReal q + ENNReal.ofReal (1 - q) = 1 := by
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1), add_sub_cancel, ENNReal.ofReal_one]

theorem isProbabilityMeasure_coinLaw {α : Type*} [MeasurableSpace α] {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) (A B : Measure α) [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
    IsProbabilityMeasure (coinLaw q A B) := ⟨by
  simp only [coinLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ofReal_add_compl h0 h1⟩

theorem integral_coinLaw {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (a b : α) (g : α → ℝ) :
    ∫ x, g x ∂(coinLaw q (Measure.dirac a) (Measure.dirac b)) = q * g a + (1 - q) * g b := by
  rw [coinLaw, integral_add_measure
    ((Integrable.of_finite (μ := Measure.dirac a)).smul_measure ENNReal.ofReal_ne_top)
    ((Integrable.of_finite (μ := Measure.dirac b)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1), smul_eq_mul, smul_eq_mul]

/-- The joint law of the signals. -/
noncomputable def pairedPrior (p : ℝ) : Measure (Fin 3 → Bool) :=
  coinLaw (1 / 2)
    (coinLaw p (Measure.dirac (pairedProfile false false))
      (Measure.dirac (pairedProfile false true)))
    (coinLaw p (Measure.dirac (pairedProfile true false))
      (Measure.dirac (pairedProfile true true)))

/-- The conditional law of the signals given a bidder's own signal: bidders 1 and 3 know each
other's signal and nothing about bidder 2's; bidder 2 knows nothing about the others'. -/
noncomputable def pairedPosterior (p : ℝ) (i : Fin 3) (s : Bool) : Measure (Fin 3 → Bool) :=
  if i = 1 then coinLaw (1 / 2) (Measure.dirac (pairedProfile false s))
    (Measure.dirac (pairedProfile true s))
  else coinLaw p (Measure.dirac (pairedProfile s false)) (Measure.dirac (pairedProfile s true))

/-- The prior has the stated probabilities. -/
theorem pairedPrior_singleton {p : ℝ} (h1 : p ≤ 1) (x : Fin 3 → Bool) :
    pairedPrior p {x} = ENNReal.ofReal (pairedMass p x) := by
  have h2 : 0 ≤ 1 - p := sub_nonneg.2 h1
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = ![a, b, c] :=
    ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
  simp only [pairedPrior, coinLaw, e, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), pairedProfile, Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, pairedMass]
  cases a <;> cases b <;> cases c <;>
    simp [ENNReal.ofReal_mul]

/-- The information structure of Problem 8.3. -/
noncomputable def pairedSignals (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    SignalStructure fun _ : Fin 3 => Bool where
  prior := pairedPrior p
  prior_prob := by
    have := isProbabilityMeasure_coinLaw h0 h1 (Measure.dirac (pairedProfile false false))
      (Measure.dirac (pairedProfile false true))
    have := isProbabilityMeasure_coinLaw h0 h1 (Measure.dirac (pairedProfile true false))
      (Measure.dirac (pairedProfile true true))
    exact isProbabilityMeasure_coinLaw (by norm_num) (by norm_num) _ _
  post i := ⟨pairedPosterior p i, measurable_of_finite _⟩
  post_spec i := {
    markov := ⟨fun s => by
      change IsProbabilityMeasure (pairedPosterior p i s)
      unfold pairedPosterior
      split_ifs
      · exact isProbabilityMeasure_coinLaw (by norm_num) (by norm_num) _ _
      · exact isProbabilityMeasure_coinLaw h0 h1 _ _⟩
    own := fun s => by
      change ∀ᵐ x ∂(pairedPosterior p i s), x i = s
      have hd : ∀ y : Fin 3 → Bool, y i = s → ∀ᵐ x ∂(Measure.dirac y), x i = s := fun y hy => by
        rw [ae_dirac_eq]; exact hy
      have hc : ∀ (q : ℝ) (y z : Fin 3 → Bool), y i = s → z i = s →
          ∀ᵐ x ∂(coinLaw q (Measure.dirac y) (Measure.dirac z)), x i = s := fun q y z hy hz =>
        ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (hd y hy) _,
          Measure.ae_smul_measure (hd z hz) _⟩
      unfold pairedPosterior
      split_ifs with hi
      · subst hi; exact hc _ _ _ rfl rfl
      · refine hc _ _ _ ?_ ?_ <;> (fin_cases i <;> first | rfl | exact absurd rfl hi)
    average := by
      ext s hs
      have hp := ofReal_add_compl h0 h1
      have hh := ofReal_add_compl (q := 1 / 2) (by norm_num) (by norm_num)
      have hm : ∀ f : Bool → ENNReal, Measurable f := fun f => measurable_of_finite f
      have hm' : ∀ f : (Fin 3 → Bool) → ENNReal, Measurable f := fun f => measurable_of_finite f
      rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
        lintegral_map (hm _) (measurable_pi_apply i)]
      change ∫⁻ x, pairedPosterior p i (x i) s ∂(pairedPrior p) = _
      simp only [pairedPrior, coinLaw, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac, smul_eq_mul, Measure.add_apply, Measure.smul_apply]
      by_cases hi : i = 1
      · subst hi
        simp only [pairedPosterior, ↓reduceIte, coinLaw, Measure.add_apply, Measure.smul_apply,
          smul_eq_mul]
        change ENNReal.ofReal (1 / 2) * (ENNReal.ofReal p * (ENNReal.ofReal (1 / 2) *
            Measure.dirac (pairedProfile false false) s + ENNReal.ofReal (1 - 1 / 2) *
              Measure.dirac (pairedProfile true false) s) + ENNReal.ofReal (1 - p) *
            (ENNReal.ofReal (1 / 2) * Measure.dirac (pairedProfile false true) s +
              ENNReal.ofReal (1 - 1 / 2) * Measure.dirac (pairedProfile true true) s)) +
          ENNReal.ofReal (1 - 1 / 2) * (ENNReal.ofReal p * (ENNReal.ofReal (1 / 2) *
            Measure.dirac (pairedProfile false false) s + ENNReal.ofReal (1 - 1 / 2) *
              Measure.dirac (pairedProfile true false) s) + ENNReal.ofReal (1 - p) *
            (ENNReal.ofReal (1 / 2) * Measure.dirac (pairedProfile false true) s +
              ENNReal.ofReal (1 - 1 / 2) * Measure.dirac (pairedProfile true true) s)) = _
        rw [← add_mul, hh]
        ring
      · have e : ∀ a b, pairedPosterior p i (pairedProfile a b i) s =
            ENNReal.ofReal p * Measure.dirac (pairedProfile a false) s +
              ENNReal.ofReal (1 - p) * Measure.dirac (pairedProfile a true) s := fun a b => by
          have : pairedProfile a b i = a := by
            fin_cases i <;> first | rfl | exact absurd rfl hi
          rw [this, pairedPosterior, ite_eq_right hi]
          rfl
        simp only [e, ← add_mul, hp, one_mul] }

/-! ### The auction -/

/-- The values `V₁ = X₁ + X₂`, `V₂ = X₂`, `V₃ = X₃`. -/
noncomputable def pairedValue (i : Fin 3) (x : Fin 3 → Bool) : ℝ :=
  signalLevel i (x i) + if i = 0 then signalLevel 1 (x 1) else 0

theorem signalLevel_zero (s : Bool) : signalLevel 0 s = 1 ∨ signalLevel 0 s = 2 := by
  cases s <;> norm_num [signalLevel]

theorem pairedValue_zero (x : Fin 3 → Bool) : (x 1 = false → pairedValue 0 x = signalLevel 0 (x 0))
    ∧ (x 1 = true → pairedValue 0 x = signalLevel 0 (x 0) + 4) := by
  constructor <;> intro h
  · simp only [pairedValue, ↓reduceIte, h]; norm_num [signalLevel]
  · simp only [pairedValue, ↓reduceIte, h]; norm_num [signalLevel]

/-- The second-price auction of Problem 8.3. -/
noncomputable def pairedAuction (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IncompleteGame (fun _ : Fin 3 => ℝ) (fun _ : Fin 3 => Bool) where
  signals := pairedSignals p h0 h1
  payoff i b x := (secondPrice (Fin 3) 0).payoff b i (pairedValue i x)

/-- The payoff from the bid `b` when the others bid `a`. -/
noncomputable def bidPayoff (a : Fin 3 → ℝ) (i : Fin 3) (b v : ℝ) : ℝ :=
  (secondPrice (Fin 3) 0).payoff (Function.update a i b) i v

theorem bidPayoff_win {a : Fin 3 → ℝ} {i : Fin 3} {b : ℝ} (v : ℝ)
    (h : max 0 (highestRival a i) < b) : bidPayoff a i b v = v - max 0 (highestRival a i) := by
  rw [bidPayoff, secondPrice_payoff, highestRival_update, winProb_of_forall_lt, one_mul]
  · rw [Function.update_self]; exact ((le_max_left _ _).trans_lt h).le
  · intro j hj
    rw [Function.update_self, Function.update_of_ne hj]
    exact (le_highestRival a hj).trans_lt ((le_max_right _ _).trans_lt h)

theorem bidPayoff_lose {a : Fin 3 → ℝ} {i : Fin 3} {b : ℝ} (v : ℝ)
    (h : b < max 0 (highestRival a i)) : bidPayoff a i b v = 0 := by
  rw [bidPayoff, secondPrice_payoff]
  rcases lt_max_iff.1 h with h | h
  · rw [winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
  · obtain ⟨j, hj, hjb⟩ := exists_highestRival_eq a i
    rw [winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj, ← hjb]; exact h), zero_mul]

/-- In general the payoff is a fraction of the gain from winning; the fraction is positive for a
highest bid and at most `1/2` in a tie. -/
theorem bidPayoff_eq (a : Fin 3 → ℝ) (i : Fin 3) (b : ℝ) : ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧
    (max 0 (highestRival a i) ≤ b → 0 < w) ∧ (b ≤ highestRival a i → w ≤ 1 / 2) ∧
      ∀ v, bidPayoff a i b v = w * (v - max 0 (highestRival a i)) := by
  refine ⟨winProb 0 (Function.update a i b) i, winProb_nonneg _ _ _, winProb_le_one _ _ _,
    fun h => ?_, fun h => ?_, fun v => ?_⟩
  · refine winProb_pos_iff.2 (mem_winners.2 ⟨?_, fun j => ?_⟩)
    · rw [Function.update_self]; exact (le_max_left _ _).trans h
    · by_cases hj : j = i
      · rw [hj]
      · rw [Function.update_self, Function.update_of_ne hj]
        exact (le_highestRival a hj).trans ((le_max_right _ _).trans h)
  · by_cases hi : i ∈ winners 0 (Function.update a i b)
    · obtain ⟨j, hj, hjb⟩ := exists_highestRival_eq a i
      have h1 := mem_winners.1 hi
      rw [Function.update_self] at h1
      have h2 : j ∈ winners 0 (Function.update a i b) := by
        refine mem_winners.2 ⟨?_, fun l => ?_⟩ <;> rw [Function.update_of_ne hj, ← hjb]
        · exact h1.1.trans h
        · exact (h1.2 l).trans h
      have h3 : 2 ≤ (winners 0 (Function.update a i b)).card :=
        Finset.one_lt_card.2 ⟨i, hi, j, h2, hj.symm⟩
      rw [winProb_of_mem hi, one_div]
      exact inv_anti₀ two_pos (by exact_mod_cast h3)
    · rw [winProb_of_notMem hi]; norm_num
  · rw [bidPayoff, secondPrice_payoff, highestRival_update]

theorem highestRival_zero (a : Fin 3 → ℝ) : highestRival a 0 = max (a 1) (a 2) := by
  refine le_antisymm ((highestRival_le_iff _ _ _).2 fun l hl => ?_)
    (max_le (le_highestRival a (by decide)) (le_highestRival a (by decide)))
  obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem highestRival_const (m : ℝ) (i : Fin 3) : highestRival (fun _ : Fin 3 => m) i = m :=
  (exists_highestRival_eq (fun _ : Fin 3 => m) i).elim fun _ h => h.2

/-! ### Undominated strategies -/

/-- Bids of bidders 2 and 3 in undominated strategies: their value, except that a bidder with the
value zero may stay out. -/
theorem problem_8_3_undominated {p : ℝ} {h0 : 0 ≤ p} {h1 : p ≤ 1} {i : Fin 3} (hi : i ≠ 0)
    {β : Bool → ℝ} (h : (pairedAuction p h0 h1).IsUndominated i β) (s : Bool) :
    β s = signalLevel i s ∨ (signalLevel i s = 0 ∧ β s < 0) := by
  classical
  have hv : ∀ x, pairedValue i x = signalLevel i (x i) := fun x => by simp [pairedValue, hi]
  have hv0 : 0 ≤ signalLevel i s := by
    unfold signalLevel; split_ifs <;> norm_num
  by_contra hc
  push Not at hc
  refine h ⟨Function.update β s (signalLevel i s), fun x a => ?_, ?_⟩
  · change (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x) ≤
      (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x)
    by_cases hx : x i = s
    · rw [hx, Function.update_self, hv, hx]
      exact secondPrice_payoff_le_self 0 a i _ _
    · rw [Function.update_of_ne hx]
  · rcases lt_or_ge (β s) 0 with hb | hb
    · have hpos : 0 < signalLevel i s :=
        lt_of_le_of_ne hv0 fun he => absurd (hc.2 he.symm) (not_le.2 hb)
      refine ⟨fun _ => s, fun _ => signalLevel i s / 2, ?_⟩
      change bidPayoff _ i _ (pairedValue i _) < bidPayoff _ i _ (pairedValue i _)
      rw [Function.update_self, hv, bidPayoff_lose _ (hb.trans_le (le_max_left _ _)),
        bidPayoff_win _ (by rw [highestRival_const, max_eq_right (by linarith)]; linarith),
        highestRival_const, max_eq_right (by linarith)]
      linarith
    · refine ⟨fun _ => s, fun _ => (β s + signalLevel i s) / 2, ?_⟩
      change (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i _) <
        (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i _)
      rw [Function.update_self, hv]
      exact secondPrice_payoff_lt_self hv0 hb hc.1 i

/-- Bidding one's value is undominated for bidders 2 and 3. -/
theorem undominated_value {p : ℝ} {h0 : 0 ≤ p} {h1 : p ≤ 1} {i : Fin 3} (hi : i ≠ 0) :
    (pairedAuction p h0 h1).IsUndominated i (signalLevel i) := by
  rintro ⟨α, -, x, a, hlt⟩
  refine absurd hlt (not_lt.2 ?_)
  change (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x) ≤
    (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x)
  have hv : pairedValue i x = signalLevel i (x i) := by simp [pairedValue, hi]
  rw [hv]
  exact secondPrice_payoff_le_self 0 a i _ _

/-- A strategy of bidder 1 is undominated if every bid is between the lowest and the highest value
that is possible given the signal, `X₁` and `X₁ + 4`. -/
theorem undominated_bidder_one {p : ℝ} {h0 : 0 ≤ p} {h1 : p ≤ 1} {β : Bool → ℝ}
    (h : ∀ s, signalLevel 0 s ≤ β s ∧ β s ≤ signalLevel 0 s + 4) :
    (pairedAuction p h0 h1).IsUndominated 0 β := by
  rintro ⟨α, hall, x, a, hlt⟩
  have hne : α (x 0) ≠ β (x 0) := fun he => by rw [he] at hlt; exact lt_irrefl _ hlt
  have hs : 1 ≤ signalLevel 0 (x 0) := by
    rcases signalLevel_zero (x 0) with h | h <;> rw [h]; norm_num
  have h2 := h (x 0)
  have hv := (pairedValue_zero ![x 0, false, x 0]).1 rfl
  have hv' := (pairedValue_zero ![x 0, true, x 0]).2 rfl
  change _ = signalLevel 0 (x 0) at hv
  change _ = signalLevel 0 (x 0) + 4 at hv'
  have hle : ∀ t m, bidPayoff (fun _ => m) 0 (β (x 0)) (pairedValue 0 ![x 0, t, x 0]) ≤
      bidPayoff (fun _ => m) 0 (α (x 0)) (pairedValue 0 ![x 0, t, x 0]) := fun t m =>
    hall ![x 0, t, x 0] fun _ => m
  rcases lt_or_gt_of_ne hne with hc | hc
  · obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hc (by linarith : 0 < β (x 0)))
    have hm : max 0 (highestRival (fun _ : Fin 3 => m) 0) = m := by
      rw [highestRival_const, max_eq_right ((le_max_right _ _).trans hm1.le)]
    have h3 := hle true m
    rw [bidPayoff_win _ (by rwa [hm]), bidPayoff_lose _ (by
      rw [hm]; exact (le_max_left _ _).trans_lt hm1), hm, hv'] at h3
    linarith
  · obtain ⟨m, hm1, hm2⟩ := exists_between hc
    have hm : max 0 (highestRival (fun _ : Fin 3 => m) 0) = m := by
      rw [highestRival_const, max_eq_right (by linarith)]
    have h3 := hle false m
    rw [bidPayoff_lose _ (by rwa [hm]), bidPayoff_win _ (by rwa [hm]), hm, hv] at h3
    linarith

/-! ### Bidder 1's problem -/

/-- Bidder 1's expected payoff: his signal reveals `X₃`, and `X₂` is low with probability `p`. -/
theorem pairedAuction_interim {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (β : Fin 3 → Bool → ℝ) (s : Bool)
    (b : ℝ) : (pairedAuction p h0 h1).interim β 0 s b =
      p * bidPayoff (playAt β (pairedProfile s false)) 0 b (signalLevel 0 s) +
        (1 - p) * bidPayoff (playAt β (pairedProfile s true)) 0 b (signalLevel 0 s + 4) := by
  have e : (pairedAuction p h0 h1).interim β 0 s b =
      ∫ x, (pairedAuction p h0 h1).devPayoff β 0 b x ∂(coinLaw p
        (Measure.dirac (pairedProfile s false)) (Measure.dirac (pairedProfile s true))) := rfl
  rw [e, integral_coinLaw h0 h1]
  have e1 : signalLevel 0 s = pairedValue 0 (pairedProfile s false) :=
    ((pairedValue_zero (pairedProfile s false)).1 rfl).symm
  have e2 : signalLevel 0 s + 4 = pairedValue 0 (pairedProfile s true) :=
    ((pairedValue_zero (pairedProfile s true)).2 rfl).symm
  rw [e2, e1]
  rfl

/-- The highest competing bids against bidder 1 when bidders 2 and 3 use undominated strategies. -/
theorem competing_bids {β : Fin 3 → Bool → ℝ} (h : ∀ i, i ≠ 0 → ∀ s,
    β i s = signalLevel i s ∨ (signalLevel i s = 0 ∧ β i s < 0)) :
    max 0 (highestRival (playAt β (pairedProfile false false)) 0) = 0 ∧
      highestRival (playAt β (pairedProfile false true)) 0 = 4 ∧
      highestRival (playAt β (pairedProfile true false)) 0 = 3 ∧
      highestRival (playAt β (pairedProfile true true)) 0 = 4 := by
  have a1 : β 1 false ≤ 0 := by
    rcases h 1 (by decide) false with h | h
    · rw [h]; norm_num [signalLevel]
    · exact h.2.le
  have a2 : β 2 false ≤ 0 := by
    rcases h 2 (by decide) false with h | h
    · rw [h]; norm_num [signalLevel]
    · exact h.2.le
  have a3 : β 1 true = 4 := by
    rcases h 1 (by decide) true with h | h
    · rw [h]; norm_num [signalLevel]
    · exact absurd h.1 (by norm_num [signalLevel])
  have a4 : β 2 true = 3 := by
    rcases h 2 (by decide) true with h | h
    · rw [h]; norm_num [signalLevel]
    · exact absurd h.1 (by norm_num [signalLevel])
  simp only [highestRival_zero]
  change max 0 (max (β 1 false) (β 2 false)) = 0 ∧ max (β 1 true) (β 2 false) = 4 ∧
    max (β 1 false) (β 2 true) = 3 ∧ max (β 1 true) (β 2 true) = 4
  rw [a3, a4]
  exact ⟨max_eq_left (max_le a1 a2), max_eq_left (by linarith), max_eq_right (by linarith),
    max_eq_left (by norm_num)⟩

/-- **Bidder 1's bids**: in an equilibrium with undominated strategies of bidders 2 and 3 and
`2/3 < p < 1`, bidder 1 bids more than `4` with the low signal and less than `3` with the high
signal. -/
theorem problem_8_3_bids {p : ℝ} (hp : 2 / 3 < p) (hp1 : p < 1) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {β : Fin 3 → Bool → ℝ} (hβ : (pairedAuction p h0 h1).IsBNE β)
    (hu : ∀ i, i ≠ 0 → (pairedAuction p h0 h1).IsUndominated i (β i)) :
    4 < β 0 false ∧ β 0 true < 3 := by
  obtain ⟨m1, m2, m3, m4⟩ := competing_bids fun i hi s => problem_8_3_undominated hi (hu i hi) s
  have hq : 0 < 1 - p := by linarith
  constructor
  · by_contra hc
    push Not at hc
    have h2 := hβ 0 false 5
    rw [pairedAuction_interim, pairedAuction_interim, bidPayoff_win _ (by rw [m1]; norm_num),
      bidPayoff_win _ (by rw [m2]; norm_num), m1, m2] at h2
    obtain ⟨w, w0, w1, -, -, hw⟩ :=
      bidPayoff_eq (playAt β (pairedProfile false false)) 0 (β 0 false)
    obtain ⟨w', w0', -, -, w2', hw'⟩ :=
      bidPayoff_eq (playAt β (pairedProfile false true)) 0 (β 0 false)
    have w3 := w2' (by rw [m2]; exact hc)
    rw [hw, hw', m1, m2] at h2
    norm_num [signalLevel] at h2
    nlinarith
  · by_contra hc
    push Not at hc
    have h2 := hβ 0 true (-1)
    rw [pairedAuction_interim, pairedAuction_interim, bidPayoff_lose _ (by rw [m3]; norm_num),
      bidPayoff_lose _ (by rw [m4]; norm_num)] at h2
    obtain ⟨w, w0, w1, wp, -, hw⟩ :=
      bidPayoff_eq (playAt β (pairedProfile true false)) 0 (β 0 true)
    have hwp := wp (by rw [m3]; exact max_le (by linarith) hc)
    rcases hc.lt_or_eq with h3 | h3
    · obtain ⟨w', w0', w1', -, -, hw'⟩ :=
        bidPayoff_eq (playAt β (pairedProfile true true)) 0 (β 0 true)
      rw [bidPayoff_win _ (by rw [m3]; exact max_lt (by linarith) h3), hw', m3, m4] at h2
      norm_num [signalLevel] at h2
      nlinarith
    · rw [hw, bidPayoff_lose _ (by rw [m4, ← h3]; norm_num), m3] at h2
      norm_num [signalLevel] at h2
      nlinarith

/-- **Problem 8.3 (b)** (Krishna, p. 126): for `2/3 < p < 1` there is no equilibrium in pure
strategies such that the strategies are increasing and undominated. This holds even if "increasing"
only means nondecreasing. -/
theorem problem_8_3 {p : ℝ} (hp : 2 / 3 < p) (hp1 : p < 1) :
    ¬ ∃ β : Fin 3 → Bool → ℝ, (∀ i, Monotone (β i)) ∧
      (pairedAuction p (by linarith) hp1.le).IsUndominatedEq β := by
  rintro ⟨β, hm, hβ, hu⟩
  have h := problem_8_3_bids hp hp1 _ _ hβ fun i _ => hu i
  have h2 := hm 0 (Bool.false_le true)
  linarith [h.1, h.2]

/-! ### Equilibria -/

/-- Bidders 2 and 3 bid their values; bidder 1 bids `l` with the low and `h` with the high
signal. -/
noncomputable def pairedBids (l h : ℝ) (i : Fin 3) (s : Bool) : ℝ :=
  if i = 0 then if s then h else l else signalLevel i s

theorem pairedBids_isBNE {p l h : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : 4 < l)
    (hh : (h < 3 ∧ 2 / 3 ≤ p) ∨ (4 < h ∧ p ≤ 2 / 3)) :
    (pairedAuction p h0 h1).IsBNE (pairedBids l h) := by
  intro i s b
  by_cases hi : i = 0
  · subst hi
    obtain ⟨m1, m2, m3, m4⟩ := competing_bids (β := pairedBids l h) fun i hi s =>
      Or.inl (by simp only [pairedBids, hi, ↓reduceIte])
    have hq : 0 ≤ 1 - p := by linarith
    rw [pairedAuction_interim, pairedAuction_interim]
    cases s
    · have e : pairedBids l h 0 false = l := by simp [pairedBids]
      rw [e, bidPayoff_win (b := l) _ (by rw [m1]; linarith),
        bidPayoff_win (b := l) _ (by rw [m2]; exact max_lt (by linarith) hl)]
      obtain ⟨w, w0, w1, -, -, hw⟩ := bidPayoff_eq (playAt (pairedBids l h)
        (pairedProfile false false)) 0 b
      obtain ⟨w', w0', w1', -, -, hw'⟩ := bidPayoff_eq (playAt (pairedBids l h)
        (pairedProfile false true)) 0 b
      rw [hw, hw', m1, m2]
      norm_num [signalLevel]
      nlinarith
    · have e : pairedBids l h 0 true = h := by simp [pairedBids]
      rw [e]
      -- the payoff of an arbitrary bid is at most `max 0 (2 - 3 p)`
      have hbd : p * bidPayoff (playAt (pairedBids l h) (pairedProfile true false)) 0 b
          (signalLevel 0 true) + (1 - p) * bidPayoff (playAt (pairedBids l h)
            (pairedProfile true true)) 0 b (signalLevel 0 true + 4) ≤ max 0 (2 - 3 * p) := by
        rcases lt_or_ge 3 b with hb | hb
        · obtain ⟨w', w0', w1', -, -, hw'⟩ := bidPayoff_eq (playAt (pairedBids l h)
            (pairedProfile true true)) 0 b
          rw [bidPayoff_win _ (by rw [m3]; exact max_lt (by linarith) hb), hw', m3, m4]
          refine le_trans ?_ (le_max_right _ _)
          norm_num [signalLevel]
          nlinarith
        · obtain ⟨w, w0, w1, -, -, hw⟩ := bidPayoff_eq (playAt (pairedBids l h)
            (pairedProfile true false)) 0 b
          rw [hw, bidPayoff_lose _ (by rw [m4]; exact lt_max_of_lt_right (by linarith)), m3]
          refine le_trans ?_ (le_max_left _ _)
          norm_num [signalLevel]
          nlinarith
      refine hbd.trans ?_
      rcases hh with ⟨hh, hp⟩ | ⟨hh, hp⟩
      · rw [bidPayoff_lose _ (by rw [m3]; exact lt_max_of_lt_right hh),
          bidPayoff_lose _ (by rw [m4]; exact lt_max_of_lt_right (by linarith))]
        rw [max_eq_left (by linarith)]
        simp
      · rw [bidPayoff_win _ (by rw [m3]; exact max_lt (by linarith) (by linarith)),
          bidPayoff_win _ (by rw [m4]; exact max_lt (by linarith) hh), m3, m4,
          max_eq_right (by linarith)]
        norm_num [signalLevel]
        linarith
  · refine integral_mono_ae ?_ ?_ ?_
    · have := ((pairedAuction p h0 h1).post_spec i).markov
      exact Integrable.of_finite
    · have := ((pairedAuction p h0 h1).post_spec i).markov
      exact Integrable.of_finite
    · filter_upwards [((pairedAuction p h0 h1).post_spec i).own s] with x hx
      have hv : pairedValue i x = pairedBids l h i s := by simp [pairedValue, pairedBids, hi, hx]
      change (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x) ≤
        (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x)
      rw [hv]
      exact secondPrice_payoff_le_self 0 _ i _ _

theorem pairedBids_undominated {p l h : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : 1 ≤ l ∧ l ≤ 5)
    (hh : 2 ≤ h ∧ h ≤ 6) (i : Fin 3) :
    (pairedAuction p h0 h1).IsUndominated i (pairedBids l h i) := by
  by_cases hi : i = 0
  · subst hi
    refine undominated_bidder_one fun s => ?_
    cases s <;> norm_num [signalLevel, pairedBids] <;> constructor <;> linarith [hl.1, hl.2, hh.1,
      hh.2]
  · have e : pairedBids l h i = signalLevel i := by
      funext s; simp only [pairedBids, hi, ↓reduceIte]
    rw [e]
    exact undominated_value hi

/-- **There are undominated equilibria for `2/3 ≤ p ≤ 1`, but they are not increasing**: bidders 2
and 3 bid their values and bidder 1 bids `9/2` with the low and `5/2` with the high signal. -/
theorem problem_8_3_equilibrium {p : ℝ} (hp : 2 / 3 ≤ p) (h1 : p ≤ 1) :
    (pairedAuction p (by linarith) h1).IsUndominatedEq (pairedBids (9 / 2) (5 / 2)) ∧
      pairedBids (9 / 2) (5 / 2) 0 true < pairedBids (9 / 2) (5 / 2) 0 false :=
  ⟨⟨pairedBids_isBNE _ h1 (by norm_num) (Or.inl ⟨by norm_num, hp⟩),
    pairedBids_undominated _ h1 (by norm_num) (by norm_num)⟩, by norm_num [pairedBids]⟩

/-- **The bound `2/3` is sharp**: for `p ≤ 2/3` there is an undominated equilibrium with strictly
increasing strategies. Bidder 1 bids `9/2` with the low and `5` with the high signal. -/
theorem problem_8_3_sharp {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 2 / 3) :
    (pairedAuction p h0 (by linarith)).IsUndominatedEq (pairedBids (9 / 2) 5) ∧
      ∀ i, StrictMono (pairedBids (9 / 2) 5 i) := by
  refine ⟨⟨pairedBids_isBNE h0 _ (by norm_num) (Or.inr ⟨by norm_num, hp⟩),
    pairedBids_undominated h0 _ (by norm_num) (by norm_num)⟩, fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    intro s t h
    obtain ⟨rfl, rfl⟩ : s = false ∧ t = true := by revert s t; decide
    norm_num [pairedBids]
  · have e : pairedBids (9 / 2) 5 i = signalLevel i := by
      funext s; simp only [pairedBids, hi, ↓reduceIte]
    rw [e]
    exact signalLevel_strictMono i

end Krishna.Asymmetries
