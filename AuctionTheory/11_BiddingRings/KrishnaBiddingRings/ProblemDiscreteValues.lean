/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.FirstPrice
import Mathlib.Probability.ConditionalProbability

/-!
# Problem 11.2: collusion in a first-price auction with discrete values

Krishna, *Auction Theory*, p. 168. In a first-price auction bidder 1 has the value `3/4` with
probability `3/4` and `1/2` with probability `1/4`; bidders 2 and 3 have the known values `1` and
`1/4`. All real bids are allowed, a negative bid cannot win, and ties are broken with equal
chances. A mixed strategy is a probability law on the bids. In the program bidders 1, 2, 3 are
`0, 1, 2 : Fin 3`.

* `problem_11_2_a`: an equilibrium without collusion. Bidder 2 bids `3/4` and wins for sure, bidder
  3 bids `1/4`, and bidder 1 bids `1/2` with the low value and mixes uniformly on `(9/16, 3/4)` with
  the high value. `problem_11_2_a_no_pure`: there is no equilibrium in pure strategies.
* `problem_11_2_b_i`: an equilibrium with the cartel `{1, 2}`. When both members know `X_1 = x`,
  bidder 2 bids `x` and wins, and bidder 1 mixes on `(2x - 1, x)`. The price falls from `3/4` to
  `x`: `problem_11_2_gain`.
* `problem_11_2_b_ii`: the cartel cannot ensure that only one member submits a bid, provided that
  bidder 3 does not bid more than his value. `problem_11_2_b_ii_dominated`: the proviso is needed.

The equilibria are not unique. The laws of bidder 1's losing bids only have to deter bidder 2 from
bidding less, by the condition `(1 - c) Prob[rivals bid ≤ c] ≤ 1 - p` in `strong_bidder_optimal`.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### Mixed strategies in a first-price auction -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected payoff of bidder `i` with value `v` from the bid `b` in the first-price auction,
when the bids of the others are independent draws from the laws `μ j`. -/
noncomputable def mixedPayoff (μ : ι → Measure ℝ) (i : ι) (v b : ℝ) : ℝ :=
  (firstPrice ι 0).interimPayoff μ (fun _ y => y) i v b

/-- The mixed strategy `σ` is optimal for bidder `i` with value `v` against the others' laws `μ j`:
almost every bid drawn from `σ` maximizes the expected payoff over all bids. -/
def IsOptimalMix (μ : ι → Measure ℝ) (i : ι) (v : ℝ) (σ : Measure ℝ) : Prop :=
  ∀ᵐ b ∂σ, ∀ c, mixedPayoff μ i v c ≤ mixedPayoff μ i v b

theorem mixedPayoff_eq (μ : ι → Measure ℝ) (i : ι) (v b : ℝ) :
    mixedPayoff μ i v b = winChance 0 μ (fun _ y => y) i b * (v - b) :=
  firstPrice_interimPayoff 0 μ _ i v b

theorem winChance_mem (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : ι) (b : ℝ) :
    0 ≤ winChance 0 μ (fun _ y => y) i b ∧ winChance 0 μ (fun _ y => y) i b ≤ 1 := by
  refine ⟨integral_nonneg fun _ => winProb_nonneg _ _ _, ?_⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => winProb_nonneg _ _ _)
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun _ => winProb_le_one _ _ _)).trans ?_
  simp

/-- A bid above all bids of the others wins for sure. -/
theorem mixedPayoff_win (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {i : ι} (v : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ j, j ≠ i → ∀ᵐ y ∂(μ j), y < b) : mixedPayoff μ i v b = v - b := by
  have h1 : ∀ᵐ y ∂(Measure.pi μ), ∀ j, j ≠ i → y j < b := ae_all_iff.2 fun j => by
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun y h' => absurd hj h'
    · exact (ae_pi_of_ae (h j hj)).mono fun y hy _ => hy
  have h2 : winChance 0 μ (fun _ y => y) i b = 1 := by
    refine (integral_congr_ae (h1.mono fun y hy => ?_)).trans (by simp : ∫ _y, (1 : ℝ)
      ∂(Measure.pi μ) = 1)
    refine winProb_of_forall_lt (by rw [Function.update_self]; exact hb) fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact hy j hj
  rw [mixedPayoff_eq, h2, one_mul]

/-- A negative bid, or a bid below that of another bidder, never wins. -/
theorem mixedPayoff_lose (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {i : ι} (v : ℝ)
    {b : ℝ} (h : b < 0 ∨ ∃ j, j ≠ i ∧ ∀ᵐ y ∂(μ j), b < y) : mixedPayoff μ i v b = 0 := by
  have h2 : winChance 0 μ (fun _ y => y) i b = 0 := by
    rcases h with h | ⟨j, hj, h⟩
    · exact winChance_of_lt_reserve μ _ i h
    · refine integral_eq_zero_of_ae ((ae_pi_of_ae h).mono fun y hy => ?_)
      exact winProb_of_lt (j := j) (by rwa [Function.update_self, Function.update_of_ne hj])
  rw [mixedPayoff_eq, h2, zero_mul]

/-- The chance of winning with the bid `b` is at most the probability that a given rival bids at
most `b`. -/
theorem winChance_le (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {i j : ι} (hj : j ≠ i)
    (b : ℝ) : winChance 0 μ (fun _ y => y) i b ≤ (μ j).real (Set.Iic b) := by
  have hm : MeasurableSet {y : ι → ℝ | y j ≤ b} := measurable_pi_apply j measurableSet_Iic
  have h1 : (Measure.pi μ).real {y : ι → ℝ | y j ≤ b} = (μ j).real (Set.Iic b) :=
    (measurePreserving_eval μ j).measureReal_preimage measurableSet_Iic.nullMeasurableSet
  rw [← h1, ← integral_indicator_one hm]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => winProb_nonneg _ _ _)
    ((integrable_const (1 : ℝ)).indicator hm) (Filter.Eventually.of_forall fun y => ?_)
  change winProb 0 _ i ≤ _
  by_cases hy : y j ≤ b
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | y j ≤ b} from hy)]
    exact winProb_le_one _ _ _
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | y j ≤ b} from hy)]
    exact (winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj]; exact not_le.1 hy)).le

/-- **The strong bidder.** Suppose that the others' bids are below `p ≥ 0`, that bidder `s` has a
value `v ≥ p`, and that some rival `j` bids high enough often enough, so that
`(v - c) Prob[B_j ≤ c] ≤ v - p` for `0 ≤ c < p`. Then the bid `p` is optimal for `s`. -/
theorem strong_bidder_optimal (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {s j : ι}
    (hj : j ≠ s) {p v : ℝ} (hp : 0 ≤ p) (hv : p ≤ v) (h : ∀ k, k ≠ s → ∀ᵐ y ∂(μ k), y < p)
    (hdet : ∀ c, 0 ≤ c → c < p → (v - c) * (μ j).real (Set.Iic c) ≤ v - p) :
    IsOptimalMix μ s v (Measure.dirac p) ∧ mixedPayoff μ s v p = v - p := by
  have h1 := mixedPayoff_win μ v hp h
  refine ⟨?_, h1⟩
  rw [IsOptimalMix, ae_dirac_eq]
  intro c
  rw [h1]
  rcases lt_or_ge c 0 with hc | hc
  · rw [mixedPayoff_lose μ v (Or.inl hc)]; linarith
  · obtain ⟨h2, h3⟩ := winChance_mem μ s c
    rw [mixedPayoff_eq]
    rcases lt_or_ge c p with hcp | hcp
    · have h4 := mul_le_mul_of_nonneg_right (winChance_le μ hj c) (by linarith : 0 ≤ v - c)
      linarith [hdet c hc hcp]
    · rcases le_total c v with h5 | h5
      · nlinarith
      · nlinarith [mul_nonneg h2 (by linarith : 0 ≤ c - v)]

/-- **The weak bidders.** If some rival bids `p` for sure, then for a bidder with a value `v ≤ p`
every strategy with bids below `p` is optimal, and yields nothing. -/
theorem weak_bidder_optimal (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {s i : ι}
    (hs : s ≠ i) {p v : ℝ} (hv : v ≤ p) (hμ : μ s = Measure.dirac p) {σ : Measure ℝ}
    (hσ : ∀ᵐ b ∂σ, b < p) : IsOptimalMix μ i v σ ∧ ∀ᵐ b ∂σ, mixedPayoff μ i v b = 0 := by
  have h0 : ∀ b, b < p → mixedPayoff μ i v b = 0 := fun b hb =>
    mixedPayoff_lose μ v (Or.inr ⟨s, hs, by rw [hμ, ae_dirac_eq]; exact hb⟩)
  refine ⟨hσ.mono fun b hb c => ?_, hσ.mono h0⟩
  rw [h0 b hb]
  rcases lt_or_ge c p with hc | hc
  · exact (h0 c hc).le
  · rw [mixedPayoff_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (winChance_mem μ i c).1 (by linarith)

omit [DecidableEq ι] in
/-- If bidder `s` bids `p ≥ 0` and the others bid less, `s` gets the object and the seller receives
`p`. -/
theorem outcome_of_top {b : ι → ℝ} {s : ι} {p : ℝ} (hp : 0 ≤ p) (hs : b s = p)
    (h : ∀ k, k ≠ s → b k < p) : winProb 0 b s = 1 ∧ (firstPrice ι 0).revenueAt b = p := by
  have h1 : winProb 0 b s = 1 :=
    winProb_of_forall_lt (hs ▸ hp) fun k hk => hs ▸ h k hk
  refine ⟨h1, ?_⟩
  simp only [Format.revenueAt, firstPrice_payment]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun k _ hk => by
    rw [winProb_of_lt (j := s) (hs ▸ h k hk), zero_mul], h1, one_mul, hs]

omit [DecidableEq ι] in
theorem outcome_ae (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {s : ι} {p : ℝ}
    (hp : 0 ≤ p) (hμ : μ s = Measure.dirac p) (h : ∀ k, k ≠ s → ∀ᵐ y ∂(μ k), y < p) :
    ∀ᵐ b ∂(Measure.pi μ), winProb 0 b s = 1 ∧ (firstPrice ι 0).revenueAt b = p := by
  have h1 : ∀ᵐ y ∂(Measure.pi μ), ∀ k, k ≠ s → y k < p := ae_all_iff.2 fun k => by
    by_cases hk : k = s
    · exact Filter.Eventually.of_forall fun y h' => absurd hk h'
    · exact (ae_pi_of_ae (h k hk)).mono fun y hy _ => hy
  have h2 : ∀ᵐ y ∂(Measure.pi μ), y s = p :=
    ae_pi_of_ae (p := fun t => t = p) (by rw [hμ, ae_dirac_eq]; rfl)
  filter_upwards [h1, h2] with y hy hys using outcome_of_top hp hys hy

/-! ### Uniform bids -/

/-- The uniform law on the interval `(a, p)`. -/
noncomputable def uniformBids (a p : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ioo a p)

theorem uniformBids_prob {a p : ℝ} (h : a < p) : IsProbabilityMeasure (uniformBids a p) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne')
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem uniformBids_mem (a p : ℝ) : ∀ᵐ b ∂(uniformBids a p), b ∈ Set.Ioo a p :=
  ProbabilityTheory.ae_cond_mem measurableSet_Ioo

theorem uniformBids_Iic {a p : ℝ} (h : a < p) (c : ℝ) :
    (uniformBids a p).real (Set.Iic c) ≤ max (c - a) 0 / (p - a) := by
  have h1 : volume.real (Set.Ioo a p ∩ Set.Iic c) ≤ max (c - a) 0 := by
    have h2 : Set.Ioo a p ∩ Set.Iic c ⊆ Set.Ioc a c := fun y hy => ⟨hy.1.1, hy.2⟩
    have h3 := measureReal_mono (μ := volume) h2 (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rwa [Real.volume_real_Ioc] at h3
  rw [uniformBids, measureReal_def, ProbabilityTheory.cond_apply measurableSet_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (by linarith))

/-! ### Part (a) -/

/-- The law of bidder 1's bid as seen by the others: `σL` if the value is `1/2` (probability `1/4`)
and `σH` if it is `3/4` (probability `3/4`). -/
noncomputable def mixTypes (σL σH : Measure ℝ) : Measure ℝ :=
  (1 / 4 : ENNReal) • σL + (3 / 4 : ENNReal) • σH

theorem quarter_add : (1 / 4 : ENNReal) + 3 / 4 = 1 := by
  rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 3 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

theorem mixTypes_prob (σL σH : Measure ℝ) [IsProbabilityMeasure σL] [IsProbabilityMeasure σH] :
    IsProbabilityMeasure (mixTypes σL σH) :=
  ⟨by simp only [mixTypes, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one, quarter_add]⟩

theorem mixTypes_ae {σL σH : Measure ℝ} {P : ℝ → Prop} (h1 : ∀ᵐ b ∂σL, P b)
    (h2 : ∀ᵐ b ∂σH, P b) : ∀ᵐ b ∂(mixTypes σL σH), P b :=
  ae_add_measure_iff.2 ⟨Measure.ae_smul_measure h1 _, Measure.ae_smul_measure h2 _⟩

theorem mixTypes_real (σL σH : Measure ℝ) [IsProbabilityMeasure σL] [IsProbabilityMeasure σH]
    (s : Set ℝ) : (mixTypes σL σH).real s = 1 / 4 * σL.real s + 3 / 4 * σH.real s := by
  simp only [mixTypes, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num

/-- Equilibrium of the auction of Problem 11.2 when the three bidders act independently: bidder 1
with the value `1/2` draws his bid from `σL`, and with the value `3/4` from `σH`; bidders 2 and 3
draw theirs from `σ₂` and `σ₃`. -/
structure IsIndependentEq (σL σH σ₂ σ₃ : Measure ℝ) : Prop where
  low : IsOptimalMix ![mixTypes σL σH, σ₂, σ₃] 0 (1 / 2) σL
  high : IsOptimalMix ![mixTypes σL σH, σ₂, σ₃] 0 (3 / 4) σH
  two : IsOptimalMix ![mixTypes σL σH, σ₂, σ₃] 1 1 σ₂
  three : IsOptimalMix ![mixTypes σL σH, σ₂, σ₃] 2 (1 / 4) σ₃

theorem prob_three {μ₁ μ₂ μ₃ : Measure ℝ} (h1 : IsProbabilityMeasure μ₁)
    (h2 : IsProbabilityMeasure μ₂) (h3 : IsProbabilityMeasure μ₃) :
    ∀ j, IsProbabilityMeasure ((![μ₁, μ₂, μ₃] : Fin 3 → Measure ℝ) j) := fun j => by
  fin_cases j
  · exact h1
  · exact h2
  · exact h3

theorem ne_one_cases {P : Fin 3 → Prop} (h0 : P 0) (h2 : P 2) : ∀ k, k ≠ 1 → P k := fun k hk => by
  fin_cases k
  · exact h0
  · exact absurd rfl hk
  · exact h2

/-- **Problem 11.2 (a)** (Krishna, p. 168): an equilibrium when the bidders act independently.
Bidder 2 bids `3/4`, bidder 3 bids his value `1/4`, bidder 1 bids `1/2` if this is his value, and if
his value is `3/4` he draws his bid from the uniform law on `(9/16, 3/4)`. Bidder 2 wins for sure at
the price `3/4`; the expected payoffs of the bidders are `0`, `1/4` and `0`. -/
theorem problem_11_2_a :
    IsIndependentEq (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4))
        (Measure.dirac (3 / 4)) (Measure.dirac (1 / 4)) ∧
      mixedPayoff ![mixTypes (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4)),
        Measure.dirac (3 / 4), Measure.dirac (1 / 4)] 1 1 (3 / 4) = 1 / 4 ∧
      ∀ᵐ b ∂(Measure.pi ![mixTypes (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4)),
        Measure.dirac (3 / 4), Measure.dirac (1 / 4)]),
          winProb 0 b 1 = 1 ∧ (firstPrice (Fin 3) 0).revenueAt b = 3 / 4 := by
  have p1 : IsProbabilityMeasure (uniformBids (9 / 16) (3 / 4)) :=
    uniformBids_prob (by norm_num)
  have p2 := mixTypes_prob (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4))
  set μ : Fin 3 → Measure ℝ := ![mixTypes (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4)),
    Measure.dirac (3 / 4), Measure.dirac (1 / 4)] with hμ
  have hP : ∀ j, IsProbabilityMeasure (μ j) :=
    prob_three p2 Measure.dirac.isProbabilityMeasure Measure.dirac.isProbabilityMeasure
  have a1 : ∀ᵐ b ∂(Measure.dirac (1 / 2 : ℝ)), b < 3 / 4 := by
    rw [ae_dirac_eq]; change (1 / 2 : ℝ) < 3 / 4; norm_num
  have a2 : ∀ᵐ b ∂(uniformBids (9 / 16) (3 / 4)), b < 3 / 4 :=
    (uniformBids_mem _ _).mono fun b hb => hb.2
  have a3 : ∀ᵐ b ∂(Measure.dirac (1 / 4 : ℝ)), b < 3 / 4 := by
    rw [ae_dirac_eq]; change (1 / 4 : ℝ) < 3 / 4; norm_num
  have a4 : ∀ k, k ≠ 1 → ∀ᵐ y ∂(μ k), y < 3 / 4 := ne_one_cases (mixTypes_ae a1 a2) a3
  have hs : μ 1 = Measure.dirac (3 / 4) := rfl
  have hstrong := strong_bidder_optimal μ (s := 1) (j := 0) (by decide) (p := 3 / 4) (v := 1)
    (by norm_num) (by norm_num) a4 fun c hc0 hc => by
      change (1 - c) * (mixTypes _ _).real (Set.Iic c) ≤ _
      rw [mixTypes_real]
      have h1 := uniformBids_Iic (by norm_num : (9 / 16 : ℝ) < 3 / 4) c
      have h2 : (Measure.dirac (1 / 2 : ℝ)).real (Set.Iic c) = if 1 / 2 ≤ c then 1 else 0 := by
        rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
        simp only [Set.mem_Iic, Pi.one_apply]
        split_ifs <;> simp
      rw [h2]
      rcases le_total c (9 / 16) with h3 | h3
      · rw [max_eq_right (by linarith), zero_div] at h1
        have h4 : (uniformBids (9 / 16) (3 / 4)).real (Set.Iic c) = 0 :=
          le_antisymm h1 measureReal_nonneg
        rw [h4]
        split_ifs with h5
        · linarith
        · linarith
      · rw [max_eq_left (by linarith)] at h1
        simp only [(by linarith : 1 / 2 ≤ c), ↓reduceIte]
        have h4 : (1 - c) * (uniformBids (9 / 16) (3 / 4)).real (Set.Iic c) ≤
            (1 - c) * ((c - 9 / 16) / (3 / 4 - 9 / 16)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        norm_num at h4
        nlinarith [sq_nonneg (c - 3 / 4)]
  refine ⟨⟨?_, ?_, hstrong.1, ?_⟩, by rw [hstrong.2]; norm_num, outcome_ae μ (by norm_num) hs a4⟩
  · exact (weak_bidder_optimal μ (s := 1) (by decide) (by norm_num) hs a1).1
  · exact (weak_bidder_optimal μ (s := 1) (by decide) le_rfl hs a2).1
  · exact (weak_bidder_optimal μ (s := 1) (by decide) (by norm_num) hs a3).1

/-- Bidder `i`'s chance of winning with the bid `c` against the bids `p` and `q` of the other two.
-/
noncomputable def winAgainst (c p q : ℝ) : ℝ := winProb 0 ![c, p, q] 0

theorem winAgainst_spec (c p q : ℝ) : 0 ≤ winAgainst c p q ∧ winAgainst c p q ≤ 1 ∧
    (c < 0 → winAgainst c p q = 0) ∧ (c < p → winAgainst c p q = 0) ∧
    (c < q → winAgainst c p q = 0) ∧ (0 ≤ c → p < c → q < c → winAgainst c p q = 1) ∧
    (0 ≤ c → p ≤ c → q ≤ c → 0 < winAgainst c p q) ∧
    (c = p ∨ c = q → winAgainst c p q ≤ 1 / 2) := by
  refine ⟨winProb_nonneg _ _ _, winProb_le_one _ _ _, fun h => winProb_of_lt_reserve h,
    fun h => winProb_of_lt (j := 1) h, fun h => winProb_of_lt (j := 2) h, fun h0 h1 h2 => ?_,
    fun h0 h1 h2 => ?_, fun h => ?_⟩
  · refine winProb_of_forall_lt h0 fun j hj => ?_
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2
  · refine winProb_pos_iff.2 (mem_winners.2 ⟨h0, fun j => ?_⟩)
    fin_cases j
    · exact le_rfl
    · exact h1
    · exact h2
  · by_cases hw : (0 : Fin 3) ∈ winners 0 ![c, p, q]
    · rw [winAgainst, winProb_of_mem hw, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have hw' := mem_winners.1 hw
      have h2 : 1 < (winners 0 ![c, p, q]).card := by
        rcases h with h | h
        · refine Finset.one_lt_card.2 ⟨0, hw, 1, mem_winners.2 ⟨?_, fun j => ?_⟩, by decide⟩
          · exact hw'.1.trans h.le
          · exact (hw'.2 j).trans h.le
        · refine Finset.one_lt_card.2 ⟨0, hw, 2, mem_winners.2 ⟨?_, fun j => ?_⟩, by decide⟩
          · exact hw'.1.trans h.le
          · exact (hw'.2 j).trans h.le
      exact_mod_cast h2
    · rw [winAgainst, winProb_of_notMem hw]; norm_num

/-- The arithmetic behind `problem_11_2_a_no_pure`: no bids `l`, `h` of bidder 1 (at the values
`1/2` and `3/4`), `b` of bidder 2 and `d` of bidder 3 are optimal against each other. -/
theorem no_pure_bids (l h b d : ℝ)
    (hl : ∀ c, winAgainst c b d * (1 / 2 - c) ≤ winAgainst l b d * (1 / 2 - l))
    (hh : ∀ c, winAgainst c b d * (3 / 4 - c) ≤ winAgainst h b d * (3 / 4 - h))
    (hb : ∀ c, (1 / 4 * winAgainst c l d + 3 / 4 * winAgainst c h d) * (1 - c) ≤
      (1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d) * (1 - b))
    (hd : ∀ c, (1 / 4 * winAgainst c l b + 3 / 4 * winAgainst c h b) * (1 / 4 - c) ≤
      (1 / 4 * winAgainst d l b + 3 / 4 * winAgainst d h b) * (1 / 4 - d)) : False := by
  -- payoffs are not negative
  have l0 := hl (-1)
  have h0 := hh (-1)
  have b0 := hb (-1)
  have d0 := hd (-1)
  have neg : ∀ p q, winAgainst (-1) p q = 0 := fun p q =>
    (winAgainst_spec (-1) p q).2.2.1 (by norm_num)
  simp only [neg, zero_mul, mul_zero, add_zero] at l0 h0 b0 d0
  -- if bidder 2 beats all others he bids less than `1`
  have top : l < b → h < b → d < b → 1 ≤ b → False := fun e1 e2 e3 e4 => by
    have s1 := (winAgainst_spec b l d).2.2.2.2.2.1 (by linarith) e1 e3
    have s2 := (winAgainst_spec b h d).2.2.2.2.2.1 (by linarith) e2 e3
    rw [s1, s2] at b0
    have hb1 : b = 1 := by linarith
    obtain ⟨m, m1, m2, m3, m4, m5⟩ : ∃ m, l < m ∧ h < m ∧ d < m ∧ 0 ≤ m ∧ m < 1 := by
      have k1 : max (max l h) (max d 0) < 1 :=
        max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) one_pos)
      obtain ⟨m, k2, k3⟩ := exists_between k1
      simp only [max_lt_iff] at k2
      exact ⟨m, k2.1.1, k2.1.2, k2.2.1, k2.2.2.le, k3⟩
    have k := hb m
    rw [(winAgainst_spec m l d).2.2.2.2.2.1 m4 m1 m3,
      (winAgainst_spec m h d).2.2.2.2.2.1 m4 m2 m3, s1, s2, hb1] at k
    linarith
  -- bidder 3 does not have the highest bid if it is above `1/4`
  have d1 : 1 / 4 < d → l ≤ d → h ≤ d → b ≤ d → False := fun e1 e2 e3 e4 => by
    have s1 := (winAgainst_spec d l b).2.2.2.2.2.2.1 (by linarith) e2 e4
    have s2 := (winAgainst_spec d h b).2.2.2.2.2.2.1 (by linarith) e3 e4
    nlinarith
  have l1 : 1 / 2 < l → b ≤ l → d ≤ l → False := fun e1 e2 e3 => by
    have s1 := (winAgainst_spec l b d).2.2.2.2.2.2.1 (by linarith) e2 e3
    nlinarith
  have h1 : 3 / 4 < h → b ≤ h → d ≤ h → False := fun e1 e2 e3 => by
    have s1 := (winAgainst_spec h b d).2.2.2.2.2.2.1 (by linarith) e2 e3
    nlinarith
  -- so bidder 2 has a positive payoff
  have pos : 0 < (1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d) * (1 - b) := by
    by_contra hn
    have k := hb (7 / 8)
    have n1 := (winAgainst_spec (7 / 8) l d).1
    have n2 := (winAgainst_spec (7 / 8) h d).1
    have p1 := (winAgainst_spec (7 / 8) l d).2.2.2.2.2.2.1 (by norm_num)
    have p2 := (winAgainst_spec (7 / 8) h d).2.2.2.2.2.2.1 (by norm_num)
    have z1 : ¬ (l ≤ 7 / 8 ∧ d ≤ 7 / 8) := fun ⟨e1, e2⟩ => by linarith [p1 e1 e2]
    have z2 : ¬ (h ≤ 7 / 8 ∧ d ≤ 7 / 8) := fun ⟨e1, e2⟩ => by linarith [p2 e1 e2]
    have hbig : 7 / 8 < max (max l h) d := by
      by_contra hc
      simp only [not_lt, max_le_iff] at hc
      exact z1 ⟨hc.1.1, hc.2⟩
    have hbm : max (max l h) d < b := by
      by_contra hc
      rw [not_lt] at hc
      rcases le_total (max l h) d with e | e
      · rw [max_eq_right e] at hbig hc
        exact d1 (by linarith) ((le_max_left _ _).trans e) ((le_max_right _ _).trans e) hc
      · rw [max_eq_left e] at hbig hc
        rcases le_total l h with e' | e'
        · rw [max_eq_right e'] at hbig hc e
          exact h1 (by linarith) hc e
        · rw [max_eq_left e'] at hbig hc e
          exact l1 (by linarith) hc e
    simp only [max_lt_iff] at hbm
    have s1 := (winAgainst_spec b l d).2.2.2.2.2.1
    have s2 := (winAgainst_spec b h d).2.2.2.2.2.1
    have hb0 : 0 ≤ b := by
      have := hbig.trans (by simpa only [max_lt_iff] using hbm : max (max l h) d < b)
      linarith
    rw [s1 hb0 hbm.1.1 hbm.2, s2 hb0 hbm.1.2 hbm.2] at hn
    exact top hbm.1.1 hbm.1.2 hbm.2 (by linarith)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := winAgainst_spec b l d
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := winAgainst_spec b h d
  have hP : 0 < 1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d := by
    rcases (by positivity : 0 ≤ 1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d).eq_or_lt
      with e | e
    · rw [← e, zero_mul] at pos; exact absurd pos (lt_irrefl _)
    · exact e
  have hb1 : b < 1 := by linarith [(pos_iff_pos_of_mul_pos pos).1 hP]
  have hb0 : 0 ≤ b := by
    by_contra e
    rw [a2 (not_le.1 e), c2 (not_le.1 e)] at hP
    norm_num at hP
  have hdb : d ≤ b := by
    by_contra e
    rw [a4 (not_le.1 e), c4 (not_le.1 e)] at hP
    norm_num at hP
  have hlh : l ≤ b ∨ h ≤ b := by
    by_contra e
    rw [not_or, not_le, not_le] at e
    rw [a3 e.1, c3 e.2] at hP
    norm_num at hP
  by_cases tie : b = d ∨ b = l ∨ b = h
  · -- a slightly higher bid breaks the tie
    set c := b + (1 - b) / 16
    have hc : b < c := by simp only [c]; linarith
    have k := hb c
    obtain ⟨q0, -, -, -, -, q5, -, -⟩ := winAgainst_spec c l d
    obtain ⟨r0, -, -, -, -, r5, -, -⟩ := winAgainst_spec c h d
    have hc1 : 1 - c = 15 / 16 * (1 - b) := by simp only [c]; ring
    rw [hc1] at k
    have k2 : 15 / 16 * (1 / 4 * winAgainst c l d + 3 / 4 * winAgainst c h d) ≤
        1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d := by
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 - b)
      linarith
    rcases le_or_gt l b with e1 | e1 <;> rcases le_or_gt h b with e2 | e2
    · rw [q5 (by linarith) (by linarith) (by linarith),
        r5 (by linarith) (by linarith) (by linarith)] at k2
      rcases tie with t | t | t
      · linarith [a7 (Or.inr t), c7 (Or.inr t)]
      · linarith [a7 (Or.inl t)]
      · linarith [c7 (Or.inl t)]
    · rw [q5 (by linarith) (by linarith) (by linarith), c3 e2] at k2
      rcases tie with t | t | t
      · linarith [a7 (Or.inr t)]
      · linarith [a7 (Or.inl t)]
      · linarith
    · rw [r5 (by linarith) (by linarith) (by linarith), a3 e1] at k2
      rcases tie with t | t | t
      · linarith [c7 (Or.inr t)]
      · linarith
      · linarith [c7 (Or.inl t)]
    · rcases hlh with e | e <;> linarith
  · rw [not_or, not_or] at tie
    have hdb' : d < b := lt_of_le_of_ne hdb (Ne.symm tie.1)
    rcases hb0.eq_or_lt with e | e
    · -- at the price `0` bidder 1 would raise his bid
      rcases hlh with e1 | e1
      · have e2 : l < 0 := lt_of_le_of_ne (e1.trans e.ge) fun t => tie.2.1 (e.symm.trans t.symm)
        have k := hl (1 / 4)
        rw [(winAgainst_spec l b d).2.2.1 e2,
          (winAgainst_spec (1 / 4) b d).2.2.2.2.2.1 (by norm_num) (by linarith) (by linarith)] at k
        norm_num at k
      · have e2 : h < 0 := lt_of_le_of_ne (e1.trans e.ge) fun t => tie.2.2 (e.symm.trans t.symm)
        have k := hh (1 / 4)
        rw [(winAgainst_spec h b d).2.2.1 e2,
          (winAgainst_spec (1 / 4) b d).2.2.2.2.2.1 (by norm_num) (by linarith) (by linarith)] at k
        norm_num at k
    · -- a slightly lower bid wins as often
      obtain ⟨c, k1, k2, k3, k4, k5⟩ : ∃ c, 0 ≤ c ∧ c < b ∧ d < c ∧ (l < b → l < c) ∧
          (h < b → h < c) := by
        have g1 : max (max d 0) (max (if l < b then l else 0) (if h < b then h else 0)) < b := by
          refine max_lt (max_lt hdb' e) (max_lt ?_ ?_) <;> split_ifs <;> assumption
        obtain ⟨c, g2, g3⟩ := exists_between g1
        simp only [max_lt_iff] at g2
        refine ⟨c, g2.1.2.le, g3, g2.1.1, fun t => ?_, fun t => ?_⟩
        · simpa only [t, ↓reduceIte] using g2.2.1
        · simpa only [t, ↓reduceIte] using g2.2.2
      have same : ∀ x, x ≠ b → (x < b → x < c) → winAgainst c x d = winAgainst b x d :=
        fun x hx hx' => by
          rcases lt_or_gt_of_ne hx with g | g
          · rw [(winAgainst_spec c x d).2.2.2.2.2.1 k1 (hx' g) k3,
              (winAgainst_spec b x d).2.2.2.2.2.1 hb0 g hdb']
          · rw [(winAgainst_spec c x d).2.2.2.1 (k2.trans g), (winAgainst_spec b x d).2.2.2.1 g]
      have k := hb c
      rw [same l (Ne.symm tie.2.1) k4, same h (Ne.symm tie.2.2) k5] at k
      linarith [le_of_mul_le_mul_left k hP]

theorem winAgainst_perm (p c q : ℝ) :
    winProb 0 ![p, c, q] 1 = winAgainst c p q ∧ winProb 0 ![p, q, c] 2 = winAgainst c p q := by
  constructor
  · have h := winProb_comp_equiv (Equiv.swap (0 : Fin 3) 1) 0 ![p, c, q] 0
    rw [Equiv.swap_apply_left] at h
    rw [← h, winAgainst]
    congr 1; funext j; fin_cases j <;> rfl
  · have h := winProb_comp_equiv (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 0
      ![p, q, c] 0
    have h2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 0 = 2 := by decide
    rw [h2] at h
    rw [← h, winAgainst]
    congr 1; funext j; fin_cases j <;> rfl

/-- The payoffs when all bids are sure, given bidder 1's value. -/
theorem mixedPayoff_pure (l h b d v c : ℝ) :
    mixedPayoff ![mixTypes (Measure.dirac l) (Measure.dirac h), Measure.dirac b, Measure.dirac d]
        0 v c = winAgainst c b d * (v - c) ∧
      mixedPayoff ![mixTypes (Measure.dirac l) (Measure.dirac h), Measure.dirac b, Measure.dirac d]
        1 v c = (1 / 4 * winAgainst c l d + 3 / 4 * winAgainst c h d) * (v - c) ∧
      mixedPayoff ![mixTypes (Measure.dirac l) (Measure.dirac h), Measure.dirac b, Measure.dirac d]
        2 v c = (1 / 4 * winAgainst c l b + 3 / 4 * winAgainst c h b) * (v - c) := by
  have p2 := mixTypes_prob (Measure.dirac l) (Measure.dirac h)
  set μ : Fin 3 → Measure ℝ :=
    ![mixTypes (Measure.dirac l) (Measure.dirac h), Measure.dirac b, Measure.dirac d]
  have hP : ∀ j, IsProbabilityMeasure (μ j) :=
    prob_three p2 Measure.dirac.isProbabilityMeasure Measure.dirac.isProbabilityMeasure
  have e1 : ∀ᵐ y ∂(Measure.pi μ), y 1 = b :=
    ae_pi_of_ae (p := fun t => t = b) (by change ∀ᵐ t ∂(Measure.dirac b), t = b; simp)
  have e2 : ∀ᵐ y ∂(Measure.pi μ), y 2 = d :=
    ae_pi_of_ae (p := fun t => t = d) (by change ∀ᵐ t ∂(Measure.dirac d), t = d; simp)
  -- integrate over bidder 1's bid
  have key : ∀ (i : Fin 3) (g : ℝ → ℝ), Measurable g → (∀ t, 0 ≤ g t ∧ g t ≤ 1) →
      (∀ y : Fin 3 → ℝ, y 1 = b → y 2 = d →
        winProb 0 (Function.update (fun j => y j) i c) i = g (y 0)) →
      winChance 0 μ (fun _ y => y) i c = 1 / 4 * g l + 3 / 4 * g h := fun i g hg hg1 hy => by
    have s1 : winChance 0 μ (fun _ y => y) i c = ∫ y, g (y 0) ∂(Measure.pi μ) :=
      integral_congr_ae (by filter_upwards [e1, e2] with y h1 h2 using hy y h1 h2)
    have s2 := integral_map (μ := Measure.pi μ) (measurable_pi_apply (0 : Fin 3)).aemeasurable
      (f := g) hg.aestronglyMeasurable
    rw [(measurePreserving_eval μ 0).map_eq] at s2
    have s3 : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Integrable g ν := fun ν _ =>
      Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg1 t).1]; exact (hg1 t).2)
    rw [s1]
    refine s2.symm.trans ?_
    change ∫ t, g t ∂(mixTypes _ _) = _
    rw [mixTypes, integral_add_measure ((s3 _).smul_measure (by simp))
      ((s3 _).smul_measure (ENNReal.div_ne_top (by simp) (by simp))), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hm : ∀ q, Measurable fun t => winAgainst c t q := fun q => by
    refine (measurable_winProb (ι := Fin 3) 0 0).comp (Measurable.of_eval fun j => ?_)
    fin_cases j
    · exact measurable_const
    · exact measurable_id
    · exact measurable_const
  have hb : ∀ p q, 0 ≤ winAgainst c p q ∧ winAgainst c p q ≤ 1 := fun p q =>
    ⟨(winAgainst_spec c p q).1, (winAgainst_spec c p q).2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mixedPayoff_eq, key 0 (fun _ => winAgainst c b d) measurable_const (fun _ => hb _ _)
      fun y h1 h2 => by
        rw [winAgainst]; congr 1; funext j; fin_cases j
        · rfl
        · exact h1
        · exact h2]
    ring
  · rw [mixedPayoff_eq, key 1 (fun t => winAgainst c t d) (hm d) (fun _ => hb _ _)
      fun y h1 h2 => by
        rw [← (winAgainst_perm (y 0) c d).1]; congr 1; funext j; fin_cases j
        · rfl
        · rfl
        · exact h2]
  · rw [mixedPayoff_eq, key 2 (fun t => winAgainst c t b) (hm b) (fun _ => hb _ _)
      fun y h1 h2 => by
        rw [← (winAgainst_perm (y 0) c b).2]; congr 1; funext j; fin_cases j
        · rfl
        · exact h1
        · rfl]

/-- **Problem 11.2 (a)** (Krishna, p. 168), the note: there is no equilibrium in pure strategies,
with any bids `l`, `h` of bidder 1 at his two values, `b` of bidder 2 and `d` of bidder 3. -/
theorem problem_11_2_a_no_pure (l h b d : ℝ) : ¬ IsIndependentEq (Measure.dirac l)
    (Measure.dirac h) (Measure.dirac b) (Measure.dirac d) := by
  rintro ⟨h1, h2, h3, h4⟩
  rw [IsOptimalMix, ae_dirac_eq] at h1 h2 h3 h4
  refine no_pure_bids l h b d (fun c => ?_) (fun c => ?_) (fun c => ?_) fun c => ?_
  · have k := h1 c
    rwa [(mixedPayoff_pure l h b d _ _).1, (mixedPayoff_pure l h b d _ _).1] at k
  · have k := h2 c
    rwa [(mixedPayoff_pure l h b d _ _).1, (mixedPayoff_pure l h b d _ _).1] at k
  · have k := h3 c
    rwa [(mixedPayoff_pure l h b d _ _).2.1, (mixedPayoff_pure l h b d _ _).2.1] at k
  · have k := h4 c
    rwa [(mixedPayoff_pure l h b d _ _).2.2, (mixedPayoff_pure l h b d _ _).2.2] at k

/-! ### Part (b) -/

/-- **Problem 11.2 (b) (i)** (Krishna, p. 168): an equilibrium with the cartel of bidders 1 and 2,
who both know the value `x` of bidder 1 (`x = 1/2` or `x = 3/4`). The cartel recommends the bid `x`
to bidder 2, and to bidder 1 a bid drawn from the uniform law on `(2x - 1, x)`. Bidder 3 bids `1/4`.
All three strategies are optimal; that of bidder 3 is so for each `x`, and hence whatever he
believes about `x`. Bidder 2 wins for sure at the price `x`. Transfers that are agreed before the
auction do not depend on the bids and so do not matter for the incentives. -/
theorem problem_11_2_b_i {x : ℝ} (hx : x = 1 / 2 ∨ x = 3 / 4) :
    IsOptimalMix ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] 0 x
        (uniformBids (2 * x - 1) x) ∧
      IsOptimalMix ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] 1 1
        (Measure.dirac x) ∧
      IsOptimalMix ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] 2 (1 / 4)
        (Measure.dirac (1 / 4)) ∧
      mixedPayoff ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] 1 1 x =
        1 - x ∧
      ∀ᵐ b ∂(Measure.pi ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)]),
        winProb 0 b 1 = 1 ∧ (firstPrice (Fin 3) 0).revenueAt b = x := by
  have hx1 : 1 / 2 ≤ x := by rcases hx with h | h <;> rw [h]; norm_num
  have hx2 : x < 1 := by rcases hx with h | h <;> rw [h] <;> norm_num
  set μ : Fin 3 → Measure ℝ :=
    ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] with hμ
  have hP : ∀ j, IsProbabilityMeasure (μ j) :=
    prob_three (uniformBids_prob (by linarith)) Measure.dirac.isProbabilityMeasure
      Measure.dirac.isProbabilityMeasure
  have a2 : ∀ᵐ b ∂(uniformBids (2 * x - 1) x), b < x :=
    (uniformBids_mem _ _).mono fun b hb => hb.2
  have a3 : ∀ᵐ b ∂(Measure.dirac (1 / 4 : ℝ)), b < x := by
    rw [ae_dirac_eq]; change (1 / 4 : ℝ) < x; linarith
  have a4 : ∀ k, k ≠ 1 → ∀ᵐ y ∂(μ k), y < x := ne_one_cases a2 a3
  have hs : μ 1 = Measure.dirac x := rfl
  have hstrong := strong_bidder_optimal μ (s := 1) (j := 0) (by decide) (p := x) (v := 1)
    (by linarith) hx2.le a4 fun c hc0 hc => by
      have h1 : (μ 0).real (Set.Iic c) ≤ max (c - (2 * x - 1)) 0 / (x - (2 * x - 1)) :=
        uniformBids_Iic (by linarith) c
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      rcases le_total (c - (2 * x - 1)) 0 with h2 | h2
      · rw [max_eq_right h2]; nlinarith
      · rw [max_eq_left h2]; nlinarith [sq_nonneg (c - x)]
  exact ⟨(weak_bidder_optimal μ (s := 1) (by decide) le_rfl hs a2).1, hstrong.1,
    (weak_bidder_optimal μ (s := 1) (by decide) (by linarith) hs a3).1, hstrong.2,
    outcome_ae μ (by linarith) hs a4⟩

/-- What the cartel gains in these equilibria (Problem 11.2). Without the cartel the price is `3/4`;
with it the price is bidder 1's value, `11/16` in expectation. Bidder 2's expected payoff rises from
`1/4` to `5/16`, and that of bidder 1 is `0` in both cases. So a transfer `0 < t < 1/16` from bidder
2 to bidder 1, agreed in advance, makes both better off. -/
theorem problem_11_2_gain :
    (1 / 4 * (1 / 2) + 3 / 4 * (3 / 4) : ℝ) = 11 / 16 ∧
      1 / 4 * mixedPayoff ![uniformBids (2 * (1 / 2) - 1) (1 / 2), Measure.dirac (1 / 2),
          Measure.dirac (1 / 4)] 1 1 (1 / 2) +
        3 / 4 * mixedPayoff ![uniformBids (2 * (3 / 4) - 1) (3 / 4), Measure.dirac (3 / 4),
          Measure.dirac (1 / 4)] 1 1 (3 / 4) = 5 / 16 ∧
      ∀ t : ℝ, 0 < t → t < 1 / 16 → (0 : ℝ) < 0 + t ∧ (1 / 4 : ℝ) < 5 / 16 - t := by
  refine ⟨by norm_num, ?_, fun t h1 h2 => ⟨by linarith, by linarith⟩⟩
  rw [(problem_11_2_b_i (Or.inl rfl)).2.2.2.1, (problem_11_2_b_i (Or.inr rfl)).2.2.2.1]
  norm_num

/-- **Problem 11.2 (b) (ii)** (Krishna, p. 168): no, the cartel cannot ensure that only one member
submits a bid. Suppose that bidder 3 never bids more than his value `1/4`. Let `i` and `j` be the
two members, with values `v` and `w > 1/4` that they both know. There is no strategy `σ` of `i` such
that `σ` is optimal when `j` does not bid, and not bidding is optimal for `j`. (Not to bid is
represented by the bid `-1`, which cannot win.) For member `i` alone would not bid more than `1/4`,
and then `j` could get the object at a price slightly above `1/4`. -/
theorem problem_11_2_b_ii (μ : Fin 3 → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)] {i j : Fin 3}
    (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j) {v w : ℝ} (hw : 1 / 4 < w)
    (h3 : ∀ᵐ b ∂(μ 2), b ≤ 1 / 4) (hno : μ j = Measure.dirac (-1)) :
    ¬ (IsOptimalMix μ i v (μ i) ∧ IsOptimalMix μ j w (Measure.dirac (-1))) := by
  rintro ⟨h1, h2⟩
  have hcases : ∀ k : Fin 3, k = i ∨ k = j ∨ k = 2 := by omega
  -- alone, member `i` does not bid more than `1/4`
  have h4 : ∀ᵐ b ∂(μ i), b ≤ 1 / 4 := by
    filter_upwards [h1] with b hb
    by_contra hlt
    push Not at hlt
    have h5 : ∀ c, 1 / 4 < c → mixedPayoff μ i v c = v - c := fun c hc =>
      mixedPayoff_win μ v (by linarith) fun k hk => by
        rcases hcases k with rfl | rfl | rfl
        · exact absurd rfl hk
        · rw [hno, ae_dirac_eq]; change (-1 : ℝ) < c; linarith
        · exact h3.mono fun y hy => lt_of_le_of_lt hy hc
    have h6 := hb ((b + 1 / 4) / 2)
    rw [h5 _ (by linarith), h5 b hlt] at h6
    linarith
  -- then member `j` can win at a price between `1/4` and `w`
  rw [IsOptimalMix, ae_dirac_eq] at h2
  have h5 : mixedPayoff μ j w ((1 / 4 + w) / 2) ≤ mixedPayoff μ j w (-1) := h2 _
  rw [mixedPayoff_lose μ w (b := -1) (Or.inl (by norm_num)),
    mixedPayoff_win μ w (b := (1 / 4 + w) / 2) (by linarith) fun k hk => by
    rcases hcases k with rfl | rfl | rfl
    · exact h4.mono fun y hy => lt_of_le_of_lt hy (by linarith)
    · exact absurd rfl hk
    · exact h3.mono fun y hy => lt_of_le_of_lt hy (by linarith)] at h5
  linarith

/-- The proviso of `problem_11_2_b_ii` is needed. If bidder 3 bids more than his value, with a law
that is uniform on `(1/2, 3/4)`, there is an equilibrium in which bidder 2 is the only member who
bids, for both values `x` of bidder 1. Bidder 2 bids `3/4` and wins, so that bidder 3 does not lose
by his bids; but they are weakly dominated, and the cartel does not gain. -/
theorem problem_11_2_b_ii_dominated {x : ℝ} (hx : x ≤ 3 / 4) :
    IsOptimalMix ![Measure.dirac (-1), Measure.dirac (3 / 4), uniformBids (1 / 2) (3 / 4)] 0 x
        (Measure.dirac (-1)) ∧
      IsOptimalMix ![Measure.dirac (-1), Measure.dirac (3 / 4), uniformBids (1 / 2) (3 / 4)] 1 1
        (Measure.dirac (3 / 4)) ∧
      IsOptimalMix ![Measure.dirac (-1), Measure.dirac (3 / 4), uniformBids (1 / 2) (3 / 4)] 2
        (1 / 4) (uniformBids (1 / 2) (3 / 4)) := by
  set μ : Fin 3 → Measure ℝ :=
    ![Measure.dirac (-1), Measure.dirac (3 / 4), uniformBids (1 / 2) (3 / 4)] with hμ
  have hP : ∀ j, IsProbabilityMeasure (μ j) := prob_three Measure.dirac.isProbabilityMeasure
    Measure.dirac.isProbabilityMeasure (uniformBids_prob (by norm_num))
  have a2 : ∀ᵐ b ∂(Measure.dirac (-1 : ℝ)), b < 3 / 4 := by
    rw [ae_dirac_eq]; change (-1 : ℝ) < 3 / 4; norm_num
  have a3 : ∀ᵐ b ∂(uniformBids (1 / 2) (3 / 4)), b < 3 / 4 :=
    (uniformBids_mem _ _).mono fun b hb => hb.2
  have hs : μ 1 = Measure.dirac (3 / 4) := rfl
  have hstrong := strong_bidder_optimal μ (s := 1) (j := 2) (by decide) (p := 3 / 4) (v := 1)
    (by norm_num) (by norm_num) (ne_one_cases a2 a3) fun c hc0 hc => by
      have h1 : (μ 2).real (Set.Iic c) ≤ max (c - 1 / 2) 0 / (3 / 4 - 1 / 2) :=
        uniformBids_Iic (by norm_num) c
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]
      rcases le_total (c - 1 / 2) 0 with h2 | h2
      · rw [max_eq_right h2]; norm_num
      · rw [max_eq_left h2]; nlinarith [sq_nonneg (c - 3 / 4)]
  exact ⟨(weak_bidder_optimal μ (s := 1) (by decide) hx hs a2).1, hstrong.1,
    (weak_bidder_optimal μ (s := 1) (by decide) (by norm_num) hs a3).1⟩

end Krishna.BiddingRings
