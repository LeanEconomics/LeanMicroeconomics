/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.UniformSignals
import KrishnaInterdependentValues.TwoBidderBeliefs
import KrishnaPrivateValues.EntryFees

/-!
# Example 8.6: with an entry fee there may be no monotonic equilibrium

Krishna, *Auction Theory*, pp. 124-125. Two bidders have private values that are uniform on
`[0, 1]² ∪ [1, 2]²`. The object is sold in a second-price auction with an entry fee `e`; a negative
bid means that the bidder stays out.

* `splitDens`, `example_8_6_affiliated`, `example_8_6_conditional`: the density is affiliated, and
  a bidder with a value in `[0, 1)`, or in `(1, 2]`, knows that his rival's value lies in the same
  interval.
* `IsMonotonic`: the definition of a monotonic strategy (p. 124).
* `example_8_6`: for `0 < e < 1` no equilibrium is monotonic. `example_8_6_monotonic`: this bound
  on the fee is sharp.
* `example_8_6_equilibrium`: an equilibrium for every fee `0 < e ≤ 2`. For `e < 1` the bidders with
  values just below `1` enter, and those with values just above `1` stay out.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### The values -/

/-- The support `[0, 1]² ∪ [1, 2]²` (Krishna, Figure 8.3, p. 124). -/
def splitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∪ Set.Icc 1 2 ×ˢ Set.Icc 1 2

/-- The uniform density on the two squares. -/
noncomputable def splitDens (p : ℝ × ℝ) : ℝ := splitSquare.indicator (fun _ => 1 / 2) p

theorem measurableSet_splitSquare : MeasurableSet splitSquare :=
  (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)

/-- **`X₁` and `X₂` are affiliated** (Krishna, p. 124). -/
theorem example_8_6_affiliated : Affiliated splitDens := by
  refine AffiliatedOn.indicator (fun _ _ _ _ => le_rfl) ⟨?_, ?_⟩ fun _ _ => by norm_num
  · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
    rcases hx with ⟨⟨a0, a1⟩, b0, b1⟩ | ⟨⟨a0, a1⟩, b0, b1⟩ <;>
      rcases hy with ⟨⟨c0, c1⟩, d0, d1⟩ | ⟨⟨c0, c1⟩, d0, d1⟩ <;> simp only at *
    · exact Or.inl ⟨⟨le_sup_of_le_left a0, sup_le a1 c1⟩, le_sup_of_le_left b0, sup_le b1 d1⟩
    · exact Or.inr ⟨⟨le_sup_of_le_right c0, sup_le (by linarith) c1⟩,
        le_sup_of_le_right d0, sup_le (by linarith) d1⟩
    · exact Or.inr ⟨⟨le_sup_of_le_left a0, sup_le a1 (by linarith)⟩,
        le_sup_of_le_left b0, sup_le b1 (by linarith)⟩
    · exact Or.inr ⟨⟨le_sup_of_le_left a0, sup_le a1 c1⟩, le_sup_of_le_left b0, sup_le b1 d1⟩
  · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
    rcases hx with ⟨⟨a0, a1⟩, b0, b1⟩ | ⟨⟨a0, a1⟩, b0, b1⟩ <;>
      rcases hy with ⟨⟨c0, c1⟩, d0, d1⟩ | ⟨⟨c0, c1⟩, d0, d1⟩ <;> simp only at *
    · exact Or.inl ⟨⟨le_inf a0 c0, inf_le_of_left_le a1⟩, le_inf b0 d0, inf_le_of_left_le b1⟩
    · exact Or.inl ⟨⟨le_inf a0 (by linarith), inf_le_of_left_le a1⟩,
        le_inf b0 (by linarith), inf_le_of_left_le b1⟩
    · exact Or.inl ⟨⟨le_inf (by linarith) c0, inf_le_of_right_le c1⟩,
        le_inf (by linarith) d0, inf_le_of_right_le d1⟩
    · exact Or.inr ⟨⟨le_inf a0 c0, inf_le_of_left_le a1⟩, le_inf b0 d0, inf_le_of_left_le b1⟩

/-- The values of a bidder; at the value `1`, which has probability zero, the conditional
distribution of the rival's value is not determined by the text. -/
def splitTypes : Set ℝ := Set.Icc 0 2 \ {1}

/-- The lower end of the interval in which both values lie if one value is `t`. -/
noncomputable def splitLow (t : ℝ) : ℝ := if t < 1 then 0 else 1

theorem splitLow_le {t : ℝ} (ht : t ∈ splitTypes) : splitLow t ≤ t ∧ t ≤ splitLow t + 1 ∧
    0 ≤ splitLow t := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := ht
  unfold splitLow
  split_ifs with h
  · exact ⟨h0, by linarith, le_rfl⟩
  · exact ⟨not_lt.1 h, by linarith, zero_le_one⟩

/-- For a given value `t ≠ 1` the density is constant on one interval of length one. -/
theorem splitDens_slice {t : ℝ} (ht : t ∈ splitTypes) (s : ℝ) :
    splitDens (t, s) = (Set.Icc (splitLow t) (splitLow t + 1)).indicator (fun _ => 1 / 2) s := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := ht
  have h1' : t ≠ 1 := h1
  have key : (t, s) ∈ splitSquare ↔ s ∈ Set.Icc (splitLow t) (splitLow t + 1) := by
    unfold splitLow
    split_ifs with h
    · constructor
      · rintro (⟨-, hs⟩ | ⟨ht, -⟩)
        · simpa using hs
        · exact absurd ht.1 (not_le.2 h)
      · intro hs
        exact Or.inl ⟨⟨h0, h.le⟩, by simpa using hs⟩
    · have h3 : 1 < t := lt_of_le_of_ne (not_lt.1 h) (Ne.symm h1')
      constructor
      · rintro (⟨ht, -⟩ | ⟨-, hs⟩)
        · exact absurd ht.2 (not_le.2 h3)
        · exact ⟨hs.1, hs.2.trans (by norm_num)⟩
      · intro hs
        exact Or.inr ⟨⟨h3.le, h2⟩, hs.1, hs.2.trans (by norm_num)⟩
  unfold splitDens
  by_cases hs : s ∈ Set.Icc (splitLow t) (splitLow t + 1)
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (key.2 hs)]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem fun hc => hs (key.1 hc)]

/-- Integrals against `f(t, ·)`. -/
theorem integral_split_slice {t : ℝ} (ht : t ∈ splitTypes) (g : ℝ → ℝ) :
    ∫ s, g s * splitDens (t, s) = 1 / 2 * ∫ s in splitLow t..splitLow t + 1, g s := by
  have e : ∀ s, g s * splitDens (t, s) =
      (Set.Icc (splitLow t) (splitLow t + 1)).indicator (fun s => 1 / 2 * g s) s := fun s => by
    rw [splitDens_slice ht]
    by_cases hs : s ∈ Set.Icc (splitLow t) (splitLow t + 1)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, mul_comm]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
  simp only [e]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]

theorem split_marginal {t : ℝ} (ht : t ∈ splitTypes) : ∫ s, splitDens (t, s) = 1 / 2 := by
  have h := integral_split_slice ht fun _ => 1
  simp only [one_mul] at h
  rw [h]; simp

/-- The density is a symmetric joint density. -/
theorem splitPair : PairDensity splitDens where
  meas := measurable_const.indicator measurableSet_splitSquare
  nonneg p := Set.indicator_nonneg (fun _ _ => by norm_num) p
  symm a b := by
    have key : (a, b) ∈ splitSquare ↔ (b, a) ∈ splitSquare :=
      or_congr and_comm and_comm
    unfold splitDens
    by_cases h : (a, b) ∈ splitSquare
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (key.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hc => h (key.2 hc)]
  one := by
    have hint : Integrable splitDens := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_splitSquare
      refine integrableOn_const (ne_of_lt ?_)
      exact ((isCompact_Icc.prod isCompact_Icc).union
        (isCompact_Icc.prod isCompact_Icc)).measure_lt_top
    rw [Measure.volume_eq_prod] at hint ⊢
    rw [integral_prod _ hint]
    have h : ∀ᵐ t : ℝ, ∫ s, splitDens (t, s) =
        (Set.Icc (0 : ℝ) 2).indicator (fun _ => 1 / 2) t := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℝ)) 1)]
        with t ht
      by_cases h2 : t ∈ Set.Icc (0 : ℝ) 2
      · rw [Set.indicator_of_mem h2, split_marginal ⟨h2, ht⟩]
      · rw [Set.indicator_of_notMem h2]
        have h0 : ∀ s, splitDens (t, s) = 0 := fun s => by
          refine Set.indicator_of_notMem ?_ _
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact h2 ⟨h.1, h.2.trans (by norm_num)⟩
          · exact h2 ⟨zero_le_one.trans h.1, h.2⟩
        simp only [h0, integral_zero]
    rw [integral_congr_ae h, integral_indicator measurableSet_Icc]
    simp

/-! ### The auction -/

/-- The second-price auction with the entry fee `e`; values are private. -/
noncomputable def splitAuction (e : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction ((secondPrice (Fin 2) 0).withEntryFee e) splitPair fun p => p.1

/-- **What a bidder knows about his rival** (Krishna, p. 124): given the own value `t ≠ 1` the
rival's value is uniform on `[0, 1]` if `t < 1`, and uniform on `[1, 2]` if `t > 1`. -/
theorem example_8_6_conditional (e : ℝ) (i : Fin 2) {t : ℝ} (ht : t ∈ splitTypes)
    (H : (Fin 2 → ℝ) → ℝ) : ∫ x, H x ∂((splitAuction e).post i t) =
      ∫ s in splitLow t..splitLow t + 1, H (Function.update (fun _ => s) i t) := by
  rw [splitAuction, pairAuction_post _ splitPair _ i (by rw [split_marginal ht]; norm_num)]
  simp only [← mul_div_assoc]
  rw [integral_div, integral_split_slice ht fun s => H (Function.update (fun _ => s) i t),
    split_marginal ht]
  ring

/-- The profit in the second-price auction, before the entry fee, with the bid `b` against the bid
`c`. -/
noncomputable def grossProfit (t b c : ℝ) : ℝ := winShare b c * (t - max 0 c)

theorem splitAuction_interim (e : ℝ) (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : t ∈ splitTypes)
    (b : ℝ) : (splitAuction e).interim β i t b =
      ∫ s in splitLow t..splitLow t + 1, (grossProfit t b (β i.rev s) - entryCost e b) := by
  have hne : i.rev ≠ i := (by decide : ∀ i : Fin 2, i.rev ≠ i) i
  refine (example_8_6_conditional e i ht _).trans ?_
  congr 1
  funext s
  change winProb 0 _ i * (_ - (max 0 (highestRival _ i) + entryCost e _)) +
    (1 - winProb 0 _ i) * (0 - (0 + entryCost e _)) = _
  rw [winProb_eq_winShare, highestRival_fin_two]
  simp only [Function.update_self, Function.update_of_ne hne, playAt, sub_zero, grossProfit]
  ring

theorem splitAuction_out (e : ℝ) (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t b : ℝ} (ht : t ∈ splitTypes)
    (hb : b < 0) : (splitAuction e).interim β i t b = 0 := by
  rw [splitAuction_interim e β i ht]
  simp [grossProfit, winShare_of_neg hb, entryCost, hb]

/-- **After entry it is optimal to bid the value** (Krishna, p. 125), whatever the rival bids. -/
theorem claim_8_6_truthful {t b : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    grossProfit t b c ≤ grossProfit t t c := by
  unfold grossProfit
  obtain ⟨h0, h1⟩ := winShare_mem b c
  rcases lt_trichotomy c t with h | h | h
  · rw [winShare_of_lt ht h]
    exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (max_le ht h.le))
  · rw [h, max_eq_right ht, sub_self, mul_zero, mul_zero]
  · rw [winShare_of_gt h, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.2 (h.le.trans (le_max_right _ _)))

theorem grossProfit_bounds {t : ℝ} (ht : 0 ≤ t) (b c : ℝ) :
    0 ≤ grossProfit t t c ∧ grossProfit t b c ≤ t := by
  have h : ∀ c, 0 ≤ grossProfit t t c := fun c => by
    unfold grossProfit
    rcases lt_or_ge t c with h | h
    · rw [winShare_of_gt h, zero_mul]
    · exact mul_nonneg (winShare_mem _ _).1 (sub_nonneg.2 (max_le ht h))
  refine ⟨h c, (claim_8_6_truthful ht c).trans ?_⟩
  unfold grossProfit
  obtain ⟨h0, h1⟩ := winShare_mem t c
  have h2 : t - max 0 c ≤ t := by linarith [le_max_left 0 c]
  rcases le_total 0 (t - max 0 c) with h3 | h3
  · exact (mul_le_of_le_one_left h3 h1).trans h2
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 h3).trans ht

theorem measurable_grossProfit (t b : ℝ) : Measurable (grossProfit t b) :=
  (measurable_winShare b).mul (measurable_const.sub (measurable_const.max measurable_id))

theorem abs_grossProfit_le (t b c : ℝ) : |grossProfit t b c| ≤ |t| + |b| := by
  unfold grossProfit
  obtain ⟨h0, h1⟩ := winShare_mem b c
  rcases lt_or_ge b 0 with hb | hb
  · rw [winShare_of_neg hb, zero_mul, abs_zero]; positivity
  rcases lt_or_ge b c with h | h
  · rw [winShare_of_gt h, zero_mul, abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg h0]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((abs_sub _ _).trans ?_)
    rw [abs_of_nonneg (le_max_left 0 c), abs_of_nonneg hb]
    linarith [max_le hb h]

theorem intervalIntegrable_grossProfit (t b : ℝ) {β : ℝ → ℝ} {l u : ℝ} (hl : l ≤ u)
    (hβ : AEMeasurable β (volume.restrict (Set.Ioo l u))) (e : ℝ) :
    IntervalIntegrable (fun s => grossProfit t b (β s) - e) volume l u := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hl]
  have hm : AEStronglyMeasurable (fun s => grossProfit t b (β s))
      (volume.restrict (Set.Ioo l u)) :=
    ((measurable_grossProfit t b).comp_aemeasurable hβ).aestronglyMeasurable
  exact ((integrable_const (|t| + |b|)).mono' hm (.of_forall fun s =>
    abs_grossProfit_le t b (β s))).sub (integrable_const e)

/-- The integral of a function that takes the value `A` below `c` and `B` above `c`. -/
theorem integral_step {l c u : ℝ} (h1 : l ≤ c) (h2 : c ≤ u) (A B : ℝ) :
    IntervalIntegrable (fun s => if s < c then A else B) volume l u ∧
      ∫ s in l..u, (if s < c then A else B) = A * (c - l) + B * (u - c) := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (h1.trans h2)]
    have hm : Measurable fun s : ℝ => if s < c then A else B :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    refine (integrable_const (|A| + |B|)).mono' hm.aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · linarith [abs_nonneg B]
    · linarith [abs_nonneg A]
  · rw [integral_two_quartics h1 h2 A 0 0 0 0 B 0 0 0 0
      (fun s _ hs => by simp only [hs, ↓reduceIte]; ring)
      fun s hs _ => by simp only [not_lt.2 hs.le, ↓reduceIte]; ring]
    ring

/-- **The expected payoffs in the text** (Krishna, p. 125), if every bidder enters and bids his
value: a bidder with value `1 - ε` obtains `(1 - ε)²/2 - e`, close to `1/2` for small `ε` and `e`,
and a bidder with value `1 + ε` obtains only `ε²/2 - e`, which is negative for small `ε`. -/
theorem claim_8_6_payoffs (e : ℝ) (i : Fin 2) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (splitAuction e).interim (fun _ x => x) i (1 - ε) (1 - ε) = (1 - ε) ^ 2 / 2 - e ∧
      (splitAuction e).interim (fun _ x => x) i (1 + ε) (1 + ε) = ε ^ 2 / 2 - e := by
  have ha : 1 - ε ∈ splitTypes := ⟨⟨by linarith, by linarith⟩, fun h => by
    have h : 1 - ε = 1 := h
    linarith⟩
  have hb : 1 + ε ∈ splitTypes := ⟨⟨by linarith, by linarith⟩, fun h => by
    have h : 1 + ε = 1 := h
    linarith⟩
  constructor
  · have hl : splitLow (1 - ε) = 0 := by
      unfold splitLow; rw [ite_eq_left (by linarith)]
    rw [splitAuction_interim e _ i ha, hl, zero_add, entryCost, ite_eq_right (by linarith),
      integral_two_quartics (m := 1 - ε) (by linarith) (by linarith) (1 - ε - e) (-1) 0 0 0
        (-e) 0 0 0 0 (fun s hs0 hs => ?_) fun s hs _ => ?_]
    · ring
    · simp only [grossProfit]
      rw [winShare_of_lt (by linarith) hs, max_eq_right hs0.le]; ring
    · simp only [grossProfit]
      rw [winShare_of_gt hs]; ring
  · have hl : splitLow (1 + ε) = 1 := by
      unfold splitLow; rw [ite_eq_right (by linarith)]
    rw [splitAuction_interim e _ i hb, hl, entryCost, ite_eq_right (by linarith),
      integral_two_quartics (m := 1 + ε) (by linarith) (by linarith) (1 + ε - e) (-1) 0 0 0
        (-e) 0 0 0 0 (fun s hs0 hs => ?_) fun s hs _ => ?_]
    · ring
    · simp only [grossProfit]
      rw [winShare_of_lt (by linarith) hs, max_eq_right (by linarith)]; ring
    · simp only [grossProfit]
      rw [winShare_of_gt hs]; ring

/-! ### No monotonic equilibrium -/

/-- **A monotonic strategy** (Krishna, p. 124) with the threshold `z`: all bidders with values
above `z` enter, those below `z` do not, and the bids of the entrants increase in the value. -/
structure IsMonotonic (β : ℝ → ℝ) (z : ℝ) : Prop where
  enter : ∀ x ∈ Set.Icc (0 : ℝ) 2, z < x → 0 ≤ β x
  out : ∀ x ∈ Set.Icc (0 : ℝ) 2, x < z → β x < 0
  mono : StrictMonoOn β {x | x ∈ Set.Icc (0 : ℝ) 2 ∧ z < x}

/-- **Example 8.6** (Krishna, pp. 124-125): for every entry fee `0 < e < 1` the second-price auction
has no symmetric equilibrium in monotonic strategies, whatever the threshold and the bids of the
entrants. -/
theorem example_8_6 {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ¬ ∃ (β : ℝ → ℝ) (z : ℝ), IsMonotonic β z ∧
      (splitAuction e).IsBNEOn (fun _ => splitTypes) fun _ => β := by
  rintro ⟨β, z, hβ, heq⟩
  rcases lt_or_ge z 1 with hz | hz
  · -- the bidder with a value slightly above one enters, but he hardly ever wins
    set ε := e / 8 with hε
    have ht : 1 + ε ∈ splitTypes := ⟨⟨by linarith, by linarith⟩, fun h => by
      have h : 1 + ε = 1 := h
      linarith⟩
    have hl : splitLow (1 + ε) = 1 := by
      unfold splitLow; rw [ite_eq_right (by linarith)]
    have hin := hβ.enter (1 + ε) ht.1 (by linarith)
    have h2 := heq 0 (1 + ε) ht (-1)
    rw [splitAuction_out e _ 0 ht (by norm_num), splitAuction_interim e _ 0 ht, hl, entryCost,
      ite_eq_right (not_lt.2 hin)] at h2
    have hsub : Set.Ioo (1 : ℝ) (1 + 1) ⊆ {x | x ∈ Set.Icc (0 : ℝ) 2 ∧ z < x} := fun s hs =>
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1]⟩
    have hm : AEMeasurable β (volume.restrict (Set.Ioo (1 : ℝ) (1 + 1))) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (hβ.mono.monotoneOn.mono hsub)
    obtain ⟨i1, i2⟩ := integral_step (show (1 : ℝ) ≤ 1 + 2 * ε by linarith)
      (show 1 + 2 * ε ≤ 1 + 1 by linarith) (2 - e) (-e)
    have h3 := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (intervalIntegrable_grossProfit (1 + ε) (β (1 + ε)) (by norm_num) hm e) i1 fun s hs => ?_
    · rw [i2] at h3
      nlinarith
    · split_ifs with h
      · linarith [(grossProfit_bounds (by linarith : 0 ≤ 1 + ε) (β (1 + ε)) (β s)).2]
      · have h5 := hβ.mono (hsub ⟨by linarith, by linarith⟩) (hsub hs)
          (by linarith : 1 + ε < s)
        rw [grossProfit, winShare_of_gt h5]
        linarith
  · -- all rivals with values below one stay out
    set t := (1 + e) / 2 with ht'
    have ht : t ∈ splitTypes := ⟨⟨by linarith, by linarith⟩, fun h => by
      have h : t = 1 := h
      linarith⟩
    have hl : splitLow t = 0 := by unfold splitLow; rw [ite_eq_left (by linarith)]
    have hout := hβ.out t ht.1 (by linarith)
    have h2 := heq 0 t ht 0
    rw [splitAuction_out e _ 0 ht hout, splitAuction_interim e _ 0 ht, hl, zero_add, entryCost,
      ite_eq_right (lt_irrefl _), integral_eq_quartic zero_le_one (t - e) 0 0 0 0
        fun s hs0 hs1 => ?_] at h2
    · linarith
    · have hs := hβ.out s ⟨hs0.le, by linarith⟩ (by linarith)
      simp only [grossProfit]
      rw [winShare_of_lt le_rfl hs, max_eq_left hs.le]; ring

/-! ### The equilibrium -/

/-- The value `z > 1` with `z (z - 1) = e`, above which bidders enter. -/
noncomputable def upperEntry (e : ℝ) : ℝ := (1 + √(1 + 4 * e)) / 2

theorem upperEntry_spec {e : ℝ} (h0 : 0 < e) :
    upperEntry e * (upperEntry e - 1) = e ∧ 1 < upperEntry e ∧
      (e ≤ 2 → upperEntry e ≤ 2) ∧ (e < 2 → upperEntry e < 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 4 * e by linarith)
  have hs0 := Real.sqrt_nonneg (1 + 4 * e)
  unfold upperEntry
  refine ⟨by nlinarith, by nlinarith, fun h => ?_, fun h => ?_⟩
  · have : √(1 + 4 * e) ≤ 3 := by nlinarith
    linarith
  · have : √(1 + 4 * e) < 3 := by nlinarith
    linarith

/-- The strategy: a bidder enters if his value lies in `[√e, 1)` or if it is at least `z`, where
`z (z - 1) = e`. Entrants bid their values. -/
noncomputable def splitBid (e x : ℝ) : ℝ :=
  if (√e ≤ x ∧ x < 1) ∨ upperEntry e ≤ x then x else -1

theorem measurable_splitBid (e : ℝ) : Measurable (splitBid e) := by
  refine Measurable.ite ?_ measurable_id measurable_const
  exact measurableSet_Ico.union measurableSet_Ici

/-- **An equilibrium of the auction in Example 8.6** for every entry fee `0 < e ≤ 2`. If `e < 1`,
the bidders with values in `[√e, 1)` enter, but those with values in `(1, z)` do not: "a buyer with
signal `x'` decides to enter the auction, but a buyer with signal `x'' > x'` decides to stay
out" (Krishna, p. 124). -/
theorem example_8_6_equilibrium {e : ℝ} (h0 : 0 < e) :
    (splitAuction e).IsBNEOn (fun _ => splitTypes) (fun _ => splitBid e) ∧
      (e < 1 → √e < 1 ∧ ∀ x' ∈ Set.Ico (√e) 1, ∀ x'' ∈ Set.Ioo 1 (upperEntry e),
        x' < x'' ∧ 0 ≤ splitBid e x' ∧ splitBid e x'' < 0) := by
  obtain ⟨hu, hu1, -, -⟩ := upperEntry_spec h0
  have hsq := Real.sq_sqrt h0.le
  have hs0 := Real.sqrt_pos.2 h0
  refine ⟨fun i t ht b => ?_, fun h1 => ?_⟩
  · -- the threshold on the interval that contains `t`
    obtain ⟨l0, l1, l2⟩ := splitLow_le ht
    obtain ⟨c, hc0, hce, hcl, hbid⟩ : ∃ c : ℝ, 0 ≤ c ∧ c * (c - splitLow t) = e ∧ splitLow t ≤ c ∧
        ∀ s, splitLow t ≤ s → s < splitLow t + 1 ∨ s = t →
          splitBid e s = if c ≤ s then s else -1 := by
      unfold splitLow
      split_ifs with h
      · refine ⟨√e, hs0.le, by nlinarith, hs0.le, fun s _ hs => ?_⟩
        have hs' : s < 1 := by rcases hs with hs | hs <;> linarith
        have : ¬ upperEntry e ≤ s := by linarith
        simp only [splitBid, hs', this, and_true, or_false]
      · refine ⟨upperEntry e, by linarith, hu, hu1.le, fun s hs _ => ?_⟩
        simp only [splitBid, not_lt.2 hs, and_false, false_or]
    set l := splitLow t with hl
    have ht0 : 0 ≤ t := ht.1.1
    have hm : AEMeasurable (splitBid e) (volume.restrict (Set.Ioo l (l + 1))) :=
      (measurable_splitBid e).aemeasurable
    have hI := fun b => intervalIntegrable_grossProfit t b (by linarith : l ≤ l + 1) hm e
    -- the profit from entering with the bid `t`
    have htop : ∀ b, 0 ≤ b → (splitAuction e).interim (fun _ => splitBid e) i t b ≤
        ∫ s in l..l + 1, (grossProfit t t (splitBid e s) - e) := fun b hb => by
      rw [splitAuction_interim e _ i ht, entryCost, ite_eq_right (not_lt.2 hb)]
      exact intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hI b) (hI t)
        fun s _ => sub_le_sub_right (claim_8_6_truthful ht0 _) _
    have hown : ∀ s, 0 ≤ s → grossProfit t t (if c ≤ s then s else -1) =
        if s < c then t else winShare t s * (t - s) := fun s hs => by
      by_cases h : s < c
      · simp only [h, not_le.2 h, ↓reduceIte, grossProfit]
        rw [winShare_of_lt ht0 (by linarith), max_eq_left (by norm_num)]; ring
      · simp only [h, not_lt.1 h, ↓reduceIte, grossProfit, max_eq_right hs]
    rcases lt_or_ge t c with htc | htc
    · -- types below the threshold stay out
      have hb' : splitBid e t < 0 := by
        rw [hbid t l0 (Or.inr rfl), ite_eq_right (not_le.2 htc)]; norm_num
      rw [splitAuction_out e _ i ht hb']
      rcases lt_or_ge b 0 with hb | hb
      · rw [splitAuction_out e _ i ht hb]
      refine (htop b hb).trans ?_
      obtain ⟨i1, i2⟩ := integral_step (show l ≤ min c (l + 1) from le_min hcl (by linarith))
        (min_le_right _ _) (t - e) (-e)
      refine (intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hI t) i1
        fun s hs => ?_).trans ?_
      · rw [hbid s hs.1.le (Or.inl hs.2), hown s (l2.trans hs.1.le)]
        by_cases h : s < c
        · simp only [h, lt_min h hs.2, ↓reduceIte, le_refl]
        · have h2 : ¬ s < min c (l + 1) := fun hc => h (hc.trans_le (min_le_left _ _))
          simp only [h, h2, ↓reduceIte]
          rw [winShare_of_gt (htc.trans_le (not_lt.1 h))]
          linarith
      · rw [i2]
        have h2 : t * (min c (l + 1) - l) ≤ c * (c - l) :=
          mul_le_mul htc.le (sub_le_sub_right (min_le_left _ _) _)
            (sub_nonneg.2 (le_min hcl (by linarith))) hc0
        linarith
    · -- types above the threshold enter
      have hb' : splitBid e t = t := by
        rw [hbid t l0 (Or.inr rfl), ite_eq_left htc]
      have hv : (splitAuction e).interim (fun _ => splitBid e) i t (splitBid e t) =
          ∫ s in l..l + 1, (grossProfit t t (splitBid e s) - e) := by
        rw [hb', splitAuction_interim e _ i ht, entryCost, ite_eq_right (not_lt.2 ht0)]
      rw [hv]
      rcases le_or_gt 0 b with hb | hb
      · exact htop b hb
      rw [splitAuction_out e _ i ht hb]
      obtain ⟨i1, i2⟩ := integral_step hcl (htc.trans l1) (t - e) (-e)
      refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) i1 (hI t)
        fun s hs => ?_)
      · rw [i2]
        have h2 : c * (c - l) ≤ t * (c - l) := mul_le_mul_of_nonneg_right htc (sub_nonneg.2 hcl)
        linarith
      · split_ifs with h
        · rw [hbid s hs.1.le (Or.inl hs.2), hown s (l2.trans hs.1.le), ite_eq_left h]
        · linarith [(grossProfit_bounds ht0 t (splitBid e s)).1]
  · have h2 : √e < 1 := by nlinarith
    refine ⟨h2, fun x' hx' x'' hx'' => ⟨hx'.2.trans hx''.1, ?_, ?_⟩⟩
    · rw [splitBid, ite_eq_left (Or.inl ⟨hx'.1, hx'.2⟩)]; exact hs0.le.trans hx'.1
    · rw [splitBid, ite_eq_right]
      · norm_num
      · rintro (h | h)
        · exact lt_asymm h.2 hx''.1
        · exact absurd h (not_le.2 hx''.2)

/-- **The bound on the entry fee in `example_8_6` is sharp.** For `1 ≤ e < 2` the equilibrium is
monotonic: exactly the bidders with values above `z ∈ (1, 2)` enter. -/
theorem example_8_6_monotonic {e : ℝ} (h1 : 1 ≤ e) (h2 : e < 2) :
    upperEntry e ∈ Set.Ioo (1 : ℝ) 2 ∧ IsMonotonic (splitBid e) (upperEntry e) ∧
      (splitAuction e).IsBNEOn (fun _ => splitTypes) fun _ => splitBid e := by
  obtain ⟨-, hu1, -, hu2⟩ := upperEntry_spec (show 0 < e by linarith)
  have hs : 1 ≤ √e := Real.one_le_sqrt.2 h1
  have hin : ∀ x, upperEntry e ≤ x → splitBid e x = x := fun x hx => by
    rw [splitBid, ite_eq_left (Or.inr hx)]
  refine ⟨⟨hu1, hu2 h2⟩, ⟨fun x _ hx => ?_, fun x _ hx => ?_, fun x hx y hy hxy => ?_⟩,
    (example_8_6_equilibrium (by linarith)).1⟩
  · rw [hin x hx.le]; linarith
  · rw [splitBid, ite_eq_right]
    · norm_num
    · rintro (h | h)
      · linarith [h.1, h.2]
      · exact absurd h (not_le.2 hx)
  · rwa [hin x hx.2.le, hin y hy.2.le]

end Krishna.Asymmetries
