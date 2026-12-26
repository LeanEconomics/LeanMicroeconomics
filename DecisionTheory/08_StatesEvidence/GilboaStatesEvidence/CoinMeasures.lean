/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.BinarySequences
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Coin-tossing measures on the unit interval

Gilboa, pp. 25-26. Independent tosses of a coin with parameter `p` give a measure on sequences and,
through binary expansions, a measure `λ_p` on `[0, 1]`. This module proves

* the probability of every finite pattern, and of the corresponding dyadic interval, with the
  numbers printed for `p = .5` and `p = .3`;
* that every single sequence has probability zero when `0 < p < 1`;
* that `λ_p` is Lebesgue measure for `p = .5`;
* that `λ_p (A_p) = 1` and `λ_p (A_q) = 0` for `q ≠ p`, for all `p` and `q` in `[0, 1]`, so the
  measures are mutually singular and no evidence can move a believer in `p` towards `q`.
-/

namespace Gilboa.StatesEvidence

open Filter Topology MeasureTheory ProbabilityTheory

/-- The law of an infinite sequence of independent tosses, each `true` with probability `p`. -/
noncomputable abbrev coinMeasure (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false p

/-- The measure `λ_p` that the tosses induce on `[0, 1]` (Gilboa, p. 25). -/
noncomputable def coinValueMeasure (p : unitInterval) : Measure ℝ :=
  (coinMeasure p).map binaryValue

/-- The probability of a single result: `p` for `true` and `1 - p` for `false`. -/
def coinWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The sequences that agree with `w` in the first `n` places. -/
def cylinderOf (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) := {ω | ∀ i < n, ω i = w i}

theorem coinWeight_nonneg (p : unitInterval) (b : Bool) : 0 ≤ coinWeight p b := by
  cases b
  · simpa [coinWeight] using p.2.2
  · simpa [coinWeight] using p.2.1

theorem bernoulli_real_singleton (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = coinWeight p b := by
  cases b <;> simp [coinWeight]

theorem measurable_binaryValue : Measurable binaryValue := continuous_binaryValue.measurable

theorem coinValueMeasure_isProbability (p : unitInterval) :
    IsProbabilityMeasure (coinValueMeasure p) :=
  (Measure.isProbabilityMeasure_map_iff measurable_binaryValue.aemeasurable).2 inferInstance

theorem cylinderOf_eq_pi (w : ℕ → Bool) (n : ℕ) :
    cylinderOf w n = Set.pi (Finset.range n) fun i ↦ {w i} := by
  ext ω
  simp [cylinderOf]

theorem measurableSet_cylinderOf (w : ℕ → Bool) (n : ℕ) : MeasurableSet (cylinderOf w n) := by
  rw [cylinderOf_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _

/-- **The probability of a finite pattern** (Gilboa, p. 25): the product of the probabilities of its
results. -/
theorem claim_4_1_2_cylinder (p : unitInterval) (w : ℕ → Bool) (n : ℕ) :
    (coinMeasure p).real (cylinderOf w n) = ∏ i ∈ Finset.range n, coinWeight p (w i) := by
  rw [cylinderOf_eq_pi, measureReal_def,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ bernoulli_real_singleton p (w i)

/-- **Every single sequence has probability zero** (Gilboa, p. 25), for `0 < p < 1`. -/
theorem claim_4_1_2_singleton (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1)
    (w : ℕ → Bool) : coinMeasure p {w} = 0 := by
  have hle : ∀ n : ℕ, (coinMeasure p).real {w} ≤ (max (p : ℝ) (1 - p)) ^ n := by
    intro n
    calc (coinMeasure p).real {w} ≤ (coinMeasure p).real (cylinderOf w n) := by
          refine measureReal_mono ?_
          rintro _ rfl i _
          rfl
      _ = ∏ i ∈ Finset.range n, coinWeight p (w i) := claim_4_1_2_cylinder p w n
      _ ≤ ∏ _i ∈ Finset.range n, max (p : ℝ) (1 - p) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ coinWeight_nonneg p _) fun i _ ↦ ?_
          cases w i <;> simp [coinWeight]
      _ = _ := by simp
  have hlim : Tendsto (fun n : ℕ ↦ (max (p : ℝ) (1 - p)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left h0.le)
      (max_lt h1 (by linarith))
  have h : (coinMeasure p).real {w} = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 h

/-- The states at the ends of the interval are not covered: for `p = 1` the sequence of ones has
probability one (Gilboa, p. 25, where `p` is in the open interval). -/
theorem claim_4_1_2_singleton_at_one : coinMeasure 1 {fun _ ↦ true} = 1 := by
  simp [coinMeasure]

theorem coinMeasure_eventuallyConstant (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    coinMeasure p eventuallyConstant = 0 := by
  have h := (measure_biUnion_null_iff (μ := coinMeasure p) (s := fun w : ℕ → Bool ↦ {w})
    eventuallyConstant_countable).2 fun w _ ↦ claim_4_1_2_singleton p h0 h1 w
  simpa using h

/-- The first `n` digits of `ω` read as a whole number. -/
def prefixNat (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * prefixNat ω n + (if ω n then 1 else 0)

theorem prefixValue_eq (ω : ℕ → Bool) (n : ℕ) :
    prefixValue ω n = prefixNat ω n / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [prefixValue, prefixNat]
  | succ n ih =>
    rw [prefixValue, Finset.sum_range_succ, ← prefixValue, ih, prefixNat]
    cases ω n <;> simp [bitReal, pow_succ] <;> field_simp

theorem prefixNat_injective {ω η : ℕ → Bool} {n : ℕ} (h : prefixNat ω n = prefixNat η n) :
    ∀ i < n, ω i = η i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [prefixNat] at h
    have hb : ω n = η n := by
      cases h1 : ω n <;> cases h2 : η n <;> simp [h1, h2] at h ⊢ <;> omega
    rw [hb] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih (by omega) i hi
    · exact hb

theorem prefixNat_congr {ω η : ℕ → Bool} {n : ℕ} (h : ∀ i < n, ω i = η i) :
    prefixNat ω n = prefixNat η n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixNat]
    rw [ih fun i hi ↦ h i (by omega), h n (by omega)]

theorem prefixNat_surjective (n : ℕ) : ∀ k < 2 ^ n, ∃ w : ℕ → Bool, prefixNat w n = k := by
  induction n with
  | zero => intro k hk; exact ⟨fun _ ↦ true, by simp [prefixNat] at hk ⊢; omega⟩
  | succ n ih =>
    intro k hk
    obtain ⟨w, hw⟩ := ih (k / 2) (by rw [pow_succ] at hk; omega)
    refine ⟨fun i ↦ if i < n then w i else decide (k % 2 = 1), ?_⟩
    simp only [prefixNat]
    rw [prefixNat_congr (η := w) fun i hi ↦ by simp [hi], hw]
    simp only [lt_irrefl, ite_false, decide_eq_true_eq]
    split_ifs <;> omega

/-- Off the eventually constant sequences, a dyadic interval corresponds to a finite pattern. -/
theorem binaryValue_mem_dyadic_iff {ω : ℕ → Bool} (hω : ω ∉ eventuallyConstant) (w : ℕ → Bool)
    (n : ℕ) : binaryValue ω ∈ Set.Ico (prefixValue w n) (prefixValue w n + ((2 : ℝ) ^ n)⁻¹) ↔
      ω ∈ cylinderOf w n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hr0 := binaryValue_nonneg (dropFirst ω n)
  have hr1 : binaryValue (dropFirst ω n) < 1 := by
    refine lt_of_le_of_ne (binaryValue_le_one _) fun h ↦ hω ⟨n, true, fun i hi ↦ ?_⟩
    have := (binaryValue_eq_one_iff _).1 h (i - n)
    rwa [dropFirst, Nat.sub_add_cancel hi] at this
  rw [binaryValue_split ω n, prefixValue_eq, prefixValue_eq, ← div_eq_inv_mul, inv_eq_one_div,
    ← add_div, ← add_div, Set.mem_Ico, div_le_div_iff_of_pos_right hpos,
    div_lt_div_iff_of_pos_right hpos]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (prefixNat w n : ℝ) < prefixNat ω n + 1 := by linarith
    have h4 : (prefixNat ω n : ℝ) < prefixNat w n + 1 := by linarith
    refine prefixNat_injective ?_
    have h5 : prefixNat w n < prefixNat ω n + 1 := by exact_mod_cast h3
    have h6 : prefixNat ω n < prefixNat w n + 1 := by exact_mod_cast h4
    omega
  · intro h
    rw [prefixNat_congr (η := w) h]
    constructor <;> linarith

/-- **The probability of a dyadic interval** (Gilboa, pp. 25-26, "and so forth"). For `0 < p < 1`,
the numbers whose expansion starts with a given pattern have the probability of the pattern. -/
theorem claim_4_1_2_dyadic (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1)
    (w : ℕ → Bool) (n : ℕ) :
    (coinValueMeasure p).real
      (Set.Ico (prefixValue w n) (prefixValue w n + ((2 : ℝ) ^ n)⁻¹)) =
        ∏ i ∈ Finset.range n, coinWeight p (w i) := by
  rw [← claim_4_1_2_cylinder, coinValueMeasure, map_measureReal_apply measurable_binaryValue
    measurableSet_Ico]
  refine measureReal_congr ?_
  have hae : ∀ᵐ ω ∂coinMeasure p, ω ∉ eventuallyConstant :=
    measure_eq_zero_iff_ae_notMem.1 (coinMeasure_eventuallyConstant p h0 h1)
  filter_upwards [hae] with ω hω
  exact propext (binaryValue_mem_dyadic_iff hω w n)

/-- **The two intervals of the book** (Gilboa, pp. 25-26). For `0 < p < 1`, `[0, 0.5)` has
probability `1 - p` and `[0.25, 0.5)` has probability `(1 - p) p`. -/
theorem claim_4_1_2_two_intervals (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    (coinValueMeasure p).real (Set.Ico 0 0.5) = 1 - p ∧
      (coinValueMeasure p).real (Set.Ico 0.25 0.5) = (1 - p) * p := by
  constructor
  · have h := claim_4_1_2_dyadic p h0 h1 (fun _ ↦ false) 1
    simp only [prefixValue, bitReal, coinWeight, Finset.sum_range_one, Finset.prod_range_one] at h
    norm_num at h ⊢
    exact h
  · have h := claim_4_1_2_dyadic p h0 h1 (fun i ↦ decide (i = 1)) 2
    simp only [prefixValue, bitReal, coinWeight, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.prod_range_succ, Finset.prod_range_zero] at h
    norm_num at h ⊢
    exact h

/-- **The numbers for `p = .3`** (Gilboa, p. 26): `λ_.3 [0, 0.5) = 0.7` and
`λ_.3 [0.25, 0.5) = .21`. -/
theorem claim_4_1_2_three_tenths (p : unitInterval) (hp : (p : ℝ) = 0.3) :
    (coinValueMeasure p).real (Set.Ico 0 0.5) = 0.7 ∧
      (coinValueMeasure p).real (Set.Ico 0.25 0.5) = 0.21 := by
  have h := claim_4_1_2_two_intervals p (by rw [hp]; norm_num) (by rw [hp]; norm_num)
  rw [h.1, h.2, hp]
  constructor <;> norm_num

theorem coinValueMeasure_half_initial (p : unitInterval) (hp : (p : ℝ) = 1 / 2) (n : ℕ) :
    ∀ k : ℕ, k ≤ 2 ^ n → (coinValueMeasure p).real (Set.Ico 0 ((k : ℝ) / 2 ^ n)) = k / 2 ^ n := by
  have := coinValueMeasure_isProbability p
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    obtain ⟨w, hw⟩ := prefixNat_surjective n k (by omega)
    have hd := claim_4_1_2_dyadic p (by rw [hp]; norm_num) (by rw [hp]; norm_num) w n
    have hhalf : ∀ b, coinWeight p b = 1 / 2 := by
      intro b
      cases b <;> simp only [coinWeight, hp] <;> norm_num
    simp only [hhalf, Finset.prod_const, Finset.card_range] at hd
    rw [prefixValue_eq, hw, inv_eq_one_div, ← add_div] at hd
    have hunion : Set.Ico (0 : ℝ) (((k + 1 : ℕ) : ℝ) / 2 ^ n) =
        Set.Ico (0 : ℝ) ((k : ℝ) / 2 ^ n) ∪
          Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n) := by
      rw [Set.Ico_union_Ico_eq_Ico (by positivity) (by gcongr; linarith)]
      push_cast
      rfl
    rw [hunion, measureReal_union (Set.Ico_disjoint_Ico_same) measurableSet_Ico, ih (by omega),
      hd, one_div_pow]
    push_cast
    ring

/-- **The fair coin gives Lebesgue measure** (Gilboa, p. 25). For `p = .5` the induced measure on
`[0, 1]` is the uniform one. -/
theorem claim_4_1_2_lebesgue (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    coinValueMeasure p = volume.restrict (Set.Icc 0 1) := by
  have := coinValueMeasure_isProbability p
  have hvol : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hsupp : ∀ s : Set ℝ, MeasurableSet s → Disjoint s (Set.Icc 0 1) →
      (coinValueMeasure p).real s = 0 := by
    intro s hs hd
    rw [coinValueMeasure, map_measureReal_apply measurable_binaryValue hs]
    rw [show binaryValue ⁻¹' s = ∅ from Set.eq_empty_of_forall_notMem fun ω h ↦
      Set.disjoint_left.1 hd h (binaryValue_mem ω)]
    simp
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, measureReal_restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · rw [hsupp _ measurableSet_Iic]
    · rw [show Set.Iic a ∩ Set.Icc 0 1 = ∅ from Set.eq_empty_of_forall_notMem fun x hx ↦
        absurd (hx.2.1.trans hx.1) (not_le.2 ha)]
      simp
    · exact Set.disjoint_left.2 fun x hx hx' ↦ absurd (hx'.1.trans hx) (not_le.2 ha)
  rcases le_or_gt 1 a with ha1 | ha1
  · have h1 : (coinValueMeasure p).real (Set.Iic a)ᶜ = 0 := by
      refine hsupp _ measurableSet_Iic.compl (Set.disjoint_left.2 fun x hx hx' ↦ ?_)
      exact hx (hx'.2.trans ha1)
    rw [measureReal_compl measurableSet_Iic] at h1
    rw [show Set.Iic a ∩ Set.Icc 0 1 = Set.Icc (0 : ℝ) 1 from
      Set.inter_eq_right.2 fun x hx ↦ hx.2.trans ha1]
    simp only [probReal_univ] at h1
    simp only [Real.volume_real_Icc]
    norm_num
    linarith
  rw [show Set.Iic a ∩ Set.Icc 0 1 = Set.Icc (0 : ℝ) a by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans ha1.le⟩]
  rw [Real.volume_real_Icc, sub_zero, max_eq_left ha]
  have hbound : ∀ n : ℕ, |(coinValueMeasure p).real (Set.Iic a) - a| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set k := ⌊a * 2 ^ n⌋₊ with hk
    have hk1 : (k : ℝ) ≤ a * 2 ^ n := Nat.floor_le (by positivity)
    have hk2 : a * 2 ^ n < k + 1 := Nat.lt_floor_add_one _
    have hk3 : k < 2 ^ n := by
      have h : (k : ℝ) < (2 : ℝ) ^ n := hk1.trans_lt (by nlinarith)
      exact_mod_cast h
    have hlow : (k : ℝ) / 2 ^ n ≤ (coinValueMeasure p).real (Set.Iic a) := by
      rw [← coinValueMeasure_half_initial p hp n k hk3.le]
      refine measureReal_mono fun x hx ↦ ?_
      exact hx.2.le.trans ((div_le_iff₀ hpos).2 hk1)
    have hup : (coinValueMeasure p).real (Set.Iic a) ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ n := by
      rw [← coinValueMeasure_half_initial p hp n (k + 1) hk3]
      have hneg := hsupp (Set.Iio 0) measurableSet_Iio
        (Set.disjoint_left.2 fun x hx hx' ↦ absurd hx (not_lt.2 hx'.1))
      calc (coinValueMeasure p).real (Set.Iic a)
          ≤ (coinValueMeasure p).real (Set.Iio 0 ∪ Set.Ico 0 (((k + 1 : ℕ) : ℝ) / 2 ^ n)) := by
            refine measureReal_mono fun x hx ↦ ?_
            rcases lt_or_ge x 0 with h | h
            · exact Or.inl h
            · refine Or.inr ⟨h, lt_of_le_of_lt hx ((lt_div_iff₀ hpos).2 ?_)⟩
              push_cast
              exact hk2
        _ ≤ _ := (measureReal_union_le _ _).trans_eq (by rw [hneg, zero_add])
    have h1 : a - 1 / 2 ^ n ≤ (k : ℝ) / 2 ^ n := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
      exact hk2.le
    have h2 : ((k + 1 : ℕ) : ℝ) / 2 ^ n ≤ a + 1 / 2 ^ n := by
      push_cast
      rw [add_div]
      gcongr
      exact (div_le_iff₀ hpos).2 hk1
    rw [one_div_pow, abs_le]
    constructor <;> linarith
  have h0 : |(coinValueMeasure p).real (Set.Iic a) - a| ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hbound
  linarith [abs_nonpos_iff.1 h0]

/-- **The law of large numbers for the coin** (Gilboa, p. 26). In the process governed by `p`, the
limit frequency of ones exists and equals `p` with probability one. -/
theorem claim_4_1_2_law_of_large_numbers (p : unitInterval) :
    ∀ᵐ ω ∂coinMeasure p, HasFrequency ω p := by
  have hbit : Measurable bitReal := measurable_of_countable _
  have hmp : ∀ i, MeasurePreserving (Function.eval i) (coinMeasure p)
      (bernoulliMeasure true false p) := fun i ↦ measurePreserving_eval_infinitePi _ i
  have hint : ∀ i, Integrable (fun ω : ℕ → Bool ↦ bitReal (ω i)) (coinMeasure p) := fun i ↦
    (hmp i).integrable_comp_of_integrable (integrable_bernoulliMeasure true false p bitReal)
  have hmean : ∫ ω, bitReal (ω 0) ∂coinMeasure p = p := by
    have h := integral_map (μ := coinMeasure p) (hmp 0).measurable.aemeasurable (f := bitReal)
      hbit.aestronglyMeasurable
    rw [(hmp 0).map_eq, integral_bernoulliMeasure] at h
    simpa [bitReal] using h.symm
  have h := strong_law_ae_real (μ := coinMeasure p) (fun i ω ↦ bitReal (ω i)) (hint 0) ?_ ?_
  · rw [hmean] at h
    exact h
  · intro i j hij
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure true false p)
      (X := fun _ ↦ bitReal) fun _ ↦ hbit).indepFun hij
  · intro i
    refine ⟨(hint i).aemeasurable, (hint 0).aemeasurable, ?_⟩
    have h1 : ∀ j, (coinMeasure p).map (fun ω ↦ bitReal (ω j)) =
        (bernoulliMeasure true false p).map bitReal := by
      intro j
      rw [← (hmp j).map_eq, Measure.map_map hbit (hmp j).measurable]
      rfl
    rw [h1, h1]

theorem measurableSet_hasFrequency (p : ℝ) : MeasurableSet {ω | HasFrequency ω p} := by
  have hbit : Measurable bitReal := measurable_of_countable _
  refine measurableSet_tendsto (𝓝 p) fun n ↦ ?_
  exact (Finset.measurable_sum _ fun i _ ↦ hbit.comp (measurable_pi_apply i)).div_const _

/-- The sets `A_p` are Borel subsets of the line. -/
theorem measurableSet_frequencySet (p : ℝ) : MeasurableSet (frequencySet p) := by
  have hE := eventuallyConstant_countable
  have hsplit : frequencySet p =
      binaryValue '' ({ω | HasFrequency ω p} \ eventuallyConstant) ∪
        binaryValue '' ({ω | HasFrequency ω p} ∩ eventuallyConstant) := by
    rw [← Set.image_union, Set.sdiff_union_inter]
    rfl
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · refine ((measurableSet_hasFrequency p).diff hE.measurableSet).image_of_measurable_injOn
      measurable_binaryValue fun ω hω η _ h ↦ ?_
    exact claim_4_1_1_injective_off_countable.2 ω η hω.2 h
  · exact ((hE.mono Set.inter_subset_right).image _).measurableSet

/-- **`λ_p` is concentrated on `A_p`** (Gilboa, p. 26), for every `p` in `[0, 1]`. -/
theorem claim_4_1_2_concentrated (p : unitInterval) :
    coinValueMeasure p (frequencySet p) = 1 := by
  have := coinValueMeasure_isProbability p
  refine le_antisymm prob_le_one ?_
  rw [coinValueMeasure, Measure.map_apply measurable_binaryValue (measurableSet_frequencySet p)]
  have h : coinMeasure p {ω | HasFrequency ω p} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_hasFrequency p)).1
      (claim_4_1_2_law_of_large_numbers p)
  rw [← h]
  exact measure_mono fun ω hω ↦ ⟨ω, hω, rfl⟩

/-- **`λ_p (A_q) = 0` for `q ≠ p`** (Gilboa, p. 26). This holds for all `p` and `q`, the end points
included, although the sets `A_0` and `A_1` are not disjoint. -/
theorem claim_4_1_2_other_frequencies (p : unitInterval) {q : ℝ} (hq : q ≠ p) :
    coinValueMeasure p (frequencySet q) = 0 := by
  rw [coinValueMeasure, Measure.map_apply measurable_binaryValue (measurableSet_frequencySet q)]
  have hfreq : ∀ᵐ ω ∂coinMeasure p, HasFrequency ω p := claim_4_1_2_law_of_large_numbers p
  rcases eq_or_lt_of_le p.2.1 with h0 | h0
  · have hp : p = 0 := Subtype.ext h0.symm
    subst hp
    have hconst : ∀ᵐ ω ∂coinMeasure 0, ω = fun _ ↦ false := by
      simp [coinMeasure, ae_dirac_eq]
    refine measure_mono_null ?_ (hconst : coinMeasure 0 {ω | ¬ ω = fun _ ↦ false} = 0)
    rintro ω ⟨η, hη, hηω⟩ rfl
    rw [(binaryValue_eq_zero_iff _).2 fun _ ↦ rfl, binaryValue_eq_zero_iff] at hηω
    refine hq (hη.unique ?_)
    rw [show η = fun _ ↦ false from funext hηω]
    simpa [bitReal] using hasFrequency_const false
  rcases eq_or_lt_of_le p.2.2 with h1 | h1
  · have hp : p = 1 := Subtype.ext h1
    subst hp
    have hconst : ∀ᵐ ω ∂coinMeasure 1, ω = fun _ ↦ true := by
      simp [coinMeasure, ae_dirac_eq]
    refine measure_mono_null ?_ (hconst : coinMeasure 1 {ω | ¬ ω = fun _ ↦ true} = 0)
    rintro ω ⟨η, hη, hηω⟩ rfl
    rw [(binaryValue_eq_one_iff _).2 fun _ ↦ rfl, binaryValue_eq_one_iff] at hηω
    refine hq (hη.unique ?_)
    rw [show η = fun _ ↦ true from funext hηω]
    simpa [bitReal] using hasFrequency_const true
  · refine measure_mono_null (t := {ω | ¬ HasFrequency ω p} ∪ eventuallyConstant) ?_
      (measure_union_null hfreq (coinMeasure_eventuallyConstant p h0 h1))
    rintro ω ⟨η, hη, hηω⟩
    by_cases hω : ω ∈ eventuallyConstant
    · exact Or.inr hω
    · left
      intro hωp
      have := claim_4_1_1_injective_off_countable.2 ω η hω hηω.symm
      subst this
      exact hq (hη.unique hωp)

/-- **Mutually singular beliefs** (Gilboa, pp. 26-27). Coins with different parameters induce
mutually singular measures on `[0, 1]`: a continuum of pairwise incompatible conjectures. -/
theorem claim_4_1_2_mutually_singular {p q : unitInterval} (hpq : p ≠ q) :
    coinValueMeasure p ⟂ₘ coinValueMeasure q := by
  have := coinValueMeasure_isProbability q
  refine ⟨frequencySet q, measurableSet_frequencySet q, claim_4_1_2_other_frequencies p ?_, ?_⟩
  · exact fun h ↦ hpq (Subtype.ext h.symm)
  · exact (prob_compl_eq_zero_iff (measurableSet_frequencySet q)).2 (claim_4_1_2_concentrated q)

/-- A continuum of different candidates for "the natural probability on `[0, 1]`" (Gilboa,
p. 26). -/
theorem claim_4_1_2_continuum_of_measures :
    Function.Injective coinValueMeasure ∧
      Cardinal.mk (Set.range coinValueMeasure) = Cardinal.continuum := by
  have hinj : Function.Injective coinValueMeasure := by
    intro p q h
    by_contra hpq
    have h1 := claim_4_1_2_other_frequencies p (q := q) fun h ↦ hpq (Subtype.ext h.symm)
    rw [h, claim_4_1_2_concentrated q] at h1
    exact one_ne_zero h1
  refine ⟨hinj, ?_⟩
  rw [Cardinal.mk_range_eq _ hinj]
  exact Cardinal.mk_Icc_real zero_lt_one

/-- **The choice of a prior is irreversible** (Gilboa, p. 26). Whatever event `E` is observed, the
Bayesian update of `λ_p` gives probability zero to the numbers with limit frequency `q ≠ p`, though
that event has probability one under `λ_q`. -/
theorem claim_4_1_2_irreversible (p q : unitInterval) (hq : q ≠ p) (E : Set ℝ) :
    cond (coinValueMeasure p) E (frequencySet q) = 0 ∧
      coinValueMeasure q (frequencySet q) = 1 :=
  ⟨cond_absolutelyContinuous (claim_4_1_2_other_frequencies p fun h ↦ hq (Subtype.ext h)),
    claim_4_1_2_concentrated q⟩

end Gilboa.StatesEvidence
