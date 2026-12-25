/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.ExpectedSufficiency
import StrzaleckiStochasticRisk.AdditiveExpectedUtility

/-!
# The realized preference of an additive random expected utility

Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 57-58), Table 4.1, rows 1, 4 and 5: in an
i.i.d. additive random expected utility the realized utility represents, with probability one, a
preference that violates the vNM Independence axiom, and that is not monotone with respect to the
concave order or first-order stochastic dominance.

The book considers two lotteries with the same expected utility and uses an exact law of large
numbers for a continuum of mixtures, or a grid of mixtures. With two prizes and a nonconstant `v`
different lotteries never have the same expected utility. Here a sequence of pairs of mixtures is
used whose expected utilities come close to each other (`exists_reversal`): the shocks of different
pairs are independent, and in every pair the better lottery loses with probability at least `1/4`.
This works for every `v` as soon as there are two prizes.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent pairs: if each event has probability at most `c`, then the first `N` events occur
together with probability at most `c ^ N`. -/
theorem real_forall_lt_le {f : ℕ × Bool → Ω → ℝ} (hind : iIndepFun f P)
    (hf : ∀ k, Measurable (f k)) (d : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n, P.real {ω | f (n, false) ω - f (n, true) ω ≤ d n} ≤ c) (N : ℕ) :
    P.real {ω | ∀ n < N, f (n, false) ω - f (n, true) ω ≤ d n} ≤ c ^ N := by
  classical
  have := hind.isProbabilityMeasure
  induction N with
  | zero => simp
  | succ N ih =>
    let S : Finset (ℕ × Bool) := Finset.range N ×ˢ Finset.univ
    let T : Finset (ℕ × Bool) := {N} ×ˢ Finset.univ
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      rintro ⟨n, b⟩ h1 h2
      have h3 := Finset.mem_range.1 (Finset.mem_product.1 h1).1
      have h4 := Finset.mem_singleton.1 (Finset.mem_product.1 h2).1
      simp only at h3 h4
      omega
    have hS : ∀ n < N, ∀ b, (n, b) ∈ S := fun n hn b =>
      Finset.mem_product.2 ⟨Finset.mem_range.2 hn, Finset.mem_univ b⟩
    have hT : ∀ b, (N, b) ∈ T := fun b =>
      Finset.mem_product.2 ⟨Finset.mem_singleton_self N, Finset.mem_univ b⟩
    let A : Set (S → ℝ) := {g | ∀ n, ∀ hn : n < N,
      g ⟨(n, false), hS n hn false⟩ - g ⟨(n, true), hS n hn true⟩ ≤ d n}
    let B : Set (T → ℝ) := {g | g ⟨(N, false), hT false⟩ - g ⟨(N, true), hT true⟩ ≤ d N}
    have hA : MeasurableSet A := by
      simp only [A, Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn =>
        measurableSet_le (by fun_prop) measurable_const
    have hB : MeasurableSet B :=
      measurableSet_le (by fun_prop) measurable_const
    have h1 := (hind.indepFun_finset S T hST hf).measure_inter_preimage_eq_mul A B hA hB
    have e : {ω | ∀ n < N + 1, f (n, false) ω - f (n, true) ω ≤ d n} =
        (fun ω (i : S) => f i ω) ⁻¹' A ∩ (fun ω (i : T) => f i ω) ⁻¹' B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, A, B]
      constructor
      · exact fun h => ⟨fun n hn => h n (by omega), h N (by omega)⟩
      · rintro ⟨h2, h3⟩ n hn
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h4 | rfl
        exacts [h2 n h4, h3]
    rw [e, measureReal_def, h1, ENNReal.toReal_mul, pow_succ]
    exact mul_le_mul ih (h N) measureReal_nonneg (pow_nonneg hc N)

/-- Mixing with a third lottery preserves the order of expected utilities. -/
theorem EU_mix_mono {Z : Type*} {u : Z → ℝ} {p q : Lottery Z} (h : EU u q ≤ EU u p)
    (a : unitInterval) (r : Lottery Z) : EU u (mix a q r) ≤ EU u (mix a p r) := by
  rw [EU_mix, EU_mix, add_le_add_iff_right]
  exact mul_le_mul_of_nonneg_left h a.2.1

variable {Z : Type u} {v : Z → ℝ} {ε : Ω → Lottery Z → ℝ} {ν : Measure ℝ} {ρ : SCF (Lottery Z)}

/-- **The better of two lotteries loses infinitely often, whatever the utility `v` is**: for two
different lotteries `b` and `c` there are weights `a n ∈ (0, 1)` such that with probability one the
mixture of `b` with `b/2 + c/2` is worse than the same mixture of `c` for some `n`. -/
theorem IIDAREURep.exists_reversal (h : IIDAREURep P v ε ν ρ) {b c : Lottery Z} (hbc : b ≠ c) :
    ∃ a : ℕ → unitInterval, (∀ n, 0 < (a n : ℝ) ∧ (a n : ℝ) < 1) ∧
      ∀ᵐ ω ∂P, ∃ n, EU v (mix (a n) b (mix CE.StochasticChoice.half b c)) +
          ε ω (mix (a n) b (mix CE.StochasticChoice.half b c)) <
        EU v (mix (a n) c (mix CE.StochasticChoice.half b c)) +
          ε ω (mix (a n) c (mix CE.StochasticChoice.half b c)) := by
  classical
  have := h.isProbabilityMeasure b
  have := h.nullSingletonClass b
  have := h.aru.ru.isProb
  set r := mix CE.StochasticChoice.half b c with hr
  have hc2 : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  -- a neighborhood of zero where the gap probability is at most 3/4
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → gap ν t < 3 / 4 := by
    have h1 := (continuous_gap ν).tendsto 0
    rw [gap_zero] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
      (h1.eventually (eventually_lt_nhds (show (1 / 2 : ℝ) < 3 / 4 by norm_num)))
    exact ⟨δ, hδ, fun t ht => h2 (by rwa [Real.dist_eq, sub_zero])⟩
  set D := EU v b - EU v c with hD
  set K := δ / (δ + |D|) with hK
  have hden : 0 < δ + |D| := by positivity
  have hK0 : 0 < K := div_pos hδ hden
  have hK1 : K ≤ 1 := by
    rw [hK, div_le_one hden]
    linarith [abs_nonneg D]
  have hn2 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  have hlt : ∀ n : ℕ, K / ((n : ℝ) + 2) < 1 := fun n => by
    rw [div_lt_one (hn2 n)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let a : ℕ → unitInterval := fun n => ⟨K / ((n : ℝ) + 2), (div_pos hK0 (hn2 n)).le, (hlt n).le⟩
  have ha : ∀ n, (a n : ℝ) = K / ((n : ℝ) + 2) := fun n => rfl
  have ha0 : ∀ n, 0 < (a n : ℝ) := fun n => div_pos hK0 (hn2 n)
  have hainj : ∀ n m, (a n : ℝ) = a m → n = m := fun n m e => by
    rw [ha, ha, div_eq_div_iff (hn2 n).ne' (hn2 m).ne'] at e
    have := mul_left_cancel₀ hK0.ne' e
    exact_mod_cast (by linarith : (n : ℝ) = m)
  -- the family of lotteries lies on the segment between `b` and `c`
  let g : ℕ × Bool → Lottery Z := fun k => mix (a k.1) (if k.2 then b else c) r
  obtain ⟨z, hz⟩ : ∃ z, b.weights z ≠ c.weights z := by
    by_contra hn
    push Not at hn
    exact hbc (lottery_ext hn)
  have hw : ∀ k : ℕ × Bool, (g k).weights z = (b.weights z + c.weights z) / 2 +
      (if k.2 then (a k.1 : ℝ) else -(a k.1 : ℝ)) * ((b.weights z - c.weights z) / 2) := by
    rintro ⟨n, s⟩
    simp only [g, mix_weights, hr, hc2]
    cases s <;> simp <;> ring
  have hg : Function.Injective g := by
    rintro ⟨n, s⟩ ⟨m, t⟩ e
    have h1 := congrArg (fun p : Lottery Z => p.weights z) e
    simp only [hw] at h1
    have h2 := mul_right_cancel₀ (div_ne_zero (sub_ne_zero.2 hz) two_ne_zero)
      (add_left_cancel h1)
    have h3 := ha0 n
    have h4 := ha0 m
    cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2
    · rw [hainj n m (by linarith)]
    · linarith
    · linarith
    · rw [hainj n m h2]
  have hind : iIndepFun (fun (k : ℕ × Bool) ω => ε ω (g k)) P := h.indep.precomp hg
  have hd : ∀ n, EU v (g (n, true)) - EU v (g (n, false)) = a n * D := fun n => by
    simp only [g, EU_mix, hD]
    simp
    ring
  have hsmall : ∀ n, gap ν (a n * D) ≤ 3 / 4 := fun n => by
    refine (hδ' _ ?_).le
    rw [abs_mul, abs_of_pos (ha0 n)]
    have h1 : (a n : ℝ) ≤ K / 2 := by
      rw [ha]
      exact div_le_div_of_nonneg_left hK0.le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : K * |D| < δ := by
      rw [hK, div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg D]
    nlinarith [abs_nonneg D, mul_le_mul_of_nonneg_right h1 (abs_nonneg D)]
  have hev : ∀ n, P.real {ω | ε ω (g (n, false)) - ε ω (g (n, true)) ≤ a n * D} ≤ 3 / 4 := by
    intro n
    have hne : g (n, true) ≠ g (n, false) := fun e => by simpa using hg e
    refine le_of_eq_of_le ?_ (hsmall n)
    rw [gap, ← h.map_pair hne, map_measureReal_apply ((h.measurable_shock _).prodMk
      (h.measurable_shock _)) (measurableSet_gap _)]
    rfl
  have hbound := real_forall_lt_le hind (fun k => h.measurable_shock (g k)) (fun n => a n * D)
    (by norm_num) hev
  have hnull : P {ω | ∀ n, ε ω (g (n, false)) - ε ω (g (n, true)) ≤ a n * D} = 0 := by
    have h1 : P.real {ω | ∀ n, ε ω (g (n, false)) - ε ω (g (n, true)) ≤ a n * D} ≤ 0 := by
      refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)) fun N => ?_
      refine le_trans (measureReal_mono ?_) (hbound N)
      exact fun ω hω n _ => hω n
    have h2 := le_antisymm h1 measureReal_nonneg
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h2
  refine ⟨a, fun n => ⟨ha0 n, hlt n⟩, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  simp only [not_forall, not_le] at hω
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, ?_⟩
  rw [← hd] at hn
  change EU v (g (n, true)) + ε ω (g (n, true)) < EU v (g (n, false)) + ε ω (g (n, false))
  linarith

/-- **The realized preference of an i.i.d. AREU violates Independence with probability one**
(Strzalecki, pp. 52-53, 57 and Table 4.1, row 1), for every `v`, if there are two prizes. -/
theorem claim_4_6_realized_not_independent [Nontrivial Z] (h : IIDAREURep P v ε ν ρ) :
    ∀ᵐ ω ∂P, ¬ VNMIndependence fun p q : Lottery Z => EU v q + ε ω q ≤ EU v p + ε ω p := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  have hne : pointMass x ≠ pointMass y := pointMass_injective.ne hxy
  obtain ⟨a, ha, h1⟩ := h.exists_reversal hne
  obtain ⟨b, hb, h2⟩ := h.exists_reversal hne.symm
  filter_upwards [h1, h2] with ω ⟨n, hn⟩ ⟨m, hm⟩ hI
  rcases le_total (EU v (pointMass y) + ε ω (pointMass y))
    (EU v (pointMass x) + ε ω (pointMass x)) with h3 | h3
  · exact absurd ((hI (a n) (ha n).1 (ha n).2 _ _ _).1 h3) (not_le.2 hn)
  · exact absurd ((hI (b m) (hb m).1 (hb m).2 _ _ _).1 h3) (not_le.2 hm)

/-- **In an i.i.d. AREU the realized preference is an expected utility preference with probability
zero** (Strzalecki, p. 57 and Table 4.1, row 1), for every `v`, if there are two prizes. -/
theorem claim_4_6_realized_not_eu [Nontrivial Z] (h : IIDAREURep P v ε ν ρ) :
    ∀ᵐ ω ∂P, ¬ HasEURep fun p q : Lottery Z => EU v q + ε ω q ≤ EU v p + ε ω p := by
  filter_upwards [claim_4_6_realized_not_independent h] with ω hω ⟨u, hu⟩
  exact hω hu.vnmIndependence

/-! ### Stochastic dominance -/

variable {S : Set ℝ} {w : S → ℝ} {η : Ω → Lottery S → ℝ} {τ : SCF (Lottery S)}

/-- **The realized preference of an i.i.d. AREU violates monotonicity in the concave order with
probability one** (Strzalecki, p. 58, Table 4.1, row 5): there are lotteries `p ≥_cv q` with
`U(p) < U(q)`, for every `v`, if one prize is strictly between two others. -/
theorem claim_4_6_realized_not_cv_monotone (h : IIDAREURep P w η ν τ)
    (h3 : ∃ x m y : S, (x : ℝ) < m ∧ (m : ℝ) < y) :
    ∀ᵐ ω ∂P, ∃ p q : Lottery S, ConcaveOrder p q ∧ EU w p + η ω p < EU w q + η ω q := by
  obtain ⟨x, m, y, hxm, hmy⟩ := h3
  have hxy : (0 : ℝ) < y - x := by linarith
  let t : unitInterval := ⟨(y - m) / (y - x), div_nonneg (by linarith) hxy.le, by
    rw [div_le_one hxy]
    linarith⟩
  have ht : (t : ℝ) = (y - m) / (y - x) := rfl
  have ht0 : 0 < (t : ℝ) := div_pos (by linarith) hxy
  have ht1 : (t : ℝ) < 1 := by
    rw [ht, div_lt_one hxy]
    linarith
  have hm : (m : ℝ) = t * x + (1 - t) * y := by
    rw [ht]
    field_simp
    ring
  have hcv : ConcaveOrder (pointMass m) (mix t (pointMass x) (pointMass y)) := fun u hu => by
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass]
    exact hu x y m t ht0 ht1 hm
  have hne : pointMass m ≠ mix t (pointMass x) (pointMass y) := fun e => by
    have h1 := congrArg (EU fun z : S => ((z : ℝ) - m) ^ 2) e
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, sub_self] at h1
    have h2 : 0 < (t : ℝ) * ((x : ℝ) - m) ^ 2 :=
      mul_pos ht0 (sq_pos_of_neg (by linarith))
    have h3 : 0 ≤ (1 - (t : ℝ)) * ((y : ℝ) - m) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    norm_num at h1
    linarith
  obtain ⟨a, ha, h1⟩ := h.exists_reversal hne
  filter_upwards [h1] with ω ⟨n, hn⟩
  exact ⟨_, _, fun u hu => EU_mix_mono (hcv u hu) _ _, hn⟩

/-- **The realized preference of an i.i.d. AREU also violates monotonicity in first-order
stochastic dominance with probability one**, if there are two prizes. The entry of Table 4.1, row 4
(Strzalecki, p. 58) is about one given pair of lotteries (`claim_4_6_fosd_areu`). -/
theorem claim_4_6_realized_not_fosd_monotone [Nontrivial S] (h : IIDAREURep P w η ν τ) :
    ∀ᵐ ω ∂P, ∃ p q : Lottery S, FOSD p q ∧ EU w p + η ω p < EU w q + η ω q := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : S, x < y := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    rcases lt_or_gt_of_ne hxy with h | h
    exacts [⟨x, y, h⟩, ⟨y, x, h⟩]
  obtain ⟨a, ha, h1⟩ := h.exists_reversal (pointMass_injective.ne hxy.ne')
  filter_upwards [h1] with ω ⟨n, hn⟩
  refine ⟨_, _, fun u hu => EU_mix_mono ?_ _ _, hn⟩
  rw [EU_pointMass, EU_pointMass]
  exact hu hxy.le

end Strzalecki.StochasticRisk
