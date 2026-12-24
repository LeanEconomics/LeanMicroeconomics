/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.TwoUnitPayoff

/-!
# Payoffs in the discriminatory auction

Krishna, *Auction Theory*, §13.5 (pp. 196-197).

* `discriminatory_payoff_le_units`, `le_discriminatory_payoff_units`,
  `discriminatory_payoff_eq_units`: the payoff is a sum of the contributions of the units; the
  contribution of unit `k` is `x_k - b_k` if the bid `b_k` defeats the competing bid `c_{K-k+1}`.
* `claim_13_discriminatory_truthful`: winning a unit with a bid equal to its value is no gain.
* `claim_13_discriminatory_units`: the expected payoff for any numbers of units and bidders.
* `equation_13_7`: the two forms of the expected payoff for two units.
* `claim_13_optimal_convex`: if a bid vector is optimal for the value vectors `x` and `z`, it is
  optimal for all convex combinations of them.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

/-! ### The contribution of a unit -/

/-- The contribution of a unit with the value `x` in a discriminatory auction if the bid for it is
`b`, the bid to be defeated is `c`, and there is no tie. -/
noncomputable def bidGain (x b c : ℝ) : ℝ := if c < b then x - b else 0

omit [Nontrivial ι] in
/-- A bidder who wins `n` units with the bids `b` gets `∑_{k ≤ n} (x_k - b_k)`. -/
theorem discriminatory_payoff_eq (b : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) :
    (discriminatory ι K).payoff b i (totalValue x) =
      tieAverage b fun S => totalValue (fun k => x k - b i k) (units S i) :=
  tieAverage_congr fun S _ => totalValue_sub_totalValue x (b i) (units S i)

/-- The payoff is at most the sum of the contributions of the units if every tie is resolved in
favour of the bidder. -/
theorem discriminatory_payoff_le_units {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (i : ι)
    (x : Fin K → ℝ) : (discriminatory ι K).payoff b i (totalValue x) ≤
      ∑ l : Fin K, (bidGain (x l) (b i l) (competing b i (Fin.rev l)) +
        unitTie (x l) (b i l) (competing b i (Fin.rev l))) := by
  rw [discriminatory_payoff_eq]
  refine tieAverage_le fun S hS => Finset.sum_le_sum fun l _ => ?_
  unfold bidGain unitTie
  by_cases h : (l : ℕ) < units S i
  · rcases (hS.competing_le hb h).lt_or_eq with h1 | h1
    · simp only [h, h1, h1.ne, ↓reduceIte, add_zero, le_refl]
    · simp only [h, h1, lt_irrefl, ↓reduceIte, zero_add]
      exact le_max_left _ _
  · rcases (hS.le_competing hb (not_lt.1 h)).lt_or_eq with h1 | h1
    · simp only [h, not_lt.2 h1.le, h1.ne', ↓reduceIte, add_zero, le_refl]
    · simp only [h, h1, lt_irrefl, ↓reduceIte, zero_add]
      exact le_max_right _ _

/-- The payoff is at least the sum of the contributions of the units without ties, if no bid that is
part of a tie exceeds the value of its unit. -/
theorem le_discriminatory_payoff_units {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (i : ι)
    {x : Fin K → ℝ} (h : ∀ l, competing b i (Fin.rev l) = b i l → b i l ≤ x l) :
    ∑ l : Fin K, bidGain (x l) (b i l) (competing b i (Fin.rev l)) ≤
      (discriminatory ι K).payoff b i (totalValue x) := by
  rw [discriminatory_payoff_eq]
  refine le_tieAverage fun S hS => Finset.sum_le_sum fun l _ => ?_
  unfold bidGain
  by_cases h' : (l : ℕ) < units S i
  · rcases (hS.competing_le hb h').lt_or_eq with h1 | h1
    · simp only [h', h1, ↓reduceIte, le_refl]
    · simp only [h', h1, lt_irrefl, ↓reduceIte]
      exact sub_nonneg.2 (h l h1)
  · simp only [h', not_lt.2 (hS.le_competing hb (not_lt.1 h')), ↓reduceIte, le_refl]

/-- The payoff if there are no ties. -/
theorem discriminatory_payoff_eq_units {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (i : ι)
    (x : Fin K → ℝ) (h : ∀ l, competing b i (Fin.rev l) ≠ b i l) :
    (discriminatory ι K).payoff b i (totalValue x) =
      ∑ l : Fin K, bidGain (x l) (b i l) (competing b i (Fin.rev l)) := by
  refine le_antisymm ((discriminatory_payoff_le_units hb i x).trans_eq
    (Finset.sum_congr rfl fun l _ => ?_))
    (le_discriminatory_payoff_units hb i fun l hl => absurd hl (h l))
  rw [unitTie, ite_eq_right (h l), add_zero]

omit [Nontrivial ι] in
/-- **p. 196** (Krishna): "to bid `b_k = x_k` would ensure only that there is no gain from winning
the `k`th object": if the bids for some units are equal to their values, these units do not add
anything to the payoff, whatever the other bids are. -/
theorem claim_13_discriminatory_truthful (b : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) :
    (discriminatory ι K).payoff b i (totalValue x) = tieAverage b fun S =>
      ∑ k ∈ Finset.univ.filter fun k => b i k ≠ x k,
        if (k : ℕ) < units S i then x k - b i k else 0 := by
  rw [discriminatory_payoff_eq]
  refine tieAverage_congr fun S _ => ?_
  refine (Finset.sum_filter_of_ne (p := fun k => b i k ≠ x k) fun k _ hk h => hk ?_).symm
  change (if (k : ℕ) < units S i then x k - b i k else 0) = 0
  rw [h, sub_self, ite_self]

/-! ### Expected payoffs -/

theorem measurable_bidGain {Ω : Type*} [MeasurableSpace Ω] {c : Ω → ℝ} (hc : Measurable c)
    (x b : ℝ) : Measurable fun w => bidGain x b (c w) :=
  Measurable.ite (measurableSet_lt hc measurable_const) measurable_const measurable_const

theorem integral_bidGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → ℝ} (hc : Measurable c) (x b : ℝ) : Integrable (fun w => bidGain x b (c w)) P ∧
      ∫ w, bidGain x b (c w) ∂P = P.real {w | c w < b} * (x - b) := by
  have hm : MeasurableSet {w | c w < b} := measurableSet_lt hc measurable_const
  have h : (fun w => bidGain x b (c w)) = {w | c w < b}.indicator fun _ => x - b := by
    funext w
    by_cases h : c w < b
    · rw [Set.indicator_of_mem (show w ∈ {w | c w < b} from h), bidGain, ite_eq_left h]
    · rw [Set.indicator_of_notMem (show w ∉ {w | c w < b} from h), bidGain, ite_eq_right h]
  rw [h, integral_indicator_const _ hm, smul_eq_mul]
  exact ⟨(integrable_const _).indicator hm, rfl⟩

theorem integral_unitTie {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → ℝ} (hc : Measurable c) (x b : ℝ) : Integrable (fun w => unitTie x b (c w)) P ∧
      ∫ w, unitTie x b (c w) ∂P = P.real {w | c w = b} * max (x - b) 0 := by
  have hm : MeasurableSet {w | c w = b} := hc (measurableSet_singleton b)
  have h : (fun w => unitTie x b (c w)) = {w | c w = b}.indicator fun _ => max (x - b) 0 := by
    funext w
    by_cases h : c w = b
    · rw [Set.indicator_of_mem (show w ∈ {w | c w = b} from h), unitTie, ite_eq_left h]
    · rw [Set.indicator_of_notMem (show w ∉ {w | c w = b} from h), unitTie, ite_eq_right h]
  rw [h, integral_indicator_const _ hm, smul_eq_mul]
  exact ⟨(integrable_const _).indicator hm, rfl⟩

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K}
  {β : ∀ i, X i → BidVec K}

omit [∀ (i : ι), MeasurableSingletonClass (X i)] in
/-- A bidder's payoff in a discriminatory auction is bounded in terms of his values and bids. -/
theorem integrable_discriminatory_payoff (hβ : ∀ i, Measurable (β i)) (i : ι) (v a : BidVec K) :
    Integrable (fun x => (discriminatory ι K).payoff (bidsWith (playAt β x) i a) i
      (totalValue v.1)) (Measure.pi μ) := by
  have h1 : ∀ n, Measurable fun _ : ∀ j, X j => totalValue v.1 n := fun n => measurable_const
  have h2 := discriminatory_isMeasurable.payoff i (measurable_bidsWith hβ i a) h1
  refine Integrable.of_bound h2.aestronglyMeasurable (∑ k, (v.1 k + a.1 k))
      (Filter.Eventually.of_forall fun x => ?_)
  rw [discriminatory_payoff_eq, bidsWith_self, Real.norm_eq_abs]
  refine abs_tieAverage_le fun S _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => ?_)
  have h1 := v.2.2 k
  have h2 := a.2.2 k
  split_ifs
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [abs_zero]; linarith

/-- **p. 197** (Krishna), for any numbers of units and bidders: suppose that a bidder of type `t`
submits the bids `a`, and that almost surely there are no ties. Then his expected payoff in the
discriminatory auction is `∑_k P(c_{K-k+1} < a_k) (x_k - a_k)`. (Units are numbered from `0` in the
formal statement.) -/
theorem claim_13_discriminatory_units (hval : ∀ i, Measurable (val i))
    (hβ : ∀ i, Measurable (β i)) (i : ι) (t : X i) (a : BidVec K)
    (hties : ∀ᵐ x ∂(Measure.pi μ), ∀ l, rivalBid β i (Fin.rev l) x ≠ a.1 l) :
    ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i t a =
      ∑ l : Fin K, (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x < a.1 l} *
        ((val i t).1 l - a.1 l) := by
  rw [interim_eq_integral discriminatory_isMeasurable μ hval hβ]
  have h1 := fun l : Fin K => integral_bidGain (P := Measure.pi μ)
    (measurable_rivalBid hβ i (Fin.rev l)) ((val i t).1 l) (a.1 l)
  have h2 : ∀ᵐ x ∂(Measure.pi μ), (discriminatory ι K).payoff (bidsWith (playAt β x) i a) i
      (totalValue (val i t).1) = ∑ l : Fin K, bidGain ((val i t).1 l) (a.1 l)
        (rivalBid β i (Fin.rev l) x) := by
    filter_upwards [hties] with x hx
    rw [discriminatory_payoff_eq_units (bidsWith_antitone _ i a) i _ fun l => by
      rw [competing_bidsWith, bidsWith_self]; exact hx l]
    exact Finset.sum_congr rfl fun l _ => by rw [competing_bidsWith, bidsWith_self]
  rw [integral_congr_ae h2, integral_finsetSum _ fun l _ => (h1 l).1]
  exact Finset.sum_congr rfl fun l _ => (h1 l).2

variable {val₂ : ∀ i, X i → BidVec 2} {β₂ : ∀ i, X i → BidVec 2}

/-- **(13.7)** (Krishna, p. 197): with two units and without ties, a bidder with the values
`(x_1, x_2)` and the bids `(b_1, b_2)` expects
`H_1(b_2) (x_1 + x_2 - b_1 - b_2) + (H_2(b_1) - H_1(b_2)) (x_1 - b_1)`, which is equal to
`H_2(b_1) (x_1 - b_1) + H_1(b_2) (x_2 - b_2)`. Here `H_1` and `H_2` are the distribution functions
of the higher and of the lower competing bid. There may be any number of rivals. -/
theorem equation_13_7 (hval : ∀ i, Measurable (val₂ i)) (hβ : ∀ i, Measurable (β₂ i))
    (i : ι) (t : X i) (a : BidVec 2)
    (hties : ∀ᵐ x ∂(Measure.pi μ), rivalBid β₂ i 0 x ≠ a.1 1 ∧ rivalBid β₂ i 1 x ≠ a.1 0) :
    let H := fun (k : Fin 2) (z : ℝ) => (Measure.pi μ).real {x | rivalBid β₂ i k x ≤ z}
    ((discriminatory ι 2).privateGame (SignalStructure.indep μ) val₂).interim β₂ i t a =
        H 0 (a.1 1) * ((val₂ i t).1 0 + (val₂ i t).1 1 - a.1 0 - a.1 1) +
          (H 1 (a.1 0) - H 0 (a.1 1)) * ((val₂ i t).1 0 - a.1 0) ∧
      H 0 (a.1 1) * ((val₂ i t).1 0 + (val₂ i t).1 1 - a.1 0 - a.1 1) +
          (H 1 (a.1 0) - H 0 (a.1 1)) * ((val₂ i t).1 0 - a.1 0) =
        H 1 (a.1 0) * ((val₂ i t).1 0 - a.1 0) + H 0 (a.1 1) * ((val₂ i t).1 1 - a.1 1) := by
  intro H
  have h1 : (Measure.pi μ).real {x | rivalBid β₂ i 1 x < a.1 0} = H 1 (a.1 0) :=
    measureReal_congr (by
      filter_upwards [hties] with x hx
      exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hx.2⟩)
  have h2 : (Measure.pi μ).real {x | rivalBid β₂ i 0 x < a.1 1} = H 0 (a.1 1) :=
    measureReal_congr (by
      filter_upwards [hties] with x hx
      exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hx.1⟩)
  refine ⟨?_, by ring⟩
  rw [claim_13_discriminatory_units μ hval hβ i t a (by
    filter_upwards [hties] with x hx
    exact Fin.forall_fin_two.2 ⟨hx.2, hx.1⟩), Fin.sum_univ_two]
  change (Measure.pi μ).real {x | rivalBid β₂ i 1 x < a.1 0} * _ +
    (Measure.pi μ).real {x | rivalBid β₂ i 0 x < a.1 1} * _ = _
  rw [h1, h2]
  ring

/-- **p. 197** (Krishna): the region where bidder `i` wins both units, and the region where he wins
exactly one. -/
theorem claim_13_discriminatory_regions (b : ι → Fin 2 → ℝ) (hb : ∀ j, Antitone (b j)) (i : ι)
    (h1 : competing b i 0 ≠ b i 1) (h2 : competing b i 1 ≠ b i 0) {S : Finset (ι × Fin 2)}
    (hS : IsWinning b S) : (units S i = 2 ↔ competing b i 0 < b i 1) ∧
      (units S i = 1 ↔ competing b i 1 < b i 0 ∧ b i 1 < competing b i 0) := by
  have hu := units_le S i
  have e0 := fun h => hS.competing_le hb (i := i) (k := 0) h
  have e1 := fun h => hS.competing_le hb (i := i) (k := 1) h
  have l0 := fun h => hS.le_competing hb (i := i) (k := 0) h
  have l1 := fun h => hS.le_competing hb (i := i) (k := 1) h
  change 0 < units S i → competing b i 1 ≤ b i 0 at e0
  change 1 < units S i → competing b i 0 ≤ b i 1 at e1
  change units S i ≤ 0 → b i 0 ≤ competing b i 1 at l0
  change units S i ≤ 1 → b i 1 ≤ competing b i 0 at l1
  refine ⟨⟨fun h => (e1 (by omega)).lt_of_ne h1, fun h => ?_⟩,
    ⟨fun h => ⟨(e0 (by omega)).lt_of_ne h2, (l1 (by omega)).lt_of_ne h1.symm⟩, fun h => ?_⟩⟩
  · by_contra h'
    exact absurd h (not_lt.2 (l1 (by omega)))
  · by_contra h'
    rcases Nat.lt_or_ge (units S i) 1 with h3 | h3
    · exact absurd h.1 (not_lt.2 (l0 (by omega)))
    · exact absurd h.2 (not_lt.2 (e1 (by omega)))

/-! ### Convexity -/

omit [Fintype ι] [Nontrivial ι] in
theorem totalValue_combination (x z : Fin K → ℝ) (r s : ℝ) (n : ℕ) :
    totalValue (fun k => r * x k + s * z k) n = r * totalValue x n + s * totalValue z n := by
  unfold totalValue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- **p. 197** (Krishna): "if it is optimal to submit the flat demand bid `b` for the value vector
`x` and also for the value vector `z`, then it is optimal to submit the same flat demand bid `b` for
any convex combination of the values". This holds for every bid vector `a`, not only for flat ones,
for any numbers of units and bidders and any strategies of the others. -/
theorem claim_13_optimal_convex (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
    (i : ι) (a : BidVec K) {x z w : X i} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ k, (val i w).1 k = r * (val i x).1 k + (1 - r) * (val i z).1 k)
    (hx : ∀ a', ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i x a' ≤
      ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i x a)
    (hz : ∀ a', ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i z a' ≤
      ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i z a)
    (a' : BidVec K) :
    ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i w a' ≤
      ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i w a := by
  set I := ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i with hI
  have key : ∀ a, I w a = r * I x a + (1 - r) * I z a := fun a => by
      simp only [hI, interim_eq_integral discriminatory_isMeasurable μ hval hβ]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrable_discriminatory_payoff μ hβ i (val i x) a).const_mul r)
          ((integrable_discriminatory_payoff μ hβ i (val i z) a).const_mul (1 - r))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [discriminatory_payoff_eq]
      have h1 : ∀ S : Finset (ι × Fin K), totalValue (fun k => (val i w).1 k -
          bidsWith (playAt β y) i a i k) (units S i) =
          totalValue (fun k => (val i x).1 k - bidsWith (playAt β y) i a i k) (units S i) * r +
          totalValue (fun k => (val i z).1 k - bidsWith (playAt β y) i a i k) (units S i) *
            (1 - r) :=
        fun S => by
          rw [mul_comm _ r, mul_comm _ (1 - r), ← totalValue_combination]
          congr 1
          funext k
          rw [hw k]
          ring
      simp only [h1]
      rw [tieAverage_add, tieAverage_mul_const, tieAverage_mul_const]
      ring
  rw [key, key]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx a') hr.1)
    (mul_le_mul_of_nonneg_left (hz a') (sub_nonneg.2 hr.2))

end Krishna.MultiunitPrivate
