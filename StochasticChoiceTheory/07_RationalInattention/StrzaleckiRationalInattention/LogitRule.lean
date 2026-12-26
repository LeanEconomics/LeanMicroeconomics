/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import StrzaleckiRationalInattention.MutualInformation

/-!
# The logit rule with mutual information

Strzalecki, *Stochastic Choice Theory*, Section 6.3 (p. 89): the finite-dimensional part of
Lemma 6.6. The messages are recommendations `x : K`, the payoff of `x` in the state `s` is `u x s`,
and `r s x` is the probability of the recommendation `x` in the state `s`.

* `netPayoff_eq` is the identity behind the lemma: the payoff minus the cost of `r` is `κ` times the
  value of the problem (6.5) at any `w`, minus the relative entropy of `r` to the rule (6.6) made
  from `w`, plus the relative entropy of the average of `r` to `w`.
* `IsOptimalRule.average_isSolution`, `IsOptimalRule.eq_logitRule`: the average of an optimal rule
  solves (6.5) and the rule is (6.6); `isOptimalRule_logitRule` is the converse.
* `partition_eq_of_isSolution`, `eq_of_isSolution`: what is unique in (6.5).
* `claim_6_3_blahut_arimoto_step`: a step of the Blahut-Arimoto algorithm does not decrease (6.5).
-/

namespace Strzalecki.RationalInattention

open BayesianChoice

variable {S K : Type*} [Fintype S] [Fintype K] {κ : ℝ} {p : S → ℝ} {u : K → S → ℝ}

/-- The denominator `∑ y, w y exp (u y s / κ)` of (6.6). -/
noncomputable def partition (κ : ℝ) (u : K → S → ℝ) (w : K → ℝ) (s : S) : ℝ :=
  ∑ y, w y * Real.exp (u y s / κ)

/-- **The objective of (6.5)** (Strzalecki, p. 89). -/
noncomputable def logObjective (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) (w : K → ℝ) : ℝ :=
  ∑ s, Real.log (∑ y, w y * Real.exp (u y s / κ)) * p s

/-- `w` **solves (6.5)** (Strzalecki, p. 89). -/
def IsSolution (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) (w : K → ℝ) : Prop :=
  w ∈ beliefSet K ∧ ∀ w' ∈ beliefSet K, logObjective κ p u w' ≤ logObjective κ p u w

/-- **The choice probabilities (6.6)** (Strzalecki, p. 89) made from the average `w`. -/
noncomputable def logitRule (κ : ℝ) (u : K → S → ℝ) (w : K → ℝ) (s : S) (x : K) : ℝ :=
  w x * Real.exp (u x s / κ) / ∑ y, w y * Real.exp (u y s / κ)

omit [Fintype S] in
theorem partition_pos {w : K → ℝ} (hw : w ∈ beliefSet K) (s : S) : 0 < partition κ u w s := by
  have h : ∀ y, 0 ≤ w y * Real.exp (u y s / κ) := fun y =>
    mul_nonneg (hw.1 y) (Real.exp_pos _).le
  refine lt_of_le_of_ne (Finset.sum_nonneg fun y _ => h y) fun h0 => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => h y).1 h0.symm
  have h2 : ∑ y, w y = 0 := Finset.sum_eq_zero fun y hy =>
    (mul_eq_zero.1 (h1 y hy)).resolve_right (Real.exp_pos _).ne'
  rw [hw.2] at h2
  exact one_ne_zero h2

omit [Fintype S] in
theorem isExperiment_logitRule {w : K → ℝ} (hw : w ∈ beliefSet K) :
    IsExperiment (logitRule κ u w) := fun s =>
  ⟨fun x => div_nonneg (mul_nonneg (hw.1 x) (Real.exp_pos _).le) (partition_pos hw s).le, by
    simp only [logitRule, ← Finset.sum_div]
    exact div_self (partition_pos hw s).ne'⟩

omit [Fintype S] in
theorem logitRule_eq_zero {w : K → ℝ} (hw : w ∈ beliefSet K) {s : S} {x : K} :
    logitRule κ u w s x = 0 ↔ w x = 0 := by
  change w x * Real.exp (u x s / κ) / partition κ u w s = 0 ↔ w x = 0
  rw [div_eq_zero_iff, or_iff_left (partition_pos hw s).ne', mul_eq_zero,
    or_iff_left (Real.exp_pos _).ne']

/-! ### The payoff of a rule -/

/-- The expected payoff if the recommendations are followed. -/
def recommendedValue (p : S → ℝ) (u : K → S → ℝ) (r : S → K → ℝ) : ℝ :=
  ∑ x, ∑ s, p s * r s x * u x s

/-- The expected payoff minus `κ` times the mutual information. -/
noncomputable def netPayoff (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) (r : S → K → ℝ) : ℝ :=
  recommendedValue p u r - κ * mutualInformation p r

/-- The rule `r` is **optimal**: it maximizes the expected payoff minus the cost. -/
def IsOptimalRule (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) (r : S → K → ℝ) : Prop :=
  IsExperiment r ∧ ∀ r', IsExperiment r' → netPayoff κ p u r' ≤ netPayoff κ p u r

/-- **The identity behind Lemma 6.6.** -/
theorem netPayoff_eq (hκ : κ ≠ 0) (hp : p ∈ beliefSet S) {r : S → K → ℝ} (hr : IsExperiment r)
    {w : K → ℝ} (hw : w ∈ beliefSet K) (h : ∀ s x, 0 < p s → w x = 0 → r s x = 0) :
    netPayoff κ p u r = κ * logObjective κ p u w -
      κ * ∑ s, p s * relEntropy (r s) (logitRule κ u w s) +
        κ * relEntropy (messageProb p r) w := by
  have h1 : logObjective κ p u w =
      ∑ s, ∑ x, p s * r s x * Real.log (partition κ u w s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (hr s).2, mul_one, mul_comm]
    rfl
  have h2 : relEntropy (messageProb p r) w =
      ∑ s, ∑ x, p s * r s x * Real.log (messageProb p r x / w x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    rfl
  rw [netPayoff, recommendedValue, mutualInformation, h1, h2, Finset.sum_comm]
  simp only [relEntropy, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : p s * r s x = 0
  · rcases mul_eq_zero.1 h0 with h3 | h3 <;> simp [h3]
  have hps : 0 < p s := lt_of_le_of_ne (hp.1 s) (Ne.symm (left_ne_zero_of_mul h0))
  have hr0 : r s x ≠ 0 := right_ne_zero_of_mul h0
  have hw0 : w x ≠ 0 := fun h3 => hr0 (h s x hps h3)
  have hZ : partition κ u w s ≠ 0 := (partition_pos hw s).ne'
  have hm : messageProb p r x ≠ 0 := by
    intro h5
    rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hp.1 t) ((hr t).1 x)] at h5
    exact h0 (h5 s (Finset.mem_univ s))
  have h3 : Real.log (logitRule κ u w s x) =
      Real.log (w x) + u x s / κ - Real.log (partition κ u w s) := by
    change Real.log (w x * Real.exp (u x s / κ) / partition κ u w s) = _
    rw [Real.log_div (mul_ne_zero hw0 (Real.exp_pos _).ne') hZ,
      Real.log_mul hw0 (Real.exp_pos _).ne', Real.log_exp]
  rw [Real.log_div hr0 hm, Real.log_div hr0 (fun h4 => hw0 ((logitRule_eq_zero hw).1 h4)), h3,
    Real.log_div hm hw0]
  field_simp
  ring

/-- The payoff of a rule is at most `κ` times the value of (6.5) at its average. -/
theorem netPayoff_eq_average (hκ : κ ≠ 0) (hp : p ∈ beliefSet S) {r : S → K → ℝ}
    (hr : IsExperiment r) : netPayoff κ p u r = κ * logObjective κ p u (messageProb p r) -
      κ * ∑ s, p s * relEntropy (r s) (logitRule κ u (messageProb p r) s) := by
  rw [netPayoff_eq hκ hp hr (messageProb_mem ⟨p, hp⟩ hr), relEntropy_self, mul_zero, add_zero]
  intro s x hs h0
  rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
    mul_nonneg (hp.1 t) ((hr t).1 x)] at h0
  exact (mul_eq_zero.1 (h0 s (Finset.mem_univ s))).resolve_left hs.ne'

/-- The payoff of the rule (6.6). -/
theorem netPayoff_logitRule (hκ : κ ≠ 0) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (hw : w ∈ beliefSet K) : netPayoff κ p u (logitRule κ u w) =
      κ * logObjective κ p u w + κ * relEntropy (messageProb p (logitRule κ u w)) w := by
  rw [netPayoff_eq hκ hp (isExperiment_logitRule hw) hw fun s x _ h => (logitRule_eq_zero hw).2 h]
  simp only [relEntropy_self, mul_zero, Finset.sum_const_zero, sub_zero]

theorem relEntropy_logitRule_nonneg (hp : p ∈ beliefSet S) {r : S → K → ℝ} (hr : IsExperiment r)
    (s : S) : 0 ≤ p s * relEntropy (r s) (logitRule κ u (messageProb p r) s) := by
  have hw := messageProb_mem ⟨p, hp⟩ hr
  rcases (hp.1 s).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · refine mul_nonneg h.le (relEntropy_nonneg (hr s) (isExperiment_logitRule hw s) fun x h0 => ?_)
    have h1 := (logitRule_eq_zero hw).1 h0
    change messageProb p r x = 0 at h1
    rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hp.1 t) ((hr t).1 x)] at h1
    exact (mul_eq_zero.1 (h1 s (Finset.mem_univ s))).resolve_left h.ne'

theorem netPayoff_le (hκ : 0 < κ) (hp : p ∈ beliefSet S) {r : S → K → ℝ} (hr : IsExperiment r) :
    netPayoff κ p u r ≤ κ * logObjective κ p u (messageProb p r) := by
  rw [netPayoff_eq_average hκ.ne' hp hr]
  exact sub_le_self _ (mul_nonneg hκ.le (Finset.sum_nonneg fun s _ =>
    relEntropy_logitRule_nonneg hp hr s))

theorem relEntropy_average_nonneg (hp : p ∈ beliefSet S) {w : K → ℝ} (hw : w ∈ beliefSet K) :
    0 ≤ relEntropy (messageProb p (logitRule κ u w)) w := by
  refine relEntropy_nonneg (messageProb_mem ⟨p, hp⟩ (isExperiment_logitRule hw)) hw fun x h => ?_
  rw [messageProb_eq]
  exact Finset.sum_eq_zero fun s _ => by rw [(logitRule_eq_zero hw).2 h, mul_zero]

theorem le_netPayoff_logitRule (hκ : 0 < κ) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (hw : w ∈ beliefSet K) : κ * logObjective κ p u w ≤ netPayoff κ p u (logitRule κ u w) := by
  rw [netPayoff_logitRule hκ.ne' hp hw]
  exact le_add_of_nonneg_right (mul_nonneg hκ.le (relEntropy_average_nonneg hp hw))

/-! ### Optimal rules and solutions of (6.5) -/

/-- The average of an optimal rule solves (6.5). -/
theorem IsOptimalRule.average_isSolution (hκ : 0 < κ) (hp : p ∈ beliefSet S) {r : S → K → ℝ}
    (h : IsOptimalRule κ p u r) : IsSolution κ p u (messageProb p r) := by
  refine ⟨messageProb_mem ⟨p, hp⟩ h.1, fun w hw => ?_⟩
  exact le_of_mul_le_mul_left ((le_netPayoff_logitRule hκ hp hw).trans
    ((h.2 _ (isExperiment_logitRule hw)).trans (netPayoff_le hκ hp h.1))) hκ

/-- An optimal rule is the rule (6.6) for its average, in every state of positive probability. -/
theorem IsOptimalRule.eq_logitRule (hκ : 0 < κ) (hp : p ∈ beliefSet S) {r : S → K → ℝ}
    (h : IsOptimalRule κ p u r) {s : S} (hs : 0 < p s) :
    r s = logitRule κ u (messageProb p r) s := by
  have hw := messageProb_mem ⟨p, hp⟩ h.1
  have h1 := (le_netPayoff_logitRule (u := u) hκ hp hw).trans (h.2 _ (isExperiment_logitRule hw))
  change κ * logObjective κ p u (messageProb p r) ≤ _ at h1
  rw [netPayoff_eq_average hκ.ne' hp h.1] at h1
  have h2 : ∑ s, p s * relEntropy (r s) (logitRule κ u (messageProb p r) s) ≤ 0 := by
    by_contra hn
    linarith [mul_pos hκ (not_le.1 hn)]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    relEntropy_logitRule_nonneg hp h.1 s).1 (le_antisymm h2 (Finset.sum_nonneg fun s _ =>
      relEntropy_logitRule_nonneg hp h.1 s)) s (Finset.mem_univ s)
  refine eq_of_relEntropy_eq_zero (h.1 s) (isExperiment_logitRule hw s) (fun x h0 => ?_)
    ((mul_eq_zero.1 h3).resolve_left hs.ne')
  have h4 := (logitRule_eq_zero hw).1 h0
  change messageProb p r x = 0 at h4
  rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
    mul_nonneg (hp.1 t) ((h.1 t).1 x)] at h4
  exact (mul_eq_zero.1 (h4 s (Finset.mem_univ s))).resolve_left hs.ne'

/-- **The recipe works**: a solution of (6.5), plugged into (6.6), gives an optimal rule. -/
theorem isOptimalRule_logitRule (hκ : 0 < κ) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (h : IsSolution κ p u w) : IsOptimalRule κ p u (logitRule κ u w) :=
  ⟨isExperiment_logitRule h.1, fun _ hr' => (netPayoff_le hκ hp hr').trans
    ((mul_le_mul_of_nonneg_left (h.2 _ (messageProb_mem ⟨p, hp⟩ hr')) hκ.le).trans
      (le_netPayoff_logitRule hκ hp h.1))⟩

/-- The average of the rule made from a solution of (6.5) is the solution. -/
theorem average_logitRule (hκ : 0 < κ) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (h : IsSolution κ p u w) : messageProb p (logitRule κ u w) = w := by
  have h1 := netPayoff_le (u := u) hκ hp (isExperiment_logitRule (κ := κ) (u := u) h.1)
  rw [netPayoff_logitRule hκ.ne' hp h.1] at h1
  have h0 := messageProb_mem ⟨p, hp⟩ (isExperiment_logitRule (κ := κ) (u := u) h.1)
  have h2 := mul_le_mul_of_nonneg_left (h.2 _ h0) hκ.le
  have h3 : relEntropy (messageProb p (logitRule κ u w)) w ≤ 0 := by
    by_contra hn
    have h4 := mul_pos hκ (not_le.1 hn)
    change κ * logObjective κ p u (messageProb p (logitRule κ u w)) ≤ _ at h2
    linarith
  refine eq_of_relEntropy_eq_zero h0 h.1 (fun x hx => ?_)
    (le_antisymm h3 (relEntropy_average_nonneg hp h.1))
  rw [messageProb_eq]
  exact Finset.sum_eq_zero fun s _ => by rw [(logitRule_eq_zero h.1).2 hx, mul_zero]

/-- **A step of the Blahut-Arimoto algorithm** (Strzalecki, p. 89) takes the average of the rule
(6.6) as the new `w`. It does not decrease the objective of (6.5), and the increase is at least the
relative entropy of the new to the old `w`; so the objective increases strictly unless `w` is a
fixed point. -/
theorem claim_6_3_blahut_arimoto_step (hκ : 0 < κ) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (hw : w ∈ beliefSet K) :
    logObjective κ p u w + relEntropy (messageProb p (logitRule κ u w)) w ≤
      logObjective κ p u (messageProb p (logitRule κ u w)) ∧
    (messageProb p (logitRule κ u w) ≠ w →
      logObjective κ p u w < logObjective κ p u (messageProb p (logitRule κ u w))) := by
  have h1 := netPayoff_le (u := u) hκ hp (isExperiment_logitRule (κ := κ) (u := u) hw)
  rw [netPayoff_logitRule hκ.ne' hp hw, ← mul_add] at h1
  have h2 := le_of_mul_le_mul_left h1 hκ
  refine ⟨h2, fun hne => lt_of_lt_of_le (lt_add_of_pos_right _ ?_) h2⟩
  refine lt_of_le_of_ne (relEntropy_average_nonneg hp hw) fun h0 => hne ?_
  refine eq_of_relEntropy_eq_zero (messageProb_mem ⟨p, hp⟩ (isExperiment_logitRule hw)) hw
    (fun x hx => ?_) h0.symm
  rw [messageProb_eq]
  exact Finset.sum_eq_zero fun s _ => by rw [(logitRule_eq_zero hw).2 hx, mul_zero]

/-! ### Existence and uniqueness for (6.5) -/

/-- The problem (6.5) has a solution. -/
theorem exists_isSolution (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) [Nonempty K] :
    ∃ w, IsSolution κ p u w := by
  have h : ContinuousOn (logObjective κ p u) (beliefSet K) := by
    refine continuousOn_finsetSum _ fun s _ => ContinuousOn.mul (ContinuousOn.log ?_ fun w hw =>
      (partition_pos (κ := κ) (u := u) hw s).ne') continuousOn_const
    exact (continuous_finsetSum _ fun y _ =>
      (continuous_apply y).mul continuous_const).continuousOn
  obtain ⟨w, h1, h2⟩ := (isCompact_beliefSet K).exists_isMaxOn ⟨_, (uniform_mem K).1⟩ h
  exact ⟨w, h1, h2⟩

omit [Fintype S] in
theorem partition_combination (w w' : K → ℝ) (a b : ℝ) (s : S) :
    partition κ u (a • w + b • w') s = a * partition κ u w s + b * partition κ u w' s := by
  simp only [partition, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The objective of (6.5) is concave (Strzalecki, p. 90). -/
theorem concaveOn_logObjective (hp : ∀ s, 0 ≤ p s) :
    ConcaveOn ℝ (beliefSet K) (logObjective κ p u) := by
  refine ⟨convex_beliefSet K, fun w hw w' hw' a b ha hb hab => ?_⟩
  simp only [logObjective, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (partition_pos (κ := κ) (u := u) hw s)
    (partition_pos (κ := κ) (u := u) hw' s) ha hb hab
  simp only [smul_eq_mul] at h
  rw [← partition_combination] at h
  have h2 := mul_le_mul_of_nonneg_right h (hp s)
  simp only [partition] at h2
  linarith

/-- **What is unique in (6.5)**: two solutions have the same denominators in (6.6), in every state
of positive probability. -/
theorem partition_eq_of_isSolution (hp : ∀ s, 0 ≤ p s) {w w' : K → ℝ} (h : IsSolution κ p u w)
    (h' : IsSolution κ p u w') {s : S} (hs : 0 < p s) :
    partition κ u w s = partition κ u w' s := by
  by_contra hne
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have h1' : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h0 : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w' ∈ beliefSet K :=
    convex_beliefSet K h.1 h'.1 (by norm_num) (by norm_num) (by norm_num)
  have h1 : logObjective κ p u w' = logObjective κ p u w := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
  have h2 : ∑ t, (1 / 2 * (Real.log (partition κ u w t) * p t) +
      1 / 2 * (Real.log (partition κ u w' t) * p t)) < logObjective κ p u
        ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w') := by
    refine Finset.sum_lt_sum (fun t _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩
    · have h3 := strictConcaveOn_log_Ioi.concaveOn.2 (partition_pos (κ := κ) (u := u) h.1 t)
        (partition_pos (κ := κ) (u := u) h'.1 t) hh.le hh.le h1'
      simp only [smul_eq_mul] at h3
      rw [← partition_combination] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 (hp t)
      simp only [partition] at h4 ⊢
      linarith
    · have h3 := strictConcaveOn_log_Ioi.2 (partition_pos (κ := κ) (u := u) h.1 s)
        (partition_pos (κ := κ) (u := u) h'.1 s) hne hh hh h1'
      simp only [smul_eq_mul] at h3
      rw [← partition_combination] at h3
      have h4 := mul_lt_mul_of_pos_right h3 hs
      simp only [partition] at h4 ⊢
      linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 := h.2 _ h0
  change 1 / 2 * logObjective κ p u w + 1 / 2 * logObjective κ p u w' < _ at h2
  linarith

/-- **Uniqueness in (6.5) under a condition**: if the vectors `(exp (u x s / κ))_s`, with `s` in the
support of the prior, are affinely independent, then (6.5) has only one solution. -/
theorem eq_of_isSolution (hp : ∀ s, 0 ≤ p s)
    (hi : ∀ d : K → ℝ, ∑ x, d x = 0 → (∀ s, 0 < p s → ∑ x, d x * Real.exp (u x s / κ) = 0) → d = 0)
    {w w' : K → ℝ} (h : IsSolution κ p u w) (h' : IsSolution κ p u w') : w = w' := by
  refine sub_eq_zero.1 (hi (w - w') ?_ fun s hs => ?_)
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [h.1.2, h'.1.2, sub_self]
  · have h1 := partition_eq_of_isSolution hp h h' hs
    simp only [partition] at h1
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h1, sub_self]

end Strzalecki.RationalInattention
