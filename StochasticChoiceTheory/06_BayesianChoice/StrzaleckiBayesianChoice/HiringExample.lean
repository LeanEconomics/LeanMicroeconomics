/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.Blackwell
import StrzaleckiBayesianChoice.Obedience

/-!
# The hiring example

Strzalecki, *Stochastic Choice Theory*, Section 5.1.2 and the example in Section 5.1.3 (pp. 64-65).
The state is the qualification of the applicant, `0` low and `1` high; the message is `0` for a flop
and `1` if the interview goes well; the action is `0` for no hire and `1` for a hire. The experiment
is symmetric with precision `b`.

* `footnote_3`: precision `b` is Blackwell-more informative than `b'` iff `b` is farther away from
  `1/2`. So the Blackwell order agrees with the order of the numbers `b` on `[1/2, 1]`. The book
  says `[0, 1/2]`, where the order is reversed (`footnote_3_printed_false`).
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

/-- The prior with probability `p` of a qualified applicant (Strzalecki, p. 64). -/
def hrPrior (p : ℝ) (s : Fin 2) : ℝ := if s = 1 then p else 1 - p

/-- The symmetric experiment with precision `b` (Strzalecki, p. 64). -/
def hrExperiment (b : ℝ) (s m : Fin 2) : ℝ := if m = s then b else 1 - b

/-- The utility of the recruiter (Strzalecki, pp. 64-65): a qualified applicant is worth `1`, an
unqualified one `-1`, and not hiring zero. -/
def hrUtility (x s : Fin 2) : ℝ := if x = 1 then (if s = 1 then 1 else -1) else 0

theorem hrPrior_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : hrPrior p ∈ beliefSet (Fin 2) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [hrPrior]
    split_ifs
    · exact hp.1
    · linarith [hp.2]
  · simp [hrPrior, Fin.sum_univ_two]

theorem isExperiment_hrExperiment {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IsExperiment (hrExperiment b) := by
  intro s
  refine ⟨fun m => ?_, ?_⟩
  · rw [hrExperiment]
    split_ifs
    · exact hb.1
    · linarith [hb.2]
  · fin_cases s <;> simp [hrExperiment, Fin.sum_univ_two]

/-- The probabilities of the two messages (Strzalecki, p. 65). -/
theorem claim_5_1_hr_message (p b : ℝ) :
    messageProb (hrPrior p) (hrExperiment b) 1 = b * p + (1 - b) * (1 - p) ∧
      messageProb (hrPrior p) (hrExperiment b) 0 = (1 - b) * p + b * (1 - p) := by
  constructor
  · simp [messageProb, hrPrior, hrExperiment, Fin.sum_univ_two]
    ring
  · simp [messageProb, hrPrior, hrExperiment, Fin.sum_univ_two]
    ring

/-- **The posterior after a good interview** (Strzalecki, p. 64). -/
theorem claim_5_1_hr_posterior_good {p b : ℝ} (h : b * p + (1 - b) * (1 - p) ≠ 0) :
    posterior (hrPrior p) (hrExperiment b) 1 1 = b * p / (b * p + (1 - b) * (1 - p)) ∧
      posterior (hrPrior p) (hrExperiment b) 1 0 =
        (1 - b) * (1 - p) / (b * p + (1 - b) * (1 - p)) := by
  have h1 := (claim_5_1_hr_message p b).1
  constructor <;> rw [posterior, h1, ite_eq_right h]
  · simp [hrPrior, hrExperiment, mul_comm]
  · simp [hrPrior, hrExperiment, mul_comm]

/-- **The posterior after a flop** (Strzalecki, p. 64). -/
theorem claim_5_1_hr_posterior_flop {p b : ℝ} (h : (1 - b) * p + b * (1 - p) ≠ 0) :
    posterior (hrPrior p) (hrExperiment b) 0 1 = (1 - b) * p / ((1 - b) * p + b * (1 - p)) ∧
      posterior (hrPrior p) (hrExperiment b) 0 0 =
        b * (1 - p) / ((1 - b) * p + b * (1 - p)) := by
  have h1 := (claim_5_1_hr_message p b).2
  constructor <;> rw [posterior, h1, ite_eq_right h]
  · simp [hrPrior, hrExperiment, mul_comm]
  · simp [hrPrior, hrExperiment, mul_comm]

/-- **Precision `1/2` is uninformative** (Strzalecki, p. 64): `q_m = p` for all `m`. -/
theorem claim_5_1_hr_uninformative {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (m : Fin 2) :
    posterior (hrPrior p) (hrExperiment (1 / 2)) m = hrPrior p := by
  have h : hrExperiment (1 / 2) = fun _ _ => 1 / 2 := by
    funext s m
    rw [hrExperiment]
    split_ifs <;> norm_num
  rw [h]
  exact claim_5_1_uninformative (hrPrior_mem hp) _ m

/-- **Precision `1` reveals the state** (Strzalecki, p. 64): the posterior is a point mass. -/
theorem claim_5_1_hr_perfect {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (m : Fin 2) :
    posterior (hrPrior p) (hrExperiment 1) m = certainty m := by
  have h0 : p ≠ 0 := hp.1.ne'
  have h1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  funext s
  fin_cases m <;> fin_cases s <;>
    simp [posterior, messageProb, hrPrior, hrExperiment, certainty, h0, h1]

/-- **Precision `0` also reveals the state** (Strzalecki, p. 64): messages are only labels, and the
agent inverts them. -/
theorem claim_5_1_hr_inverted {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (m : Fin 2) :
    posterior (hrPrior p) (hrExperiment 0) m = certainty (1 - m) := by
  have h0 : p ≠ 0 := hp.1.ne'
  have h1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  funext s
  fin_cases m <;> fin_cases s <;>
    simp [posterior, messageProb, hrPrior, hrExperiment, certainty, h0, h1]

/-- **The recruiter hires iff a qualified applicant is more likely than not** (Strzalecki,
p. 65). -/
theorem claim_5_1_hr_threshold {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) :
    (expectedUtility hrUtility q 0 < expectedUtility hrUtility q 1 ↔ 1 / 2 < q 1) ∧
      (expectedUtility hrUtility q 1 < expectedUtility hrUtility q 0 ↔ q 1 < 1 / 2) := by
  have h := hq.2
  rw [Fin.sum_univ_two] at h
  simp only [expectedUtility, hrUtility, Fin.sum_univ_two]
  norm_num
  constructor <;> constructor <;> intro h1 <;> linarith

/-- **The choices of the recruiter** (Strzalecki, p. 65): if it is optimal to hire after a good
interview and not after a flop, then a qualified applicant is hired with probability `b` and an
unqualified one with probability `1 - b`. The precision is then above `1/2`, so qualified
applicants are hired more often. -/
theorem claim_5_1_hr_choice {p b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h1 : (1 - b) * (1 - p) < b * p) (h0 : (1 - b) * p < b * (1 - p)) {σ r : Fin 2 → Fin 2 → ℝ}
    (h : BayesMenuRep (finiteLaw (hrPrior p)) (experimentKernel (hrExperiment b))
      (experimentKernel (posterior (hrPrior p) (hrExperiment b))) hrUtility Finset.univ σ r) :
    r 1 1 = b ∧ r 0 1 = 1 - b ∧ r 0 1 < r 1 1 := by
  have hP := hrPrior_mem hp
  have hE := isExperiment_hrExperiment hb
  have hq : ∀ m, posterior (hrPrior p) (hrExperiment b) m ∈ beliefSet (Fin 2) := fun m =>
    posterior_mem hP fun s => (hE s).1 m
  have hEU : ∀ m x, ∫ s, hrUtility x s
      ∂experimentKernel (posterior (hrPrior p) (hrExperiment b)) m =
        expectedUtility hrUtility (posterior (hrPrior p) (hrExperiment b) m) x := fun m x =>
    integral_finiteLaw (hq m) _
  have n0 : 0 ≤ (1 - b) * (1 - p) := mul_nonneg (by linarith [hb.2]) (by linarith [hp.2])
  have n1 : 0 ≤ (1 - b) * p := mul_nonneg (by linarith [hb.2]) hp.1
  -- the optimal action after each message
  have hgood : 1 / 2 < posterior (hrPrior p) (hrExperiment b) 1 1 := by
    rw [(claim_5_1_hr_posterior_good (by linarith)).1, lt_div_iff₀ (by linarith)]
    linarith
  have hflop : posterior (hrPrior p) (hrExperiment b) 0 1 < 1 / 2 := by
    rw [(claim_5_1_hr_posterior_flop (by linarith)).1, div_lt_iff₀ (by linarith)]
    linarith
  -- with positive probability only the optimal action is taken
  have key : ∀ s m, hrExperiment b s m * σ m 1 = hrExperiment b s m * if m = 1 then 1 else 0 := by
    intro s m
    rcases ((hE s).1 m).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul, zero_mul]
    have h3 : ∀ x y, 0 < σ m x → expectedUtility hrUtility
        (posterior (hrPrior p) (hrExperiment b) m) y ≤ expectedUtility hrUtility
          (posterior (hrPrior p) (hrExperiment b) m) x := by
      intro x y hx
      have h4 := h.optimal s x (Finset.mem_univ _) y (Finset.mem_univ _)
      by_contra hn
      have h5 : ∀ᵐ m' ∂experimentKernel (hrExperiment b) s, m' ≠ m := by
        filter_upwards [h4] with m' hm' he
        subst he
        rw [hEU, hEU] at hm'
        exact hn (hm' hx)
      have h6 : (finiteLaw (hrExperiment b s)).real {m} = 0 := by
        have h7 : finiteLaw (hrExperiment b s) {m} = 0 :=
          measure_mono_null (t := {x | ¬ x ≠ m}) (fun x hx h => h hx) h5
        rw [measureReal_def, h7, ENNReal.toReal_zero]
      rw [finiteLaw_real_singleton (hE s).1] at h6
      exact h2.ne' h6
    have h7 := h.sum_eq_one m
    rw [Fin.sum_univ_two] at h7
    have hn : ∀ x, 0 ≤ σ m x := fun x => h.nonneg m x (Finset.mem_univ _)
    congr 1
    fin_cases m
    · have h8 : ¬ 0 < σ 0 1 := fun hσ => not_lt.2 (h3 1 0 hσ)
        ((claim_5_1_hr_threshold (hq 0)).2.2 hflop)
      simpa using le_antisymm (not_lt.1 h8) (hn 1)
    · have h8 : ¬ 0 < σ 1 0 := fun hσ => not_lt.2 (h3 0 1 hσ)
        ((claim_5_1_hr_threshold (hq 1)).1.2 hgood)
      have h9 : σ 1 0 = 0 := le_antisymm (not_lt.1 h8) (hn 0)
      simp only [Fin.mk_one, Fin.isValue, ↓reduceIte] at h7 ⊢
      linarith
  have hr : ∀ s, r s 1 = hrExperiment b s 1 := by
    intro s
    rw [h.choice s 1 (Finset.mem_univ _), experimentKernel_apply, integral_finiteLaw (hE s),
      Fin.sum_univ_two, key, key]
    simp
  rw [hr, hr]
  simp only [hrExperiment, ↓reduceIte, Fin.isValue, one_ne_zero, true_and]
  linarith

/-! ### Distributions over posteriors -/

/-- **The distributions over posteriors in the two states** (Strzalecki, p. 65): in state `1` weight
`b` on `q_{m₁}` and `1 - b` on `q_{m₀}`, in state `0` the other way round. -/
theorem claim_5_1_hr_state_law (p b : ℝ) :
    stateLaw (hrPrior p) (hrExperiment b) 1 =
        Finsupp.single (posterior (hrPrior p) (hrExperiment b) 1) b +
          Finsupp.single (posterior (hrPrior p) (hrExperiment b) 0) (1 - b) ∧
      stateLaw (hrPrior p) (hrExperiment b) 0 =
        Finsupp.single (posterior (hrPrior p) (hrExperiment b) 1) (1 - b) +
          Finsupp.single (posterior (hrPrior p) (hrExperiment b) 0) b := by
  constructor <;> rw [stateLaw, Fin.sum_univ_two, add_comm] <;> rfl

/-- **The average distribution over posteriors** (Strzalecki, p. 65): weight
`p b + (1 - p) (1 - b)` on `q_{m₁}` and `p (1 - b) + (1 - p) b` on `q_{m₀}`. -/
theorem claim_5_1_hr_law (p b : ℝ) : inducedLaw (hrPrior p) (hrExperiment b) =
    Finsupp.single (posterior (hrPrior p) (hrExperiment b) 1) (p * b + (1 - p) * (1 - b)) +
      Finsupp.single (posterior (hrPrior p) (hrExperiment b) 0) (p * (1 - b) + (1 - p) * b) := by
  rw [inducedLaw, Fin.sum_univ_two, add_comm, (claim_5_1_hr_message p b).1,
    (claim_5_1_hr_message p b).2]
  congr 2 <;> ring

/-- **Different experiments may induce the same distribution over posteriors** (Strzalecki, p. 66,
footnote 5): relabelling the messages changes `b` into `1 - b`, and not the distribution over
posteriors. -/
theorem footnote_5 (p : ℝ) {b : ℝ} (hb : b ≠ 1 / 2) :
    inducedLaw (hrPrior p) (hrExperiment (1 - b)) = inducedLaw (hrPrior p) (hrExperiment b) ∧
      hrExperiment (1 - b) ≠ hrExperiment b := by
  have h : ∀ s, hrExperiment (1 - b) s 0 = hrExperiment b s 1 ∧
      hrExperiment (1 - b) s 1 = hrExperiment b s 0 := by
    intro s
    fin_cases s <;> simp [hrExperiment]
  have h1 : messageProb (hrPrior p) (hrExperiment (1 - b)) 0 =
      messageProb (hrPrior p) (hrExperiment b) 1 :=
    Finset.sum_congr rfl fun s _ => by rw [(h s).1]
  have h2 : messageProb (hrPrior p) (hrExperiment (1 - b)) 1 =
      messageProb (hrPrior p) (hrExperiment b) 0 :=
    Finset.sum_congr rfl fun s _ => by rw [(h s).2]
  constructor
  · have h3 : posterior (hrPrior p) (hrExperiment (1 - b)) 0 =
        posterior (hrPrior p) (hrExperiment b) 1 := by
      funext s
      rw [posterior, posterior, h1, (h s).1]
    have h4 : posterior (hrPrior p) (hrExperiment (1 - b)) 1 =
        posterior (hrPrior p) (hrExperiment b) 0 := by
      funext s
      rw [posterior, posterior, h2, (h s).2]
    rw [inducedLaw, inducedLaw, Fin.sum_univ_two, Fin.sum_univ_two, h1, h2, h3, h4, add_comm]
  · intro he
    have h5 := congrFun (congrFun he 0) 0
    simp only [hrExperiment, ↓reduceIte] at h5
    exact hb (by linarith)

/-! ### Blackwell's order in the example -/

/-- **Blackwell's order in the hiring example** (corrects Strzalecki, p. 64, footnote 3): the
experiment with precision `b` is more informative than the one with precision `b'` if and only if
`b` is at least as far from `1/2` as `b'`. -/
theorem footnote_3 {b b' : ℝ} :
    IsGarbling (hrExperiment b') (hrExperiment b) ↔ |b' - 1 / 2| ≤ |b - 1 / 2| := by
  constructor
  · rintro ⟨G, hG, h⟩
    have h1 := h 1 1
    have h0 := h 0 1
    simp only [hrExperiment, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, zero_ne_one,
      one_ne_zero] at h0 h1
    have e : b' - 1 / 2 = (G 1 1 - G 0 1) * (b - 1 / 2) := by linarith
    have g1 := beliefSet_le_one (hG 1) 1
    have g0 := beliefSet_le_one (hG 0) 1
    have g2 := (hG 1).1 1
    have g3 := (hG 0).1 1
    rw [e, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  · intro h
    set c := (b' - 1 / 2) / (b - 1 / 2) with hc
    have e : b' - 1 / 2 = c * (b - 1 / 2) := by
      by_cases h0 : b - 1 / 2 = 0
      · rw [h0, abs_zero] at h
        rw [h0, mul_zero]
        exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
      · rw [hc, div_mul_cancel₀ _ h0]
    have hc1 : |c| ≤ 1 := by
      rw [hc, abs_div]
      exact div_le_one_of_le₀ h (abs_nonneg _)
    obtain ⟨c0, c1⟩ := abs_le.1 hc1
    refine ⟨hrExperiment ((1 + c) / 2), isExperiment_hrExperiment
      ⟨by linarith, by linarith⟩, fun s m' => ?_⟩
    have e' : b' = 1 / 2 + c * (b - 1 / 2) := by linarith
    have e'' : ∀ s m', hrExperiment b' s m' = hrExperiment (1 / 2 + c * (b - 1 / 2)) s m' := by
      rw [← e']
      exact fun _ _ => rfl
    rw [e'']
    fin_cases s <;> fin_cases m' <;> norm_num [hrExperiment, Fin.sum_univ_two] <;> ring

/-- **Blackwell's order is the order of the numbers `b` on `[1/2, 1]`** (corrects Strzalecki, p. 64,
footnote 3), and the opposite order on `[0, 1/2]`. -/
theorem footnote_3_intervals {b b' : ℝ} :
    (b ∈ Set.Icc (1 / 2 : ℝ) 1 → b' ∈ Set.Icc (1 / 2 : ℝ) 1 →
        (IsGarbling (hrExperiment b') (hrExperiment b) ↔ b' ≤ b)) ∧
      (b ∈ Set.Icc (0 : ℝ) (1 / 2) → b' ∈ Set.Icc (0 : ℝ) (1 / 2) →
        (IsGarbling (hrExperiment b') (hrExperiment b) ↔ b ≤ b')) := by
  constructor
  · intro hb hb'
    rw [footnote_3, abs_of_nonneg (by linarith [hb'.1]),
      abs_of_nonneg (by linarith [hb.1])]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · intro hb hb'
    rw [footnote_3, abs_of_nonpos (by linarith [hb'.2]),
      abs_of_nonpos (by linarith [hb.2])]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Footnote 3 is false as printed** (Strzalecki, p. 64): on `[0, 1/2]` Blackwell's order is not
the order of the numbers `b`. Precision `0` is less than `1/2` but reveals the state, while
precision `1/2` is uninformative. -/
theorem footnote_3_printed_false : ¬ ∀ b ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ b' ∈ Set.Icc (0 : ℝ) (1 / 2),
    (IsGarbling (hrExperiment b') (hrExperiment b) ↔ b' ≤ b) := by
  intro h
  have h1 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h2 := (footnote_3_intervals.2 h1 h0).1 ((h _ h1 _ h0).2 (by norm_num))
  norm_num at h2

end Strzalecki.BayesianChoice
