/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.FinitePrior
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Real

/-!
# Subjective probability: Linda and Pascal's wager

Gilboa, Sections 6.1 and 6.2 (pp. 56-60). The first part proves the comparisons that any
probability forces on the descriptions of Linda. The second part treats the decision matrix of
Pascal's wager with payoffs in the extended real line: the expected payoffs, the case without cost,
the version for a set of priors, and two of the objections mentioned in the text.
-/

namespace Gilboa.StatesEvidence

open MeasureTheory

/-- **Linda** (Gilboa, p. 57). Whatever the subjective probability, "bank teller and active in a
feminist movement" (h) is at most as likely as "bank teller" (f) and as "active in a feminist
movement" (c). -/
theorem claim_6_1_linda {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (teller feminist : Set Ω) :
    P (teller ∩ feminist) ≤ P teller ∧ P (teller ∩ feminist) ≤ P feminist :=
  ⟨measure_mono Set.inter_subset_left, measure_mono Set.inter_subset_right⟩

/-- **When is the conjunction strictly less likely?** (Gilboa, p. 57). Exactly when the person gives
positive probability to a bank teller who is not active in a feminist movement. -/
theorem claim_6_1_linda_strict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (teller : Set Ω) {feminist : Set Ω} (hf : MeasurableSet feminist) :
    P.real (teller ∩ feminist) < P.real teller ↔ 0 < P.real (teller \ feminist) := by
  have h := measureReal_inter_add_sdiff (μ := P) (s := teller) hf
  constructor <;> intro _ <;> linarith

/-- **The other reading of (f)** (Gilboa, p. 58). If (f) is read as "a bank teller who is not active
in a feminist movement", probability does not rank it against (h): either may be more likely. -/
theorem claim_6_1_linda_other_reading :
    (∃ P : Prior (Bool × Bool), P.prob (fun s ↦ s.1 = true ∧ s.2 = false) <
        P.prob (fun s ↦ s.1 = true ∧ s.2 = true)) ∧
      ∃ P : Prior (Bool × Bool), P.prob (fun s ↦ s.1 = true ∧ s.2 = true) <
        P.prob (fun s ↦ s.1 = true ∧ s.2 = false) := by
  constructor
  · refine ⟨⟨fun s ↦ if s = (true, true) then 1 else 0, fun s ↦ by positivity, by simp⟩, ?_⟩
    simp [Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type]
  · refine ⟨⟨fun s ↦ if s = (true, false) then 1 else 0, fun s ↦ by positivity, by simp⟩, ?_⟩
    simp [Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type]

/-- **More details, less probability** (Gilboa, footnote 26, p. 57). Adding statements to a story
can only lower the probability that the whole story is true. -/
theorem claim_6_1_more_details {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ι → Set Ω)
    {story longer : Set ι} (h : story ⊆ longer) :
    P (⋂ i ∈ longer, A i) ≤ P (⋂ i ∈ story, A i) :=
  measure_mono (Set.biInter_subset_biInter_left h)

/-- The decision matrix of the wager (Gilboa, p. 58): the first argument says whether one believes,
the second whether God exists. -/
noncomputable def pascalPayoff (c : ℝ) : Bool → Bool → EReal
  | true, true => ⊤
  | true, false => ((-c : ℝ) : EReal)
  | false, true => ⊥
  | false, false => ((0 : ℝ) : EReal)

/-- The expected payoff of an act that pays `u` if God exists and `v` if not, when the probability
that God exists is `ε`. Payoffs may be infinite. -/
noncomputable def wagerValue (ε : ℝ) (u v : EReal) : EReal :=
  (ε : EReal) * u + ((1 - ε : ℝ) : EReal) * v

theorem wagerValue_top {ε : ℝ} (hε : 0 < ε) (v : ℝ) : wagerValue ε ⊤ v = ⊤ := by
  rw [wagerValue, EReal.coe_mul_top_of_pos hε, ← EReal.coe_mul]
  exact EReal.top_add_coe _

theorem wagerValue_coe (ε u v : ℝ) :
    wagerValue ε u v = ((ε * u + (1 - ε) * v : ℝ) : EReal) := by
  rw [wagerValue]
  push_cast
  rfl

/-- **Pascal's wager** (Gilboa, p. 58). With payoffs `∞, -c` for believing and `-∞, 0` for not
believing, any probability `ε > 0` that God exists makes the expected payoff of believing `∞` and
that of not believing `-∞`. -/
theorem claim_6_2_wager (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    wagerValue ε (pascalPayoff c true true) (pascalPayoff c true false) = ⊤ ∧
      wagerValue ε (pascalPayoff c false true) (pascalPayoff c false false) = ⊥ ∧
      wagerValue ε (pascalPayoff c false true) (pascalPayoff c false false) <
        wagerValue ε (pascalPayoff c true true) (pascalPayoff c true false) := by
  simp only [pascalPayoff]
  have h : wagerValue ε ⊥ ((0 : ℝ) : EReal) = ⊥ := by
    rw [wagerValue, EReal.coe_mul_bot_of_pos hε, EReal.bot_add]
  rw [wagerValue_top hε, h]
  exact ⟨rfl, rfl, bot_lt_top⟩

/-- **The infinite punishment is not needed** (Gilboa, footnote 27, p. 58). Believing is still
strictly better if not believing gives any finite payoff `r` when God exists. -/
theorem claim_6_2_no_punishment_needed (c r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    wagerValue ε r ((0 : ℝ) : EReal) < wagerValue ε ⊤ ((-c : ℝ) : EReal) := by
  rw [wagerValue_top hε, wagerValue_coe]
  exact EReal.coe_lt_top _

/-- **Nothing to lose** (Gilboa, p. 59). Without a cost of believing (`c = 0`), believing is weakly
dominant: at least as good in both states, and better if God exists. With a positive cost it is not
dominant, and the argument needs expected payoffs. -/
theorem claim_6_2_weakly_dominant :
    ((∀ s, pascalPayoff 0 false s ≤ pascalPayoff 0 true s) ∧
      ∃ s, pascalPayoff 0 false s < pascalPayoff 0 true s) ∧
      ∀ c : ℝ, 0 < c → ¬ ∀ s, pascalPayoff c false s ≤ pascalPayoff c true s := by
  refine ⟨⟨fun s ↦ ?_, true, bot_lt_top⟩, fun c hc h ↦ ?_⟩
  · cases s <;> simp [pascalPayoff]
  · have h1 := h false
    simp only [pascalPayoff, EReal.coe_le_coe_iff] at h1
    linarith

/-- **A set of priors** (Gilboa, pp. 59-60). If the probability is only known to lie in the interval
`(0, δ)` with `δ ≤ 1`, believing is better for every probability in it. This is so whether the
interval is for the probability that God exists or, as printed, that God does not exist. -/
theorem claim_6_2_set_of_priors (c : ℝ) {δ : ℝ} (hδ : δ ≤ 1) :
    ∀ ε ∈ Set.Ioo 0 δ,
      wagerValue ε ⊥ ((0 : ℝ) : EReal) < wagerValue ε ⊤ ((-c : ℝ) : EReal) ∧
        wagerValue (1 - ε) ⊥ ((0 : ℝ) : EReal) < wagerValue (1 - ε) ⊤ ((-c : ℝ) : EReal) :=
  fun _ hε ↦ ⟨(claim_6_2_wager c hε.1).2.2,
    (claim_6_2_wager c (by linarith [hε.2])).2.2⟩

/-- **A positive probability is needed** (Gilboa, p. 58). For someone certain that God does not
exist and with a cost `c > 0` of believing, not believing is better. -/
theorem claim_6_2_zero_probability {c : ℝ} (hc : 0 < c) :
    wagerValue 0 ⊤ ((-c : ℝ) : EReal) < wagerValue 0 ⊥ ((0 : ℝ) : EReal) := by
  simp only [wagerValue, EReal.coe_zero, zero_mul, zero_add, sub_zero, EReal.coe_one, one_mul]
  exact_mod_cast (by linarith : -c < 0)

/-- **What the infinite payoff does** (Gilboa, pp. 58-59). With a finite reward `R` for believing
and payoff zero for not believing, believing is better if and only if `ε R > (1 - ε) c`. So for each
`ε > 0` a large enough reward suffices, but no finite reward works for all `ε > 0`. -/
theorem claim_6_2_finite_reward {c : ℝ} (hc : 0 < c) :
    (∀ ε R : ℝ, wagerValue ε ((0 : ℝ) : EReal) ((0 : ℝ) : EReal) <
        wagerValue ε R ((-c : ℝ) : EReal) ↔ (1 - ε) * c < ε * R) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀, ∀ R > R₀, (1 - ε) * c < ε * R) ∧
      ∀ R : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * R < (1 - ε) * c := by
  refine ⟨fun ε R ↦ ?_, fun ε hε ↦ ⟨(1 - ε) * c / ε, fun R hR ↦ ?_⟩, fun R ↦ ?_⟩
  · rw [wagerValue_coe, wagerValue_coe, EReal.coe_lt_coe_iff]
    constructor <;> intro _ <;> linarith
  · have := (div_lt_iff₀ hε).1 hR
    linarith
  · have hpos : 0 < |R| + 2 * c := by positivity
    refine ⟨c / (|R| + 2 * c), by positivity, ?_, ?_⟩
    · rw [div_lt_one hpos]
      linarith [abs_nonneg R]
    · have h1 : c / (|R| + 2 * c) * R ≤ c / (|R| + 2 * c) * |R| := by
        gcongr
        exact le_abs_self R
      have h2 : c / (|R| + 2 * c) * |R| + 2 * c * (c / (|R| + 2 * c)) = c := by
        field_simp
      have h3 : 0 < c * (c / (|R| + 2 * c)) := by positivity
      linarith

/-- **The objection of rival gods** (Gilboa, p. 60). Suppose that one god rewards believers and
another rewards non-believers, with positive probabilities `ε` and `ε'`. Neither act is better in
both states, and with finite payoffs otherwise both have infinite expected payoff, so the argument
no longer favours believing. -/
theorem claim_6_2_rival_gods {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (c : ℝ) :
    (¬ ((⊤ : EReal) ≤ ((0 : ℝ) : EReal)) ∧ ¬ ((⊤ : EReal) ≤ ((-c : ℝ) : EReal))) ∧
      (ε : EReal) * ⊤ + (ε' : EReal) * ((-c : ℝ) : EReal) +
          ((1 - ε - ε' : ℝ) : EReal) * ((-c : ℝ) : EReal) =
        (ε : EReal) * ((0 : ℝ) : EReal) + (ε' : EReal) * ⊤ +
          ((1 - ε - ε' : ℝ) : EReal) * ((0 : ℝ) : EReal) := by
  refine ⟨⟨not_le.2 (EReal.coe_lt_top _), not_le.2 (EReal.coe_lt_top _)⟩, ?_⟩
  rw [EReal.coe_mul_top_of_pos hε, EReal.coe_mul_top_of_pos hε']
  simp only [← EReal.coe_mul, EReal.top_add_coe, EReal.coe_add_top]

end Gilboa.StatesEvidence
