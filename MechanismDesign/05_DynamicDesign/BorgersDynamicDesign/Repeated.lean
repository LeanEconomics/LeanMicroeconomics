/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.PostedPriceOptimal

/-!
# Dynamic allocations

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.3 (pp. 228-231) and
endnote 1.

* `RepeatedMechanism` (Definition 11.4), `RepeatedMechanism.IsIC` (Definition 11.5),
  `RepeatedMechanism.IsIR` (Definition 11.6).
* `RepeatedMechanism.average`: the static mechanism `(q̂ˢ, t̂ˢ)` of the proof of Proposition 11.12.
* `proposition_11_12`: repeating the optimal posted price is optimal. `proposition_11_12_general`:
  so is every sequence of optimal static mechanisms, deterministic or not.
  `proposition_11_12_iff`: a dynamic mechanism is optimal iff its average is an optimal static
  mechanism.
* `proposition_11_12_all_procedures`: the same bound for every way of selling in which the
  buyer's behaviour can influence what happens later.
* `claim_11_3_no_response`: if the optimal price is unique, no optimal mechanism responds to the
  buyer's behaviour.
* `claim_11_3_lower_after_refusal`, `claim_11_3_raise_printed_false`, `claim_11_3_waiting`: the
  discussion of commitment on pp. 230-231. The book's remark that a purchase makes it
  profitable to raise the price is false.
* `endnote_11_1`: with different discount factors the gains from trade are unbounded.

The periods are `0, …, T - 1`, and the payoffs of period `τ` have the weight `δ^τ`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Borgers.Screening MWG.MechanismDesign

/-- **Definition 11.4** (Börgers, pp. 228-229, printed without number). A dynamic direct mechanism:
for each period `τ` and each report the probability of getting the good and the payment. -/
structure RepeatedMechanism (T : ℕ) where
  q : Fin T → ℝ → ℝ
  t : Fin T → ℝ → ℝ

/-- The sum `β` of the discount factors (Börgers, p. 230). -/
def discountSum (δ : ℝ) (T : ℕ) : ℝ := ∑ τ : Fin T, δ ^ (τ : ℕ)

/-- `β = (1 - δ^T)/(1 - δ)` (Börgers, p. 230). -/
theorem claim_11_3_beta {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (T : ℕ) :
    discountSum δ T = (1 - δ ^ T) / (1 - δ) := by
  rw [discountSum, Fin.sum_univ_eq_sum_range (fun i => δ ^ i) T, geom_sum_eq hδ.2.ne,
    ← neg_div_neg_eq, neg_sub, neg_sub]

theorem discountSum_pos {δ : ℝ} (hδ : 0 ≤ δ) {T : ℕ} (hT : 0 < T) : 0 < discountSum δ T := by
  have h : δ ^ ((⟨0, hT⟩ : Fin T) : ℕ) ≤ discountSum δ T :=
    Finset.single_le_sum (f := fun τ : Fin T => δ ^ (τ : ℕ)) (fun τ _ => pow_nonneg hδ _)
      (Finset.mem_univ _)
  rw [pow_zero] at h
  linarith

namespace RepeatedMechanism

variable {T : ℕ} (K : RepeatedMechanism T) (δ : ℝ)

/-- The utility of type `θ` who reports `r` (Börgers, pp. 228-229). -/
def report (θ r : ℝ) : ℝ := ∑ τ : Fin T, δ ^ (τ : ℕ) * (θ * K.q τ r - K.t τ r)

/-- The utility `u(θ)` from telling the truth (Börgers, p. 229). -/
def payoff (θ : ℝ) : ℝ := K.report δ θ θ

/-- **Definition 11.5** (Börgers, p. 229): incentive compatibility on the type set `S`. -/
def IsIC (S : Set ℝ) : Prop := ∀ θ ∈ S, ∀ r ∈ S, K.report δ θ r ≤ K.payoff δ θ

/-- **Definition 11.6** (Börgers, p. 229): individual rationality on the type set `S`. -/
def IsIR (S : Set ℝ) : Prop := ∀ θ ∈ S, 0 ≤ K.payoff δ θ

/-- The mechanisms from which the seller can choose: the allocations are probabilities, and the
mechanism is incentive compatible and individually rational. -/
def IsFeasible (S : Set ℝ) : Prop :=
  (∀ τ, ∀ θ ∈ S, K.q τ θ ∈ Set.Icc (0 : ℝ) 1) ∧ K.IsIC δ S ∧ K.IsIR δ S

/-- The seller's expected utility `E[∑ δ^τ t_τ(θ)]` (Börgers, p. 230). -/
noncomputable def revenue (m : Measure ℝ) : ℝ := ∫ θ, ∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ ∂m

/-- The mechanism maximises the seller's expected utility among all feasible mechanisms. -/
def IsOptimal (m : Measure ℝ) (S : Set ℝ) : Prop :=
  K.IsFeasible δ S ∧ ∀ K' : RepeatedMechanism T, K'.IsFeasible δ S → K'.revenue δ m ≤ K.revenue δ m

/-- **The static mechanism `(q̂ˢ, t̂ˢ)`** of the proof of Proposition 11.12 (Börgers, p. 230): the
discounted averages over the periods. -/
noncomputable def average : DirectMechanism where
  q θ := (∑ τ : Fin T, δ ^ (τ : ℕ) * K.q τ θ) / discountSum δ T
  t θ := (∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ) / discountSum δ T

/-- The dynamic mechanism that uses the static mechanism `P τ` in period `τ`. -/
def ofPeriods (P : Fin T → DirectMechanism) : RepeatedMechanism T where
  q τ := (P τ).q
  t τ := (P τ).t

variable {K δ}

theorem report_eq (hβ : discountSum δ T ≠ 0) (θ r : ℝ) : K.report δ θ r =
    discountSum δ T * (θ * (K.average δ).q r - (K.average δ).t r) := by
  have e : K.report δ θ r = θ * (∑ τ : Fin T, δ ^ (τ : ℕ) * K.q τ r) -
      ∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ r := by
    rw [report, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [e, average]
  field_simp

theorem revenue_eq (hβ : discountSum δ T ≠ 0) (m : Measure ℝ) :
    K.revenue δ m = discountSum δ T * (K.average δ).revenue m := by
  have e : (K.average δ).revenue m = K.revenue δ m / discountSum δ T := integral_div _ _
  rw [e, mul_div_cancel₀ _ hβ]

/-- **The key step of the proof of Proposition 11.12** (Börgers, p. 230): if a dynamic mechanism is
incentive compatible and individually rational, then so is the static mechanism of its
averages. The converse holds if the allocations of all periods are probabilities. -/
theorem average_isFeasible_iff (hδ : 0 ≤ δ) (hT : 0 < T) {S : Set ℝ}
    (hq : ∀ τ, ∀ θ ∈ S, K.q τ θ ∈ Set.Icc (0 : ℝ) 1) :
    K.IsFeasible δ S ↔ (K.average δ).IsFeasible S := by
  have hβ := discountSum_pos hδ hT
  have hu : (K.average δ).IsUnitAlloc S := fun θ hθ => by
    refine ⟨div_nonneg (Finset.sum_nonneg fun τ _ =>
      mul_nonneg (pow_nonneg hδ _) (hq τ θ hθ).1) hβ.le, (div_le_one hβ).2 ?_⟩
    exact Finset.sum_le_sum fun τ _ => mul_le_of_le_one_right (pow_nonneg hδ _) (hq τ θ hθ).2
  have h1 : K.IsIC δ S ↔ (K.average δ).IsIC S := by
    refine forall₂_congr fun θ _ => forall₂_congr fun r _ => ?_
    rw [payoff, report_eq hβ.ne', report_eq hβ.ne', mul_le_mul_iff_right₀ hβ]
    rfl
  have h2 : K.IsIR δ S ↔ (K.average δ).IsIR S := by
    refine forall₂_congr fun θ _ => ?_
    rw [payoff, report_eq hβ.ne', mul_nonneg_iff_of_pos_left hβ]
    rfl
  exact ⟨fun h => ⟨hu, h1.1 h.2.1, h2.1 h.2.2⟩, fun h => ⟨hq, h1.2 h.2.1, h2.2 h.2.2⟩⟩

/-- The average of a repeated static mechanism is this mechanism. -/
theorem average_repeat (hβ : discountSum δ T ≠ 0) (P : DirectMechanism) :
    ((ofPeriods fun _ => P : RepeatedMechanism T).average δ) = P := by
  unfold average ofPeriods
  simp only [← Finset.sum_mul]
  change (⟨fun θ => discountSum δ T * P.q θ / discountSum δ T,
    fun θ => discountSum δ T * P.t θ / discountSum δ T⟩ : DirectMechanism) = P
  simp only [mul_div_cancel_left₀ _ hβ]

end RepeatedMechanism

open RepeatedMechanism

variable {T : ℕ} {δ : ℝ} {m : Measure ℝ} {S : Set ℝ}

/-- **Proposition 11.12, characterisation** (Börgers, p. 230). A feasible dynamic mechanism is
optimal iff the static mechanism of its discounted averages is an optimal static mechanism. This
holds for every distribution of the type and every type set. -/
theorem proposition_11_12_iff (hδ : 0 ≤ δ) (hT : 0 < T) {K : RepeatedMechanism T}
    (hK : K.IsFeasible δ S) : K.IsOptimal δ m S ↔ (K.average δ).IsOptimal m S := by
  have hβ := discountSum_pos hδ hT
  constructor
  · intro h
    refine ⟨(average_isFeasible_iff hδ hT hK.1).1 hK, fun P hP => ?_⟩
    have h1 : (ofPeriods fun _ => P : RepeatedMechanism T).IsFeasible δ S := by
      refine (average_isFeasible_iff (K := ofPeriods fun _ => P) hδ hT fun _ => hP.1).2 ?_
      rwa [average_repeat hβ.ne']
    have h2 := h.2 _ h1
    rw [revenue_eq hβ.ne', revenue_eq hβ.ne', average_repeat hβ.ne'] at h2
    exact le_of_mul_le_mul_left h2 hβ
  · intro h
    refine ⟨hK, fun K' hK' => ?_⟩
    rw [revenue_eq hβ.ne', revenue_eq hβ.ne']
    exact mul_le_mul_of_nonneg_left
      (h.2 _ ((average_isFeasible_iff hδ hT hK'.1).1 hK')) hβ.le

/-- **Proposition 11.12 for any static optimum** (Börgers, p. 230). If `P` is an optimal static
mechanism, deterministic or stochastic, then using `P` in every period is optimal among all dynamic
mechanisms, with `β` times the static revenue. -/
theorem proposition_11_12_repeat (hδ : 0 ≤ δ) (hT : 0 < T) {P : DirectMechanism}
    (hP : P.IsOptimal m S) : (ofPeriods fun _ => P : RepeatedMechanism T).IsOptimal δ m S ∧
      (ofPeriods fun _ => P : RepeatedMechanism T).revenue δ m =
        discountSum δ T * P.revenue m := by
  have hβ := (discountSum_pos hδ hT).ne'
  have h1 : (ofPeriods fun _ => P : RepeatedMechanism T).IsFeasible δ S := by
    refine (average_isFeasible_iff (K := ofPeriods fun _ => P) hδ hT fun _ => hP.1.1).2 ?_
    rw [average_repeat hβ]
    exact hP.1
  refine ⟨(proposition_11_12_iff hδ hT h1).2 ?_, ?_⟩
  · rwa [average_repeat hβ]
  · rw [revenue_eq hβ, average_repeat hβ]

/-- **Different static optima in different periods.** If every `P τ` is an optimal static mechanism
with an integrable payment, then using `P τ` in period `τ` is optimal. So with two optimal prices
the price may change over time, and the optimal dynamic mechanism is not unique. -/
theorem proposition_11_12_general (hδ : 0 ≤ δ) (hT : 0 < T) {P : Fin T → DirectMechanism}
    (hP : ∀ τ, (P τ).IsOptimal m S) (hi : ∀ τ, Integrable (P τ).t m) :
    (ofPeriods P).IsOptimal δ m S := by
  have hF : (ofPeriods P).IsFeasible δ S := by
    refine ⟨fun τ => (hP τ).1.1, fun θ hθ r hr => ?_, fun θ hθ => ?_⟩
    · exact Finset.sum_le_sum fun τ _ =>
        mul_le_mul_of_nonneg_left ((hP τ).1.2.1 θ hθ r hr) (pow_nonneg hδ _)
    · change 0 ≤ ∑ τ : Fin T, δ ^ (τ : ℕ) * (P τ).payoff θ
      exact Finset.sum_nonneg fun τ _ => mul_nonneg (pow_nonneg hδ _) ((hP τ).1.2.2 θ hθ)
  have h0 := hP ⟨0, hT⟩
  obtain ⟨h1, h2⟩ := proposition_11_12_repeat (δ := δ) hδ hT h0
  refine ⟨hF, fun K' hK' => (h1.2 K' hK').trans ?_⟩
  have e : (ofPeriods P).revenue δ m = ∑ τ : Fin T, ∫ θ, δ ^ (τ : ℕ) * (P τ).t θ ∂m :=
    integral_finsetSum _ fun τ _ => (hi τ).const_mul _
  rw [h2, e, discountSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun τ _ => ?_
  refine (mul_le_mul_of_nonneg_left ((hP τ).2 _ h0.1) (pow_nonneg hδ _)).trans ?_
  exact (integral_const_mul _ _).ge

/-- **Proposition 11.12** (Börgers, pp. 229-230). Let the type have a positive density on
`[θ̲, θ̄]`, `θ̲ ≥ 0`, let `p*` maximise `p (1 - F(p))`, and let `(qˢ, tˢ)` be the posted price `p*`:
types `θ ≥ p*` get the good and pay `p*`, the others get nothing and pay nothing. Then the
repetition of this mechanism in all periods is optimal among all incentive compatible and
individually rational dynamic mechanisms. The seller's expected utility is
`p* (1 - F(p*)) β`. -/
theorem proposition_11_12 (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ} (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p))
    (hδ : 0 ≤ δ) (hT : 0 < T) {K : RepeatedMechanism T}
    (hK : ∀ τ θ, K.q τ θ = (if p ≤ θ then 1 else 0) ∧ K.t τ θ = if p ≤ θ then p else 0) :
    K.IsOptimal δ D.measure (Set.Icc D.lo D.hi) ∧
      K.revenue δ D.measure = p * (1 - D.cdf p) * discountSum δ T := by
  have := D.isProbabilityMeasure
  have e : K = ofPeriods fun _ => postedPrice p 1 := by
    have h1 : ∀ θ, (postedPrice p 1).q θ = if p ≤ θ then 1 else 0 := fun θ => by
      simp only [postedPrice]
      rcases lt_trichotomy p θ with h | h | h
      · simp only [h, h.le, ↓reduceIte]
      · simp [h]
      · simp only [not_lt.2 h.le, not_le.2 h, h.ne, ↓reduceIte]
    have h2 : ∀ θ, (postedPrice p 1).t θ = if p ≤ θ then p else 0 := fun θ => by
      have : (postedPrice p 1).t θ = p * (postedPrice p 1).q θ := rfl
      rw [this, h1]
      split_ifs <;> ring
    change (⟨K.q, K.t⟩ : RepeatedMechanism T) = ⟨fun _ => _, fun _ => _⟩
    congr 1
    · funext τ θ
      rw [(hK τ θ).1, h1]
    · funext τ θ
      rw [(hK τ θ).2, h2]
  have hP : (postedPrice p 1).IsOptimal D.measure (Set.Icc D.lo D.hi) := by
    refine proposition_2_5_general h0 D.lo_lt_hi.le D.measure_compl_Icc fun p' hp' => ?_
    rw [D.measureReal_Ici hp, D.measureReal_Ici hp']
    exact hmax p' hp'
  obtain ⟨h1, h2⟩ := proposition_11_12_repeat (δ := δ) hδ hT hP
  rw [e]
  refine ⟨h1, ?_⟩
  rw [h2, postedPrice_one_revenue, D.measureReal_Ici hp, mul_comm]

/-- **Every selling procedure** (Börgers, pp. 230-231). Let the seller commit to any procedure over
the `T` periods, in which what happens later may depend on the buyer's earlier behaviour. A complete
plan `s` of the buyer leads to the probabilities `win s τ` and the expected payments `pay s τ`. If
every type `θ` chooses a best plan `σ θ`, and gets at least zero, then the seller earns at most what
he earns with the constant price `p*`: "any mechanism that responds to the buyer's buying behaviour"
cannot do better, because the buyer adapts her behaviour. -/
theorem proposition_11_12_all_procedures (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ}
    (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p))
    (hδ : 0 ≤ δ) (hT : 0 < T) {A : Type*} (win pay : A → Fin T → ℝ)
    (hw : ∀ s τ, win s τ ∈ Set.Icc (0 : ℝ) 1) (σ : ℝ → A)
    (hσ : ∀ θ ∈ Set.Icc D.lo D.hi, ∀ s, ∑ τ : Fin T, δ ^ (τ : ℕ) * (θ * win s τ - pay s τ) ≤
      ∑ τ : Fin T, δ ^ (τ : ℕ) * (θ * win (σ θ) τ - pay (σ θ) τ))
    (hir : ∀ θ ∈ Set.Icc D.lo D.hi,
      0 ≤ ∑ τ : Fin T, δ ^ (τ : ℕ) * (θ * win (σ θ) τ - pay (σ θ) τ)) :
    ∫ θ, ∑ τ : Fin T, δ ^ (τ : ℕ) * pay (σ θ) τ ∂D.measure ≤
      p * (1 - D.cdf p) * discountSum δ T := by
  set K₀ : RepeatedMechanism T :=
    ⟨fun _ θ => if p ≤ θ then 1 else 0, fun _ θ => if p ≤ θ then p else 0⟩ with hK₀
  obtain ⟨h1, h2⟩ := proposition_11_12 (K := K₀) D h0 hp hmax hδ hT fun _ _ => ⟨rfl, rfl⟩
  rw [← h2]
  exact h1.2 ⟨fun τ θ => win (σ θ) τ, fun τ θ => pay (σ θ) τ⟩
    ⟨fun τ θ _ => hw _ τ, fun θ hθ r _ => hσ θ hθ (σ r), hir⟩

/-- **No optimal mechanism responds to the buyer's behaviour** (Börgers, pp. 230-231: "the
mechanism does not display any real dynamics", "any mechanism that responds to the buyer's buying
behavior is suboptimal"), if the optimal price `p*` is unique and `δ > 0`. In every optimal dynamic
mechanism types above `p*` get the good in every period, and types below `p*` in no period; the
present value of the payments is `p* β` and `0`. (How the payments are spread over the periods is
not determined.) -/
theorem claim_11_3_no_response (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ}
    (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' ≠ p → p' * (1 - D.cdf p') < p * (1 - D.cdf p))
    (hδ : 0 < δ) (hT : 0 < T) {K : RepeatedMechanism T}
    (hK : K.IsOptimal δ D.measure (Set.Icc D.lo D.hi)) : ∀ θ ∈ Set.Icc D.lo D.hi,
      (p < θ → (∀ τ, K.q τ θ = 1) ∧
        ∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ = p * discountSum δ T) ∧
      (θ < p → (∀ τ, K.q τ θ = 0) ∧ ∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ = 0) := by
  have hβ := discountSum_pos hδ.le hT
  obtain ⟨h1, h2, -⟩ := proposition_2_5_unique_density D h0 hp hmax
    ((proposition_11_12_iff hδ.le hT hK.1).1 hK)
  intro θ hθ
  have hq := fun τ => hK.1.1 τ θ hθ
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h1 θ hθ h
    refine ⟨fun τ => ?_, (div_eq_iff hβ.ne').1 h4⟩
    have h5 : ∑ τ : Fin T, δ ^ (τ : ℕ) * K.q τ θ = 1 * discountSum δ T :=
      (div_eq_iff hβ.ne').1 h3
    have h6 : ∑ τ : Fin T, δ ^ (τ : ℕ) * (1 - K.q τ θ) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [h5, discountSum]
      ring
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
      mul_nonneg (pow_nonneg hδ.le _) (sub_nonneg.2 (hq τ).2)).1 h6 τ (Finset.mem_univ _)
    linarith [(mul_eq_zero.1 h7).resolve_left (pow_ne_zero _ hδ.ne')]
  · intro h
    obtain ⟨h3, h4⟩ := h2 θ hθ h
    refine ⟨fun τ => ?_, (div_eq_zero_iff.1 h4).resolve_right hβ.ne'⟩
    have h5 : ∑ τ : Fin T, δ ^ (τ : ℕ) * K.q τ θ = 0 :=
      (div_eq_zero_iff.1 h3).resolve_right hβ.ne'
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
      mul_nonneg (pow_nonneg hδ.le _) (hq τ).1).1 h5 τ (Finset.mem_univ _)
    exact (mul_eq_zero.1 h7).resolve_left (pow_ne_zero _ hδ.ne')

/-- **An instance** (types uniform on `[0, 1]`): repeating the price `1/2` is optimal, it earns
`β/4`, and in every optimal mechanism the types above `1/2` get the good in every period and the
types below `1/2` in no period. -/
theorem proposition_11_12_uniform (hδ : 0 < δ) (hT : 0 < T) :
    (ofPeriods fun _ => postedPrice (1 / 2) 1 : RepeatedMechanism T).IsOptimal δ
      uniform01.measure (Set.Icc 0 1) ∧
    (ofPeriods fun _ => postedPrice (1 / 2) 1 : RepeatedMechanism T).revenue δ
      uniform01.measure = discountSum δ T * (1 / 4) ∧
    ∀ K : RepeatedMechanism T, K.IsOptimal δ uniform01.measure (Set.Icc 0 1) →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ τ, (1 / 2 < θ → K.q τ θ = 1) ∧ (θ < 1 / 2 → K.q τ θ = 0) := by
  obtain ⟨h1, h2, -⟩ := proposition_2_5_uniform
  obtain ⟨h3, h4⟩ := proposition_11_12_repeat (δ := δ) hδ.le hT h1
  refine ⟨h3, by rw [h4, h2], fun K hK θ hθ τ => ?_⟩
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc uniform01.lo uniform01.hi :=
    ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) ≤ 1 by norm_num⟩
  have h5 := claim_11_3_no_response uniform01 le_rfl hmem (fun p' hp' hne => ?_) hδ hT hK θ hθ
  · exact ⟨fun h => (h5.1 h).1 τ, fun h => (h5.2 h).1 τ⟩
  · rw [uniform01_cdf hp', uniform01_cdf hmem]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne)]

/-! ### Commitment -/

/-- **After a refusal both sides gain from a lower price** (Börgers, pp. 230-231). If the buyer
refuses the price `p`, then `θ < p`, and she will never buy at `p`. For every lower price `p' > 0`
in the support, the seller, who has no cost, earns a positive expected amount given `θ < p`,
instead of zero, and every type `θ ∈ (p', p)` gains `θ - p' > 0`. So the optimal mechanism is not
renegotiation-proof. -/
theorem claim_11_3_lower_after_refusal (D : TypeDensity) {p p' : ℝ}
    (hp : p ≤ D.hi) (hp' : D.lo ≤ p') (h0 : 0 < p') (h : p' < p) :
    0 < p' * (D.measure.real (Set.Ici p' ∩ Set.Iio p) / D.measure.real (Set.Iio p)) ∧
    p * (D.measure.real (Set.Ici p ∩ Set.Iio p) / D.measure.real (Set.Iio p)) = 0 ∧
    ∀ θ ∈ Set.Ioo p' p, θ - p < 0 ∧ 0 < θ - p' := by
  have := D.isProbabilityMeasure
  have h1 : 0 < D.measure.real (Set.Ici p' ∩ Set.Iio p) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    refine ((D.measure_Ioo_pos hp' h hp).trans_le (measure_mono fun x hx => ?_)).ne'
    exact ⟨hx.1.le, hx.2⟩
  have h2 : 0 < D.measure.real (Set.Iio p) :=
    h1.trans_le (measureReal_mono Set.inter_subset_right)
  refine ⟨mul_pos h0 (div_pos h1 h2), ?_, fun θ hθ => ⟨sub_neg.2 hθ.2, sub_pos.2 hθ.1⟩⟩
  have e : Set.Ici p ∩ Set.Iio p = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
    exact fun h => absurd h.2 (not_lt.2 h.1)
  rw [e, measureReal_empty, zero_div, mul_zero]

/-- **It is not profitable to raise the price after a purchase** (Börgers, p. 231). The book says
that buying at `p*` "reveals to the seller that her valuation exceeds `p*`, which makes it
profitable for the seller to raise the price a little bit". This is false: given `θ ≥ p*`, the
price `p*` earns `p*` for sure, and a higher price `p'` earns `p' Pr(θ ≥ p' | θ ≥ p*)`, which is
at most `p*`, and strictly less if `p*` is the only optimal price. -/
theorem claim_11_3_raise_printed_false (D : TypeDensity) {p : ℝ} (hp : p ∈ Set.Ico D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p)) :
    p * (D.measure.real (Set.Ici p) / D.measure.real (Set.Ici p)) = p ∧
    (∀ p' ∈ Set.Icc p D.hi,
      p' * (D.measure.real (Set.Ici p') / D.measure.real (Set.Ici p)) ≤ p) ∧
    ∀ p' ∈ Set.Icc p D.hi, p' * (1 - D.cdf p') ≠ p * (1 - D.cdf p) →
      p' * (D.measure.real (Set.Ici p') / D.measure.real (Set.Ici p)) < p := by
  have := D.isProbabilityMeasure
  have hp1 : p ∈ Set.Icc D.lo D.hi := Set.Ico_subset_Icc_self hp
  have h1 : 0 < D.measure.real (Set.Ici p) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    refine ((D.measure_Ioo_pos hp.1 hp.2 le_rfl).trans_le (measure_mono fun x hx => ?_)).ne'
    exact hx.1.le
  have hle : ∀ p' ∈ Set.Icc p D.hi, p' ∈ Set.Icc D.lo D.hi := fun p' h =>
    ⟨hp.1.trans h.1, h.2⟩
  refine ⟨by rw [div_self h1.ne', mul_one], fun p' h => ?_, fun p' h hne => ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ h1, D.measureReal_Ici hp1, D.measureReal_Ici (hle p' h)]
    exact hmax p' (hle p' h)
  · rw [← mul_div_assoc, div_lt_iff₀ h1, D.measureReal_Ici hp1, D.measureReal_Ici (hle p' h)]
    exact lt_of_le_of_ne (hmax p' (hle p' h)) hne

/-- **A responsive price changes the buyer's behaviour** (Börgers, p. 231). Let the price in the
first of two periods be `p`, and in the second period `p` after a purchase and `p' < p` after a
refusal. Then buying in both periods gives type `θ` the utility `(1 + δ)(θ - p)`, and waiting for
the lower price gives `δ (θ - p')`. If the buyer discounts the future with `δ > 0`, then the types
in `(p, p + δ (p - p'))`, who would buy at a constant price `p`, prefer to refuse. -/
theorem claim_11_3_waiting (hδ : 0 < δ) {p p' : ℝ} (h : p' < p) :
    p < p + δ * (p - p') ∧ ∀ θ ∈ Set.Ioo p (p + δ * (p - p')),
      0 < (θ - p) + δ * (θ - p) ∧ (θ - p) + δ * (θ - p) < δ * (θ - p') := by
  have h1 : 0 < δ * (p - p') := mul_pos hδ (sub_pos.2 h)
  refine ⟨by linarith, fun θ hθ => ?_⟩
  have h2 : 0 < δ * (θ - p) := mul_pos hδ (sub_pos.2 hθ.1)
  constructor
  · linarith [hθ.1]
  · linarith [hθ.2]

/-- **Endnote 1** (Börgers, p. 234). If the buyer and the seller have different discount factors and
there are at least two periods, then money transfers between the periods alone make both of them
better off by any amount: "the intertemporal gains of trade are infinite". With a common discount
factor the transfers `t` give the buyer `-x` if they give the seller `x`. -/
theorem endnote_11_1 {δB δS : ℝ} (hne : δB ≠ δS) (hT : 2 ≤ T) :
    (∀ N : ℝ, ∃ t : Fin T → ℝ,
      N ≤ -∑ τ : Fin T, δB ^ (τ : ℕ) * t τ ∧ N ≤ ∑ τ : Fin T, δS ^ (τ : ℕ) * t τ) ∧
    ∀ t : Fin T → ℝ, (-∑ τ : Fin T, δB ^ (τ : ℕ) * t τ) + ∑ τ : Fin T, δB ^ (τ : ℕ) * t τ = 0 := by
  refine ⟨fun N => ?_, fun t => neg_add_cancel _⟩
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
  -- pay `x` in the first period and `y` in the second
  have key : ∀ (d x y : ℝ), ∑ τ : Fin (n + 2), d ^ (τ : ℕ) *
      (if (τ : ℕ) = 0 then x else if (τ : ℕ) = 1 then y else 0) = x + d * y := by
    intro d x y
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp
  have hd : δS - δB ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set y := 2 * |N| / (δS - δB) with hy
  refine ⟨fun τ => if (τ : ℕ) = 0 then -((δB + δS) / 2 * y) else if (τ : ℕ) = 1 then y else 0,
    ?_, ?_⟩
  · rw [key]
    have : -(-((δB + δS) / 2 * y) + δB * y) = (δS - δB) * y / 2 := by ring
    rw [this, hy, mul_div_cancel₀ _ hd, mul_div_cancel_left₀ _ two_ne_zero]
    exact le_abs_self N
  · rw [key]
    have : -((δB + δS) / 2 * y) + δS * y = (δS - δB) * y / 2 := by ring
    rw [this, hy, mul_div_cancel₀ _ hd, mul_div_cancel_left₀ _ two_ne_zero]
    exact le_abs_self N

end Borgers.DynamicDesign
