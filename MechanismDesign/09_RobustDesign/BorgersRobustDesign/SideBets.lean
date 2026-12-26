/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.CommonPrior
import Mathlib.Tactic.NormNum

/-!
# Side bets

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.7.2 (pp. 185-187).

Agents `i` and `j` bet on the types of the other agents. The bet is added to the payments of a
Bayesian incentive-compatible direct mechanism.

* `isBayesianIC_add`: with quasi-linear utility, payments which are by themselves
  incentive-compatible can be added to every incentive-compatible mechanism.
* `IsBettingEvent`: the conditions (i) and (ii) of Proposition 10.7.
* `proposition_10_7`: the bet preserves Bayesian incentive compatibility, with corrected signs in
  part (v). With the printed signs the statement is false: see the module `SideBetExamples`.
* `claim_10_7_bet_attractive`: exactly the types in `T̂ᵢ` and `T̂ⱼ` gain by the bet.
* `claim_10_7_scaled_bet`, `claim_10_7_unbounded_bet`: bets of any size.

**Departures.** The assumptions that `N ≥ 3` and that `T̂₋ᵢⱼ` is a proper subset follow from the
other assumptions and are omitted. If `p + ε = 1` the printed upper bound for `cᵢ` divides by
zero; `proposition_10_7_general` replaces the bounds by inequalities without division.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T S : ι → Type*} {A : Type*}

/-! ## Beliefs as probabilities of events -/

/-- The types `τ₋ᵢⱼ` of the agents other than `i` and `j`. -/
abbrev OthersTwo (T : ι → Type*) (i j : ι) := (k : {k : ι // k ≠ i ∧ k ≠ j}) → T k

/-- The part `τ₋ᵢⱼ` of the type vector `τ`. -/
def othersTwo (i j : ι) (τ : (k : ι) → T k) : OthersTwo T i j := fun k => τ k

variable [DecidableEq ι]

/-- The probability which the type `x` of agent `i` attaches to a set `E` of type vectors; his own
type is `x`. -/
noncomputable def TypeSpace.beliefProb (𝒯 : TypeSpace Θ T) (i : ι) (x : T i)
    (E : Set ((k : ι) → T k)) : ℝ := prob (𝒯.belief i x) {η | combine i x η ∈ E}

/-- The conditional probability of `E` given `F` in the belief of the type `x` of agent `i`. -/
noncomputable def TypeSpace.beliefCond (𝒯 : TypeSpace Θ T) (i : ι) (x : T i)
    (E F : Set ((k : ι) → T k)) : ℝ :=
  condProb (𝒯.belief i x) {η | combine i x η ∈ E} {η | combine i x η ∈ F}

theorem beliefCond_eq (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) (E F : Set ((k : ι) → T k)) :
    𝒯.beliefCond i x E F = 𝒯.beliefProb i x (E ∩ F) / 𝒯.beliefProb i x F := rfl

/-- The set of type vectors in which the type of agent `j` is in `C`. -/
def typeEvent (j : ι) (C : Set (T j)) : Set ((k : ι) → T k) := {τ | τ j ∈ C}

/-- The set of type vectors in which the types of the agents other than `i, j` are in `E`. -/
def othersEvent (i j : ι) (E : Set (OthersTwo T i j)) : Set ((k : ι) → T k) :=
  {τ | othersTwo i j τ ∈ E}

omit [DecidableEq ι] in
@[simp]
theorem mem_typeEvent {j : ι} {C : Set (T j)} {τ : (k : ι) → T k} :
    τ ∈ typeEvent j C ↔ τ j ∈ C := Iff.rfl

omit [DecidableEq ι] in
@[simp]
theorem mem_othersEvent {i j : ι} {E : Set (OthersTwo T i j)} {τ : (k : ι) → T k} :
    τ ∈ othersEvent i j E ↔ othersTwo i j τ ∈ E := Iff.rfl

theorem othersTwo_combine_left (i j : ι) (x y : T i) (η : Others T i) :
    othersTwo i j (combine i x η) = othersTwo i j (combine i y η) :=
  funext fun k => (combine_ne i x η k.2.1).trans (combine_ne i y η k.2.1).symm

theorem othersTwo_combine_right (i j : ι) (x y : T j) (η : Others T j) :
    othersTwo i j (combine j x η) = othersTwo i j (combine j y η) :=
  funext fun k => (combine_ne j x η k.2.2).trans (combine_ne j y η k.2.2).symm

theorem TypeSpace.beliefProb_mono (𝒯 : TypeSpace Θ T) (i : ι) (x : T i)
    {E F : Set ((k : ι) → T k)} (h : E ⊆ F) : 𝒯.beliefProb i x E ≤ 𝒯.beliefProb i x F := by
  refine expect_mono fun η _ => Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le_one) η
  exact fun ζ (hζ : combine i x ζ ∈ E) => h hζ

/-! ## Payments that can be added to every mechanism -/

/-- With quasi-linear utility, payments which are by themselves incentive-compatible do not
interact with the incentives in the original mechanism (Börgers, p. 187). -/
theorem isBayesianIC_add {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q : ((i : ι) → T i) → A} {t s : ι → ((i : ι) → T i) → ℝ} (h : IsBayesianIC u 𝒯 q t)
    (hs : ∀ i x y, interimPayment 𝒯 s i x x ≤ interimPayment 𝒯 s i x y) :
    IsBayesianIC u 𝒯 q fun i τ => t i τ + s i τ := by
  intro i x y
  have h1 := h i x y
  have h2 := hs i x y
  have h3 : ∀ y, interimPayment 𝒯 (fun i τ => t i τ + s i τ) i x y =
      interimPayment 𝒯 t i x y + interimPayment 𝒯 s i x y := fun y => expect_add _ _ _
  rw [reportUtility_eq, reportUtility_eq] at h1 ⊢
  rw [h3, h3]
  linarith

/-! ## The bet -/

open Classical in
/-- The payments of the bet of size `κ` between `i` and `j` on the event that the types of the other
agents are in `E`. It takes place if `τᵢ ∈ Cᵢ` and `τⱼ ∈ Cⱼ`. Then `i` pays `κ` to `j` if
`τ₋ᵢⱼ ∈ E`, and `j` pays `κ c` to `i` otherwise. -/
noncomputable def sideBet (i j : ι) (Ci : Set (T i)) (Cj : Set (T j)) (E : Set (OthersTwo T i j))
    (c κ : ℝ) (k : ι) (τ : (k : ι) → T k) : ℝ :=
  if τ i ∈ Ci ∧ τ j ∈ Cj then
    (if othersTwo i j τ ∈ E then κ else -(κ * c)) * (if k = i then 1 else if k = j then -1 else 0)
  else 0

/-- Whatever the types are, the payments of the bet add up to zero. -/
theorem sideBet_sum [Fintype ι] {i j : ι} (hij : i ≠ j) (Ci : Set (T i)) (Cj : Set (T j))
    (E : Set (OthersTwo T i j)) (c κ : ℝ) (τ : (k : ι) → T k) :
    ∑ k, sideBet i j Ci Cj E c κ k τ = 0 := by
  unfold sideBet
  split_ifs
  · rw [← Finset.mul_sum]
    have h : ∀ k, (if k = i then (1 : ℝ) else if k = j then -1 else 0) =
        (if k = i then 1 else 0) + (if k = j then -1 else 0) := by
      intro k
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · simp [h1]
    simp [h, Finset.sum_add_distrib]
  · rw [← Finset.mul_sum]
    have h : ∀ k, (if k = i then (1 : ℝ) else if k = j then -1 else 0) =
        (if k = i then 1 else 0) + (if k = j then -1 else 0) := by
      intro k
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · simp [h1]
    simp [h, Finset.sum_add_distrib]
  · simp

/-- Expected value of the bet: `m` is the probability that the other side accepts the bet. -/
theorem expect_bet {X : Type*} (μ : Lottery X) (F E : Set X) (c κ : ℝ) (b : X → ℝ)
    (h1 : ∀ x, x ∈ F → x ∈ E → b x = κ) (h2 : ∀ x, x ∈ F → x ∉ E → b x = -(κ * c))
    (h3 : ∀ x, x ∉ F → b x = 0) :
    expect μ b = κ * (prob μ (E ∩ F) - c * (prob μ F - prob μ (E ∩ F))) := by
  unfold prob
  rw [← expect_sub, ← expect_const_mul, ← expect_sub, ← expect_const_mul]
  refine expect_congr fun x _ => ?_
  by_cases hF : x ∈ F
  · by_cases hE : x ∈ E
    · simp [h1 x hF hE, hF, hE]
    · simp [h2 x hF hE, hF, hE]
  · simp [h3 x hF, hF]

/-- The expected payment of agent `i` in the bet. -/
theorem interimPayment_sideBet_left (𝒯 : TypeSpace Θ T) {i j : ι} (hij : i ≠ j) (Ci : Set (T i))
    (Cj : Set (T j)) (E : Set (OthersTwo T i j)) (c κ : ℝ) (x y : T i) (hy : y ∈ Ci) :
    interimPayment 𝒯 (sideBet i j Ci Cj E c κ) i x y =
      κ * (𝒯.beliefProb i x (othersEvent i j E ∩ typeEvent j Cj) -
        c * (𝒯.beliefProb i x (typeEvent j Cj) -
          𝒯.beliefProb i x (othersEvent i j E ∩ typeEvent j Cj))) := by
  have e1 : ∀ η, combine i y η j = combine i x η j := fun η => by
    rw [combine_ne _ _ _ hij.symm, combine_ne _ _ _ hij.symm]
  have e2 := othersTwo_combine_left i j y x
  refine expect_bet _ {η | combine i x η ∈ typeEvent j Cj}
    {η | combine i x η ∈ othersEvent i j E} c κ _ (fun η h1 h2 => ?_) (fun η h1 h2 => ?_)
    fun η h1 => ?_
  · have h3 : combine i y η j ∈ Cj := by rw [e1]; exact h1
    have h4 : othersTwo i j (combine i y η) ∈ E := by rw [e2]; exact h2
    simp [sideBet, hy, h3, h4]
  · have h3 : combine i y η j ∈ Cj := by rw [e1]; exact h1
    have h4 : othersTwo i j (combine i y η) ∉ E := by rw [e2]; exact h2
    simp [sideBet, hy, h3, h4]
  · have h3 : combine i y η j ∉ Cj := by rw [e1]; exact h1
    simp [sideBet, h3]

/-- The expected payment of agent `j` in the bet. -/
theorem interimPayment_sideBet_right (𝒯 : TypeSpace Θ T) {i j : ι} (hij : i ≠ j) (Ci : Set (T i))
    (Cj : Set (T j)) (E : Set (OthersTwo T i j)) (c κ : ℝ) (x y : T j) (hy : y ∈ Cj) :
    interimPayment 𝒯 (sideBet i j Ci Cj E c κ) j x y =
      -κ * (𝒯.beliefProb j x (othersEvent i j E ∩ typeEvent i Ci) -
        c * (𝒯.beliefProb j x (typeEvent i Ci) -
          𝒯.beliefProb j x (othersEvent i j E ∩ typeEvent i Ci))) := by
  have e1 : ∀ η, combine j y η i = combine j x η i := fun η => by
    rw [combine_ne _ _ _ hij, combine_ne _ _ _ hij]
  have e2 := othersTwo_combine_right i j y x
  refine expect_bet _ {η | combine j x η ∈ typeEvent i Ci}
    {η | combine j x η ∈ othersEvent i j E} c (-κ) _ (fun η h1 h2 => ?_) (fun η h1 h2 => ?_)
    fun η h1 => ?_
  · have h3 : combine j y η i ∈ Ci := by rw [e1]; exact h1
    have h4 : othersTwo i j (combine j y η) ∈ E := by rw [e2]; exact h2
    simp [sideBet, hy, h3, h4, hij.symm]
  · have h3 : combine j y η i ∈ Ci := by rw [e1]; exact h1
    have h4 : othersTwo i j (combine j y η) ∉ E := by rw [e2]; exact h2
    simp [sideBet, hy, h3, h4, hij.symm]
  · have h3 : combine j y η i ∉ Ci := by rw [e1]; exact h1
    simp [sideBet, h3]

/-- There are no payments for a report outside of the set of types that bet. -/
theorem interimPayment_sideBet_zero (𝒯 : TypeSpace Θ T) (i j : ι) (Ci : Set (T i)) (Cj : Set (T j))
    (E : Set (OthersTwo T i j)) (c κ : ℝ) (k : ι) (x y : T k)
    (h : (∃ e : i = k, e ▸ y ∉ Ci) ∨ (∃ e : j = k, e ▸ y ∉ Cj) ∨ (k ≠ i ∧ k ≠ j)) :
    interimPayment 𝒯 (sideBet i j Ci Cj E c κ) k x y = 0 := by
  unfold interimPayment
  rw [expect_congr (g := fun _ => 0) fun η _ => ?_, expect_const]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h2⟩
  · simp only at h
    simp [sideBet, h]
  · simp only at h
    simp [sideBet, h]
  · simp [sideBet, h1, h2]

/-! ## Proposition 10.7 -/

namespace TypeSpace

variable (𝒯 : TypeSpace Θ T) (i j : ι) (Ci : Set (T i)) (Cj : Set (T j))

/-- The conditions (i) and (ii) of **Proposition 10.7** (Börgers, p. 186). Each type of `i` thinks
it possible that `τⱼ ∈ Cⱼ`, and each type of `j` that `τᵢ ∈ Cᵢ`. Conditional on this, the types in
`Cᵢ` attach at most the probability `p - ε` to the event `E` about the types of the other agents,
and those outside of `Cᵢ` at least `p + ε`; for agent `j` it is the other way round. (The book
also asks that `p` and `ε` are in `(0, 1)`.) -/
structure IsBettingEvent (E : Set (OthersTwo T i j)) (p ε : ℝ) : Prop where
  /-- Condition (i) for agent `i`. -/
  pos_left : ∀ x, 0 < 𝒯.beliefProb i x (typeEvent j Cj)
  /-- Condition (i) for agent `j`. -/
  pos_right : ∀ y, 0 < 𝒯.beliefProb j y (typeEvent i Ci)
  /-- Condition (ii) for the types of `i` that bet. -/
  left_mem : ∀ x ∈ Ci, 𝒯.beliefCond i x (othersEvent i j E) (typeEvent j Cj) ≤ p - ε
  /-- Condition (ii) for the types of `i` that do not bet. -/
  left_notMem : ∀ x ∉ Ci, p + ε ≤ 𝒯.beliefCond i x (othersEvent i j E) (typeEvent j Cj)
  /-- Condition (ii) for the types of `j` that bet. -/
  right_mem : ∀ y ∈ Cj, p + ε ≤ 𝒯.beliefCond j y (othersEvent i j E) (typeEvent i Ci)
  /-- Condition (ii) for the types of `j` that do not bet. -/
  right_notMem : ∀ y ∉ Cj, 𝒯.beliefCond j y (othersEvent i j E) (typeEvent i Ci) ≤ p - ε

end TypeSpace

theorem beliefCond_mul {𝒯 : TypeSpace Θ T} {i : ι} {x : T i} {E F : Set ((k : ι) → T k)}
    (h : 0 < 𝒯.beliefProb i x F) :
    𝒯.beliefProb i x (E ∩ F) = 𝒯.beliefCond i x E F * 𝒯.beliefProb i x F :=
  (div_mul_cancel₀ _ h.ne').symm

theorem beliefCond_mem_Icc (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) (E F : Set ((k : ι) → T k)) :
    0 ≤ 𝒯.beliefCond i x E F ∧ 𝒯.beliefCond i x E F ≤ 1 :=
  ⟨div_nonneg (prob_nonneg _ _) (prob_nonneg _ _),
    div_le_one_of_le₀ (𝒯.beliefProb_mono i x Set.inter_subset_right) (prob_nonneg _ _)⟩

/-- The conditions of Proposition 10.7 imply `0 ≤ p - ε` and `p + ε ≤ 1`. -/
theorem TypeSpace.IsBettingEvent.bounds {𝒯 : TypeSpace Θ T} {i j : ι} {Ci : Set (T i)}
    {Cj : Set (T j)}
    {E : Set (OthersTwo T i j)} {p ε : ℝ} (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) :
    0 ≤ p - ε ∧ p + ε ≤ 1 := by
  obtain ⟨y₀⟩ := 𝒯.nonempty j
  obtain ⟨x₀⟩ := 𝒯.nonempty i
  obtain ⟨η, _, hx⟩ := prob_pos_iff.1 (h.pos_right y₀)
  obtain ⟨ζ, _, hy⟩ := prob_pos_iff.1 (h.pos_left x₀)
  exact ⟨(beliefCond_mem_Icc 𝒯 i _ _ _).1.trans (h.left_mem _ hx),
    (h.right_mem _ hy).trans (beliefCond_mem_Icc 𝒯 j _ _ _).2⟩

/-- The gain from the bet is an increasing function of the probability of the event. -/
theorem bet_factor_pos {p ε c : ℝ} (hε : 0 < ε) (hc1 : p - ε < c * (1 - (p - ε)))
    (hc2 : c * (1 - (p + ε)) < p + ε) : 0 < 1 + c := by
  have h : 0 < 2 * ε * (1 + c) := by linarith
  exact pos_of_mul_pos_right h (by positivity)

/-- The expected payment of a type of `i` for a report in `Cᵢ`: negative for the types in `Cᵢ`,
positive for the others. -/
theorem TypeSpace.IsBettingEvent.payment_left {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j)
    {Ci : Set (T i)}
    {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c κ : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : p - ε < c * (1 - (p - ε)))
    (hc2 : c * (1 - (p + ε)) < p + ε) (hκ : 0 < κ) {x y : T i} (hy : y ∈ Ci) :
    (x ∈ Ci → interimPayment 𝒯 (sideBet i j Ci Cj E c κ) i x y < 0) ∧
      (x ∉ Ci → 0 < interimPayment 𝒯 (sideBet i j Ci Cj E c κ) i x y) := by
  have hc := bet_factor_pos hε hc1 hc2
  have hm := h.pos_left x
  rw [interimPayment_sideBet_left 𝒯 hij Ci Cj E c κ x y hy, beliefCond_mul hm]
  have e : ∀ r m, κ * (r * m - c * (m - r * m)) = κ * m * (r * (1 + c) - c) := fun _ _ => by ring
  rw [e]
  refine ⟨fun hx => mul_neg_of_pos_of_neg (mul_pos hκ hm) ?_, fun hx => mul_pos (mul_pos hκ hm) ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (h.left_mem x hx) hc.le]
  · linarith [mul_le_mul_of_nonneg_right (h.left_notMem x hx) hc.le]

/-- The expected payment of a type of `j` for a report in `Cⱼ`: negative for the types in `Cⱼ`,
positive for the others. -/
theorem TypeSpace.IsBettingEvent.payment_right {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j)
    {Ci : Set (T i)}
    {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c κ : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : p - ε < c * (1 - (p - ε)))
    (hc2 : c * (1 - (p + ε)) < p + ε) (hκ : 0 < κ) {x y : T j} (hy : y ∈ Cj) :
    (x ∈ Cj → interimPayment 𝒯 (sideBet i j Ci Cj E c κ) j x y < 0) ∧
      (x ∉ Cj → 0 < interimPayment 𝒯 (sideBet i j Ci Cj E c κ) j x y) := by
  have hc := bet_factor_pos hε hc1 hc2
  have hm := h.pos_right x
  rw [interimPayment_sideBet_right 𝒯 hij Ci Cj E c κ x y hy, beliefCond_mul hm]
  have e : ∀ r m, -κ * (r * m - c * (m - r * m)) = κ * m * (c - r * (1 + c)) := fun _ _ => by ring
  rw [e]
  refine ⟨fun hx => mul_neg_of_pos_of_neg (mul_pos hκ hm) ?_, fun hx => mul_pos (mul_pos hκ hm) ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (h.right_mem x hx) hc.le]
  · linarith [mul_le_mul_of_nonneg_right (h.right_notMem x hx) hc.le]

/-- **Proposition 10.7** (Börgers, pp. 186-187), the bet alone: with payments of any size `κ > 0`
no type gains by a false report in the bet. -/
theorem TypeSpace.IsBettingEvent.payment_truthful {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j)
    {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c κ : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : p - ε < c * (1 - (p - ε)))
    (hc2 : c * (1 - (p + ε)) < p + ε) (hκ : 0 < κ) (k : ι) (x y : T k) :
    interimPayment 𝒯 (sideBet i j Ci Cj E c κ) k x x ≤
      interimPayment 𝒯 (sideBet i j Ci Cj E c κ) k x y := by
  have hz := interimPayment_sideBet_zero 𝒯 i j Ci Cj E c κ k
  by_cases h1 : k = i
  · subst h1
    have h0 : ∀ y ∉ Ci, interimPayment 𝒯 (sideBet k j Ci Cj E c κ) k x y = 0 :=
      fun y hy => hz x y (Or.inl ⟨rfl, hy⟩)
    have hl := fun y hy => h.payment_left hij hε hc1 hc2 hκ (x := x) (y := y) hy
    by_cases hx : x ∈ Ci <;> by_cases hy : y ∈ Ci
    · rw [interimPayment_sideBet_left 𝒯 hij Ci Cj E c κ x x hx,
        interimPayment_sideBet_left 𝒯 hij Ci Cj E c κ x y hy]
    · rw [h0 y hy]; exact ((hl x hx).1 hx).le
    · rw [h0 x hx]; exact ((hl y hy).2 hx).le
    · rw [h0 x hx, h0 y hy]
  by_cases h2 : k = j
  · subst h2
    have h0 : ∀ y ∉ Cj, interimPayment 𝒯 (sideBet i k Ci Cj E c κ) k x y = 0 :=
      fun y hy => hz x y (Or.inr (Or.inl ⟨rfl, hy⟩))
    have hl := fun y hy => h.payment_right hij hε hc1 hc2 hκ (x := x) (y := y) hy
    by_cases hx : x ∈ Cj <;> by_cases hy : y ∈ Cj
    · rw [interimPayment_sideBet_right 𝒯 hij Ci Cj E c κ x x hx,
        interimPayment_sideBet_right 𝒯 hij Ci Cj E c κ x y hy]
    · rw [h0 y hy]; exact ((hl x hx).1 hx).le
    · rw [h0 x hx]; exact ((hl y hy).2 hx).le
    · rw [h0 x hx, h0 y hy]
  · rw [hz x x (Or.inr (Or.inr ⟨h1, h2⟩)), hz x y (Or.inr (Or.inr ⟨h1, h2⟩))]

/-- **Proposition 10.7** (Börgers, pp. 186-187) with bounds for the odds `c` that need no division,
and with bets of any size `κ > 0` (p. 187): adding the bet to a Bayesian incentive-compatible direct
mechanism gives a Bayesian incentive-compatible direct mechanism. -/
theorem proposition_10_7_general {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q : ((i : ι) → T i) → A} {t : ι → ((i : ι) → T i) → ℝ} (hBIC : IsBayesianIC u 𝒯 q t)
    {i j : ι} (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)}
    {p ε c κ : ℝ} (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε)
    (hc1 : p - ε < c * (1 - (p - ε))) (hc2 : c * (1 - (p + ε)) < p + ε) (hκ : 0 < κ) :
    IsBayesianIC u 𝒯 q fun k τ => t k τ + sideBet i j Ci Cj E c κ k τ :=
  isBayesianIC_add hBIC (h.payment_truthful hij hε hc1 hc2 hκ)

/-- The printed bounds for the odds `c` imply the bounds without division. -/
theorem TypeSpace.IsBettingEvent.odds {𝒯 : TypeSpace Θ T} {i j : ι} {Ci : Set (T i)}
    {Cj : Set (T j)}
    {E : Set (OthersTwo T i j)} {p ε c : ℝ} (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε)
    (hc1 : (p - ε) / (1 - (p - ε)) < c) (hc2 : c < (p + ε) / (1 - (p + ε))) :
    p - ε < c * (1 - (p - ε)) ∧ c * (1 - (p + ε)) < p + ε := by
  have hb := h.bounds
  refine ⟨(div_lt_iff₀ (by linarith)).1 hc1, ?_⟩
  rcases hb.2.lt_or_eq with h1 | h1
  · exact (lt_div_iff₀ (by linarith)).1 hc2
  · rw [h1]; norm_num

/-- **Proposition 10.7** (Börgers, pp. 186-187), corrected. Let `(q, t)` be Bayesian
incentive-compatible, and let the conditions (i) and (ii) hold. If `τᵢ ∈ T̂ᵢ` and `τⱼ ∈ T̂ⱼ`, let
`i` pay one more dollar and `j` one less if `τ₋ᵢⱼ ∈ T̂₋ᵢⱼ`, and let `i` pay `c` less and `j` pay
`c` more otherwise; all other payments and the alternative are unchanged. For the stated odds `c`
the new mechanism `(q', t')` is Bayesian incentive-compatible.

In the book the signs in part (v) are reversed; see `proposition_10_7_printed_false`. -/
theorem proposition_10_7 {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q q' : ((i : ι) → T i) → A} {t t' : ι → ((i : ι) → T i) → ℝ} (hBIC : IsBayesianIC u 𝒯 q t)
    {i j : ι} (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)}
    {p ε c : ℝ} (hε : 0 < ε) (h : 𝒯.IsBettingEvent i j Ci Cj E p ε)
    (hc1 : (p - ε) / (1 - (p - ε)) < c) (hc2 : c < (p + ε) / (1 - (p + ε)))
    (iii : q' = q) (iv : ∀ k, k ≠ i → k ≠ j → t' k = t k)
    (v : ∀ τ, τ i ∈ Ci → τ j ∈ Cj →
      (othersTwo i j τ ∈ E → t' i τ = t i τ + 1 ∧ t' j τ = t j τ - 1) ∧
      (othersTwo i j τ ∉ E → t' i τ = t i τ - c ∧ t' j τ = t j τ + c))
    (vi : ∀ τ, τ i ∉ Ci ∨ τ j ∉ Cj → t' i τ = t i τ ∧ t' j τ = t j τ) :
    IsBayesianIC u 𝒯 q' t' := by
  obtain ⟨h1, h2⟩ := h.odds hε hc1 hc2
  have ht : t' = fun k τ => t k τ + sideBet i j Ci Cj E c 1 k τ := by
    funext k τ
    by_cases hki : k = i
    · subst hki
      by_cases hτ : τ k ∈ Ci ∧ τ j ∈ Cj
      · by_cases hE : othersTwo k j τ ∈ E
        · rw [((v τ hτ.1 hτ.2).1 hE).1]; simp [sideBet, hτ, hE]
        · rw [((v τ hτ.1 hτ.2).2 hE).1]; simp [sideBet, hτ, hE, sub_eq_add_neg]
      · rw [(vi τ (not_and_or.1 hτ)).1]; simp only [sideBet, hτ, ↓reduceIte, add_zero]
    by_cases hkj : k = j
    · subst hkj
      by_cases hτ : τ i ∈ Ci ∧ τ k ∈ Cj
      · by_cases hE : othersTwo i k τ ∈ E
        · rw [((v τ hτ.1 hτ.2).1 hE).2]; simp [sideBet, hτ, hE, hij.symm, sub_eq_add_neg]
        · rw [((v τ hτ.1 hτ.2).2 hE).2]; simp [sideBet, hτ, hE, hij.symm]
      · rw [(vi τ (not_and_or.1 hτ)).2]; simp only [sideBet, hτ, ↓reduceIte, add_zero]
    · rw [iv k hki hkj]; simp [sideBet, hki, hkj]
  rw [iii, ht]
  exact proposition_10_7_general hBIC hij h hε h1 h2 one_pos

/-- Text after Proposition 10.7 (Börgers, p. 187): the bet by itself is attractive exactly to the
types in `T̂ᵢ` and `T̂ⱼ`. They expect a negative payment if they bet, and all other types of `i` and
`j` would expect a positive payment. -/
theorem claim_10_7_bet_attractive {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j) {Ci : Set (T i)}
    {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : (p - ε) / (1 - (p - ε)) < c)
    (hc2 : c < (p + ε) / (1 - (p + ε))) :
    (∀ x, ∀ y ∈ Ci, interimPayment 𝒯 (sideBet i j Ci Cj E c 1) i x y < 0 ↔ x ∈ Ci) ∧
      ∀ x, ∀ y ∈ Cj, interimPayment 𝒯 (sideBet i j Ci Cj E c 1) j x y < 0 ↔ x ∈ Cj := by
  obtain ⟨h1, h2⟩ := h.odds hε hc1 hc2
  constructor
  · intro x y hy
    have hl := h.payment_left hij hε h1 h2 one_pos (x := x) hy
    exact ⟨fun hn => by_contra fun hx => lt_asymm hn (hl.2 hx), hl.1⟩
  · intro x y hy
    have hl := h.payment_right hij hε h1 h2 one_pos (x := x) hy
    exact ⟨fun hn => by_contra fun hx => lt_asymm hn (hl.2 hx), hl.1⟩

/-- The size of the bet is a factor of all payments. -/
theorem sideBet_scale (i j : ι) (Ci : Set (T i)) (Cj : Set (T j)) (E : Set (OthersTwo T i j))
    (c κ : ℝ) (k : ι) (τ : (k : ι) → T k) :
    sideBet i j Ci Cj E c κ k τ = κ * sideBet i j Ci Cj E c 1 k τ := by
  unfold sideBet
  split_ifs <;> ring

/-- Text on p. 187 (Börgers): the mechanism remains incentive-compatible if the payments `1` and `c`
of the bet are replaced by `κ` and `κ c`, for every `κ > 0`. -/
theorem claim_10_7_scaled_bet {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q : ((i : ι) → T i) → A} {t : ι → ((i : ι) → T i) → ℝ} (hBIC : IsBayesianIC u 𝒯 q t)
    {i j : ι} (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)}
    {p ε c κ : ℝ} (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε)
    (hc1 : (p - ε) / (1 - (p - ε)) < c) (hc2 : c < (p + ε) / (1 - (p + ε))) (hκ : 0 < κ) :
    IsBayesianIC u 𝒯 q fun k τ => t k τ + κ * sideBet i j Ci Cj E c 1 k τ := by
  obtain ⟨h1, h2⟩ := h.odds hε hc1 hc2
  have h3 := proposition_10_7_general hBIC hij h hε h1 h2 hκ
  simp only [sideBet_scale i j Ci Cj E c κ] at h3
  exact h3

/-- Text on p. 187 (Börgers): agents with inconsistent beliefs are willing to enter arbitrarily
large bets. For every type that bets, the expected gain exceeds every bound `K` if the bet is large
enough. -/
theorem claim_10_7_unbounded_bet {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j) {Ci : Set (T i)}
    {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : (p - ε) / (1 - (p - ε)) < c)
    (hc2 : c < (p + ε) / (1 - (p + ε))) (K : ℝ) :
    (∀ x ∈ Ci, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, interimPayment 𝒯 (sideBet i j Ci Cj E c κ) i x x ≤ -K) ∧
      ∀ x ∈ Cj, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, interimPayment 𝒯 (sideBet i j Ci Cj E c κ) j x x ≤ -K := by
  have hsc : ∀ κ k (x : T k), interimPayment 𝒯 (sideBet i j Ci Cj E c κ) k x x =
      κ * interimPayment 𝒯 (sideBet i j Ci Cj E c 1) k x x := by
    intro κ k x
    unfold interimPayment
    rw [← expect_const_mul]
    exact congrArg _ (funext fun η => sideBet_scale i j Ci Cj E c κ k _)
  have hk : ∀ r : ℝ, r < 0 → ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, κ * r ≤ -K := by
    intro r hr
    refine ⟨-K / r, fun κ hκ => ?_⟩
    have := mul_le_mul_of_nonpos_right hκ hr.le
    rwa [div_mul_cancel₀ _ hr.ne] at this
  obtain ⟨h1, h2⟩ := claim_10_7_bet_attractive hij h hε hc1 hc2
  constructor
  · intro x hx
    obtain ⟨κ₀, hκ⟩ := hk _ ((h1 x x hx).2 hx)
    exact ⟨κ₀, fun κ hκ' => (hsc κ i x).trans_le (hκ κ hκ')⟩
  · intro x hx
    obtain ⟨κ₀, hκ⟩ := hk _ ((h2 x x hx).2 hx)
    exact ⟨κ₀, fun κ hκ' => (hsc κ j x).trans_le (hκ κ hκ')⟩

end Borgers.RobustDesign
