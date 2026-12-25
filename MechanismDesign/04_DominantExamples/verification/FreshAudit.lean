import BorgersBayesianExamples.BayesianRevelation
import BorgersBayesianExamples.PublicGoods
import BorgersBayesianExamples.StandardAuctions
import BorgersBayesianExamples.ThresholdAuction
import BorgersBayesianExamples.PublicOptimal
import BorgersBayesianExamples.TradeImpossibility
import BorgersBayesianExamples.TradeUniform
import Mathlib.MeasureTheory.Measure.Stieltjes
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dominant strategies and ex post individual rationality

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 4.1-4.2.3 (pp. 76-81), in the
generality used by all examples of Chapter 4.

* The agents form a type `ι`; agent `i`'s type lies in `[lo i, hi i]`. No distribution of the types
  is involved. A direct mechanism is a `BayesianExamples.DirectMechanism ι`, as in Chapter 3: at the
  reports `θ` agent `i` has the allocation `q θ i` and pays `t θ i`, and his utility is
  `θ i * q θ i - t θ i`. The allocation is the probability of getting the good in an auction, the
  common decision on a public good, and minus the probability of trade for the seller in bilateral
  trade (utility is then measured from the value of keeping the good).
* `IsDSIC` (Definition 4.1), `IsExPostIR` (Definition 4.2), `IsExactlyBalanced`. `agentView K i θ`
  is the direct mechanism for one agent that `i` faces when the others report as in `θ`.
* `proposition_4_1_general`, `proposition_4_1`: the revelation principle for dominant strategies,
  with randomised strategies. `postedPrice_dominant` is an instance of its assumptions.
* `proposition_4_2`, `isDSIC_iff_utility`, `claim_4_2_expost_revenue_equivalence`.
* `proposition_4_3`; `isExPostIR_iff_ends` treats agents with nonnegative and agents with
  nonpositive allocations (lowest types, respectively highest types).
* `isIC_iff_threshold`: incentive compatibility for one agent with an allocation in `{0, 1}`. It is
  the step common to Propositions 4.5 and 4.9. `isIC_add_iff` moves an allocation in `{-1, 0}` to
  `{0, 1}`.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism MixedStrategies IndirectMechanism Outcome)
open Krishna.MechanismDesign (saleAlloc)

variable {ι : Type*}

/-! ### Types, incentive compatibility, individual rationality -/

/-- `θ` is a vector of possible types, `θ ∈ Θ` (Börgers, pp. 78-79). The interval may depend on the
agent. -/
def IsTypeProfile (lo hi θ : ι → ℝ) : Prop := ∀ i, θ i ∈ Set.Icc (lo i) (hi i)

/-- The utility `u_i(θ) = θ_i q_i(θ) - t_i(θ)` of agent `i` if all agents tell the truth. -/
def expostUtility (K : DirectMechanism ι) (θ : ι → ℝ) (i : ι) : ℝ := θ i * K.q θ i - K.t θ i

/-- **Definition 4.2** (Börgers, p. 80). The mechanism is ex post individually rational: at every
type vector every agent has a nonnegative utility. -/
def IsExPostIR (lo hi : ι → ℝ) (K : DirectMechanism ι) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → ∀ i, 0 ≤ expostUtility K θ i

/-- Ex post exact budget balance (Börgers, pp. 85, 92): at every type vector the payments add up to
the cost `C θ`. The cost is `c q(θ)` for a public good and `0` for bilateral trade, where the
payment of the seller is minus the transfer that he receives. -/
def IsExactlyBalanced [Fintype ι] (lo hi : ι → ℝ) (K : DirectMechanism ι) (C : (ι → ℝ) → ℝ) :
    Prop := ∀ θ, IsTypeProfile lo hi θ → ∑ i, K.t θ i = C θ

variable [DecidableEq ι]

/-- **Definition 4.1** (Börgers, p. 80). The mechanism is dominant strategy incentive-compatible:
whatever the types of the others, no type `x` of agent `i` gains by reporting another type `z`. The
types of the others are the coordinates of `θ` other than `i`. -/
def IsDSIC (lo hi : ι → ℝ) (K : DirectMechanism ι) : Prop :=
  ∀ i θ, IsTypeProfile lo hi θ → ∀ x ∈ Set.Icc (lo i) (hi i), ∀ z ∈ Set.Icc (lo i) (hi i),
    x * K.q (Function.update θ i z) i - K.t (Function.update θ i z) i ≤
      x * K.q (Function.update θ i x) i - K.t (Function.update θ i x) i

/-- The direct mechanism for one agent that `i` faces if the others report as in `θ`. -/
def agentView (K : DirectMechanism ι) (i : ι) (θ : ι → ℝ) : Screening.DirectMechanism :=
  ⟨fun x => K.q (Function.update θ i x) i, fun x => K.t (Function.update θ i x) i⟩

variable {lo hi : ι → ℝ} {K : DirectMechanism ι}

theorem isTypeProfile_update {θ : ι → ℝ} (hθ : IsTypeProfile lo hi θ) {i : ι} {x : ℝ}
    (hx : x ∈ Set.Icc (lo i) (hi i)) : IsTypeProfile lo hi (Function.update θ i x) := fun j => by
  by_cases h : j = i
  · subst h; rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact hθ j

theorem agentView_payoff (K : DirectMechanism ι) (i : ι) (θ : ι → ℝ) (x : ℝ) :
    (agentView K i θ).payoff x = expostUtility K (Function.update θ i x) i := by
  simp [agentView, expostUtility, Screening.DirectMechanism.payoff]

/-- Dominant strategy incentive compatibility is incentive compatibility in the sense of Chapter 2
for every agent and all types of the others. -/
theorem isDSIC_iff_agentView : IsDSIC lo hi K ↔ ∀ i θ, IsTypeProfile lo hi θ →
    (agentView K i θ).IsIC (Set.Icc (lo i) (hi i)) := Iff.rfl

theorem isExPostIR_iff_agentView : IsExPostIR lo hi K ↔ ∀ i θ, IsTypeProfile lo hi θ →
    (agentView K i θ).IsIR (Set.Icc (lo i) (hi i)) := by
  constructor
  · intro h i θ hθ x hx
    rw [agentView_payoff]
    exact h _ (isTypeProfile_update hθ hx) i
  · intro h θ hθ i
    have := h i θ hθ _ (hθ i)
    rwa [agentView_payoff, Function.update_eq_self] at this

/-- Definition 4.1 for two type vectors that differ in the type of agent `i` only. -/
theorem IsDSIC.report_le (h : IsDSIC lo hi K) {θ : ι → ℝ} (hθ : IsTypeProfile lo hi θ) (i : ι)
    {z : ℝ} (hz : z ∈ Set.Icc (lo i) (hi i)) :
    θ i * K.q (Function.update θ i z) i - K.t (Function.update θ i z) i ≤ expostUtility K θ i := by
  have := h i θ hθ _ (hθ i) z hz
  rwa [Function.update_eq_self] at this

/-- In a dominant strategy incentive-compatible mechanism two reports of agent `i` that lead to the
same allocation of `i` lead to the same payment. -/
theorem IsDSIC.payment_eq (h : IsDSIC lo hi K) {θ : ι → ℝ} (hθ : IsTypeProfile lo hi θ) {i : ι}
    {x z : ℝ} (hx : x ∈ Set.Icc (lo i) (hi i)) (hz : z ∈ Set.Icc (lo i) (hi i))
    (hq : K.q (Function.update θ i x) i = K.q (Function.update θ i z) i) :
    K.t (Function.update θ i x) i = K.t (Function.update θ i z) i := by
  have h1 := h i θ hθ x hx z hz
  have h2 := h i θ hθ z hz x hx
  rw [hq] at h1 h2
  linarith

/-! ### Propositions 4.2 and 4.3 -/

/-- **Proposition 4.2** (Börgers, p. 81). A direct mechanism is dominant strategy
incentive-compatible iff for every agent `i` and all types of the others (i) `q_i` is increasing in
`θ_i` and (ii) `t_i(x) = t_i(lo) + (x q_i(x) - lo q_i(lo)) - ∫_{lo}^{x} q_i(s) ds` for every type
`x` of agent `i`. The allocation may have any real values. -/
theorem proposition_4_2 : IsDSIC lo hi K ↔ ∀ i θ, IsTypeProfile lo hi θ →
    MonotoneOn (fun x => K.q (Function.update θ i x) i) (Set.Icc (lo i) (hi i)) ∧
      ∀ x ∈ Set.Icc (lo i) (hi i), K.t (Function.update θ i x) i =
        K.t (Function.update θ i (lo i)) i +
          (x * K.q (Function.update θ i x) i - lo i * K.q (Function.update θ i (lo i)) i) -
          ∫ s in lo i..x, K.q (Function.update θ i s) i :=
  forall_congr' fun i => forall₂_congr fun θ _ =>
    Screening.DirectMechanism.isIC_iff (K := agentView K i θ)

/-- Proposition 4.2 in terms of utilities: `u_i(x) = u_i(lo) + ∫_{lo}^{x} q_i(s) ds`. -/
theorem isDSIC_iff_utility : IsDSIC lo hi K ↔ ∀ i θ, IsTypeProfile lo hi θ →
    MonotoneOn (fun x => K.q (Function.update θ i x) i) (Set.Icc (lo i) (hi i)) ∧
      ∀ x ∈ Set.Icc (lo i) (hi i), expostUtility K (Function.update θ i x) i =
        expostUtility K (Function.update θ i (lo i)) i +
          ∫ s in lo i..x, K.q (Function.update θ i s) i := by
  simp only [← agentView_payoff]
  exact forall_congr' fun i => forall₂_congr fun θ _ =>
    Screening.DirectMechanism.isIC_iff_payoff (K := agentView K i θ)

/-- Börgers, p. 81: ex post revenue equivalence. Two dominant strategy incentive-compatible
mechanisms with the same allocation rule and the same payments of the lowest types, whatever the
types of the others, have the same payments at every type vector. -/
theorem claim_4_2_expost_revenue_equivalence {K' : DirectMechanism ι} (h : IsDSIC lo hi K)
    (h' : IsDSIC lo hi K') (hq : ∀ θ, IsTypeProfile lo hi θ → ∀ i, K.q θ i = K'.q θ i)
    (ht : ∀ θ, IsTypeProfile lo hi θ → ∀ i,
      K.t (Function.update θ i (lo i)) i = K'.t (Function.update θ i (lo i)) i) :
    ∀ θ, IsTypeProfile lo hi θ → ∀ i, K.t θ i = K'.t θ i := by
  intro θ hθ i
  have := Screening.claim_2_2_same_payments (K₁ := agentView K i θ) (K₂ := agentView K' i θ)
    (h i θ hθ) (h' i θ hθ)
    (fun x hx => hq _ (isTypeProfile_update hθ hx) i) (ht θ hθ i) (θ i) (hθ i)
  simpa [agentView] using this

/-- Individual rationality for agents of two kinds. For an agent whose allocation is nonnegative it
is the participation constraint of the lowest type, for an agent whose allocation is nonpositive,
such as the seller in bilateral trade, the one of the highest type. -/
theorem isExPostIR_iff_ends (h : IsDSIC lo hi K) (S : Set ι)
    (hS : ∀ i ∈ S, ∀ θ, IsTypeProfile lo hi θ → 0 ≤ K.q θ i)
    (hS' : ∀ i ∉ S, ∀ θ, IsTypeProfile lo hi θ → K.q θ i ≤ 0) :
    IsExPostIR lo hi K ↔
      (∀ i ∈ S, ∀ θ, IsTypeProfile lo hi θ → 0 ≤ expostUtility K (Function.update θ i (lo i)) i) ∧
      ∀ i ∉ S, ∀ θ, IsTypeProfile lo hi θ → 0 ≤ expostUtility K (Function.update θ i (hi i)) i := by
  constructor
  · exact fun h' => ⟨fun i _ θ hθ => h' _ (isTypeProfile_update hθ ⟨le_rfl, (hθ i).1.trans
      (hθ i).2⟩) i, fun i _ θ hθ => h' _ (isTypeProfile_update hθ ⟨(hθ i).1.trans (hθ i).2,
      le_rfl⟩) i⟩
  · rintro ⟨h1, h2⟩ θ hθ i
    have hle := (hθ i).1.trans (hθ i).2
    by_cases hi' : i ∈ S
    · have h3 := h.report_le hθ i ⟨le_rfl, hle⟩
      have h4 := h1 i hi' θ hθ
      have h5 := hS i hi' _ (isTypeProfile_update hθ (i := i) ⟨le_rfl, hle⟩)
      have h6 := mul_nonneg (sub_nonneg.2 (hθ i).1) h5
      simp only [expostUtility, Function.update_self] at h3 h4 ⊢
      linarith
    · have h3 := h.report_le hθ i ⟨hle, le_rfl⟩
      have h4 := h2 i hi' θ hθ
      have h5 := hS' i hi' _ (isTypeProfile_update hθ (i := i) ⟨hle, le_rfl⟩)
      have h6 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hθ i).2) h5
      simp only [expostUtility, Function.update_self] at h3 h4 ⊢
      linarith

/-- **Proposition 4.3** (Börgers, p. 81). A dominant strategy incentive-compatible mechanism with
nonnegative allocations is ex post individually rational iff for every agent `i` and all types of
the others `t_i(lo) ≤ lo q_i(lo)`. -/
theorem proposition_4_3 (h : IsDSIC lo hi K)
    (hq : ∀ θ, IsTypeProfile lo hi θ → ∀ i, 0 ≤ K.q θ i) :
    IsExPostIR lo hi K ↔ ∀ i θ, IsTypeProfile lo hi θ →
      K.t (Function.update θ i (lo i)) i ≤ lo i * K.q (Function.update θ i (lo i)) i := by
  rw [isExPostIR_iff_ends h Set.univ (fun i _ θ hθ => hq θ hθ i)
    fun i hi' => absurd (Set.mem_univ i) hi']
  simp [expostUtility]

/-! ### One agent with two possible allocations -/

/-- Adding a constant to the allocation does not affect incentive compatibility. -/
theorem isIC_add_iff (q t : ℝ → ℝ) (a : ℝ) (T : Set ℝ) :
    (⟨fun x => q x + a, t⟩ : Screening.DirectMechanism).IsIC T ↔
      (⟨q, t⟩ : Screening.DirectMechanism).IsIC T := by
  refine forall₂_congr fun x _ => forall₂_congr fun z _ => ?_
  simp only [Screening.DirectMechanism.payoff, mul_add]
  constructor <;> intro h <;> linarith

/-- The conditions of Propositions 4.5 and 4.9 for one agent (Börgers, pp. 86, 91): there are a
cutoff `p` and payments `τ₀`, `τ₁` with `τ₁ - τ₀ = p` such that types below `p` have the allocation
`0` and pay `τ₀`, types above `p` have the allocation `1` and pay `τ₁`, and type `p` has one of the
two. -/
def IsThresholdForm (S : Screening.DirectMechanism) (T : Set ℝ) (p τ₀ τ₁ : ℝ) : Prop :=
  (∀ x ∈ T, x < p → S.q x = 0 ∧ S.t x = τ₀) ∧ (∀ x ∈ T, p < x → S.q x = 1 ∧ S.t x = τ₁) ∧
    (∀ x ∈ T, x = p → (S.q x = 0 ∧ S.t x = τ₀) ∨ (S.q x = 1 ∧ S.t x = τ₁)) ∧ τ₁ - τ₀ = p

theorem IsThresholdForm.cases {S : Screening.DirectMechanism} {T : Set ℝ} {p τ₀ τ₁ : ℝ}
    (h : IsThresholdForm S T p τ₀ τ₁) {x : ℝ} (hx : x ∈ T) :
    (S.q x = 0 ∧ S.t x = τ₀ ∧ x ≤ p) ∨ (S.q x = 1 ∧ S.t x = τ₁ ∧ p ≤ x) := by
  rcases lt_trichotomy x p with h' | h' | h'
  · exact Or.inl ⟨(h.1 x hx h').1, (h.1 x hx h').2, h'.le⟩
  · exact (h.2.2.1 x hx h').imp (fun h1 => ⟨h1.1, h1.2, h'.le⟩) fun h1 => ⟨h1.1, h1.2, h'.ge⟩
  · exact Or.inr ⟨(h.2.1 x hx h').1, (h.2.1 x hx h').2, h'.le⟩

/-- The mechanism in threshold form is incentive compatible, on any set of types. -/
theorem IsThresholdForm.isIC {S : Screening.DirectMechanism} {T : Set ℝ} {p τ₀ τ₁ : ℝ}
    (h : IsThresholdForm S T p τ₀ τ₁) : S.IsIC T := by
  intro x hx z hz
  have h0 := h.2.2.2
  unfold Screening.DirectMechanism.payoff
  rcases h.cases hx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases h.cases hz with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> rw [a1, a2, b1, b2] <;> linarith

/-- One agent with an allocation in `{0, 1}`: incentive compatibility on `[a, b]` means that the
mechanism has the threshold form. The cutoff may lie outside `[a, b]`. -/
theorem isIC_iff_threshold {S : Screening.DirectMechanism} {a b : ℝ}
    (hq : ∀ x ∈ Set.Icc a b, S.q x = 0 ∨ S.q x = 1) :
    S.IsIC (Set.Icc a b) ↔ ∃ p τ₀ τ₁, IsThresholdForm S (Set.Icc a b) p τ₀ τ₁ := by
  refine ⟨fun h => ?_, fun ⟨p, τ₀, τ₁, h⟩ => h.isIC⟩
  have key : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, S.q x = S.q y → S.t x = S.t y :=
    fun x hx y hy hxy => by
      have h1 := h x hx y hy
      have h2 := h y hy x hx
      unfold Screening.DirectMechanism.payoff at h1 h2
      rw [hxy] at h1 h2
      linarith
  by_cases h0 : ∃ y ∈ Set.Icc a b, S.q y = 0
  · obtain ⟨y, hy, hy0⟩ := h0
    by_cases h1 : ∃ z ∈ Set.Icc a b, S.q z = 1
    · obtain ⟨z, hz, hz1⟩ := h1
      have c0 : ∀ x ∈ Set.Icc a b, S.q x = 0 → S.t x = S.t y ∧ x ≤ S.t z - S.t y := by
        intro x hx hx0
        have e := key x hx y hy (hx0.trans hy0.symm)
        have := h x hx z hz
        unfold Screening.DirectMechanism.payoff at this
        rw [hx0, hz1, e] at this
        exact ⟨e, by linarith⟩
      have c1 : ∀ x ∈ Set.Icc a b, S.q x = 1 → S.t x = S.t z ∧ S.t z - S.t y ≤ x := by
        intro x hx hx1
        have e := key x hx z hz (hx1.trans hz1.symm)
        have := h x hx y hy
        unfold Screening.DirectMechanism.payoff at this
        rw [hx1, hy0, e] at this
        exact ⟨e, by linarith⟩
      refine ⟨S.t z - S.t y, S.t y, S.t z, fun x hx hlt => ?_, fun x hx hlt => ?_,
        fun x hx _ => ?_, rfl⟩
      · rcases hq x hx with h2 | h2
        · exact ⟨h2, (c0 x hx h2).1⟩
        · exact absurd (c1 x hx h2).2 hlt.not_ge
      · rcases hq x hx with h2 | h2
        · exact absurd (c0 x hx h2).2 hlt.not_ge
        · exact ⟨h2, (c1 x hx h2).1⟩
      · exact (hq x hx).imp (fun h2 => ⟨h2, (c0 x hx h2).1⟩) fun h2 => ⟨h2, (c1 x hx h2).1⟩
    · push Not at h1
      have c : ∀ x ∈ Set.Icc a b, S.q x = 0 ∧ S.t x = S.t y := fun x hx => by
        have h2 := (hq x hx).resolve_right (h1 x hx)
        exact ⟨h2, key x hx y hy (h2.trans hy0.symm)⟩
      exact ⟨b + 1, S.t y, S.t y + (b + 1), fun x hx _ => c x hx,
        fun x hx hlt => absurd hx.2 (by linarith), fun x hx _ => Or.inl (c x hx), by ring⟩
  · push Not at h0
    rcases (Set.Icc a b).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · refine ⟨0, 0, 0, ?_, ?_, ?_, sub_zero 0⟩ <;> simp [he]
    · have c : ∀ x ∈ Set.Icc a b, S.q x = 1 ∧ S.t x = S.t y := fun x hx => by
        have h2 := (hq x hx).resolve_left (h0 x hx)
        exact ⟨h2, key x hx y hy (h2.trans ((hq y hy).resolve_left (h0 y hy)).symm)⟩
      exact ⟨a - 1, S.t y - (a - 1), S.t y, fun x hx hlt => absurd hx.1 (by linarith),
        fun x hx _ => c x hx, fun x hx _ => Or.inr (c x hx), by ring⟩

/-! ### The revelation principle -/

variable {S Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The payoff of type `x` of agent `i` in the mechanism `Γ` if the strategies `s` are played. -/
def strategyPayoff (Γ : Krishna.MechanismDesign.Mechanism S) (i : ι) (x : ℝ) (s : ∀ j, S j) : ℝ :=
  x * Γ.alloc s i - Γ.pay s i

/-- For each type of each agent the strategy `σ_i(θ_i)` is a dominant strategy in `Γ` in the sense
of the book (Börgers, pp. 78-79): whatever the strategies `s` of the others, no strategy `a` is
better. A randomised strategy of the others or a randomised deviation is an average of the cases
considered here. -/
def IsDominantPlay (lo hi : ι → ℝ) (Γ : Krishna.MechanismDesign.Mechanism S)
    (σ : MixedStrategies S Ω) : Prop :=
  ∀ i, ∀ x ∈ Set.Icc (lo i) (hi i), ∀ (s : ∀ j, S j) (a : S i),
    strategyPayoff Γ i x (Function.update s i a) ≤
      ∫ ω, strategyPayoff Γ i x (Function.update s i (σ.play i x ω)) ∂σ.P i

/-- Participation is a dominant strategy (Börgers, p. 79): whatever the others do, an agent who
follows `σ` has a nonnegative expected utility. -/
def IsParticipationDominant (lo hi : ι → ℝ) (Γ : Krishna.MechanismDesign.Mechanism S)
    (σ : MixedStrategies S Ω) : Prop :=
  ∀ i, ∀ x ∈ Set.Icc (lo i) (hi i), ∀ s : ∀ j, S j,
    0 ≤ ∫ ω, strategyPayoff Γ i x (Function.update s i (σ.play i x ω)) ∂σ.P i

variable [Fintype ι]

omit [DecidableEq ι] in
variable (lo hi) (Γ : Krishna.MechanismDesign.Mechanism S) (σ : MixedStrategies S Ω) in
/-- The expectations over the randomisations of the agents exist at every type vector. For pure
strategies the condition is empty. -/
structure IsIntegrablePlay : Prop where
  alloc : ∀ θ, IsTypeProfile lo hi θ → ∀ i,
    Integrable (fun ω => Γ.alloc (σ.profile θ ω) i) σ.devices
  pay : ∀ θ, IsTypeProfile lo hi θ → ∀ i, Integrable (fun ω => Γ.pay (σ.profile θ ω) i) σ.devices

omit [DecidableEq ι] in
/-- The direct mechanism `Γ'` of the proof of Proposition 4.1 (Börgers, p. 80): the expected
allocations and payments in `Γ` if the reported types play `σ`. -/
noncomputable def directOf (Γ : Krishna.MechanismDesign.Mechanism S) (σ : MixedStrategies S Ω) :
    DirectMechanism ι where
  q θ i := ∫ ω, Γ.alloc (σ.profile θ ω) i ∂σ.devices
  t θ i := ∫ ω, Γ.pay (σ.profile θ ω) i ∂σ.devices

/-- Agent `i`'s randomisation can be drawn separately from the others'. -/
theorem measurePreserving_device (σ : MixedStrategies S Ω) (i : ι) :
    MeasurePreserving (fun p : (∀ j, Ω j) × Ω i => Function.update p.1 i p.2)
      (σ.devices.prod (σ.P i)) σ.devices := by
  have := σ.prob
  have := σ.isProbabilityMeasure_devices
  have hmeas : Measurable fun p : (∀ j, Ω j) × Ω i => Function.update p.1 i p.2 :=
    measurable_update'
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have : (fun p : (∀ j, Ω j) × Ω i => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨fun j => ?_, by simpa using h i⟩, fun h j => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · by_cases hj : j = i
      · subst hj; simpa using h.2
      · simpa [Function.update_of_ne hj] using h.1 j
  rw [this, Measure.prod_prod, MixedStrategies.devices, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, measure_univ, one_mul,
    mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- An expectation over all randomisations, computed with agent `i`'s randomisation first. -/
theorem integral_device (σ : MixedStrategies S Ω) (i : ι) {F : (∀ j, Ω j) → ℝ}
    (hF : Integrable F σ.devices) :
    (∀ᵐ ω ∂σ.devices, Integrable (fun a => F (Function.update ω i a)) (σ.P i)) ∧
      Integrable (fun ω => ∫ a, F (Function.update ω i a) ∂σ.P i) σ.devices ∧
      ∫ ω, F ω ∂σ.devices = ∫ ω, ∫ a, F (Function.update ω i a) ∂σ.P i ∂σ.devices := by
  have := σ.prob
  have := σ.isProbabilityMeasure_devices
  have hp := measurePreserving_device σ i
  have h1 : Integrable (fun p : (∀ j, Ω j) × Ω i => F (Function.update p.1 i p.2))
      (σ.devices.prod (σ.P i)) := hp.integrable_comp_of_integrable hF
  refine ⟨h1.prod_right_ae, h1.integral_prod_left, ?_⟩
  rw [← integral_prod _ h1]
  have h2 : AEStronglyMeasurable F (Measure.map (fun p : (∀ j, Ω j) × Ω i =>
      Function.update p.1 i p.2) (σ.devices.prod (σ.P i))) := by
    rw [hp.map_eq]; exact hF.aestronglyMeasurable
  conv_lhs => rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable h2

omit [Fintype ι] in
theorem profile_update_update (σ : MixedStrategies S Ω) (θ : ι → ℝ) (ω : ∀ j, Ω j) (i : ι) (z : ℝ)
    (a : Ω i) : σ.profile (Function.update θ i z) (Function.update ω i a) =
      Function.update (σ.profile θ ω) i (σ.play i z a) := by
  funext j
  by_cases h : j = i
  · subst h; simp [MixedStrategies.profile]
  · simp [MixedStrategies.profile, h]

/-- The utility from a report in the direct mechanism, as an average over the strategies of the
others in `Γ`. -/
theorem directOf_utility {Γ : Krishna.MechanismDesign.Mechanism S} {σ : MixedStrategies S Ω}
    (hr : IsIntegrablePlay lo hi Γ σ) {θ : ι → ℝ} (hθ : IsTypeProfile lo hi θ) (i : ι) (x : ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (lo i) (hi i)) :
    (∀ᵐ ω ∂σ.devices, Integrable (fun a =>
        strategyPayoff Γ i x (Function.update (σ.profile θ ω) i (σ.play i z a))) (σ.P i)) ∧
      Integrable (fun ω => ∫ a, strategyPayoff Γ i x
        (Function.update (σ.profile θ ω) i (σ.play i z a)) ∂σ.P i) σ.devices ∧
      x * (directOf Γ σ).q (Function.update θ i z) i -
          (directOf Γ σ).t (Function.update θ i z) i =
        ∫ ω, ∫ a, strategyPayoff Γ i x
          (Function.update (σ.profile θ ω) i (σ.play i z a)) ∂σ.P i ∂σ.devices := by
  have hp := isTypeProfile_update hθ hz
  have h1 := (hr.alloc _ hp i).const_mul x
  have h2 := hr.pay _ hp i
  have h3 := integral_device σ i (h1.sub h2)
  simp only [Pi.sub_apply, profile_update_update] at h3
  refine ⟨h3.1, h3.2.1, ?_⟩
  refine Eq.trans ?_ h3.2.2
  rw [integral_sub h1 h2, integral_const_mul]
  rfl

/-- **Proposition 4.1 (Revelation Principle for Dominant Strategy Mechanisms)** (Börgers,
pp. 79-80), for all mechanisms in which the utility of an agent depends on an allocation and a
payment. If for each type of each agent the possibly randomised strategy `σ_i(θ_i)` is dominant in
`Γ`, there is a direct mechanism in which (i) telling the truth is a dominant strategy and (ii) at
every type vector the expected allocations and payments are those of `Γ` under `σ`. If participation
is a dominant strategy in `Γ`, the direct mechanism is ex post individually rational. -/
theorem proposition_4_1_general {Γ : Krishna.MechanismDesign.Mechanism S}
    {σ : MixedStrategies S Ω} (hr : IsIntegrablePlay lo hi Γ σ) (h : IsDominantPlay lo hi Γ σ) :
    ∃ K : DirectMechanism ι, IsDSIC lo hi K ∧
      (∀ θ i, K.q θ i = ∫ ω, Γ.alloc (σ.profile θ ω) i ∂σ.devices) ∧
      (∀ θ i, K.t θ i = ∫ ω, Γ.pay (σ.profile θ ω) i ∂σ.devices) ∧
      (IsParticipationDominant lo hi Γ σ → IsExPostIR lo hi K) := by
  have := σ.prob
  refine ⟨directOf Γ σ, fun i θ hθ x hx z hz => ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun h0 θ hθ i => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := directOf_utility hr hθ i x hz
    obtain ⟨-, h5, h6⟩ := directOf_utility hr hθ i x hx
    rw [h3, h6]
    refine integral_mono_ae h2 h5 ?_
    filter_upwards [h1] with ω hω
    refine (integral_mono hω (integrable_const _) fun a =>
      h i x hx (σ.profile θ ω) (σ.play i z a)).trans_eq ?_
    simp
  · have h3 := (directOf_utility hr hθ i (θ i) (hθ i)).2.2
    rw [Function.update_eq_self] at h3
    rw [expostUtility, h3]
    exact integral_nonneg fun ω => h0 i _ (hθ i) (σ.profile θ ω)

omit [DecidableEq ι] in
/-- The allocations and expected payments of a mechanism for the sale of one good. -/
noncomputable def ofIndirect (Γ : IndirectMechanism ι S) : Krishna.MechanismDesign.Mechanism S :=
  ⟨fun s => (Γ.outcome s).win, fun s => (Γ.outcome s).pay⟩

/-- **Proposition 4.1 (Revelation Principle for Dominant Strategy Mechanisms)** (Börgers,
pp. 79-80), for the sale of one good. At every type vector `θ` every buyer gets the good with the
same probability in both mechanisms, nobody gets it with the same probability, and the payments are
the expected payments in `Γ` under `σ`. -/
theorem proposition_4_1 {Γ : IndirectMechanism ι S} {σ : MixedStrategies S Ω}
    (hr : IsIntegrablePlay lo hi (ofIndirect Γ) σ) (h : IsDominantPlay lo hi (ofIndirect Γ) σ) :
    ∃ K : DirectMechanism ι, IsDSIC lo hi K ∧
      (∀ θ, IsTypeProfile lo hi θ → K.q θ ∈ saleAlloc ι) ∧
      (∀ θ i, K.q θ i = ∫ ω, (Γ.outcome (σ.profile θ ω)).win i ∂σ.devices) ∧
      (∀ θ, IsTypeProfile lo hi θ → 1 - ∑ i, K.q θ i =
        ∫ ω, ((Γ.outcome (σ.profile θ ω)).law none).real Set.univ ∂σ.devices) ∧
      (∀ θ i, K.t θ i = ∫ ω, (Γ.outcome (σ.profile θ ω)).pay i ∂σ.devices) ∧
      (IsParticipationDominant lo hi (ofIndirect Γ) σ → IsExPostIR lo hi K) := by
  have := σ.isProbabilityMeasure_devices
  obtain ⟨K, h1, h2, h3, h4⟩ := proposition_4_1_general hr h
  have e : ∀ θ, IsTypeProfile lo hi θ → 1 - ∑ i, K.q θ i =
      ∫ ω, ((Γ.outcome (σ.profile θ ω)).law none).real Set.univ ∂σ.devices := fun θ hθ => by
    have h5 : ∀ ω, ((Γ.outcome (σ.profile θ ω)).law none).real Set.univ =
        1 - ∑ i, (Γ.outcome (σ.profile θ ω)).win i := fun ω => by
      linarith [(Γ.outcome (σ.profile θ ω)).sum_win]
    have h6 : ∀ i, Integrable (fun ω => (Γ.outcome (σ.profile θ ω)).win i) σ.devices :=
      hr.alloc θ hθ
    simp only [h5]
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun i _ => h6 i),
      integral_finsetSum _ fun i _ => h6 i]
    simp [h2, ofIndirect]
  refine ⟨K, h1, fun θ hθ => ⟨fun i => ?_, ?_⟩, h2, e, h3, h4⟩
  · rw [h2]
    exact integral_nonneg fun ω => (Outcome.win_mem _).1 i
  · have h5 := e θ hθ
    have h6 : 0 ≤ ∫ ω, ((Γ.outcome (σ.profile θ ω)).law none).real Set.univ ∂σ.devices :=
      integral_nonneg fun ω => measureReal_nonneg
    linarith

/-- An instance of the assumptions of Proposition 4.1: the good is sold at a fixed price to a
randomly chosen buyer among those who accept the price. It is a dominant strategy to accept if the
value is above the price, to reject if it is below, and to toss a coin if it is equal to the price.
Participation is a dominant strategy. -/
theorem postedPrice_dominant (lo hi : ι → ℝ) (price : ℝ) :
    IsIntegrablePlay lo hi (ofIndirect (BayesianExamples.postedPrice ι price))
        (BayesianExamples.coinStrategies ι price) ∧
      IsDominantPlay lo hi (ofIndirect (BayesianExamples.postedPrice ι price))
        (BayesianExamples.coinStrategies ι price) ∧
      IsParticipationDominant lo hi (ofIndirect (BayesianExamples.postedPrice ι price))
        (BayesianExamples.coinStrategies ι price) := by
  have := (BayesianExamples.coinStrategies ι price).prob
  have := (BayesianExamples.coinStrategies ι price).isProbabilityMeasure_devices
  have hp : ∀ i x (s : ι → Bool), strategyPayoff
      (ofIndirect (BayesianExamples.postedPrice ι price)) i x s =
        BayesianExamples.acceptors s i * (x - price) := fun i x s => by
    simp only [strategyPayoff, ofIndirect, BayesianExamples.postedPrice_win,
      BayesianExamples.postedPrice_pay]
    ring
  have key : ∀ i x (s : ι → Bool) (a : Bool) (ω : Bool),
      max 0 (strategyPayoff (ofIndirect (BayesianExamples.postedPrice ι price)) i x
        (Function.update s i a)) ≤
      strategyPayoff (ofIndirect (BayesianExamples.postedPrice ι price)) i x
        (Function.update s i ((BayesianExamples.coinStrategies ι price).play i x ω)) := by
    intro i x s a ω
    rw [hp, hp]
    have h0 : BayesianExamples.acceptors (Function.update s i false) i = 0 :=
      BayesianExamples.acceptors_eq_zero (Function.update_self i false s)
    have h1 := BayesianExamples.acceptors_nonneg (Function.update s i true) i
    simp only [BayesianExamples.coinStrategies]
    rcases lt_trichotomy x price with h | h | h
    · simp only [h.ne, ↓reduceIte, h.not_gt, decide_false, h0, zero_mul]
      exact max_le le_rfl (mul_nonpos_of_nonneg_of_nonpos
        (BayesianExamples.acceptors_nonneg _ i) (by linarith))
    · simp [h]
    · simp only [h.ne', ↓reduceIte, h, decide_true]
      have h2 := mul_nonneg h1 (sub_nonneg.2 h.le)
      refine max_le h2 ?_
      cases a
      · rw [h0, zero_mul]; exact h2
      · exact le_rfl
  have hle : ∀ i x (s : ι → Bool) (a : Bool),
      max 0 (strategyPayoff (ofIndirect (BayesianExamples.postedPrice ι price)) i x
        (Function.update s i a)) ≤ ∫ ω, strategyPayoff
        (ofIndirect (BayesianExamples.postedPrice ι price)) i x (Function.update s i
          ((BayesianExamples.coinStrategies ι price).play i x ω))
        ∂(BayesianExamples.coinStrategies ι price).P i := fun i x s a => by
    have := integral_mono (μ := (BayesianExamples.coinStrategies ι price).P i)
      (integrable_const _) Integrable.of_finite (key i x s a)
    rwa [integral_const, probReal_univ, one_smul] at this
  exact ⟨⟨fun _ _ _ => Integrable.of_finite, fun _ _ _ => Integrable.of_finite⟩,
    fun i x _ s a => (le_max_right _ _).trans (hle i x s a),
    fun i x _ s => (le_max_left _ _).trans (hle i x s true)⟩

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Canonical auctions

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.2.4 (pp. 81-84).

* `IsScore lo hi ψ`: strictly increasing and continuous functions `ψ_i` on the type intervals.
  `canonicalAuction lo hi ψ`, `IsCanonicalAuction` (Definition 4.3); `definition_4_3_alloc` and
  `definition_4_3_pay` give the formulas of the book, with a minimum that exists.
* `scoreToBeat ψ θ i`: the maximum of `0` and the scores of the others. Buyer `i` wins with positive
  probability iff his score is at least this number.
* `proposition_4_4`: canonical auctions are dominant strategy incentive-compatible and ex post
  individually rational, and the lowest types have utility zero.
* `claim_4_2_price`: the price of a winner. Printed on p. 83: it is the type at which the winner
  would have tied, or the lowest type. The case `ψ_i(p) = 0` is missing
  (`claim_4_2_price_printed_false`).
* `claim_4_2_winner_utility`: a winner with probability one has a positive utility iff his type is
  above the price; the proof on p. 83 calls the utility always strictly positive
  (`claim_4_2_winner_utility_printed_false`).
* `claim_4_2_not_all_canonical`: there are deterministic dominant strategy incentive-compatible, ex
  post individually rational auctions in which losers pay nothing and the lowest types have utility
  zero, and which are not canonical.

The type interval may depend on the buyer, and its ends may be negative.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism)
open Krishna.MechanismDesign (saleAlloc)
open Krishna.PrivateValues (winProb winners)

variable {ι : Type*}

/-- The functions `ψ_i` of Definitions 4.3 and 4.4 (Börgers, pp. 82, 87): strictly increasing and
continuous on the type intervals. -/
structure IsScore (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) : Prop where
  strictMono : ∀ i, StrictMonoOn (ψ i) (Set.Icc (lo i) (hi i))
  continuousOn : ∀ i, ContinuousOn (ψ i) (Set.Icc (lo i) (hi i))

variable [Fintype ι] [DecidableEq ι]

/-- **Definition 4.3** (Börgers, p. 82). The good goes to a buyer with the highest score
`ψ_i(θ_i)` if it is nonnegative, with equal probabilities in a tie. A buyer who wins with
probability `1/n` pays `1/n` times the lowest type with which he would win with positive
probability. -/
noncomputable def canonicalAuction (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) : DirectMechanism ι where
  q θ i := winProb 0 (fun j => ψ j (θ j)) i
  t θ i := winProb 0 (fun j => ψ j (θ j)) i * sInf {x | x ∈ Set.Icc (lo i) (hi i) ∧
    0 < winProb 0 (fun j => ψ j (Function.update θ i x j)) i}

/-- A direct mechanism is a canonical auction if it agrees at all possible type vectors with
`canonicalAuction lo hi ψ` for some scores `ψ`. -/
def IsCanonicalAuction (lo hi : ι → ℝ) (K : DirectMechanism ι) : Prop :=
  ∃ ψ, IsScore lo hi ψ ∧ ∀ θ, IsTypeProfile lo hi θ → ∀ i,
    K.q θ i = (canonicalAuction lo hi ψ).q θ i ∧ K.t θ i = (canonicalAuction lo hi ψ).t θ i

/-- The score that buyer `i` has to reach: the maximum of `0` and the scores of the others. -/
noncomputable def scoreToBeat (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨i⟩) fun j => if j = i then 0 else max 0 (ψ j (θ j))

theorem scoreToBeat_le_iff {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι} {y : ℝ} :
    scoreToBeat ψ θ i ≤ y ↔ 0 ≤ y ∧ ∀ j, j ≠ i → ψ j (θ j) ≤ y := by
  rw [scoreToBeat, Finset.sup'_le_iff]
  constructor
  · intro h
    exact ⟨by simpa using h i (Finset.mem_univ i), fun j hj =>
      (le_max_right 0 _).trans (by simpa [hj] using h j (Finset.mem_univ j))⟩
  · rintro ⟨h0, h⟩ j -
    by_cases hj : j = i
    · simpa [hj] using h0
    · simp only [hj, ↓reduceIte]; exact max_le h0 (h j hj)

theorem scoreToBeat_eq (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    scoreToBeat ψ θ i = 0 ∨ ∃ j, j ≠ i ∧ scoreToBeat ψ θ i = ψ j (θ j) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (Finset.univ_nonempty_iff.2 ⟨i⟩) fun j => if j = i then 0 else max 0 (ψ j (θ j))
  change scoreToBeat ψ θ i = _ at hj
  by_cases h : j = i
  · exact Or.inl (by simpa [h] using hj)
  · simp only [h, ↓reduceIte] at hj
    rcases max_choice 0 (ψ j (θ j)) with h' | h'
    · exact Or.inl (hj.trans h')
    · exact Or.inr ⟨j, h, hj.trans h'⟩

theorem scoreToBeat_update (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) (x : ℝ) :
    scoreToBeat ψ (Function.update θ i x) i = scoreToBeat ψ θ i := by
  unfold scoreToBeat
  congr 1
  funext j
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem scoreToBeat_measurable {ψ : ι → ℝ → ℝ} (hψ : ∀ i, Measurable (ψ i)) (i : ι) :
    Measurable fun θ : ι → ℝ => scoreToBeat ψ θ i := by
  have e : (fun θ : ι → ℝ => scoreToBeat ψ θ i) = Finset.univ.sup'
      (Finset.univ_nonempty_iff.2 ⟨i⟩) fun j θ => if j = i then 0 else max 0 (ψ j (θ j)) := by
    funext θ
    rw [Finset.sup'_apply, scoreToBeat]
  rw [e]
  refine Finset.measurable_sup' _ fun j _ => ?_
  by_cases h : j = i
  · simp only [h, ↓reduceIte]; exact measurable_const
  · simp only [h, ↓reduceIte]
    exact measurable_const.max ((hψ j).comp (measurable_pi_apply j))

/-- Buyer `i` wins with positive probability iff his score reaches `scoreToBeat`. -/
theorem canonicalAuction_pos_iff {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι} :
    0 < (canonicalAuction lo hi ψ).q θ i ↔ scoreToBeat ψ θ i ≤ ψ i (θ i) := by
  change 0 < winProb 0 _ i ↔ _
  rw [Krishna.PrivateValues.winProb_pos_iff, Krishna.PrivateValues.mem_winners,
    scoreToBeat_le_iff]
  refine and_congr_right fun _ => ⟨fun h j _ => h j, fun h j => ?_⟩
  by_cases hj : j = i
  · rw [hj]
  · exact h j hj

theorem canonicalAuction_eq_one {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι}
    (h : scoreToBeat ψ θ i < ψ i (θ i)) : (canonicalAuction lo hi ψ).q θ i = 1 := by
  have h1 := scoreToBeat_le_iff.1 (le_refl (scoreToBeat ψ θ i))
  exact Krishna.PrivateValues.winProb_of_forall_lt (h1.1.trans h.le)
    fun j hj => (h1.2 j hj).trans_lt h

theorem canonicalAuction_q_mem (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ)
    (i : ι) : (canonicalAuction lo hi ψ).q θ i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Krishna.PrivateValues.winProb_nonneg _ _ _, Krishna.PrivateValues.winProb_le_one _ _ _⟩

theorem canonicalAuction_eq_zero {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι}
    (h : ψ i (θ i) < scoreToBeat ψ θ i) : (canonicalAuction lo hi ψ).q θ i = 0 := by
  by_contra hc
  exact h.not_ge (canonicalAuction_pos_iff.1
    (lt_of_le_of_ne (canonicalAuction_q_mem lo hi ψ θ i).1 (Ne.symm hc)))

/-- The types with which buyer `i` wins with positive probability against `θ`. -/
def winningTypes (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) : Set ℝ :=
  {x | x ∈ Set.Icc (lo i) (hi i) ∧ scoreToBeat ψ θ i ≤ ψ i x}

theorem winningTypes_eq (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    winningTypes lo hi ψ θ i = {x | x ∈ Set.Icc (lo i) (hi i) ∧
      0 < (canonicalAuction lo hi ψ).q (Function.update θ i x) i} := by
  ext x
  refine and_congr_right fun _ => ?_
  rw [canonicalAuction_pos_iff, scoreToBeat_update, Function.update_self]

theorem canonicalAuction_t (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    (canonicalAuction lo hi ψ).t θ i =
      (canonicalAuction lo hi ψ).q θ i * sInf (winningTypes lo hi ψ θ i) := by
  rw [winningTypes_eq]; rfl

theorem winningTypes_update (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) (x : ℝ) :
    winningTypes lo hi ψ (Function.update θ i x) i = winningTypes lo hi ψ θ i := by
  unfold winningTypes; rw [scoreToBeat_update]

variable {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι}

/-- The minimum in Definition 4.3 exists because `ψ_i` is continuous (Börgers, p. 83). -/
theorem winningTypes_isLeast (hψ : IsScore lo hi ψ) (h : (winningTypes lo hi ψ θ i).Nonempty) :
    IsLeast (winningTypes lo hi ψ θ i) (sInf (winningTypes lo hi ψ θ i)) := by
  have h1 : IsClosed (winningTypes lo hi ψ θ i) :=
    (hψ.continuousOn i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  exact (isCompact_Icc.of_isClosed_subset h1 fun _ hx => hx.1).isLeast_sInf h

theorem mem_winningTypes (hθ : θ i ∈ Set.Icc (lo i) (hi i)) :
    θ i ∈ winningTypes lo hi ψ θ i ↔ 0 < (canonicalAuction lo hi ψ).q θ i := by
  rw [canonicalAuction_pos_iff]
  exact and_iff_right hθ

/-! ### The formulas of Definition 4.3 -/

/-- **Definition 4.3** (Börgers, p. 82), the allocation as printed: `1/n` if `ψ_i(θ_i) ≥ 0` and
`ψ_i(θ_i) ≥ ψ_j(θ_j)` for all `j ≠ i`, where `n` is the number of agents with the score
`ψ_i(θ_i)`, and `0` otherwise. -/
theorem definition_4_3_alloc (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    ((0 ≤ ψ i (θ i) ∧ ∀ j, j ≠ i → ψ j (θ j) ≤ ψ i (θ i)) → (canonicalAuction lo hi ψ).q θ i =
        1 / (Finset.univ.filter fun k => ψ k (θ k) = ψ i (θ i)).card) ∧
      (¬(0 ≤ ψ i (θ i) ∧ ∀ j, j ≠ i → ψ j (θ j) ≤ ψ i (θ i)) →
        (canonicalAuction lo hi ψ).q θ i = 0) := by
  rw [← scoreToBeat_le_iff]
  refine ⟨fun h => ?_, fun h => canonicalAuction_eq_zero (not_le.1 h)⟩
  have h1 : i ∈ winners 0 fun j => ψ j (θ j) :=
    Krishna.PrivateValues.winProb_pos_iff.1 (canonicalAuction_pos_iff (lo := lo) (hi := hi).2 h)
  have h2 : (winners 0 fun j => ψ j (θ j)) =
      Finset.univ.filter fun k => ψ k (θ k) = ψ i (θ i) := by
    have h3 := Krishna.PrivateValues.mem_winners.1 h1
    ext k
    rw [Krishna.PrivateValues.mem_winners, Finset.mem_filter]
    constructor
    · exact fun h4 => ⟨Finset.mem_univ k, le_antisymm (h3.2 k) (h4.2 i)⟩
    · rintro ⟨-, h4⟩
      rw [h4]; exact h3
  change winProb 0 _ i = _
  rw [Krishna.PrivateValues.winProb_of_mem h1, h2, one_div]

/-- **Definition 4.3** (Börgers, p. 82), the payment as printed: a buyer who wins with probability
`q_i(θ) > 0` pays `q_i(θ)` times the smallest type with which he would have won with positive
probability, and this minimum exists; a buyer who does not win pays nothing. -/
theorem definition_4_3_pay (hψ : IsScore lo hi ψ) (hθ : IsTypeProfile lo hi θ) (i : ι) :
    (0 < (canonicalAuction lo hi ψ).q θ i → ∃ p, IsLeast {x | x ∈ Set.Icc (lo i) (hi i) ∧
        0 < (canonicalAuction lo hi ψ).q (Function.update θ i x) i} p ∧
        (canonicalAuction lo hi ψ).t θ i = (canonicalAuction lo hi ψ).q θ i * p) ∧
      ((canonicalAuction lo hi ψ).q θ i = 0 → (canonicalAuction lo hi ψ).t θ i = 0) := by
  refine ⟨fun h => ⟨_, ?_, canonicalAuction_t lo hi ψ θ i⟩, fun h => ?_⟩
  · rw [← winningTypes_eq]
    exact winningTypes_isLeast hψ ⟨_, (mem_winningTypes (hθ i)).2 h⟩
  · rw [canonicalAuction_t, h, zero_mul]

/-! ### Proposition 4.4 -/

/-- What buyer `i` gets with the report `z`: nothing below the price, the good for sure above. -/
theorem canonicalAuction_report (hψ : IsScore lo hi ψ) {z : ℝ} (hz : z ∈ Set.Icc (lo i) (hi i)) :
    (z < sInf (winningTypes lo hi ψ θ i) →
        (canonicalAuction lo hi ψ).q (Function.update θ i z) i = 0) ∧
      ((winningTypes lo hi ψ θ i).Nonempty → sInf (winningTypes lo hi ψ θ i) < z →
        (canonicalAuction lo hi ψ).q (Function.update θ i z) i = 1) := by
  constructor
  · intro h
    refine canonicalAuction_eq_zero ?_
    rw [scoreToBeat_update, Function.update_self]
    by_contra hc
    exact h.not_ge (csInf_le ⟨lo i, fun _ hx => hx.1.1⟩ ⟨hz, not_lt.1 hc⟩)
  · intro hne h
    have h1 := (winningTypes_isLeast hψ hne).1
    refine canonicalAuction_eq_one ?_
    rw [scoreToBeat_update, Function.update_self]
    exact h1.2.trans_lt (hψ.strictMono i h1.1 hz h)

/-- The utility of type `x` of buyer `i` from the report `z` is `q_i (x - p)` with the price `p`. -/
theorem canonicalAuction_utility (x z : ℝ) :
    x * (canonicalAuction lo hi ψ).q (Function.update θ i z) i -
        (canonicalAuction lo hi ψ).t (Function.update θ i z) i =
      (canonicalAuction lo hi ψ).q (Function.update θ i z) i *
        (x - sInf (winningTypes lo hi ψ θ i)) := by
  rw [canonicalAuction_t, winningTypes_update]; ring

/-- If buyer `i` cannot win against `θ`, he does not win with any report. -/
theorem canonicalAuction_of_empty (h : ¬(winningTypes lo hi ψ θ i).Nonempty) {z : ℝ}
    (hz : z ∈ Set.Icc (lo i) (hi i)) :
    (canonicalAuction lo hi ψ).q (Function.update θ i z) i = 0 := by
  refine canonicalAuction_eq_zero ?_
  rw [scoreToBeat_update, Function.update_self]
  by_contra hc
  exact h ⟨z, hz, not_lt.1 hc⟩

/-- In a canonical auction truth telling is optimal whatever the others report, and it never gives
a negative utility. -/
theorem canonicalAuction_dominant (hψ : IsScore lo hi ψ) {x z : ℝ}
    (hx : x ∈ Set.Icc (lo i) (hi i)) (hz : z ∈ Set.Icc (lo i) (hi i)) :
    x * (canonicalAuction lo hi ψ).q (Function.update θ i z) i -
        (canonicalAuction lo hi ψ).t (Function.update θ i z) i ≤
      x * (canonicalAuction lo hi ψ).q (Function.update θ i x) i -
        (canonicalAuction lo hi ψ).t (Function.update θ i x) i ∧
    0 ≤ x * (canonicalAuction lo hi ψ).q (Function.update θ i x) i -
        (canonicalAuction lo hi ψ).t (Function.update θ i x) i := by
  rw [canonicalAuction_utility, canonicalAuction_utility]
  by_cases hne : (winningTypes lo hi ψ θ i).Nonempty
  · have hm := canonicalAuction_q_mem lo hi ψ (Function.update θ i z) i
    rcases lt_trichotomy x (sInf (winningTypes lo hi ψ θ i)) with h | h | h
    · rw [(canonicalAuction_report hψ hx).1 h, zero_mul]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos hm.1 (by linarith), le_rfl⟩
    · rw [← h, sub_self, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    · rw [(canonicalAuction_report hψ hx).2 hne h]
      exact ⟨mul_le_mul_of_nonneg_right hm.2 (by linarith), by linarith⟩
  · rw [canonicalAuction_of_empty hne hz, canonicalAuction_of_empty hne hx]
    simp

/-- The lowest type has utility zero. -/
theorem canonicalAuction_lowest (hθ : IsTypeProfile lo hi θ) (i : ι) :
    expostUtility (canonicalAuction lo hi ψ) (Function.update θ i (lo i)) i = 0 := by
  have hle : lo i ∈ Set.Icc (lo i) (hi i) := ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩
  rw [expostUtility, Function.update_self, canonicalAuction_utility]
  by_cases h : lo i ∈ winningTypes lo hi ψ θ i
  · have : sInf (winningTypes lo hi ψ θ i) = lo i :=
      IsLeast.csInf_eq ⟨h, fun _ hx => hx.1.1⟩
    rw [this, sub_self, mul_zero]
  · rw [canonicalAuction_eq_zero, zero_mul]
    rw [scoreToBeat_update, Function.update_self]
    by_contra hc
    exact h ⟨hle, not_lt.1 hc⟩

omit [Fintype ι] in
/-- Two mechanisms that agree at all possible type vectors have the same properties. -/
theorem dominant_congr {K K' : DirectMechanism ι} (h : ∀ θ, IsTypeProfile lo hi θ → ∀ i,
    K.q θ i = K'.q θ i ∧ K.t θ i = K'.t θ i) (h1 : IsDSIC lo hi K') (h2 : IsExPostIR lo hi K') :
    IsDSIC lo hi K ∧ IsExPostIR lo hi K := by
  constructor
  · intro i θ hθ x hx z hz
    have a := h _ (isTypeProfile_update hθ hx) i
    have b := h _ (isTypeProfile_update hθ hz) i
    rw [a.1, a.2, b.1, b.2]
    exact h1 i θ hθ x hx z hz
  · intro θ hθ i
    rw [expostUtility, (h θ hθ i).1, (h θ hθ i).2]
    exact h2 θ hθ i

theorem canonicalAuction_isDSIC (hψ : IsScore lo hi ψ) :
    IsDSIC lo hi (canonicalAuction lo hi ψ) ∧ IsExPostIR lo hi (canonicalAuction lo hi ψ) := by
  refine ⟨fun i θ _ x hx z hz => (canonicalAuction_dominant hψ hx hz).1, fun θ hθ i => ?_⟩
  have := (canonicalAuction_dominant (θ := θ) hψ (hθ i) (hθ i)).2
  rwa [Function.update_eq_self] at this

/-- **Proposition 4.4** (Börgers, p. 83). Every canonical auction is dominant strategy
incentive-compatible and ex post individually rational. Moreover, for every buyer `i` the lowest
type has utility zero, whatever the types of the others. -/
theorem proposition_4_4 {K : DirectMechanism ι} (hK : IsCanonicalAuction lo hi K) :
    IsDSIC lo hi K ∧ IsExPostIR lo hi K ∧ ∀ i θ, IsTypeProfile lo hi θ →
      expostUtility K (Function.update θ i (lo i)) i = 0 := by
  obtain ⟨ψ, hψ, h⟩ := hK
  have h1 := canonicalAuction_isDSIC hψ
  have h2 := dominant_congr h h1.1 h1.2
  refine ⟨h2.1, h2.2, fun i θ hθ => ?_⟩
  have h3 := h _ (isTypeProfile_update hθ (i := i) ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩) i
  rw [expostUtility, h3.1, h3.2]
  exact canonicalAuction_lowest hθ i

/-! ### The price of a winner -/

/-- Börgers, p. 83, corrected. Suppose that buyer `i` wins with positive probability. His price `p`
is the lowest type with which he would have won with positive probability. It is the lowest type
`lo i`, or the type whose score is zero, or the type at which he would have tied with another buyer.
If he ties, the price is his own type. -/
theorem claim_4_2_price (hψ : IsScore lo hi ψ) (hθ : IsTypeProfile lo hi θ)
    (hw : 0 < (canonicalAuction lo hi ψ).q θ i) :
    ∃ p ∈ Set.Icc (lo i) (θ i),
      (canonicalAuction lo hi ψ).t θ i = (canonicalAuction lo hi ψ).q θ i * p ∧
      (p = lo i ∨ ψ i p = 0 ∨ ∃ j, j ≠ i ∧ ψ j (θ j) = ψ i p) ∧
      ((∃ j, j ≠ i ∧ ψ j (θ j) = ψ i (θ i)) → p = θ i) := by
  have hmem := (mem_winningTypes (ψ := ψ) (hθ i)).2 hw
  have hl := winningTypes_isLeast hψ ⟨_, hmem⟩
  set p := sInf (winningTypes lo hi ψ θ i)
  have hple := hl.2 hmem
  refine ⟨p, ⟨hl.1.1.1, hple⟩, canonicalAuction_t lo hi ψ θ i, ?_, ?_⟩
  · by_cases h0 : p = lo i
    · exact Or.inl h0
    refine Or.inr ?_
    have hlo : lo i ∈ Set.Icc (lo i) (hi i) := ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩
    have h1 : ψ i (lo i) < scoreToBeat ψ θ i := by
      by_contra hc
      exact h0 (le_antisymm (hl.2 ⟨hlo, not_lt.1 hc⟩) hl.1.1.1)
    have h2 : scoreToBeat ψ θ i ∈ Set.Icc (ψ i (lo i)) (ψ i p) := ⟨h1.le, hl.1.2⟩
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hl.1.1.1
      ((hψ.continuousOn i).mono (Set.Icc_subset_Icc_right hl.1.1.2)) h2
    have h3 : x = p := le_antisymm hx.2 (hl.2 ⟨⟨hx.1, hx.2.trans hl.1.1.2⟩, hxe.ge⟩)
    rw [h3] at hxe
    rcases scoreToBeat_eq ψ θ i with h4 | ⟨j, hj, h4⟩
    · exact Or.inl (hxe.trans h4)
    · exact Or.inr ⟨j, hj, (hxe.trans h4).symm⟩
  · rintro ⟨j, hj, hjt⟩
    refine le_antisymm hple (not_lt.1 fun hlt => ?_)
    have h1 := hψ.strictMono i hl.1.1 (hθ i) hlt
    have h2 := (scoreToBeat_le_iff.1 hl.1.2).2 j hj
    linarith

/-- Börgers, proof of Proposition 4.4 (p. 83), corrected. A buyer who wins with probability one has
a nonnegative utility; it is positive iff his type is above his payment. -/
theorem claim_4_2_winner_utility (hψ : IsScore lo hi ψ) (hθ : IsTypeProfile lo hi θ)
    (hw : (canonicalAuction lo hi ψ).q θ i = 1) :
    0 ≤ expostUtility (canonicalAuction lo hi ψ) θ i ∧
      (0 < expostUtility (canonicalAuction lo hi ψ) θ i ↔
        (canonicalAuction lo hi ψ).t θ i < θ i) := by
  refine ⟨(canonicalAuction_isDSIC hψ).2 θ hθ i, ?_⟩
  rw [expostUtility, hw, mul_one, sub_pos]

/-- The scores `ψ_i(x) = x - 1/2`, with which the good is sold only to a type of at least `1/2`. -/
noncomputable def halfScore : Fin 2 → ℝ → ℝ := fun _ x => x - 1 / 2

theorem halfScore_isScore : IsScore (fun _ => 0) (fun _ => 1) halfScore :=
  ⟨fun _ _ _ _ _ h => sub_lt_sub_right h _,
    fun _ => (continuous_id.sub continuous_const).continuousOn⟩

/-- With the scores `halfScore` a buyer with a type of at least `1/2` who faces the type `0` wins
with probability one and pays `1/2`. -/
theorem halfScore_auction {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).q ![x, 0] 0 = 1 ∧
      (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).t ![x, 0] 0 = 1 / 2 := by
  have h1 : (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).q ![x, 0] 0 = 1 := by
    refine Krishna.PrivateValues.winProb_of_forall_lt ?_ fun j hj => ?_
    · simp only [halfScore, Matrix.cons_val_zero]; linarith [hx.1]
    · rw [Fin.eq_one_of_ne_zero j hj]
      simp only [halfScore, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [hx.1]
  have hθ : IsTypeProfile (fun _ => 0) (fun _ => 1) ![x, 0] := fun j => by
    fin_cases j
    · exact ⟨by simpa using (by linarith [hx.1] : 0 ≤ x), by simpa using hx.2⟩
    · simp
  have h2 : scoreToBeat halfScore ![x, 0] 0 = 0 := by
    refine le_antisymm (scoreToBeat_le_iff.2 ⟨le_rfl, fun j hj => ?_⟩)
      (scoreToBeat_le_iff.1 le_rfl).1
    rw [Fin.eq_one_of_ne_zero j hj]
    simp [halfScore]
  refine ⟨h1, ?_⟩
  rw [canonicalAuction_t, h1, one_mul]
  refine IsLeast.csInf_eq ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, fun y hy => ?_⟩
  · rw [h2]; simp [halfScore]
  · have := hy.2
    rw [h2] at this
    simp only [halfScore] at this
    linarith

/-- **The description of the price on p. 83 is incomplete**: a winner with probability one need not
pay the type with which he would have tied, or the lowest type if there is no such type. With
types in `[0, 1]` and `ψ_i(x) = x - 1/2` the type `1` who faces the type `0` pays `1/2`, but with
the type `1/2` he would have won for sure. -/
theorem claim_4_2_price_printed_false :
    IsScore (fun _ => 0) (fun _ => 1) halfScore ∧
      IsTypeProfile (fun _ => (0 : ℝ)) (fun _ => 1) ![1, 0] ∧
      (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).q ![1, 0] 0 = 1 ∧
      (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).t ![1, 0] 0 = 1 / 2 ∧
      ∀ j, j ≠ 0 → halfScore j ((![1, 0] : Fin 2 → ℝ) j) ≠ halfScore 0 (1 / 2) := by
  have h := halfScore_auction (x := 1) ⟨by norm_num, le_rfl⟩
  refine ⟨halfScore_isScore, fun j => by fin_cases j <;> simp, h.1, h.2, fun j hj => ?_⟩
  rw [Fin.eq_one_of_ne_zero j hj]
  simp [halfScore]

/-- **The strict inequality in the proof of Proposition 4.4 (p. 83) is false**: a buyer who wins
with probability one can have utility zero. With types in `[0, 1]` and `ψ_i(x) = x - 1/2` the type
`1/2` who faces the type `0` wins for sure and pays `1/2`. -/
theorem claim_4_2_winner_utility_printed_false :
    (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore).q ![1 / 2, 0] 0 = 1 ∧
      expostUtility (canonicalAuction (fun _ => 0) (fun _ => 1) halfScore) ![1 / 2, 0] 0 = 0 := by
  have h := halfScore_auction (x := 1 / 2) ⟨le_rfl, by norm_num⟩
  refine ⟨h.1, ?_⟩
  rw [expostUtility, h.1, h.2]
  simp

/-! ### Auctions that are not canonical -/

/-- Buyer `0` gets the good iff the sum of the two reports is at least `1`, and then he pays one
minus the report of buyer `1`. Buyer `1` never gets the good and pays nothing. -/
noncomputable def sumAuction : DirectMechanism (Fin 2) where
  q θ i := if i = 0 ∧ 1 ≤ θ 0 + θ 1 then 1 else 0
  t θ i := if i = 0 ∧ 1 ≤ θ 0 + θ 1 then 1 - θ 1 else 0

/-- Börgers, p. 81: canonical auctions are not the only dominant strategy incentive-compatible and
ex post individually rational mechanisms. For types in `[0, 1]` the mechanism `sumAuction` is a
counterexample that is deterministic, in which losers pay nothing, and in which the lowest types
have utility zero. -/
theorem claim_4_2_not_all_canonical :
    IsDSIC (fun _ => 0) (fun _ => 1) sumAuction ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) sumAuction ∧
      (∀ θ i, sumAuction.q θ i = 0 ∨ sumAuction.q θ i = 1) ∧
      (∀ θ, sumAuction.q θ ∈ saleAlloc (Fin 2)) ∧
      (∀ θ i, sumAuction.q θ i = 0 → sumAuction.t θ i = 0) ∧
      (∀ i θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        expostUtility sumAuction (Function.update θ i 0) i = 0) ∧
      ¬IsCanonicalAuction (fun _ => 0) (fun _ => 1) sumAuction := by
  have hq : ∀ θ i, sumAuction.q θ i = 0 ∨ sumAuction.q θ i = 1 := fun θ i => by
    simp only [sumAuction]; split_ifs <;> simp
  refine ⟨fun i θ _ x _ z _ => ?_, fun θ _ i => ?_, hq, fun θ => ⟨fun i => ?_, ?_⟩,
    fun θ i h => ?_, fun i θ hθ => ?_, ?_⟩
  · fin_cases i
    · simp only [sumAuction, Fin.zero_eta, true_and, Function.update_self, ne_eq, one_ne_zero,
        not_false_eq_true, Function.update_of_ne]
      split_ifs <;> linarith
    · simp [sumAuction]
  · simp only [expostUtility, sumAuction]
    split_ifs with h
    · rw [h.1]; linarith [h.2]
    · simp
  · rcases hq θ i with h | h <;> rw [h]
    exact zero_le_one
  · rw [Fin.sum_univ_two]
    simp only [sumAuction]
    split_ifs <;> simp_all
  · simp only [sumAuction] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  · fin_cases i
    · have h1 : θ 1 ≤ 1 := (hθ 1).2
      simp only [expostUtility, sumAuction, Fin.zero_eta, true_and, Function.update_self, ne_eq,
        one_ne_zero, not_false_eq_true, Function.update_of_ne, zero_add, zero_mul, zero_sub]
      split_ifs <;> linarith
    · simp [expostUtility, sumAuction]
  · rintro ⟨ψ, hψ, h⟩
    have hp : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        IsTypeProfile (fun _ => (0 : ℝ)) (fun _ => 1) ![x, y] := fun x y hx hy j => by
      fin_cases j
      · simpa using hx
      · simpa using hy
    have h2 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h4 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e1 := (h _ (hp _ _ h2 h2) 0).1
    have e2 := (h _ (hp _ _ h2 h4) 0).1
    have e3 : sumAuction.q ![1 / 2, 1 / 2] 0 = 1 := by simp [sumAuction]; norm_num
    have e4 : sumAuction.q ![1 / 2, 1 / 4] 0 = 0 := by simp [sumAuction]; norm_num
    rw [e3] at e1
    rw [e4] at e2
    have w1 := scoreToBeat_le_iff.1 (canonicalAuction_pos_iff.1 (e1 ▸ one_pos))
    refine absurd e2 (ne_of_lt (canonicalAuction_pos_iff.2 (scoreToBeat_le_iff.2
      ⟨by simpa using w1.1, fun j hj => ?_⟩)))
    rw [Fin.eq_one_of_ne_zero j hj]
    have w2 := w1.2 1 one_ne_zero
    have w3 := hψ.strictMono 1 h4 h2 (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at w2 ⊢
    linarith

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dominant strategies compared with Bayesian equilibria

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.1 (pp. 77-78).

* `isIC_of_isDSIC`, `isIR_of_isExPostIR`: for every distribution of the types, dominant strategy
  incentive compatibility implies incentive compatibility in the sense of Chapter 3, and ex post
  individual rationality implies interim individual rationality.
* `claim_4_1_stricter`: the converses fail. The mechanism of Section 3.2.5 in which the payments
  depend on the own type only maximises expected welfare, but it has neither of the two stronger
  properties.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism prior IsProfile)
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity} {K : DirectMechanism ι}

/-- Börgers, p. 77: dominant strategies form a Bayesian equilibrium, whatever the distribution of
the types. -/
theorem isIC_of_isDSIC (hK : K.IsAdmissible D)
    (h : IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) K) : K.IsIC D :=
  BayesianExamples.isIC_of_expost hK fun i y hy x hx z hz => h i y hy x hx z hz

/-- Börgers, p. 78: ex post individual rationality implies interim individual rationality. -/
theorem isIR_of_isExPostIR (hK : K.IsAdmissible D)
    (h : IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) K) : K.IsIR D :=
  BayesianExamples.isIR_of_expost hK fun θ hθ i => h θ hθ i

/-- If the lowest type of agent `i` has utility zero at all types of the others, his interim
utility is zero. -/
theorem U_lowest_eq_zero (hK : K.IsAdmissible D) {i : ι}
    (h : ∀ θ, IsProfile D θ → expostUtility K (Function.update θ i (D i).lo) i = 0) :
    K.U D i (D i).lo = 0 := by
  have h1 := DirectMechanism.expectedUtility_eq hK (i := i) (D i).lo
    (BayesianExamples.lo_mem (D i))
  change _ = K.U D i (D i).lo at h1
  rw [← h1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [BayesianExamples.ae_isProfile D] with y hy
  have := h y hy
  rwa [expostUtility, Function.update_self] at this

/-- The payment of type `x ∈ [0, 1]` in the welfare-maximising mechanism of Example 3.1 with
payments that depend on the own type only. -/
theorem uniform_canonical_payment (θ : Fin 2 → ℝ) (i : Fin 2) (h : θ i ∈ Set.Icc (0 : ℝ) 1) :
    (BayesianExamples.canonical BayesianExamples.twoUniform BayesianExamples.welfareRule 0).t θ i =
      θ i ^ 2 / 2 := by
  have hQ : ∀ x ∈ Set.Icc (0 : ℝ) 1, BayesianExamples.interimAlloc BayesianExamples.twoUniform
      BayesianExamples.welfareRule i x = x := fun x hx => by
    rw [BayesianExamples.interimAlloc_welfareRule]
    have h1 : ∀ j, (BayesianExamples.twoUniform j).cdf x = x := fun j =>
      MWG.MechanismDesign.uniform01_cdf hx
    simp only [BayesianExamples.rivalsCdf, h1, Finset.prod_const]
    simp
  refine (BayesianExamples.interimPayment_of_mem _ _ (i := i) h).trans ?_
  rw [hQ _ h, intervalIntegral.integral_congr (g := fun s => s) fun s hs => ?_, integral_id]
  · change θ i * θ i - (θ i ^ 2 - 0 ^ 2) / 2 - 0 = _
    ring
  · change s ∈ Set.uIcc 0 (θ i) at hs
    rw [Set.uIcc_of_le h.1] at hs
    exact hQ s ⟨hs.1, hs.2.trans h.2⟩

/-- Börgers, pp. 77-78: the converse implications fail. With two buyers whose values are uniform on
`[0, 1]` there is a feasible auction in the sense of Chapter 3, even one that maximises expected
welfare, which is not dominant strategy incentive-compatible and not ex post individually
rational. -/
theorem claim_4_1_stricter : ∃ K : DirectMechanism (Fin 2),
    BayesianExamples.IsWelfareOptimal BayesianExamples.twoUniform K ∧
      K.IsIC BayesianExamples.twoUniform ∧ K.IsIR BayesianExamples.twoUniform ∧
      ¬IsDSIC (fun _ => 0) (fun _ => 1) K ∧ ¬IsExPostIR (fun _ => 0) (fun _ => 1) K := by
  have hW := BayesianExamples.proposition_3_5_exists (D := BayesianExamples.twoUniform)
    fun _ => le_rfl
  set K := BayesianExamples.canonical BayesianExamples.twoUniform BayesianExamples.welfareRule 0
  have hp : IsTypeProfile (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ : Fin 2 => 1 / 2) := fun _ =>
    ⟨by norm_num, by norm_num⟩
  have h4 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hq : ∀ x : ℝ, x < 1 / 2 →
      K.q (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 x) 0 = 0 := fun x hx =>
    BayesianExamples.welfareRule_eq_zero fun h => absurd (h 1 one_ne_zero) (by
      simpa using hx.le)
  have ht : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      K.t (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 x) 0 = x ^ 2 / 2 := fun x hx => by
    have := uniform_canonical_payment (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 x) 0
      (by simpa using hx)
    rwa [Function.update_self] at this
  refine ⟨K, hW, hW.1.ic, hW.1.ir, fun h => ?_, fun h => ?_⟩
  · have := h 0 _ hp _ h4 _ h0
    rw [hq _ (by norm_num), hq _ (by norm_num), ht _ h0, ht _ h4] at this
    norm_num at this
  · have := h _ (isTypeProfile_update hp (i := 0) h4) 0
    rw [expostUtility, hq _ (by norm_num), ht _ h4] at this
    norm_num at this

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dominant strategy auctions that maximise revenue or welfare

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 4.1 (p. 78) and 4.2.4
(p. 84).

* `canonicalAuction_isFeasible`: for measurable scores a canonical auction is a feasible auction of
  Chapter 3, for every distribution of the types, and the lowest types have utility zero.
* `claim_4_2_revenue`: under Assumption 3.1 one of the auctions that maximise expected revenue among
  all Bayesian incentive compatible, interim individually rational auctions is dominant strategy
  incentive-compatible and ex post individually rational. No continuity of the virtual valuations
  is used. `claim_4_2_revenue_canonical`: if they are continuous, the canonical auction with the
  scores `ψ_i` of (4.1) is such an auction.
* `claim_4_2_second_price`: with `ψ_i(x) = x` and a common interval of nonnegative types the
  canonical auction is the second-price auction. `claim_4_2_welfare_expost`,
  `claim_4_2_welfare`: it maximises welfare at every type vector and in expectation.
* `claim_4_1_weakly_dominant`, `claim_4_1_not_strictly_dominant`: the remark on terminology of
  p. 78, for the second-price auction with two buyers.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism prior IsProfile)
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)
open Krishna.PrivateValues (winProb highestRival secondPrice)

variable {ι : Type*}

/-! ### The price as a function of the score to beat -/

/-- The smallest type in `[a, b]` whose value `f` is at least `y`, and `b` if there is none. -/
noncomputable def lowestReaching (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf (insert b {x | x ∈ Set.Icc a b ∧ y ≤ f x})

theorem lowestReaching_bdd {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (y : ℝ) :
    a ∈ lowerBounds (insert b {x | x ∈ Set.Icc a b ∧ y ≤ f x}) := by
  rintro x (rfl | hx)
  · exact hab
  · exact hx.1.1

theorem lowestReaching_mem {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (y : ℝ) :
    lowestReaching a b f y ∈ Set.Icc a b :=
  ⟨le_csInf (Set.insert_nonempty _ _) (lowestReaching_bdd hab f y),
    csInf_le ⟨a, lowestReaching_bdd hab f y⟩ (Set.mem_insert _ _)⟩

theorem lowestReaching_mono {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    Monotone (lowestReaching a b f) := fun _ _ h =>
  csInf_le_csInf ⟨a, lowestReaching_bdd hab f _⟩ (Set.insert_nonempty _ _)
    (Set.insert_subset_insert fun _ hx => ⟨hx.1, h.trans hx.2⟩)

variable [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity}

/-! ### Canonical auctions are feasible auctions of Chapter 3 -/

theorem canonicalAuction_t_eq {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} (hψ : IsScore lo hi ψ)
    (hle : ∀ i, lo i ≤ hi i) (θ : ι → ℝ) (i : ι) : (canonicalAuction lo hi ψ).t θ i =
      (canonicalAuction lo hi ψ).q θ i * if scoreToBeat ψ θ i ≤ ψ i (hi i) then
        lowestReaching (lo i) (hi i) (ψ i) (scoreToBeat ψ θ i) else 0 := by
  rw [canonicalAuction_t]
  have hh : hi i ∈ Set.Icc (lo i) (hi i) := ⟨hle i, le_rfl⟩
  congr 1
  split_ifs with h
  · have h1 : hi i ∈ winningTypes lo hi ψ θ i := ⟨hh, h⟩
    exact congrArg sInf (Set.insert_eq_of_mem h1).symm
  · have : winningTypes lo hi ψ θ i = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      h (hx.2.trans ((hψ.strictMono i).monotoneOn hx.1 hh hx.1.2))
    rw [this, Real.sInf_empty]

/-- For measurable scores a canonical auction is a feasible auction of Chapter 3, whatever the
distributions of the types, and the lowest types have interim utility zero. -/
theorem canonicalAuction_isFeasible {ψ : ι → ℝ → ℝ}
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) ψ) (hm : ∀ i, Measurable (ψ i)) :
    BayesianExamples.IsFeasibleAuction D
        (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) ψ) ∧
      ∀ i, (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) ψ).U D i (D i).lo = 0 := by
  set lo : ι → ℝ := fun i => (D i).lo
  set hi : ι → ℝ := fun i => (D i).hi
  have hle : ∀ i, lo i ≤ hi i := fun i => (D i).lo_lt_hi.le
  have hq : ∀ i, Measurable fun θ => (canonicalAuction lo hi ψ).q θ i := fun i =>
    (Krishna.PrivateValues.measurable_winProb 0 i).comp
      (measurable_pi_iff.2 fun j => (hm j).comp (measurable_pi_apply j))
  have hb := scoreToBeat_measurable hm
  have ht : ∀ i, Measurable fun θ => (canonicalAuction lo hi ψ).t θ i := fun i => by
    simp only [canonicalAuction_t_eq hψ hle]
    refine (hq i).mul (Measurable.ite (measurableSet_le (hb i) measurable_const) ?_
      measurable_const)
    exact (lowestReaching_mono (hle i) (ψ i)).measurable.comp (hb i)
  have hA : (canonicalAuction lo hi ψ).IsAdmissible D := by
    refine BayesianExamples.admissible_of_bounded ⟨hq, fun i => ⟨1, fun θ _ => ?_⟩⟩ ht
      fun i => ⟨|lo i| + |hi i|, fun θ _ => ?_⟩
    · have := canonicalAuction_q_mem lo hi ψ θ i
      rw [abs_of_nonneg this.1]; exact this.2
    · have h1 := canonicalAuction_q_mem lo hi ψ θ i
      rw [canonicalAuction_t_eq hψ hle, abs_mul, abs_of_nonneg h1.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans ?_
      split_ifs
      · exact MWG.MechanismDesign.re_abs_le_of_mem (lowestReaching_mem (hle i) _ _)
      · rw [abs_zero]; positivity
  have h2 := canonicalAuction_isDSIC hψ
  exact ⟨⟨hA, fun θ _ => BayesianExamples.winProb_mem_saleAlloc _ _, isIC_of_isDSIC hA h2.1,
    isIR_of_isExPostIR hA h2.2⟩, fun i => U_lowest_eq_zero hA fun θ hθ =>
      canonicalAuction_lowest hθ i⟩

/-- A buyer wins without a tie iff his score is positive and above all other scores. -/
theorem scoreToBeat_lt_iff {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι} {y : ℝ} :
    scoreToBeat ψ θ i < y ↔ 0 < y ∧ ∀ j, j ≠ i → ψ j (θ j) < y := by
  have h1 := scoreToBeat_le_iff.1 (le_refl (scoreToBeat ψ θ i))
  refine ⟨fun h => ⟨h1.1.trans_lt h, fun j hj => (h1.2 j hj).trans_lt h⟩, fun h => ?_⟩
  rcases scoreToBeat_eq ψ θ i with h2 | ⟨j, hj, h2⟩
  · rw [h2]; exact h.1
  · rw [h2]; exact h.2 j hj

/-- Without ties the good goes to the buyer with the highest positive score. -/
theorem canonicalAuction_eq_winnerRule {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ}
    (h : BayesianExamples.NoTie ψ θ) :
    (canonicalAuction lo hi ψ).q θ = BayesianExamples.winnerRule ψ θ := by
  funext i
  by_cases h1 : 0 < ψ i (θ i) ∧ ∀ j, j ≠ i → ψ j (θ j) < ψ i (θ i)
  · rw [BayesianExamples.winnerRule_eq_one h1.1 h1.2,
      canonicalAuction_eq_one (scoreToBeat_lt_iff.2 h1)]
  · rw [BayesianExamples.winnerRule_eq_zero h1]
    refine canonicalAuction_eq_zero (lt_of_le_of_ne (not_lt.1 fun h2 =>
      h1 (scoreToBeat_lt_iff.1 h2)) fun h2 => ?_)
    rcases scoreToBeat_eq ψ θ i with h3 | ⟨j, hj, h3⟩
    · exact h.1 i (h2.trans h3)
    · exact h.2 i j hj.symm (h2.trans h3)

/-! ### Expected revenue -/

/-- Börgers, p. 84: the canonical auction with the scores (4.1). If the virtual valuations are
strictly increasing (Assumption 3.1) and continuous, it is dominant strategy incentive-compatible
and ex post individually rational, and it maximises expected revenue among all auctions that are
Bayesian incentive compatible and interim individually rational. -/
theorem claim_4_2_revenue_canonical
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) fun i => (D i).virtualValue) :
    BayesianExamples.IsRevenueOptimal D (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi)
        fun i => (D i).virtualValue) ∧
      IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) (canonicalAuction (fun i => (D i).lo)
        (fun i => (D i).hi) fun i => (D i).virtualValue) ∧
      IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) (canonicalAuction (fun i => (D i).lo)
        (fun i => (D i).hi) fun i => (D i).virtualValue) := by
  obtain ⟨hK, h0⟩ := canonicalAuction_isFeasible hψ fun i =>
    MWG.MechanismDesign.mss_measurable_virtualValue (D i)
  have hD : BayesianExamples.Assumption31 D := hψ.strictMono
  refine ⟨(BayesianExamples.proposition_3_4_iff hD.isRegular hK).2 ⟨?_, fun i x hx => ?_⟩,
    canonicalAuction_isDSIC hψ⟩
  · filter_upwards [BayesianExamples.claim_3_2_ties_null hD.isRegular] with θ hθ using
      canonicalAuction_eq_winnerRule hθ
  · rw [hK.payment_le i hx, h0 i, sub_zero]

/-- Börgers, p. 84: the seller does not lose any expected revenue if he insists on dominant
strategies. Under Assumption 3.1 there is a dominant strategy incentive-compatible, ex post
individually rational auction, in which the lowest types have utility zero, that maximises expected
revenue among all auctions that are Bayesian incentive compatible and interim individually
rational. The virtual valuations need not be continuous. -/
theorem claim_4_2_revenue (hD : BayesianExamples.Assumption31 D) : ∃ K : DirectMechanism ι,
    BayesianExamples.IsRevenueOptimal D K ∧
      IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) K ∧
      IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) K ∧
      ∀ i θ, IsTypeProfile (fun i => (D i).lo) (fun i => (D i).hi) θ →
        expostUtility K (Function.update θ i (D i).lo) i = 0 := by
  set v : ι → ℝ → ℝ := fun i => (D i).virtualValue
  have hle : ∀ i, (D i).lo ≤ (D i).hi := fun i => (D i).lo_lt_hi.le
  set p : (ι → ℝ) → ι → ℝ := fun θ i =>
    lowestReaching (D i).lo (D i).hi (v i) (scoreToBeat v θ i) with hpdef
  have hmem : ∀ θ i, p θ i ∈ Set.Icc (D i).lo (D i).hi := fun θ i =>
    lowestReaching_mem (hle i) _ _
  have hwin : ∀ θ, IsProfile D θ → ∀ i, p θ i < θ i → scoreToBeat v θ i < v i (θ i) := by
    intro θ hθ i h
    obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) h
    rcases hx with rfl | hx
    · exact absurd hxlt (hθ i).2.not_gt
    · exact hx.2.trans_lt (hD i hx.1 (hθ i) hxlt)
  have hp : BayesianExamples.IsThreshold D p := by
    refine ⟨fun i => ?_, fun θ i z => ?_, fun θ _ i => (hmem θ i).1, fun i =>
      ⟨_, fun θ _ => MWG.MechanismDesign.re_abs_le_of_mem (hmem θ i)⟩, fun θ hθ i j hij h1 h2 => ?_⟩
    · exact (lowestReaching_mono (hle i) (v i)).measurable.comp (scoreToBeat_measurable
        (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i)) i)
    · simp only [hpdef, scoreToBeat_update]
    · have h3 := (scoreToBeat_lt_iff.1 (hwin θ hθ i h1)).2 j hij.symm
      have h4 := (scoreToBeat_lt_iff.1 (hwin θ hθ j h2)).2 i hij
      exact lt_asymm h3 h4
  have hq : ∀ᵐ θ ∂prior D, (BayesianExamples.thresholdMechanism p).q θ =
      BayesianExamples.revenueRule D θ := by
    have h1 : ∀ᵐ θ ∂prior D, ∀ i, θ i ≠ p θ i := ae_all_iff.2 fun i =>
      BayesianExamples.ae_type_ne D i (hp.measurable i) fun θ z => hp.own θ i z
    filter_upwards [h1, BayesianExamples.ae_isProfile D] with θ hne hθ
    funext i
    simp only [BayesianExamples.thresholdMechanism]
    split_ifs with h
    · have h2 := scoreToBeat_lt_iff.1 (hwin θ hθ i h)
      exact (BayesianExamples.winnerRule_eq_one h2.1 h2.2).symm
    · refine (BayesianExamples.winnerRule_eq_zero fun h2 => h ?_).symm
      refine lt_of_le_of_ne (csInf_le ⟨_, lowestReaching_bdd (hle i) _ _⟩
        (Set.mem_insert_of_mem _ ⟨hθ i, ?_⟩)) (hne i).symm
      exact (scoreToBeat_lt_iff.2 h2).le
  refine ⟨BayesianExamples.thresholdMechanism p,
    BayesianExamples.thresholdMechanism_isRevenueOptimal hD.isRegular hp hq,
    fun i θ _ x _ z _ => (BayesianExamples.thresholdMechanism_dominant hp θ i x z).1,
    fun θ _ i => ?_, fun i θ _ => ?_⟩
  · have := (BayesianExamples.thresholdMechanism_dominant hp θ i (θ i) (θ i)).2
    rwa [Function.update_eq_self] at this
  · rw [expostUtility, Function.update_self, BayesianExamples.thresholdMechanism_utility hp]
    have := (hmem θ i).1.not_gt
    simp only [this, ↓reduceIte]

/-- Example 3.1 satisfies the assumptions of `claim_4_2_revenue_canonical`: with values uniform on
`[0, 1]` the virtual valuations are `2 x - 1`. -/
theorem uniform_isScore : IsScore (fun i => (BayesianExamples.twoUniform i).lo)
    (fun i => (BayesianExamples.twoUniform i).hi)
    fun i => (BayesianExamples.twoUniform i).virtualValue := by
  have e : ∀ i, Set.EqOn (BayesianExamples.twoUniform i).virtualValue (fun x => 2 * x - 1)
      (Set.Icc (0 : ℝ) 1) := fun i x hx => MWG.MechanismDesign.oa_uniform01_virtualValue hx
  constructor
  · intro i x hx y hy hxy
    rw [e i hx, e i hy]; linarith
  · intro i
    exact ((continuous_const.mul continuous_id).sub continuous_const).continuousOn.congr (e i)

/-! ### Welfare -/

omit [Fintype ι] [DecidableEq ι] in
/-- The scores `ψ_i(x) = x` (Börgers, p. 84). -/
theorem id_isScore (lo hi : ι → ℝ) : IsScore lo hi fun _ x => x :=
  ⟨fun _ _ _ _ _ h => h, fun _ => continuousOn_id⟩

/-- Börgers, p. 84: with `ψ_i(x) = x` and a common interval `[a, b]` of nonnegative types the
canonical auction is the second-price auction with truthful bids: a highest bidder wins, with equal
probabilities in a tie, and pays the highest bid of the others. -/
theorem claim_4_2_second_price [Nontrivial ι] {a b : ℝ} (ha : 0 ≤ a) {θ : ι → ℝ}
    (hθ : IsTypeProfile (fun _ => a) (fun _ => b) θ) (i : ι) :
    (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).q θ i = winProb 0 θ i ∧
      (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).t θ i =
        winProb 0 θ i * highestRival θ i ∧
      (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).t θ i =
        (secondPrice ι 0).payment θ i := by
  have h0 : a ≤ highestRival θ i := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact (hθ j).1.trans (Krishna.PrivateValues.le_highestRival θ hj)
  have hs : scoreToBeat (fun _ x => x) θ i = highestRival θ i := by
    refine le_antisymm (scoreToBeat_le_iff.2 ⟨ha.trans h0, fun j hj =>
      Krishna.PrivateValues.le_highestRival θ hj⟩) ?_
    exact (Krishna.PrivateValues.highestRival_le_iff θ i _).2
      (scoreToBeat_le_iff.1 (le_refl (scoreToBeat (fun _ x => x) θ i))).2
  have h1 : (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).t θ i =
      winProb 0 θ i * highestRival θ i := by
    rw [canonicalAuction_t]
    change winProb 0 θ i * _ = _
    by_cases h : 0 < (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).q θ i
    · have h2 := canonicalAuction_pos_iff.1 h
      rw [hs] at h2
      congr 1
      refine IsLeast.csInf_eq ⟨⟨⟨h0, h2.trans (hθ i).2⟩, hs.le⟩, fun x hx => ?_⟩
      rw [← hs]; exact hx.2
    · have h2 : winProb 0 θ i = 0 := le_antisymm (not_lt.1 h)
        (Krishna.PrivateValues.winProb_nonneg _ _ _)
      rw [h2, zero_mul, zero_mul]
  refine ⟨rfl, h1, h1.trans ?_⟩
  simp [Krishna.PrivateValues.Format.payment, secondPrice, max_eq_right (ha.trans h0)]

/-- Börgers, p. 84: the canonical auction with `ψ_i(x) = x` maximises welfare at every type vector
with nonnegative types, among all allocations of the good. -/
theorem claim_4_2_welfare_expost [Nonempty ι] (lo hi : ι → ℝ) {θ : ι → ℝ} (h0 : ∀ i, 0 ≤ θ i)
    {a : ι → ℝ} (ha : a ∈ saleAlloc ι) :
    ∑ i, θ i * a i ≤ ∑ i, θ i * (canonicalAuction lo hi fun _ x => x).q θ i := by
  obtain ⟨m, hm⟩ := Finite.exists_max θ
  have h1 : ∑ i, θ i * (canonicalAuction lo hi fun _ x => x).q θ i = θ m := by
    have h2 : ∀ i, θ i * (canonicalAuction lo hi fun _ x => x).q θ i =
        θ m * winProb 0 θ i := fun i => by
      by_cases h : 0 < (canonicalAuction lo hi fun _ x => x).q θ i
      · have h3 := (Krishna.PrivateValues.mem_winners.1
          (Krishna.PrivateValues.winProb_pos_iff.1 h)).2 m
        rw [le_antisymm (hm i) h3]; rfl
      · have h3 : winProb 0 θ i = 0 := le_antisymm (not_lt.1 h)
          (Krishna.PrivateValues.winProb_nonneg _ _ _)
        change θ i * winProb 0 θ i = _
        rw [h3, mul_zero, mul_zero]
    simp only [h2]
    rw [← Finset.mul_sum, Krishna.PrivateValues.sum_winProb ⟨m, h0 m⟩, mul_one]
  rw [h1]
  calc ∑ i, θ i * a i ≤ ∑ i, θ m * a i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (ha.1 i)
    _ = θ m * ∑ i, a i := (Finset.mul_sum _ _ _).symm
    _ ≤ θ m := mul_le_of_le_one_right (h0 m) ha.2

/-- Börgers, p. 84: with at least two buyers and nonnegative values the canonical auction with
`ψ_i(x) = x` maximises expected welfare among all auctions that are Bayesian incentive compatible
and interim individually rational, for every distribution of the types. -/
theorem claim_4_2_welfare [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) :
    BayesianExamples.IsWelfareOptimal D
        (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) fun _ x => x) ∧
      IsDSIC (fun i => (D i).lo) (fun i => (D i).hi)
        (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) fun _ x => x) ∧
      IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi)
        (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) fun _ x => x) := by
  have hψ := id_isScore (fun i => (D i).lo) fun i => (D i).hi
  obtain ⟨hK, -⟩ := canonicalAuction_isFeasible hψ fun _ => measurable_id
  refine ⟨(BayesianExamples.proposition_3_5 h0 hK).1.2 ?_, canonicalAuction_isDSIC hψ⟩
  filter_upwards [BayesianExamples.ae_pos_noTie h0] with θ hθ
  rw [canonicalAuction_eq_winnerRule hθ.2]
  exact (BayesianExamples.welfareRule_eq_winnerRule fun i _ => hθ.1 i).symm

/-! ### The word "dominant" -/

/-- The utility of type `x` of buyer `0` who reports `z` against the report `y`, in the second-price
auction with two buyers and types in `[0, 1]`. -/
noncomputable def secondPriceUtility (x z y : ℝ) : ℝ :=
  x * (canonicalAuction (fun _ : Fin 2 => 0) (fun _ => 1) fun _ x => x).q ![z, y] 0 -
    (canonicalAuction (fun _ : Fin 2 => 0) (fun _ => 1) fun _ x => x).t ![z, y] 0

theorem secondPriceUtility_eq {z y : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (x : ℝ) : (y < z → secondPriceUtility x z y = x - y) ∧
      (z < y → secondPriceUtility x z y = 0) := by
  have hθ : IsTypeProfile (fun _ => (0 : ℝ)) (fun _ => 1) ![z, y] := fun j => by
    fin_cases j
    · simpa using hz
    · simpa using hy
  obtain ⟨h1, h2, -⟩ := claim_4_2_second_price le_rfl hθ 0
  have h3 : highestRival ![z, y] 0 = y := by
    obtain ⟨j, hj, h⟩ := Krishna.PrivateValues.exists_highestRival_eq ![z, y] 0
    rw [h, Fin.eq_one_of_ne_zero j hj]; simp
  rw [secondPriceUtility, h1, h2, h3]
  constructor
  · intro h
    have : winProb 0 ![z, y] 0 = 1 := Krishna.PrivateValues.winProb_of_forall_lt
      (by simpa using hz.1) fun j hj => by rw [Fin.eq_one_of_ne_zero j hj]; simpa using h
    rw [this]; ring
  · intro h
    have : winProb 0 ![z, y] 0 = 0 := Krishna.PrivateValues.winProb_of_lt (j := 1)
      (by simpa using h)
    rw [this]; ring

/-- Börgers, p. 78: the conclusions often remain true if "dominant" means "weakly dominant" in the
sense of game theory. In the second-price auction with two buyers and types in `[0, 1]` the true
type `x` is at least as good as every other report `z` against all reports of the other buyer, and
strictly better against some report. -/
theorem claim_4_1_weakly_dominant {x z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hne : z ≠ x) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, secondPriceUtility x z y ≤ secondPriceUtility x x y) ∧
      ∃ y ∈ Set.Icc (0 : ℝ) 1, secondPriceUtility x z y < secondPriceUtility x x y := by
  constructor
  · intro y _
    have := (canonicalAuction_dominant (i := 0) (θ := ![x, y])
      (id_isScore (fun _ : Fin 2 => 0) fun _ => 1) hx hz).1
    have e : ∀ w : ℝ, Function.update ![x, y] 0 w = ![w, y] := fun w => by
      funext j; fin_cases j <;> simp
    rwa [e, e] at this
  · have hy : (x + z) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩
    refine ⟨_, hy, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · rw [(secondPriceUtility_eq hz hy x).2 (by linarith),
        (secondPriceUtility_eq hx hy x).1 (by linarith)]
      linarith
    · rw [(secondPriceUtility_eq hz hy x).1 (by linarith),
        (secondPriceUtility_eq hx hy x).2 (by linarith)]
      linarith

/-- Börgers, p. 78: the conclusions do not remain true if "dominant" means "strictly dominant". In
the second-price auction the type `1` and the report `3/4` lead to the same utility if the other
buyer reports `0`. -/
theorem claim_4_1_not_strictly_dominant :
    ¬∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ x → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      secondPriceUtility x z y < secondPriceUtility x x y := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have := h 1 h1 _ h2 (by norm_num) 0 h0
  rw [(secondPriceUtility_eq h2 h0 1).1 (by norm_num),
    (secondPriceUtility_eq h1 h0 1).1 one_pos] at this
  exact lt_irrefl _ this

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dominant strategy mechanisms for a public good

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 4.3.1-4.3.4 (pp. 84-88) and
Problem (b) of Section 4.6 (p. 94).

* A direct mechanism is a `BayesianExamples.PublicMechanism` (Definition 3.4); `M.toDirect` gives
  every agent the common decision `q θ` as allocation. `IsZeroOne` is the restriction to
  deterministic decisions.
* `proposition_4_5`: the threshold form of dominant strategy incentive-compatible deterministic
  mechanisms; `claim_4_3_cutoff_outside` (the note after the proposition). `proposition_4_6`.
* `canonicalPublic lo hi ψ c`, `IsCanonicalPublic` (Definition 4.4), `definition_4_4_pay`,
  `proposition_4_7`; `claim_4_3_canonical_deficit`: canonical mechanisms need not cover the cost.
* `problem_4_b`: for random decisions Proposition 4.2 is the characterisation;
  `problem_4_b_special` derives the threshold form of Proposition 4.5 from it directly, by computing
  the integral in the payment formula.

The type interval may depend on the agent, and its ends may be negative.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism PublicMechanism)

variable {ι : Type*} {lo hi : ι → ℝ} {M : PublicMechanism ι}

/-- The decision about the public good is deterministic: `q θ ∈ {0, 1}` (Börgers, p. 85). -/
def IsZeroOne (lo hi : ι → ℝ) (M : PublicMechanism ι) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → M.q θ = 0 ∨ M.q θ = 1

/-- Two public good mechanisms agree at all possible type vectors. -/
def AgreesOn (lo hi : ι → ℝ) (M M' : PublicMechanism ι) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → M.q θ = M'.q θ ∧ ∀ i, M.t θ i = M'.t θ i

variable [DecidableEq ι]

/-- **Proposition 4.5** (Börgers, p. 86). A deterministic direct mechanism is dominant strategy
incentive-compatible iff for every agent `i` and all types of the others there are a cutoff `p` and
payments `τ₀`, `τ₁` with `τ₁ - τ₀ = p`, such that types below `p` do not get the public good and
pay `τ₀`, types above `p` get it and pay `τ₁`, and for type `p` one of the two is the case. -/
theorem proposition_4_5 (hM : IsZeroOne lo hi M) : IsDSIC lo hi M.toDirect ↔
    ∀ i θ, IsTypeProfile lo hi θ → ∃ p τ₀ τ₁ : ℝ,
      (∀ x ∈ Set.Icc (lo i) (hi i), x < p →
        M.q (Function.update θ i x) = 0 ∧ M.t (Function.update θ i x) i = τ₀) ∧
      (∀ x ∈ Set.Icc (lo i) (hi i), p < x →
        M.q (Function.update θ i x) = 1 ∧ M.t (Function.update θ i x) i = τ₁) ∧
      (∀ x ∈ Set.Icc (lo i) (hi i), x = p →
        (M.q (Function.update θ i x) = 0 ∧ M.t (Function.update θ i x) i = τ₀) ∨
        (M.q (Function.update θ i x) = 1 ∧ M.t (Function.update θ i x) i = τ₁)) ∧
      τ₁ - τ₀ = p :=
  forall_congr' fun i => forall₂_congr fun θ hθ =>
    isIC_iff_threshold (S := agentView M.toDirect i θ) fun _ hx => hM _ (isTypeProfile_update hθ hx)

/-- The note after Proposition 4.5 (Börgers, p. 86): if the cutoff is below the lowest type, the
good is always produced, and if it is above the highest type, the good is never produced. -/
theorem claim_4_3_cutoff_outside {i : ι} {θ : ι → ℝ} {p τ₀ τ₁ : ℝ}
    (h : IsThresholdForm (agentView M.toDirect i θ) (Set.Icc (lo i) (hi i)) p τ₀ τ₁) :
    (p < lo i → ∀ x ∈ Set.Icc (lo i) (hi i), M.q (Function.update θ i x) = 1) ∧
      (hi i < p → ∀ x ∈ Set.Icc (lo i) (hi i), M.q (Function.update θ i x) = 0) :=
  ⟨fun hp x hx => (h.2.1 x hx (hp.trans_le hx.1)).1, fun hp x hx =>
    (h.1 x hx (hx.2.trans_lt hp)).1⟩

/-- **Proposition 4.6** (Börgers, p. 87). A dominant strategy incentive-compatible mechanism is ex
post individually rational iff for every agent `i` and all types of the others
`t_i(lo) ≤ lo q(lo)`. The decision may be random. -/
theorem proposition_4_6 (h : IsDSIC lo hi M.toDirect)
    (hq : ∀ θ, IsTypeProfile lo hi θ → 0 ≤ M.q θ) :
    IsExPostIR lo hi M.toDirect ↔ ∀ i θ, IsTypeProfile lo hi θ →
      M.t (Function.update θ i (lo i)) i ≤ lo i * M.q (Function.update θ i (lo i)) :=
  proposition_4_3 h fun θ hθ _ => hq θ hθ

omit [DecidableEq ι] in
theorem IsZeroOne.nonneg {θ : ι → ℝ} (hM : IsZeroOne lo hi M) (hθ : IsTypeProfile lo hi θ) :
    0 ≤ M.q θ := by
  rcases hM θ hθ with h | h <;> rw [h]
  exact zero_le_one

/-! ### Canonical mechanisms -/

variable [Fintype ι]

/-- The sum of the scores of the agents other than `i`. -/
def othersScore (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ Finset.univ.erase i, ψ j (θ j)

theorem othersScore_add (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) :
    ψ i (θ i) + othersScore ψ θ i = ∑ j, ψ j (θ j) :=
  Finset.add_sum_erase Finset.univ (fun j => ψ j (θ j)) (Finset.mem_univ i)

theorem othersScore_update (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) (x : ℝ) :
    othersScore ψ (Function.update θ i x) i = othersScore ψ θ i :=
  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem sum_score_update (ψ : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) (x : ℝ) :
    ∑ j, ψ j (Function.update θ i x j) = ψ i x + othersScore ψ θ i := by
  rw [← othersScore_add ψ _ i, othersScore_update, Function.update_self]

/-- The types with which agent `i` makes the sum of the scores at least `c`. -/
def producingTypes (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (c : ℝ) (θ : ι → ℝ) (i : ι) : Set ℝ :=
  {x | x ∈ Set.Icc (lo i) (hi i) ∧ c ≤ ψ i x + othersScore ψ θ i}

open Classical in
/-- **Definition 4.4** (Börgers, p. 87). The public good is produced iff `∑ ψ_i(θ_i) ≥ c`. If it is
produced, agent `i` pays the lowest type with which it would still have been produced; otherwise
nobody pays. -/
noncomputable def canonicalPublic (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (c : ℝ) : PublicMechanism ι where
  q θ := if c ≤ ∑ i, ψ i (θ i) then 1 else 0
  t θ i := if c ≤ ∑ i, ψ i (θ i) then sInf (producingTypes lo hi ψ c θ i) else 0

/-- A direct mechanism is canonical (Definition 4.4) if it agrees at all possible type vectors with
`canonicalPublic lo hi ψ c` for some scores `ψ`. -/
def IsCanonicalPublic (lo hi : ι → ℝ) (c : ℝ) (M : PublicMechanism ι) : Prop :=
  ∃ ψ, IsScore lo hi ψ ∧ AgreesOn lo hi M (canonicalPublic lo hi ψ c)

variable {ψ : ι → ℝ → ℝ} {c : ℝ} {θ : ι → ℝ} {i : ι}

theorem canonicalPublic_of_le (h : c ≤ ∑ i, ψ i (θ i)) :
    (canonicalPublic lo hi ψ c).q θ = 1 ∧
      (canonicalPublic lo hi ψ c).t θ i = sInf (producingTypes lo hi ψ c θ i) := by
  simp [canonicalPublic, h]

theorem canonicalPublic_of_lt (h : ∑ i, ψ i (θ i) < c) :
    (canonicalPublic lo hi ψ c).q θ = 0 ∧ (canonicalPublic lo hi ψ c).t θ i = 0 := by
  simp [canonicalPublic, h.not_ge]

/-- The decision of a canonical mechanism in terms of the sum of the scores. -/
theorem canonicalPublic_q_iff : ((canonicalPublic lo hi ψ c).q θ = 1 ↔ c ≤ ∑ i, ψ i (θ i)) ∧
    ((canonicalPublic lo hi ψ c).q θ = 0 ↔ ∑ i, ψ i (θ i) < c) := by
  rcases le_or_gt c (∑ i, ψ i (θ i)) with h | h
  · simp [canonicalPublic, h]
  · simp [canonicalPublic, h, h.not_ge]

theorem canonicalPublic_zeroOne (lo hi : ι → ℝ) (ψ : ι → ℝ → ℝ) (c : ℝ) :
    IsZeroOne lo hi (canonicalPublic lo hi ψ c) := fun θ _ => by
  rcases le_or_gt c (∑ i, ψ i (θ i)) with h | h
  · exact Or.inr (by simp [canonicalPublic, h])
  · exact Or.inl (by simp [canonicalPublic, h.not_ge])

theorem producingTypes_update (x : ℝ) :
    producingTypes lo hi ψ c (Function.update θ i x) i = producingTypes lo hi ψ c θ i := by
  unfold producingTypes; rw [othersScore_update]

/-- The minimum in Definition 4.4 exists because `ψ_i` is continuous. -/
theorem producingTypes_isLeast (hψ : IsScore lo hi ψ)
    (h : (producingTypes lo hi ψ c θ i).Nonempty) :
    IsLeast (producingTypes lo hi ψ c θ i) (sInf (producingTypes lo hi ψ c θ i)) := by
  have h1 : IsClosed (producingTypes lo hi ψ c θ i) :=
    ((hψ.continuousOn i).add continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  exact (isCompact_Icc.of_isClosed_subset h1 fun _ hx => hx.1).isLeast_sInf h

/-- **Definition 4.4** (Börgers, p. 87), the payment as printed, with a minimum that exists. -/
theorem definition_4_4_pay (hψ : IsScore lo hi ψ) (hθ : IsTypeProfile lo hi θ) (i : ι) :
    ((canonicalPublic lo hi ψ c).q θ = 1 →
      IsLeast {x | x ∈ Set.Icc (lo i) (hi i) ∧ c ≤ ψ i x + ∑ j ∈ Finset.univ.erase i, ψ j (θ j)}
        ((canonicalPublic lo hi ψ c).t θ i)) ∧
      ((canonicalPublic lo hi ψ c).q θ = 0 → (canonicalPublic lo hi ψ c).t θ i = 0) := by
  rcases le_or_gt c (∑ i, ψ i (θ i)) with h | h
  · rw [(canonicalPublic_of_le (lo := lo) (hi := hi) (i := i) h).1,
      (canonicalPublic_of_le (lo := lo) (hi := hi) (i := i) h).2]
    refine ⟨fun _ => producingTypes_isLeast hψ ⟨θ i, hθ i, ?_⟩, fun h' => absurd h' one_ne_zero⟩
    rwa [othersScore_add]
  · rw [(canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) h).1,
      (canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) h).2]
    exact ⟨fun h' => absurd h' zero_ne_one, fun _ => rfl⟩

/-- What agent `i` gets with the report `z` against `θ`. -/
theorem canonicalPublic_report (hψ : IsScore lo hi ψ) {z : ℝ} (hz : z ∈ Set.Icc (lo i) (hi i)) :
    ((canonicalPublic lo hi ψ c).q (Function.update θ i z) = 1 ∧
        (canonicalPublic lo hi ψ c).t (Function.update θ i z) i =
          sInf (producingTypes lo hi ψ c θ i) ∧ sInf (producingTypes lo hi ψ c θ i) ≤ z) ∨
      ((canonicalPublic lo hi ψ c).q (Function.update θ i z) = 0 ∧
        (canonicalPublic lo hi ψ c).t (Function.update θ i z) i = 0 ∧
        ((producingTypes lo hi ψ c θ i).Nonempty → z < sInf (producingTypes lo hi ψ c θ i))) := by
  rcases le_or_gt c (∑ j, ψ j (Function.update θ i z j)) with h | h
  · have h1 := canonicalPublic_of_le (lo := lo) (hi := hi) (i := i) h
    rw [producingTypes_update] at h1
    rw [sum_score_update] at h
    exact Or.inl ⟨h1.1, h1.2, (producingTypes_isLeast hψ ⟨z, hz, h⟩).2 ⟨hz, h⟩⟩
  · have h1 := canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) h
    rw [sum_score_update] at h
    refine Or.inr ⟨h1.1, h1.2, fun hne => not_le.1 fun hle => ?_⟩
    have h2 := (producingTypes_isLeast hψ hne).1
    have h3 := (hψ.strictMono i).monotoneOn h2.1 hz hle
    linarith [h2.2]

/-- In a canonical mechanism truth telling is optimal whatever the others report, and it never gives
a negative utility. -/
theorem canonicalPublic_isDSIC (hψ : IsScore lo hi ψ) (c : ℝ) :
    IsDSIC lo hi (canonicalPublic lo hi ψ c).toDirect ∧
      IsExPostIR lo hi (canonicalPublic lo hi ψ c).toDirect := by
  have key : ∀ i θ, ∀ x ∈ Set.Icc (lo i) (hi i), ∀ z ∈ Set.Icc (lo i) (hi i),
      x * (canonicalPublic lo hi ψ c).q (Function.update θ i z) -
          (canonicalPublic lo hi ψ c).t (Function.update θ i z) i ≤
        x * (canonicalPublic lo hi ψ c).q (Function.update θ i x) -
          (canonicalPublic lo hi ψ c).t (Function.update θ i x) i ∧
      0 ≤ x * (canonicalPublic lo hi ψ c).q (Function.update θ i x) -
          (canonicalPublic lo hi ψ c).t (Function.update θ i x) i := by
    intro i θ x hx z hz
    rcases canonicalPublic_report (c := c) (θ := θ) hψ hx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases canonicalPublic_report (c := c) (θ := θ) hψ hz with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
      rw [a1, a2, b1, b2]
    · constructor <;> linarith
    · constructor <;> linarith
    · have hne : (producingTypes lo hi ψ c θ i).Nonempty := by
        by_contra hc
        have h1 := canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) (c := c)
          (θ := Function.update θ i z) (ψ := ψ) (by
            rw [sum_score_update]
            exact not_le.1 fun h => hc ⟨z, hz, h⟩)
        rw [h1.1] at b1
        exact zero_ne_one b1
      constructor <;> linarith [a3 hne]
    · constructor <;> linarith
  refine ⟨fun i θ _ x hx z hz => (key i θ x hx z hz).1, fun θ hθ i => ?_⟩
  have := (key i θ _ (hθ i) _ (hθ i)).2
  rwa [Function.update_eq_self] at this

/-- The lowest type of every agent has utility zero in a canonical mechanism. -/
theorem canonicalPublic_lowest (hψ : IsScore lo hi ψ) (c : ℝ) (hθ : IsTypeProfile lo hi θ)
    (i : ι) :
    expostUtility (canonicalPublic lo hi ψ c).toDirect (Function.update θ i (lo i)) i = 0 := by
  have hl : lo i ∈ Set.Icc (lo i) (hi i) := ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩
  change Function.update θ i (lo i) i * (canonicalPublic lo hi ψ c).q _ -
    (canonicalPublic lo hi ψ c).t _ i = 0
  rw [Function.update_self]
  rcases canonicalPublic_report (c := c) (θ := θ) hψ hl with ⟨a1, a2, a3⟩ | ⟨a1, a2, -⟩
  · have h1 : lo i ≤ sInf (producingTypes lo hi ψ c θ i) := by
      by_cases hne : (producingTypes lo hi ψ c θ i).Nonempty
      · exact (producingTypes_isLeast hψ hne).1.1.1
      · exfalso
        have h1 := canonicalPublic_of_lt (lo := lo) (hi := hi) (i := i) (c := c)
          (θ := Function.update θ i (lo i)) (ψ := ψ) (by
            rw [sum_score_update]
            exact not_le.1 fun h => hne ⟨lo i, hl, h⟩)
        rw [h1.1] at a1
        exact zero_ne_one a1
    rw [a1, a2, le_antisymm a3 h1]; ring
  · rw [a1, a2]; ring

omit [Fintype ι] in
theorem AgreesOn.dominant {M' : PublicMechanism ι} (h : AgreesOn lo hi M M')
    (h1 : IsDSIC lo hi M'.toDirect) (h2 : IsExPostIR lo hi M'.toDirect) :
    IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect :=
  dominant_congr (K := M.toDirect) (K' := M'.toDirect)
    (fun θ hθ i => ⟨(h θ hθ).1, (h θ hθ).2 i⟩) h1 h2

/-- **Proposition 4.7** (Börgers, pp. 87-88). Every canonical mechanism is dominant strategy
incentive-compatible and ex post individually rational. Moreover, for every agent `i` the lowest
type has utility zero, whatever the types of the others. -/
theorem proposition_4_7 (hM : IsCanonicalPublic lo hi c M) :
    IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧ ∀ i θ, IsTypeProfile lo hi θ →
      expostUtility M.toDirect (Function.update θ i (lo i)) i = 0 := by
  obtain ⟨ψ, hψ, h⟩ := hM
  have h1 := canonicalPublic_isDSIC hψ c
  have h2 := h.dominant h1.1 h1.2
  refine ⟨h2.1, h2.2, fun i θ hθ => ?_⟩
  have h3 := h _ (isTypeProfile_update hθ (i := i) ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩)
  rw [← canonicalPublic_lowest hψ c hθ i]
  simp only [expostUtility, PublicMechanism.toDirect, h3.1, h3.2]

/-- Börgers, p. 87: in general canonical mechanisms do not balance the budget. With two agents,
types in `[0, 1]`, `ψ_i(x) = x` and `c = 1`, the good is produced at the types `(1, 1)` and nobody
pays anything. -/
theorem claim_4_3_canonical_deficit :
    IsScore (fun _ : Fin 2 => 0) (fun _ => 1) (fun _ x => x) ∧
      (canonicalPublic (fun _ : Fin 2 => 0) (fun _ => 1) (fun _ x => x) 1).q (fun _ => 1) = 1 ∧
      ∀ i, (canonicalPublic (fun _ : Fin 2 => 0) (fun _ => 1) (fun _ x => x) 1).t
        (fun _ => 1) i = 0 := by
  refine ⟨⟨fun _ _ _ _ _ h => h, fun _ => continuousOn_id⟩, ?_, fun i => ?_⟩
  · exact (canonicalPublic_of_le (i := 0) (by simp)).1
  · rw [(canonicalPublic_of_le (by simp)).2]
    refine IsLeast.csInf_eq ⟨⟨⟨le_rfl, zero_le_one⟩, ?_⟩, fun x hx => hx.1.1⟩
    simp [othersScore]

/-! ### Problem (b): random decisions -/

omit [Fintype ι] in
/-- **Problem 4 (b)** (Börgers, p. 94), first part. A public good mechanism with random decisions is
dominant strategy incentive-compatible iff for every agent `i` and all types of the others (i) the
probability `q` is increasing in `θ_i` and (ii) the payments satisfy
`t_i(x) = t_i(lo) + (x q(x) - lo q(lo)) - ∫_{lo}^{x} q(s) ds`. -/
theorem problem_4_b : IsDSIC lo hi M.toDirect ↔ ∀ i θ, IsTypeProfile lo hi θ →
    MonotoneOn (fun x => M.q (Function.update θ i x)) (Set.Icc (lo i) (hi i)) ∧
      ∀ x ∈ Set.Icc (lo i) (hi i), M.t (Function.update θ i x) i =
        M.t (Function.update θ i (lo i)) i +
          (x * M.q (Function.update θ i x) - lo i * M.q (Function.update θ i (lo i))) -
          ∫ s in lo i..x, M.q (Function.update θ i s) := proposition_4_2

omit [Fintype ι] [DecidableEq ι] in
/-- The integral of an increasing function with values in `{0, 1}` that jumps at `p`. -/
theorem integral_step {q : ℝ → ℝ} {a x p : ℝ} (hap : a ≤ p) (hax : a ≤ x)
    (h0 : ∀ s ∈ Set.Icc a x, s < p → q s = 0) (h1 : ∀ s ∈ Set.Icc a x, p < s → q s = 1) :
    ∫ s in a..x, q s = max (x - p) 0 := by
  have h : ∀ᵐ s, s ∈ Set.uIoc a x → q s = Set.indicator (Set.Ioi p) (fun _ => (1 : ℝ)) s := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton p)] with s hs hsm
    rw [Set.uIoc_of_le hax] at hsm
    have hs' : s ∈ Set.Icc a x := ⟨hsm.1.le, hsm.2⟩
    rcases lt_or_gt_of_ne (show s ≠ p from hs) with h | h
    · rw [h0 s hs' h, Set.indicator_of_notMem (by simpa using h.le)]
    · rw [h1 s hs' h, Set.indicator_of_mem (by simpa using h)]
  rw [intervalIntegral.integral_congr_ae h, intervalIntegral.integral_of_le hax,
    setIntegral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    Set.Ioc_inter_Ioi, max_eq_right hap, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal']

omit [Fintype ι] in
/-- **Problem 4 (b)** (Börgers, p. 94), second part: Proposition 4.5 is a special case. If `q` has
the values `0` and `1` only, conditions (i) and (ii) of `problem_4_b` for agent `i` and given types
of the others imply the threshold form of Proposition 4.5. The proof computes the integral in
(ii). The converse is `proposition_4_5` with `problem_4_b`. -/
theorem problem_4_b_special (hM : IsZeroOne lo hi M) (h : ∀ i θ, IsTypeProfile lo hi θ →
    MonotoneOn (fun x => M.q (Function.update θ i x)) (Set.Icc (lo i) (hi i)) ∧
      ∀ x ∈ Set.Icc (lo i) (hi i), M.t (Function.update θ i x) i =
        M.t (Function.update θ i (lo i)) i +
          (x * M.q (Function.update θ i x) - lo i * M.q (Function.update θ i (lo i))) -
          ∫ s in lo i..x, M.q (Function.update θ i s)) :
    ∀ i θ, IsTypeProfile lo hi θ → ∃ p ∈ Set.Icc (lo i) (hi i), ∃ τ₀ τ₁,
      IsThresholdForm (agentView M.toDirect i θ) (Set.Icc (lo i) (hi i)) p τ₀ τ₁ := by
  intro i θ hθ
  obtain ⟨hm, ht⟩ := h i θ hθ
  have hle : lo i ≤ hi i := (hθ i).1.trans (hθ i).2
  have h01 : ∀ x ∈ Set.Icc (lo i) (hi i), M.q (Function.update θ i x) = 0 ∨
      M.q (Function.update θ i x) = 1 := fun x hx => hM _ (isTypeProfile_update hθ hx)
  set A : Set ℝ := insert (hi i) {x | x ∈ Set.Icc (lo i) (hi i) ∧ M.q (Function.update θ i x) = 1}
  have hA : ∀ x ∈ A, x ∈ Set.Icc (lo i) (hi i) := by
    rintro x (rfl | hx)
    · exact ⟨hle, le_rfl⟩
    · exact hx.1
  have hbd : BddBelow A := ⟨lo i, fun x hx => (hA x hx).1⟩
  have hpA : sInf A ∈ Set.Icc (lo i) (hi i) :=
    ⟨le_csInf (Set.insert_nonempty _ _) fun x hx => (hA x hx).1, csInf_le hbd (Set.mem_insert _ _)⟩
  set p := sInf A
  have h0 : ∀ x ∈ Set.Icc (lo i) (hi i), x < p → M.q (Function.update θ i x) = 0 :=
    fun x hx hlt => (h01 x hx).resolve_right fun h1 =>
      hlt.not_ge (csInf_le hbd (Set.mem_insert_of_mem _ ⟨hx, h1⟩))
  have h1 : ∀ x ∈ Set.Icc (lo i) (hi i), p < x → M.q (Function.update θ i x) = 1 := by
    intro x hx hlt
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) hlt
    rcases hy with rfl | hy
    · exact absurd hyx hx.2.not_gt
    · refine (h01 x hx).resolve_left fun h2 => ?_
      have : M.q (Function.update θ i y) ≤ M.q (Function.update θ i x) := hm hy.1 hx hyx.le
      rw [hy.2, h2] at this
      exact absurd this (by norm_num)
  set τ₀ := M.t (Function.update θ i (lo i)) i - lo i * M.q (Function.update θ i (lo i))
  have hpay : ∀ x ∈ Set.Icc (lo i) (hi i), M.t (Function.update θ i x) i =
      τ₀ + x * M.q (Function.update θ i x) - max (x - p) 0 := fun x hx => by
    rw [ht x hx, integral_step (p := p) hpA.1 hx.1
      (fun s hs hsp => h0 s ⟨hs.1, hs.2.trans hx.2⟩ hsp)
      fun s hs hsp => h1 s ⟨hs.1, hs.2.trans hx.2⟩ hsp]
    ring
  refine ⟨p, hpA, τ₀, τ₀ + p, fun x hx hlt => ⟨h0 x hx hlt, ?_⟩, fun x hx hlt =>
    ⟨h1 x hx hlt, ?_⟩, fun x hx he => ?_, by ring⟩
  · change M.t (Function.update θ i x) i = τ₀
    rw [hpay x hx, h0 x hx hlt, max_eq_right (by linarith)]; ring
  · change M.t (Function.update θ i x) i = τ₀ + p
    rw [hpay x hx, h1 x hx hlt, max_eq_left (by linarith)]; ring
  · rcases h01 x hx with h2 | h2
    · refine Or.inl ⟨h2, ?_⟩
      change M.t (Function.update θ i x) i = τ₀
      rw [hpay x hx, h2, he, sub_self, max_self]; ring
    · refine Or.inr ⟨h2, ?_⟩
      change M.t (Function.update θ i x) i = τ₀ + p
      rw [hpay x hx, h2, he, sub_self, max_self]; ring

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exact budget balance for a public good

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.3.5 (pp. 88-90).

* `fixedShares τ`: the good is produced iff every agent `i` has a value of at least `τ_i`, and then
  agent `i` pays `τ_i`. `fixedShares_facts`: for every number of agents these mechanisms are
  dominant strategy incentive-compatible, ex post individually rational, and exactly budget balanced
  if `∑ τ_i` is the cost.
* `proposition_4_8`: with two agents, and a closed set of type vectors at which the good is
  produced, there are no others. The proof shows first that the payments are the same at all type
  vectors at which the good is produced (`claim_4_3_constant_payments`).
* `claim_4_3_closed_needed`: without closedness the proposition is false.
* `claim_4_3_cutoff_payment`: when the payment of an agent is his cutoff. The proof on p. 89 uses
  this under the condition `θ̂_i > 0`; the correct condition is that the cutoff is above the lowest
  type (`claim_4_3_cutoff_payment_printed_false`). The proposition itself is true as printed.
* `claim_4_3_pledges`: the indirect implementation in which every agent is asked for a pledge.
* `claim_4_3_steg`: Steg's example (p. 90) of a mechanism for three agents that is not of the form
  of Proposition 4.8 (called Proposition 4.5 on p. 90). It needs `b < 2 hi`; if `b ≥ 2 hi` the
  mechanism has this form (`claim_4_3_steg_degenerate`).
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism PublicMechanism)

variable {ι : Type*}

/-! ### Fixed cost shares -/

open Classical in
/-- The mechanism of Proposition 4.8 (Börgers, p. 88), for any number of agents: the good is
produced iff `θ_i ≥ τ_i` for all agents, and then every agent pays his share `τ_i`. -/
noncomputable def fixedShares (τ : ι → ℝ) : PublicMechanism ι where
  q θ := if ∀ i, τ i ≤ θ i then 1 else 0
  t θ i := if ∀ i, τ i ≤ θ i then τ i else 0

theorem fixedShares_of_le {τ θ : ι → ℝ} (h : ∀ i, τ i ≤ θ i) :
    (fixedShares τ).q θ = 1 ∧ ∀ i, (fixedShares τ).t θ i = τ i := by
  simp [fixedShares, h]

theorem fixedShares_of_not {τ θ : ι → ℝ} (h : ¬∀ i, τ i ≤ θ i) :
    (fixedShares τ).q θ = 0 ∧ ∀ i, (fixedShares τ).t θ i = 0 := by
  simp only [fixedShares, h, ↓reduceIte, implies_true, and_self]

/-- The displayed formulas of Proposition 4.8. -/
theorem agreesOn_fixedShares_iff {lo hi : ι → ℝ} {M : PublicMechanism ι} {τ : ι → ℝ} :
    AgreesOn lo hi M (fixedShares τ) ↔ ∀ θ, IsTypeProfile lo hi θ →
      ((∀ i, τ i ≤ θ i) → M.q θ = 1 ∧ ∀ i, M.t θ i = τ i) ∧
        (¬(∀ i, τ i ≤ θ i) → M.q θ = 0 ∧ ∀ i, M.t θ i = 0) := by
  refine forall₂_congr fun θ _ => ?_
  by_cases h : ∀ i, τ i ≤ θ i
  · rw [(fixedShares_of_le h).1]
    simp only [(fixedShares_of_le h).2]
    exact ⟨fun h' => ⟨fun _ => h', fun h'' => absurd h h''⟩, fun h' => h'.1 h⟩
  · rw [(fixedShares_of_not h).1]
    simp only [(fixedShares_of_not h).2]
    exact ⟨fun h' => ⟨fun h'' => absurd h'' h, fun _ => h'⟩, fun h' => h'.2 h⟩

theorem fixedShares_zeroOne (lo hi τ : ι → ℝ) : IsZeroOne lo hi (fixedShares τ) := fun θ _ => by
  by_cases h : ∀ i, τ i ≤ θ i
  · exact Or.inr (fixedShares_of_le h).1
  · exact Or.inl (fixedShares_of_not h).1

/-- The utility of agent `i` with value `x` who reports `z`, in a mechanism with fixed shares. -/
theorem fixedShares_dominant [DecidableEq ι] (τ θ : ι → ℝ) (i : ι) (x z : ℝ) :
    x * (fixedShares τ).q (Function.update θ i z) - (fixedShares τ).t (Function.update θ i z) i ≤
      x * (fixedShares τ).q (Function.update θ i x) -
        (fixedShares τ).t (Function.update θ i x) i ∧
    0 ≤ x * (fixedShares τ).q (Function.update θ i x) -
        (fixedShares τ).t (Function.update θ i x) i := by
  have key : ∀ w, (∀ j, τ j ≤ Function.update θ i w j) ↔
      τ i ≤ w ∧ ∀ j, j ≠ i → τ j ≤ θ j := fun w => by
    constructor
    · intro h
      exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [hj] using h2 j hj
  by_cases hx : ∀ j, τ j ≤ Function.update θ i x j <;>
    by_cases hz : ∀ j, τ j ≤ Function.update θ i z j
  · rw [(fixedShares_of_le hx).1, (fixedShares_of_le hx).2, (fixedShares_of_le hz).1,
      (fixedShares_of_le hz).2]
    exact ⟨le_rfl, by linarith [((key x).1 hx).1]⟩
  · rw [(fixedShares_of_le hx).1, (fixedShares_of_le hx).2, (fixedShares_of_not hz).1,
      (fixedShares_of_not hz).2]
    constructor <;> linarith [((key x).1 hx).1]
  · rw [(fixedShares_of_not hx).1, (fixedShares_of_not hx).2, (fixedShares_of_le hz).1,
      (fixedShares_of_le hz).2]
    have : x < τ i := not_le.1 fun h => hx ((key x).2 ⟨h, ((key z).1 hz).2⟩)
    constructor <;> linarith
  · rw [(fixedShares_of_not hx).1, (fixedShares_of_not hx).2, (fixedShares_of_not hz).1,
      (fixedShares_of_not hz).2]
    simp

/-- For every number of agents, a mechanism with fixed cost shares is dominant strategy
incentive-compatible, ex post individually rational, and exactly budget balanced if the shares add
up to the cost. The good is produced on a closed set of type vectors. -/
theorem fixedShares_facts [Fintype ι] [DecidableEq ι] (lo hi : ι → ℝ) {τ : ι → ℝ} {c : ℝ}
    (hτ : ∑ i, τ i = c) :
    IsDSIC lo hi (fixedShares τ).toDirect ∧ IsExPostIR lo hi (fixedShares τ).toDirect ∧
      IsExactlyBalanced lo hi (fixedShares τ).toDirect (fun θ => c * (fixedShares τ).q θ) ∧
      IsClosed {θ | IsTypeProfile lo hi θ ∧ (fixedShares τ).q θ = 1} := by
  refine ⟨fun i θ _ x _ z _ => (fixedShares_dominant τ θ i x z).1, fun θ _ i => ?_,
    fun θ _ => ?_, ?_⟩
  · have := (fixedShares_dominant τ θ i (θ i) (θ i)).2
    rwa [Function.update_eq_self] at this
  · change ∑ i, (fixedShares τ).t θ i = c * (fixedShares τ).q θ
    by_cases h : ∀ i, τ i ≤ θ i
    · simp only [(fixedShares_of_le h).1, (fixedShares_of_le h).2, hτ, mul_one]
    · simp only [(fixedShares_of_not h).1, (fixedShares_of_not h).2, Finset.sum_const_zero,
        mul_zero]
  · have e : {θ : ι → ℝ | IsTypeProfile lo hi θ ∧ (fixedShares τ).q θ = 1} =
        (Set.univ.pi fun i => Set.Icc (lo i) (hi i)) ∩ Set.univ.pi fun i => Set.Ici (τ i) := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ici]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (fixedShares_of_le h).1⟩
      by_contra hc
      rw [(fixedShares_of_not hc).1] at h
      exact zero_ne_one h
    rw [e]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).inter (isClosed_set_pi fun _ _ => isClosed_Ici)

/-! ### Two agents -/

variable {lo hi : Fin 2 → ℝ} {M : PublicMechanism (Fin 2)} {c : ℝ}

/-- If the good is produced at `θ`, it is produced when the value of agent `i` is raised to its
maximum, and agent `i` pays the same. -/
theorem raise_type {ι : Type*} [DecidableEq ι] {lo hi : ι → ℝ} {M : PublicMechanism ι}
    (hM : IsZeroOne lo hi M) (h : IsDSIC lo hi M.toDirect) {θ : ι → ℝ}
    (hθ : IsTypeProfile lo hi θ) (h1 : M.q θ = 1) (i : ι) :
    IsTypeProfile lo hi (Function.update θ i (hi i)) ∧ M.q (Function.update θ i (hi i)) = 1 ∧
      M.t (Function.update θ i (hi i)) i = M.t θ i := by
  have hh : hi i ∈ Set.Icc (lo i) (hi i) := ⟨(hθ i).1.trans (hθ i).2, le_rfl⟩
  have h2 := (proposition_4_2.1 h i θ hθ).1 (hθ i) hh (hθ i).2
  have h3 := isTypeProfile_update hθ hh
  have h4 : M.q (Function.update θ i (θ i)) ≤ M.q (Function.update θ i (hi i)) := h2
  rw [Function.update_eq_self, h1] at h4
  have h5 : M.q (Function.update θ i (hi i)) = 1 := (hM _ h3).resolve_left fun h6 => by
    rw [h6] at h4; exact absurd h4 (by norm_num)
  refine ⟨h3, h5, ?_⟩
  have h6 := h.payment_eq hθ hh (hθ i) (by
    change M.q _ = M.q _
    rw [Function.update_eq_self, h1, h5])
  rwa [Function.update_eq_self] at h6

/-- Ex post budget balance and individual rationality: nobody pays if the good is not produced. -/
theorem no_payment {ι : Type*} [Fintype ι] {lo hi : ι → ℝ} {M : PublicMechanism ι} {c : ℝ}
    (hI : IsExPostIR lo hi M.toDirect)
    (hB : IsExactlyBalanced lo hi M.toDirect fun θ => c * M.q θ) {θ : ι → ℝ}
    (hθ : IsTypeProfile lo hi θ) (h0 : M.q θ = 0) (i : ι) : M.t θ i = 0 := by
  have h1 : ∀ i ∈ Finset.univ, M.t θ i ≤ 0 := fun i _ => by
    have h2 : 0 ≤ θ i * M.q θ - M.t θ i := hI θ hθ i
    rw [h0] at h2; linarith
  have h2 : ∑ i, M.t θ i = 0 := by
    have : ∑ i, M.t θ i = c * M.q θ := hB θ hθ
    rw [this, h0, mul_zero]
  exact (Finset.sum_eq_zero_iff_of_nonpos h1).1 h2 i (Finset.mem_univ i)

/-- With two agents, dominant strategy incentive compatibility and exact budget balance make the
payments independent of the types, as long as the good is produced: they are the payments of the
highest types. -/
theorem claim_4_3_constant_payments (hM : IsZeroOne lo hi M) (h : IsDSIC lo hi M.toDirect)
    (hB : IsExactlyBalanced lo hi M.toDirect fun θ => c * M.q θ) {θ : Fin 2 → ℝ}
    (hθ : IsTypeProfile lo hi θ) (h1 : M.q θ = 1) :
    M.q hi = 1 ∧ ∀ i, M.t θ i = M.t hi i := by
  have hs : ∀ η, IsTypeProfile lo hi η → M.q η = 1 → M.t η 0 + M.t η 1 = c := fun η hη hq => by
    have h2 : ∑ i, M.t η i = c * M.q η := hB η hη
    rwa [Fin.sum_univ_two, hq, mul_one] at h2
  obtain ⟨a1, a2, a3⟩ := raise_type hM h hθ h1 0
  obtain ⟨b1, b2, b3⟩ := raise_type hM h hθ h1 1
  obtain ⟨-, c2, c3⟩ := raise_type hM h a1 a2 1
  obtain ⟨-, -, d3⟩ := raise_type hM h b1 b2 0
  have e1 : Function.update (Function.update θ 0 (hi 0)) 1 (hi 1) = hi := by
    funext j; fin_cases j <;> simp
  have e2 : Function.update (Function.update θ 1 (hi 1)) 0 (hi 0) = hi := by
    funext j; fin_cases j <;> simp
  rw [e1] at c2 c3
  rw [e2] at d3
  have s1 := hs _ hθ h1
  have s2 := hs _ a1 a2
  have s3 := hs _ b1 b2
  refine ⟨c2, fun i => ?_⟩
  fin_cases i
  · change M.t θ 0 = M.t hi 0; linarith
  · change M.t θ 1 = M.t hi 1; linarith

/-- **Proposition 4.8** (Börgers, pp. 88-90). Suppose that there are two agents and that the set of
type vectors at which the public good is produced is closed. A deterministic direct mechanism is
dominant strategy incentive-compatible, ex post individually rational and exactly budget balanced
iff there are `τ_1 + τ_2 = c` such that the good is produced, and the agents pay `τ_1` and `τ_2`, if
`θ_1 ≥ τ_1` and `θ_2 ≥ τ_2`, and otherwise the good is not produced and nobody pays. -/
theorem proposition_4_8 (hle : ∀ i, lo i ≤ hi i) (hM : IsZeroOne lo hi M)
    (hcl : IsClosed {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1}) :
    (IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧
        IsExactlyBalanced lo hi M.toDirect fun θ => c * M.q θ) ↔
      ∃ τ : Fin 2 → ℝ, τ 0 + τ 1 = c ∧ ∀ θ, IsTypeProfile lo hi θ →
        ((∀ i, τ i ≤ θ i) → M.q θ = 1 ∧ ∀ i, M.t θ i = τ i) ∧
          (¬(∀ i, τ i ≤ θ i) → M.q θ = 0 ∧ ∀ i, M.t θ i = 0) := by
  refine Iff.trans ?_ (exists_congr fun τ => and_congr_right fun _ => agreesOn_fixedShares_iff)
  constructor
  · rintro ⟨h, hI, hB⟩
    by_cases hne : ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1
    · obtain ⟨θ₀, hθ₀, hq₀⟩ := hne
      have hhi : IsTypeProfile lo hi hi := fun i => ⟨hle i, le_rfl⟩
      have h1 := (claim_4_3_constant_payments hM h hB hθ₀ hq₀).1
      have hc := fun θ hθ hq => (claim_4_3_constant_payments (θ := θ) hM h hB hθ hq).2
      -- the good is produced if every value is above the payment or maximal
      have key : ∀ θ, IsTypeProfile lo hi θ → (∀ i, M.t hi i < θ i ∨ θ i = hi i) →
          M.q θ = 1 := by
        intro θ hθ hθ'
        by_contra hq
        have hq0 := (hM θ hθ).resolve_right hq
        have ha := isTypeProfile_update hθ (i := 0) ⟨hle 0, le_rfl⟩
        have step : ∀ η, IsTypeProfile lo hi η → M.q η = 0 → ∀ i,
            M.q (Function.update η i (hi i)) = 1 → η i ≤ M.t hi i := by
          intro η hη hη0 i hη1
          have h2 := h.report_le hη i ⟨hle i, le_rfl⟩
          have h3 := hc _ (isTypeProfile_update hη ⟨hle i, le_rfl⟩) hη1 i
          change η i * M.q _ - M.t _ i ≤ η i * M.q η - M.t η i at h2
          rw [hη1, hη0, no_payment hI hB hη hη0, h3] at h2
          linarith
        rcases hM _ ha with h2 | h2
        · have e : Function.update (Function.update θ 0 (hi 0)) 1 (hi 1) = hi := by
            funext j; fin_cases j <;> simp
          have h3 := step _ ha h2 1 (by rw [e]; exact h1)
          rw [Function.update_of_ne one_ne_zero] at h3
          have h4 := (hθ' 1).resolve_left h3.not_gt
          have e' : Function.update θ 0 (hi 0) = hi := by
            funext j; fin_cases j
            · simp
            · simpa using h4
          rw [e', h1] at h2
          exact one_ne_zero h2
        · have h3 := step θ hθ hq0 0 h2
          have h4 := (hθ' 0).resolve_left h3.not_gt
          rw [← h4, Function.update_eq_self] at h2
          exact hq h2
      refine ⟨M.t hi, ?_, agreesOn_fixedShares_iff.2 fun θ hθ => ?_⟩
      · have h2 : ∑ i, M.t hi i = c * M.q hi := hB hi hhi
        rwa [Fin.sum_univ_two, h1, mul_one] at h2
      · have hprod : (∀ i, M.t hi i ≤ θ i) → M.q θ = 1 := by
          intro hle'
          set s : ℕ → Fin 2 → ℝ := fun n i => θ i + 1 / ((n : ℝ) + 1) * (hi i - θ i)
          have hs : Tendsto s atTop (𝓝 θ) := by
            refine tendsto_pi_nhds.2 fun i => ?_
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (hi i - θ i)
            simpa [s] using this.const_add (θ i)
          have hmem : ∀ n, s n ∈ {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1} := by
            intro n
            have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            have hp1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            have h2 : ∀ i, 0 ≤ 1 / ((n : ℝ) + 1) * (hi i - θ i) := fun i =>
              mul_nonneg hp.le (sub_nonneg.2 (hθ i).2)
            have h3 : ∀ i, 1 / ((n : ℝ) + 1) * (hi i - θ i) ≤ hi i - θ i := fun i =>
              mul_le_of_le_one_left (sub_nonneg.2 (hθ i).2) hp1
            have h4 : IsTypeProfile lo hi (s n) := fun i =>
              ⟨(hθ i).1.trans (le_add_of_nonneg_right (h2 i)), by
                change θ i + _ ≤ _; linarith [h3 i]⟩
            refine ⟨h4, key _ h4 fun i => ?_⟩
            rcases (hθ i).2.eq_or_lt with h5 | h5
            · right; change θ i + _ = _; rw [h5]; ring
            · left
              have := mul_pos hp (sub_pos.2 h5)
              change _ < θ i + _
              linarith [hle' i]
          exact (hcl.mem_of_tendsto hs (Eventually.of_forall hmem)).2
        refine ⟨fun h2 => ⟨hprod h2, hc θ hθ (hprod h2)⟩, fun h2 => ?_⟩
        have h3 : M.q θ = 0 := (hM θ hθ).resolve_right fun h3 => h2 fun i => by
          have h4 : 0 ≤ θ i * M.q θ - M.t θ i := hI θ hθ i
          rw [h3, hc θ hθ h3 i] at h4
          linarith
        exact ⟨h3, no_payment hI hB hθ h3⟩
    · push Not at hne
      refine ⟨![hi 0 + 1, c - (hi 0 + 1)], by simp, agreesOn_fixedShares_iff.2 fun θ hθ => ?_⟩
      have h0 := (hM θ hθ).resolve_right (hne θ hθ)
      refine ⟨fun h2 => ?_, fun _ => ⟨h0, no_payment hI hB hθ h0⟩⟩
      have h3 := h2 0
      simp only [Matrix.cons_val_zero] at h3
      linarith [(hθ 0).2]
  · rintro ⟨τ, hτ, hag⟩
    obtain ⟨h1, h2, h3, -⟩ := fixedShares_facts lo hi (τ := τ) (c := c) (by
      rw [Fin.sum_univ_two, hτ])
    obtain ⟨h4, h5⟩ := hag.dominant h1 h2
    refine ⟨h4, h5, fun θ hθ => ?_⟩
    have h6 : ∑ i, (fixedShares τ).t θ i = c * (fixedShares τ).q θ := h3 θ hθ
    change ∑ i, M.t θ i = c * M.q θ
    rw [(hag θ hθ).1, ← h6]
    exact Finset.sum_congr rfl fun i _ => (hag θ hθ).2 i

/-- The mechanism that produces the good iff both values are above `1/2` and then charges `1/2`. -/
noncomputable def openShares : PublicMechanism (Fin 2) where
  q θ := if 1 / 2 < θ 0 ∧ 1 / 2 < θ 1 then 1 else 0
  t θ _ := if 1 / 2 < θ 0 ∧ 1 / 2 < θ 1 then 1 / 2 else 0

/-- The assumption of Proposition 4.8 that the good is produced on a closed set cannot be dropped:
for types in `[0, 1]` and the cost `1` the mechanism `openShares` has the three properties, but it
is not of the form of the proposition. -/
theorem claim_4_3_closed_needed :
    IsZeroOne (fun _ => 0) (fun _ => 1) openShares ∧
      IsDSIC (fun _ => 0) (fun _ => 1) openShares.toDirect ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) openShares.toDirect ∧
      IsExactlyBalanced (fun _ => 0) (fun _ => 1) openShares.toDirect
        (fun θ => 1 * openShares.q θ) ∧
      ¬∃ τ, AgreesOn (fun _ => 0) (fun _ => 1) openShares (fixedShares τ) := by
  refine ⟨fun θ _ => ?_, fun i θ _ x _ z _ => ?_, fun θ _ i => ?_, fun θ _ => ?_, ?_⟩
  · simp only [openShares]; split_ifs <;> simp
  · fin_cases i <;> simp only [openShares, PublicMechanism.toDirect, Fin.zero_eta, Fin.mk_one,
      Function.update_self, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
      Function.update_of_ne] <;> split_ifs with h1 h2 h2 <;> first
        | linarith
        | linarith [h1.1, h1.2]
        | (rcases not_and_or.1 h2 with h3 | h3
           · linarith [h1.1, h1.2]
           · linarith [h1.1, h1.2])
  · change 0 ≤ θ i * openShares.q θ - openShares.t θ i
    simp only [openShares]
    split_ifs with h
    · fin_cases i
      · change 0 ≤ θ 0 * 1 - 1 / 2; linarith [h.1]
      · change 0 ≤ θ 1 * 1 - 1 / 2; linarith [h.2]
    · simp
  · change ∑ i, openShares.t θ i = 1 * openShares.q θ
    rw [Fin.sum_univ_two]
    simp only [openShares]
    split_ifs <;> norm_num
  · rintro ⟨τ, h⟩
    rw [agreesOn_fixedShares_iff] at h
    have p1 : IsTypeProfile (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1) fun _ => 1 := fun _ =>
      ⟨zero_le_one, le_rfl⟩
    have p2 : IsTypeProfile (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1) fun _ => 1 / 2 := fun _ =>
      ⟨by norm_num, by norm_num⟩
    have q1 : openShares.q (fun _ => 1) = 1 := by simp [openShares]; norm_num
    have q2 : openShares.q (fun _ => 1 / 2) = 0 := by simp [openShares]
    have h1 : ∀ i, τ i ≤ 1 := by
      by_contra hc
      rw [((h _ p1).2 hc).1] at q1
      exact zero_ne_one q1
    have h2 : ∀ i, τ i = 1 / 2 := fun i => by
      rw [← ((h _ p1).1 h1).2 i]
      simp [openShares]; norm_num
    have h3 := ((h _ p2).1 fun i => (h2 i).le).1
    rw [q2] at h3
    exact zero_ne_one h3

/-! ### Payments and cutoffs -/

/-- The step "the payment of each agent `i` must be `θ̂_i` whenever the public good is produced"
of the proof of Proposition 4.8 (Börgers, p. 89), corrected and for any number of agents. In a
dominant strategy incentive-compatible deterministic mechanism let `p` be the lowest type of agent
`i` with which the good is produced, given the types of the others, and suppose that `p` is above
the lowest type `lo i`. If agent `i` pays nothing when the good is not produced, he pays `p` when it
is produced. -/
theorem claim_4_3_cutoff_payment [DecidableEq ι] {lo hi : ι → ℝ} {M : PublicMechanism ι}
    (hM : IsZeroOne lo hi M) (h : IsDSIC lo hi M.toDirect) {θ : ι → ℝ}
    (hθ : IsTypeProfile lo hi θ) {i : ι} {p : ℝ}
    (hp : IsLeast {x | x ∈ Set.Icc (lo i) (hi i) ∧ M.q (Function.update θ i x) = 1} p)
    (hlo : lo i < p) (h0 : M.t (Function.update θ i (lo i)) i = 0) (h1 : M.q θ = 1) :
    M.t θ i = p := by
  have hq0 : ∀ y ∈ Set.Icc (lo i) (hi i), y < p → M.q (Function.update θ i y) = 0 :=
    fun y hy hlt => (hM _ (isTypeProfile_update hθ hy)).resolve_right fun h2 =>
      hlt.not_ge (hp.2 ⟨hy, h2⟩)
  have hl : lo i ∈ Set.Icc (lo i) (hi i) := ⟨le_rfl, (hθ i).1.trans (hθ i).2⟩
  have ht : M.t θ i = M.t (Function.update θ i p) i := by
    have := h.payment_eq hθ (hθ i) hp.1.1 (by
      change M.q _ = M.q _
      rw [Function.update_eq_self, h1, hp.1.2])
    rwa [Function.update_eq_self] at this
  rw [ht]
  refine le_antisymm ?_ (le_of_forall_lt fun y hy => ?_)
  · have h2 := h i θ hθ p hp.1.1 _ hl
    change p * M.q _ - M.t _ i ≤ p * M.q _ - M.t _ i at h2
    rw [hq0 _ hl hlo, h0, hp.1.2] at h2
    linarith
  · obtain ⟨y', h3, h4⟩ := exists_between (max_lt hy hlo)
    have hy' : y' ∈ Set.Icc (lo i) (hi i) :=
      ⟨(le_max_right _ _).trans h3.le, h4.le.trans hp.1.1.2⟩
    have h5 := h i θ hθ y' hy' p hp.1.1
    have h6 : M.t (Function.update θ i y') i = 0 := by
      rw [← h0]
      exact h.payment_eq hθ hy' hl (by
        change M.q _ = M.q _
        rw [hq0 _ hy' h4, hq0 _ hl hlo])
    change y' * M.q _ - M.t _ i ≤ y' * M.q _ - M.t _ i at h5
    rw [hq0 _ hy' h4, h6, hp.1.2] at h5
    linarith [(le_max_left _ _).trans_lt h3]

/-- **The case distinction in the proof of Proposition 4.8 (p. 89) is wrong if the lowest type is
positive.** The proof claims that agent `i` pays his lowest type `θ̂_i` with which the good is
produced whenever `θ̂_i > 0`. For types in `[1, 2]`, the cost `1` and equal shares `1/2` the good is
always produced, `θ̂_i = 1 > 0`, but the agents pay `1/2`. -/
theorem claim_4_3_cutoff_payment_printed_false :
    IsDSIC (fun _ : Fin 2 => 1) (fun _ => 2) (fixedShares fun _ => 1 / 2).toDirect ∧
      IsExPostIR (fun _ : Fin 2 => 1) (fun _ => 2) (fixedShares fun _ => 1 / 2).toDirect ∧
      IsExactlyBalanced (fun _ : Fin 2 => 1) (fun _ => 2) (fixedShares fun _ => 1 / 2).toDirect
        (fun θ => 1 * (fixedShares fun _ => 1 / 2).q θ) ∧
      (∀ i : Fin 2, IsLeast {x | ∃ θ, IsTypeProfile (fun _ : Fin 2 => 1) (fun _ => 2) θ ∧
        θ i = x ∧ (fixedShares fun _ => 1 / 2).q θ = 1} (1 : ℝ)) ∧
      ∀ θ, IsTypeProfile (fun _ : Fin 2 => 1) (fun _ => 2) θ → ∀ i,
        (fixedShares fun _ => 1 / 2).t θ i = 1 / 2 := by
  have h1 : ∀ θ, IsTypeProfile (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2) θ →
      ∀ i, (1 / 2 : ℝ) ≤ θ i := fun θ hθ i => by
    have : (1 : ℝ) ≤ θ i := (hθ i).1
    linarith
  obtain ⟨a, b, c, -⟩ := fixedShares_facts (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2)
    (τ := fun _ => 1 / 2) (c := 1) (by simp)
  have p1 : IsTypeProfile (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 2) fun _ => 1 := fun _ =>
    ⟨le_rfl, by norm_num⟩
  refine ⟨a, b, c, fun i => ⟨⟨fun _ => 1, p1, rfl, (fixedShares_of_le (h1 _ p1)).1⟩, ?_⟩,
    fun θ hθ i => (fixedShares_of_le (h1 θ hθ)).2 i⟩
  rintro x ⟨θ, hθ, rfl, -⟩
  exact (hθ i).1

/-! ### The indirect implementation -/

open Classical in
/-- The indirect mechanism of p. 88: every agent is asked whether he is willing to contribute his
share `τ_i`. If all agree, the good is produced and everybody pays his share; otherwise nothing
happens. -/
noncomputable def pledgeGame (τ : ι → ℝ) : Krishna.MechanismDesign.Mechanism fun _ : ι => Bool where
  alloc s _ := if ∀ i, s i = true then 1 else 0
  pay s i := if ∀ i, s i = true then τ i else 0

open Classical in
/-- Börgers, p. 88. In the mechanism `pledgeGame τ` it is a dominant strategy to agree iff the
value is at least the share, participation is a dominant strategy, and the result is the mechanism
`fixedShares τ`. The number of agents is arbitrary. -/
theorem claim_4_3_pledges [DecidableEq ι] (τ : ι → ℝ) :
    (∀ i x (s : ι → Bool) (a : Bool),
      strategyPayoff (pledgeGame τ) i x (Function.update s i a) ≤
          strategyPayoff (pledgeGame τ) i x (Function.update s i (decide (τ i ≤ x))) ∧
        0 ≤ strategyPayoff (pledgeGame τ) i x (Function.update s i (decide (τ i ≤ x)))) ∧
      ∀ θ i, (pledgeGame τ).alloc (fun j => decide (τ j ≤ θ j)) i = (fixedShares τ).q θ ∧
        (pledgeGame τ).pay (fun j => decide (τ j ≤ θ j)) i = (fixedShares τ).t θ i := by
  constructor
  · intro i x s a
    have key : ∀ b, (∀ j, Function.update s i b j = true) ↔
        b = true ∧ ∀ j, j ≠ i → s j = true := fun b => by
      constructor
      · intro h
        exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj; simpa using h1
        · simpa [hj] using h2 j hj
    have hyes : ∀ b, (∀ j, Function.update s i b j = true) →
        strategyPayoff (pledgeGame τ) i x (Function.update s i b) = x - τ i := fun b hb => by
      change x * (if _ then _ else _) - (if _ then _ else _) = _
      rw [ite_eq_left hb, ite_eq_left hb, mul_one]
    have hno : ∀ b, ¬(∀ j, Function.update s i b j = true) →
        strategyPayoff (pledgeGame τ) i x (Function.update s i b) = 0 := fun b hb => by
      change x * (if _ then _ else _) - (if _ then _ else _) = _
      rw [ite_eq_right hb, ite_eq_right hb, mul_zero, sub_zero]
    by_cases h : ∀ j, j ≠ i → s j = true
    · by_cases hx : τ i ≤ x
      · rw [hyes (decide (τ i ≤ x)) ((key _).2 ⟨decide_eq_true hx, h⟩)]
        refine ⟨?_, sub_nonneg.2 hx⟩
        by_cases ha : ∀ j, Function.update s i a j = true
        · exact (hyes a ha).le
        · rw [hno a ha]; exact sub_nonneg.2 hx
      · rw [hno (decide (τ i ≤ x)) fun h' => hx (of_decide_eq_true ((key _).1 h').1)]
        refine ⟨?_, le_rfl⟩
        by_cases ha : ∀ j, Function.update s i a j = true
        · rw [hyes a ha]; linarith
        · exact (hno a ha).le
    · rw [hno _ fun h' => h ((key _).1 h').2, hno _ fun h' => h ((key _).1 h').2]
      exact ⟨le_rfl, le_rfl⟩
  · intro θ i
    by_cases h : ∀ j, τ j ≤ θ j
    · rw [(fixedShares_of_le h).1, (fixedShares_of_le h).2]
      exact ⟨ite_eq_left fun j => decide_eq_true (h j), ite_eq_left fun j => decide_eq_true (h j)⟩
    · rw [(fixedShares_of_not h).1, (fixedShares_of_not h).2]
      have h' : ¬∀ j, decide (τ j ≤ θ j) = true := fun h' => h fun j => of_decide_eq_true (h' j)
      exact ⟨ite_eq_right h', ite_eq_right h'⟩

/-! ### Steg's example -/

open Classical in
/-- Steg's mechanism for three agents (Börgers, p. 90): the good is produced iff
`θ_1 + θ_2 ≥ b`; then agent `1` pays `b - θ_2`, agent `2` pays `b - θ_1`, and agent `3` gets what
the two payments exceed the cost `c`. -/
noncomputable def stegMechanism (b c : ℝ) : PublicMechanism (Fin 3) where
  q θ := if b ≤ θ 0 + θ 1 then 1 else 0
  t θ := if b ≤ θ 0 + θ 1 then ![b - θ 1, b - θ 0, c - (b - θ 1 + (b - θ 0))] else 0

theorem stegMechanism_of_le {b c : ℝ} {θ : Fin 3 → ℝ} (h : b ≤ θ 0 + θ 1) :
    (stegMechanism b c).q θ = 1 ∧ (stegMechanism b c).t θ 0 = b - θ 1 ∧
      (stegMechanism b c).t θ 1 = b - θ 0 ∧
      (stegMechanism b c).t θ 2 = c - (b - θ 1 + (b - θ 0)) := by
  simp [stegMechanism, h]

theorem stegMechanism_of_lt {b c : ℝ} {θ : Fin 3 → ℝ} (h : θ 0 + θ 1 < b) :
    (stegMechanism b c).q θ = 0 ∧ ∀ i, (stegMechanism b c).t θ i = 0 := by
  simp [stegMechanism, h.not_ge]

/-- Steg's mechanism has the three properties if `2 (b - H) ≥ c`, where `H` is the highest type and
the lowest type `L` is not negative. The good is produced on a closed set of type vectors. -/
theorem stegMechanism_facts {L H b c : ℝ} (hL : 0 ≤ L) (hb : c ≤ 2 * (b - H)) :
    IsZeroOne (fun _ => L) (fun _ => H) (stegMechanism b c) ∧
      IsDSIC (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect ∧
      IsExPostIR (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect ∧
      IsExactlyBalanced (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect
        (fun θ => c * (stegMechanism b c).q θ) ∧
      IsClosed {θ | IsTypeProfile (fun _ : Fin 3 => L) (fun _ => H) θ ∧
        (stegMechanism b c).q θ = 1} := by
  have hq : ∀ θ, (stegMechanism b c).q θ = 1 ↔ b ≤ θ 0 + θ 1 := fun θ => by
    simp [stegMechanism]
  refine ⟨fun θ _ => ?_, fun i θ _ x _ z _ => ?_, fun θ hθ i => ?_, fun θ _ => ?_, ?_⟩
  · simp only [stegMechanism]; split_ifs <;> simp
  · change x * (stegMechanism b c).q _ - (stegMechanism b c).t _ i ≤
      x * (stegMechanism b c).q _ - (stegMechanism b c).t _ i
    rcases le_or_gt b (Function.update θ i z 0 + Function.update θ i z 1) with h1 | h1 <;>
      rcases le_or_gt b (Function.update θ i x 0 + Function.update θ i x 1) with h2 | h2
    · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h1
      obtain ⟨b1, b2, b3, b4⟩ := stegMechanism_of_le (c := c) h2
      rw [a1, b1]
      fin_cases i
      · change _ - (stegMechanism b c).t _ 0 ≤ _ - (stegMechanism b c).t _ 0
        rw [a2, b2]; simp
      · change _ - (stegMechanism b c).t _ 1 ≤ _ - (stegMechanism b c).t _ 1
        rw [a3, b3]; simp
      · change _ - (stegMechanism b c).t _ 2 ≤ _ - (stegMechanism b c).t _ 2
        rw [a4, b4]; simp
    · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h1
      obtain ⟨b1, b2⟩ := stegMechanism_of_lt (c := c) h2
      rw [a1, b1, b2]
      fin_cases i
      · change _ - (stegMechanism b c).t _ 0 ≤ _
        rw [a2]
        simp only [Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne] at h1 h2 ⊢
        linarith
      · change _ - (stegMechanism b c).t _ 1 ≤ _
        rw [a3]
        simp only [Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
          Function.update_of_ne] at h1 h2 ⊢
        linarith
      · simp only [Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne] at h1 h2
        linarith
    · obtain ⟨a1, a2⟩ := stegMechanism_of_lt (c := c) h1
      obtain ⟨b1, b2, b3, b4⟩ := stegMechanism_of_le (c := c) h2
      rw [a1, b1, a2]
      fin_cases i
      · change _ ≤ _ - (stegMechanism b c).t _ 0
        rw [b2]
        simp only [Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne] at h1 h2 ⊢
        linarith
      · change _ ≤ _ - (stegMechanism b c).t _ 1
        rw [b3]
        simp only [Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
          Function.update_of_ne] at h1 h2 ⊢
        linarith
      · simp only [Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne] at h1 h2
        linarith
    · rw [(stegMechanism_of_lt h1).1, (stegMechanism_of_lt h1).2, (stegMechanism_of_lt h2).1,
        (stegMechanism_of_lt h2).2]
  · change 0 ≤ θ i * (stegMechanism b c).q θ - (stegMechanism b c).t θ i
    rcases le_or_gt b (θ 0 + θ 1) with h | h
    · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h
      have t0 : θ 0 ≤ H := (hθ 0).2
      have t1 : θ 1 ≤ H := (hθ 1).2
      have t2 : L ≤ θ 2 := (hθ 2).1
      rw [a1]
      fin_cases i
      · change 0 ≤ θ 0 * 1 - (stegMechanism b c).t θ 0
        rw [a2]; linarith
      · change 0 ≤ θ 1 * 1 - (stegMechanism b c).t θ 1
        rw [a3]; linarith
      · change 0 ≤ θ 2 * 1 - (stegMechanism b c).t θ 2
        rw [a4]; linarith
    · rw [(stegMechanism_of_lt h).1, (stegMechanism_of_lt h).2]; simp
  · change ∑ i, (stegMechanism b c).t θ i = c * (stegMechanism b c).q θ
    rcases le_or_gt b (θ 0 + θ 1) with h | h
    · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h
      rw [Fin.sum_univ_three, a1, a2, a3, a4]; ring
    · simp only [(stegMechanism_of_lt (c := c) h).1, (stegMechanism_of_lt (c := c) h).2,
        Finset.sum_const_zero, mul_zero]
  · have e : {θ : Fin 3 → ℝ | IsTypeProfile (fun _ => L) (fun _ => H) θ ∧
        (stegMechanism b c).q θ = 1} =
        (Set.univ.pi fun _ => Set.Icc L H) ∩ {θ | b ≤ θ 0 + θ 1} := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq, hq]
      rfl
    rw [e]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).inter
      (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1)))

/-- Börgers, p. 90: if the good is produced, the payments of agents `1` and `2` cover the cost, so
that agent `3` pays nothing and receives the surplus. -/
theorem claim_4_3_steg_surplus {L H b c : ℝ} (hb : c ≤ 2 * (b - H)) {θ : Fin 3 → ℝ}
    (hθ : IsTypeProfile (fun _ => L) (fun _ => H) θ) (h : (stegMechanism b c).q θ = 1) :
    c ≤ (stegMechanism b c).t θ 0 + (stegMechanism b c).t θ 1 ∧ (stegMechanism b c).t θ 2 ≤ 0 := by
  have t0 : θ 0 ≤ H := (hθ 0).2
  have t1 : θ 1 ≤ H := (hθ 1).2
  rcases le_or_gt b (θ 0 + θ 1) with h1 | h1
  · obtain ⟨-, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h1
    rw [a2, a3, a4]
    constructor <;> linarith
  · rw [(stegMechanism_of_lt h1).1] at h
    exact absurd h zero_ne_one

/-- Börgers, p. 90 (example by Steg): for three agents Proposition 4.8 is not true. If
`c ≤ 2 (b - H)` and `b < 2 H`, Steg's mechanism is dominant strategy incentive-compatible, ex post
individually rational and exactly budget balanced, the good is produced on a closed set, but there
are no fixed cost shares: the payment of agent `1` changes with the type of agent `2`. -/
theorem claim_4_3_steg {L H b c : ℝ} (hL : 0 ≤ L) (hLH : L < H) (hb : c ≤ 2 * (b - H))
    (hb' : b < 2 * H) :
    (IsZeroOne (fun _ => L) (fun _ => H) (stegMechanism b c) ∧
      IsDSIC (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect ∧
      IsExPostIR (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect ∧
      IsExactlyBalanced (fun _ => L) (fun _ => H) (stegMechanism b c).toDirect
        (fun θ => c * (stegMechanism b c).q θ) ∧
      IsClosed {θ | IsTypeProfile (fun _ : Fin 3 => L) (fun _ => H) θ ∧
        (stegMechanism b c).q θ = 1}) ∧
      ¬∃ τ, AgreesOn (fun _ => L) (fun _ => H) (stegMechanism b c) (fixedShares τ) := by
  refine ⟨stegMechanism_facts hL hb, ?_⟩
  rintro ⟨τ, h⟩
  rw [agreesOn_fixedShares_iff] at h
  have hpay : ∀ y ∈ Set.Icc L H, b ≤ H + y → b - y = τ 0 := by
    intro y hy hby
    have hp : IsTypeProfile (fun _ : Fin 3 => L) (fun _ => H) ![H, y, H] := fun i => by
      fin_cases i
      · exact ⟨hLH.le, le_rfl⟩
      · exact hy
      · exact ⟨hLH.le, le_rfl⟩
    obtain ⟨a1, a2, -⟩ := stegMechanism_of_le (b := b) (c := c) (θ := ![H, y, H])
      (by simpa using hby)
    have h1 : ∀ i, τ i ≤ ![H, y, H] i := by
      by_contra hc
      rw [((h _ hp).2 hc).1] at a1
      exact zero_ne_one a1
    rw [((h _ hp).1 h1).2 0] at a2
    simpa using a2.symm
  have h1 := hpay H ⟨hLH.le, le_rfl⟩ (by linarith)
  have h2 := hpay (max L (b - H)) ⟨le_max_left _ _, max_le hLH.le (by linarith)⟩
    (by linarith [le_max_right L (b - H)])
  have h3 : max L (b - H) < H := max_lt hLH (by linarith)
  linarith

/-- The conditions of `claim_4_3_steg` hold for types in `[0, 1]`, `b = 3/2` and the cost `1`. -/
theorem claim_4_3_steg_instance : ¬∃ τ, AgreesOn (fun _ => 0) (fun _ => 1)
    (stegMechanism (3 / 2) 1) (fixedShares τ) :=
  (claim_4_3_steg le_rfl one_pos (by norm_num) (by norm_num)).2

/-- The condition `b < 2 H` in Steg's example is needed: if `b ≥ 2 H` the good is produced at most
when agents `1` and `2` have the highest type, and the mechanism has fixed cost shares. -/
theorem claim_4_3_steg_degenerate {L H b c : ℝ} (hL : 0 ≤ L) (hb : c ≤ 2 * (b - H))
    (hb' : 2 * H ≤ b) : ∃ τ : Fin 3 → ℝ, ∑ i, τ i = c ∧
      AgreesOn (fun _ => L) (fun _ => H) (stegMechanism b c) (fixedShares τ) := by
  refine ⟨![b / 2, b / 2, c - b], by rw [Fin.sum_univ_three]; simp, fun θ hθ => ?_⟩
  have t0 : θ 0 ≤ H := (hθ 0).2
  have t1 : θ 1 ≤ H := (hθ 1).2
  have t2 : L ≤ θ 2 := (hθ 2).1
  rcases le_or_gt b (θ 0 + θ 1) with h | h
  · obtain ⟨a1, a2, a3, a4⟩ := stegMechanism_of_le (c := c) h
    have h1 : ∀ i, ![b / 2, b / 2, c - b] i ≤ θ i := fun i => by
      fin_cases i
      · change b / 2 ≤ θ 0; linarith
      · change b / 2 ≤ θ 1; linarith
      · change c - b ≤ θ 2; linarith
    refine ⟨by rw [a1, (fixedShares_of_le h1).1], fun i => ?_⟩
    rw [(fixedShares_of_le h1).2]
    fin_cases i
    · change (stegMechanism b c).t θ 0 = b / 2; rw [a2]; linarith
    · change (stegMechanism b c).t θ 1 = b / 2; rw [a3]; linarith
    · change (stegMechanism b c).t θ 2 = c - b; rw [a4]; linarith
  · have h1 : ¬∀ i, ![b / 2, b / 2, c - b] i ≤ θ i := fun h1 => by
      have h2 : b / 2 ≤ θ 0 := h1 0
      have h3 : b / 2 ≤ θ 1 := h1 1
      linarith
    exact ⟨by rw [(stegMechanism_of_lt h).1, (fixedShares_of_not h1).1], fun i => by
      rw [(stegMechanism_of_lt h).2, (fixedShares_of_not h1).2]⟩

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Canonical public good mechanisms among the optimal mechanisms of Chapter 3

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.3.4 (p. 88): the mechanisms
of Propositions 3.8 and 3.9 include canonical mechanisms.

* `canonicalPublic_interim`: for measurable scores a canonical mechanism is admissible in the sense
  of Chapter 3 for every distribution of the types, and it satisfies the monotonicity and payment
  conditions of Propositions 3.8 and 3.9.
* `claim_4_3_profit`: with the virtual valuations as scores it maximises expected profit.
* `claim_4_3_second_best`: with the weighted virtual valuations of (3.34) as scores it maximises
  expected welfare among the feasible mechanisms.

The virtual valuations have to be continuous, because Definition 4.4 requires continuous scores.
The rules of Chapter 3 produce the good if the sum of the scores is greater than the cost, the rule
of Definition 4.4 also if it is equal to the cost. The difference has probability zero.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism PublicMechanism prior IsProfile)
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity} {c : ℝ}

theorem measurable_othersScore {ψ : ι → ℝ → ℝ} (hm : ∀ i, Measurable (ψ i)) (i : ι) :
    Measurable fun θ : ι → ℝ => othersScore ψ θ i :=
  Finset.measurable_fun_sum _ fun j _ => (hm j).comp (measurable_pi_apply j)

open Classical in
theorem canonicalPublic_t_eq {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} (hψ : IsScore lo hi ψ)
    (hle : ∀ i, lo i ≤ hi i) (θ : ι → ℝ) (i : ι) : (canonicalPublic lo hi ψ c).t θ i =
      if c ≤ ∑ j, ψ j (θ j) then (if c - othersScore ψ θ i ≤ ψ i (hi i) then
        lowestReaching (lo i) (hi i) (ψ i) (c - othersScore ψ θ i) else 0) else 0 := by
  have hh : hi i ∈ Set.Icc (lo i) (hi i) := ⟨hle i, le_rfl⟩
  have e : producingTypes lo hi ψ c θ i =
      {x | x ∈ Set.Icc (lo i) (hi i) ∧ c - othersScore ψ θ i ≤ ψ i x} := by
    ext x; exact and_congr_right fun _ => sub_le_iff_le_add.symm
  change (if _ then _ else _) = _
  refine if_congr Iff.rfl ?_ rfl
  rw [e]
  split_ifs with h
  · have h1 : hi i ∈ {x | x ∈ Set.Icc (lo i) (hi i) ∧ c - othersScore ψ θ i ≤ ψ i x} := ⟨hh, h⟩
    exact congrArg sInf (Set.insert_eq_of_mem h1).symm
  · have h1 : {x | x ∈ Set.Icc (lo i) (hi i) ∧ c - othersScore ψ θ i ≤ ψ i x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx =>
        h (hx.2.trans ((hψ.strictMono i).monotoneOn hx.1 hh hx.1.2))
    rw [h1, Real.sInf_empty]

/-- For measurable scores a canonical mechanism is admissible for every distribution of the types;
its interim probabilities are increasing, and its interim payments are those of Propositions 3.8 and
3.9. -/
theorem canonicalPublic_interim {ψ : ι → ℝ → ℝ}
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) ψ) (hm : ∀ i, Measurable (ψ i))
    {M : PublicMechanism ι}
    (hM : M = canonicalPublic (fun i => (D i).lo) (fun i => (D i).hi) ψ c) :
    BayesianExamples.IsDecisionRule D M.q ∧ M.toDirect.IsAdmissible D ∧
      (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  classical
  have hle : ∀ i, (D i).lo ≤ (D i).hi := fun i => (D i).lo_lt_hi.le
  have hS : MeasurableSet {θ : ι → ℝ | c ≤ ∑ j, ψ j (θ j)} := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun j _ => (hm j).comp (measurable_pi_apply j))
  have hq : BayesianExamples.IsDecisionRule D M.q := by
    subst hM
    refine ⟨Measurable.ite hS measurable_const measurable_const, fun θ hθ => ?_⟩
    rcases canonicalPublic_zeroOne _ _ ψ c θ hθ with h | h <;> rw [h] <;> simp
  have ht : ∀ i, Measurable fun θ => M.t θ i := fun i => by
    subst hM
    simp only [canonicalPublic_t_eq hψ hle]
    have h1 := (measurable_othersScore hm i).const_sub c
    exact Measurable.ite hS (Measurable.ite (measurableSet_le h1 measurable_const)
      ((lowestReaching_mono (hle i) (ψ i)).measurable.comp h1) measurable_const) measurable_const
  have hA : M.toDirect.IsAdmissible D := by
    refine BayesianExamples.admissible_of_bounded ⟨fun _ => hq.measurable, fun i =>
      ⟨1, fun θ hθ => ?_⟩⟩ ht fun i => ⟨|(D i).lo| + |(D i).hi|, fun θ _ => ?_⟩
    · have := hq.mem_Icc θ hθ
      change |M.q θ| ≤ 1
      rw [abs_of_nonneg this.1]; exact this.2
    · change |M.t θ i| ≤ _
      subst hM
      rw [canonicalPublic_t_eq hψ hle]
      split_ifs
      · exact MWG.MechanismDesign.re_abs_le_of_mem (lowestReaching_mem (hle i) _ _)
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
  have h1 := canonicalPublic_isDSIC hψ c
  have h2 := BayesianExamples.isIC_and_lowest_zero_iff.1 ⟨isIC_of_isDSIC hA (by
    subst hM; exact h1.1), fun i => U_lowest_eq_zero hA fun θ hθ => by
      subst hM; exact canonicalPublic_lowest hψ c hθ i⟩
  exact ⟨hq, hA, h2⟩

/-- Börgers, p. 88, about Proposition 3.9: if the virtual valuations are strictly increasing and
continuous, the canonical mechanism with these scores maximises expected profit among all Bayesian
incentive compatible, interim individually rational mechanisms. By Proposition 4.7 it is dominant
strategy incentive-compatible and ex post individually rational. -/
theorem claim_4_3_profit [Nonempty ι]
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) fun i => (D i).virtualValue) (c : ℝ) :
    BayesianExamples.IsProfitMaximizing D c (canonicalPublic (fun i => (D i).lo)
      (fun i => (D i).hi) (fun i => (D i).virtualValue) c) := by
  have hm := fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i)
  obtain ⟨h1, h2, h3, h4⟩ := canonicalPublic_interim (c := c) hψ hm rfl
  refine (BayesianExamples.proposition_3_9 hψ.strictMono h1 h2).2 ⟨h3, ?_, h4⟩
  filter_upwards [BayesianExamples.sum_strictMono_ne hm hψ.strictMono c] with θ hθ
  have e : c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i ↔
      c < ∑ i, (D i).virtualValue (θ i) := by
    simp only [TypeDensity.virtualValue, Finset.sum_sub_distrib, lt_sub_iff_add_lt]
  rcases lt_or_gt_of_ne hθ with h | h
  · have h7 : BayesianExamples.profitRule D c θ = 0 := by
      rw [BayesianExamples.profitRule, Set.indicator_of_notMem]
      exact fun h' => lt_asymm h (e.1 h')
    rw [h7]
    exact canonicalPublic_q_iff.2.2 h
  · have h7 : BayesianExamples.profitRule D c θ = 1 := by
      rw [BayesianExamples.profitRule, Set.indicator_of_mem]
      · rfl
      · exact e.2 h
    rw [h7]
    exact canonicalPublic_q_iff.1.2 h.le

/-- Börgers, p. 88, about Proposition 3.8: if the virtual valuations are strictly increasing and
continuous, and `∑ lo_i < c < ∑ hi_i`, there is a multiplier `l > 0` such that the canonical
mechanism with the scores `θ_i - (l / (1 + l)) (1 - F_i(θ_i)) / f_i(θ_i)` of (3.34) maximises
expected welfare among all mechanisms that are Bayesian incentive compatible, interim individually
rational and ex ante budget balanced. -/
theorem claim_4_3_second_best [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) fun i => (D i).virtualValue) :
    ∃ l : ℝ, 0 < l ∧
      IsScore (fun i => (D i).lo) (fun i => (D i).hi)
        (fun i x => x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x)) ∧
      BayesianExamples.IsSecondBest D c (canonicalPublic (fun i => (D i).lo) (fun i => (D i).hi)
        (fun i x => x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x)) c) := by
  obtain ⟨l, hl, hbind⟩ := BayesianExamples.claim_3_3_multiplier h1 h2 hψ.strictMono
  set w : ι → ℝ → ℝ := fun i x => x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x) with hw
  have e1 : ∀ i x, w i x = x - l / (1 + l) * (x - (D i).virtualValue x) := fun i x => by
    simp only [hw, TypeDensity.virtualValue]; ring
  have hs : IsScore (fun i => (D i).lo) (fun i => (D i).hi) w :=
    ⟨fun i => BayesianExamples.equation_3_35 (hψ.strictMono i) hl.le, fun i =>
      (continuousOn_id.sub (continuousOn_const.mul (continuousOn_id.sub (hψ.continuousOn i)))).congr
        fun x _ => e1 i x⟩
  have hm : ∀ i, Measurable (w i) := fun i => by
    rw [show w i = fun x => x - l / (1 + l) * (x - (D i).virtualValue x) from funext (e1 i)]
    exact measurable_id.sub ((measurable_id.sub
      (MWG.MechanismDesign.mss_measurable_virtualValue (D i))).const_mul _)
  refine ⟨l, hl, hs, ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := canonicalPublic_interim (c := c) hs hm rfl
  refine (BayesianExamples.isSecondBest_iff hψ.strictMono hl hbind h3 h4).2 ⟨h5, ?_, h6⟩
  filter_upwards [BayesianExamples.sum_strictMono_ne hm hs.strictMono c] with θ hθ
  have e : c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i ↔
      c < ∑ i, w i (θ i) := by
    simp only [hw, Finset.sum_sub_distrib, lt_sub_iff_add_lt]
  rcases lt_or_gt_of_ne hθ with h | h
  · have h7 : BayesianExamples.secondBestRule D c l θ = 0 := by
      rw [BayesianExamples.secondBestRule, Set.indicator_of_notMem]
      exact fun h' => lt_asymm h (e.1 h')
    rw [h7]
    exact canonicalPublic_q_iff.2.2 h
  · have h7 : BayesianExamples.secondBestRule D c l θ = 1 := by
      rw [BayesianExamples.secondBestRule, Set.indicator_of_mem]
      · rfl
      · exact e.2 h
    rw [h7]
    exact canonicalPublic_q_iff.1.2 h.le

/-- The assumptions of `claim_4_3_second_best` hold for two agents with types uniform on `[0, 1]`
and the cost `1`. -/
theorem claim_4_3_second_best_instance :
    ∑ i, (BayesianExamples.twoUniform i).lo < 1 ∧ 1 < ∑ i, (BayesianExamples.twoUniform i).hi ∧
      IsScore (fun i => (BayesianExamples.twoUniform i).lo)
        (fun i => (BayesianExamples.twoUniform i).hi)
        fun i => (BayesianExamples.twoUniform i).virtualValue := by
  have h0 : ∀ i, (BayesianExamples.twoUniform i).lo = 0 := fun _ => rfl
  have h1 : ∀ i, (BayesianExamples.twoUniform i).hi = 1 := fun _ => rfl
  refine ⟨?_, ?_, uniform_isScore⟩
  · simp only [h0]; norm_num
  · simp only [h1]; norm_num

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problems on dominant strategy auctions and public goods

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.6 (p. 94), Problems (a),
(c) and (d). Problem (b) is in `PublicGoodMechanisms`; Problem (e) is about trade.

* `problem_4_a`: a canonical auction in which buyer 1 wins with probability one iff his bid is more
  than twice the bid of buyer 2, and its payment rule.
* `problem_4_c`: every canonical mechanism has the threshold form of Proposition 4.5, but not
  conversely, even if individual rationality and utility zero of the lowest types are added.
  `problem_4_c_fixedShares`: the mechanisms of Proposition 4.8, to which p. 90 refers as Proposition
  4.5, are canonical in three degenerate cases only.
* `problem_4_d`: for every number `N ≥ 2` of agents a canonical mechanism whose payments always
  cover the cost, with a strict surplus at some type vectors, in which every agent is pivotal.
-/

namespace Borgers.DominantExamples

open Borgers.BayesianExamples (DirectMechanism PublicMechanism)

/-! ### Problem (a) -/

/-- The scores `ψ_1(x) = x + k` and `ψ_2(x) = 2 x + k`. -/
def doubleScore (k : ℝ) : Fin 2 → ℝ → ℝ := ![fun x => x + k, fun x => 2 * x + k]

theorem doubleScore_isScore (lo hi : Fin 2 → ℝ) (k : ℝ) : IsScore lo hi (doubleScore k) := by
  constructor
  · intro i x _ y _ hxy
    fin_cases i
    · change x + k < y + k; linarith
    · change 2 * x + k < 2 * y + k; linarith
  · intro i
    fin_cases i
    · exact (continuous_id.add continuous_const).continuousOn
    · exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn

/-- **Problem 4 (a)** (Börgers, p. 94). Yes: take `ψ_1(x) = x + k` and `ψ_2(x) = 2 x + k`, where `k`
is so large that both are nonnegative (`k = 0` if the types are nonnegative). Buyer 1 wins with
probability one iff his type is greater than twice the type of buyer 2. If buyer 1 wins he pays
`2 θ_2`, or his lowest type if this is greater; if buyer 2 wins he pays `θ_1 / 2`, or his lowest
type if this is greater. The good is always sold, and in a tie each buyer wins with probability
`1/2`. -/
theorem problem_4_a {lo hi : Fin 2 → ℝ} {k : ℝ} (h0 : 0 ≤ lo 0 + k) (h1 : 0 ≤ 2 * lo 1 + k)
    {θ : Fin 2 → ℝ} (hθ : IsTypeProfile lo hi θ) :
    IsScore lo hi (doubleScore k) ∧
      ((canonicalAuction lo hi (doubleScore k)).q θ 0 = 1 ↔ 2 * θ 1 < θ 0) ∧
      ((canonicalAuction lo hi (doubleScore k)).q θ 1 = 1 ↔ θ 0 < 2 * θ 1) ∧
      (θ 0 = 2 * θ 1 → ∀ i, (canonicalAuction lo hi (doubleScore k)).q θ i = 1 / 2) ∧
      (canonicalAuction lo hi (doubleScore k)).t θ 0 =
        (canonicalAuction lo hi (doubleScore k)).q θ 0 * max (lo 0) (2 * θ 1) ∧
      (canonicalAuction lo hi (doubleScore k)).t θ 1 =
        (canonicalAuction lo hi (doubleScore k)).q θ 1 * max (lo 1) (θ 0 / 2) := by
  have a0 := (hθ 0).1
  have a1 := (hθ 1).1
  have s0 : scoreToBeat (doubleScore k) θ 0 = 2 * θ 1 + k := by
    refine le_antisymm (scoreToBeat_le_iff.2 ⟨by linarith, fun j hj => ?_⟩) ?_
    · rw [Fin.eq_one_of_ne_zero j hj]; exact le_rfl
    · exact (scoreToBeat_le_iff.1 (le_refl (scoreToBeat (doubleScore k) θ 0))).2 1 one_ne_zero
  have s1 : scoreToBeat (doubleScore k) θ 1 = θ 0 + k := by
    refine le_antisymm (scoreToBeat_le_iff.2 ⟨by linarith, fun j hj => ?_⟩) ?_
    · have : j = 0 := by omega
      rw [this]; exact le_rfl
    · exact (scoreToBeat_le_iff.1 (le_refl (scoreToBeat (doubleScore k) θ 1))).2 0 zero_ne_one
  have e0 : doubleScore k 0 (θ 0) = θ 0 + k := rfl
  have e1 : doubleScore k 1 (θ 1) = 2 * θ 1 + k := rfl
  have p0 := canonicalAuction_pos_iff (lo := lo) (hi := hi) (ψ := doubleScore k) (θ := θ) (i := 0)
  have p1 := canonicalAuction_pos_iff (lo := lo) (hi := hi) (ψ := doubleScore k) (θ := θ) (i := 1)
  rw [s0, e0] at p0
  rw [s1, e1] at p1
  have hsum : (canonicalAuction lo hi (doubleScore k)).q θ 0 +
      (canonicalAuction lo hi (doubleScore k)).q θ 1 ≤ 1 := by
    have := (BayesianExamples.winProb_mem_saleAlloc 0 fun j => doubleScore k j (θ j)).2
    rwa [Fin.sum_univ_two] at this
  refine ⟨doubleScore_isScore lo hi k, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    fun h => ?_, ?_, ?_⟩
  · by_contra hc
    have := p1.2 (by linarith)
    linarith
  · exact canonicalAuction_eq_one (by rw [s0, e0]; linarith)
  · by_contra hc
    have := p0.2 (by linarith)
    linarith
  · exact canonicalAuction_eq_one (by rw [s1, e1]; linarith)
  · have hc : (Finset.univ.filter fun j : Fin 2 => doubleScore k j (θ j) = θ 0 + k).card = 2 := by
      rw [Finset.filter_true_of_mem fun j _ => ?_]
      · simp
      · fin_cases j
        · rfl
        · change 2 * θ 1 + k = _; rw [h]
    have h2 : ∀ i, doubleScore k i (θ i) = θ 0 + k := fun i => by
      fin_cases i
      · rfl
      · change 2 * θ 1 + k = _; rw [h]
    intro i
    rw [(definition_4_3_alloc lo hi (doubleScore k) θ i).1
      ⟨by rw [h2]; linarith, fun j _ => by rw [h2, h2]⟩, h2 i, hc]
    norm_num
  · rw [canonicalAuction_t]
    by_cases h : 2 * θ 1 + k ≤ θ 0 + k
    · congr 1
      refine IsLeast.csInf_eq ⟨⟨⟨le_max_left _ _, max_le (a0.trans (hθ 0).2) ?_⟩, ?_⟩,
        fun x hx => max_le hx.1.1 ?_⟩
      · linarith [(hθ 0).2]
      · rw [s0]; change _ ≤ _ + k; linarith [le_max_right (lo 0) (2 * θ 1)]
      · have h2 : scoreToBeat (doubleScore k) θ 0 ≤ x + k := hx.2
        rw [s0] at h2; linarith
    · rw [canonicalAuction_eq_zero (by rw [s0, e0]; linarith), zero_mul, zero_mul]
  · rw [canonicalAuction_t]
    by_cases h : θ 0 + k ≤ 2 * θ 1 + k
    · congr 1
      refine IsLeast.csInf_eq ⟨⟨⟨le_max_left _ _, max_le (a1.trans (hθ 1).2) ?_⟩, ?_⟩,
        fun x hx => max_le hx.1.1 ?_⟩
      · linarith [(hθ 1).2]
      · rw [s1]; change _ ≤ 2 * _ + k; linarith [le_max_right (lo 1) (θ 0 / 2)]
      · have h2 : scoreToBeat (doubleScore k) θ 1 ≤ 2 * x + k := hx.2
        rw [s1] at h2; linarith
    · rw [canonicalAuction_eq_zero (by rw [s1, e1]; linarith), zero_mul, zero_mul]

/-! ### Problem (c) -/

/-- In a canonical mechanism a mechanism with fixed cost shares can only be hidden in degenerate
cases: if the share of agent `1` is above his lowest type and not above his highest type, the share
of agent `2` is not below his highest type. -/
theorem fixedShares_not_canonical {ι : Type*} [Fintype ι] [DecidableEq ι] {lo hi τ : ι → ℝ} {c : ℝ}
    (hle : ∀ i, lo i ≤ hi i) (hτ : ∀ i, τ i ≤ hi i) {i j : ι} (hij : i ≠ j) (hi1 : lo i < τ i)
    (hj : max (lo j) (τ j) < hi j) : ¬IsCanonicalPublic lo hi c (fixedShares τ) := by
  rintro ⟨ψ, hψ, h⟩
  set m : ι → ℝ := fun k => max (lo k) (τ k) with hmdef
  have hm : ∀ k, m k ∈ Set.Icc (lo k) (hi k) := fun k => ⟨le_max_left _ _, max_le (hle k) (hτ k)⟩
  have hmi : m i = τ i := max_eq_right hi1.le
  have hh : hi j ∈ Set.Icc (lo j) (hi j) := ⟨hle j, le_rfl⟩
  have h1 : c ≤ ∑ k, ψ k (m k) := by
    refine (canonicalPublic_q_iff (lo := lo) (hi := hi)).1.1 ?_
    rw [← (h m hm).1, (fixedShares_of_le fun k => le_max_right _ _).1]
  set m' : ι → ℝ := Function.update m j (hi j)
  have hm' : IsTypeProfile lo hi m' := isTypeProfile_update hm hh
  have h2 : ∑ k, ψ k (m k) < ∑ k, ψ k (m' k) := by
    rw [sum_score_update, ← othersScore_add ψ m j]
    exact add_lt_add_left (hψ.strictMono j (hm j) hh hj) _
  have h3 : ∀ x ∈ Set.Ico (lo i) (τ i), ψ i x + othersScore ψ m' i ≤ c := by
    intro x hx
    have hx' : x ∈ Set.Icc (lo i) (hi i) := ⟨hx.1, hx.2.le.trans (hτ i)⟩
    rw [← sum_score_update]
    refine ((canonicalPublic_q_iff (lo := lo) (hi := hi)).2.1 ?_).le
    rw [← (h _ (isTypeProfile_update hm' hx')).1, (fixedShares_of_not fun h' => ?_).1]
    have := h' i
    rw [Function.update_self] at this
    exact absurd this hx.2.not_ge
  have h4 : ψ i (τ i) + othersScore ψ m' i ≤ c := by
    have h5 : ContinuousWithinAt (fun x => ψ i x + othersScore ψ m' i) (Set.Ico (lo i) (τ i))
        (τ i) := (((hψ.continuousOn i).add continuousOn_const) (τ i) ⟨hi1.le, hτ i⟩).mono
      fun x hx => ⟨hx.1, hx.2.le.trans (hτ i)⟩
    refine h5.closure_le (f := fun x => ψ i x + othersScore ψ m' i) (g := fun _ => c) ?_
      continuousWithinAt_const h3
    rw [closure_Ico hi1.ne]
    exact ⟨hi1.le, le_rfl⟩
  have h6 : ψ i (τ i) + othersScore ψ m' i = ∑ k, ψ k (m' k) := by
    have h7 : m' i = τ i := (Function.update_of_ne hij _ _).trans hmi
    rw [← othersScore_add ψ m' i, h7]
  linarith

/-- **Problem 4 (c)** (Börgers, p. 94). The canonical mechanisms are a proper subclass of the
mechanisms of Proposition 4.5. First part: every canonical mechanism is deterministic and dominant
strategy incentive-compatible, that is, of the threshold form. Second part: for two agents with
types in `[0, 1]` and the cost `1` there is a mechanism with this form that is not canonical, even
though it is ex post individually rational and exactly budget balanced and gives the lowest types
utility zero: equal fixed cost shares. -/
theorem problem_4_c :
    (∀ (lo hi : Fin 2 → ℝ) (c : ℝ) (M : PublicMechanism (Fin 2)), IsCanonicalPublic lo hi c M →
      IsZeroOne lo hi M ∧ IsDSIC lo hi M.toDirect) ∧
    ∃ M : PublicMechanism (Fin 2), IsZeroOne (fun _ => 0) (fun _ => 1) M ∧
      IsDSIC (fun _ => 0) (fun _ => 1) M.toDirect ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) M.toDirect ∧
      IsExactlyBalanced (fun _ => 0) (fun _ => 1) M.toDirect (fun θ => 1 * M.q θ) ∧
      (∀ i θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        expostUtility M.toDirect (Function.update θ i 0) i = 0) ∧
      ∀ c, ¬IsCanonicalPublic (fun _ => 0) (fun _ => 1) c M := by
  constructor
  · intro lo hi c M hM
    refine ⟨?_, (proposition_4_7 hM).1⟩
    obtain ⟨ψ, -, h⟩ := hM
    intro θ hθ
    rw [(h θ hθ).1]
    exact canonicalPublic_zeroOne lo hi ψ c θ hθ
  · obtain ⟨h1, h2, h3, -⟩ := fixedShares_facts (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1)
      (τ := fun _ => 1 / 2) (c := 1) (by simp)
    refine ⟨fixedShares fun _ => 1 / 2, fixedShares_zeroOne _ _ _, h1, h2, h3, fun i θ _ => ?_,
      fun c => fixedShares_not_canonical (i := 0) (j := 1) (fun _ => zero_le_one)
        (fun _ => by norm_num) zero_ne_one (by norm_num) (by norm_num)⟩
    have h : ¬∀ j, (1 / 2 : ℝ) ≤ Function.update θ i 0 j := fun h => by
      have := h i
      rw [Function.update_self] at this
      norm_num at this
    change _ * (fixedShares fun _ => 1 / 2).q _ - (fixedShares fun _ => 1 / 2).t _ i = 0
    rw [(fixedShares_of_not h).1, (fixedShares_of_not h).2]; simp

/-- The scores `x - a_i` for two agents. -/
def shiftScore (a : Fin 2 → ℝ) : Fin 2 → ℝ → ℝ := fun i x => x - a i

theorem shiftScore_isScore (lo hi a : Fin 2 → ℝ) : IsScore lo hi (shiftScore a) :=
  ⟨fun i _ _ _ _ h => sub_lt_sub_right h (a i), fun _ =>
    (continuous_id.sub continuous_const).continuousOn⟩

theorem shiftScore_sum (a θ : Fin 2 → ℝ) :
    ∑ i, shiftScore a i (θ i) = θ 0 - a 0 + (θ 1 - a 1) := Fin.sum_univ_two _

/-- **Problem 4 (c)** for the mechanisms of Proposition 4.8 (which p. 90 calls Proposition 4.5).
With two agents and nondegenerate type intervals a mechanism with fixed cost shares `τ` is canonical
iff the good is never produced, or it is produced only if both agents have their highest types, or
it is always produced and the shares are the lowest types. -/
theorem problem_4_c_fixedShares {lo hi τ : Fin 2 → ℝ} (hlt : ∀ i, lo i < hi i) (c : ℝ) :
    IsCanonicalPublic lo hi c (fixedShares τ) ↔ (∃ i, hi i < τ i) ∨ τ = hi ∨ τ = lo := by
  have hle : ∀ i, lo i ≤ hi i := fun i => (hlt i).le
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hτ, h1, h2⟩ := hc
    have key : ∀ i j, i ≠ j → lo i < τ i → τ j = hi j := fun i j hij hi1 => by
      by_contra hne
      exact fixedShares_not_canonical hle hτ hij hi1
        (max_lt (hlt j) (lt_of_le_of_ne (hτ j) hne)) h
    by_cases h0 : lo 0 < τ 0
    · have e1 := key 0 1 zero_ne_one h0
      have e0 := key 1 0 one_ne_zero (e1 ▸ hlt 1)
      exact h1 (funext fun i => by fin_cases i <;> assumption)
    · have h0' : ¬lo 1 < τ 1 := fun h' => h0 (key 1 0 one_ne_zero h' ▸ hlt 0)
      push Not at h0 h0'
      have hall : ∀ θ, IsTypeProfile lo hi θ → ∀ i, τ i ≤ θ i := fun θ hθ i => by
        fin_cases i
        · exact h0.trans (hθ 0).1
        · exact h0'.trans (hθ 1).1
      have hp : IsTypeProfile lo hi lo := fun i => ⟨le_rfl, hle i⟩
      refine h2 (funext fun i => ?_)
      have h3 := (proposition_4_7 h).2.2 i lo hp
      rw [Function.update_eq_self] at h3
      change lo i * (fixedShares τ).q lo - (fixedShares τ).t lo i = 0 at h3
      rw [(fixedShares_of_le (hall lo hp)).1, (fixedShares_of_le (hall lo hp)).2] at h3
      linarith
  · rintro (⟨i, hi1⟩ | rfl | rfl)
    · refine ⟨shiftScore fun i => hi i - (c - 1) / 2, shiftScore_isScore _ _ _, fun θ hθ => ?_⟩
      have h1 : ¬∀ i, τ i ≤ θ i := fun h => absurd ((h i).trans (hθ i).2) hi1.not_ge
      have h2 : ∑ i, shiftScore (fun i => hi i - (c - 1) / 2) i (θ i) < c := by
        rw [shiftScore_sum]; linarith [(hθ 0).2, (hθ 1).2]
      exact ⟨(fixedShares_of_not h1).1.trans (canonicalPublic_q_iff.2.2 h2).symm, fun k =>
        ((fixedShares_of_not h1).2 k).trans (canonicalPublic_of_lt h2).2.symm⟩
    · refine ⟨shiftScore fun i => τ i - c / 2, shiftScore_isScore _ _ _, fun θ hθ => ?_⟩
      have h0 := (hθ 0).2
      have h0' := (hθ 1).2
      by_cases h1 : ∀ i, τ i ≤ θ i
      · obtain rfl : θ = τ := funext fun i => le_antisymm (hθ i).2 (h1 i)
        have h2 : c ≤ ∑ i, shiftScore (fun i => θ i - c / 2) i (θ i) := by
          rw [shiftScore_sum]; linarith
        refine ⟨(fixedShares_of_le h1).1.trans (canonicalPublic_q_iff.1.2 h2).symm, fun k =>
          ((fixedShares_of_le h1).2 k).trans (Eq.trans ?_ (canonicalPublic_of_le h2).2.symm)⟩
        refine (IsLeast.csInf_eq (s := producingTypes lo θ (shiftScore fun i => θ i - c / 2) c θ k)
          ⟨⟨⟨hle k, le_rfl⟩, ?_⟩, fun x hx => ?_⟩).symm
        · rw [othersScore_add]; exact h2
        · have h3 := hx.2
          have h4 := othersScore_add (shiftScore fun i => θ i - c / 2) θ k
          rw [shiftScore_sum] at h4
          have h5 : shiftScore (fun i => θ i - c / 2) k (θ k) = θ k - (θ k - c / 2) := rfl
          have h6 : shiftScore (fun i => θ i - c / 2) k x = x - (θ k - c / 2) := rfl
          rw [h6] at h3
          linarith
      · have h2 : ∑ i, shiftScore (fun i => τ i - c / 2) i (θ i) < c := by
          rw [shiftScore_sum]
          by_contra hc
          refine h1 fun i => ?_
          fin_cases i
          · change τ 0 ≤ θ 0; linarith
          · change τ 1 ≤ θ 1; linarith
        exact ⟨(fixedShares_of_not h1).1.trans (canonicalPublic_q_iff.2.2 h2).symm, fun k =>
          ((fixedShares_of_not h1).2 k).trans (canonicalPublic_of_lt h2).2.symm⟩
    · refine ⟨shiftScore fun i => τ i - c / 2, shiftScore_isScore _ _ _, fun θ hθ => ?_⟩
      have h1 : ∀ i, τ i ≤ θ i := fun i => (hθ i).1
      have h2 : c ≤ ∑ i, shiftScore (fun i => τ i - c / 2) i (θ i) := by
        rw [shiftScore_sum]; linarith [h1 0, h1 1]
      refine ⟨(fixedShares_of_le h1).1.trans (canonicalPublic_q_iff.1.2 h2).symm, fun k =>
        ((fixedShares_of_le h1).2 k).trans (Eq.trans ?_ (canonicalPublic_of_le h2).2.symm)⟩
      refine (IsLeast.csInf_eq (s := producingTypes τ hi (shiftScore fun i => τ i - c / 2) c θ k)
        ⟨⟨⟨le_rfl, hle k⟩, ?_⟩, fun x hx => hx.1.1⟩).symm
      rw [← sum_score_update, shiftScore_sum]
      have h3 : ∀ j, τ j ≤ Function.update θ k (τ k) j := fun j => by
        by_cases hj : j = k
        · subst hj; rw [Function.update_self]
        · rw [Function.update_of_ne hj]; exact h1 j
      linarith [h3 0, h3 1]

/-! ### Problem (d) -/

/-- The score `x - 1 + s + (1 - s) / N` for every agent, where `N` is the number of agents. -/
noncomputable def cautiousScore (ι : Type*) [Fintype ι] (s : ℝ) : ι → ℝ → ℝ :=
  fun _ x => x - 1 + s + (1 - s) / Fintype.card ι

/-- **Problem 4 (d)** (Börgers, p. 94). Let there be `N ≥ 2` agents with types in `[0, 1]`, let
`0 < s < 1`, and let the cost be `N s`. The canonical mechanism with the scores `cautiousScore`
produces the good iff `∑ (1 - θ_i) ≤ 1 - s`, and then agent `i` pays `s + ∑_{j ≠ i} (1 - θ_j)`. The
payments always cover the cost, with equality if the good is not produced or all types are `1`, and
with a strict surplus at some type vectors. If the types of the others are `1`, the own type of
agent `i` determines whether the good is produced. -/
theorem problem_4_d {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) {M : PublicMechanism ι} (hM : M = canonicalPublic (fun _ => 0) (fun _ => 1)
      (cautiousScore ι s) (Fintype.card ι * s)) :
    IsCanonicalPublic (fun _ => 0) (fun _ => 1) (Fintype.card ι * s) M ∧
      (∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        (∑ i, (1 - θ i) ≤ 1 - s →
          M.q θ = 1 ∧ ∀ i, M.t θ i = s + ∑ j ∈ Finset.univ.erase i, (1 - θ j)) ∧
        (1 - s < ∑ i, (1 - θ i) → M.q θ = 0 ∧ ∀ i, M.t θ i = 0)) ∧
      (∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        (Fintype.card ι * s) * M.q θ ≤ ∑ i, M.t θ i) ∧
      (∃ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ ∧
        (Fintype.card ι * s) * M.q θ < ∑ i, M.t θ i) ∧
      ∀ i, ∃ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ ∧
        M.q (Function.update θ i 0) = 0 ∧ M.q (Function.update θ i 1) = 1 := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hN1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.2 Fintype.one_lt_card
  have hψ : IsScore (fun _ : ι => 0) (fun _ => 1) (cautiousScore ι s) :=
    ⟨fun i x _ y _ h => by simp only [cautiousScore]; linarith, fun i =>
      (((continuous_id.sub continuous_const).add continuous_const).add
        continuous_const).continuousOn⟩
  have hsum : ∀ θ : ι → ℝ, ∑ i, cautiousScore ι s i (θ i) =
      Fintype.card ι * s + ((1 - s) - ∑ i, (1 - θ i)) := fun θ => by
    simp only [cautiousScore, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hform : ∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
      (∑ i, (1 - θ i) ≤ 1 - s →
        M.q θ = 1 ∧ ∀ i, M.t θ i = s + ∑ j ∈ Finset.univ.erase i, (1 - θ j)) ∧
      (1 - s < ∑ i, (1 - θ i) → M.q θ = 0 ∧ ∀ i, M.t θ i = 0) := by
    intro θ hθ
    subst hM
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : Fintype.card ι * s ≤ ∑ i, cautiousScore ι s i (θ i) := by rw [hsum]; linarith
      refine ⟨(canonicalPublic_q_iff (lo := fun _ => 0) (hi := fun _ => 1)).1.2 h2, fun i => ?_⟩
      rw [(canonicalPublic_of_le h2).2]
      have h3 : 1 - θ i + ∑ j ∈ Finset.univ.erase i, (1 - θ j) = ∑ j, (1 - θ j) :=
        Finset.add_sum_erase Finset.univ (fun j => 1 - θ j) (Finset.mem_univ i)
      have h4 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (1 - θ j) :=
        Finset.sum_nonneg fun j _ => sub_nonneg.2 (hθ j).2
      have h5 : ∀ x, Fintype.card ι * s ≤ cautiousScore ι s i x +
          othersScore (cautiousScore ι s) θ i ↔ s + ∑ j ∈ Finset.univ.erase i, (1 - θ j) ≤ x := by
        intro x
        have h6 := othersScore_add (cautiousScore ι s) θ i
        rw [hsum, ← h3] at h6
        have h7 : cautiousScore ι s i x = cautiousScore ι s i (θ i) + (x - θ i) := by
          simp only [cautiousScore]; ring
        rw [h7]
        constructor <;> intro h8 <;> linarith
      have h8 : θ i ≤ 1 := (hθ i).2
      exact IsLeast.csInf_eq ⟨⟨⟨by positivity, by linarith⟩, (h5 _).2 le_rfl⟩,
        fun x hx => (h5 x).1 hx.2⟩
    · have h2 : ∑ i, cautiousScore ι s i (θ i) < Fintype.card ι * s := by rw [hsum]; linarith
      exact ⟨(canonicalPublic_q_iff (lo := fun _ => 0) (hi := fun _ => 1)).2.2 h2, fun i =>
        (canonicalPublic_of_lt h2).2⟩
  have hpay : ∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ → ∑ i, (1 - θ i) ≤ 1 - s →
      ∑ i, M.t θ i = Fintype.card ι * s + (Fintype.card ι - 1) * ∑ i, (1 - θ i) := by
    intro θ hθ h
    have h3 : ∀ i, M.t θ i = s + (∑ j, (1 - θ j) - (1 - θ i)) := fun i => by
      rw [((hform θ hθ).1 h).2 i, ← Finset.add_sum_erase Finset.univ (fun j => 1 - θ j)
        (Finset.mem_univ i)]
      ring
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hupd : ∀ (i : ι) (x : ℝ), ∑ j, (1 - Function.update (fun _ : ι => (1 : ℝ)) i x j) =
      1 - x := fun i x => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj, sub_self])
      fun h => absurd (Finset.mem_univ i) h, Function.update_self]
  have hone : IsTypeProfile (fun _ : ι => (0 : ℝ)) (fun _ => 1) fun _ => 1 := fun _ =>
    ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨_, hψ, fun θ _ => by subst hM; exact ⟨rfl, fun _ => rfl⟩⟩, hform, fun θ hθ => ?_, ?_,
    fun i => ⟨fun _ => 1, hone, ?_, ?_⟩⟩
  · rcases le_or_gt (∑ i, (1 - θ i)) (1 - s) with h | h
    · rw [hpay θ hθ h, ((hform θ hθ).1 h).1, mul_one]
      have : 0 ≤ ∑ i, (1 - θ i) := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hθ j).2
      exact le_add_of_nonneg_right (mul_nonneg (by linarith) this)
    · rw [((hform θ hθ).2 h).1]
      simp only [((hform θ hθ).2 h).2, Finset.sum_const_zero, mul_zero, le_refl]
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    have hp := isTypeProfile_update hone (i := i) (x := s) ⟨h0.le, h1.le⟩
    refine ⟨_, hp, ?_⟩
    rw [hpay _ hp (hupd i s).le, ((hform _ hp).1 (hupd i s).le).1, hupd, mul_one]
    exact lt_add_of_pos_right _ (mul_pos (by linarith) (by linarith))
  · exact ((hform _ (isTypeProfile_update hone ⟨le_rfl, zero_le_one⟩)).2
      (by rw [hupd]; linarith)).1
  · exact ((hform _ (isTypeProfile_update hone ⟨zero_le_one, le_rfl⟩)).1
      (by rw [hupd]; linarith)).1

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bilateral trade: dominant strategies and ex post individual rationality

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 4.4.1 and 4.4.2 (pp. 90-91).

* The mechanisms are those of Definition 3.9, `BayesianExamples.TradeMechanism`: the trading rule
  `q`, the seller's receipt `tS`, the buyer's payment `tB`. Agent `0` is the seller, agent `1` the
  buyer; the types lie in `[lo 0, hi 0]` and `[lo 1, hi 1]`. In the setup of Chapter 4 the seller
  has the allocation `-q` and the payment `-tS` (`TradeMechanism.toDirect`), so that her utility is
  measured from the value of keeping the good.
* `isDSIC_trade_iff`, `isExPostIR_trade_iff`, `isBalanced_trade_iff`: the three requirements in the
  notation of the book. `isDSIC_iff_isDominant`, `isExPostIR_iff_trade`: they are the conditions
  used in Chapter 3 for types with densities, and they imply the Bayesian ones
  (`claim_4_4_bayesian`).
* `proposition_4_9`, `proposition_4_10`; `claim_4_4_random_rules`: dominant strategy incentive
  compatibility for random trading rules.
* `claim_4_4_revelation`: the revelation principle for bilateral trade.
-/

namespace Borgers.DominantExamples

open MeasureTheory
open Borgers.BayesianExamples (TradeMechanism MixedStrategies)
open MWG.MechanismDesign (TypeDensity)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-! ### The three requirements -/

theorem trade_isTypeProfile {θ : Fin 2 → ℝ} : IsTypeProfile lo hi θ ↔
    θ 0 ∈ Set.Icc (lo 0) (hi 0) ∧ θ 1 ∈ Set.Icc (lo 1) (hi 1) := Fin.forall_fin_two

theorem trade_isTypeProfile_mk {s b : ℝ} : IsTypeProfile lo hi ![s, b] ↔
    s ∈ Set.Icc (lo 0) (hi 0) ∧ b ∈ Set.Icc (lo 1) (hi 1) := by
  rw [trade_isTypeProfile]; simp

theorem trade_eta (θ : Fin 2 → ℝ) : ![θ 0, θ 1] = θ := by
  funext j; fin_cases j <;> rfl

/-- The trading rule is deterministic, as in Definition 3.9 (Börgers, pp. 63, 90). -/
def IsDeterministicTrade (lo hi : Fin 2 → ℝ) (M : TradeMechanism) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → M.q θ = 0 ∨ M.q θ = 1

/-- The values of the trading rule are probabilities. -/
def IsRandomTrade (lo hi : Fin 2 → ℝ) (M : TradeMechanism) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → M.q θ ∈ Set.Icc (0 : ℝ) 1

theorem IsDeterministicTrade.isRandomTrade (h : IsDeterministicTrade lo hi M) :
    IsRandomTrade lo hi M := fun θ hθ => by rcases h θ hθ with h | h <;> rw [h] <;> simp

/-- The utilities at the types `θ` (Börgers, p. 90): `t_S + (1 - q) θ_S` for the seller, from which
the value `θ_S` of keeping the good is subtracted, and `θ_B q - t_B` for the buyer. -/
theorem trade_expostUtility (M : TradeMechanism) (θ : Fin 2 → ℝ) :
    expostUtility M.toDirect θ 0 = M.tS θ + (1 - M.q θ) * θ 0 - θ 0 ∧
      expostUtility M.toDirect θ 1 = θ 1 * M.q θ - M.tB θ := by
  constructor
  · simp only [expostUtility, TradeMechanism.toDirect, BayesianExamples.tradeAlloc,
      Matrix.cons_val_zero]
    ring
  · simp [expostUtility, TradeMechanism.toDirect, BayesianExamples.tradeAlloc]

/-- Definition 4.1 for bilateral trade: for every type of the buyer the seller cannot gain by a
false report, and for every type of the seller the buyer cannot. -/
theorem isDSIC_trade_iff : IsDSIC lo hi M.toDirect ↔
    (∀ b ∈ Set.Icc (lo 1) (hi 1), ∀ x ∈ Set.Icc (lo 0) (hi 0), ∀ z ∈ Set.Icc (lo 0) (hi 0),
      M.tS ![z, b] + (1 - M.q ![z, b]) * x ≤ M.tS ![x, b] + (1 - M.q ![x, b]) * x) ∧
    ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ x ∈ Set.Icc (lo 1) (hi 1), ∀ z ∈ Set.Icc (lo 1) (hi 1),
      x * M.q ![s, z] - M.tB ![s, z] ≤ x * M.q ![s, x] - M.tB ![s, x] := by
  have e0 : ∀ (θ : Fin 2 → ℝ) (x z : ℝ), x * M.toDirect.q (Function.update θ 0 z) 0 -
      M.toDirect.t (Function.update θ 0 z) 0 = M.tS ![z, θ 1] - x * M.q ![z, θ 1] :=
    fun θ x z => by
      rw [BayesianExamples.update_zero]
      simp only [TradeMechanism.toDirect, BayesianExamples.tradeAlloc, Matrix.cons_val_zero]
      ring
  have e1 : ∀ (θ : Fin 2 → ℝ) (x z : ℝ), x * M.toDirect.q (Function.update θ 1 z) 1 -
      M.toDirect.t (Function.update θ 1 z) 1 = x * M.q ![θ 0, z] - M.tB ![θ 0, z] :=
    fun θ x z => by
      rw [BayesianExamples.update_one]
      simp [TradeMechanism.toDirect, BayesianExamples.tradeAlloc]
  constructor
  · intro h
    refine ⟨fun b hb x hx z hz => ?_, fun s hs x hx z hz => ?_⟩
    · have := h 0 ![x, b] (trade_isTypeProfile_mk.2 ⟨hx, hb⟩) x hx z hz
      rw [e0, e0] at this
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      linarith
    · have := h 1 ![s, x] (trade_isTypeProfile_mk.2 ⟨hs, hx⟩) x hx z hz
      rw [e1, e1] at this
      simpa using this
  · rintro ⟨h0, h1⟩
    refine Fin.forall_fin_two.2 ⟨fun θ hθ x hx z hz => ?_, fun θ hθ x hx z hz => ?_⟩
    · rw [e0, e0]
      linarith [h0 _ (hθ 1) x hx z hz]
    · rw [e1, e1]
      exact h1 _ (hθ 0) x hx z hz

/-- Definition 4.2 for bilateral trade: at every type vector the seller has at least the utility
`θ_S` of keeping the good, that is `θ_S q ≤ t_S`, and `t_B ≤ θ_B q`. -/
theorem isExPostIR_trade_iff : IsExPostIR lo hi M.toDirect ↔
    ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
      s * M.q ![s, b] ≤ M.tS ![s, b] ∧ M.tB ![s, b] ≤ b * M.q ![s, b] := by
  constructor
  · intro h s hs b hb
    have h1 := h _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    have h2 := h1 0
    have h3 := h1 1
    rw [(trade_expostUtility M _).1] at h2
    rw [(trade_expostUtility M _).2] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2 h3
    constructor <;> linarith
  · intro h θ hθ
    have h1 := h _ (hθ 0) _ (hθ 1)
    rw [trade_eta] at h1
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [(trade_expostUtility M θ).1]; linarith [h1.1]
    · rw [(trade_expostUtility M θ).2]; linarith [h1.2]

/-- Ex post exact budget balance (Börgers, p. 92): `t_B(θ) = t_S(θ)` for all `θ`. -/
theorem isBalanced_trade_iff : IsExactlyBalanced lo hi M.toDirect (fun _ => 0) ↔
    ∀ θ, IsTypeProfile lo hi θ → M.tB θ = M.tS θ := by
  refine forall₂_congr fun θ _ => ?_
  rw [Fin.sum_univ_two]
  simp only [TradeMechanism.toDirect, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linarith

/-- For types with densities on `[lo_i, hi_i]` the condition is the one used in Chapter 3. -/
theorem isDSIC_iff_isDominant (D : Fin 2 → TypeDensity) :
    IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) M.toDirect ↔ M.IsDominant D := by
  rw [isDSIC_trade_iff, TradeMechanism.IsDominant]
  refine and_congr (forall₂_congr fun b _ => forall₂_congr fun x _ => forall₂_congr fun z _ => ?_)
    Iff.rfl
  constructor <;> intro h <;> linarith

theorem isExPostIR_iff_trade (D : Fin 2 → TypeDensity) :
    IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) M.toDirect ↔
      BayesianExamples.TradeMechanism.IsExPostIR D M := by
  refine forall₂_congr fun θ _ => ?_
  rw [Fin.forall_fin_two, (trade_expostUtility M θ).1, (trade_expostUtility M θ).2]
  refine and_congr ?_ Iff.rfl
  constructor <;> intro h <;> linarith

/-- A dominant strategy incentive-compatible and ex post individually rational trade mechanism has
the Bayesian properties of Chapter 3 for all distributions of the types. -/
theorem claim_4_4_bayesian (D : Fin 2 → TypeDensity) (hM : M.IsAdmissible D)
    (hIC : IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) M.toDirect)
    (hIR : IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) M.toDirect) :
    M.IsIC D ∧ M.IsIR D :=
  ⟨((isDSIC_iff_isDominant D).1 hIC).isIC hM, ((isExPostIR_iff_trade D).1 hIR).isIR hM⟩

/-! ### Propositions 4.9 and 4.10 -/

/-- **Proposition 4.9** (Börgers, pp. 90-91; stated there without proof). A direct mechanism with a
deterministic trading rule is dominant strategy incentive-compatible iff for every type `b` of the
buyer there are a cutoff `p` and payments `τ`, `τ'` with `τ' - τ = p` such that sellers below `p`
trade and receive `τ'`, sellers above `p` do not trade and receive `τ`, and seller `p` has one of
the two; and for every type `s` of the seller there are such a cutoff and payments for the buyer,
who trades if his type is above the cutoff. The cutoffs need not be possible types (endnote 3). -/
theorem proposition_4_9 (hq : IsDeterministicTrade lo hi M) : IsDSIC lo hi M.toDirect ↔
    (∀ b ∈ Set.Icc (lo 1) (hi 1), ∃ p τ τ' : ℝ, ∀ s ∈ Set.Icc (lo 0) (hi 0),
      (s < p → M.q ![s, b] = 1 ∧ M.tS ![s, b] = τ') ∧
      (p < s → M.q ![s, b] = 0 ∧ M.tS ![s, b] = τ) ∧
      (s = p → (M.q ![s, b] = 0 ∧ M.tS ![s, b] = τ) ∨ (M.q ![s, b] = 1 ∧ M.tS ![s, b] = τ')) ∧
      τ' - τ = p) ∧
    ∀ s ∈ Set.Icc (lo 0) (hi 0), ∃ p τ τ' : ℝ, ∀ b ∈ Set.Icc (lo 1) (hi 1),
      (b < p → M.q ![s, b] = 0 ∧ M.tB ![s, b] = τ) ∧
      (p < b → M.q ![s, b] = 1 ∧ M.tB ![s, b] = τ') ∧
      (b = p → (M.q ![s, b] = 0 ∧ M.tB ![s, b] = τ) ∨ (M.q ![s, b] = 1 ∧ M.tB ![s, b] = τ')) ∧
      τ' - τ = p := by
  rw [isDSIC_trade_iff]
  refine and_congr (forall₂_congr fun b hb => ?_) (forall₂_congr fun s hs => ?_)
  · have h1 := isIC_iff_threshold (a := lo 0) (b := hi 0)
      (S := ⟨fun s => 1 - M.q ![s, b], fun s => -M.tS ![s, b]⟩) fun x hx => by
        rcases hq _ (trade_isTypeProfile_mk.2 ⟨hx, hb⟩) with h | h <;> simp [h]
    have h2 : (⟨fun s => 1 - M.q ![s, b], fun s => -M.tS ![s, b]⟩ :
        Screening.DirectMechanism).IsIC (Set.Icc (lo 0) (hi 0)) ↔
        ∀ x ∈ Set.Icc (lo 0) (hi 0), ∀ z ∈ Set.Icc (lo 0) (hi 0),
          M.tS ![z, b] + (1 - M.q ![z, b]) * x ≤ M.tS ![x, b] + (1 - M.q ![x, b]) * x := by
      refine forall₂_congr fun x _ => forall₂_congr fun z _ => ?_
      simp only [Screening.DirectMechanism.payoff]
      constructor <;> intro h <;> linarith
    rw [← h2, h1]
    constructor
    · rintro ⟨p, τ₀, τ₁, h3, h4, h5, h6⟩
      refine ⟨p, -τ₁, -τ₀, fun s hs => ⟨fun h => ?_, fun h => ?_, fun h => ?_, by linarith⟩⟩
      · obtain ⟨h7, h8⟩ := h3 s hs h
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨h7, h8⟩ := h4 s hs h
        exact ⟨by linarith, by linarith⟩
      · rcases h5 s hs h with ⟨h7, h8⟩ | ⟨h7, h8⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    · rintro ⟨p, τ, τ', h⟩
      refine ⟨p, -τ', -τ' + p, fun s hs h' => ?_, fun s hs h' => ?_, fun s hs h' => ?_, by ring⟩
      · obtain ⟨h7, h8⟩ := (h s hs).1 h'
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨h7, h8⟩ := (h s hs).2.1 h'
        exact ⟨by linarith, by linarith [(h s hs).2.2.2]⟩
      · rcases (h s hs).2.2.1 h' with ⟨h7, h8⟩ | ⟨h7, h8⟩
        · exact Or.inr ⟨by linarith, by linarith [(h s hs).2.2.2]⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
  · have h1 := isIC_iff_threshold (a := lo 1) (b := hi 1)
      (S := ⟨fun b => M.q ![s, b], fun b => M.tB ![s, b]⟩) fun x hx =>
        hq _ (trade_isTypeProfile_mk.2 ⟨hs, hx⟩)
    refine Iff.trans Iff.rfl (h1.trans ?_)
    constructor
    · rintro ⟨p, τ₀, τ₁, h3, h4, h5, h6⟩
      exact ⟨p, τ₀, τ₁, fun b hb => ⟨h3 b hb, h4 b hb, h5 b hb, h6⟩⟩
    · rintro ⟨p, τ, τ', h⟩
      refine ⟨p, τ, τ + p, fun b hb => (h b hb).1, fun b hb h' => ?_, fun b hb h' => ?_, by ring⟩
      · obtain ⟨h7, h8⟩ := (h b hb).2.1 h'
        exact ⟨h7, by linarith [(h b hb).2.2.2]⟩
      · exact ((h b hb).2.2.1 h').imp id fun h7 => ⟨h7.1, by linarith [(h b hb).2.2.2, h7.2]⟩

/-- **Proposition 4.10** (Börgers, p. 91; stated there without proof). A dominant strategy
incentive-compatible direct mechanism is ex post individually rational iff the highest type of the
seller and the lowest type of the buyer participate: `t_S(hi_S, θ_B) ≥ hi_S q(hi_S, θ_B)` for every
`θ_B` and `t_B(θ_S, lo_B) ≤ lo_B q(θ_S, lo_B)` for every `θ_S`. The trading rule may be random. -/
theorem proposition_4_10 (hl : ∀ i, lo i ≤ hi i) (hq : IsRandomTrade lo hi M)
    (h : IsDSIC lo hi M.toDirect) : IsExPostIR lo hi M.toDirect ↔
      (∀ b ∈ Set.Icc (lo 1) (hi 1), hi 0 * M.q ![hi 0, b] ≤ M.tS ![hi 0, b]) ∧
        ∀ s ∈ Set.Icc (lo 0) (hi 0), M.tB ![s, lo 1] ≤ lo 1 * M.q ![s, lo 1] := by
  rw [isExPostIR_trade_iff]
  refine ⟨fun h' => ⟨fun b hb => (h' _ ⟨hl 0, le_rfl⟩ b hb).1,
    fun s hs => (h' s hs _ ⟨le_rfl, hl 1⟩).2⟩, fun h' s hs b hb => ?_⟩
  obtain ⟨h0, h1⟩ := isDSIC_trade_iff.1 h
  have h2 := h0 b hb s hs _ ⟨hl 0, le_rfl⟩
  have h3 := h1 s hs b hb _ ⟨le_rfl, hl 1⟩
  have h4 := mul_nonneg (sub_nonneg.2 hs.2)
    (hq _ (trade_isTypeProfile_mk.2 ⟨⟨hl 0, le_rfl⟩, hb⟩)).1
  have h5 := mul_nonneg (sub_nonneg.2 hb.1)
    (hq _ (trade_isTypeProfile_mk.2 ⟨hs, ⟨le_rfl, hl 1⟩⟩)).1
  have h6 := h'.1 b hb
  have h7 := h'.2 s hs
  constructor <;> linarith

/-- Dominant strategy incentive compatibility for random trading rules, the counterpart of
Proposition 4.2: the probability of trade is decreasing in the seller's type and increasing in the
buyer's type, and the utilities are integrals of the probabilities of trade. -/
theorem claim_4_4_random_rules (hl : ∀ i, lo i ≤ hi i) : IsDSIC lo hi M.toDirect ↔
    (∀ b ∈ Set.Icc (lo 1) (hi 1), AntitoneOn (fun s => M.q ![s, b]) (Set.Icc (lo 0) (hi 0)) ∧
      ∀ s ∈ Set.Icc (lo 0) (hi 0), M.tS ![s, b] - s * M.q ![s, b] =
        M.tS ![hi 0, b] - hi 0 * M.q ![hi 0, b] + ∫ x in s..hi 0, M.q ![x, b]) ∧
    ∀ s ∈ Set.Icc (lo 0) (hi 0), MonotoneOn (fun b => M.q ![s, b]) (Set.Icc (lo 1) (hi 1)) ∧
      ∀ b ∈ Set.Icc (lo 1) (hi 1), b * M.q ![s, b] - M.tB ![s, b] =
        lo 1 * M.q ![s, lo 1] - M.tB ![s, lo 1] + ∫ x in lo 1..b, M.q ![s, x] := by
  rw [isDSIC_trade_iff]
  refine and_congr (forall₂_congr fun b _ => ?_) (forall₂_congr fun s _ =>
    Screening.DirectMechanism.isIC_iff_payoff (K := ⟨fun b => M.q ![s, b], fun b => M.tB ![s, b]⟩))
  have h1 := BayesianExamples.single_seller_isIC_iff (Q := fun s => M.q ![s, b])
    (T := fun s => M.tS ![s, b]) (hl 0)
  refine Iff.trans (forall₂_congr fun x _ => forall₂_congr fun z _ => ?_) (h1.trans ?_)
  · constructor <;> intro h <;> linarith
  · refine and_congr_right fun hQ => forall₂_congr fun x hx => ?_
    have h2 : IntervalIntegrable (fun s => M.q ![s, b]) volume x (hi 0) :=
      (hQ.mono (Set.uIcc_subset_Icc hx ⟨hl 0, le_rfl⟩)).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith

/-! ### The revelation principle -/

variable {S Ω : Fin 2 → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **The revelation principle for bilateral trade** (Börgers, p. 90), a case of Proposition 4.1.
Let `Γ` be a mechanism with arbitrary strategies in which trade has a probability and the seller
gives up what the buyer gets, and let `σ` be dominant strategies. There is a direct trade mechanism
with the same expected outcome at every type vector in which truth telling is a dominant strategy;
it inherits individual rationality and exact budget balance from `Γ`. -/
theorem claim_4_4_revelation {Γ : Krishna.MechanismDesign.Mechanism S} {σ : MixedStrategies S Ω}
    (hr : IsIntegrablePlay lo hi Γ σ) (h : IsDominantPlay lo hi Γ σ)
    (hΓ : ∀ s, Γ.alloc s 0 = -Γ.alloc s 1) (hΓ' : ∀ s, Γ.alloc s 1 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ M : TradeMechanism, IsDSIC lo hi M.toDirect ∧ IsRandomTrade lo hi M ∧
      (∀ θ, M.q θ = ∫ ω, Γ.alloc (σ.profile θ ω) 1 ∂σ.devices) ∧
      (∀ θ, M.tS θ = -∫ ω, Γ.pay (σ.profile θ ω) 0 ∂σ.devices) ∧
      (∀ θ, M.tB θ = ∫ ω, Γ.pay (σ.profile θ ω) 1 ∂σ.devices) ∧
      (IsParticipationDominant lo hi Γ σ → IsExPostIR lo hi M.toDirect) ∧
      ((∀ s, Γ.pay s 0 + Γ.pay s 1 = 0) →
        IsExactlyBalanced lo hi M.toDirect fun _ => 0) := by
  have := σ.isProbabilityMeasure_devices
  obtain ⟨K, h1, h2, h3, h4⟩ := proposition_4_1_general hr h
  set M : TradeMechanism := ⟨fun θ => K.q θ 1, fun θ => -K.t θ 0, fun θ => K.t θ 1⟩ with hM
  have e : M.toDirect = K := by
    have e1 : M.toDirect.q = K.q := by
      funext θ j
      fin_cases j
      · simp only [hM, TradeMechanism.toDirect, BayesianExamples.tradeAlloc, Fin.zero_eta,
          Matrix.cons_val_zero, h2, hΓ, integral_neg]
      · rfl
    have e2 : M.toDirect.t = K.t := by
      funext θ j
      fin_cases j <;> simp [hM, TradeMechanism.toDirect]
    cases K
    simp only [TradeMechanism.toDirect] at e1 e2 ⊢
    rw [e1, e2]
  refine ⟨M, by rw [e]; exact h1, fun θ hθ => ?_, fun θ => h2 θ 1, fun θ => ?_, fun θ => h3 θ 1,
    by rw [e]; exact h4, fun hb => isBalanced_trade_iff.2 fun θ _ => ?_⟩
  · change K.q θ 1 ∈ _
    rw [h2]
    refine ⟨integral_nonneg fun ω => (hΓ' _).1, ?_⟩
    have := integral_mono (hr.alloc θ hθ 1) (integrable_const (1 : ℝ)) fun ω => (hΓ' _).2
    simpa using this
  · change -K.t θ 0 = _
    rw [h3]
  · change K.t θ 1 = -K.t θ 0
    rw [h3, h3, ← integral_neg]
    exact congrArg _ (funext fun ω => by linarith [hb (σ.profile θ ω)])

/-- The mechanism in which both traders say whether they accept the price `p`; the good is traded
at the price `p` if both accept. -/
noncomputable def acceptPrice (p : ℝ) :
    Krishna.MechanismDesign.Mechanism fun _ : Fin 2 => Bool where
  alloc s := if s 0 = true ∧ s 1 = true then ![-1, 1] else 0
  pay s := if s 0 = true ∧ s 1 = true then ![-p, p] else 0

/-- The strategies of the traders in `acceptPrice`: the seller accepts prices of at least her type,
the buyer prices of at most his type. -/
noncomputable def acceptStrategies (p : ℝ) :
    MixedStrategies (fun _ : Fin 2 => Bool) fun _ => Unit where
  P _ := Measure.dirac ()
  prob _ := inferInstance
  play i x _ := if i = 0 then decide (x ≤ p) else decide (p ≤ x)

/-- An instance of the assumptions of `claim_4_4_revelation`. -/
theorem acceptPrice_dominant (lo hi : Fin 2 → ℝ) (p : ℝ) :
    IsIntegrablePlay lo hi (acceptPrice p) (acceptStrategies p) ∧
      IsDominantPlay lo hi (acceptPrice p) (acceptStrategies p) ∧
      IsParticipationDominant lo hi (acceptPrice p) (acceptStrategies p) ∧
      (∀ s, (acceptPrice p).alloc s 0 = -(acceptPrice p).alloc s 1) ∧
      (∀ s, (acceptPrice p).alloc s 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ s, (acceptPrice p).pay s 0 + (acceptPrice p).pay s 1 = 0 := by
  have := (acceptStrategies p).prob
  have := (acceptStrategies p).isProbabilityMeasure_devices
  have key : ∀ i x (s : Fin 2 → Bool) (a : Bool),
      strategyPayoff (acceptPrice p) i x (Function.update s i a) ≤
        strategyPayoff (acceptPrice p) i x
          (Function.update s i ((acceptStrategies p).play i x ())) ∧
      0 ≤ strategyPayoff (acceptPrice p) i x
          (Function.update s i ((acceptStrategies p).play i x ())) := by
    refine Fin.forall_fin_two.2 ⟨fun x s a => ?_, fun x s a => ?_⟩
    · rcases le_or_gt x p with h | h
      · cases a <;> cases h1 : s 1 <;>
          simp [strategyPayoff, acceptPrice, acceptStrategies, h1, h]
      · cases a <;> cases h1 : s 1 <;>
          simp [strategyPayoff, acceptPrice, acceptStrategies, h1, h.not_ge]
        linarith
    · rcases le_or_gt p x with h | h
      · cases a <;> cases h1 : s 0 <;>
          simp [strategyPayoff, acceptPrice, acceptStrategies, h1, h]
      · cases a <;> cases h1 : s 0 <;>
          simp [strategyPayoff, acceptPrice, acceptStrategies, h1, h.not_ge]
        linarith
  refine ⟨⟨fun _ _ _ => Integrable.of_finite, fun _ _ _ => Integrable.of_finite⟩,
    fun i x _ s a => ?_, fun i x _ s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · change _ ≤ ∫ ω, _ ∂Measure.dirac ()
    rw [integral_dirac]
    exact (key i x s a).1
  · change 0 ≤ ∫ ω, _ ∂Measure.dirac ()
    rw [integral_dirac]
    exact (key i x s true).2
  · by_cases h : s 0 = true ∧ s 1 = true <;> simp [acceptPrice, h]
  · by_cases h : s 0 = true ∧ s 1 = true <;> simp [acceptPrice, h]
  · by_cases h : s 0 = true ∧ s 1 = true <;> simp [acceptPrice, h]

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Canonical mechanisms for bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.4.3 (pp. 91-92).

* `IsCanonicalTrade` (Definition 4.5); `canonicalTrade` is the canonical mechanism for given
  functions `ψ_S`, `ψ_B`: the maximum and the minimum of the definition exist
  (`canonicalTrade_spec`) and determine the mechanism (`claim_4_4_canonical_unique`).
* `proposition_4_11`: a canonical mechanism is dominant strategy incentive-compatible and ex post
  individually rational, the highest type of the seller has the utility `hi_S`, the lowest type of
  the buyer the utility zero.
* Canonical mechanisms among those of Chapter 3 (p. 91): the pivot mechanism
  (`claim_4_4_canonical_pivot`, `tradePivot_transfers`), a second-best mechanism
  (`claim_4_4_canonical_second_best`) and a profit-maximising
  mechanism (`claim_4_4_canonical_profit`), for continuous densities.
* `gapTrade s`: with types in `[0, 1]`, trade iff `θ_B - θ_S ≥ s`. For uniform types it is a second
  best if `s = 1/4` and maximises profit if `s = 1/2` (`claim_4_4_gapTrade_uniform`).
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter
open Borgers.BayesianExamples (TradeMechanism prior IsProfile discountedTrade virtualGain
  profitTrade Assumption33 uniformTrade tradePivot efficientTrade)
open MWG.MechanismDesign (TypeDensity)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-! ### Definition 4.5 -/

/-- The formulas of Definition 4.5 (Börgers, p. 92) for the functions `ψ 0 = ψ_S`, `ψ 1 = ψ_B`. -/
structure HasCanonicalForm (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) (M : TradeMechanism) : Prop where
  trade : ∀ θ, IsTypeProfile lo hi θ → ψ 0 (θ 0) ≤ ψ 1 (θ 1) → M.q θ = 1 ∧
    IsGreatest {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 (θ 1)} (M.tS θ) ∧
    IsLeast {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 (θ 0) ≤ ψ 1 x} (M.tB θ)
  no_trade : ∀ θ, IsTypeProfile lo hi θ → ψ 1 (θ 1) < ψ 0 (θ 0) →
    M.q θ = 0 ∧ M.tS θ = 0 ∧ M.tB θ = 0

/-- The conditions of Definition 4.5 on the functions `ψ_S`, `ψ_B`: they are strictly increasing and
continuous on the type intervals. -/
def IsCanonicalPair (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) : Prop :=
  ∀ i, StrictMonoOn (ψ i) (Set.Icc (lo i) (hi i)) ∧ ContinuousOn (ψ i) (Set.Icc (lo i) (hi i))

/-- **Definition 4.5** (Börgers, p. 92). The mechanism is canonical: for strictly increasing and
continuous functions `ψ_S`, `ψ_B` there is trade iff `ψ_B(θ_B) ≥ ψ_S(θ_S)`; if there is trade, the
seller receives the highest of her types, and the buyer pays the lowest of his types, at which there
would still be trade; without trade there are no transfers. -/
def IsCanonicalTrade (lo hi : Fin 2 → ℝ) (M : TradeMechanism) : Prop :=
  ∃ ψ, IsCanonicalPair lo hi ψ ∧ HasCanonicalForm lo hi ψ M

/-- A canonical mechanism is determined by the functions `ψ_S`, `ψ_B`. -/
theorem claim_4_4_canonical_unique {ψ : Fin 2 → ℝ → ℝ} {M' : TradeMechanism}
    (h : HasCanonicalForm lo hi ψ M) (h' : HasCanonicalForm lo hi ψ M') {θ : Fin 2 → ℝ}
    (hθ : IsTypeProfile lo hi θ) : M.q θ = M'.q θ ∧ M.tS θ = M'.tS θ ∧ M.tB θ = M'.tB θ := by
  rcases le_or_gt (ψ 0 (θ 0)) (ψ 1 (θ 1)) with h1 | h1
  · obtain ⟨a1, a2, a3⟩ := h.trade θ hθ h1
    obtain ⟨b1, b2, b3⟩ := h'.trade θ hθ h1
    exact ⟨a1.trans b1.symm, a2.unique b2, a3.unique b3⟩
  · obtain ⟨a1, a2, a3⟩ := h.no_trade θ hθ h1
    obtain ⟨b1, b2, b3⟩ := h'.no_trade θ hθ h1
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

/-- A real number is moved to the nearest type of agent `i`. -/
noncomputable def nearType (lo hi : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) : ℝ := max (lo i) (min (hi i) x)

theorem nearType_of_mem {i : Fin 2} {x : ℝ} (h : x ∈ Set.Icc (lo i) (hi i)) :
    nearType lo hi i x = x := by
  rw [nearType, min_eq_right h.2, max_eq_right h.1]

theorem nearType_mem (hl : ∀ i, lo i ≤ hi i) (i : Fin 2) (x : ℝ) :
    nearType lo hi i x ∈ Set.Icc (lo i) (hi i) :=
  ⟨le_max_left _ _, max_le (hl i) (min_le_left _ _)⟩

theorem nearType_mono (lo hi : Fin 2 → ℝ) (i : Fin 2) : Monotone (nearType lo hi i) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

/-- The price for the seller in a canonical mechanism if the buyer has type `y`. The lowest type is
included for the case that there is no trade. -/
noncomputable def canonicalReceipt (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ (x = lo 0 ∨ ψ 0 x ≤ ψ 1 (nearType lo hi 1 y))}

/-- The price for the buyer in a canonical mechanism if the seller has type `y`. The highest type is
included for the case that there is no trade. -/
noncomputable def canonicalPayment (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ (x = hi 1 ∨ ψ 0 (nearType lo hi 0 y) ≤ ψ 1 x)}

/-- The pairs of types that trade in the canonical mechanism. -/
def canonicalTradeSet (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {θ | ψ 0 (nearType lo hi 0 (θ 0)) ≤ ψ 1 (nearType lo hi 1 (θ 1))}

/-- The canonical mechanism for the functions `ψ_S`, `ψ_B`, defined for all pairs of reports. -/
noncomputable def canonicalTrade (lo hi : Fin 2 → ℝ) (ψ : Fin 2 → ℝ → ℝ) : TradeMechanism where
  q := (canonicalTradeSet lo hi ψ).indicator 1
  tS := (canonicalTradeSet lo hi ψ).indicator fun θ => canonicalReceipt lo hi ψ (θ 1)
  tB := (canonicalTradeSet lo hi ψ).indicator fun θ => canonicalPayment lo hi ψ (θ 0)

theorem canonicalTradeSet_iff {ψ : Fin 2 → ℝ → ℝ} {θ : Fin 2 → ℝ} (hθ : IsTypeProfile lo hi θ) :
    θ ∈ canonicalTradeSet lo hi ψ ↔ ψ 0 (θ 0) ≤ ψ 1 (θ 1) := by
  rw [canonicalTradeSet, Set.mem_ofPred_eq, nearType_of_mem (hθ 0), nearType_of_mem (hθ 1)]

theorem canonicalTrade_of_mem {ψ : Fin 2 → ℝ → ℝ} {θ : Fin 2 → ℝ}
    (h : θ ∈ canonicalTradeSet lo hi ψ) : (canonicalTrade lo hi ψ).q θ = 1 ∧
      (canonicalTrade lo hi ψ).tS θ = canonicalReceipt lo hi ψ (θ 1) ∧
      (canonicalTrade lo hi ψ).tB θ = canonicalPayment lo hi ψ (θ 0) :=
  ⟨Set.indicator_of_mem h _,
    Set.indicator_of_mem h fun θ : Fin 2 → ℝ => canonicalReceipt lo hi ψ (θ 1),
    Set.indicator_of_mem h fun θ : Fin 2 → ℝ => canonicalPayment lo hi ψ (θ 0)⟩

theorem canonicalTrade_of_notMem {ψ : Fin 2 → ℝ → ℝ} {θ : Fin 2 → ℝ}
    (h : θ ∉ canonicalTradeSet lo hi ψ) : (canonicalTrade lo hi ψ).q θ = 0 ∧
      (canonicalTrade lo hi ψ).tS θ = 0 ∧ (canonicalTrade lo hi ψ).tB θ = 0 :=
  ⟨Set.indicator_of_notMem h _,
    Set.indicator_of_notMem h fun θ : Fin 2 → ℝ => canonicalReceipt lo hi ψ (θ 1),
    Set.indicator_of_notMem h fun θ : Fin 2 → ℝ => canonicalPayment lo hi ψ (θ 0)⟩

/-- The maximum and the minimum in Definition 4.5 exist, because the functions are continuous. So
there is a canonical mechanism for every pair of functions. -/
theorem canonicalTrade_spec {ψ : Fin 2 → ℝ → ℝ}
    (hψ : ∀ i, ContinuousOn (ψ i) (Set.Icc (lo i) (hi i))) :
    HasCanonicalForm lo hi ψ (canonicalTrade lo hi ψ) := by
  refine ⟨fun θ hθ h => ?_, fun θ hθ h => ?_⟩
  · have hmem := (canonicalTradeSet_iff hθ).2 h
    refine ⟨Set.indicator_of_mem hmem _, ?_, ?_⟩
    · have e : {x | x ∈ Set.Icc (lo 0) (hi 0) ∧
          (x = lo 0 ∨ ψ 0 x ≤ ψ 1 (nearType lo hi 1 (θ 1)))} =
          {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ (x = lo 0 ∨ ψ 0 x ≤ ψ 1 (θ 1))} := by
        rw [nearType_of_mem (hθ 1)]
      have hc : IsCompact {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 (θ 1)} :=
        isCompact_Icc.of_isClosed_subset
          ((hψ 0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun x hx => hx.1
      have hg := hc.isGreatest_sSup ⟨θ 0, hθ 0, h⟩
      have hg' : IsGreatest {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ (x = lo 0 ∨ ψ 0 x ≤ ψ 1 (θ 1))}
          (sSup {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 (θ 1)}) := by
        refine ⟨⟨hg.1.1, Or.inr hg.1.2⟩, ?_⟩
        rintro x ⟨hx, hx' | hx'⟩
        · rw [hx']; exact hg.1.1.1
        · exact hg.2 ⟨hx, hx'⟩
      have : (canonicalTrade lo hi ψ).tS θ =
          sSup {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 (θ 1)} := by
        rw [(canonicalTrade_of_mem hmem).2.1, canonicalReceipt, e, hg'.csSup_eq]
      rw [this]
      exact hg
    · have e : {x | x ∈ Set.Icc (lo 1) (hi 1) ∧
          (x = hi 1 ∨ ψ 0 (nearType lo hi 0 (θ 0)) ≤ ψ 1 x)} =
          {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ (x = hi 1 ∨ ψ 0 (θ 0) ≤ ψ 1 x)} := by
        rw [nearType_of_mem (hθ 0)]
      have hc : IsCompact {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 (θ 0) ≤ ψ 1 x} :=
        isCompact_Icc.of_isClosed_subset
          ((hψ 1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun x hx => hx.1
      have hg := hc.isLeast_sInf ⟨θ 1, hθ 1, h⟩
      have hg' : IsLeast {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ (x = hi 1 ∨ ψ 0 (θ 0) ≤ ψ 1 x)}
          (sInf {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 (θ 0) ≤ ψ 1 x}) := by
        refine ⟨⟨hg.1.1, Or.inr hg.1.2⟩, ?_⟩
        rintro x ⟨hx, hx' | hx'⟩
        · rw [hx']; exact hg.1.1.2
        · exact hg.2 ⟨hx, hx'⟩
      have : (canonicalTrade lo hi ψ).tB θ =
          sInf {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 (θ 0) ≤ ψ 1 x} := by
        rw [(canonicalTrade_of_mem hmem).2.2, canonicalPayment, e, hg'.csInf_eq]
      rw [this]
      exact hg
  · have hmem : θ ∉ canonicalTradeSet lo hi ψ := by
      rw [canonicalTradeSet_iff hθ]; exact h.not_ge
    exact canonicalTrade_of_notMem hmem

theorem canonicalTrade_isCanonical {ψ : Fin 2 → ℝ → ℝ} (hψ : IsCanonicalPair lo hi ψ) :
    IsCanonicalTrade lo hi (canonicalTrade lo hi ψ) :=
  ⟨ψ, hψ, canonicalTrade_spec fun i => (hψ i).2⟩

theorem HasCanonicalForm.isDeterministic {ψ : Fin 2 → ℝ → ℝ} (h : HasCanonicalForm lo hi ψ M) :
    IsDeterministicTrade lo hi M := fun θ hθ => by
  rcases le_or_gt (ψ 0 (θ 0)) (ψ 1 (θ 1)) with h1 | h1
  · exact Or.inr (h.trade θ hθ h1).1
  · exact Or.inl (h.no_trade θ hθ h1).1

/-! ### Proposition 4.11 -/

/-- **Proposition 4.11** (Börgers, p. 92; stated there without proof). Every canonical mechanism is
dominant strategy incentive-compatible and ex post individually rational. Moreover
`u_S(hi_S, θ_B) = hi_S` for every type `θ_B` of the buyer and `u_B(θ_S, lo_B) = 0` for every type
`θ_S` of the seller. -/
theorem proposition_4_11 (hl : ∀ i, lo i ≤ hi i) (h : IsCanonicalTrade lo hi M) :
    IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧
      (∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.tS ![hi 0, b] + (1 - M.q ![hi 0, b]) * hi 0 = hi 0) ∧
      ∀ s ∈ Set.Icc (lo 0) (hi 0), lo 1 * M.q ![s, lo 1] - M.tB ![s, lo 1] = 0 := by
  obtain ⟨ψ, hψ, h⟩ := h
  have h1 : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), ψ 0 s ≤ ψ 1 b →
      M.q ![s, b] = 1 ∧
      IsGreatest {x | x ∈ Set.Icc (lo 0) (hi 0) ∧ ψ 0 x ≤ ψ 1 b} (M.tS ![s, b]) ∧
      IsLeast {x | x ∈ Set.Icc (lo 1) (hi 1) ∧ ψ 0 s ≤ ψ 1 x} (M.tB ![s, b]) :=
    fun s hs b hb => h.trade ![s, b] (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
  have h2 : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), ψ 1 b < ψ 0 s →
      M.q ![s, b] = 0 ∧ M.tS ![s, b] = 0 ∧ M.tB ![s, b] = 0 :=
    fun s hs b hb => h.no_trade ![s, b] (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
  have hir : IsExPostIR lo hi M.toDirect := by
    refine isExPostIR_trade_iff.2 fun s hs b hb => ?_
    rcases le_or_gt (ψ 0 s) (ψ 1 b) with h' | h'
    · obtain ⟨a1, a2, a3⟩ := h1 s hs b hb h'
      rw [a1, mul_one, mul_one]
      exact ⟨a2.2 ⟨hs, h'⟩, a3.2 ⟨hb, h'⟩⟩
    · obtain ⟨a1, a2, a3⟩ := h2 s hs b hb h'
      simp [a1, a2, a3]
  refine ⟨isDSIC_trade_iff.2 ⟨fun b hb x hx z hz => ?_, fun s hs x hx z hz => ?_⟩, hir,
    fun b hb => ?_, fun s hs => ?_⟩
  · have hx0 := (isExPostIR_trade_iff.1 hir x hx b hb).1
    rcases le_or_gt (ψ 0 z) (ψ 1 b) with hz' | hz'
    · obtain ⟨a1, a2, -⟩ := h1 z hz b hb hz'
      rw [a1]
      rcases le_or_gt (ψ 0 x) (ψ 1 b) with hx' | hx'
      · obtain ⟨b1, b2, -⟩ := h1 x hx b hb hx'
        rw [b1, a2.unique b2]
      · have : M.tS ![z, b] < x := by
          by_contra hcon
          have := (hψ 0).1.monotoneOn hx a2.1.1 (not_lt.1 hcon)
          linarith [a2.1.2]
        linarith
    · obtain ⟨a1, a2, -⟩ := h2 z hz b hb hz'
      rw [a1, a2]
      linarith
  · have hx0 := (isExPostIR_trade_iff.1 hir s hs x hx).2
    rcases le_or_gt (ψ 0 s) (ψ 1 z) with hz' | hz'
    · obtain ⟨a1, -, a2⟩ := h1 s hs z hz hz'
      rw [a1]
      rcases le_or_gt (ψ 0 s) (ψ 1 x) with hx' | hx'
      · obtain ⟨b1, -, b2⟩ := h1 s hs x hx hx'
        rw [b1, a2.unique b2]
      · have : x < M.tB ![s, z] := by
          by_contra hcon
          have := (hψ 1).1.monotoneOn a2.1.1 hx (not_lt.1 hcon)
          linarith [a2.1.2]
        linarith
    · obtain ⟨a1, -, a2⟩ := h2 s hs z hz hz'
      rw [a1, a2]
      linarith
  · have hi0 : hi 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨hl 0, le_rfl⟩
    rcases le_or_gt (ψ 0 (hi 0)) (ψ 1 b) with h' | h'
    · obtain ⟨a1, a2, -⟩ := h1 _ hi0 b hb h'
      have : M.tS ![hi 0, b] = hi 0 := le_antisymm a2.1.1.2 (a2.2 ⟨hi0, h'⟩)
      rw [a1, this]; ring
    · obtain ⟨a1, a2, -⟩ := h2 _ hi0 b hb h'
      rw [a1, a2]; ring
  · have lo1 : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
    rcases le_or_gt (ψ 0 s) (ψ 1 (lo 1)) with h' | h'
    · obtain ⟨a1, -, a2⟩ := h1 s hs _ lo1 h'
      have : M.tB ![s, lo 1] = lo 1 := le_antisymm (a2.2 ⟨lo1, h'⟩) a2.1.1.1
      rw [a1, this]; ring
    · obtain ⟨a1, -, a2⟩ := h2 s hs _ lo1 h'
      rw [a1, a2]; ring

/-! ### Canonical mechanisms of Chapter 3 -/

/-- The canonical mechanism is measurable and bounded, so that all expectations exist. -/
theorem canonicalTrade_isAdmissible (D : Fin 2 → TypeDensity) {ψ : Fin 2 → ℝ → ℝ}
    (hψ : ∀ i, MonotoneOn (ψ i) (Set.Icc (D i).lo (D i).hi)) :
    (canonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) ψ).IsAdmissible D := by
  set lo : Fin 2 → ℝ := fun i => (D i).lo with hlo
  set hi : Fin 2 → ℝ := fun i => (D i).hi with hhi
  have hl : ∀ i, lo i ≤ hi i := fun i => (D i).lo_lt_hi.le
  have hm : ∀ i, Monotone fun x => ψ i (nearType lo hi i x) := fun i x y h =>
    hψ i (nearType_mem hl i x) (nearType_mem hl i y) (nearType_mono lo hi i h)
  have hS : MeasurableSet (canonicalTradeSet lo hi ψ) :=
    measurableSet_le ((hm 0).measurable.comp (measurable_pi_apply 0))
      ((hm 1).measurable.comp (measurable_pi_apply 1))
  have r1 : ∀ y, canonicalReceipt lo hi ψ y ∈ Set.Icc (lo 0) (hi 0) := fun y =>
    ⟨le_csSup ⟨hi 0, fun x hx => hx.1.2⟩ ⟨⟨le_rfl, hl 0⟩, Or.inl rfl⟩,
      csSup_le ⟨lo 0, ⟨le_rfl, hl 0⟩, Or.inl rfl⟩ fun x hx => hx.1.2⟩
  have r2 : ∀ y, canonicalPayment lo hi ψ y ∈ Set.Icc (lo 1) (hi 1) := fun y =>
    ⟨le_csInf ⟨hi 1, ⟨hl 1, le_rfl⟩, Or.inl rfl⟩ fun x hx => hx.1.1,
      csInf_le ⟨lo 1, fun x hx => hx.1.1⟩ ⟨⟨hl 1, le_rfl⟩, Or.inl rfl⟩⟩
  have m1 : Monotone (canonicalReceipt lo hi ψ) := fun y y' h =>
    csSup_le_csSup ⟨hi 0, fun x hx => hx.1.2⟩ ⟨lo 0, ⟨le_rfl, hl 0⟩, Or.inl rfl⟩
      fun x hx => ⟨hx.1, hx.2.imp id fun h' => h'.trans (hm 1 h)⟩
  have m2 : Monotone (canonicalPayment lo hi ψ) := fun y y' h =>
    csInf_le_csInf ⟨lo 1, fun x hx => hx.1.1⟩ ⟨hi 1, ⟨hl 1, le_rfl⟩, Or.inl rfl⟩
      fun x hx => ⟨hx.1, hx.2.imp id fun h' => (hm 0 h).trans h'⟩
  refine TradeMechanism.isAdmissible_of_bdd (BayesianExamples.isTradeRule_indicator hS).1
    ((m1.measurable.comp (measurable_pi_apply 1)).indicator hS)
    ((m2.measurable.comp (measurable_pi_apply 0)).indicator hS)
    (B := (|lo 0| + |hi 0|) + (|lo 1| + |hi 1|)) fun θ _ => ?_
  have h0 := MWG.MechanismDesign.re_abs_le_of_mem (r1 (θ 1))
  have h1 := MWG.MechanismDesign.re_abs_le_of_mem (r2 (θ 0))
  have p0 := abs_nonneg (canonicalReceipt lo hi ψ (θ 1))
  have p1 := abs_nonneg (canonicalPayment lo hi ψ (θ 0))
  by_cases h : θ ∈ canonicalTradeSet lo hi ψ
  · rw [(canonicalTrade_of_mem h).2.1, (canonicalTrade_of_mem h).2.2]
    exact ⟨by linarith, by linarith⟩
  · rw [(canonicalTrade_of_notMem h).2.1, (canonicalTrade_of_notMem h).2.2, abs_zero]
    exact ⟨by linarith, by linarith⟩

/-- A canonical mechanism has the payment formulas (iii) of Propositions 3.13 and 3.14. -/
theorem IsCanonicalTrade.bayesian {D : Fin 2 → TypeDensity} (hM : M.IsAdmissible D)
    (h : IsCanonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) M) :
    M.IsIC D ∧ M.IsIR D ∧ M.HasTightPayments D := by
  obtain ⟨h1, h2, h3, h4⟩ := proposition_4_11 (fun i => (D i).lo_lt_hi.le) h
  obtain ⟨h5, h6⟩ := claim_4_4_bayesian D hM h1 h2
  have := BayesianExamples.isProbabilityMeasure_prior D
  refine ⟨h5, h6, (TradeMechanism.hasTightPayments_iff h5).2 ⟨?_, ?_⟩⟩
  · have e := (TradeMechanism.seller_utility hM (D 0).hi (BayesianExamples.hi_mem (D 0))).2
    rw [integral_congr_ae (g := fun _ => (D 0).hi)
      ((BayesianExamples.ae_isProfile D).mono fun y hy => by
        have := h3 _ (hy 1)
        simp only at this ⊢
        linarith)] at e
    rw [TradeMechanism.US]
    simp only [integral_const, probReal_univ, one_smul] at e
    linarith
  · have e := (TradeMechanism.buyer_utility hM (D 1).lo (BayesianExamples.lo_mem (D 1))).2
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      ((BayesianExamples.ae_isProfile D).mono fun y hy => h4 _ (hy 0)), integral_zero] at e
    rw [TradeMechanism.UB]
    linarith

/-- The transfers of the pivot mechanism of Definition 3.10 if there is trade: the seller receives
`min {hi_S, θ_B}` and the buyer pays `max {lo_B, θ_S}`. -/
theorem tradePivot_transfers (D : Fin 2 → TypeDensity) {θ : Fin 2 → ℝ} (h : θ 0 ≤ θ 1) :
    (tradePivot D).tS θ = min (D 0).hi (θ 1) ∧ (tradePivot D).tB θ = max (D 1).lo (θ 0) := by
  constructor
  · simp only [tradePivot, BayesianExamples.efficientTrade_of_le h]
    rcases le_or_gt (D 0).hi (θ 1) with h' | h'
    · rw [BayesianExamples.efficientTrade_of_le (by simpa using h'), min_eq_left h']; ring
    · rw [BayesianExamples.efficientTrade_of_lt (by simpa using h'), min_eq_right h'.le]; ring
  · simp only [tradePivot, BayesianExamples.efficientTrade_of_le h]
    rcases le_or_gt (θ 0) (D 1).lo with h' | h'
    · rw [BayesianExamples.efficientTrade_of_le (by simpa using h'), max_eq_left h']; ring
    · rw [BayesianExamples.efficientTrade_of_lt (by simpa using h'), max_eq_right h'.le]; ring

/-- Börgers, p. 91: the pivot mechanism of Definition 3.10 is canonical, with
`ψ_S(x) = ψ_B(x) = x`. -/
theorem claim_4_4_canonical_pivot (D : Fin 2 → TypeDensity) :
    IsCanonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) (tradePivot D) := by
  refine ⟨fun _ x => x, fun i => ⟨strictMono_id.strictMonoOn _, continuousOn_id⟩, ⟨?_, ?_⟩⟩
  · intro θ hθ h
    replace h : θ 0 ≤ θ 1 := h
    have h0 : (D 0).lo ≤ θ 0 ∧ θ 0 ≤ (D 0).hi := hθ 0
    have h1 : (D 1).lo ≤ θ 1 ∧ θ 1 ≤ (D 1).hi := hθ 1
    rw [(tradePivot_transfers D h).1, (tradePivot_transfers D h).2]
    exact ⟨BayesianExamples.efficientTrade_of_le h,
      ⟨⟨⟨le_min (D 0).lo_lt_hi.le (h0.1.trans h), min_le_left _ _⟩, min_le_right _ _⟩,
        fun x hx => le_min hx.1.2 hx.2⟩,
      ⟨⟨⟨le_max_left _ _, max_le (D 1).lo_lt_hi.le (h.trans h1.2)⟩, le_max_right _ _⟩,
        fun x hx => max_le hx.1.1 hx.2⟩⟩
  · intro θ hθ h
    have h2 := (BayesianExamples.lemma_3_11_cases D θ hθ).1
      (BayesianExamples.efficientTrade_of_lt h)
    exact ⟨BayesianExamples.efficientTrade_of_lt h, h2.2, h2.1⟩

/-- The functions of the second-best rule (3.70), Section 3.4.3: `ψ_S(x) = x + m F_S(x) / f_S(x)`,
`ψ_B(x) = x - m (1 - F_B(x)) / f_B(x)`. For `m = 1` they are those of the profit-maximising rule. -/
noncomputable def discountedPair (D : Fin 2 → TypeDensity) (m : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun x => x + m * ((D 0).cdf x / (D 0).dens x),
    fun x => x - m * ((1 - (D 1).cdf x) / (D 1).dens x)]

theorem discountedPair_continuousOn {D : Fin 2 → TypeDensity}
    (hc : ∀ i, ContinuousOn (D i).dens (Set.Icc (D i).lo (D i).hi)) (m : ℝ) (i : Fin 2) :
    ContinuousOn (discountedPair D m i) (Set.Icc (D i).lo (D i).hi) := by
  have h1 : ∀ i, ContinuousOn (D i).cdf (Set.Icc (D i).lo (D i).hi) := fun i =>
    (D i).continuous_cdf.continuousOn
  have h2 : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, (D i).dens x ≠ 0 := fun i x hx =>
    ((D i).dens_pos x hx).ne'
  fin_cases i
  · exact continuousOn_id.add (((h1 0).div (hc 0) (h2 0)).const_smul m)
  · exact continuousOn_id.sub (((continuousOn_const.sub (h1 1)).div (hc 1) (h2 1)).const_smul m)

theorem discountedPair_isCanonicalPair {D : Fin 2 → TypeDensity} (hD : Assumption33 D)
    (hc : ∀ i, ContinuousOn (D i).dens (Set.Icc (D i).lo (D i).hi)) {m : ℝ} (h0 : 0 ≤ m)
    (h1 : m < 1) :
    IsCanonicalPair (fun i => (D i).lo) (fun i => (D i).hi) (discountedPair D m) := by
  refine fun i => ⟨?_, discountedPair_continuousOn hc m i⟩
  fin_cases i
  · intro x hx y hy hxy
    have h2 := mul_le_mul_of_nonneg_left (hD.seller hx hy hxy.le) h0
    have h3 := mul_lt_mul_of_pos_left hxy (sub_pos.2 h1)
    rw [TypeDensity.virtualCost, TypeDensity.virtualCost] at h2
    change x + m * _ < y + m * _
    linarith
  · intro x hx y hy hxy
    have h2 := hD.buyer_strictMonoOn h0 h1 hx hy hxy
    simp only [TypeDensity.virtualValue] at h2
    change x - m * _ < y - m * _
    linarith

/-- Börgers, p. 91: some canonical mechanisms maximise expected welfare under the budget constraint
of Section 3.4.3. If the intervals of types overlap, the distributions are regular and the densities
are continuous, there is a canonical mechanism with the rule (3.70) that is a second best: it has
the highest expected welfare among all Bayesian incentive-compatible and individually rational
mechanisms with an ex ante balanced budget. Its budget is not balanced at every type vector, see
`claim_4_4_canonical_balanced`. -/
theorem claim_4_4_canonical_second_best {D : Fin 2 → TypeDensity} (hD : Assumption33 D)
    (hc : ∀ i, ContinuousOn (D i).dens (Set.Icc (D i).lo (D i).hi))
    (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi) :
    ∃ (l : ℝ) (M : TradeMechanism), 0 < l ∧
      IsCanonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) M ∧ M.IsAdmissible D ∧
      (∀ θ, IsProfile D θ → M.q θ = discountedTrade D l θ) ∧ M.IsSecondBest D := by
  obtain ⟨l, hl, hb⟩ := BayesianExamples.proposition_3_13_multiplier h1 h2 hD
  have hp : 0 < 1 + l := by linarith
  have hψ := discountedPair_isCanonicalPair hD hc (m := l / (1 + l)) (div_nonneg hl.le hp.le)
    ((div_lt_one hp).2 (by linarith))
  have hC := canonicalTrade_isCanonical hψ
  have hA := canonicalTrade_isAdmissible D fun i => (hψ i).1.monotoneOn
  have hq : ∀ θ, IsProfile D θ → (canonicalTrade (fun i => (D i).lo) (fun i => (D i).hi)
      (discountedPair D (l / (1 + l)))).q θ = discountedTrade D l θ := fun θ hθ => by
    have h3 := canonicalTradeSet_iff (ψ := discountedPair D (l / (1 + l))) (θ := θ)
      (lo := fun i => (D i).lo) (hi := fun i => (D i).hi) hθ
    by_cases h : θ ∈ canonicalTradeSet (fun i => (D i).lo) (fun i => (D i).hi)
        (discountedPair D (l / (1 + l)))
    · rw [(canonicalTrade_of_mem h).1, discountedTrade, Set.indicator_of_mem]
      · rfl
      · exact h3.1 h
    · rw [(canonicalTrade_of_notMem h).1, discountedTrade, Set.indicator_of_notMem]
      exact fun h' => h (h3.2 h')
  refine ⟨l, _, hl, hC, hA, hq, TradeMechanism.proposition_3_13_if hD hA hl hq ?_
    (hC.bayesian hA).2.2⟩
  rw [BayesianExamples.claim_3_4_K_zero, ← hb]
  exact integral_congr_ae ((BayesianExamples.ae_isProfile D).mono fun θ hθ => by
    simp only [hq θ hθ])

/-- Börgers, p. 91: some canonical mechanisms maximise expected profit. If the functions
`θ_S + F_S / f_S` and `θ_B - (1 - F_B) / f_B` are strictly increasing and the densities are
continuous, the canonical mechanism for these functions maximises the designer's expected profit
among all Bayesian incentive-compatible and individually rational mechanisms. -/
theorem claim_4_4_canonical_profit {D : Fin 2 → TypeDensity}
    (h0 : StrictMonoOn (D 0).virtualCost (Set.Icc (D 0).lo (D 0).hi))
    (h1 : StrictMonoOn (D 1).virtualValue (Set.Icc (D 1).lo (D 1).hi))
    (hc : ∀ i, ContinuousOn (D i).dens (Set.Icc (D i).lo (D i).hi)) :
    ∃ M : TradeMechanism, IsCanonicalTrade (fun i => (D i).lo) (fun i => (D i).hi) M ∧
      M.IsAdmissible D ∧ M.IsProfitMax D := by
  have e0 : discountedPair D 1 0 = (D 0).virtualCost := by
    funext x; simp [discountedPair, TypeDensity.virtualCost]
  have e1 : discountedPair D 1 1 = (D 1).virtualValue := by
    funext x; simp [discountedPair, TypeDensity.virtualValue]
  have hψ : IsCanonicalPair (fun i => (D i).lo) (fun i => (D i).hi) (discountedPair D 1) := by
    refine fun i => ⟨?_, discountedPair_continuousOn hc 1 i⟩
    fin_cases i
    · change StrictMonoOn (discountedPair D 1 0) _
      rw [e0]; exact h0
    · change StrictMonoOn (discountedPair D 1 1) _
      rw [e1]; exact h1
  have hC := canonicalTrade_isCanonical hψ
  have hA := canonicalTrade_isAdmissible D fun i => (hψ i).1.monotoneOn
  obtain ⟨h2, -, h3⟩ := hC.bayesian hA
  refine ⟨_, hC, hA, (TradeMechanism.proposition_3_14 ⟨h0.monotoneOn, h1.monotoneOn⟩ hA h2).2
    ⟨(BayesianExamples.ae_isProfile D).mono fun θ hθ hne => ?_, h3⟩⟩
  have hiff := canonicalTradeSet_iff (ψ := discountedPair D 1) (θ := θ)
    (lo := fun i => (D i).lo) (hi := fun i => (D i).hi) hθ
  rw [e0, e1] at hiff
  rcases lt_or_gt_of_ne hne with h | h
  · rw [(canonicalTrade_of_notMem fun h' => (hiff.1 h').not_gt h).1, profitTrade,
      Set.indicator_of_notMem]
    exact fun h' => lt_asymm h h'
  · rw [(canonicalTrade_of_mem (hiff.2 h.le)).1, profitTrade, Set.indicator_of_mem]
    · rfl
    · exact h

/-! ### Types in the unit interval -/

/-- With types in `[0, 1]`: the good is traded iff the gains from trade are at least `s`; then the
seller receives `θ_B - s` and the buyer pays `θ_S + s`. -/
noncomputable def gapTrade (s : ℝ) : TradeMechanism where
  q := {θ | s ≤ θ 1 - θ 0}.indicator 1
  tS := {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0}.indicator fun θ => θ 1 - s
  tB := {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0}.indicator fun θ => θ 0 + s

theorem gapTrade_of_le {s : ℝ} {θ : Fin 2 → ℝ} (h : s ≤ θ 1 - θ 0) : (gapTrade s).q θ = 1 ∧
    (gapTrade s).tS θ = θ 1 - s ∧ (gapTrade s).tB θ = θ 0 + s := by
  have h' : θ ∈ {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0} := h
  simp [gapTrade, Set.indicator_of_mem h']

theorem gapTrade_of_lt {s : ℝ} {θ : Fin 2 → ℝ} (h : θ 1 - θ 0 < s) : (gapTrade s).q θ = 0 ∧
    (gapTrade s).tS θ = 0 ∧ (gapTrade s).tB θ = 0 := by
  have h' : θ ∉ {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0} := not_le.2 h
  simp [gapTrade, Set.indicator_of_notMem h']

/-- `gapTrade s` is canonical, with `ψ_S(x) = x + s` and `ψ_B(x) = x`. This is a concrete instance
of Definition 4.5. -/
theorem gapTrade_isCanonical {s : ℝ} (hs : 0 ≤ s) :
    IsCanonicalTrade (fun _ => 0) (fun _ => 1) (gapTrade s) := by
  refine ⟨![fun x => x + s, fun x => x], fun i => ?_, ⟨fun θ hθ h => ?_, fun θ hθ h => ?_⟩⟩
  · fin_cases i
    · exact ⟨fun x _ y _ hxy => by simpa using hxy, by
        simpa using (by fun_prop : Continuous fun x : ℝ => x + s).continuousOn⟩
    · exact ⟨strictMono_id.strictMonoOn _, continuousOn_id⟩
  · have h0 := hθ 0
    have h1 := hθ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h h0 h1 ⊢
    obtain ⟨a1, a2, a3⟩ := gapTrade_of_le (s := s) (θ := θ) (by linarith)
    rw [a1, a2, a3]
    refine ⟨rfl, ⟨⟨⟨by linarith [h0.1], by linarith [h1.2]⟩, by linarith⟩, fun x hx => ?_⟩,
      ⟨⟨⟨by linarith [h0.1], by linarith [h1.2]⟩, le_rfl⟩, fun x hx => hx.2⟩⟩
    linarith [hx.2]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    exact gapTrade_of_lt (by linarith)

/-- The surplus of the buyer's payment over the seller's receipt under `gapTrade s` is
`2 s - (θ_B - θ_S)` if there is trade. So the budget is not balanced, and for types in `[0, 1]`
there is never a deficit iff `s ≥ 1/2` (or never trade, `s > 1`). -/
theorem gapTrade_surplus (s : ℝ) : (∀ θ : Fin 2 → ℝ, s ≤ θ 1 - θ 0 →
      (gapTrade s).tB θ - (gapTrade s).tS θ = 2 * s - (θ 1 - θ 0)) ∧
    ((∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ → (gapTrade s).tS θ ≤ (gapTrade s).tB θ) ↔
      1 / 2 ≤ s) := by
  have h1 : ∀ θ : Fin 2 → ℝ, s ≤ θ 1 - θ 0 →
      (gapTrade s).tB θ - (gapTrade s).tS θ = 2 * s - (θ 1 - θ 0) := fun θ h => by
    obtain ⟨-, a2, a3⟩ := gapTrade_of_le h
    rw [a2, a3]; ring
  refine ⟨h1, fun h => ?_, fun h θ hθ => ?_⟩
  · by_contra hs
    have h2 := h ![0, 1] (trade_isTypeProfile_mk.2 (by simp))
    have h3 := h1 ![0, 1] (by simp; linarith)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h3
    linarith
  · rcases le_or_gt s (θ 1 - θ 0) with h2 | h2
    · have h3 := h1 θ h2
      have h4 : θ 1 - θ 0 ≤ 1 := by
        have a := (hθ 0).1
        have b := (hθ 1).2
        simp only at a b
        linarith
      linarith
    · obtain ⟨-, a2, a3⟩ := gapTrade_of_lt h2
      rw [a2, a3]

theorem gapTrade_isAdmissible (D : Fin 2 → TypeDensity) (s : ℝ) :
    (gapTrade s).IsAdmissible D := by
  have hS : MeasurableSet {θ : Fin 2 → ℝ | s ≤ θ 1 - θ 0} :=
    measurableSet_le measurable_const ((measurable_pi_apply 1).sub (measurable_pi_apply 0))
  have m1 : Measurable fun θ : Fin 2 → ℝ => θ 1 - s := by fun_prop
  have m0 : Measurable fun θ : Fin 2 → ℝ => θ 0 + s := by fun_prop
  refine TradeMechanism.isAdmissible_of_bdd (BayesianExamples.isTradeRule_indicator hS).1
    (m1.indicator hS) (m0.indicator hS)
    (B := (|(D 0).lo| + |(D 0).hi|) + (|(D 1).lo| + |(D 1).hi|) + |s|) fun θ hθ => ?_
  have h0 := MWG.MechanismDesign.re_abs_le_of_mem (hθ 0)
  have h1 := MWG.MechanismDesign.re_abs_le_of_mem (hθ 1)
  have p0 := abs_nonneg (θ 0)
  have p1 := abs_nonneg (θ 1)
  have p2 := abs_nonneg s
  rcases le_or_gt s (θ 1 - θ 0) with h | h
  · obtain ⟨-, a2, a3⟩ := gapTrade_of_le h
    rw [a2, a3]
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
  · obtain ⟨-, a2, a3⟩ := gapTrade_of_lt h
    rw [a2, a3, abs_zero]
    exact ⟨by linarith, by linarith⟩

/-- For uniform types on `[0, 1]` (Example 3.4) the canonical mechanism `gapTrade (1/4)` is a second
best and `gapTrade (1/2)` maximises expected profit. The second one never has a deficit, the first
one has a deficit at some type vectors. -/
theorem claim_4_4_gapTrade_uniform : (gapTrade (1 / 4)).IsSecondBest uniformTrade ∧
    (gapTrade (1 / 2)).IsProfitMax uniformTrade := by
  have hae : ∀ s : ℝ, (gapTrade s).q =ᵐ[prior uniformTrade] BayesianExamples.thresholdTrade s := by
    intro s
    have m0 : Measurable fun θ : Fin 2 → ℝ => θ 0 + s := by fun_prop
    filter_upwards [BayesianExamples.ae_type_ne uniformTrade 1 (g := fun θ => θ 0 + s)
      m0 fun θ z => by simp] with θ hne
    rw [BayesianExamples.thresholdTrade_apply]
    rcases lt_trichotomy s (θ 1 - θ 0) with h | h | h
    · rw [(gapTrade_of_le h.le).1]; simp [h]
    · exact absurd (by linarith) hne
    · rw [(gapTrade_of_lt h).1]; simp [h.not_gt]
  have h1 := fun (s : ℝ) (hs : 0 ≤ s) => IsCanonicalTrade.bayesian (D := uniformTrade)
    (gapTrade_isAdmissible uniformTrade s) (gapTrade_isCanonical hs)
  obtain ⟨a1, -, a2⟩ := h1 (1 / 4) (by norm_num)
  obtain ⟨b1, -, b2⟩ := h1 (1 / 2) (by norm_num)
  exact ⟨(TradeMechanism.proposition_3_15 (gapTrade_isAdmissible _ _) a1).2 ⟨hae _, a2⟩,
    (TradeMechanism.proposition_3_16 (gapTrade_isAdmissible _ _) b1).2 ⟨hae _, b2⟩⟩

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bilateral trade with an exactly balanced budget: fixed prices

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.4.4 (pp. 92-93), and the
reference to Hagerty and Rogerson in Section 4.5 (p. 93).

* `proposition_4_12`: a deterministic mechanism for which the set of trading types is closed is
  dominant strategy incentive-compatible, ex post individually rational and ex post exactly budget
  balanced iff there is never trade and no transfer, or there is a fixed price at which the good is
  traded iff both agree. The book omits the proof.
* `proposition_4_12_general`: the exact characterisation without closedness. The price is still
  fixed, but indifferent types may refuse to trade. `proposition_4_12_closed_needed`: Proposition
  4.12 is false without closedness.
* `claim_4_4_canonical_balanced`: a canonical mechanism is exactly balanced only in degenerate
  cases.
* `claim_4_4_weak_balance`: if the designer may keep a surplus, other mechanisms are possible, but
  none of them creates larger gains from trade than some fixed price, at any type vector.
* `claim_4_4_pivot_deficit`, `claim_4_4_efficient_weak_balance`: the pivot mechanism has a deficit,
  and so has every other mechanism with a first-best rule, if the type intervals overlap.
-/

namespace Borgers.DominantExamples

open Filter Topology
open Borgers.BayesianExamples (TradeMechanism tradePrices tradePostedPrice)
open MWG.MechanismDesign (TypeDensity)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-! ### The transfers -/

/-- In an ex post individually rational and exactly balanced mechanism the utilities are
nonnegative, the transfer is the same for both traders, and it lies between `θ_S q` and `θ_B q`. In
particular there is no transfer without trade. -/
theorem trade_transfer_bounds (hIR : IsExPostIR lo hi M.toDirect)
    (hB : ∀ θ, IsTypeProfile lo hi θ → M.tB θ = M.tS θ) {s b : ℝ}
    (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1)) :
    M.tB ![s, b] = M.tS ![s, b] ∧
      s * M.q ![s, b] ≤ M.tS ![s, b] ∧ M.tS ![s, b] ≤ b * M.q ![s, b] := by
  have h1 := hB _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
  obtain ⟨h2, h3⟩ := isExPostIR_trade_iff.1 hIR s hs b hb
  exact ⟨h1, h2, h1 ▸ h3⟩

/-- All trades take place at the same price: if `(s, b)` and `(s', b')` trade, they pay the same.
The seller `s` could report `s'` if the buyer is `b`, and the buyer `b` could report `b'`. -/
theorem trade_price_unique (hq : IsDeterministicTrade lo hi M) (hIC : IsDSIC lo hi M.toDirect)
    (hIR : IsExPostIR lo hi M.toDirect) (hB : ∀ θ, IsTypeProfile lo hi θ → M.tB θ = M.tS θ)
    {s b s' b' : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hs' : s' ∈ Set.Icc (lo 0) (hi 0)) (hb' : b' ∈ Set.Icc (lo 1) (hi 1))
    (h : M.q ![s, b] = 1) (h' : M.q ![s', b'] = 1) : M.tS ![s, b] = M.tS ![s', b'] := by
  obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 hIC
  have hmono : ∀ {s b s' b' : ℝ}, s ∈ Set.Icc (lo 0) (hi 0) → b ∈ Set.Icc (lo 1) (hi 1) →
      s' ∈ Set.Icc (lo 0) (hi 0) → b' ∈ Set.Icc (lo 1) (hi 1) → M.q ![s, b] = 1 → s' ≤ s → b ≤ b' →
      M.q ![s', b'] = 1 ∧ M.tS ![s', b'] = M.tS ![s, b] := by
    intro s b s' b' hs hb hs' hb' h h1 h2
    have step1 : M.q ![s', b] = 1 ∧ M.tS ![s', b] = M.tS ![s, b] := by
      have a1 := i0 b hb s' hs' s hs
      have a2 := i0 b hb s hs s' hs'
      have a3 := (trade_transfer_bounds hIR hB hs hb).2.1
      have a4 := (trade_transfer_bounds hIR hB hs' hb).2
      rw [h] at a1 a2 a3
      rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩) with a5 | a5
      · rw [a5] at a1 a2 a4
        have e : M.tS ![s', b] = 0 := le_antisymm (by linarith [a4.2]) (by linarith [a4.1])
        have : s' = s := by linarith
        rw [this] at a5
        exact absurd (a5.symm.trans h) zero_ne_one
      · rw [a5] at a1 a2
        exact ⟨a5, by linarith⟩
    have a1 := i1 s' hs' b' hb' b hb
    have a2 := i1 s' hs' b hb b' hb'
    obtain ⟨e1, -, a3⟩ := trade_transfer_bounds hIR hB hs' hb
    obtain ⟨e2, a4⟩ := trade_transfer_bounds hIR hB hs' hb'
    rw [step1.1, e1, e2] at a1 a2
    rw [step1.1] at a3
    rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs', hb'⟩) with a5 | a5
    · rw [a5] at a1 a2 a4
      have : b' = b := by linarith [a4.1, a4.2]
      rw [this] at a5
      exact absurd (a5.symm.trans step1.1) zero_ne_one
    · rw [a5] at a1 a2
      exact ⟨a5, by linarith [step1.2]⟩
  have hsm : min s s' ∈ Set.Icc (lo 0) (hi 0) :=
    ⟨le_min hs.1 hs'.1, (min_le_left _ _).trans hs.2⟩
  have hbm : max b b' ∈ Set.Icc (lo 1) (hi 1) :=
    ⟨hb.1.trans (le_max_left _ _), max_le hb.2 hb'.2⟩
  rw [← (hmono hs hb hsm hbm h (min_le_left _ _) (le_max_left _ _)).2,
    (hmono hs' hb' hsm hbm h' (min_le_right _ _) (le_max_right _ _)).2]

/-! ### Proposition 4.12 -/

/-- The mechanism trades at the fixed price `p`, and only types that do not lose by it trade. If a
seller below `p` trades with a buyer `b`, all sellers below `p` trade with `b` (`seller`), and
similarly for the buyers above `p`. So the decision to trade is the consent of both, where a trader
whose value is `p` may refuse. -/
structure IsFixedPriceTrade (lo hi : Fin 2 → ℝ) (p : ℝ) (M : TradeMechanism) : Prop where
  transfers : ∀ θ, IsTypeProfile lo hi θ → M.tS θ = p * M.q θ ∧ M.tB θ = p * M.q θ
  willing : ∀ θ, IsTypeProfile lo hi θ → M.q θ = 1 → θ 0 ≤ p ∧ p ≤ θ 1
  seller : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
    ∀ s' ∈ Set.Icc (lo 0) (hi 0), s' < p → M.q ![s', b] = 1
  buyer : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
    ∀ b' ∈ Set.Icc (lo 1) (hi 1), p < b' → M.q ![s, b'] = 1

/-- **Proposition 4.12 without closedness.** A direct mechanism with a deterministic trading rule is
dominant strategy incentive-compatible, ex post individually rational and ex post exactly budget
balanced iff it trades at a fixed price in the sense of `IsFixedPriceTrade`. The mechanism without
trade is included. -/
theorem proposition_4_12_general (hq : IsDeterministicTrade lo hi M) :
    (IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧
      IsExactlyBalanced lo hi M.toDirect fun _ => 0) ↔ ∃ p, IsFixedPriceTrade lo hi p M := by
  rw [isBalanced_trade_iff]
  constructor
  · rintro ⟨hIC, hIR, hB⟩
    obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 hIC
    by_cases hne : ∃ s ∈ Set.Icc (lo 0) (hi 0), ∃ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1
    · obtain ⟨s₀, hs₀, b₀, hb₀, h₀⟩ := hne
      have hp : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
          M.tS ![s, b] = M.tS ![s₀, b₀] := fun s hs b hb h =>
        trade_price_unique hq hIC hIR hB hs hb hs₀ hb₀ h h₀
      set p := M.tS ![s₀, b₀]
      have h0 : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 0 →
          M.tS ![s, b] = 0 := fun s hs b hb h => by
        obtain ⟨-, a1, a2⟩ := trade_transfer_bounds hIR hB hs hb
        rw [h] at a1 a2
        exact le_antisymm (by linarith) (by linarith)
      refine ⟨p, ⟨fun θ hθ => ?_, fun θ hθ h => ?_, fun s hs b hb h s' hs' hlt => ?_,
        fun s hs b hb h b' hb' hlt => ?_⟩⟩
      · rw [hB θ hθ, and_self]
        rcases hq θ hθ with h | h
        · rw [h, mul_zero]
          have := h0 _ (hθ 0) _ (hθ 1)
          rw [trade_eta] at this
          exact this h
        · rw [h, mul_one]
          have := hp _ (hθ 0) _ (hθ 1)
          rw [trade_eta] at this
          exact this h
      · have h1 := (trade_transfer_bounds hIR hB (hθ 0) (hθ 1)).2
        have h2 := hp _ (hθ 0) _ (hθ 1)
        rw [trade_eta] at h1 h2
        rw [h, h2 h, mul_one, mul_one] at h1
        exact h1
      · by_contra hcon
        have h1 := (hq _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩)).resolve_right hcon
        have h2 := i0 b hb s' hs' s hs
        rw [h, h1, hp s hs b hb h, h0 s' hs' b hb h1] at h2
        linarith
      · by_contra hcon
        have h1 := (hq _ (trade_isTypeProfile_mk.2 ⟨hs, hb'⟩)).resolve_right hcon
        have h2 := i1 s hs b' hb' b hb
        rw [h, h1, (trade_transfer_bounds hIR hB hs hb).1, hp s hs b hb h,
          (trade_transfer_bounds hIR hB hs hb').1, h0 s hs b' hb' h1] at h2
        linarith
    · push Not at hne
      have h1 : ∀ θ, IsTypeProfile lo hi θ → M.q θ = 0 := fun θ hθ => by
        have := hne _ (hθ 0) _ (hθ 1)
        rw [trade_eta] at this
        exact (hq θ hθ).resolve_right this
      refine ⟨0, ⟨fun θ hθ => ?_, fun θ hθ h => ?_, fun s hs b hb h => absurd h (hne s hs b hb),
        fun s hs b hb h => absurd h (hne s hs b hb)⟩⟩
      · have h2 := (trade_transfer_bounds hIR hB (hθ 0) (hθ 1)).2
        rw [trade_eta, h1 θ hθ] at h2
        rw [hB θ hθ, zero_mul, and_self]
        exact le_antisymm (by linarith) (by linarith)
      · exact absurd ((h1 θ hθ).symm.trans h) zero_ne_one
  · rintro ⟨p, hT, hw, hS, hBu⟩
    have hT' : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.tS ![s, b] = p * M.q ![s, b] ∧ M.tB ![s, b] = p * M.q ![s, b] := fun s hs b hb =>
      hT _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    have hw' : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
        s ≤ p ∧ p ≤ b := fun s hs b hb h => by
      simpa using hw _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) h
    refine ⟨isDSIC_trade_iff.2 ⟨fun b hb x hx z hz => ?_, fun s hs x hx z hz => ?_⟩,
      isExPostIR_trade_iff.2 fun s hs b hb => ?_, fun θ hθ => (hT θ hθ).2.trans (hT θ hθ).1.symm⟩
    · rw [(hT' z hz b hb).1, (hT' x hx b hb).1]
      rcases hq _ (trade_isTypeProfile_mk.2 ⟨hx, hb⟩) with h1 | h1 <;>
        rcases hq _ (trade_isTypeProfile_mk.2 ⟨hz, hb⟩) with h2 | h2 <;> rw [h1, h2]
      · have : p ≤ x := by
          by_contra hcon
          exact zero_ne_one (h1.symm.trans (hS z hz b hb h2 x hx (not_le.1 hcon)))
        linarith
      · linarith [(hw' x hx b hb h1).1]
    · rw [(hT' s hs z hz).2, (hT' s hs x hx).2]
      rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs, hx⟩) with h1 | h1 <;>
        rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs, hz⟩) with h2 | h2 <;> rw [h1, h2]
      · have : x ≤ p := by
          by_contra hcon
          exact zero_ne_one (h1.symm.trans (hBu s hs z hz h2 x hx (not_le.1 hcon)))
        linarith
      · linarith [(hw' s hs x hx h1).2]
    · rw [(hT' s hs b hb).1, (hT' s hs b hb).2]
      rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) with h1 | h1
      · simp [h1]
      · have := hw' s hs b hb h1
        rw [h1]
        constructor <;> linarith

/-- If some types trade at the price `p` and the set of types that trade is closed, all types trade
that do not lose by it. -/
theorem IsFixedPriceTrade.trade_of_closed {p : ℝ} (h : IsFixedPriceTrade lo hi p M)
    (hc : IsClosed {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1}) {θ₀ : Fin 2 → ℝ}
    (hθ₀ : IsTypeProfile lo hi θ₀) (h₀ : M.q θ₀ = 1) {θ : Fin 2 → ℝ} (hθ : IsTypeProfile lo hi θ)
    (hs : θ 0 ≤ p) (hb : p ≤ θ 1) : M.q θ = 1 := by
  have h1 := h.willing θ₀ hθ₀ h₀
  -- the types on the segment from `θ` to `(lo_S, hi_B)` trade
  have key : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ![θ 0 + t * (lo 0 - θ 0), θ 1 + t * (hi 1 - θ 1)] ∈
        {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1} := by
    intro t ht
    have m0 : θ 0 + t * (lo 0 - θ 0) ∈ Set.Icc (lo 0) (hi 0) := by
      have a1 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hθ 0).1)
      have a2 := mul_nonneg ht.1.le (sub_nonneg.2 (hθ 0).1)
      constructor <;> linarith [(hθ 0).2]
    have m1 : θ 1 + t * (hi 1 - θ 1) ∈ Set.Icc (lo 1) (hi 1) := by
      have a1 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hθ 1).2)
      have a2 := mul_nonneg ht.1.le (sub_nonneg.2 (hθ 1).2)
      constructor <;> linarith [(hθ 1).1]
    have s1 : M.q ![θ 0 + t * (lo 0 - θ 0), θ₀ 1] = 1 := by
      rcases lt_or_eq_of_le (hθ 0).1 with hlt | heq
      · refine h.seller _ (hθ₀ 0) _ (hθ₀ 1) (by rwa [trade_eta]) _ m0 ?_
        linarith [mul_pos ht.1 (sub_pos.2 hlt)]
      · rcases lt_or_eq_of_le hs with hlt | hp
        · refine h.seller _ (hθ₀ 0) _ (hθ₀ 1) (by rwa [trade_eta]) _ m0 ?_
          rw [heq, sub_self, mul_zero, add_zero]
          exact hlt
        · have e : θ 0 + t * (lo 0 - θ 0) = θ₀ 0 := by
            rw [heq, sub_self, mul_zero, add_zero]
            exact le_antisymm (heq ▸ (hθ₀ 0).1) (hp ▸ h1.1)
          rwa [e, trade_eta]
    refine ⟨trade_isTypeProfile_mk.2 ⟨m0, m1⟩, ?_⟩
    rcases lt_or_eq_of_le (hθ 1).2 with hlt | heq
    · refine h.buyer _ m0 _ (hθ₀ 1) s1 _ m1 ?_
      linarith [mul_pos ht.1 (sub_pos.2 hlt)]
    · rcases lt_or_eq_of_le hb with hlt | hp
      · refine h.buyer _ m0 _ (hθ₀ 1) s1 _ m1 ?_
        rw [heq, sub_self, mul_zero, add_zero]
        exact hlt.trans_eq heq
      · have e : θ 1 + t * (hi 1 - θ 1) = θ₀ 1 := by
          rw [← heq, sub_self, mul_zero, add_zero]
          exact le_antisymm (hp ▸ h1.2) (heq ▸ (hθ₀ 1).2)
        rwa [e]
  have hcont : Continuous fun t : ℝ => ![θ 0 + t * (lo 0 - θ 0), θ 1 + t * (hi 1 - θ 1)] :=
    Continuous.finCons (by fun_prop) (Continuous.finCons (by fun_prop) continuous_const)
  have hlim : Tendsto (fun t : ℝ => ![θ 0 + t * (lo 0 - θ 0), θ 1 + t * (hi 1 - θ 1)])
      (𝓝[>] 0) (𝓝 θ) := by
    have := hcont.tendsto 0
    simp only [zero_mul, add_zero, trade_eta] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := hc.mem_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht)
  exact this.2

/-- **Proposition 4.12** (Börgers, p. 93; Hagerty and Rogerson, 1987). Suppose that the trading rule
is deterministic and that the set `{θ ∈ Θ | q(θ) = 1}` is closed. Then a direct mechanism is
dominant strategy incentive-compatible, ex post individually rational and ex post exactly budget
balanced iff either there is no trade and no transfer at any type vector, or there is a price `p`
such that the good is traded at the price `p` if `θ_S ≤ p ≤ θ_B`, and there is no trade and no
transfer otherwise. The book states the result without proof. -/
theorem proposition_4_12 (hq : IsDeterministicTrade lo hi M)
    (hc : IsClosed {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1}) :
    (IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧
      IsExactlyBalanced lo hi M.toDirect fun _ => 0) ↔
    (∀ θ, IsTypeProfile lo hi θ → M.q θ = 0 ∧ M.tS θ = 0 ∧ M.tB θ = 0) ∨
    ∃ p : ℝ, ∀ θ, IsTypeProfile lo hi θ →
      (θ 0 ≤ p ∧ p ≤ θ 1 → M.q θ = 1 ∧ M.tS θ = p ∧ M.tB θ = p) ∧
      (p < θ 0 ∨ θ 1 < p → M.q θ = 0 ∧ M.tS θ = 0 ∧ M.tB θ = 0) := by
  rw [proposition_4_12_general hq]
  constructor
  · rintro ⟨p, h⟩
    by_cases hne : ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1
    · obtain ⟨θ₀, hθ₀, h₀⟩ := hne
      refine Or.inr ⟨p, fun θ hθ => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
      · have h2 := h.trade_of_closed hc hθ₀ h₀ hθ h1.1 h1.2
        rw [(h.transfers θ hθ).1, (h.transfers θ hθ).2, h2, mul_one]
        exact ⟨rfl, rfl, rfl⟩
      · have h2 : M.q θ = 0 := (hq θ hθ).resolve_right fun h3 => by
          have := h.willing θ hθ h3
          rcases h1 with h1 | h1 <;> linarith
        rw [(h.transfers θ hθ).1, (h.transfers θ hθ).2, h2, mul_zero]
        exact ⟨rfl, rfl, rfl⟩
    · push Not at hne
      refine Or.inl fun θ hθ => ?_
      have h2 : M.q θ = 0 := (hq θ hθ).resolve_right (hne θ hθ)
      rw [(h.transfers θ hθ).1, (h.transfers θ hθ).2, h2, mul_zero]
      exact ⟨rfl, rfl, rfl⟩
  · rintro (h | ⟨p, h⟩)
    · have hno : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] ≠ 1 :=
        fun s hs b hb => by
          rw [(h _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)).1]; exact zero_ne_one
      refine ⟨0, ⟨fun θ hθ => ?_, fun θ hθ h1 => ?_, fun s hs b hb h1 => absurd h1 (hno s hs b hb),
        fun s hs b hb h1 => absurd h1 (hno s hs b hb)⟩⟩
      · rw [(h θ hθ).2.1, (h θ hθ).2.2]; simp
      · exact absurd ((h θ hθ).1.symm.trans h1) zero_ne_one
    · have h1 : ∀ θ, IsTypeProfile lo hi θ → M.q θ = 1 → θ 0 ≤ p ∧ p ≤ θ 1 := fun θ hθ h1 => by
        by_contra hcon
        rw [not_and_or, not_le, not_le] at hcon
        exact zero_ne_one (((h θ hθ).2 hcon).1.symm.trans h1)
      refine ⟨p, ⟨fun θ hθ => ?_, h1, fun s hs b hb h2 s' hs' h3 => ?_,
        fun s hs b hb h2 b' hb' h3 => ?_⟩⟩
      · by_cases h2 : θ 0 ≤ p ∧ p ≤ θ 1
        · obtain ⟨a1, a2, a3⟩ := (h θ hθ).1 h2
          rw [a1, a2, a3, mul_one, and_self]
        · rw [not_and_or, not_le, not_le] at h2
          obtain ⟨a1, a2, a3⟩ := (h θ hθ).2 h2
          rw [a1, a2, a3, mul_zero, and_self]
      · have h4 := h1 _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) h2
        refine ((h _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩)).1 ⟨by simpa using h3.le, ?_⟩).1
        simpa using h4.2
      · have h4 := h1 _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) h2
        refine ((h _ (trade_isTypeProfile_mk.2 ⟨hs, hb'⟩)).1 ⟨?_, by simpa using h3.le⟩).1
        simpa using h4.1

/-- An instance of all assumptions of Proposition 4.12, for every price `p` and all intervals of
types: the posted price mechanism of Chapter 3. -/
theorem tradePostedPrice_fixedPrice (lo hi : Fin 2 → ℝ) (p : ℝ) :
    IsDeterministicTrade lo hi (tradePostedPrice p) ∧
      IsClosed {θ | IsTypeProfile lo hi θ ∧ (tradePostedPrice p).q θ = 1} ∧
      (∀ θ : Fin 2 → ℝ,
        (θ 0 ≤ p ∧ p ≤ θ 1 → (tradePostedPrice p).q θ = 1 ∧ (tradePostedPrice p).tS θ = p ∧
          (tradePostedPrice p).tB θ = p) ∧
        (p < θ 0 ∨ θ 1 < p → (tradePostedPrice p).q θ = 0 ∧ (tradePostedPrice p).tS θ = 0 ∧
          (tradePostedPrice p).tB θ = 0)) ∧
      IsDSIC lo hi (tradePostedPrice p).toDirect ∧ IsExPostIR lo hi (tradePostedPrice p).toDirect ∧
      IsExactlyBalanced lo hi (tradePostedPrice p).toDirect fun _ => 0 := by
  have h1 : ∀ θ : Fin 2 → ℝ, (tradePostedPrice p).q θ = 1 ↔ θ 0 ≤ p ∧ p ≤ θ 1 := fun θ => by
    rw [BayesianExamples.tradePrices_q]
    split_ifs with h <;> simp [h]
  have h2 : IsDeterministicTrade lo hi (tradePostedPrice p) := fun θ _ => by
    rw [BayesianExamples.tradePrices_q]
    split_ifs <;> simp
  have h3 : IsClosed {θ | IsTypeProfile lo hi θ ∧ (tradePostedPrice p).q θ = 1} := by
    have e : {θ | IsTypeProfile lo hi θ ∧ (tradePostedPrice p).q θ = 1} =
        Set.univ.pi (fun i => Set.Icc (lo i) (hi i)) ∩
          ({θ : Fin 2 → ℝ | θ 0 ≤ p} ∩ {θ | p ≤ θ 1}) := by
      ext θ
      rw [Set.mem_inter_iff, Set.mem_univ_pi]
      exact and_congr Iff.rfl (h1 θ)
    rw [e]
    exact (isClosed_set_pi fun i _ => isClosed_Icc).inter
      ((isClosed_le (continuous_apply 0) continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 1)))
  have h4 : ∀ θ : Fin 2 → ℝ,
      (θ 0 ≤ p ∧ p ≤ θ 1 → (tradePostedPrice p).q θ = 1 ∧ (tradePostedPrice p).tS θ = p ∧
        (tradePostedPrice p).tB θ = p) ∧
      (p < θ 0 ∨ θ 1 < p → (tradePostedPrice p).q θ = 0 ∧ (tradePostedPrice p).tS θ = 0 ∧
        (tradePostedPrice p).tB θ = 0) := fun θ => by
    rw [(BayesianExamples.tradePrices_t p p θ).1, (BayesianExamples.tradePrices_t p p θ).2,
      BayesianExamples.tradePrices_q]
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    have : ¬(θ 0 ≤ p ∧ p ≤ θ 1) := by rwa [not_and_or, not_le, not_le]
    simp [this]
  exact ⟨h2, h3, h4, (proposition_4_12 h2 h3).2 (Or.inr ⟨p, fun θ _ => h4 θ⟩)⟩

/-- The mechanism in which both traders refuse to trade at the price `1/2` if they are indifferent:
trade iff `θ_S < 1/2 < θ_B`. -/
noncomputable def strictPriceTrade : TradeMechanism where
  q := {θ | θ 0 < 1 / 2 ∧ 1 / 2 < θ 1}.indicator 1
  tS := {θ : Fin 2 → ℝ | θ 0 < 1 / 2 ∧ 1 / 2 < θ 1}.indicator fun _ => 1 / 2
  tB := {θ : Fin 2 → ℝ | θ 0 < 1 / 2 ∧ 1 / 2 < θ 1}.indicator fun _ => 1 / 2

/-- The assumption that `{θ | q(θ) = 1}` is closed cannot be dropped in Proposition 4.12: with types
in `[0, 1]` the mechanism `strictPriceTrade` is deterministic, dominant strategy
incentive-compatible, ex post individually rational and exactly balanced, but it has neither of the
two forms of the proposition. -/
theorem proposition_4_12_closed_needed :
    IsDeterministicTrade (fun _ => 0) (fun _ => 1) strictPriceTrade ∧
      IsDSIC (fun _ => 0) (fun _ => 1) strictPriceTrade.toDirect ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) strictPriceTrade.toDirect ∧
      IsExactlyBalanced (fun _ => 0) (fun _ => 1) strictPriceTrade.toDirect (fun _ => 0) ∧
      ¬((∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ → strictPriceTrade.q θ = 0) ∨
        ∃ p : ℝ, ∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
          (θ 0 ≤ p ∧ p ≤ θ 1 → strictPriceTrade.q θ = 1) ∧
          (p < θ 0 ∨ θ 1 < p → strictPriceTrade.q θ = 0)) := by
  have h1 : ∀ θ : Fin 2 → ℝ, strictPriceTrade.q θ =
      if θ 0 < 1 / 2 ∧ 1 / 2 < θ 1 then 1 else 0 := fun θ => by
    simp only [strictPriceTrade, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have h2 : ∀ θ : Fin 2 → ℝ, strictPriceTrade.tS θ = 1 / 2 * strictPriceTrade.q θ ∧
      strictPriceTrade.tB θ = 1 / 2 * strictPriceTrade.q θ := fun θ => by
    simp only [strictPriceTrade, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  have h3 : ∀ θ : Fin 2 → ℝ, strictPriceTrade.q θ = 1 ↔ θ 0 < 1 / 2 ∧ 1 / 2 < θ 1 := fun θ => by
    rw [h1]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h⟩
  have hd : IsDeterministicTrade (fun _ => 0) (fun _ => 1) strictPriceTrade := fun θ _ => by
    rw [h1]
    split_ifs <;> simp
  have hf : IsFixedPriceTrade (fun _ => 0) (fun _ => 1) (1 / 2) strictPriceTrade := by
    refine ⟨fun θ _ => h2 θ, fun θ _ h => ⟨((h3 θ).1 h).1.le, ((h3 θ).1 h).2.le⟩,
      fun s _ b _ h s' _ h' => ?_, fun s _ b _ h b' _ h' => ?_⟩
    · rw [h3] at h ⊢
      exact ⟨h', h.2⟩
    · rw [h3] at h ⊢
      exact ⟨h.1, h'⟩
  obtain ⟨a1, a2, a3⟩ := (proposition_4_12_general hd).2 ⟨1 / 2, hf⟩
  refine ⟨hd, a1, a2, a3, ?_⟩
  · have mem : ∀ {s b : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ b → b ≤ 1 →
        IsTypeProfile (fun _ => 0) (fun _ => 1) ![s, b] := fun a1 a2 a3 a4 =>
      trade_isTypeProfile_mk.2 ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    rintro (h | ⟨p, h⟩)
    · have a1 := h ![0, 1] (mem le_rfl zero_le_one zero_le_one le_rfl)
      rw [(h3 _).2 (by norm_num)] at a1
      exact one_ne_zero a1
    · -- the types 0 and 1 trade, so `0 ≤ p ≤ 1`; then the types `(p, 1)` and `(0, p)` trade
      have a1 : 0 ≤ p ∧ p ≤ 1 := by
        by_contra hcon
        rw [not_and_or, not_le, not_le] at hcon
        have a2 := (h ![0, 1] (mem le_rfl zero_le_one zero_le_one le_rfl)).2 (by simpa using hcon)
        rw [(h3 _).2 (by norm_num)] at a2
        exact one_ne_zero a2
      have a2 := (h3 _).1 ((h ![p, 1] (mem a1.1 a1.2 zero_le_one le_rfl)).1 (by simpa using a1.2))
      have a3 := (h3 _).1 ((h ![0, p] (mem le_rfl zero_le_one a1.1 a1.2)).1 (by simpa using a1.1))
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a2 a3
      linarith [a2.1, a3.2]

/-! ### Canonical mechanisms and the budget -/

/-- A canonical mechanism is exactly balanced only in degenerate cases: if it is exactly balanced
and trade takes place at some type vector, then the highest type of one trader is the lowest type of
the other trader. So a fixed price mechanism with a price in the interior of both intervals is not
canonical. -/
theorem claim_4_4_canonical_balanced (hl : ∀ i, lo i < hi i) (h : IsCanonicalTrade lo hi M)
    (hB : IsExactlyBalanced lo hi M.toDirect fun _ => 0) :
    (∀ θ, IsTypeProfile lo hi θ → M.q θ = 0) ∨ hi 0 = lo 1 ∨ hi 1 = lo 0 := by
  obtain ⟨hIC, hIR, -⟩ := proposition_4_11 (fun i => (hl i).le) h
  obtain ⟨ψ, hψ, hC⟩ := h
  have hd := hC.isDeterministic
  obtain ⟨p, hp⟩ := (proposition_4_12_general hd).1 ⟨hIC, hIR, hB⟩
  by_cases hne : ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1
  swap
  · push Not at hne
    exact Or.inl fun θ hθ => (hd θ hθ).resolve_right (hne θ hθ)
  obtain ⟨θ, hθ, h1⟩ := hne
  have htr : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
      M.q ![s, b] = 1 → ψ 0 s ≤ ψ 1 b := fun s hs b hb h' => by
    by_contra hcon
    have := (hC.no_trade ![s, b] (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) (by simpa using hcon)).1
    exact zero_ne_one (this.symm.trans h')
  -- the price is a type of both traders, and these types trade
  have hψθ : ψ 0 (θ 0) ≤ ψ 1 (θ 1) := htr _ (hθ 0) _ (hθ 1) (by rwa [trade_eta])
  obtain ⟨-, a1, a2⟩ := hC.trade θ hθ hψθ
  rw [(hp.transfers θ hθ).1, h1, mul_one] at a1
  rw [(hp.transfers θ hθ).2, h1, mul_one] at a2
  have m0 := a1.1.1
  have m1 := a2.1.1
  have hq0 : M.q ![p, θ 1] = 1 :=
    (hC.trade _ (trade_isTypeProfile_mk.2 ⟨m0, hθ 1⟩) (by simpa using a1.1.2)).1
  obtain ⟨-, -, a3⟩ := hC.trade ![p, θ 1] (trade_isTypeProfile_mk.2 ⟨m0, hθ 1⟩)
    (by simpa using a1.1.2)
  rw [(hp.transfers _ (trade_isTypeProfile_mk.2 ⟨m0, hθ 1⟩)).2, hq0, mul_one] at a3
  have hpp : ψ 0 p ≤ ψ 1 p := by simpa using a3.1.2
  -- the buyer `hi_B` does not trade with sellers above the price
  have up : p < hi 0 → p < hi 1 → False := fun h0 h1 => by
    have b1 : ψ 1 p < ψ 1 (hi 1) := (hψ 1).1 m1 ⟨(hl 1).le, le_rfl⟩ h1
    have b2 : ∀ᶠ s in 𝓝[>] p, ψ 0 s < ψ 1 (hi 1) := by
      have c1 : Tendsto (ψ 0) (𝓝[>] p) (𝓝 (ψ 0 p)) := by
        refine ((hψ 0).2 p m0).mono_left ?_
        rw [← nhdsWithin_Ioc_eq_nhdsGT h0]
        exact nhdsWithin_mono _ fun x hx => ⟨m0.1.trans hx.1.le, hx.2⟩
      exact c1.eventually (gt_mem_nhds (hpp.trans_lt b1))
    obtain ⟨s, c2, c3⟩ := (b2.and (Ioc_mem_nhdsGT h0)).exists
    have ms : s ∈ Set.Icc (lo 0) (hi 0) := ⟨m0.1.trans c3.1.le, c3.2⟩
    have mp := trade_isTypeProfile_mk.2 ⟨ms, (⟨(hl 1).le, le_rfl⟩ : hi 1 ∈ Set.Icc (lo 1) (hi 1))⟩
    have c4 := (hp.willing _ mp (hC.trade _ mp (by simpa using c2.le)).1).1
    simp only [Matrix.cons_val_zero] at c4
    exact absurd c3.1 c4.not_gt
  -- the seller `lo_S` does not trade with buyers below the price
  have down : lo 0 < p → lo 1 < p → False := fun h0 h1 => by
    have b1 : ψ 0 (lo 0) < ψ 0 p := (hψ 0).1 ⟨le_rfl, (hl 0).le⟩ m0 h0
    have b2 : ∀ᶠ b in 𝓝[<] p, ψ 0 (lo 0) < ψ 1 b := by
      have c1 : Tendsto (ψ 1) (𝓝[<] p) (𝓝 (ψ 1 p)) := by
        refine ((hψ 1).2 p m1).mono_left ?_
        rw [← nhdsWithin_Ico_eq_nhdsLT h1]
        exact nhdsWithin_mono _ fun x hx => ⟨hx.1, hx.2.le.trans m1.2⟩
      exact c1.eventually (lt_mem_nhds (b1.trans_le hpp))
    obtain ⟨b, c2, c3⟩ := (b2.and (Ico_mem_nhdsLT h1)).exists
    have mb : b ∈ Set.Icc (lo 1) (hi 1) := ⟨c3.1, c3.2.le.trans m1.2⟩
    have mp := trade_isTypeProfile_mk.2 ⟨(⟨le_rfl, (hl 0).le⟩ : lo 0 ∈ Set.Icc (lo 0) (hi 0)), mb⟩
    have c4 := (hp.willing _ mp (hC.trade _ mp (by simpa using c2.le)).1).2
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at c4
    exact absurd c3.2 c4.not_gt
  refine Or.inr ?_
  rcases lt_or_eq_of_le m0.2 with h0 | h0
  · have h3 : p = hi 1 := le_antisymm m1.2 (not_lt.1 fun h3 => up h0 h3)
    have h4 : lo 0 = p := le_antisymm m0.1 (not_lt.1 fun h4 => down h4 (h3 ▸ hl 1))
    exact Or.inr (h3.symm.trans h4.symm)
  · have h4 : lo 1 = p := le_antisymm m1.1 (not_lt.1 fun h4 => down (h0 ▸ hl 0) h4)
    exact Or.inl (h0.symm.trans h4.symm)

/-- **Weak budget balance.** Suppose that the designer may keep a surplus but never pays a deficit,
`t_S(θ) ≤ t_B(θ)`. For every deterministic, dominant strategy incentive-compatible and ex post
individually rational mechanism there is a price `p` such that all trades of the mechanism are also
trades at the price `p`. Hence at every type vector the gains from trade under the posted price `p`
are at least those of the mechanism, and so is the sum of the traders' utilities. -/
theorem claim_4_4_weak_balance (hq : IsDeterministicTrade lo hi M) (hIC : IsDSIC lo hi M.toDirect)
    (hIR : IsExPostIR lo hi M.toDirect) (hB : ∀ θ, IsTypeProfile lo hi θ → M.tS θ ≤ M.tB θ) :
    ∃ p : ℝ, ∀ θ, IsTypeProfile lo hi θ →
      (M.q θ = 1 → θ 0 ≤ p ∧ p ≤ θ 1) ∧
      M.q θ * (θ 1 - θ 0) ≤ (tradePostedPrice p).q θ * (θ 1 - θ 0) ∧
      M.welfareAt θ ≤ (tradePostedPrice p).welfareAt θ := by
  obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 hIC
  have hIR' := isExPostIR_trade_iff.1 hIR
  -- a seller who trades is below every buyer who trades
  have key : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
      ∀ s' ∈ Set.Icc (lo 0) (hi 0), ∀ b' ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
      M.q ![s', b'] = 1 → s ≤ b' := by
    intro s hs b hb s' hs' b' hb' h h'
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a1, a2⟩ := hIR' s hs b hb
    obtain ⟨b1, b2⟩ := hIR' s' hs' b' hb'
    obtain ⟨c1, c2⟩ := hIR' s' hs' b hb
    have d1 := i0 b hb s' hs' s hs
    have d2 := i1 s' hs' b hb b' hb'
    have d3 := hB _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩)
    have d4 := hB _ (trade_isTypeProfile_mk.2 ⟨hs', hb'⟩)
    have d5 := hB _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    rw [h] at a1 a2 d1
    rw [h'] at b1 b2 d2
    rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩) with e | e <;> rw [e] at c1 c2 d1 d2 <;>
      linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, ∀ θ, IsTypeProfile lo hi θ → M.q θ = 1 → θ 0 ≤ p ∧ p ≤ θ 1 := by
    by_cases hne : ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1
    · obtain ⟨θ₀, hθ₀, h₀⟩ := hne
      have hk : ∀ θ, IsTypeProfile lo hi θ → M.q θ = 1 → ∀ θ', IsTypeProfile lo hi θ' →
          M.q θ' = 1 → θ 0 ≤ θ' 1 := fun θ hθ h θ' hθ' h' =>
        key _ (hθ 0) _ (hθ 1) _ (hθ' 0) _ (hθ' 1) (by rwa [trade_eta]) (by rwa [trade_eta])
      refine ⟨sSup {x | ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1 ∧ θ 0 = x}, fun θ hθ h => ⟨?_, ?_⟩⟩
      · refine le_csSup ⟨θ₀ 1, ?_⟩ ⟨θ, hθ, h, rfl⟩
        rintro x ⟨θ', hθ', h', rfl⟩
        exact hk θ' hθ' h' θ₀ hθ₀ h₀
      · refine csSup_le ⟨θ₀ 0, θ₀, hθ₀, h₀, rfl⟩ ?_
        rintro x ⟨θ', hθ', h', rfl⟩
        exact hk θ' hθ' h' θ hθ h
    · push Not at hne
      exact ⟨0, fun θ hθ h => absurd h (hne θ hθ)⟩
  refine ⟨p, fun θ hθ => ⟨hp θ hθ, ?_⟩⟩
  have h1 : M.q θ * (θ 1 - θ 0) ≤ (tradePostedPrice p).q θ * (θ 1 - θ 0) := by
    rw [BayesianExamples.tradePrices_q]
    rcases hq θ hθ with h | h
    · rw [h, zero_mul]
      split_ifs with h2
      · linarith [h2.1.trans h2.2]
      · rw [zero_mul]
    · rw [h, ite_eq_left (hp θ hθ h)]
  refine ⟨h1, ?_⟩
  have e : (tradePostedPrice p).tS θ = (tradePostedPrice p).tB θ := rfl
  rw [TradeMechanism.equation_3_60, TradeMechanism.equation_3_60, e]
  linarith [hB θ hθ]

/-- Under weak budget balance there are mechanisms without fixed price. With types in `[0, 1]` the
canonical mechanism `gapTrade (1/2)` is dominant strategy incentive-compatible, ex post individually
rational and never has a deficit, but its prices depend on the reports. -/
theorem claim_4_4_weak_balance_instance :
    IsDeterministicTrade (fun _ => 0) (fun _ => 1) (gapTrade (1 / 2)) ∧
      IsDSIC (fun _ => 0) (fun _ => 1) (gapTrade (1 / 2)).toDirect ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) (gapTrade (1 / 2)).toDirect ∧
      (∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        (gapTrade (1 / 2)).tS θ ≤ (gapTrade (1 / 2)).tB θ) ∧
      (gapTrade (1 / 2)).tB ![0, 1] = 1 / 2 ∧ (gapTrade (1 / 2)).tB ![1 / 2, 1] = 1 ∧
      ¬∃ p, IsFixedPriceTrade (fun _ => 0) (fun _ => 1) p (gapTrade (1 / 2)) := by
  have hC := gapTrade_isCanonical (s := 1 / 2) (by norm_num)
  obtain ⟨h1, h2, -⟩ := proposition_4_11 (fun _ => zero_le_one) hC
  have a1 := gapTrade_of_le (s := 1 / 2) (θ := ![0, 1]) (by norm_num)
  have a2 := gapTrade_of_le (s := 1 / 2) (θ := ![1 / 2, 1]) (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a1 a2
  obtain ⟨ψ, -, hψ⟩ := hC
  refine ⟨hψ.isDeterministic, h1, h2, (gapTrade_surplus _).2.2 le_rfl, by rw [a1.2.2]; norm_num,
    by rw [a2.2.2]; norm_num, ?_⟩
  rintro ⟨p, hp⟩
  have b1 := (hp.transfers ![0, 1] (trade_isTypeProfile_mk.2 (by simp))).2
  have b2 := (hp.transfers ![1 / 2, 1] (trade_isTypeProfile_mk.2 (by norm_num))).2
  rw [a1.1, a1.2.2] at b1
  rw [a2.1, a2.2.2] at b2
  linarith

/-! ### The deficit of the pivot mechanism -/

/-- The budget of the pivot mechanism (Börgers, Definition 3.10), which is canonical: if there is
trade, the seller receives `min {hi_S, θ_B}` and the buyer pays `max {lo_B, θ_S}`. If
`lo_B ≤ hi_S` there is never a surplus. There is a deficit at every type vector with
`θ_S < θ_B`, `θ_S < hi_S`, `lo_B < θ_B`, provided that `lo_B < hi_S`. -/
theorem claim_4_4_pivot_deficit (D : Fin 2 → TypeDensity) {θ : Fin 2 → ℝ}
    (hθ : BayesianExamples.IsProfile D θ) :
    (θ 0 ≤ θ 1 → (BayesianExamples.tradePivot D).tS θ = min (D 0).hi (θ 1) ∧
      (BayesianExamples.tradePivot D).tB θ = max (D 1).lo (θ 0)) ∧
    ((D 1).lo ≤ (D 0).hi →
      (BayesianExamples.tradePivot D).tB θ ≤ (BayesianExamples.tradePivot D).tS θ) ∧
    ((D 1).lo < (D 0).hi → θ 0 < θ 1 → θ 0 < (D 0).hi → (D 1).lo < θ 1 →
      (BayesianExamples.tradePivot D).tB θ < (BayesianExamples.tradePivot D).tS θ) := by
  have key := fun h : θ 0 ≤ θ 1 => tradePivot_transfers D h
  refine ⟨key, fun h => sub_nonpos.1 (BayesianExamples.tradePivot_surplus_nonpos h hθ),
    fun h h2 h3 h4 => ?_⟩
  rw [(key h2.le).1, (key h2.le).2]
  exact max_lt (lt_min h h4) (lt_min h3 h2)

/-- **First-best trade needs a subsidy.** Let the good be traded if `θ_S < θ_B` and not if
`θ_S > θ_B`, with any decision for equal values, in a dominant strategy incentive-compatible and ex
post individually rational mechanism. If `lo_B < hi_S`, then `t_S(θ) > t_B(θ)` at every type vector
with `θ_S < θ_B`, `θ_S < hi_S` and `lo_B < θ_B`; there are such type vectors if the type intervals
overlap, that is if also `lo_S < hi_B`. No distribution of the types is involved; compare
Proposition 3.12. -/
theorem claim_4_4_efficient_weak_balance (hIC : IsDSIC lo hi M.toDirect)
    (hIR : IsExPostIR lo hi M.toDirect)
    (he : ∀ θ, IsTypeProfile lo hi θ → (θ 0 < θ 1 → M.q θ = 1) ∧ (θ 1 < θ 0 → M.q θ = 0))
    (h1 : lo 1 < hi 0) {θ : Fin 2 → ℝ} (hθ : IsTypeProfile lo hi θ)
    (h3 : θ 0 < θ 1) (h4 : θ 0 < hi 0) (h5 : lo 1 < θ 1) : M.tB θ < M.tS θ := by
  obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 hIC
  have hIR' := isExPostIR_trade_iff.1 hIR
  have he' : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), s < b → M.q ![s, b] = 1 :=
    fun s hs b hb h => (he _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)).1 (by simpa using h)
  have e1 := he' _ (hθ 0) _ (hθ 1) h3
  -- the seller receives at least every `s < min {hi_S, θ_B}`
  have hS : ∀ s ∈ Set.Icc (lo 0) (hi 0), s < θ 1 → s ≤ M.tS ![θ 0, θ 1] := fun s hs h => by
    have a1 := i0 _ (hθ 1) _ (hθ 0) s hs
    have a2 := (hIR' s hs _ (hθ 1)).1
    rw [he' s hs _ (hθ 1) h] at a1 a2
    rw [e1] at a1
    linarith
  -- the buyer pays at most every `b > max {lo_B, θ_S}`
  have hB : ∀ b ∈ Set.Icc (lo 1) (hi 1), θ 0 < b → M.tB ![θ 0, θ 1] ≤ b := fun b hb h => by
    have a1 := i1 _ (hθ 0) _ (hθ 1) b hb
    have a2 := (hIR' _ (hθ 0) b hb).2
    rw [he' _ (hθ 0) b hb h] at a1 a2
    rw [e1] at a1
    linarith
  -- two numbers between `max {lo_B, θ_S}` and `min {hi_S, θ_B}`
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt (lt_min h1 h5) (lt_min h4 h3))
  obtain ⟨y, hy1, hy2⟩ := exists_between hx2
  have b1 := hB x ⟨(le_max_left _ _).trans hx1.le,
    (hx2.le.trans (min_le_right _ _)).trans (hθ 1).2⟩ ((le_max_right _ _).trans_lt hx1)
  have b2 := hS y ⟨(hθ 0).1.trans ((le_max_right _ _).trans (hx1.trans hy1).le),
    hy2.le.trans (min_le_left _ _)⟩ (hy2.trans_le (min_le_right _ _))
  rw [trade_eta] at b1 b2
  linarith

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random trading rules with an exactly balanced budget

An extension of Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 4.12
(p. 93), to random trading rules; the book considers deterministic rules only. This module contains
the structure of the trading rule, the next one, `TradeRandomPrices`, the characterisation.

Let a mechanism with a random rule `q` be dominant strategy incentive-compatible, ex post
individually rational and ex post exactly budget balanced (`IsBalancedTrade`).

* There is no trade and no transfer if `θ_B < θ_S` (`IsBalancedTrade.no_trade`).
* `claim_4_4_random_additive`: for `s ≤ s' < b ≤ b'` the rule satisfies
  `q(s, b') - q(s, b) = q(s', b') - q(s', b)`: the additional probability of trade with a higher
  type of the buyer does not depend on the type of the seller. No regularity of `q` is assumed.
* `IsBalancedTrade.disjoint_le`: for `x < s` the probabilities `q(lo_S, x)` and `q(s, b)` add up to
  at most `q(lo_S, b)`, as for probabilities of disjoint sets of prices.
-/

namespace Borgers.DominantExamples

open MeasureTheory
open Borgers.BayesianExamples (TradeMechanism tradePostedPrice)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-- The mechanisms of Section 4.4.4 with random trading rules: dominant strategy
incentive-compatible, ex post individually rational and ex post exactly budget balanced. -/
structure IsBalancedTrade (lo hi : Fin 2 → ℝ) (M : TradeMechanism) : Prop where
  random : IsRandomTrade lo hi M
  dsic : IsDSIC lo hi M.toDirect
  rational : IsExPostIR lo hi M.toDirect
  balanced : IsExactlyBalanced lo hi M.toDirect fun _ => 0

/-- Instances of `IsBalancedTrade`: the posted prices, for all intervals of types. -/
theorem tradePostedPrice_isBalancedTrade (lo hi : Fin 2 → ℝ) (p : ℝ) :
    IsBalancedTrade lo hi (tradePostedPrice p) := by
  obtain ⟨h1, -, -, h2, h3, h4⟩ := tradePostedPrice_fixedPrice lo hi p
  exact ⟨h1.isRandomTrade, h2, h3, h4⟩

/-- A function on `[a, c]` that is constant on short intervals is constant. -/
theorem eq_of_locally_constant {f : ℝ → ℝ} {a c ε : ℝ} (hac : a ≤ c) (hε : 0 < ε)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ c → y - x ≤ ε → f x = f y) : f a = f c := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) / ε)
  have hn0 : (0 : ℝ) < n := (div_nonneg (sub_nonneg.2 hac) hε.le).trans_lt hn
  have hstep : 0 ≤ (c - a) / n := div_nonneg (sub_nonneg.2 hac) hn0.le
  have hle : (c - a) / n ≤ ε := by
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hn
    linarith
  have hmul : (n : ℝ) * ((c - a) / n) = c - a := mul_div_cancel₀ _ hn0.ne'
  have key : ∀ k : ℕ, k ≤ n → f a = f (a + k * ((c - a) / n)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk)]
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      have h2 := mul_le_mul_of_nonneg_right h1 hstep
      have h3 : (0 : ℝ) ≤ k * ((c - a) / n) := mul_nonneg k.cast_nonneg hstep
      push_cast at h2 ⊢
      refine h _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  have := key n le_rfl
  rwa [hmul, add_sub_cancel] at this

namespace IsBalancedTrade

variable (h : IsBalancedTrade lo hi M)
include h

theorem bounds {s b : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1)) :
    M.tB ![s, b] = M.tS ![s, b] ∧ s * M.q ![s, b] ≤ M.tS ![s, b] ∧
      M.tS ![s, b] ≤ b * M.q ![s, b] ∧ 0 ≤ M.q ![s, b] ∧ M.q ![s, b] ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := trade_transfer_bounds h.rational (isBalanced_trade_iff.1 h.balanced) hs hb
  exact ⟨h1, h2, h3, h.random _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)⟩

/-- There is no trade and no transfer if the buyer values the good less than the seller. -/
theorem no_trade {s b : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hlt : b < s) : M.q ![s, b] = 0 ∧ M.tS ![s, b] = 0 := by
  obtain ⟨-, h2, h3, h4, -⟩ := h.bounds hs hb
  have h5 : M.q ![s, b] = 0 := by
    refine le_antisymm (not_lt.1 fun h6 => ?_) h4
    linarith [mul_pos (sub_pos.2 hlt) h6]
  rw [h5] at h2 h3
  exact ⟨h5, le_antisymm (by linarith) (by linarith)⟩

theorem antitone {b : ℝ} (hb : b ∈ Set.Icc (lo 1) (hi 1)) :
    AntitoneOn (fun s => M.q ![s, b]) (Set.Icc (lo 0) (hi 0)) := fun x hx y hy hxy =>
  (((claim_4_4_random_rules fun i => by
    fin_cases i
    · exact hx.1.trans hx.2
    · exact hb.1.trans hb.2).1 h.dsic).1 b hb).1 hx hy hxy

theorem monotone {s : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0)) :
    MonotoneOn (fun b => M.q ![s, b]) (Set.Icc (lo 1) (hi 1)) := fun x hx y hy hxy =>
  (((claim_4_4_random_rules fun i => by
    fin_cases i
    · exact hs.1.trans hs.2
    · exact hx.1.trans hx.2).1 h.dsic).2 s hs).1 hx hy hxy

theorem integrable_seller {b x y : ℝ} (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hx : x ∈ Set.Icc (lo 0) (hi 0)) (hy : y ∈ Set.Icc (lo 0) (hi 0)) :
    IntervalIntegrable (fun s => M.q ![s, b]) volume x y :=
  ((h.antitone hb).mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable

theorem integrable_buyer {s x y : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hx : x ∈ Set.Icc (lo 1) (hi 1)) (hy : y ∈ Set.Icc (lo 1) (hi 1)) :
    IntervalIntegrable (fun b => M.q ![s, b]) volume x y :=
  ((h.monotone hs).mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable

/-- The utilities of the seller differ by integrals of the probability of trade. -/
theorem seller_diff {b x y : ℝ} (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hx : x ∈ Set.Icc (lo 0) (hi 0)) (hy : y ∈ Set.Icc (lo 0) (hi 0)) :
    M.tS ![x, b] - x * M.q ![x, b] =
      M.tS ![y, b] - y * M.q ![y, b] + ∫ s in x..y, M.q ![s, b] := by
  have hl : ∀ i, lo i ≤ hi i := fun i => by
    fin_cases i
    · exact hx.1.trans hx.2
    · exact hb.1.trans hb.2
  have h1 := (((claim_4_4_random_rules hl).1 h.dsic).1 b hb).2
  have h2 := intervalIntegral.integral_add_adjacent_intervals (h.integrable_seller hb hx hy)
    (h.integrable_seller hb hy ⟨hl 0, le_rfl⟩)
  rw [h1 x hx, h1 y hy, ← h2]
  ring

/-- The utilities of the buyer differ by integrals of the probability of trade. -/
theorem buyer_diff {s x y : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hx : x ∈ Set.Icc (lo 1) (hi 1)) (hy : y ∈ Set.Icc (lo 1) (hi 1)) :
    y * M.q ![s, y] - M.tS ![s, y] =
      x * M.q ![s, x] - M.tS ![s, x] + ∫ b in x..y, M.q ![s, b] := by
  have hl : ∀ i, lo i ≤ hi i := fun i => by
    fin_cases i
    · exact hs.1.trans hs.2
    · exact hx.1.trans hx.2
  have h1 := (((claim_4_4_random_rules hl).1 h.dsic).2 s hs).2
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (h.integrable_buyer hs ⟨le_rfl, hl 1⟩ hx) (h.integrable_buyer hs hx hy)
  rw [← (h.bounds hs hy).1, ← (h.bounds hs hx).1, h1 x hx, h1 y hy, ← h2]
  ring

/-- The basic identity: the sum of the traders' utilities is `(θ_B - θ_S) q(θ)`, because the budget
is balanced. For the second differences on a rectangle of types this gives an equation for `q`. -/
theorem rectangle {s s' b b' : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hs' : s' ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hb' : b' ∈ Set.Icc (lo 1) (hi 1)) :
    (∫ x in s..s', ((M.q ![x, b'] - M.q ![x, b]) - (M.q ![s', b'] - M.q ![s', b]))) +
        ∫ y in b..b', ((M.q ![s, y] - M.q ![s', y]) - (M.q ![s, b'] - M.q ![s', b'])) =
      (b - s) * ((M.q ![s, b'] - M.q ![s, b]) - (M.q ![s', b'] - M.q ![s', b])) := by
  rw [intervalIntegral.integral_sub ((h.integrable_seller hb' hs hs').sub
      (h.integrable_seller hb hs hs')) intervalIntegrable_const,
    intervalIntegral.integral_sub (h.integrable_seller hb' hs hs') (h.integrable_seller hb hs hs'),
    intervalIntegral.integral_sub ((h.integrable_buyer hs hb hb').sub
      (h.integrable_buyer hs' hb hb')) intervalIntegrable_const,
    intervalIntegral.integral_sub (h.integrable_buyer hs hb hb') (h.integrable_buyer hs' hb hb'),
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have e1 := h.seller_diff hb hs hs'
  have e2 := h.seller_diff hb' hs hs'
  have e3 := h.buyer_diff hs hb hb'
  have e4 := h.buyer_diff hs' hb hb'
  linear_combination e1 - e2 - e3 + e4

/-- On a rectangle of types that is small relative to the gains from trade the second difference of
`q` is zero: by `rectangle` it is at most half of a bound for the second differences on all smaller
rectangles, so it is at most `2 / 2^n` for every `n`. -/
theorem additive_small {s s' b b' : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hs' : s' ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hb' : b' ∈ Set.Icc (lo 1) (hi 1)) (hss : s ≤ s') (hbb : b ≤ b') (hlt : s' < b)
    (h1 : 4 * (s' - s) ≤ b - s') (h2 : 4 * (b' - b) ≤ b - s') :
    (M.q ![s, b'] - M.q ![s, b]) - (M.q ![s', b'] - M.q ![s', b]) = 0 := by
  have mS : ∀ {x}, s ≤ x → x ≤ s' → x ∈ Set.Icc (lo 0) (hi 0) := fun a1 a2 =>
    ⟨hs.1.trans a1, a2.trans hs'.2⟩
  have mB : ∀ {x}, b ≤ x → x ≤ b' → x ∈ Set.Icc (lo 1) (hi 1) := fun a1 a2 =>
    ⟨hb.1.trans a1, a2.trans hb'.2⟩
  have key : ∀ n : ℕ, ∀ u u' v v', s ≤ u → u ≤ u' → u' ≤ s' → b ≤ v → v ≤ v' → v' ≤ b' →
      |(M.q ![u, v'] - M.q ![u, v]) - (M.q ![u', v'] - M.q ![u', v])| ≤ 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro u u' v v' a1 a2 a3 a4 a5 a6
      obtain ⟨-, -, -, c1, c2⟩ := h.bounds (mS a1 (a2.trans a3)) (mB (a4.trans a5) a6)
      obtain ⟨-, -, -, c3, c4⟩ := h.bounds (mS a1 (a2.trans a3)) (mB a4 (a5.trans a6))
      obtain ⟨-, -, -, c5, c6⟩ := h.bounds (mS (a1.trans a2) a3) (mB (a4.trans a5) a6)
      obtain ⟨-, -, -, c7, c8⟩ := h.bounds (mS (a1.trans a2) a3) (mB a4 (a5.trans a6))
      rw [pow_zero, mul_one, abs_le]
      constructor <;> linarith
    | succ n ih =>
      intro u u' v v' a1 a2 a3 a4 a5 a6
      set B : ℝ := 2 * (1 / 2) ^ n with hB
      have hB0 : 0 ≤ B := by positivity
      have e := h.rectangle (mS a1 (a2.trans a3)) (mS (a1.trans a2) a3) (mB a4 (a5.trans a6))
        (mB (a4.trans a5) a6)
      have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u') (C := B)
        (f := fun x => (M.q ![x, v'] - M.q ![x, v]) - (M.q ![u', v'] - M.q ![u', v]))
        fun x hx => by
          rw [Set.uIoc_of_le a2] at hx
          exact ih x u' v v' (a1.trans hx.1.le) hx.2 a3 a4 a5 a6
      have i2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := v') (C := B)
        (f := fun y => (M.q ![u, y] - M.q ![u', y]) - (M.q ![u, v'] - M.q ![u', v']))
        fun y hy => by
          rw [Set.uIoc_of_le a5] at hy
          have := ih u u' y v' a1 a2 a3 (a4.trans hy.1.le) hy.2 a6
          rw [Real.norm_eq_abs, ← abs_neg]
          convert this using 2
          ring
      rw [Real.norm_eq_abs] at i1 i2
      rw [abs_of_nonneg (sub_nonneg.2 a2)] at i1
      rw [abs_of_nonneg (sub_nonneg.2 a5)] at i2
      set R := (M.q ![u, v'] - M.q ![u, v]) - (M.q ![u', v'] - M.q ![u', v])
      have hd : 0 < b - s' := sub_pos.2 hlt
      have i3 : (v - u) * |R| ≤ B * (u' - u) + B * (v' - v) := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ v - u), ← abs_mul, ← e]
        exact (abs_add_le _ _).trans (add_le_add i1 i2)
      have i4 : (b - s') * |R| ≤ (v - u) * |R| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg R)
      have i5 : B * (u' - u) + B * (v' - v) ≤ B * ((b - s') / 2) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hB0
      have i6 : (b - s') * |R| ≤ (b - s') * (B / 2) := by linarith
      have i7 := le_of_mul_le_mul_left i6 hd
      have : B / 2 = 2 * (1 / 2) ^ (n + 1) := by rw [hB, pow_succ]; ring
      rwa [this] at i7
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (abs_nonneg _))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have := key n s s' b b' le_rfl hss le_rfl le_rfl hbb le_rfl
  linarith

end IsBalancedTrade

/-- **The rule of a balanced mechanism is additive.** For `s ≤ s' < b ≤ b'` the additional
probability of trade that seller `s` has with buyer `b'` instead of `b` is the same as for seller
`s'`: `q(s, b') - q(s, b) = q(s', b') - q(s', b)`. The trading rule may be random and need not be
continuous. For differentiable rules this is `∂²q / ∂θ_S ∂θ_B = 0`. -/
theorem claim_4_4_random_additive (h : IsBalancedTrade lo hi M) {s s' b b' : ℝ}
    (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hs' : s' ∈ Set.Icc (lo 0) (hi 0))
    (hb : b ∈ Set.Icc (lo 1) (hi 1)) (hb' : b' ∈ Set.Icc (lo 1) (hi 1)) (hss : s ≤ s')
    (hbb : b ≤ b') (hlt : s' < b) :
    M.q ![s, b'] - M.q ![s, b] = M.q ![s', b'] - M.q ![s', b] := by
  have mS : ∀ {x}, s ≤ x → x ≤ s' → x ∈ Set.Icc (lo 0) (hi 0) := fun a1 a2 =>
    ⟨hs.1.trans a1, a2.trans hs'.2⟩
  have mB : ∀ {x}, b ≤ x → x ≤ b' → x ∈ Set.Icc (lo 1) (hi 1) := fun a1 a2 =>
    ⟨hb.1.trans a1, a2.trans hb'.2⟩
  have hε : 0 < (b - s') / 4 := by linarith
  -- first for a short interval of types of the buyer
  have step : ∀ v v', b ≤ v → v ≤ v' → v' ≤ b' → v' - v ≤ (b - s') / 4 →
      M.q ![s, v'] - M.q ![s, v] = M.q ![s', v'] - M.q ![s', v] := by
    intro v v' a1 a2 a3 a4
    refine eq_of_locally_constant (f := fun x => M.q ![x, v'] - M.q ![x, v]) hss hε
      fun x y c1 c2 c3 c4 => ?_
    exact sub_eq_zero.1 (h.additive_small (mS c1 (c2.trans c3)) (mS (c1.trans c2) c3)
      (mB a1 (a2.trans a3)) (mB (a1.trans a2) a3) c2 a2 (by linarith) (by linarith) (by linarith))
  have := eq_of_locally_constant (f := fun y => M.q ![s, y] - M.q ![s', y]) hbb hε
    fun x y c1 c2 c3 c4 => by
      have := step x y c1 c2 c3 c4
      linarith
  linarith

/-- For `x < s ≤ b` the probability of trade of the types `(lo_S, x)` and that of the types `(s, b)`
add up to at most that of `(lo_S, b)`. If the good is sold at a random price, these are the
probabilities of the disjoint sets of prices `[lo_S, x]` and `[s, b]`. -/
theorem IsBalancedTrade.disjoint_le (h : IsBalancedTrade lo hi M) {x s b : ℝ}
    (hx : x ∈ Set.Icc (lo 1) (hi 1)) (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hb : b ∈ Set.Icc (lo 1) (hi 1)) (hxs : x < s) (hsb : s ≤ b) :
    M.q ![lo 0, x] + M.q ![s, b] ≤ M.q ![lo 0, b] := by
  have ha : lo 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨le_rfl, hs.1.trans hs.2⟩
  rcases lt_or_ge x (lo 0) with hxa | hxa
  · rw [(h.no_trade ha hx hxa).1, zero_add]
    exact h.antitone hb ha hs hs.1
  by_contra hcon
  rw [not_le] at hcon
  -- all numbers in `(x, s)` are types of both agents
  obtain ⟨u, hu1, hu2⟩ := exists_between hxs
  obtain ⟨v, hv1, hv2⟩ := exists_between hu2
  have m0 : ∀ {y}, x < y → y < s → y ∈ Set.Icc (lo 0) (hi 0) := fun a1 a2 =>
    ⟨hxa.trans a1.le, a2.le.trans hs.2⟩
  have m1 : ∀ {y}, x < y → y < s → y ∈ Set.Icc (lo 1) (hi 1) := fun a1 a2 =>
    ⟨hx.1.trans a1.le, (a2.le.trans hsb).trans hb.2⟩
  have hu := m0 hu1 hu2
  have hv := m1 (hu1.trans hv1) hv2
  have e1 := h.seller_diff hv hu (m0 (hu1.trans hv1) hv2)
  have e2 := h.buyer_diff hu (m1 hu1 hu2) hv
  have p1 := (h.bounds (m0 (hu1.trans hv1) hv2) hv).2.1
  have p2 := (h.bounds hu (m1 hu1 hu2)).2.2.1
  have i1 := h.integrable_seller hv hu (m0 (hu1.trans hv1) hv2)
  have i2 := h.integrable_buyer hu (m1 hu1 hu2) hv
  set δ := M.q ![lo 0, x] + M.q ![s, b] - M.q ![lo 0, b] with hδ
  have i3 : ∫ _ in u..v, (M.q ![u, v] + δ) ≤ ∫ y in u..v, (M.q ![y, v] + M.q ![u, y]) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hv1.le intervalIntegrable_const (i1.add i2)
      fun y hy => ?_
    have my0 := m0 (hu1.trans hy.1) (hy.2.trans hv2)
    have my1 := m1 (hu1.trans hy.1) (hy.2.trans hv2)
    have c1 := claim_4_4_random_additive h ha my0 hv hb my0.1 (hv2.le.trans hsb) hy.2
    have c2 := claim_4_4_random_additive h ha hu hv hb hu.1 (hv2.le.trans hsb) hv1
    have c3 := claim_4_4_random_additive h ha hu my1 hb hu.1 ((hy.2.trans hv2).le.trans hsb) hy.1
    have c4 : M.q ![lo 0, x] ≤ M.q ![lo 0, y] := h.monotone ha hx my1 (hu1.trans hy.1).le
    have c5 : M.q ![s, b] ≤ M.q ![y, b] := h.antitone hb my0 hs (hy.2.trans hv2).le
    linarith
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const, smul_eq_mul] at i3
  have p3 := mul_pos (sub_pos.2 hv1) (sub_pos.2 hcon)
  have p4 : (v - u) * (M.q ![u, v] + δ) = v * M.q ![u, v] - u * M.q ![u, v] + (v - u) * δ := by ring
  rw [p4] at i3
  linarith

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random trading rules with an exactly balanced budget: random prices

An extension of Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 4.12
(p. 93), to random trading rules.

* `priceMixture μ`: a price `p` is drawn from the distribution `μ`, independently of the reports,
  and the good is traded at this price iff both agree. The total mass of `μ` is at most one; with
  the remaining probability there is no trade.
* `priceMixture_spec`: these mechanisms are dominant strategy incentive-compatible, ex post
  individually rational and ex post exactly budget balanced; `priceMixture_average` says that they
  are averages of posted prices.
* `claim_4_4_random_prices`: there are no other mechanisms with these properties if the probability
  of trade is upper semicontinuous on `Θ`. For a deterministic rule upper semicontinuity means that
  the set `{θ | q(θ) = 1}` is closed (`isClosed_iff_upperSemicontinuousOn`), which is the assumption
  of Proposition 4.12. It settles the behaviour of indifferent types and cannot be dropped, see
  `proposition_4_12_closed_needed`.

The distribution of the price is constructed from the additivity of the trading rule: the
probability of a price in `[s, b]` has to be `q(s, b)`.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (TradeMechanism tradePostedPrice)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-! ### Mixtures of prices -/

/-- The designer draws a price `p` from `μ`, and the good is traded at this price iff
`θ_S ≤ p ≤ θ_B`. The probability of trade is `μ [θ_S, θ_B]`, the expected transfer is
`∫_{[θ_S, θ_B]} p dμ(p)`. -/
noncomputable def priceMixture (μ : Measure ℝ) : TradeMechanism where
  q θ := μ.real (Set.Icc (θ 0) (θ 1))
  tS θ := ∫ p in Set.Icc (θ 0) (θ 1), p ∂μ
  tB θ := ∫ p in Set.Icc (θ 0) (θ 1), p ∂μ

/-- A mixture of prices is an average of posted price mechanisms. -/
theorem priceMixture_average (μ : Measure ℝ) (θ : Fin 2 → ℝ) :
    (priceMixture μ).q θ = ∫ p, (tradePostedPrice p).q θ ∂μ ∧
      (priceMixture μ).tS θ = ∫ p, (tradePostedPrice p).tS θ ∂μ ∧
      (priceMixture μ).tB θ = ∫ p, (tradePostedPrice p).tB θ ∂μ := by
  have e1 : (fun p => (tradePostedPrice p).q θ) = (Set.Icc (θ 0) (θ 1)).indicator 1 := by
    funext p
    rw [BayesianExamples.tradePrices_q, Set.indicator_apply]
    rfl
  have e2 : (fun p => (tradePostedPrice p).tS θ) = (Set.Icc (θ 0) (θ 1)).indicator fun p => p := by
    funext p
    rw [(BayesianExamples.tradePrices_t p p θ).1, Set.indicator_apply]
    rfl
  have e3 : ∀ p, (tradePostedPrice p).tB θ = (tradePostedPrice p).tS θ := fun p => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, integral_indicator_one measurableSet_Icc]; rfl
  · rw [e2, integral_indicator measurableSet_Icc]; rfl
  · simp only [e3]
    rw [e2, integral_indicator measurableSet_Icc]; rfl

/-- The seller's gain, or the buyer's gain, from a mixture of prices is an integral of the gains
from the single prices. -/
theorem priceMixture_gain (μ : Measure ℝ) [IsFiniteMeasure μ] (x s b : ℝ) :
    Integrable ((Set.Icc s b).indicator fun p => p - x) μ ∧
      (priceMixture μ).tS ![s, b] - x * (priceMixture μ).q ![s, b] =
        ∫ p, (Set.Icc s b).indicator (fun p => p - x) p ∂μ := by
  have h1 : IntegrableOn (fun p : ℝ => p) (Set.Icc s b) μ := continuous_id.integrableOn_Icc
  have h2 : IntegrableOn (fun _ : ℝ => x) (Set.Icc s b) μ := continuous_const.integrableOn_Icc
  refine ⟨(h1.sub h2).integrable_indicator measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_sub h1 h2, setIntegral_const, smul_eq_mul,
    mul_comm x]
  simp [priceMixture]

/-- Every mixture of prices is dominant strategy incentive-compatible, ex post individually rational
and ex post exactly budget balanced. No assumption on the intervals of types is needed. -/
theorem priceMixture_spec (lo hi : Fin 2 → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ Set.univ ≤ 1) : IsBalancedTrade lo hi (priceMixture μ) := by
  have h1 : IsRandomTrade lo hi (priceMixture μ) := fun θ _ => by
    refine ⟨measureReal_nonneg, ?_⟩
    have := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ
      (Set.Icc (θ 0) (θ 1)))).trans hμ)
    rwa [ENNReal.toReal_one] at this
  have hz : ∀ (x p : ℝ) (s : Set ℝ), (p ∈ s → 0 ≤ p - x) →
      0 ≤ s.indicator (fun p => p - x) p := fun x p s hp => by
    by_cases hps : p ∈ s
    · rw [Set.indicator_of_mem hps]; exact hp hps
    · rw [Set.indicator_of_notMem hps]
  have hz' : ∀ (x p : ℝ) (s : Set ℝ), (p ∈ s → p - x ≤ 0) →
      s.indicator (fun p => p - x) p ≤ 0 := fun x p s hp => by
    by_cases hps : p ∈ s
    · rw [Set.indicator_of_mem hps]; exact hp hps
    · rw [Set.indicator_of_notMem hps]
  have hB : ∀ θ, (priceMixture μ).tB θ = (priceMixture μ).tS θ := fun θ => rfl
  refine ⟨h1, isDSIC_trade_iff.2 ⟨fun b _ x _ z _ => ?_, fun s _ x _ z _ => ?_⟩,
    isExPostIR_trade_iff.2 fun s _ b _ => ⟨?_, ?_⟩, isBalanced_trade_iff.2 fun θ _ => hB θ⟩
  · obtain ⟨a1, a2⟩ := priceMixture_gain μ x z b
    obtain ⟨b1, b2⟩ := priceMixture_gain μ x x b
    have := integral_mono a1 b1 fun p => by
      by_cases hp : p ∈ Set.Icc z b
      · rw [Set.indicator_of_mem hp]
        rcases le_or_gt x p with hxp | hxp
        · have hp' : p ∈ Set.Icc x b := ⟨hxp, hp.2⟩
          rw [Set.indicator_of_mem hp']
        · have hp' : p ∉ Set.Icc x b := fun h' => hxp.not_ge h'.1
          rw [Set.indicator_of_notMem hp']
          linarith
      · rw [Set.indicator_of_notMem hp]
        exact hz x p _ fun h' => sub_nonneg.2 h'.1
    rw [← a2, ← b2] at this
    linarith
  · obtain ⟨a1, a2⟩ := priceMixture_gain μ x s z
    obtain ⟨b1, b2⟩ := priceMixture_gain μ x s x
    have := integral_mono b1 a1 fun p => by
      by_cases hp : p ∈ Set.Icc s z
      · rw [Set.indicator_of_mem hp]
        rcases le_or_gt p x with hxp | hxp
        · have hp' : p ∈ Set.Icc s x := ⟨hp.1, hxp⟩
          rw [Set.indicator_of_mem hp']
        · have hp' : p ∉ Set.Icc s x := fun h' => hxp.not_ge h'.2
          rw [Set.indicator_of_notMem hp']
          linarith
      · rw [Set.indicator_of_notMem hp]
        exact hz' x p _ fun h' => sub_nonpos.2 h'.2
    rw [← a2, ← b2] at this
    rw [hB, hB]
    linarith
  · obtain ⟨-, a2⟩ := priceMixture_gain μ s s b
    have := integral_nonneg (μ := μ) (f := (Set.Icc s b).indicator fun p => p - s)
      fun p => hz s p (Set.Icc s b) fun h' => sub_nonneg.2 h'.1
    rw [← a2] at this
    linarith
  · obtain ⟨-, a2⟩ := priceMixture_gain μ b s b
    have := integral_nonpos (μ := μ) (f := (Set.Icc s b).indicator fun p => p - b)
      fun p => hz' b p (Set.Icc s b) fun h' => sub_nonpos.2 h'.2
    rw [← a2] at this
    rw [hB]
    linarith

/-! ### The distribution of the price -/

/-- For deterministic rules the assumption of `claim_4_4_random_prices` is that of Proposition
4.12. -/
theorem isClosed_iff_upperSemicontinuousOn (hq : IsDeterministicTrade lo hi M) :
    IsClosed {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1} ↔
      UpperSemicontinuousOn M.q {θ | IsTypeProfile lo hi θ} := by
  have hΘ : IsClosed {θ : Fin 2 → ℝ | IsTypeProfile lo hi θ} := by
    have e : {θ : Fin 2 → ℝ | IsTypeProfile lo hi θ} =
        Set.univ.pi fun i => Set.Icc (lo i) (hi i) := by
      ext θ
      rw [Set.mem_univ_pi]
      exact Iff.rfl
    rw [e]
    exact isClosed_set_pi fun i _ => isClosed_Icc
  constructor
  · intro hc θ hθ y hy
    rcases hq θ hθ with h0 | h0
    · have h1 : {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1}ᶜ ∈ 𝓝 θ :=
        hc.isOpen_compl.mem_nhds fun h' => zero_ne_one (h0.symm.trans h'.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with θ' h2 h3
      rcases hq θ' h3 with h4 | h4
      · rw [h4, ← h0]; exact hy
      · exact absurd ⟨h3, h4⟩ h2
    · filter_upwards [self_mem_nhdsWithin] with θ' h3
      refine lt_of_le_of_lt ?_ hy
      rw [h0]
      rcases hq θ' h3 with h4 | h4 <;> rw [h4]
      exact zero_le_one
  · intro hu
    refine isClosed_of_closure_subset fun θ hθ => ?_
    have h1 : IsTypeProfile lo hi θ := closure_minimal (fun θ h' => h'.1) hΘ hθ
    refine ⟨h1, (hq θ h1).resolve_left fun h0 => ?_⟩
    have h2 := hu θ h1 1 (h0.trans_lt zero_lt_one)
    obtain ⟨U, hU, hU'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
    obtain ⟨θ', h3, h4⟩ := mem_closure_iff_nhds.1 hθ U hU
    exact lt_irrefl _ ((hU' ⟨h3, h4.1⟩ : M.q θ' < 1).trans_eq h4.2.symm)

/-- Upper semicontinuity for types that are close to given types. -/
theorem usc_near (hu : UpperSemicontinuousOn M.q {θ | IsTypeProfile lo hi θ}) {s b : ℝ}
    (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s' ∈ Set.Icc (lo 0) (hi 0), ∀ b' ∈ Set.Icc (lo 1) (hi 1), |s' - s| < δ →
      |b' - b| < δ → M.q ![s', b'] < M.q ![s, b] + ε := by
  have h1 := hu ![s, b] (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) (M.q ![s, b] + ε)
    (lt_add_of_pos_right _ hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨δ, hδ, fun s' hs' b' hb' h3 h4 => h2 ⟨?_, trade_isTypeProfile_mk.2 ⟨hs', hb'⟩⟩⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ, Fin.forall_fin_two]
  exact ⟨by simpa [Real.dist_eq] using h3, by simpa [Real.dist_eq] using h4⟩

/-- Up to a constant and up to values at jumps, the distribution function of the price: the
probability of trade of the lowest type of the seller with the buyer `p` minus that of the seller
`p` with the lowest type of the buyer. -/
noncomputable def priceDistribution (lo hi : Fin 2 → ℝ) (M : TradeMechanism) (p : ℝ) : ℝ :=
  M.q ![lo 0, nearType lo hi 1 p] - M.q ![nearType lo hi 0 p, lo 1]

namespace IsBalancedTrade

variable (h : IsBalancedTrade lo hi M) (hl : ∀ i, lo i ≤ hi i)
include h hl

theorem priceDistribution_mono : Monotone (priceDistribution lo hi M) := fun x y hxy =>
  sub_le_sub
    (h.monotone ⟨le_rfl, hl 0⟩ (nearType_mem hl 1 x) (nearType_mem hl 1 y)
      (nearType_mono lo hi 1 hxy))
    (h.antitone ⟨le_rfl, hl 1⟩ (nearType_mem hl 0 x) (nearType_mem hl 0 y)
      (nearType_mono lo hi 0 hxy))

variable (hu : UpperSemicontinuousOn M.q {θ | IsTypeProfile lo hi θ})
include hu

theorem priceDistribution_right {b : ℝ} (hb : b ∈ Set.Icc (lo 1) (hi 1)) :
    Tendsto (priceDistribution lo hi M) (𝓝[>] b)
      (𝓝 (M.q ![lo 0, b] - M.q ![hi 0, lo 1])) := by
  have ha : lo 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨le_rfl, hl 0⟩
  have hc : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
  have e : ∀ p, b < p → M.q ![nearType lo hi 0 p, lo 1] = M.q ![hi 0, lo 1] := fun p hp => by
    rcases le_or_gt (hi 0) p with h1 | h1
    · rw [nearType, min_eq_left h1, max_eq_right (hl 0)]
    · have h2 : lo 1 < p := hb.1.trans_lt hp
      have h3 : lo 1 < nearType lo hi 0 p := by
        rw [nearType, min_eq_right h1.le]; exact h2.trans_le (le_max_right _ _)
      rw [(h.no_trade (nearType_mem hl 0 p) hc h3).1,
        (h.no_trade ⟨hl 0, le_rfl⟩ hc (h2.trans h1)).1]
  have hle : ∀ p, b < p → b ≤ nearType lo hi 1 p ∧ nearType lo hi 1 p ≤ p := fun p hp =>
    ⟨(le_min hb.2 hp.le).trans (le_max_right _ _),
      max_le (hb.1.trans hp.le) (min_le_right _ _)⟩
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp
    rw [priceDistribution, e p hp]
    have := h.monotone ha hb (nearType_mem hl 1 p) (hle p hp).1
    simp only at this
    linarith
  · obtain ⟨δ, hδ, h1⟩ := usc_near hu ha hb (sub_pos.2 hy)
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right b hδ)] with p hp
    rw [priceDistribution, e p hp.1]
    have h2 := hle p hp.1
    have := h1 _ ha _ (nearType_mem hl 1 p) (by simpa using hδ)
      (by rw [abs_of_nonneg (sub_nonneg.2 h2.1)]; linarith [hp.2])
    linarith

theorem priceDistribution_left {s b : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hb : b ∈ Set.Icc (lo 1) (hi 1)) (hsb : s ≤ b) :
    Tendsto (priceDistribution lo hi M) (𝓝[<] s) (𝓝 (M.q ![lo 0, b] - M.q ![s, b])) := by
  have ha : lo 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨le_rfl, hl 0⟩
  have hc : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
  rcases eq_or_lt_of_le hs.1 with has | has
  · -- prices below the lowest type of the seller
    subst has
    rw [sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    replace hp : p < lo 0 := hp
    have e1 : nearType lo hi 0 p = lo 0 := by
      rw [nearType, min_eq_right (hp.le.trans (hl 0)), max_eq_left hp.le]
    rw [priceDistribution, e1]
    rcases le_or_gt (lo 0) (lo 1) with h1 | h1
    · have e2 : nearType lo hi 1 p = lo 1 := by
        rw [nearType, max_eq_left ((min_le_right _ _).trans (hp.le.trans h1))]
      rw [e2, sub_self]
    · have e2 : nearType lo hi 1 p < lo 0 := max_lt h1 ((min_le_right _ _).trans_lt hp)
      rw [(h.no_trade ha (nearType_mem hl 1 p) e2).1, (h.no_trade ha hc h1).1, sub_self]
  -- for `p` slightly below `s`
  have near0 : ∀ p ∈ Set.Ioo (lo 0) s, p ∈ Set.Icc (lo 0) (hi 0) := fun p hp =>
    ⟨hp.1.le, hp.2.le.trans hs.2⟩
  have key : ∃ c < s, lo 0 ≤ c ∧ ∀ p ∈ Set.Ioo c s,
      priceDistribution lo hi M p ≤ M.q ![lo 0, b] - M.q ![s, b] ∧
      ∀ s' ∈ Set.Ioo c p, M.q ![lo 0, b] - M.q ![s', b] ≤ priceDistribution lo hi M p := by
    rcases le_or_gt s (lo 1) with h1 | h1
    · refine ⟨lo 0, has, le_rfl, fun p hp => ?_⟩
      have mp := near0 p hp
      have e2 : nearType lo hi 1 p = lo 1 := by
        rw [nearType, max_eq_left ((min_le_right _ _).trans (hp.2.le.trans h1))]
      rw [priceDistribution, e2, nearType_of_mem mp]
      have a1 := claim_4_4_random_additive h ha mp hc hb hp.1.le hb.1 (hp.2.trans_le h1)
      have a2 : M.q ![s, b] ≤ M.q ![p, b] := h.antitone hb mp hs hp.2.le
      refine ⟨by linarith, fun s' hs' => ?_⟩
      have a3 : M.q ![p, b] ≤ M.q ![s', b] :=
        h.antitone hb (near0 s' ⟨hs'.1, hs'.2.trans hp.2⟩) mp hs'.2.le
      linarith
    · refine ⟨max (lo 0) (lo 1), max_lt has h1, le_max_left _ _, fun p hp => ?_⟩
      have mp := near0 p ⟨(le_max_left _ _).trans_lt hp.1, hp.2⟩
      have c1 : lo 1 < p := (le_max_right _ _).trans_lt hp.1
      have mp1 : p ∈ Set.Icc (lo 1) (hi 1) := ⟨c1.le, (hp.2.le.trans hsb).trans hb.2⟩
      rw [priceDistribution, nearType_of_mem mp1, nearType_of_mem mp, (h.no_trade mp hc c1).1,
        sub_zero]
      refine ⟨by linarith [h.disjoint_le mp1 hs hb hp.2 hsb], fun s' hs' => ?_⟩
      have ms' := near0 s' ⟨(le_max_left _ _).trans_lt hs'.1, hs'.2.trans hp.2⟩
      have a1 := claim_4_4_random_additive h ha ms' mp1 hb ms'.1 (hp.2.le.trans hsb) hs'.2
      linarith [(h.bounds ms' mp1).2.2.2.1]
  obtain ⟨c, hcs, hac, hk⟩ := key
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := usc_near hu hs hb (sub_pos.2 hy)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hcs (sub_lt_self s hδ))] with p hp
    obtain ⟨s', hs1, hs2⟩ := exists_between hp.1
    have h2 := (hk p ⟨(le_max_left _ _).trans_lt hp.1, hp.2⟩).2 s'
      ⟨(le_max_left _ _).trans_lt hs1, hs2⟩
    have h3 : s - δ < s' := (le_max_right _ _).trans_lt hs1
    have h4 := h1 s' (near0 s' ⟨hac.trans_lt ((le_max_left _ _).trans_lt hs1), hs2.trans hp.2⟩) b hb
      (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hs2.trans hp.2))]; linarith) (by simpa using hδ)
    linarith
  · filter_upwards [Ioo_mem_nhdsLT hcs] with p hp
    exact (hk p hp).1.trans_lt hy

/-- The price distribution gives the interval `[s, b]` the probability `q(s, b)`, up to the
probability `q(hi_S, lo_B)` with which all types trade. -/
theorem priceDistribution_Icc {s b : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hb : b ∈ Set.Icc (lo 1) (hi 1)) (hsb : s ≤ b) :
    (h.priceDistribution_mono hl).stieltjesFunction.measure (Set.Icc s b) =
      ENNReal.ofReal (M.q ![s, b] - M.q ![hi 0, lo 1]) := by
  have hm := h.priceDistribution_mono hl
  have e1 : hm.stieltjesFunction b = M.q ![lo 0, b] - M.q ![hi 0, lo 1] := by
    rw [hm.stieltjesFunction_eq]
    exact rightLim_eq_of_tendsto (h.priceDistribution_right hl hu hb)
  have e2 : Function.leftLim hm.stieltjesFunction s = M.q ![lo 0, b] - M.q ![s, b] := by
    have e3 : (hm.stieltjesFunction : ℝ → ℝ) = Function.rightLim (priceDistribution lo hi M) :=
      funext hm.stieltjesFunction_eq
    rw [e3, leftLim_rightLim (hm.tendsto_leftLim s)]
    exact leftLim_eq_of_tendsto
      (h.priceDistribution_left hl hu hs hb hsb)
  rw [StieltjesFunction.measure_Icc, e1, e2]
  congr 1
  ring

/-- There is a distribution of the price under which the probability of trade is `q(θ)`. The
probability `q(hi_S, lo_B)`, which is positive only if `hi_S ≤ lo_B`, is assigned to the price at
which these types trade on average. -/
theorem exists_price_law : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Set.univ ≤ 1 ∧
    (∀ θ, IsTypeProfile lo hi θ → M.q θ = (priceMixture μ).q θ) ∧
    M.tS ![hi 0, lo 1] = (priceMixture μ).tS ![hi 0, lo 1] := by
  have ha : lo 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨le_rfl, hl 0⟩
  have hd : hi 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨hl 1, le_rfl⟩
  have hs1 : hi 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨hl 0, le_rfl⟩
  have hb0 : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
  rcases lt_or_ge (hi 1) (lo 0) with hno | hyes
  · -- no trade at all
    refine ⟨0, inferInstance, by simp, fun θ hθ => ?_, ?_⟩
    · have := (h.no_trade (hθ 0) (hθ 1) ((hθ 1).2.trans_lt (hno.trans_le (hθ 0).1))).1
      rw [trade_eta] at this
      rw [this]; simp [priceMixture]
    · rw [(h.no_trade hs1 hb0 ((hl 1).trans_lt (hno.trans_le (hl 0)))).2]; simp [priceMixture]
  set m := M.q ![hi 0, lo 1] with hm
  obtain ⟨-, b1, b2, m0, -⟩ := h.bounds hs1 hb0
  rw [← hm] at b1 b2 m0
  -- the price of the types `hi_S`, `lo_B`
  obtain ⟨K, hK1, hK2⟩ : ∃ K, K * m = M.tS ![hi 0, lo 1] ∧ (m ≠ 0 → hi 0 ≤ K ∧ K ≤ lo 1) := by
    by_cases hm0 : m = 0
    · rw [hm0] at b1 b2
      exact ⟨0, by rw [zero_mul]; exact le_antisymm (by linarith) (by linarith),
        fun h' => absurd hm0 h'⟩
    · have hmp : 0 < m := lt_of_le_of_ne m0 (Ne.symm hm0)
      exact ⟨M.tS ![hi 0, lo 1] / m, div_mul_cancel₀ _ hm0,
        fun _ => ⟨(le_div_iff₀ hmp).2 b1, (div_le_iff₀ hmp).2 b2⟩⟩
  set ν := (h.priceDistribution_mono hl).stieltjesFunction.measure with hν
  set μ := (ν + ENNReal.ofReal m • Measure.dirac K).restrict (Set.Icc (lo 0) (hi 1)) with hμ
  have hI : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), s ≤ b →
      μ (Set.Icc s b) = ENNReal.ofReal (M.q ![s, b]) := fun s hs b hb hsb => by
    have c1 : m ≤ M.q ![s, b] :=
      (h.antitone hb0 hs hs1 hs.2).trans (h.monotone hs hb0 hb hb.1)
    have c2 : ENNReal.ofReal m • Measure.dirac K (Set.Icc s b) = ENNReal.ofReal m := by
      by_cases hm0 : m = 0
      · rw [hm0]; simp
      · have c3 : K ∈ Set.Icc s b := ⟨hs.2.trans (hK2 hm0).1, (hK2 hm0).2.trans hb.1⟩
        rw [Measure.dirac_apply_of_mem c3, smul_eq_mul, mul_one]
    rw [hμ, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Icc hs.1 hb.2), Measure.add_apply, Measure.smul_apply, c2,
      hν, h.priceDistribution_Icc hl hu hs hb hsb, ← ENNReal.ofReal_add (sub_nonneg.2 c1) m0,
      sub_add_cancel]
  have hmass : μ Set.univ ≤ 1 := by
    have c1 : μ Set.univ = μ (Set.Icc (lo 0) (hi 1)) := by
      rw [hμ, Measure.restrict_apply_univ, Measure.restrict_apply_self]
    rw [c1, hI _ ha _ hd hyes]
    exact ENNReal.ofReal_le_one.2 (h.bounds ha hd).2.2.2.2
  refine ⟨μ, ⟨hmass.trans_lt ENNReal.one_lt_top⟩, hmass, fun θ hθ => ?_, ?_⟩
  · rcases le_or_gt (θ 0) (θ 1) with h1 | h1
    · have c1 := hI _ (hθ 0) _ (hθ 1) h1
      rw [trade_eta] at c1
      change _ = (μ (Set.Icc (θ 0) (θ 1))).toReal
      rw [c1, ENNReal.toReal_ofReal (h.random θ hθ).1]
    · have c1 := (h.no_trade (hθ 0) (hθ 1) h1).1
      rw [trade_eta] at c1
      change _ = (μ (Set.Icc (θ 0) (θ 1))).toReal
      rw [c1, Set.Icc_eq_empty (not_le.2 h1)]
      simp
  · change _ = ∫ p in Set.Icc (hi 0) (lo 1), p ∂μ
    rcases le_or_gt (hi 0) (lo 1) with h1 | h1
    · have c1 : μ.restrict (Set.Icc (hi 0) (lo 1)) = ENNReal.ofReal m • Measure.dirac K := by
        have c2 : ν.restrict (Set.Icc (hi 0) (lo 1)) = 0 := by
          rw [Measure.restrict_eq_zero, hν, h.priceDistribution_Icc hl hu hs1 hb0 h1]
          simp
        rw [hμ, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.2 (Set.Icc_subset_Icc (hl 0) (hl 1)), Measure.restrict_add, c2,
          zero_add, Measure.restrict_smul]
        by_cases hm0 : m = 0
        · rw [hm0]; simp
        · rw [Measure.restrict_eq_self_of_ae_mem]
          rw [ae_dirac_eq]
          exact Filter.eventually_pure.2 (hK2 hm0)
      rw [c1, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal m0, smul_eq_mul,
        mul_comm]
      exact hK1.symm
    · rw [Set.Icc_eq_empty (not_le.2 h1), Measure.restrict_empty, integral_zero_measure]
      exact (h.no_trade hs1 hb0 h1).2

end IsBalancedTrade

/-- **Proposition 4.12 for random trading rules** (an extension of Börgers, p. 93). Let the
probability of trade be upper semicontinuous on the set of type vectors. The mechanism is dominant
strategy incentive-compatible, ex post individually rational and ex post exactly budget balanced iff
the good is offered at a random price: there is a measure `μ` with total mass at most one such that
`q(θ) = μ [θ_S, θ_B]` and `t_S(θ) = t_B(θ) = ∫_{[θ_S, θ_B]} p dμ(p)` at every type vector. -/
theorem claim_4_4_random_prices (hl : ∀ i, lo i ≤ hi i)
    (hu : UpperSemicontinuousOn M.q {θ | IsTypeProfile lo hi θ}) :
    IsBalancedTrade lo hi M ↔ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Set.univ ≤ 1 ∧
      ∀ θ, IsTypeProfile lo hi θ → M.q θ = (priceMixture μ).q θ ∧
        M.tS θ = (priceMixture μ).tS θ ∧ M.tB θ = (priceMixture μ).tB θ := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hmass, h1, h2⟩ := h.exists_price_law hl hu
    have h' := priceMixture_spec lo hi μ hmass
    have hq : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.q ![s, b] = (priceMixture μ).q ![s, b] := fun s hs b hb =>
      h1 _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    have hs1 : hi 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨hl 0, le_rfl⟩
    have hb0 : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
    -- the difference of the transfers depends neither on `s` nor on `b`
    have ht : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.tS ![s, b] = (priceMixture μ).tS ![s, b] := fun s hs b hb => by
      have e1 := h.seller_diff hb hs hs1
      have e2 := h'.seller_diff hb hs hs1
      have e3 := h.buyer_diff hs1 hb0 hb
      have e4 := h'.buyer_diff hs1 hb0 hb
      have i1 : ∫ x in s..hi 0, M.q ![x, b] = ∫ x in s..hi 0, (priceMixture μ).q ![x, b] :=
        intervalIntegral.integral_congr fun x hx => hq x (Set.uIcc_subset_Icc hs hs1 hx) b hb
      have i2 : ∫ y in lo 1..b, M.q ![hi 0, y] = ∫ y in lo 1..b, (priceMixture μ).q ![hi 0, y] :=
        intervalIntegral.integral_congr fun y hy => hq _ hs1 y (Set.uIcc_subset_Icc hb0 hb hy)
      rw [i1, hq s hs b hb, hq _ hs1 b hb] at e1
      rw [i2, hq _ hs1 b hb, hq _ hs1 _ hb0, h2] at e3
      linarith
    refine ⟨μ, hμ, hmass, fun θ hθ => ?_⟩
    have h3 := ht _ (hθ 0) _ (hθ 1)
    rw [trade_eta] at h3
    exact ⟨h1 θ hθ, h3, (isBalanced_trade_iff.1 h.balanced θ hθ).trans h3⟩
  · rintro ⟨μ, hμ, hmass, h1⟩
    have h' := priceMixture_spec lo hi μ hmass
    have hq : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.q ![s, b] = (priceMixture μ).q ![s, b] ∧ M.tS ![s, b] = (priceMixture μ).tS ![s, b] ∧
          M.tB ![s, b] = (priceMixture μ).tB ![s, b] := fun s hs b hb =>
      h1 _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    refine ⟨fun θ hθ => by rw [(h1 θ hθ).1]; exact h'.random θ hθ, isDSIC_trade_iff.2 ⟨?_, ?_⟩,
      isExPostIR_trade_iff.2 fun s hs b hb => ?_, isBalanced_trade_iff.2 fun θ hθ => ?_⟩
    · intro b hb x hx z hz
      rw [(hq z hz b hb).1, (hq z hz b hb).2.1, (hq x hx b hb).1, (hq x hx b hb).2.1]
      exact (isDSIC_trade_iff.1 h'.dsic).1 b hb x hx z hz
    · intro s hs x hx z hz
      rw [(hq s hs z hz).1, (hq s hs z hz).2.2, (hq s hs x hx).1, (hq s hs x hx).2.2]
      exact (isDSIC_trade_iff.1 h'.dsic).2 s hs x hx z hz
    · rw [(hq s hs b hb).1, (hq s hs b hb).2.1, (hq s hs b hb).2.2]
      exact isExPostIR_trade_iff.1 h'.rational s hs b hb
    · rw [(h1 θ hθ).2.1, (h1 θ hθ).2.2]
      exact isBalanced_trade_iff.1 h'.balanced θ hθ

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The welfare of fixed prices for uniform types

A complement to Börgers, *An Introduction to the Theory of Mechanism Design*, p. 93, where the fixed
price mechanisms are called restrictive. The numbers in this module are not in the book. The types
are uniform on `[0, 1]`, as in Example 3.4 (p. 73).

* `claim_4_4_uniform_fixed_price`: at the price `p` there is trade with probability `p (1 - p)`, and
  the expected gains from trade are `p (1 - p) / 2`; the best price is `1/2`, with the gains `1/8`.
* `claim_4_4_uniform_comparison`: the gains are `1/8` for the best fixed price, `9/64` for the
  Bayesian second best of Proposition 3.15, and `1/6` for the first best.
* `claim_4_4_uniform_dominant_bound`: no deterministic mechanism that is dominant strategy
  incentive-compatible, ex post individually rational and never has a deficit has larger gains than
  `1/8`, or a higher welfare than the best fixed price. `claim_4_4_uniform_random_bound`: the same
  for the random rules of `claim_4_4_random_prices` with an exactly balanced budget.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter
open Borgers.BayesianExamples (TradeMechanism prior IsProfile uniformTrade tradePostedPrice
  tradeGain interimMean efficientTrade)
open MWG.MechanismDesign (uniform01 clamp01)

variable {M : TradeMechanism}

theorem tradePostedPrice_isTradeRule (p : ℝ) :
    BayesianExamples.IsTradeRule uniformTrade (tradePostedPrice p).q :=
  (BayesianExamples.tradePostedPrice_spec uniformTrade p).1.rule

/-- At the price `p` a buyer trades iff his type is at least `p` and the seller's is at most `p`. -/
theorem uniform_fixed_price_buyer {p z : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    interimMean uniformTrade 1 (tradePostedPrice p).q z = if p ≤ z then p else 0 := by
  rw [BayesianExamples.interimMean_one _ (tradePostedPrice_isTradeRule p).measurable]
  change ∫ x, (tradePostedPrice p).q ![x, z] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, (tradePostedPrice p).q ![x, z] =
      if x ≤ p then (if p ≤ z then (1 : ℝ) else 0) else 0 := fun x => by
    rw [BayesianExamples.tradePrices_q]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_and]
  simp only [e]
  rw [MWG.MechanismDesign.au_int_le p fun _ => if p ≤ z then (1 : ℝ) else 0,
    MWG.MechanismDesign.clamp01_of_mem hp]
  split_ifs <;> simp

theorem uniform_fixed_price_seller {p z : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    interimMean uniformTrade 0 (tradePostedPrice p).q z = if z ≤ p then 1 - p else 0 := by
  rw [BayesianExamples.interimMean_zero _ (tradePostedPrice_isTradeRule p).measurable]
  change ∫ x, (tradePostedPrice p).q ![z, x] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, (tradePostedPrice p).q ![z, x] =
      (if z ≤ p then (1 : ℝ) else 0) - if x < p then (if z ≤ p then (1 : ℝ) else 0) else 0 :=
    fun x => by
      rw [BayesianExamples.tradePrices_q]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases le_or_gt p x with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_ge]
  simp only [e]
  have hi : IntervalIntegrable (fun x : ℝ => if x < p then (if z ≤ p then (1 : ℝ) else 0) else 0)
      volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only
    split_ifs <;> simp
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    MWG.MechanismDesign.au_int_lt p fun _ => if z ≤ p then (1 : ℝ) else 0,
    MWG.MechanismDesign.clamp01_of_mem hp]
  split_ifs <;> simp

/-- **Fixed prices for uniform types.** At the price `p ∈ [0, 1]` the probability of trade is
`p (1 - p)` and the expected gains from trade are `p (1 - p) / 2`. -/
theorem claim_4_4_uniform_fixed_price {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, (tradePostedPrice p).q θ ∂prior uniformTrade = p * (1 - p) ∧
      ∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade = p * (1 - p) / 2 := by
  have hg := tradePostedPrice_isTradeRule p
  have hid := BayesianExamples.integrable_id_measure uniform01
  have := (uniformTrade 0).isProbabilityMeasure
  have hS : ∀ a b : ℝ, ∫ θ, (tradePostedPrice p).q θ * (a + b * θ 0) ∂prior uniformTrade =
      (1 - p) * (a * p + b * (p ^ 2 / 2)) := fun a b => by
    have hi : Integrable (fun z => a + b * z) (uniformTrade 0).measure :=
      (integrable_const a).add (hid.const_mul b)
    rw [hg.integral_mul_eq 0 (f := fun z => a + b * z) hi]
    change ∫ z, (a + b * z) * _ ∂uniform01.measure = _
    simp only [uniform_fixed_price_seller hp, mul_ite, mul_zero]
    rw [MWG.MechanismDesign.uniform01_integral,
      MWG.MechanismDesign.au_int_le p fun z => (a + b * z) * (1 - p),
      MWG.MechanismDesign.clamp01_of_mem hp, intervalIntegral.integral_mul_const,
      MWG.MechanismDesign.au_int_affine]
    ring
  have hB : ∫ θ, (tradePostedPrice p).q θ * θ 1 ∂prior uniformTrade =
      p * ((1 - p ^ 2) / 2) := by
    rw [hg.integral_mul_eq 1 (f := fun z => z) hid]
    change ∫ z, z * _ ∂uniform01.measure = _
    simp only [uniform_fixed_price_buyer hp]
    rw [MWG.MechanismDesign.uniform01_integral]
    have e : ∀ z : ℝ, z * (if p ≤ z then p else 0) = z * p - if z < p then z * p else 0 :=
      fun z => by
        rcases le_or_gt p z with h | h
        · simp [h, h.not_gt]
        · simp [h, h.not_ge]
    have h1 : IntervalIntegrable (fun z : ℝ => z * p) volume 0 1 :=
      (by fun_prop : Continuous fun z : ℝ => z * p).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun z : ℝ => if z < p then z * p else 0) volume 0 1 := by
      refine h1.mono_fun (Measurable.ite measurableSet_Iio (by fun_prop)
        measurable_const).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      simp only
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    simp only [e]
    rw [intervalIntegral.integral_sub h1 h2, MWG.MechanismDesign.au_int_lt p fun z => z * p,
      MWG.MechanismDesign.clamp01_of_mem hp, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, integral_id, integral_id]
    ring
  constructor
  · have := hS 1 0
    simp only [zero_mul, add_zero, mul_one, one_mul] at this
    rw [this]; ring
  · have h1 := hg.integrable_mul (BayesianExamples.integrable_type uniformTrade 1)
    have h2 := hg.integrable_mul (BayesianExamples.integrable_type uniformTrade 0)
    have h3 := hS 0 1
    simp only [one_mul, zero_add, zero_mul] at h3
    simp only [tradeGain, mul_sub]
    rw [integral_sub h1 h2, hB, h3]
    ring

/-- Every fixed price has expected gains of at most `1/8` for uniform types; prices outside `[0, 1]`
have none. Only the price `1/2` attains `1/8`. -/
theorem uniform_fixed_price_le (p : ℝ) :
    ∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade ≤ 1 / 8 ∧
      (∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade = 1 / 8 ↔ p = 1 / 2) := by
  by_cases hp : p ∈ Set.Icc (0 : ℝ) 1
  · rw [(claim_4_4_uniform_fixed_price hp).2]
    refine ⟨by linarith [sq_nonneg (p - 1 / 2)], fun h => ?_, fun h => by rw [h]; norm_num⟩
    have : (p - 1 / 2) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · have h0 : ∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [BayesianExamples.ae_isProfile uniformTrade] with θ hθ
      obtain ⟨a1, a2⟩ := BayesianExamples.isProfile_uniformTrade.1 hθ
      have : ¬(θ 0 ≤ p ∧ p ≤ θ 1) := fun h => hp ⟨a1.1.trans h.1, h.2.trans a2.2⟩
      rw [BayesianExamples.tradePrices_q]
      simp [this]
    rw [h0]
    refine ⟨by norm_num, fun h => by norm_num at h, fun h => absurd ?_ hp⟩
    rw [h]; norm_num

/-- **Comparison of fixed prices with the Bayesian mechanisms of Chapter 3.** For uniform types the
expected gains from trade are `1/8` with the best fixed price, `9/64` in every second-best mechanism
of Section 3.4, and `1/6` in the first best. So dominant strategies, ex post participation and exact
budget balance together cost `1/64`, compared with the Bayesian conditions. -/
theorem claim_4_4_uniform_comparison :
    ∫ θ, (tradePostedPrice (1 / 2)).q θ * tradeGain θ ∂prior uniformTrade = 1 / 8 ∧
      (∀ M : TradeMechanism, M.IsSecondBest uniformTrade →
        ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade = 9 / 64) ∧
      ∫ θ, efficientTrade θ * tradeGain θ ∂prior uniformTrade = 1 / 6 ∧
      (1 / 8 : ℝ) < 9 / 64 ∧ (9 / 64 : ℝ) < 1 / 6 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := BayesianExamples.example_3_4_values
  refine ⟨(uniform_fixed_price_le _).2.2 rfl, fun M hM => ?_, h1, by norm_num, by norm_num⟩
  have h3 := ((TradeMechanism.proposition_3_15 hM.1.admissible hM.1.isIC).1 hM).1
  rw [← h2]
  exact integral_congr_ae (h3.mono fun θ hθ => by simp only [hθ])

/-- **No dominant strategy mechanism without deficit is better than the best fixed price.** Let the
types be uniform on `[0, 1]` and let a deterministic mechanism be dominant strategy
incentive-compatible and ex post individually rational, with `t_S ≤ t_B` at every type vector. Then
its expected gains from trade are at most `1/8`, and its expected welfare is at most the welfare of
the posted price `1/2`. In particular it is not a second best in the sense of Section 3.4. -/
theorem claim_4_4_uniform_dominant_bound (hM : M.IsAdmissible uniformTrade)
    (hq : IsDeterministicTrade (fun _ => 0) (fun _ => 1) M)
    (hIC : IsDSIC (fun _ => 0) (fun _ => 1) M.toDirect)
    (hIR : IsExPostIR (fun _ => 0) (fun _ => 1) M.toDirect)
    (hB : ∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ → M.tS θ ≤ M.tB θ) :
    ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade ≤ 1 / 8 ∧
      M.welfare uniformTrade ≤ (tradePostedPrice (1 / 2)).welfare uniformTrade ∧
      ¬M.IsSecondBest uniformTrade := by
  obtain ⟨p, hp⟩ := claim_4_4_weak_balance hq hIC hIR hB
  have h1 : ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade ≤ 1 / 8 := by
    refine le_trans (integral_mono_ae
      (hM.rule.integrable_mul (BayesianExamples.integrable_tradeGain _))
      ((tradePostedPrice_isTradeRule p).integrable_mul (BayesianExamples.integrable_tradeGain _))
      ?_) (uniform_fixed_price_le p).1
    filter_upwards [BayesianExamples.ae_isProfile uniformTrade] with θ hθ
    exact (hp θ (trade_isTypeProfile.2 (BayesianExamples.isProfile_uniformTrade.1 hθ))).2.1
  have h2 : 0 ≤ M.surplus uniformTrade := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [BayesianExamples.ae_isProfile uniformTrade] with θ hθ
    refine sub_nonneg.2 (hB θ ?_)
    exact trade_isTypeProfile.2 (BayesianExamples.isProfile_uniformTrade.1 hθ)
  obtain ⟨a1, -, -, -, -, -, a2⟩ := BayesianExamples.tradePostedPrice_spec uniformTrade (1 / 2)
  refine ⟨h1, ?_, fun h3 => ?_⟩
  · rw [TradeMechanism.welfare_eq hM, TradeMechanism.welfare_eq a1,
      (TradeMechanism.isExAnteBalanced_iff a1).1 a2.exAnte, claim_4_4_uniform_comparison.1]
    linarith
  · have := claim_4_4_uniform_comparison.2.1 M h3
    linarith

/-- The bound for random trading rules. With an exactly balanced budget and an upper semicontinuous
probability of trade the mechanism offers a random price, and its expected gains from trade are an
average of those of fixed prices. So they are at most `1/8` for uniform types. -/
theorem claim_4_4_uniform_random_bound (h : IsBalancedTrade (fun _ => 0) (fun _ => 1) M)
    (hu : UpperSemicontinuousOn M.q {θ | IsTypeProfile (fun _ => 0) (fun _ => 1) θ}) :
    ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade ≤ 1 / 8 := by
  obtain ⟨μ, hμ, hmass, h1⟩ := (claim_4_4_random_prices (fun _ => zero_le_one) hu).1 h
  have := BayesianExamples.isProbabilityMeasure_prior uniformTrade
  have e1 : ∫ θ, M.q θ * tradeGain θ ∂prior uniformTrade =
      ∫ θ, ∫ p, (tradePostedPrice p).q θ * tradeGain θ ∂μ ∂prior uniformTrade := by
    refine integral_congr_ae ?_
    filter_upwards [BayesianExamples.ae_isProfile uniformTrade] with θ hθ
    rw [(h1 θ (trade_isTypeProfile.2 (BayesianExamples.isProfile_uniformTrade.1 hθ))).1,
      (priceMixture_average μ θ).1, integral_mul_const]
  have hset : MeasurableSet {x : (Fin 2 → ℝ) × ℝ | x.1 0 ≤ x.2 ∧ x.2 ≤ x.1 1} :=
    (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_pi_apply 1).comp measurable_fst))
  have hint : Integrable (fun x : (Fin 2 → ℝ) × ℝ => (tradePostedPrice x.2).q x.1 * tradeGain x.1)
      ((prior uniformTrade).prod μ) := by
    refine (((BayesianExamples.integrable_tradeGain uniformTrade).comp_fst μ).indicator
      hset).congr (Eventually.of_forall fun x => ?_)
    simp only [BayesianExamples.tradePrices_q, Set.indicator_apply, Set.mem_ofPred_eq, ite_mul,
      one_mul, zero_mul]
  rw [e1, integral_integral_swap hint]
  have h2 : ∫ p, ∫ θ, (tradePostedPrice p).q θ * tradeGain θ ∂prior uniformTrade ∂μ ≤
      ∫ _, (1 / 8 : ℝ) ∂μ :=
    integral_mono hint.integral_prod_right (integrable_const _) fun p =>
      (uniform_fixed_price_le p).1
  refine h2.trans ?_
  rw [integral_const, smul_eq_mul]
  have h3 : μ.real Set.univ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hmass
    rwa [ENNReal.toReal_one] at this
  linarith

end Borgers.DominantExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem (e) of Chapter 4: the higher of two named values

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.6, Problem (e) (p. 94).

Buyer and seller name their values. The agent with the higher value gets the good and pays the lower
of the two values to the other agent. If the values are equal, a randomly chosen agent gets the good
and pays his or her own value. In particular a seller who keeps the good pays the buyer.

* `namingTrade κ` is the mechanism if in the case of a draw the buyer is chosen with probability
  `κ`: `κ = 1/2` is the mechanism of the problem, `κ = 1` and `κ = 0` are the two outcomes of the
  random choice (`namingTrade_average`).
* `problem_4_e`: the budget is exactly balanced at every type vector. The mechanism is not dominant
  strategy incentive-compatible, for any nondegenerate intervals of types: the agent who does not
  get the good receives the value that he or she has named, and gains by naming a higher one
  (`problem_4_e_seller_gain`, `problem_4_e_buyer_gain`). It is not ex post individually rational
  either, unless the buyer's types are above the seller's: a seller with `θ_S > θ_B > 0` pays for
  the good that she owns. The buyer's constraint holds.
-/

namespace Borgers.DominantExamples

open Borgers.BayesianExamples (TradeMechanism)

variable {lo hi : Fin 2 → ℝ}

/-- The mechanism of Problem (e), if a draw is decided in favour of the buyer with probability `κ`.
The buyer gets the good with probability `q`; the winner pays the lower value `min {θ_S, θ_B}` to
the other agent, so that the expected transfer from the buyer to the seller is
`q min {θ_S, θ_B} - (1 - q) min {θ_S, θ_B}`. -/
noncomputable def namingTrade (κ : ℝ) : TradeMechanism where
  q θ := if θ 0 < θ 1 then 1 else if θ 1 < θ 0 then 0 else κ
  tS θ := if θ 0 < θ 1 then θ 0 else if θ 1 < θ 0 then -θ 1 else κ * θ 0 - (1 - κ) * θ 0
  tB θ := if θ 0 < θ 1 then θ 0 else if θ 1 < θ 0 then -θ 1 else κ * θ 1 - (1 - κ) * θ 1

theorem namingTrade_buyer (κ : ℝ) {θ : Fin 2 → ℝ} (h : θ 0 < θ 1) :
    (namingTrade κ).q θ = 1 ∧ (namingTrade κ).tS θ = θ 0 ∧ (namingTrade κ).tB θ = θ 0 := by
  simp [namingTrade, h]

theorem namingTrade_seller (κ : ℝ) {θ : Fin 2 → ℝ} (h : θ 1 < θ 0) :
    (namingTrade κ).q θ = 0 ∧ (namingTrade κ).tS θ = -θ 1 ∧ (namingTrade κ).tB θ = -θ 1 := by
  simp [namingTrade, h, h.not_gt]

theorem namingTrade_draw (κ : ℝ) {θ : Fin 2 → ℝ} (h : θ 0 = θ 1) : (namingTrade κ).q θ = κ ∧
    (namingTrade κ).tS θ = (2 * κ - 1) * θ 1 ∧ (namingTrade κ).tB θ = (2 * κ - 1) * θ 1 := by
  simp only [namingTrade, h, lt_irrefl, ↓reduceIte, true_and]
  constructor <;> ring

/-- The mechanism for the probability `κ` is the average of the two mechanisms in which a draw is
decided in favour of the buyer, or of the seller. -/
theorem namingTrade_average (κ : ℝ) (θ : Fin 2 → ℝ) :
    (namingTrade κ).q θ = κ * (namingTrade 1).q θ + (1 - κ) * (namingTrade 0).q θ ∧
      (namingTrade κ).tS θ = κ * (namingTrade 1).tS θ + (1 - κ) * (namingTrade 0).tS θ ∧
      (namingTrade κ).tB θ = κ * (namingTrade 1).tB θ + (1 - κ) * (namingTrade 0).tB θ := by
  have e := fun κ => @namingTrade_buyer κ θ
  have e' := fun κ => @namingTrade_seller κ θ
  have e'' := fun κ => @namingTrade_draw κ θ
  rcases lt_trichotomy (θ 0) (θ 1) with h | h | h
  · rw [(e κ h).1, (e κ h).2.1, (e κ h).2.2, (e 1 h).1, (e 1 h).2.1, (e 1 h).2.2, (e 0 h).1,
      (e 0 h).2.1, (e 0 h).2.2]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [(e'' κ h).1, (e'' κ h).2.1, (e'' κ h).2.2, (e'' 1 h).1, (e'' 1 h).2.1, (e'' 1 h).2.2,
      (e'' 0 h).1, (e'' 0 h).2.1, (e'' 0 h).2.2]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [(e' κ h).1, (e' κ h).2.1, (e' κ h).2.2, (e' 1 h).1, (e' 1 h).2.1, (e' 1 h).2.2, (e' 0 h).1,
      (e' 0 h).2.1, (e' 0 h).2.2]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Problem (e), exact budget balance (Börgers, p. 94): it holds at all pairs of named values,
whatever the outcome of a draw. -/
theorem problem_4_e_balanced (lo hi : Fin 2 → ℝ) (κ : ℝ) :
    IsExactlyBalanced lo hi (namingTrade κ).toDirect fun _ => 0 := by
  refine isBalanced_trade_iff.2 fun θ _ => ?_
  rcases lt_trichotomy (θ 0) (θ 1) with h | h | h
  · rw [(namingTrade_buyer κ h).2.1, (namingTrade_buyer κ h).2.2]
  · rw [(namingTrade_draw κ h).2.1, (namingTrade_draw κ h).2.2]
  · rw [(namingTrade_seller κ h).2.1, (namingTrade_seller κ h).2.2]

/-- Problem (e), the seller's incentives: if the buyer names `b`, a seller with value `x < b` sells
the good at the price that she names herself. If she names `z` with `x < z < b` instead of `x`, she
gains `z - x`. -/
theorem problem_4_e_seller_gain (κ : ℝ) {x z b : ℝ} (h1 : x < z) (h2 : z < b) :
    (namingTrade κ).tS ![z, b] + (1 - (namingTrade κ).q ![z, b]) * x =
      (namingTrade κ).tS ![x, b] + (1 - (namingTrade κ).q ![x, b]) * x + (z - x) := by
  obtain ⟨a1, a2, -⟩ := namingTrade_buyer κ (θ := ![z, b]) (by simpa using h2)
  obtain ⟨b1, b2, -⟩ := namingTrade_buyer κ (θ := ![x, b]) (by simpa using h1.trans h2)
  rw [a1, a2, b1, b2]
  simp only [Matrix.cons_val_zero]
  ring

/-- Problem (e), the buyer's incentives: if the seller names `s`, a buyer with value `x < s`
receives the value that he names himself. If he names `z` with `x < z < s` instead of `x`, he gains
`z - x`. -/
theorem problem_4_e_buyer_gain (κ : ℝ) {x z s : ℝ} (h1 : x < z) (h2 : z < s) :
    x * (namingTrade κ).q ![s, z] - (namingTrade κ).tB ![s, z] =
      x * (namingTrade κ).q ![s, x] - (namingTrade κ).tB ![s, x] + (z - x) := by
  obtain ⟨a1, -, a2⟩ := namingTrade_seller κ (θ := ![s, z]) (by simpa using h2)
  obtain ⟨b1, -, b2⟩ := namingTrade_seller κ (θ := ![s, x]) (by simpa using h1.trans h2)
  rw [a1, a2, b1, b2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Problem (e), dominant strategies (Börgers, p. 94): the mechanism is not dominant strategy
incentive-compatible, for any intervals of types with more than one element and any treatment of
draws. If the intervals overlap, both agents have type vectors at which they gain by a false
report. -/
theorem problem_4_e_not_dsic (h0 : lo 0 < hi 0) (h1 : lo 1 < hi 1) (κ : ℝ) :
    ¬IsDSIC lo hi (namingTrade κ).toDirect := by
  intro h
  obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 h
  rcases lt_or_ge (lo 0) (hi 1) with h2 | h2
  · obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min h0 h2)
    have hz3 := hz2.trans_le (min_le_left _ _)
    have hz4 := hz2.trans_le (min_le_right _ _)
    have := i0 (hi 1) ⟨h1.le, le_rfl⟩ (lo 0) ⟨le_rfl, h0.le⟩ z ⟨hz1.le, hz3.le⟩
    rw [problem_4_e_seller_gain κ hz1 hz4] at this
    linarith
  · obtain ⟨z, hz1, hz2⟩ := exists_between h1
    have := i1 (hi 0) ⟨h0.le, le_rfl⟩ (lo 1) ⟨le_rfl, h1.le⟩ z ⟨hz1.le, hz2.le⟩
    rw [problem_4_e_buyer_gain κ hz1 (hz2.trans (h2.trans_lt h0))] at this
    linarith

/-- Problem (e), the utilities from participation: for the seller, over the value of keeping the
good, `0` if she sells and `-θ_B` if she does not; for the buyer `θ_B - θ_S` if he buys and `θ_B` if
he does not. In a draw they are `-(1 - κ) θ_B` and `(1 - κ) θ_B`. -/
theorem problem_4_e_utilities (κ : ℝ) (θ : Fin 2 → ℝ) :
    (θ 0 < θ 1 → (namingTrade κ).tS θ - θ 0 * (namingTrade κ).q θ = 0 ∧
      θ 1 * (namingTrade κ).q θ - (namingTrade κ).tB θ = θ 1 - θ 0) ∧
    (θ 1 < θ 0 → (namingTrade κ).tS θ - θ 0 * (namingTrade κ).q θ = -θ 1 ∧
      θ 1 * (namingTrade κ).q θ - (namingTrade κ).tB θ = θ 1) ∧
    (θ 0 = θ 1 → (namingTrade κ).tS θ - θ 0 * (namingTrade κ).q θ = -((1 - κ) * θ 1) ∧
      θ 1 * (namingTrade κ).q θ - (namingTrade κ).tB θ = (1 - κ) * θ 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := namingTrade_buyer κ h
    rw [a1, a2, a3]
    constructor <;> ring
  · obtain ⟨a1, a2, a3⟩ := namingTrade_seller κ h
    rw [a1, a2, a3]
    constructor <;> ring
  · obtain ⟨a1, a2, a3⟩ := namingTrade_draw κ h
    rw [a1, a2, a3, h]
    constructor <;> ring

/-- Problem (e), individual rationality (Börgers, p. 94), for nonnegative values: the buyer never
loses by participation, but the seller's constraint is violated whenever `θ_S > θ_B > 0`. So the
mechanism is not ex post individually rational if `lo_B < hi_S`. If `hi_S < lo_B`, so that the buyer
always gets the good, it is. -/
theorem problem_4_e_rationality (hlo : ∀ i, 0 ≤ lo i) (hl : ∀ i, lo i < hi i) {κ : ℝ}
    (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    (∀ θ, IsTypeProfile lo hi θ → 0 ≤ expostUtility (namingTrade κ).toDirect θ 1) ∧
      (∀ θ, IsTypeProfile lo hi θ → θ 1 < θ 0 → 0 < θ 1 →
        expostUtility (namingTrade κ).toDirect θ 0 < 0) ∧
      (lo 1 < hi 0 → ¬IsExPostIR lo hi (namingTrade κ).toDirect) ∧
      (hi 0 < lo 1 → IsExPostIR lo hi (namingTrade κ).toDirect) := by
  have hS : ∀ θ : Fin 2 → ℝ, expostUtility (namingTrade κ).toDirect θ 0 =
      (namingTrade κ).tS θ - θ 0 * (namingTrade κ).q θ := fun θ => by
    rw [(trade_expostUtility _ θ).1]; ring
  have hB : ∀ θ : Fin 2 → ℝ, expostUtility (namingTrade κ).toDirect θ 1 =
      θ 1 * (namingTrade κ).q θ - (namingTrade κ).tB θ := fun θ => (trade_expostUtility _ θ).2
  have b1 : ∀ θ, IsTypeProfile lo hi θ → 0 ≤ expostUtility (namingTrade κ).toDirect θ 1 := by
    intro θ hθ
    have h0 : 0 ≤ θ 1 := (hlo 1).trans (hθ 1).1
    obtain ⟨a1, a2, a3⟩ := problem_4_e_utilities κ θ
    rw [hB]
    rcases lt_trichotomy (θ 0) (θ 1) with h | h | h
    · rw [(a1 h).2]; linarith
    · rw [(a3 h).2]; exact mul_nonneg (sub_nonneg.2 hκ.2) h0
    · rw [(a2 h).2]; exact h0
  have b2 : ∀ θ, IsTypeProfile lo hi θ → θ 1 < θ 0 → 0 < θ 1 →
      expostUtility (namingTrade κ).toDirect θ 0 < 0 := fun θ _ h h0 => by
    rw [hS, ((problem_4_e_utilities κ θ).2.1 h).1]; linarith
  refine ⟨b1, b2, fun h h' => ?_, fun h θ hθ => Fin.forall_fin_two.2 ⟨?_, b1 θ hθ⟩⟩
  · obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min h (hl 1))
    have hp : IsTypeProfile lo hi ![hi 0, b] := trade_isTypeProfile_mk.2
      ⟨⟨(hl 0).le, le_rfl⟩, ⟨hb1.le, (hb2.trans_le (min_le_right _ _)).le⟩⟩
    have h1 := b2 _ hp (by simpa using hb2.trans_le (min_le_left _ _))
      (by simpa using (hlo 1).trans_lt hb1)
    exact (h' _ hp 0).not_gt h1
  · have h1 : θ 0 < θ 1 := (hθ 0).2.trans_lt (h.trans_le (hθ 1).1)
    rw [hS, ((problem_4_e_utilities κ θ).1 h1).1]

/-- **Problem (e)** (Börgers, p. 94). Let the values be nonnegative and let `lo_B < hi_S`, so that
the seller may have the higher value. Of the three conditions the mechanism satisfies only ex post
exact budget balance; it is neither dominant strategy incentive-compatible nor ex post individually
rational. This is true for a fair draw, `κ = 1/2`, and for every other probability `κ` with which
the buyer is chosen. -/
theorem problem_4_e (hlo : ∀ i, 0 ≤ lo i) (hl : ∀ i, lo i < hi i) (h : lo 1 < hi 0) {κ : ℝ}
    (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    ¬IsDSIC lo hi (namingTrade κ).toDirect ∧ ¬IsExPostIR lo hi (namingTrade κ).toDirect ∧
      IsExactlyBalanced lo hi (namingTrade κ).toDirect fun _ => 0 :=
  ⟨problem_4_e_not_dsic (hl 0) (hl 1) κ, (problem_4_e_rationality hlo hl hκ).2.2.1 h,
    problem_4_e_balanced lo hi κ⟩

/-- Problem (e) with types in `[0, 1]` and a fair draw, an instance of all assumptions. -/
theorem problem_4_e_unit_interval :
    ¬IsDSIC (fun _ => 0) (fun _ => 1) (namingTrade (1 / 2)).toDirect ∧
      ¬IsExPostIR (fun _ => 0) (fun _ => 1) (namingTrade (1 / 2)).toDirect ∧
      IsExactlyBalanced (fun _ => 0) (fun _ => 1) (namingTrade (1 / 2)).toDirect fun _ => 0 :=
  problem_4_e (fun _ => le_rfl) (fun _ => zero_lt_one) zero_lt_one (by norm_num)

end Borgers.DominantExamples

set_option linter.style.longLine false
#print axioms Borgers.DominantExamples.IsTypeProfile
#print axioms Borgers.DominantExamples.expostUtility
#print axioms Borgers.DominantExamples.IsExPostIR
#print axioms Borgers.DominantExamples.IsExactlyBalanced
#print axioms Borgers.DominantExamples.IsDSIC
#print axioms Borgers.DominantExamples.agentView
#print axioms Borgers.DominantExamples.isTypeProfile_update
#print axioms Borgers.DominantExamples.agentView_payoff
#print axioms Borgers.DominantExamples.isDSIC_iff_agentView
#print axioms Borgers.DominantExamples.isExPostIR_iff_agentView
#print axioms Borgers.DominantExamples.IsDSIC.report_le
#print axioms Borgers.DominantExamples.IsDSIC.payment_eq
#print axioms Borgers.DominantExamples.proposition_4_2
#print axioms Borgers.DominantExamples.isDSIC_iff_utility
#print axioms Borgers.DominantExamples.claim_4_2_expost_revenue_equivalence
#print axioms Borgers.DominantExamples.isExPostIR_iff_ends
#print axioms Borgers.DominantExamples.proposition_4_3
#print axioms Borgers.DominantExamples.isIC_add_iff
#print axioms Borgers.DominantExamples.IsThresholdForm
#print axioms Borgers.DominantExamples.IsThresholdForm.cases
#print axioms Borgers.DominantExamples.IsThresholdForm.isIC
#print axioms Borgers.DominantExamples.isIC_iff_threshold
#print axioms Borgers.DominantExamples.strategyPayoff
#print axioms Borgers.DominantExamples.IsDominantPlay
#print axioms Borgers.DominantExamples.IsParticipationDominant
#print axioms Borgers.DominantExamples.IsIntegrablePlay
#print axioms Borgers.DominantExamples.IsIntegrablePlay.mk
#print axioms Borgers.DominantExamples.IsIntegrablePlay.alloc
#print axioms Borgers.DominantExamples.IsIntegrablePlay.pay
#print axioms Borgers.DominantExamples.directOf
#print axioms Borgers.DominantExamples.measurePreserving_device
#print axioms Borgers.DominantExamples.integral_device
#print axioms Borgers.DominantExamples.profile_update_update
#print axioms Borgers.DominantExamples.directOf_utility
#print axioms Borgers.DominantExamples.proposition_4_1_general
#print axioms Borgers.DominantExamples.ofIndirect
#print axioms Borgers.DominantExamples.proposition_4_1
#print axioms Borgers.DominantExamples.postedPrice_dominant
#print axioms Borgers.DominantExamples.IsScore
#print axioms Borgers.DominantExamples.IsScore.mk
#print axioms Borgers.DominantExamples.IsScore.strictMono
#print axioms Borgers.DominantExamples.IsScore.continuousOn
#print axioms Borgers.DominantExamples.canonicalAuction
#print axioms Borgers.DominantExamples.IsCanonicalAuction
#print axioms Borgers.DominantExamples.scoreToBeat
#print axioms Borgers.DominantExamples.scoreToBeat_le_iff
#print axioms Borgers.DominantExamples.scoreToBeat_eq
#print axioms Borgers.DominantExamples.scoreToBeat_update
#print axioms Borgers.DominantExamples.scoreToBeat_measurable
#print axioms Borgers.DominantExamples.canonicalAuction_pos_iff
#print axioms Borgers.DominantExamples.canonicalAuction_eq_one
#print axioms Borgers.DominantExamples.canonicalAuction_q_mem
#print axioms Borgers.DominantExamples.canonicalAuction_eq_zero
#print axioms Borgers.DominantExamples.winningTypes
#print axioms Borgers.DominantExamples.winningTypes_eq
#print axioms Borgers.DominantExamples.canonicalAuction_t
#print axioms Borgers.DominantExamples.winningTypes_update
#print axioms Borgers.DominantExamples.winningTypes_isLeast
#print axioms Borgers.DominantExamples.mem_winningTypes
#print axioms Borgers.DominantExamples.definition_4_3_alloc
#print axioms Borgers.DominantExamples.definition_4_3_pay
#print axioms Borgers.DominantExamples.canonicalAuction_report
#print axioms Borgers.DominantExamples.canonicalAuction_utility
#print axioms Borgers.DominantExamples.canonicalAuction_of_empty
#print axioms Borgers.DominantExamples.canonicalAuction_dominant
#print axioms Borgers.DominantExamples.canonicalAuction_lowest
#print axioms Borgers.DominantExamples.dominant_congr
#print axioms Borgers.DominantExamples.canonicalAuction_isDSIC
#print axioms Borgers.DominantExamples.proposition_4_4
#print axioms Borgers.DominantExamples.claim_4_2_price
#print axioms Borgers.DominantExamples.claim_4_2_winner_utility
#print axioms Borgers.DominantExamples.halfScore
#print axioms Borgers.DominantExamples.halfScore_isScore
#print axioms Borgers.DominantExamples.halfScore_auction
#print axioms Borgers.DominantExamples.claim_4_2_price_printed_false
#print axioms Borgers.DominantExamples.claim_4_2_winner_utility_printed_false
#print axioms Borgers.DominantExamples.sumAuction
#print axioms Borgers.DominantExamples.claim_4_2_not_all_canonical
#print axioms Borgers.DominantExamples.isIC_of_isDSIC
#print axioms Borgers.DominantExamples.isIR_of_isExPostIR
#print axioms Borgers.DominantExamples.U_lowest_eq_zero
#print axioms Borgers.DominantExamples.uniform_canonical_payment
#print axioms Borgers.DominantExamples.claim_4_1_stricter
#print axioms Borgers.DominantExamples.lowestReaching
#print axioms Borgers.DominantExamples.lowestReaching_bdd
#print axioms Borgers.DominantExamples.lowestReaching_mem
#print axioms Borgers.DominantExamples.lowestReaching_mono
#print axioms Borgers.DominantExamples.canonicalAuction_t_eq
#print axioms Borgers.DominantExamples.canonicalAuction_isFeasible
#print axioms Borgers.DominantExamples.scoreToBeat_lt_iff
#print axioms Borgers.DominantExamples.canonicalAuction_eq_winnerRule
#print axioms Borgers.DominantExamples.claim_4_2_revenue_canonical
#print axioms Borgers.DominantExamples.claim_4_2_revenue
#print axioms Borgers.DominantExamples.uniform_isScore
#print axioms Borgers.DominantExamples.id_isScore
#print axioms Borgers.DominantExamples.claim_4_2_second_price
#print axioms Borgers.DominantExamples.claim_4_2_welfare_expost
#print axioms Borgers.DominantExamples.claim_4_2_welfare
#print axioms Borgers.DominantExamples.secondPriceUtility
#print axioms Borgers.DominantExamples.secondPriceUtility_eq
#print axioms Borgers.DominantExamples.claim_4_1_weakly_dominant
#print axioms Borgers.DominantExamples.claim_4_1_not_strictly_dominant
#print axioms Borgers.DominantExamples.IsZeroOne
#print axioms Borgers.DominantExamples.AgreesOn
#print axioms Borgers.DominantExamples.proposition_4_5
#print axioms Borgers.DominantExamples.claim_4_3_cutoff_outside
#print axioms Borgers.DominantExamples.proposition_4_6
#print axioms Borgers.DominantExamples.IsZeroOne.nonneg
#print axioms Borgers.DominantExamples.othersScore
#print axioms Borgers.DominantExamples.othersScore_add
#print axioms Borgers.DominantExamples.othersScore_update
#print axioms Borgers.DominantExamples.sum_score_update
#print axioms Borgers.DominantExamples.producingTypes
#print axioms Borgers.DominantExamples.canonicalPublic
#print axioms Borgers.DominantExamples.IsCanonicalPublic
#print axioms Borgers.DominantExamples.canonicalPublic_of_le
#print axioms Borgers.DominantExamples.canonicalPublic_of_lt
#print axioms Borgers.DominantExamples.canonicalPublic_q_iff
#print axioms Borgers.DominantExamples.canonicalPublic_zeroOne
#print axioms Borgers.DominantExamples.producingTypes_update
#print axioms Borgers.DominantExamples.producingTypes_isLeast
#print axioms Borgers.DominantExamples.definition_4_4_pay
#print axioms Borgers.DominantExamples.canonicalPublic_report
#print axioms Borgers.DominantExamples.canonicalPublic_isDSIC
#print axioms Borgers.DominantExamples.canonicalPublic_lowest
#print axioms Borgers.DominantExamples.AgreesOn.dominant
#print axioms Borgers.DominantExamples.proposition_4_7
#print axioms Borgers.DominantExamples.claim_4_3_canonical_deficit
#print axioms Borgers.DominantExamples.problem_4_b
#print axioms Borgers.DominantExamples.integral_step
#print axioms Borgers.DominantExamples.problem_4_b_special
#print axioms Borgers.DominantExamples.fixedShares
#print axioms Borgers.DominantExamples.fixedShares_of_le
#print axioms Borgers.DominantExamples.fixedShares_of_not
#print axioms Borgers.DominantExamples.agreesOn_fixedShares_iff
#print axioms Borgers.DominantExamples.fixedShares_zeroOne
#print axioms Borgers.DominantExamples.fixedShares_dominant
#print axioms Borgers.DominantExamples.fixedShares_facts
#print axioms Borgers.DominantExamples.raise_type
#print axioms Borgers.DominantExamples.no_payment
#print axioms Borgers.DominantExamples.claim_4_3_constant_payments
#print axioms Borgers.DominantExamples.proposition_4_8
#print axioms Borgers.DominantExamples.openShares
#print axioms Borgers.DominantExamples.claim_4_3_closed_needed
#print axioms Borgers.DominantExamples.claim_4_3_cutoff_payment
#print axioms Borgers.DominantExamples.claim_4_3_cutoff_payment_printed_false
#print axioms Borgers.DominantExamples.pledgeGame
#print axioms Borgers.DominantExamples.claim_4_3_pledges
#print axioms Borgers.DominantExamples.stegMechanism
#print axioms Borgers.DominantExamples.stegMechanism_of_le
#print axioms Borgers.DominantExamples.stegMechanism_of_lt
#print axioms Borgers.DominantExamples.stegMechanism_facts
#print axioms Borgers.DominantExamples.claim_4_3_steg_surplus
#print axioms Borgers.DominantExamples.claim_4_3_steg
#print axioms Borgers.DominantExamples.claim_4_3_steg_instance
#print axioms Borgers.DominantExamples.claim_4_3_steg_degenerate
#print axioms Borgers.DominantExamples.measurable_othersScore
#print axioms Borgers.DominantExamples.canonicalPublic_t_eq
#print axioms Borgers.DominantExamples.canonicalPublic_interim
#print axioms Borgers.DominantExamples.claim_4_3_profit
#print axioms Borgers.DominantExamples.claim_4_3_second_best
#print axioms Borgers.DominantExamples.claim_4_3_second_best_instance
#print axioms Borgers.DominantExamples.doubleScore
#print axioms Borgers.DominantExamples.doubleScore_isScore
#print axioms Borgers.DominantExamples.problem_4_a
#print axioms Borgers.DominantExamples.fixedShares_not_canonical
#print axioms Borgers.DominantExamples.problem_4_c
#print axioms Borgers.DominantExamples.shiftScore
#print axioms Borgers.DominantExamples.shiftScore_isScore
#print axioms Borgers.DominantExamples.shiftScore_sum
#print axioms Borgers.DominantExamples.problem_4_c_fixedShares
#print axioms Borgers.DominantExamples.cautiousScore
#print axioms Borgers.DominantExamples.problem_4_d
#print axioms Borgers.DominantExamples.trade_isTypeProfile
#print axioms Borgers.DominantExamples.trade_isTypeProfile_mk
#print axioms Borgers.DominantExamples.trade_eta
#print axioms Borgers.DominantExamples.IsDeterministicTrade
#print axioms Borgers.DominantExamples.IsRandomTrade
#print axioms Borgers.DominantExamples.IsDeterministicTrade.isRandomTrade
#print axioms Borgers.DominantExamples.trade_expostUtility
#print axioms Borgers.DominantExamples.isDSIC_trade_iff
#print axioms Borgers.DominantExamples.isExPostIR_trade_iff
#print axioms Borgers.DominantExamples.isBalanced_trade_iff
#print axioms Borgers.DominantExamples.isDSIC_iff_isDominant
#print axioms Borgers.DominantExamples.isExPostIR_iff_trade
#print axioms Borgers.DominantExamples.claim_4_4_bayesian
#print axioms Borgers.DominantExamples.proposition_4_9
#print axioms Borgers.DominantExamples.proposition_4_10
#print axioms Borgers.DominantExamples.claim_4_4_random_rules
#print axioms Borgers.DominantExamples.claim_4_4_revelation
#print axioms Borgers.DominantExamples.acceptPrice
#print axioms Borgers.DominantExamples.acceptStrategies
#print axioms Borgers.DominantExamples.acceptPrice_dominant
#print axioms Borgers.DominantExamples.HasCanonicalForm
#print axioms Borgers.DominantExamples.HasCanonicalForm.mk
#print axioms Borgers.DominantExamples.HasCanonicalForm.trade
#print axioms Borgers.DominantExamples.HasCanonicalForm.no_trade
#print axioms Borgers.DominantExamples.IsCanonicalPair
#print axioms Borgers.DominantExamples.IsCanonicalTrade
#print axioms Borgers.DominantExamples.claim_4_4_canonical_unique
#print axioms Borgers.DominantExamples.nearType
#print axioms Borgers.DominantExamples.nearType_of_mem
#print axioms Borgers.DominantExamples.nearType_mem
#print axioms Borgers.DominantExamples.nearType_mono
#print axioms Borgers.DominantExamples.canonicalReceipt
#print axioms Borgers.DominantExamples.canonicalPayment
#print axioms Borgers.DominantExamples.canonicalTradeSet
#print axioms Borgers.DominantExamples.canonicalTrade
#print axioms Borgers.DominantExamples.canonicalTradeSet_iff
#print axioms Borgers.DominantExamples.canonicalTrade_of_mem
#print axioms Borgers.DominantExamples.canonicalTrade_of_notMem
#print axioms Borgers.DominantExamples.canonicalTrade_spec
#print axioms Borgers.DominantExamples.canonicalTrade_isCanonical
#print axioms Borgers.DominantExamples.HasCanonicalForm.isDeterministic
#print axioms Borgers.DominantExamples.proposition_4_11
#print axioms Borgers.DominantExamples.canonicalTrade_isAdmissible
#print axioms Borgers.DominantExamples.IsCanonicalTrade.bayesian
#print axioms Borgers.DominantExamples.tradePivot_transfers
#print axioms Borgers.DominantExamples.claim_4_4_canonical_pivot
#print axioms Borgers.DominantExamples.discountedPair
#print axioms Borgers.DominantExamples.discountedPair_continuousOn
#print axioms Borgers.DominantExamples.discountedPair_isCanonicalPair
#print axioms Borgers.DominantExamples.claim_4_4_canonical_second_best
#print axioms Borgers.DominantExamples.claim_4_4_canonical_profit
#print axioms Borgers.DominantExamples.gapTrade
#print axioms Borgers.DominantExamples.gapTrade_of_le
#print axioms Borgers.DominantExamples.gapTrade_of_lt
#print axioms Borgers.DominantExamples.gapTrade_isCanonical
#print axioms Borgers.DominantExamples.gapTrade_surplus
#print axioms Borgers.DominantExamples.gapTrade_isAdmissible
#print axioms Borgers.DominantExamples.claim_4_4_gapTrade_uniform
#print axioms Borgers.DominantExamples.trade_transfer_bounds
#print axioms Borgers.DominantExamples.trade_price_unique
#print axioms Borgers.DominantExamples.IsFixedPriceTrade
#print axioms Borgers.DominantExamples.IsFixedPriceTrade.mk
#print axioms Borgers.DominantExamples.IsFixedPriceTrade.transfers
#print axioms Borgers.DominantExamples.IsFixedPriceTrade.willing
#print axioms Borgers.DominantExamples.IsFixedPriceTrade.seller
#print axioms Borgers.DominantExamples.IsFixedPriceTrade.buyer
#print axioms Borgers.DominantExamples.proposition_4_12_general
#print axioms Borgers.DominantExamples.IsFixedPriceTrade.trade_of_closed
#print axioms Borgers.DominantExamples.proposition_4_12
#print axioms Borgers.DominantExamples.tradePostedPrice_fixedPrice
#print axioms Borgers.DominantExamples.strictPriceTrade
#print axioms Borgers.DominantExamples.proposition_4_12_closed_needed
#print axioms Borgers.DominantExamples.claim_4_4_canonical_balanced
#print axioms Borgers.DominantExamples.claim_4_4_weak_balance
#print axioms Borgers.DominantExamples.claim_4_4_weak_balance_instance
#print axioms Borgers.DominantExamples.claim_4_4_pivot_deficit
#print axioms Borgers.DominantExamples.claim_4_4_efficient_weak_balance
#print axioms Borgers.DominantExamples.IsBalancedTrade
#print axioms Borgers.DominantExamples.IsBalancedTrade.mk
#print axioms Borgers.DominantExamples.IsBalancedTrade.random
#print axioms Borgers.DominantExamples.IsBalancedTrade.dsic
#print axioms Borgers.DominantExamples.IsBalancedTrade.rational
#print axioms Borgers.DominantExamples.IsBalancedTrade.balanced
#print axioms Borgers.DominantExamples.tradePostedPrice_isBalancedTrade
#print axioms Borgers.DominantExamples.eq_of_locally_constant
#print axioms Borgers.DominantExamples.IsBalancedTrade.bounds
#print axioms Borgers.DominantExamples.IsBalancedTrade.no_trade
#print axioms Borgers.DominantExamples.IsBalancedTrade.antitone
#print axioms Borgers.DominantExamples.IsBalancedTrade.monotone
#print axioms Borgers.DominantExamples.IsBalancedTrade.integrable_seller
#print axioms Borgers.DominantExamples.IsBalancedTrade.integrable_buyer
#print axioms Borgers.DominantExamples.IsBalancedTrade.seller_diff
#print axioms Borgers.DominantExamples.IsBalancedTrade.buyer_diff
#print axioms Borgers.DominantExamples.IsBalancedTrade.rectangle
#print axioms Borgers.DominantExamples.IsBalancedTrade.additive_small
#print axioms Borgers.DominantExamples.claim_4_4_random_additive
#print axioms Borgers.DominantExamples.IsBalancedTrade.disjoint_le
#print axioms Borgers.DominantExamples.priceMixture
#print axioms Borgers.DominantExamples.priceMixture_average
#print axioms Borgers.DominantExamples.priceMixture_gain
#print axioms Borgers.DominantExamples.priceMixture_spec
#print axioms Borgers.DominantExamples.isClosed_iff_upperSemicontinuousOn
#print axioms Borgers.DominantExamples.usc_near
#print axioms Borgers.DominantExamples.priceDistribution
#print axioms Borgers.DominantExamples.IsBalancedTrade.priceDistribution_mono
#print axioms Borgers.DominantExamples.IsBalancedTrade.priceDistribution_right
#print axioms Borgers.DominantExamples.IsBalancedTrade.priceDistribution_left
#print axioms Borgers.DominantExamples.IsBalancedTrade.priceDistribution_Icc
#print axioms Borgers.DominantExamples.IsBalancedTrade.exists_price_law
#print axioms Borgers.DominantExamples.claim_4_4_random_prices
#print axioms Borgers.DominantExamples.tradePostedPrice_isTradeRule
#print axioms Borgers.DominantExamples.uniform_fixed_price_buyer
#print axioms Borgers.DominantExamples.uniform_fixed_price_seller
#print axioms Borgers.DominantExamples.claim_4_4_uniform_fixed_price
#print axioms Borgers.DominantExamples.uniform_fixed_price_le
#print axioms Borgers.DominantExamples.claim_4_4_uniform_comparison
#print axioms Borgers.DominantExamples.claim_4_4_uniform_dominant_bound
#print axioms Borgers.DominantExamples.claim_4_4_uniform_random_bound
#print axioms Borgers.DominantExamples.namingTrade
#print axioms Borgers.DominantExamples.namingTrade_buyer
#print axioms Borgers.DominantExamples.namingTrade_seller
#print axioms Borgers.DominantExamples.namingTrade_draw
#print axioms Borgers.DominantExamples.namingTrade_average
#print axioms Borgers.DominantExamples.problem_4_e_balanced
#print axioms Borgers.DominantExamples.problem_4_e_seller_gain
#print axioms Borgers.DominantExamples.problem_4_e_buyer_gain
#print axioms Borgers.DominantExamples.problem_4_e_not_dsic
#print axioms Borgers.DominantExamples.problem_4_e_utilities
#print axioms Borgers.DominantExamples.problem_4_e_rationality
#print axioms Borgers.DominantExamples.problem_4_e
#print axioms Borgers.DominantExamples.problem_4_e_unit_interval
