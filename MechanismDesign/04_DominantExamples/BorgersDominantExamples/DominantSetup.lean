/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.BayesianRevelation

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
