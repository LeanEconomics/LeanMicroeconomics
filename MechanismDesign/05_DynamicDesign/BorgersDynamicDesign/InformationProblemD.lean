/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Problem (d) of Chapter 11: a private signal that hurts the buyer

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.5, Problem (d) (p. 234).

The buyer first observes `τ ∈ {1, 3}`, then, after accepting the mechanism, `σ ∈ {1, 3}`. The
valuation is `τ + σ`, all draws are equally likely, and the seller's opportunity cost is `1/2`.
Signals are coded as Booleans, `true` for `3` and `false` for `1` (`sigVal`).

* `problem_11_d_i`: in every incentive compatible mechanism lying off the path is optimal.
* `problem_11_d_ii`: the optimal mechanisms have `q₁₁ = 0` and `q₁₃ = q₃₁ = q₃₃ = 1`. The printed
  `q₁₁ = 1` is an error (`problem_11_d_ii_printed_false`).
* `problem_11_d_iii`: without the signal `σ`, always selling is optimal.
* `problem_11_d_iv`: the buyer is worse off with the private signal.
-/

namespace Borgers.DynamicDesign

/-- The value of a signal: `true` stands for `3`, `false` for `1`. -/
def sigVal (b : Bool) : ℝ := if b then 3 else 1

/-- A direct mechanism of Problem (d): the probabilities `q_{τσ}` and the payments `t_{τσ}`. -/
structure SignalScheme where
  q : Bool → Bool → ℝ
  t : Bool → Bool → ℝ

namespace SignalScheme

variable (K : SignalScheme)

/-- The utility of the buyer with the signals `(τ, σ)` who reports `(τ', σ')`. -/
def post (τ σ τ' σ' : Bool) : ℝ := (sigVal τ + sigVal σ) * K.q τ' σ' - K.t τ' σ'

/-- The expected utility of type `τ` who reports `τ'`, and then `r σ` after the signal `σ`. -/
noncomputable def plan (τ τ' : Bool) (r : Bool → Bool) : ℝ :=
  (K.post τ false τ' (r false) + K.post τ true τ' (r true)) / 2

/-- The expected utility `U_τ` from telling the truth. -/
noncomputable def rent (τ : Bool) : ℝ := K.plan τ τ id

/-- Incentive compatibility: no plan of misreporting is better than the truth. -/
def IsIC : Prop := ∀ τ τ' r, K.plan τ τ' r ≤ K.rent τ

/-- Feasible mechanisms: probabilities, incentive compatible, and each type `τ` participates. -/
def IsFeasible : Prop :=
  (∀ τ σ, K.q τ σ ∈ Set.Icc (0 : ℝ) 1) ∧ K.IsIC ∧ ∀ τ, 0 ≤ K.rent τ

/-- The seller's expected profit, with the opportunity cost `1/2`. -/
noncomputable def profit : ℝ :=
  ((K.t false false - K.q false false / 2) + (K.t false true - K.q false true / 2) +
    (K.t true false - K.q true false / 2) + (K.t true true - K.q true true / 2)) / 4

/-- The mechanism maximises the profit among all feasible mechanisms. -/
def IsOptimal : Prop := K.IsFeasible ∧ ∀ K' : SignalScheme, K'.IsFeasible → K'.profit ≤ K.profit

variable {K}

/-- Incentive compatibility implies that the second signal is reported truthfully after a truthful
first report. -/
theorem IsIC.post_le (h : K.IsIC) (τ σ σ' : Bool) : K.post τ σ τ σ' ≤ K.post τ σ τ σ := by
  have h1 := h τ τ (Function.update id σ σ')
  cases σ <;> simp [plan, rent] at h1 <;> linarith

/-- The rent of the high type: `U₃ ≥ U₁ + q₁₁ + q₁₃`. -/
theorem IsIC.rent_true (h : K.IsIC) :
    K.rent false + K.q false false + K.q false true ≤ K.rent true := by
  have h1 := h true false fun _ => true
  have h2 := h.post_le false true false
  simp only [plan, rent, post, sigVal, id, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  linarith

/-- The profit is the virtual surplus minus the rents that are not needed. -/
theorem profit_eq : K.profit = (-(K.q false false) / 2 + 3 / 2 * K.q false true +
    7 / 2 * K.q true false + 11 / 2 * K.q true true) / 4 - K.rent false -
      (K.rent true - (K.rent false + K.q false false + K.q false true)) / 2 := by
  simp only [profit, plan, rent, post, sigVal, id, Bool.false_eq_true, ↓reduceIte]
  ring

end SignalScheme

/-- **Problem 11 (d)(i)** (Börgers, p. 234). In every incentive compatible mechanism lying off the
equilibrium path is optimal: after the report `τ = 1`, type `τ = 3` optimally reports `σ = 3` for
both values of `σ`, and after the report `τ = 3`, type `τ = 1` optimally reports `σ = 1` for both
values of `σ`. -/
theorem problem_11_d_i {K : SignalScheme} (h : K.IsIC) (σ σ' : Bool) :
    K.post true σ false σ' ≤ K.post true σ false true ∧
      K.post false σ true σ' ≤ K.post false σ true false := by
  have h1 := h.post_le false true false
  have h2 := h.post_le false false true
  have h3 := h.post_le true true false
  have h4 := h.post_le true false true
  constructor <;> cases σ <;> cases σ' <;>
    simp only [SignalScheme.post, sigVal, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 ⊢ <;>
    linarith

/-- The optimal mechanism of Problem (d)(ii): the posted price `4`, so that only the lowest type
`τ = σ = 1` does not buy. -/
def fourScheme : SignalScheme where
  q τ σ := if τ || σ then 1 else 0
  t τ σ := if τ || σ then 4 else 0

theorem fourScheme_facts : fourScheme.IsFeasible ∧ fourScheme.profit = 21 / 8 := by
  refine ⟨⟨fun τ σ => ?_, fun τ τ' r => ?_, fun τ => ?_⟩, ?_⟩
  · cases τ <;> cases σ <;> simp [fourScheme]
  · rcases h1 : r false <;> rcases h2 : r true <;> cases τ <;> cases τ' <;>
      norm_num [SignalScheme.plan, SignalScheme.rent, SignalScheme.post, fourScheme, sigVal,
        h1, h2]
  · cases τ <;>
      norm_num [SignalScheme.plan, SignalScheme.rent, SignalScheme.post, fourScheme, sigVal]
  · norm_num [SignalScheme.profit, fourScheme]

/-- **Problem 11 (d)(ii), corrected** (Börgers, p. 234). A feasible mechanism is optimal iff
`q₁₁ = 0`, `q₁₃ = q₃₁ = q₃₃ = 1`, `U₁ = 0` and `U₃ = 1`. The maximal profit is `21/8`; the posted
price `4` attains it. The book prints `q₁₁ = 1`. -/
theorem problem_11_d_ii : fourScheme.IsOptimal ∧ fourScheme.profit = 21 / 8 ∧
    ∀ K : SignalScheme, K.IsFeasible → (K.IsOptimal ↔ K.q false false = 0 ∧ K.q false true = 1 ∧
      K.q true false = 1 ∧ K.q true true = 1 ∧ K.rent false = 0 ∧ K.rent true = 1) := by
  obtain ⟨h1, h2⟩ := fourScheme_facts
  have key : ∀ K : SignalScheme, K.IsFeasible → K.profit ≤ 21 / 8 := fun K hK => by
    rw [SignalScheme.profit_eq]
    linarith [hK.2.1.rent_true, hK.2.2 false, (hK.1 false false).1, (hK.1 false true).2,
      (hK.1 true false).2, (hK.1 true true).2]
  refine ⟨⟨h1, fun K hK => (key K hK).trans h2.ge⟩, h2, fun K hK => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h3 := h.2 _ h1
    rw [h2, SignalScheme.profit_eq] at h3
    have g1 := hK.2.1.rent_true
    have g2 := hK.2.2 false
    have g3 := (hK.1 false false).1
    have g4 := (hK.1 false true).2
    have g5 := (hK.1 true false).2
    have g6 := (hK.1 true true).2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
    refine ⟨hK, fun K' hK' => (key K' hK').trans ?_⟩
    rw [SignalScheme.profit_eq, g1, g2, g3, g4, g5, g6]
    norm_num

/-- **Problem 11 (d)(ii) as printed is false** (Börgers, p. 234): no optimal mechanism has
`q₁₁ = 1`. With `q₁₁ = 1` the profit is at most `5/2 < 21/8`. -/
theorem problem_11_d_ii_printed_false : (¬∃ K : SignalScheme, K.IsOptimal ∧ K.q false false = 1 ∧
      K.q false true = 1 ∧ K.q true false = 1 ∧ K.q true true = 1) ∧
    ∀ K : SignalScheme, K.IsFeasible → K.q false false = 1 → K.profit ≤ 5 / 2 := by
  refine ⟨fun ⟨K, hK, h, _⟩ => ?_, fun K hK h => ?_⟩
  · linarith [((problem_11_d_ii.2.2 K hK.1).1 hK).1]
  · rw [SignalScheme.profit_eq, h]
    linarith [hK.2.1.rent_true, hK.2.2 false, (hK.1 false true).2, (hK.1 true false).2,
      (hK.1 true true).2]

/-- A static direct mechanism of Problem (d)(iii): the buyer knows only `τ`. -/
structure NoSignalScheme where
  q : Bool → ℝ
  t : Bool → ℝ

namespace NoSignalScheme

variable (K : NoSignalScheme)

/-- The expected utility of type `τ`, whose expected valuation is `τ + 2`, from the report `τ'`. -/
def report (τ τ' : Bool) : ℝ := (sigVal τ + 2) * K.q τ' - K.t τ'

/-- Feasible static mechanisms: probabilities, incentive compatible, individually rational. -/
def IsFeasible : Prop :=
  (∀ τ, K.q τ ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ τ τ', K.report τ τ' ≤ K.report τ τ) ∧
    ∀ τ, 0 ≤ K.report τ τ

/-- The seller's expected profit, with the opportunity cost `1/2`. -/
noncomputable def profit : ℝ := ((K.t false - K.q false / 2) + (K.t true - K.q true / 2)) / 2

/-- The mechanism maximises the profit among all feasible static mechanisms. -/
def IsOptimal : Prop :=
  K.IsFeasible ∧ ∀ K' : NoSignalScheme, K'.IsFeasible → K'.profit ≤ K.profit

end NoSignalScheme

/-- The price `3` for everybody. -/
def threeScheme : NoSignalScheme := ⟨fun _ => 1, fun _ => 3⟩

/-- The expected valuations of Problem (d)(iii) are `θ₁ = 3` and `θ₃ = 5`. -/
theorem problem_11_d_iii_values :
    ((sigVal false + sigVal false) + (sigVal false + sigVal true)) / 2 = 3 ∧
      ((sigVal true + sigVal false) + (sigVal true + sigVal true)) / 2 = 5 ∧
      sigVal false + 2 = 3 ∧ sigVal true + 2 = 5 := by
  norm_num [sigVal]

/-- **Problem 11 (d)(iii)** (Börgers, p. 234). If the buyer does not observe `σ`, then
`q₁ = q₃ = 1` with the price `3` is optimal, with the profit `5/2`. A feasible mechanism is optimal
iff `q₁ = q₃ = 1` and both types pay `3`. -/
theorem problem_11_d_iii : threeScheme.IsOptimal ∧ threeScheme.profit = 5 / 2 ∧
    ∀ K : NoSignalScheme, K.IsOptimal ↔
      K.q false = 1 ∧ K.q true = 1 ∧ K.t false = 3 ∧ K.t true = 3 := by
  have hF : ∀ K : NoSignalScheme, K.q false = 1 → K.q true = 1 → K.t false = 3 → K.t true = 3 →
      K.IsFeasible ∧ K.profit = 5 / 2 := by
    intro K h1 h2 h3 h4
    refine ⟨⟨fun τ => ?_, fun τ τ' => ?_, fun τ => ?_⟩, ?_⟩
    · cases τ
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    · cases τ <;> cases τ' <;> simp only [NoSignalScheme.report, h1, h2, h3, h4, le_refl]
    · cases τ <;> norm_num [NoSignalScheme.report, h1, h2, h3, h4, sigVal]
    · rw [NoSignalScheme.profit, h1, h2, h3, h4]
      norm_num
  have key : ∀ K : NoSignalScheme, K.IsFeasible → K.profit ≤ 5 / 2 ∧ (K.profit = 5 / 2 →
      K.q false = 1 ∧ K.q true = 1 ∧ K.t false = 3 ∧ K.t true = 3) := by
    intro K hK
    have g1 := hK.2.1 true false
    have g2 := hK.2.2 false
    have g3 := (hK.1 false).2
    have g4 := (hK.1 true).2
    simp only [NoSignalScheme.report, sigVal, Bool.false_eq_true, ↓reduceIte] at g1 g2
    rw [NoSignalScheme.profit]
    refine ⟨by linarith, fun h => ⟨?_, ?_, ?_, ?_⟩⟩ <;> linarith
  obtain ⟨h1, h2⟩ := hF threeScheme rfl rfl rfl rfl
  refine ⟨⟨h1, fun K hK => (key K hK).1.trans h2.ge⟩, h2, fun K => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (key K h.1).2 (le_antisymm (key K h.1).1 (h2.ge.trans (h.2 _ h1)))
  · obtain ⟨g1, g2⟩ := hF K h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨g1, fun K' hK' => (key K' hK').1.trans g2.ge⟩

/-- **Problem 11 (d)(iv)** (Börgers, p. 234). The buyer is worse off if she receives the signal `σ`
privately than if she does not receive it. In every optimal mechanism with the private signal
the ex ante expected utility is `1/2`, and in every optimal mechanism without it `1`. Type `τ = 3`
gets `1` instead of `2`, and type `τ = 1` gets zero in both cases. -/
theorem problem_11_d_iv {K : SignalScheme} {K' : NoSignalScheme} (hK : K.IsOptimal)
    (hK' : K'.IsOptimal) :
    (K.rent false = 0 ∧ K.rent true = 1 ∧ K'.report false false = 0 ∧ K'.report true true = 2) ∧
      (K.rent false + K.rent true) / 2 = 1 / 2 ∧
      (K'.report false false + K'.report true true) / 2 = 1 := by
  obtain ⟨-, -, -, -, h5, h6⟩ := (problem_11_d_ii.2.2 K hK.1).1 hK
  obtain ⟨g1, g2, g3, g4⟩ := (problem_11_d_iii.2.2 K').1 hK'
  have e1 : K'.report false false = 0 := by
    rw [NoSignalScheme.report, g1, g3]
    norm_num [sigVal]
  have e2 : K'.report true true = 2 := by
    rw [NoSignalScheme.report, g2, g4]
    norm_num [sigVal]
  refine ⟨⟨h5, h6, e1, e2⟩, ?_, ?_⟩
  · rw [h5, h6]; norm_num
  · rw [e1, e2]; norm_num

end Borgers.DynamicDesign
