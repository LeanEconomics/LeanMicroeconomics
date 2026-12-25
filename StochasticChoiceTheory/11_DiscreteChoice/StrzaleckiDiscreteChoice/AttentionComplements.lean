/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiDiscreteChoice.Substitution

/-!
# Attention creates complementarities

Strzalecki, *Stochastic Choice Theory*, Example 10.9 (pp. 147-148). Three goods and two equally
likely states; the agent may learn the state at a cost `k`, or buy a good without learning. If the
price of the second good rises from zero to one, the agent stops learning and the demand for the
first good falls from `1/2` to `0`.

The printed cost `k = 1/2` makes the agent exactly indifferent after the price change
(`example_10_9_printed_false`), so that nothing follows from optimality. The example is correct for
every cost strictly between `1/2` and `1` (`example_10_9`).
-/

namespace Strzalecki.DiscreteChoice

open Strzalecki.RandomUtility

/-- **Table 10.1** (Strzalecki, p. 147): the utility of the goods `x₁, x₂, x₃` (here `0, 1, 2`) in
the states `s₁, s₂` (here `0, 1`). -/
def attentionValue : Fin 3 → Fin 2 → ℝ := ![![4, 0], ![0, 4], ![3, 3]]

/-- A plan of the agent: either a good that is bought without learning the state, or a good for each
state, bought after learning it. -/
abbrev AttentionPlan := Fin 3 ⊕ (Fin 2 → Fin 3)

/-- The good that a plan buys in a state. -/
def AttentionPlan.good (a : AttentionPlan) (s : Fin 2) : Fin 3 :=
  Sum.elim (fun x _ => x) (fun σ => σ) a s

/-- The expected payoff of a plan at the prices `p`, if learning costs `k` and both states have
probability `1/2`. -/
noncomputable def AttentionPlan.payoff (k : ℝ) (p : Fin 3 → ℝ) (a : AttentionPlan) : ℝ :=
  ∑ s, (attentionValue (a.good s) s - p (a.good s)) / 2 - Sum.elim (fun _ => 0) (fun _ => k) a

/-- A plan is optimal. -/
def AttentionPlan.IsOptimal (k : ℝ) (p : Fin 3 → ℝ) (a : AttentionPlan) : Prop :=
  ∀ b : AttentionPlan, b.payoff k p ≤ a.payoff k p

/-- The unconditional demand for good `x` under a plan. -/
noncomputable def AttentionPlan.demand (a : AttentionPlan) (x : Fin 3) : ℝ :=
  ∑ s, if a.good s = x then (1 / 2 : ℝ) else 0

/-- Learn the state and buy the good that is best in it. -/
def learnBoth : AttentionPlan := Sum.inr ![0, 1]

/-- Buy the safe third good without learning the state. -/
def buySafe : AttentionPlan := Sum.inl 2

/-- The payoff of buying `x` without learning. -/
theorem payoff_inl (k : ℝ) (p : Fin 3 → ℝ) (x : Fin 3) :
    AttentionPlan.payoff k p (Sum.inl x) =
      (attentionValue x 0 + attentionValue x 1) / 2 - p x := by
  simp only [AttentionPlan.payoff, AttentionPlan.good, Sum.elim_inl, Fin.sum_univ_two]
  ring

/-- The payoff of learning and buying `σ s` in state `s`. -/
theorem payoff_inr (k : ℝ) (p : Fin 3 → ℝ) (σ : Fin 2 → Fin 3) :
    AttentionPlan.payoff k p (Sum.inr σ) =
      (attentionValue (σ 0) 0 - p (σ 0)) / 2 + (attentionValue (σ 1) 1 - p (σ 1)) / 2 - k := by
  simp only [AttentionPlan.payoff, AttentionPlan.good, Sum.elim_inr, Fin.sum_univ_two]

/-- A plan that learns is given by its two purchases. -/
theorem learn_ext {σ : Fin 2 → Fin 3} {x y : Fin 3} (h0 : σ 0 = x) (h1 : σ 1 = y) :
    σ = ![x, y] := by
  funext s
  fin_cases s
  · exact h0
  · exact h1

/-- **At zero prices the agent learns**, for every cost below one: the unique optimal plan is to
learn the state and to buy the good that is best in it. -/
theorem attention_zero_prices {k : ℝ} (hk : k < 1) (a : AttentionPlan) :
    a.IsOptimal k 0 ↔ a = learnBoth := by
  have hval : AttentionPlan.payoff k 0 learnBoth = 4 - k := by
    rw [learnBoth, payoff_inr]
    norm_num [attentionValue]
  have key : ∀ b : AttentionPlan, b ≠ learnBoth → b.payoff k 0 < 4 - k := fun b hb => by
    rcases b with x | σ
    · rw [payoff_inl]
      fin_cases x <;> norm_num [attentionValue] <;> linarith
    · rw [payoff_inr]
      rcases h0 : σ 0 with ⟨i, hi⟩
      rcases h1 : σ 1 with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;> norm_num [attentionValue]
      exact hb (congrArg Sum.inr (learn_ext h0 h1))
  constructor
  · intro h
    by_contra hne
    have h1 := h learnBoth
    linarith [key a hne]
  · rintro rfl b
    by_cases hb : b = learnBoth
    · rw [hb]
    · rw [hval]
      exact (key b hb).le

/-- The payoffs after the price of the second good has risen to one. -/
theorem attention_higher_price {k : ℝ} (hk : 1 / 2 ≤ k) (b : AttentionPlan) :
    b.payoff k ![0, 1, 0] ≤ 3 ∧ (b.payoff k ![0, 1, 0] = 3 ↔
      b = buySafe ∨ (k = 1 / 2 ∧ (b = learnBoth ∨ b = Sum.inr ![0, 2]))) := by
  rcases b with x | σ
  · rw [payoff_inl]
    fin_cases x <;> norm_num [attentionValue, buySafe, learnBoth]
  · rw [payoff_inr]
    have hσ : ∀ x y : Fin 3, (Sum.inr σ : AttentionPlan) = Sum.inr ![x, y] ↔
        σ 0 = x ∧ σ 1 = y := fun x y =>
      ⟨fun h => by rw [Sum.inr.inj h]; exact ⟨rfl, rfl⟩,
        fun h => congrArg Sum.inr (learn_ext h.1 h.2)⟩
    rw [learnBoth, hσ, hσ]
    rcases h0 : σ 0 with ⟨i, hi⟩
    rcases h1 : σ 1 with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> norm_num [attentionValue, buySafe] <;>
      first
        | linarith
        | (constructor <;> linarith)
        | (refine ⟨by linarith, ?_⟩; constructor <;> intros <;> linarith)

/-- **Example 10.9, corrected** (Strzalecki, pp. 147-148): if learning costs strictly between `1/2`
and `1`, then at zero prices the unique optimal plan is to learn, with demand `(1/2, 1/2, 0)`, and
at the prices `(0, 1, 0)` it is to buy the third good without learning, with demand `(0, 0, 1)`. So
the demand for the first good falls when the price of the second good rises. In state `s₁` the
demand changes from `(1, 0, 0)` to `(0, 0, 1)`. -/
theorem example_10_9 {k : ℝ} (h1 : 1 / 2 < k) (h2 : k < 1) :
    (∀ a : AttentionPlan, a.IsOptimal k 0 ↔ a = learnBoth) ∧
    (∀ a : AttentionPlan, a.IsOptimal k ![0, 1, 0] ↔ a = buySafe) ∧
    learnBoth.demand = ![1 / 2, 1 / 2, 0] ∧ buySafe.demand = ![0, 0, 1] ∧
    learnBoth.good 0 = 0 ∧ buySafe.good 0 = 2 := by
  have hval : buySafe.payoff k ![0, 1, 0] = 3 := (attention_higher_price h1.le _).2.2 (Or.inl rfl)
  refine ⟨attention_zero_prices h2, fun a => ⟨fun h => ?_, ?_⟩, ?_, ?_, rfl, rfl⟩
  · have h3 := attention_higher_price h1.le a
    have h4 := h buySafe
    rw [hval] at h4
    rcases h3.2.1 (le_antisymm h3.1 h4) with h5 | h5
    · exact h5
    · exact absurd h5.1 h1.ne'
  · rintro rfl b
    rw [hval]
    exact (attention_higher_price h1.le b).1
  · funext x
    fin_cases x <;> simp [AttentionPlan.demand, AttentionPlan.good, learnBoth, Fin.sum_univ_two]
  · funext x
    fin_cases x <;> norm_num [AttentionPlan.demand, AttentionPlan.good, buySafe, Fin.sum_univ_two]

/-- **Example 10.9 is an exact tie as printed** (Strzalecki, pp. 147-148): with the cost `1/2` three
plans are optimal at the prices `(0, 1, 0)`. One of them is to learn and to buy the first good in
state `s₁` and the second in state `s₂`, as before the price change, so that optimality does not
imply that the demand for the first good falls. -/
theorem example_10_9_printed_false : (∀ a : AttentionPlan, a.IsOptimal (1 / 2) ![0, 1, 0] ↔
      a = buySafe ∨ a = learnBoth ∨ a = Sum.inr ![0, 2]) ∧
    learnBoth.IsOptimal (1 / 2) 0 ∧ learnBoth.IsOptimal (1 / 2) ![0, 1, 0] := by
  have hval := (attention_higher_price le_rfl buySafe).2.2 (Or.inl rfl)
  have key : ∀ a : AttentionPlan, a.IsOptimal (1 / 2) ![0, 1, 0] ↔
      a = buySafe ∨ a = learnBoth ∨ a = Sum.inr ![0, 2] := fun a => by
    obtain ⟨h1, h2⟩ := attention_higher_price le_rfl a
    constructor
    · intro h
      have h4 := h buySafe
      rw [hval] at h4
      rcases h2.1 (le_antisymm h1 h4) with h5 | h5
      · exact Or.inl h5
      · exact Or.inr h5.2
    · intro h b
      rw [h2.2 (h.imp_right fun h5 => ⟨rfl, h5⟩)]
      exact (attention_higher_price le_rfl b).1
  exact ⟨key, (attention_zero_prices (by norm_num) _).2 rfl, (key _).2 (Or.inr (Or.inl rfl))⟩

/-- **Costly attention is not a quasilinear IARU** (Strzalecki, p. 147): no simple IARU with utility
quasilinear in prices has the demands of Example 10.9 at both price vectors, because its goods are
gross substitutes. -/
theorem claim_10_6_attention_not_iaru {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {ε : Ω → Fin 3 → ℝ} {ρ : DemandSystem (Fin 3)} (h : SimpleIARURep P ε ρ) (w : Fin 3 → ℝ) :
    ¬ ((priceDemand ρ w).P 0 0 = learnBoth.demand 0 ∧
      (priceDemand ρ w).P ![0, 1, 0] 0 = buySafe.demand 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, h3, h4, -⟩ := example_10_9 (k := 3 / 4) (by norm_num) (by norm_num)
  have h5 := (claim_10_6_substitutes h w 0 1).1 0 (by decide) (by norm_num : (0 : ℝ) ≤ 1)
  have e0 : Function.update (0 : Fin 3 → ℝ) 1 0 = 0 := Function.update_eq_self 1 (0 : Fin 3 → ℝ)
  have e1 : Function.update (0 : Fin 3 → ℝ) 1 1 = ![0, 1, 0] := by
    funext i
    fin_cases i <;> rfl
  beta_reduce at h5
  rw [e0, e1, h1, h2, h3, h4] at h5
  norm_num at h5

end Strzalecki.DiscreteChoice
