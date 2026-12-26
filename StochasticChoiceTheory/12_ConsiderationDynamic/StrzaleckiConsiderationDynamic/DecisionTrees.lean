/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiConsiderationDynamic.ShockDifferences

/-!
# Dynamic additive random utility and dynamic logit on decision trees

Strzalecki, *Stochastic Choice Theory*, Section 12.5 (pp. 161-162). An action today is a pair of an
immediate payoff `z` and a continuation menu.

* `Node Z n` is the set of actions with `n` further periods after the current one, so the period is
  counted from the end: `Node Z 0 = Z` and `Node Z (n + 1) = Z × Menu (Node Z n)`. The number of
  periods is finite and arbitrary.
* `ADRURep` is formula (12.4). The utility without the current shock (`treeValue`) is computed by
  the recursion of (12.4), where the shocks of every period are independent of the past, so that
  the expectation of the next period is a number.
* The shocks of a period are a random function on the possibly infinite set of all actions. This
  gives one distribution that represents the choices from all menus.
* Dynamic logit is `IIDRep` with the Gumbel distribution. The axiomatic characterisation of
  Fudenberg and Strzalecki (2015) is only cited in the book, and only the necessity of the axioms is
  proved here: `claim_12_5_logit_iia`, `claim_12_5_logit_axioms`.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

/-! ### Decision trees and additive dynamic random utility -/

/-- The **actions with `n` further periods** (Strzalecki, p. 161): in the last period an action is a
payoff in `Z`; before, it is a pair of a payoff and a continuation menu. -/
def Node (Z : Type u) : ℕ → Type u
  | 0 => Z
  | n + 1 => Z × Menu (Node Z n)

/-- The action that pays `z` and leads to the menu `A`. -/
def act {Z : Type u} {n : ℕ} (z : Z) (A : Menu (Node Z n)) : Node Z (n + 1) := (z, A)

/-- The payoff today of an action. -/
def payoff {Z : Type u} : ∀ {n : ℕ}, Node Z n → Z
  | 0 => fun z => z
  | _ + 1 => fun x => x.1

/-- The **utility without the current shock** in formula (12.4) (Strzalecki, p. 161): the payoff
`v_n(z)` plus the discounted expected maximum of the utilities in the continuation menu. -/
noncomputable def treeValue {Z : Type u} (v : ℕ → Z → ℝ) (δ : ℝ)
    (μ : ∀ n, Measure (Node Z n → ℝ)) : ∀ n, Node Z n → ℝ
  | 0 => fun z => v 0 z
  | n + 1 => fun x =>
      v (n + 1) x.1 + δ * socialSurplus (μ n) (fun e y => treeValue v δ μ n y + e y) x.2

/-- **Additive dynamic random utility (ADRU)**, formula (12.4) (Strzalecki, p. 161): in every period
the choices are represented by the utility `v_t(z) + δ E[max U_{t+1}] + ε_t(z, A)`. Here `μ n` is
the distribution of the shocks in the period that is followed by `n` further periods. -/
def ADRURep {Z : Type u} (v : ℕ → Z → ℝ) (δ : ℝ) (μ : ∀ n, Measure (Node Z n → ℝ))
    (ρ : ∀ n, SCF (Node Z n)) : Prop :=
  ∀ n, RURep (μ n) (fun e x => treeValue v δ μ n x + e x) (ρ n)

/-- **The i.i.d. representation** (Strzalecki, pp. 159, 162): additive dynamic random utility where
the shocks are independent across alternatives and time with the distribution `ν`. -/
def IIDRep {Z : Type u} (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : ℕ → Z → ℝ) (δ : ℝ)
    (ρ : ∀ n, SCF (Node Z n)) : Prop :=
  ADRURep v δ (fun n => iidShocks ν (Node Z n)) ρ

/-- **Dynamic logit** (Strzalecki, p. 161): the i.i.d. representation with TIEV shocks and a
discount factor in `[0, 1]`. -/
def DynamicLogitRep {Z : Type u} (v : ℕ → Z → ℝ) (δ : ℝ) (ρ : ∀ n, SCF (Node Z n)) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧
    letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
    IIDRep (CE.StochasticChoice.gumbelMeasure 1) v δ ρ

variable {Z : Type u}

theorem treeValue_zero (v : ℕ → Z → ℝ) (δ : ℝ) (μ : ∀ n, Measure (Node Z n → ℝ)) (z : Z) :
    treeValue v δ μ 0 z = v 0 z := rfl

theorem treeValue_act (v : ℕ → Z → ℝ) (δ : ℝ) (μ : ∀ n, Measure (Node Z n → ℝ)) {n : ℕ} (z : Z)
    (A : Menu (Node Z n)) : treeValue v δ μ (n + 1) (act z A) =
      v (n + 1) z + δ * socialSurplus (μ n) (fun e y => treeValue v δ μ n y + e y) A := rfl

theorem act_injective {n : ℕ} {z z' : Z} {A B : Menu (Node Z n)} (h : act z A = act z' B) :
    z = z' ∧ A = B := Prod.mk.inj h

/-- **I.i.d. representations exist** for all payoffs, all discount factors and all shocks without
atoms. The set `Z` is arbitrary. -/
theorem exists_iidRep (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (v : ℕ → Z → ℝ) (δ : ℝ) : ∃ ρ : ∀ n, SCF (Node Z n), IIDRep ν v δ ρ := by
  choose ρ hρ using fun n => exists_iid_rep (ν := ν)
    (treeValue v δ (fun n => iidShocks ν (Node Z n)) n)
  exact ⟨ρ, hρ⟩

/-- **Dynamic logit exists** for all payoffs and all discount factors in `[0, 1]`. -/
theorem exists_dynamicLogit (v : ℕ → Z → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ ρ : ∀ n, SCF (Node Z n), DynamicLogitRep v δ ρ := by
  have hp := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have ha := CE.StochasticChoice.gumbel_noAtoms one_pos
  obtain ⟨ρ, hρ⟩ := exists_iidRep (CE.StochasticChoice.gumbelMeasure 1) v δ
  exact ⟨ρ, h0, h1, hρ⟩

/-! ### The discount factor is not identified in ADRU -/

/-- The part of the utility in (12.4) that comes from the future. -/
noncomputable def futureValue (v : ℕ → Z → ℝ) (δ : ℝ) (μ : ∀ n, Measure (Node Z n → ℝ)) (n : ℕ)
    (x : Node Z n) : ℝ := treeValue v δ μ n x - v n (payoff x)

/-- **In ADRU the discount factor is not identified** (Strzalecki, p. 161): the same choices are
represented with the same payoffs, the discount factor zero, and the shocks
`δ E[max U_{t+1}] + ε_t`. The set `Z` is arbitrary. -/
theorem claim_12_5_delta_not_identified {v : ℕ → Z → ℝ} {δ : ℝ} {μ : ∀ n, Measure (Node Z n → ℝ)}
    {ρ : ∀ n, SCF (Node Z n)} (h : ADRURep v δ μ ρ) :
    ADRURep v 0 (fun n => (μ n).map fun e x => futureValue v δ μ n x + e x) ρ := by
  have h0 : ∀ (μ' : ∀ n, Measure (Node Z n → ℝ)) (n : ℕ) (x : Node Z n),
      treeValue v 0 μ' n x = v n (payoff x) := by
    intro μ' n
    cases n with
    | zero => exact fun x => rfl
    | succ n =>
      intro x
      change v (n + 1) x.1 + 0 * _ = v (n + 1) x.1
      rw [zero_mul, add_zero]
  intro n
  have h1 := (h n).isProb
  have hg : Measurable fun (e : Node Z n → ℝ) x => futureValue v δ μ n x + e x := by fun_prop
  have hU : Measurable fun (e : Node Z n → ℝ) x => v n (payoff x) + e x := by fun_prop
  simp only [h0]
  refine ⟨inferInstance, hU, fun A x hx => ?_⟩
  rw [map_measureReal_apply hg (measurableSet_argmaxEvent hU A x), (h n).prob_eq A x hx]
  congr 1
  ext e
  simp only [argmaxEvent, Set.mem_ofPred_eq, Set.mem_preimage, futureValue]
  refine forall₂_congr fun y _ => ?_
  constructor <;> intro h2 <;> linarith

/-! ### Weak preference for flexibility -/

/-- **Axiom 12.3 (Weak Preference for Flexibility)** (Strzalecki, p. 162): if the menu `B` strictly
contains the menu `A`, then `(z, A)` is chosen from `{(z, B), (z, A)}` with a probability strictly
between zero and one half. -/
def WeakPreferenceForFlexibility (ρ : ∀ n, SCF (Node Z n)) : Prop :=
  ∀ (n : ℕ) (z : Z) (A B : Menu (Node Z n)), A.1 ⊂ B.1 → ∀ C : Finset (Node Z (n + 1)),
    (∀ x, x ∈ C ↔ x = act z B ∨ x = act z A) →
      0 < (ρ (n + 1)).P C (act z A) ∧ (ρ (n + 1)).P C (act z A) < 1 / 2

/-- **Weak Preference for Flexibility holds for all i.i.d. representations with unbounded support**
(Strzalecki, p. 162), if the discount factor is positive and the shocks have a mean. -/
theorem claim_12_5_weak_flexibility {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (hu : UnboundedSupport ν) {v : ℕ → Z → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep ν v δ ρ) : WeakPreferenceForFlexibility ρ := by
  classical
  intro n z A B hAB C hC
  have hne : act z A ≠ act z B := fun he => hAB.ne (congrArg Subtype.val (act_injective he).2)
  have hC' : C = {act z A, act z B} := by
    ext x
    rw [hC, Finset.mem_insert, Finset.mem_singleton, or_comm]
  have hlt := mul_lt_mul_of_pos_left
    (surplus_strictMono hν hu (treeValue v δ (fun n => iidShocks ν (Node Z n)) n) hAB) hδ
  have h1 := half_lt_choice_pair (h (n + 1)) hne.symm
  have h2 := (ρ (n + 1)).pair_add hne
  rw [Finset.pair_comm] at h1
  rw [hC']
  refine ⟨?_, ?_⟩
  · rw [choice_pair (h (n + 1)) hne]
    exact hu.diffProb_pos _
  · have h3 := h1.2 (by
      rw [treeValue_act, treeValue_act]
      exact (add_lt_add_iff_left _).2 hlt)
    linarith

/-- **Without discounted future utility the axiom fails**: for the discount factor zero every i.i.d.
representation gives the probability one half, if there are two payoffs. -/
theorem axiom_12_3_delta_zero_false {ν : Measure ℝ} [IsProbabilityMeasure ν] [Nontrivial Z]
    {v : ℕ → Z → ℝ} {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep ν v 0 ρ) :
    ¬ WeakPreferenceForFlexibility ρ := by
  classical
  intro hw
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  let x' : Node Z 0 := x
  let y' : Node Z 0 := y
  have hxy' : x' ≠ y' := hxy
  let A : Menu (Node Z 0) := ⟨{x'}, Finset.singleton_nonempty _⟩
  let B : Menu (Node Z 0) := ⟨{x', y'}, Finset.insert_nonempty _ _⟩
  have hAB : A.1 ⊂ B.1 := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, fun he => hxy' ?_⟩
    · exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 ht))
    · have h1 : y' ∈ A.1 := by
        rw [he]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.mem_singleton.1 h1).symm
  have hne : act x A ≠ act x B := fun he => hAB.ne (congrArg Subtype.val (act_injective he).2)
  have h1 := (hw 0 x A B hAB {act x A, act x B} fun t => by
    rw [Finset.mem_insert, Finset.mem_singleton, or_comm]).2
  have h2 := half_lt_choice_pair (h 1) hne.symm
  have h3 := (ρ 1).pair_add hne
  rw [Finset.pair_comm] at h2
  have h4 := h2.1 (by linarith)
  rw [treeValue_act, treeValue_act, zero_mul, zero_mul] at h4
  exact lt_irrefl _ h4

/-! ### Dynamic logit -/

/-- The logit formula in every period. -/
theorem DynamicLogitRep.formula {v : ℕ → Z → ℝ} {δ : ℝ} {ρ : ∀ n, SCF (Node Z n)}
    (h : DynamicLogitRep v δ ρ) : ∃ w : ∀ n, Node Z n → ℝ,
      (∀ n, ∀ A : Finset (Node Z n), ∀ x ∈ A,
        (ρ n).P A x = Real.exp (w n x) / ∑ y ∈ A, Real.exp (w n y)) ∧
      ∀ (n : ℕ) (z : Z) (A : Menu (Node Z n)), w (n + 1) (act z A) = v (n + 1) z +
        δ * (Real.log (∑ y ∈ A.1, Real.exp (w n y)) +
          ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1) := by
  have hp := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  refine ⟨treeValue v δ fun n => iidShocks (CE.StochasticChoice.gumbelMeasure 1) (Node Z n),
    fun n A x hx => gumbel_choice (h.2.2 n) hx, fun n z A => ?_⟩
  rw [treeValue_act, gumbel_surplus]

/-- **Dynamic logit satisfies Luce's IIA in every period** (Strzalecki, p. 161; Axiom 3.3): the odds
of two alternatives do not depend on the menu. All probabilities are positive. -/
theorem claim_12_5_logit_iia {v : ℕ → Z → ℝ} {δ : ℝ} {ρ : ∀ n, SCF (Node Z n)}
    (h : DynamicLogitRep v δ ρ) (n : ℕ) {A B : Finset (Node Z n)} {x y : Node Z n} (hxA : x ∈ A)
    (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
    0 < (ρ n).P A y ∧ (ρ n).P A x / (ρ n).P A y = (ρ n).P B x / (ρ n).P B y := by
  obtain ⟨w, hw, -⟩ := h.formula
  have key : ∀ C : Finset (Node Z n), x ∈ C → y ∈ C → 0 < (ρ n).P C y ∧
      (ρ n).P C x / (ρ n).P C y = Real.exp (w n x) / Real.exp (w n y) := by
    intro C hx hy
    have hS : 0 < ∑ t ∈ C, Real.exp (w n t) :=
      Finset.sum_pos (fun t _ => Real.exp_pos _) ⟨x, hx⟩
    rw [hw n C x hx, hw n C y hy]
    exact ⟨div_pos (Real.exp_pos _) hS, div_div_div_cancel_right₀ hS.ne' _ _⟩
  exact ⟨(key A hxA hyA).1, (key A hxA hyA).2.trans (key B hxB hyB).2.symm⟩

/-- **Axiom 12.4 (Recursivity)** (Strzalecki, p. 162): `(z, A)` is chosen from `{(z, B), (z, A)}` at
least as often as `(z, B)` iff in the next period an element of `A` is chosen from `A ∪ B` at least
as often as an element of `B`. -/
def Recursivity (ρ : ∀ n, SCF (Node Z n)) : Prop :=
  ∀ (n : ℕ) (z : Z) (A B : Menu (Node Z n)) (C : Finset (Node Z (n + 1))) (D : Finset (Node Z n)),
    (∀ x, x ∈ C ↔ x = act z B ∨ x = act z A) → (∀ x, x ∈ D ↔ x ∈ A.1 ∨ x ∈ B.1) →
      ((ρ (n + 1)).P C (act z B) ≤ (ρ (n + 1)).P C (act z A) ↔
        ∑ x ∈ B.1, (ρ n).P D x ≤ ∑ x ∈ A.1, (ρ n).P D x)

/-- **Dynamic logit satisfies Recursivity** (Strzalecki, p. 162), if the discount factor is
positive. -/
theorem claim_12_5_logit_recursivity {v : ℕ → Z → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {ρ : ∀ n, SCF (Node Z n)} (h : DynamicLogitRep v δ ρ) : Recursivity ρ := by
  obtain ⟨w, hw, hrec⟩ := h.formula
  intro n z A B C D hC hD
  have hA : act z A ∈ C := (hC _).2 (Or.inr rfl)
  have hB : act z B ∈ C := (hC _).2 (Or.inl rfl)
  have hS : 0 < ∑ t ∈ C, Real.exp (w (n + 1) t) :=
    Finset.sum_pos (fun t _ => Real.exp_pos _) ⟨_, hA⟩
  have hSD : 0 < ∑ t ∈ D, Real.exp (w n t) := by
    obtain ⟨a, ha⟩ := A.2
    exact Finset.sum_pos (fun t _ => Real.exp_pos _) ⟨a, (hD a).2 (Or.inl ha)⟩
  have hpos : ∀ E : Menu (Node Z n), 0 < ∑ t ∈ E.1, Real.exp (w n t) := fun E =>
    Finset.sum_pos (fun t _ => Real.exp_pos _) E.2
  have hsum : ∀ E : Menu (Node Z n), (∀ x ∈ E.1, x ∈ D) → ∑ x ∈ E.1, (ρ n).P D x =
      (∑ x ∈ E.1, Real.exp (w n x)) / ∑ t ∈ D, Real.exp (w n t) := by
    intro E hE
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx => hw n D x (hE x hx)
  rw [hw _ C _ hA, hw _ C _ hB, hsum A fun x hx => (hD x).2 (Or.inl hx),
    hsum B fun x hx => (hD x).2 (Or.inr hx), div_le_div_iff_of_pos_right hS,
    div_le_div_iff_of_pos_right hSD, Real.exp_le_exp, hrec, hrec, add_le_add_iff_left,
    mul_le_mul_iff_right₀ hδ, add_le_add_iff_right, Real.log_le_log_iff (hpos B) (hpos A)]

/-- **The necessity of the axioms of dynamic logit** (Strzalecki, pp. 161-162; Fudenberg and
Strzalecki, 2015): for a positive discount factor dynamic logit satisfies Axioms 12.3 and 12.4. -/
theorem claim_12_5_logit_axioms {v : ℕ → Z → ℝ} {δ : ℝ} (hδ : 0 < δ) {ρ : ∀ n, SCF (Node Z n)}
    (h : DynamicLogitRep v δ ρ) : WeakPreferenceForFlexibility ρ ∧ Recursivity ρ := by
  have hp := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  exact ⟨claim_12_5_weak_flexibility integrable_gumbel fullSupport_gumbel.unbounded hδ h.2.2,
    claim_12_5_logit_recursivity hδ h⟩

/-- **For the discount factor zero Recursivity fails**, for every i.i.d. representation with
unbounded support, if there are two payoffs. -/
theorem axiom_12_4_delta_zero_false {ν : Measure ℝ} [IsProbabilityMeasure ν] [Nontrivial Z]
    (hu : UnboundedSupport ν) {v : ℕ → Z → ℝ} {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep ν v 0 ρ) :
    ¬ Recursivity ρ := by
  classical
  intro hr
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  let x' : Node Z 0 := x
  let y' : Node Z 0 := y
  have hxy' : x' ≠ y' := hxy
  let A : Menu (Node Z 0) := ⟨{x'}, Finset.singleton_nonempty _⟩
  let B : Menu (Node Z 0) := ⟨{x', y'}, Finset.insert_nonempty _ _⟩
  have hne : act x A ≠ act x B := by
    intro he
    have h1 : y' ∈ A.1 := by
      rw [(act_injective he).2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact hxy' (Finset.mem_singleton.1 h1).symm
  have h1 := (hr 0 x A B {act x A, act x B} {x', y'} (fun t => by
    rw [Finset.mem_insert, Finset.mem_singleton, or_comm]) (fun t => by
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton]
      tauto)).1 (by
        have h2 := half_lt_choice_pair (h 1) hne.symm
        have h3 := (ρ 1).pair_add hne
        rw [Finset.pair_comm] at h2
        by_contra h4
        have h5 := h2.1 (by linarith)
        rw [treeValue_act, treeValue_act, zero_mul, zero_mul] at h5
        exact lt_irrefl _ h5)
  simp only [A, B, Finset.sum_singleton, Finset.sum_pair hxy'] at h1
  have h6 := hu.diffProb_pos (treeValue v 0 (fun n => iidShocks ν (Node Z n)) 0 y' -
    treeValue v 0 (fun n => iidShocks ν (Node Z n)) 0 x')
  rw [← choice_pair (h 0) hxy'.symm, Finset.pair_comm] at h6
  linarith

/-! ### Identification with i.i.d. shocks -/

/-- **The parameters of an i.i.d. model are identified** (Strzalecki, p. 162; Fudenberg and
Strzalecki, 2015, for dynamic logit): if the distribution of the shocks is known and has a mean and
full support, and there are two payoffs, then the choices determine the discount factor, and the
payoffs of every period up to a constant. The payoffs need not be stationary. -/
theorem claim_12_5_identified {ν : Measure ℝ} [IsProbabilityMeasure ν] [Nontrivial Z]
    (hν : Integrable id ν) (hf : FullSupport ν) {v v' : ℕ → Z → ℝ} {δ δ' : ℝ}
    {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep ν v δ ρ) (h' : IIDRep ν v' δ' ρ) :
    δ = δ' ∧ ∀ n, ∃ c, ∀ z, v' n z = v n z + c := by
  classical
  let w := treeValue v δ fun n => iidShocks ν (Node Z n)
  let w' := treeValue v' δ' fun n => iidShocks ν (Node Z n)
  have key : ∀ n (x y : Node Z n), w n x - w n y = w' n x - w' n y := by
    intro n x y
    by_cases hxy : x = y
    · rw [hxy, sub_self, sub_self]
    · exact hf.diffProb_strictMono.injective
        ((choice_pair (h n) hxy).symm.trans (choice_pair (h' n) hxy))
  constructor
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
    let x' : Node Z 0 := x
    let y' : Node Z 0 := y
    have hxy' : x' ≠ y' := hxy
    let A : Menu (Node Z 0) := ⟨{y'}, Finset.singleton_nonempty _⟩
    let B : Menu (Node Z 0) := ⟨{x', y'}, Finset.insert_nonempty _ _⟩
    have h1 := key 1 (act x B) (act x A)
    have h2 := gain_pos hν hf.unbounded (w 0 x' - w 0 y')
    have e1 : w 1 (act x B) - w 1 (act x A) = δ * gain ν (w 0 x' - w 0 y') := by
      simp only [w, treeValue_act, A, B]
      rw [surplus_single hν, surplus_pair hν _ hxy']
      ring
    have e2 : w' 1 (act x B) - w' 1 (act x A) = δ' * gain ν (w' 0 x' - w' 0 y') := by
      simp only [w', treeValue_act, A, B]
      rw [surplus_single hν, surplus_pair hν _ hxy']
      ring
    rw [e1, e2, ← key 0 x' y'] at h1
    exact mul_right_cancel₀ h2.ne' h1
  · intro n
    obtain ⟨z₀⟩ : Nonempty Z := inferInstance
    refine ⟨v' n z₀ - v n z₀, fun z => ?_⟩
    cases n with
    | zero =>
      have h1 : v 0 z - v 0 z₀ = v' 0 z - v' 0 z₀ := key 0 z z₀
      linarith
    | succ n =>
      have hN : Nonempty (Node Z n) := by
        induction n with
        | zero => exact ⟨(z₀ : Z)⟩
        | succ n ih =>
          obtain ⟨t⟩ := ih
          exact ⟨act z₀ ⟨{t}, Finset.singleton_nonempty t⟩⟩
      obtain ⟨t⟩ := hN
      have h1 := key (n + 1) (act z ⟨{t}, Finset.singleton_nonempty t⟩)
        (act z₀ ⟨{t}, Finset.singleton_nonempty t⟩)
      simp only [w, w', treeValue_act] at h1
      linarith

/-- **The parameters of dynamic logit are identified** (Strzalecki, p. 162; Fudenberg and
Strzalecki, 2015), without a stationarity assumption. -/
theorem claim_12_5_logit_identified [Nontrivial Z] {v v' : ℕ → Z → ℝ} {δ δ' : ℝ}
    {ρ : ∀ n, SCF (Node Z n)} (h : DynamicLogitRep v δ ρ) (h' : DynamicLogitRep v' δ' ρ) :
    δ = δ' ∧ ∀ n, ∃ c, ∀ z, v' n z = v n z + c := by
  have hp := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  exact claim_12_5_identified integrable_gumbel fullSupport_gumbel h.2.2 h'.2.2

end Strzalecki.ConsiderationDynamic
