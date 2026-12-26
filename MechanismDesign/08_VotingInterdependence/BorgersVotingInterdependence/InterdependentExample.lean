/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.AppliedModels
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# The example with a two-dimensional signal

Section 9.2 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 156-157). There are
two agents and two alternatives. Agent 1 observes `θ = (θ₁, θ₂)` in `[0, 1]²`, agent 2 has no
information. The utility of agent `i` is `θ i - t i` from the alternative `a` and `1/2 - t i` from
`b`. A direct mechanism is a probability `q θ` of `a` and a payment `t θ` of agent 1.

* `claim_9_2_first_best`: the first best rules maximize the sum of the utilities.
* `claim_9_2_constant_payment`, `claim_9_2_two_reports`, `equation_9_1`, `claim_9_2_impossible`: the
  argument of the book that no first best rule can be made incentive-compatible.
* `claim_9_2_impossible_ae`: a rule that agrees with a first best rule almost surely is not
  incentive-compatible either.
* `claim_9_2_implementable`: a rule is part of an incentive-compatible mechanism if and only if it
  is increasing in `θ₁`, whatever `θ₂` is. `claim_9_2_dimension`: for all but countably many `θ₁`
  such a rule does not depend on `θ₂`, and the utility of agent 1 never does. The two-dimensional
  signal is reduced to its first component.

Only agent 1 has information. Therefore Bayesian, ex post and dominant strategy incentive
compatibility are the same condition here.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

/-- The set `[0, 1]²` of signals of agent 1 (Börgers, p. 156). -/
def interdependentSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The utility of agent 1 with the signal `θ` if he reports `θ'` (Börgers, p. 156): `q` is the
probability of the alternative `a` and `t` his payment. -/
noncomputable def interdependentExamplePayoff (q t : ℝ × ℝ → ℝ) (θ θ' : ℝ × ℝ) : ℝ :=
  q θ' * θ.1 + (1 - q θ') * (1 / 2) - t θ'

/-- A decision rule gives a probability for every signal (Börgers, p. 156). -/
def IsInterdependentExampleRule (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ interdependentSquare, q θ ∈ Set.Icc (0 : ℝ) 1

/-- Incentive compatibility (Börgers, p. 157): for every signal agent 1 finds it in his interest to
report it truthfully. -/
def IsInterdependentExampleIC (q t : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ interdependentSquare, ∀ θ' ∈ interdependentSquare,
    interdependentExamplePayoff q t θ θ' ≤ interdependentExamplePayoff q t θ θ

/-- A first best rule (Börgers, p. 157): `a` is chosen if `θ₁ + θ₂ > 1`, and `b` if
`θ₁ + θ₂ < 1`. -/
def IsInterdependentExampleFirstBest (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ interdependentSquare, (1 < θ.1 + θ.2 → q θ = 1) ∧ (θ.1 + θ.2 < 1 → q θ = 0)

/-- The sum of the utilities of the two agents (Börgers, p. 157), if `a` is chosen with probability
`p`. Payments are not counted. -/
noncomputable def interdependentExampleWelfare (p : ℝ) (θ : ℝ × ℝ) : ℝ :=
  p * (θ.1 + θ.2) + (1 - p) * (1 / 2 + 1 / 2)

/-- The first best rules are the rules which maximize the sum of the utilities for every signal
(Börgers, p. 157). -/
theorem claim_9_2_first_best {q : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleRule q) :
    IsInterdependentExampleFirstBest q ↔ ∀ θ ∈ interdependentSquare, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      interdependentExampleWelfare p θ ≤ interdependentExampleWelfare (q θ) θ := by
  unfold interdependentExampleWelfare
  constructor
  · intro h θ hθ p hp
    have h0 := hq θ hθ
    rcases lt_trichotomy 1 (θ.1 + θ.2) with h1 | h1 | h1
    · rw [(h θ hθ).1 h1]
      nlinarith [hp.2]
    · rw [← h1]
      linarith
    · rw [(h θ hθ).2 h1]
      nlinarith [hp.1]
  · intro h θ hθ
    have h0 := hq θ hθ
    constructor
    · intro h1
      have h2 := h θ hθ 1 ⟨zero_le_one, le_rfl⟩
      refine le_antisymm h0.2 ?_
      by_contra h3
      nlinarith [mul_pos (sub_pos.2 (not_le.1 h3)) (sub_pos.2 h1)]
    · intro h1
      have h2 := h θ hθ 0 ⟨le_rfl, zero_le_one⟩
      refine le_antisymm ?_ h0.1
      by_contra h3
      nlinarith [mul_pos (not_le.1 h3) (sub_pos.2 h1)]

/-- First step (Börgers, p. 157, and note 1, the taxation principle): in an incentive-compatible
mechanism the payment depends on the report only through the probability of `a`. -/
theorem claim_9_2_constant_payment {q t : ℝ × ℝ → ℝ} (h : IsInterdependentExampleIC q t)
    {θ θ' : ℝ × ℝ} (hθ : θ ∈ interdependentSquare) (hθ' : θ' ∈ interdependentSquare)
    (hq : q θ = q θ') : t θ = t θ' := by
  have h1 := h θ hθ θ' hθ'
  have h2 := h θ' hθ' θ hθ
  unfold interdependentExamplePayoff at h1 h2
  rw [hq] at h1 h2
  linarith

/-- Second step (Börgers, p. 157): for every `θ₁` in `(0, 1)` agent 1 can choose a report `θ₂` for
which a first best rule chooses `b`, and one for which it chooses `a`. -/
theorem claim_9_2_two_reports {q : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleFirstBest q) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ y ∈ Set.Icc (0 : ℝ) 1, q (x, y) = 0) ∧ ∃ y ∈ Set.Icc (0 : ℝ) 1, q (x, y) = 1 := by
  have hx' := Set.Ioo_subset_Icc_self hx
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨0, h0, (hq (x, 0) ⟨hx', h0⟩).2 ?_⟩, ⟨1, h1, (hq (x, 1) ⟨hx', h1⟩).1 ?_⟩⟩
  · change x + 0 < 1
    linarith [hx.2]
  · change 1 < x + 1
    linarith [hx.1]

/-- **Display (9.1)** (Börgers, p. 157): if a first best rule were incentive-compatible, there would
be payments `ta` and `tb` for the two alternatives such that agent 1 is indifferent between the
alternatives for every `θ₁` in `(0, 1)`. -/
theorem equation_9_1 {q t : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleFirstBest q)
    (h : IsInterdependentExampleIC q t) :
    ∃ ta tb : ℝ, (∀ θ ∈ interdependentSquare, q θ = 1 → t θ = ta) ∧
      (∀ θ ∈ interdependentSquare, q θ = 0 → t θ = tb) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, x - ta = 1 / 2 - tb ∧ ta - tb = x - 1 / 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have q1 : q (1, 1) = 1 := (hq (1, 1) ⟨h1, h1⟩).1 (by norm_num)
  have q0 : q (0, 0) = 0 := (hq (0, 0) ⟨h0, h0⟩).2 (by norm_num)
  have ha : ∀ θ ∈ interdependentSquare, q θ = 1 → t θ = t (1, 1) := fun θ hθ hθ1 =>
    claim_9_2_constant_payment h hθ ⟨h1, h1⟩ (hθ1.trans q1.symm)
  have hb : ∀ θ ∈ interdependentSquare, q θ = 0 → t θ = t (0, 0) := fun θ hθ hθ1 =>
    claim_9_2_constant_payment h hθ ⟨h0, h0⟩ (hθ1.trans q0.symm)
  refine ⟨t (1, 1), t (0, 0), ha, hb, fun x hx => ?_⟩
  obtain ⟨⟨y, hy, hqy⟩, ⟨z, hz, hqz⟩⟩ := claim_9_2_two_reports hq hx
  have hx' := Set.Ioo_subset_Icc_self hx
  have e1 := h (x, y) ⟨hx', hy⟩ (x, z) ⟨hx', hz⟩
  have e2 := h (x, z) ⟨hx', hz⟩ (x, y) ⟨hx', hy⟩
  unfold interdependentExamplePayoff at e1 e2
  rw [hqy, hqz, ha _ ⟨hx', hz⟩ hqz, hb _ ⟨hx', hy⟩ hqy] at e1 e2
  constructor <;> linarith

/-- **The first best cannot be implemented** (Börgers, p. 157): no payments make a first best rule
incentive-compatible in the example of Section 9.2. -/
theorem claim_9_2_impossible {q : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleFirstBest q)
    (t : ℝ × ℝ → ℝ) : ¬ IsInterdependentExampleIC q t := by
  intro h
  obtain ⟨ta, tb, -, -, h1⟩ := equation_9_1 hq h
  have e1 := (h1 (1 / 4) ⟨by norm_num, by norm_num⟩).2
  have e2 := (h1 (3 / 4) ⟨by norm_num, by norm_num⟩).2
  linarith

/-- In an incentive-compatible mechanism the probability of `a` is increasing in `θ₁`, whatever the
second components are. -/
theorem claim_9_2_monotone {q t : ℝ × ℝ → ℝ} (h : IsInterdependentExampleIC q t) :
    ∀ θ ∈ interdependentSquare, ∀ θ' ∈ interdependentSquare, θ.1 < θ'.1 → q θ ≤ q θ' := by
  intro θ hθ θ' hθ' hlt
  have h1 := h θ hθ θ' hθ'
  have h2 := h θ' hθ' θ hθ
  unfold interdependentExamplePayoff at h1 h2
  by_contra h3
  nlinarith [mul_pos (sub_pos.2 (not_le.1 h3)) (sub_pos.2 hlt)]

/-- The impossibility does not depend on what the rule does with probability zero: if the
distribution `P` of the signal gives positive probability to open sets that meet the interior of the
square, then a rule which agrees with a first best rule almost surely is not
incentive-compatible (Börgers, p. 157; the support of the distribution is the whole square). -/
theorem claim_9_2_impossible_ae {P : Measure (ℝ × ℝ)}
    (hP : ∀ U : Set (ℝ × ℝ), IsOpen U → (U ∩ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1).Nonempty → 0 < P U)
    {q q' t : ℝ × ℝ → ℝ} (hq' : IsInterdependentExampleFirstBest q') (hqq : q =ᵐ[P] q') :
    ¬ IsInterdependentExampleIC q t := by
  intro h
  have hN : P {θ | ¬ q θ = q' θ} = 0 := hqq
  have key : ∀ U : Set (ℝ × ℝ), IsOpen U → (U ∩ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1).Nonempty →
      ∃ θ ∈ U, q θ = q' θ := by
    intro U hU hne
    by_contra hcon
    have hsub : U ⊆ {θ | ¬ q θ = q' θ} := fun θ hθ he => hcon ⟨θ, hθ, he⟩
    exact absurd (measure_mono_null hsub hN) (hP U hU hne).ne'
  obtain ⟨θ, hθU, hθ⟩ := key (Set.Ioo (1 / 4) (1 / 2) ×ˢ Set.Ioo (3 / 4) 1)
    (isOpen_Ioo.prod isOpen_Ioo) ⟨(3 / 8, 7 / 8), by norm_num, by norm_num⟩
  obtain ⟨θ', hθU', hθ'⟩ := key (Set.Ioo (1 / 2) (3 / 4) ×ˢ Set.Ioo 0 (1 / 4))
    (isOpen_Ioo.prod isOpen_Ioo) ⟨(5 / 8, 1 / 8), by norm_num, by norm_num⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hθU
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hθU'
  have hS : θ ∈ interdependentSquare :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hS' : θ' ∈ interdependentSquare :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h1 := claim_9_2_monotone h θ hS θ' hS' (by linarith)
  rw [hθ, hθ', (hq' θ hS).1 (by linarith), (hq' θ' hS').2 (by linarith)] at h1
  linarith

/-- **What incentive compatibility allows in the example** (Börgers, pp. 156-157): a decision rule
is part of an incentive-compatible mechanism if and only if the probability of `a` is increasing in
`θ₁`, for all values of the second component. -/
theorem claim_9_2_implementable {q : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleRule q) :
    (∃ t, IsInterdependentExampleIC q t) ↔
      ∀ θ ∈ interdependentSquare, ∀ θ' ∈ interdependentSquare, θ.1 < θ'.1 → q θ ≤ q θ' := by
  refine ⟨fun ⟨t, h⟩ => claim_9_2_monotone h, fun hm => ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the one-dimensional rule for `θ₂ = 0`
  have hmono : Monotone fun x : Set.Icc (0 : ℝ) 1 => q (x.1, 0) := by
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact hm (x.1, 0) ⟨x.2, h0⟩ (y.1, 0) ⟨y.2, h0⟩ hlt
  obtain ⟨T, hT⟩ := (IncentiveCompatibility.claim_5_6_linear_implementable (Θ := Set.Icc (0 : ℝ) 1)
    (f := fun p : ℝ => p) (q := fun x => q (x.1, 0))).2 hmono
  let V : Set.Icc (0 : ℝ) 1 → ℝ := fun x => x.1 * q (x.1, 0) - T x
  have hV : ∀ x y : Set.Icc (0 : ℝ) 1, V y + q (y.1, 0) * (x.1 - y.1) ≤ V x := by
    intro x y
    have := hT x y
    simp only [IncentiveCompatibility.scaledUtility] at this
    simp only [V]
    linarith
  -- the probability for any `θ₂` is a subgradient of the indirect utility
  have key : ∀ (x y : Set.Icc (0 : ℝ) 1) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 →
      V y + q (y.1, z) * (x.1 - y.1) ≤ V x := by
    intro x y z hz
    have hyz := hq (y.1, z) ⟨y.2, hz⟩
    have hy0 := hq (y.1, 0) ⟨y.2, h0⟩
    by_contra hcon
    rw [not_le] at hcon
    let d := V y + q (y.1, z) * (x.1 - y.1) - V x
    have hd : 0 < d := sub_pos.2 hcon
    rcases lt_trichotomy y.1 x.1 with hlt | heq | hlt
    · let e := min (d / 2) ((x.1 - y.1) / 2)
      have he : 0 < e := lt_min (by linarith) (by linarith)
      have he1 : e ≤ d / 2 := min_le_left _ _
      have he2 : e ≤ (x.1 - y.1) / 2 := min_le_right _ _
      let w : Set.Icc (0 : ℝ) 1 := ⟨y.1 + e, by linarith [y.2.1], by linarith [x.2.2]⟩
      have hw : w.1 = y.1 + e := rfl
      have e1 := hV x w
      have e2 := hV w y
      have e3 := hm (y.1, z) ⟨y.2, hz⟩ (w.1, 0) ⟨w.2, h0⟩ (by linarith)
      rw [hw] at e1 e2
      rw [hw] at e3
      have e4 : q (y.1, z) * (x.1 - (y.1 + e)) ≤ q (y.1 + e, 0) * (x.1 - (y.1 + e)) :=
        mul_le_mul_of_nonneg_right e3 (by linarith)
      have e5 : d ≤ (q (y.1, z) - q (y.1, 0)) * e := by
        simp only [d]
        linarith
      nlinarith [hyz.2, hy0.1]
    · have := hV x y
      rw [heq, sub_self, mul_zero] at hcon this
      linarith
    · let e := min (d / 2) ((y.1 - x.1) / 2)
      have he : 0 < e := lt_min (by linarith) (by linarith)
      have he1 : e ≤ d / 2 := min_le_left _ _
      have he2 : e ≤ (y.1 - x.1) / 2 := min_le_right _ _
      let w : Set.Icc (0 : ℝ) 1 := ⟨y.1 - e, by linarith [x.2.1], by linarith [y.2.2]⟩
      have hw : w.1 = y.1 - e := rfl
      have e1 := hV x w
      have e2 := hV w y
      have e3 := hm (w.1, 0) ⟨w.2, h0⟩ (y.1, z) ⟨y.2, hz⟩ (by linarith)
      rw [hw] at e1 e2
      rw [hw] at e3
      have e4 : q (y.1 - e, 0) * (y.1 - e - x.1) ≤ q (y.1, z) * (y.1 - e - x.1) :=
        mul_le_mul_of_nonneg_right e3 (by linarith)
      have e5 : d ≤ (q (y.1, 0) - q (y.1, z)) * e := by
        simp only [d]
        linarith
      nlinarith [hy0.2, hyz.1]
  refine ⟨fun θ => q θ * (θ.1 - 1 / 2) + 1 / 2 - V (Set.projIcc 0 1 zero_le_one θ.1),
    fun θ hθ θ' hθ' => ?_⟩
  have e1 := key ⟨θ.1, hθ.1⟩ ⟨θ'.1, hθ'.1⟩ θ'.2 hθ'.2
  have p1 : Set.projIcc (0 : ℝ) 1 zero_le_one θ.1 = ⟨θ.1, hθ.1⟩ := Set.projIcc_of_mem _ hθ.1
  have p2 : Set.projIcc (0 : ℝ) 1 zero_le_one θ'.1 = ⟨θ'.1, hθ'.1⟩ := Set.projIcc_of_mem _ hθ'.1
  unfold interdependentExamplePayoff
  beta_reduce
  rw [p1, p2]
  simp only [Prod.mk.eta] at e1
  linarith

/-- **Reduction of the signal to one dimension** (Börgers, p. 157: no instrument elicits a component
of the signal which has no implications for the payoff of the agent). In an incentive-compatible
mechanism the utility of agent 1 does not depend on `θ₂`, and the decision does not depend on `θ₂`
except for countably many values of `θ₁`, for which agent 1 is indifferent. -/
theorem claim_9_2_dimension {q t : ℝ × ℝ → ℝ} (h : IsInterdependentExampleIC q t) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1,
      interdependentExamplePayoff q t (x, y) (x, y) =
        interdependentExamplePayoff q t (x, y') (x, y') ∧
      interdependentExamplePayoff q t (x, y) (x, y') =
        interdependentExamplePayoff q t (x, y) (x, y)) ∧
    ∃ C : Set ℝ, C.Countable ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1 \ C, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∀ y' ∈ Set.Icc (0 : ℝ) 1, q (x, y) = q (x, y') := by
  have hm := claim_9_2_monotone h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · intro x hx y hy y' hy'
    have h1 := h (x, y) ⟨hx, hy⟩ (x, y') ⟨hx, hy'⟩
    have h2 := h (x, y') ⟨hx, hy'⟩ (x, y) ⟨hx, hy⟩
    unfold interdependentExamplePayoff at h1 h2 ⊢
    constructor <;> linarith
  · have hf : MonotoneOn (fun x => q (x, 0)) (Set.Icc 0 1) := by
      intro x hx y hy hxy
      rcases hxy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact hm (x, 0) ⟨hx, h0⟩ (y, 0) ⟨hy, h0⟩ hlt
    refine ⟨{x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt (fun x => q (x, 0)) (Set.Ioo 0 1) x} ∪
      {0, 1}, (hf.mono Set.Ioo_subset_Icc_self).countable_not_continuousWithinAt.union
        (Set.toFinite _).countable, ?_⟩
    rintro x ⟨hx, hxC⟩
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun e => hxC (Or.inr (Or.inl e.symm))
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun e => hxC (Or.inr (Or.inr e))
    have hc : ContinuousAt (fun x => q (x, 0)) x := by
      by_contra hc
      exact hxC (Or.inl ⟨⟨hx0, hx1⟩, fun h' => hc (h'.continuousAt (Ioo_mem_nhds hx0 hx1))⟩)
    have key : ∀ y ∈ Set.Icc (0 : ℝ) 1, q (x, y) = q (x, 0) := by
      intro y hy
      apply le_antisymm
      · refine ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto
          (fun x => q (x, 0)) (nhdsWithin x (Set.Ioi x)) _) ?_
        filter_upwards [Ioo_mem_nhdsGT hx1] with z hz
        exact hm (x, y) ⟨hx, hy⟩ (z, 0) ⟨⟨hx0.le.trans hz.1.le, hz.2.le⟩, h0⟩ hz.1
      · refine le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto
          (fun x => q (x, 0)) (nhdsWithin x (Set.Iio x)) _) ?_
        filter_upwards [Ioo_mem_nhdsLT hx0] with z hz
        exact hm (z, 0) ⟨⟨hz.1.le, hz.2.le.trans hx1.le⟩, h0⟩ (x, y) ⟨hx, hy⟩ hz.2
    exact fun y hy y' hy' => (key y hy).trans (key y' hy').symm

end Borgers.VotingInterdependence
