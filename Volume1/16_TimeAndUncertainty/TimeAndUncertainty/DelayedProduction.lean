/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.DebtExamples

/-!
# Delayed production, storage, and fulfillment

Kreps I, pp. 389–391. An activity takes inputs at its initiating contingency and
delivers possibly state-dependent outputs at descendants a prescribed number of
dates later. Three-period wheat storage includes a storage input and spoilage.
Actual delivery along a realized path is kept distinct from the contracted plan;
no breach is a modeling assumption, not a purported theorem about enforcement.
-/

namespace Kreps.TimeAndUncertainty

variable {N K : Type*}

open Classical in
/-- Inputs now and contingency-dependent outputs after the stated delay. -/
noncomputable def delayedActivity (T : EventTree N) (n : N) (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (m : N) (k : K) : ℝ :=
  (if m = n then -input k else 0) +
    if StrictDescendant T n m ∧ T.date m = T.date n + delay then output m k else 0

/-- The initiating contingency uses exactly the designated inputs. -/
theorem delayedActivity_input (T : EventTree N) (n : N) (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (k : K) :
    delayedActivity T n delay input output n k = -input k := by
  simp [delayedActivity, StrictDescendant]

/-- A successor at the prescribed date receives exactly its own output vector. -/
theorem delayedActivity_output (T : EventTree N) {n m : N} (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (k : K)
    (hm : StrictDescendant T n m) (hd : T.date m = T.date n + delay) :
    delayedActivity T n delay input output m k = output m k := by
  simp [delayedActivity, hm, hd, Ne.symm hm.2]

/-- No inputs or outputs occur away from the initiating node and the prescribed successors. -/
theorem delayedActivity_elsewhere (T : EventTree N) {n m : N} (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (k : K) (hm : m ≠ n)
    (hd : ¬ (StrictDescendant T n m ∧ T.date m = T.date n + delay)) :
    delayedActivity T n delay input output m k = 0 := by
  simp [delayedActivity, hm, hd]

/-- Nonnegative inputs cannot produce a positive output before the prescribed delay has elapsed. -/
theorem delayedActivity_no_early_output (T : EventTree N) (n m : N) (delay : ℕ)
    (input : K → ℝ) (output : N → K → ℝ) (hi : ∀ k, 0 ≤ input k)
    (hd : T.date m < T.date n + delay) (k : K) :
    delayedActivity T n delay input output m k ≤ 0 := by
  have he : T.date m ≠ T.date n + delay := ne_of_lt hd
  simp only [delayedActivity, he, and_false, ite_false, add_zero]
  split_ifs
  · exact neg_nonpos.mpr (hi k)
  · exact le_rfl

/-- A scalable single production activity with free disposal in the stamped commodity space. -/
def activityTechnology (a : N → K → ℝ) : Set (N → K → ℝ) :=
  {z | ∃ α : ℝ, 0 ≤ α ∧ ∀ n k, z n k ≤ α * a n k}

/-- Shutdown belongs to the activity technology. -/
theorem activityTechnology_zero (a : N → K → ℝ) : 0 ∈ activityTechnology a := by
  exact ⟨0, le_rfl, by simp⟩

/-- Each nonnegative operating scale gives a feasible production plan. -/
theorem activityTechnology_scale (a : N → K → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    α • a ∈ activityTechnology a := by
  exact ⟨α, hα, fun _ _ => le_rfl⟩

/-- Discarding any amount of any stamped commodity preserves feasibility. -/
theorem activityTechnology_disposal {a z v : N → K → ℝ}
    (hz : z ∈ activityTechnology a) (hv : v ≤ z) : v ∈ activityTechnology a := by
  obtain ⟨α, hα, hz⟩ := hz
  exact ⟨α, hα, fun n k => (hv n k).trans (hz n k)⟩

/-- Adding independently operated activity plans preserves feasibility. -/
theorem activityTechnology_add {a z v : N → K → ℝ}
    (hz : z ∈ activityTechnology a) (hv : v ∈ activityTechnology a) :
    z + v ∈ activityTechnology a := by
  obtain ⟨α, hα, hz⟩ := hz
  obtain ⟨μ, hμ, hv⟩ := hv
  refine ⟨α + μ, add_nonneg hα hμ, fun n k => ?_⟩
  change z n k + v n k ≤ (α + μ) * a n k
  nlinarith [hz n k, hv n k]

open Classical in
/-- Three-period wheat storage with a designated storage-cost input and spoilage rate. -/
noncomputable def wheatStorage (T : EventTree N) (n : N) (w costGood : K)
    (cost spoilage : ℝ) : N → K → ℝ :=
  delayedActivity T n 3
    (fun k => (if k = w then 1 else 0) + (if k = costGood then cost else 0))
    (fun _ k => if k = w then 1 - spoilage else 0)

/-- Storing one unit uses one unit of current wheat. -/
theorem wheatStorage_input (T : EventTree N) (n : N) {w costGood : K}
    (hw : w ≠ costGood) (cost spoilage : ℝ) :
    wheatStorage T n w costGood cost spoilage n w = -1 := by
  simp [wheatStorage, delayedActivity_input, hw]

/-- The additional storage input is paid at the initiating contingency. -/
theorem wheatStorage_cost (T : EventTree N) (n : N) {w costGood : K}
    (hw : w ≠ costGood) (cost spoilage : ℝ) :
    wheatStorage T n w costGood cost spoilage n costGood = -cost := by
  simp [wheatStorage, delayedActivity_input, Ne.symm hw]

/-- At scale `x`, surviving wheat is exactly `(1 − spoilage) x`, three dates later. -/
theorem wheatStorage_survival (T : EventTree N) {n m : N} (w costGood : K)
    (cost spoilage x : ℝ) (hm : StrictDescendant T n m)
    (hd : T.date m = T.date n + 3) :
    (x • wheatStorage T n w costGood cost spoilage) m w = (1 - spoilage) * x := by
  simp only [Pi.smul_apply, smul_eq_mul, wheatStorage,
    delayedActivity_output T 3 _ _ w hm hd]
  simp [mul_comm]

/-- Physical spoilage leaves a nonnegative amount no greater than the original storage input. -/
theorem wheatStorage_loss_bounds (T : EventTree N) {n m : N} (w costGood : K)
    (cost spoilage x : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ spoilage) (ha' : spoilage ≤ 1)
    (hm : StrictDescendant T n m) (hd : T.date m = T.date n + 3) :
    0 ≤ (x • wheatStorage T n w costGood cost spoilage) m w ∧
      (x • wheatStorage T n w costGood cost spoilage) m w ≤ x := by
  rw [wheatStorage_survival T w costGood cost spoilage x hm hd]
  constructor <;> nlinarith

variable {Ω : Type*} {H : ℕ}

/-- The no-breach assumption: realized deliveries equal the original plan on every state path. -/
def FulfilledPlan (I : InformationStructure Ω H) (plan : Contingency I → K → ℝ)
    (actual : Ω → Fin (H + 1) → K → ℝ) : Prop :=
  ∀ ω t, actual ω t = statePath I plan ω t

/-- Fulfillment makes actual delivery depend only on the information available at that date. -/
theorem fulfilledPlan_common_information (I : InformationStructure Ω H)
    {plan : Contingency I → K → ℝ} {actual : Ω → Fin (H + 1) → K → ℝ}
    (hf : FulfilledPlan I plan actual) {ω ν : Ω} (t : Fin (H + 1))
    (he : (I.information t).r ω ν) : actual ω t = actual ν t := by
  rw [hf ω t, hf ν t]
  unfold statePath stateContingency
  congr 2
  exact Quotient.sound he

/-- Fulfillment on every possible path checks every contingency-stamped promise. -/
theorem fulfilledPlan_unique (I : InformationStructure Ω H)
    {p q : Contingency I → K → ℝ} {actual : Ω → Fin (H + 1) → K → ℝ}
    (hp : FulfilledPlan I p actual) (hq : FulfilledPlan I q actual) : p = q := by
  funext n
  obtain ⟨ω, hω⟩ := contingency_has_state I n
  have he := (hp ω n.1).symm.trans (hq ω n.1)
  change p (stateContingency I ω n.1) = q (stateContingency I ω n.1) at he
  rwa [hω] at he

end Kreps.TimeAndUncertainty
