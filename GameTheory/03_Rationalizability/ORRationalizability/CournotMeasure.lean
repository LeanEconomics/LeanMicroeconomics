/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.InfiniteExamples
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Exercise 56.4 with beliefs that are probability measures

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.1 (pp. 54-56): a belief of
player `i` is a probability measure on `A₋ᵢ`. The library's notion of belief is a probability
mass function (`Belief`, docs/corrections.md item 1), which is exact for finite games. This
module proves Exercise 56.4 (the Cournot duopoly `cournot56` on `[0, 1]`) also with the book's
beliefs: Borel probability measures on the opponent's action set `[0, 1]`.

* `measureBeliefValue2 N j ν y`: in a two-player game whose players share the measurable action
  set `α`, the expected payoff `∫ uⱼ(b, y) dν(b)` of player `j`'s action `y` against the
  probability measure `ν` on the opponent's actions.
* `IsMeasureRationalizingFamily2`, `IsMeasureRationalizable2`: Definition 55.1 with these
  beliefs; the support condition "`supp ν ⊆ Z₋ⱼ`" is `ν(Zₖᶜ) = 0` for the opponent `k` (no
  measurability of `Zₖ` is required, the measure of a set being its outer measure).
* In the Cournot duopoly the expected payoff is affine in the opponent's quantity, so it is
  `y(1 − y) − y∫b dν` (`cournot56_measureBeliefValue`) and the unique best response is
  `(1 − ∫b dν)/2` (`cournot56_measure_br`). The sup/inf argument of `exercise_56_4_subset` then
  applies verbatim: each player's only measure-rationalizable action is `1/3`
  (`exercise_56_4_measure`), so the two notions agree in this game
  (`exercise_56_4_measure_eq_rationalizableSet`).
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames MeasureTheory

/-! ### Beliefs as probability measures in two-player games -/

/-- In a two-player game whose players share the action set `α`, the profile of the other
players (the opponent) in which the opponent chooses `b`. -/
def oppProfile2 {α : Type*} (j : Fin 2) (b : α) : OthersProfile (fun _ : Fin 2 => α) j :=
  fun _ => b

/-- **Claim** (O&R, §4.1, p. 54), beliefs as probability measures: player `j`'s expected payoff
from the action `y` when his belief about the opponent's action is the measure `ν`,
`∫ uⱼ(b, y) dν(b)`. -/
noncomputable def measureBeliefValue2 {α : Type*} [MeasurableSpace α]
    (N : NormalForm (Fin 2) fun _ => α) (j : Fin 2) (ν : Measure α) (y : α) : ℝ :=
  ∫ b, N.payoff j (combine (oppProfile2 j b) y) ∂ν

/-- **Definition 55.1** (O&R, p. 55) with beliefs that are probability measures, in a
two-player game with common action set `α`: every `x ∈ Zⱼ` is a best response to a probability
measure `ν` on the opponent's actions with `ν(Zₖᶜ) = 0` for the opponent `k`. -/
def IsMeasureRationalizingFamily2 {α : Type*} [MeasurableSpace α]
    (N : NormalForm (Fin 2) fun _ => α) (Z : Fin 2 → Set α) : Prop :=
  ∀ j, ∀ x ∈ Z j, ∃ ν : Measure α, IsProbabilityMeasure ν ∧ (∀ k, k ≠ j → ν (Z k)ᶜ = 0) ∧
    ∀ y, measureBeliefValue2 N j ν y ≤ measureBeliefValue2 N j ν x

/-- **Definition 55.1** (O&R, p. 55) with beliefs that are probability measures: `x` is
rationalizable for player `j` if it lies in `Zⱼ` for a family satisfying
`IsMeasureRationalizingFamily2`. -/
def IsMeasureRationalizable2 {α : Type*} [MeasurableSpace α]
    (N : NormalForm (Fin 2) fun _ => α) (j : Fin 2) (x : α) : Prop :=
  ∃ Z, IsMeasureRationalizingFamily2 N Z ∧ x ∈ Z j

/-! ### Exercise 56.4 with measure-valued beliefs (p. 56) -/

/-- The opponent's quantity is integrable against every probability measure on `[0, 1]`. -/
theorem integrable_unitActions_coe (ν : Measure UnitActions) [IsProbabilityMeasure ν] :
    Integrable (fun b : UnitActions => (b : ℝ)) ν :=
  Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
    (ae_of_all _ fun b => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [b.2.1], b.2.2⟩)

/-- The mean of a probability measure on `[0, 1]` lies in `[0, 1]`. -/
theorem integral_unitActions_mem (ν : Measure UnitActions) [IsProbabilityMeasure ν] :
    ∫ b : UnitActions, (b : ℝ) ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun b => b.2.1, ?_⟩
  calc ∫ b : UnitActions, (b : ℝ) ∂ν ≤ ∫ _ : UnitActions, (1 : ℝ) ∂ν :=
        integral_mono_ae (integrable_unitActions_coe ν) (integrable_const 1)
          (ae_of_all _ fun b => b.2.2)
    _ = 1 := by simp

/-- **Exercise 56.4** (O&R, p. 56), measure-valued beliefs: the expected Cournot payoff of the
quantity `y` against a probability measure `ν` on the opponent's quantity is
`y(1 − y) − y∫b dν`; it depends on `ν` only through its mean. -/
theorem cournot56_measureBeliefValue (j : Fin 2) (ν : Measure UnitActions)
    [IsProbabilityMeasure ν] (y : UnitActions) :
    measureBeliefValue2 cournot56 j ν y = y * (1 - y) - y * ∫ b : UnitActions, (b : ℝ) ∂ν := by
  obtain ⟨k, hk⟩ := exists_ne_fin_two j
  unfold measureBeliefValue2
  simp_rw [cournot56_payoff_combine j _ y ⟨k, hk⟩]
  have h : (fun b : UnitActions => (y : ℝ) * (1 - y - (oppProfile2 j b ⟨k, hk⟩ : ℝ))) =
      fun b : UnitActions => (y : ℝ) * (1 - y) - y * (b : ℝ) := by
    funext b
    simp only [oppProfile2]
    ring
  rw [h, integral_sub (integrable_const _) ((integrable_unitActions_coe ν).const_mul _),
    integral_const, integral_const_mul]
  simp

/-- **Exercise 56.4** (O&R, p. 56), measure-valued beliefs: a best response of player `j` to
the probability measure `ν` is `(1 − ∫b dν)/2`. -/
theorem cournot56_measure_br {j : Fin 2} {ν : Measure UnitActions} [IsProbabilityMeasure ν]
    {x : UnitActions} (h : ∀ y, measureBeliefValue2 cournot56 j ν y ≤
      measureBeliefValue2 cournot56 j ν x) :
    (x : ℝ) = (1 - ∫ b : UnitActions, (b : ℝ) ∂ν) / 2 := by
  refine cournot56_argmax (integral_unitActions_mem ν) fun y hy => ?_
  have := h ⟨y, hy⟩
  rwa [cournot56_measureBeliefValue, cournot56_measureBeliefValue] at this

/-- **Exercise 56.4** (O&R, p. 56), measure-valued beliefs, the hard half: no quantity other than
`1/3` is rationalizable when beliefs are Borel probability measures on `[0, 1]`. As in
`exercise_56_4_subset`, with `M` and `m` the supremum and infimum of `Z₁ ∪ Z₂`, every `z ∈ Zⱼ` is
`(1 − E)/2` with `E` the mean of a probability measure concentrated on the opponent's set, so
`M ≤ (1 − m)/2` and `m ≥ (1 − M)/2`, which force `m = M = 1/3`. -/
theorem exercise_56_4_measure_subset (i : Fin 2) :
    {x | IsMeasureRationalizable2 cournot56 i x} ⊆ {cournot56Third} := by
  rintro x ⟨Z, hZ, hx⟩
  let S : Set ℝ := {v | ∃ j, ∃ z ∈ Z j, (z : ℝ) = v}
  have hxS : (x : ℝ) ∈ S := ⟨i, x, hx, rfl⟩
  have hSne : S.Nonempty := ⟨x, hxS⟩
  have hbdd : BddAbove S := ⟨1, by rintro v ⟨j, z, -, rfl⟩; exact z.2.2⟩
  have hbdd' : BddBelow S := ⟨0, by rintro v ⟨j, z, -, rfl⟩; exact z.2.1⟩
  have key : ∀ v ∈ S, (1 - sSup S) / 2 ≤ v ∧ v ≤ (1 - sInf S) / 2 := by
    rintro v ⟨j, z, hz, rfl⟩
    obtain ⟨ν, hν, hsupp, hbr⟩ := hZ j z hz
    obtain ⟨k, hk⟩ := exists_ne_fin_two j
    have hae : ∀ᵐ b ∂ν, b ∈ Z k := ae_iff.mpr (hsupp k hk)
    have hint := integrable_unitActions_coe ν
    have hE1 : ∫ b : UnitActions, (b : ℝ) ∂ν ≤ sSup S := by
      calc ∫ b : UnitActions, (b : ℝ) ∂ν ≤ ∫ _ : UnitActions, sSup S ∂ν :=
            integral_mono_ae hint (integrable_const _)
              (hae.mono fun b hb => le_csSup hbdd ⟨k, b, hb, rfl⟩)
        _ = sSup S := by simp
    have hE2 : sInf S ≤ ∫ b : UnitActions, (b : ℝ) ∂ν := by
      calc sInf S = ∫ _ : UnitActions, sInf S ∂ν := by simp
        _ ≤ ∫ b : UnitActions, (b : ℝ) ∂ν :=
            integral_mono_ae (integrable_const _) hint
              (hae.mono fun b hb => csInf_le hbdd' ⟨k, b, hb, rfl⟩)
    have hz' := cournot56_measure_br hbr
    constructor <;> linarith
  have hM : sSup S ≤ (1 - sInf S) / 2 := csSup_le hSne fun v hv => (key v hv).2
  have hm : (1 - sSup S) / 2 ≤ sInf S := le_csInf hSne fun v hv => (key v hv).1
  have h1 := csInf_le hbdd' hxS
  have h2 := le_csSup hbdd hxS
  refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
  change (x : ℝ) = 1 / 3
  linarith

/-- **Exercise 56.4** (O&R, p. 56), measure-valued beliefs, the easy half: `1/3` is
rationalizable with `Z₁ = Z₂ = {1/3}`, each rationalized by the point mass at `1/3`. -/
theorem cournot56Third_isMeasureRationalizable2 (i : Fin 2) :
    IsMeasureRationalizable2 cournot56 i cournot56Third := by
  refine ⟨fun _ => {cournot56Third}, fun j x hx => ?_, rfl⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨Measure.dirac cournot56Third, inferInstance, fun k _ => ?_, fun y => ?_⟩
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp)]
  · rw [cournot56_measureBeliefValue, cournot56_measureBeliefValue, integral_dirac]
    change (y : ℝ) * (1 - y) - y * (1 / 3) ≤ 1 / 3 * (1 - 1 / 3) - 1 / 3 * (1 / 3)
    nlinarith [sq_nonneg ((y : ℝ) - 1 / 3)]

/-- **Exercise 56.4** (O&R, p. 56), with the book's beliefs (Borel probability measures on the
opponent's action set `[0, 1]`): in the Cournot duopoly each player's only rationalizable action
is `1/3`, his unique Nash equilibrium action (`exercise_56_4_nash`). -/
theorem exercise_56_4_measure (i : Fin 2) :
    {x | IsMeasureRationalizable2 cournot56 i x} = {cournot56Third} :=
  Set.Subset.antisymm (exercise_56_4_measure_subset i)
    (Set.singleton_subset_iff.mpr (cournot56Third_isMeasureRationalizable2 i))

/-- **Exercise 56.4** (O&R, p. 56): in the Cournot duopoly, rationalizability with beliefs that
are probability measures and with the library's beliefs (probability mass functions,
`exercise_56_4`) give the same set of actions. -/
theorem exercise_56_4_measure_eq_rationalizableSet (i : Fin 2) :
    {x | IsMeasureRationalizable2 cournot56 i x} = rationalizableSet cournot56 i := by
  rw [exercise_56_4_measure, exercise_56_4]

end OR.Rationalizability
