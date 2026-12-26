/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import StrzaleckiRandomUtility.AdditiveUtility
import StrzaleckiRandomUtility.AxiomsBlockMarschak

/-!
# The deterministic utility is not identified

Strzalecki, *Stochastic Choice Theory*, Section 2.4 (pp. 26-28): the distribution over utilities is
never identified; in additive random utility every deterministic utility can be absorbed by the
shocks; and Proposition 2.16, that this remains true if the shocks must have mean zero.

**Proposition 2.16 is false as printed.** If `x` is chosen from `{x, y}` for sure, then the mean
utility of `x` is at least that of `y`, so with mean-zero shocks `v(x) ≥ v(y)`
(`proposition_2_16_printed_false`). It is true if every alternative is chosen from `X` with positive
probability (`proposition_2_16`); positive probabilities on all pairs are not enough
(`proposition_2_16_pairs_not_enough`).

Proof of the corrected statement: take the mixture of uniform distributions on unit cubes, one for
each strict preference, that represents `ρ`. For every `x` choose a preference `o_x` with positive
probability and `x` on top. Moving the cube of `o_x` in the direction of `x` does not change its
order, and moving all cubes along the diagonal does not change any order. These movements generate
all mean vectors.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

universe u

variable {X : Type u}

/-! ### Transformations without effect on choice -/

/-- An event that happens almost surely has probability one. -/
theorem measure_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ S) : P S = 1 := by
  rw [← measure_univ (μ := P)]
  exact measure_congr (h.mono fun ω hω => propext ⟨fun _ => trivial, fun _ => hω⟩)

/-- **Adding the same number to all utilities has no effect on choice**: if `U` represents `ρ`, then
so does `U(x) + η` for every random variable `η`. The set `X` is arbitrary. -/
theorem RURep.add_common {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P U ρ) {η : Ω → ℝ} (hη : Measurable η) : RURep P (fun ω x => U ω x + η ω) ρ := by
  refine ⟨h.isProb, measurable_pi_iff.2 fun x => (measurable_pi_iff.1 h.measurable x).add hη,
    fun A x hx => ?_⟩
  rw [h.prob_eq A x hx]
  congr 1
  ext ω
  exact forall₂_congr fun y _ => (add_le_add_iff_right (η ω)).symm

/-- **The distribution over utilities is never identified** (Strzalecki, p. 26), because utility is
unique only ordinally: for a nonempty finite set `X` every random utility stochastic choice function
is represented by two different distributions over utilities. -/
theorem claim_2_4_utility_not_identified [Finite X] [Nonempty X] {ρ : SCF X} (h : HasRU ρ) :
    ∃ μ₁ μ₂ : Measure (X → ℝ), IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ μ₁ ≠ μ₂ ∧
      (∀ A : Finset X, ∀ x ∈ A, ρ.P A x = μ₁.real (utilityEvent A x)) ∧
        ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = μ₂.real (utilityEvent A x) := by
  have := Fintype.ofFinite X
  obtain ⟨P, hP, -, hbd, -⟩ := proposition_1_12_moments h
  have := hP.ru.isProb
  have hr := hP.ru
  simp only [zero_add] at hr
  let c : ℝ := 2 * (Fintype.card X : ℝ) + 1
  let T : (X → ℝ) → X → ℝ := fun e x => e x + c
  have hT : Measurable T := by fun_prop
  have hr' : RURep P T ρ := hr.add_common measurable_const
  refine ⟨P, P.map T, inferInstance, inferInstance, fun he => ?_, hr.prob_eq, fun A x hx => ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    have hS : MeasurableSet {e : X → ℝ | e x ≤ Fintype.card X} :=
      measurableSet_le (measurable_pi_apply x) measurable_const
    have h1 : P {e : X → ℝ | e x ≤ Fintype.card X} = 1 :=
      measure_eq_one_of_ae (hbd.mono fun e he => (le_abs_self _).trans (he x))
    have h2 : P.map T {e : X → ℝ | e x ≤ Fintype.card X} = 0 := by
      rw [Measure.map_apply hT hS]
      refine measure_eq_zero_iff_ae_notMem.2 (hbd.mono fun e he hle => ?_)
      have h3 := neg_abs_le (e x)
      have h4 := he x
      have h5 : e x + c ≤ Fintype.card X := hle
      simp only [c] at h5
      linarith
    rw [← he, h1] at h2
    exact one_ne_zero h2
  · rw [map_measureReal_apply hT (measurableSet_utilityEvent A x)]
    exact hr'.prob_eq A x hx

/-- Smoothness is preserved if constants are added to the shocks. -/
theorem IsSmooth.const_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    (hε : Measurable ε) (h : IsSmooth P ε) (c : X → ℝ) : IsSmooth P fun ω x => c x + ε ω x := by
  intro A
  have h1 : Measurable fun ω (x : A) => ε ω x :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.1 hε x
  have h2 : P.map (fun ω (x : A) => c x + ε ω x) =
      (P.map fun ω (x : A) => ε ω x).map ((fun x : A => c x) + ·) := by
    rw [Measure.map_map (measurable_const_add _) h1]
    rfl
  rw [h2, ← map_add_left_eq_self (volume : Measure (A → ℝ)) fun x : A => c x]
  exact (h A).map (measurable_const_add _)

/-- **Every deterministic utility can be absorbed by the shocks** (Strzalecki, p. 28): if
`ρ ∼ ARU(v₁, ε₁)`, then `ρ ∼ ARU(v₂, ε₂)` with `ε₂(x) = v₁(x) - v₂(x) + ε₁(x)`. The set `X` is
arbitrary. -/
theorem claim_2_4_absorb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v₁ : X → ℝ}
    {ε₁ : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v₁ ε₁ ρ) (v₂ : X → ℝ) :
    ARURep P v₂ (fun ω x => v₁ x - v₂ x + ε₁ ω x) ρ := by
  refine ⟨?_, h.smooth.const_add h.measurable fun x => v₁ x - v₂ x⟩
  have h1 : (fun ω x => v₂ x + (v₁ x - v₂ x + ε₁ ω x)) = fun ω x => v₁ x + ε₁ ω x := by
    funext ω x
    ring
  rw [h1]
  exact h.ru

/-! ### Unit boxes -/

/-- The uniform distribution on the open unit box with lower corner `a`. -/
noncomputable def unitBox [Fintype X] (a : X → ℝ) : Measure (X → ℝ) :=
  volume.restrict (Set.univ.pi fun x => Set.Ioo (a x) (a x + 1))

/-- It is a product measure. -/
theorem unitBox_eq_pi [Fintype X] (a : X → ℝ) :
    unitBox a = Measure.pi fun x => volume.restrict (Set.Ioo (a x) (a x + 1)) := by
  rw [unitBox, volume_pi, Measure.restrict_pi_pi]

theorem isProbabilityMeasure_unitInterval (c : ℝ) :
    IsProbabilityMeasure (volume.restrict (Set.Ioo c (c + 1))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩

theorem isProbabilityMeasure_unitBox [Fintype X] (a : X → ℝ) :
    IsProbabilityMeasure (unitBox a) := by
  have := fun x => isProbabilityMeasure_unitInterval (a x)
  rw [unitBox_eq_pi]
  infer_instance

/-- Points of the box. -/
theorem ae_unitBox [Fintype X] (a : X → ℝ) :
    ∀ᵐ e ∂unitBox a, ∀ x, a x < e x ∧ e x < a x + 1 := by
  have h : MeasurableSet (Set.univ.pi fun x => Set.Ioo (a x) (a x + 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  filter_upwards [ae_restrict_mem h] with e he x
  exact he x (Set.mem_univ x)

/-- Coordinates are integrable on the box. -/
theorem integrable_unitBox [Fintype X] (a : X → ℝ) (x : X) :
    Integrable (fun e => e x) (unitBox a) := by
  have := isProbabilityMeasure_unitBox a
  refine Integrable.of_bound (C := |a x| + 1) (measurable_pi_apply x).aestronglyMeasurable ?_
  filter_upwards [ae_unitBox a] with e he
  rw [Real.norm_eq_abs, abs_le]
  have h1 := neg_abs_le (a x)
  have h2 := le_abs_self (a x)
  have h3 := he x
  constructor <;> linarith

/-- The mean of a coordinate on the box. -/
theorem integral_unitBox [Fintype X] (a : X → ℝ) (x : X) :
    ∫ e, e x ∂unitBox a = a x + 1 / 2 := by
  have := fun x => isProbabilityMeasure_unitInterval (a x)
  rw [unitBox_eq_pi, integral_comp_eval (μ := fun x => volume.restrict (Set.Ioo (a x) (a x + 1)))
    (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), integral_id]
  ring

/-! ### Proposition 2.16 -/

/-- The mixture of the uniform distributions on the boxes with corners `a o` and weights `ν o`. -/
noncomputable def boxMixture [Fintype X] [DecidableEq X]
    (ν : CE.StochasticChoice.StrictUtility X → ℝ)
    (a : CE.StochasticChoice.StrictUtility X → X → ℝ) : Measure (X → ℝ) :=
  ∑ o, ENNReal.ofReal (ν o) • unitBox (a o)

/-- **Additive random utility from a mixture of boxes.** If `ν` represents `ρ` and the box with
corner `a o` lies in the cone of utilities with the order `o`, then the mixture represents `ρ`, with
any `v` and the shocks `e - v`; the shocks are integrable and their means are explicit. -/
theorem boxMixture_represents [Fintype X] [DecidableEq X]
    {ν : CE.StochasticChoice.StrictUtility X → ℝ} {ρ : SCF X} (h : PreferenceRep ν ρ)
    {a : CE.StochasticChoice.StrictUtility X → X → ℝ}
    (ha : ∀ o x y, o y < o x → a o y + 1 ≤ a o x) (v : X → ℝ) :
    ARURep (boxMixture ν a) v (fun e x => e x - v x) ρ ∧ ∀ x,
      Integrable (fun e => e x - v x) (boxMixture ν a) ∧
        ∫ e, (e x - v x) ∂boxMixture ν a = ∑ o, ν o * (a o x + 1 / 2) - v x := by
  have hp := fun o => isProbabilityMeasure_unitBox (a o)
  have happ : ∀ S, boxMixture ν a S = ∑ o, ENNReal.ofReal (ν o) * unitBox (a o) S := fun S => by
    simp only [boxMixture, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
  have hprob : IsProbabilityMeasure (boxMixture ν a) := by
    refine ⟨?_⟩
    rw [happ]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => h.1.1 o, h.1.2, ENNReal.ofReal_one]
  have hord : ∀ o, ∀ᵐ e ∂unitBox (a o), ∀ x y, e y ≤ e x ↔ o y ≤ o x := by
    intro o
    filter_upwards [ae_unitBox (a o)] with e he x y
    have key : ∀ x y, o x < o y → e x < e y := fun x y hxy =>
      (he x).2.trans_le ((ha o y x hxy).trans (he y).1.le)
    constructor
    · exact fun hle => not_lt.1 fun hlt => absurd hle (not_le.2 (key x y hlt))
    · intro hle
      rcases hle.lt_or_eq with hlt | heq
      · exact (key y x hlt).le
      · rw [o.injective heq]
  have hac : boxMixture ν a ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun S _ hS => ?_
    rw [happ]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [unitBox, Measure.absolutelyContinuous_restrict hS, mul_zero]
  have hreal : ∀ (A : Finset X) (x : X), (boxMixture ν a).real (utilityEvent A x) =
      ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o := by
    intro A x
    have h1 : boxMixture ν a (utilityEvent A x) = ENNReal.ofReal
        (∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o) := by
      rw [happ, ENNReal.ofReal_sum_of_nonneg fun o _ => h.1.1 o, Finset.sum_filter]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases hq : ∀ y ∈ A, o y ≤ o x
      · have h2 : unitBox (a o) (utilityEvent A x) = 1 := by
          refine measure_eq_one_of_ae ?_
          filter_upwards [hord o] with e he y hy
          exact (he x y).2 (hq y hy)
        rw [h2, mul_one, ite_eq_left hq]
      · have h2 : unitBox (a o) (utilityEvent A x) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [hord o] with e he hmem
          exact hq fun y hy => (he x y).1 (hmem y hy)
        rw [h2, mul_zero, ite_eq_right hq]
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (Finset.sum_nonneg fun o _ => h.1.1 o)]
  have hid : RURep (boxMixture ν a) (fun e => e) ρ :=
    ⟨hprob, measurable_id, fun A x hx => (h.2 A trivial x hx).trans (hreal A x).symm⟩
  have hsm : IsSmooth (boxMixture ν a) fun e : X → ℝ => e := by
    rw [isSmooth_iff measurable_id', Measure.map_id']
    exact hac
  have hint : ∀ x, Integrable (fun e : X → ℝ => e x) (boxMixture ν a) := fun x =>
    integrable_finsetSum_measure.2 fun o _ =>
      (integrable_unitBox (a o) x).smul_measure ENNReal.ofReal_ne_top
  refine ⟨?_, fun x => ⟨(hint x).sub (integrable_const _), ?_⟩⟩
  · have h1 : ARURep (boxMixture ν a) (fun _ => 0) (fun e => e) ρ := by
      refine ⟨?_, hsm⟩
      simp only [zero_add]
      exact hid
    have h2 := claim_2_4_absorb h1 v
    have h3 : (fun (e : X → ℝ) x => 0 - v x + e x) = fun e x => e x - v x := by
      funext e x
      ring
    rwa [h3] at h2
  · rw [integral_sub (hint x) (integrable_const _), integral_const, probReal_univ, one_smul]
    congr 1
    rw [boxMixture, integral_finsetSum_measure fun o _ =>
      (integrable_unitBox (a o) x).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [integral_smul_measure, integral_unitBox, ENNReal.toReal_ofReal (h.1.1 o), smul_eq_mul]

/-- **Proposition 2.16, corrected** (Strzalecki, p. 28; Koning and Ridder). Let `X` be finite and
`ρ ∼ ARU(v₁, ε₁)`, and let every alternative be chosen from `X` with positive probability. Then for
every `v₂` there are shocks `ε₂` with mean zero and `ρ ∼ ARU(v₂, ε₂)`. (The shocks `ε₂` are defined
on their own probability space, `ℝ^X`.) -/
theorem proposition_2_16 [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v₁ : X → ℝ}
    {ε₁ : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v₁ ε₁ ρ) (hpos : ∀ x, 0 < ρ.P Finset.univ x)
    (v₂ : X → ℝ) : ∃ (P₂ : Measure (X → ℝ)) (ε₂ : (X → ℝ) → X → ℝ), ARURep P₂ v₂ ε₂ ρ ∧
      ∀ x, Integrable (fun e => ε₂ e x) P₂ ∧ ∫ e, ε₂ e x ∂P₂ = 0 := by
  classical
  obtain ⟨ν, hν⟩ := h.ru.hasPreferenceRep
  have h1 : ∀ x, ∃ o, 0 < ν o ∧ ∀ y, o y ≤ o x := by
    intro x
    by_contra hn
    push Not at hn
    have h2 := PreferenceRep.eq_sum_bestEvent hν (Finset.mem_univ x)
    rw [Finset.sum_eq_zero fun o ho => ?_] at h2
    · exact (hpos x).ne' h2
    · refine le_antisymm (not_lt.1 fun h3 => ?_) (hν.1.1 o)
      obtain ⟨y, hy⟩ := hn o h3
      exact absurd (mem_bestEvent.1 ho y (Finset.mem_univ y)) (not_le.2 hy)
  choose p hp0 hp using h1
  let m : X → ℝ := fun x => ∑ o, ν o * (((o x : ℕ) : ℝ) + 1 / 2)
  let s : ℝ := -∑ x, |v₂ x - m x|
  have hs : ∀ x, 0 ≤ v₂ x - m x - s := by
    intro x
    have h2 := Finset.single_le_sum (f := fun x => |v₂ x - m x|) (fun y _ => abs_nonneg _)
      (Finset.mem_univ x)
    have h3 := neg_abs_le (v₂ x - m x)
    simp only [s]
    linarith
  let t : X → ℝ := fun x => (v₂ x - m x - s) / ν (p x)
  let a : CE.StochasticChoice.StrictUtility X → X → ℝ := fun o x =>
    ((o x : ℕ) : ℝ) + (s + if o = p x then t x else 0)
  have ha : ∀ o x y, o y < o x → a o y + 1 ≤ a o x := by
    intro o x y hxy
    have h2 : o ≠ p y := fun he => absurd (hp y x) (not_le.2 (he ▸ hxy))
    have h3 : 0 ≤ if o = p x then t x else 0 := by
      split_ifs
      · exact div_nonneg (hs x) (hp0 x).le
      · exact le_rfl
    have h4 : ((o y : ℕ) : ℝ) + 1 ≤ (o x : ℕ) := by exact_mod_cast hxy
    simp only [a, ite_eq_right h2]
    linarith
  obtain ⟨h2, h3⟩ := boxMixture_represents hν ha v₂
  refine ⟨_, _, h2, fun x => ⟨(h3 x).1, ?_⟩⟩
  rw [(h3 x).2]
  have h4 : ∑ o, ν o * (a o x + 1 / 2) = m x + s + ν (p x) * t x := by
    have h5 : ∀ o, ν o * (a o x + 1 / 2) =
        ν o * (((o x : ℕ) : ℝ) + 1 / 2) + ν o * s + if o = p x then ν o * t x else 0 := by
      intro o
      simp only [a]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun o _ => h5 o, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hν.1.2, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), one_mul]
  have h6 : ν (p x) * t x = v₂ x - m x - s := mul_div_cancel₀ _ (hp0 x).ne'
  rw [h4, h6]
  ring

/-- **The hypothesis of Proposition 2.16 holds for every logit model.** -/
theorem proposition_2_16_instance [Fintype X] (v₁ : X → ℝ) : ∃ ρ : SCF X, HasARU ρ ∧
    (∀ x, 0 < ρ.P Finset.univ x) ∧ ∀ v₂ : X → ℝ, ∃ (P₂ : Measure (X → ℝ))
      (ε₂ : (X → ℝ) → X → ℝ), ARURep P₂ v₂ ε₂ ρ ∧
        ∀ x, Integrable (fun e => ε₂ e x) P₂ ∧ ∫ e, ε₂ e x ∂P₂ = 0 := by
  obtain ⟨ρ, ⟨Ω, m, P, v, ε, h, -⟩, hf⟩ := claim_1_7_logit_exists v₁
  have hpos : ∀ x, 0 < ρ.P Finset.univ x := fun x => by
    rw [hf _ x (Finset.mem_univ x)]
    exact div_pos (Real.exp_pos _)
      (Finset.sum_pos (fun y _ => Real.exp_pos _) ⟨x, Finset.mem_univ x⟩)
  exact ⟨ρ, ⟨Ω, m, P, v, ε, h⟩, hpos, proposition_2_16 h hpos⟩

/-- An event with probability one happens almost surely. -/
theorem ae_mem_of_real_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) (h : P.real S = 1) :
    ∀ᵐ ω ∂P, ω ∈ S := by
  have h1 : P.real Sᶜ = 0 := by rw [probReal_compl_eq_one_sub hS, h, sub_self]
  rw [measureReal_eq_zero_iff] at h1
  exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun ω hω => not_not.1 hω

/-- With integrable shocks of mean zero the mean utility is `v`. -/
theorem integral_add_shock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → ℝ} (he : Integrable e P) (h0 : ∫ ω, e ω ∂P = 0) (c : ℝ) :
    Integrable (fun ω => c + e ω) P ∧ ∫ ω, (c + e ω) ∂P = c := by
  refine ⟨(integrable_const c).add he, ?_⟩
  rw [integral_add (integrable_const c) he, h0]
  simp

/-- The strict preference `0 ≻ 1` on `{0, 1}`. -/
def firstBest : CE.StochasticChoice.StrictUtility (Fin 2) := (Equiv.swap 0 1 : Equiv.Perm (Fin 2))

/-- **Proposition 2.16 is false as printed** (Strzalecki, p. 28). On `X = {0, 1}` the stochastic
choice function that always chooses `0` has an additive random utility representation, but for
`v₂(0) = 0`, `v₂(1) = 1` there is no representation with shocks of mean zero. -/
theorem proposition_2_16_printed_false : ∃ ρ : SCF (Fin 2), HasARU ρ ∧
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin 2 → ℝ),
      ARURep P ![0, 1] ε ρ ∧ ∀ x, Integrable (fun ω => ε ω x) P ∧ ∫ ω, ε ω x ∂P = 0 := by
  have hd : CE.StochasticChoice.IsPreferenceDistribution
      (mixPreference (fun _ : Fin 1 => 1) fun _ => firstBest) :=
    isPreferenceDistribution_mixPreference (fun _ => zero_le_one) (by simp) _
  have hr := CE.StochasticChoice.inducedSystem_rationalizes _ hd
  refine ⟨CE.StochasticChoice.inducedSystem _ hd,
    (proposition_1_12 _).1 ((hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩), ?_⟩
  rintro ⟨Ω, m, P, ε, h, hε⟩
  have := h.ru.isProb
  have h1 : P.real (argmaxEvent (fun ω x => (![0, 1] : Fin 2 → ℝ) x + ε ω x) {0, 1} 0) = 1 := by
    rw [← h.ru.prob_eq {0, 1} 0 (by decide), hr.2 _ trivial 0 (by decide), sum_mixPreference,
      Finset.sum_filter, Fin.sum_univ_one, ite_eq_left (by decide)]
  have h2 := ae_mem_of_real_eq_one (measurableSet_argmaxEvent h.ru.measurable _ _) h1
  obtain ⟨i0, e0⟩ := integral_add_shock (hε 0).1 (hε 0).2 0
  obtain ⟨i1, e1⟩ := integral_add_shock (hε 1).1 (hε 1).2 1
  have h3 := integral_mono_ae i1 i0 (h2.mono fun ω hω => by simpa using hω 1 (by decide))
  rw [e0, e1] at h3
  norm_num at h3

/-- The four strict preferences `a ≻ c ≻ b ≻ d`, `b ≻ d ≻ a ≻ c`, `a ≻ d ≻ b ≻ c` and
`b ≻ c ≻ a ≻ d` on `{a, b, c, d} = {0, 1, 2, 3}`. -/
def pairsOrder : Fin 4 → CE.StochasticChoice.StrictUtility (Fin 4) :=
  ![⟨![3, 1, 2, 0], ![3, 1, 2, 0], fun x => by revert x; decide, fun x => by revert x; decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun x => by revert x; decide, fun x => by revert x; decide⟩,
    ⟨![3, 1, 0, 2], ![2, 1, 3, 0], fun x => by revert x; decide, fun x => by revert x; decide⟩,
    ⟨![1, 3, 2, 0], ![3, 0, 2, 1], fun x => by revert x; decide, fun x => by revert x; decide⟩]

/-- **Positive probabilities on all pairs are not enough for Proposition 2.16.** For the uniform
distribution on `pairsOrder` every alternative is chosen from every pair with probability at least
`1/4`. But in every random utility representation `U(a) + U(b) ≥ U(c) + U(d)` with probability one,
so `v₂ = (0, 0, 1, 1)` is impossible with shocks of mean zero. -/
theorem proposition_2_16_pairs_not_enough : ∃ ρ : SCF (Fin 4), HasARU ρ ∧
    (∀ x y : Fin 4, x ≠ y → 1 / 4 ≤ ρ.P {x, y} x) ∧
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin 4 → ℝ),
      ARURep P ![0, 0, 1, 1] ε ρ ∧ ∀ x, Integrable (fun ω => ε ω x) P ∧ ∫ ω, ε ω x ∂P = 0 := by
  have hd : CE.StochasticChoice.IsPreferenceDistribution
      (mixPreference (fun _ : Fin 4 => 1 / 4) pairsOrder) :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have hr := CE.StochasticChoice.inducedSystem_rationalizes _ hd
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = CE.StochasticChoice.inducedSystem _ hd := ⟨_, rfl⟩
  rw [← hρ] at hr
  have hP : ∀ (n : ℕ) (A : Finset (Fin 4)), ∀ x ∈ A,
      (Finset.univ.filter fun i : Fin 4 => ∀ y ∈ A, pairsOrder i y ≤ pairsOrder i x).card = n →
        ρ.P A x = n / 4 := by
    intro n A x hx hn
    rw [hr.2 A trivial x hx, sum_mixPreference, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    congr 2
    rw [← hn]
    congr!
  refine ⟨ρ, (proposition_1_12 _).1 ((hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩), fun x y hxy => ?_,
    ?_⟩
  · have h1 : ∀ x y : Fin 4, x ≠ y → 1 ≤ (Finset.univ.filter fun i : Fin 4 =>
        ∀ z ∈ ({x, y} : Finset (Fin 4)), pairsOrder i z ≤ pairsOrder i x).card := by decide
    rw [hP _ {x, y} x (by simp) rfl]
    have h2 := h1 x y hxy
    exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)
  · rintro ⟨Ω, m, P, ε, h, hε⟩
    have := h.ru.isProb
    let U : Ω → Fin 4 → ℝ := fun ω x => (![0, 0, 1, 1] : Fin 4 → ℝ) x + ε ω x
    have hU : Measurable U := h.ru.measurable
    have hprob : ∀ A : Finset (Fin 4), ∀ x ∈ A, ρ.P A x = P.real (argmaxEvent U A x) :=
      h.ru.prob_eq
    have hzero : ∀ x : Fin 4, ρ.P Finset.univ x = 0 →
        ∀ᵐ ω ∂P, ω ∉ argmaxEvent U Finset.univ x := by
      intro x hx
      rw [hprob _ x (Finset.mem_univ x), measureReal_eq_zero_iff] at hx
      exact measure_eq_zero_iff_ae_notMem.1 hx
    have hor : ∀ x : Fin 4, x ≠ 2 → x ≠ 3 → ρ.P {x, 2} x = 3 / 4 → ρ.P {x, 3} x = 3 / 4 →
        ρ.P {x, 2, 3} x = 2 / 4 → ∀ᵐ ω ∂P, U ω 2 ≤ U ω x ∨ U ω 3 ≤ U ω x := by
      intro x _ _ h1 h2 h3
      rw [hprob _ x (by simp)] at h1 h2 h3
      have h4 := measureReal_union_add_inter (μ := P) (s := argmaxEvent U {x, 2} x)
        (measurableSet_argmaxEvent hU {x, 3} x)
      have h5 : argmaxEvent U {x, 2} x ∩ argmaxEvent U {x, 3} x = argmaxEvent U {x, 2, 3} x := by
        ext ω
        simp [argmaxEvent]
      rw [h5, h1, h2, h3] at h4
      have h6 := ae_mem_of_real_eq_one (P := P) ((measurableSet_argmaxEvent hU {x, 2} x).union
        (measurableSet_argmaxEvent hU {x, 3} x)) (by linarith)
      filter_upwards [h6] with ω hω
      exact hω.imp (fun h => h 2 (by simp)) fun h => h 3 (by simp)
    have h1 := hzero 2 (by rw [hP 0 _ 2 (by decide) (by decide)]; norm_num)
    have h2 := hzero 3 (by rw [hP 0 _ 3 (by decide) (by decide)]; norm_num)
    have h3 := hor 0 (by decide) (by decide)
      (by rw [hP 3 _ 0 (by decide) (by decide)]; norm_num)
      (by rw [hP 3 _ 0 (by decide) (by decide)]; norm_num)
      (by rw [hP 2 _ 0 (by decide) (by decide)]; norm_num)
    have h4 := hor 1 (by decide) (by decide)
      (by rw [hP 3 _ 1 (by decide) (by decide)]; norm_num)
      (by rw [hP 3 _ 1 (by decide) (by decide)]; norm_num)
      (by rw [hP 2 _ 1 (by decide) (by decide)]; norm_num)
    have h5 : ∀ᵐ ω ∂P, U ω 2 + U ω 3 ≤ U ω 0 + U ω 1 := by
      filter_upwards [h1, h2, h3, h4] with ω k1 k2 k3 k4
      obtain ⟨z, hz⟩ := Finite.exists_max (U ω)
      have z0 := hz 0
      have z1 := hz 1
      have z2 := hz 2
      have z3 := hz 3
      have hz' : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
        have : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
        exact this z
      rcases hz' with rfl | rfl | rfl | rfl
      · rcases k4 with k4 | k4 <;> linarith
      · rcases k3 with k3 | k3 <;> linarith
      · exact absurd (fun y _ => hz y) k1
      · exact absurd (fun y _ => hz y) k2
    have key := fun x => integral_add_shock (hε x).1 (hε x).2 ((![0, 0, 1, 1] : Fin 4 → ℝ) x)
    have h6 := integral_mono_ae ((key 2).1.add (key 3).1) ((key 0).1.add (key 1).1) h5
    simp only [Pi.add_apply] at h6
    rw [integral_add (key 2).1 (key 3).1, integral_add (key 0).1 (key 1).1, (key 0).2, (key 1).2,
      (key 2).2, (key 3).2] at h6
    norm_num at h6

end Strzalecki.RandomUtility
