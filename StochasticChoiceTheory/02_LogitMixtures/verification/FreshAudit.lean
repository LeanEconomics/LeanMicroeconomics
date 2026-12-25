import CEStochasticChoice.Luce
import StrzaleckiRandomUtility.AdditiveUtility
import StrzaleckiRandomUtility.DeterministicChoice
import StrzaleckiRandomUtility.TieBreaking
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import StrzaleckiRandomUtility.SocialSurplus
import Mathlib.Data.Fintype.Lattice
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Indicator
import StrzaleckiRandomUtility.AxiomsBlockMarschak
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import StrzaleckiRandomUtility.SmallSets
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Logit and the Luce model

Strzalecki, *Stochastic Choice Theory*, Sections 3.1.1-3.1.4 (pp. 29-31): the logit formula
(Theorem 3.1), Luce representations (Definition 3.2), Luce's IIA and the choice axiom (Axioms 3.3
and 3.4), their equivalence (Theorem 3.5), uniqueness, and the noise parameter with its limits. The
set `X` is arbitrary.

* `HasLogit lam v ρ` is logit with noise parameter `lam` and representative utility `v`; the
  existential statement `HasLogitRep` of Definition 1.13 is the case `lam = 1`.
* The book says that the two axioms are equivalent also without positivity (footnote 2). This is
  true if the ratios in Luce's IIA are compared by cross multiplication, and false if the axiom is
  only required when all four probabilities are positive.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-! ### The softmax formula -/

/-- The **softmax** or logit formula `e^{v(x)} / ∑_{y ∈ A} e^{v(y)}` (Strzalecki, pp. 29, 31). -/
noncomputable def softmax (v : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  Real.exp (v x) / ∑ y ∈ A, Real.exp (v y)

theorem softmax_den_pos (v : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    0 < ∑ y ∈ A, Real.exp (v y) := Finset.sum_pos (fun _ _ => Real.exp_pos _) hA

theorem softmax_nonneg (v : X → ℝ) (A : Finset X) (x : X) : 0 ≤ softmax v A x :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem softmax_pos (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) : 0 < softmax v A x :=
  div_pos (Real.exp_pos _) (softmax_den_pos v ⟨x, hx⟩)

theorem sum_softmax (v : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    ∑ x ∈ A, softmax v A x = 1 := by
  simp only [softmax]
  rw [← Finset.sum_div, div_self (softmax_den_pos v hA).ne']

theorem softmax_le_one (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) : softmax v A x ≤ 1 := by
  rw [← sum_softmax v ⟨x, hx⟩]
  exact Finset.single_le_sum (fun y _ => softmax_nonneg v A y) hx

/-- The softmax formula in terms of utility differences. -/
theorem softmax_eq_inv (v : X → ℝ) (A : Finset X) (x : X) :
    softmax v A x = (∑ y ∈ A, Real.exp (v y - v x))⁻¹ := by
  have h : ∑ y ∈ A, Real.exp (v y - v x) = (∑ y ∈ A, Real.exp (v y)) / Real.exp (v x) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => Real.exp_sub _ _
  rw [h, inv_div, softmax]

/-! ### Logit -/

/-- The shocks `ε(x)`, `x ∈ X`, are **i.i.d. TIEV** (Definition 1.13): independent with distribution
function `exp(-exp(-t))`. -/
def IsIIDGumbel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : Ω → X → ℝ) : Prop :=
  iIndepFun (fun x ω => ε ω x) P ∧
    ∀ (x : X) (t : ℝ), P.real {ω | ε ω x ≤ t} = Real.exp (-Real.exp (-t))

/-- **Logit with noise parameter `lam`** (Strzalecki, p. 30): `ρ` is represented by the additive
random utility `v(x) + lam ε(x)` with i.i.d. TIEV shocks `ε(x)`. -/
def HasLogit (lam : ℝ) (v : X → ℝ) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
    ARURep P v (fun ω x => lam * ε ω x) ρ ∧ IsIIDGumbel P ε

/-- Logit in the sense of Definition 1.13 is logit with noise parameter one. -/
theorem hasLogitRep_iff (ρ : SCF X) : HasLogitRep ρ ↔ ∃ v, HasLogit 1 v ρ := by
  simp only [HasLogit, one_mul, HasLogitRep, IsIIDGumbel]
  exact ⟨fun ⟨Ω, m, P, v, ε, h⟩ => ⟨v, Ω, m, P, ε, h⟩, fun ⟨v, Ω, m, P, ε, h⟩ => ⟨Ω, m, P, v, ε, h⟩⟩

/-- The canonical space of i.i.d. TIEV shocks: the product measure on `ℝ^X`. -/
noncomputable abbrev gumbelNoise (X : Type*) : Measure (X → ℝ) :=
  Measure.infinitePi fun _ : X => CE.StochasticChoice.gumbelMeasure 1

theorem isProbabilityMeasure_gumbelNoise (X : Type*) : IsProbabilityMeasure (gumbelNoise X) := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  infer_instance

theorem isIIDGumbel_gumbelNoise (X : Type*) : IsIIDGumbel (gumbelNoise X) fun e => e := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (CE.StochasticChoice.gumbelMeasure 1)
  refine ⟨hind, fun x t => ?_⟩
  have h1 := map_measureReal_apply (μ := gumbelNoise X) (measurable_pi_apply x)
    (measurableSet_Iic (a := t))
  rw [hlaw x, CE.StochasticChoice.gumbel_real_Iic one_pos, neg_one_mul] at h1
  exact h1.symm

/-- The choice probabilities of i.i.d. TIEV shocks with any noise parameter. -/
theorem IsIIDGumbel.real_argmaxEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε) (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ}
    (hlam : 0 < lam) (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    P.real (argmaxEvent (fun ω x => v x + lam * ε ω x) A x) = softmax (fun y => v y / lam) A x := by
  have := h.1.isProbabilityMeasure
  rw [softmax, ← CE.StochasticChoice.gumbel_choice_probability one_pos h.1 hε
    (fun x => map_eq_gumbel (hε x) (h.2 x)) (fun y => v y / lam) hx]
  congr 1
  ext ω
  refine forall₂_congr fun y _ => ?_
  have h1 : ∀ z, v z + lam * ε ω z = lam * (v z / lam + ε ω z) := fun z => by field_simp
  dsimp only
  rw [h1, h1, mul_le_mul_iff_right₀ hlam]

/-- I.i.d. TIEV shocks multiplied by the noise parameter are smooth. -/
theorem IsIIDGumbel.isSmooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε) (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ}
    (hlam : lam ≠ 0) : IsSmooth P fun ω x => lam * ε ω x := by
  have := h.1.isProbabilityMeasure
  refine isSmooth_of_independent (h.1.comp (fun _ t => lam * t) fun _ => by fun_prop)
    (fun x => (hε x).const_mul lam) fun x => ?_
  have h1 : P.map (fun ω => lam * ε ω x) =
      (CE.StochasticChoice.gumbelMeasure 1).map fun t => lam * t := by
    rw [← map_eq_gumbel (hε x) (h.2 x), Measure.map_map (by fun_prop) (hε x)]
    rfl
  rw [h1]
  have hq : Measure.QuasiMeasurePreserving (fun t : ℝ => lam * t) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_left hlam]
    exact Measure.smul_absolutelyContinuous
  exact (gumbel_absolutelyContinuous.map (by fun_prop)).trans hq.absolutelyContinuous

/-- **Equation (3.1)** (Strzalecki, p. 30): `ρ` is logit with noise parameter `lam > 0` and utility
`v` iff `ρ(x, A) = e^{v(x)/lam} / ∑_{y ∈ A} e^{v(y)/lam}`. -/
theorem equation_3_1 {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) (ρ : SCF X) :
    HasLogit lam v ρ ↔ ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = softmax (fun y => v y / lam) A x := by
  have key : ∀ τ : SCF X, HasLogit lam v τ →
      ∀ A : Finset X, ∀ x ∈ A, τ.P A x = softmax (fun y => v y / lam) A x := by
    rintro τ ⟨Ω, m, P, ε, h, hG⟩ A x hx
    have hε : ∀ x, Measurable fun ω => ε ω x := fun x => by
      have h1 := (measurable_pi_iff.1 h.measurable x).const_mul lam⁻¹
      simpa [hlam.ne'] using h1
    rw [h.ru.prob_eq A x hx, hG.real_argmaxEvent hε hlam v hx]
  refine ⟨key ρ, fun h => ?_⟩
  have hG := isIIDGumbel_gumbelNoise X
  have := isProbabilityMeasure_gumbelNoise X
  obtain ⟨τ, hτ⟩ := exists_aruRep (gumbelNoise X) (ε := fun e x => lam * e x)
    (by fun_prop)
    (hG.isSmooth (fun x => measurable_pi_apply x) hlam.ne') v
  have h1 : HasLogit lam v τ := ⟨X → ℝ, inferInstance, gumbelNoise X, _, hτ, hG⟩
  have h2 : ρ = τ := SCF.ext_of_mem fun A x hx => (h A x hx).trans (key τ h1 A x hx).symm
  exact h2 ▸ h1

/-- **Theorem 3.1** (Holman and Marley; Strzalecki, p. 29): if `ρ` is logit, then
`ρ(x, A) = e^{v(x)} / ∑_{y ∈ A} e^{v(y)}`. -/
theorem theorem_3_1 {v : X → ℝ} {ρ : SCF X} (h : HasLogit 1 v ρ) {A : Finset X} {x : X}
    (hx : x ∈ A) : ρ.P A x = Real.exp (v x) / ∑ y ∈ A, Real.exp (v y) := by
  have h1 := (equation_3_1 one_pos v ρ).1 h A x hx
  simpa only [div_one, softmax] using h1

/-- Logit models exist for every utility `v` and every noise parameter. -/
theorem claim_3_1_logit_exists {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) :
    ∃ ρ : SCF X, HasLogit lam v ρ :=
  ⟨SCF.mk' (softmax fun y => v y / lam) (fun A x _ => softmax_nonneg _ A x)
    fun _ hA => sum_softmax _ hA, (equation_3_1 hlam v _).2 fun _ _ hx => SCF.mk'_apply hx⟩

/-! ### Luce representations and axioms -/

/-- **Definition 3.2** (Strzalecki, p. 29): the function `w : X → ℝ₊₊` is a **Luce representation**
of `ρ`, `ρ(x, A) = w(x) / ∑_{z ∈ A} w(z)`. -/
def IsLuceRep (w : X → ℝ) (ρ : SCF X) : Prop :=
  (∀ x, 0 < w x) ∧ ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = w x / ∑ z ∈ A, w z

/-- A Luce representation is an index in the sense of Chambers and Echenique. -/
theorem isLuceRep_iff (w : X → ℝ) (ρ : SCF X) :
    IsLuceRep w ρ ↔ CE.StochasticChoice.LuceIndex ρ w :=
  ⟨fun h => ⟨fun x => (h.1 x).le, h.2⟩, fun h => ⟨CE.StochasticChoice.luce_index_pos h, h.2⟩⟩

/-- **Axiom 3.3, Luce's IIA** (Strzalecki, p. 30): for `x, y ∈ A ∩ B`, whenever the probabilities
are positive, `ρ(x, A) / ρ(y, A) = ρ(x, B) / ρ(y, B)`. -/
def LuceIIA (ρ : SCF X) : Prop := ∀ (A B : Finset X) (x y : X), x ∈ A → x ∈ B → y ∈ A → y ∈ B →
  0 < ρ.P A x → 0 < ρ.P A y → 0 < ρ.P B x → 0 < ρ.P B y → ρ.P A x / ρ.P A y = ρ.P B x / ρ.P B y

/-- Luce's IIA with cross multiplication, required for all probabilities: the ratios
`ρ(x, A) : ρ(y, A)` and `ρ(x, B) : ρ(y, B)` agree in `[0, ∞]` unless one of them is `0 : 0`. -/
def LuceIIACross (ρ : SCF X) : Prop := ∀ (A B : Finset X) (x y : X), x ∈ A → x ∈ B → y ∈ A →
  y ∈ B → ρ.P A x * ρ.P B y = ρ.P B x * ρ.P A y

/-- The probability `ρ(A, B) = ∑_{x ∈ A} ρ(x, B)` that something from `A` is chosen from the menu
`B` (Strzalecki, p. 30). -/
def chosenFrom (ρ : SCF X) (A B : Finset X) : ℝ := ∑ x ∈ A, ρ.P B x

/-- **Axiom 3.4, Luce's choice axiom** (Strzalecki, p. 30): `ρ(x, B) = ρ(x, A) ρ(A, B)` for all
`x ∈ A ⊆ B`. -/
def ChoiceAxiom (ρ : SCF X) : Prop :=
  ∀ A B : Finset X, A ⊆ B → ∀ x ∈ A, ρ.P B x = ρ.P A x * chosenFrom ρ A B

/-- **The two axioms are equivalent with or without positivity** (Strzalecki, p. 30, footnote 2),
if Luce's IIA is read with cross multiplication. -/
theorem claim_3_1_axioms_equivalent (ρ : SCF X) : LuceIIACross ρ ↔ ChoiceAxiom ρ := by
  classical
  constructor
  · intro h A B hAB x hx
    have h1 : ∑ y ∈ A, ρ.P A x * ρ.P B y = ∑ y ∈ A, ρ.P B x * ρ.P A y :=
      Finset.sum_congr rfl fun y hy => h A B x y hx (hAB hx) hy (hAB hy)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ρ.sum_eq_one A ⟨x, hx⟩, mul_one] at h1
    exact h1.symm
  · intro h A B x y hxA hxB hyA hyB
    have hx : x ∈ A ∩ B := Finset.mem_inter.2 ⟨hxA, hxB⟩
    have hy : y ∈ A ∩ B := Finset.mem_inter.2 ⟨hyA, hyB⟩
    rw [h _ A Finset.inter_subset_left x hx, h _ A Finset.inter_subset_left y hy,
      h _ B Finset.inter_subset_right x hx, h _ B Finset.inter_subset_right y hy]
    ring

/-- Under positivity the two readings of Luce's IIA agree. -/
theorem luceIIA_iff_cross {ρ : SCF X} (hpos : Positivity ρ) : LuceIIA ρ ↔ LuceIIACross ρ := by
  constructor
  · intro h A B x y hxA hxB hyA hyB
    have h1 := h A B x y hxA hxB hyA hyB (hpos _ _ hxA) (hpos _ _ hyA) (hpos _ _ hxB) (hpos _ _ hyB)
    rwa [div_eq_div_iff (hpos _ _ hyA).ne' (hpos _ _ hyB).ne'] at h1
  · intro h A B x y hxA hxB hyA hyB _ h2 _ h4
    rw [div_eq_div_iff h2.ne' h4.ne']
    exact h A B x y hxA hxB hyA hyB

open Classical in
/-- The stochastic choice function of a deterministic choice function `χ`: `χ(A)` is chosen from `A`
with probability one. -/
noncomputable def deterministicSCF (χ : ChoiceFunction X) : SCF X :=
  SCF.mk' (fun A x => if h : A.Nonempty then if x = χ.choice ⟨A, h⟩ then 1 else 0 else 0)
    (fun A x _ => by split_ifs <;> norm_num) fun A hA => by
      simp only [dite_eq_left hA]
      rw [Finset.sum_ite_eq', ite_eq_left (χ.mem ⟨A, hA⟩)]

open Classical in
theorem deterministicSCF_apply (χ : ChoiceFunction X) (A : Menu X) {x : X} (hx : x ∈ A.1) :
    (deterministicSCF χ).P A.1 x = if x = χ.choice A then 1 else 0 := by
  rw [deterministicSCF, SCF.mk'_apply hx, dite_eq_left A.2]

/-- **With Luce's IIA read literally, only for positive probabilities, the axioms are not equivalent
without positivity** (against footnote 2 on p. 30): every deterministic choice function satisfies
this form of Luce's IIA, but only those that satisfy Sen's α satisfy the choice axiom. -/
theorem claim_3_1_footnote_2_printed_false :
    ∃ ρ : SCF (Fin 3), LuceIIA ρ ∧ ¬ ChoiceAxiom ρ := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ : ChoiceFunction (Fin 3), ¬ SenAlpha χ := by
    obtain ⟨χ, hχ⟩ := claim_1_2_irrational
    exact ⟨χ, fun h => hχ ((proposition_1_2 χ).1.1 h)⟩
  refine ⟨deterministicSCF χ, fun A B x y hxA hxB hyA hyB h1 h2 h3 h4 => ?_, fun h => hχ ?_⟩
  · have hx := deterministicSCF_apply χ ⟨A, x, hxA⟩ hxA
    have hy := deterministicSCF_apply χ ⟨A, x, hxA⟩ hyA
    have hxe : x = χ.choice ⟨A, x, hxA⟩ := by
      by_contra hne
      rw [ite_eq_right hne] at hx
      exact h1.ne' hx
    have hye : y = χ.choice ⟨A, x, hxA⟩ := by
      by_contra hne
      rw [ite_eq_right hne] at hy
      exact h2.ne' hy
    have hxy : x = y := hxe.trans hye.symm
    subst hxy
    rw [div_self h1.ne', div_self h3.ne']
  · intro A B hAB x hx hxB
    have h1 := h A.1 B.1 hAB x hx
    rw [deterministicSCF_apply χ B (hAB hx), ite_eq_left hxB, deterministicSCF_apply χ A hx] at h1
    by_contra hne
    rw [ite_eq_right hne, zero_mul] at h1
    exact one_ne_zero h1

/-- **Theorem 3.5, (iii) and (iv) with the functions** (Strzalecki, p. 30): `w` is a Luce
representation iff `w > 0` and `ρ` is logit with utility `v(x) = log w(x)`. -/
theorem theorem_3_5_log (w : X → ℝ) (ρ : SCF X) :
    IsLuceRep w ρ ↔ (∀ x, 0 < w x) ∧ HasLogit 1 (fun x => Real.log (w x)) ρ := by
  refine and_congr_right fun hw => ?_
  rw [equation_3_1 one_pos]
  refine forall₂_congr fun A x => imp_congr_right fun _ => ?_
  simp only [softmax, div_one, Real.exp_log (hw _)]

/-- `ρ` is logit with utility `v` iff `e^v` is a Luce representation. -/
theorem hasLogit_iff_isLuceRep (v : X → ℝ) (ρ : SCF X) :
    HasLogit 1 v ρ ↔ IsLuceRep (fun x => Real.exp (v x)) ρ := by
  rw [theorem_3_5_log]
  simp only [Real.log_exp, Real.exp_pos, implies_true, true_and]

/-- **Theorem 3.5** (Strzalecki, p. 30). For any set `X` the following are equivalent: (i) Luce's
IIA and positivity, (ii) Luce's choice axiom and positivity, (iii) `ρ` has a Luce representation,
(iv) `ρ` has a logit representation. -/
theorem theorem_3_5 (ρ : SCF X) : List.TFAE [LuceIIA ρ ∧ Positivity ρ, ChoiceAxiom ρ ∧ Positivity ρ,
    ∃ w, IsLuceRep w ρ, HasLogitRep ρ] := by
  classical
  tfae_have 1 ↔ 2 := by
    rw [← claim_3_1_axioms_equivalent]
    exact and_congr_left luceIIA_iff_cross
  tfae_have 1 → 3 := by
    rintro ⟨h, hpos⟩
    have h1 := (luceIIA_iff_cross hpos).1 h
    obtain ⟨w, hw⟩ := (CE.StochasticChoice.claim_7_2_luce_iff_liia ρ).2
      ⟨fun A x hx y hy => h1 A {x, y} x y hx (by simp) hy (by simp), hpos⟩
    exact ⟨w, (isLuceRep_iff w ρ).2 hw⟩
  tfae_have 3 → 2 := by
    rintro ⟨w, hw, h⟩
    have hs : ∀ A : Finset X, A.Nonempty → 0 < ∑ z ∈ A, w z := fun A hA =>
      Finset.sum_pos (fun z _ => hw z) hA
    refine ⟨fun A B hAB x hx => ?_, fun A x hx => ?_⟩
    · have h1 : chosenFrom ρ A B = (∑ z ∈ A, w z) / ∑ z ∈ B, w z := by
        rw [chosenFrom, Finset.sum_div]
        exact Finset.sum_congr rfl fun z hz => h B z (hAB hz)
      have := hs A ⟨x, hx⟩
      rw [h1, h B x (hAB hx), h A x hx]
      field_simp
    · rw [h A x hx]
      exact div_pos (hw x) (hs A ⟨x, hx⟩)
  tfae_have 3 ↔ 4 := by
    rw [hasLogitRep_iff]
    exact ⟨fun ⟨w, hw⟩ => ⟨_, ((theorem_3_5_log w ρ).1 hw).2⟩,
      fun ⟨v, hv⟩ => ⟨_, (hasLogit_iff_isLuceRep v ρ).1 hv⟩⟩
  tfae_finish

/-- **The probability distribution on `A` is the conditional of the distribution on the grand set**
(Strzalecki, p. 30), for a finite set `X`: a Luce model satisfies `ρ(x, A) = ρ(x, X) / ρ(A, X)`. -/
theorem claim_3_1_conditional [Fintype X] {w : X → ℝ} {ρ : SCF X} (h : IsLuceRep w ρ)
    {A : Finset X} {x : X} (hx : x ∈ A) :
    ρ.P A x = ρ.P Finset.univ x / chosenFrom ρ A Finset.univ := by
  have h' : (∃ w, IsLuceRep w ρ) ↔ ChoiceAxiom ρ ∧ Positivity ρ := (theorem_3_5 ρ).out 3 2
  have h0 := h'.1 ⟨w, h⟩
  obtain ⟨h1, h2⟩ := h0
  have h3 : 0 < chosenFrom ρ A Finset.univ :=
    Finset.sum_pos (fun y _ => h2 _ y (Finset.mem_univ y)) ⟨x, hx⟩
  rw [eq_div_iff h3.ne', ← h1 A _ (Finset.subset_univ A) x hx]

/-! ### Uniqueness -/

/-- **The function `w` is unique up to multiplication by a positive number** (Strzalecki, p. 29). -/
theorem claim_3_1_luce_unique {w w' : X → ℝ} {ρ : SCF X} (h : IsLuceRep w ρ) :
    IsLuceRep w' ρ ↔ ∃ c > 0, ∀ x, w' x = c * w x := by
  constructor
  · intro h'
    rcases isEmpty_or_nonempty X with he | ⟨⟨z⟩⟩
    · exact ⟨1, one_pos, fun x => he.elim x⟩
    · refine ⟨w' z / w z, div_pos (h'.1 z) (h.1 z), fun x => ?_⟩
      have h1 := CE.StochasticChoice.claim_7_2_index_unique ((isLuceRep_iff w ρ).1 h)
        ((isLuceRep_iff w' ρ).1 h') x z
      have h2 := h.1 z
      have h3 := h'.1 z
      rw [div_eq_div_iff h2.ne' h3.ne'] at h1
      field_simp
      linarith
  · rintro ⟨c, hc, h1⟩
    refine ⟨fun x => (h1 x).symm ▸ mul_pos hc (h.1 x), fun A x hx => ?_⟩
    simp only [h1]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
    exact h.2 A x hx

/-- **The function `v` in logit is unique up to adding a constant** (Strzalecki, p. 29). -/
theorem claim_3_1_logit_unique {v v' : X → ℝ} {ρ : SCF X} (h : HasLogit 1 v ρ) :
    HasLogit 1 v' ρ ↔ ∃ c, ∀ x, v' x = v x + c := by
  rw [hasLogit_iff_isLuceRep, claim_3_1_luce_unique ((hasLogit_iff_isLuceRep v ρ).1 h)]
  constructor
  · rintro ⟨c, hc, h1⟩
    refine ⟨Real.log c, fun x => ?_⟩
    rw [← Real.log_exp (v' x), h1, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
  · rintro ⟨c, h1⟩
    exact ⟨Real.exp c, Real.exp_pos c, fun x => by rw [h1, Real.exp_add, mul_comm]⟩

/-! ### The noise parameter -/

/-- The softmax probabilities converge to uniform choice from the maximizers as the noise parameter
goes to zero. -/
theorem tendsto_softmax_zero (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    Tendsto (fun lam : ℝ => softmax (fun y => v y / lam) A x) (𝓝[>] 0)
      (𝓝 (uniformChoice v A x)) := by
  classical
  have hneg : ∀ c : ℝ, c < 0 → Tendsto (fun lam : ℝ => Real.exp (c / lam)) (𝓝[>] 0) (𝓝 0) := by
    intro c hc
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hc).congr fun lam =>
      (div_eq_mul_inv c lam).symm
  rw [uniformChoice]
  split_ifs with h
  · have hmax := (mem_maximizers.1 h).2
    simp only [softmax_eq_inv, ← sub_div]
    have h1 : ((maximizers v A).card : ℝ) = ∑ y ∈ A, if y ∈ maximizers v A then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext y
      rw [Finset.mem_filter]
      exact ⟨fun hy => ⟨(mem_maximizers.1 hy).1, hy⟩, fun hy => hy.2⟩
    have h2 : ((maximizers v A).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, h⟩).ne'
    refine Tendsto.inv₀ ?_ h2
    rw [h1]
    refine tendsto_finsetSum _ fun y hy => ?_
    split_ifs with hm
    · have h3 : v y = v x := le_antisymm (hmax y hy) ((mem_maximizers.1 hm).2 x hx)
      simp [h3]
    · refine hneg _ (sub_neg.2 (lt_of_le_of_ne (hmax y hy) fun he => hm ?_))
      exact mem_maximizers.2 ⟨hy, fun z hz => he ▸ hmax z hz⟩
  · obtain ⟨z, hz, hlt⟩ : ∃ z ∈ A, v x < v z := by
      by_contra hn
      push Not at hn
      exact h (mem_maximizers.2 ⟨hx, hn⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hneg _ (sub_neg.2 hlt)) (fun lam => softmax_nonneg _ A x) fun lam => ?_
    dsimp only
    rw [softmax, sub_div, Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
      (Finset.single_le_sum (f := fun y => Real.exp (v y / lam)) (fun _ _ => (Real.exp_pos _).le)
        hz)

/-- **As the noise parameter goes to zero, logit converges to the maximization of `v`, with ties
broken uniformly** (Strzalecki, p. 31). -/
theorem claim_3_1_noise_zero {v : X → ℝ} {ρ : ℝ → SCF X} (h : ∀ lam > 0, HasLogit lam v (ρ lam))
    {A : Finset X} {x : X} (hx : x ∈ A) :
    Tendsto (fun lam => (ρ lam).P A x) (𝓝[>] 0) (𝓝 (uniformChoice v A x)) := by
  refine (tendsto_softmax_zero v hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact ((equation_3_1 hlam v _).1 (h lam hlam) A x hx).symm

/-- **As the noise parameter goes to infinity, choice from any menu becomes uniform** (Strzalecki,
p. 31). -/
theorem claim_3_1_noise_infinity {v : X → ℝ} {ρ : ℝ → SCF X}
    (h : ∀ lam > 0, HasLogit lam v (ρ lam)) {A : Finset X} {x : X} (hx : x ∈ A) :
    Tendsto (fun lam => (ρ lam).P A x) atTop (𝓝 (A.card : ℝ)⁻¹) := by
  have h1 : Tendsto (fun lam : ℝ => softmax (fun y => v y / lam) A x) atTop
      (𝓝 (A.card : ℝ)⁻¹) := by
    simp only [softmax_eq_inv, ← sub_div]
    refine Tendsto.inv₀ ?_ (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne')
    have h2 : (A.card : ℝ) = ∑ _y ∈ A, (1 : ℝ) := by simp
    rw [h2]
    refine tendsto_finsetSum _ fun y _ => ?_
    have h3 := (Real.continuous_exp.tendsto 0).comp
      (tendsto_const_nhds (x := v y - v x).div_atTop tendsto_id)
    rwa [Real.exp_zero] at h3
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  exact ((equation_3_1 hlam v _).1 (h lam hlam) A x hx).symm

/-- A concrete family for the two limits: `X = {0, 1}` with `v = (0, 1)`. In the limit without noise
alternative `1` is chosen for sure. -/
theorem claim_3_1_noise_instance : ∃ ρ : ℝ → SCF (Fin 2),
    (∀ lam > 0, HasLogit lam ![0, 1] (ρ lam)) ∧
      Tendsto (fun lam => (ρ lam).P Finset.univ 1) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun lam => (ρ lam).P Finset.univ 1) atTop (𝓝 (1 / 2)) := by
  classical
  have h : ∀ lam : ℝ, ∃ ρ : SCF (Fin 2), 0 < lam → HasLogit lam ![0, 1] ρ := fun lam => by
    by_cases hlam : 0 < lam
    · obtain ⟨ρ, hρ⟩ := claim_3_1_logit_exists hlam ![(0 : ℝ), 1]
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨CE.StochasticChoice.deterministicPair, fun h => absurd h hlam⟩
  choose ρ hρ using h
  refine ⟨ρ, hρ, ?_, ?_⟩
  · have h1 := claim_3_1_noise_zero hρ (Finset.mem_univ (1 : Fin 2))
    have h2 : maximizers ![(0 : ℝ), 1] Finset.univ = {1} := by
      ext z
      rw [mem_maximizers]
      fin_cases z <;> simp
    simpa [uniformChoice, h2] using h1
  · have h1 := claim_3_1_noise_infinity hρ (Finset.mem_univ (1 : Fin 2))
    simpa using h1

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The social surplus of logit

Strzalecki, *Stochastic Choice Theory*, Section 3.1.5 (p. 31): Proposition 3.6, the "log-sum"
expression for the social surplus of logit.

A TIEV variable has expectation `γ`, the Euler-Mascheroni constant, so that the social surplus is
`lam log ∑_{x ∈ A} e^{v(x)/lam} + lam γ`. The formula in the book omits `lam γ`; it is correct if
the shocks are centred, and centred shocks give the same choice probabilities.

The welfare of the consumer grows without bound with the number of goods if the utilities of the
goods are bounded from below, but not in general.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

/-! ### The expectation of the Gumbel distribution -/

/-- `∫₀^∞ log t e^{-t} dt = Γ'(1) = -γ`. -/
theorem integral_log_mul_exp_neg :
    ∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant := by
  have h1 := Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)
  have h2 : HasDerivAt Complex.GammaIntegral (-(Real.eulerMascheroniConstant : ℂ)) 1 := by
    refine Complex.hasDerivAt_Gamma_one.congr_of_eventuallyEq ?_
    have : IsOpen {s : ℂ | 0 < s.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [this.mem_nhds (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by simp)] with s hs
    exact (Complex.Gamma_eq_integral hs).symm
  have h3 := h1.unique h2
  simp only [sub_self, Complex.cpow_zero, one_mul] at h3
  have h4 : ∫ t in Set.Ioi (0 : ℝ), ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [h4] at h3
  exact_mod_cast h3

/-- **The TIEV distribution has expectation `γ`.** -/
theorem integral_gumbel_id :
    ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 = Real.eulerMascheroniConstant := by
  rw [CE.StochasticChoice.integral_gumbel one_pos measurable_id',
    ← neg_neg Real.eulerMascheroniConstant, ← integral_log_mul_exp_neg, ← integral_neg]
  congr 1
  funext t
  ring_nf

theorem integrable_gumbel_id :
    Integrable (fun t : ℝ => t) (CE.StochasticChoice.gumbelMeasure 1) := by
  refine not_imp_comm.1 integral_undef ?_
  rw [integral_gumbel_id]
  exact (one_half_pos.trans Real.one_half_lt_eulerMascheroniConstant).ne'

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random variable with distribution function `exp(-K e^{-m/lam})` is integrable and has
expectation `lam (log K + γ)`. -/
theorem expectation_of_cdf {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : Measurable M)
    {lam K : ℝ} (hlam : 0 < lam) (hK : 0 < K)
    (h : ∀ m : ℝ, P.real {ω | M ω ≤ m} = Real.exp (-(K * Real.exp (-(m / lam))))) :
    Integrable M P ∧ ∫ ω, M ω ∂P = lam * (Real.log K + Real.eulerMascheroniConstant) := by
  let g : Ω → ℝ := fun ω => M ω / lam - Real.log K
  have hg : Measurable g := (hM.div_const lam).sub_const _
  have hlaw : P.map g = CE.StochasticChoice.gumbelMeasure 1 := by
    refine map_eq_gumbel hg fun t => ?_
    have h1 : {ω | g ω ≤ t} = {ω | M ω ≤ lam * (t + Real.log K)} := by
      ext ω
      simp only [g, Set.mem_ofPred_eq, sub_le_iff_le_add, div_le_iff₀' hlam]
    rw [h1, h, mul_div_cancel_left₀ _ hlam.ne', neg_add, Real.exp_add, Real.exp_neg (Real.log K),
      Real.exp_log hK]
    congr 2
    field_simp
  have hMg : ∀ ω, M ω = lam * (g ω + Real.log K) := fun ω => by
    simp only [g]
    field_simp
    ring
  have h1 : Integrable g P := by
    have h2 := integrable_gumbel_id
    rw [← hlaw] at h2
    exact h2.comp_measurable hg
  have h2 : ∫ ω, g ω ∂P = Real.eulerMascheroniConstant := by
    rw [← integral_gumbel_id, ← hlaw, integral_map hg.aemeasurable (by fun_prop)]
  have h3 : M = fun ω => lam * (g ω + Real.log K) := funext hMg
  refine ⟨h3 ▸ (h1.add (integrable_const _)).const_mul lam, ?_⟩
  rw [h3, integral_const_mul, integral_add h1 (integrable_const _), h2]
  simp [add_comm]

variable {X : Type*}

/-- The maximum of finitely many random variables is measurable. -/
theorem measurable_menuMax {U : Ω → X → ℝ} (hU : ∀ x, Measurable fun ω => U ω x) (A : Menu X) :
    Measurable fun ω => A.1.sup' A.2 (U ω) := by
  have h : (fun ω => A.1.sup' A.2 (U ω)) = A.1.sup' A.2 fun x ω => U ω x := by
    funext ω
    rw [Finset.sup'_apply]
  rw [h]
  exact Finset.measurable_sup' A.2 fun x _ => hU x

/-- The distribution function of the highest utility under logit. -/
theorem IsIIDGumbel.real_max_le {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) (A : Menu X) (m : ℝ) :
    P.real {ω | A.1.sup' A.2 (fun x => v x + lam * ε ω x) ≤ m} =
      Real.exp (-((∑ x ∈ A.1, Real.exp (v x / lam)) * Real.exp (-(m / lam)))) := by
  have h1 : {ω | A.1.sup' A.2 (fun x => v x + lam * ε ω x) ≤ m} =
      ⋂ x ∈ A.1, (fun ω => ε ω x) ⁻¹' Set.Iic ((m - v x) / lam) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    refine forall₂_congr fun x _ => ?_
    rw [le_div_iff₀' hlam]
    constructor <;> intro h <;> linarith
  rw [h1, measureReal_def, h.1.measure_inter_preimage_eq_mul A.1 fun _ _ => measurableSet_Iic,
    ENNReal.toReal_prod, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  refine (h.2 x ((m - v x) / lam)).trans ?_
  rw [← Real.exp_add]
  congr 3
  ring

/-! ### Proposition 3.6 -/

/-- **Proposition 3.6, corrected** (Strzalecki, p. 31): in logit with noise parameter `lam` the
social surplus is `V(A) = lam log ∑_{x ∈ A} e^{v(x)/lam} + lam γ`, with Euler's constant `γ`. -/
theorem proposition_3_6 {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) (A : Menu X) :
    socialSurplus P (fun ω x => v x + lam * ε ω x) A =
      lam * Real.log (∑ x ∈ A.1, Real.exp (v x / lam)) + lam * Real.eulerMascheroniConstant := by
  have := h.1.isProbabilityMeasure
  rw [← mul_add]
  exact (expectation_of_cdf (measurable_menuMax (fun x => ((hε x).const_mul lam).const_add (v x)) A)
    hlam (Finset.sum_pos (fun _ _ => Real.exp_pos _) A.2) (h.real_max_le hlam v A)).2

/-- **Proposition 3.6 with centred shocks** (Strzalecki, p. 31): the formula of the book,
`V(A) = lam log ∑_{x ∈ A} e^{v(x)/lam}`, holds if `γ` is subtracted from the TIEV shocks so that
they have mean zero; the choice probabilities are still those of logit. -/
theorem proposition_3_6_centred {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) :
    (∀ x, ∫ ω, (ε ω x - Real.eulerMascheroniConstant) ∂P = 0) ∧
    (∀ A : Menu X, socialSurplus P
        (fun ω x => v x + lam * (ε ω x - Real.eulerMascheroniConstant)) A =
      lam * Real.log (∑ x ∈ A.1, Real.exp (v x / lam))) ∧
    ∀ (A : Finset X), ∀ x ∈ A, P.real (argmaxEvent
        (fun ω x => v x + lam * (ε ω x - Real.eulerMascheroniConstant)) A x) =
      softmax (fun y => v y / lam) A x := by
  have := h.1.isProbabilityMeasure
  have hU : ∀ (ω : Ω) (x : X), v x + lam * (ε ω x - Real.eulerMascheroniConstant) =
      (v x - lam * Real.eulerMascheroniConstant) + lam * ε ω x := fun ω x => by ring
  have hlaw := fun x => map_eq_gumbel (hε x) (h.2 x)
  refine ⟨fun x => ?_, fun A => ?_, fun A x hx => ?_⟩
  · have h1 : Integrable (fun ω => ε ω x) P := by
      have h2 := integrable_gumbel_id
      rw [← hlaw x] at h2
      exact h2.comp_measurable (hε x)
    have h2 : ∫ ω, ε ω x ∂P = Real.eulerMascheroniConstant := by
      rw [← integral_gumbel_id, ← hlaw x, integral_map (hε x).aemeasurable (by fun_prop)]
    rw [integral_sub h1 (integrable_const _), h2]
    simp
  · simp only [hU]
    rw [proposition_3_6 h hε hlam]
    have h1 : ∑ x ∈ A.1, Real.exp ((v x - lam * Real.eulerMascheroniConstant) / lam) =
        (∑ x ∈ A.1, Real.exp (v x / lam)) * Real.exp (-Real.eulerMascheroniConstant) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [h1, Real.log_mul (Finset.sum_pos (fun _ _ => Real.exp_pos _) A.2).ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  · rw [← h.real_argmaxEvent hε hlam v hx]
    congr 1
    ext ω
    refine forall₂_congr fun y _ => ?_
    dsimp only
    constructor <;> intro h <;> linarith

/-- **Proposition 3.6 is false as printed** (Strzalecki, p. 31): for one alternative with `v = 0`
and `lam = 1` the printed formula gives `0`, but the social surplus is `γ > 1/2`. -/
theorem proposition_3_6_printed_false :
    IsIIDGumbel (gumbelNoise Unit) (fun e => e) ∧
    ∀ A : Menu Unit, socialSurplus (gumbelNoise Unit) (fun e x => (0 : ℝ) + 1 * e x) A ≠
      1 * Real.log (∑ _x ∈ A.1, Real.exp (0 / 1)) := by
  refine ⟨isIIDGumbel_gumbelNoise Unit, fun A h => ?_⟩
  rw [proposition_3_6 (isIIDGumbel_gumbelNoise Unit) (fun x => measurable_pi_apply x) one_pos
    (fun _ => 0)] at h
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith

/-! ### Welfare and the number of goods -/

/-- **Consumer welfare grows without bound with the number of goods** (Strzalecki, p. 31), for goods
with utilities bounded from below: `V(A) ≥ c + lam log |A| + lam γ` if `v ≥ c` on `A`. -/
theorem claim_3_1_welfare_bound {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ} (hlam : 0 < lam) {v : X → ℝ} (A : Menu X)
    {c : ℝ} (hc : ∀ x ∈ A.1, c ≤ v x) :
    c + lam * Real.log A.1.card + lam * Real.eulerMascheroniConstant ≤
      socialSurplus P (fun ω x => v x + lam * ε ω x) A := by
  rw [proposition_3_6 h hε hlam]
  have h0 : (0 : ℝ) < A.1.card := Nat.cast_pos.2 (Finset.card_pos.2 A.2)
  have h1 : A.1.card * Real.exp (c / lam) ≤ ∑ x ∈ A.1, Real.exp (v x / lam) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hc x hx) hlam.le)
  have h2 := Real.log_le_log (mul_pos h0 (Real.exp_pos _)) h1
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hlam.le
  rw [mul_add, mul_div_cancel₀ _ hlam.ne'] at h3
  linarith

/-- **Consumer welfare grows without bound with the number of goods** (Strzalecki, p. 31): for menus
`A n` with `|A n| → ∞` and utilities bounded from below the social surplus tends to infinity. -/
theorem claim_3_1_welfare_unbounded {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ} (hlam : 0 < lam) {v : X → ℝ} {c : ℝ}
    (hc : ∀ x, c ≤ v x) {A : ℕ → Menu X} (hA : Tendsto (fun n => (A n).1.card) atTop atTop) :
    Tendsto (fun n => socialSurplus P (fun ω x => v x + lam * ε ω x) (A n)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => claim_3_1_welfare_bound h hε hlam (A n) fun x _ => hc x) ?_
  refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ ?_)
  exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hA)).const_mul_atTop hlam

/-- **Without a lower bound on the utilities the welfare may stay bounded**: with `v(n) = -n log 2`
on `X = ℕ` the social surplus of `{0, …, n}` never exceeds `log 2 + γ`. -/
theorem claim_3_1_welfare_printed_false :
    ∃ v : ℕ → ℝ, ∀ n : ℕ, socialSurplus (gumbelNoise ℕ) (fun e x => v x + 1 * e x)
      ⟨Finset.range (n + 1), by simp⟩ ≤ Real.log 2 + Real.eulerMascheroniConstant := by
  refine ⟨fun n => -(n * Real.log 2), fun n => ?_⟩
  rw [proposition_3_6 (isIIDGumbel_gumbelNoise ℕ) (fun x => measurable_pi_apply x) one_pos, one_mul,
    one_mul]
  have h1 : ∀ k : ℕ, Real.exp (-(k * Real.log 2) / 1) = (1 / 2) ^ k := fun k => by
    rw [div_one, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
  simp only [h1]
  have h2 := sum_geometric_two_le (n + 1)
  have h3 : (0 : ℝ) < ∑ k ∈ Finset.range (n + 1), (1 / 2) ^ k :=
    Finset.sum_pos (fun _ _ => by positivity) (by simp)
  exact add_le_add_left (Real.log_le_log h3 h2) _

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The ordinal form of IIA

Strzalecki, *Stochastic Choice Theory*, Section 3.1.6 (p. 31): the axiom of Gul, Natenzon and
Pesendorfer (Axiom 3.7) and Theorem 3.8. The book marks the theorem with a dagger and does not state
the richness condition. **The condition `IsRich` below is our own**: for every menu `A`, every
number `δ` strictly between zero and one and every finite set `F` there is a menu `C`, disjoint from
`A` and `F`, such that `A` is chosen from `A ∪ C` with probability `δ`.

Proof of the direction from the axiom to the Luce model. The axiom makes "`A` is at least as strong
as `B`" independent of the menu `C` with which `A` and `B` are compared. Richness gives disjoint
copies of every menu, and with them the strength of a union depends only on the strengths of its
parts and is strictly monotone in them. So `A` can be divided into `n` equally strong parts, every
other menu can be measured in these parts up to one part, and the ratio of the probabilities of `x`
and `y` does not depend on the menu up to an error of order `1/n`.

The axiom is stated for menus, that is, for nonempty `A`, `B`, `C` and `D`.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} [DecidableEq X]

/-- The probability `ρ(A, A ∪ C)` that something from `A` is chosen from `A ∪ C`. -/
def share (ρ : SCF X) (A C : Finset X) : ℝ := chosenFrom ρ A (A ∪ C)

/-- **Axiom 3.7, the IIA of Gul, Natenzon and Pesendorfer** (Strzalecki, p. 31): if `A ∪ B` and
`C ∪ D` are disjoint, then `ρ(A, A ∪ C) ≥ ρ(B, B ∪ C)` implies `ρ(A, A ∪ D) ≥ ρ(B, B ∪ D)`. -/
def GNPIIA (ρ : SCF X) : Prop := ∀ A B C D : Finset X, A.Nonempty → B.Nonempty → C.Nonempty →
  D.Nonempty → Disjoint (A ∪ B) (C ∪ D) → share ρ B C ≤ share ρ A C → share ρ B D ≤ share ρ A D

/-- **Our richness condition** for Theorem 3.8 (the book only says "a richness condition",
Strzalecki, p. 31): for every menu `A`, every `δ` strictly between zero and one and every finite set
`F` there is a menu `C`, disjoint from `A` and `F`, with `ρ(A, A ∪ C) = δ`. -/
def IsRich (ρ : SCF X) : Prop := ∀ (A F : Finset X) (δ : ℝ), A.Nonempty → 0 < δ → δ < 1 →
  ∃ C : Finset X, C.Nonempty ∧ Disjoint C (A ∪ F) ∧ share ρ A C = δ

/-! ### Shares -/

omit [DecidableEq X] in
theorem chosenFrom_nonneg (ρ : SCF X) (A B : Finset X) : 0 ≤ chosenFrom ρ A B :=
  Finset.sum_nonneg fun x _ => ρ.nonneg B x

theorem share_nonneg (ρ : SCF X) (A C : Finset X) : 0 ≤ share ρ A C := chosenFrom_nonneg ρ _ _

theorem share_add (ρ : SCF X) {A C : Finset X} (h : Disjoint A C) (hA : A.Nonempty) :
    share ρ A C + share ρ C A = 1 := by
  rw [share, share, Finset.union_comm C A, chosenFrom, chosenFrom, ← Finset.sum_union h]
  exact ρ.sum_eq_one _ (hA.mono Finset.subset_union_left)

theorem share_add_three (ρ : SCF X) {A C E : Finset X} (h1 : Disjoint A C) (h2 : Disjoint A E)
    (h3 : Disjoint C E) (hA : A.Nonempty) :
    share ρ A (C ∪ E) + share ρ C (A ∪ E) + share ρ E (A ∪ C) = 1 := by
  have e1 : C ∪ (A ∪ E) = A ∪ (C ∪ E) := Finset.union_left_comm C A E
  have e2 : E ∪ (A ∪ C) = A ∪ (C ∪ E) := by rw [Finset.union_comm, Finset.union_assoc]
  rw [share, share, share, e1, e2, chosenFrom, chosenFrom, chosenFrom, ← Finset.sum_union h1,
    ← Finset.sum_union (Finset.disjoint_union_left.2 ⟨h2, h3⟩), Finset.union_assoc]
  exact ρ.sum_eq_one _ (hA.mono Finset.subset_union_left)

/-! ### The Luce model satisfies the axiom -/

/-- In a Luce model `ρ(A, A ∪ C) = w(A) / (w(A) + w(C))` for disjoint `A` and `C`. -/
theorem IsLuceRep.share {w : X → ℝ} {ρ : SCF X} (h : IsLuceRep w ρ) {A C : Finset X}
    (hd : Disjoint A C) : share ρ A C = (∑ x ∈ A, w x) / (∑ x ∈ A, w x + ∑ x ∈ C, w x) := by
  rw [LogitMixtures.share, chosenFrom, ← Finset.sum_union hd, Finset.sum_div]
  exact Finset.sum_congr rfl fun x hx => h.2 _ x (Finset.mem_union_left C hx)

/-- **Every Luce model satisfies the axiom of Gul, Natenzon and Pesendorfer** (Strzalecki, p. 31);
no richness is needed. -/
theorem theorem_3_8_necessity {w : X → ℝ} {ρ : SCF X} (h : IsLuceRep w ρ) : GNPIIA ρ := by
  intro A B C D hA hB hC hD hdis hle
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right] at hdis
  have pos : ∀ {S : Finset X}, S.Nonempty → 0 < ∑ x ∈ S, w x := fun hS =>
    Finset.sum_pos (fun x _ => h.1 x) hS
  have a := pos hA
  have b := pos hB
  have c := pos hC
  have d := pos hD
  rw [h.share hdis.1.1, h.share hdis.2.1, div_le_div_iff₀ (by positivity) (by positivity)] at hle
  rw [h.share hdis.1.2, h.share hdis.2.2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ∑ x ∈ B, w x ≤ ∑ x ∈ A, w x := by nlinarith
  nlinarith

/-! ### Strength of menus -/

/-- `A` is at most as strong as `B`: it does not win more often against any menu. -/
def WeakerEq (ρ : SCF X) (A B : Finset X) : Prop :=
  ∀ C : Finset X, C.Nonempty → Disjoint C (A ∪ B) → share ρ A C ≤ share ρ B C

/-- `A` is strictly weaker than `B`: it wins less often against every menu. -/
def Weaker (ρ : SCF X) (A B : Finset X) : Prop :=
  ∀ C : Finset X, C.Nonempty → Disjoint C (A ∪ B) → share ρ A C < share ρ B C

variable {ρ : SCF X}

theorem GNPIIA.weakerEq (hG : GNPIIA ρ) {A B C : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hd : Disjoint C (A ∪ B)) (h : share ρ A C ≤ share ρ B C) :
    WeakerEq ρ A B := fun D hD hd' => by
  refine hG B A C D hB hA hC hD ?_ h
  rw [Finset.union_comm B A]
  exact Finset.disjoint_union_right.2 ⟨hd.symm, hd'.symm⟩

theorem GNPIIA.weaker (hG : GNPIIA ρ) {A B C : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hd : Disjoint C (A ∪ B)) (h : share ρ A C < share ρ B C) :
    Weaker ρ A B := fun D hD hd' => by
  by_contra hn
  refine absurd ?_ (not_le.2 h)
  refine hG A B D C hA hB hD hC ?_ (not_lt.1 hn)
  exact Finset.disjoint_union_right.2 ⟨hd'.symm, hd.symm⟩

theorem WeakerEq.refl (ρ : SCF X) (A : Finset X) : WeakerEq ρ A A := fun _ _ _ => le_rfl

theorem weakerEq_empty (ρ : SCF X) (A : Finset X) : WeakerEq ρ ∅ A := fun C _ _ => by
  rw [share, chosenFrom, Finset.sum_empty]
  exact share_nonneg ρ A C

theorem Weaker.weakerEq {A B : Finset X} (h : Weaker ρ A B) : WeakerEq ρ A B :=
  fun C h1 h2 => (h C h1 h2).le

/-- There is a menu that is disjoint from a given finite set. -/
theorem IsRich.exists_fresh (hR : IsRich ρ) {A : Finset X} (hA : A.Nonempty) (F : Finset X) :
    ∃ C : Finset X, C.Nonempty ∧ Disjoint C (A ∪ F) :=
  let ⟨C, h1, h2, _⟩ := hR A F (1 / 2) hA (by norm_num) (by norm_num)
  ⟨C, h1, h2⟩

theorem WeakerEq.trans (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hC : C.Nonempty)
    (h1 : WeakerEq ρ A B) (h2 : WeakerEq ρ B C) : WeakerEq ρ A C := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact weakerEq_empty ρ C
  obtain ⟨D, hD, hd⟩ := hR.exists_fresh hA (B ∪ C)
  simp only [Finset.disjoint_union_right] at hd
  refine hG.weakerEq hA hC hD (Finset.disjoint_union_right.2 ⟨hd.1, hd.2.2⟩) ?_
  exact (h1 D hD (Finset.disjoint_union_right.2 ⟨hd.1, hd.2.1⟩)).trans
    (h2 D hD (Finset.disjoint_union_right.2 hd.2))

/-- Any two menus can be compared. -/
theorem weaker_or_weakerEq (hG : GNPIIA ρ) (hR : IsRich ρ) {A B : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) : Weaker ρ A B ∨ WeakerEq ρ B A := by
  obtain ⟨D, hD, hd⟩ := hR.exists_fresh hA B
  rcases lt_or_ge (share ρ A D) (share ρ B D) with h | h
  · exact Or.inl (hG.weaker hA hB hD hd h)
  · exact Or.inr (hG.weakerEq hB hA hD (Finset.union_comm A B ▸ hd) h)

theorem not_weaker_of_weakerEq (hR : IsRich ρ) {A B : Finset X} (hA : A.Nonempty)
    (h : WeakerEq ρ B A) : ¬ Weaker ρ A B := fun h' => by
  obtain ⟨D, hD, hd⟩ := hR.exists_fresh hA B
  exact absurd (h D hD (Finset.union_comm A B ▸ hd)) (not_le.2 (h' D hD hd))

/-- `A` and `B` are equally strong. -/
def SameStrength (ρ : SCF X) (A B : Finset X) : Prop :=
  ∀ C : Finset X, C.Nonempty → Disjoint C (A ∪ B) → share ρ A C = share ρ B C

theorem SameStrength.symm {A B : Finset X} (h : SameStrength ρ A B) : SameStrength ρ B A :=
  fun C h1 h2 => (h C h1 (Finset.union_comm A B ▸ h2)).symm

theorem SameStrength.weakerEq {A B : Finset X} (h : SameStrength ρ A B) : WeakerEq ρ A B :=
  fun C h1 h2 => (h C h1 h2).le

theorem GNPIIA.sameStrength (hG : GNPIIA ρ) {A B C : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hd : Disjoint C (A ∪ B)) (h : share ρ A C = share ρ B C) :
    SameStrength ρ A B := fun D hD hd' =>
  le_antisymm (hG.weakerEq hA hB hC hd h.le D hD hd')
    (hG.weakerEq hB hA hC (Finset.union_comm A B ▸ hd) h.ge D hD (Finset.union_comm A B ▸ hd'))

theorem SameStrength.trans (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hA : A.Nonempty)
    (hC : C.Nonempty) (h1 : SameStrength ρ A B) (h2 : SameStrength ρ B C) :
    SameStrength ρ A C := by
  have h3 := h1.weakerEq.trans hG hR hC h2.weakerEq
  have h4 := h2.symm.weakerEq.trans hG hR hA h1.symm.weakerEq
  exact fun D hD hd => le_antisymm (h3 D hD hd) (h4 D hD (Finset.union_comm A C ▸ hd))

/-- **Disjoint copies**: every menu has an equally strong copy that is disjoint from any given
finite set. -/
theorem exists_copy (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X} (hE : E.Nonempty)
    (F : Finset X) : ∃ K : Finset X, K.Nonempty ∧ Disjoint K (E ∪ F) ∧ SameStrength ρ E K := by
  obtain ⟨C, hC, hCd, h1⟩ := hR E F (1 / 2) hE (by norm_num) (by norm_num)
  obtain ⟨K, hK, hKd, h2⟩ := hR C (E ∪ F) (1 / 2) hC (by norm_num) (by norm_num)
  rw [Finset.disjoint_union_right] at hKd hCd
  have hKE := (Finset.disjoint_union_right.1 hKd.2).1
  refine ⟨K, hK, hKd.2, hG.sameStrength hE hK hC
    (Finset.disjoint_union_right.2 ⟨hCd.1, hKd.1.symm⟩) ?_⟩
  have h3 := share_add ρ hKd.1.symm hC
  linarith

/-- **Positivity**: every menu wins with positive probability against every other one. -/
theorem share_pos (hG : GNPIIA ρ) (hR : IsRich ρ) {A C : Finset X} (hA : A.Nonempty)
    (hC : C.Nonempty) (hd : Disjoint A C) : 0 < share ρ A C := by
  refine lt_of_le_of_ne (share_nonneg ρ A C) fun h0 => ?_
  obtain ⟨E, hE, hEd, h1⟩ := hR A C (1 / 2) hA (by norm_num) (by norm_num)
  obtain ⟨K, hK, hKd, h2⟩ := hR E (A ∪ C) (3 / 4) hE (by norm_num) (by norm_num)
  simp only [Finset.disjoint_union_right] at hKd hEd
  have h3 := share_add ρ hKd.1.symm hE
  have h4 : Weaker ρ K A := hG.weaker hK hA hE
    (Finset.disjoint_union_right.2 ⟨hKd.1.symm, hEd.1⟩) (by linarith)
  have h5 := h4 C hC (Finset.disjoint_union_right.2 ⟨hKd.2.2.symm, hd.symm⟩)
  have := share_nonneg ρ K C
  linarith

/-! ### Unions -/

/-- If `A` and `B` are equally strong, a difference between `A ∪ C` and `B ∪ C` is reversed when `C`
is replaced by a disjoint menu `E`. -/
theorem weaker_union_flip (hG : GNPIIA ρ) {A B C E : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hE : E.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAE : Disjoint A E) (hBE : Disjoint B E) (hCE : Disjoint C E) (h : SameStrength ρ A B)
    (hw : Weaker ρ (A ∪ C) (B ∪ C)) : Weaker ρ (B ∪ E) (A ∪ E) := by
  have h1 := share_add_three ρ hAC hAE hCE hA
  have h2 := share_add_three ρ hBC hBE hCE hB
  have h3 := h (C ∪ E) (hC.mono Finset.subset_union_left)
    (by simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
        exact ⟨⟨hAC.symm, hAE.symm⟩, hBC.symm, hBE.symm⟩)
  have h4 := hw E hE (by
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨hAE.symm, hCE.symm⟩, hBE.symm, hCE.symm⟩)
  have h5 := share_add ρ (A := E) (C := A ∪ C)
    (Finset.disjoint_union_right.2 ⟨hAE.symm, hCE.symm⟩) hE
  have h6 := share_add ρ (A := E) (C := B ∪ C)
    (Finset.disjoint_union_right.2 ⟨hBE.symm, hCE.symm⟩) hE
  have h7 := share_add ρ (A := C) (C := A ∪ E)
    (Finset.disjoint_union_right.2 ⟨hAC.symm, hCE⟩) hC
  have h8 := share_add ρ (A := C) (C := B ∪ E)
    (Finset.disjoint_union_right.2 ⟨hBC.symm, hCE⟩) hC
  refine hG.weaker (hB.mono Finset.subset_union_left) (hA.mono Finset.subset_union_left) hC ?_ ?_
  · simp only [Finset.disjoint_union_right]
    exact ⟨⟨hBC.symm, hCE⟩, hAC.symm, hCE⟩
  · linarith

/-- The strength of a union depends only on the strengths of its parts: no strict difference. -/
theorem not_weaker_union (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (h : SameStrength ρ A B) : ¬ Weaker ρ (A ∪ C) (B ∪ C) := by
  intro hw
  obtain ⟨E, hE, hEd⟩ := hR.exists_fresh hA (B ∪ C)
  obtain ⟨K, hK, hKd⟩ := hR.exists_fresh hA (B ∪ C ∪ E)
  simp only [Finset.disjoint_union_right] at hEd hKd
  have h1 := weaker_union_flip hG hA hB hC hE hAC hBC hEd.1.symm hEd.2.1.symm hEd.2.2.symm h hw
  have h2 := weaker_union_flip hG hA hB hC hK hAC hBC hKd.1.symm hKd.2.1.1.symm hKd.2.1.2.symm h hw
  have h3 := weaker_union_flip hG hB hA hE hK hEd.2.1.symm hEd.1.symm hKd.2.1.1.symm hKd.1.symm
    hKd.2.2.symm h.symm h1
  exact not_weaker_of_weakerEq hR (hB.mono Finset.subset_union_left) h3.weakerEq h2

/-- **The strength of a union depends only on the strengths of its parts.** -/
theorem SameStrength.union (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C) (h : SameStrength ρ A B) :
    SameStrength ρ (A ∪ C) (B ∪ C) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simpa using h
  have hA' : (A ∪ C).Nonempty := hA.mono Finset.subset_union_left
  have hB' : (B ∪ C).Nonempty := hB.mono Finset.subset_union_left
  have h1 := (weaker_or_weakerEq hG hR hA' hB').resolve_left
    (not_weaker_union hG hR hA hB hC hAC hBC h)
  have h2 := (weaker_or_weakerEq hG hR hB' hA').resolve_left
    (not_weaker_union hG hR hB hA hC hBC hAC h.symm)
  exact fun D hD hd => le_antisymm (h2 D hD hd) (h1 D hD (Finset.union_comm (A ∪ C) (B ∪ C) ▸ hd))

/-- A strict comparison can be transferred to equally strong menus. -/
theorem Weaker.congr (hG : GNPIIA ρ) (hR : IsRich ρ) {A B A' B' : Finset X} (hA : A.Nonempty)
    (hA' : A'.Nonempty) (hB' : B'.Nonempty) (h1 : SameStrength ρ A A')
    (h2 : SameStrength ρ B B') (h : Weaker ρ A B) : Weaker ρ A' B' := by
  obtain ⟨D, hD, hd⟩ := hR.exists_fresh hA (B ∪ (A' ∪ B'))
  simp only [Finset.disjoint_union_right] at hd
  refine hG.weaker hA' hB' hD (Finset.disjoint_union_right.2 hd.2.2) ?_
  rw [← h1 D hD (Finset.disjoint_union_right.2 ⟨hd.1, hd.2.2.1⟩),
    ← h2 D hD (Finset.disjoint_union_right.2 ⟨hd.2.1, hd.2.2.2⟩)]
  exact h D hD (Finset.disjoint_union_right.2 ⟨hd.1, hd.2.1⟩)

/-- **A menu is strictly weaker than a larger one.** -/
theorem weaker_union_right (hG : GNPIIA ρ) (hR : IsRich ρ) {A D : Finset X} (hA : A.Nonempty)
    (hD : D.Nonempty) (hAD : Disjoint A D) : Weaker ρ A (A ∪ D) := by
  have hAD' : (A ∪ D).Nonempty := hA.mono Finset.subset_union_left
  refine (weaker_or_weakerEq hG hR hA hAD').resolve_right fun hle => ?_
  obtain ⟨E, hE, hEd, hAE⟩ := exists_copy hG hR hA D
  rw [Finset.disjoint_union_right] at hEd
  have h1 := share_add_three ρ hAD hEd.1.symm hEd.2.symm hA
  have h2 := share_add ρ (A := E) (C := A ∪ D) (Finset.disjoint_union_right.2 hEd) hE
  have h3 := hle E hE (by simp only [Finset.disjoint_union_right]; exact ⟨hEd, hEd.1⟩)
  have h4 := share_pos hG hR hD (hA.mono (Finset.subset_union_left (s₂ := E)))
    (Finset.disjoint_union_right.2 ⟨hAD.symm, hEd.2.symm⟩)
  have h5 := share_add ρ (A := A) (C := E) hEd.1.symm hA
  have h6 := share_add ρ (A := A) (C := E ∪ D)
    (Finset.disjoint_union_right.2 ⟨hEd.1.symm, hAD⟩) hA
  rw [Finset.union_comm D E] at h1
  have h7 : Weaker ρ E (E ∪ D) := hG.weaker hE (hE.mono Finset.subset_union_left) hA
    (by simp only [Finset.disjoint_union_right]; exact ⟨hEd.1.symm, hEd.1.symm, hAD⟩) (by linarith)
  have h8 : SameStrength ρ (E ∪ D) (A ∪ D) := hAE.symm.union hG hR hE hA hEd.2 hAD
  exact not_weaker_of_weakerEq hR hA hle
    (h7.congr hG hR hE hA hAD' hAE.symm h8)

/-- **The strength of a union is monotone in the strengths of its parts.** -/
theorem WeakerEq.union (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hB : B.Nonempty)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (h : WeakerEq ρ A B) :
    WeakerEq ρ (A ∪ C) (B ∪ C) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simpa using h
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [Finset.empty_union, Finset.union_comm]
    exact (weaker_union_right hG hR hC hB hBC.symm).weakerEq
  have hA' : (A ∪ C).Nonempty := hA.mono Finset.subset_union_left
  have hB' : (B ∪ C).Nonempty := hB.mono Finset.subset_union_left
  refine (weaker_or_weakerEq hG hR hB' hA').resolve_left fun hlt => ?_
  obtain ⟨E, hE, hEd, hCE⟩ := exists_copy hG hR hC (A ∪ B)
  simp only [Finset.disjoint_union_right] at hEd
  obtain ⟨hEC, hEA, hEB⟩ := hEd
  have h1 := share_add_three ρ hAC hEA.symm hEC.symm hA
  have h2 := share_add_three ρ hBC hEB.symm hEC.symm hB
  have h3 := h (C ∪ E) (hC.mono Finset.subset_union_left)
    (by simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
        exact ⟨⟨hAC.symm, hEA⟩, hBC.symm, hEB⟩)
  have h4 := hlt E hE (by
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨hEB, hEC⟩, hEA, hEC⟩)
  have h5 := share_add ρ (A := E) (C := A ∪ C) (Finset.disjoint_union_right.2 ⟨hEA, hEC⟩) hE
  have h6 := share_add ρ (A := E) (C := B ∪ C) (Finset.disjoint_union_right.2 ⟨hEB, hEC⟩) hE
  have h7 := share_add ρ (A := C) (C := A ∪ E)
    (Finset.disjoint_union_right.2 ⟨hAC.symm, hEC.symm⟩) hC
  have h8 := share_add ρ (A := C) (C := B ∪ E)
    (Finset.disjoint_union_right.2 ⟨hBC.symm, hEC.symm⟩) hC
  have hAE' : (A ∪ E).Nonempty := hA.mono Finset.subset_union_left
  have hBE' : (B ∪ E).Nonempty := hB.mono Finset.subset_union_left
  have h9 : Weaker ρ (A ∪ E) (B ∪ E) := by
    refine hG.weaker hAE' hBE' hC ?_ (by linarith)
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨hAC.symm, hEC.symm⟩, hBC.symm, hEC.symm⟩
  have e1 : SameStrength ρ (A ∪ E) (A ∪ C) := by
    rw [Finset.union_comm A E, Finset.union_comm A C]
    exact hCE.symm.union hG hR hE hC hEA hAC.symm
  have e2 : SameStrength ρ (B ∪ E) (B ∪ C) := by
    rw [Finset.union_comm B E, Finset.union_comm B C]
    exact hCE.symm.union hG hR hE hC hEB hBC.symm
  exact not_weaker_of_weakerEq hR hB' (h9.congr hG hR hAE' hA' hB' e1 e2).weakerEq hlt

theorem WeakerEq.union_union (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C D : Finset X}
    (hB : B.Nonempty) (hD : D.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hBD : Disjoint B D) (h1 : WeakerEq ρ A B) (h2 : WeakerEq ρ C D) :
    WeakerEq ρ (A ∪ C) (B ∪ D) := by
  refine (h1.union hG hR hB hAC hBC).trans hG hR (hB.mono Finset.subset_union_left) ?_
  rw [Finset.union_comm B C, Finset.union_comm B D]
  exact h2.union hG hR hD hBC.symm hBD.symm

/-- Shares are monotone in the strengths of both sides. -/
theorem share_mono {A A' C C' : Finset X} (hC : C.Nonempty) (hA' : A'.Nonempty)
    (hAC : Disjoint A C) (hA'C' : Disjoint A' C') (hA'C : Disjoint A' C) (h1 : WeakerEq ρ A A')
    (h2 : WeakerEq ρ C' C) :
    share ρ A C ≤ share ρ A' C' := by
  have e1 := h1 C hC (Finset.disjoint_union_right.2 ⟨hAC.symm, hA'C.symm⟩)
  have e2 := h2 A' hA' (Finset.disjoint_union_right.2 ⟨hA'C', hA'C⟩)
  have e3 := share_add ρ hA'C' hA'
  have e4 := share_add ρ hA'C hA'
  linarith

/-! ### Equal parts -/

/-- A sequence of disjoint copies of `E`, all disjoint from the finite set `F`. -/
theorem exists_copies (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X} (hE : E.Nonempty)
    (F : Finset X) : ∃ K : ℕ → Finset X, (∀ i, (K i).Nonempty) ∧ (∀ i, SameStrength ρ E (K i)) ∧
      (∀ i, Disjoint (K i) (E ∪ F)) ∧ ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
  choose c h1 h2 h3 using fun G : Finset X => exists_copy hG hR hE G
  let V : ℕ → Finset X := fun n => Nat.rec F (fun _ G => G ∪ c G) n
  have hV : ∀ n, V (n + 1) = V n ∪ c (V n) := fun n => rfl
  have hmono : Monotone V := monotone_nat_of_le_succ fun n => by
    rw [hV]
    exact Finset.subset_union_left
  have hd := fun n => Finset.disjoint_union_right.1 (h2 (V n))
  have hlt : ∀ i j, i < j → Disjoint (c (V i)) (c (V j)) := fun i j hij => by
    refine ((hd j).2.mono_right ?_).symm
    refine Finset.Subset.trans ?_ (hmono hij)
    rw [hV]
    exact Finset.subset_union_right
  refine ⟨fun n => c (V n), fun n => h1 _, fun n => h3 _, fun n => ?_, fun i j hij => ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(hd n).1, (hd n).2.mono_right (hmono (Nat.zero_le n))⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm

/-- The union of the copies with indices in `s`. -/
def copyUnion (K : ℕ → Finset X) (s : Finset ℕ) : Finset X := s.biUnion K

theorem disjoint_copyUnion {K : ℕ → Finset X} (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (copyUnion K s) (copyUnion K t) := by
  rw [copyUnion, copyUnion, Finset.disjoint_biUnion_left]
  intro i hi
  rw [Finset.disjoint_biUnion_right]
  exact fun j hj => hK i j fun he => (Finset.disjoint_left.1 h hi) (he ▸ hj)

/-- **Equal parts are chosen with equal probabilities.** -/
theorem chosenFrom_copyUnion (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X}
    {K : ℕ → Finset X} (h0 : ∀ i, (K i).Nonempty) (h1 : ∀ i, SameStrength ρ E (K i))
    (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {s t : Finset ℕ} (hs : s.Nonempty) (hts : t ⊆ s) :
    chosenFrom ρ (copyUnion K t) (copyUnion K s) = (t.card : ℝ) / s.card := by
  have hsame : ∀ i j, SameStrength ρ (K i) (K j) := fun i j =>
    (h1 i).symm.trans hG hR (h0 i) (h0 j) (h1 j)
  have key : ∀ i ∈ s, ∀ j ∈ s, chosenFrom ρ (K i) (copyUnion K s) =
      chosenFrom ρ (K j) (copyUnion K s) := by
    intro i hi j hj
    by_cases hij : i = j
    · rw [hij]
    let R := copyUnion K ((s.erase i).erase j)
    have hu : ∀ a b, a ∈ s → b ∈ s → a ≠ b →
        copyUnion K s = K a ∪ (K b ∪ copyUnion K ((s.erase a).erase b)) := by
      intro a b ha hb hab
      rw [copyUnion, copyUnion, ← Finset.biUnion_insert,
        Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩), ← Finset.biUnion_insert,
        Finset.insert_erase ha]
    have hRi : ∀ a, a ∉ (s.erase i).erase j → Disjoint (K a) R := by
      intro a ha
      have h2 := disjoint_copyUnion hK (Finset.disjoint_singleton_left.2 ha)
      rwa [copyUnion, Finset.singleton_biUnion] at h2
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    have hkj : k ≠ j := fun h => hk (h ▸ hj)
    have dk := hRi k fun h => hk (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have di := hRi i (by simp)
    have dj := hRi j (by simp)
    have e1 : chosenFrom ρ (K i) (copyUnion K s) = share ρ (K i) (K j ∪ R) := by
      rw [share, ← hu i j hi hj hij]
    have e2 : chosenFrom ρ (K j) (copyUnion K s) = share ρ (K j) (K i ∪ R) := by
      rw [share, hu j i hj hi (Ne.symm hij), Finset.erase_right_comm]
    have n1 : ∀ a, (K a ∪ R).Nonempty := fun a => (h0 a).mono Finset.subset_union_left
    have e3 := hsame i k (K j ∪ R) (n1 j) (by
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hK j i (Ne.symm hij), di.symm⟩, hK j k hkj.symm, dk.symm⟩)
    have e4 := hsame j k (K i ∪ R) (n1 i) (by
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hK i j hij, dj.symm⟩, hK i k hki.symm, dk.symm⟩)
    have e5 := (hsame i j).union hG hR (h0 i) (h0 j) di dj (K k) (h0 k) (by
      simp only [Finset.disjoint_union_right]
      exact ⟨⟨hK k i hki, dk⟩, hK k j hkj, dk⟩)
    have e6 := share_add ρ (A := K k) (C := K i ∪ R)
      (Finset.disjoint_union_right.2 ⟨hK k i hki, dk⟩) (h0 k)
    have e7 := share_add ρ (A := K k) (C := K j ∪ R)
      (Finset.disjoint_union_right.2 ⟨hK k j hkj, dk⟩) (h0 k)
    rw [e1, e2, e3, e4]
    linarith
  have hsum : ∀ r : Finset ℕ, chosenFrom ρ (copyUnion K r) (copyUnion K s) =
      ∑ i ∈ r, chosenFrom ρ (K i) (copyUnion K s) := fun r =>
    Finset.sum_biUnion fun i _ j _ hij => hK i j hij
  obtain ⟨i₀, hi₀⟩ := hs
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i₀, hi₀⟩).ne'
  have h2 := hsum s
  rw [Finset.sum_congr rfl fun i hi => key i hi i₀ hi₀, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : chosenFrom ρ (copyUnion K s) (copyUnion K s) = 1 :=
    ρ.sum_eq_one _ ((h0 i₀).mono (Finset.subset_biUnion_of_mem K hi₀))
  rw [h3] at h2
  rw [hsum t, Finset.sum_congr rfl fun i hi => key i (hts hi) i₀ hi₀, Finset.sum_const,
    nsmul_eq_mul, eq_div_iff hc]
  linear_combination -(t.card : ℝ) * h2

/-- `s` copies win against `t` copies with probability `|s| / (|s| + |t|)`. -/
theorem share_copyUnion (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X}
    {K : ℕ → Finset X} (h0 : ∀ i, (K i).Nonempty) (h1 : ∀ i, SameStrength ρ E (K i))
    (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {s t : Finset ℕ} (hst : Disjoint s t)
    (hne : (s ∪ t).Nonempty) :
    share ρ (copyUnion K s) (copyUnion K t) = (s.card : ℝ) / (s.card + t.card) := by
  have h2 : copyUnion K s ∪ copyUnion K t = copyUnion K (s ∪ t) := Finset.union_biUnion.symm
  rw [share, h2, chosenFrom_copyUnion hG hR h0 h1 hK hne Finset.subset_union_left,
    Finset.card_union_of_disjoint hst, Nat.cast_add]

/-- **Every menu can be measured in copies of `E`, up to one copy.** -/
theorem exists_measure (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X}
    {K : ℕ → Finset X} (h0 : ∀ i, (K i).Nonempty) (h1 : ∀ i, SameStrength ρ E (K i))
    (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {B : Finset X} (hB : B.Nonempty)
    (hBK : ∀ i, Disjoint (K i) B) : ∃ q : ℕ,
      (∀ s : Finset ℕ, s.card = q → WeakerEq ρ (copyUnion K s) B) ∧
        ∀ s : Finset ℕ, s.card = q + 1 → WeakerEq ρ B (copyUnion K s) := by
  have hne : ∀ s : Finset ℕ, s.Nonempty → (copyUnion K s).Nonempty := fun s ⟨i, hi⟩ =>
    (h0 i).mono (Finset.subset_biUnion_of_mem K hi)
  have hone : ∀ k, copyUnion K {k} = K k := fun k => Finset.singleton_biUnion
  have hsame : ∀ s t : Finset ℕ, s.card = t.card → s.Nonempty →
      SameStrength ρ (copyUnion K s) (copyUnion K t) := by
    intro s t hst hs
    have ht : t.Nonempty := Finset.card_pos.1 (hst ▸ Finset.card_pos.2 hs)
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (s ∪ t)
    rw [Finset.notMem_union] at hk
    have ds := Finset.disjoint_singleton_right.2 hk.1
    have dt := Finset.disjoint_singleton_right.2 hk.2
    refine hG.sameStrength (hne s hs) (hne t ht) (h0 k) ?_ ?_
    · rw [← hone k]
      exact Finset.disjoint_union_right.2
        ⟨(disjoint_copyUnion hK ds).symm, (disjoint_copyUnion hK dt).symm⟩
    · rw [← hone k, share_copyUnion hG hR h0 h1 hK ds (by simp),
        share_copyUnion hG hR h0 h1 hK dt (by simp), hst]
  have hex : ∃ n, ¬ WeakerEq ρ (copyUnion K (Finset.range n)) B := by
    by_contra hall
    push Not at hall
    have hpos := share_pos hG hR (h0 0) hB (hBK 0)
    have hadd := share_add ρ (hBK 0) (h0 0)
    obtain ⟨n, hn⟩ := exists_nat_gt (share ρ B (K 0) / share ρ (K 0) B)
    rw [div_lt_iff₀ hpos] at hn
    have d1 : Disjoint (Finset.range n) {n} := by simp
    have h2 := hall n (K n) (h0 n) (Finset.disjoint_union_right.2
      ⟨hone n ▸ (disjoint_copyUnion hK d1).symm, hBK n⟩)
    have h3 := share_copyUnion hG hR h0 h1 hK d1 (by simp)
    rw [hone, Finset.card_range, Finset.card_singleton, Nat.cast_one] at h3
    have h4 : share ρ B (K n) = share ρ B (K 0) := by
      have e1 := share_add ρ (hBK n) (h0 n)
      have e2 := ((h1 n).symm.trans hG hR (h0 n) (h0 0) (h1 0)) B hB
        (Finset.disjoint_union_right.2 ⟨(hBK n).symm, (hBK 0).symm⟩)
      linarith
    rw [h3, h4, div_le_iff₀ (by positivity)] at h2
    have h5 : share ρ B (K 0) = 1 - share ρ (K 0) B := by linarith
    rw [h5] at h2 hn
    nlinarith
  classical
  have hf0 : Nat.find hex ≠ 0 := fun h => by
    have h2 := Nat.find_spec hex
    rw [h] at h2
    exact h2 (weakerEq_empty ρ B)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hf0
  refine ⟨q, fun s hs => ?_, fun s hs => ?_⟩
  · have h2 := not_not.1 (Nat.find_min hex (show q < Nat.find hex by omega))
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact weakerEq_empty ρ B
    · exact (hsame s (Finset.range q) (by rw [hs, Finset.card_range]) hsne).weakerEq.trans hG hR
        hB h2
  · have h2 := Nat.find_spec hex
    rw [hq] at h2
    have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
    have hr : (Finset.range q.succ).Nonempty := by simp
    have h3 : WeakerEq ρ B (copyUnion K (Finset.range q.succ)) :=
      ((weaker_or_weakerEq hG hR hB (hne _ hr)).resolve_right h2).weakerEq
    exact h3.trans hG hR (hne s hsne)
      (hsame _ s (by rw [hs, Finset.card_range]) hr).weakerEq

/-- **The ratio of two shares hardly depends on the rest of the menu**: with `n` equal parts of `A`
the error is at most `2/n`. -/
theorem ratio_bound (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {n : ℕ} (hn : 0 < n) :
    |share ρ B (A ∪ C) / share ρ A (B ∪ C) - share ρ B A / share ρ A B| ≤ 2 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨E, hE, hEd, hAE⟩ := hR A (B ∪ C) (n / (n + 1)) hA (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))
  obtain ⟨K, h0, h1, h2, hK⟩ := exists_copies hG hR hE (A ∪ (B ∪ C))
  simp only [Finset.disjoint_union_right] at h2 hEd
  have hKA : ∀ i, Disjoint (K i) A := fun i => (h2 i).2.1
  have hKB : ∀ i, Disjoint (K i) B := fun i => (h2 i).2.2.1
  have hKC : ∀ i, Disjoint (K i) C := fun i => (h2 i).2.2.2
  have hcu : ∀ (s : Finset ℕ) {D : Finset X}, (∀ i, Disjoint (K i) D) →
      Disjoint (copyUnion K s) D := fun s D hD =>
    (Finset.disjoint_biUnion_left _ _ _).2 fun i _ => hD i
  have hne : ∀ s : Finset ℕ, s.Nonempty → (copyUnion K s).Nonempty := fun s ⟨i, hi⟩ =>
    (h0 i).mono (Finset.subset_biUnion_of_mem K hi)
  have hval := fun {s t : Finset ℕ} => share_copyUnion hG hR h0 h1 hK (s := s) (t := t)
  have hun : ∀ s t, copyUnion K s ∪ copyUnion K t = copyUnion K (s ∪ t) := fun s t =>
    Finset.union_biUnion.symm
  obtain ⟨q, hq0, hq1⟩ := exists_measure hG hR h0 h1 hK hB hKB
  obtain ⟨r, hr0, hr1⟩ := exists_measure hG hR h0 h1 hK hC hKC
  -- index blocks
  let sA := Finset.Ico 0 n
  let sB₀ := Finset.Ico n (n + q)
  let sB₁ := Finset.Ico n (n + q + 1)
  let sC₀ := Finset.Ico (n + q + 1) (n + q + 1 + r)
  let sC₁ := Finset.Ico (n + q + 1) (n + q + 1 + (r + 1))
  have cA : sA.card = n := by simp [sA]
  have cB₀ : sB₀.card = q := by simp [sB₀]
  have cB₁ : sB₁.card = q + 1 := by simp [sB₁, add_assoc]
  have cC₀ : sC₀.card = r := by simp [sC₀]
  have cC₁ : sC₁.card = r + 1 := by simp [sC₁]
  have nA : sA.Nonempty := Finset.card_pos.1 (by omega)
  have nB₁ : sB₁.Nonempty := Finset.card_pos.1 (by omega)
  have nC₁ : sC₁.Nonempty := Finset.card_pos.1 (by omega)
  have dAB₀ : Disjoint sA sB₀ := Finset.Ico_disjoint_Ico_consecutive _ _ _
  have dAB₁ : Disjoint sA sB₁ := Finset.Ico_disjoint_Ico_consecutive _ _ _
  have dd : ∀ a b c d : ℕ, b ≤ c → Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
    intro a b c d h
    refine Finset.disjoint_left.2 fun i hi hj => ?_
    rw [Finset.mem_Ico] at hi hj
    omega
  have dAC₀ : Disjoint sA sC₀ := dd _ _ _ _ (by omega)
  have dAC₁ : Disjoint sA sC₁ := dd _ _ _ _ (by omega)
  have dB₀C₀ : Disjoint sB₀ sC₀ := dd _ _ _ _ (by omega)
  have dB₀C₁ : Disjoint sB₀ sC₁ := dd _ _ _ _ (by omega)
  have dB₁C₀ : Disjoint sB₁ sC₀ := dd _ _ _ _ (by omega)
  have dB₁C₁ : Disjoint sB₁ sC₁ := dd _ _ _ _ (by omega)
  have dK := fun {s t : Finset ℕ} (h : Disjoint s t) => disjoint_copyUnion hK h
  -- `A` consists of exactly `n` parts
  have hAA : SameStrength ρ A (copyUnion K sA) := by
    have d1 : Disjoint sA {n} := by simp [sA]
    have h3 := hval d1 (by simp)
    rw [cA, copyUnion, copyUnion, Finset.singleton_biUnion, Finset.card_singleton,
      Nat.cast_one] at h3
    refine hG.sameStrength hA (hne _ nA) (h0 n) (Finset.disjoint_union_right.2 ⟨hKA n, ?_⟩) ?_
    · have := (dK d1).symm
      rwa [copyUnion, Finset.singleton_biUnion] at this
    · refine Eq.trans ?_ h3.symm
      rw [← hAE]
      have e1 := share_add ρ (hKA n) (h0 n)
      have e2 := share_add ρ hEd.1 hE
      have e3 := h1 n A hA (Finset.disjoint_union_right.2 ⟨hEd.1.symm, (hKA n).symm⟩)
      linarith
  -- the six comparisons
  have a_up : share ρ A B ≤ n / (n + q) := by
    have := share_mono (C' := copyUnion K sB₀) hB (hne _ nA) hAB (dK dAB₀) (hcu _ hKB)
      hAA.weakerEq (hq0 _ cB₀)
    rwa [hval dAB₀ (nA.mono Finset.subset_union_left), cA, cB₀] at this
  have a_lo : n / (n + (q + 1 : ℕ)) ≤ share ρ A B := by
    have := share_mono (hne _ nB₁) hA (dK dAB₁) hAB (hcu _ hKA).symm hAA.symm.weakerEq
      (hq1 _ cB₁)
    rwa [hval dAB₁ (nA.mono Finset.subset_union_left), cA, cB₁] at this
  have nBC : (B ∪ C).Nonempty := hB.mono Finset.subset_union_left
  have nAC : (A ∪ C).Nonempty := hA.mono Finset.subset_union_left
  have dA' : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  have dB' : Disjoint B (A ∪ C) := Finset.disjoint_union_right.2 ⟨hAB.symm, hBC⟩
  have a'_up : share ρ A (B ∪ C) ≤ n / (n + (q + r : ℕ)) := by
    have := share_mono (C' := copyUnion K sB₀ ∪ copyUnion K sC₀) nBC (hne _ nA) dA'
      (Finset.disjoint_union_right.2 ⟨dK dAB₀, dK dAC₀⟩)
      (Finset.disjoint_union_right.2 ⟨hcu _ hKB, hcu _ hKC⟩) hAA.weakerEq
      ((hq0 _ cB₀).union_union hG hR hB hC (dK dB₀C₀) (hcu _ hKB).symm hBC (hr0 _ cC₀))
    rwa [hun, hval (Finset.disjoint_union_right.2 ⟨dAB₀, dAC₀⟩)
      (nA.mono Finset.subset_union_left), Finset.card_union_of_disjoint dB₀C₀, cA, cB₀, cC₀] at this
  have a'_lo : n / (n + (q + 1 + (r + 1) : ℕ)) ≤ share ρ A (B ∪ C) := by
    have := share_mono (C := copyUnion K sB₁ ∪ copyUnion K sC₁)
      ((hne _ nB₁).mono Finset.subset_union_left) hA
      (Finset.disjoint_union_right.2 ⟨dK dAB₁, dK dAC₁⟩) dA'
      (Finset.disjoint_union_right.2 ⟨(hcu _ hKA).symm, (hcu _ hKA).symm⟩) hAA.symm.weakerEq
      ((hq1 _ cB₁).union_union hG hR (hne _ nB₁) (hne _ nC₁) hBC (hcu _ hKC) (dK dB₁C₁)
        (hr1 _ cC₁))
    rwa [hun, hval (Finset.disjoint_union_right.2 ⟨dAB₁, dAC₁⟩)
      (nA.mono Finset.subset_union_left), Finset.card_union_of_disjoint dB₁C₁, cA, cB₁, cC₁] at this
  have b'_up : share ρ B (A ∪ C) ≤ (q + 1 : ℕ) / ((q + 1 : ℕ) + (n + r : ℕ)) := by
    have := share_mono (C' := copyUnion K sA ∪ copyUnion K sC₀) nAC (hne _ nB₁) dB'
      (Finset.disjoint_union_right.2 ⟨(dK dAB₁).symm, dK dB₁C₀⟩)
      (Finset.disjoint_union_right.2 ⟨hcu _ hKA, hcu _ hKC⟩) (hq1 _ cB₁)
      (hAA.symm.weakerEq.union_union hG hR hA hC (dK dAC₀) (hcu _ hKA).symm hAC (hr0 _ cC₀))
    rwa [hun, hval (Finset.disjoint_union_right.2 ⟨dAB₁.symm, dB₁C₀⟩)
      (nB₁.mono Finset.subset_union_left), Finset.card_union_of_disjoint dAC₀, cA, cB₁, cC₀] at this
  have b'_lo : q / (q + (n + (r + 1) : ℕ)) ≤ share ρ B (A ∪ C) := by
    have := share_mono (C := copyUnion K sA ∪ copyUnion K sC₁)
      ((hne _ nA).mono Finset.subset_union_left) hB
      (Finset.disjoint_union_right.2 ⟨(dK dAB₀).symm, dK dB₀C₁⟩) dB'
      (Finset.disjoint_union_right.2 ⟨(hcu _ hKB).symm, (hcu _ hKB).symm⟩) (hq0 _ cB₀)
      (hAA.weakerEq.union_union hG hR (hne _ nA) (hne _ nC₁) hAC (hcu _ hKC) (dK dAC₁)
        (hr1 _ cC₁))
    rwa [hun, hval (Finset.disjoint_union_right.2 ⟨dAB₀.symm, dB₀C₁⟩)
      ((nA.mono Finset.subset_union_left).mono Finset.subset_union_right),
      Finset.card_union_of_disjoint dAC₁, cA, cB₀, cC₁] at this
  have pa := share_pos hG hR hA hB hAB
  have pa' := share_pos hG hR hA nBC dA'
  have hs := share_add ρ hAB hA
  generalize share ρ A B = a at *
  generalize share ρ A (B ∪ C) = a' at *
  generalize share ρ B (A ∪ C) = b' at *
  generalize share ρ B A = b at *
  push_cast at a_up a_lo a'_up a'_lo b'_up b'_lo
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  generalize (q : ℝ) = q at *
  generalize (r : ℝ) = r at *
  generalize (n : ℝ) = n at *
  rw [le_div_iff₀ (by positivity)] at a_up a'_up b'_up
  rw [div_le_iff₀ (by positivity)] at a_lo a'_lo b'_lo
  have f1 : q / n ≤ b / a := by
    rw [div_le_div_iff₀ hn' pa]
    nlinarith
  have f2 : b / a ≤ (q + 1) / n := by
    rw [div_le_div_iff₀ pa hn']
    nlinarith
  have f3 : b' / a' ≤ (q + 2) / n := by
    rw [div_le_div_iff₀ pa' hn']
    have g1 : (n + q + r + 1) * (b' * n) ≤ (n + q + r + 1) * ((q + 2) * a') := by
      have g2 : (q + 1) * n ≤ (q + 1) * (a' * (n + (q + 1 + (r + 1)))) :=
        mul_le_mul_of_nonneg_left a'_lo (by linarith)
      have g3 := mul_le_mul_of_nonneg_right b'_up hn'.le
      have g4 : 0 ≤ a' * (n + r) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left g1 (by positivity)
  have f4 : (q - 1) / n ≤ b' / a' := by
    rw [div_le_div_iff₀ hn' pa']
    have g1 : (n + q + r + 1) * ((q - 1) * a') ≤ (n + q + r + 1) * (b' * n) := by
      have g2 : q * (a' * (n + (q + r))) ≤ q * n := mul_le_mul_of_nonneg_left a'_up q0
      have g3 := mul_le_mul_of_nonneg_right b'_lo hn'.le
      have g4 : 0 ≤ a' * (n + r + 1) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left g1 (by positivity)
  have e1 : (q + 2) / n = q / n + 2 / n := add_div _ _ _
  have e2 : (q + 1) / n = (q - 1) / n + 2 / n := by rw [← add_div]; congr 1; ring
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 3.8, the axiom implies the Luce model** (Gul, Natenzon and Pesendorfer; Strzalecki,
p. 31), under our richness condition `IsRich`. -/
theorem theorem_3_8_sufficiency (hR : IsRich ρ) (hG : GNPIIA ρ) : ∃ w, IsLuceRep w ρ := by
  have hsing : ∀ (x : X) (C : Finset X), share ρ {x} C = ρ.P (insert x C) x := fun x C => by
    rw [share, chosenFrom, Finset.sum_singleton]
    rfl
  have hpos : Positivity ρ := by
    intro A x hx
    rcases (A.erase x).eq_empty_or_nonempty with h | h
    · have h1 : A = {x} := by
        rw [← Finset.insert_erase hx, h]
        rfl
      rw [h1, ρ.singleton]
      exact one_pos
    · have h1 := share_pos hG hR (Finset.singleton_nonempty x) h (by simp)
      rwa [hsing, Finset.insert_erase hx] at h1
  suffices h : ρ.LIIA by
    obtain ⟨w, hw⟩ := (CE.StochasticChoice.claim_7_2_luce_iff_liia ρ).2 ⟨h, hpos⟩
    exact ⟨w, (isLuceRep_iff w ρ).2 hw⟩
  intro M x hx y hy
  by_cases hxy : x = y
  · subst hxy
    ring
  rcases ((M.erase x).erase y).eq_empty_or_nonempty with h | h
  · have h1 : M = {x, y} := by
      rw [← Finset.insert_erase hx, ← Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩), h]
      rfl
    rw [h1]
  · set C := (M.erase x).erase y
    have hM : M = insert x (insert y C) := by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩), Finset.insert_erase hx]
    have hxC : x ∉ C := by simp [C]
    have hyC : y ∉ C := by simp [C]
    have h1 : share ρ {y} ({x} ∪ C) / share ρ {x} ({y} ∪ C) =
        share ρ {y} {x} / share ρ {x} {y} := by
      refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))
      refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact ratio_bound hG hR (Finset.singleton_nonempty x) (Finset.singleton_nonempty y) h
        (Finset.disjoint_singleton.2 hxy) (Finset.disjoint_singleton_left.2 hxC)
        (Finset.disjoint_singleton_left.2 hyC) hn
    simp only [hsing, ← Finset.insert_eq] at h1
    rw [Finset.insert_comm y x, ← hM, Finset.pair_comm y x,
      div_eq_div_iff (hpos _ _ hx).ne' (hpos _ _ (by simp)).ne'] at h1
    linarith

/-- **Theorem 3.8** (Gul, Natenzon and Pesendorfer; Strzalecki, p. 31), with our own richness
condition `IsRich`: for a rich stochastic choice function the axiom of Gul, Natenzon and Pesendorfer
holds iff `ρ` has a Luce representation. -/
theorem theorem_3_8 (hR : IsRich ρ) : GNPIIA ρ ↔ ∃ w, IsLuceRep w ρ :=
  ⟨theorem_3_8_sufficiency hR, fun ⟨_, hw⟩ => theorem_3_8_necessity hw⟩

omit [DecidableEq X] in
open Classical in
/-- **Rich Luce models exist**: `X = ℕ × ℝ₊₊` with `w(n, r) = r`. -/
theorem theorem_3_8_instance : ∃ ρ : SCF (ℕ × {r : ℝ // 0 < r}),
    IsLuceRep (fun x => x.2.1) ρ ∧ IsRich ρ ∧ GNPIIA ρ := by
  have hw : ∀ x : ℕ × {r : ℝ // 0 < r}, 0 < x.2.1 := fun x => x.2.2
  have hL : IsLuceRep (fun x : ℕ × {r : ℝ // 0 < r} => x.2.1)
      (CE.StochasticChoice.luceSystem _ hw) :=
    (isLuceRep_iff _ _).2 (CE.StochasticChoice.luceSystem_index _ hw)
  refine ⟨_, hL, fun A F δ hA h0 h1 => ?_, theorem_3_8_necessity hL⟩
  have hs : 0 < ∑ x ∈ A, x.2.1 := Finset.sum_pos (fun x _ => hw x) hA
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset ((A ∪ F).image Prod.fst)
  have hr : 0 < (∑ x ∈ A, x.2.1) * (1 - δ) / δ := div_pos (mul_pos hs (by linarith)) h0
  have hd : Disjoint {(n, ⟨_, hr⟩)} (A ∪ F) :=
    Finset.disjoint_singleton_left.2 fun h => hn (Finset.mem_image_of_mem Prod.fst h)
  refine ⟨{(n, ⟨_, hr⟩)}, Finset.singleton_nonempty _, hd, ?_⟩
  rw [hL.share (Finset.disjoint_union_right.1 hd).1.symm, Finset.sum_singleton]
  field_simp
  ring

omit [DecidableEq X] in
/-- **Some richness is needed in Theorem 3.8**: on two alternatives the axiom is empty, and the
choice function that always takes the second one satisfies it but has no Luce representation. -/
theorem theorem_3_8_richness_needed : ∃ ρ : SCF (Fin 2), GNPIIA ρ ∧ ¬ ∃ w, IsLuceRep w ρ := by
  refine ⟨CE.StochasticChoice.deterministicPair, fun A B C D hA hB hC hD hd h => ?_, ?_⟩
  · have key : ∀ A B C D : Finset (Fin 2), A.Nonempty → B.Nonempty → C.Nonempty →
        Disjoint (A ∪ B) (C ∪ D) → A = B := by decide
    rw [key A B C D hA hB hC hd]
  · rintro ⟨w, hw⟩
    exact CE.StochasticChoice.claim_7_2_positivity_needed.2 ⟨w, (isLuceRep_iff w _).1 hw⟩

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Additive random utility with i.i.d. shocks

Strzalecki, *Stochastic Choice Theory*, Section 3.2.1 (pp. 31-32) and Section 3.2.3 (pp. 32-33):
Definition 3.9, the Fechnerian formula (3.3), Axiom 3.12 and the example of the blue and the red bus
(Examples 3.11 and 3.13).

* "I.i.d. for every `x ≠ y`" in Definition 3.9 is read as joint independence of all shocks. This is
  what Example 3.11 uses for menus with three alternatives.
* The book derives Interchangeability for i.i.d. shocks "with positive density". A density is
  enough (`claim_3_2_interchangeability`): two independent copies of a real random variable are
  within any given distance of each other with positive probability.
* The shocks `±10`, `±1` and `0` of Example 3.13 are discrete, so they are not smooth as
  Definition 1.11 demands. They give the probabilities of the example, and so do small smooth
  perturbations of them (`example_3_13_independent`).
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω]

/-- The shocks `ε(x)`, `x ∈ X`, are independent and each has the distribution `μ`. -/
structure IIDShocks (P : Measure Ω) (μ : Measure ℝ) (ε : Ω → X → ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  indep : iIndepFun (fun x ω => ε ω x) P
  law : ∀ x, P.map (fun ω => ε ω x) = μ

/-- **Definition 3.9** (Strzalecki, p. 31): `ρ` is represented by the additive random utility
`v + ε` with i.i.d. shocks, whose common distribution is `μ`. -/
def IIDARURep (P : Measure Ω) (μ : Measure ℝ) (v : X → ℝ) (ε : Ω → X → ℝ) (ρ : SCF X) : Prop :=
  ARURep P v ε ρ ∧ IIDShocks P μ ε

theorem IIDARURep.aru {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) : ARURep P v ε ρ := h.1

theorem IIDARURep.iid {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) : IIDShocks P μ ε := h.2

/-- **Definition 3.9** (Strzalecki, p. 31): `ρ` has a representation by an additive random utility
with i.i.d. shocks. -/
def HasIIDARU (ρ : SCF X) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
  (μ : Measure ℝ) (v : X → ℝ) (ε : Ω → X → ℝ), IIDARURep P μ v ε ρ

theorem HasIIDARU.hasARU {ρ : SCF X} (h : HasIIDARU ρ) : HasARU ρ := by
  obtain ⟨Ω, m, P, μ, v, ε, h⟩ := h
  exact ⟨Ω, m, P, v, ε, h.aru⟩

/-- **Every distribution with a density defines i.i.d. additive random utility models**, for every
set `X` and every utility `v`. -/
theorem exists_iidARU (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (v : X → ℝ) :
    ∃ ρ : SCF X, IIDARURep (Measure.infinitePi fun _ : X => μ) μ v (fun e => e) ρ := by
  obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := X) μ
  obtain ⟨ρ, hρ⟩ := exists_aruRep (Measure.infinitePi fun _ : X => μ) measurable_id'
    (isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => by rwa [hlaw x]) v
  exact ⟨ρ, hρ, inferInstance, hind, hlaw⟩

/-- **I.i.d. probit** (Strzalecki, pp. 31 and 36): i.i.d. normal shocks with any positive variance
define an i.i.d. additive random utility model for every utility `v`. -/
theorem claim_3_2_probit {s : NNReal} (hs : s ≠ 0) (v : X → ℝ) :
    ∃ ρ : SCF X, IIDARURep (Measure.infinitePi fun _ : X => gaussianReal 0 s) (gaussianReal 0 s) v
      (fun e => e) ρ :=
  exists_iidARU _ (gaussianReal_absolutelyContinuous 0 hs) v

/-- **Logit is an i.i.d. additive random utility model** (Strzalecki, p. 31). -/
theorem claim_3_2_logit {lam : ℝ} {v : X → ℝ} {ρ : SCF X} (h : HasLogit lam v ρ) :
    HasIIDARU ρ := by
  obtain ⟨Ω, m, P, ε, h, hG⟩ := h
  have := h.ru.isProb
  have hm := fun x => measurable_pi_iff.1 h.measurable x
  by_cases hlam : lam = 0
  · subst hlam
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · exact ⟨Ω, m, P, Measure.dirac 0, v, _, h, inferInstance,
        hG.1.comp (fun _ t => 0 * t) fun _ => by fun_prop, fun x => (hX.false x).elim⟩
    · refine ⟨Ω, m, P, P.map fun ω => 0 * ε ω x, v, _, h,
        inferInstance,
        hG.1.comp (fun _ t => 0 * t) fun _ => by fun_prop, fun y => by simp only [zero_mul]⟩
  have hε : ∀ x, Measurable fun ω => ε ω x := fun x => by
    have h1 := (hm x).const_mul lam⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hlam, one_mul] using h1
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  refine ⟨Ω, m, P, (CE.StochasticChoice.gumbelMeasure 1).map fun t => lam * t, v, _, h,
    inferInstance,
    hG.1.comp (fun _ t => lam * t) fun _ => by fun_prop, fun x => ?_⟩
  rw [← map_eq_gumbel (hε x) (hG.2 x), Measure.map_map (by fun_prop) (hε x)]
  rfl

/-! ### The distribution of the difference of two shocks -/

/-- The distribution function `F` of the difference `ε(y) - ε(x)` of two independent shocks with
distribution `μ`. -/
noncomputable def differenceCDF (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (μ.prod μ).real {p | p.2 - p.1 ≤ t}

theorem measurableSet_difference (t : ℝ) : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ≤ t} :=
  measurableSet_le (by fun_prop) measurable_const

theorem differenceCDF_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Monotone (differenceCDF μ) := fun _ _ h =>
  measureReal_mono fun p (hp : p.2 - p.1 ≤ _) => (le_trans hp h : p.2 - p.1 ≤ _)

/-- For a distribution with a density the difference of the shocks has no atoms. -/
theorem measure_difference_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (t : ℝ) :
    (μ.prod μ) {p | p.2 - p.1 = t} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 = t} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [Measure.measure_prod_null hm]
  refine Eventually.of_forall fun a => ?_
  have h1 : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.2 - p.1 = t} = {a + t} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  dsimp only
  rw [h1]
  exact hμ (by simp)

/-- **The difference of the shocks is symmetric** (Strzalecki, p. 32): `F(-t) = 1 - F(t)`. -/
theorem claim_3_2_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (t : ℝ) :
    differenceCDF μ (-t) = 1 - differenceCDF μ t := by
  have h1 : (μ.prod μ).real {p | p.2 - p.1 ≤ -t} = (μ.prod μ).real {p | t ≤ p.2 - p.1} := by
    conv_lhs => rw [← Measure.prod_swap]
    rw [map_measureReal_apply measurable_swap (measurableSet_difference (-t))]
    congr 1
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    constructor <;> intro h <;> linarith
  have h2 : (μ.prod μ).real {p | t ≤ p.2 - p.1} = (μ.prod μ).real {p | p.2 - p.1 ≤ t}ᶜ := by
    refine measureReal_congr ?_
    have h3 : ∀ᵐ p ∂(μ.prod μ), p.2 - p.1 ≠ t := by
      rw [ae_iff]
      simpa only [not_not, ne_eq] using measure_difference_eq hμ t
    refine Filter.eventuallyEqSet_iff.2 (h3.mono fun p hp => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h hp.symm, le_of_lt⟩
  rw [differenceCDF, h1, h2, probReal_compl_eq_one_sub (measurableSet_difference t), differenceCDF]

theorem differenceCDF_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    differenceCDF μ 0 = 1 / 2 := by
  have h := claim_3_2_symmetric hμ 0
  rw [neg_zero] at h
  linarith

/-- **Two independent copies of a random variable are close to each other with positive
probability**, whatever the distribution is. -/
theorem difference_small_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d) :
    0 < (μ.prod μ).real {p | |p.2 - p.1| < d} := by
  have h1 : ∃ k : ℤ, μ {r : ℝ | ⌊r / d⌋ = k} ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := measure_iUnion_null h
    have h3 : (⋃ k : ℤ, {r : ℝ | ⌊r / d⌋ = k}) = Set.univ :=
      Set.eq_univ_of_forall fun r => Set.mem_iUnion.2 ⟨_, rfl⟩
    rw [h3, measure_univ] at h2
    exact one_ne_zero h2
  obtain ⟨k, hk⟩ := h1
  have h2 : {r : ℝ | ⌊r / d⌋ = k} ×ˢ {r : ℝ | ⌊r / d⌋ = k} ⊆ {p : ℝ × ℝ | |p.2 - p.1| < d} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor (hb.trans ha.symm : ⌊b / d⌋ = ⌊a / d⌋)
    rwa [← sub_div, abs_div, abs_of_pos hd, div_lt_one hd] at h3
  have h3 := measure_mono (μ := μ.prod μ) h2
  rw [Measure.prod_prod] at h3
  exact ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hk hk)) h3)) (measure_ne_top _ _)

/-- **`F(t) = 1/2` only for `t = 0`.** -/
theorem differenceCDF_eq_half {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {t : ℝ} :
    differenceCDF μ t = 1 / 2 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ differenceCDF_zero hμ⟩
  by_contra ht
  have h1 : differenceCDF μ |t| = 1 / 2 := by
    rcases abs_choice t with h2 | h2 <;> rw [h2]
    · exact h
    · rw [claim_3_2_symmetric hμ, h]
      norm_num
  have h2 : differenceCDF μ (-|t|) = 1 / 2 := by
    rw [claim_3_2_symmetric hμ, h1]
    norm_num
  have h3 := difference_small_pos μ (abs_pos.2 ht)
  have h4 : (μ.prod μ).real {p | |p.2 - p.1| < |t|} ≤
      (μ.prod μ).real ({p | p.2 - p.1 ≤ |t|} \ {p | p.2 - p.1 ≤ -|t|}) :=
    measureReal_mono fun p hp => ⟨(show p.2 - p.1 ≤ |t| from (abs_lt.1 hp).2.le),
      fun h' : p.2 - p.1 ≤ -|t| => absurd (abs_lt.1 hp).1 (not_lt.2 h')⟩
  have hsub : {p : ℝ × ℝ | p.2 - p.1 ≤ -|t|} ⊆ {p | p.2 - p.1 ≤ |t|} :=
    fun p (hp : p.2 - p.1 ≤ -|t|) => le_trans hp (neg_le_self (abs_nonneg t))
  rw [measureReal_sdiff hsub (measurableSet_difference _)] at h4
  unfold differenceCDF at h1 h2
  linarith

/-! ### Choices from pairs -/

/-- The distribution of the shocks has a density. -/
theorem IIDARURep.law_absolutelyContinuous {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ}
    {ε : Ω → X → ℝ} {ρ : SCF X} (h : IIDARURep P μ v ε ρ) (x : X) : μ ≪ volume := by
  have h1 := h.aru.smooth {x}
  let i : ({x} : Finset X) := ⟨x, Finset.mem_singleton_self x⟩
  have hm : Measurable fun ω (y : ({x} : Finset X)) => ε ω y :=
    measurable_pi_iff.2 fun y => measurable_pi_iff.1 h.aru.measurable y
  have h2 := (h1.map (measurable_pi_apply i)).trans
    (Measure.quasiMeasurePreserving_eval (fun _ => volume) i).absolutelyContinuous
  rw [Measure.map_map (measurable_pi_apply i) hm] at h2
  rw [← h.iid.law x]
  exact h2

/-- **Equation (3.3)** (Strzalecki, p. 32): `ρ(x, y) = F(v(x) - v(y))`, where `F` is the
distribution function of the difference of two shocks; `F` is the same for all pairs. -/
theorem equation_3_3 {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) (x y : X) : ρ.binary x y = differenceCDF μ (v x - v y) := by
  classical
  have := h.iid.isProb
  have := h.aru.ru.isProb
  by_cases hxy : x = y
  · subst hxy
    rw [SCF.binary_self, sub_self, differenceCDF_zero (h.law_absolutelyContinuous x)]
  have hε := fun x => measurable_pi_iff.1 h.aru.measurable x
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hε x).aemeasurable (hε y).aemeasurable).1
    (h.iid.indep.indepFun hxy)
  rw [h.iid.law x, h.iid.law y] at h1
  rw [SCF.binary_of_ne ρ hxy, h.aru.ru.prob_eq _ x (Finset.mem_insert_self x {y}), differenceCDF,
    ← h1, map_measureReal_apply ((hε x).prodMk (hε y)) (measurableSet_difference _)]
  congr 1
  ext ω
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, le_refl, true_and, Set.mem_preimage]
  constructor <;> intro h <;> linarith

/-- **In an i.i.d. model `x` and `y` are chosen equally often from `{x, y}` only if `v(x) = v(y)`**
(Strzalecki, p. 33: "all three modes of transportation must be indifferent in terms of `v`"). -/
theorem claim_3_2_half {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) (x y : X) : ρ.binary x y = 1 / 2 ↔ v x = v y := by
  have := h.iid.isProb
  rw [equation_3_3 h, differenceCDF_eq_half (h.law_absolutelyContinuous x), sub_eq_zero]

/-- **Axiom 3.12, Interchangeability** (Strzalecki, p. 33): if `ρ(x, y) = 1/2`, then
`ρ(x, z) = ρ(y, z)` for all `z ≠ x, y`. -/
def Interchangeability (ρ : SCF X) : Prop :=
  ∀ x y z : X, z ≠ x → z ≠ y → ρ.binary x y = 1 / 2 → ρ.binary x z = ρ.binary y z

/-- **I.i.d. additive random utility satisfies Interchangeability** (Strzalecki, p. 33). The book
assumes a positive density; any density will do. -/
theorem claim_3_2_interchangeability {ρ : SCF X} (h : HasIIDARU ρ) : Interchangeability ρ := by
  obtain ⟨Ω, m, P, μ, v, ε, h⟩ := h
  intro x y z _ _ hxy
  rw [equation_3_3 h, equation_3_3 h, (claim_3_2_half h x y).1 hxy]

/-! ### Example 3.11 -/

/-- With i.i.d. shocks and equal utilities all alternatives of the menu have the same
probability. -/
theorem IIDARURep.uniform {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) {A : Finset X} {c : ℝ} (hv : ∀ x ∈ A, v x = c) {x : X}
    (hx : x ∈ A) : ρ.P A x = 1 / A.card := by
  classical
  have := h.iid.isProb
  have h1 : ∀ y ∈ A, ρ.P A y = ∫ t, μ.real (Set.Iic t) ^ (A.card - 1) ∂μ := by
    intro y hy
    rw [h.aru.ru.prob_eq A y hy]
    refine (CE.StochasticChoice.weak_choice_eq_integral h.iid.indep
      (fun x => measurable_pi_iff.1 h.aru.measurable x) h.iid.law v A y).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← Finset.card_erase_of_mem hy, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [hv y hy, hv z (Finset.mem_of_mem_erase hz), sub_self, zero_add]
  have h2 := ρ.sum_eq_one A ⟨x, hx⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← h1 x hx] at h2
  have h3 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hx)
  rw [eq_div_iff h3, mul_comm]
  exact h2

/-- **I.i.d. models with fifty-fifty choices from pairs choose uniformly**: if `t` is chosen with
probability one half against every other element of `A`, then every element of `A` is chosen from
`A` with probability `1 / |A|`. -/
theorem claim_3_2_equal_shares {ρ : SCF X} (h : HasIIDARU ρ) {A : Finset X} {t : X}
    (h2 : ∀ x ∈ A, ρ.binary t x = 1 / 2) {x : X} (hx : x ∈ A) : ρ.P A x = 1 / A.card := by
  obtain ⟨Ω, m, P, μ, v, ε, h⟩ := h
  exact h.uniform (c := v t) (fun y hy => ((claim_3_2_half h t y).1 (h2 y hy)).symm) hx

/-- **Example 3.11, the blue bus and the red bus** (Strzalecki, p. 32): if an i.i.d. additive random
utility model has `ρ(t, bb) = ρ(t, rb) = 1/2`, then `v(t) = v(bb) = v(rb)` in every i.i.d.
representation, also `ρ(bb, rb) = 1/2`, and the train is chosen from all three with probability
`1/3`. -/
theorem example_3_11 [DecidableEq X] {ρ : SCF X} (h : HasIIDARU ρ) {t bb rb : X} (h1 : t ≠ bb)
    (h2 : t ≠ rb) (h3 : bb ≠ rb) (hb : ρ.P {t, bb} t = 1 / 2) (hr : ρ.P {t, rb} t = 1 / 2) :
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (μ : Measure ℝ) (v : X → ℝ)
      (ε : Ω → X → ℝ), IIDARURep P μ v ε ρ → v t = v bb ∧ v t = v rb) ∧
      ρ.P {bb, rb} bb = 1 / 2 ∧ ρ.P {t, bb, rb} t = 1 / 3 := by
  rw [← SCF.binary_of_ne ρ h1] at hb
  rw [← SCF.binary_of_ne ρ h2] at hr
  refine ⟨fun Ω m P μ v ε h => ⟨(claim_3_2_half h t bb).1 hb, (claim_3_2_half h t rb).1 hr⟩, ?_, ?_⟩
  · obtain ⟨Ω, m, P, μ, v, ε, h⟩ := h
    rw [← SCF.binary_of_ne ρ h3, claim_3_2_half h, ← (claim_3_2_half h t bb).1 hb]
    exact (claim_3_2_half h t rb).1 hr
  · have hc : ({t, bb, rb} : Finset X).card = 3 :=
      Finset.card_eq_three.2 ⟨t, bb, rb, h1, h2, h3, rfl⟩
    rw [claim_3_2_equal_shares h (t := t) (fun x hx => ?_) (Finset.mem_insert_self t _), hc]
    · norm_num
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact SCF.binary_self ρ x
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact Finset.mem_singleton.1 hx ▸ hr

/-- **`n` colours of buses** (Strzalecki, p. 33): with buses `b(0), b(1), …`, each chosen with
probability one half against the train, an i.i.d. model gives the train the share `1/(n + 1)` when
there are `n` buses, and this goes to zero. -/
theorem claim_3_2_many_buses [DecidableEq X] {ρ : SCF X} (h : HasIIDARU ρ) {t : X} {b : ℕ → X}
    (hb : Function.Injective b) (ht : ∀ n, b n ≠ t) (h2 : ∀ n, ρ.P {t, b n} t = 1 / 2) :
    (∀ n, ρ.P (insert t ((Finset.range n).image b)) t = 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => ρ.P (insert t ((Finset.range n).image b)) t) atTop (𝓝 0) := by
  have h3 : ∀ n, ρ.P (insert t ((Finset.range n).image b)) t = 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : t ∉ (Finset.range n).image b := fun hm => by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hm
      exact ht k hk
    rw [claim_3_2_equal_shares h (t := t) (fun x hx => ?_) (Finset.mem_insert_self t _),
      Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hb, Finset.card_range,
      Nat.cast_add, Nat.cast_one]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact SCF.binary_self ρ x
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      rw [SCF.binary_of_ne ρ (ht k).symm, h2]
  refine ⟨h3, ?_⟩
  simp only [h3]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The hypotheses of Example 3.11 and of `claim_3_2_many_buses` hold in logit with `v = 0`. -/
theorem claim_3_2_buses_instance : ∃ ρ : SCF (Option ℕ), HasIIDARU ρ ∧
    ∀ n : ℕ, ρ.P {none, some n} none = 1 / 2 := by
  obtain ⟨ρ, hρ⟩ := claim_3_1_logit_exists one_pos (fun _ : Option ℕ => (0 : ℝ))
  refine ⟨ρ, claim_3_2_logit hρ, fun n => ?_⟩
  rw [theorem_3_1 hρ (Finset.mem_insert_self _ _), Finset.sum_pair (by simp)]
  norm_num

/-! ### Example 3.13 -/

/-- The four strict preferences of **Example 3.13** (Strzalecki, p. 33) on `{t, bb, rb} =
{0, 1, 2}`: `t ≻ bb ≻ rb`, `t ≻ rb ≻ bb`, `bb ≻ rb ≻ t` and `rb ≻ bb ≻ t`. -/
def busOrder : Fin 4 → CE.StochasticChoice.StrictUtility (Fin 3) :=
  ![Equiv.swap 0 2, (finRotate 3).symm, Equiv.swap 1 2, Equiv.refl _]

/-- The distribution of **Example 3.13**: weight `1/4` for each of the four orders. -/
noncomputable def busLaw : CE.StochasticChoice.StrictUtility (Fin 3) → ℝ :=
  mixPreference (fun _ => 1 / 4) busOrder

theorem busOrder_spec :
    (busOrder 0 2 < busOrder 0 1 ∧ busOrder 0 1 < busOrder 0 0) ∧
    (busOrder 1 1 < busOrder 1 2 ∧ busOrder 1 2 < busOrder 1 0) ∧
    (busOrder 2 0 < busOrder 2 2 ∧ busOrder 2 2 < busOrder 2 1) ∧
    (busOrder 3 0 < busOrder 3 1 ∧ busOrder 3 1 < busOrder 3 2) := by decide

/-- The choice probabilities that are wanted in the bus example (Strzalecki, p. 33): fifty-fifty
from every pair, `1/2` for the train and `1/4` for each of the buses from all three. -/
def BusShares (ρ : SCF (Fin 3)) : Prop :=
  ρ.P {0, 1} 0 = 1 / 2 ∧ ρ.P {0, 2} 0 = 1 / 2 ∧ ρ.P {1, 2} 1 = 1 / 2 ∧
    ρ.P {0, 1, 2} 0 = 1 / 2 ∧ ρ.P {0, 1, 2} 1 = 1 / 4 ∧ ρ.P {0, 1, 2} 2 = 1 / 4

/-- **Example 3.13** (Strzalecki, p. 33): the distribution over the four orders represents a
stochastic choice function with the desired probabilities; it is a random utility model and an
additive random utility model. -/
theorem example_3_13 : ∃ ρ : SCF (Fin 3), PreferenceRep busLaw ρ ∧ BusShares ρ ∧ HasRU ρ ∧
    HasARU ρ := by
  have hd : CE.StochasticChoice.IsPreferenceDistribution busLaw :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have hr := CE.StochasticChoice.inducedSystem_rationalizes busLaw hd
  have hP : ∀ A : Finset (Fin 3), ∀ x ∈ A, (CE.StochasticChoice.inducedSystem busLaw hd).P A x =
      ∑ i with ∀ y ∈ A, busOrder i y ≤ busOrder i x, (1 / 4 : ℝ) := by
    intro A x hx
    refine (hr.2 A trivial x hx).trans ?_
    convert sum_mixPreference (fun _ => (1 / 4 : ℝ)) busOrder fun o => ∀ y ∈ A, o y ≤ o x
    rfl
  have key : ∀ (A : Finset (Fin 3)) (x : Fin 3) (k : ℕ), x ∈ A →
      (Finset.univ.filter fun i : Fin 4 => ∀ y ∈ A, busOrder i y ≤ busOrder i x).card = k →
        (CE.StochasticChoice.inducedSystem busLaw hd).P A x = k * (1 / 4) := by
    intro A x k hx hk
    rw [hP A x hx, Finset.sum_const, hk, nsmul_eq_mul]
  have hru := (hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩
  refine ⟨_, hr, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hru, (proposition_1_12 _).1 hru⟩
  · rw [key _ _ 2 (by decide) (by decide)]; norm_num
  · rw [key _ _ 2 (by decide) (by decide)]; norm_num
  · rw [key _ _ 2 (by decide) (by decide)]; norm_num
  · rw [key _ _ 2 (by decide) (by decide)]; norm_num
  · rw [key _ _ 1 (by decide) (by decide)]; norm_num
  · rw [key _ _ 1 (by decide) (by decide)]; norm_num

/-- **The desired probabilities are not those of an i.i.d. model** (Strzalecki, p. 33). -/
theorem claim_3_2_paradox {ρ : SCF (Fin 3)} (h : BusShares ρ) : ¬ HasIIDARU ρ := fun hi => by
  have h1 := (example_3_11 hi (t := 0) (bb := 1) (rb := 2) (by decide) (by decide) (by decide)
    h.1 h.2.1).2.2
  rw [h.2.2.2.1] at h1
  norm_num at h1

/-- The distribution that is `κ(a)` or `κ(-a)` with equal probabilities. -/
noncomputable def splitLaw (κ : ℝ → Measure ℝ) (a : ℝ) : Measure ℝ :=
  (2⁻¹ : ENNReal) • κ a + (2⁻¹ : ENNReal) • κ (-a)

theorem isProbabilityMeasure_splitLaw {κ : ℝ → Measure ℝ} (h : ∀ a, IsProbabilityMeasure (κ a))
    (a : ℝ) : IsProbabilityMeasure (splitLaw κ a) :=
  ⟨by simp [splitLaw, ENNReal.inv_two_add_inv_two]⟩

theorem ae_splitLaw {κ : ℝ → Measure ℝ} (h : ∀ a, ∀ᵐ r ∂κ a, |r - a| ≤ 1 / 4) {a : ℝ}
    (ha : 0 ≤ a) : ∀ᵐ r ∂splitLaw κ a, a - 1 / 4 ≤ |r| ∧ |r| ≤ a + 1 / 4 := by
  rw [splitLaw, ae_add_measure_iff]
  constructor
  · refine Measure.ae_smul_measure ((h a).mono fun r hr => ?_) _
    have h1 := abs_le.1 hr
    exact ⟨le_trans (by linarith) (le_abs_self r), abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine Measure.ae_smul_measure ((h (-a)).mono fun r hr => ?_) _
    have h1 := abs_le.1 hr
    exact ⟨le_trans (by linarith) (neg_le_abs r), abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem splitLaw_pos {κ : ℝ → Measure ℝ} (hp : ∀ a, IsProbabilityMeasure (κ a))
    (h : ∀ a, ∀ᵐ r ∂κ a, |r - a| ≤ 1 / 4) {a : ℝ} (ha : 1 ≤ a) :
    (splitLaw κ a).real (Set.Ioi 0) = 1 / 2 := by
  have h1 : κ a (Set.Ioi 0) = 1 := by
    refine (prob_compl_eq_zero_iff measurableSet_Ioi).1 ?_
    refine measure_mono_null (t := {r | ¬ |r - a| ≤ 1 / 4}) (fun r hr hr' => ?_) (ae_iff.1 (h a))
    have h1 := abs_le.1 hr'
    exact hr (Set.mem_Ioi.2 (by linarith))
  have h2 : κ (-a) (Set.Ioi 0) = 0 := by
    refine measure_mono_null (t := {r | ¬ |r - -a| ≤ 1 / 4}) (fun r hr hr' => ?_)
      (ae_iff.1 (h (-a)))
    have h1 := abs_le.1 hr'
    have h3 := Set.mem_Ioi.1 hr
    linarith
  rw [measureReal_def, splitLaw]
  simp [h1, h2]

/-- **Example 3.13 with independent shocks that are not identically distributed** (Strzalecki,
p. 33; Christopher Turansick). Let `v = 0` and let `ε_t`, `ε_bb` and `ε_rb` be independent, where
`ε_t` is close to `±10` with equal probabilities, `ε_bb` is close to `±1` with equal probabilities
and `ε_rb` is close to `0`. Then the choice probabilities are the desired ones. -/
theorem claim_3_2_independent {κ : ℝ → Measure ℝ} (hp : ∀ a, IsProbabilityMeasure (κ a))
    (h : ∀ a, ∀ᵐ r ∂κ a, |r - a| ≤ 1 / 4) : ∃ ρ : SCF (Fin 3),
      RURep (Measure.infinitePi fun x => splitLaw κ (![10, 1, 0] x))
        (fun (e : Fin 3 → ℝ) x => 0 + e x) ρ ∧ BusShares ρ := by
  have hq := isProbabilityMeasure_splitLaw hp
  let m : Fin 3 → Measure ℝ := fun x => splitLaw κ (![10, 1, 0] x)
  have hm : ∀ x, IsProbabilityMeasure (m x) := fun x => hq _
  let P : Measure (Fin 3 → ℝ) := Measure.infinitePi m
  have hlaw : ∀ x, P.map (fun e => e x) = m x := fun x => Measure.infinitePi_map_eval m x
  have hind : iIndepFun (fun (x : Fin 3) (e : Fin 3 → ℝ) => e x) P :=
    iIndepFun_infinitePi (P := m) (X := fun _ => id) fun _ => measurable_id
  have hcoord : ∀ (x : Fin 3) (q : ℝ → Prop), (∀ᵐ r ∂m x, q r) → ∀ᵐ e ∂P, q (e x) :=
    fun x q hq => ae_of_ae_map (measurable_pi_apply x).aemeasurable (by rwa [hlaw x])
  have hs : ∀ᵐ e ∂P, |e 2| < |e 1| ∧ |e 1| < |e 0| := by
    filter_upwards [hcoord 0 _ (ae_splitLaw h (a := 10) (by norm_num)),
      hcoord 1 _ (ae_splitLaw h (a := 1) (by norm_num)),
      hcoord 2 _ (ae_splitLaw h (a := 0) le_rfl)] with e h0 h1 h2
    constructor <;> linarith [h0.1, h1.1, h1.2, h2.2]
  have hhalf : ∀ x : Fin 3, x ≠ 2 → P.real {e | 0 < e x} = 1 / 2 := by
    intro x hx
    have h1 := map_measureReal_apply (μ := P) (measurable_pi_apply x) (measurableSet_Ioi (a := 0))
    rw [hlaw x] at h1
    refine h1.symm.trans ?_
    fin_cases x
    · exact splitLaw_pos hp h (by norm_num)
    · exact splitLaw_pos hp h le_rfl
    · exact absurd rfl hx
  have hquart : P.real {e | ¬ 0 < e 0 ∧ 0 < e 1} = 1 / 4 := by
    have h1 := (hind.indepFun (show (0 : Fin 3) ≠ 1 by decide)).measure_inter_preimage_eq_mul
      (Set.Ioi 0)ᶜ (Set.Ioi 0) measurableSet_Ioi.compl measurableSet_Ioi
    have h2 : P.real {e | 0 < e 0}ᶜ = 1 / 2 := by
      rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_const (measurable_pi_apply 0)),
        hhalf 0 (by decide)]
      norm_num
    have h3 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul] at h3
    refine h3.trans ((congrArg₂ (· * ·) h2 (hhalf 1 (by decide))).trans ?_)
    norm_num
  have hU : Measurable fun (e : Fin 3 → ℝ) x => 0 + e x := by fun_prop
  have hprop : IsProper P fun (e : Fin 3 → ℝ) x => 0 + e x := by
    refine isProper_iff.2 fun x y hxy => hs.mono fun e he heq => ?_
    simp only [zero_add] at heq
    fin_cases x <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq hxy
    · exact hxy rfl
    · rw [heq] at he; exact lt_irrefl _ he.2
    · rw [heq] at he; exact lt_asymm he.1 he.2
    · rw [heq] at he; exact lt_irrefl _ he.2
    · exact hxy rfl
    · rw [heq] at he; exact lt_irrefl _ he.1
    · rw [heq] at he; exact lt_asymm he.1 he.2
    · rw [heq] at he; exact lt_irrefl _ he.1
    · exact hxy rfl
  refine ⟨scfOfProper P _ hU hprop, ruRep_scfOfProper P _ hU hprop, ?_⟩
  have key : ∀ (A : Finset (Fin 3)) (x : Fin 3) (q : (Fin 3 → ℝ) → Prop) (c : ℝ), x ∈ A →
      P.real {e | q e} = c → (∀ e : Fin 3 → ℝ, |e 2| < |e 1| → |e 1| < |e 0| →
        ((∀ y ∈ A, e y ≤ e x) ↔ q e)) → (scfOfProper P _ hU hprop).P A x = c := by
    intro A x q c hx hc hq
    rw [(ruRep_scfOfProper P _ hU hprop).prob_eq A x hx, ← hc]
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hs.mono fun e he => ?_))
    simp only [argmaxEvent, zero_add, Set.mem_ofPred_eq]
    exact hq e he.1 he.2
  have h5 : (scfOfProper P _ hU hprop).P {0, 1, 2} 0 = 1 / 2 := by
    refine key _ _ (fun e => 0 < e 0) _ (by decide) (hhalf 0 (by decide)) fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨-, h3, -⟩
      by_contra h4
      rw [abs_of_nonpos (not_lt.1 h4)] at h2
      linarith [neg_le_abs (e 1)]
    · intro h3
      rw [abs_of_pos h3] at h2
      exact ⟨le_rfl, by linarith [le_abs_self (e 1)], by linarith [le_abs_self (e 2)]⟩
  have h6 : (scfOfProper P _ hU hprop).P {0, 1, 2} 1 = 1 / 4 := by
    refine key _ _ (fun e => ¬ 0 < e 0 ∧ 0 < e 1) _ (by decide) hquart fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨h3, -, h4⟩
      refine ⟨fun h5 => ?_, ?_⟩
      · rw [abs_of_pos h5] at h2
        linarith [le_abs_self (e 1)]
      · by_contra h5
        rw [abs_of_nonpos (not_lt.1 h5)] at h1
        linarith [neg_le_abs (e 2)]
    · rintro ⟨h3, h4⟩
      rw [abs_of_nonpos (not_lt.1 h3), abs_of_pos h4] at h2
      rw [abs_of_pos h4] at h1
      exact ⟨by linarith, le_rfl, by linarith [le_abs_self (e 2)]⟩
  refine ⟨?_, ?_, ?_, h5, h6, ?_⟩
  · refine key _ _ (fun e => 0 < e 0) _ (by decide) (hhalf 0 (by decide)) fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨-, h3⟩
      by_contra h4
      rw [abs_of_nonpos (not_lt.1 h4)] at h2
      linarith [neg_le_abs (e 1)]
    · intro h3
      rw [abs_of_pos h3] at h2
      exact ⟨le_rfl, by linarith [le_abs_self (e 1)]⟩
  · refine key _ _ (fun e => 0 < e 0) _ (by decide) (hhalf 0 (by decide)) fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨-, h3⟩
      by_contra h4
      rw [abs_of_nonpos (not_lt.1 h4)] at h2
      linarith [neg_le_abs (e 2)]
    · intro h3
      rw [abs_of_pos h3] at h2
      exact ⟨le_rfl, by linarith [le_abs_self (e 2)]⟩
  · refine key _ _ (fun e => 0 < e 1) _ (by decide) (hhalf 1 (by decide)) fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨-, h3⟩
      by_contra h4
      rw [abs_of_nonpos (not_lt.1 h4)] at h1
      linarith [neg_le_abs (e 2)]
    · intro h3
      rw [abs_of_pos h3] at h1
      exact ⟨le_rfl, by linarith [le_abs_self (e 2)]⟩
  · have h7 := (scfOfProper P _ hU hprop).sum_eq_one {0, 1, 2} ⟨0, by decide⟩
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), h5, h6] at h7
    linarith

/-- **Example 3.13, the shocks of the book** (Strzalecki, p. 33): `v = 0`, `ε_t = ±10`,
`ε_bb = ±1` with equal probabilities and `ε_rb = 0`, independent. They give the desired
probabilities; they are discrete, so this is random utility but not additive random utility in the
sense of Definition 1.11. -/
theorem example_3_13_printed : ∃ ρ : SCF (Fin 3),
    RURep (Measure.infinitePi fun x => splitLaw Measure.dirac (![10, 1, 0] x))
      (fun (e : Fin 3 → ℝ) x => 0 + e x) ρ ∧ BusShares ρ :=
  claim_3_2_independent (fun _ => inferInstance) fun a => by
    rw [ae_dirac_eq]
    exact (by norm_num : |a - a| ≤ 1 / 4)

/-- The uniform distribution on `[a - 1/4, a + 1/4]`. -/
noncomputable def bandLaw (a : ℝ) : Measure ℝ :=
  (2 : ENNReal) • volume.restrict (Set.Icc (a - 1 / 4) (a + 1 / 4))

theorem isProbabilityMeasure_bandLaw (a : ℝ) : IsProbabilityMeasure (bandLaw a) := by
  refine ⟨?_⟩
  rw [bandLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show a + 1 / 4 - (a - 1 / 4) = 2⁻¹ by ring, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **Example 3.13 with smooth independent shocks**: an additive random utility model in the sense
of Definition 1.11 with `v = 0` and independent shocks that has the desired probabilities. By
`claim_3_2_paradox` the shocks cannot be identically distributed. -/
theorem example_3_13_independent : ∃ (ρ : SCF (Fin 3)) (P : Measure (Fin 3 → ℝ)),
    ARURep P (fun _ => 0) (fun e => e) ρ ∧ iIndepFun (fun (x : Fin 3) (e : Fin 3 → ℝ) => e x) P ∧
      BusShares ρ := by
  have hp := isProbabilityMeasure_bandLaw
  have hq := isProbabilityMeasure_splitLaw hp
  obtain ⟨ρ, hρ, hb⟩ := claim_3_2_independent hp fun a => by
    refine Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_) _
    exact abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hind : iIndepFun (fun (x : Fin 3) (e : Fin 3 → ℝ) => e x)
      (Measure.infinitePi fun x => splitLaw bandLaw (![10, 1, 0] x)) :=
    iIndepFun_infinitePi (P := fun x => splitLaw bandLaw (![10, 1, 0] x)) (X := fun _ => id)
      fun _ => measurable_id
  refine ⟨ρ, _, ⟨hρ, isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => ?_⟩,
    hind, hb⟩
  rw [Measure.infinitePi_map_eval (fun x => splitLaw bandLaw (![10, 1, 0] x)) x]
  have hb : ∀ a, bandLaw a ≪ volume := fun a =>
    Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
  exact (hb _).smul_left _ |>.add_left ((hb _).smul_left _)

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixed logit

Strzalecki, *Stochastic Choice Theory*, Section 3.3 (pp. 33-34) and Figure 3.2 (p. 36).

* Definition 3.14; every mixed logit is a random utility model, and an additive one
  (`claim_3_3_ru`), with the utility `v(x) + ε(x)`, where `v` is random.
* **Proposition 3.15**: the mixed logits are dense in random utility. The proof covers every set
  `X`, and every i.i.d. shock with a density in place of the TIEV shock
  (`proposition_3_15_general`), as the book claims after the proposition.
* On a finite set random utility is the closure of mixed logit (Figure 3.2, `claim_3_5_closure`).
* The random function `v` need not be a random utility representation of the mixed logit
  (`claim_3_3_not_ru`), but it can be one (`claim_3_3_not_ru_printed_false`).
* Finite mixture models: the mixtures of the deterministic choice functions with Sen's `α` are the
  random utility models on a finite set; random utility is closed under mixtures, logit and i.i.d.
  additive random utility are not.
* The bus example: mixed logits come as close to the desired probabilities as one likes, but cannot
  reach them, because every mixed logit is strictly regular.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-! ### The definition -/

theorem measurable_softmax (A : Finset X) (x : X) : Measurable fun v : X → ℝ => softmax v A x := by
  unfold softmax
  exact ((measurable_pi_apply x).exp).div (Finset.measurable_fun_sum _ fun y _ =>
    (measurable_pi_apply y).exp)

/-- **Definition 3.14** (Strzalecki, pp. 33-34): `ρ` is the **mixed logit** with the distribution
`α` over the functions `v`: `ρ(x, A) = ∫ e^{v(x)} / ∑_{y ∈ A} e^{v(y)} α(dv)`. -/
structure MixedLogitRep (α : Measure (X → ℝ)) (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure α
  eq_integral : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∫ v, softmax v A x ∂α

/-- **Definition 3.14** (Strzalecki, p. 33): `ρ` has a mixed logit representation. -/
def HasMixedLogit (ρ : SCF X) : Prop := ∃ α : Measure (X → ℝ), MixedLogitRep α ρ

/-- The choice probabilities of the utility `v + ε` with i.i.d. shocks with distribution `μ`. -/
noncomputable def shockProb (μ : Measure ℝ) (v : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  (Measure.infinitePi fun _ : X => μ).real (argmaxEvent (fun e x => v x + e x) A x)

/-- The **mixed i.i.d. model** with shock distribution `μ`: an average of the i.i.d. additive random
utility models `v + ε`, with the distribution `α` over the functions `v`. -/
structure MixedShockRep (μ : Measure ℝ) (α : Measure (X → ℝ)) (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure α
  eq_integral : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∫ v, shockProb μ v A x ∂α

theorem shockProb_gumbel (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    shockProb (CE.StochasticChoice.gumbelMeasure 1) v A x = softmax v A x := by
  have h := (isIIDGumbel_gumbelNoise X).real_argmaxEvent (fun x => measurable_pi_apply x) one_pos v
    hx
  simp only [one_mul, div_one] at h
  exact h

/-- Mixed logit is the mixed i.i.d. model with TIEV shocks. -/
theorem mixedLogitRep_iff (α : Measure (X → ℝ)) (ρ : SCF X) :
    MixedLogitRep α ρ ↔ MixedShockRep (CE.StochasticChoice.gumbelMeasure 1) α ρ := by
  constructor
  · refine fun h => ⟨h.isProb, fun A x hx => ?_⟩
    simp only [shockProb_gumbel _ hx, h.eq_integral A x hx]
  · refine fun h => ⟨h.isProb, fun A x hx => ?_⟩
    simp only [h.eq_integral A x hx, shockProb_gumbel _ hx]

/-! ### Mixed logit is random utility -/

theorem measurable_mixedUtility :
    Measurable fun (s : (X → ℝ) × (X → ℝ)) (x : X) => s.1 x + s.2 x :=
  measurable_pi_iff.2 fun x =>
    ((measurable_pi_apply x).comp measurable_fst).add ((measurable_pi_apply x).comp measurable_snd)

/-- The probability of an event under the random utility `v + ε` with random `v`. -/
theorem real_mixed_argmaxEvent (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : Measure (X → ℝ))
    [IsProbabilityMeasure α] (A : Finset X) (x : X) :
    (α.prod (Measure.infinitePi fun _ : X => μ)).real
      (argmaxEvent (fun (s : (X → ℝ) × (X → ℝ)) x => s.1 x + s.2 x) A x) =
        ∫ v, shockProb μ v A x ∂α := by
  have hm := measurableSet_argmaxEvent (measurable_mixedUtility (X := X)) A x
  rw [← integral_indicator_one hm, integral_prod _ ((integrable_const 1).indicator hm)]
  exact integral_congr_ae (Eventually.of_forall fun v =>
    integral_indicator_one (measurable_prodMk_left hm))

/-- The random utility `v + ε` with random `v` and independent i.i.d. smooth shocks is smooth. -/
theorem mixed_isSmooth {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (α : Measure (X → ℝ)) [IsProbabilityMeasure α] :
    IsSmooth (α.prod (Measure.infinitePi fun _ : X => μ)) fun s x => s.1 x + s.2 x := by
  obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := X) μ
  have hG := isSmooth_of_independent hind (fun x => measurable_pi_apply x)
    fun x => by rwa [hlaw x]
  intro A
  have hm : Measurable fun (s : (X → ℝ) × (X → ℝ)) (x : A) => s.1 x + s.2 x :=
    measurable_pi_iff.2 fun x =>
      measurable_pi_iff.1 (measurable_mixedUtility (X := X)) (x : X)
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hm hN, Measure.measure_prod_null (hm hN)]
  refine Eventually.of_forall fun w => ?_
  let c : A → ℝ := fun x => w x
  have h3 : volume ((fun t : A → ℝ => c + t) ⁻¹' N) = 0 := by rwa [measure_preimage_add]
  have h4 := hG A h3
  rw [Measure.map_apply (by fun_prop) ((measurable_const_add c) hN)] at h4
  exact h4

/-- **A mixed i.i.d. model is represented by the additive random utility `v + ε`**, where `v` is
random with distribution `α` and `ε` is independent of `v`. -/
theorem MixedShockRep.aruRep {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {α : Measure (X → ℝ)} {ρ : SCF X} (h : MixedShockRep μ α ρ) :
    ARURep (α.prod (Measure.infinitePi fun _ : X => μ)) (fun _ => 0)
      (fun s x => s.1 x + s.2 x) ρ := by
  have := h.isProb
  refine ⟨⟨inferInstance, ?_, fun A x hx => ?_⟩, mixed_isSmooth hμ α⟩
  · simpa only [zero_add] using measurable_mixedUtility
  · simp only [zero_add]
    rw [real_mixed_argmaxEvent, h.eq_integral A x hx]

/-- **Every mixed logit has a random utility representation**, `U(x) = v(x) + ε(x)` with i.i.d. TIEV
shocks `ε` that are independent of the random function `v` (Strzalecki, p. 34). It is an additive
random utility model. -/
theorem claim_3_3_ru {α : Measure (X → ℝ)} {ρ : SCF X} (h : MixedLogitRep α ρ) :
    RURep (α.prod (gumbelNoise X)) (fun s x => s.1 x + s.2 x) ρ ∧ HasRU ρ ∧ HasARU ρ := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have h1 := ((mixedLogitRep_iff α ρ).1 h).aruRep gumbel_absolutelyContinuous
  have h2 := h1.ru
  simp only [zero_add] at h2
  have h3 : HasARU ρ := ⟨_, _, _, _, _, h1⟩
  exact ⟨h2, h3.hasRU, h3⟩

/-- **Every distribution over the functions `v` defines a mixed i.i.d. model.** -/
theorem exists_mixedShockRep {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (α : Measure (X → ℝ)) [hα : IsProbabilityMeasure α] : ∃ ρ : SCF X, MixedShockRep μ α ρ := by
  have h1 := (mixed_isSmooth hμ α).isProper measurable_mixedUtility fun _ => 0
  simp only [zero_add] at h1
  refine ⟨scfOfProper _ _ measurable_mixedUtility h1, hα, fun A x hx => ?_⟩
  rw [(ruRep_scfOfProper _ _ measurable_mixedUtility h1).prob_eq A x hx, real_mixed_argmaxEvent]

/-- Every distribution over the functions `v` defines a mixed logit. -/
theorem claim_3_3_exists (α : Measure (X → ℝ)) [IsProbabilityMeasure α] :
    ∃ ρ : SCF X, MixedLogitRep α ρ := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨ρ, hρ⟩ := exists_mixedShockRep gumbel_absolutelyContinuous α
  exact ⟨ρ, (mixedLogitRep_iff α ρ).2 hρ⟩

/-- Logit is a mixed logit with a deterministic `v`. -/
theorem claim_3_3_logit {v : X → ℝ} {ρ : SCF X} (h : HasLogit 1 v ρ) :
    MixedLogitRep (Measure.dirac v) ρ :=
  ⟨inferInstance, fun A x hx => by
    rw [integral_dirac' _ _ (measurable_softmax A x).stronglyMeasurable, theorem_3_1 h hx, softmax]⟩

/-! ### Proposition 3.15 -/

/-- **Proposition 3.15 for any i.i.d. shocks** (Strzalecki, p. 34: "there is nothing special about
logit in the theorem above"): let `μ` be a distribution with a density. If `ρ` has a random utility
representation, then there are mixed i.i.d. models `ρ_n` with shock distribution `μ` such that
`ρ_n(x, A) → ρ(x, A)` for all `A` and `x ∈ A`. The set `X` is arbitrary. -/
theorem proposition_3_15_general {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {ρ : SCF X} (h : HasRU ρ) : ∃ r : ℕ → SCF X, (∀ n, ∃ α, MixedShockRep μ α (r n)) ∧
      ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x)) := by
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  have hU := fun x => measurable_pi_iff.1 h.measurable x
  let S : ℕ → Ω → X → ℝ := fun n ω x => n * U ω x
  have hS : ∀ n, Measurable (S n) := fun n => measurable_pi_iff.2 fun x => (hU x).const_mul _
  have hα : ∀ n, IsProbabilityMeasure (P.map (S n)) := fun n => inferInstance
  choose r hr using fun n => exists_mixedShockRep hμ (P.map (S n))
  refine ⟨r, fun n => ⟨_, hr n⟩, fun A x hx => ?_⟩
  let Q : Measure (X → ℝ) := Measure.infinitePi fun _ : X => μ
  let T : ℕ → Ω × (X → ℝ) → X → ℝ := fun n s x => n * U s.1 x + s.2 x
  have hT : ∀ n, Measurable (T n) := fun n => measurable_pi_iff.2 fun x =>
    (((hU x).comp measurable_fst).const_mul _).add ((measurable_pi_apply x).comp measurable_snd)
  have hrn : ∀ n, (r n).P A x = (P.prod Q).real (argmaxEvent (T n) A x) := by
    intro n
    have hm := measurableSet_argmaxEvent (hT n) A x
    have hmeas : Measurable fun v : X → ℝ => shockProb μ v A x :=
      (measurable_measure_prodMk_left
        (measurableSet_argmaxEvent (measurable_mixedUtility (X := X)) A x)).ennreal_toReal
    rw [(hr n).eq_integral A x hx, integral_map (hS n).aemeasurable hmeas.aestronglyMeasurable,
      ← integral_indicator_one hm, integral_prod _ ((integrable_const 1).indicator hm)]
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (integral_indicator_one (measurable_prodMk_left hm)).symm)
  have hlim : ρ.P A x = (P.prod Q).real (argmaxEvent (fun s : Ω × (X → ℝ) => U s.1) A x) := by
    have h1 : argmaxEvent (fun s : Ω × (X → ℝ) => U s.1) A x = argmaxEvent U A x ×ˢ Set.univ := by
      ext s
      simp [argmaxEvent]
    rw [h1, measureReal_prod_prod, probReal_univ, mul_one, h.prob_eq A x hx]
  rw [hlim]
  simp only [hrn]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (measurableSet_argmaxEvent (h.measurable.comp measurable_fst) A x)
      (fun n => measurableSet_argmaxEvent (hT n) A x) ?_)
  have hprop : ∀ᵐ s ∂(P.prod Q), ∃! z, z ∈ A ∧ ∀ y ∈ A, U s.1 y ≤ U s.1 z :=
    Measure.quasiMeasurePreserving_fst.ae (h.isProper A ⟨x, hx⟩)
  filter_upwards [hprop] with s hs
  obtain ⟨z, ⟨hz, hmax⟩, huniq⟩ := hs
  have hlt : ∀ y ∈ A, y ≠ z → U s.1 y < U s.1 z := fun y hy hne =>
    lt_of_le_of_ne (hmax y hy) fun he => hne (huniq y ⟨hy, fun w hw => he ▸ hmax w hw⟩)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ A, y ≠ z → T n s y < T n s z := by
    refine (eventually_all_finset A).2 fun y hy => ?_
    by_cases hyz : y = z
    · exact Eventually.of_forall fun n hn => absurd hyz hn
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (U s.1 z - U s.1 y)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (hlt y hy hyz))
    filter_upwards [h1.eventually_gt_atTop (s.2 y - s.2 z)] with n hn _
    simp only [T]
    linarith
  filter_upwards [hev] with n hn
  constructor
  · intro h1
    by_cases hxz : x = z
    · exact hxz ▸ hmax
    · exact absurd (h1 z hz) (not_le.2 (hn x hx hxz))
  · intro h1
    have hxz : x = z := huniq x ⟨hx, h1⟩
    intro y hy
    by_cases hyz : y = z
    · rw [hyz, hxz]
    · exact hxz ▸ (hn y hy hyz).le

/-- **Proposition 3.15, mixed logit is dense in random utility** (Strzalecki, p. 34): if `ρ` has a
random utility representation, then there is a sequence of mixed logits `ρ_n` with
`ρ_n(x, A) → ρ(x, A)` for all `A` and `x ∈ A`. The set `X` is arbitrary. -/
theorem proposition_3_15 {ρ : SCF X} (h : HasRU ρ) : ∃ r : ℕ → SCF X, (∀ n, HasMixedLogit (r n)) ∧
    ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x)) := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨r, h1, h2⟩ := proposition_3_15_general gumbel_absolutelyContinuous h
  exact ⟨r, fun n => (h1 n).imp fun α hα => (mixedLogitRep_iff α _).2 hα, h2⟩

/-- **Mixed i.i.d. probit is dense in random utility** (Strzalecki, p. 34). -/
theorem claim_3_3_mixed_probit {s : NNReal} (hs : s ≠ 0) {ρ : SCF X} (h : HasRU ρ) :
    ∃ r : ℕ → SCF X, (∀ n, ∃ α, MixedShockRep (gaussianReal 0 s) α (r n)) ∧
      ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x)) :=
  proposition_3_15_general (gaussianReal_absolutelyContinuous 0 hs) h

/-- **Random utility is closed under limits** on a finite set `X`: the Block-Marschak polynomials
are continuous. -/
theorem claim_3_5_ru_closed [Finite X] {r : ℕ → SCF X} {ρ : SCF X} (h : ∀ n, HasRU (r n))
    (hlim : ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x))) :
    HasRU ρ := by
  classical
  have := Fintype.ofFinite X
  have h1 : ∀ (A : Finset X) (x : X), Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x)) := by
    intro A x
    by_cases hx : x ∈ A
    · exact hlim A x hx
    · simp only [(r _).eq_zero A x hx, ρ.eq_zero A x hx]
      exact tendsto_const_nhds
  refine (blockMarschakAxiom_iff_hasRU ρ).1 ((blockMarschakAxiom_iff ρ).2 fun A x hx => ?_)
  have h2 : Tendsto (fun n => CE.StochasticChoice.blockMarschak (r n).P x A) atTop
      (𝓝 (CE.StochasticChoice.blockMarschak ρ.P x A)) := by
    unfold CE.StochasticChoice.blockMarschak
    exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun C _ => h1 Cᶜ x).const_mul _
  exact ge_of_tendsto h2 (Eventually.of_forall fun n =>
    (blockMarschakAxiom_iff (r n)).1 ((blockMarschakAxiom_iff_hasRU (r n)).2 (h n)) A x hx)

/-- **Figure 3.2: random utility = additive random utility = closure of mixed logit** (Strzalecki,
p. 36), for a finite set `X`. -/
theorem claim_3_5_closure [Finite X] (ρ : SCF X) : (HasRU ρ ↔ HasARU ρ) ∧
    (HasRU ρ ↔ ∃ r : ℕ → SCF X, (∀ n, HasMixedLogit (r n)) ∧
      ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x))) := by
  have := Fintype.ofFinite X
  exact ⟨proposition_1_12 ρ, proposition_3_15, fun ⟨_, h1, h2⟩ =>
    claim_3_5_ru_closed (fun n => (claim_3_3_ru (h1 n).choose_spec).2.1) h2⟩

/-! ### Finite mixtures -/

/-- The mixture `∑ a_i ρ_i` of stochastic choice functions (Strzalecki, p. 34). -/
noncomputable def mixSCF {ι : Type*} [Fintype ι] (a : ι → ℝ) (τ : ι → SCF X) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∑ i, a i = 1) : SCF X where
  P A x := ∑ i, a i * (τ i).P A x
  nonneg A x := Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) ((τ i).nonneg A x)
  eq_zero A x hx := Finset.sum_eq_zero fun i _ => by rw [(τ i).eq_zero A x hx, mul_zero]
  sum_eq_one A hA := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (τ _).sum_eq_one A hA, mul_one, h1]

/-- **Mixture models** (Strzalecki, p. 34): `ρ` is a finite mixture of elements of the class `C`. -/
def IsMixture (C : SCF X → Prop) (ρ : SCF X) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (τ : Fin n → SCF X), (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
    (∀ i, C (τ i)) ∧ ∀ (A : Finset X) (x : X), ρ.P A x = ∑ i, a i * (τ i).P A x

/-- Every element of a class is a mixture of elements of the class. -/
theorem isMixture_self {C : SCF X → Prop} {ρ : SCF X} (h : C ρ) : IsMixture C ρ :=
  ⟨1, fun _ => 1, fun _ => ρ, fun _ => zero_le_one, by simp, fun _ => h, by simp⟩

theorem isProbabilityMeasure_mixture {S : Type*} [MeasurableSpace S] {n : ℕ} {a : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) {m : Fin n → Measure S}
    (hm : ∀ i, IsProbabilityMeasure (m i)) :
    IsProbabilityMeasure (∑ i, ENNReal.ofReal (a i) • m i) := by
  refine ⟨?_⟩
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one]

/-- **Random utility is closed under mixtures** (Strzalecki, p. 34), for every set `X`. -/
theorem claim_3_3_ru_closed {ρ : SCF X} (h : IsMixture HasRU ρ) : HasRU ρ := by
  obtain ⟨n, a, τ, h0, h1, hτ, hρ⟩ := h
  choose Ω m P U hU using hτ
  have hp : ∀ i, IsProbabilityMeasure ((P i).map (U i)) := fun i => by
    have := (hU i).isProb
    infer_instance
  refine ⟨X → ℝ, inferInstance, ∑ i, ENNReal.ofReal (a i) • (P i).map (U i), fun u => u,
    isProbabilityMeasure_mixture h0 h1 hp, measurable_id', fun A x hx => ?_⟩
  have hm := measurableSet_argmaxEvent (U := fun u : X → ℝ => u) measurable_id' A x
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum fun i _ => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), hρ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 i),
    Measure.map_apply (hU i).measurable hm, (hU i).prob_eq A x hx]
  rfl

/-- **Finite mixtures of logits are mixed logits** (Strzalecki, p. 34: "we get mixed logit if `C` is
the logit class"). -/
theorem claim_3_3_logit_mixture {ρ : SCF X} (h : IsMixture (fun τ => ∃ v, HasLogit 1 v τ) ρ) :
    HasMixedLogit ρ := by
  obtain ⟨n, a, τ, h0, h1, hτ, hρ⟩ := h
  choose v hv using hτ
  refine ⟨∑ i, ENNReal.ofReal (a i) • Measure.dirac (v i),
    isProbabilityMeasure_mixture h0 h1 fun _ => inferInstance, fun A x hx => ?_⟩
  have hs := (measurable_softmax A x).stronglyMeasurable
  rw [integral_finsetSum_measure, hρ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac' _ _ hs, ENNReal.toReal_ofReal (h0 i), smul_eq_mul,
      theorem_3_1 (hv i) hx, softmax]
  · intro i _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine Integrable.of_bound hs.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg u A x)]
    exact softmax_le_one u hx

/-- The deterministic stochastic choice functions that satisfy Sen's `α`. -/
def IsDeterministicSen (τ : SCF X) : Prop :=
  ∃ χ : ChoiceFunction X, SenAlpha χ ∧ τ = deterministicSCF χ

/-- On a finite set a deterministic choice function with Sen's `α` has a (constant) random utility
representation. -/
theorem IsDeterministicSen.hasRU [Finite X] {τ : SCF X} (h : IsDeterministicSen τ) : HasRU τ := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨χ, hχ, rfl⟩ := h
  obtain ⟨R, hR, hrep⟩ := (proposition_1_2 χ).1.1 hχ
  let u : X → ℝ := fun x => ((Finset.univ.filter fun y => R x y).card : ℝ)
  have hu : ∀ A : Menu X, ∀ y ∈ A.1, y ≠ χ.choice A → u y < u (χ.choice A) := by
    intro A y hy hne
    have h1 := hrep A y hy
    refine Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
      ⟨χ.choice A, ?_, ?_⟩))
    · intro z hz
      exact Finset.mem_filter.2 ⟨Finset.mem_univ z, hR.trans _ _ _ h1 (Finset.mem_filter.1 hz).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hrep A _ (χ.mem A)⟩
    · exact fun h2 => hR.antisymm _ _ hne (Finset.mem_filter.1 h2).2 h1
  refine ⟨PUnit, ⊤, Measure.dirac PUnit.unit, fun _ => u, inferInstance, measurable_const,
    fun A x hx => ?_⟩
  rw [deterministicSCF_apply χ ⟨A, ⟨x, hx⟩⟩ hx]
  by_cases h1 : x = χ.choice ⟨A, ⟨x, hx⟩⟩
  · have h2 : argmaxEvent (fun _ : PUnit => u) A x = Set.univ := by
      refine Set.eq_univ_of_forall fun _ y hy => ?_
      by_cases h3 : y = χ.choice ⟨A, ⟨x, hx⟩⟩
      · rw [h3, ← h1]
      · rw [h1]
        exact (hu ⟨A, ⟨x, hx⟩⟩ y hy h3).le
    rw [ite_eq_left h1, h2, probReal_univ]
  · have h2 : argmaxEvent (fun _ : PUnit => u) A x = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun _ h3 => ?_
      exact absurd (h3 _ (χ.mem ⟨A, ⟨x, hx⟩⟩)) (not_le.2 (hu ⟨A, ⟨x, hx⟩⟩ x hx h1))
    rw [ite_eq_right h1, h2, measureReal_empty]

/-- **The mixtures of the deterministic choice functions with Sen's `α` are the random utility
models** (Strzalecki, p. 34), for a finite set `X`. -/
theorem claim_3_3_sen [Finite X] (ρ : SCF X) : IsMixture IsDeterministicSen ρ ↔ HasRU ρ := by
  classical
  have := Fintype.ofFinite X
  constructor
  · rintro ⟨n, a, τ, h0, h1, hτ, hρ⟩
    exact claim_3_3_ru_closed ⟨n, a, τ, h0, h1, fun i => (hτ i).hasRU, hρ⟩
  · intro h
    obtain ⟨μ, hd, hμ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
    have hmax : ∀ (o : CE.StochasticChoice.StrictUtility X) (A : Menu X),
        ∃ x ∈ A.1, ∀ y ∈ A.1, o y ≤ o x := fun o A => Finset.exists_max_image A.1 o A.2
    let χ : CE.StochasticChoice.StrictUtility X → ChoiceFunction X := fun o =>
      ⟨fun A => (hmax o A).choose, fun A => (hmax o A).choose_spec.1⟩
    have hχ : ∀ o (A : Menu X), ∀ x ∈ A.1, x = (χ o).choice A ↔ ∀ y ∈ A.1, o y ≤ o x := by
      intro o A x hx
      have h1 := (hmax o A).choose_spec
      constructor
      · intro h2
        rw [h2]
        exact h1.2
      · exact fun h2 => o.injective (le_antisymm (h1.2 x hx) (h2 _ h1.1))
    let e := Fintype.equivFin (CE.StochasticChoice.StrictUtility X)
    refine ⟨_, fun i => μ (e.symm i), fun i => deterministicSCF (χ (e.symm i)), fun i => hd.1 _,
      ?_, fun i => ⟨_, fun A B hAB x hx h1 => ?_, rfl⟩, fun A x => ?_⟩
    · rw [Equiv.sum_comp e.symm μ]
      exact hd.2
    · exact (hχ _ A x hx).2 fun y hy => (hχ _ B x (hAB hx)).1 h1 y (hAB hy)
    · rw [Equiv.sum_comp e.symm fun o => μ o * (deterministicSCF (χ o)).P A x]
      by_cases hx : x ∈ A
      · rw [hμ A trivial x hx, Finset.sum_filter]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [deterministicSCF_apply (χ o) ⟨A, ⟨x, hx⟩⟩ hx]
        simp only [hχ o ⟨A, ⟨x, hx⟩⟩ x hx, mul_ite, mul_one, mul_zero]
      · rw [ρ.eq_zero A x hx]
        exact (Finset.sum_eq_zero fun o _ => by
          rw [(deterministicSCF (χ o)).eq_zero A x hx, mul_zero]).symm

/-! ### Logit and i.i.d. additive random utility are not closed under mixtures -/

/-- **Logit and i.i.d. additive random utility are not closed under mixtures** (Strzalecki, p. 34).
The mixture with equal weights of the Luce models with weights `(1, 2, 1)` and `(2, 1, 4)` on three
alternatives chooses `0` and `1` equally often from `{0, 1}`, but `5/12 = ρ(0, 2) ≠ ρ(1, 2) =
13/30`, so that Interchangeability fails. -/
theorem claim_3_3_not_closed : ∃ ρ : SCF (Fin 3), IsMixture (fun τ => ∃ v, HasLogit 1 v τ) ρ ∧
    IsMixture HasIIDARU ρ ∧ ¬ HasIIDARU ρ ∧ ¬ ∃ v, HasLogit 1 v ρ := by
  let w : Fin 2 → Fin 3 → ℝ := ![![1, 2, 1], ![2, 1, 4]]
  have hw : ∀ i x, 0 < w i x := by
    intro i x
    fin_cases i <;> fin_cases x <;> simp [w]
  choose τ hτ using fun i => claim_3_1_logit_exists one_pos fun x => Real.log (w i x)
  have hval : ∀ i (A : Finset (Fin 3)) (x : Fin 3), x ∈ A →
      (τ i).P A x = w i x / ∑ y ∈ A, w i y := by
    intro i A x hx
    rw [theorem_3_1 (hτ i) hx, Real.exp_log (hw i x)]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => Real.exp_log (hw i y))
  let ρ := mixSCF (fun _ : Fin 2 => (1 / 2 : ℝ)) τ (fun _ => by norm_num) (by norm_num)
  have hρ : ∀ (x y : Fin 3), x ≠ y → ρ.binary x y =
      1 / 2 * (w 0 x / (w 0 x + w 0 y)) + 1 / 2 * (w 1 x / (w 1 x + w 1 y)) := by
    intro x y hxy
    have hx := Finset.mem_insert_self x {y}
    rw [SCF.binary_of_ne ρ hxy]
    change ∑ i : Fin 2, 1 / 2 * (τ i).P {x, y} x = _
    rw [Fin.sum_univ_two, hval 0 _ x hx, hval 1 _ x hx, Finset.sum_pair hxy, Finset.sum_pair hxy]
  have hn : ¬ HasIIDARU ρ := fun h => by
    have h1 := claim_3_2_interchangeability h 0 1 2 (by decide) (by decide)
    rw [hρ 0 1 (by decide), hρ 0 2 (by decide), hρ 1 2 (by decide)] at h1
    simp only [w, Matrix.cons_val] at h1
    norm_num at h1
  exact ⟨ρ, ⟨2, fun _ => 1 / 2, τ, fun _ => by norm_num, by norm_num, fun i => ⟨_, hτ i⟩,
      fun _ _ => rfl⟩,
    ⟨2, fun _ => 1 / 2, τ, fun _ => by norm_num, by norm_num, fun i => claim_3_2_logit (hτ i),
      fun _ _ => rfl⟩,
    hn, fun ⟨_, hv⟩ => hn (claim_3_2_logit hv)⟩

/-! ### The random function `v` is not a random utility representation -/

/-- **The random function `v` of a mixed logit is in general not a random utility representation**
(Strzalecki, p. 34): the deterministic function `v = (1, 0)` always selects the first alternative,
while logit with this `v` chooses both alternatives with positive probability. -/
theorem claim_3_3_not_ru : ∃ (α : Measure (Fin 2 → ℝ)) (ρ : SCF (Fin 2)), MixedLogitRep α ρ ∧
    ¬ RURep α (fun v => v) ρ := by
  obtain ⟨ρ, hρ⟩ := claim_3_1_logit_exists one_pos (![1, 0] : Fin 2 → ℝ)
  refine ⟨_, ρ, claim_3_3_logit hρ, fun h => ?_⟩
  have h1 := h.prob_eq {0, 1} 1 (by decide)
  have h2 : argmaxEvent (fun v : Fin 2 → ℝ => v) {0, 1} 1 ⊆ {![1, 0]}ᶜ := by
    intro v hv hv'
    have h3 := hv 0 (by decide)
    rw [Set.mem_singleton_iff.1 hv'] at h3
    norm_num at h3
  have h3 : (Measure.dirac (![1, 0] : Fin 2 → ℝ)).real
      (argmaxEvent (fun v : Fin 2 → ℝ => v) {0, 1} 1) = 0 := by
    rw [measureReal_def, measure_mono_null h2 (by simp), ENNReal.toReal_zero]
  have h4 := hρ
  rw [h3, theorem_3_1 hρ (by decide)] at h1
  have h5 : 0 < Real.exp ((![1, 0] : Fin 2 → ℝ) 1) /
      ∑ y ∈ ({0, 1} : Finset (Fin 2)), Real.exp ((![1, 0] : Fin 2 → ℝ) y) :=
    div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, by decide⟩)
  exact h5.ne' h1

/-- **"Is not a random utility representation" is not true of every mixed logit** (Strzalecki,
p. 34): if `v` is `(1, 0)` or `(0, 1)` with equal probabilities, then both the mixed logit and the
maximization of `v` choose each alternative with probability one half. -/
theorem claim_3_3_not_ru_printed_false : ∃ (α : Measure (Fin 2 → ℝ)) (ρ : SCF (Fin 2)),
    MixedLogitRep α ρ ∧ RURep α (fun v => v) ρ := by
  let v : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  have hp : IsProbabilityMeasure (∑ i, ENNReal.ofReal (1 / 2) • Measure.dirac (v i)) :=
    isProbabilityMeasure_mixture (a := fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
      (by norm_num) fun _ => inferInstance
  obtain ⟨ρ, hρ⟩ := claim_3_3_exists (∑ i, ENNReal.ofReal (1 / 2) • Measure.dirac (v i))
  have hint : ∀ f : (Fin 2 → ℝ) → ℝ, StronglyMeasurable f →
      ∫ u, f u ∂(∑ i, ENNReal.ofReal (1 / 2) • Measure.dirac (v i)) =
        1 / 2 * f (v 0) + 1 / 2 * f (v 1) := by
    intro f hf
    rw [integral_finsetSum_measure fun i _ => ((integrable_dirac' hf (by simp)).smul_measure
      ENNReal.ofReal_ne_top), Fin.sum_univ_two]
    simp only [integral_smul_measure, integral_dirac' _ _ hf, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ⟨_, ρ, hρ, hp, measurable_id', fun A x hx => ?_⟩
  have hm := measurableSet_argmaxEvent (U := fun u : Fin 2 → ℝ => u) measurable_id' A x
  rw [hρ.eq_integral A x hx, ← integral_indicator_one hm,
    hint _ (measurable_softmax A x).stronglyMeasurable,
    hint _ (measurable_one.indicator hm).stronglyMeasurable]
  have hE : ∀ i, (argmaxEvent (fun u : Fin 2 → ℝ => u) A x).indicator (1 : (Fin 2 → ℝ) → ℝ) (v i) =
      if ∀ y ∈ A, v i y ≤ v i x then 1 else 0 := fun i => by
    by_cases h : ∀ y ∈ A, v i y ≤ v i x
    · rw [Set.indicator_of_mem (show v i ∈ argmaxEvent (fun u : Fin 2 → ℝ => u) A x from h),
        ite_eq_left h, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show v i ∉ argmaxEvent (fun u : Fin 2 → ℝ => u) A x from h),
        ite_eq_right h]
  have he := Real.exp_pos 1
  have h10 : ¬ (1 : ℝ) ≤ 0 := by norm_num
  rw [hE, hE, softmax, softmax]
  have hA : A = {0} ∨ A = {1} ∨ A = {0, 1} := by
    have : ∀ (A : Finset (Fin 2)) (x : Fin 2), x ∈ A → A = {0} ∨ A = {1} ∨ A = {0, 1} := by
      decide
    exact this A x hx
  rcases hA with rfl | rfl | rfl <;> fin_cases x <;> simp [v, h10] at hx ⊢ <;> field_simp <;>
    ring_nf

/-! ### The bus example with mixed logit -/

/-- **Mixed logit is strictly regular**: a new alternative takes a positive share from every old
one. -/
theorem claim_3_3_strictly_regular {ρ : SCF X} (h : HasMixedLogit ρ) {A B : Finset X} (hAB : A ⊂ B)
    {x : X} (hx : x ∈ A) : ρ.P B x < ρ.P A x := by
  classical
  obtain ⟨α, h⟩ := h
  have := h.isProb
  have hint : ∀ C : Finset X, x ∈ C → Integrable (fun v => softmax v C x) α := fun C hC =>
    Integrable.of_bound (measurable_softmax C x).aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg u C x)]
        exact softmax_le_one u hC)
  have hxB := hAB.1 hx
  obtain ⟨z, hz, hzA⟩ := Finset.exists_of_ssubset hAB
  have hpos : ∀ v : X → ℝ, 0 < softmax v A x - softmax v B x := fun v => by
    refine sub_pos.2 (div_lt_div_of_pos_left (Real.exp_pos _) (softmax_den_pos v ⟨x, hx⟩) ?_)
    exact Finset.sum_lt_sum_of_subset hAB.1 hz hzA (Real.exp_pos _)
      fun _ _ _ => (Real.exp_pos _).le
  rw [h.eq_integral A x hx, h.eq_integral B x hxB, ← sub_pos,
    ← integral_sub (hint A hx) (hint B hxB),
    integral_pos_iff_support_of_nonneg (fun v => (hpos v).le) ((hint A hx).sub (hint B hxB))]
  have hs : Function.support (fun v : X → ℝ => softmax v A x - softmax v B x) = Set.univ :=
    Set.eq_univ_of_forall fun v => (hpos v).ne'
  rw [hs, measure_univ]
  exact one_pos

/-- **The bus example with mixed logit** (Strzalecki, p. 35: mixed logit as a solution of the
paradox): for every `δ > 0` there is a mixed logit with fifty-fifty choices from all pairs in which
the train has a share between `1/2 - δ` and `1/2` when all three alternatives are available. -/
theorem claim_3_3_buses {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : SCF (Fin 3), HasMixedLogit ρ ∧
    ρ.P {0, 1} 0 = 1 / 2 ∧ ρ.P {0, 2} 0 = 1 / 2 ∧ ρ.P {1, 2} 1 = 1 / 2 ∧
      1 / 2 - δ < ρ.P {0, 1, 2} 0 ∧ ρ.P {0, 1, 2} 0 < 1 / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hN : (0 : ℝ) < n := (one_div_pos.2 hδ).trans hn
  let v : Fin 2 → Fin 3 → ℝ := ![![Real.log n, 0, 0], ![-Real.log n, 0, 0]]
  choose τ hτ using fun i => claim_3_1_logit_exists one_pos (v i)
  let ρ := mixSCF (fun _ : Fin 2 => (1 / 2 : ℝ)) τ (fun _ => by norm_num) (by norm_num)
  have hP : ∀ (A : Finset (Fin 3)) (x : Fin 3), x ∈ A →
      ρ.P A x = 1 / 2 * softmax (v 0) A x + 1 / 2 * softmax (v 1) A x := by
    intro A x hx
    change ∑ i : Fin 2, 1 / 2 * (τ i).P A x = _
    rw [Fin.sum_univ_two, theorem_3_1 (hτ 0) hx, theorem_3_1 (hτ 1) hx]
    rfl
  have hm : HasMixedLogit ρ := claim_3_3_logit_mixture
    ⟨2, fun _ => 1 / 2, τ, fun _ => by norm_num, by norm_num, fun i => ⟨_, hτ i⟩, fun _ _ => rfl⟩
  have e0 : Real.exp (Real.log n) = n := Real.exp_log hN
  have e1 : Real.exp (-Real.log n) = (n : ℝ)⁻¹ := by rw [Real.exp_neg, e0]
  have h1 : ρ.P {0, 1} 0 = 1 / 2 := by
    rw [hP _ _ (by decide), softmax, softmax, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp only [v, Matrix.cons_val, e0, e1, Real.exp_zero]
    field_simp
    ring
  have h2 : ρ.P {0, 2} 0 = 1 / 2 := by
    rw [hP _ _ (by decide), softmax, softmax, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp only [v, Matrix.cons_val, e0, e1, Real.exp_zero]
    field_simp
    ring
  refine ⟨ρ, hm, h1, h2, ?_, ?_, ?_⟩
  · rw [hP _ _ (by decide), softmax, softmax, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp only [v, Matrix.cons_val, Real.exp_zero]
    norm_num
  · have h3 : (n : ℝ) / (n + 2) * (1 / 2) ≤ ρ.P {0, 1, 2} 0 := by
      have h4 := softmax_nonneg (v 1) {0, 1, 2} 0
      have h5 : softmax (v 0) {0, 1, 2} 0 = n / (n + 2) := by
        rw [softmax, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp only [v, Matrix.cons_val, e0, Real.exp_zero]
        norm_num
      rw [hP _ _ (by decide), h5]
      linarith
    refine lt_of_lt_of_le ?_ h3
    have h6 : (n : ℝ) / (n + 2) = 1 - 2 / (n + 2) := by
      field_simp
      ring
    have h7 : 2 / ((n : ℝ) + 2) < 2 * δ := by
      rw [div_lt_iff₀ (by linarith)]
      have h8 := (div_lt_iff₀ hδ).1 hn
      nlinarith
    rw [h6]
    linarith
  · rw [← h1]
    exact claim_3_3_strictly_regular hm (by decide) (by decide)

/-- **The desired probabilities of the bus example are not a mixed logit**: they can only be
approximated. -/
theorem claim_3_3_buses_limit {ρ : SCF (Fin 3)} (h : BusShares ρ) :
    ¬ HasMixedLogit ρ := fun hm => by
  have h1 := claim_3_3_strictly_regular hm (A := {0, 1}) (B := {0, 1, 2}) (by decide) (x := 0)
    (by decide)
  rw [h.1, h.2.2.2.1] at h1
  exact lt_irrefl _ h1

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Positive stable distributions

A tool for nested logit (Strzalecki, *Stochastic Choice Theory*, Section 3.4 and Appendix A.3.1):
for `0 < θ ≤ 1` there is a probability distribution on the positive numbers with Laplace transform
`E e^{-sW} = e^{-s^θ}`. It is not in Mathlib.

Construction: `∫₀^∞ (1 - exp(-s w^{-1/θ})) dw = s^θ J` for a finite constant `J > 0`. Hence the sum
of `n` independent variables `k U^{-1/θ}`, with `U` uniform on `(0, n)` and a suitable constant `k`,
has a Laplace transform that converges to `e^{-s^θ}`. The distributions of `e^{-sum}` on the compact
interval `[0, 1]` have a cluster point, and minus the logarithm of the limit is the required
variable.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory Filter Topology

/-- The integrand `1 - exp(-s w^{-1/θ})`. -/
noncomputable def stableIntegrand (θ s w : ℝ) : ℝ := 1 - Real.exp (-(s * w ^ (-(1 / θ))))

theorem measurable_stableIntegrand (θ s : ℝ) : Measurable (stableIntegrand θ s) := by
  unfold stableIntegrand
  fun_prop

theorem stableIntegrand_mem {θ s w : ℝ} (hs : 0 ≤ s) (hw : 0 < w) :
    0 ≤ stableIntegrand θ s w ∧ stableIntegrand θ s w ≤ 1 ∧
      stableIntegrand θ s w ≤ s * w ^ (-(1 / θ)) := by
  have h1 : 0 ≤ s * w ^ (-(1 / θ)) := mul_nonneg hs (Real.rpow_nonneg hw.le _)
  have h2 : Real.exp (-(s * w ^ (-(1 / θ)))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 := Real.exp_pos (-(s * w ^ (-(1 / θ))))
  have h4 := Real.add_one_le_exp (-(s * w ^ (-(1 / θ))))
  unfold stableIntegrand
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem integrableOn_stableIntegrand {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 ≤ s) :
    IntegrableOn (stableIntegrand θ s) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp)
      (measurable_stableIntegrand θ s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    obtain ⟨h2, h3, -⟩ := stableIntegrand_mem (θ := θ) hs hw.1
    rwa [Real.norm_eq_abs, abs_of_nonneg h2]
  · have h2 : -(1 / θ) < -1 := neg_lt_neg ((one_lt_div h0).2 h1)
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt h2 one_pos).const_mul s)
      (measurable_stableIntegrand θ s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    obtain ⟨h2, -, h3⟩ := stableIntegrand_mem (θ := θ) hs (one_pos.trans hw)
    rwa [Real.norm_eq_abs, abs_of_nonneg h2]

/-- The constant `J = ∫₀^∞ (1 - exp(-w^{-1/θ})) dw`. -/
noncomputable def stableConst (θ : ℝ) : ℝ := ∫ w in Set.Ioi 0, stableIntegrand θ 1 w

theorem stableConst_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : 0 < stableConst θ := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] stableIntegrand θ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (stableIntegrand_mem zero_le_one hw).1
  rw [stableConst, integral_pos_iff_support_of_nonneg_ae hnn
    (integrableOn_stableIntegrand h0 h1 zero_le_one)]
  have h2 : Set.Ioi (0 : ℝ) ⊆ Function.support (stableIntegrand θ 1) := fun w hw => by
    have h3 : 0 < (w : ℝ) ^ (-(1 / θ)) := Real.rpow_pos_of_pos hw _
    have h4 : Real.exp (-(1 * w ^ (-(1 / θ)))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact (sub_pos.2 h4).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h2)
  rw [Measure.restrict_apply_self]
  simp

/-- **The scaling property**: `∫₀^∞ (1 - exp(-s w^{-1/θ})) dw = s^θ J`. -/
theorem integral_stableIntegrand {θ s : ℝ} (h0 : 0 < θ) (hs : 0 < s) :
    ∫ w in Set.Ioi 0, stableIntegrand θ s w = s ^ θ * stableConst θ := by
  have hb : 0 < s ^ θ := Real.rpow_pos_of_pos hs θ
  have h1 := integral_comp_mul_left_Ioi (stableIntegrand θ s) 0 hb
  rw [mul_zero, smul_eq_mul] at h1
  have h2 : ∫ w in Set.Ioi 0, stableIntegrand θ s (s ^ θ * w) = stableConst θ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have h3 : s * (s ^ θ * w) ^ (-(1 / θ)) = 1 * w ^ (-(1 / θ)) := by
      rw [Real.mul_rpow hb.le (le_of_lt hw), ← Real.rpow_mul hs.le, ← mul_assoc]
      have : θ * -(1 / θ) = -1 := by field_simp
      rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hs.ne']
    simp only [stableIntegrand, h3]
  rw [h2] at h1
  rw [h1]
  field_simp

/-- The normalising constant `k` with `k^θ J = 1`. -/
noncomputable def stableScale (θ : ℝ) : ℝ := stableConst θ ^ (-(1 / θ))

theorem stableScale_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : 0 < stableScale θ :=
  Real.rpow_pos_of_pos (stableConst_pos h0 h1) _

theorem integral_stableIntegrand_scale {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 < s) :
    ∫ w in Set.Ioi 0, stableIntegrand θ (s * stableScale θ) w = s ^ θ := by
  have hJ := stableConst_pos h0 h1
  rw [integral_stableIntegrand h0 (mul_pos hs (stableScale_pos h0 h1)),
    Real.mul_rpow hs.le (stableScale_pos h0 h1).le, stableScale, ← Real.rpow_mul hJ.le]
  have : -(1 / θ) * θ = -1 := by field_simp
  rw [this, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hJ.ne', mul_one]

/-! ### The approximating distributions -/

/-- The uniform distribution on `(0, n + 1]`. -/
noncomputable def longUniform (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((n : ℝ) + 1)⁻¹ • volume.restrict (Set.Ioc 0 ((n : ℝ) + 1))

theorem isProbabilityMeasure_longUniform (n : ℕ) : IsProbabilityMeasure (longUniform n) := by
  have h : (0 : ℝ) < n + 1 := by positivity
  refine ⟨?_⟩
  rw [longUniform, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne',
    ENNReal.ofReal_one]

/-- The factor `exp(-k |w|^{-1/θ})` in `[0, 1]`. -/
noncomputable def stableFactor (θ w : ℝ) : ℝ := Real.exp (-(|stableScale θ| * |w| ^ (-(1 / θ))))

theorem measurable_stableFactor (θ : ℝ) : Measurable (stableFactor θ) := by
  unfold stableFactor
  fun_prop

theorem stableFactor_mem (θ w : ℝ) : 0 < stableFactor θ w ∧ stableFactor θ w ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩

/-- The product of the factors, a point of `[0, 1]`. -/
noncomputable def stableProd (θ : ℝ) (n : ℕ) (w : Fin (n + 1) → ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨∏ i, stableFactor θ (w i), Finset.prod_nonneg fun _ _ => (stableFactor_mem θ _).1.le,
    Finset.prod_le_one₀ (fun _ _ => (stableFactor_mem θ _).1.le)
      fun _ _ => (stableFactor_mem θ _).2⟩

theorem measurable_stableProd (θ : ℝ) (n : ℕ) : Measurable (stableProd θ n) :=
  Measurable.subtype_mk (Finset.measurable_fun_prod _ fun i _ =>
    (measurable_stableFactor θ).comp (measurable_pi_apply i))

/-- The distribution of the product of the factors. -/
noncomputable def stableApprox (θ : ℝ) (n : ℕ) : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨(Measure.pi fun _ : Fin (n + 1) => longUniform n).map (stableProd θ n), by
    have := isProbabilityMeasure_longUniform n
    infer_instance⟩

/-- The moments of the approximating distributions. -/
theorem integral_stableApprox {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 < s) (n : ℕ) :
    ∫ z, (z : ℝ) ^ s ∂(stableApprox θ n : Measure (Set.Icc (0 : ℝ) 1)) =
      (1 + -(((n : ℝ) + 1)⁻¹ * ∫ w in Set.Ioc 0 ((n : ℝ) + 1),
        stableIntegrand θ (s * stableScale θ) w)) ^ (n + 1) := by
  have := isProbabilityMeasure_longUniform n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hk := stableScale_pos h0 h1
  have h2 : ∫ z, (z : ℝ) ^ s ∂(stableApprox θ n : Measure (Set.Icc (0 : ℝ) 1)) =
      ∫ w, ∏ i, stableFactor θ (w i) ^ s ∂Measure.pi fun _ : Fin (n + 1) => longUniform n := by
    refine (integral_map (measurable_stableProd θ n).aemeasurable
      (by fun_prop : Measurable fun z : Set.Icc (0 : ℝ) 1 =>
        (z : ℝ) ^ s).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    exact (Real.finsetProd_rpow Finset.univ (fun i => stableFactor θ (w i))
      (fun i _ => (stableFactor_mem θ (w i)).1.le) s).symm
  rw [h2, integral_fintype_prod_eq_prod (fun _ w => stableFactor θ w ^ s), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  have hint : IntegrableOn (stableIntegrand θ (s * stableScale θ)) (Set.Ioc 0 ((n : ℝ) + 1)) :=
    (integrableOn_stableIntegrand h0 h1 (mul_pos hs hk).le).mono_set Set.Ioc_subset_Ioi_self
  rw [longUniform, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hn.le), smul_eq_mul]
  have h3 : ∫ w in Set.Ioc 0 ((n : ℝ) + 1), stableFactor θ w ^ s =
      ∫ w in Set.Ioc 0 ((n : ℝ) + 1), (1 - stableIntegrand θ (s * stableScale θ) w) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
    simp only [stableFactor, stableIntegrand, abs_of_pos hk, abs_of_pos hw.1, ← Real.exp_mul,
      sub_sub_cancel]
    congr 1
    ring
  rw [h3, integral_sub (integrable_const _) hint, setIntegral_const, Measure.real, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hn.le, smul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn.ne',
    sub_eq_add_neg]

/-- The moments of the approximating distributions converge to `e^{-s^θ}`. -/
theorem tendsto_stableApprox {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 < s) :
    Tendsto (fun n => ∫ z, (z : ℝ) ^ s ∂(stableApprox θ n : Measure (Set.Icc (0 : ℝ) 1))) atTop
      (𝓝 (Real.exp (-(s ^ θ)))) := by
  simp only [integral_stableApprox h0 h1 hs]
  have hk := stableScale_pos h0 h1
  have h2 : Tendsto (fun n : ℕ => ∫ w in (0 : ℝ)..n, stableIntegrand θ (s * stableScale θ) w) atTop
      (𝓝 (s ^ θ)) := by
    rw [← integral_stableIntegrand_scale h0 h1 hs]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_stableIntegrand h0 h1 (mul_pos hs hk).le) tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * -((n : ℝ)⁻¹ *
      ∫ w in (0 : ℝ)..n, stableIntegrand θ (s * stableScale θ) w)) atTop (𝓝 (-(s ^ θ))) := by
    refine h2.neg.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have h4 := (Real.tendsto_one_add_pow_exp_of_tendsto h3).comp (tendsto_add_atTop_nat 1)
  refine h4.congr fun n => ?_
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, intervalIntegral.integral_of_le hn]

/-- The limit distribution on `[0, 1]`. -/
theorem exists_stable_unit {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), ∀ s : ℝ, 0 < s →
      ∫ z, (z : ℝ) ^ s ∂(μ : Measure (Set.Icc (0 : ℝ) 1)) = Real.exp (-(s ^ θ)) := by
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim : Tendsto (stableApprox θ) F (𝓝 (F.map (stableApprox θ)).lim) :=
    (F.map (stableApprox θ)).le_nhds_lim
  refine ⟨(F.map (stableApprox θ)).lim, fun s hs => ?_⟩
  let g : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => (z : ℝ) ^ s, continuous_subtype_val.rpow_const fun _ => Or.inr hs.le⟩
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) g
  exact tendsto_nhds_unique h2 ((tendsto_stableApprox h0 h1 hs).mono_left hF)

/-- **Positive stable distributions exist**: for `0 < θ ≤ 1` there is a probability measure on `ℝ`,
concentrated on the positive numbers, with Laplace transform `E e^{-sW} = e^{-s^θ}`, `s ≥ 0`. -/
theorem exists_stable {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, 0 < w) ∧
      ∀ s : ℝ, 0 ≤ s → ∫ w, Real.exp (-(s * w)) ∂μ = Real.exp (-(s ^ θ)) := by
  rcases h1.eq_or_lt with rfl | h1
  · refine ⟨Measure.dirac 1, inferInstance, ?_, fun s _ => ?_⟩
    · rw [ae_dirac_eq]
      exact zero_lt_one (α := ℝ)
    · rw [integral_dirac, mul_one, Real.rpow_one]
  obtain ⟨μ, hμ⟩ := exists_stable_unit h0 h1
  have hzero : ∀ᵐ z : Set.Icc (0 : ℝ) 1 ∂(μ : Measure (Set.Icc (0 : ℝ) 1)), 0 < (z : ℝ) := by
    have h2 : Tendsto (fun n : ℕ => ∫ z, (z : ℝ) ^ (1 / ((n : ℝ) + 1))
        ∂(μ : Measure (Set.Icc (0 : ℝ) 1))) atTop
          (𝓝 (∫ z, {z : Set.Icc (0 : ℝ) 1 | 0 < (z : ℝ)}.indicator 1 z
            ∂(μ : Measure (Set.Icc (0 : ℝ) 1)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (by fun_prop : Measurable fun z : Set.Icc (0 : ℝ) 1 =>
          (z : ℝ) ^ (1 / ((n : ℝ) + 1))).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg z.2.1 _)]
        exact Real.rpow_le_one z.2.1 z.2.2 (by positivity)
      · by_cases hz : 0 < (z : ℝ)
        · rw [Set.indicator_of_mem (show z ∈ {z : Set.Icc (0 : ℝ) 1 | 0 < (z : ℝ)} from hz)]
          have h3 := (Real.continuousAt_const_rpow (b := 0) hz.ne').tendsto.comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          rwa [Real.rpow_zero] at h3
        · rw [Set.indicator_of_notMem (show z ∉ {z : Set.Icc (0 : ℝ) 1 | 0 < (z : ℝ)} from hz)]
          have h3 : (z : ℝ) = 0 := le_antisymm (not_lt.1 hz) z.2.1
          refine tendsto_const_nhds.congr fun n => ?_
          rw [h3, Real.zero_rpow (by positivity)]
    have h3 : Tendsto (fun n : ℕ => Real.exp (-((1 / ((n : ℝ) + 1)) ^ θ))) atTop (𝓝 1) := by
      have h4 := (Real.continuousAt_rpow_const 0 θ (Or.inr h0.le)).tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.zero_rpow h0.ne'] at h4
      have h5 := (Real.continuous_exp.tendsto _).comp h4.neg
      rwa [neg_zero, Real.exp_zero] at h5
    have hm : MeasurableSet {z : Set.Icc (0 : ℝ) 1 | 0 < (z : ℝ)} :=
      measurableSet_lt measurable_const measurable_subtype_coe
    have h4 := tendsto_nhds_unique h2 (h3.congr fun n => (hμ _ (by positivity)).symm)
    rw [integral_indicator_one hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h4
    exact (prob_compl_eq_zero_iff hm).2 h4
  let T : Set (Set.Icc (0 : ℝ) 1) := {z | (z : ℝ) < 1}
  have hone : ∀ᵐ z : Set.Icc (0 : ℝ) 1 ∂(μ : Measure (Set.Icc (0 : ℝ) 1)), (z : ℝ) < 1 := by
    have h2 : Tendsto (fun n : ℕ => ∫ z, (z : ℝ) ^ ((n : ℝ) + 1)
        ∂(μ : Measure (Set.Icc (0 : ℝ) 1))) atTop
          (𝓝 (∫ z, Tᶜ.indicator 1 z
            ∂(μ : Measure (Set.Icc (0 : ℝ) 1)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (by fun_prop : Measurable fun z : Set.Icc (0 : ℝ) 1 =>
          (z : ℝ) ^ ((n : ℝ) + 1)).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg z.2.1 _)]
        exact Real.rpow_le_one z.2.1 z.2.2 (by positivity)
      · by_cases hz : (z : ℝ) < 1
        · rw [Set.indicator_of_notMem (show z ∉ Tᶜ from fun h => h hz)]
          have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one z.2.1 hz).comp (tendsto_add_atTop_nat 1)
          refine h3.congr fun n => ?_
          rw [Function.comp_apply, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        · rw [Set.indicator_of_mem (show z ∈ Tᶜ from hz)]
          have h3 : (z : ℝ) = 1 := le_antisymm z.2.2 (not_lt.1 hz)
          refine tendsto_const_nhds.congr fun n => ?_
          rw [h3, Real.one_rpow, Pi.one_apply]
    have h3 : Tendsto (fun n : ℕ => Real.exp (-(((n : ℝ) + 1) ^ θ))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      exact (tendsto_rpow_atTop h0).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hm : MeasurableSet T :=
      measurableSet_lt measurable_subtype_coe measurable_const
    have h4 := tendsto_nhds_unique h2 (h3.congr fun n => (hμ _ (by positivity)).symm)
    rw [integral_indicator_one hm.compl, measureReal_eq_zero_iff] at h4
    exact h4
  have hm : Measurable fun z : Set.Icc (0 : ℝ) 1 => -Real.log z :=
    (Real.measurable_log.comp measurable_subtype_coe).neg
  refine ⟨(μ : Measure (Set.Icc (0 : ℝ) 1)).map fun z : Set.Icc (0 : ℝ) 1 => -Real.log z,
    inferInstance, ?_, fun s hs => ?_⟩
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ioi]
    filter_upwards [hzero, hone] with z h2 h3
    exact neg_pos.2 (Real.log_neg h2 h3)
  · rw [integral_map hm.aemeasurable (by fun_prop : Measurable fun w : ℝ =>
      Real.exp (-(s * w))).aestronglyMeasurable]
    rcases hs.eq_or_lt with rfl | hs
    · simp [Real.zero_rpow h0.ne']
    · rw [← hμ s hs]
      refine integral_congr_ae ?_
      filter_upwards [hzero] with z hz
      rw [Real.rpow_def_of_pos hz]
      congr 1
      ring

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Generalised extreme values

Strzalecki, *Stochastic Choice Theory*, Appendix A.3.1 (pp. 167-168): shocks with the joint
distribution function `G(ε) = exp(-H(e^{-ε}))`, where `H` is homogeneous of degree `α`.

* The social surplus is `(log H(e^v) + γ) / α`; the book prints `log H(e^v)`.
* The choice probabilities are the partial derivatives of `α⁻¹ log H(e^v)`. The proof is the one
  indicated in the book: they are the gradient of the social surplus (`surplus_hasDerivAt`, the
  finite-dimensional core of the Williams-Daly-Zachary lemma). No differentiability of `H` has to be
  assumed.

The theorems are about shocks that have this distribution function. That `G` is a distribution
function with a density for every admissible `H` is not proved; for logit and nested logit the
shocks are constructed in this project.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

variable {X : Type*} {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- The utility vector `u` with `s` added to the utility of `x`. -/
noncomputable def shiftAt (u : X → ℝ) (x : X) (s : ℝ) : X → ℝ :=
  fun y => u y + if y = x then s else 0

theorem shiftAt_zero (u : X → ℝ) (x : X) : shiftAt u x 0 = u := by
  funext y
  simp [shiftAt]

theorem shiftAt_self (u : X → ℝ) (x : X) (s : ℝ) : shiftAt u x s x = u x + s := by
  simp [shiftAt]

theorem shiftAt_of_ne (u : X → ℝ) {x y : X} (h : y ≠ x) (s : ℝ) : shiftAt u x s y = u y := by
  simp [shiftAt, h]

theorem shiftAt_add (v e : X → ℝ) (x : X) (s : ℝ) :
    (fun y => shiftAt v x s y + e y) = shiftAt (fun y => v y + e y) x s := by
  funext y
  simp only [shiftAt]
  ring

/-- The maximum utility moves by at most `|s - t|`. -/
theorem max_shiftAt_le (A : Menu X) (u : X → ℝ) (x : X) (s t : ℝ) :
    A.1.sup' A.2 (shiftAt u x s) ≤ A.1.sup' A.2 (shiftAt u x t) + |s - t| := by
  refine Finset.sup'_le _ _ fun y hy => ?_
  have h1 := Finset.le_sup' (shiftAt u x t) hy
  have h2 : shiftAt u x s y ≤ shiftAt u x t y + |s - t| := by
    by_cases h : y = x
    · subst h
      rw [shiftAt_self, shiftAt_self]
      have := le_abs_self (s - t)
      linarith
    · rw [shiftAt_of_ne u h, shiftAt_of_ne u h]
      have := abs_nonneg (s - t)
      linarith
  linarith

/-- **The choice probability is the derivative of the social surplus** with respect to the utility
of the alternative (the step that Strzalecki, p. 168, takes from Lemma 10.4). -/
theorem surplus_hasDerivAt {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X} (h : RURep P U ρ)
    (A : Menu X) {x : X} (hx : x ∈ A.1) (hint : Integrable (fun ω => A.1.sup' A.2 (U ω)) P) :
    HasDerivAt (fun s => socialSurplus P (fun ω => shiftAt (U ω) x s) A) (ρ.P A.1 x) 0 := by
  classical
  have := h.isProb
  have hU := fun y => measurable_pi_iff.1 h.measurable y
  have hm := measurableSet_argmaxEvent h.measurable A.1 x
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := P) (x₀ := (0 : ℝ)) (s := Set.univ)
    (F := fun s ω => A.1.sup' A.2 (shiftAt (U ω) x s)) (bound := fun _ => 1)
    (F' := (argmaxEvent U A.1 x).indicator 1) univ_mem
    (Eventually.of_forall fun s => (measurable_menuMax (U := fun ω => shiftAt (U ω) x s)
      (fun y => (hU y).add_const _) A).aestronglyMeasurable)
    (by simpa only [shiftAt_zero] using hint)
    (measurable_one.indicator hm).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_) (integrable_const _) ?_
  · have h1 := key.2
    rw [integral_indicator_one hm, ← h.prob_eq A.1 x hx] at h1
    exact h1
  · refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
    have h1 := max_shiftAt_le A (U ω) x s t
    have h2 := max_shiftAt_le A (U ω) x t s
    rw [abs_sub_comm t s] at h2
    simp only [Real.dist_eq, Real.coe_nnabs, abs_one, one_mul]
    rw [abs_le]
    constructor <;> linarith
  · filter_upwards [h.isProper A.1 A.2] with ω hω
    obtain ⟨z, ⟨hz, hmax⟩, huniq⟩ := hω
    have hlt : ∀ y ∈ A.1, y ≠ z → U ω y < U ω z := fun y hy hne =>
      lt_of_le_of_ne (hmax y hy) fun he => hne (huniq y ⟨hy, fun w hw => he ▸ hmax w hw⟩)
    have hcont : ∀ y, Continuous fun s => shiftAt (U ω) x s y := fun y => by
      unfold shiftAt
      split_ifs <;> fun_prop
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
        A.1.sup' A.2 (shiftAt (U ω) x s) = shiftAt (U ω) x s z := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ A.1, shiftAt (U ω) x s y ≤ shiftAt (U ω) x s z := by
        refine (eventually_all_finset A.1).2 fun y hy => ?_
        by_cases hyz : y = z
        · exact Eventually.of_forall fun s => by rw [hyz]
        · have h2 := ((hcont y).tendsto 0).eventually_lt ((hcont z).tendsto 0)
            (by simpa only [shiftAt_zero] using hlt y hy hyz)
          exact h2.mono fun s hs => hs.le
      exact h1.mono fun s hs => le_antisymm (Finset.sup'_le _ _ hs) (Finset.le_sup' _ hz)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    by_cases hzx : z = x
    · subst hzx
      rw [Set.indicator_of_mem (show ω ∈ argmaxEvent U A.1 z from hmax)]
      simp only [shiftAt_self]
      exact (hasDerivAt_id (0 : ℝ)).const_add (U ω z)
    · rw [Set.indicator_of_notMem fun hm : ω ∈ argmaxEvent U A.1 x =>
        hzx (huniq x ⟨hx, hm⟩).symm]
      simp only [shiftAt_of_ne _ hzx]
      exact hasDerivAt_const _ _

/-- If the maximum utility has the distribution function `exp(-K e^{-m/lam})`, where `K` depends on
the utility of `x`, then the probability of choosing `x` is the derivative of `lam log K`. -/
theorem choice_eq_deriv_log {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P (fun ω x => v x + ε ω x) ρ) (A : Menu X) {x : X} (hx : x ∈ A.1) {lam : ℝ}
    (hlam : 0 < lam) {K : ℝ → ℝ} (hK : ∀ s, 0 < K s)
    (hcdf : ∀ s m : ℝ, P.real {ω | A.1.sup' A.2 (fun y => shiftAt v x s y + ε ω y) ≤ m} =
      Real.exp (-(K s * Real.exp (-(m / lam))))) :
    HasDerivAt (fun s => lam * Real.log (K s)) (ρ.P A.1 x) 0 := by
  have := h.isProb
  have hU : ∀ s y, Measurable fun ω => shiftAt v x s y + ε ω y := fun s y => by
    have h1 := (measurable_pi_iff.1 h.measurable y).add_const (shiftAt v x s y - v y)
    have h2 : (fun ω => shiftAt v x s y + ε ω y) =
        fun ω => v y + ε ω y + (shiftAt v x s y - v y) := funext fun ω => by ring
    exact h2 ▸ h1
  have h1 := fun s => expectation_of_cdf (measurable_menuMax (hU s) A) hlam (hK s) (hcdf s)
  have h2 := surplus_hasDerivAt h A hx (by simpa only [shiftAt_zero] using (h1 0).1)
  have h3 : (fun s => socialSurplus P (fun ω => shiftAt (fun y => v y + ε ω y) x s) A) =
      fun s => lam * (Real.log (K s) + Real.eulerMascheroniConstant) := by
    funext s
    rw [← (h1 s).2]
    simp only [socialSurplus, shiftAt_add]
  rw [h3] at h2
  refine (h2.sub_const (lam * Real.eulerMascheroniConstant)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  dsimp only
  ring

/-! ### Appendix A.3.1 -/

/-- The shocks have the **generalised extreme value distribution** generated by `H` (Strzalecki,
p. 167), for a finite set `X`: the joint distribution function is
`exp(-H(e^{-ε_1}, …, e^{-ε_n}))`. -/
def IsGEV (P : Measure Ω) (ε : Ω → X → ℝ) (H : (X → ℝ) → ℝ) : Prop :=
  ∀ e : X → ℝ, P.real {ω | ∀ x, ε ω x ≤ e x} = Real.exp (-H fun x => Real.exp (-e x))

/-- `H` is **homogeneous of degree `α`** on the positive orthant (Strzalecki, p. 167). -/
def IsHomogeneousOn (H : (X → ℝ) → ℝ) (α : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ t : X → ℝ, (∀ x, 0 < t x) → H (fun x => c * t x) = c ^ α * H t

/-- The highest utility under generalised extreme values has the distribution function
`exp(-H(e^v) e^{-αm})`. -/
theorem IsGEV.real_max_le [Fintype X] [Nonempty X] {P : Measure Ω} {ε : Ω → X → ℝ}
    {H : (X → ℝ) → ℝ} {α : ℝ} (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (v : X → ℝ) (m : ℝ) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) ≤ m} =
      Real.exp (-(H (fun x => Real.exp (v x)) * Real.exp (-(α * m)))) := by
  have h1 : {ω | Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) ≤ m} =
      {ω | ∀ x, ε ω x ≤ m - v x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff, Finset.mem_univ, true_imp_iff]
    refine forall_congr' fun x => ?_
    constructor <;> intro h <;> linarith
  have h2 : (fun x => Real.exp (-(m - v x))) = fun x => Real.exp (-m) * Real.exp (v x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, hG, h2, hH _ (Real.exp_pos _) _ fun x => Real.exp_pos _, ← Real.exp_mul, mul_comm]
  congr 4
  ring

/-- The value `H(e^v)` is positive: otherwise the highest utility would be `-∞`. -/
theorem IsGEV.pos [Finite X] [Nonempty X] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → X → ℝ} (hε : ∀ x, Measurable fun ω => ε ω x) {H : (X → ℝ) → ℝ} {α : ℝ}
    (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (v : X → ℝ) :
    0 < H fun x => Real.exp (v x) := by
  have := Fintype.ofFinite X
  by_contra hn
  have hM := measurable_menuMax (U := fun ω x => v x + ε ω x) (fun x => (hε x).const_add (v x))
    ⟨Finset.univ, Finset.univ_nonempty⟩
  have h1 := tendsto_cdf_atBot (P.map fun ω =>
    Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x))
  have h2 : ∀ m : ℝ, 1 ≤ cdf (P.map fun ω =>
      Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x)) m := fun m => by
    rw [cdf_eq_real, map_measureReal_apply hM measurableSet_Iic]
    refine le_of_le_of_eq (Real.one_le_exp ?_) (hG.real_max_le hH v m).symm
    exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (Real.exp_pos _).le)
  exact absurd (ge_of_tendsto h1 (Eventually.of_forall h2)) (by norm_num)

/-- **The consumer surplus under generalised extreme values** (Strzalecki, p. 168, corrected):
`V(X) = (log H(e^{v_1}, …, e^{v_n}) + γ) / α`. -/
theorem claim_A_3_1_surplus [Fintype X] [Nonempty X] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → X → ℝ} (hε : ∀ x, Measurable fun ω => ε ω x) {H : (X → ℝ) → ℝ} {α : ℝ} (hα : 0 < α)
    (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (v : X → ℝ) :
    socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ =
      (Real.log (H fun x => Real.exp (v x)) + Real.eulerMascheroniConstant) / α := by
  have h1 := (expectation_of_cdf (measurable_menuMax (U := fun ω x => v x + ε ω x)
    (fun x => (hε x).const_add (v x)) ⟨Finset.univ, Finset.univ_nonempty⟩) (inv_pos.2 hα)
    (hG.pos hε hH v) fun m => by
      rw [hG.real_max_le hH v m, div_inv_eq_mul, mul_comm α m]).2
  rw [div_eq_inv_mul]
  exact h1

/-- **The choice probabilities under generalised extreme values** (Strzalecki, p. 168):
`ρ(x, X) = α⁻¹ ∂/∂v_x log H(e^{v_1}, …, e^{v_n})`. -/
theorem claim_A_3_1_choice [Fintype X] [Nonempty X] {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ}
    {ρ : SCF X} (h : RURep P (fun ω x => v x + ε ω x) ρ) {H : (X → ℝ) → ℝ} {α : ℝ} (hα : 0 < α)
    (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (x : X) :
    HasDerivAt (fun s => α⁻¹ * Real.log (H fun y => Real.exp (shiftAt v x s y)))
      (ρ.P Finset.univ x) 0 := by
  have := h.isProb
  have hε : ∀ x, Measurable fun ω => ε ω x := fun x => by
    have h1 := (measurable_pi_iff.1 h.measurable x).sub_const (v x)
    simpa using h1
  exact choice_eq_deriv_log h ⟨Finset.univ, Finset.univ_nonempty⟩ (Finset.mem_univ x)
    (inv_pos.2 hα) (fun s => hG.pos hε hH (shiftAt v x s)) fun s m => by
      rw [hG.real_max_le hH (shiftAt v x s) m, div_inv_eq_mul, mul_comm α m]

/-- **The printed surplus `log H(e^v)` does not fit the choice formula** (Strzalecki, p. 168): its
partial derivatives are `α ρ(x, X)`, so for `α ≠ 1` they are not the choice probabilities. -/
theorem claim_A_3_1_printed_gradient [Fintype X] [Nonempty X] {P : Measure Ω} {v : X → ℝ}
    {ε : Ω → X → ℝ} {ρ : SCF X} (h : RURep P (fun ω x => v x + ε ω x) ρ) {H : (X → ℝ) → ℝ} {α : ℝ}
    (hα : 0 < α) (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (x : X) :
    HasDerivAt (fun s => Real.log (H fun y => Real.exp (shiftAt v x s y)))
      (α * ρ.P Finset.univ x) 0 := by
  refine ((claim_A_3_1_choice h hα hG hH x).const_mul α).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nested logit

Strzalecki, *Stochastic Choice Theory*, Section 3.4 (p. 35), Section 3.5.2 (p. 36) and Appendix
A.3.1 (p. 168). A function `n : X → I` assigns every alternative to its nest. The model is defined
as in the book, by a logit choice between the nests with noise parameter `lam₁`, where a nest has
its inclusive value, followed by a logit choice inside the nest with noise parameter `lam₂`.

* **Nested logit is an additive random utility model for `lam₂ ≤ lam₁`**
  (`claim_3_5_nested_shocks`), for every set `X`. The shocks do not depend on `v`; they are
  `lam₂ (log W_i + g(x))` for `x` in the nest `i`, with i.i.d. Gumbel variables `g(x)` and
  independent positive stable variables `W_i` of index `lam₂ / lam₁`. Their joint distribution
  function is the one of Appendix A.3.1.
* **Footnote 5.** "Consistent with random utility iff `lam₁ ≥ lam₂`" is true for the model with all
  utility functions `v` (`footnote_5`), if some nest has two elements and there is another nest. For
  a single `v` the condition is not necessary (`footnote_5_printed_false`).
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} {I : Type*} [DecidableEq I]

/-! ### The model -/

/-- The **inclusive value** `V_lam(B) = lam log ∑_{x ∈ B} e^{v(x)/lam}` (Strzalecki, p. 35). -/
noncomputable def inclusiveValue (lam : ℝ) (v : X → ℝ) (B : Finset X) : ℝ :=
  lam * Real.log (∑ x ∈ B, Real.exp (v x / lam))

/-- The part of the nest `i` that is available in the menu `A`. -/
def nest (n : X → I) (A : Finset X) (i : I) : Finset X := A.filter fun x => n x = i

theorem mem_nest {n : X → I} {A : Finset X} {i : I} {x : X} : x ∈ nest n A i ↔ x ∈ A ∧ n x = i :=
  Finset.mem_filter

/-- The **nested logit probabilities** (Strzalecki, p. 35): the probability of `x` in its nest times
the probability of the nest among the nests that are available in `A`. -/
noncomputable def nestedProb (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  (Real.exp (v x / lam₂) / ∑ y ∈ nest n A (n x), Real.exp (v y / lam₂)) *
    (Real.exp (inclusiveValue lam₂ v (nest n A (n x)) / lam₁) /
      ∑ i ∈ A.image n, Real.exp (inclusiveValue lam₂ v (nest n A i) / lam₁))

/-- The sum of `e^{v/lam₂}` over a nest. -/
noncomputable def nestSum (n : X → I) (lam₂ : ℝ) (v : X → ℝ) (A : Finset X) (i : I) : ℝ :=
  ∑ x ∈ nest n A i, Real.exp (v x / lam₂)

/-- The sum `∑_i (∑_{x ∈ B_i} e^{v(x)/lam₂})^{lam₂/lam₁}`, the function `H` of nested logit. -/
noncomputable def nestedSum (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) (A : Finset X) : ℝ :=
  ∑ i ∈ A.image n, nestSum n lam₂ v A i ^ (lam₂ / lam₁)

theorem nest_nonempty {n : X → I} {A : Finset X} {i : I} (hi : i ∈ A.image n) :
    (nest n A i).Nonempty := by
  obtain ⟨x, hx, h⟩ := Finset.mem_image.1 hi
  exact ⟨x, mem_nest.2 ⟨hx, h⟩⟩

theorem nestSum_pos (n : X → I) (lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {i : I}
    (hi : i ∈ A.image n) : 0 < nestSum n lam₂ v A i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (nest_nonempty hi)

theorem nestedSum_pos (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    0 < nestedSum n lam₁ lam₂ v A :=
  Finset.sum_pos (fun _ hi => Real.rpow_pos_of_pos (nestSum_pos n lam₂ v hi) _) (hA.image n)

/-- `e^{V_{lam₂}(B_i)/lam₁} = (∑_{x ∈ B_i} e^{v(x)/lam₂})^{lam₂/lam₁}`. -/
theorem exp_inclusiveValue (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {i : I}
    (hi : i ∈ A.image n) : Real.exp (inclusiveValue lam₂ v (nest n A i) / lam₁) =
      nestSum n lam₂ v A i ^ (lam₂ / lam₁) := by
  rw [Real.rpow_def_of_pos (nestSum_pos n lam₂ v hi), inclusiveValue, nestSum]
  congr 1
  ring

/-- **The nested logit formula in closed form**, with `S_i = ∑_{y ∈ B_i} e^{v(y)/lam₂}`:
`ρ(x, A) = e^{v(x)/lam₂} S_{n(x)}^{lam₂/lam₁ - 1} / ∑_i S_i^{lam₂/lam₁}`. -/
theorem nestedProb_eq (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    nestedProb n lam₁ lam₂ v A x = Real.exp (v x / lam₂) *
      nestSum n lam₂ v A (n x) ^ (lam₂ / lam₁ - 1) / nestedSum n lam₁ lam₂ v A := by
  have hi := Finset.mem_image_of_mem n hx
  have hS := nestSum_pos n lam₂ v hi
  rw [nestedProb, exp_inclusiveValue n lam₁ lam₂ v hi,
    Finset.sum_congr rfl fun i hi => exp_inclusiveValue n lam₁ lam₂ v hi, Real.rpow_sub_one hS.ne']
  change Real.exp (v x / lam₂) / nestSum n lam₂ v A (n x) * _ = _
  rw [nestedSum]
  ring

theorem nestedProb_nonneg (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) (A : Finset X) (x : X) :
    0 ≤ nestedProb n lam₁ lam₂ v A x :=
  mul_nonneg (softmax_nonneg (fun y => v y / lam₂) _ x)
    (softmax_nonneg (fun i => inclusiveValue lam₂ v (nest n A i) / lam₁) _ (n x))

/-- Inside a nest the probabilities sum to the probability of the nest. -/
theorem sum_nestedProb_nest (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {i : I}
    (hi : i ∈ A.image n) : ∑ x ∈ nest n A i, nestedProb n lam₁ lam₂ v A x =
      softmax (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) (A.image n) i := by
  have h : ∀ x ∈ nest n A i, nestedProb n lam₁ lam₂ v A x =
      softmax (fun y => v y / lam₂) (nest n A i) x *
        softmax (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) (A.image n) i := by
    intro x hx
    rw [← (mem_nest.1 hx).2]
    rfl
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, sum_softmax _ (nest_nonempty hi), one_mul]

/-- **Nested logit** (Strzalecki, p. 35) as a stochastic choice function on all menus. -/
noncomputable def nestedLogit (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) : SCF X :=
  SCF.mk' (nestedProb n lam₁ lam₂ v) (fun A x _ => nestedProb_nonneg n lam₁ lam₂ v A x)
    fun A hA => by
      rw [← Finset.sum_fiberwise_of_maps_to (t := A.image n)
        (fun x hx => Finset.mem_image_of_mem n hx),
        ← sum_softmax (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) (hA.image n)]
      exact Finset.sum_congr rfl fun i hi => sum_nestedProb_nest n lam₁ lam₂ v hi

theorem nestedLogit_apply (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {x : X}
    (hx : x ∈ A) : (nestedLogit n lam₁ lam₂ v).P A x = nestedProb n lam₁ lam₂ v A x :=
  SCF.mk'_apply hx

/-- **The two stages of nested logit** (Strzalecki, p. 35): the nest `i` is chosen with probability
`e^{V(B_i)/lam₁} / ∑_l e^{V(B_l)/lam₁}`, and `x` is chosen from the nest `B_i` with conditional
probability `e^{v(x)/lam₂} / ∑_{y ∈ B_i} e^{v(y)/lam₂}`. -/
theorem claim_3_4_two_stages (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {i : I}
    (hi : i ∈ A.image n) :
    chosenFrom (nestedLogit n lam₁ lam₂ v) (nest n A i) A =
        Real.exp (inclusiveValue lam₂ v (nest n A i) / lam₁) /
          ∑ l ∈ A.image n, Real.exp (inclusiveValue lam₂ v (nest n A l) / lam₁) ∧
      ∀ x ∈ nest n A i, (nestedLogit n lam₁ lam₂ v).P A x /
          chosenFrom (nestedLogit n lam₁ lam₂ v) (nest n A i) A =
        Real.exp (v x / lam₂) / ∑ y ∈ nest n A i, Real.exp (v y / lam₂) := by
  have h1 : chosenFrom (nestedLogit n lam₁ lam₂ v) (nest n A i) A =
      softmax (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) (A.image n) i := by
    rw [← sum_nestedProb_nest n lam₁ lam₂ v hi]
    exact Finset.sum_congr rfl fun x hx => nestedLogit_apply n lam₁ lam₂ v (mem_nest.1 hx).1
  refine ⟨h1, fun x hx => ?_⟩
  have h2 := softmax_pos (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) hi
  rw [h1, nestedLogit_apply n lam₁ lam₂ v (mem_nest.1 hx).1, div_eq_iff h2.ne', nestedProb,
    (mem_nest.1 hx).2]
  rfl

/-- **The constant that is missing in the printed inclusive value is harmless** (Strzalecki, p. 35):
the expected utility of a nest is `V_{lam₂}(B_i) + lam₂ γ` (`proposition_3_6`), and a constant that
is added to the values of all nests does not change the probabilities. -/
theorem claim_3_4_constant (n : X → I) (lam₁ lam₂ c : ℝ) (v : X → ℝ) (A : Finset X) (i : I) :
    Real.exp ((inclusiveValue lam₂ v (nest n A i) + c) / lam₁) /
        ∑ l ∈ A.image n, Real.exp ((inclusiveValue lam₂ v (nest n A l) + c) / lam₁) =
      Real.exp (inclusiveValue lam₂ v (nest n A i) / lam₁) /
        ∑ l ∈ A.image n, Real.exp (inclusiveValue lam₂ v (nest n A l) / lam₁) := by
  simp only [add_div, Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- **With equal noise parameters nested logit is logit.** -/
theorem claim_3_4_equal_noise (n : X → I) {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) :
    HasLogit lam v (nestedLogit n lam lam v) := by
  refine (equation_3_1 hlam v _).2 fun A x hx => ?_
  have h1 : nestedSum n lam lam v A = ∑ y ∈ A, Real.exp (v y / lam) := by
    simp only [nestedSum, div_self hlam.ne', Real.rpow_one, nestSum, nest]
    exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem n hx) _
  rw [nestedLogit_apply n lam lam v hx, nestedProb_eq n lam lam v hx, h1, div_self hlam.ne',
    sub_self, Real.rpow_zero, mul_one, softmax]

/-- **With only one nest nested logit is logit**, whatever `lam₁` is. -/
theorem claim_3_4_one_nest {n : X → I} (hn : ∀ x y, n x = n y) (lam₁ : ℝ) {lam₂ : ℝ}
    (h2 : 0 < lam₂) (v : X → ℝ) : HasLogit lam₂ v (nestedLogit n lam₁ lam₂ v) := by
  refine (equation_3_1 h2 v _).2 fun A x hx => ?_
  have h1 : A.image n = {n x} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image_of_mem n hx, fun i hi => ?_⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hi
    exact hn y x
  have h3 : nest n A (n x) = A := Finset.filter_true_of_mem fun y _ => hn y x
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb, h1, Finset.sum_singleton,
    div_self (Real.exp_pos _).ne', mul_one, h3, softmax]

/-! ### Shocks with the nested distribution -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The joint distribution function of the shocks on every finite set `A` is
`exp(-∑_i (∑_{x ∈ A ∩ B_i} e^{-ε(x)/lam₂})^{lam₂/lam₁})`, the nested case of the generalised extreme
value distribution (Strzalecki, pp. 36, 167-168, with `α₁ = 1/lam₁` and `α₂ = 1/lam₂`). -/
def IsNestedShock (P : Measure Ω) (ε : Ω → X → ℝ) (n : X → I) (lam₁ lam₂ : ℝ) : Prop :=
  ∀ (A : Finset X) (e : X → ℝ), P.real {ω | ∀ x ∈ A, ε ω x ≤ e x} =
    Real.exp (-nestedSum n lam₁ lam₂ (fun x => -e x) A)

/-- Subtracting a number `m` from all utilities. -/
theorem nestedSum_sub (n : X → I) {lam₁ lam₂ : ℝ} (h2 : 0 < lam₂) (v : X → ℝ)
    (A : Finset X) (m : ℝ) : nestedSum n lam₁ lam₂ (fun x => v x - m) A =
      nestedSum n lam₁ lam₂ v A * Real.exp (-(m / lam₁)) := by
  rw [nestedSum, nestedSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h3 : nestSum n lam₂ (fun x => v x - m) A i =
      nestSum n lam₂ v A i * Real.exp (-(m / lam₂)) := by
    rw [nestSum, nestSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3, Real.mul_rpow (nestSum_pos n lam₂ v hi).le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  field_simp

/-- The distribution function of the highest utility under nested shocks. -/
theorem IsNestedShock.real_max_le {P : Measure Ω} {ε : Ω → X → ℝ} {n : X → I} {lam₁ lam₂ : ℝ}
    (h : IsNestedShock P ε n lam₁ lam₂) (h2 : 0 < lam₂) (v : X → ℝ) (A : Menu X) (m : ℝ) :
    P.real {ω | A.1.sup' A.2 (fun x => v x + ε ω x) ≤ m} =
      Real.exp (-(nestedSum n lam₁ lam₂ v A.1 * Real.exp (-(m / lam₁)))) := by
  have h1 : {ω | A.1.sup' A.2 (fun x => v x + ε ω x) ≤ m} = {ω | ∀ x ∈ A.1, ε ω x ≤ m - v x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff]
    refine forall₂_congr fun x _ => ?_
    constructor <;> intro h <;> linarith
  rw [h1, h, ← nestedSum_sub n h2]
  simp only [neg_sub]

/-- The derivative of `∑_i S_i^{lam₂/lam₁}` in the utility of `x`. -/
theorem nestedSum_hasDerivAt (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {x : X}
    (hx : x ∈ A) : HasDerivAt (fun s => nestedSum n lam₁ lam₂ (shiftAt v x s) A)
      (Real.exp (v x / lam₂) / lam₂ * (lam₂ / lam₁) *
        nestSum n lam₂ v A (n x) ^ (lam₂ / lam₁ - 1)) 0 := by
  classical
  have h1 : ∀ i, HasDerivAt (fun s => nestSum n lam₂ (shiftAt v x s) A i)
      (if i = n x then Real.exp (v x / lam₂) / lam₂ else 0) 0 := by
    intro i
    have h2 : ∀ y ∈ nest n A i, HasDerivAt (fun s => Real.exp (shiftAt v x s y / lam₂))
        (if y = x then Real.exp (v x / lam₂) / lam₂ else 0) 0 := by
      intro y _
      by_cases h : y = x
      · subst h
        rw [ite_eq_left rfl]
        simp only [shiftAt_self]
        have h3 := (((hasDerivAt_id (0 : ℝ)).const_add (v y)).div_const lam₂).exp
        simpa [div_eq_mul_inv] using h3
      · rw [ite_eq_right h]
        simp only [shiftAt_of_ne v h]
        exact hasDerivAt_const _ _
    have h3 := HasDerivAt.fun_sum h2
    rw [Finset.sum_ite_eq'] at h3
    have h4 : x ∈ nest n A i ↔ i = n x := by
      rw [mem_nest]
      exact ⟨fun h => h.2.symm, fun h => ⟨hx, h.symm⟩⟩
    simp only [h4] at h3
    exact h3
  have h2 : ∀ i ∈ A.image n, HasDerivAt
      (fun s => nestSum n lam₂ (shiftAt v x s) A i ^ (lam₂ / lam₁))
      (if i = n x then Real.exp (v x / lam₂) / lam₂ * (lam₂ / lam₁) *
        nestSum n lam₂ v A (n x) ^ (lam₂ / lam₁ - 1) else 0) 0 := by
    intro i hi
    have h3 := (h1 i).rpow_const (p := lam₂ / lam₁)
      (Or.inl (nestSum_pos n lam₂ (shiftAt v x 0) hi).ne')
    rw [shiftAt_zero] at h3
    by_cases h : i = n x
    · subst h
      simpa only [ite_true] using h3
    · simpa only [ite_eq_right h, zero_mul] using h3
  have h3 := HasDerivAt.fun_sum h2
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_image_of_mem n hx)] at h3
  exact h3

/-- **Shocks with the nested distribution generate the nested logit probabilities**, for every
utility `v`. -/
theorem IsNestedShock.choice {P : Measure Ω} {ε : Ω → X → ℝ} {n : X → I} {lam₁ lam₂ : ℝ}
    (h : IsNestedShock P ε n lam₁ lam₂) (h1 : 0 < lam₁) (h2 : 0 < lam₂) {v : X → ℝ} {ρ : SCF X}
    (hρ : RURep P (fun ω x => v x + ε ω x) ρ) : ρ = nestedLogit n lam₁ lam₂ v := by
  refine SCF.ext_of_mem fun A x hx => ?_
  have hA : A.Nonempty := ⟨x, hx⟩
  have hK := fun s => nestedSum_pos n lam₁ lam₂ (shiftAt v x s) hA
  have h3 := choice_eq_deriv_log hρ ⟨A, hA⟩ hx h1 hK fun s m =>
    h.real_max_le h2 (shiftAt v x s) ⟨A, hA⟩ m
  have h4 := ((nestedSum_hasDerivAt n lam₁ lam₂ v hx).log (hK 0).ne').const_mul lam₁
  rw [h3.unique h4, nestedLogit_apply n lam₁ lam₂ v hx, nestedProb_eq n lam₁ lam₂ v hx,
    shiftAt_zero]
  field_simp

/-- **The social surplus of nested logit** is `lam₁ (log ∑_i (∑_{x ∈ B_i} e^{v(x)/lam₂})^{lam₂/lam₁}
+ γ)`. -/
theorem claim_3_4_surplus {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → X → ℝ} {n : X → I}
    {lam₁ lam₂ : ℝ} (h : IsNestedShock P ε n lam₁ lam₂) (hε : ∀ x, Measurable fun ω => ε ω x)
    (h1 : 0 < lam₁) (h2 : 0 < lam₂) (v : X → ℝ) (A : Menu X) :
    socialSurplus P (fun ω x => v x + ε ω x) A =
      lam₁ * (Real.log (nestedSum n lam₁ lam₂ v A.1) + Real.eulerMascheroniConstant) :=
  (expectation_of_cdf (measurable_menuMax (fun x => (hε x).const_add (v x)) A) h1
    (nestedSum_pos n lam₁ lam₂ v A.2) (h.real_max_le h2 v A)).2

/-! ### Construction of the shocks -/

/-- The integral of a product of functions of finitely many independent coordinates. -/
theorem integral_infinitePi_prod {ι : Type*} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (J : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    ∫ w, ∏ i ∈ J, f i (w i) ∂(Measure.infinitePi fun _ : ι => μ) = ∏ i ∈ J, ∫ t, f i t ∂μ := by
  have h1 : (fun w : ι → ℝ => ∏ i ∈ J, f i (w i)) =
      fun w => (fun y : J → ℝ => ∏ i : J, f i (y i)) (J.restrict w) := by
    funext w
    exact (Finset.prod_coe_sort J fun i => f i (w i)).symm
  have h2 : Measurable fun y : J → ℝ => ∏ i : J, f i (y i) :=
    Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [h1, integral_restrict_infinitePi (μ := fun _ : ι => μ) h2.aestronglyMeasurable,
    integral_fintype_prod_eq_prod (fun (i : J) t => f i t)]
  exact Finset.prod_coe_sort J fun i => ∫ t, f i t ∂μ

/-- The shocks `lam₂ (log W_{n(x)} + g(x))`. -/
noncomputable def nestedShock (n : X → I) (lam₂ : ℝ) (s : (I → ℝ) × (X → ℝ)) (x : X) : ℝ :=
  lam₂ * Real.log (s.1 (n x)) + lam₂ * s.2 x

omit [DecidableEq I] in
theorem measurable_nestedShock (n : X → I) (lam₂ : ℝ) : Measurable (nestedShock n lam₂) := by
  refine measurable_pi_iff.2 fun x => ?_
  unfold nestedShock
  fun_prop

/-- **The joint distribution function of the shocks**, if `W_i` has Laplace transform `e^{-s^θ}`
with `θ = lam₂ / lam₁`. -/
theorem nestedShock_isNestedShock (n : X → I) {lam₁ lam₂ : ℝ} (h2 : 0 < lam₂) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hpos : ∀ᵐ w ∂μ, 0 < w) (hL : ∀ s : ℝ, 0 ≤ s →
      ∫ w, Real.exp (-(s * w)) ∂μ = Real.exp (-(s ^ (lam₂ / lam₁)))) :
    IsNestedShock ((Measure.infinitePi fun _ : I => μ).prod (gumbelNoise X)) (nestedShock n lam₂) n
      lam₁ lam₂ := by
  have := isProbabilityMeasure_gumbelNoise X
  have hG := isIIDGumbel_gumbelNoise X
  intro A e
  let S : Set ((I → ℝ) × (X → ℝ)) := {s | ∀ x ∈ A, nestedShock n lam₂ s x ≤ e x}
  have hS : MeasurableSet S := by
    have h3 : S = ⋂ x ∈ A, {s | nestedShock n lam₂ s x ≤ e x} := by
      ext s
      simp [S]
    rw [h3]
    exact Finset.measurableSet_biInter A fun x _ =>
      measurableSet_le (measurable_pi_iff.1 (measurable_nestedShock n lam₂) x) measurable_const
  have hae : ∀ᵐ w ∂(Measure.infinitePi fun _ : I => μ), ∀ i ∈ A.image n, 0 < w i := by
    refine (eventually_all_finset _).2 fun i _ => ?_
    have h3 : (Measure.infinitePi fun _ : I => μ).map (fun w => w i) = μ :=
      Measure.infinitePi_map_eval (fun _ : I => μ) i
    rw [← h3] at hpos
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hpos
  have hsec : ∀ w : I → ℝ, (∀ i ∈ A.image n, 0 < w i) →
      (gumbelNoise X).real (Prod.mk w ⁻¹' S) =
        ∏ i ∈ A.image n, Real.exp (-(nestSum n lam₂ (fun x => -e x) A i * w i)) := by
    intro w hw
    have h3 : Prod.mk w ⁻¹' S =
        ⋂ x ∈ A, (fun g : X → ℝ => g x) ⁻¹' Set.Iic (e x / lam₂ - Real.log (w (n x))) := by
      ext g
      simp only [S, nestedShock, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Iic]
      refine forall₂_congr fun x _ => ?_
      rw [le_sub_iff_add_le, le_div_iff₀' h2, mul_add, add_comm]
    rw [h3, measureReal_def, hG.1.measure_inter_preimage_eq_mul A fun _ _ => measurableSet_Iic,
      ENNReal.toReal_prod, ← Finset.prod_fiberwise_of_maps_to (t := A.image n)
        (fun x hx => Finset.mem_image_of_mem n hx)]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [nestSum, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun x hx => ?_
    refine (hG.2 x _).trans ?_
    rw [(mem_nest.1 hx).2, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (hw i hi), mul_comm,
      neg_div]
  change (Measure.prod _ _).real S = _
  rw [← integral_indicator_one hS, integral_prod _ ((integrable_const 1).indicator hS)]
  have h4 : ∀ᵐ w ∂(Measure.infinitePi fun _ : I => μ),
      ∫ g, S.indicator (1 : (I → ℝ) × (X → ℝ) → ℝ) (w, g) ∂gumbelNoise X =
        ∏ i ∈ A.image n, Real.exp (-(nestSum n lam₂ (fun x => -e x) A i * w i)) := by
    filter_upwards [hae] with w hw
    rw [← hsec w hw]
    exact integral_indicator_one (measurable_prodMk_left hS)
  rw [integral_congr_ae h4, integral_infinitePi_prod (A.image n)
    (fun i t => Real.exp (-(nestSum n lam₂ (fun x => -e x) A i * t))) fun i => by fun_prop,
    nestedSum, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun i hi => hL _ (nestSum_pos n lam₂ _ hi).le

omit [DecidableEq I] in
/-- The constructed shocks are smooth. -/
theorem nestedShock_isSmooth (n : X → I) {lam₂ : ℝ} (h2 : 0 < lam₂) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsSmooth
      ((Measure.infinitePi fun _ : I => μ).prod (gumbelNoise X)) (nestedShock n lam₂) := by
  have := isProbabilityMeasure_gumbelNoise X
  have hG := (isIIDGumbel_gumbelNoise X).isSmooth (fun x => measurable_pi_apply x) h2.ne'
  intro A
  have hm : Measurable fun (s : (I → ℝ) × (X → ℝ)) (x : A) => nestedShock n lam₂ s x :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.1 (measurable_nestedShock n lam₂) x
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hm hN, Measure.measure_prod_null (hm hN)]
  refine Eventually.of_forall fun w => ?_
  let c : A → ℝ := fun x => lam₂ * Real.log (w (n x))
  have h3 : volume ((fun t : A → ℝ => c + t) ⁻¹' N) = 0 := by rwa [measure_preimage_add]
  have h4 := hG A h3
  rw [Measure.map_apply (by fun_prop) ((measurable_const_add c) hN)] at h4
  exact h4

/-- **Nested logit is an additive random utility model with correlated shocks** (Strzalecki, p. 35,
footnote 5, and p. 36), for `0 < lam₂ ≤ lam₁` and every set `X`: there are smooth shocks with the
nested extreme value distribution, and for every utility `v` the additive random utility `v + ε`
represents nested logit with utility `v`. -/
theorem claim_3_5_nested_shocks (n : X → I) {lam₁ lam₂ : ℝ} (h2 : 0 < lam₂) (h : lam₂ ≤ lam₁) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      IsNestedShock P ε n lam₁ lam₂ ∧ ∀ v, ARURep P v ε (nestedLogit n lam₁ lam₂ v) := by
  have h1 : 0 < lam₁ := h2.trans_le h
  obtain ⟨μ, hμ, hpos, hL⟩ := exists_stable (div_pos h2 h1) ((div_le_one h1).2 h)
  have := isProbabilityMeasure_gumbelNoise X
  let P₀ := (Measure.infinitePi fun _ : I => μ).prod (gumbelNoise X)
  have hm := measurable_nestedShock n lam₂
  have h3 := nestedShock_isNestedShock n h2 hpos hL
  have h4 := nestedShock_isSmooth n h2 μ
  have hP : IsProbabilityMeasure (P₀.map (nestedShock n lam₂)) := inferInstance
  have h5 : IsNestedShock (P₀.map (nestedShock n lam₂)) (fun e : X → ℝ => e) n lam₁ lam₂ := by
    intro A e
    rw [← h3 A e]
    have hS : MeasurableSet {f : X → ℝ | ∀ x ∈ A, f x ≤ e x} := by
      have h6 : {f : X → ℝ | ∀ x ∈ A, f x ≤ e x} = ⋂ x ∈ A, {f | f x ≤ e x} := by
        ext f
        simp
      rw [h6]
      exact Finset.measurableSet_biInter A fun x _ =>
        measurableSet_le (measurable_pi_apply x) measurable_const
    exact map_measureReal_apply hm hS
  have h6 : IsSmooth (P₀.map (nestedShock n lam₂)) fun e : X → ℝ => e := by
    intro A
    rw [Measure.map_map (by fun_prop) hm]
    exact h4 A
  refine ⟨X → ℝ, inferInstance, P₀.map (nestedShock n lam₂), fun e => e, h5, fun v => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_aruRep _ measurable_id' h6 v
  exact h5.choice h1 h2 hρ.ru ▸ hρ

/-- **Nested logit is a random utility model** if `lam₁ ≥ lam₂` (Strzalecki, p. 35, footnote 5). -/
theorem claim_3_4_nested_hasRU (n : X → I) {lam₁ lam₂ : ℝ} (h2 : 0 < lam₂) (h : lam₂ ≤ lam₁)
    (v : X → ℝ) : HasARU (nestedLogit n lam₁ lam₂ v) ∧ HasRU (nestedLogit n lam₁ lam₂ v) := by
  obtain ⟨Ω, m, P, ε, -, hρ⟩ := claim_3_5_nested_shocks n h2 h
  have h3 : HasARU (nestedLogit n lam₁ lam₂ v) := ⟨Ω, m, P, v, ε, hρ v⟩
  exact ⟨h3, h3.hasRU⟩

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nested logit: consistency with random utility, correlation, the buses

Strzalecki, *Stochastic Choice Theory*, Section 3.4 (p. 35).

* **Footnote 5**, "nested logit is consistent with RU iff `lam₁ ≥ lam₂`". True if it is read as a
  statement about all utilities `v` and if some nest has two elements and there is another nest
  (`footnote_5`). For a fixed `v` the condition is not necessary: with `v = 0` and nests of size two
  and one, `lam₁ = 1` and `lam₂ = 2` give a random utility model (`footnote_5_printed_false`).
* The shocks of nested logit are independent across the nests and positively correlated within a
  nest if `lam₂ < lam₁`.
* The bus example: with `v = 0` the train has the share `1 / (1 + 2^{lam₂/lam₁})`, which tends to
  `1/2` as `lam₂ → 0`.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} {I : Type*} [DecidableEq I]

/-! ### Menus with two and three alternatives -/

theorem nestSum_two_of_three [DecidableEq X] {n : X → I} {x y z : X} (h : n x = n y)
    (hz : n z ≠ n x) (hxy : x ≠ y) (lam₂ : ℝ) (v : X → ℝ) :
    ({x, y, z} : Finset X).image n = {n x, n z} ∧
      nestSum n lam₂ v {x, y, z} (n x) = Real.exp (v x / lam₂) + Real.exp (v y / lam₂) ∧
      nestSum n lam₂ v {x, y, z} (n z) = Real.exp (v z / lam₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, ← h,
      Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
  · have h1 : nest n {x, y, z} (n x) = {x, y} := by
      simp [nest, Finset.filter_insert, Finset.filter_singleton, ← h, hz]
    rw [nestSum, h1, Finset.sum_pair hxy]
  · have h1 : nest n {x, y, z} (n z) = {z} := by
      simp [nest, Finset.filter_insert, Finset.filter_singleton, ← h, hz.symm]
    rw [nestSum, h1, Finset.sum_singleton]

/-- The probability of `x` from `{x, y, z}` if `x` and `y` are in one nest and `z` is in another. -/
theorem nestedLogit_three [DecidableEq X] {n : X → I} {x y z : X} (h : n x = n y)
    (hz : n z ≠ n x) (hxy : x ≠ y) (lam₁ lam₂ : ℝ) (v : X → ℝ) :
    (nestedLogit n lam₁ lam₂ v).P {x, y, z} x = Real.exp (v x / lam₂) *
      (Real.exp (v x / lam₂) + Real.exp (v y / lam₂)) ^ (lam₂ / lam₁ - 1) /
        ((Real.exp (v x / lam₂) + Real.exp (v y / lam₂)) ^ (lam₂ / lam₁) +
          Real.exp (v z / lam₂) ^ (lam₂ / lam₁)) := by
  obtain ⟨h1, h2, h3⟩ := nestSum_two_of_three h hz hxy lam₂ v
  have hx := Finset.mem_insert_self x {y, z}
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb_eq n lam₁ lam₂ v hx, nestedSum, h1,
    Finset.sum_pair hz.symm, h2, h3]

/-- The probability of `z` from `{x, y, z}` if `x` and `y` are in one nest and `z` is in another. -/
theorem nestedLogit_three_other [DecidableEq X] {n : X → I} {x y z : X} (h : n x = n y)
    (hz : n z ≠ n x) (hxy : x ≠ y) (lam₁ lam₂ : ℝ) (v : X → ℝ) :
    (nestedLogit n lam₁ lam₂ v).P {x, y, z} z = Real.exp (v z / lam₂) ^ (lam₂ / lam₁) /
        ((Real.exp (v x / lam₂) + Real.exp (v y / lam₂)) ^ (lam₂ / lam₁) +
          Real.exp (v z / lam₂) ^ (lam₂ / lam₁)) := by
  obtain ⟨h1, h2, h3⟩ := nestSum_two_of_three h hz hxy lam₂ v
  have hx : z ∈ ({x, y, z} : Finset X) := by simp
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb_eq n lam₁ lam₂ v hx, nestedSum, h1,
    Finset.sum_pair hz.symm, h2, h3, Real.rpow_sub_one (Real.exp_pos _).ne',
    mul_div_cancel₀ _ (Real.exp_pos _).ne']

/-- The probability of `x` from `{x, z}` if `x` and `z` are in different nests. -/
theorem nestedLogit_pair [DecidableEq X] {n : X → I} {x z : X} (hz : n z ≠ n x) (lam₁ lam₂ : ℝ)
    (v : X → ℝ) : (nestedLogit n lam₁ lam₂ v).P {x, z} x =
      Real.exp (v x / lam₂) ^ (lam₂ / lam₁) /
        (Real.exp (v x / lam₂) ^ (lam₂ / lam₁) + Real.exp (v z / lam₂) ^ (lam₂ / lam₁)) := by
  have hx := Finset.mem_insert_self x {z}
  have h1 : ({x, z} : Finset X).image n = {n x, n z} := by
    rw [Finset.image_insert, Finset.image_singleton]
  have h2 : nest n {x, z} (n x) = {x} := by
    simp [nest, Finset.filter_insert, Finset.filter_singleton, hz]
  have h3 : nest n {x, z} (n z) = {z} := by
    simp [nest, Finset.filter_insert, Finset.filter_singleton, hz.symm]
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb_eq n lam₁ lam₂ v hx, nestedSum, h1,
    Finset.sum_pair hz.symm, nestSum, nestSum, h2, h3, Finset.sum_singleton, Finset.sum_singleton,
    Real.rpow_sub_one (Real.exp_pos _).ne', mul_div_cancel₀ _ (Real.exp_pos _).ne']

/-- Inside one nest the choice from a pair is logit with noise parameter `lam₂`. -/
theorem nestedLogit_same [DecidableEq X] {n : X → I} {x y : X} (h : n x = n y) (hxy : x ≠ y)
    (lam₁ lam₂ : ℝ) (v : X → ℝ) : (nestedLogit n lam₁ lam₂ v).P {x, y} x =
      Real.exp (v x / lam₂) / (Real.exp (v x / lam₂) + Real.exp (v y / lam₂)) := by
  have hx := Finset.mem_insert_self x {y}
  have h1 : ({x, y} : Finset X).image n = {n x} := by
    rw [Finset.image_insert, Finset.image_singleton, ← h, Finset.pair_eq_singleton]
  have h2 : nest n {x, y} (n x) = {x, y} := by
    simp [nest, Finset.filter_insert, Finset.filter_singleton, ← h]
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb, h1, Finset.sum_singleton,
    div_self (Real.exp_pos _).ne', mul_one, h2, Finset.sum_pair hxy]

/-! ### Footnote 5 -/

/-- **Footnote 5** (Strzalecki, p. 35; McFadden): suppose that `x` and `y` are in the same nest and
`z` is in another one. The nested logit model with the noise parameters `lam₁` and `lam₂` is
consistent with random utility for every utility function `v` iff `lam₁ ≥ lam₂`. The direction from
right to left needs no assumption on the nests (`claim_3_4_nested_hasRU`). -/
theorem footnote_5 {n : X → I} {x y z : X} (hxy : x ≠ y) (h : n x = n y) (hz : n z ≠ n x)
    {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) :
    (∀ v, HasRU (nestedLogit n lam₁ lam₂ v)) ↔ lam₂ ≤ lam₁ := by
  classical
  refine ⟨fun hv => ?_, fun hle v => (claim_3_4_nested_hasRU n h2 hle v).2⟩
  by_contra hlt
  have hθ : 1 < lam₂ / lam₁ := (one_lt_div h1).2 (not_le.1 hlt)
  let q : ℝ := 2 ^ (lam₂ / lam₁ - 1)
  have hq : 1 < q := Real.one_lt_rpow one_lt_two (sub_pos.2 hθ)
  have hq' : (2 : ℝ) ^ (lam₂ / lam₁) = 2 * q := by
    change _ = 2 * (2 : ℝ) ^ (lam₂ / lam₁ - 1)
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  let R : ℝ := 2 * q / (q - 1)
  have hR : 0 < R := div_pos (by linarith) (by linarith)
  have hRq : R * (q - 1) = 2 * q := div_mul_cancel₀ _ (sub_pos.2 hq).ne'
  have hzx : z ≠ x := fun he => hz (congrArg n he)
  have hzy : z ≠ y := fun he => hz ((congrArg n he).trans h.symm)
  let v : X → ℝ := fun w => if w = z then lam₁ * Real.log R else 0
  have vx : v x = 0 := ite_eq_right hzx.symm
  have vy : v y = 0 := ite_eq_right hzy.symm
  have vz : v z = lam₁ * Real.log R := ite_eq_left rfl
  have hreg := proposition_2_2 (hv v) {x, z} {x, y, z}
    (Finset.insert_subset_insert x (Finset.subset_insert y {z})) x (Finset.mem_insert_self x {z})
  have ez : Real.exp (v z / lam₂) ^ (lam₂ / lam₁) = R := by
    rw [vz, ← Real.exp_mul]
    have : lam₁ * Real.log R / lam₂ * (lam₂ / lam₁) = Real.log R := by field_simp
    rw [this, Real.exp_log hR]
  rw [nestedLogit_three h hz hxy, nestedLogit_pair hz, ez, vx, vy, zero_div, Real.exp_zero,
    Real.one_rpow, one_add_one_eq_two, hq', one_mul] at hreg
  change q / (2 * q + R) ≤ 1 / (1 + R) at hreg
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at hreg
  nlinarith

/-- The numbers of elements of `A` in the nests `{0, 1}` and `{2}`. -/
def nestCount (A : Finset (Fin 3)) (i : Fin 2) : ℕ :=
  (A.filter fun x => (![0, 0, 1] : Fin 3 → Fin 2) x = i).card

/-- **Footnote 5 is false for a single utility function** (Strzalecki, p. 35): with the nests
`{0, 1}` and `{2}` and `v = 0`, the nested logit model with `lam₁ = 1 < 2 = lam₂` has a random
utility representation. -/
theorem footnote_5_printed_false :
    HasRU (nestedLogit (![0, 0, 1] : Fin 3 → Fin 2) 1 2 fun _ => 0) := by
  let n : Fin 3 → Fin 2 := ![0, 0, 1]
  have hS : ∀ A i, nestSum n 2 (fun _ => 0) A i = nestCount A i := fun A i => by
    simp only [nestSum, zero_div, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hD : ∀ A, nestedSum n 1 2 (fun _ => 0) A =
      ((∑ i ∈ A.image n, nestCount A i ^ 2 : ℕ) : ℝ) := fun A => by
    simp only [nestedSum, hS, div_one, Nat.cast_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun i _ => Real.rpow_natCast _ 2
  have hP : ∀ A x, x ∈ A → (nestedLogit n 1 2 fun _ => 0).P A x =
      (nestCount A (n x) : ℝ) / ((∑ i ∈ A.image n, nestCount A i ^ 2 : ℕ) : ℝ) := fun A x hx => by
    rw [nestedLogit_apply n 1 2 _ hx, nestedProb_eq n 1 2 _ hx, hS, hD, zero_div, Real.exp_zero,
      one_mul, div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  refine (claim_2_2_three (by simp) _).2 fun A B hAB x hx => ?_
  have hpos : ∀ A : Finset (Fin 3), x ∈ A →
      (0 : ℝ) < ((∑ i ∈ A.image n, nestCount A i ^ 2 : ℕ) : ℝ) := fun A hx =>
    hD A ▸ nestedSum_pos n 1 2 (fun _ => 0) ⟨x, hx⟩
  rw [hP A x hx, hP B x (hAB hx), div_le_div_iff₀ (hpos B (hAB hx)) (hpos A hx)]
  have key : ∀ A B : Finset (Fin 3), A ⊆ B → ∀ x ∈ A,
      nestCount B ((![0, 0, 1] : Fin 3 → Fin 2) x) *
          ∑ i ∈ A.image (![0, 0, 1] : Fin 3 → Fin 2), nestCount A i ^ 2 ≤
        nestCount A ((![0, 0, 1] : Fin 3 → Fin 2) x) *
          ∑ i ∈ B.image (![0, 0, 1] : Fin 3 → Fin 2), nestCount B i ^ 2 := by
    decide +kernel
  exact_mod_cast key A B hAB x hx

/-! ### Correlation of the shocks -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The shocks are independent across nests** (Strzalecki, p. 35): the joint distribution function
on a menu is the product of the distribution functions on its nests. -/
theorem claim_3_4_independent_across {P : Measure Ω} {ε : Ω → X → ℝ} {n : X → I} {lam₁ lam₂ : ℝ}
    (h : IsNestedShock P ε n lam₁ lam₂) (A : Finset X) (e : X → ℝ) :
    P.real {ω | ∀ x ∈ A, ε ω x ≤ e x} =
      ∏ i ∈ A.image n, P.real {ω | ∀ x ∈ nest n A i, ε ω x ≤ e x} := by
  rw [h A e, nestedSum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h1 : (nest n A i).image n = {i} := by
    refine Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨(nest_nonempty hi).image n, fun j hj => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    exact (mem_nest.1 hx).2
  have h2 : nest n (nest n A i) i = nest n A i :=
    Finset.filter_true_of_mem fun x hx => (mem_nest.1 hx).2
  rw [h (nest n A i) e, nestedSum, h1, Finset.sum_singleton, nestSum, nestSum, h2]

/-- Strict subadditivity of `t ↦ t^θ` for `θ < 1`. -/
theorem add_rpow_lt {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hθ : θ < 1) :
    (p + q) ^ θ < p ^ θ + q ^ θ := by
  have h1 : (p + q) ^ (θ - 1) < p ^ (θ - 1) :=
    Real.rpow_lt_rpow_of_neg hp (by linarith) (by linarith)
  have h2 : (p + q) ^ (θ - 1) < q ^ (θ - 1) :=
    Real.rpow_lt_rpow_of_neg hq (by linarith) (by linarith)
  have h3 : ∀ {r : ℝ}, 0 < r → r ^ θ = r * r ^ (θ - 1) := fun hr => by
    rw [Real.rpow_sub_one hr.ne', mul_div_cancel₀ _ hr.ne']
  rw [h3 (add_pos hp hq), h3 hp, h3 hq, add_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left h1 hp) (mul_lt_mul_of_pos_left h2 hq)

/-- **The shocks are positively correlated within a nest** (Strzalecki, p. 35), if
`0 < lam₂ < lam₁`: for all `a` and `b` the event `ε(x) ≤ a, ε(y) ≤ b` has a higher probability than
under independence. -/
theorem claim_3_4_correlated_within {P : Measure Ω} {ε : Ω → X → ℝ} {n : X → I} {lam₁ lam₂ : ℝ}
    (h : IsNestedShock P ε n lam₁ lam₂) (h2 : 0 < lam₂) (h12 : lam₂ < lam₁) {x y : X}
    (hxy : x ≠ y) (hn : n x = n y) (a b : ℝ) :
    P.real {ω | ε ω x ≤ a} * P.real {ω | ε ω y ≤ b} < P.real {ω | ε ω x ≤ a ∧ ε ω y ≤ b} := by
  classical
  let e : X → ℝ := fun w => if w = x then a else b
  have ex : e x = a := ite_eq_left rfl
  have ey : e y = b := ite_eq_right hxy.symm
  have hone : ∀ w, P.real {ω | ε ω w ≤ e w} =
      Real.exp (-Real.exp (-e w / lam₂) ^ (lam₂ / lam₁)) := fun w => by
    have h1 := h {w} e
    have h3 : nest n {w} (n w) = {w} := by simp [nest, Finset.filter_singleton]
    simpa only [Finset.mem_singleton, forall_eq, nestedSum, Finset.image_singleton,
      Finset.sum_singleton, nestSum, h3] using h1
  have htwo : P.real {ω | ε ω x ≤ e x ∧ ε ω y ≤ e y} =
      Real.exp (-(Real.exp (-e x / lam₂) + Real.exp (-e y / lam₂)) ^ (lam₂ / lam₁)) := by
    have h1 := h {x, y} e
    have h3 : nest n {x, y} (n x) = {x, y} := by
      simp [nest, Finset.filter_insert, Finset.filter_singleton, ← hn]
    have h4 : ({x, y} : Finset X).image n = {n x} := by
      rw [Finset.image_insert, Finset.image_singleton, ← hn, Finset.pair_eq_singleton]
    simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, nestedSum, h4,
      Finset.sum_singleton, nestSum, h3, Finset.sum_pair hxy] using h1
  rw [← ex, ← ey, hone, hone, htwo, ← Real.exp_add]
  refine Real.exp_lt_exp.2 ?_
  have h5 := add_rpow_lt (Real.exp_pos (-e x / lam₂)) (Real.exp_pos (-e y / lam₂))
    ((div_lt_one (h2.trans h12)).2 h12)
  linarith

/-! ### The bus example -/

/-- **The bus example with nested logit** (Strzalecki, p. 35): with `v = 0`, the train `0` in its
own nest and the two buses `1`, `2` in the other nest, all choices from pairs are fifty-fifty, and
the train has the share `1 / (1 + 2^{lam₂/lam₁})` when all three alternatives are available. -/
theorem claim_3_4_buses (lam₁ lam₂ : ℝ) :
    let ρ := nestedLogit (![1, 0, 0] : Fin 3 → Fin 2) lam₁ lam₂ fun _ => 0
    ρ.P {0, 1} 0 = 1 / 2 ∧ ρ.P {0, 2} 0 = 1 / 2 ∧ ρ.P {1, 2} 1 = 1 / 2 ∧
      ρ.P {0, 1, 2} 0 = 1 / (1 + 2 ^ (lam₂ / lam₁)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nestedLogit_pair (by decide), zero_div, Real.exp_zero, Real.one_rpow]
    norm_num
  · rw [nestedLogit_pair (by decide), zero_div, Real.exp_zero, Real.one_rpow]
    norm_num
  · rw [nestedLogit_same (by decide) (by decide), zero_div, Real.exp_zero]
    norm_num
  · rw [show ({0, 1, 2} : Finset (Fin 3)) = {1, 2, 0} by decide,
      nestedLogit_three_other (by decide) (by decide) (by decide), zero_div, Real.exp_zero,
      Real.one_rpow, one_add_one_eq_two, add_comm]

/-- **The share of the train tends to `1/2` as the noise inside the nest vanishes.** -/
theorem claim_3_4_buses_limit (lam₁ : ℝ) :
    Tendsto (fun lam₂ => (nestedLogit (![1, 0, 0] : Fin 3 → Fin 2) lam₁ lam₂ fun _ => 0).P
      {0, 1, 2} 0) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simp only [(claim_3_4_buses lam₁ _).2.2.2]
  have h : Continuous fun lam₂ : ℝ => 1 / (1 + (2 : ℝ) ^ (lam₂ / lam₁)) := by
    refine continuous_const.div (continuous_const.add ((Real.continuous_const_rpow two_ne_zero).comp
      (continuous_id.div_const lam₁))) fun t => ?_
    have := Real.rpow_pos_of_pos two_pos (t / lam₁)
    positivity
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [zero_div, Real.rpow_zero, one_add_one_eq_two] at h1
  exact h1

/-- **Nested logit need not be an i.i.d. model** (Strzalecki, Figure 3.2, p. 36): with
`lam₁ ≠ lam₂` the model of the bus example is not an i.i.d. additive random utility model, hence
not logit. -/
theorem claim_3_4_not_iid {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h : lam₂ ≠ lam₁) :
    ¬ HasIIDARU (nestedLogit (![1, 0, 0] : Fin 3 → Fin 2) lam₁ lam₂ fun _ => 0) := fun hi => by
  obtain ⟨h01, h02, -, h3⟩ := claim_3_4_buses lam₁ lam₂
  have h4 := (example_3_11 hi (t := 0) (bb := 1) (rb := 2) (by decide) (by decide) (by decide)
    h01 h02).2.2
  rw [h3] at h4
  have h5 := Real.rpow_pos_of_pos two_pos (lam₂ / lam₁)
  rw [div_eq_div_iff (by linarith) (by norm_num)] at h4
  have h6 : (2 : ℝ) ^ (lam₂ / lam₁) = 2 ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith
  have h7 := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h6
  exact h ((div_eq_one_iff_eq h1.ne').1 h7)

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The function `H` of nested logit

Strzalecki, *Stochastic Choice Theory*, Appendix A.3.1 (pp. 167-168): logit and nested logit as
generalised extreme value models, with

`H(t) = ∑_i (∑_{x ∈ B_i} t_x^{α₂})^{α₁/α₂}`.

* `H` is homogeneous of degree `α₁` and tends to infinity with each coordinate.
* All mixed partial derivatives are computed (`mixedPartial_nestedH`). The book demands that the
  mixed partial derivative in `k` distinct variables is positive for odd `k` and negative for even
  `k`. For `α₁ ≤ α₂` this holds with weak inequalities (`claim_A_3_1_signs`). It is false with the
  strict ones: for logit all mixed derivatives with `k ≥ 2` are zero, and for nested logit those in
  variables of different nests (`claim_A_3_1_signs_printed_false`).
* For `α₁ ≤ α₂` there are shocks with this distribution, and they generate nested logit
  (`claim_A_3_1_nested`).
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} [Fintype X] {I : Type*} [DecidableEq I]

/-- The sum `∑_{x ∈ B_i} t_x^{α₂}` over a nest. -/
noncomputable def powerSum (n : X → I) (α₂ : ℝ) (t : X → ℝ) (i : I) : ℝ :=
  ∑ x ∈ nest n Finset.univ i, t x ^ α₂

/-- The function `H(t) = ∑_i (∑_{x ∈ B_i} t_x^{α₂})^{α₁/α₂}` (Strzalecki, p. 168). -/
noncomputable def nestedH (n : X → I) (α₁ α₂ : ℝ) (t : X → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.image n, powerSum n α₂ t i ^ (α₁ / α₂)

theorem powerSum_pos (n : X → I) (α₂ : ℝ) {t : X → ℝ} (ht : ∀ x, 0 < t x) {i : I}
    (hi : i ∈ Finset.univ.image n) : 0 < powerSum n α₂ t i :=
  Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (ht x) _) (nest_nonempty hi)

/-- **Logit is the case `α₁ = α₂ = α`** (Strzalecki, p. 168): `H(t) = ∑ t_x^α`. -/
theorem claim_A_3_1_logit (n : X → I) {α : ℝ} (hα : α ≠ 0) (t : X → ℝ) :
    nestedH n α α t = ∑ x, t x ^ α := by
  simp only [nestedH, div_self hα, Real.rpow_one, powerSum, nest]
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem n (Finset.mem_univ x)) _

/-- **`H` is homogeneous of degree `α₁`.** -/
theorem claim_A_3_1_homogeneous (n : X → I) (α₁ : ℝ) {α₂ : ℝ} (h2 : α₂ ≠ 0) :
    IsHomogeneousOn (nestedH n α₁ α₂) α₁ := by
  intro c hc t ht
  rw [nestedH, nestedH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h3 : powerSum n α₂ (fun x => c * t x) i = c ^ α₂ * powerSum n α₂ t i := by
    rw [powerSum, powerSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Real.mul_rpow hc.le (ht x).le
  rw [h3, Real.mul_rpow (Real.rpow_nonneg hc.le _) (powerSum_pos n α₂ ht hi).le,
    ← Real.rpow_mul hc.le, mul_div_cancel₀ _ h2]

/-- **`H` tends to infinity with every coordinate**, for fixed positive values of the others. -/
theorem claim_A_3_1_coercive [DecidableEq X] (n : X → I) {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h2 : 0 < α₂)
    {t : X → ℝ} (ht : ∀ x, 0 < t x) (x : X) :
    Tendsto (fun s => nestedH n α₁ α₂ (Function.update t x s)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop h1)
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hu : ∀ y, 0 < Function.update t x s y := fun y => by
    by_cases h : y = x
    · subst h
      rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact ht y
  have hi := Finset.mem_image_of_mem n (Finset.mem_univ x)
  have h3 : s ^ α₂ ≤ powerSum n α₂ (Function.update t x s) (n x) := by
    have h4 := Finset.single_le_sum (f := fun y => Function.update t x s y ^ α₂)
      (fun y _ => (Real.rpow_pos_of_pos (hu y) α₂).le)
      (show x ∈ nest n Finset.univ (n x) from mem_nest.2 ⟨Finset.mem_univ x, rfl⟩)
    simp only [Function.update_self] at h4
    exact h4
  have h5 : s ^ α₁ ≤ powerSum n α₂ (Function.update t x s) (n x) ^ (α₁ / α₂) := by
    have h6 := Real.rpow_le_rpow (Real.rpow_nonneg hs.le _) h3 (div_pos h1 h2).le
    rwa [← Real.rpow_mul hs.le, mul_div_cancel₀ _ h2.ne'] at h6
  exact h5.trans (Finset.single_le_sum
    (f := fun i => powerSum n α₂ (Function.update t x s) i ^ (α₁ / α₂))
    (fun i hi => (Real.rpow_pos_of_pos (powerSum_pos n α₂ hu hi) _).le) hi)

/-! ### The mixed partial derivatives -/

/-- The mixed partial derivative of `H` in the variables of the list `l`. -/
noncomputable def mixedPartial [DecidableEq X] (H : (X → ℝ) → ℝ) : List X → (X → ℝ) → ℝ
  | [], t => H t
  | x :: l, t => deriv (fun a => mixedPartial H l (Function.update t x a)) (t x)

/-- The product `θ (θ - 1) ⋯ (θ - k + 1)`. -/
noncomputable def fallingProd (θ : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (θ - j)

/-- The factor of the variable `x` in the nest `i`: `α₂ t_x^{α₂ - 1}` if `x ∈ B_i`, else zero. -/
noncomputable def nestFactor (n : X → I) (α₂ : ℝ) (t : X → ℝ) (i : I) (x : X) : ℝ :=
  if n x = i then α₂ * t x ^ (α₂ - 1) else 0

/-- The derivative of the sum over a nest in the variable `x`. -/
theorem powerSum_hasDerivAt [DecidableEq X] (n : X → I) (α₂ : ℝ) {t : X → ℝ} (ht : ∀ x, 0 < t x)
    (i : I) (x : X) : HasDerivAt (fun a => powerSum n α₂ (Function.update t x a) i)
      (nestFactor n α₂ t i x) (t x) := by
  have h2 : ∀ y ∈ nest n Finset.univ i, HasDerivAt (fun a => Function.update t x a y ^ α₂)
      (if y = x then α₂ * t x ^ (α₂ - 1) else 0) (t x) := by
    intro y _
    by_cases h : y = x
    · subst h
      rw [ite_eq_left rfl]
      simp only [Function.update_self]
      exact Real.hasDerivAt_rpow_const (Or.inl (ht y).ne')
    · rw [ite_eq_right h]
      simp only [Function.update_of_ne h]
      exact hasDerivAt_const _ _
  have h3 := HasDerivAt.fun_sum h2
  rw [Finset.sum_ite_eq'] at h3
  have h4 : x ∈ nest n Finset.univ i ↔ n x = i := by
    rw [mem_nest]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩
  simp only [h4] at h3
  exact h3

/-- **All mixed partial derivatives of `H`** on the positive orthant: for distinct variables
`x_1, …, x_k` and `θ = α₁/α₂` the derivative is
`∑_i θ (θ - 1) ⋯ (θ - k + 1) (∏_j α₂ t_{x_j}^{α₂ - 1} 1[x_j ∈ B_i]) S_i^{θ - k}`. -/
theorem mixedPartial_nestedH [DecidableEq X] (n : X → I) (α₁ α₂ : ℝ) :
    ∀ l : List X, l.Nodup → ∀ t : X → ℝ, (∀ x, 0 < t x) → mixedPartial (nestedH n α₁ α₂) l t =
      ∑ i ∈ Finset.univ.image n, fallingProd (α₁ / α₂) l.length *
        (l.map (nestFactor n α₂ t i)).prod * powerSum n α₂ t i ^ (α₁ / α₂ - l.length)
  | [], _, t, _ => by simp [mixedPartial, nestedH, fallingProd]
  | x :: l, hl, t, ht => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 hl
    have hev : (fun a => mixedPartial (nestedH n α₁ α₂) l (Function.update t x a)) =ᶠ[𝓝 (t x)]
        fun a => ∑ i ∈ Finset.univ.image n, fallingProd (α₁ / α₂) l.length *
          (l.map (nestFactor n α₂ t i)).prod *
            powerSum n α₂ (Function.update t x a) i ^ (α₁ / α₂ - l.length) := by
      filter_upwards [lt_mem_nhds (ht x)] with a ha
      rw [mixedPartial_nestedH n α₁ α₂ l hl _ fun y => ?_]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : l.map (nestFactor n α₂ (Function.update t x a) i) =
            l.map (nestFactor n α₂ t i) := List.map_congr_left fun y hy => by
          have hne : y ≠ x := fun h => hx (h ▸ hy)
          simp only [nestFactor, Function.update_of_ne hne]
        rw [h1]
      · by_cases h : y = x
        · subst h
          rwa [Function.update_self]
        · rw [Function.update_of_ne h]
          exact ht y
    rw [mixedPartial, hev.deriv_eq]
    refine (HasDerivAt.fun_sum fun i hi => ?_).deriv
    have hS := powerSum_pos n α₂ ht hi
    have h1 := (powerSum_hasDerivAt n α₂ ht i x).rpow_const (p := α₁ / α₂ - l.length)
      (Or.inl (by rw [Function.update_eq_self]; exact hS.ne'))
    rw [Function.update_eq_self] at h1
    refine (h1.const_mul (fallingProd (α₁ / α₂) l.length *
      (l.map (nestFactor n α₂ t i)).prod)).congr_deriv ?_
    rw [List.length_cons, List.map_cons, List.prod_cons, fallingProd, fallingProd,
      Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← sub_sub]
    ring

theorem fallingProd_sign {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ k : ℕ, 0 ≤ (-1) ^ k * fallingProd θ (k + 1)
  | 0 => by simpa [fallingProd] using h0
  | k + 1 => by
    have h2 := fallingProd_sign h0 h1 k
    have h3 : fallingProd θ (k + 1 + 1) = fallingProd θ (k + 1) * (θ - ((k + 1 : ℕ) : ℝ)) :=
      Finset.prod_range_succ _ _
    have h4 : 0 ≤ ((k + 1 : ℕ) : ℝ) - θ := by
      rw [Nat.cast_add, Nat.cast_one]
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have h5 := mul_nonneg h2 h4
    rw [h3, pow_succ]
    linarith

/-- **The signs of the mixed partial derivatives, corrected** (Strzalecki, p. 167): for
`0 < α₁ ≤ α₂` the mixed partial derivative of `H` in `k + 1` distinct variables is nonnegative if
`k + 1` is odd and nonpositive if `k + 1` is even. -/
theorem claim_A_3_1_signs [DecidableEq X] (n : X → I) {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ ≤ α₂)
    {l : List X} (hl : l.Nodup) {k : ℕ} (hk : l.length = k + 1) {t : X → ℝ} (ht : ∀ x, 0 < t x) :
    0 ≤ (-1) ^ k * mixedPartial (nestedH n α₁ α₂) l t := by
  have h2 := h1.trans_le h12
  rw [mixedPartial_nestedH n α₁ α₂ l hl t ht, Finset.mul_sum, hk]
  refine Finset.sum_nonneg fun i hi => ?_
  have h3 := fallingProd_sign (div_pos h1 h2).le ((div_le_one h2).2 h12) k
  have h4 : 0 ≤ (l.map (nestFactor n α₂ t i)).prod := by
    refine List.prod_nonneg fun a ha => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    rw [nestFactor]
    split_ifs
    · exact mul_nonneg h2.le (Real.rpow_nonneg (ht x).le _)
    · exact le_rfl
  have h5 := Real.rpow_nonneg (powerSum_pos n α₂ ht hi).le (α₁ / α₂ - ((k + 1 : ℕ) : ℝ))
  rw [← mul_assoc, ← mul_assoc]
  exact mul_nonneg (mul_nonneg h3 h4) h5

/-- **For variables in different nests the mixed partial derivatives are zero.** -/
theorem claim_A_3_1_cross_nests [DecidableEq X] (n : X → I) (α₁ α₂ : ℝ) {l : List X}
    (hl : l.Nodup) {x y : X} (hx : x ∈ l) (hy : y ∈ l) (hxy : n x ≠ n y) {t : X → ℝ}
    (ht : ∀ x, 0 < t x) : mixedPartial (nestedH n α₁ α₂) l t = 0 := by
  rw [mixedPartial_nestedH n α₁ α₂ l hl t ht]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (l.map (nestFactor n α₂ t i)).prod = 0 := by
    refine List.prod_eq_zero ?_
    by_cases h : n x = i
    · exact List.mem_map.2 ⟨y, hy, ite_eq_right fun h' => hxy (h.trans h'.symm)⟩
    · exact List.mem_map.2 ⟨x, hx, ite_eq_right h⟩
  rw [h1, mul_zero, zero_mul]

/-- **For logit all mixed partial derivatives in at least two variables are zero.** -/
theorem claim_A_3_1_logit_partials [DecidableEq X] {α : ℝ} (hα : α ≠ 0) {l : List X}
    (hl : l.Nodup) (h2 : 2 ≤ l.length) {t : X → ℝ} (ht : ∀ x, 0 < t x) :
    mixedPartial (fun t : X → ℝ => ∑ x, t x ^ α) l t = 0 := by
  have h1 : (fun t : X → ℝ => ∑ x, t x ^ α) = nestedH (fun _ : X => (0 : Fin 1)) α α :=
    funext fun t => (claim_A_3_1_logit _ hα t).symm
  rw [h1, mixedPartial_nestedH _ α α l hl t ht]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h3 : fallingProd (α / α) l.length = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 h2) (by rw [div_self hα, Nat.cast_one, sub_self])
  rw [h3, zero_mul, zero_mul]

/-- **The sign condition is false as printed** (Strzalecki, pp. 167-168): "negative for even `k`"
excludes logit, `H(t) = ∑ t_x^α`, and nested logit with at least two nests. -/
theorem claim_A_3_1_signs_printed_false :
    (∀ α : ℝ, 0 < α → ¬ mixedPartial (fun t : Fin 2 → ℝ => ∑ x, t x ^ α) [0, 1] 1 < 0) ∧
      ∀ α₁ α₂ : ℝ, ¬ mixedPartial (nestedH (![0, 0, 1] : Fin 3 → Fin 2) α₁ α₂) [0, 2] 1 < 0 := by
  refine ⟨fun α hα => ?_, fun α₁ α₂ => ?_⟩
  · exact (claim_A_3_1_logit_partials (X := Fin 2) (l := [0, 1]) (t := 1) hα.ne' (by decide) le_rfl
      fun _ => one_pos).not_lt
  · exact (claim_A_3_1_cross_nests (![0, 0, 1] : Fin 3 → Fin 2) α₁ α₂ (l := [0, 2]) (x := 0)
      (y := 2) (t := 1) (by decide) (by decide) (by decide) (by decide) fun _ => one_pos).not_lt

/-- **For `α₁ > α₂` the sign condition fails, even with weak inequalities**, if a nest has two
elements: the mixed derivative in two variables of one nest is positive. -/
theorem claim_A_3_1_reversed [DecidableEq X] (n : X → I) {α₁ α₂ : ℝ} (h2 : 0 < α₂) (h12 : α₂ < α₁)
    {x y : X} (hxy : x ≠ y) (hn : n x = n y) {t : X → ℝ} (ht : ∀ x, 0 < t x) :
    0 < mixedPartial (nestedH n α₁ α₂) [x, y] t := by
  have hθ : 1 < α₁ / α₂ := (one_lt_div h2).2 h12
  have hc : 0 < fallingProd (α₁ / α₂) 2 := by
    rw [fallingProd, Finset.prod_range_succ, Finset.prod_range_one, Nat.cast_zero, Nat.cast_one,
      sub_zero]
    exact mul_pos (one_pos.trans hθ) (sub_pos.2 hθ)
  have hf : ∀ w, 0 < α₂ * t w ^ (α₂ - 1) := fun w => mul_pos h2 (Real.rpow_pos_of_pos (ht w) _)
  rw [mixedPartial_nestedH n α₁ α₂ [x, y] (by simp [hxy]) t ht]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_cons,
    List.length_nil, zero_add]
  have hnn : ∀ i w, 0 ≤ nestFactor n α₂ t i w := fun i w => by
    rw [nestFactor]
    split_ifs
    · exact (hf w).le
    · exact le_rfl
  refine Finset.sum_pos' (fun i hi => ?_) ⟨n x, Finset.mem_image_of_mem n (Finset.mem_univ x), ?_⟩
  · exact mul_nonneg (mul_nonneg hc.le (mul_nonneg (hnn i x) (hnn i y)))
      (Real.rpow_nonneg (powerSum_pos n α₂ ht hi).le _)
  · have hi := Finset.mem_image_of_mem n (Finset.mem_univ x)
    refine mul_pos (mul_pos hc (mul_pos ?_ ?_)) (Real.rpow_pos_of_pos (powerSum_pos n α₂ ht hi) _)
    · rw [nestFactor, ite_eq_left rfl]
      exact hf x
    · rw [nestFactor, ite_eq_left hn.symm]
      exact hf y

/-! ### Nested logit as a generalised extreme value model -/

/-- Shocks with the nested distribution have the generalised extreme value distribution generated by
`H`, with `α₁ = 1/lam₁` and `α₂ = 1/lam₂`. -/
theorem IsNestedShock.isGEV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    {n : X → I} {α₁ α₂ : ℝ} (h : IsNestedShock P ε n α₁⁻¹ α₂⁻¹) :
    IsGEV P ε (nestedH n α₁ α₂) := by
  intro e
  have h1 := h Finset.univ e
  simp only [Finset.mem_univ, true_imp_iff] at h1
  rw [h1, nestedSum, nestedH]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : nestSum n α₂⁻¹ (fun x => -e x) Finset.univ i =
      powerSum n α₂ (fun x => Real.exp (-e x)) i := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_mul, div_inv_eq_mul]
  rw [h2, inv_div_inv]

/-- **Nested logit is a generalised extreme value model** (Strzalecki, pp. 36 and 168), for
`0 < α₁ ≤ α₂` (the book has `α₁ < α₂`; equality is logit): there are smooth shocks whose
distribution function is `exp(-H(e^{-ε}))`, and with every utility `v` they generate nested logit
with the noise parameters `1/α₁` and `1/α₂`, a random utility model. -/
theorem claim_A_3_1_nested (n : X → I) {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ ≤ α₂) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      IsGEV P ε (nestedH n α₁ α₂) ∧ ∀ v, ARURep P v ε (nestedLogit n α₁⁻¹ α₂⁻¹ v) := by
  obtain ⟨Ω, m, P, ε, h, hρ⟩ := claim_3_5_nested_shocks n (inv_pos.2 (h1.trans_le h12))
    (inv_anti₀ h1 h12)
  exact ⟨Ω, m, P, ε, h.isGEV, hρ⟩

/-- **The printed consumer surplus `log H(e^v)` is false** (Strzalecki, p. 168), even without the
constant `γ`: for one alternative with `v = 0` the shocks with `H(t) = t^α` have the surplus
`γ / α`, and `log H(1) = 0`. -/
theorem claim_A_3_1_surplus_printed_false {α : ℝ} (hα : 0 < α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin 1 → ℝ),
      IsProbabilityMeasure P ∧ IsGEV P ε (nestedH id α α) ∧
        socialSurplus P (fun ω x => 0 + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ ≠
          Real.log (nestedH id α α fun _ : Fin 1 => Real.exp 0) := by
  obtain ⟨Ω, m, P, ε, hG, hρ⟩ := claim_A_3_1_nested (id : Fin 1 → Fin 1) hα le_rfl
  have := (hρ 0).ru.isProb
  refine ⟨Ω, m, P, ε, this, hG, ?_⟩
  have hε := fun x => measurable_pi_iff.1 (hρ 0).measurable x
  rw [claim_A_3_1_surplus hε hα hG (claim_A_3_1_homogeneous id α hα.ne') fun _ => 0,
    claim_A_3_1_logit id hα.ne', Real.exp_zero, Fin.sum_univ_one, Real.one_rpow, Real.log_one,
    zero_add]
  exact (div_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant]) hα).ne'

end Strzalecki.LogitMixtures

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Logit and the entropy cost

Strzalecki, *Stochastic Choice Theory*, Definitions 3.34 and 3.35 and Proposition 3.36
(pp. 41-42): logit is the perturbed utility model whose cost is the negative entropy.

* The probability vectors on `X` are functions with finite support, so that `X` may be infinite; for
  a finite set `X` the entropy is the sum of the book (`entropy_eq_sum`).
* `proposition_3_36_noise` is the version with a noise parameter `lam`: the cost is `-lam H`, and
  the optimal value is `lam log ∑ exp(v(x)/lam)`, the log-sum expression of (3.2).
-/

namespace Strzalecki.LogitMixtures

open Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-- `p` belongs to `Δ(A)`: it is a probability vector on `X` that is concentrated on `A`. -/
structure IsProbOn (A : Finset X) (p : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  eq_zero : ∀ x ∉ A, p x = 0
  sum_eq_one : ∑ x ∈ A, p x = 1

theorem isProbOn_scf (ρ : SCF X) {A : Finset X} (hA : A.Nonempty) : IsProbOn A (ρ.P A) :=
  ⟨ρ.nonneg A, ρ.eq_zero A, ρ.sum_eq_one A hA⟩

/-- **Definition 3.34, perturbed utility** (Strzalecki, p. 41): for every menu `A` the probability
vector `ρ(·, A)` maximizes `∑_{x ∈ A} v(x) p(x) - c(p)` over `Δ(A)`. The cost `c` has values in
`(-∞, ∞]`. -/
structure PURep (v : X → ℝ) (c : (X → ℝ) → EReal) (ρ : SCF X) : Prop where
  cost_ne_bot : ∀ p, c p ≠ ⊥
  isMax : ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p →
    ((∑ x ∈ A, v x * p x : ℝ) : EReal) - c p ≤ ((∑ x ∈ A, v x * ρ.P A x : ℝ) : EReal) - c (ρ.P A)

/-- **Definition 3.35, entropy** (Strzalecki, p. 41): `H(p) = -∑ p(x) log p(x)`, with
`0 log 0 = 0`. The sum is over the (finite) support of `p`. -/
noncomputable def entropy (p : X → ℝ) : ℝ := ∑ᶠ x, Real.negMulLog (p x)

/-- The entropy for a finite set `X`, as in the book. -/
theorem entropy_eq_sum [Fintype X] (p : X → ℝ) : entropy p = -∑ x, p x * Real.log (p x) := by
  rw [entropy, finsum_eq_sum_of_fintype, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => neg_mul _ _

theorem IsProbOn.entropy_eq {A : Finset X} {p : X → ℝ} (h : IsProbOn A p) :
    entropy p = ∑ x ∈ A, Real.negMulLog (p x) := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_contra hxA
  exact hx (by simp only [h.eq_zero x hxA, Real.negMulLog_zero])

/-- The inequality `q log s - q log q ≤ s - q`, with equality only for `q = s`. -/
theorem gibbs_term {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) :
    q * Real.log s + Real.negMulLog q ≤ s - q ∧
      (q ≠ s → q * Real.log s + Real.negMulLog q < s - q) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp only [zero_mul, Real.negMulLog_zero, add_zero, sub_zero]
    exact ⟨hs.le, fun _ => hs⟩
  have h1 : q * Real.log s + Real.negMulLog q = q * Real.log (s / q) := by
    rw [Real.log_div hs.ne' hq.ne', Real.negMulLog]
    ring
  have h2 : s - q = q * (s / q - 1) := by field_simp
  rw [h1, h2]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hs hq)) hq.le,
    fun hne => mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hs hq) fun h => ?_) hq⟩
  exact hne ((div_eq_one_iff_eq hq.ne').1 h).symm

/-- **The log-sum formula is the maximum of utility plus entropy**: for `p ∈ Δ(A)`,
`∑ v p + lam H(p) ≤ lam log ∑ exp(v/lam)`, with equality iff `p` is the logit distribution. -/
theorem entropy_bound {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) {A : Finset X} (hA : A.Nonempty)
    {p : X → ℝ} (hp : IsProbOn A p) :
    ∑ x ∈ A, v x * p x + lam * entropy p ≤ lam * Real.log (∑ x ∈ A, Real.exp (v x / lam)) ∧
      (∑ x ∈ A, v x * p x + lam * entropy p = lam * Real.log (∑ x ∈ A, Real.exp (v x / lam)) ↔
        ∀ x ∈ A, p x = softmax (fun y => v y / lam) A x) := by
  let s := softmax (fun y => v y / lam) A
  let Z := ∑ x ∈ A, Real.exp (v x / lam)
  have hZ : 0 < Z := softmax_den_pos (fun y => v y / lam) hA
  have hs : ∀ x ∈ A, 0 < s x := fun x hx => softmax_pos _ hx
  have hlog : ∀ x ∈ A, Real.log (s x) = v x / lam - Real.log Z := fun x _ => by
    change Real.log (Real.exp (v x / lam) / Z) = _
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hsum : ∑ x ∈ A, (p x * Real.log (s x) + Real.negMulLog (p x)) =
      (∑ x ∈ A, v x * p x + lam * entropy p - lam * Real.log Z) / lam := by
    have h1 : ∑ x ∈ A, p x * Real.log (s x) = (∑ x ∈ A, v x * p x) / lam - Real.log Z := by
      calc ∑ x ∈ A, p x * Real.log (s x)
          = ∑ x ∈ A, (v x * p x / lam - p x * Real.log Z) :=
            Finset.sum_congr rfl fun x hx => by rw [hlog x hx]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hp.sum_eq_one,
              one_mul]
    rw [Finset.sum_add_distrib, h1, hp.entropy_eq]
    field_simp
    ring
  have hzero : ∑ x ∈ A, (s x - p x) = 0 := by
    rw [Finset.sum_sub_distrib, sum_softmax _ hA, hp.sum_eq_one, sub_self]
  have hle : ∀ x ∈ A, p x * Real.log (s x) + Real.negMulLog (p x) ≤ s x - p x :=
    fun x hx => (gibbs_term (hp.nonneg x) (hs x hx)).1
  have h1 := Finset.sum_le_sum hle
  rw [hsum, hzero, div_le_iff₀ hlam, zero_mul] at h1
  refine ⟨by linarith, fun heq x hx => ?_, fun h => ?_⟩
  · by_contra hne
    have h2 := Finset.sum_lt_sum hle ⟨x, hx, (gibbs_term (hp.nonneg x) (hs x hx)).2 hne⟩
    rw [hsum, hzero, div_lt_iff₀ hlam, zero_mul] at h2
    linarith
  · have h2 : ∑ x ∈ A, (p x * Real.log (s x) + Real.negMulLog (p x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [h x hx, Real.negMulLog]
      ring
    rw [hsum, div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · linarith
    · exact absurd h2 hlam.ne'

/-- **Proposition 3.36 with a noise parameter**: `ρ` is logit with utility `v` and noise parameter
`lam > 0` iff `ρ` is the perturbed utility model with utility `v` and cost `-lam H`; the highest
value is then `lam log ∑ exp(v(x)/lam)`. -/
theorem proposition_3_36_noise {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) (ρ : SCF X) :
    (HasLogit lam v ρ ↔ PURep v (fun p => ((-(lam * entropy p) : ℝ) : EReal)) ρ) ∧
      (HasLogit lam v ρ → ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, v x * ρ.P A x +
        lam * entropy (ρ.P A) = lam * Real.log (∑ x ∈ A, Real.exp (v x / lam))) := by
  have key : ∀ A : Finset X, A.Nonempty → HasLogit lam v ρ → ∑ x ∈ A, v x * ρ.P A x +
      lam * entropy (ρ.P A) = lam * Real.log (∑ x ∈ A, Real.exp (v x / lam)) := fun A hA h =>
    (entropy_bound hlam v hA (isProbOn_scf ρ hA)).2.2 ((equation_3_1 hlam v ρ).1 h A)
  refine ⟨⟨fun h => ⟨fun p => EReal.coe_ne_bot _, fun A hA p hp => ?_⟩, fun h => ?_⟩,
    fun h A hA => key A hA h⟩
  · rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add, sub_neg_eq_add,
      key A hA h]
    exact (entropy_bound hlam v hA hp).1
  · refine (equation_3_1 hlam v ρ).2 fun A x hx => ?_
    have hA : A.Nonempty := ⟨x, hx⟩
    obtain ⟨τ, hτ⟩ := claim_3_1_logit_exists hlam v
    have h1 := h.isMax A hA (τ.P A) (isProbOn_scf τ hA)
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add, sub_neg_eq_add,
      (entropy_bound hlam v hA (isProbOn_scf τ hA)).2.2 ((equation_3_1 hlam v τ).1 hτ A)] at h1
    have h2 := entropy_bound hlam v hA (isProbOn_scf ρ hA)
    exact h2.2.1 (le_antisymm h2.1 h1) x hx

/-- **Proposition 3.36** (Rockafellar; Anderson, de Palma and Thisse; Strzalecki, p. 42): `ρ` has a
logit representation with utility `v` iff `ρ` has a perturbed utility representation with utility
`v` and cost `-H`, the negative entropy. The set `X` is arbitrary. -/
theorem proposition_3_36 (v : X → ℝ) (ρ : SCF X) :
    HasLogit 1 v ρ ↔ PURep v (fun p => ((-entropy p : ℝ) : EReal)) ρ := by
  have h := (proposition_3_36_noise one_pos v ρ).1
  simpa only [one_mul] using h

/-- Perturbed utility models with the entropy cost exist for every `v`. -/
theorem claim_3_8_entropy_instance (v : X → ℝ) :
    ∃ ρ : SCF X, PURep v (fun p => ((-entropy p : ℝ) : EReal)) ρ :=
  (claim_3_1_logit_exists one_pos v).imp fun ρ h => (proposition_3_36 v ρ).1 h

/-- **The uniform distribution has the highest entropy** (Strzalecki, p. 41): for `p ∈ Δ(A)` the
entropy is at most `log |A|`, with equality iff `p` is uniform on `A`. -/
theorem claim_3_8_uniform {A : Finset X} (hA : A.Nonempty) {p : X → ℝ} (hp : IsProbOn A p) :
    entropy p ≤ Real.log A.card ∧ (entropy p = Real.log A.card ↔ ∀ x ∈ A, p x = 1 / A.card) := by
  have h := entropy_bound one_pos (fun _ => 0) hA hp
  simpa only [zero_mul, Finset.sum_const_zero, zero_add, one_mul, div_one, Real.exp_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, softmax] using h

end Strzalecki.LogitMixtures

set_option linter.style.longLine false
#print axioms Strzalecki.LogitMixtures.softmax
#print axioms Strzalecki.LogitMixtures.softmax_den_pos
#print axioms Strzalecki.LogitMixtures.softmax_nonneg
#print axioms Strzalecki.LogitMixtures.softmax_pos
#print axioms Strzalecki.LogitMixtures.sum_softmax
#print axioms Strzalecki.LogitMixtures.softmax_le_one
#print axioms Strzalecki.LogitMixtures.softmax_eq_inv
#print axioms Strzalecki.LogitMixtures.IsIIDGumbel
#print axioms Strzalecki.LogitMixtures.HasLogit
#print axioms Strzalecki.LogitMixtures.hasLogitRep_iff
#print axioms Strzalecki.LogitMixtures.gumbelNoise
#print axioms Strzalecki.LogitMixtures.isProbabilityMeasure_gumbelNoise
#print axioms Strzalecki.LogitMixtures.isIIDGumbel_gumbelNoise
#print axioms Strzalecki.LogitMixtures.IsIIDGumbel.real_argmaxEvent
#print axioms Strzalecki.LogitMixtures.IsIIDGumbel.isSmooth
#print axioms Strzalecki.LogitMixtures.equation_3_1
#print axioms Strzalecki.LogitMixtures.theorem_3_1
#print axioms Strzalecki.LogitMixtures.claim_3_1_logit_exists
#print axioms Strzalecki.LogitMixtures.IsLuceRep
#print axioms Strzalecki.LogitMixtures.isLuceRep_iff
#print axioms Strzalecki.LogitMixtures.LuceIIA
#print axioms Strzalecki.LogitMixtures.LuceIIACross
#print axioms Strzalecki.LogitMixtures.chosenFrom
#print axioms Strzalecki.LogitMixtures.ChoiceAxiom
#print axioms Strzalecki.LogitMixtures.claim_3_1_axioms_equivalent
#print axioms Strzalecki.LogitMixtures.luceIIA_iff_cross
#print axioms Strzalecki.LogitMixtures.deterministicSCF
#print axioms Strzalecki.LogitMixtures.deterministicSCF_apply
#print axioms Strzalecki.LogitMixtures.claim_3_1_footnote_2_printed_false
#print axioms Strzalecki.LogitMixtures.theorem_3_5_log
#print axioms Strzalecki.LogitMixtures.hasLogit_iff_isLuceRep
#print axioms Strzalecki.LogitMixtures.theorem_3_5
#print axioms Strzalecki.LogitMixtures.claim_3_1_conditional
#print axioms Strzalecki.LogitMixtures.claim_3_1_luce_unique
#print axioms Strzalecki.LogitMixtures.claim_3_1_logit_unique
#print axioms Strzalecki.LogitMixtures.tendsto_softmax_zero
#print axioms Strzalecki.LogitMixtures.claim_3_1_noise_zero
#print axioms Strzalecki.LogitMixtures.claim_3_1_noise_infinity
#print axioms Strzalecki.LogitMixtures.claim_3_1_noise_instance
#print axioms Strzalecki.LogitMixtures.integral_log_mul_exp_neg
#print axioms Strzalecki.LogitMixtures.integral_gumbel_id
#print axioms Strzalecki.LogitMixtures.integrable_gumbel_id
#print axioms Strzalecki.LogitMixtures.expectation_of_cdf
#print axioms Strzalecki.LogitMixtures.measurable_menuMax
#print axioms Strzalecki.LogitMixtures.IsIIDGumbel.real_max_le
#print axioms Strzalecki.LogitMixtures.proposition_3_6
#print axioms Strzalecki.LogitMixtures.proposition_3_6_centred
#print axioms Strzalecki.LogitMixtures.proposition_3_6_printed_false
#print axioms Strzalecki.LogitMixtures.claim_3_1_welfare_bound
#print axioms Strzalecki.LogitMixtures.claim_3_1_welfare_unbounded
#print axioms Strzalecki.LogitMixtures.claim_3_1_welfare_printed_false
#print axioms Strzalecki.LogitMixtures.share
#print axioms Strzalecki.LogitMixtures.GNPIIA
#print axioms Strzalecki.LogitMixtures.IsRich
#print axioms Strzalecki.LogitMixtures.chosenFrom_nonneg
#print axioms Strzalecki.LogitMixtures.share_nonneg
#print axioms Strzalecki.LogitMixtures.share_add
#print axioms Strzalecki.LogitMixtures.share_add_three
#print axioms Strzalecki.LogitMixtures.IsLuceRep.share
#print axioms Strzalecki.LogitMixtures.theorem_3_8_necessity
#print axioms Strzalecki.LogitMixtures.WeakerEq
#print axioms Strzalecki.LogitMixtures.Weaker
#print axioms Strzalecki.LogitMixtures.GNPIIA.weakerEq
#print axioms Strzalecki.LogitMixtures.GNPIIA.weaker
#print axioms Strzalecki.LogitMixtures.WeakerEq.refl
#print axioms Strzalecki.LogitMixtures.weakerEq_empty
#print axioms Strzalecki.LogitMixtures.Weaker.weakerEq
#print axioms Strzalecki.LogitMixtures.IsRich.exists_fresh
#print axioms Strzalecki.LogitMixtures.WeakerEq.trans
#print axioms Strzalecki.LogitMixtures.weaker_or_weakerEq
#print axioms Strzalecki.LogitMixtures.not_weaker_of_weakerEq
#print axioms Strzalecki.LogitMixtures.SameStrength
#print axioms Strzalecki.LogitMixtures.SameStrength.symm
#print axioms Strzalecki.LogitMixtures.SameStrength.weakerEq
#print axioms Strzalecki.LogitMixtures.GNPIIA.sameStrength
#print axioms Strzalecki.LogitMixtures.SameStrength.trans
#print axioms Strzalecki.LogitMixtures.exists_copy
#print axioms Strzalecki.LogitMixtures.share_pos
#print axioms Strzalecki.LogitMixtures.weaker_union_flip
#print axioms Strzalecki.LogitMixtures.not_weaker_union
#print axioms Strzalecki.LogitMixtures.SameStrength.union
#print axioms Strzalecki.LogitMixtures.Weaker.congr
#print axioms Strzalecki.LogitMixtures.weaker_union_right
#print axioms Strzalecki.LogitMixtures.WeakerEq.union
#print axioms Strzalecki.LogitMixtures.WeakerEq.union_union
#print axioms Strzalecki.LogitMixtures.share_mono
#print axioms Strzalecki.LogitMixtures.exists_copies
#print axioms Strzalecki.LogitMixtures.copyUnion
#print axioms Strzalecki.LogitMixtures.disjoint_copyUnion
#print axioms Strzalecki.LogitMixtures.chosenFrom_copyUnion
#print axioms Strzalecki.LogitMixtures.share_copyUnion
#print axioms Strzalecki.LogitMixtures.exists_measure
#print axioms Strzalecki.LogitMixtures.ratio_bound
#print axioms Strzalecki.LogitMixtures.theorem_3_8_sufficiency
#print axioms Strzalecki.LogitMixtures.theorem_3_8
#print axioms Strzalecki.LogitMixtures.theorem_3_8_instance
#print axioms Strzalecki.LogitMixtures.theorem_3_8_richness_needed
#print axioms Strzalecki.LogitMixtures.IIDShocks
#print axioms Strzalecki.LogitMixtures.IIDShocks.mk
#print axioms Strzalecki.LogitMixtures.IIDShocks.isProb
#print axioms Strzalecki.LogitMixtures.IIDShocks.indep
#print axioms Strzalecki.LogitMixtures.IIDShocks.law
#print axioms Strzalecki.LogitMixtures.IIDARURep
#print axioms Strzalecki.LogitMixtures.IIDARURep.aru
#print axioms Strzalecki.LogitMixtures.IIDARURep.iid
#print axioms Strzalecki.LogitMixtures.HasIIDARU
#print axioms Strzalecki.LogitMixtures.HasIIDARU.hasARU
#print axioms Strzalecki.LogitMixtures.exists_iidARU
#print axioms Strzalecki.LogitMixtures.claim_3_2_probit
#print axioms Strzalecki.LogitMixtures.claim_3_2_logit
#print axioms Strzalecki.LogitMixtures.differenceCDF
#print axioms Strzalecki.LogitMixtures.measurableSet_difference
#print axioms Strzalecki.LogitMixtures.differenceCDF_mono
#print axioms Strzalecki.LogitMixtures.measure_difference_eq
#print axioms Strzalecki.LogitMixtures.claim_3_2_symmetric
#print axioms Strzalecki.LogitMixtures.differenceCDF_zero
#print axioms Strzalecki.LogitMixtures.difference_small_pos
#print axioms Strzalecki.LogitMixtures.differenceCDF_eq_half
#print axioms Strzalecki.LogitMixtures.IIDARURep.law_absolutelyContinuous
#print axioms Strzalecki.LogitMixtures.equation_3_3
#print axioms Strzalecki.LogitMixtures.claim_3_2_half
#print axioms Strzalecki.LogitMixtures.Interchangeability
#print axioms Strzalecki.LogitMixtures.claim_3_2_interchangeability
#print axioms Strzalecki.LogitMixtures.IIDARURep.uniform
#print axioms Strzalecki.LogitMixtures.claim_3_2_equal_shares
#print axioms Strzalecki.LogitMixtures.example_3_11
#print axioms Strzalecki.LogitMixtures.claim_3_2_many_buses
#print axioms Strzalecki.LogitMixtures.claim_3_2_buses_instance
#print axioms Strzalecki.LogitMixtures.busOrder
#print axioms Strzalecki.LogitMixtures.busLaw
#print axioms Strzalecki.LogitMixtures.busOrder_spec
#print axioms Strzalecki.LogitMixtures.BusShares
#print axioms Strzalecki.LogitMixtures.example_3_13
#print axioms Strzalecki.LogitMixtures.claim_3_2_paradox
#print axioms Strzalecki.LogitMixtures.splitLaw
#print axioms Strzalecki.LogitMixtures.isProbabilityMeasure_splitLaw
#print axioms Strzalecki.LogitMixtures.ae_splitLaw
#print axioms Strzalecki.LogitMixtures.splitLaw_pos
#print axioms Strzalecki.LogitMixtures.claim_3_2_independent
#print axioms Strzalecki.LogitMixtures.example_3_13_printed
#print axioms Strzalecki.LogitMixtures.bandLaw
#print axioms Strzalecki.LogitMixtures.isProbabilityMeasure_bandLaw
#print axioms Strzalecki.LogitMixtures.example_3_13_independent
#print axioms Strzalecki.LogitMixtures.measurable_softmax
#print axioms Strzalecki.LogitMixtures.MixedLogitRep
#print axioms Strzalecki.LogitMixtures.MixedLogitRep.mk
#print axioms Strzalecki.LogitMixtures.MixedLogitRep.isProb
#print axioms Strzalecki.LogitMixtures.MixedLogitRep.eq_integral
#print axioms Strzalecki.LogitMixtures.HasMixedLogit
#print axioms Strzalecki.LogitMixtures.shockProb
#print axioms Strzalecki.LogitMixtures.MixedShockRep
#print axioms Strzalecki.LogitMixtures.MixedShockRep.mk
#print axioms Strzalecki.LogitMixtures.MixedShockRep.isProb
#print axioms Strzalecki.LogitMixtures.MixedShockRep.eq_integral
#print axioms Strzalecki.LogitMixtures.shockProb_gumbel
#print axioms Strzalecki.LogitMixtures.mixedLogitRep_iff
#print axioms Strzalecki.LogitMixtures.measurable_mixedUtility
#print axioms Strzalecki.LogitMixtures.real_mixed_argmaxEvent
#print axioms Strzalecki.LogitMixtures.mixed_isSmooth
#print axioms Strzalecki.LogitMixtures.MixedShockRep.aruRep
#print axioms Strzalecki.LogitMixtures.claim_3_3_ru
#print axioms Strzalecki.LogitMixtures.exists_mixedShockRep
#print axioms Strzalecki.LogitMixtures.claim_3_3_exists
#print axioms Strzalecki.LogitMixtures.claim_3_3_logit
#print axioms Strzalecki.LogitMixtures.proposition_3_15_general
#print axioms Strzalecki.LogitMixtures.proposition_3_15
#print axioms Strzalecki.LogitMixtures.claim_3_3_mixed_probit
#print axioms Strzalecki.LogitMixtures.claim_3_5_ru_closed
#print axioms Strzalecki.LogitMixtures.claim_3_5_closure
#print axioms Strzalecki.LogitMixtures.mixSCF
#print axioms Strzalecki.LogitMixtures.IsMixture
#print axioms Strzalecki.LogitMixtures.isMixture_self
#print axioms Strzalecki.LogitMixtures.isProbabilityMeasure_mixture
#print axioms Strzalecki.LogitMixtures.claim_3_3_ru_closed
#print axioms Strzalecki.LogitMixtures.claim_3_3_logit_mixture
#print axioms Strzalecki.LogitMixtures.IsDeterministicSen
#print axioms Strzalecki.LogitMixtures.IsDeterministicSen.hasRU
#print axioms Strzalecki.LogitMixtures.claim_3_3_sen
#print axioms Strzalecki.LogitMixtures.claim_3_3_not_closed
#print axioms Strzalecki.LogitMixtures.claim_3_3_not_ru
#print axioms Strzalecki.LogitMixtures.claim_3_3_not_ru_printed_false
#print axioms Strzalecki.LogitMixtures.claim_3_3_strictly_regular
#print axioms Strzalecki.LogitMixtures.claim_3_3_buses
#print axioms Strzalecki.LogitMixtures.claim_3_3_buses_limit
#print axioms Strzalecki.LogitMixtures.stableIntegrand
#print axioms Strzalecki.LogitMixtures.measurable_stableIntegrand
#print axioms Strzalecki.LogitMixtures.stableIntegrand_mem
#print axioms Strzalecki.LogitMixtures.integrableOn_stableIntegrand
#print axioms Strzalecki.LogitMixtures.stableConst
#print axioms Strzalecki.LogitMixtures.stableConst_pos
#print axioms Strzalecki.LogitMixtures.integral_stableIntegrand
#print axioms Strzalecki.LogitMixtures.stableScale
#print axioms Strzalecki.LogitMixtures.stableScale_pos
#print axioms Strzalecki.LogitMixtures.integral_stableIntegrand_scale
#print axioms Strzalecki.LogitMixtures.longUniform
#print axioms Strzalecki.LogitMixtures.isProbabilityMeasure_longUniform
#print axioms Strzalecki.LogitMixtures.stableFactor
#print axioms Strzalecki.LogitMixtures.measurable_stableFactor
#print axioms Strzalecki.LogitMixtures.stableFactor_mem
#print axioms Strzalecki.LogitMixtures.stableProd
#print axioms Strzalecki.LogitMixtures.measurable_stableProd
#print axioms Strzalecki.LogitMixtures.stableApprox
#print axioms Strzalecki.LogitMixtures.integral_stableApprox
#print axioms Strzalecki.LogitMixtures.tendsto_stableApprox
#print axioms Strzalecki.LogitMixtures.exists_stable_unit
#print axioms Strzalecki.LogitMixtures.exists_stable
#print axioms Strzalecki.LogitMixtures.shiftAt
#print axioms Strzalecki.LogitMixtures.shiftAt_zero
#print axioms Strzalecki.LogitMixtures.shiftAt_self
#print axioms Strzalecki.LogitMixtures.shiftAt_of_ne
#print axioms Strzalecki.LogitMixtures.shiftAt_add
#print axioms Strzalecki.LogitMixtures.max_shiftAt_le
#print axioms Strzalecki.LogitMixtures.surplus_hasDerivAt
#print axioms Strzalecki.LogitMixtures.choice_eq_deriv_log
#print axioms Strzalecki.LogitMixtures.IsGEV
#print axioms Strzalecki.LogitMixtures.IsHomogeneousOn
#print axioms Strzalecki.LogitMixtures.IsGEV.real_max_le
#print axioms Strzalecki.LogitMixtures.IsGEV.pos
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_surplus
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_choice
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_printed_gradient
#print axioms Strzalecki.LogitMixtures.inclusiveValue
#print axioms Strzalecki.LogitMixtures.nest
#print axioms Strzalecki.LogitMixtures.mem_nest
#print axioms Strzalecki.LogitMixtures.nestedProb
#print axioms Strzalecki.LogitMixtures.nestSum
#print axioms Strzalecki.LogitMixtures.nestedSum
#print axioms Strzalecki.LogitMixtures.nest_nonempty
#print axioms Strzalecki.LogitMixtures.nestSum_pos
#print axioms Strzalecki.LogitMixtures.nestedSum_pos
#print axioms Strzalecki.LogitMixtures.exp_inclusiveValue
#print axioms Strzalecki.LogitMixtures.nestedProb_eq
#print axioms Strzalecki.LogitMixtures.nestedProb_nonneg
#print axioms Strzalecki.LogitMixtures.sum_nestedProb_nest
#print axioms Strzalecki.LogitMixtures.nestedLogit
#print axioms Strzalecki.LogitMixtures.nestedLogit_apply
#print axioms Strzalecki.LogitMixtures.claim_3_4_two_stages
#print axioms Strzalecki.LogitMixtures.claim_3_4_constant
#print axioms Strzalecki.LogitMixtures.claim_3_4_equal_noise
#print axioms Strzalecki.LogitMixtures.claim_3_4_one_nest
#print axioms Strzalecki.LogitMixtures.IsNestedShock
#print axioms Strzalecki.LogitMixtures.nestedSum_sub
#print axioms Strzalecki.LogitMixtures.IsNestedShock.real_max_le
#print axioms Strzalecki.LogitMixtures.nestedSum_hasDerivAt
#print axioms Strzalecki.LogitMixtures.IsNestedShock.choice
#print axioms Strzalecki.LogitMixtures.claim_3_4_surplus
#print axioms Strzalecki.LogitMixtures.integral_infinitePi_prod
#print axioms Strzalecki.LogitMixtures.nestedShock
#print axioms Strzalecki.LogitMixtures.measurable_nestedShock
#print axioms Strzalecki.LogitMixtures.nestedShock_isNestedShock
#print axioms Strzalecki.LogitMixtures.nestedShock_isSmooth
#print axioms Strzalecki.LogitMixtures.claim_3_5_nested_shocks
#print axioms Strzalecki.LogitMixtures.claim_3_4_nested_hasRU
#print axioms Strzalecki.LogitMixtures.nestSum_two_of_three
#print axioms Strzalecki.LogitMixtures.nestedLogit_three
#print axioms Strzalecki.LogitMixtures.nestedLogit_three_other
#print axioms Strzalecki.LogitMixtures.nestedLogit_pair
#print axioms Strzalecki.LogitMixtures.nestedLogit_same
#print axioms Strzalecki.LogitMixtures.footnote_5
#print axioms Strzalecki.LogitMixtures.nestCount
#print axioms Strzalecki.LogitMixtures.footnote_5_printed_false
#print axioms Strzalecki.LogitMixtures.claim_3_4_independent_across
#print axioms Strzalecki.LogitMixtures.add_rpow_lt
#print axioms Strzalecki.LogitMixtures.claim_3_4_correlated_within
#print axioms Strzalecki.LogitMixtures.claim_3_4_buses
#print axioms Strzalecki.LogitMixtures.claim_3_4_buses_limit
#print axioms Strzalecki.LogitMixtures.claim_3_4_not_iid
#print axioms Strzalecki.LogitMixtures.powerSum
#print axioms Strzalecki.LogitMixtures.nestedH
#print axioms Strzalecki.LogitMixtures.powerSum_pos
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_logit
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_homogeneous
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_coercive
#print axioms Strzalecki.LogitMixtures.mixedPartial
#print axioms Strzalecki.LogitMixtures.fallingProd
#print axioms Strzalecki.LogitMixtures.nestFactor
#print axioms Strzalecki.LogitMixtures.powerSum_hasDerivAt
#print axioms Strzalecki.LogitMixtures.mixedPartial_nestedH
#print axioms Strzalecki.LogitMixtures.fallingProd_sign
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_signs
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_cross_nests
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_logit_partials
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_signs_printed_false
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_reversed
#print axioms Strzalecki.LogitMixtures.IsNestedShock.isGEV
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_nested
#print axioms Strzalecki.LogitMixtures.claim_A_3_1_surplus_printed_false
#print axioms Strzalecki.LogitMixtures.IsProbOn
#print axioms Strzalecki.LogitMixtures.IsProbOn.mk
#print axioms Strzalecki.LogitMixtures.IsProbOn.nonneg
#print axioms Strzalecki.LogitMixtures.IsProbOn.eq_zero
#print axioms Strzalecki.LogitMixtures.IsProbOn.sum_eq_one
#print axioms Strzalecki.LogitMixtures.isProbOn_scf
#print axioms Strzalecki.LogitMixtures.PURep
#print axioms Strzalecki.LogitMixtures.PURep.mk
#print axioms Strzalecki.LogitMixtures.PURep.cost_ne_bot
#print axioms Strzalecki.LogitMixtures.PURep.isMax
#print axioms Strzalecki.LogitMixtures.entropy
#print axioms Strzalecki.LogitMixtures.entropy_eq_sum
#print axioms Strzalecki.LogitMixtures.IsProbOn.entropy_eq
#print axioms Strzalecki.LogitMixtures.gibbs_term
#print axioms Strzalecki.LogitMixtures.entropy_bound
#print axioms Strzalecki.LogitMixtures.proposition_3_36_noise
#print axioms Strzalecki.LogitMixtures.proposition_3_36
#print axioms Strzalecki.LogitMixtures.claim_3_8_entropy_instance
#print axioms Strzalecki.LogitMixtures.claim_3_8_uniform
