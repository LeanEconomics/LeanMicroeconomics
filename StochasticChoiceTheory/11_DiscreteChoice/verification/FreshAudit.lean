import StrzaleckiLogitMixtures.LuceLogit
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import StrzaleckiLogitMixtures.NestedGEV
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Marginal
import CEFoundations.CyclicMonotonicity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import StrzaleckiLogitMixtures.GumbelSurplus
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import StrzaleckiLogitMixtures.EntropyCost
import Mathlib.MeasureTheory.Measure.Support
import CEStochasticChoice.IndependentUtility
import StrzaleckiLogitMixtures.IndependentARU
import Mathlib.Probability.Distributions.Gaussian.Basic
import StrzaleckiLogitMixtures.MixedLogit
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Moments.Covariance
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stochastic choice with attributes

Strzalecki, *Stochastic Choice Theory*, Sections 10.1 and 10.2 (pp. 139-142): stochastic choice
functions of the attributes of a fixed finite set `X` of alternatives (Definition 10.1), their
form as choice from menus of fixed size, attributes as the only relevant information (footnote 2,
corrected), independent additive random utility (Definition 10.2), its simple form
(Definition 10.3), conditional logit and the mother logit.

The space `E` of attributes is an arbitrary type; the book takes a subset of `ℝⁿ`.
-/

namespace Strzalecki.DiscreteChoice

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] {E : Type*}

/-- **Definition 10.1** (Strzalecki, p. 139). A **stochastic choice function with attributes**: for
every profile `ξ` of attributes a probability distribution `ρ.P ξ` on the finite set `X`; the book
writes `ρ(x, ξ)` for `ρ.P ξ x`. -/
structure AttributeSCF (X : Type*) [Fintype X] (E : Type*) where
  P : (X → E) → X → ℝ
  nonneg : ∀ ξ x, 0 ≤ P ξ x
  sum_eq_one : ∀ ξ, ∑ x, P ξ x = 1

/-- A stochastic choice function of the utilities `v ∈ ℝ^X`: the domain of Definition 10.3. -/
abbrev DemandSystem (X : Type*) [Fintype X] := AttributeSCF X ℝ

/-- Shares are at most one. -/
theorem AttributeSCF.le_one (ρ : AttributeSCF X E) (ξ : X → E) (x : X) : ρ.P ξ x ≤ 1 := by
  rw [← ρ.sum_eq_one ξ]
  exact Finset.single_le_sum (fun y _ => ρ.nonneg ξ y) (Finset.mem_univ x)

/-- Two goods have a joint share of at most one. -/
theorem AttributeSCF.add_le_one (ρ : AttributeSCF X E) (ξ : X → E) {x y : X} (h : x ≠ y) :
    ρ.P ξ x + ρ.P ξ y ≤ 1 := by
  classical
  rw [← ρ.sum_eq_one ξ, ← Finset.sum_pair (f := ρ.P ξ) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => ρ.nonneg ξ y

/-- The set `X` is nonempty, because the shares sum to one. -/
theorem AttributeSCF.nonempty (ρ : AttributeSCF X E) (ξ : X → E) : Nonempty X := by
  by_contra h
  have h1 := ρ.sum_eq_one ξ
  rw [not_nonempty_iff] at h
  simp at h1

/-- Two stochastic choice functions with attributes are equal if all shares are equal. -/
theorem AttributeSCF.ext_P {ρ τ : AttributeSCF X E} (h : ∀ ξ x, ρ.P ξ x = τ.P ξ x) : ρ = τ := by
  have h1 : ρ.P = τ.P := funext fun ξ => funext (h ξ)
  cases ρ
  cases τ
  cases h1
  rfl

/-! ### Attributes and menus -/

/-- The menu of the versions `(x, ξ_x)` of the goods with the attributes `ξ`
(Strzalecki, p. 140). -/
def attributeMenu (ξ : X → E) : Finset (X × E) :=
  Finset.univ.map ⟨fun x => (x, ξ x), fun _ _ h => congrArg Prod.fst h⟩

/-- The menu of the profile `ξ` contains the version `(x, ξ_x)` of each good and nothing else. -/
theorem mem_attributeMenu {ξ : X → E} {a : X × E} : a ∈ attributeMenu ξ ↔ a.2 = ξ a.1 := by
  constructor
  · intro h
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 h
    rfl
  · intro h
    exact Finset.mem_map.2 ⟨a.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

/-- Different profiles have different menus. -/
theorem attributeMenu_injective : Function.Injective (attributeMenu (X := X) (E := E)) :=
  fun ξ ζ h => funext fun x =>
    mem_attributeMenu.1 (h ▸ mem_attributeMenu.2 rfl : ((x, ξ x) : X × E) ∈ attributeMenu ζ)

/-- **Attribute variation is menu variation on menus of a fixed size** (Strzalecki, p. 140): every
stochastic choice function with attributes is the restriction of a stochastic choice function on
finite menus of pairs `(x, e)` to the menus `{(x, ξ_x) : x ∈ X}`, all of size `|X|`. -/
theorem claim_10_1_menu_form (ρ : AttributeSCF X E) : ∃ τ : SCF (X × E), ∀ ξ : X → E,
    (attributeMenu ξ).card = Fintype.card X ∧
      ∀ x, τ.P (attributeMenu ξ) (x, ξ x) = ρ.P ξ x := by
  classical
  let r : Finset (X × E) → X × E → ℝ := fun A a =>
    if h : ∃ ξ, attributeMenu ξ = A then ρ.P h.choose a.1 else (A.card : ℝ)⁻¹
  have hr : ∀ ξ a, r (attributeMenu ξ) a = ρ.P ξ a.1 := fun ξ a => by
    have h : ∃ ζ, attributeMenu ζ = attributeMenu ξ := ⟨ξ, rfl⟩
    have h1 : r (attributeMenu ξ) a = ρ.P h.choose a.1 := dite_eq_left h
    rw [h1, attributeMenu_injective h.choose_spec]
  have h0 : ∀ A, ∀ a ∈ A, 0 ≤ r A a := fun A a _ => by
    simp only [r]
    split_ifs with h
    · exact ρ.nonneg _ _
    · positivity
  have h1 : ∀ A : Finset (X × E), A.Nonempty → ∑ a ∈ A, r A a = 1 := fun A hA => by
    by_cases h : ∃ ξ, attributeMenu ξ = A
    · obtain ⟨ξ, rfl⟩ := h
      simp only [hr]
      rw [attributeMenu, Finset.sum_map]
      exact ρ.sum_eq_one ξ
    · have h2 : ∀ a ∈ A, r A a = (A.card : ℝ)⁻¹ := fun a _ => dite_eq_right h
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne')
  refine ⟨SCF.mk' r h0 h1, fun ξ => ⟨Finset.card_map _, fun x => ?_⟩⟩
  rw [SCF.mk'_apply (mem_attributeMenu.2 rfl), hr]

/-! ### Labels do not matter -/

/-- **Only the attributes matter** (Strzalecki, p. 140): permuting the labels of the alternatives
permutes the shares. In the profile `ξ ∘ perm` the alternative `x` has the attributes that `perm x`
has in `ξ`, so its share is the share of `perm x` in `ξ`. -/
def LabelFree (ρ : AttributeSCF X E) : Prop :=
  ∀ (perm : Equiv.Perm X) (ξ : X → E) (x : X), ρ.P (fun y => ξ (perm y)) x = ρ.P ξ (perm x)

/-- **Footnote 2 as printed** (Strzalecki, p. 140): `ρ(x, ξ) = ρ(perm(x), ξ^perm)` with
`ξ^perm_x = ξ_{perm(x)}`. -/
def LabelFreePrinted (ρ : AttributeSCF X E) : Prop :=
  ∀ (perm : Equiv.Perm X) (ξ : X → E) (x : X), ρ.P ξ x = ρ.P (fun y => ξ (perm y)) (perm x)

/-- **The printed condition of footnote 2 is too strong** (Strzalecki, p. 140): with three or more
alternatives it only holds if all shares are equal, for all attributes. (The two conditions
agree for permutations that are their own inverse, but not for cycles of length three.) -/
theorem claim_10_1_footnote_2_printed_false {ρ : AttributeSCF X E} (h : LabelFreePrinted ρ)
    (hX : 3 ≤ Fintype.card X) (ξ : X → E) (x : X) : ρ.P ξ x = (Fintype.card X : ℝ)⁻¹ := by
  classical
  have key : ∀ (b c : X) (ζ : X → E), ρ.P ζ b = ρ.P ζ c := by
    intro b c ζ
    by_cases hbc : b = c
    · rw [hbc]
    obtain ⟨a, ha⟩ : ∃ a, a ∉ ({b, c} : Finset X) := by
      by_contra hne
      push Not at hne
      have h1 : Finset.univ ⊆ ({b, c} : Finset X) := fun a _ => hne a
      have h2 := Finset.card_le_card h1
      rw [Finset.card_univ, Finset.card_pair hbc] at h2
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨hab, hac⟩ := ha
    let σ : Equiv.Perm X := Equiv.swap a b
    let τ : Equiv.Perm X := Equiv.swap b c
    let ζ' : X → E := fun y => ζ ((σ * τ).symm y)
    have h1 := h (σ * τ) ζ' a
    have h2 := h σ ζ' a
    have h3 := h τ (fun y => ζ' (σ y)) (σ a)
    have h4 : (fun y => ζ' ((σ * τ) y)) = ζ := funext fun y =>
      congrArg ζ ((σ * τ).symm_apply_apply y)
    have h5 : (fun y => ζ' (σ (τ y))) = ζ := h4
    have e1 : (σ * τ) a = b := by
      simp [σ, τ, Equiv.swap_apply_of_ne_of_ne hab hac]
    have e2 : τ (σ a) = c := by simp [σ, τ]
    rw [h4, e1] at h1
    rw [h5, e2] at h3
    rw [← h1, h2, h3]
  have h1 := ρ.sum_eq_one ξ
  rw [Finset.sum_congr rfl fun y _ => key y x ξ, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- **If only attributes matter, identical goods have identical shares** (Strzalecki, p. 140); this
is why the assumption is restrictive. -/
theorem claim_10_1_identical_attributes {ρ : AttributeSCF X E} (h : LabelFree ρ) {ξ : X → E}
    {x y : X} (hxy : ξ x = ξ y) : ρ.P ξ x = ρ.P ξ y := by
  classical
  have h1 := h (Equiv.swap x y) ξ x
  have h2 : (fun z => ξ (Equiv.swap x y z)) = ξ := funext fun z => by
    by_cases hx : z = x
    · rw [hx, Equiv.swap_apply_left, hxy]
    · by_cases hy : z = y
      · rw [hy, Equiv.swap_apply_right, hxy]
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  rwa [h2, Equiv.swap_apply_left] at h1

/-- **Including the brand among the attributes makes the assumption harmless** (Strzalecki,
p. 140): every stochastic choice function with attributes in `E` comes from a label-free one with
attributes in `E × X`, at the profiles where the second attribute of `x` is the brand `x`. -/
theorem claim_10_1_brands (ρ : AttributeSCF X E) : ∃ τ : AttributeSCF X (E × X), LabelFree τ ∧
    ∀ ξ x, τ.P (fun y => (ξ y, y)) x = ρ.P ξ x := by
  classical
  let r : (X → E × X) → X → ℝ := fun ζ x =>
    if h : Function.Bijective (fun y => (ζ y).2) then
      ρ.P (fun y => (ζ ((Equiv.ofBijective _ h).symm y)).1) (ζ x).2 else (Fintype.card X : ℝ)⁻¹
  refine ⟨⟨r, fun ζ x => ?_, fun ζ => ?_⟩, fun perm ζ x => ?_, fun ξ x => ?_⟩
  · simp only [r]
    split_ifs with h
    · exact ρ.nonneg _ _
    · positivity
  · by_cases h : Function.Bijective (fun y => (ζ y).2)
    · simp only [r, dite_eq_left h]
      exact (Equiv.sum_comp (Equiv.ofBijective _ h)
        (ρ.P (fun y => (ζ ((Equiv.ofBijective _ h).symm y)).1))).trans (ρ.sum_eq_one _)
    · simp only [r, dite_eq_right h]
      have : Nonempty X := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact h ⟨fun a => (IsEmpty.false a).elim, fun a => (IsEmpty.false a).elim⟩
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · by_cases h : Function.Bijective (fun y => (ζ y).2)
    · have h' : Function.Bijective (fun y => (ζ (perm y)).2) := h.comp perm.bijective
      simp only [r, dite_eq_left h, dite_eq_left h']
      congr 1
      funext y
      have e : perm ((Equiv.ofBijective _ h').symm y) = (Equiv.ofBijective _ h).symm y := by
        apply (Equiv.ofBijective _ h).injective
        rw [Equiv.apply_symm_apply]
        exact (Equiv.ofBijective _ h').apply_symm_apply y
      rw [e]
    · have h' : ¬ Function.Bijective (fun y => (ζ (perm y)).2) := fun hb => h <| by
        have h1 := hb.comp perm.symm.bijective
        simpa [Function.comp_def] using h1
      simp only [r, dite_eq_right h, dite_eq_right h']
  · have h : Function.Bijective fun y : X => ((ξ y, y) : E × X).2 := Function.bijective_id
    have e : ∀ y, (Equiv.ofBijective _ h).symm y = y := fun y =>
      (Equiv.ofBijective _ h).injective (by rw [Equiv.apply_symm_apply]; rfl)
    simp only [r, dite_eq_left h, e]

/-! ### Independent additive random utility -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition 10.2** (Strzalecki, pp. 140-141). `ρ` is represented by the **independent additive
random utility** `U(x, ξ_x) = v_x(ξ_x) + ε(x)`: the functions `v_x` are deterministic and the
distribution of `ε` is smooth and does not depend on `ξ`. -/
structure IARURep (P : Measure Ω) (v : X → E → ℝ) (ε : Ω → X → ℝ) (ρ : AttributeSCF X E) where
  isProb : IsProbabilityMeasure P
  measurable : Measurable ε
  smooth : IsSmooth P ε
  prob_eq : ∀ ξ x, ρ.P ξ x =
    P.real (argmaxEvent (fun ω y => v y (ξ y) + ε ω y) Finset.univ x)

/-- **Definition 10.2** (Strzalecki, p. 140): `ρ ∼ IARU`. -/
def HasIARU (ρ : AttributeSCF X E) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
  (P : Measure Ω) (v : X → E → ℝ) (ε : Ω → X → ℝ), IARURep P v ε ρ

/-- **Definition 10.3** (Strzalecki, p. 141). `ρ` is represented by the **simple IARU** with shocks
`ε`: `ρ(x, v) = P(v(x) + ε(x) = max_y (v(y) + ε(y)))` for all `v ∈ ℝ^X`. -/
structure SimpleIARURep (P : Measure Ω) (ε : Ω → X → ℝ) (ρ : DemandSystem X) : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable ε
  smooth : IsSmooth P ε
  prob_eq : ∀ v x, ρ.P v x = P.real (argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x)

/-- **Definition 10.3** (Strzalecki, p. 141): `ρ` has a simple IARU representation. -/
def HasSimpleIARU (ρ : DemandSystem X) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
  (P : Measure Ω) (ε : Ω → X → ℝ), SimpleIARURep P ε ρ

/-- **Simple IARU is the special case of IARU** in which the attribute of a good is its utility
(Strzalecki, p. 141). -/
theorem claim_10_2_simple_is_iaru (P : Measure Ω) (ε : Ω → X → ℝ) (ρ : DemandSystem X) :
    SimpleIARURep P ε ρ ↔ IARURep P (fun _ t => t) ε ρ :=
  ⟨fun h => ⟨h.isProb, h.measurable, h.smooth, h.prob_eq⟩,
    fun h => ⟨h.isProb, h.measurable, h.smooth, h.prob_eq⟩⟩

/-- **The mapping from utilities to shares** (Strzalecki, p. 141): smooth shocks define a choice
function `ρ(x, v)` of the utilities. -/
noncomputable def simpleDemand [Nonempty X] (P : Measure Ω) [IsProbabilityMeasure P] {ε : Ω → X → ℝ}
    (hε : Measurable ε) (h : IsSmooth P ε) : DemandSystem X where
  P v x := P.real (argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x)
  nonneg _ _ := measureReal_nonneg
  sum_eq_one v := (h.isProper hε v).sum_real_argmaxEvent
    (measurable_pi_iff.2 fun x => (measurable_pi_iff.1 hε x).const_add (v x)) Finset.univ_nonempty

/-- Smooth shocks represent the choice function that they define. -/
theorem simpleDemand_rep [Nonempty X] (P : Measure Ω) [IsProbabilityMeasure P] {ε : Ω → X → ℝ}
    (hε : Measurable ε) (h : IsSmooth P ε) : SimpleIARURep P ε (simpleDemand P hε h) :=
  ⟨inferInstance, hε, h, fun _ _ => rfl⟩

/-- **IARU through its simple form** (Strzalecki, p. 141): `ρ ∼ IARU` with utilities `v` and shocks
`ε` iff `ρ(x, ξ) = ρ₀(x, (v_y(ξ_y))_y)` for the simple IARU `ρ₀` with the same shocks. -/
theorem claim_10_2_intermediate {P : Measure Ω} {v : X → E → ℝ} {ε : Ω → X → ℝ}
    {ρ₀ : DemandSystem X} (h : SimpleIARURep P ε ρ₀) (ρ : AttributeSCF X E) :
    IARURep P v ε ρ ↔ ∀ ξ x, ρ.P ξ x = ρ₀.P (fun y => v y (ξ y)) x :=
  ⟨fun h1 ξ x => (h1.prob_eq ξ x).trans (h.prob_eq _ x).symm,
    fun h1 => ⟨h.isProb, h.measurable, h.smooth, fun ξ x => (h1 ξ x).trans (h.prob_eq _ x)⟩⟩

/-- At every profile the shares of IARU are the choice probabilities from `X` of an additive random
utility in the sense of Definition 1.11. -/
theorem IARURep.exists_aru {P : Measure Ω} {v : X → E → ℝ} {ε : Ω → X → ℝ} {ρ : AttributeSCF X E}
    (h : IARURep P v ε ρ) (ξ : X → E) : ∃ τ : SCF X, ARURep P (fun y => v y (ξ y)) ε τ ∧
      ∀ x, ρ.P ξ x = τ.P Finset.univ x := by
  have := h.isProb
  obtain ⟨τ, hτ⟩ := exists_aruRep P h.measurable h.smooth fun y => v y (ξ y)
  exact ⟨τ, hτ, fun x => (h.prob_eq ξ x).trans (hτ.ru.prob_eq _ x (Finset.mem_univ x)).symm⟩

/-- **Footnote 4** (Strzalecki, p. 141): in a random utility model with attributes the distribution
of the utilities has to depend on the attributes, otherwise the shares are constant. -/
theorem claim_10_2_footnote_4 {ρ : AttributeSCF X E} {μ : (X → E) → Measure (X → ℝ)}
    (h : ∀ ξ x, ρ.P ξ x = (μ ξ).real (utilityEvent Finset.univ x)) (hμ : ∀ ξ ζ, μ ξ = μ ζ)
    (ξ ζ : X → E) : ρ.P ξ = ρ.P ζ := funext fun x => by rw [h ξ x, h ζ x, hμ ξ ζ]

/-! ### Conditional logit and the mother logit -/

/-- The logit shares `e^{v(x)} / ∑_y e^{v(y)}` as a function of the utilities. -/
noncomputable def logitDemand (X : Type*) [Fintype X] [Nonempty X] : DemandSystem X where
  P v x := softmax v Finset.univ x
  nonneg v x := softmax_nonneg v _ x
  sum_eq_one v := sum_softmax v Finset.univ_nonempty

/-- **Logit is a simple IARU** with i.i.d. Gumbel shocks (Strzalecki, pp. 141-142). -/
theorem claim_10_2_logit [Nonempty X] {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) : SimpleIARURep P ε (logitDemand X) := by
  have h1 := h.1.isProbabilityMeasure
  have h2 := h.isSmooth hε one_ne_zero
  simp only [one_mul] at h2
  refine ⟨h1, measurable_pi_iff.2 hε, h2, fun v x => ?_⟩
  have h3 := h.real_argmaxEvent hε one_pos v (Finset.mem_univ x)
  simp only [one_mul, div_one] at h3
  exact h3.symm

/-- Logit has a simple IARU representation. -/
theorem logitDemand_hasSimpleIARU [Nonempty X] : HasSimpleIARU (logitDemand X) :=
  ⟨X → ℝ, inferInstance, gumbelNoise X, fun e => e,
    claim_10_2_logit (isIIDGumbel_gumbelNoise X) fun x => measurable_pi_apply x⟩

/-- **Conditional logit** (Strzalecki, pp. 141-142): with i.i.d. Gumbel shocks and
`v_x(ξ) = β_{x0} + ⟨β, ξ_x⟩` the shares are the logit formula. The intercepts `β_{x0}` are the fixed
effects. -/
theorem claim_10_2_conditional_logit [Nonempty X] {n : ℕ} {P : Measure Ω} {ε : Ω → X → ℝ}
    (h : IsIIDGumbel P ε) (hε : ∀ x, Measurable fun ω => ε ω x) (β₀ : X → ℝ) (β : Fin n → ℝ)
    (ρ : AttributeSCF X (Fin n → ℝ)) :
    IARURep P (fun x e => β₀ x + β ⬝ᵥ e) ε ρ ↔ ∀ ξ x, ρ.P ξ x =
      Real.exp (β₀ x + β ⬝ᵥ ξ x) / ∑ y, Real.exp (β₀ y + β ⬝ᵥ ξ y) :=
  claim_10_2_intermediate (claim_10_2_logit h hε) ρ

/-- **The mother logit has no content beyond positivity** (Strzalecki, p. 142): `ρ` has the form
`U(x, ξ) = v_x(ξ) + ε_x` with Gumbel shocks and functions `v_x` of the attributes of all goods iff
all shares are positive. -/
theorem claim_10_2_mother_logit [Nonempty X] {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) (ρ : AttributeSCF X E) :
    (∃ v : X → (X → E) → ℝ, ∀ ξ x, ρ.P ξ x =
      P.real (argmaxEvent (fun ω y => v y ξ + ε ω y) Finset.univ x)) ↔ ∀ ξ x, 0 < ρ.P ξ x := by
  have h1 : ∀ (w : X → ℝ) x, P.real (argmaxEvent (fun ω y => w y + ε ω y) Finset.univ x) =
      softmax w Finset.univ x := fun w x => ((claim_10_2_logit h hε).prob_eq w x).symm
  simp only [h1]
  constructor
  · rintro ⟨v, hv⟩ ξ x
    rw [hv]
    exact softmax_pos _ (Finset.mem_univ x)
  · intro hpos
    refine ⟨fun x ξ => Real.log (ρ.P ξ x), fun ξ x => ?_⟩
    simp only [softmax, Real.exp_log (hpos ξ _)]
    rw [ρ.sum_eq_one, div_one]

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conditions on demand systems

Strzalecki, *Stochastic Choice Theory*, Sections 10.5 and 10.8 (pp. 143-150): the conditions (i)-(v)
of Theorem 10.5 (translation invariance, zero limit demand, symmetric partials, gross substitutes,
alternating signs of the partials), cyclic monotonicity (Definition 10.6) and positive
definiteness of the Jacobian, together with the calculus of partial derivatives that they need.

* `mixedPartial f [x₁, …, x_k]` of `Strzalecki.LogitMixtures` is `∂^k f / ∂v_{x₁} ⋯ ∂v_{x_k}`.
* *Full limit demand*, `ρ(x, v) → 1` as `v_x → ∞`, is not in the book. It is what has to replace
  condition (ii), see `theorem_10_5_printed_false_if`.
* The weak forms of (iv) and (v) have `≤` in place of `<`.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology Strzalecki.LogitMixtures

variable {X : Type*} [DecidableEq X]

/-! ### Partial derivatives -/

/-- The derivative along a coordinate is the Fréchet derivative at a unit vector. -/
theorem hasDerivAt_update_comp [Finite X] {f : (X → ℝ) → ℝ} {v : X → ℝ} {y : X} {a : ℝ}
    (h : DifferentiableAt ℝ f (Function.update v y a)) :
    HasDerivAt (fun s => f (Function.update v y s))
      (fderiv ℝ f (Function.update v y a) (Pi.single y 1)) a := by
  have := Fintype.ofFinite X
  exact h.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_update v y a)

/-- The partial derivative in terms of the Fréchet derivative. -/
theorem mixedPartial_cons_eq [Finite X] {f : (X → ℝ) → ℝ} {l : List X}
    (h : Differentiable ℝ (mixedPartial f l)) (y : X) (v : X → ℝ) :
    mixedPartial f (y :: l) v = fderiv ℝ (mixedPartial f l) v (Pi.single y 1) := by
  have h1 := hasDerivAt_update_comp (v := v) (y := y) (a := v y) (h _)
  rw [Function.update_eq_self] at h1
  exact h1.deriv

variable [Fintype X]

/-- A function with `|l| + k` continuous derivatives has mixed partial derivatives along `l` with
`k` continuous derivatives. -/
theorem contDiff_mixedPartial {f : (X → ℝ) → ℝ} : ∀ (l : List X) (k : ℕ),
    ContDiff ℝ ((l.length + k : ℕ) : ℕ∞) f → ContDiff ℝ (k : ℕ∞) (mixedPartial f l)
  | [], k, h => by simpa [mixedPartial] using h
  | y :: l, k, h => by
    have h1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (mixedPartial f l) :=
      contDiff_mixedPartial l (k + 1) (by
        have e : (y :: l).length + k = l.length + (k + 1) := by simp; omega
        rwa [e] at h)
    have h2 : Differentiable ℝ (mixedPartial f l) := h1.differentiable (by simp)
    rw [show mixedPartial f (y :: l) = fun v => fderiv ℝ (mixedPartial f l) v (Pi.single y 1) from
      funext fun v => mixedPartial_cons_eq h2 y v]
    exact (h1.fderiv_right (m := (k : ℕ∞)) (by norm_cast)).clm_apply contDiff_const

/-- The mixed partial derivative along `y :: l` is a derivative of the one along `l`. -/
theorem hasDerivAt_mixedPartial {f : (X → ℝ) → ℝ} {l : List X} {y : X}
    (h : ContDiff ℝ (((y :: l).length : ℕ) : ℕ∞) f) (v : X → ℝ) (a : ℝ) :
    HasDerivAt (fun s => mixedPartial f l (Function.update v y s))
      (mixedPartial f (y :: l) (Function.update v y a)) a := by
  have h1 : Differentiable ℝ (mixedPartial f l) :=
    (contDiff_mixedPartial l 1 (by simpa using h)).differentiable (by simp)
  rw [mixedPartial_cons_eq h1]
  exact hasDerivAt_update_comp (h1 _)

omit [Fintype X] in
/-- Fixing a coordinate commutes with partial derivatives along the other ones. -/
theorem mixedPartial_update {f : (X → ℝ) → ℝ} {y : X} (a : ℝ) : ∀ (l : List X), y ∉ l →
    ∀ v, mixedPartial (fun w => f (Function.update w y a)) l v =
      mixedPartial f l (Function.update v y a)
  | [], _, v => rfl
  | x :: l, h, v => by
    have hx : x ≠ y := fun e => h (e ▸ List.mem_cons_self)
    have hl : y ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    simp only [mixedPartial, mixedPartial_update a l hl, Function.update_of_ne hx]
    simp only [Function.update_comm hx]

/-- Mixed partial derivatives of a difference. -/
theorem mixedPartial_sub {f g : (X → ℝ) → ℝ} : ∀ (l : List X), ContDiff ℝ ((l.length : ℕ) : ℕ∞) f →
    ContDiff ℝ ((l.length : ℕ) : ℕ∞) g → ∀ v,
      mixedPartial (fun w => f w - g w) l v = mixedPartial f l v - mixedPartial g l v
  | [], _, _, _ => rfl
  | x :: l, hf, hg, v => by
    have hle : ((l.length : ℕ) : ℕ∞) ≤ (((x :: l).length : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_succ _
    have ih := mixedPartial_sub l (hf.of_le (by exact_mod_cast hle))
      (hg.of_le (by exact_mod_cast hle))
    have h1 := (hasDerivAt_mixedPartial hf v (v x)).sub (hasDerivAt_mixedPartial hg v (v x))
    rw [Function.update_eq_self] at h1
    rw [← h1.deriv]
    exact congrArg (fun F => deriv F (v x)) (funext fun a => ih _)

/-- Mixed partial derivatives of a linear combination. -/
theorem mixedPartial_linear {f g : (X → ℝ) → ℝ} (α β : ℝ) : ∀ (l : List X),
    ContDiff ℝ ((l.length : ℕ) : ℕ∞) f → ContDiff ℝ ((l.length : ℕ) : ℕ∞) g → ∀ v,
      mixedPartial (fun w => α * f w + β * g w) l v =
        α * mixedPartial f l v + β * mixedPartial g l v
  | [], _, _, _ => rfl
  | x :: l, hf, hg, v => by
    have hle : ((l.length : ℕ) : ℕ∞) ≤ (((x :: l).length : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_succ _
    have ih := mixedPartial_linear α β l (hf.of_le (by exact_mod_cast hle))
      (hg.of_le (by exact_mod_cast hle))
    have h1 := ((hasDerivAt_mixedPartial hf v (v x)).const_mul α).add
      ((hasDerivAt_mixedPartial hg v (v x)).const_mul β)
    rw [Function.update_eq_self] at h1
    rw [← h1.deriv]
    exact congrArg (fun F => deriv F (v x)) (funext fun a => ih _)

/-! ### The conditions of Theorem 10.5 -/

variable (ρ : DemandSystem X)

omit [DecidableEq X] in
/-- **Condition (i) of Theorem 10.5, translation invariance** (Strzalecki, p. 143):
`ρ(v + k) = ρ(v)`. -/
def TranslationInvariance : Prop := ∀ (v : X → ℝ) (k : ℝ), ρ.P (fun x => v x + k) = ρ.P v

/-- **Condition (ii) of Theorem 10.5, zero limit demand** (Strzalecki, p. 143): `ρ(x, v) → 0` as
`v_x → -∞` and the other utilities are fixed. -/
def ZeroLimitDemand : Prop :=
  ∀ (v : X → ℝ) (x : X), Tendsto (fun t => ρ.P (Function.update v x t) x) atBot (𝓝 0)

/-- **Full limit demand** (our condition): `ρ(x, v) → 1` as `v_x → ∞` and the other utilities are
fixed. -/
def FullLimitDemand : Prop :=
  ∀ (v : X → ℝ) (x : X), Tendsto (fun t => ρ.P (Function.update v x t) x) atTop (𝓝 1)

/-- The partial derivative `∂ρ_x / ∂v_y (v)` (Strzalecki, p. 143). -/
noncomputable def sharePartial (x y : X) (v : X → ℝ) : ℝ :=
  deriv (fun a => ρ.P (Function.update v y a) x) (v y)

/-- **Condition (iii) of Theorem 10.5, symmetric partials** (Strzalecki, p. 143). -/
def SymmetricPartials : Prop :=
  ∀ (v : X → ℝ) (x y : X), x ≠ y → sharePartial ρ x y v = sharePartial ρ y x v

/-- **Condition (iv) of Theorem 10.5, gross substitutes** (Strzalecki, p. 143). -/
def GrossSubstitutes : Prop := ∀ (v : X → ℝ) (x y : X), x ≠ y → sharePartial ρ x y v < 0

/-- **Condition (v) of Theorem 10.5, alternating signs of the partials** (Strzalecki, p. 143), for
all distinct `x₀, x₁, …, x_k` with `2 ≤ k ≤ |X| - 1`. -/
def AlternatingSigns : Prop := ∀ (v : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup →
  2 ≤ l.length → l.length ≤ Fintype.card X - 1 →
    0 < (-1) ^ l.length * mixedPartial (fun w => ρ.P w x₀) l v

/-- Gross substitutes with a weak inequality. -/
def WeakGrossSubstitutes : Prop := ∀ (v : X → ℝ) (x y : X), x ≠ y → sharePartial ρ x y v ≤ 0

/-- Alternating signs with weak inequalities. -/
def WeakAlternatingSigns : Prop := ∀ (v : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup →
  2 ≤ l.length → l.length ≤ Fintype.card X - 1 →
    0 ≤ (-1) ^ l.length * mixedPartial (fun w => ρ.P w x₀) l v

/-- The weighted sum `w · J w` with the Jacobian `J` of `ρ` at `v` is the derivative of `w · ρ` in
the direction `w`. -/
noncomputable def jacobianForm (v w : X → ℝ) : ℝ := w ⬝ᵥ fderiv ℝ ρ.P v w

omit [DecidableEq X] in
/-- The Jacobian of `ρ` is **positive semi-definite** (Strzalecki, p. 144). -/
def PosSemidefJacobian : Prop := ∀ v w : X → ℝ, 0 ≤ jacobianForm ρ v w

omit [DecidableEq X] in
/-- The Jacobian of `ρ` is **positive definite** on the vectors with sum zero (Theorem 10.11). By
translation invariance the constant vectors are always in its kernel, so it cannot be positive
definite on all of `ℝ^X`. -/
def PosDefJacobian : Prop := ∀ v w : X → ℝ, ∑ x, w x = 0 → w ≠ 0 → 0 < jacobianForm ρ v w

omit [DecidableEq X] in
/-- **Definition 10.6, cyclic monotonicity** (Strzalecki, p. 144): `∑ᵢ ⟨ρ(vᵢ), vᵢ - vᵢ₊₁⟩ ≥ 0` for
every finite cycle `v₀, …, v_{k-1}, v_k = v₀`. -/
def CyclicMonotonicity : Prop := ∀ (k : ℕ) (v : ℕ → X → ℝ), v k = v 0 →
  0 ≤ ∑ i ∈ Finset.range k, ρ.P (v i) ⬝ᵥ (v i - v (i + 1))

variable {ρ}

/-- The first mixed partial is the partial derivative. -/
theorem mixedPartial_singleton (x y : X) (v : X → ℝ) :
    mixedPartial (fun w => ρ.P w x) [y] v = sharePartial ρ x y v := rfl

/-- Conditions (iv) and (v) together: all mixed partial derivatives of the share of `x₀` along
distinct other goods have the sign `(-1)^k`, for all `k ≥ 1`. -/
theorem signs_iff : GrossSubstitutes ρ ∧ AlternatingSigns ρ ↔
    ∀ (v : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup → l ≠ [] →
      0 < (-1) ^ l.length * mixedPartial (fun w => ρ.P w x₀) l v := by
  constructor
  · rintro ⟨h1, h2⟩ v x₀ l hl hne
    match l, hl, hne with
    | [y], hl, _ =>
      have h3 := h1 v x₀ y (by simpa using hl)
      rw [mixedPartial_singleton]
      simpa using h3
    | y :: z :: l, hl, _ =>
      refine h2 v x₀ _ hl (by simp) ?_
      have h3 := hl.length_le_card
      simp only [List.length_cons] at h3 ⊢
      omega
  · intro h
    refine ⟨fun v x y hxy => ?_, fun v x₀ l hl h2 _ => h v x₀ l hl fun e => by simp [e] at h2⟩
    have h1 := h v x [y] (by simpa using hxy) (by simp)
    rw [mixedPartial_singleton] at h1
    simpa using h1

/-- The weak forms of (iv) and (v) together. -/
theorem weak_signs_iff : WeakGrossSubstitutes ρ ∧ WeakAlternatingSigns ρ ↔
    ∀ (v : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup → l ≠ [] →
      0 ≤ (-1) ^ l.length * mixedPartial (fun w => ρ.P w x₀) l v := by
  constructor
  · rintro ⟨h1, h2⟩ v x₀ l hl hne
    match l, hl, hne with
    | [y], hl, _ =>
      have h3 := h1 v x₀ y (by simpa using hl)
      rw [mixedPartial_singleton]
      simpa using h3
    | y :: z :: l, hl, _ =>
      refine h2 v x₀ _ hl (by simp) ?_
      have h3 := hl.length_le_card
      simp only [List.length_cons] at h3 ⊢
      omega
  · intro h
    refine ⟨fun v x y hxy => ?_, fun v x₀ l hl h2 _ => h v x₀ l hl fun e => by simp [e] at h2⟩
    have h1 := h v x [y] (by simpa using hxy) (by simp)
    rw [mixedPartial_singleton] at h1
    simpa using h1

/-- The strict conditions imply the weak ones. -/
theorem GrossSubstitutes.weak (h : GrossSubstitutes ρ) : WeakGrossSubstitutes ρ :=
  fun v x y hxy => (h v x y hxy).le

/-- The strict conditions imply the weak ones. -/
theorem AlternatingSigns.weak (h : AlternatingSigns ρ) : WeakAlternatingSigns ρ :=
  fun v x₀ l h1 h2 h3 => (h v x₀ l h1 h2 h3).le

omit [DecidableEq X] in
/-- A single share is as smooth as the demand system. -/
theorem contDiff_share {n : WithTop ℕ∞} (h : ContDiff ℝ n ρ.P) (x : X) :
    ContDiff ℝ n fun v => ρ.P v x := contDiff_pi.1 h x

/-- The entries of the Jacobian. -/
theorem sharePartial_eq (h : Differentiable ℝ ρ.P) (x y : X) (v : X → ℝ) :
    sharePartial ρ x y v = fderiv ℝ ρ.P v (Pi.single y 1) x := by
  have h1 : HasDerivAt (fun a => ρ.P (Function.update v y a))
      (fderiv ℝ ρ.P (Function.update v y (v y)) (Pi.single y 1)) (v y) :=
    (h _).hasFDerivAt.comp_hasDerivAt (v y) (hasDerivAt_update v y (v y))
  rw [Function.update_eq_self] at h1
  exact (hasDerivAt_pi.1 h1 x).deriv

/-- The Jacobian applied to a vector is a sum of partial derivatives. -/
theorem fderiv_eq_sum (h : Differentiable ℝ ρ.P) (v w : X → ℝ) (x : X) :
    fderiv ℝ ρ.P v w x = ∑ y, w y * sharePartial ρ x y v := by
  have h1 : w = ∑ y, w y • (Pi.single y 1 : X → ℝ) := by
    funext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun y _ => by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, sharePartial_eq h]

/-- The quadratic form of the Jacobian is `∑_{x, y} w_x w_y ∂ρ_x/∂v_y`. -/
theorem jacobianForm_eq (h : Differentiable ℝ ρ.P) (v w : X → ℝ) :
    jacobianForm ρ v w = ∑ x, ∑ y, w x * w y * sharePartial ρ x y v := by
  simp only [jacobianForm, dotProduct, fderiv_eq_sum h, Finset.mul_sum, mul_assoc]

omit [DecidableEq X] in
/-- The Jacobian maps into the vectors with sum zero, because the shares sum to one. -/
theorem sum_fderiv (h : Differentiable ℝ ρ.P) (v w : X → ℝ) : ∑ x, fderiv ℝ ρ.P v w x = 0 := by
  have h1 : HasFDerivAt (fun v => ∑ x, ρ.P v x)
      (∑ x, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).comp (fderiv ℝ ρ.P v)) v :=
    HasFDerivAt.fun_sum fun x _ => hasFDerivAt_pi'.1 (h v).hasFDerivAt x
  have h2 : (fun v => ∑ x, ρ.P v x) = fun _ => 1 := funext ρ.sum_eq_one
  rw [h2] at h1
  have h3 := congrArg (fun L => L w) (h1.unique (hasFDerivAt_const 1 v))
  simpa using h3

omit [DecidableEq X] in
/-- With translation invariance the row sums of the Jacobian are zero. -/
theorem TranslationInvariance.fderiv_const (hT : TranslationInvariance ρ)
    (h : Differentiable ℝ ρ.P) (v : X → ℝ) (k : ℝ) : fderiv ℝ ρ.P v (fun _ => k) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • (fun _ : X => k)) (fun _ => k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun _ : X => k)).const_add v
  have h2 : HasFDerivAt ρ.P (fderiv ℝ ρ.P v) (v + (0 : ℝ) • (fun _ : X => k)) := by
    simpa using (h v).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : (ρ.P ∘ fun t : ℝ => v + t • (fun _ : X => k)) = fun _ => ρ.P v :=
    funext fun t => hT v (t * k)
  rw [h4] at h3
  exact h3.unique (hasDerivAt_const _ _)

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixed differences and mixed partial derivatives

Tools for Theorem 10.5 of Strzalecki, *Stochastic Choice Theory* (p. 143). For a function `φ` on
`ℝ^X` and distinct coordinates `l = [y₁, …, y_k]` let `mixedDiff a b l φ` be the iterated decrease
of `φ` when each `y ∈ l` rises from `a y` to `b y`.

* If all mixed differences are at least `c ∏ (b y - a y)`, then `(-1)^k ∂^k φ/∂y₁⋯∂y_k ≥ c`
  (`mixedPartial_ge_of_mixedDiff`).
* If `(-1)^k ∂^k φ/∂y₁⋯∂y_k ≥ 0`, its integral over the box is the mixed difference
  (`lmarginal_mixedPartial`): the fundamental theorem of calculus in several variables.
* The mixed difference as an alternating sum over the corners, and its limit when all `b y → ∞`.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.LogitMixtures

variable {X : Type*} [DecidableEq X]

/-- The iterated decrease of `φ` when the coordinates `y ∈ l` rise from `a y` to `b y`. -/
def mixedDiff (a b : X → ℝ) : List X → ((X → ℝ) → ℝ) → (X → ℝ) → ℝ
  | [], φ, v => φ v
  | y :: l, φ, v => mixedDiff a b l
      (fun w => φ (Function.update w y (a y)) - φ (Function.update w y (b y))) v

/-- The mixed difference only depends on the values of `φ` at points that agree with `v` outside
`l`, and on the bounds for the coordinates in `l`. -/
theorem mixedDiff_congr {a b a' b' : X → ℝ} : ∀ (l : List X) {φ ψ : (X → ℝ) → ℝ} {v : X → ℝ},
    (∀ y ∈ l, a y = a' y) → (∀ y ∈ l, b y = b' y) →
      (∀ w : X → ℝ, (∀ z, z ∉ l → w z = v z) → φ w = ψ w) →
        mixedDiff a b l φ v = mixedDiff a' b' l ψ v
  | [], φ, ψ, v, _, _, h => h v fun _ _ => rfl
  | y :: l, φ, ψ, v, ha, hb, h => by
    refine mixedDiff_congr l (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz)) fun w hw => ?_
    have h1 : ∀ s, φ (Function.update w y s) = ψ (Function.update w y s) := fun s =>
      h _ fun z hz => by
        have hz' := not_or.1 (mt List.mem_cons.2 hz)
        rw [Function.update_of_ne hz'.1]
        exact hw z hz'.2
    rw [h1, h1, ha y List.mem_cons_self, hb y List.mem_cons_self]

/-- The product of the side lengths of the box. -/
def boxVolume (a b : X → ℝ) (l : List X) : ℝ := (l.map fun y => b y - a y).prod

omit [DecidableEq X] in
/-- The volume of a box only depends on its sides. -/
theorem boxVolume_congr {a b a' b' : X → ℝ} {l : List X} (ha : ∀ y ∈ l, a y = a' y)
    (hb : ∀ y ∈ l, b y = b' y) : boxVolume a b l = boxVolume a' b' l := by
  unfold boxVolume
  congr 1
  exact List.map_congr_left fun y hy => by rw [ha y hy, hb y hy]

omit [DecidableEq X] in
/-- The volume of a box is nonnegative. -/
theorem boxVolume_nonneg {a b : X → ℝ} {l : List X} (h : ∀ y ∈ l, a y ≤ b y) :
    0 ≤ boxVolume a b l := by
  refine List.prod_nonneg fun r hr => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  exact sub_nonneg.2 (h y hy)

/-- A function that falls at least at the rate `c` near `t` has a derivative of at most `-c`. -/
theorem deriv_le_neg {h : ℝ → ℝ} {h' t c R : ℝ} (hd : HasDerivAt h h' t) (ht : |t| < R)
    (hc : ∀ α β, -R ≤ α → α ≤ β → β ≤ R → c * (β - α) ≤ h α - h β) : h' ≤ -c := by
  have h1 : Tendsto (slope h t) (𝓝[>] t) (𝓝 h') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  refine le_of_tendsto h1 ?_
  have h2 := abs_lt.1 ht
  filter_upwards [Ioc_mem_nhdsGT h2.2] with s hs
  have h3 := hc t s h2.1.le hs.1.le hs.2
  have h4 : 0 < s - t := sub_pos.2 hs.1
  rw [slope_def_field, div_le_iff₀ h4]
  linarith

variable [Fintype X]

/-- Fixing a coordinate is a smooth operation. -/
theorem contDiff_comp_update {φ : (X → ℝ) → ℝ} {n : WithTop ℕ∞} (h : ContDiff ℝ n φ) (y : X)
    (s : ℝ) : ContDiff ℝ n fun w => φ (Function.update w y s) := by
  refine h.comp (contDiff_pi.2 fun z => ?_)
  by_cases hz : z = y
  · subst hz
    simpa using contDiff_const
  · simpa [Function.update_of_ne hz] using contDiff_apply ℝ ℝ z

/-- The signed mixed partial derivative of the decrease of `φ` along the coordinate `y`. -/
theorem mixedPartial_decrease {φ : (X → ℝ) → ℝ} {y : X} {l : List X} (hy : y ∉ l)
    (h : ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ) (α β : ℝ) (v : X → ℝ) :
    mixedPartial (fun w => φ (Function.update w y α) - φ (Function.update w y β)) l v =
      mixedPartial φ l (Function.update v y α) - mixedPartial φ l (Function.update v y β) := by
  rw [mixedPartial_sub l (contDiff_comp_update h y α) (contDiff_comp_update h y β),
    mixedPartial_update α l hy, mixedPartial_update β l hy]

/-- **From mixed differences to mixed partial derivatives**: if inside the cube `|v z| ≤ R` every
mixed difference of `φ` along `l` is at least `c` times the volume of the box, then the signed mixed
partial derivative along `l` is at least `c`. -/
theorem mixedPartial_ge_of_mixedDiff {R : ℝ} : ∀ (l : List X), l.Nodup →
    ∀ (φ : (X → ℝ) → ℝ) (c : ℝ), ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ →
    (∀ v : X → ℝ, (∀ z, |v z| ≤ R) → ∀ a b : X → ℝ, (∀ y ∈ l, -R ≤ a y ∧ a y ≤ b y ∧ b y ≤ R) →
      c * boxVolume a b l ≤ mixedDiff a b l φ v) →
    ∀ v : X → ℝ, (∀ z, |v z| < R) → c ≤ (-1) ^ l.length * mixedPartial φ l v
  | [], _, φ, c, _, h, v, hv => by
    have h1 := h v (fun z => (hv z).le) 0 0 (by simp)
    simpa [boxVolume, mixedDiff, mixedPartial] using h1
  | y :: l, hl, φ, c, hφ, h, v, hv => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    have hφ' : ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ :=
      hφ.of_le (by exact_mod_cast Nat.le_succ _)
    have key : ∀ α β, -R ≤ α → α ≤ β → β ≤ R → c * (β - α) ≤
        (-1) ^ l.length * mixedPartial φ l (Function.update v y α) -
          (-1) ^ l.length * mixedPartial φ l (Function.update v y β) := by
      intro α β h1 h2 h3
      have ih := mixedPartial_ge_of_mixedDiff l hl
        (fun w => φ (Function.update w y α) - φ (Function.update w y β)) (c * (β - α))
        ((contDiff_comp_update hφ' y α).sub (contDiff_comp_update hφ' y β)) ?_ v hv
      · rw [mixedPartial_decrease hy hφ'] at ih
        rwa [← mul_sub]
      · intro v' hv' a b hab
        have hne : ∀ z ∈ l, z ≠ y := fun z hz e => hy (e ▸ hz)
        have h4 := h v' hv' (Function.update a y α) (Function.update b y β) (by
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · simpa using ⟨h1, h2, h3⟩
          · rw [Function.update_of_ne (hne z hz), Function.update_of_ne (hne z hz)]
            exact hab z hz)
        have h5 : boxVolume (Function.update a y α) (Function.update b y β) (y :: l) =
            (β - α) * boxVolume a b l := by
          have h6 : boxVolume (Function.update a y α) (Function.update b y β) l =
              boxVolume a b l :=
            boxVolume_congr (fun z hz => Function.update_of_ne (hne z hz) _ _)
              fun z hz => Function.update_of_ne (hne z hz) _ _
          rw [← h6]
          simp [boxVolume]
        rw [h5, ← mul_assoc] at h4
        refine h4.trans (le_of_eq ?_)
        simp only [mixedDiff, Function.update_self]
        exact mixedDiff_congr l (fun z hz => Function.update_of_ne (hne z hz) _ _)
          (fun z hz => Function.update_of_ne (hne z hz) _ _) fun _ _ => rfl
    have h1 := (hasDerivAt_mixedPartial hφ v (v y)).const_mul ((-1 : ℝ) ^ l.length)
    rw [Function.update_eq_self] at h1
    have h2 := deriv_le_neg h1 (hv y) key
    have h3 : (-1 : ℝ) ^ (y :: l).length = -(-1) ^ l.length := by
      rw [List.length_cons, pow_succ]
      ring
    rw [h3]
    linarith

/-! ### The fundamental theorem of calculus on boxes -/

omit [DecidableEq X] [Fintype X] in
/-- The box of the points with `a y < w y ≤ b y` for all `y ∈ l`; the other coordinates are free. -/
def coordBox (a b : X → ℝ) (l : List X) : Set (X → ℝ) := {w | ∀ y ∈ l, w y ∈ Set.Ioc (a y) (b y)}

omit [DecidableEq X] [Fintype X] in
/-- Boxes are measurable. -/
theorem measurableSet_coordBox (a b : X → ℝ) (l : List X) : MeasurableSet (coordBox a b l) := by
  have h : coordBox a b l = ⋂ y ∈ {y | y ∈ l}, {w : X → ℝ | w y ∈ Set.Ioc (a y) (b y)} := by
    ext w
    simp [coordBox]
  rw [h]
  exact MeasurableSet.biInter (List.finite_toSet l).countable fun y _ =>
    measurable_pi_apply y measurableSet_Ioc

/-- The integral of a nonnegative continuous derivative over an interval. -/
theorem lintegral_neg_deriv {h h' : ℝ → ℝ} (hd : ∀ s, HasDerivAt h (h' s) s) (hc : Continuous h')
    (h0 : ∀ s, 0 ≤ -h' s) {α β : ℝ} (hαβ : α ≤ β) :
    0 ≤ h α - h β ∧ ∫⁻ s in Set.Ioc α β, ENNReal.ofReal (-h' s) = ENNReal.ofReal (h α - h β) := by
  have h1 : ∫ s in α..β, -h' s = h α - h β := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -h s)
      (fun s _ => (hd s).neg) (hc.neg.intervalIntegrable _ _)]
    ring
  rw [intervalIntegral.integral_of_le hαβ] at h1
  refine ⟨h1 ▸ integral_nonneg h0, ?_⟩
  rw [← h1]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((hc.neg.integrableOn_Icc (a := α) (b := β)).mono_set Set.Ioc_subset_Icc_self)
    (Eventually.of_forall h0)).symm

/-- **The fundamental theorem of calculus on a box**: if the signed mixed partial derivative of `φ`
along the distinct coordinates `l` is nonnegative, its integral over the box is the mixed
difference. -/
theorem lmarginal_mixedPartial {a b : X → ℝ} : ∀ (l : List X), l.Nodup → ∀ (φ : (X → ℝ) → ℝ),
    ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ →
    (∀ v, 0 ≤ (-1) ^ l.length * mixedPartial φ l v) → (∀ y ∈ l, a y ≤ b y) → ∀ v,
      0 ≤ mixedDiff a b l φ v ∧
      (∫⋯∫⁻_l.toFinset, (coordBox a b l).indicator
        (fun w => ENNReal.ofReal ((-1) ^ l.length * mixedPartial φ l w)) ∂fun _ => volume) v =
        ENNReal.ofReal (mixedDiff a b l φ v)
  | [], _, φ, _, h0, _, v => by
    have h1 := h0 v
    simp only [List.length_nil, pow_zero, one_mul, mixedPartial] at h1
    refine ⟨h1, ?_⟩
    have h2 : coordBox a b [] = Set.univ := by simp [coordBox]
    rw [h2]
    simp [mixedPartial, mixedDiff]
  | y :: l, hl, φ, hφ, h0, hab, v => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    have hφ' : ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ :=
      hφ.of_le (by exact_mod_cast Nat.le_succ _)
    have hsgn : (-1 : ℝ) ^ (y :: l).length = -(-1) ^ l.length := by
      rw [List.length_cons, pow_succ]
      ring
    have hcont : Continuous (mixedPartial φ (y :: l)) :=
      (contDiff_mixedPartial (y :: l) 0 (by simpa using hφ)).continuous
    have hne : ∀ z ∈ l, z ≠ y := fun z hz e => hy (e ▸ hz)
    have hstep : ∀ x : X → ℝ, 0 ≤ (-1) ^ l.length * mixedPartial φ l (Function.update x y (a y)) -
        (-1) ^ l.length * mixedPartial φ l (Function.update x y (b y)) ∧
        ∫⁻ s in Set.Ioc (a y) (b y), ENNReal.ofReal
          ((-1) ^ (y :: l).length * mixedPartial φ (y :: l) (Function.update x y s)) =
        ENNReal.ofReal ((-1) ^ l.length * mixedPartial φ l (Function.update x y (a y)) -
          (-1) ^ l.length * mixedPartial φ l (Function.update x y (b y))) := by
      intro x
      have h1 := lintegral_neg_deriv
        (h := fun s => (-1) ^ l.length * mixedPartial φ l (Function.update x y s))
        (h' := fun s => (-1) ^ l.length * mixedPartial φ (y :: l) (Function.update x y s))
        (fun s => (hasDerivAt_mixedPartial hφ x s).const_mul _)
        (continuous_const.mul (hcont.comp (continuous_const.update y continuous_id)))
        (fun s => by
          have h2 := h0 (Function.update x y s)
          rw [hsgn] at h2
          linarith) (hab y List.mem_cons_self)
      refine ⟨h1.1, ?_⟩
      rw [← h1.2, hsgn]
      simp only [neg_mul]
    have hψ : ∀ x, (-1) ^ l.length * mixedPartial (fun w => φ (Function.update w y (a y)) -
        φ (Function.update w y (b y))) l x =
          (-1) ^ l.length * mixedPartial φ l (Function.update x y (a y)) -
          (-1) ^ l.length * mixedPartial φ l (Function.update x y (b y)) := fun x => by
      rw [mixedPartial_decrease hy hφ', mul_sub]
    have ih := lmarginal_mixedPartial (a := a) (b := b) l hl
      (fun w => φ (Function.update w y (a y)) - φ (Function.update w y (b y)))
      ((contDiff_comp_update hφ' y _).sub (contDiff_comp_update hφ' y _))
      (fun x => (hψ x).symm ▸ (hstep x).1) (fun z hz => hab z (List.mem_cons_of_mem _ hz)) v
    refine ⟨ih.1, Eq.trans ?_ ih.2⟩
    have hmeas : Measurable ((coordBox a b (y :: l)).indicator
        fun w => ENNReal.ofReal ((-1) ^ (y :: l).length * mixedPartial φ (y :: l) w)) :=
      (ENNReal.measurable_ofReal.comp (hcont.measurable.const_mul _)).indicator
        (measurableSet_coordBox _ _ _)
    rw [List.toFinset_cons, lmarginal_insert' _ hmeas (by simpa using hy)]
    congr 1
    funext x
    by_cases hx : x ∈ coordBox a b l
    · rw [Set.indicator_of_mem hx, hψ, ← (hstep x).2, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Set.Ioc (a y) (b y)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem]
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simpa using hs
        · rw [Function.update_of_ne (hne z hz)]
          exact hx z hz
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem]
        intro hm
        exact hs (by simpa using hm y List.mem_cons_self)
    · rw [Set.indicator_of_notMem hx, ← lintegral_zero (μ := (volume : Measure ℝ))]
      refine lintegral_congr fun s => Set.indicator_of_notMem (fun hm => hx fun z hz => ?_) _
      have h1 := hm z (List.mem_cons_of_mem _ hz)
      rwa [Function.update_of_ne (hne z hz)] at h1

/-! ### Mixed differences as sums over the corners -/

omit [Fintype X] in
/-- The corner of the box with the upper bounds for the coordinates in `S` and the lower bounds for
the other coordinates in `l`. -/
def boxCorner (a b : X → ℝ) (l : List X) (S : Finset X) (v : X → ℝ) : X → ℝ :=
  fun z => if z ∈ S then b z else if z ∈ l then a z else v z

omit [Fintype X] in
/-- The mixed difference is the alternating sum of the values at the corners. -/
theorem mixedDiff_eq_sum {a b : X → ℝ} : ∀ (l : List X), l.Nodup → ∀ (φ : (X → ℝ) → ℝ) (v : X → ℝ),
    mixedDiff a b l φ v =
      ∑ S ∈ l.toFinset.powerset, (-1) ^ S.card * φ (boxCorner a b l S v)
  | [], _, φ, v => by
    have h : boxCorner a b [] ∅ v = v := funext fun z => by simp [boxCorner]
    simp [mixedDiff, h]
  | y :: l, hl, φ, v => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    have hy' : y ∉ l.toFinset := by simpa using hy
    rw [mixedDiff, mixedDiff_eq_sum l hl, List.toFinset_cons, Finset.sum_powerset_insert hy',
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hyS : y ∉ S := fun h => hy' (Finset.mem_powerset.1 hS h)
    have h1 : Function.update (boxCorner a b l S v) y (a y) = boxCorner a b (y :: l) S v := by
      funext z
      by_cases hz : z = y
      · subst hz
        simp [boxCorner, hyS]
      · simp [boxCorner, hz]
    have h2 : Function.update (boxCorner a b l S v) y (b y) =
        boxCorner a b (y :: l) (insert y S) v := by
      funext z
      by_cases hz : z = y
      · subst hz
        simp [boxCorner]
      · simp [boxCorner, hz]
    rw [h1, h2, Finset.card_insert_of_notMem hyS, pow_succ]
    ring

omit [Fintype X] in
/-- The mixed difference when the upper bounds go to infinity: if `φ` vanishes along every corner
with at least one coordinate at the upper bound, only the lower corner remains. -/
theorem tendsto_mixedDiff {a : X → ℝ} {l : List X} (hl : l.Nodup) {φ : (X → ℝ) → ℝ} {v : X → ℝ}
    (h : ∀ S : Finset X, S ⊆ l.toFinset → S.Nonempty →
      Tendsto (fun n : ℕ => φ (boxCorner a (fun _ => (n : ℝ)) l S v)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => mixedDiff a (fun _ => (n : ℝ)) l φ v) atTop
      (𝓝 (φ fun z => if z ∈ l then a z else v z)) := by
  have h1 : ∀ S ∈ l.toFinset.powerset, Tendsto
      (fun n : ℕ => (-1) ^ S.card * φ (boxCorner a (fun _ => (n : ℝ)) l S v)) atTop
      (𝓝 (if S = ∅ then φ fun z => if z ∈ l then a z else v z else 0)) := by
    intro S hS
    by_cases he : S = ∅
    · subst he
      have h3 : ∀ n : ℕ, boxCorner a (fun _ => (n : ℝ)) l ∅ v =
          fun z => if z ∈ l then a z else v z := fun n => funext fun z => by simp [boxCorner]
      simp [h3]
    · rw [ite_eq_right he]
      simpa using (h S (Finset.mem_powerset.1 hS)
        (Finset.nonempty_iff_ne_empty.2 he)).const_mul ((-1 : ℝ) ^ S.card)
  have h2 := tendsto_finsetSum l.toFinset.powerset h1
  rw [Finset.sum_ite_eq' , ite_eq_left (Finset.empty_mem_powerset _)] at h2
  exact h2.congr fun n => (mixedDiff_eq_sum l hl φ v).symm

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Demand systems with a potential

Strzalecki, *Stochastic Choice Theory*, Section 10.5.3 (p. 144) and Appendix A.10.3 (pp. 174-175):
symmetric partials mean that `ρ` is a gradient; symmetric partials and gross substitutes give a
symmetric and positive semi-definite Jacobian; Theorem A.10.1 on cyclic monotonicity.

The potential of a cyclically monotone function is `CE.Foundations.theorem_1_9`; the existence of
a primitive of a closed form is Mathlib's Poincaré lemma for convex sets.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology

variable {X : Type*} [Fintype X]

/-! ### Gradients and subgradients -/

/-- The linear form `w ↦ p · w`. -/
noncomputable def pairing (p : X → ℝ) : (X → ℝ) →L[ℝ] ℝ :=
  ∑ x, p x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x

/-- The value of the linear form. -/
theorem pairing_apply (p w : X → ℝ) : pairing p w = p ⬝ᵥ w := by
  simp [pairing, dotProduct]

/-- `ρ = ∇V`: at every `v` the function `V` has the gradient `ρ(·, v)`. -/
def IsGradient (V : (X → ℝ) → ℝ) (ρ : DemandSystem X) : Prop :=
  ∀ v, HasFDerivAt V (pairing (ρ.P v)) v

/-- `ρ(·, v)` is a subgradient of `V` at every `v`. -/
def IsSubgradient (V : (X → ℝ) → ℝ) (ρ : DemandSystem X) : Prop :=
  ∀ v w, V v + ρ.P v ⬝ᵥ (w - v) ≤ V w

variable {V : (X → ℝ) → ℝ} {ρ : DemandSystem X}

/-- The derivative of a potential along a line. -/
theorem IsGradient.hasDerivAt_line (h : IsGradient V ρ) (v w : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => V (v + s • w)) (ρ.P (v + t • w) ⬝ᵥ w) t := by
  have h1 : HasDerivAt (fun s : ℝ => v + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add v
  have h2 := (h (v + t • w)).comp_hasDerivAt t h1
  rwa [pairing_apply] at h2

/-- The partial derivative of a potential is the share. -/
theorem IsGradient.hasDerivAt_update [DecidableEq X] (h : IsGradient V ρ) (v : X → ℝ) (x : X)
    (t : ℝ) :
    HasDerivAt (fun s => V (Function.update v x s)) (ρ.P (Function.update v x t) x) t := by
  have h1 := hasDerivAt_update_comp (h (Function.update v x t)).differentiableAt
  rw [(h _).fderiv, pairing_apply, dotProduct_single, mul_one] at h1
  exact h1

/-- A convex function with gradient `ρ` has the subgradient `ρ`. -/
theorem IsGradient.isSubgradient (h : IsGradient V ρ) (hV : ConvexOn ℝ Set.univ V) :
    IsSubgradient V ρ := by
  intro v w
  have h1 : ConvexOn ℝ Set.univ fun s : ℝ => V (v + s • (w - v)) := by
    have h2 := hV.comp_affineMap (AffineMap.lineMap v w : ℝ →ᵃ[ℝ] (X → ℝ))
    rw [Set.preimage_univ] at h2
    have e : (V ∘ (AffineMap.lineMap v w : ℝ →ᵃ[ℝ] (X → ℝ))) =
        fun s : ℝ => V (v + s • (w - v)) := funext fun s => by
      simp [AffineMap.lineMap_apply, add_comm]
    rwa [e] at h2
  have h3 := h.hasDerivAt_line v (w - v) 0
  rw [zero_smul, add_zero] at h3
  have h4 := h1.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos h3
  simp only [slope_def_field, one_smul, zero_smul, add_zero, sub_zero, div_one] at h4
  have e : v + (w - v) = w := by abel
  rw [e] at h4
  linarith

/-- A function with subgradients is convex. -/
theorem IsSubgradient.convexOn (h : IsSubgradient V ρ) : ConvexOn ℝ Set.univ V := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (h (a • v + b • w) v) ha
  have h2 := mul_le_mul_of_nonneg_left (h (a • v + b • w) w) hb
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  have e1 : b = 1 - a := by linarith
  subst e1
  nlinarith [h1, h2]

/-- The coordinates of the shares are bounded by one in absolute value. -/
theorem AttributeSCF.norm_sub_le (ρ : DemandSystem X) (v w u : X → ℝ) :
    |(ρ.P v - ρ.P w) ⬝ᵥ u| ≤ (∑ x, |ρ.P v x - ρ.P w x|) * ‖u‖ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u x) (abs_nonneg _)

/-- **A function with continuous subgradients is differentiable**, and its gradient is the
subgradient. -/
theorem IsSubgradient.isGradient (h : IsSubgradient V ρ) (hc : Continuous ρ.P) :
    IsGradient V ρ := by
  intro v
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  have h1 : Tendsto (fun w => ∑ x, |ρ.P w x - ρ.P v x|) (𝓝 v) (𝓝 0) := by
    have h2 : Continuous fun w => ∑ x, |ρ.P w x - ρ.P v x| :=
      continuous_finsetSum _ fun x _ => (((continuous_apply x).comp hc).sub continuous_const).abs
    have h3 := h2.tendsto v
    simpa using h3
  filter_upwards [h1.eventually_lt_const hc0] with w hw
  have h2 := h v w
  have h3 := h w v
  have h4 := ρ.norm_sub_le w v (w - v)
  have h5 : (ρ.P w - ρ.P v) ⬝ᵥ (w - v) = ρ.P w ⬝ᵥ (w - v) - ρ.P v ⬝ᵥ (w - v) := sub_dotProduct _ _ _
  have h6 : ρ.P w ⬝ᵥ (v - w) = -(ρ.P w ⬝ᵥ (w - v)) := by
    rw [← dotProduct_neg]
    congr 1
    abel
  have h7 := (abs_le.1 h4).2
  have h8 : (∑ x, |ρ.P w x - ρ.P v x|) * ‖w - v‖ ≤ c * ‖w - v‖ :=
    mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)
  rw [pairing_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-! ### Symmetric partials -/

variable [DecidableEq X]

set_option maxSynthPendingDepth 3 in
omit [DecidableEq X] in
/-- If `ρ` is a gradient, the bilinear form of the Jacobian is symmetric. -/
theorem IsGradient.symm (h : IsGradient V ρ) (hd : Differentiable ℝ ρ.P) (v u w : X → ℝ) :
    w ⬝ᵥ fderiv ℝ ρ.P v u = u ⬝ᵥ fderiv ℝ ρ.P v w := by
  have h1 : HasFDerivAt (fun v => pairing (ρ.P v)) (∑ x, ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : X => ℝ) x).comp (fderiv ℝ ρ.P v)).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x)) v :=
    HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_pi'.1 (hd v).hasFDerivAt x).smul_const _
  have h2 := second_derivative_symmetric h h1 u w
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
    smul_eq_mul] at h2
  simp only [dotProduct]
  rw [Finset.sum_congr rfl fun x _ => mul_comm (w x) _, h2]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **A gradient has symmetric partials** (Strzalecki, pp. 144, 175). -/
theorem IsGradient.symmetricPartials (h : IsGradient V ρ) (hd : Differentiable ℝ ρ.P) :
    SymmetricPartials ρ := by
  intro v x y _
  have h1 := h.symm hd v (Pi.single y 1) (Pi.single x 1)
  rw [single_one_dotProduct, single_one_dotProduct] at h1
  rw [sharePartial_eq hd, sharePartial_eq hd, h1]

/-- With symmetric partials the bilinear form of the Jacobian is symmetric. -/
theorem SymmetricPartials.symm (h : SymmetricPartials ρ) (hd : Differentiable ℝ ρ.P)
    (v u w : X → ℝ) : w ⬝ᵥ fderiv ℝ ρ.P v u = u ⬝ᵥ fderiv ℝ ρ.P v w := by
  simp only [dotProduct, fderiv_eq_sum hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    ring
  · rw [h v x y hxy]
    ring

set_option maxSynthPendingDepth 3 in
/-- **Symmetric partials give a potential** (Strzalecki, pp. 144, 175). -/
theorem SymmetricPartials.exists_gradient (h : SymmetricPartials ρ) (hd : Differentiable ℝ ρ.P) :
    ∃ V, IsGradient V ρ := by
  have h1 : ∀ v, HasFDerivAt (fun v => pairing (ρ.P v)) (∑ x, ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : X => ℝ) x).comp (fderiv ℝ ρ.P v)).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x)) v := fun v =>
    HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_pi'.1 (hd v).hasFDerivAt x).smul_const _
  obtain ⟨V, hV⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    (ω := fun v => pairing (ρ.P v)) isOpen_univ
    (fun v _ => (h1 v).differentiableAt.differentiableWithinAt) fun v _ u w => by
      have h2 := h.symm hd v u w
      rw [(h1 v).fderiv]
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_apply, smul_eq_mul]
      simp only [dotProduct] at h2
      rw [Finset.sum_congr rfl fun x _ => mul_comm _ (w x), h2]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  exact ⟨V, fun v => hV v (Set.mem_univ v)⟩

/-- **Symmetric partials are equivalent to `ρ = ∇V`** for some differentiable `V` (Strzalecki,
p. 144), for a differentiable `ρ`. -/
theorem claim_10_5_symmetric_iff_gradient (hd : Differentiable ℝ ρ.P) :
    SymmetricPartials ρ ↔ ∃ V, IsGradient V ρ :=
  ⟨fun h => h.exists_gradient hd, fun ⟨_, h⟩ => h.symmetricPartials hd⟩

/-! ### Gross substitutes and definiteness -/

/-- **The Jacobian as a weighted graph Laplacian**: with symmetric partials
`w · J w = -½ ∑_{x,y} (w_x - w_y)² ∂ρ_x/∂v_y`. -/
theorem jacobianForm_laplacian (hs : SymmetricPartials ρ) (hd : Differentiable ℝ ρ.P)
    (v w : X → ℝ) : jacobianForm ρ v w =
      -(1 / 2) * ∑ x, ∑ y, (w x - w y) ^ 2 * sharePartial ρ x y v := by
  have hsym : ∀ x y, sharePartial ρ x y v = sharePartial ρ y x v := fun x y => by
    by_cases hxy : x = y
    · rw [hxy]
    · exact hs v x y hxy
  have hcol : ∀ y, ∑ x, sharePartial ρ x y v = 0 := fun y => by
    have h1 := sum_fderiv hd v (Pi.single y 1)
    rwa [Finset.sum_congr rfl fun x _ => (sharePartial_eq hd x y v).symm] at h1
  have h1 : ∑ x, ∑ y, w x ^ 2 * sharePartial ρ x y v = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun y _ => hsym x y, hcol, mul_zero]
  have h2 : ∑ x, ∑ y, w y ^ 2 * sharePartial ρ x y v = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => by rw [← Finset.mul_sum, hcol, mul_zero]
  have h3 : ∑ x, ∑ y, (w x - w y) ^ 2 * sharePartial ρ x y v =
      ∑ x, ∑ y, w x ^ 2 * sharePartial ρ x y v + ∑ x, ∑ y, w y ^ 2 * sharePartial ρ x y v -
        2 * ∑ x, ∑ y, w x * w y * sharePartial ρ x y v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h3, h1, h2, jacobianForm_eq hd]
  ring

/-- **Symmetric partials and gross substitutes imply that the Jacobian is symmetric and positive
semi-definite** (Strzalecki, p. 144). The weak form of gross substitutes is enough. -/
theorem claim_10_5_posSemidef (hs : SymmetricPartials ρ) (hg : WeakGrossSubstitutes ρ)
    (hd : Differentiable ℝ ρ.P) :
    (∀ v u w, w ⬝ᵥ fderiv ℝ ρ.P v u = u ⬝ᵥ fderiv ℝ ρ.P v w) ∧ PosSemidefJacobian ρ := by
  refine ⟨hs.symm hd, fun v w => ?_⟩
  rw [jacobianForm_laplacian hs hd]
  have h1 : ∑ x, ∑ y, (w x - w y) ^ 2 * sharePartial ρ x y v ≤ 0 :=
    Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => by
      by_cases hxy : x = y
      · simp [hxy]
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hg v x y hxy)
  linarith

/-- **With strict gross substitutes the Jacobian is positive definite** on the vectors with sum
zero: the conditions of Theorem 10.11 are weaker than those of Theorem 10.5 (Strzalecki,
p. 149). -/
theorem claim_10_8_posDef (hs : SymmetricPartials ρ) (hg : GrossSubstitutes ρ)
    (hd : Differentiable ℝ ρ.P) : PosDefJacobian ρ := by
  intro v w hw hne
  rw [jacobianForm_laplacian hs hd]
  have h0 : ∀ x y, (w x - w y) ^ 2 * sharePartial ρ x y v ≤ 0 := fun x y => by
    by_cases hxy : x = y
    · simp [hxy]
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hg v x y hxy).le
  obtain ⟨x, y, hxy⟩ : ∃ x y, w x ≠ w y := by
    by_contra h
    push Not at h
    refine hne (funext fun x => ?_)
    rw [Finset.sum_congr rfl fun y _ => h y x, Finset.sum_const, nsmul_eq_mul] at hw
    have : Nonempty X := ⟨x⟩
    exact (mul_eq_zero.1 hw).resolve_left (Nat.cast_ne_zero.2 Finset.univ_nonempty.card_pos.ne')
  have h1 : (w x - w y) ^ 2 * sharePartial ρ x y v < 0 :=
    mul_neg_of_pos_of_neg (by have := sub_ne_zero.2 hxy; positivity)
      (hg v x y fun e => hxy (by rw [e]))
  have h2 : ∑ x, ∑ y, (w x - w y) ^ 2 * sharePartial ρ x y v < 0 :=
    Finset.sum_neg' (fun x _ => Finset.sum_nonpos fun y _ => h0 x y)
      ⟨x, Finset.mem_univ x, Finset.sum_neg' (fun y _ => h0 x y) ⟨y, Finset.mem_univ y, h1⟩⟩
  linarith

omit [DecidableEq X] in
/-- Positive definite Jacobians are positive semi-definite, under translation invariance. -/
theorem PosDefJacobian.posSemidef (h : PosDefJacobian ρ) (hT : TranslationInvariance ρ)
    (hd : Differentiable ℝ ρ.P) : PosSemidefJacobian ρ := by
  intro v w
  by_cases hX : Nonempty X
  swap
  · rw [not_nonempty_iff] at hX
    simp [jacobianForm]
  let m : ℝ := (∑ x, w x) / Fintype.card X
  let u : X → ℝ := fun x => w x - m
  have hu : ∑ x, u x = 0 := by
    simp only [u, m, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    field_simp
    ring
  have e : w = u + fun _ => m := funext fun x => by simp [u]
  have h1 : jacobianForm ρ v w = jacobianForm ρ v u := by
    unfold jacobianForm
    rw [e, map_add, hT.fderiv_const hd, add_zero, add_dotProduct]
    have h2 : (fun _ : X => m) ⬝ᵥ fderiv ℝ ρ.P v u = 0 := by
      simp only [dotProduct, ← Finset.mul_sum, sum_fderiv hd, mul_zero]
    rw [h2, add_zero]
  rw [h1]
  by_cases h0 : u = 0
  · simp [jacobianForm, h0]
  · exact (h v u hu h0).le

/-! ### Every interior vector of shares is attained -/

omit [DecidableEq X] in
/-- A potential of `ρ` grows by `k` if all utilities grow by `k`, because the shares sum to
one. -/
theorem IsGradient.add_const (h : IsGradient V ρ) (v : X → ℝ) (k : ℝ) :
    V (fun x => v x + k) = V v + k := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (v + s • fun _ : X => (1 : ℝ)) - s) 0 t := by
    intro t
    have h2 := (h.hasDerivAt_line v (fun _ => 1) t).sub (hasDerivAt_id t)
    have h3 : ρ.P (v + t • fun _ : X => (1 : ℝ)) ⬝ᵥ (fun _ : X => (1 : ℝ)) = 1 := by
      simp only [dotProduct, mul_one, ρ.sum_eq_one]
    rw [h3, sub_self] at h2
    exact h2
  have h4 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) k 0
  have e : (v + k • fun _ : X => (1 : ℝ)) = fun x => v x + k := funext fun x => by simp
  simp only [zero_smul, add_zero, sub_zero, e] at h4
  linarith

omit [DecidableEq X] in
/-- **A gradient system is translation invariant.** -/
theorem IsGradient.translationInvariance (h : IsGradient V ρ) : TranslationInvariance ρ := by
  classical
  intro v k
  have h1 : HasFDerivAt (fun w : X → ℝ => V (fun x => w x + k))
      (pairing (ρ.P fun x => v x + k)) v :=
    (h fun x => v x + k).comp v ((hasFDerivAt_id v).add_const (fun _ : X => k))
  have h2 : (fun w : X → ℝ => V (fun x => w x + k)) = fun w => V w + k :=
    funext fun w => h.add_const w k
  rw [h2] at h1
  have h3 := h1.unique ((h v).add_const k)
  funext x
  have h4 := congrArg (fun L => L (Pi.single x 1)) h3
  simpa only [pairing_apply, dotProduct_single, mul_one] using h4

/-- **Condition (i) of Theorem 10.5 follows from condition (iii)**: symmetric partials imply
translation invariance, because the shares sum to one. -/
theorem SymmetricPartials.translationInvariance (h : SymmetricPartials ρ)
    (hd : Differentiable ℝ ρ.P) : TranslationInvariance ρ :=
  (h.exists_gradient hd).choose_spec.translationInvariance

/-- **Every interior vector of shares is attained.** Let `ρ = ∇V` with `V` convex, and let `ρ`
satisfy full limit demand. Then for all `p > 0` with sum one there is `v`
with `ρ(·, v) = p`: it minimises `V(v) - p · v`. -/
theorem IsGradient.exists_eq (h : IsGradient V ρ) (hV : ConvexOn ℝ Set.univ V)
    (hF : FullLimitDemand ρ) {p : X → ℝ} (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) :
    ∃ v, ρ.P v = p := by
  have hX : Nonempty X := ρ.nonempty 0
  have hsub := h.isSubgradient hV
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun v => (h v).continuousAt
  let f : (X → ℝ) → ℝ := fun v => V v - p ⬝ᵥ v
  have hfc : Continuous f := hVc.sub (by unfold dotProduct; fun_prop)
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  let m : ℝ := p x₀
  have hm : 0 < m := hp x₀
  have hu : ∀ x, ∃ u : X → ℝ, 1 - m / 2 < ρ.P u x := fun x => by
    obtain ⟨t, ht⟩ := ((hF 0 x).eventually (lt_mem_nhds (by linarith : 1 - m / 2 < 1))).exists
    exact ⟨_, ht⟩
  choose u hu using hu
  let C : ℝ := ∑ x, |V (u x) - ρ.P (u x) ⬝ᵥ u x|
  let N : Set (X → ℝ) := {v | (∀ y, v y ≤ 0) ∧ ∃ x, v x = 0}
  have hbound : ∀ v ∈ N, m / 2 * ‖v‖ - C ≤ f v := by
    rintro v ⟨hv, x, hx⟩
    have h1 := hsub (u x) v
    rw [dotProduct_sub] at h1
    have h2 : -C ≤ V (u x) - ρ.P (u x) ⬝ᵥ u x := by
      have h3 : |V (u x) - ρ.P (u x) ⬝ᵥ u x| ≤ C :=
        Finset.single_le_sum (f := fun x => |V (u x) - ρ.P (u x) ⬝ᵥ u x|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      linarith [neg_abs_le (V (u x) - ρ.P (u x) ⬝ᵥ u x)]
    obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun y => |v y|) Finset.univ_nonempty
    have hnorm : ‖v‖ ≤ |v z| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun y => hz y (Finset.mem_univ y)
    have hterm : ∀ y, 0 ≤ (ρ.P (u x) y - p y) * v y := fun y => by
      by_cases hy : y = x
      · rw [hy, hx, mul_zero]
      · have h4 := ρ.add_le_one (u x) hy
        have h5 := hx₀ y (Finset.mem_univ y)
        have h6 := hu x
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hv y)
    have h3 : m / 2 * |v z| ≤ ρ.P (u x) ⬝ᵥ v - p ⬝ᵥ v := by
      rw [← sub_dotProduct]
      refine le_trans ?_ (Finset.single_le_sum (f := fun y => (ρ.P (u x) - p) y * v y)
        (fun y _ => hterm y) (Finset.mem_univ z))
      by_cases hy : z = x
      · rw [hy, hx]
        simp
      · have h4 := ρ.add_le_one (u x) hy
        have h5 := hx₀ z (Finset.mem_univ z)
        have h6 := hu x
        rw [abs_of_nonpos (hv z), Pi.sub_apply]
        nlinarith [hv z]
    have h7 : m / 2 * ‖v‖ ≤ m / 2 * |v z| := mul_le_mul_of_nonneg_left hnorm (by linarith)
    simp only [f]
    linarith
  have hNclosed : IsClosed N := by
    have e : N = (⋂ y, {v : X → ℝ | v y ≤ 0}) ∩ ⋃ x, {v : X → ℝ | v x = 0} := by
      ext v
      simp [N]
    rw [e]
    exact (isClosed_iInter fun y => isClosed_le (continuous_apply y) continuous_const).inter
      (isClosed_iUnion_of_finite fun x => isClosed_eq (continuous_apply x) continuous_const)
  let R : ℝ := 2 / m * (|f 0| + |C|)
  have hR : 0 ≤ R := by positivity
  have h0N : (0 : X → ℝ) ∈ N := ⟨fun _ => le_rfl, hX.some, rfl⟩
  have hcomp := (isCompact_closedBall (0 : X → ℝ) R).inter_left hNclosed
  obtain ⟨v₀, hv₀, hmin⟩ := hcomp.exists_isMinOn ⟨0, h0N, by simpa using hR⟩
    hfc.continuousOn
  have hminN : ∀ v ∈ N, f v₀ ≤ f v := by
    intro v hv
    by_cases hball : ‖v‖ ≤ R
    · exact hmin ⟨hv, by simpa using hball⟩
    · have h1 : f v₀ ≤ f 0 := hmin ⟨h0N, by simpa using hR⟩
      have h2 := hbound v hv
      have h3 : m / 2 * R = |f 0| + |C| := by
        simp only [R]
        field_simp
      have h4 : m / 2 * R ≤ m / 2 * ‖v‖ :=
        mul_le_mul_of_nonneg_left (not_le.1 hball).le (by linarith)
      linarith [le_abs_self (f 0), le_abs_self C]
  have hglob : ∀ v, f v₀ ≤ f v := by
    intro v
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have h1 := hminN (fun y => v y + -v x)
      ⟨fun y => by linarith [hx y (Finset.mem_univ y)], x, by ring⟩
    have h2 : f (fun y => v y + -v x) = f v := by
      simp only [f]
      rw [h.add_const]
      have h3 : p ⬝ᵥ (fun y => v y + -v x) = p ⬝ᵥ v - v x := by
        simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
        ring
      rw [h3]
      ring
    rwa [h2] at h1
  have hd : HasFDerivAt f (pairing (ρ.P v₀) - pairing p) v₀ := by
    have h1 := (h v₀).sub (pairing p).hasFDerivAt
    have e : (V - (pairing p : (X → ℝ) → ℝ)) = f := funext fun v => by
      simp only [Pi.sub_apply, f, pairing_apply]
    rwa [e] at h1
  have h0 : pairing (ρ.P v₀) - pairing p = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall hglob) hd
  refine ⟨v₀, funext fun x => ?_⟩
  classical
  have h1 := congrArg (fun L => L (Pi.single x 1)) h0
  simp only [sub_apply, pairing_apply, dotProduct_single, mul_one, zero_apply] at h1
  linarith

/-! ### Theorem A.10.1 -/

omit [DecidableEq X] in
/-- Cyclic monotonicity in the sign convention of Chambers and Echenique. -/
theorem cyclicMonotonicity_iff : CyclicMonotonicity ρ ↔
    CE.Foundations.CyclicallyMonotone Set.univ fun v => {-ρ.P v} := by
  have key : ∀ (n : ℕ) (x z : ℕ → X → ℝ), (∀ i < n, z i ∈ ({-ρ.P (x i)} : Set (X → ℝ))) →
      ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i) =
        ∑ i ∈ Finset.range n, ρ.P (x i) ⬝ᵥ (x i - x (i + 1)) := fun n x z hz =>
    Finset.sum_congr rfl fun i hi => by
      rw [Set.mem_singleton_iff.1 (hz i (Finset.mem_range.1 hi)), neg_dotProduct,
        ← dotProduct_neg, neg_sub]
  constructor
  · intro h n x z _ hz hc
    rw [key n x z hz]
    exact h n x hc
  · intro h n x hc
    have h1 := h n x (fun i => -ρ.P (x i)) (fun _ _ => trivial) (fun _ _ => rfl) hc
    rwa [key n x _ fun _ _ => rfl] at h1

omit [DecidableEq X] in
/-- Cyclic monotonicity is the existence of a function with subgradients `ρ`; no continuity is
needed. -/
theorem cyclicMonotonicity_iff_subgradient :
    CyclicMonotonicity ρ ↔ ∃ V, IsSubgradient V ρ := by
  have h1 := (CE.Foundations.theorem_1_9_finite_values (X := Set.univ)
    (ρ := fun v => {-ρ.P v}) Set.univ_nonempty
      (Or.inl fun _ _ => Set.singleton_nonempty _)).out 1 2
  rw [cyclicMonotonicity_iff, h1]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun v => -u v, fun v w => ?_⟩
    have h2 := hu v trivial w trivial _ rfl
    rw [neg_dotProduct] at h2
    linarith
  · rintro ⟨V, hV⟩
    refine ⟨fun v => -V v, ?_⟩
    rintro v - w - _ rfl
    have h2 := hV v w
    rw [neg_dotProduct]
    linarith

omit [DecidableEq X] in
/-- **Theorem A.10.1, (a) iff (c)** (Strzalecki, p. 175), for every continuous `ρ`: cyclic
monotonicity holds iff `ρ = ∇V` for some convex and differentiable `V`. -/
theorem theorem_A_10_1_continuous (hc : Continuous ρ.P) :
    CyclicMonotonicity ρ ↔ ∃ V, ConvexOn ℝ Set.univ V ∧ IsGradient V ρ := by
  rw [cyclicMonotonicity_iff_subgradient]
  exact ⟨fun ⟨V, h⟩ => ⟨V, h.convexOn, h.isGradient hc⟩,
    fun ⟨V, h1, h2⟩ => ⟨V, h2.isSubgradient h1⟩⟩

omit [DecidableEq X] in
/-- The derivative of `t ↦ ρ(v + t w) · w` is the quadratic form of the Jacobian. -/
theorem hasDerivAt_share_line (hd : Differentiable ℝ ρ.P) (v w : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ρ.P (v + s • w) ⬝ᵥ w) (jacobianForm ρ (v + t • w) w) t := by
  have h1 : HasDerivAt (fun s : ℝ => v + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add v
  have h2 := hasDerivAt_pi.1 ((hd (v + t • w)).hasFDerivAt.comp_hasDerivAt t h1)
  have h3 : HasDerivAt (fun s : ℝ => ∑ x, ρ.P (v + s • w) x * w x)
      (∑ x, fderiv ℝ ρ.P (v + t • w) w x * w x) t :=
    HasDerivAt.fun_sum fun x _ => (h2 x).mul_const (w x)
  have e : jacobianForm ρ (v + t • w) w = ∑ x, fderiv ℝ ρ.P (v + t • w) w x * w x :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [e]
  exact h3

omit [DecidableEq X] in
/-- A potential is convex iff the Jacobian is positive semi-definite. -/
theorem IsGradient.convexOn_iff (h : IsGradient V ρ) (hd : Differentiable ℝ ρ.P) :
    ConvexOn ℝ Set.univ V ↔ PosSemidefJacobian ρ := by
  constructor
  · intro hV v w
    have hs := h.isSubgradient hV
    have hm : Monotone fun s : ℝ => ρ.P (v + s • w) ⬝ᵥ w := by
      intro s t hst
      rcases hst.eq_or_lt with rfl | hlt
      · exact le_rfl
      have h1 := hs (v + s • w) (v + t • w)
      have h2 := hs (v + t • w) (v + s • w)
      have e1 : v + t • w - (v + s • w) = (t - s) • w := by module
      have e2 : v + s • w - (v + t • w) = (-(t - s)) • w := by module
      rw [e1, dotProduct_smul, smul_eq_mul] at h1
      rw [e2, dotProduct_smul, smul_eq_mul] at h2
      have h3 : 0 ≤ (t - s) * (ρ.P (v + t • w) ⬝ᵥ w - ρ.P (v + s • w) ⬝ᵥ w) := by linarith
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 (sub_pos.2 hlt))
    have h1 := hasDerivAt_share_line hd v w 0
    rw [zero_smul, add_zero] at h1
    rw [← h1.deriv]
    exact hm.deriv_nonneg
  · intro hp
    refine IsSubgradient.convexOn (ρ := ρ) fun v w => ?_
    have hm : Monotone fun s : ℝ => ρ.P (v + s • (w - v)) ⬝ᵥ (w - v) :=
      monotone_of_deriv_nonneg (fun s => (hasDerivAt_share_line hd v _ s).differentiableAt)
        fun s => by
          rw [(hasDerivAt_share_line hd v _ s).deriv]
          exact hp _ _
    obtain ⟨t, ht, h1⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => V (v + s • (w - v)))
      (fun s => ρ.P (v + s • (w - v)) ⬝ᵥ (w - v)) one_pos
      (fun s _ => (h.hasDerivAt_line v _ s).continuousAt.continuousWithinAt)
      fun s _ => h.hasDerivAt_line v _ s
    have h2 := hm ht.1.le
    simp only [zero_smul, add_zero, one_smul, sub_zero, div_one] at h1 h2
    have e : v + (w - v) = w := by abel
    rw [e] at h1
    linarith

/-- **Theorem A.10.1** (Strzalecki, p. 175). For a continuously differentiable `ρ` the following are
equivalent: (a) `ρ` satisfies cyclic monotonicity; (b) `ρ` has symmetric partials and a positive
semi-definite Jacobian; (c) `ρ = ∇V` for some convex and differentiable `V`. -/
theorem theorem_A_10_1 (h : ContDiff ℝ 1 ρ.P) :
    [CyclicMonotonicity ρ, SymmetricPartials ρ ∧ PosSemidefJacobian ρ,
      ∃ V, ConvexOn ℝ Set.univ V ∧ IsGradient V ρ].TFAE := by
  have hd : Differentiable ℝ ρ.P := h.differentiable one_ne_zero
  tfae_have 1 ↔ 3 := theorem_A_10_1_continuous h.continuous
  tfae_have 3 → 2 := fun ⟨V, h1, h2⟩ => ⟨h2.symmetricPartials hd, (h2.convexOn_iff hd).1 h1⟩
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ => by
    obtain ⟨V, hV⟩ := h1.exists_gradient hd
    exact ⟨V, (hV.convexOn_iff hd).2 h2, hV⟩
  tfae_finish

/-- **Symmetric partials and positive semi-definiteness hold iff `ρ` is the gradient of a convex
function** (Strzalecki, p. 144). -/
theorem claim_10_5_convex_gradient (h : ContDiff ℝ 1 ρ.P) :
    SymmetricPartials ρ ∧ PosSemidefJacobian ρ ↔ ∃ V, ConvexOn ℝ Set.univ V ∧ IsGradient V ρ :=
  (theorem_A_10_1 h).out 2 3

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Williams-Daly-Zachary lemma

Strzalecki, *Stochastic Choice Theory*, Sections 10.3 and 10.4 (pp. 142-144): in simple IARU the
shares are the gradient of the social surplus (Lemma 10.4). If the shocks have no finite means the
shares are still a gradient, of the expected *change* of the maximal utility (footnote 8). Also:
simple IARU is continuous, translation invariant and has zero and full limit demand; with a positive
density the map from normalised utilities to interior shares is a bijection (Section 10.3).
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

variable {X : Type*} [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ε : Ω → X → ℝ} {ρ : DemandSystem X}

/-! ### Limits of the shares -/

/-- For almost every `ω` the utilities `v + ε` have a unique maximiser. -/
theorem SimpleIARURep.ae_unique (h : SimpleIARURep P ε ρ) (v : X → ℝ) :
    ∀ᵐ ω ∂P, ∃ x, ∀ y, y ≠ x → v y + ε ω y < v x + ε ω x := by
  have : Nonempty X := ρ.nonempty 0
  filter_upwards [h.smooth.isProper h.measurable v Finset.univ Finset.univ_nonempty] with ω hω
  obtain ⟨x, ⟨-, hx⟩, hu⟩ := hω
  refine ⟨x, fun y hy => lt_of_le_of_ne (hx y (Finset.mem_univ y)) fun he => hy ?_⟩
  exact hu y ⟨Finset.mem_univ y, fun z hz => (hx z hz).trans he.ge⟩

/-- The utilities `v + ε` are measurable. -/
theorem SimpleIARURep.measurable_utility (h : SimpleIARURep P ε ρ) (v : X → ℝ) :
    Measurable fun ω y => v y + ε ω y :=
  measurable_pi_iff.2 fun x => (measurable_pi_iff.1 h.measurable x).const_add (v x)

/-- **Convergence of shares**: if almost surely the event that `x` is best at `u i` eventually
agrees with the event `B`, the shares converge to the probability of `B`. -/
theorem SimpleIARURep.tendsto_share (h : SimpleIARURep P ε ρ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → X → ℝ} {x : X} {B : Set Ω} (hB : MeasurableSet B)
    (hu : ∀ᵐ ω ∂P, ∀ᶠ i in l, ((∀ y, u i y + ε ω y ≤ u i x + ε ω x) ↔ ω ∈ B)) :
    Tendsto (fun i => ρ.P (u i) x) l (𝓝 (P.real B)) := by
  have := h.isProb
  have hm : ∀ v : X → ℝ, MeasurableSet (argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x) :=
    fun v => measurableSet_argmaxEvent (h.measurable_utility v) _ _
  simp only [h.prob_eq]
  simp only [← integral_indicator_one (hm _), ← integral_indicator_one hB]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun i => (measurable_const.indicator (hm _)).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_) (integrable_const _) ?_
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    simp
  · filter_upwards [hu] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with i hi
    by_cases hb : ω ∈ B
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem]
      exact fun y _ => hi.2 hb y
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem]
      exact fun hm => hb (hi.1 fun y => hm y (Finset.mem_univ y))

/-- **Simple IARU is continuous in the utilities.** -/
theorem SimpleIARURep.continuous (h : SimpleIARURep P ε ρ) : Continuous ρ.P := by
  refine continuous_pi fun x => continuous_iff_continuousAt.2 fun v => ?_
  have hm := measurableSet_argmaxEvent (h.measurable_utility v) Finset.univ x
  have key := h.tendsto_share (l := 𝓝 v) (u := fun w => w) (x := x) hm ?_
  · rw [← h.prob_eq] at key
    exact key
  · filter_upwards [h.ae_unique v] with ω hω
    obtain ⟨z, hz⟩ := hω
    have h1 : ∀ᶠ w : X → ℝ in 𝓝 v, ∀ y, y ≠ z → w y + ε ω y < w z + ε ω z := by
      refine eventually_all.2 fun y => ?_
      by_cases hy : y = z
      · exact Eventually.of_forall fun _ hne => absurd hy hne
      · have h2 : ContinuousAt (fun w : X → ℝ => (w z + ε ω z) - (w y + ε ω y)) v := by fun_prop
        filter_upwards [h2.eventually (lt_mem_nhds (sub_pos.2 (hz y hy)))] with w hw _
        exact sub_pos.1 hw
    filter_upwards [h1] with w hw
    by_cases hx : x = z
    · subst hx
      refine iff_of_true (fun y => ?_) fun y _ => ?_
      · by_cases hy : y = x
        · rw [hy]
        · exact (hw y hy).le
      · by_cases hy : y = x
        · rw [hy]
        · exact (hz y hy).le
    · exact iff_of_false (fun h3 => absurd (h3 z) (not_le.2 (hw x hx)))
        fun h3 => absurd (h3 z (Finset.mem_univ z)) (not_le.2 (hz x hx))

/-- **Condition (i) is necessary** (Strzalecki, pp. 143-144): only utility differences matter. -/
theorem SimpleIARURep.translationInvariance (h : SimpleIARURep P ε ρ) :
    TranslationInvariance ρ := by
  intro v k
  funext x
  rw [h.prob_eq, h.prob_eq]
  congr 1
  ext ω
  refine forall₂_congr fun y _ => ?_
  constructor <;> intro h1 <;> linarith

variable [DecidableEq X]

/-- **Condition (ii) is necessary with two or more goods** (Strzalecki, pp. 143-144): if the
utility of `x` falls without bound its share goes to zero. -/
theorem SimpleIARURep.zeroLimitDemand [Nontrivial X] (h : SimpleIARURep P ε ρ) :
    ZeroLimitDemand ρ := by
  intro v x
  obtain ⟨y, hy⟩ := exists_ne x
  have key := h.tendsto_share (l := atBot) (u := fun t => Function.update v x t) (x := x)
    MeasurableSet.empty (Eventually.of_forall fun ω => ?_)
  · simpa using key
  · filter_upwards [eventually_lt_atBot (v y + ε ω y - ε ω x)] with t ht
    refine iff_of_false (fun h1 => ?_) (Set.notMem_empty ω)
    have h2 := h1 y
    rw [Function.update_of_ne hy, Function.update_self] at h2
    linarith

/-- **Full limit demand is necessary**: if the utility of `x` rises without bound its share goes to
one. The book does not list this property. -/
theorem SimpleIARURep.fullLimitDemand (h : SimpleIARURep P ε ρ) : FullLimitDemand ρ := by
  have := h.isProb
  intro v x
  have key := h.tendsto_share (l := atTop) (u := fun t => Function.update v x t) (x := x)
    MeasurableSet.univ (Eventually.of_forall fun ω => ?_)
  · simpa using key
  · have h1 : ∀ᶠ t : ℝ in atTop, ∀ y, v y + ε ω y - ε ω x ≤ t :=
      eventually_all.2 fun y => eventually_ge_atTop _
    filter_upwards [h1] with t ht
    refine iff_of_true (fun y => ?_) (Set.mem_univ ω)
    by_cases hy : y = x
    · rw [hy]
    · rw [Function.update_of_ne hy, Function.update_self]
      linarith [ht y]

/-- **Gross substitutes without derivatives**: if the utility of `y` rises, the shares of the other
goods do not rise. -/
theorem SimpleIARURep.antitone_other (h : SimpleIARURep P ε ρ) (v : X → ℝ) {x y : X} (hxy : x ≠ y) :
    Antitone fun t => ρ.P (Function.update v y t) x := by
  have := h.isProb
  intro s t hst
  simp only [h.prob_eq]
  refine measureReal_mono fun ω hω z hz => ?_
  have h1 := hω z hz
  simp only [Function.update_of_ne hxy] at h1 ⊢
  by_cases hzy : z = y
  · subst hzy
    rw [Function.update_self] at h1 ⊢
    linarith
  · rwa [Function.update_of_ne hzy] at h1 ⊢

/-- If the utility of `x` rises, its own share does not fall. -/
theorem SimpleIARURep.monotone_own (h : SimpleIARURep P ε ρ) (v : X → ℝ) (x : X) :
    Monotone fun t => ρ.P (Function.update v x t) x := by
  have := h.isProb
  intro s t hst
  simp only [h.prob_eq]
  refine measureReal_mono fun ω hω z hz => ?_
  have h1 := hω z hz
  simp only [Function.update_self] at h1 ⊢
  by_cases hzx : z = x
  · rw [hzx, Function.update_self]
  · rw [Function.update_of_ne hzx] at h1 ⊢
    linarith

/-! ### The surplus -/

omit [DecidableEq X]

/-- The maximum of finitely many numbers is Lipschitz. -/
theorem sup'_le_add_norm [Nonempty X] (u w : X → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty u ≤
      Finset.univ.sup' Finset.univ_nonempty w + ‖u - w‖ := by
  refine Finset.sup'_le _ _ fun x hx => ?_
  have h1 := (abs_le.1 (norm_le_pi_norm (u - w) x)).2
  have h2 := Finset.le_sup' w hx
  rw [Pi.sub_apply] at h1
  linarith

/-- **The relative surplus** `E[max (v + ε) - max ε]`: the expected change of the maximal utility
against the utilities zero. It is finite also if `ε` has no finite means. -/
noncomputable def relativeSurplus [Nonempty X] (P : Measure Ω) (ε : Ω → X → ℝ) (v : X → ℝ) : ℝ :=
  ∫ ω, (Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) -
    Finset.univ.sup' Finset.univ_nonempty (ε ω)) ∂P

/-- The change of the maximal utility is integrable, whatever the shocks. -/
theorem integrable_relative [Nonempty X] [IsFiniteMeasure P] (hε : Measurable ε) (v : X → ℝ) :
    Integrable (fun ω => Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) -
      Finset.univ.sup' Finset.univ_nonempty (ε ω)) P := by
  have h1 : ∀ x, Measurable fun ω => ε ω x := measurable_pi_iff.1 hε
  have h2 : Measurable fun ω => Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) :=
    measurable_menuMax (U := fun ω x => v x + ε ω x) (fun x => (h1 x).const_add (v x))
      ⟨Finset.univ, Finset.univ_nonempty⟩
  have h3 : Measurable fun ω => Finset.univ.sup' Finset.univ_nonempty (ε ω) :=
    measurable_menuMax (U := ε) h1 ⟨Finset.univ, Finset.univ_nonempty⟩
  refine Integrable.of_bound (h2.sub h3).aestronglyMeasurable ‖v‖
    (Eventually.of_forall fun ω => ?_)
  have e : (fun x => v x + ε ω x) - ε ω = v := funext fun x => by simp
  have h4 := sup'_le_add_norm (fun x => v x + ε ω x) (ε ω)
  have h5 := sup'_le_add_norm (ε ω) (fun x => v x + ε ω x)
  rw [e] at h4
  rw [← norm_neg, neg_sub, e] at h5
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The shares are subgradients of the relative surplus. -/
theorem SimpleIARURep.isSubgradient [Nonempty X] (h : SimpleIARURep P ε ρ) :
    IsSubgradient (relativeSurplus P ε) ρ := by
  classical
  have := h.isProb
  intro v w
  have hm : ∀ x, MeasurableSet (argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x) := fun x =>
    measurableSet_argmaxEvent (h.measurable_utility v) _ _
  have hint : Integrable (fun ω => ∑ x, (argmaxEvent (fun ω y => v y + ε ω y)
      Finset.univ x).indicator (fun _ => w x - v x) ω) P :=
    integrable_finsetSum _ fun x _ => (integrable_const _).indicator (hm x)
  have h1 : ρ.P v ⬝ᵥ (w - v) = ∫ ω, ∑ x, (argmaxEvent (fun ω y => v y + ε ω y)
      Finset.univ x).indicator (fun _ => w x - v x) ω ∂P := by
    rw [integral_finsetSum _ fun x _ => (integrable_const _).indicator (hm x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator (hm x), setIntegral_const, smul_eq_mul, h.prob_eq, Pi.sub_apply]
  rw [h1, relativeSurplus, relativeSurplus,
    ← integral_add (integrable_relative h.measurable v) hint]
  refine integral_mono_ae ((integrable_relative h.measurable v).add hint)
    (integrable_relative h.measurable w) ?_
  filter_upwards [h.ae_unique v] with ω hω
  obtain ⟨z, hz⟩ := hω
  have hle : ∀ y, v y + ε ω y ≤ v z + ε ω z := fun y => by
    by_cases hy : y = z
    · rw [hy]
    · exact (hz y hy).le
  have h2 : ∑ x, (argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x).indicator
      (fun _ => w x - v x) ω = w z - v z := by
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
    · have hmem : ω ∈ argmaxEvent (fun ω y => v y + ε ω y) Finset.univ z := fun y _ => hle y
      rw [Set.indicator_of_mem hmem]
    · intro x _ hx
      have hmem : ω ∉ argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x := fun hm =>
        absurd (hm z (Finset.mem_univ z)) (not_le.2 (hz x hx))
      rw [Set.indicator_of_notMem hmem]
  have h3 : Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) = v z + ε ω z :=
    le_antisymm (Finset.sup'_le _ _ fun y _ => hle y)
      (Finset.le_sup' (fun x => v x + ε ω x) (Finset.mem_univ z))
  have h4 : w z + ε ω z ≤ Finset.univ.sup' Finset.univ_nonempty (fun x => w x + ε ω x) :=
    Finset.le_sup' (fun x => w x + ε ω x) (Finset.mem_univ z)
  simp only [h2, h3]
  linarith

/-- **Shares are a gradient even without finite means** (Strzalecki, footnote 8, p. 144): for every
simple IARU `ρ = ∇W` with the convex function `W(v) = E[max (v + ε) - max ε]`. -/
theorem claim_10_5_footnote_8 [Nonempty X] (h : SimpleIARURep P ε ρ) :
    ConvexOn ℝ Set.univ (relativeSurplus P ε) ∧ IsGradient (relativeSurplus P ε) ρ :=
  ⟨h.isSubgradient.convexOn, h.isSubgradient.isGradient h.continuous⟩

/-- With finite means the social surplus is the relative surplus plus the constant `E max ε`. -/
theorem socialSurplus_eq_relative [Nonempty X] [IsProbabilityMeasure P]
    (hε : ∀ x, Integrable (fun ω => ε ω x) P) (hm : Measurable ε) (v : X → ℝ) :
    socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ =
      relativeSurplus P ε v + socialSurplus P ε ⟨Finset.univ, Finset.univ_nonempty⟩ := by
  have h1 : Integrable (fun ω => Finset.univ.sup' Finset.univ_nonempty (ε ω)) P :=
    claim_1_8_integrable ⟨Finset.univ, Finset.univ_nonempty⟩ fun x _ => hε x
  unfold socialSurplus relativeSurplus
  rw [← integral_add (integrable_relative hm v) h1]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp)

/-- **Lemma 10.4, Williams-Daly-Zachary** (Strzalecki, p. 143). Let `X` be finite, `ρ` a simple IARU
and let `ε` have finite first moments. Then (i) the social surplus `V(v) = E max (v + ε)` is finite,
(ii) `V` is differentiable and convex, and (iii) `ρ = ∇V`. -/
theorem lemma_10_4 [Nonempty X] (h : SimpleIARURep P ε ρ)
    (hε : ∀ x, Integrable (fun ω => ε ω x) P) :
    let V : (X → ℝ) → ℝ := fun v =>
      socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩
    (∀ v : X → ℝ, Integrable (fun ω =>
      Finset.univ.sup' Finset.univ_nonempty fun x => v x + ε ω x) P) ∧
      (Differentiable ℝ V ∧ ConvexOn ℝ Set.univ V) ∧ IsGradient V ρ := by
  have := h.isProb
  intro V
  have e : V = fun v => relativeSurplus P ε v +
      socialSurplus P ε ⟨Finset.univ, Finset.univ_nonempty⟩ :=
    funext (socialSurplus_eq_relative hε h.measurable)
  obtain ⟨h1, h2⟩ := claim_10_5_footnote_8 h
  have h3 : IsGradient V ρ := by
    rw [e]
    exact fun v => (h2 v).add_const _
  refine ⟨fun v => claim_1_8_integrable (U := fun ω x => v x + ε ω x)
    ⟨Finset.univ, Finset.univ_nonempty⟩ fun x _ => (integrable_const (v x)).add (hε x),
    ⟨fun v => (h3 v).differentiableAt, ?_⟩, h3⟩
  rw [e]
  exact h1.add_const _

/-- **The gradient of the log-sum is logit** (Strzalecki, p. 143). -/
theorem claim_10_4_logit [Nonempty X] :
    IsGradient (fun v => Real.log (∑ x, Real.exp (v x))) (logitDemand X) := by
  intro v
  have h0 : 0 < ∑ x, Real.exp (v x) := softmax_den_pos v Finset.univ_nonempty
  have h1 : HasFDerivAt (fun v : X → ℝ => ∑ x, Real.exp (v x))
      (∑ x, Real.exp (v x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) v :=
    HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_apply x v).exp
  have h2 := h1.log h0.ne'
  convert h2 using 1
  rw [pairing, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul]
  congr 1
  change softmax v Finset.univ x = _
  rw [softmax, div_eq_inv_mul]

/-- **The surplus of logit** (Strzalecki, p. 143, with the constant of `proposition_3_6`): with
Gumbel shocks `V(v) = log ∑_x e^{v(x)} + γ`, with Euler's constant `γ`. The book omits `γ`, which
does not matter for the gradient. -/
theorem claim_10_4_logit_surplus [Nonempty X] (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) (v : X → ℝ) :
    socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ =
      Real.log (∑ x, Real.exp (v x)) + Real.eulerMascheroniConstant := by
  have h1 := proposition_3_6 h hε one_pos v ⟨Finset.univ, Finset.univ_nonempty⟩
  simpa using h1

/-! ### Identification of the utilities -/

/-- **Utilities are identified up to a constant** (Strzalecki, p. 142): if the shocks have a
positive density, two vectors of utilities with the same shares differ by a constant. -/
theorem claim_10_3_identified (h : SimpleIARURep P ε ρ) (hd : HasPositiveDensity P ε)
    {v w : X → ℝ} (he : ρ.P v = ρ.P w) : ∃ k, ∀ x, v x = w x + k := by
  have := h.isProb
  have hX : Nonempty X := ρ.nonempty 0
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun x => v x - w x)
    Finset.univ_nonempty
  refine ⟨v x - w x, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨y, hy⟩ := hne
  have hlt : v y - w y < v x - w x :=
    lt_of_le_of_ne (hx y (Finset.mem_univ y)) fun e => hy (by linarith)
  have hsub : argmaxEvent (fun ω z => w z + ε ω z) Finset.univ x ⊆
      argmaxEvent (fun ω z => v z + ε ω z) Finset.univ x := fun ω hω z hz => by
    have h1 := hω z hz
    have h2 := hx z hz
    simp only at h1 h2 ⊢
    linarith
  have hyx : y ≠ x := fun e => by simp [e] at hlt
  let O : Set (X → ℝ) := {e | w x + e x < w y + e y ∧ v y + e y < v x + e x ∧
    ∀ z, z ≠ x → z ≠ y → v z + e z < v x + e x}
  have hO : IsOpen O := by
    have e : O = {e : X → ℝ | w x + e x < w y + e y} ∩ ({e : X → ℝ | v y + e y < v x + e x} ∩
        ⋂ z, {e : X → ℝ | z ≠ x → z ≠ y → v z + e z < v x + e x}) := by
      ext e
      simp [O]
    rw [e]
    refine (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_iInter_of_finite fun z => ?_))
    by_cases hz : z ≠ x ∧ z ≠ y
    · simp only [hz.1, hz.2, ne_eq, not_false_eq_true, true_implies]
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · have e2 : {e : X → ℝ | z ≠ x → z ≠ y → v z + e z < v x + e x} = Set.univ :=
        Set.eq_univ_of_forall fun e h1 h2 => absurd ⟨h1, h2⟩ hz
      rw [e2]
      exact isOpen_univ
  have hOne : O.Nonempty := by
    classical
    refine ⟨fun z => if z = x then 0 else if z = y then
      ((v x - v y) + (w x - w y)) / 2 else v x - v z - 1, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, hyx]
      linarith
    · simp only [↓reduceIte, hyx]
      linarith
    · intro z h1 h2
      simp only [↓reduceIte, h1, h2]
      linarith
  have hpos := hd.real_pos h.measurable hO hOne
  have hdisj : Disjoint (argmaxEvent (fun ω z => w z + ε ω z) Finset.univ x) (ε ⁻¹' O) :=
    Set.disjoint_left.2 fun ω h1 h2 => absurd (h1 y (Finset.mem_univ y)) (not_le.2 h2.1)
  have h3 : P.real (argmaxEvent (fun ω z => w z + ε ω z) Finset.univ x) + P.real (ε ⁻¹' O) ≤
      P.real (argmaxEvent (fun ω z => v z + ε ω z) Finset.univ x) := by
    rw [← measureReal_union hdisj (h.measurable hO.measurableSet)]
    refine measureReal_mono (Set.union_subset hsub fun ω hω z _ => ?_)
    by_cases h1 : z = x
    · rw [h1]
    · by_cases h2 : z = y
      · rw [h2]
        exact hω.2.1.le
      · exact (hω.2.2 z h1 h2).le
  rw [← h.prob_eq, ← h.prob_eq, he] at h3
  linarith

/-- **Every vector of positive shares comes from some utilities**, for every simple IARU. -/
theorem claim_10_3_onto (h : SimpleIARURep P ε ρ) {p : X → ℝ} (hp : ∀ x, 0 < p x)
    (hs : ∑ x, p x = 1) : ∃ v, ρ.P v = p := by
  classical
  have : Nonempty X := ρ.nonempty 0
  obtain ⟨h1, h2⟩ := claim_10_5_footnote_8 h
  exact h2.exists_eq h1 h.fullLimitDemand hp hs

/-- **Share inversion** (Strzalecki, pp. 142 and 148): if the shocks have a positive density, then
after normalising the utility of the good `o` to zero the map from utilities to shares is a
bijection onto the vectors of positive shares. -/
theorem claim_10_3_inversion (h : SimpleIARURep P ε ρ) (hd : HasPositiveDensity P ε) (o : X) :
    Set.BijOn ρ.P {v | v o = 0} {p | (∀ x, 0 < p x) ∧ ∑ x, p x = 1} := by
  have := h.isProb
  refine ⟨fun v _ => ⟨fun x => ?_, ρ.sum_eq_one v⟩, fun v hv w hw he => ?_, fun p hp => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_aruRep P h.measurable h.smooth v
    rw [h.prob_eq, ← hτ.ru.prob_eq _ x (Finset.mem_univ x)]
    exact claim_1_7_positive_density hτ hd _ x (Finset.mem_univ x)
  · obtain ⟨k, hk⟩ := claim_10_3_identified h hd he
    have h1 := hk o
    rw [Set.mem_ofPred_eq] at hv hw
    rw [hv, hw, zero_add] at h1
    exact funext fun x => by rw [hk x, ← h1, add_zero]
  · obtain ⟨v, hv⟩ := claim_10_3_onto h hp.1 hp.2
    refine ⟨fun x => v x + -v o, by simp, ?_⟩
    rw [h.translationInvariance v, hv]

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Shocks from the mixed partial derivatives of a demand system

The sufficiency half of the corrected Theorem 10.5 of Strzalecki, *Stochastic Choice Theory*
(p. 143). Fix a good `x₀` and let `G(v) = (-1)^{|X|-1} ∂^{|X|-1} ρ_{x₀}/∏_{y ≠ x₀} ∂v_y`. The shocks
get the joint density `f(e) = g(e_{x₀}) G(-e)`, where `g` is the standard normal density.

1. By the fundamental theorem of calculus the shocks reproduce the share of `x₀`.
2. The total mass is one by full limit demand.
3. The other shares agree because both demand systems are gradients (`demand_eq_of_share_eq`):
   the difference of two shares of `x` does not depend on `v_{x₀}`, and it vanishes as
   `v_{x₀} → ∞`.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {ρ : DemandSystem X}

/-! ### Monotonicity and limits -/

/-- **Weak gross substitutes for joint changes**: if the utilities of the other goods rise, the
share of `x` does not rise. -/
theorem WeakGrossSubstitutes.share_le (h : WeakGrossSubstitutes ρ) (hd : Differentiable ℝ ρ.P)
    {v w : X → ℝ} {x : X} (hx : v x = w x) (hvw : ∀ y, v y ≤ w y) : ρ.P w x ≤ ρ.P v x := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ρ.P (v + s • (w - v)) x)
      (fderiv ℝ ρ.P (v + t • (w - v)) (w - v) x) t := fun t => by
    have h2 : HasDerivAt (fun s : ℝ => v + s • (w - v)) (w - v) t := by
      simpa using ((hasDerivAt_id t).smul_const (w - v)).const_add v
    exact hasDerivAt_pi.1 ((hd _).hasFDerivAt.comp_hasDerivAt t h2) x
  have h3 : Antitone fun s : ℝ => ρ.P (v + s • (w - v)) x :=
    antitone_of_deriv_nonpos (fun t => (h1 t).differentiableAt) fun t => by
      rw [(h1 t).deriv, fderiv_eq_sum hd]
      refine Finset.sum_nonpos fun y _ => ?_
      by_cases hy : x = y
      · subst hy
        simp [hx]
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hvw y)) (h _ x y hy)
  have h4 := h3 (zero_le_one' ℝ)
  simpa using h4

/-- With full limit demand, the share of `x` vanishes if the utility of another good `y` goes to
infinity. -/
theorem FullLimitDemand.tendsto_other (h : FullLimitDemand ρ) (v : X → ℝ) {x y : X} (hxy : x ≠ y) :
    Tendsto (fun t => ρ.P (Function.update v y t) x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => 1 - ρ.P (Function.update v y t) y) atTop (𝓝 0) := by
    simpa using (h v y).const_sub 1
  exact squeeze_zero (fun t => ρ.nonneg _ _)
    (fun t => by linarith [ρ.add_le_one (Function.update v y t) hxy]) h1

/-- **Zero limit demand follows from full limit demand** and weak gross substitutes, if there are at
least two goods. -/
theorem FullLimitDemand.zeroLimitDemand [Nontrivial X] (h : FullLimitDemand ρ)
    (hT : TranslationInvariance ρ) (hg : WeakGrossSubstitutes ρ) (hd : Differentiable ℝ ρ.P) :
    ZeroLimitDemand ρ := by
  intro v x
  obtain ⟨y, hy⟩ := exists_ne x
  have h1 := (h.tendsto_other v hy.symm).comp
    (tendsto_atTop_add_const_right atBot (v y + v x) tendsto_neg_atBot_atTop)
  refine squeeze_zero' (Eventually.of_forall fun t => ρ.nonneg _ _) ?_ h1
  filter_upwards [eventually_le_atBot (v x)] with t ht
  have h2 := hT (Function.update v x t) (v x - t)
  rw [← h2]
  refine hg.share_le hd ?_ fun z => ?_
  · simp [Function.update_of_ne hy.symm]
  · by_cases hzy : z = y
    · subst hzy
      rw [Function.update_self, Function.update_of_ne hy]
      linarith
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx
        simp
      · rw [Function.update_of_ne hzx]
        linarith

/-- **A demand system with a potential is determined by the share of one good**, under full limit
demand. -/
theorem demand_eq_of_share_eq {ρ τ : DemandSystem X} {V W : (X → ℝ) → ℝ} (hV : IsGradient V ρ)
    (hW : IsGradient W τ) (h1 : FullLimitDemand ρ) (h2 : FullLimitDemand τ) {x₀ : X}
    (h : ∀ v, ρ.P v x₀ = τ.P v x₀) : ρ = τ := by
  have hconst : ∀ (v : X → ℝ) (s : ℝ), V (Function.update v x₀ s) - W (Function.update v x₀ s) =
      V v - W v := by
    intro v s
    have h3 : ∀ t, HasDerivAt (fun s => V (Function.update v x₀ s) - W (Function.update v x₀ s))
        0 t := fun t => by
      have h4 := (hV.hasDerivAt_update v x₀ t).sub (hW.hasDerivAt_update v x₀ t)
      rwa [h, sub_self] at h4
    have h5 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv)
      s (v x₀)
    simpa using h5
  refine AttributeSCF.ext_P fun v x => ?_
  by_cases hx : x = x₀
  · rw [hx, h]
  have hD : ∀ t, ρ.P (Function.update v x₀ t) x - τ.P (Function.update v x₀ t) x =
      ρ.P v x - τ.P v x := by
    intro t
    have h3 := (hV.hasDerivAt_update (Function.update v x₀ t) x (v x)).sub
      (hW.hasDerivAt_update (Function.update v x₀ t) x (v x))
    have h4 := (hV.hasDerivAt_update v x (v x)).sub (hW.hasDerivAt_update v x (v x))
    have e : ((fun s => V (Function.update (Function.update v x₀ t) x s)) -
        fun s => W (Function.update (Function.update v x₀ t) x s)) =
        (fun s => V (Function.update v x s)) - fun s => W (Function.update v x s) :=
      funext fun s => by
        simp only [Pi.sub_apply]
        rw [Function.update_comm (Ne.symm hx), hconst]
    rw [e] at h3
    have h5 := h3.unique h4
    have e2 : Function.update (Function.update v x₀ t) x (v x) = Function.update v x₀ t := by
      rw [Function.update_eq_iff]
      exact ⟨(Function.update_of_ne hx _ _).symm, fun _ _ => rfl⟩
    rwa [e2, Function.update_eq_self] at h5
  have h3 := (h1.tendsto_other v hx).sub (h2.tendsto_other v hx)
  simp only [hD, sub_zero] at h3
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)

/-! ### The density -/

/-- The goods other than `x₀`, as a list. -/
noncomputable def otherGoods (x₀ : X) : List X := (Finset.univ.erase x₀).toList

/-- The list of the other goods. -/
theorem mem_otherGoods {x₀ y : X} : y ∈ otherGoods x₀ ↔ y ≠ x₀ := by simp [otherGoods]

/-- All goods, listed with `x₀` first, are distinct. -/
theorem nodup_otherGoods (x₀ : X) : (x₀ :: otherGoods x₀).Nodup :=
  List.nodup_cons.2 ⟨fun h => mem_otherGoods.1 h rfl, Finset.nodup_toList _⟩

/-- The number of the other goods. -/
theorem length_otherGoods (x₀ : X) : (otherGoods x₀).length + 1 = Fintype.card X := by
  rw [otherGoods, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ x₀),
    Finset.card_univ]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨x₀⟩)

/-- The signed mixed partial derivative of the share of `x₀` in the utilities of all other goods. -/
noncomputable def topPartial (ρ : DemandSystem X) (x₀ : X) (v : X → ℝ) : ℝ :=
  (-1) ^ (otherGoods x₀).length * mixedPartial (fun w => ρ.P w x₀) (otherGoods x₀) v

/-- The mixed partial derivative is continuous. -/
theorem continuous_topPartial (h : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (x₀ : X) : Continuous (topPartial ρ x₀) := by
  refine continuous_const.mul (contDiff_mixedPartial (otherGoods x₀) 0 ?_).continuous
  refine (contDiff_share h x₀).of_le ?_
  rw [add_zero, ← length_otherGoods x₀]
  exact_mod_cast Nat.le_succ _

/-- The mixed partial derivative is nonnegative under the weak sign conditions. -/
theorem topPartial_nonneg (hg : WeakGrossSubstitutes ρ) (ha : WeakAlternatingSigns ρ) (x₀ : X)
    (v : X → ℝ) : 0 ≤ topPartial ρ x₀ v := by
  by_cases h : otherGoods x₀ = []
  · simpa [topPartial, h, mixedPartial] using ρ.nonneg v x₀
  · exact weak_signs_iff.1 ⟨hg, ha⟩ v x₀ _ (nodup_otherGoods x₀) h

/-- The mixed partial derivative is positive under the strict sign conditions. -/
theorem topPartial_pos (hg : GrossSubstitutes ρ) (ha : AlternatingSigns ρ) (x₀ : X)
    (v : X → ℝ) : 0 < topPartial ρ x₀ v := by
  by_cases h : otherGoods x₀ = []
  · have h1 : ∀ y : X, y = x₀ := fun y => by
      by_contra hy
      have h2 := mem_otherGoods.2 hy
      simp [h] at h2
    have h2 := ρ.sum_eq_one v
    rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _) fun y _ hy => absurd (h1 y) hy] at h2
    simp [topPartial, h, mixedPartial, h2]
  · exact signs_iff.1 ⟨hg, ha⟩ v x₀ _ (nodup_otherGoods x₀) h

omit [Fintype X] in
/-- An iterated integral over the coordinates in `s` only depends on the values of the function at
points that agree with the given point outside `s`. -/
theorem lmarginal_congr_outside {s : Finset X} {f f' : (X → ℝ) → ENNReal}
    {v : X → ℝ} (h : ∀ w : X → ℝ, (∀ z, z ∉ s → w z = v z) → f w = f' w) :
    (∫⋯∫⁻_s, f ∂fun _ => (volume : Measure ℝ)) v = (∫⋯∫⁻_s, f' ∂fun _ => volume) v := by
  unfold lmarginal
  refine lintegral_congr fun y => h _ fun z hz => ?_
  simp [Function.updateFinset, hz]

/-- **The share of `x₀` is the integral of the mixed partial derivative** over all utilities of the
other goods above given bounds. -/
theorem lmarginal_topPartial (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (hF : FullLimitDemand ρ) (hg : WeakGrossSubstitutes ρ) (ha : WeakAlternatingSigns ρ) (x₀ : X)
    (c w : X → ℝ) :
    (∫⋯∫⁻_Finset.univ.erase x₀, ({u | ∀ y, y ≠ x₀ → c y < u y} : Set (X → ℝ)).indicator
      (fun u => ENNReal.ofReal (topPartial ρ x₀ u)) ∂fun _ => volume) w =
      ENNReal.ofReal (ρ.P (Function.update c x₀ (w x₀)) x₀) := by
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by
    have := Fintype.card_pos_iff.2 ⟨x₀⟩
    exact_mod_cast this.ne')
  have hl : (otherGoods x₀).Nodup := (List.nodup_cons.1 (nodup_otherGoods x₀)).2
  have hset : (otherGoods x₀).toFinset = Finset.univ.erase x₀ := Finset.toList_toFinset _
  have hCl : ContDiff ℝ ((((otherGoods x₀).length : ℕ) : ℕ∞) : WithTop ℕ∞)
      fun v => ρ.P v x₀ := by
    refine (contDiff_share hC x₀).of_le ?_
    rw [← length_otherGoods x₀]
    exact_mod_cast Nat.le_succ _
  -- the limit of the mixed differences
  have hlim : Tendsto (fun n : ℕ => mixedDiff c (fun _ => (n : ℝ)) (otherGoods x₀)
      (fun v => ρ.P v x₀) w) atTop (𝓝 (ρ.P (Function.update c x₀ (w x₀)) x₀)) := by
    have e : (fun z => if z ∈ otherGoods x₀ then c z else w z) = Function.update c x₀ (w x₀) :=
      funext fun z => by
        by_cases hz : z = x₀
        · subst hz
          simp [mem_otherGoods]
        · simp [mem_otherGoods, hz]
    rw [← e]
    refine tendsto_mixedDiff hl fun S hS hne => ?_
    obtain ⟨y, hy⟩ := hne
    have hyx : y ≠ x₀ := mem_otherGoods.1 (List.mem_toFinset.1 (hS hy))
    have h1 := (hF.tendsto_other (Function.update c x₀ (w x₀)) hyx.symm).comp
      tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n => ρ.nonneg _ _) ?_ h1
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ z, c z ≤ (n : ℝ) :=
      eventually_all.2 fun z => tendsto_natCast_atTop_atTop.eventually_ge_atTop (c z)
    filter_upwards [h2] with n hn
    refine hg.share_le hd ?_ fun z => ?_
    · have h3 : x₀ ∉ S := fun h => mem_otherGoods.1 (List.mem_toFinset.1 (hS h)) rfl
      simp [boxCorner, h3, mem_otherGoods, Function.update_of_ne hyx.symm]
    · by_cases hzy : z = y
      · subst hzy
        simp [boxCorner, hy]
      · rw [Function.update_of_ne hzy]
        by_cases hzx : z = x₀
        · subst hzx
          have h3 : z ∉ S := fun h => mem_otherGoods.1 (List.mem_toFinset.1 (hS h)) rfl
          simp [boxCorner, h3, mem_otherGoods]
        · rw [Function.update_of_ne hzx]
          by_cases hzS : z ∈ S
          · simpa [boxCorner, hzS] using hn z
          · simp [boxCorner, hzS, mem_otherGoods, hzx]
  -- monotone convergence of the integrals over the boxes
  have hmeas : Measurable fun u => ENNReal.ofReal (topPartial ρ x₀ u) :=
    ENNReal.measurable_ofReal.comp (continuous_topPartial hC x₀).measurable
  have hbox : ∀ n : ℕ, (∫⋯∫⁻_Finset.univ.erase x₀,
      (coordBox c (fun _ => (n : ℝ)) (otherGoods x₀)).indicator
        (fun u => ENNReal.ofReal (topPartial ρ x₀ u)) ∂fun _ => volume) w =
      ∫⁻ y, (coordBox c (fun _ => (n : ℝ)) (otherGoods x₀)).indicator
        (fun u => ENNReal.ofReal (topPartial ρ x₀ u))
          (Function.updateFinset w (Finset.univ.erase x₀) y) ∂Measure.pi fun _ => volume :=
    fun n => rfl
  have hconv : Tendsto (fun n : ℕ => (∫⋯∫⁻_Finset.univ.erase x₀,
      (coordBox c (fun _ => (n : ℝ)) (otherGoods x₀)).indicator
        (fun u => ENNReal.ofReal (topPartial ρ x₀ u)) ∂fun _ => volume) w) atTop
      (𝓝 ((∫⋯∫⁻_Finset.univ.erase x₀, ({u | ∀ y, y ≠ x₀ → c y < u y} : Set (X → ℝ)).indicator
        (fun u => ENNReal.ofReal (topPartial ρ x₀ u)) ∂fun _ => volume) w)) := by
    simp only [hbox]
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
    · exact ((hmeas.indicator (measurableSet_coordBox _ _ _)).comp
        measurable_updateFinset).aemeasurable
    · refine Eventually.of_forall fun y n m hnm => ?_
      have hsub : coordBox c (fun _ => (n : ℝ)) (otherGoods x₀) ⊆
          coordBox c (fun _ => (m : ℝ)) (otherGoods x₀) := fun u hu z hz =>
        ⟨(hu z hz).1, (hu z hz).2.trans (Nat.cast_le.2 hnm)⟩
      exact Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le) _
    · refine Eventually.of_forall fun y => ?_
      set u := Function.updateFinset w (Finset.univ.erase x₀) y
      refine tendsto_const_nhds.congr' ?_
      have h2 : ∀ᶠ n : ℕ in atTop, ∀ z, u z ≤ (n : ℝ) :=
        eventually_all.2 fun z => tendsto_natCast_atTop_atTop.eventually_ge_atTop (u z)
      filter_upwards [h2] with n hn
      by_cases hu : ∀ y, y ≠ x₀ → c y < u y
      · rw [Set.indicator_of_mem (show u ∈ {u : X → ℝ | ∀ y, y ≠ x₀ → c y < u y} from hu),
          Set.indicator_of_mem (show u ∈ coordBox c (fun _ => (n : ℝ)) (otherGoods x₀) from
            fun z hz => ⟨hu z (mem_otherGoods.1 hz), hn z⟩)]
      · rw [Set.indicator_of_notMem (show u ∉ {u : X → ℝ | ∀ y, y ≠ x₀ → c y < u y} from hu),
          Set.indicator_of_notMem (show u ∉ coordBox c (fun _ => (n : ℝ)) (otherGoods x₀) from
            fun hm => hu fun z hz => (hm z (mem_otherGoods.2 hz)).1)]
  have hlim' := (ENNReal.continuous_ofReal.tendsto _).comp hlim
  refine tendsto_nhds_unique hconv (hlim'.congr' ?_)
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ z, c z ≤ (n : ℝ) :=
    eventually_all.2 fun z => tendsto_natCast_atTop_atTop.eventually_ge_atTop (c z)
  filter_upwards [h2] with n hn
  have h3 := (lmarginal_mixedPartial (a := c) (b := fun _ => (n : ℝ)) (otherGoods x₀) hl
    (fun v => ρ.P v x₀) hCl (topPartial_nonneg hg ha x₀) (fun z _ => hn z) w).2
  rw [hset] at h3
  exact h3.symm

/-- **The density of the shocks**: the standard normal density at `e_{x₀}` times the mixed partial
derivative at `-e`. -/
noncomputable def shockDensity (ρ : DemandSystem X) (x₀ : X) (e : X → ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 (e x₀) * topPartial ρ x₀ (-e)

/-- The density of the shocks is continuous. -/
theorem continuous_shockDensity
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) (x₀ : X) :
    Continuous (shockDensity ρ x₀) := by
  have h1 : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  exact (h1.comp (continuous_apply x₀)).mul ((continuous_topPartial hC x₀).comp continuous_neg)

/-- **The constructed shocks give `x₀` its share.** For all utilities `v` the event that `x₀` is the
strict best choice has probability `ρ(x₀, v)`. -/
theorem shock_probability (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (hT : TranslationInvariance ρ) (hF : FullLimitDemand ρ) (hg : WeakGrossSubstitutes ρ)
    (ha : WeakAlternatingSigns ρ) (x₀ : X) (v : X → ℝ) :
    (volume.withDensity fun e => ENNReal.ofReal (shockDensity ρ x₀ e))
      {e | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀} = ENNReal.ofReal (ρ.P v x₀) := by
  have hmG : Measurable fun u => ENNReal.ofReal (topPartial ρ x₀ u) :=
    ENNReal.measurable_ofReal.comp (continuous_topPartial hC x₀).measurable
  have hmf : Measurable fun e => ENNReal.ofReal (shockDensity ρ x₀ e) :=
    ENNReal.measurable_ofReal.comp (continuous_shockDensity hC x₀).measurable
  have hE : MeasurableSet {e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀} := by
    have e1 : {e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀} =
        ⋂ y, {e : X → ℝ | y ≠ x₀ → v y + e y < v x₀ + e x₀} := by
      ext e
      simp
    rw [e1]
    refine MeasurableSet.iInter fun y => ?_
    by_cases hy : y = x₀
    · simp [hy]
    · simp only [hy, ne_eq, not_false_eq_true, true_implies]
      exact measurableSet_lt (by fun_prop) (by fun_prop)
  rw [withDensity_apply _ hE, ← lintegral_indicator hE, ← lintegral_neg_eq_self]
  have hmF : Measurable fun x : X → ℝ =>
      {e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀}.indicator
        (fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (-x) :=
    (hmf.indicator hE).comp measurable_neg
  rw [volume_pi, lintegral_eq_lmarginal_univ (0 : X → ℝ),
    ← Finset.insert_erase (Finset.mem_univ x₀),
    lmarginal_insert _ hmF (Finset.notMem_erase x₀ _)]
  have key : ∀ s : ℝ, (∫⋯∫⁻_Finset.univ.erase x₀, (fun e : X → ℝ =>
      ({e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀}.indicator
        fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (-e)) ∂fun _ => volume)
          (Function.update 0 x₀ s) =
      ProbabilityTheory.gaussianPDF 0 1 (-s) * ENNReal.ofReal (ρ.P v x₀) := by
    intro s
    have h1 := lmarginal_topPartial hC hF hg ha x₀ (fun y => v y + (s - v x₀))
      (Function.update 0 x₀ s)
    have e2 : Function.update (fun y => v y + (s - v x₀)) x₀
        (Function.update (0 : X → ℝ) x₀ s x₀) = fun y => v y + (s - v x₀) := by
      rw [Function.update_self, Function.update_eq_iff]
      exact ⟨by ring, fun _ _ => rfl⟩
    rw [e2, hT] at h1
    rw [← h1]
    have h2 : ∀ F : (X → ℝ) → ENNReal, Measurable F →
        ProbabilityTheory.gaussianPDF 0 1 (-s) * (∫⋯∫⁻_Finset.univ.erase x₀, F ∂fun _ => volume)
          (Function.update 0 x₀ s) = (∫⋯∫⁻_Finset.univ.erase x₀,
            (fun u => ProbabilityTheory.gaussianPDF 0 1 (-s) * F u) ∂fun _ => volume)
              (Function.update 0 x₀ s) := fun F hF => by
      exact (lintegral_const_mul _ (hF.comp measurable_updateFinset)).symm
    rw [h2 _ (hmG.indicator (by
      have e1 : {u : X → ℝ | ∀ y, y ≠ x₀ → v y + (s - v x₀) < u y} =
          ⋂ y, {u : X → ℝ | y ≠ x₀ → v y + (s - v x₀) < u y} := by
        ext e
        simp
      rw [e1]
      refine MeasurableSet.iInter fun y => ?_
      by_cases hy : y = x₀
      · simp [hy]
      · simp only [hy, ne_eq, not_false_eq_true, true_implies]
        exact measurableSet_lt (by fun_prop) (by fun_prop)))]
    refine lmarginal_congr_outside fun u hu => ?_
    have hs : u x₀ = s := by simpa using hu x₀ (Finset.notMem_erase _ _)
    by_cases hm : ∀ y, y ≠ x₀ → v y + (s - v x₀) < u y
    · rw [Set.indicator_of_mem (show -u ∈ {e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀} from
        fun y hy => by
          have h3 := hm y hy
          simp only [Pi.neg_apply, hs]
          linarith),
        Set.indicator_of_mem (show u ∈ {u : X → ℝ | ∀ y, y ≠ x₀ → v y + (s - v x₀) < u y} from hm),
        shockDensity, neg_neg, Pi.neg_apply, hs,
        ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
      rfl
    · rw [Set.indicator_of_notMem (show -u ∉ {e : X → ℝ | ∀ y, y ≠ x₀ →
          v y + e y < v x₀ + e x₀} from fun h3 => hm fun y hy => by
          have h4 := h3 y hy
          simp only [Pi.neg_apply, hs] at h4
          linarith),
        Set.indicator_of_notMem (show u ∉ {u : X → ℝ | ∀ y, y ≠ x₀ →
          v y + (s - v x₀) < u y} from hm), mul_zero]
  have key' : ∀ s : ℝ, (∫⋯∫⁻_Finset.univ.erase x₀, (fun e : X → ℝ =>
      ({e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀}.indicator
        fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (-e)) ∂fun _ => volume)
          (Function.update 0 x₀ s) =
      (fun t => ProbabilityTheory.gaussianPDF 0 1 t * ENNReal.ofReal (ρ.P v x₀)) (-s) := key
  refine (lintegral_congr key').trans ?_
  refine (lintegral_neg_eq_self (μ := (volume : Measure ℝ)) fun t =>
    ProbabilityTheory.gaussianPDF 0 1 t * ENNReal.ofReal (ρ.P v x₀)).trans ?_
  rw [lintegral_mul_const _ (ProbabilityTheory.measurable_gaussianPDF 0 1),
    ProbabilityTheory.lintegral_gaussianPDF_eq_one 0 one_ne_zero, one_mul]

/-- **The constructed density has total mass one.** -/
theorem shock_isProbability (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (hT : TranslationInvariance ρ) (hF : FullLimitDemand ρ) (hg : WeakGrossSubstitutes ρ)
    (ha : WeakAlternatingSigns ρ) (x₀ : X) : IsProbabilityMeasure
      ((volume : Measure (X → ℝ)).withDensity fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) := by
  let A : ℕ → Set (X → ℝ) := fun n =>
    {e | ∀ y, y ≠ x₀ → Function.update (0 : X → ℝ) x₀ (n : ℝ) y + e y <
      Function.update (0 : X → ℝ) x₀ (n : ℝ) x₀ + e x₀}
  have hmono : Monotone A := fun n m hnm e he y hy => by
    have h1 := he y hy
    have h2 : (n : ℝ) ≤ m := by exact_mod_cast hnm
    rw [Function.update_of_ne hy, Function.update_self] at h1 ⊢
    linarith
  have hU : ⋃ n, A n = Set.univ := by
    refine Set.eq_univ_of_forall fun e => Set.mem_iUnion.2 ?_
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ y, e y - e x₀ < (n : ℝ) :=
      eventually_all.2 fun y => tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    obtain ⟨n, hn⟩ := h2.exists
    refine ⟨n, fun y hy => ?_⟩
    rw [Function.update_of_ne hy, Function.update_self, Pi.zero_apply]
    linarith [hn y]
  have h1 := tendsto_measure_iUnion_atTop (μ := (volume : Measure (X → ℝ)).withDensity
    fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) hmono
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal
      (ρ.P (Function.update 0 x₀ (n : ℝ)) x₀)) atTop (𝓝 (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((hF 0 x₀).comp tendsto_natCast_atTop_atTop)
  refine ⟨?_⟩
  rw [← hU, ← ENNReal.ofReal_one]
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (shock_probability hC hT hF hg ha x₀ _).symm

/-- **Sufficiency in the corrected Theorem 10.5.** If `ρ` is `|X|` times continuously differentiable
and satisfies full limit demand, symmetric partials and the weak sign conditions, it is a simple
IARU; the shocks have the density `shockDensity ρ x₀`, for any choice of `x₀`. -/
theorem simpleIARURep_of_conditions
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) (hF : FullLimitDemand ρ)
    (hs : SymmetricPartials ρ) (hg : WeakGrossSubstitutes ρ) (ha : WeakAlternatingSigns ρ)
    (x₀ : X) : SimpleIARURep ((volume : Measure (X → ℝ)).withDensity
      fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (fun e => e) ρ := by
  have : Nonempty X := ⟨x₀⟩
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by
    have := Fintype.card_pos_iff.2 ⟨x₀⟩
    exact_mod_cast this.ne')
  obtain ⟨V, hV⟩ := hs.exists_gradient hd
  have hT := hV.translationInvariance
  have hprob := shock_isProbability hC hT hF hg ha x₀
  have hsm : IsSmooth ((volume : Measure (X → ℝ)).withDensity
      fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (fun e => e) :=
    (isSmooth_iff measurable_id).2 (by
      rw [Measure.map_id]
      exact withDensity_absolutelyContinuous _ _)
  have hrep := simpleDemand_rep _ measurable_id' hsm
  have heq : ρ = simpleDemand _ measurable_id' hsm := by
    refine demand_eq_of_share_eq (x₀ := x₀) hV (claim_10_5_footnote_8 hrep).2 hF
      hrep.fullLimitDemand fun v => ?_
    rw [hrep.prob_eq, (hsm.isProper measurable_id' v).real_argmaxEvent (Finset.mem_univ x₀)]
    have h1 := shock_probability hC hT hF hg ha x₀ v
    simp only [Finset.mem_univ, true_implies]
    rw [Measure.real, h1, ENNReal.toReal_ofReal (ρ.nonneg v x₀)]
  rwa [← heq] at hrep

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Williams-Daly-Zachary theorem

Strzalecki, *Stochastic Choice Theory*, Theorem 10.5 (p. 143): which demand systems are simple
IARU. The printed theorem is false in both directions (module `WDZCounterexamples`). Two corrected
versions are proved, both for `|X|` times continuously differentiable `ρ`:

* `theorem_10_5`: `ρ` is a simple IARU iff it satisfies translation invariance, **full** limit
  demand, symmetric partials, and gross substitutes and alternating signs with **weak**
  inequalities.
* `theorem_10_5_strict`: `ρ` is a simple IARU whose shocks have a **continuous and strictly
  positive density** iff it satisfies these conditions with strict inequalities.

Zero limit demand follows if there are at least two goods; with exactly two goods it is equivalent
to full limit demand (`theorem_10_5_two_goods`).
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {ρ : DemandSystem X} {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}

/-! ### Mixed differences of the shares are probabilities -/

omit [Fintype X] in
/-- The probability that `x₀` beats the goods outside `D` at the utilities `w`, on the event `T`. -/
def beatEvent (ε : Ω → X → ℝ) (x₀ : X) (D : Finset X) (T : Set Ω) (w : X → ℝ) : Set Ω :=
  {ω | ω ∈ T ∧ ∀ z, z ∉ D → w z + ε ω z ≤ w x₀ + ε ω x₀}

omit [Fintype X] [DecidableEq X] in
/-- The event is measurable. -/
theorem measurableSet_beatEvent [Finite X] (hε : Measurable ε) (x₀ : X) (D : Finset X) {T : Set Ω}
    (hT : MeasurableSet T) (w : X → ℝ) : MeasurableSet (beatEvent ε x₀ D T w) := by
  have h1 : ∀ z, Measurable fun ω => ε ω z := measurable_pi_iff.1 hε
  have e : beatEvent ε x₀ D T w =
      T ∩ ⋂ z, {ω | z ∉ D → w z + ε ω z ≤ w x₀ + ε ω x₀} := by
    ext ω
    simp [beatEvent]
  rw [e]
  classical
  refine hT.inter (MeasurableSet.iInter fun z => ?_)
  by_cases hz : z ∈ D
  · simp [hz]
  · simp only [hz, not_false_eq_true, true_implies]
    exact measurableSet_le ((h1 z).const_add _) ((h1 x₀).const_add _)

/-- The event that raising the utility of `y` from `a` to `b` takes the choice away from a good with
utility `s` and shock `ε(x₀)`. -/
def bandEvent (ε : Ω → X → ℝ) (x₀ y : X) (s a b : ℝ) : Set Ω :=
  {ω | a + ε ω y ≤ s + ε ω x₀ ∧ s + ε ω x₀ < b + ε ω y}

omit [Fintype X] [DecidableEq X] in
/-- The event is measurable. -/
theorem measurableSet_bandEvent (hε : Measurable ε) (x₀ y : X) (s a b : ℝ) :
    MeasurableSet (bandEvent ε x₀ y s a b) := by
  have h1 : ∀ z, Measurable fun ω => ε ω z := measurable_pi_iff.1 hε
  exact (measurableSet_le ((h1 y).const_add _) ((h1 x₀).const_add _)).inter
    (measurableSet_lt ((h1 x₀).const_add _) ((h1 y).const_add _))

omit [Fintype X] in
/-- **The mixed difference of the share of `x₀`** is the probability that `x₀` is best when every
`y ∈ l` has the utility `a y`, but is beaten by each `y ∈ l` alone with the utility `b y`. -/
theorem mixedDiff_beatEvent [Finite X] [IsFiniteMeasure P] (hε : Measurable ε) {x₀ : X}
    {a b v : X → ℝ} :
    ∀ (l : List X), l.Nodup → x₀ ∉ l → ∀ (D : Finset X), (∀ y ∈ l, y ∉ D) → ∀ T : Set Ω,
      MeasurableSet T → (∀ y ∈ l, a y ≤ b y) →
        mixedDiff a b l (fun w => P.real (beatEvent ε x₀ D T w)) v =
          P.real {ω | ω ∈ T ∧ (∀ y ∈ l, ω ∈ bandEvent ε x₀ y (v x₀) (a y) (b y)) ∧
            ∀ z, z ∉ D → z ∉ l → v z + ε ω z ≤ v x₀ + ε ω x₀}
  | [], _, _, D, _, T, _, _ => by simp [mixedDiff, beatEvent]
  | y :: l, hl, hx, D, hD, T, hT, hab => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    have hx' := not_or.1 (mt List.mem_cons.2 hx)
    have hyD : y ∉ D := hD y List.mem_cons_self
    have hT' : MeasurableSet (T ∩ bandEvent ε x₀ y (v x₀) (a y) (b y)) :=
      hT.inter (measurableSet_bandEvent hε _ _ _ _ _)
    have ih := mixedDiff_beatEvent hε (v := v) l hl hx'.2 (insert y D) (fun z hz hm => by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact hy hz
        · exact hD z (List.mem_cons_of_mem _ hz) hm) _ hT'
      fun z hz => hab z (List.mem_cons_of_mem _ hz)
    rw [mixedDiff, mixedDiff_congr l (fun _ _ => rfl) (fun _ _ => rfl)
      (ψ := fun w => P.real (beatEvent ε x₀ (insert y D)
        (T ∩ bandEvent ε x₀ y (v x₀) (a y) (b y)) w)) fun w hw => ?_, ih]
    · congr 1
      ext ω
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨h1, fun z hz => ?_, fun z hz hz' => ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact h2
          · exact h3 z hz
        · have hz'' := not_or.1 (mt List.mem_cons.2 hz')
          exact h4 z (fun hm => (Finset.mem_insert.1 hm).elim hz''.1 hz) hz''.2
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2 y List.mem_cons_self⟩, fun z hz => h2 z (List.mem_cons_of_mem _ hz),
          fun z hz hz' => ?_⟩
        have hz'' := not_or.1 (mt Finset.mem_insert.2 hz)
        exact h3 z hz''.2 fun hm => (List.mem_cons.1 hm).elim hz''.1 hz'
    · have hwx : w x₀ = v x₀ := hw x₀ hx'.2
      have hab' := hab y List.mem_cons_self
      have hsub : beatEvent ε x₀ D T (Function.update w y (b y)) ⊆
          beatEvent ε x₀ D T (Function.update w y (a y)) := by
        rintro ω ⟨h1, h2⟩
        refine ⟨h1, fun z hz => ?_⟩
        have h3 := h2 z hz
        rw [Function.update_of_ne hx'.1] at h3 ⊢
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self] at h3 ⊢
          linarith
        · rwa [Function.update_of_ne hzy] at h3 ⊢
      change P.real _ - P.real _ = P.real _
      rw [← measureReal_sdiff hsub (measurableSet_beatEvent hε _ _ hT _)]
      congr 1
      ext ω
      simp only [Set.mem_sdiff, beatEvent, bandEvent, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Function.update_of_ne hx'.1, hwx, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h4 : ∀ z, z ≠ y → z ∉ D → w z + ε ω z ≤ v x₀ + ε ω x₀ := fun z hz hzD => by
          have h5 := h2 z hzD
          rwa [Function.update_of_ne hz] at h5
        have h5 := h2 y hyD
        rw [Function.update_self] at h5
        refine ⟨⟨h1, h5, ?_⟩, fun z hz => h4 z hz.1 hz.2⟩
        by_contra hlt
        refine h3 ⟨h1, fun z hz => ?_⟩
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self]
          exact not_lt.1 hlt
        · rw [Function.update_of_ne hzy]
          exact h4 z hzy hz
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨⟨h1, fun z hz => ?_⟩, fun h5 => ?_⟩
        · by_cases hzy : z = y
          · subst hzy
            rwa [Function.update_self]
          · rw [Function.update_of_ne hzy]
            exact h4 z ⟨hzy, hz⟩
        · have h6 := h5.2 y hyD
          rw [Function.update_self] at h6
          exact absurd h6 (not_le.2 h3)

/-- The mixed differences of the shares of a simple IARU. -/
theorem SimpleIARURep.mixedDiff_eq (h : SimpleIARURep P ε ρ) {x₀ : X} {l : List X}
    (hl : (x₀ :: l).Nodup) {a b : X → ℝ} (hab : ∀ y ∈ l, a y ≤ b y) (v : X → ℝ) :
    mixedDiff a b l (fun w => ρ.P w x₀) v =
      P.real {ω | (∀ y ∈ l, ω ∈ bandEvent ε x₀ y (v x₀) (a y) (b y)) ∧
        ∀ z, z ∉ l → v z + ε ω z ≤ v x₀ + ε ω x₀} := by
  have := h.isProb
  obtain ⟨hx, hl⟩ := List.nodup_cons.1 hl
  have e : (fun w => ρ.P w x₀) = fun w => P.real (beatEvent ε x₀ ∅ Set.univ w) :=
    funext fun w => by
      rw [h.prob_eq]
      congr 1
      ext ω
      simp [argmaxEvent, beatEvent]
  rw [e, mixedDiff_beatEvent h.measurable l hl hx ∅ (by simp) Set.univ MeasurableSet.univ hab]
  congr 1
  ext ω
  simp

/-! ### Necessity of the conditions -/

omit [DecidableEq X] in
/-- The number of goods in a list without repetition. -/
theorem contDiff_share_list (h : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    {x₀ : X} {l : List X} (hl : (x₀ :: l).Nodup) :
    ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) fun v => ρ.P v x₀ := by
  refine (contDiff_share h x₀).of_le ?_
  have h1 := hl.length_le_card
  rw [List.length_cons] at h1
  exact_mod_cast (Nat.le_succ _).trans h1

/-- **The weak forms of (iv) and (v) are necessary** for simple IARU. -/
theorem SimpleIARURep.weak_signs (h : SimpleIARURep P ε ρ)
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    WeakGrossSubstitutes ρ ∧ WeakAlternatingSigns ρ := by
  refine weak_signs_iff.2 fun v x₀ l hl _ => ?_
  refine mixedPartial_ge_of_mixedDiff (R := ‖v‖ + 1) l (List.nodup_cons.1 hl).2 _ 0
    (contDiff_share_list hC hl) (fun w _ a b hab => ?_) v
    fun z => lt_of_le_of_lt (norm_le_pi_norm v z) (lt_add_one _)
  rw [zero_mul, h.mixedDiff_eq hl fun y hy => (hab y hy).2.1]
  exact measureReal_nonneg

/-- The shocks have a **continuous and everywhere positive joint density**. -/
def HasContinuousPositiveDensity (P : Measure Ω) (ε : Ω → X → ℝ) : Prop :=
  ∃ f : (X → ℝ) → ℝ, Continuous f ∧ (∀ e, 0 < f e) ∧
    P.map ε = volume.withDensity fun e => ENNReal.ofReal (f e)

omit [DecidableEq X] in
/-- A continuous positive density is a positive density. -/
theorem HasContinuousPositiveDensity.hasPositiveDensity (h : HasContinuousPositiveDensity P ε) :
    HasPositiveDensity P ε := by
  obtain ⟨f, hf, hpos, he⟩ := h
  exact ⟨_, ENNReal.measurable_ofReal.comp hf.measurable,
    fun e => ENNReal.ofReal_pos.2 (hpos e), he⟩

/-- The linear map that replaces `e y` by `e x₀ - e y` for `y ∈ l`. -/
def shearMap (x₀ : X) (l : List X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun e z := if z ∈ l then e x₀ - e z else e z
  map_add' e e' := funext fun z => by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c e := funext fun z => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The map is its own inverse and therefore preserves volume. -/
theorem measurePreserving_shearMap {x₀ : X} {l : List X} (hx : x₀ ∉ l) :
    MeasurePreserving (shearMap x₀ l) volume volume := by
  have h1 : shearMap x₀ l ∘ₗ shearMap x₀ l = LinearMap.id :=
    LinearMap.ext fun e => funext fun z => by
      by_cases hz : z ∈ l <;> simp [shearMap, hz, hx]
  have h2 : LinearMap.det (shearMap x₀ l) * LinearMap.det (shearMap x₀ l) = 1 := by
    rw [← LinearMap.det_comp, h1, LinearMap.det_id]
  have h3 : LinearMap.det (shearMap x₀ l) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  refine ⟨(shearMap x₀ l).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi h3]
  have h4 : |(LinearMap.det (shearMap x₀ l))⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 h2 with h5 | h5 <;> rw [h5] <;> norm_num
  rw [h4, ENNReal.ofReal_one, one_smul]

/-- The box of the transformed shocks used for the lower bound. -/
def shearBox (x₀ : X) (l : List X) (a b : X → ℝ) (s R : ℝ) (z : X) : Set ℝ :=
  if z ∈ l then Set.Ico (a z - s) (b z - s)
    else if z = x₀ then Set.Icc 0 1 else Set.Icc (-(2 * R) - 1) (-(2 * R))

/-- The volume of the box is the product of the side lengths `b y - a y`. -/
theorem volume_shearBox {x₀ : X} {l : List X} (hl : l.Nodup) {a b : X → ℝ}
    (hab : ∀ y ∈ l, a y ≤ b y) (s R : ℝ) :
    volume (Set.univ.pi (shearBox x₀ l a b s R)) = ENNReal.ofReal (boxVolume a b l) := by
  rw [volume_pi_pi]
  have h1 : ∀ z, volume (shearBox x₀ l a b s R z) =
      if z ∈ l.toFinset then ENNReal.ofReal (b z - a z) else 1 := fun z => by
    unfold shearBox
    by_cases hz : z ∈ l
    · simp [hz]
    · by_cases hzx : z = x₀
      · subst hzx
        simp [hz]
      · simp [hz, hzx]
  rw [Finset.prod_congr rfl fun z _ => h1 z, Finset.prod_ite_mem, Finset.univ_inter,
    ← ENNReal.ofReal_prod_of_nonneg fun y hy => sub_nonneg.2 (hab y (List.mem_toFinset.1 hy)),
    boxVolume, List.prod_toFinset _ hl]

/-- **The strict forms of (iv) and (v) are necessary** if the shocks have a continuous positive
density. -/
theorem SimpleIARURep.strict_signs (h : SimpleIARURep P ε ρ) (hf : HasContinuousPositiveDensity P ε)
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    GrossSubstitutes ρ ∧ AlternatingSigns ρ := by
  have := h.isProb
  obtain ⟨f, hfc, hpos, hmap⟩ := hf
  refine signs_iff.2 fun v x₀ l hl _ => ?_
  obtain ⟨hx, hl'⟩ := List.nodup_cons.1 hl
  let R : ℝ := ‖v‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨e₀, -, he₀⟩ := (isCompact_closedBall (0 : X → ℝ) (2 * R + 1)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hfc.continuousOn
  refine lt_of_lt_of_le (hpos e₀) (mixedPartial_ge_of_mixedDiff (R := R) l hl' _ (f e₀)
    (contDiff_share_list hC hl) (fun w hw a b hab => ?_) v
    fun z => lt_of_le_of_lt (norm_le_pi_norm v z) (lt_add_one _))
  have hab' : ∀ y ∈ l, a y ≤ b y := fun y hy => (hab y hy).2.1
  rw [h.mixedDiff_eq hl hab']
  let S : Set (X → ℝ) := shearMap x₀ l ⁻¹' Set.univ.pi (shearBox x₀ l a b (w x₀) R)
  have hbox : MeasurableSet (Set.univ.pi (shearBox x₀ l a b (w x₀) R)) :=
    MeasurableSet.univ_pi fun z => by
      unfold shearBox
      split_ifs
      · exact measurableSet_Ico
      · exact measurableSet_Icc
      · exact measurableSet_Icc
  have hSm : MeasurableSet S := (measurePreserving_shearMap hx).measurable hbox
  have hSv : volume S = ENNReal.ofReal (boxVolume a b l) := by
    rw [(measurePreserving_shearMap hx).measure_preimage hbox.nullMeasurableSet,
      volume_shearBox hl' hab']
  have hSx : ∀ e ∈ S, 0 ≤ e x₀ ∧ e x₀ ≤ 1 := fun e he => by
    have h1 := he x₀ (Set.mem_univ _)
    simpa [shearMap, shearBox, hx] using h1
  have hSl : ∀ e ∈ S, ∀ y ∈ l, a y - w x₀ ≤ e x₀ - e y ∧ e x₀ - e y < b y - w x₀ :=
    fun e he y hy => by
      have h1 := he y (Set.mem_univ _)
      simpa only [shearMap, LinearMap.coe_mk, AddHom.coe_mk, shearBox, hy, ↓reduceIte,
        Set.mem_Ico] using h1
  have hSo : ∀ e ∈ S, ∀ z, z ∉ l → z ≠ x₀ → -(2 * R) - 1 ≤ e z ∧ e z ≤ -(2 * R) :=
    fun e he z hz hzx => by
      have h1 := he z (Set.mem_univ _)
      simpa only [shearMap, LinearMap.coe_mk, AddHom.coe_mk, shearBox, hz, hzx, ↓reduceIte,
        Set.mem_Icc] using h1
  have hball : S ⊆ Metric.closedBall 0 (2 * R + 1) := fun e he => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro z
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hSx e he
    by_cases hz : z ∈ l
    · have h2 := hSl e he z hz
      have h3 := hab z hz
      have h4 := abs_le.1 (hw x₀)
      constructor <;> linarith
    · by_cases hzx : z = x₀
      · rw [hzx]
        constructor <;> linarith
      · have h2 := hSo e he z hz hzx
        constructor <;> linarith
  have hsub : ε ⁻¹' S ⊆ {ω | (∀ y ∈ l, ω ∈ bandEvent ε x₀ y (w x₀) (a y) (b y)) ∧
      ∀ z, z ∉ l → w z + ε ω z ≤ w x₀ + ε ω x₀} := fun ω hω => by
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · have h2 := hSl _ hω y hy
      constructor <;> linarith
    · by_cases hzx : z = x₀
      · rw [hzx]
      · have h2 := hSo _ hω z hz hzx
        have h3 := hSx _ hω
        have h4 := abs_le.1 (hw x₀)
        have h5 := abs_le.1 (hw z)
        linarith
  have h1 : f e₀ * boxVolume a b l ≤ P.real (ε ⁻¹' S) := by
    have h2 : ENNReal.ofReal (f e₀) * volume S ≤ P (ε ⁻¹' S) := by
      rw [← Measure.map_apply h.measurable hSm, hmap, withDensity_apply _ hSm,
        ← setLIntegral_const]
      exact setLIntegral_mono (ENNReal.measurable_ofReal.comp hfc.measurable) fun e he =>
        ENNReal.ofReal_le_ofReal (he₀ (hball he))
    rw [hSv, ← ENNReal.ofReal_mul (hpos e₀).le] at h2
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  exact h1.trans (measureReal_mono hsub)

/-- **Symmetric partials are necessary** for simple IARU, if `ρ` is differentiable. -/
theorem SimpleIARURep.symmetricPartials (h : SimpleIARURep P ε ρ) (hd : Differentiable ℝ ρ.P) :
    SymmetricPartials ρ := by
  have : Nonempty X := ρ.nonempty 0
  exact (claim_10_5_footnote_8 h).2.symmetricPartials hd

/-! ### Theorem 10.5, corrected -/

omit [DecidableEq X] in
/-- An `|X|` times continuously differentiable demand system is differentiable. -/
theorem differentiable_of_card
    (h : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) : Differentiable ℝ ρ.P := by
  have : Nonempty X := ρ.nonempty 0
  exact h.differentiable (by exact_mod_cast Fintype.card_ne_zero)

/-- **Theorem 10.5, Williams-Daly-Zachary, corrected** (Strzalecki, p. 143). Let `ρ` be `|X|` times
continuously differentiable. Then `ρ` is a simple IARU iff it satisfies translation invariance,
full limit demand, symmetric partials, and gross substitutes and alternating signs of the partials
with weak inequalities. -/
theorem theorem_10_5 (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    HasSimpleIARU ρ ↔ TranslationInvariance ρ ∧ FullLimitDemand ρ ∧ SymmetricPartials ρ ∧
      WeakGrossSubstitutes ρ ∧ WeakAlternatingSigns ρ := by
  constructor
  · rintro ⟨Ω, _, P, ε, h⟩
    exact ⟨h.translationInvariance, h.fullLimitDemand,
      h.symmetricPartials (differentiable_of_card hC), h.weak_signs hC⟩
  · rintro ⟨-, hF, hs, hg, ha⟩
    obtain ⟨x₀⟩ := ρ.nonempty 0
    exact ⟨X → ℝ, inferInstance, _, _, simpleIARURep_of_conditions hC hF hs hg ha x₀⟩

/-- **Theorem 10.5, corrected, for shocks with a density** (Strzalecki, p. 143). In Chapter 1 the
book calls a distribution smooth if it has a density. For an `|X|` times continuously differentiable
`ρ` this gives the same class: the conditions of `theorem_10_5` hold iff `ρ` is a simple IARU whose
shocks have a density, which can be chosen continuous. -/
theorem theorem_10_5_density (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      SimpleIARURep P ε ρ ∧ ∃ f : (X → ℝ) → ℝ, Continuous f ∧
        P.map ε = volume.withDensity fun e => ENNReal.ofReal (f e)) ↔
    TranslationInvariance ρ ∧ FullLimitDemand ρ ∧ SymmetricPartials ρ ∧
      WeakGrossSubstitutes ρ ∧ WeakAlternatingSigns ρ := by
  constructor
  · rintro ⟨Ω, m, P, ε, h, -⟩
    exact (theorem_10_5 hC).1 ⟨Ω, m, P, ε, h⟩
  · rintro ⟨-, hF, hs, hg, ha⟩
    obtain ⟨x₀⟩ := ρ.nonempty 0
    exact ⟨X → ℝ, inferInstance, _, _, simpleIARURep_of_conditions hC hF hs hg ha x₀,
      shockDensity ρ x₀, continuous_shockDensity hC x₀, Measure.map_id⟩

/-- **Theorem 10.5 with strict inequalities, corrected** (Strzalecki, p. 143). Let `ρ` be `|X|`
times continuously differentiable. Then `ρ` is a simple IARU whose shocks have a continuous and
strictly positive density iff it satisfies translation invariance, full limit demand, symmetric
partials, gross substitutes and alternating signs of the partials. -/
theorem theorem_10_5_strict (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      SimpleIARURep P ε ρ ∧ HasContinuousPositiveDensity P ε) ↔
    TranslationInvariance ρ ∧ FullLimitDemand ρ ∧ SymmetricPartials ρ ∧
      GrossSubstitutes ρ ∧ AlternatingSigns ρ := by
  constructor
  · rintro ⟨Ω, _, P, ε, h, hf⟩
    exact ⟨h.translationInvariance, h.fullLimitDemand,
      h.symmetricPartials (differentiable_of_card hC), h.strict_signs hf hC⟩
  · rintro ⟨-, hF, hs, hg, ha⟩
    obtain ⟨x₀⟩ := ρ.nonempty 0
    refine ⟨X → ℝ, inferInstance, _, _,
      simpleIARURep_of_conditions hC hF hs hg.weak ha.weak x₀, shockDensity ρ x₀,
      continuous_shockDensity hC x₀, fun e => ?_, ?_⟩
    · exact mul_pos (ProbabilityTheory.gaussianPDFReal_pos _ _ _ one_ne_zero)
        (topPartial_pos hg ha x₀ _)
    · exact Measure.map_id

/-- **The printed conditions with full limit demand added** (Strzalecki, p. 143): conditions (i)-(v)
together with full limit demand are sufficient for simple IARU, and with at least two goods they
are necessary if the shocks have a continuous positive density. -/
theorem theorem_10_5_printed_conditions [Nontrivial X]
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      SimpleIARURep P ε ρ ∧ HasContinuousPositiveDensity P ε) ↔
    (TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧
      GrossSubstitutes ρ ∧ AlternatingSigns ρ) ∧ FullLimitDemand ρ := by
  rw [theorem_10_5_strict hC]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2.zeroLimitDemand h1 h4.weak (differentiable_of_card hC), h3, h4, h5⟩, h2⟩
  · rintro ⟨⟨h1, -, h3, h4, h5⟩, h2⟩
    exact ⟨h1, h2, h3, h4, h5⟩

/-- With two goods, zero limit demand and translation invariance give full limit demand. -/
theorem ZeroLimitDemand.fullLimitDemand (h : ZeroLimitDemand ρ) (hT : TranslationInvariance ρ)
    (h2 : Fintype.card X = 2) : FullLimitDemand ρ := by
  intro v x
  obtain ⟨y, hy, hu⟩ : ∃ y, y ≠ x ∧ ∀ z, z = x ∨ z = y := by
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans h2)
    have h3 : ∀ z : X, z = a ∨ z = b := fun z => by
      have h4 := Finset.mem_univ z
      rw [he] at h4
      simpa using h4
    rcases h3 x with rfl | rfl
    · exact ⟨b, hab.symm, h3⟩
    · exact ⟨a, hab, fun z => (h3 z).symm⟩
  have hsum : ∀ w, ρ.P w x = 1 - ρ.P w y := fun w => by
    have h3 := ρ.sum_eq_one w
    have h4 : (Finset.univ : Finset X) = {x, y} := by
      ext z
      simpa using hu z
    rw [h4, Finset.sum_pair hy.symm] at h3
    linarith
  have h3 := (h v y).comp
    (tendsto_atBot_add_const_right atTop (v x + v y) tendsto_neg_atTop_atBot)
  have h4 : Tendsto (fun t => 1 - ρ.P (Function.update v y (-t + (v x + v y))) y) atTop (𝓝 1) := by
    simpa using h3.const_sub 1
  refine h4.congr fun t => ?_
  rw [hsum]
  have h5 := hT (Function.update v x t) (v x - t)
  rw [← h5]
  refine congrArg (fun w => 1 - ρ.P w y) (funext fun z => ?_)
  rcases hu z with rfl | rfl
  · rw [Function.update_of_ne hy.symm, Function.update_self]
    ring
  · rw [Function.update_self, Function.update_of_ne hy]
    ring

/-- **With exactly two goods the printed conditions (i)-(v) are sufficient** (Strzalecki,
p. 143). -/
theorem theorem_10_5_two_goods (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (h2 : Fintype.card X = 2) (h : TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧
      SymmetricPartials ρ ∧ GrossSubstitutes ρ ∧ AlternatingSigns ρ) : HasSimpleIARU ρ :=
  (theorem_10_5 hC).2 ⟨h.1, h.2.1.fullLimitDemand h.1 h2, h.2.2.1, h.2.2.2.1.weak, h.2.2.2.2.weak⟩

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Logit, and where Theorem 10.5 fails as printed

Strzalecki, *Stochastic Choice Theory*, Theorem 10.5 (p. 143) and footnote 8 (p. 144).

* Logit satisfies all conditions; its mixed partial derivatives are
  `(-1)^k k! ρ_{x₀} ρ_{x₁} ⋯ ρ_{x_k}`.
* **The printed "if" is false for three or more goods.** Let one good `o` be available only half of
  the time and let the choice from the available goods be logit. Conditions (i)-(v) hold, but the
  share of `o` never exceeds `1/2`, while in simple IARU it goes to one.
* **The printed "only if" is false.** A smooth distribution of the shocks may have bounded support,
  and then the partial derivatives vanish at some `v`; and with one good condition (ii) fails.
* Footnote 8: conditions (i)-(v) do not imply finite means of the shocks.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Mixed partial derivatives of logit -/

omit [Fintype X] in
/-- The derivative of a logit share in the utility of another good of the menu. -/
theorem softmax_hasDerivAt {A : Finset X} (v : X → ℝ) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : HasDerivAt (fun t => softmax (Function.update v y t) A x)
      (-(softmax v A x * softmax v A y)) (v y) := by
  have h0 : 0 < ∑ z ∈ A, Real.exp (v z) := softmax_den_pos v ⟨x, hx⟩
  have h1 : HasDerivAt (fun t => ∑ z ∈ A, Real.exp (Function.update v y t z))
      (∑ z ∈ A, if z = y then Real.exp (v y) else 0) (v y) := by
    refine HasDerivAt.fun_sum fun z _ => ?_
    by_cases hz : z = y
    · subst hz
      simpa using Real.hasDerivAt_exp (v z)
    · simpa [Function.update_of_ne hz, hz] using hasDerivAt_const (v y) (Real.exp (v z))
  rw [Finset.sum_ite_eq' , ite_eq_left hy] at h1
  have h2 := (hasDerivAt_const (v y) (Real.exp (v x))).div h1 (by
    rw [Function.update_eq_self]
    exact h0.ne')
  rw [Function.update_eq_self] at h2
  have e : (fun t => softmax (Function.update v y t) A x) =
      (fun _ => Real.exp (v x)) / fun t => ∑ z ∈ A, Real.exp (Function.update v y t z) :=
    funext fun t => by simp [softmax, Function.update_of_ne hxy]
  rw [e]
  convert h2 using 1
  simp only [softmax]
  field_simp
  ring

omit [Fintype X] in
/-- Utilities of goods outside the menu do not matter. -/
theorem softmax_update_of_notMem {A : Finset X} (v : X → ℝ) {x y : X} (hx : x ∈ A) (hy : y ∉ A)
    (t : ℝ) : softmax (Function.update v y t) A x = softmax v A x := by
  have h1 : ∀ z ∈ A, Function.update v y t z = v z := fun z hz =>
    Function.update_of_ne (fun e => hy (by rwa [← e])) _ _
  simp only [softmax, h1 x hx]
  rw [Finset.sum_congr rfl fun z hz => by rw [h1 z hz]]

omit [Fintype X] in
/-- The derivative of a product of logit shares in the utility of a further good. -/
theorem prod_softmax_hasDerivAt {A : Finset X} (v : X → ℝ) {y : X} (hy : y ∈ A) : ∀ m : List X,
    y ∉ m → (∀ z ∈ m, z ∈ A) →
      HasDerivAt (fun t => (m.map (softmax (Function.update v y t) A)).prod)
        (-(m.length * (m.map (softmax v A)).prod * softmax v A y)) (v y)
  | [], _, _ => by simpa using hasDerivAt_const (v y) (1 : ℝ)
  | x :: m, h, hA => by
    have h' := not_or.1 (mt List.mem_cons.2 h)
    have h1 := softmax_hasDerivAt v (hA x List.mem_cons_self) hy (Ne.symm h'.1)
    have h2 := h1.mul (prod_softmax_hasDerivAt v hy m h'.2 fun z hz =>
      hA z (List.mem_cons_of_mem _ hz))
    simp only [Function.update_eq_self] at h2
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine h2.congr_deriv ?_
    push_cast
    ring

omit [Fintype X] in
/-- **The mixed partial derivatives of logit**: along distinct other goods `x₁, …, x_k` of the menu
the derivative of the share of `x₀` is `(-1)^k k! ρ_{x₀} ρ_{x₁} ⋯ ρ_{x_k}`. -/
theorem mixedPartial_softmax {A : Finset X} {x₀ : X} : ∀ (l : List X), (x₀ :: l).Nodup →
    (∀ z ∈ x₀ :: l, z ∈ A) → ∀ v : X → ℝ, mixedPartial (fun w => softmax w A x₀) l v =
      (-1) ^ l.length * (l.length.factorial * ((x₀ :: l).map (softmax v A)).prod)
  | [], _, _, v => by simp [mixedPartial]
  | y :: l, hl, hA, v => by
    have hl' : (x₀ :: l).Nodup ∧ y ∉ x₀ :: l := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hl ⊢
      exact ⟨⟨hl.1.2, hl.2.2⟩, ⟨Ne.symm hl.1.1, hl.2.1⟩⟩
    have hA' : ∀ z ∈ x₀ :: l, z ∈ A := fun z hz => hA z (by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have hy : y ∈ A := hA y (List.mem_cons_of_mem _ List.mem_cons_self)
    have h1 := ((prod_softmax_hasDerivAt v hy (x₀ :: l) hl'.2 hA').const_mul
      ((-1 : ℝ) ^ l.length * l.length.factorial)).deriv
    have e : (fun t => mixedPartial (fun w => softmax w A x₀) l (Function.update v y t)) =
        fun t => (-1 : ℝ) ^ l.length * l.length.factorial *
          ((x₀ :: l).map (softmax (Function.update v y t) A)).prod := funext fun t => by
      rw [mixedPartial_softmax l hl'.1 hA', mul_assoc]
    rw [mixedPartial, e, h1]
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, Nat.factorial_succ]
    push_cast
    ring

omit [Fintype X] in
/-- The mixed partial derivative along a good outside the menu is zero. -/
theorem mixedPartial_softmax_zero {A : Finset X} {x₀ : X} (hx : x₀ ∈ A) : ∀ (l : List X),
    l.Nodup → (∃ y ∈ l, y ∉ A) → ∀ v : X → ℝ, mixedPartial (fun w => softmax w A x₀) l v = 0
  | [], _, h, _ => by simp at h
  | y :: l, hl, h, v => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    by_cases hyA : y ∈ A
    · have h1 : ∃ z ∈ l, z ∉ A := by
        obtain ⟨z, hz, hzA⟩ := h
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hyA hzA
        · exact ⟨z, hz, hzA⟩
      rw [mixedPartial]
      simp only [mixedPartial_softmax_zero hx l hl h1, deriv_const]
    · have h1 : ∀ t, mixedPartial (fun w => softmax w A x₀) l (Function.update v y t) =
          mixedPartial (fun w => softmax w A x₀) l v := fun t => by
        rw [← mixedPartial_update t l hy]
        simp only [softmax_update_of_notMem _ hx hyA]
      rw [mixedPartial]
      simp only [h1, deriv_const]

omit [Fintype X] in
/-- The mixed partial derivatives of logit have the sign `(-1)^k`. -/
theorem mixedPartial_softmax_pos {A : Finset X} {x₀ : X} {l : List X} (hl : (x₀ :: l).Nodup)
    (hA : ∀ z ∈ x₀ :: l, z ∈ A) (v : X → ℝ) :
    0 < (-1 : ℝ) ^ l.length * mixedPartial (fun w => softmax w A x₀) l v := by
  rw [mixedPartial_softmax l hl hA, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  refine mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (List.prod_pos fun r hr => ?_)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
  exact softmax_pos v (hA z hz)

omit [DecidableEq X] in
/-- Logit shares are smooth functions of the utilities. -/
theorem contDiff_softmax {n : WithTop ℕ∞} (A : Finset X) {x : X} (hx : x ∈ A) :
    ContDiff ℝ n fun v : X → ℝ => softmax v A x := by
  unfold softmax
  exact (contDiff_apply ℝ ℝ x).exp.div
    (ContDiff.sum fun y _ => (contDiff_apply ℝ ℝ y).exp) fun v => (softmax_den_pos v ⟨x, hx⟩).ne'

/-- **Logit satisfies all conditions of Theorem 10.5**, in the printed and in the corrected form
(with two or more goods for zero limit demand); in particular the conditions are consistent. -/
theorem claim_10_5_logit [Nonempty X] : ContDiff ℝ ⊤ (logitDemand X).P ∧
    TranslationInvariance (logitDemand X) ∧ FullLimitDemand (logitDemand X) ∧
    SymmetricPartials (logitDemand X) ∧ GrossSubstitutes (logitDemand X) ∧
    AlternatingSigns (logitDemand X) ∧ (Nontrivial X → ZeroLimitDemand (logitDemand X)) := by
  have hC : ContDiff ℝ ⊤ (logitDemand X).P :=
    contDiff_pi.2 fun x => contDiff_softmax Finset.univ (Finset.mem_univ x)
  obtain ⟨Ω, _, P, ε, h⟩ := logitDemand_hasSimpleIARU (X := X)
  obtain ⟨h1, h2⟩ := (signs_iff (ρ := logitDemand X)).2 fun v x₀ l hl _ => by
    exact mixedPartial_softmax_pos hl (fun z _ => Finset.mem_univ z) v
  exact ⟨hC, h.translationInvariance, h.fullLimitDemand,
    claim_10_4_logit.symmetricPartials (hC.differentiable (by simp)), h1, h2,
    fun _ => h.zeroLimitDemand⟩

/-! ### The printed conditions are not sufficient -/

/-- Logit among the available goods, when the good `o` is available with probability `1/2` and all
others always are. -/
noncomputable def halfLogit (o : X) (h : 1 < Fintype.card X) : DemandSystem X where
  P v x := (softmax v Finset.univ x +
    if x ∈ Finset.univ.erase o then softmax v (Finset.univ.erase o) x else 0) / 2
  nonneg v x := by
    have h1 := softmax_nonneg v Finset.univ x
    have h2 := softmax_nonneg v (Finset.univ.erase o) x
    split_ifs <;> positivity
  sum_eq_one v := by
    have h1 : (Finset.univ.erase o).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ]
      omega
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_softmax v ⟨o, Finset.mem_univ o⟩,
      Finset.sum_ite_mem, Finset.univ_inter, sum_softmax v h1]
    norm_num

/-- The good that is available half of the time has a share of at most `1/2`. -/
theorem halfLogit_le (o : X) (h : 1 < Fintype.card X) (v : X → ℝ) :
    (halfLogit o h).P v o ≤ 1 / 2 := by
  have h1 := softmax_le_one v (Finset.mem_univ o)
  simp only [halfLogit, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  linarith

/-- The good that is available half of the time violates full limit demand. -/
theorem halfLogit_not_fullLimit (o : X) (h : 1 < Fintype.card X) :
    ¬ FullLimitDemand (halfLogit o h) := fun hF => by
  have h1 := le_of_tendsto (hF 0 o) (Eventually.of_forall fun t => halfLogit_le o h _)
  norm_num at h1

omit [Fintype X] in
/-- The share of a good in a logit menu with another good vanishes as its utility falls. -/
theorem softmax_tendsto_zero {A : Finset X} {x y : X} (hy : y ∈ A)
    (hxy : x ≠ y) (v : X → ℝ) :
    Tendsto (fun t => softmax (Function.update v x t) A x) atBot (𝓝 0) := by
  have h1 : Tendsto (fun t => Real.exp t / Real.exp (v y)) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.div_const (Real.exp (v y))
  refine squeeze_zero (fun t => softmax_nonneg _ _ _) (fun t => ?_) h1
  rw [softmax, Function.update_self]
  refine div_le_div_of_nonneg_left (Real.exp_pos t).le (Real.exp_pos _) ?_
  have h2 := Finset.single_le_sum (f := fun z => Real.exp (Function.update v x t z))
    (fun z _ => (Real.exp_pos _).le) hy
  rwa [Function.update_of_ne hxy.symm] at h2

/-- **The system `halfLogit` satisfies conditions (i)-(v) as printed**, for three or more goods, and
is infinitely often differentiable. -/
theorem halfLogit_conditions (o : X) (h : 3 ≤ Fintype.card X) :
    ContDiff ℝ ⊤ (halfLogit o (by omega)).P ∧ TranslationInvariance (halfLogit o (by omega)) ∧
      ZeroLimitDemand (halfLogit o (by omega)) ∧ SymmetricPartials (halfLogit o (by omega)) ∧
      GrossSubstitutes (halfLogit o (by omega)) ∧ AlternatingSigns (halfLogit o (by omega)) := by
  have hX : Nonempty X := ⟨o⟩
  set B : Finset X := Finset.univ.erase o with hB
  have hBn : B.Nonempty := by
    rw [← Finset.card_pos, hB, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ]
    omega
  have hBC : ∀ x, ContDiff ℝ ⊤ fun v : X → ℝ => if x ∈ B then softmax v B x else 0 := fun x => by
    by_cases hx : x ∈ B
    · simpa [hx] using contDiff_softmax B hx
    · simpa [hx] using contDiff_const
  have hUC : ∀ x, ContDiff ℝ ⊤ fun v : X → ℝ => softmax v Finset.univ x := fun x =>
    contDiff_softmax Finset.univ (Finset.mem_univ x)
  have hC : ContDiff ℝ ⊤ (halfLogit o (by omega)).P :=
    contDiff_pi.2 fun x => ((hUC x).add (hBC x)).div_const 2
  -- the potential
  have hgrad : IsGradient (fun v => (Real.log (∑ x, Real.exp (v x)) +
      Real.log (∑ x ∈ B, Real.exp (v x))) / 2) (halfLogit o (by omega)) := by
    intro v
    have h0 : 0 < ∑ x ∈ B, Real.exp (v x) := softmax_den_pos v hBn
    have h1 : HasFDerivAt (fun v : X → ℝ => ∑ x ∈ B, Real.exp (v x))
        (∑ x ∈ B, Real.exp (v x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) v :=
      HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_apply x v).exp
    have h2 := ((claim_10_4_logit v).add (h1.log h0.ne')).mul_const (2 : ℝ)⁻¹
    refine HasFDerivAt.congr_fderiv (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)) ?_
    · simp [div_eq_mul_inv]
    · ext w
      simp only [pairing, logitDemand, halfLogit, ← hB, smul_apply, add_apply, sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have h3 : ∑ x, (if x ∈ B then softmax v B x else 0) * w x =
          (∑ x ∈ B, Real.exp (v x))⁻¹ * ∑ x ∈ B, Real.exp (v x) * w x := by
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by
          rw [softmax]
          ring
      rw [← h3, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
  have hd := hC.differentiable (by simp)
  -- the signs
  obtain ⟨h4, h5⟩ := (signs_iff (ρ := halfLogit o (by omega))).2 fun v x₀ l hl _ => by
    have hlC : ∀ {f : (X → ℝ) → ℝ}, ContDiff ℝ ⊤ f →
        ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) f := fun hf => hf.of_le le_top
    have hprod : ∀ A : Finset X, (∀ z ∈ x₀ :: l, z ∈ A) →
        0 < (-1 : ℝ) ^ l.length * mixedPartial (fun w => softmax w A x₀) l v := fun A hA =>
      mixedPartial_softmax_pos hl hA v
    have hpos := hprod Finset.univ fun z _ => Finset.mem_univ z
    have hnn : 0 ≤ (-1 : ℝ) ^ l.length *
        mixedPartial (fun w => if x₀ ∈ B then softmax w B x₀ else 0) l v := by
      by_cases hx : x₀ ∈ B
      · simp only [hx, ↓reduceIte]
        by_cases hz : ∃ z ∈ l, z ∉ B
        · rw [mixedPartial_softmax_zero hx l (List.nodup_cons.1 hl).2 hz, mul_zero]
        · push Not at hz
          exact (hprod B fun z hzl => (List.mem_cons.1 hzl).elim (fun e => e ▸ hx) (hz z)).le
      · simp only [hx, ↓reduceIte]
        have h6 : ∀ (m : List X) (w : X → ℝ),
            mixedPartial (fun _ : X → ℝ => (0 : ℝ)) m w = 0 := fun m => by
          induction m with
          | nil => exact fun _ => rfl
          | cons y m ih => exact fun w => by simp [mixedPartial, ih]
        rw [h6, mul_zero]
    have e1 : (fun w => (halfLogit o (by omega)).P w x₀) = fun w =>
        1 / 2 * softmax w Finset.univ x₀ + 1 / 2 * if x₀ ∈ B then softmax w B x₀ else 0 := by
      funext w
      simp only [halfLogit, ← hB]
      ring
    rw [e1, mixedPartial_linear _ _ l (hlC (hUC x₀)) (hlC (hBC x₀))]
    linarith
  refine ⟨hC, hgrad.translationInvariance, fun v x => ?_, hgrad.symmetricPartials hd, h4, h5⟩
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ B, y ≠ x := by
    by_contra hne
    push Not at hne
    have h6 : B ⊆ {x} := fun z hz => Finset.mem_singleton.2 (hne z hz)
    have h7 := Finset.card_le_card h6
    rw [hB, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ,
      Finset.card_singleton] at h7
    omega
  have h8 := softmax_tendsto_zero (Finset.mem_univ y) hyx.symm v
  have h9 : Tendsto (fun t => if x ∈ B then softmax (Function.update v x t) B x else 0)
      atBot (𝓝 0) := by
    by_cases hx : x ∈ B
    · simpa only [hx, ↓reduceIte] using softmax_tendsto_zero hy hyx.symm v
    · simpa only [hx, ↓reduceIte] using tendsto_const_nhds
  have h10 := (h8.add h9).div_const 2
  rw [add_zero, zero_div] at h10
  exact h10

/-- **Theorem 10.5, "if", is false as printed for every set with three or more goods** (Strzalecki,
p. 143): some infinitely often differentiable `ρ` satisfies conditions (i)-(v) but is not a simple
IARU. -/
theorem theorem_10_5_printed_false_if (h : 3 ≤ Fintype.card X) : ∃ ρ : DemandSystem X,
    ContDiff ℝ ⊤ ρ.P ∧ (TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧
      GrossSubstitutes ρ ∧ AlternatingSigns ρ) ∧ ¬ HasSimpleIARU ρ := by
  obtain ⟨o⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h1, h2⟩ := halfLogit_conditions o h
  exact ⟨_, h1, h2, fun ⟨_, _, _, _, hr⟩ => halfLogit_not_fullLimit o _ hr.fullLimitDemand⟩

/-! ### Two goods, and the printed conditions are not necessary -/

/-- The demand system for two goods in which the share of good `0` is `h(v₀ - v₁)`. -/
def binaryDemand (h : ℝ → ℝ) (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1) : DemandSystem (Fin 2) where
  P v := ![h (v 0 - v 1), 1 - h (v 0 - v 1)]
  nonneg v x := by
    fin_cases x
    · exact h0 _
    · exact sub_nonneg.2 (h1 _)
  sum_eq_one v := by simp [Fin.sum_univ_two]

/-- The partial derivatives of a demand system for two goods. -/
theorem binaryDemand_partial {h h' : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hd : ∀ t, HasDerivAt h (h' t) t) (v : Fin 2 → ℝ) :
    sharePartial (binaryDemand h h0 h1) 0 1 v = -h' (v 0 - v 1) ∧
      sharePartial (binaryDemand h h0 h1) 1 0 v = -h' (v 0 - v 1) := by
  constructor
  · have h2 : HasDerivAt (fun a => h (v 0 - a)) (h' (v 0 - v 1) * -1) (v 1) :=
      (hd _).comp (v 1) ((hasDerivAt_id (v 1)).const_sub (v 0))
    rw [mul_neg_one] at h2
    rw [← h2.deriv]
    simp [sharePartial, binaryDemand]
  · have h2 : HasDerivAt (fun a => 1 - h (a - v 1)) (-(h' (v 0 - v 1) * 1)) (v 0) :=
      ((hd _).comp (v 0) ((hasDerivAt_id (v 0)).sub_const (v 1))).const_sub 1
    rw [mul_one] at h2
    rw [← h2.deriv]
    simp [sharePartial, binaryDemand]

/-- **Demand for two goods from a distribution function**: if `h` is twice continuously
differentiable with `h' ≥ 0` and limits `0` and `1`, then `(h(v₀ - v₁), 1 - h(v₀ - v₁))` satisfies
the conditions of the corrected Theorem 10.5, and zero limit demand. -/
theorem binaryDemand_conditions {h h' : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hC : ContDiff ℝ 2 h) (hd : ∀ t, HasDerivAt h (h' t) t) (hd0 : ∀ t, 0 ≤ h' t)
    (hbot : Tendsto h atBot (𝓝 0)) (htop : Tendsto h atTop (𝓝 1)) :
    ContDiff ℝ 2 (binaryDemand h h0 h1).P ∧ TranslationInvariance (binaryDemand h h0 h1) ∧
      ZeroLimitDemand (binaryDemand h h0 h1) ∧ FullLimitDemand (binaryDemand h h0 h1) ∧
      SymmetricPartials (binaryDemand h h0 h1) ∧ WeakGrossSubstitutes (binaryDemand h h0 h1) ∧
      AlternatingSigns (binaryDemand h h0 h1) := by
  have e1 : ContDiff ℝ 2 fun v : Fin 2 → ℝ => h (v 0 - v 1) :=
    hC.comp ((contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 1))
  have hlim : ∀ (v : Fin 2 → ℝ), Tendsto (fun t => t - v 1) atBot atBot ∧
      Tendsto (fun t => t - v 1) atTop atTop ∧ Tendsto (fun t => v 0 - t) atBot atTop ∧
      Tendsto (fun t => v 0 - t) atTop atBot := fun v =>
    ⟨tendsto_atBot_add_const_right _ _ tendsto_id, tendsto_atTop_add_const_right _ _ tendsto_id,
      tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop,
      tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot⟩
  refine ⟨contDiff_pi.2 fun x => ?_, fun v k => ?_, fun v x => ?_, fun v x => ?_,
    fun v x y hxy => ?_, fun v x y hxy => ?_, fun v x₀ l _ h2 h3 => ?_⟩
  · fin_cases x
    · exact e1
    · exact contDiff_const.sub e1
  · have e2 : v 0 + k - (v 1 + k) = v 0 - v 1 := by ring
    simp only [binaryDemand, e2]
  · fin_cases x
    · exact hbot.comp (hlim v).1
    · simpa [binaryDemand] using (htop.comp (hlim v).2.2.1).const_sub 1
  · fin_cases x
    · exact htop.comp (hlim v).2.1
    · simpa [binaryDemand] using (hbot.comp (hlim v).2.2.2).const_sub 1
  · obtain ⟨h2, h3⟩ := binaryDemand_partial h0 h1 hd v
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact h2.trans h3.symm
    · exact h3.trans h2.symm
    · exact absurd rfl hxy
  · obtain ⟨h2, h3⟩ := binaryDemand_partial h0 h1 hd v
    have h4 := hd0 (v 0 - v 1)
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact h2.trans_le (by linarith)
    · exact h3.trans_le (by linarith)
    · exact absurd rfl hxy
  · rw [Fintype.card_fin] at h3
    omega

/-- Such a demand system for two goods is a simple IARU. -/
theorem binaryDemand_hasSimpleIARU {h h' : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hC : ContDiff ℝ 2 h) (hd : ∀ t, HasDerivAt h (h' t) t) (hd0 : ∀ t, 0 ≤ h' t)
    (hbot : Tendsto h atBot (𝓝 0)) (htop : Tendsto h atTop (𝓝 1)) :
    HasSimpleIARU (binaryDemand h h0 h1) := by
  obtain ⟨c1, c2, -, c4, c5, c6, c7⟩ := binaryDemand_conditions h0 h1 hC hd hd0 hbot htop
  exact (theorem_10_5 (by rw [Fintype.card_fin]; exact_mod_cast c1)).2 ⟨c2, c4, c5, c6, c7.weak⟩

/-- **Theorem 10.5, "only if", is false as printed** (Strzalecki, p. 143): some simple IARU for two
goods is twice continuously differentiable, but `∂ρ₀/∂v₁ = 0` at some `v`, so that condition (iv)
fails. The difference of the shocks has a smooth density on a bounded interval. -/
theorem theorem_10_5_printed_false_only_if : ∃ ρ : DemandSystem (Fin 2), ContDiff ℝ 2 ρ.P ∧
    HasSimpleIARU ρ ∧ (∃ v, sharePartial ρ 0 1 v = 0) ∧ ¬ GrossSubstitutes ρ := by
  have hC : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ∀ t, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t := fun t =>
    (hC.differentiable (by norm_num) t).hasDerivAt
  have hd0 : ∀ t, 0 ≤ deriv Real.smoothTransition t := fun t =>
    Real.smoothTransition.monotone.deriv_nonneg
  have hbot : Tendsto Real.smoothTransition atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    exact (Real.smoothTransition.zero_of_nonpos ht).symm
  have htop : Tendsto Real.smoothTransition atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact (Real.smoothTransition.one_of_one_le ht).symm
  have h0 := Real.smoothTransition.nonneg
  have h1 := Real.smoothTransition.le_one
  have h2 : sharePartial (binaryDemand Real.smoothTransition h0 h1) 0 1 ![5, 0] = 0 := by
    rw [(binaryDemand_partial h0 h1 hd _).1]
    have h3 : Real.smoothTransition =ᶠ[𝓝 5] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 5)] with t ht
      exact Real.smoothTransition.one_of_one_le ht.le
    have h4 := h3.deriv_eq
    simp [h4]
  exact ⟨_, (binaryDemand_conditions h0 h1 hC hd hd0 hbot htop).1,
    binaryDemand_hasSimpleIARU h0 h1 hC hd hd0 hbot htop, ⟨_, h2⟩,
    fun hg => (hg ![5, 0] 0 1 (by decide)).ne h2⟩

/-- **With a single good condition (ii) of Theorem 10.5 fails** (Strzalecki, p. 143): the only good
is always chosen, so that its share does not go to zero. -/
theorem theorem_10_5_printed_false_one_good (h : Fintype.card X = 1) (ρ : DemandSystem X) :
    ¬ ZeroLimitDemand ρ := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
  intro hz
  have h1 : ∀ v, ρ.P v x = 1 := fun v => by
    rw [← ρ.sum_eq_one v, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
      fun y _ hy => absurd (hx y) hy]
  have h2 := hz 0 x
  simp only [h1] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-! ### Footnote 8: infinite moments -/

/-- **Conditions (i)-(v) do not imply finite means of the shocks** (Strzalecki, footnote 8, p. 144).
The demand system `ρ₀ = 1/2 + arctan(v₀ - v₁)/π` satisfies all of them, also full limit demand, and
is a simple IARU, but in every representation some shock has no finite mean. (The difference of
the shocks has a Cauchy distribution.) -/
theorem claim_10_5_infinite_moments : ∃ ρ : DemandSystem (Fin 2), ContDiff ℝ 2 ρ.P ∧
    (TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧ GrossSubstitutes ρ ∧
      AlternatingSigns ρ) ∧ HasSimpleIARU ρ ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin 2 → ℝ),
      SimpleIARURep P ε ρ → ¬ ∀ x, Integrable (fun ω => ε ω x) P := by
  let h : ℝ → ℝ := fun t => 1 / 2 + Real.arctan t / Real.pi
  have hpi := Real.pi_pos
  have hb : ∀ t, -(1 / 2) < Real.arctan t / Real.pi ∧ Real.arctan t / Real.pi < 1 / 2 := fun t => by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    constructor
    · rw [lt_div_iff₀ hpi]
      linarith
    · rw [div_lt_iff₀ hpi]
      linarith
  have h0 : ∀ t, 0 ≤ h t := fun t => by
    simp only [h]
    linarith [(hb t).1]
  have h1 : ∀ t, h t ≤ 1 := fun t => by
    simp only [h]
    linarith [(hb t).2]
  have hC : ContDiff ℝ 2 h := contDiff_const.add (Real.contDiff_arctan.div_const _)
  have hd : ∀ t, HasDerivAt h (1 / (1 + t ^ 2) / Real.pi) t := fun t =>
    ((Real.hasDerivAt_arctan t).div_const _).const_add _
  have hd1 : ∀ t : ℝ, 0 < 1 / (1 + t ^ 2) / Real.pi := fun t => by positivity
  have hbot : Tendsto h atBot (𝓝 0) := by
    have h2 := ((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atBot).1.div_const Real.pi).const_add
      (1 / 2)
    have e : (1 : ℝ) / 2 + -(Real.pi / 2) / Real.pi = 0 := by field_simp; ring
    rwa [e] at h2
  have htop : Tendsto h atTop (𝓝 1) := by
    have h2 := ((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1.div_const Real.pi).const_add
      (1 / 2)
    have e : (1 : ℝ) / 2 + Real.pi / 2 / Real.pi = 1 := by field_simp; ring
    rwa [e] at h2
  obtain ⟨c1, c2, c3, -, c5, -, c7⟩ :=
    binaryDemand_conditions h0 h1 hC hd (fun t => (hd1 t).le) hbot htop
  refine ⟨binaryDemand h h0 h1, c1, ⟨c2, c3, c5, fun v x y hxy => ?_, c7⟩,
    binaryDemand_hasSimpleIARU h0 h1 hC hd (fun t => (hd1 t).le) hbot htop, ?_⟩
  · obtain ⟨h2, h3⟩ := binaryDemand_partial h0 h1 hd v
    have h4 := hd1 (v 0 - v 1)
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact h2.trans_lt (by linarith)
    · exact h3.trans_lt (by linarith)
    · exact absurd rfl hxy
  · intro Ω _ P ε hr hint
    have := hr.isProb
    obtain ⟨hfin, -, hgrad⟩ := lemma_10_4 hr hint
    set V : (Fin 2 → ℝ) → ℝ := fun v =>
      socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ with hV
    let k : ℝ → ℝ := fun t =>
      t / 2 + (t * Real.arctan t - Real.log (1 + t ^ 2) / 2) / Real.pi
    have hk : ∀ t, HasDerivAt k (h t) t := fun t => by
      have h2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have h3 := (((hasDerivAt_id t).mul (Real.hasDerivAt_arctan t)).sub
        ((((hasDerivAt_pow 2 t).const_add 1).log h2.ne').div_const 2)).div_const Real.pi
      refine (((hasDerivAt_id t).div_const 2).add h3).congr_deriv ?_
      simp only [h, id]
      field_simp
      ring
    have hg : ∀ t, HasDerivAt (fun s => V (Function.update 0 0 s)) (h t) t := fun t => by
      have h2 := hgrad.hasDerivAt_update 0 0 t
      simpa [binaryDemand] using h2
    have hconst : ∀ t, V (Function.update 0 0 t) - k t = V (Function.update 0 0 0) - k 0 :=
      fun t => is_const_of_deriv_eq_zero (f := fun s => V (Function.update 0 0 s) - k s)
        (fun s => ((hg s).sub (hk s)).differentiableAt)
        (fun s => ((hg s).sub (hk s)).deriv.trans (sub_self _)) t 0
    have hlow : ∀ t, t + ∫ ω, ε ω 0 ∂P ≤ V (Function.update 0 0 t) := fun t => by
      have h2 : t + ∫ ω, ε ω 0 ∂P = ∫ ω, (t + ε ω 0) ∂P := by
        rw [integral_add (integrable_const t) (hint 0)]
        simp
      rw [h2]
      refine integral_mono ((integrable_const t).add (hint 0)) (hfin _) fun ω => ?_
      simp
    let C : ℝ := V (Function.update 0 0 0) - k 0 - ∫ ω, ε ω 0 ∂P
    have hbound : ∀ t : ℝ, 0 ≤ t → Real.log (1 + t ^ 2) ≤ 2 * Real.pi * C := fun t ht => by
      have h2 := hlow t
      have h3 := hconst t
      have h4 : t * (Real.arctan t / Real.pi) ≤ t * (1 / 2) :=
        mul_le_mul_of_nonneg_left (hb t).2.le ht
      have h5 : k t = t / 2 + t * (Real.arctan t / Real.pi) -
          Real.log (1 + t ^ 2) / (2 * Real.pi) := by
        simp only [k]
        field_simp
        ring
      have h6 : Real.log (1 + t ^ 2) / (2 * Real.pi) ≤ C := by
        simp only [C]
        linarith
      rw [div_le_iff₀ (by positivity)] at h6
      linarith
    have h2 := hbound (Real.exp (Real.pi * |C| + 1)) (Real.exp_pos _).le
    have h3 : 2 * (Real.pi * |C| + 1) ≤ Real.log (1 + Real.exp (Real.pi * |C| + 1) ^ 2) := by
      rw [Real.le_log_iff_exp_le (by positivity), two_mul, Real.exp_add]
      nlinarith [Real.exp_pos (Real.pi * |C| + 1)]
    have h4 : Real.pi * C ≤ Real.pi * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hpi.le
    linarith

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perturbed utility with varying attributes

Strzalecki, *Stochastic Choice Theory*, Section 10.8 (pp. 149-150): Definition 10.10 and the theorem
of Hofbauer and Sandholm (Theorem 10.11), which characterises the demand systems that maximise
`v · p - c(p)` over the interior of the simplex.

The printed theorem is false in the direction "if": as in Theorem 10.5, zero limit demand has to be
replaced by full limit demand (`theorem_10_11_printed_false`, `theorem_10_11`). Positive
definiteness of the Jacobian is meant on the vectors with sum zero.

The cost `c` is a function on `ℝ^X`, twice continuously differentiable on the positive orthant; only
its values on the interior of the simplex and its derivatives along the simplex matter.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

variable {X : Type*} [Fintype X] {ρ : DemandSystem X} {c : (X → ℝ) → ℝ}

/-! ### Definition 10.10 -/

/-- The vectors with positive coordinates. -/
def positiveOrthant (X : Type*) : Set (X → ℝ) := {q | ∀ x, 0 < q x}

/-- The interior of the simplex: positive probabilities with sum one. -/
def openSimplex (X : Type*) [Fintype X] : Set (X → ℝ) := {q | (∀ x, 0 < q x) ∧ ∑ x, q x = 1}

omit [Fintype X] in
/-- The orthant is open. -/
theorem isOpen_positiveOrthant [Finite X] : IsOpen (positiveOrthant X) := by
  have e : positiveOrthant X = Set.univ.pi fun _ : X => Set.Ioi (0 : ℝ) := by
    ext q
    simp [positiveOrthant]
  rw [e]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi

/-- The interior of the simplex lies in the orthant. -/
theorem openSimplex_subset : openSimplex X ⊆ positiveOrthant X := fun _ h => h.1

/-- **The cost functions of Definition 10.10** (Strzalecki, p. 149): `c` is twice continuously
differentiable, its second derivative is positive definite on the vectors with sum zero, and the
norm of its gradient along the simplex goes to infinity near the boundary of the simplex. -/
structure IsSimpleCost (c : (X → ℝ) → ℝ) : Prop where
  /-- The cost is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 c (positiveOrthant X)
  /-- The Hessian is positive definite on the vectors with sum zero. -/
  posDef : ∀ p ∈ openSimplex X, ∀ w : X → ℝ, ∑ x, w x = 0 → w ≠ 0 →
    0 < fderiv ℝ (fderiv ℝ c) p w w
  /-- The gradient along the simplex explodes near the boundary. -/
  steep : ∀ K : ℝ, ∃ δ > 0, ∀ p ∈ openSimplex X, (∃ x, p x < δ) →
    ∃ w : X → ℝ, ∑ x, w x = 0 ∧ ‖w‖ ≤ 1 ∧ K < fderiv ℝ c p w

/-- **Definition 10.10, simple perturbed utility** (Strzalecki, p. 149): `ρ(·, v)` maximises
`v · p - c(p)` over the interior of the simplex. -/
structure SimplePURep (c : (X → ℝ) → ℝ) (ρ : DemandSystem X) : Prop where
  /-- The cost function has the properties of Definition 10.10. -/
  isCost : IsSimpleCost c
  /-- The choice probabilities are in the interior of the simplex. -/
  mem : ∀ v, ρ.P v ∈ openSimplex X
  /-- The choice probabilities are optimal. -/
  isMax : ∀ v, ∀ q ∈ openSimplex X, v ⬝ᵥ q - c q ≤ v ⬝ᵥ ρ.P v - c (ρ.P v)

/-- `ρ` has a simple perturbed utility representation. -/
def HasSimplePU (ρ : DemandSystem X) : Prop := ∃ c, SimplePURep c ρ

/-! ### Properties of simple perturbed utility -/

/-- The derivative of a coordinate sum along a line. -/
theorem hasDerivAt_dotProduct_line (v p w : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v ⬝ᵥ (p + s • w)) (v ⬝ᵥ w) t := by
  have h1 : (fun s : ℝ => v ⬝ᵥ (p + s • w)) = fun s : ℝ => v ⬝ᵥ p + s * v ⬝ᵥ w := funext fun s => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [h1]
  simpa using ((hasDerivAt_id t).mul_const (v ⬝ᵥ w)).const_add (v ⬝ᵥ p)

omit [Fintype X] in
/-- The derivative of a line. -/
theorem hasDerivAt_line_id (p w : X → ℝ) (t : ℝ) [Finite X] :
    HasDerivAt (fun s : ℝ => p + s • w) w t := by
  have := Fintype.ofFinite X
  simpa using ((hasDerivAt_id t).smul_const w).const_add p

/-- Close to an interior point, moves along vectors with sum zero stay in the interior. -/
theorem eventually_mem_openSimplex {p w : X → ℝ} (hp : p ∈ openSimplex X) (hw : ∑ x, w x = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ openSimplex X := by
  have h1 : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝 p) := by
    simpa using (hasDerivAt_line_id p w 0).continuousAt.tendsto
  filter_upwards [h1 (isOpen_positiveOrthant.mem_nhds hp.1)] with t ht
  refine ⟨ht, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw, hp.2]
  ring

/-- The cost is differentiable. -/
theorem IsSimpleCost.hasFDerivAt (h : IsSimpleCost c) {p : X → ℝ} (hp : p ∈ positiveOrthant X) :
    HasFDerivAt c (fderiv ℝ c p) p :=
  ((h.contDiffOn.contDiffAt (isOpen_positiveOrthant.mem_nhds hp)).differentiableAt
    (by norm_num)).hasFDerivAt

/-- The derivative of the cost is differentiable. -/
theorem IsSimpleCost.hasFDerivAt_fderiv (h : IsSimpleCost c) {p : X → ℝ}
    (hp : p ∈ positiveOrthant X) :
    HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) p) p := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ c) p :=
    (h.contDiffOn.contDiffAt (isOpen_positiveOrthant.mem_nhds hp)).fderiv_right (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasFDerivAt

/-- **The first-order condition**: along the simplex the marginal cost equals the utility. -/
theorem SimplePURep.foc (h : SimplePURep c ρ) (v : X → ℝ) {w : X → ℝ} (hw : ∑ x, w x = 0) :
    v ⬝ᵥ w = fderiv ℝ c (ρ.P v) w := by
  have hp := h.mem v
  have h1 : HasDerivAt (fun t : ℝ => v ⬝ᵥ (ρ.P v + t • w) - c (ρ.P v + t • w))
      (v ⬝ᵥ w - fderiv ℝ c (ρ.P v) w) 0 := by
    refine (hasDerivAt_dotProduct_line v _ w 0).sub ?_
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ (hasDerivAt_line_id (ρ.P v) w 0)
    simpa using h.isCost.hasFDerivAt hp.1
  have h2 : IsLocalMax (fun t : ℝ => v ⬝ᵥ (ρ.P v + t • w) - c (ρ.P v + t • w)) 0 := by
    filter_upwards [eventually_mem_openSimplex hp hw] with t ht
    simpa using h.isMax v _ ht
  exact sub_eq_zero.1 (h2.hasDerivAt_eq_zero h1)

/-- The Jacobian of `ρ` is the inverse of the Hessian of the cost, along the simplex. -/
theorem SimplePURep.second_order (h : SimplePURep c ρ) (hd : Differentiable ℝ ρ.P)
    (v u : X → ℝ) {w : X → ℝ} (hw : ∑ x, w x = 0) :
    u ⬝ᵥ w = fderiv ℝ (fderiv ℝ c) (ρ.P v) (fderiv ℝ ρ.P v u) w := by
  have h1 := hasDerivAt_line_id v u 0
  have h2 : HasDerivAt (fun t : ℝ => ρ.P (v + t • u)) (fderiv ℝ ρ.P v u) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h1
    simpa using (hd v).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ c (ρ.P (v + t • u)))
      (fderiv ℝ (fderiv ℝ c) (ρ.P v) (fderiv ℝ ρ.P v u)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h2
    simpa using h.isCost.hasFDerivAt_fderiv (h.mem v).1
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have h5 : (fun t : ℝ => fderiv ℝ c (ρ.P (v + t • u)) w) = fun t : ℝ => w ⬝ᵥ (v + t • u) :=
    funext fun t => by rw [← h.foc _ hw, dotProduct_comm]
  rw [h5] at h4
  have h6 := (hasDerivAt_dotProduct_line w v u 0).unique h4
  rw [dotProduct_comm, h6]
  simp

/-- **Simple perturbed utility has a positive definite Jacobian** (Strzalecki, p. 145). -/
theorem SimplePURep.posDefJacobian (h : SimplePURep c ρ) (hd : Differentiable ℝ ρ.P) :
    PosDefJacobian ρ := by
  intro v w hw hne
  rw [jacobianForm, h.second_order hd v w (sum_fderiv hd v w)]
  refine h.isCost.posDef _ (h.mem v) _ (sum_fderiv hd v w) fun h0 => hne ?_
  have h1 := h.second_order hd v w hw
  rw [h0, map_zero] at h1
  exact dotProduct_self_eq_zero.1 (by simpa using h1)

/-- **Simple perturbed utility has symmetric partials** (Strzalecki, p. 145). -/
theorem SimplePURep.symmetricPartials [DecidableEq X] (h : SimplePURep c ρ)
    (hd : Differentiable ℝ ρ.P) : SymmetricPartials ρ := by
  intro v x y _
  have h1 : ∀ a b : X, sharePartial ρ a b v = fderiv ℝ (fderiv ℝ c) (ρ.P v)
      (fderiv ℝ ρ.P v (Pi.single a 1)) (fderiv ℝ ρ.P v (Pi.single b 1)) := fun a b => by
    rw [← h.second_order hd v _ (sum_fderiv hd v _), single_dotProduct, one_mul,
      sharePartial_eq hd]
  have h2 : IsSymmSndFDerivAt ℝ c (ρ.P v) :=
    (h.isCost.contDiffOn.contDiffAt
      (isOpen_positiveOrthant.mem_nhds (h.mem v).1)).isSymmSndFDerivAt (by simp)
  rw [h1, h1, h2.eq]

/-- The comparison of the optimum at a changed utility of `x` with a fixed `q`. -/
theorem SimplePURep.compare [DecidableEq X] (h : SimplePURep c ρ) (v : X → ℝ) (x : X)
    {q : X → ℝ} (hq : q ∈ openSimplex X) (s : ℝ) :
    s * (q x - ρ.P (Function.update v x (v x + s)) x) ≤
      (v ⬝ᵥ ρ.P v - c (ρ.P v)) - (v ⬝ᵥ q - c q) := by
  set p := ρ.P (Function.update v x (v x + s)) with hp
  have h1 := h.isMax (Function.update v x (v x + s)) q hq
  have h2 := h.isMax v p (h.mem _)
  have h3 : ∀ r : X → ℝ, Function.update v x (v x + s) ⬝ᵥ r = v ⬝ᵥ r + s * r x := fun r => by
    have e : Function.update v x (v x + s) = v + Pi.single x s := by
      funext y
      by_cases hy : y = x
      · subst hy
        simp
      · simp [hy]
    rw [e, add_dotProduct, single_dotProduct]
  rw [← hp, h3, h3] at h1
  linarith

/-- The interior of the simplex contains points with the coordinate `x` close to any number between
zero and one. -/
theorem exists_openSimplex {x y : X} (hxy : y ≠ x) {η : ℝ} (h0 : 0 < η)
    (h1 : η < 1) : ∃ q ∈ openSimplex X, q x = η := by
  classical
  let n : ℝ := ((Finset.univ.erase x).card : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 (Finset.card_pos.2 ⟨y, by simp [hxy]⟩)
  refine ⟨fun z => if z = x then η else (1 - η) / n, ⟨fun z => ?_, ?_⟩, by simp⟩
  · beta_reduce
    split_ifs
    · exact h0
    · exact div_pos (by linarith) hn
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      Finset.sum_congr rfl fun z hz => ite_eq_right (Finset.ne_of_mem_erase hz)]
    simp only [↓reduceIte, Finset.sum_const, nsmul_eq_mul]
    change η + n * ((1 - η) / n) = 1
    field_simp
    ring

/-- **Simple perturbed utility satisfies full limit demand.** -/
theorem SimplePURep.fullLimitDemand [DecidableEq X] (h : SimplePURep c ρ) : FullLimitDemand ρ := by
  intro v x
  by_cases hX : ∃ y, y ≠ x
  · obtain ⟨y, hy⟩ := hX
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun t =>
      (ρ.le_one _ _).trans_lt ha⟩
    obtain ⟨η, h1, h2⟩ := exists_between (max_lt ha zero_lt_one)
    obtain ⟨q, hq, hqx⟩ := exists_openSimplex hy ((le_max_right _ _).trans_lt h1) h2
    have ha' : a < η := (le_max_left _ _).trans_lt h1
    let C : ℝ := (v ⬝ᵥ ρ.P v - c (ρ.P v)) - (v ⬝ᵥ q - c q)
    filter_upwards [eventually_gt_atTop (v x + max 0 (C / (η - a)))] with t ht
    have h3 := h.compare v x hq (t - v x)
    rw [add_sub_cancel, hqx] at h3
    have h4 : 0 < t - v x := by linarith [le_max_left 0 (C / (η - a))]
    have h5 : C < (t - v x) * (η - a) := by
      rw [← div_lt_iff₀ (by linarith)]
      linarith [le_max_right 0 (C / (η - a))]
    by_contra hle
    have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_left (not_lt.1 hle) η) h4.le
    linarith
  · push Not at hX
    refine tendsto_const_nhds.congr fun t => ?_
    rw [← ρ.sum_eq_one (Function.update v x t), Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
      fun y _ hy => absurd (hX y) hy]

/-- **Simple perturbed utility satisfies zero limit demand** (Strzalecki, p. 145), if there are at
least two goods. -/
theorem SimplePURep.zeroLimitDemand [DecidableEq X] [Nontrivial X] (h : SimplePURep c ρ) :
    ZeroLimitDemand ρ := by
  intro v x
  obtain ⟨y, hy⟩ := exists_ne x
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (ρ.nonneg _ _),
    fun a ha => ?_⟩
  obtain ⟨η, h1, h2⟩ := exists_between (lt_min ha zero_lt_one)
  obtain ⟨q, hq, hqx⟩ := exists_openSimplex hy h1 (h2.trans_le (min_le_right _ _))
  have ha' : η < a := h2.trans_le (min_le_left _ _)
  let C : ℝ := (v ⬝ᵥ ρ.P v - c (ρ.P v)) - (v ⬝ᵥ q - c q)
  filter_upwards [eventually_lt_atBot (v x - max 0 (C / (a - η)))] with t ht
  have h3 := h.compare v x hq (t - v x)
  rw [add_sub_cancel, hqx] at h3
  have h4 : 0 < v x - t := by linarith [le_max_left 0 (C / (a - η))]
  have h5 : C < (v x - t) * (a - η) := by
    rw [← div_lt_iff₀ (by linarith)]
    linarith [le_max_right 0 (C / (a - η))]
  by_contra hle
  have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_right (not_lt.1 hle) η) h4.le
  linarith

set_option maxSynthPendingDepth 3 in
/-- **The solution of the problem in Definition 10.10 is unique**: the cost function determines the
demand system. -/
theorem SimplePURep.unique (h : SimplePURep c ρ) {v q : X → ℝ} (hq : q ∈ openSimplex X)
    (hm : v ⬝ᵥ ρ.P v - c (ρ.P v) ≤ v ⬝ᵥ q - c q) : q = ρ.P v := by
  by_contra hne
  set p := ρ.P v with hp
  have hpm : p ∈ openSimplex X := h.mem v
  let w : X → ℝ := q - p
  have hw : ∑ x, w x = 0 := by
    simp only [w, Pi.sub_apply, Finset.sum_sub_distrib, hq.2, hpm.2, sub_self]
  have hw0 : w ≠ 0 := sub_ne_zero.2 hne
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • w ∈ openSimplex X := fun t ht => by
    refine ⟨fun x => ?_, ?_⟩
    · have e : (p + t • w) x = (1 - t) * p x + t * q x := by
        simp only [w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [e]
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]
        simpa using hpm.1 x
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (hpm.1 x).le)
          (mul_pos h0 (hq.1 x))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw, hpm.2]
      ring
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => c (p + s • w) - v ⬝ᵥ (p + s • w))
      (fderiv ℝ c (p + t • w) w - v ⬝ᵥ w) t := fun t ht =>
    ((h.isCost.hasFDerivAt (hmem t ht).1).comp_hasDerivAt t (hasDerivAt_line_id p w t)).sub
      (hasDerivAt_dotProduct_line v p w t)
  have hg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => fderiv ℝ c (p + s • w) w)
      (fderiv ℝ (fderiv ℝ c) (p + t • w) w w) t := fun t ht => by
    have h1 := ((h.isCost.hasFDerivAt_fderiv (hmem t ht).1).comp_hasDerivAt t
      (hasDerivAt_line_id p w t)).clm_apply (hasDerivAt_const t w)
    simpa using h1
  have hmono : StrictMonoOn (fun s : ℝ => fderiv ℝ c (p + s • w) w) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (hg2 t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hg2 t ht').deriv]
    exact h.isCost.posDef _ (hmem t ht') w hw hw0
  have hfoc : fderiv ℝ c (p + (0 : ℝ) • w) w = v ⬝ᵥ w := by
    rw [zero_smul, add_zero]
    exact (h.foc v hw).symm
  have hinc : StrictMonoOn (fun s : ℝ => c (p + s • w) - v ⬝ᵥ (p + s • w)) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [interior_Icc] at ht
    rw [(hg t ht').deriv, ← hfoc]
    exact sub_pos.2 (hmono ⟨le_rfl, zero_le_one⟩ ht' ht.1)
  have h2 := hinc (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_lt_one
  have h3 : p + (1 : ℝ) • w = q := by
    rw [one_smul]
    exact add_sub_cancel p q
  simp only [zero_smul, add_zero, h3] at h2
  linarith

/-! ### Construction of the cost function -/

/-- The quadratic form of the Jacobian is positive at every vector that is not constant. -/
theorem PosDefJacobian.pos (h : PosDefJacobian ρ) (hT : TranslationInvariance ρ)
    (hd : Differentiable ℝ ρ.P) (v : X → ℝ) {w : X → ℝ} (hw : ¬ ∃ k : ℝ, w = fun _ => k) :
    0 < jacobianForm ρ v w := by
  have hX : Nonempty X := ρ.nonempty 0
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let k : ℝ := (∑ x, w x) / Fintype.card X
  let u : X → ℝ := w - fun _ => k
  have h1 : ∑ x, u x = 0 := by
    simp only [u, k, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  have h2 := h v u h1 fun h0 => hw ⟨k, sub_eq_zero.1 h0⟩
  have h3 : fderiv ℝ ρ.P v u = fderiv ℝ ρ.P v w := by
    rw [map_sub, hT.fderiv_const hd, sub_zero]
  have h4 : (fun _ : X => k) ⬝ᵥ fderiv ℝ ρ.P v w = 0 := by
    rw [dotProduct, ← Finset.mul_sum, sum_fderiv hd, mul_zero]
  rwa [jacobianForm, h3, sub_dotProduct, h4, sub_zero] at h2

/-- Shares are positive if the Jacobian is positive definite. -/
theorem PosDefJacobian.share_pos (h : PosDefJacobian ρ) (hT : TranslationInvariance ρ)
    (hd : Differentiable ℝ ρ.P) (v : X → ℝ) (x : X) : 0 < ρ.P v x := by
  classical
  by_cases hX : ∃ y, y ≠ x
  · obtain ⟨y, hy⟩ := hX
    let w : X → ℝ := Pi.single x 1
    have hw : ¬ ∃ k : ℝ, w = fun _ => k := fun ⟨k, hk⟩ => by
      have h1 := congrFun hk x
      have h2 := congrFun hk y
      simp only [w, Pi.single_eq_same, Pi.single_eq_of_ne hy] at h1 h2
      exact zero_ne_one (h2.trans h1.symm)
    have h1 := fun t => hasDerivAt_share_line hd v w t
    have h2 : StrictMono fun s : ℝ => ρ.P (v + s • w) ⬝ᵥ w :=
      strictMono_of_deriv_pos fun t => by
        rw [(h1 t).deriv]
        exact h.pos hT hd _ hw
    have h3 := h2 (show (-1 : ℝ) < 0 by norm_num)
    simp only [w, dotProduct_single, mul_one, zero_smul, add_zero] at h3
    exact (ρ.nonneg _ _).trans_lt h3
  · push Not at hX
    have h1 := ρ.sum_eq_one v
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => absurd (hX y) hy] at h1
    rw [h1]
    exact zero_lt_one

/-- Equal shares imply equal utilities up to a constant, if the Jacobian is positive definite. -/
theorem PosDefJacobian.eq_add_const (h : PosDefJacobian ρ) (hT : TranslationInvariance ρ)
    (hd : Differentiable ℝ ρ.P) {v v' : X → ℝ} (he : ρ.P v = ρ.P v') :
    ∃ k : ℝ, v' = fun x => v x + k := by
  by_cases hw : ∃ k : ℝ, v' - v = fun _ => k
  · obtain ⟨k, hk⟩ := hw
    exact ⟨k, funext fun x => by linarith [congrFun hk x, Pi.sub_apply v' v x]⟩
  · have h2 : StrictMono fun s : ℝ => ρ.P (v + s • (v' - v)) ⬝ᵥ (v' - v) :=
      strictMono_of_deriv_pos fun t => by
        rw [(hasDerivAt_share_line hd v (v' - v) t).deriv]
        exact h.pos hT hd _ hw
    have h3 := h2 zero_lt_one
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel, he, lt_irrefl] at h3

/-- The shares scaled by `exp (∑ v)`: a map from `ℝ^X` onto the positive orthant. -/
noncomputable def scaledShare (ρ : DemandSystem X) (v : X → ℝ) : X → ℝ :=
  Real.exp (∑ x, v x) • ρ.P v

/-- The sum of the scaled shares. -/
theorem sum_scaledShare (v : X → ℝ) : ∑ x, scaledShare ρ v x = Real.exp (∑ x, v x) := by
  simp only [scaledShare, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ρ.sum_eq_one, mul_one]

/-- The derivative of the scaled shares. -/
theorem hasFDerivAt_scaledShare (hd : Differentiable ℝ ρ.P) (v : X → ℝ) :
    HasFDerivAt (scaledShare ρ) (Real.exp (∑ x, v x) • fderiv ℝ ρ.P v +
      (Real.exp (∑ x, v x) • pairing (fun _ : X => (1 : ℝ))).smulRight (ρ.P v)) v := by
  have h1 : HasFDerivAt (fun v : X → ℝ => ∑ x, v x) (pairing fun _ : X => (1 : ℝ)) v := by
    have h2 := (pairing fun _ : X => (1 : ℝ)).hasFDerivAt (x := v)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [pairing_apply, dotProduct]
  exact h1.exp.smul (hd v).hasFDerivAt

/-- The derivative of the scaled shares is injective. -/
theorem scaledShare_injective_fderiv (h : PosDefJacobian ρ) (hd : Differentiable ℝ ρ.P)
    {v u : X → ℝ} (hu : fderiv ℝ (scaledShare ρ) v u = 0) : u = 0 := by
  rw [(hasFDerivAt_scaledShare hd v).fderiv] at hu
  have h1 : ∀ x, Real.exp (∑ x, v x) * fderiv ℝ ρ.P v u x +
      Real.exp (∑ x, v x) * (∑ x, u x) * ρ.P v x = 0 := fun x => by
    have h2 := congrFun hu x
    simpa [pairing_apply, dotProduct] using h2
  have h2 : ∑ x, u x = 0 := by
    have h3 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => h1 x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_fderiv hd, ρ.sum_eq_one,
      Finset.sum_const_zero, mul_zero, zero_add, mul_one] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne'
  have h3 : fderiv ℝ ρ.P v u = 0 := funext fun x => by
    have h4 := h1 x
    rw [h2, mul_zero, zero_mul, add_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left (Real.exp_pos _).ne'
  by_contra hne
  have h4 := h v u h2 hne
  rw [jacobianForm, h3, dotProduct_zero] at h4
  exact lt_irrefl _ h4

/-- **The utilities as a function of the shares.** Under the conditions of the corrected Theorem
10.11 the scaled shares have an inverse `Ψ` on the positive orthant, which is continuously
differentiable. -/
theorem exists_inverse_share [DecidableEq X] (hC : ContDiff ℝ 1 ρ.P) (hF : FullLimitDemand ρ)
    (hT : TranslationInvariance ρ) (hP : PosDefJacobian ρ) {V : (X → ℝ) → ℝ}
    (hV : IsGradient V ρ) (hconv : ConvexOn ℝ Set.univ V) :
    ∃ Ψ : (X → ℝ) → X → ℝ, (∀ q ∈ positiveOrthant X, scaledShare ρ (Ψ q) = q) ∧
      (∀ v, Ψ (scaledShare ρ v) = v) ∧ ContDiffOn ℝ 1 Ψ (positiveOrthant X) := by
  have hX : Nonempty X := ρ.nonempty 0
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by norm_num)
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hinj : Function.Injective (scaledShare ρ) := fun v v' he => by
    have h1 : Real.exp (∑ x, v x) = Real.exp (∑ x, v' x) := by
      rw [← sum_scaledShare (ρ := ρ), ← sum_scaledShare (ρ := ρ), he]
    have h2 : ρ.P v = ρ.P v' := by
      have h3 := he
      rw [scaledShare, scaledShare, h1] at h3
      exact smul_right_injective _ (Real.exp_pos _).ne' h3
    obtain ⟨k, rfl⟩ := hP.eq_add_const hT hd h2
    have h3 := Real.exp_injective h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    have h4 : k = 0 := (mul_eq_zero.1 (by linarith : (Fintype.card X : ℝ) * k = 0)).resolve_left hn
    simp [h4]
  have hsurj : ∀ q ∈ positiveOrthant X, ∃ v, scaledShare ρ v = q := fun q hq => by
    have hs : 0 < ∑ x, q x := Finset.sum_pos (fun x _ => hq x) Finset.univ_nonempty
    obtain ⟨v, hv⟩ := hV.exists_eq hconv hF (p := (∑ x, q x)⁻¹ • q)
      (fun x => mul_pos (inv_pos.2 hs) (hq x)) (by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hs.ne')
    let k : ℝ := (Real.log (∑ x, q x) - ∑ x, v x) / Fintype.card X
    have h1 : ∑ x, (v x + k) = Real.log (∑ x, q x) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [k]
      field_simp
      ring
    refine ⟨fun x => v x + k, ?_⟩
    rw [scaledShare, h1, Real.exp_log hs, hT, hv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  choose! Ψ hΨ using hsurj
  have hpos : ∀ v, scaledShare ρ v ∈ positiveOrthant X := fun v x =>
    mul_pos (Real.exp_pos _) (hP.share_pos hT hd v x)
  have hleft : ∀ v, Ψ (scaledShare ρ v) = v := fun v => hinj (hΨ _ (hpos v))
  refine ⟨Ψ, hΨ, hleft, fun q hq => ContDiffAt.contDiffWithinAt ?_⟩
  have hSC : ContDiff ℝ 1 (scaledShare ρ) :=
    ((ContDiff.sum fun x _ => contDiff_apply ℝ ℝ x).exp).smul hC
  have hat : ContDiffAt ℝ 1 (scaledShare ρ) (Ψ q) := hSC.contDiffAt
  let L : (X → ℝ) ≃L[ℝ] (X → ℝ) := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ (scaledShare ρ) (Ψ q)).toLinearMap ((injective_iff_map_eq_zero _).2 fun u hu =>
      scaledShare_injective_fderiv hP hd hu)).toContinuousLinearEquiv
  have hL : HasFDerivAt (scaledShare ρ) (L : (X → ℝ) →L[ℝ] (X → ℝ)) (Ψ q) := by
    have h1 : (L : (X → ℝ) →L[ℝ] (X → ℝ)) = fderiv ℝ (scaledShare ρ) (Ψ q) := by
      ext u x
      rfl
    rw [h1]
    exact (hat.differentiableAt (by norm_num)).hasFDerivAt
  have h1 := hat.to_localInverse hL (by norm_num)
  have h2 := (hat.hasStrictFDerivAt' hL (by norm_num)).eventually_right_inverse
  rw [hΨ q hq] at h1 h2
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h2, isOpen_positiveOrthant.mem_nhds hq] with r hr hr'
  exact hinj ((hΨ r hr').trans hr.symm)

/-- The cost function built from the utilities `Ψ(q)` that produce the shares `q`: on the simplex it
is `Ψ(q) · q - V(Ψ(q))`, the convex conjugate of `V`. -/
noncomputable def conjugateCost (V : (X → ℝ) → ℝ) (Ψ : (X → ℝ) → X → ℝ) (q : X → ℝ) : ℝ :=
  (∑ x, q x)⁻¹ * (Ψ q ⬝ᵥ q) - V (Ψ q)

/-- The derivative of the constructed cost function. -/
theorem hasFDerivAt_conjugateCost {V : (X → ℝ) → ℝ} (hV : IsGradient V ρ) {Ψ : (X → ℝ) → X → ℝ}
    {q : X → ℝ} (hq : q ∈ positiveOrthant X) (h1 : scaledShare ρ (Ψ q) = q)
    (h2 : DifferentiableAt ℝ Ψ q) :
    HasFDerivAt (conjugateCost V Ψ) ((∑ x, q x)⁻¹ • pairing (Ψ q) -
      (((∑ x, q x) ^ 2)⁻¹ * (Ψ q ⬝ᵥ q)) • pairing (fun _ : X => (1 : ℝ))) q := by
  have hX : Nonempty X := ρ.nonempty 0
  have hs : 0 < ∑ x, q x := Finset.sum_pos (fun x _ => hq x) Finset.univ_nonempty
  have hsum : HasFDerivAt (fun v : X → ℝ => ∑ x, v x) (pairing fun _ : X => (1 : ℝ)) q := by
    refine (pairing fun _ : X => (1 : ℝ)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    simp [pairing_apply, dotProduct]
  have hdot : HasFDerivAt (fun r : X → ℝ => Ψ r ⬝ᵥ r)
      (pairing (Ψ q) + (pairing q).comp (fderiv ℝ Ψ q)) q := by
    have h3 : HasFDerivAt (fun r : X → ℝ => ∑ x, Ψ r x * r x) (∑ x,
        (Ψ q x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x +
          q x • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).comp
            (fderiv ℝ Ψ q))) q :=
      HasFDerivAt.fun_sum fun x _ =>
        (hasFDerivAt_pi'.1 h2.hasFDerivAt x).mul (hasFDerivAt_apply x q)
    refine h3.congr_fderiv ?_
    ext u
    simp [pairing_apply, dotProduct, Finset.sum_add_distrib]
  have hinv := (hasDerivAt_inv hs.ne').comp_hasFDerivAt q hsum
  have h3 := (hinv.mul hdot).sub ((hV (Ψ q)).comp q h2.hasFDerivAt)
  have h4 : ρ.P (Ψ q) = (∑ x, q x)⁻¹ • q := by
    have h5 := sum_scaledShare (ρ := ρ) (Ψ q)
    rw [h1] at h5
    have h6 : q = Real.exp (∑ x, Ψ q x) • ρ.P (Ψ q) := h1.symm
    rw [h5]
    generalize Ψ q = v at h6 ⊢
    rw [h6, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  refine h3.congr_fderiv ?_
  ext u
  simp only [h4, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, pairing_apply,
    smul_dotProduct, smul_eq_mul, Function.comp_apply]
  ring

set_option maxSynthPendingDepth 3 in
/-- **Sufficiency in the corrected Theorem 10.11**: the constructed cost function represents `ρ`. -/
theorem hasSimplePU_of_conditions [DecidableEq X] (hC : ContDiff ℝ 1 ρ.P)
    (hF : FullLimitDemand ρ) (hs : SymmetricPartials ρ) (hP : PosDefJacobian ρ) :
    HasSimplePU ρ := by
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by norm_num)
  have hT := hs.translationInvariance hd
  obtain ⟨V, hV⟩ := hs.exists_gradient hd
  have hconv : ConvexOn ℝ Set.univ V := (hV.convexOn_iff hd).2 (hP.posSemidef hT hd)
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_inverse_share hC hF hT hP hV hconv
  have hdΨ : ∀ q ∈ positiveOrthant X, DifferentiableAt ℝ Ψ q := fun q hq =>
    (h3.contDiffAt (isOpen_positiveOrthant.mem_nhds hq)).differentiableAt (by norm_num)
  have hX : Nonempty X := ρ.nonempty 0
  have hspos : ∀ q ∈ positiveOrthant X, 0 < ∑ x, q x := fun q hq =>
    Finset.sum_pos (fun x _ => hq x) Finset.univ_nonempty
  have hD := fun q (hq : q ∈ positiveOrthant X) =>
    hasFDerivAt_conjugateCost hV hq (h1 q hq) (hdΨ q hq)
  -- values on the simplex
  have hsum0 : ∀ p ∈ openSimplex X, ∑ x, Ψ p x = 0 ∧ ρ.P (Ψ p) = p := fun p hp => by
    have h4 := sum_scaledShare (ρ := ρ) (Ψ p)
    rw [h1 p hp.1, hp.2] at h4
    have h5 : ∑ x, Ψ p x = 0 := Real.exp_injective (by rw [← h4, Real.exp_zero])
    refine ⟨h5, ?_⟩
    have h6 := h1 p hp.1
    rwa [scaledShare, h5, Real.exp_zero, one_smul] at h6
  have hval : ∀ p ∈ openSimplex X, conjugateCost V Ψ p = Ψ p ⬝ᵥ p - V (Ψ p) := fun p hp => by
    rw [conjugateCost, hp.2, inv_one, one_mul]
  have hDs : ∀ p ∈ openSimplex X, ∀ w : X → ℝ, ∑ x, w x = 0 →
      fderiv ℝ (conjugateCost V Ψ) p w = Ψ p ⬝ᵥ w := fun p hp w hw => by
    rw [(hD p hp.1).fderiv]
    have h4 : (fun _ : X => (1 : ℝ)) ⬝ᵥ w = 0 := by simpa [dotProduct] using hw
    simp only [sub_apply, smul_apply, pairing_apply, h4, hp.2]
    simp
  have hC2 : ContDiffOn ℝ 2 (conjugateCost V Ψ) (positiveOrthant X) := by
    rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_positiveOrthant]
    refine ⟨fun q hq => (hD q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h4 : ContDiffOn ℝ 1 (fun q : X → ℝ => ∑ x, q x) (positiveOrthant X) :=
      (ContDiff.sum fun x _ => contDiff_apply ℝ ℝ x).contDiffOn
    have h5 : ∀ x, ContDiffOn ℝ 1 (fun q => Ψ q x) (positiveOrthant X) := contDiffOn_pi.1 h3
    have h6 : ContDiffOn ℝ 1 (fun q => pairing (Ψ q)) (positiveOrthant X) := by
      unfold pairing
      exact ContDiffOn.sum fun x _ => (h5 x).smul contDiffOn_const
    have h7 : ContDiffOn ℝ 1 (fun q => Ψ q ⬝ᵥ q) (positiveOrthant X) := by
      unfold dotProduct
      exact ContDiffOn.sum fun x _ => (h5 x).mul (contDiff_apply ℝ ℝ x).contDiffOn
    refine (((h4.inv fun q hq => (hspos q hq).ne').smul h6).sub
      ((((h4.pow 2).inv fun q hq => (pow_pos (hspos q hq) 2).ne').mul h7).smul
        (contDiffOn_const (c := pairing fun _ : X => (1 : ℝ))))).congr fun q hq => ?_
    exact (hD q hq).fderiv
  refine ⟨conjugateCost V Ψ, ⟨hC2, fun p hp w hw hne => ?_, fun K => ?_⟩, fun v => ?_,
    fun v q hq => ?_⟩
  · -- the Hessian
    have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ (conjugateCost V Ψ) (p + t • w) w)
        (fderiv ℝ (fderiv ℝ (conjugateCost V Ψ)) p w w) 0 := by
      have h5 : ContDiffAt ℝ 1 (fderiv ℝ (conjugateCost V Ψ)) p :=
        (hC2.contDiffAt (isOpen_positiveOrthant.mem_nhds hp.1)).fderiv_right (by norm_num)
      have h6 : HasFDerivAt (fderiv ℝ (conjugateCost V Ψ))
          (fderiv ℝ (fderiv ℝ (conjugateCost V Ψ)) p) (p + (0 : ℝ) • w) := by
        simpa using (h5.differentiableAt (by norm_num)).hasFDerivAt
      have h7 := (h6.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_id p w 0)).clm_apply
        (hasDerivAt_const (0 : ℝ) w)
      simpa using h7
    set u := fderiv ℝ Ψ p w with hu
    have h5 : HasDerivAt (fun t : ℝ => Ψ (p + t • w)) u 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ (hasDerivAt_line_id p w 0)
      simpa using (hdΨ p hp.1).hasFDerivAt
    have h6 : HasDerivAt (fun t : ℝ => Ψ (p + t • w) ⬝ᵥ w) (u ⬝ᵥ w) 0 := by
      unfold dotProduct
      exact HasDerivAt.fun_sum fun x _ => (hasDerivAt_pi.1 h5 x).mul_const (w x)
    have h7 : (fun t : ℝ => Ψ (p + t • w) ⬝ᵥ w) =ᶠ[𝓝 0]
        fun t => fderiv ℝ (conjugateCost V Ψ) (p + t • w) w := by
      filter_upwards [eventually_mem_openSimplex hp hw] with t ht
      exact (hDs _ ht w hw).symm
    rw [(h4.congr_of_eventuallyEq h7).unique h6]
    -- `w` is the image of `u` under the Jacobian
    have h8 : HasDerivAt (fun t : ℝ => scaledShare ρ (Ψ (p + t • w)))
        (fderiv ℝ (scaledShare ρ) (Ψ p) u) 0 := by
      have h9 : HasFDerivAt (scaledShare ρ) (fderiv ℝ (scaledShare ρ) (Ψ p))
          (Ψ (p + (0 : ℝ) • w)) := by
        simpa using (hasFDerivAt_scaledShare hd (Ψ p)).differentiableAt.hasFDerivAt
      exact h9.comp_hasDerivAt (0 : ℝ) h5
    have h9 : (fun t : ℝ => p + t • w) =ᶠ[𝓝 0] fun t => scaledShare ρ (Ψ (p + t • w)) := by
      filter_upwards [eventually_mem_openSimplex hp hw] with t ht
      exact (h1 _ ht.1).symm
    have h10 := (h8.congr_of_eventuallyEq h9).unique (hasDerivAt_line_id p w 0)
    obtain ⟨h11, h12⟩ := hsum0 p hp
    rw [(hasFDerivAt_scaledShare hd (Ψ p)).fderiv, h11, Real.exp_zero, h12] at h10
    have h13 : ∀ x, fderiv ℝ ρ.P (Ψ p) u x + (∑ x, u x) * p x = w x := fun x => by
      have h14 := congrFun h10 x
      simpa [pairing_apply, dotProduct] using h14
    have h14 : ∑ x, u x = 0 := by
      have h15 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => h13 x
      rwa [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fderiv hd, hp.2, hw, zero_add,
        mul_one] at h15
    have h15 : fderiv ℝ ρ.P (Ψ p) u = w := funext fun x => by
      have h16 := h13 x
      rwa [h14, zero_mul, add_zero] at h16
    rw [← h15]
    refine hP (Ψ p) u h14 fun h0 => hne ?_
    rw [← h15, h0, map_zero]
  · -- steepness
    have hcont : Continuous fun v => Finset.univ.inf' Finset.univ_nonempty (ρ.P v) :=
      Continuous.finset_inf'_apply _ fun x _ => (continuous_apply x).comp hC.continuous
    obtain ⟨v₀, -, hv₀⟩ := (isCompact_closedBall (0 : X → ℝ) (max K 0)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (le_max_right _ _)⟩ hcont.continuousOn
    refine ⟨_, (Finset.lt_inf'_iff (f := ρ.P v₀) Finset.univ_nonempty).2
      fun x _ => hP.share_pos hT hd v₀ x, fun p hp ⟨x, hx⟩ => ?_⟩
    obtain ⟨h4, h5⟩ := hsum0 p hp
    by_contra hcon
    push Not at hcon
    have h6 : ∀ y z : X, Ψ p y - Ψ p z ≤ max K 0 := fun y z => by
      by_cases hyz : y = z
      · rw [hyz, sub_self]
        exact le_max_right _ _
      · have h7 := hcon (Pi.single y 1 - Pi.single z 1) (by simp) (by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro a
          rw [Pi.sub_apply, Real.norm_eq_abs, Pi.single_apply, Pi.single_apply]
          split_ifs with h8 h9
          · exact absurd (h8.symm.trans h9) hyz
          all_goals norm_num)
        rw [hDs p hp _ (by simp), dotProduct_sub, dotProduct_single, dotProduct_single, mul_one,
          mul_one] at h7
        exact h7.trans (le_max_left _ _)
    have hn : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
    have h7 : Ψ p ∈ Metric.closedBall (0 : X → ℝ) (max K 0) := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro y
      have h8 : (Fintype.card X : ℝ) * Ψ p y ≤ Fintype.card X * max K 0 := by
        have h9 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h6 y z
        rwa [Finset.sum_sub_distrib, h4, sub_zero, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h9
      have h9 : -((Fintype.card X : ℝ) * Ψ p y) ≤ Fintype.card X * max K 0 := by
        have h10 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h6 z y
        rwa [Finset.sum_sub_distrib, h4, zero_sub, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h10
      rw [← mul_neg] at h9
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_of_mul_le_mul_left h9 hn], le_of_mul_le_mul_left h8 hn⟩
    have h8 : Finset.univ.inf' Finset.univ_nonempty (ρ.P v₀) ≤
        Finset.univ.inf' Finset.univ_nonempty (ρ.P (Ψ p)) := hv₀ h7
    rw [h5] at h8
    exact absurd (h8.trans (Finset.inf'_le p (Finset.mem_univ x))) (not_le.2 hx)
  · exact ⟨hP.share_pos hT hd v, ρ.sum_eq_one v⟩
  · -- optimality
    have hsub := hV.isSubgradient hconv
    have h4 : ∀ r ∈ openSimplex X, v ⬝ᵥ r - conjugateCost V Ψ r ≤ V v := fun r hr => by
      have h5 := hsub (Ψ r) v
      rw [(hsum0 r hr).2, dotProduct_sub, dotProduct_comm r v, dotProduct_comm r (Ψ r)] at h5
      rw [hval r hr]
      linarith
    have hm : ρ.P v ∈ openSimplex X := ⟨hP.share_pos hT hd v, ρ.sum_eq_one v⟩
    obtain ⟨k, hk⟩ := hP.eq_add_const hT hd (hsum0 _ hm).2
    have h5 : V v = V (Ψ (ρ.P v)) + k := by
      conv_lhs => rw [hk]
      exact hV.add_const _ k
    have h6 : v ⬝ᵥ ρ.P v = Ψ (ρ.P v) ⬝ᵥ ρ.P v + k := by
      have h7 : v = Ψ (ρ.P v) + fun _ => k := hk
      have h8 : (fun _ : X => k) ⬝ᵥ ρ.P v = k := by
        rw [dotProduct, ← Finset.mul_sum, ρ.sum_eq_one, mul_one]
      rw [← h8, ← add_dotProduct, ← h7]
    refine (h4 q hq).trans ?_
    rw [hval _ hm, h5, h6]
    linarith

/-! ### Theorem 10.11 -/

variable [DecidableEq X]

/-- **Theorem 10.11, Hofbauer and Sandholm, corrected** (Strzalecki, p. 150). Let `ρ` be
continuously differentiable. Then `ρ` is a simple perturbed utility iff it satisfies translation
invariance, **full** limit demand and symmetric partials and its Jacobian is positive definite on
the vectors with sum zero. -/
theorem theorem_10_11 (hC : ContDiff ℝ 1 ρ.P) : HasSimplePU ρ ↔
    TranslationInvariance ρ ∧ FullLimitDemand ρ ∧ SymmetricPartials ρ ∧ PosDefJacobian ρ := by
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by norm_num)
  constructor
  · rintro ⟨c, h⟩
    have h1 := h.symmetricPartials hd
    exact ⟨h1.translationInvariance hd, h.fullLimitDemand, h1, h.posDefJacobian hd⟩
  · rintro ⟨-, h2, h3, h4⟩
    exact hasSimplePU_of_conditions hC h2 h3 h4

/-- **The printed direction "only if" of Theorem 10.11** (Strzalecki, p. 150) is true for two or
more goods. -/
theorem theorem_10_11_only_if [Nontrivial X] (hC : ContDiff ℝ 1 ρ.P) (h : HasSimplePU ρ) :
    TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧ PosDefJacobian ρ := by
  obtain ⟨h1, -, h3, h4⟩ := (theorem_10_11 hC).1 h
  exact ⟨h1, h.choose_spec.zeroLimitDemand, h3, h4⟩

/-- **Theorem 10.11, "if", is false as printed for every set with three or more goods** (Strzalecki,
p. 150): some infinitely often differentiable `ρ` satisfies translation invariance, zero limit
demand, symmetric partials and positive definiteness but is not a simple perturbed utility. -/
theorem theorem_10_11_printed_false (h : 3 ≤ Fintype.card X) : ∃ ρ : DemandSystem X,
    ContDiff ℝ ⊤ ρ.P ∧ (TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧
      PosDefJacobian ρ) ∧ ¬ HasSimplePU ρ := by
  obtain ⟨o⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := halfLogit_conditions o h
  exact ⟨_, h1, ⟨h2, h3, h4, claim_10_8_posDef h4 h5 (h1.differentiable (by simp))⟩,
    fun ⟨_, hr⟩ => halfLogit_not_fullLimit o _ hr.fullLimitDemand⟩

/-- **The conditions of Theorem 10.5 are stronger than those of Theorem 10.11** (Strzalecki, pp. 145
and 149): a continuously differentiable `ρ` with full limit demand, symmetric partials and gross
substitutes is a simple perturbed utility. -/
theorem claim_10_8_of_grossSubstitutes (hC : ContDiff ℝ 1 ρ.P) (hF : FullLimitDemand ρ)
    (hs : SymmetricPartials ρ) (hg : GrossSubstitutes ρ) : HasSimplePU ρ :=
  hasSimplePU_of_conditions hC hF hs
    (claim_10_8_posDef hs hg (hC.differentiable (by norm_num)))

omit [DecidableEq X] in
/-- **A simple IARU whose shocks have a continuous positive density is a simple perturbed utility**
(Strzalecki, p. 149), if it is `|X|` times continuously differentiable. -/
theorem claim_10_8_iaru {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    (h : SimpleIARURep P ε ρ) (hf : HasContinuousPositiveDensity P ε)
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) : HasSimplePU ρ := by
  classical
  have hX : Nonempty X := ρ.nonempty 0
  exact claim_10_8_of_grossSubstitutes
    (hC.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero))
    h.fullLimitDemand (h.symmetricPartials (differentiable_of_card hC)) (h.strict_signs hf hC).1

omit [DecidableEq X] in
/-- **Logit is a simple perturbed utility** (Strzalecki, p. 149). -/
theorem claim_10_8_logit [Nonempty X] : HasSimplePU (logitDemand X) := by
  classical
  obtain ⟨h1, -, h3, h4, h5, -⟩ := claim_10_5_logit (X := X)
  exact claim_10_8_of_grossSubstitutes (h1.of_le le_top) h3 h4 h5

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perturbed utility without gross substitutes, and heterogeneous costs

Strzalecki, *Stochastic Choice Theory*, Sections 10.5.3 (p. 145) and 10.8 (p. 150).

* Simple perturbed utility need not satisfy gross substitutes and alternating signs
  (`claim_10_8_not_grossSubstitutes`): for three goods take the gradient of
  `log (e^{v₀} + e^{v₁} + e^{v₂} + 4 e^{(v₁ + v₂)/2})`. So it is strictly weaker than simple IARU.
* The model of Allen and Rehbeck: if every individual maximises `v · p - c(p, ω)`, then average
  demand maximises `v · p - c̄(p)` for one cost function `c̄`, and it is a subgradient of the
  average indirect utility.
* With menu variation the general form of perturbed utility has no content (p. 149).
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

/-! ### A perturbed utility with complements -/

/-- The sum `e^{v₀} + e^{v₁} + e^{v₂} + 4 e^{(v₁ + v₂)/2}`. -/
noncomputable def pairSum (v : Fin 3 → ℝ) : ℝ :=
  Real.exp (v 0) + Real.exp (v 1) + Real.exp (v 2) + 4 * Real.exp ((v 1 + v 2) / 2)

/-- The sum is positive. -/
theorem pairSum_pos (v : Fin 3 → ℝ) : 0 < pairSum v := by
  unfold pairSum
  positivity

/-- **Logit with a bundle**: besides the goods `0, 1, 2` there is a bundle that counts half as good
`1` and half as good `2`, and its utility is the average of theirs. -/
noncomputable def pairDemand : DemandSystem (Fin 3) where
  P v := ![Real.exp (v 0) / pairSum v,
    (Real.exp (v 1) + 2 * Real.exp ((v 1 + v 2) / 2)) / pairSum v,
    (Real.exp (v 2) + 2 * Real.exp ((v 1 + v 2) / 2)) / pairSum v]
  nonneg v x := by
    have h := pairSum_pos v
    fin_cases x
    · exact div_nonneg (Real.exp_pos _).le h.le
    · exact div_nonneg (by positivity) h.le
    · exact div_nonneg (by positivity) h.le
  sum_eq_one v := by
    have h := (pairSum_pos v).ne'
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    unfold pairSum
    ring

/-- The sum is smooth. -/
theorem contDiff_pairSum {n : WithTop ℕ∞} : ContDiff ℝ n pairSum := by
  unfold pairSum
  exact (((contDiff_apply ℝ ℝ 0).exp.add (contDiff_apply ℝ ℝ 1).exp).add
    (contDiff_apply ℝ ℝ 2).exp).add (contDiff_const.mul
      (((contDiff_apply ℝ ℝ 1).add (contDiff_apply ℝ ℝ 2)).div_const 2).exp)

/-- The demand system is smooth. -/
theorem contDiff_pairDemand {n : WithTop ℕ∞} : ContDiff ℝ n pairDemand.P := by
  have h1 : ContDiff ℝ n fun v : Fin 3 → ℝ => 2 * Real.exp ((v 1 + v 2) / 2) :=
    contDiff_const.mul (((contDiff_apply ℝ ℝ 1).add (contDiff_apply ℝ ℝ 2)).div_const 2).exp
  refine contDiff_pi.2 fun x => ?_
  fin_cases x
  · exact (contDiff_apply ℝ ℝ 0).exp.div contDiff_pairSum fun v => (pairSum_pos v).ne'
  · exact ((contDiff_apply ℝ ℝ 1).exp.add h1).div contDiff_pairSum fun v => (pairSum_pos v).ne'
  · exact ((contDiff_apply ℝ ℝ 2).exp.add h1).div contDiff_pairSum fun v => (pairSum_pos v).ne'

/-- The demand system is the gradient of the logarithm of the sum. -/
theorem isGradient_pairDemand : IsGradient (fun v => Real.log (pairSum v)) pairDemand := by
  intro v
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) v
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) v
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) v
  have h3 : HasFDerivAt pairSum _ v :=
    ((h0.exp.add h1.exp).add h2.exp).add (((h1.add h2).mul_const (2 : ℝ)⁻¹).exp.const_mul 4)
  refine (h3.log (pairSum_pos v).ne').congr_fderiv ?_
  have h4 := (pairSum_pos v).ne'
  ext w
  simp only [pairing_apply, dotProduct, Fin.sum_univ_three, pairDemand, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_apply, add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.add_apply]
  rw [← div_eq_mul_inv]
  field_simp
  ring

/-- The Jacobian of the demand system is positive definite on the vectors with sum zero. -/
theorem posDef_pairDemand : PosDefJacobian pairDemand := by
  intro v w hw hne
  have h1 := hasDerivAt_share_line (contDiff_pairDemand.differentiable one_ne_zero) v w 0
  rw [zero_smul, add_zero] at h1
  let A := Real.exp (v 0)
  let B := Real.exp (v 1)
  let C := Real.exp (v 2)
  let D := 4 * Real.exp ((v 1 + v 2) / 2)
  let m := (w 1 + w 2) / 2
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hC : 0 < C := Real.exp_pos _
  have hD : 0 < D := by positivity
  have he : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a * Real.exp (s * b)) (a * b) 0 := fun a b => by
    have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const b).exp).const_mul a
    simpa using h2
  have hS := ((((he A (w 0)).add (he B (w 1))).add (he C (w 2))).add (he D m))
  have hN := ((((he (A * w 0) (w 0)).add (he (B * w 1) (w 1))).add (he (C * w 2) (w 2))).add
    (he (D * m) m))
  have hq := hN.div hS (by
    simp only [Pi.add_apply, zero_mul, Real.exp_zero, mul_one, ne_eq]
    positivity)
  have e : ∀ s : ℝ, pairDemand.P (v + s • w) ⬝ᵥ w = (((fun s : ℝ => A * w 0 * Real.exp (s * w 0)) +
      (fun s => B * w 1 * Real.exp (s * w 1)) + (fun s => C * w 2 * Real.exp (s * w 2)) +
      fun s => D * m * Real.exp (s * m)) / ((fun s : ℝ => A * Real.exp (s * w 0)) +
      (fun s => B * Real.exp (s * w 1)) + (fun s => C * Real.exp (s * w 2)) +
      fun s => D * Real.exp (s * m))) s := by
    intro s
    have h3 := (pairSum_pos (v + s • w)).ne'
    have h4 : pairSum (v + s • w) = A * Real.exp (s * w 0) + B * Real.exp (s * w 1) +
        C * Real.exp (s * w 2) + D * Real.exp (s * m) := by
      simp only [pairSum, A, B, C, D, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Real.exp_add]
      congr 3
      ring
    have h5 : Real.exp (((v + s • w) 1 + (v + s • w) 2) / 2) = D / 4 * Real.exp (s * m) := by
      simp only [D, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← Real.exp_add]
      congr 1
      ring
    have h6 : ∀ i, Real.exp ((v + s • w) i) = Real.exp (v i) * Real.exp (s * w i) := fun i => by
      rw [← Real.exp_add]
      rfl
    simp only [dotProduct, Fin.sum_univ_three, pairDemand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h5, h6, h4]
    simp only [Pi.div_apply, Pi.add_apply, m, A, B, C]
    ring
  rw [h1.unique (hq.congr_of_eventuallyEq (Eventually.of_forall e))]
  simp only [Pi.add_apply, zero_mul, Real.exp_zero, mul_one]
  refine div_pos ?_ (by positivity)
  have hne' : w 0 - w 1 ≠ 0 ∨ w 0 - w 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Fin.sum_univ_three] at hw
    refine hne (funext fun i => ?_)
    fin_cases i <;> simp <;> linarith [hcon.1, hcon.2]
  have h7 : 0 < A * B * (w 0 - w 1) ^ 2 + A * C * (w 0 - w 2) ^ 2 := by
    rcases hne' with h8 | h8
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have h8 : 0 ≤ A * D * (w 0 - m) ^ 2 + B * C * (w 1 - w 2) ^ 2 + B * D * (w 1 - m) ^ 2 +
      C * D * (w 2 - m) ^ 2 := by positivity
  linarith [h7, h8]

/-- A function of `t` that is dominated by `a e^{-t} + b e^{-t/2}` goes to zero. -/
theorem tendsto_exp_neg_half (a b : ℝ) :
    Tendsto (fun t : ℝ => a * Real.exp (-t) + b * Real.exp (-(t / 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 := h1.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  simpa using (h1.const_mul a).add (h2.const_mul b)

/-- The demand system satisfies full limit demand. -/
theorem fullLimit_pairDemand : FullLimitDemand pairDemand := by
  intro v x
  -- the remaining share is at most `(a + b e^{t/2}) / e^t`
  have key : ∀ (f : ℝ → ℝ) (a b : ℝ), (∀ t, 1 - f t ≤ (a + b * Real.exp (t / 2)) / Real.exp t) →
      (∀ t, f t ≤ 1) → Tendsto f atTop (𝓝 1) := fun f a b h1 h2 => by
    have h3 : Tendsto (fun t => 1 - (a * Real.exp (-t) + b * Real.exp (-(t / 2)))) atTop (𝓝 1) := by
      simpa using (tendsto_exp_neg_half a b).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun t => ?_) h2
    have h4 : (a + b * Real.exp (t / 2)) / Real.exp t =
        a * Real.exp (-t) + b * Real.exp (-(t / 2)) := by
      have h5 : Real.exp (-(t / 2)) = Real.exp (t / 2) * Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h5, Real.exp_neg]
      field_simp
    have h5 := h1 t
    rw [h4] at h5
    beta_reduce
    linarith
  have hhalf : ∀ s t : ℝ, Real.exp ((s + t) / 2) = Real.exp (s / 2) * Real.exp (t / 2) :=
    fun s t => by rw [add_div, Real.exp_add]
  have hbound : ∀ (r n : ℝ) (S : ℝ), 0 < n → n ≤ S → 0 ≤ r → r / S ≤ r / n :=
    fun r n S hn hS hr => div_le_div_of_nonneg_left hr hn hS
  fin_cases x
  · refine key _ (Real.exp (v 1) + Real.exp (v 2) + 4 * Real.exp ((v 1 + v 2) / 2)) 0
      (fun t => ?_) fun t => pairDemand.le_one _ _
    have h1 := pairSum_pos (Function.update v 0 t)
    have h2 : pairSum (Function.update v 0 t) = Real.exp t +
        (Real.exp (v 1) + Real.exp (v 2) + 4 * Real.exp ((v 1 + v 2) / 2)) := by
      simp [pairSum]
      ring
    have h3 : 1 - pairDemand.P (Function.update v 0 t) 0 =
        (Real.exp (v 1) + Real.exp (v 2) + 4 * Real.exp ((v 1 + v 2) / 2)) /
          pairSum (Function.update v 0 t) := by
      rw [eq_div_iff h1.ne', sub_mul, one_mul]
      simp only [pairDemand, Matrix.cons_val_zero, Function.update_self]
      rw [div_mul_cancel₀ _ h1.ne', h2]
      ring
    change 1 - pairDemand.P (Function.update v 0 t) 0 ≤ _
    rw [h3, zero_mul, add_zero]
    refine hbound _ _ _ (Real.exp_pos t) ?_ (by positivity)
    rw [h2]
    exact le_add_of_nonneg_right (by positivity)
  · refine key _ (Real.exp (v 0) + Real.exp (v 2)) (2 * Real.exp (v 2 / 2))
      (fun t => ?_) fun t => pairDemand.le_one _ _
    have h1 := pairSum_pos (Function.update v 1 t)
    have h2 : pairSum (Function.update v 1 t) = Real.exp t + (Real.exp (v 0) + Real.exp (v 2) +
        4 * (Real.exp (v 2 / 2) * Real.exp (t / 2))) := by
      simp [pairSum, hhalf]
      ring
    have h3 : 1 - pairDemand.P (Function.update v 1 t) 1 = (Real.exp (v 0) + Real.exp (v 2) +
        2 * Real.exp (v 2 / 2) * Real.exp (t / 2)) / pairSum (Function.update v 1 t) := by
      rw [eq_div_iff h1.ne', sub_mul, one_mul]
      simp only [pairDemand, Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_self,
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), hhalf]
      rw [div_mul_cancel₀ _ h1.ne', h2]
      ring
    change 1 - pairDemand.P (Function.update v 1 t) 1 ≤ _
    rw [h3]
    refine hbound _ _ _ (Real.exp_pos t) ?_ (by positivity)
    rw [h2]
    exact le_add_of_nonneg_right (by positivity)
  · refine key _ (Real.exp (v 0) + Real.exp (v 1)) (2 * Real.exp (v 1 / 2))
      (fun t => ?_) fun t => pairDemand.le_one _ _
    have h1 := pairSum_pos (Function.update v 2 t)
    have h2 : pairSum (Function.update v 2 t) = Real.exp t + (Real.exp (v 0) + Real.exp (v 1) +
        4 * (Real.exp (v 1 / 2) * Real.exp (t / 2))) := by
      simp [pairSum, hhalf]
      ring
    have h3 : 1 - pairDemand.P (Function.update v 2 t) 2 = (Real.exp (v 0) + Real.exp (v 1) +
        2 * Real.exp (v 1 / 2) * Real.exp (t / 2)) / pairSum (Function.update v 2 t) := by
      rw [eq_div_iff h1.ne', sub_mul, one_mul]
      simp only [pairDemand, Matrix.cons_val, Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), hhalf]
      rw [div_mul_cancel₀ _ h1.ne', h2]
      ring
    change 1 - pairDemand.P (Function.update v 2 t) 2 ≤ _
    rw [h3]
    refine hbound _ _ _ (Real.exp_pos t) ?_ (by positivity)
    rw [h2]
    exact le_add_of_nonneg_right (by positivity)

/-- The derivative of the sum in the utility of good `2`. -/
theorem hasDerivAt_pairSum (v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => pairSum (Function.update v 2 s))
      (Real.exp t + 2 * Real.exp ((v 1 + t) / 2)) t := by
  have h1 : (fun s => pairSum (Function.update v 2 s)) = fun s => Real.exp (v 0) + Real.exp (v 1) +
      Real.exp s + 4 * Real.exp ((v 1 + s) / 2) := funext fun s => by simp [pairSum]
  rw [h1]
  have h2 := (((hasDerivAt_id t).const_add (v 1)).div_const 2).exp.const_mul 4
  refine (((Real.hasDerivAt_exp t).const_add _).add h2).congr_deriv ?_
  simp only [id]
  ring

/-- The partial derivative of the share of good `0` in the utility of good `2`. -/
theorem pairDemand_partial (v : Fin 3 → ℝ) : sharePartial pairDemand 0 2 v =
    -(Real.exp (v 0) * (Real.exp (v 2) + 2 * Real.exp ((v 1 + v 2) / 2))) / pairSum v ^ 2 := by
  have h1 := (hasDerivAt_const (v 2) (Real.exp (v 0))).div (hasDerivAt_pairSum v (v 2)) (by
    rw [Function.update_eq_self]
    exact (pairSum_pos v).ne')
  rw [Function.update_eq_self, zero_mul, zero_sub] at h1
  rw [← h1.deriv]
  refine congrArg (fun f => deriv f (v 2)) (funext fun s => ?_)
  simp [pairDemand]

/-- **Simple perturbed utility need not satisfy conditions (iv) and (v)** (Strzalecki, pp. 145 and
149): `pairDemand` is a simple perturbed utility, but goods `1` and `2` are complements at some `v`,
and `∂²ρ₀/∂v₁∂v₂ < 0` there. In particular it is not a simple IARU, so that simple perturbed
utility is strictly more general. -/
theorem claim_10_8_not_grossSubstitutes : HasSimplePU pairDemand ∧
    (∃ v, 0 < sharePartial pairDemand 1 2 v) ∧
    (∃ v, mixedPartial (fun w => pairDemand.P w 0) [1, 2] v < 0) ∧ ¬ HasSimpleIARU pairDemand := by
  have hC := contDiff_pairDemand (n := ⊤)
  have hd : Differentiable ℝ pairDemand.P := hC.differentiable (by simp)
  let v : Fin 3 → ℝ := ![Real.log 13, 0, 0]
  have hv : Real.exp (v 0) = 13 := Real.exp_log (by norm_num)
  have hv1 : v 1 = 0 := rfl
  have hv2 : v 2 = 0 := rfl
  have hS : pairSum v = 19 := by
    rw [pairSum, hv, hv1, hv2]
    norm_num
  have h1 : 0 < sharePartial pairDemand 1 2 v := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).div_const 2).exp.const_mul 2).const_add (1 : ℝ)
    have h3 := hasDerivAt_pairSum v 0
    have h5 : Function.update v 2 (0 : ℝ) = v := Function.update_eq_self 2 v
    have h4 := h2.div h3 (by rw [h5, hS]; norm_num)
    have h6 : sharePartial pairDemand 1 2 v = deriv ((fun x : ℝ => 1 + 2 * Real.exp (id x / 2)) /
        fun s => pairSum (Function.update v 2 s)) 0 := by
      refine congrArg (fun f => deriv f 0) (funext fun s => ?_)
      simp [pairDemand, hv1]
    rw [h6, h4.deriv, h5, hS, hv1]
    norm_num
  refine ⟨hasSimplePU_of_conditions (hC.of_le le_top) fullLimit_pairDemand
    (isGradient_pairDemand.symmetricPartials hd) posDef_pairDemand, ⟨v, h1⟩, ⟨v, ?_⟩, fun h => ?_⟩
  · have h2 : ∀ a, mixedPartial (fun w => pairDemand.P w 0) [2] (Function.update v 1 a) =
        -(13 * (1 + 2 * Real.exp (a / 2))) / (14 + Real.exp a + 4 * Real.exp (a / 2)) ^ 2 :=
      fun a => by
        rw [mixedPartial_singleton, pairDemand_partial]
        have h3 : Function.update v 1 a 0 = v 0 := rfl
        have h4 : Function.update v 1 a 2 = 0 := rfl
        rw [pairSum, h3, h4, hv, Function.update_self, add_zero, Real.exp_zero]
        ring
    rw [mixedPartial]
    simp only [h2, hv1]
    have he := ((hasDerivAt_id (0 : ℝ)).div_const 2).exp
    have h3 := (((he.const_mul 2).const_add (1 : ℝ)).const_mul 13).neg
    have h4 := (((Real.hasDerivAt_exp 0).const_add (14 : ℝ)).add (he.const_mul 4)).pow 2
    have h5 := h3.div h4 (by simp; norm_num)
    have h6 := h5.deriv
    refine lt_of_eq_of_lt (Eq.trans ?_ h6) ?_
    · rfl
    · simp
      norm_num
  · have h2 := ((theorem_10_5 (hC.of_le le_top)).1 h).2.2.2.1 v 1 2 (by decide)
    linarith

/-! ### Heterogeneous costs: the model of Allen and Rehbeck -/

variable {X : Type*} [Fintype X] {Ω : Type*} [MeasurableSpace Ω]

/-- The probability distributions on `X`. -/
def closedSimplex (X : Type*) [Fintype X] : Set (X → ℝ) := {q | (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1}

/-- **The model of Allen and Rehbeck** (Strzalecki, p. 150): the individual `ω` maximises
`v · q - c(q, ω)` over the probability distributions `q` on `X`, and `p v ω` is a solution. -/
structure HeterogeneousPU (P : Measure Ω) (c : (X → ℝ) → Ω → ℝ) (p : (X → ℝ) → Ω → X → ℝ) where
  /-- The individuals form a probability space. -/
  isProb : IsProbabilityMeasure P
  /-- Individual demand is measurable. -/
  measurable : ∀ v, Measurable (p v)
  /-- Individual demand is a probability distribution. -/
  mem : ∀ v ω, p v ω ∈ closedSimplex X
  /-- Individual demand is optimal. -/
  isMax : ∀ v ω, ∀ q ∈ closedSimplex X, v ⬝ᵥ q - c q ω ≤ v ⬝ᵥ p v ω - c (p v ω) ω
  /-- The cost of individual demand is integrable. -/
  integrable : ∀ v, Integrable (fun ω => c (p v ω) ω) P

/-- An assignment of probability distributions to individuals with the average `q` and an integrable
cost. -/
structure IsAssignment (P : Measure Ω) (c : (X → ℝ) → Ω → ℝ) (q : X → ℝ) (r : Ω → X → ℝ) where
  /-- The assignment is measurable. -/
  measurable : Measurable r
  /-- Everybody gets a probability distribution. -/
  mem : ∀ ω, r ω ∈ closedSimplex X
  /-- The average of the assignment is `q`. -/
  average : ∀ x, ∫ ω, r ω x ∂P = q x
  /-- The cost of the assignment is integrable. -/
  integrable : Integrable (fun ω => c (r ω) ω) P

/-- **The cost of the representative agent** (Strzalecki, p. 150): the least average cost of an
assignment with the average `q`. -/
noncomputable def averageCost (P : Measure Ω) (c : (X → ℝ) → Ω → ℝ) (q : X → ℝ) : ℝ :=
  sInf {y | ∃ r, IsAssignment P c q r ∧ y = ∫ ω, c (r ω) ω ∂P}

variable {P : Measure Ω} {c : (X → ℝ) → Ω → ℝ} {p : (X → ℝ) → Ω → X → ℝ}

/-- Bounded measurable demand is integrable. -/
theorem integrable_simplex [IsFiniteMeasure P] {r : Ω → X → ℝ} (hr : Measurable r)
    (hm : ∀ ω, r ω ∈ closedSimplex X) (x : X) : Integrable (fun ω => r ω x) P := by
  refine Integrable.of_bound (measurable_pi_iff.1 hr x).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((hm ω).1 x), ← (hm ω).2]
  exact Finset.single_le_sum (fun y _ => (hm ω).1 y) (Finset.mem_univ x)

/-- The average of `v · r` is `v` times the average of `r`. -/
theorem integral_dotProduct [IsFiniteMeasure P] {r : Ω → X → ℝ} (hr : Measurable r)
    (hm : ∀ ω, r ω ∈ closedSimplex X) (v : X → ℝ) : Integrable (fun ω => v ⬝ᵥ r ω) P ∧
      ∫ ω, v ⬝ᵥ r ω ∂P = v ⬝ᵥ fun x => ∫ ω, r ω x ∂P := by
  have h1 : ∀ x ∈ Finset.univ, Integrable (fun ω => v x * r ω x) P := fun x _ =>
    (integrable_simplex hr hm x).const_mul (v x)
  refine ⟨integrable_finsetSum _ h1, ?_⟩
  simp only [dotProduct]
  rw [integral_finsetSum _ h1]
  exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _

/-- Average demand is a demand system. -/
noncomputable def averageDemand (h : HeterogeneousPU P c p) : DemandSystem X where
  P v x := ∫ ω, p v ω x ∂P
  nonneg v x := integral_nonneg fun ω => (h.mem v ω).1 x
  sum_eq_one v := by
    have := h.isProb
    rw [← integral_finsetSum _ fun x _ => integrable_simplex (h.measurable v) (h.mem v) x]
    simp [(h.mem v _).2]

/-- The average indirect utility. -/
noncomputable def averageSurplus (P : Measure Ω) (c : (X → ℝ) → Ω → ℝ) (p : (X → ℝ) → Ω → X → ℝ)
    (v : X → ℝ) : ℝ := ∫ ω, (v ⬝ᵥ p v ω - c (p v ω) ω) ∂P

/-- The average indirect utility in terms of average demand. -/
theorem averageSurplus_eq (h : HeterogeneousPU P c p) (v : X → ℝ) : averageSurplus P c p v =
    v ⬝ᵥ (averageDemand h).P v - ∫ ω, c (p v ω) ω ∂P := by
  have := h.isProb
  obtain ⟨h1, h2⟩ := integral_dotProduct (P := P) (h.measurable v) (h.mem v) v
  rw [averageSurplus, integral_sub h1 (h.integrable v), h2]
  rfl

/-- No assignment does better on average than individual demand. -/
theorem HeterogeneousPU.assignment_le (h : HeterogeneousPU P c p) (v : X → ℝ) {q : X → ℝ}
    {r : Ω → X → ℝ} (hr : IsAssignment P c q r) :
    v ⬝ᵥ q - ∫ ω, c (r ω) ω ∂P ≤ averageSurplus P c p v := by
  have := h.isProb
  obtain ⟨h1, h2⟩ := integral_dotProduct (P := P) hr.measurable hr.mem v
  have h3 := (integral_dotProduct (P := P) (h.measurable v) (h.mem v) v).1
  rw [show q = fun x => ∫ ω, r ω x ∂P from funext fun x => (hr.average x).symm, ← h2,
    ← integral_sub h1 hr.integrable]
  exact integral_mono (h1.sub hr.integrable) (h3.sub (h.integrable v)) fun ω =>
    h.isMax v ω _ (hr.mem ω)

/-- **A representative agent** (Strzalecki, p. 150): average demand in the model of Allen and
Rehbeck maximises `v · q - c̄(q)` over all `q` that are the average of an assignment with an
integrable cost, where the cost function `c̄` does not depend on `v`. The value is the average
indirect utility. -/
theorem claim_10_8_representative_agent (h : HeterogeneousPU P c p) (v : X → ℝ) :
    IsAssignment P c ((averageDemand h).P v) (p v) ∧
    v ⬝ᵥ (averageDemand h).P v - averageCost P c ((averageDemand h).P v) = averageSurplus P c p v ∧
    ∀ q, (∃ r, IsAssignment P c q r) → v ⬝ᵥ q - averageCost P c q ≤
      v ⬝ᵥ (averageDemand h).P v - averageCost P c ((averageDemand h).P v) := by
  have h1 : IsAssignment P c ((averageDemand h).P v) (p v) :=
    ⟨h.measurable v, h.mem v, fun _ => rfl, h.integrable v⟩
  have h2 : ∀ q, (∃ r, IsAssignment P c q r) →
      v ⬝ᵥ q - averageCost P c q ≤ averageSurplus P c p v := fun q ⟨r, hr⟩ => by
    have h3 : v ⬝ᵥ q - averageSurplus P c p v ≤ averageCost P c q := by
      refine le_csInf ⟨_, r, hr, rfl⟩ ?_
      rintro y ⟨r', hr', rfl⟩
      linarith [h.assignment_le v hr']
    linarith
  have h3 : averageCost P c ((averageDemand h).P v) ≤ ∫ ω, c (p v ω) ω ∂P := by
    refine csInf_le ⟨v ⬝ᵥ (averageDemand h).P v - averageSurplus P c p v, ?_⟩ ⟨_, h1, rfl⟩
    rintro y ⟨r', hr', rfl⟩
    linarith [h.assignment_le v hr']
  have h4 := averageSurplus_eq h v
  have h5 := h2 _ ⟨_, h1⟩
  have h6 : v ⬝ᵥ (averageDemand h).P v - averageCost P c ((averageDemand h).P v) =
      averageSurplus P c p v := le_antisymm h5 (by linarith)
  exact ⟨h1, h6, fun q hq => h6 ▸ h2 q hq⟩

/-- **The generalised WDZ lemma** (Strzalecki, p. 150): average demand is a subgradient of the
average indirect utility, which is therefore convex. -/
theorem claim_10_8_generalised_wdz (h : HeterogeneousPU P c p) :
    IsSubgradient (averageSurplus P c p) (averageDemand h) ∧
      ConvexOn ℝ Set.univ (averageSurplus P c p) := by
  have h1 : IsSubgradient (averageSurplus P c p) (averageDemand h) := fun v w => by
    have h2 := h.assignment_le w (claim_10_8_representative_agent h v).1
    rw [averageSurplus_eq h v, dotProduct_sub, dotProduct_comm _ w, dotProduct_comm _ v]
    linarith
  exact ⟨h1, h1.convexOn⟩

/-- If average demand is continuous, it is the gradient of the average indirect utility, so that
changes of welfare are identified from demand (Strzalecki, p. 150). -/
theorem claim_10_8_generalised_wdz_gradient (h : HeterogeneousPU P c p)
    (hc : Continuous (averageDemand h).P) :
    IsGradient (averageSurplus P c p) (averageDemand h) :=
  (claim_10_8_generalised_wdz h).1.isGradient hc

/-- **The model of Allen and Rehbeck has instances with real heterogeneity**: two individuals with
the costs `±(q₀ - 1/2)` and two goods, one of whom always gets the first good for `v = 0`. -/
theorem claim_10_8_heterogeneous_instance : ∃ (P : Measure Bool) (c : (Fin 2 → ℝ) → Bool → ℝ)
    (p : (Fin 2 → ℝ) → Bool → Fin 2 → ℝ), HeterogeneousPU P c p ∧ p 0 true ≠ p 0 false := by
  let a : Bool → Fin 2 → ℝ := fun ω => if ω then ![1, 0] else ![0, 1]
  let p : (Fin 2 → ℝ) → Bool → Fin 2 → ℝ := fun v ω =>
    if v 1 + a ω 1 ≤ v 0 + a ω 0 then ![1, 0] else ![0, 1]
  let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨P, fun q ω => -(a ω ⬝ᵥ q), p, ⟨hP, fun v => measurable_of_countable _, fun v ω => ?_,
      fun v ω q hq => ?_, fun v => ?_⟩, fun he => ?_⟩
  · simp only [p]
    split_ifs
    · exact ⟨fun x => by fin_cases x <;> simp, by simp⟩
    · exact ⟨fun x => by fin_cases x <;> simp, by simp⟩
  · have h1 := hq.2
    have h2 := hq.1 0
    have h3 := hq.1 1
    rw [Fin.sum_univ_two] at h1
    have h4 : q 1 = 1 - q 0 := by linarith
    simp only [p]
    split_ifs with h5
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h4]
      nlinarith
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h4]
      nlinarith
  · exact Integrable.of_finite
  · have h1 := congrFun he 0
    simp only [p, a] at h1
    norm_num at h1

/-! ### Menu variation -/

omit [Fintype X] in
/-- **With menu variation the general form of perturbed utility has no content** (Strzalecki,
p. 149): if ties are allowed, zero utility and zero cost represent every stochastic choice
function. -/
theorem claim_10_8_no_bite (ρ : SCF X) : PURep 0 (fun _ => 0) ρ :=
  ⟨fun _ => EReal.zero_ne_bot, fun A _ p _ => by simp⟩

omit [Fintype X] in
/-- **This does not only come from ties** (Strzalecki, p. 149): for every stochastic choice function
with Positivity there is a real cost function for which `ρ(·, A)` is the unique solution in every
menu `A`, even with zero utility. -/
theorem claim_10_8_no_bite_unique {ρ : SCF X} (h : Positivity ρ) : ∃ c : (X → ℝ) → ℝ,
    PURep 0 (fun p => (c p : EReal)) ρ ∧ ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p →
      p ≠ ρ.P A → c (ρ.P A) < c p := by
  classical
  let c : (X → ℝ) → ℝ := fun p =>
    if ∃ B : Finset X, B.Nonempty ∧ p = ρ.P B then -((Function.support p).ncard : ℝ) else 0
  have hsupp : ∀ B : Finset X, Function.support (ρ.P B) = B := fun B => by
    ext x
    refine ⟨fun hx => ?_, fun hx => (h B x hx).ne'⟩
    by_contra hB
    exact hx (ρ.eq_zero B x hB)
  have hc : ∀ B : Finset X, B.Nonempty → c (ρ.P B) = -(B.card : ℝ) := fun B hB => by
    refine (ite_eq_left ⟨B, hB, rfl⟩).trans ?_
    rw [hsupp, Set.ncard_coe_finset]
  have hlt : ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p → p ≠ ρ.P A → c (ρ.P A) < c p := by
    intro A hA p hp hne
    rw [hc A hA]
    by_cases hB : ∃ B : Finset X, B.Nonempty ∧ p = ρ.P B
    · obtain ⟨B, hB, rfl⟩ := hB
      have hsub : B ⊆ A := fun x hx => by
        by_contra hxA
        exact (h B x hx).ne' (hp.eq_zero x hxA)
      have hcard := Finset.card_lt_card (hsub.ssubset_of_ne fun he => hne (by rw [he]))
      rw [hc B hB]
      exact neg_lt_neg (Nat.cast_lt.2 hcard)
    · rw [show c p = 0 from ite_eq_right hB]
      exact neg_neg_of_pos (Nat.cast_pos.2 hA.card_pos)
  refine ⟨c, ⟨fun p => EReal.coe_ne_bot _, fun A hA p hp => ?_⟩, hlt⟩
  have hle : c (ρ.P A) ≤ c p := by
    by_cases hne : p = ρ.P A
    · rw [hne]
    · exact (hlt A hA p hp hne).le
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Patterns of substitution

Strzalecki, *Stochastic Choice Theory*, Section 10.6 (p. 145), footnote 9 and Appendix A.10.2
(p. 174): demand as a function of prices when utility is quasilinear, `v(x, p_x) = w(x) - p_x`.

* The conditions of Theorem 10.5 in terms of prices (footnote 9), and gross substitutes.
* Proportional substitution in logit.
* Proposition 10.7: with i.i.d. shocks two goods with equal shares have the same elasticity with
  respect to the price of any third good. The proposition is true, but its printed proof uses that
  equal shares imply equal net utilities, and this fails if both shares are zero
  (`proposition_10_7_step_printed_false`). The step is proved for positive shares, and zero shares
  are handled separately.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory ProbabilityTheory Strzalecki.RandomUtility
  Strzalecki.LogitMixtures

variable {X : Type*} [Fintype X] {ρ : DemandSystem X} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {ε : Ω → X → ℝ}

/-! ### Quasilinear utility -/

/-- **Demand as a function of prices** when utility is quasilinear, `v(x, p_x) = w(x) - p_x`
(Strzalecki, p. 145): the shares at the prices `p` are the shares of `ρ` at the utilities
`w - p`. -/
def priceDemand (ρ : DemandSystem X) (w : X → ℝ) : DemandSystem X where
  P p := ρ.P (w - p)
  nonneg _ _ := ρ.nonneg _ _
  sum_eq_one _ := ρ.sum_eq_one _

/-- **Quasilinear demand is IARU**, with the price as the attribute (Strzalecki, p. 141, footnote 5
and p. 145). -/
theorem claim_10_6_quasilinear (h : SimpleIARURep P ε ρ) (w : X → ℝ) :
    IARURep P (fun x p => w x - p) ε (priceDemand ρ w) :=
  (claim_10_2_intermediate h _).2 fun _ _ => rfl

variable [DecidableEq X]

omit [Fintype X] in
/-- Changing a price changes one net utility. -/
theorem sub_update (w p : X → ℝ) (x : X) (t : ℝ) :
    w - Function.update p x t = Function.update (w - p) x (w x - t) := by
  funext y
  by_cases hy : y = x
  · subst hy
    simp
  · simp [Function.update_of_ne hy]

omit [Fintype X] in
/-- Mixed partial derivatives in the prices: every derivative changes the sign. -/
theorem mixedPartial_price (f : (X → ℝ) → ℝ) (w : X → ℝ) : ∀ (l : List X) (p : X → ℝ),
    mixedPartial (fun q => f (w - q)) l p = (-1) ^ l.length * mixedPartial f l (w - p)
  | [], _ => by simp [mixedPartial]
  | x :: l, p => by
    simp only [mixedPartial, List.length_cons]
    have h1 : (fun t => mixedPartial (fun q => f (w - q)) l (Function.update p x t)) =
        fun t => (-1) ^ l.length *
          (fun s => mixedPartial f l (Function.update (w - p) x s)) (w x - t) := funext fun t => by
      rw [mixedPartial_price f w l, sub_update]
    have h2 := deriv_comp_const_sub (fun s => mixedPartial f l (Function.update (w - p) x s))
      (w x) (p x)
    beta_reduce at h2
    rw [h1, deriv_const_mul_field, h2, pow_succ]
    simp only [Pi.sub_apply]
    ring

/-- The partial derivative in a price is minus the partial derivative in the utility. -/
theorem sharePartial_price (w p : X → ℝ) (x y : X) :
    sharePartial (priceDemand ρ w) x y p = -sharePartial ρ x y (w - p) := by
  have h1 := mixedPartial_price (fun v => ρ.P v x) w [y] p
  rw [mixedPartial_singleton, List.length_singleton, pow_one, neg_one_mul] at h1
  exact h1

/-- **Footnote 9** (Strzalecki, p. 145): conditions (ii), (iv) and (v) of Theorem 10.5 in terms of
prices. Demand for `x` vanishes as its price goes to infinity, the partial derivatives in the
prices of other goods are positive, and all mixed partial derivatives in the prices of other goods
are positive: the factor `(-1)^k` disappears. -/
theorem claim_10_5_footnote_9 (w : X → ℝ) :
    (ZeroLimitDemand ρ ↔ ∀ (p : X → ℝ) (x : X),
      Tendsto (fun t => (priceDemand ρ w).P (Function.update p x t) x) atTop (𝓝 0)) ∧
    (GrossSubstitutes ρ ↔ ∀ (p : X → ℝ) (x y : X), x ≠ y →
      0 < sharePartial (priceDemand ρ w) x y p) ∧
    (AlternatingSigns ρ ↔ ∀ (p : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup → 2 ≤ l.length →
      l.length ≤ Fintype.card X - 1 →
        0 < mixedPartial (fun q => (priceDemand ρ w).P q x₀) l p) := by
  refine ⟨⟨fun h p x => ?_, fun h v x => ?_⟩, ⟨fun h p x y hxy => ?_, fun h v x y hxy => ?_⟩,
    ⟨fun h p x₀ l h1 h2 h3 => ?_, fun h v x₀ l h1 h2 h3 => ?_⟩⟩
  · have h1 := (h (w - p) x).comp
      (tendsto_atBot_add_const_left atTop (w x) tendsto_neg_atTop_atBot)
    refine h1.congr fun t => ?_
    simp only [priceDemand, sub_update]
    rfl
  · have h1 := (h (w - v) x).comp
      (tendsto_atTop_add_const_left atBot (w x) tendsto_neg_atBot_atTop)
    refine h1.congr fun t => ?_
    simp only [priceDemand, sub_update, Function.comp_apply, sub_sub_cancel, ← sub_eq_add_neg]
  · rw [sharePartial_price]
    linarith [h (w - p) x y hxy]
  · have h1 := h (w - v) x y hxy
    rw [sharePartial_price, sub_sub_cancel] at h1
    linarith
  · have h4 := h (w - p) x₀ l h1 h2 h3
    rwa [← mixedPartial_price (fun v => ρ.P v x₀) w l p] at h4
  · have h4 := h (w - v) x₀ l h1 h2 h3
    have h5 := mixedPartial_price (fun v => ρ.P v x₀) w l (w - v)
    rw [sub_sub_cancel] at h5
    exact h4.trans_eq h5

/-- **All goods are gross substitutes** (Strzalecki, p. 145): in a quasilinear IARU a higher price
of `z` does not lower the demand for the other goods and does not raise the demand for `z`. -/
theorem claim_10_6_substitutes (h : SimpleIARURep P ε ρ) (w p : X → ℝ) (z : X) :
    (∀ y, y ≠ z → Monotone fun t => (priceDemand ρ w).P (Function.update p z t) y) ∧
      Antitone fun t => (priceDemand ρ w).P (Function.update p z t) z := by
  refine ⟨fun y hy s t hst => ?_, fun s t hst => ?_⟩
  · simp only [priceDemand, sub_update]
    exact h.antitone_other (w - p) hy (sub_le_sub_left hst (w z))
  · simp only [priceDemand, sub_update]
    exact h.monotone_own (w - p) z (sub_le_sub_left hst (w z))

/-- **Strict gross substitutes** (Strzalecki, p. 145): if the shocks have a continuous positive
density, demand rises strictly in the prices of the other goods. By condition (iv) the derivative of
the demand for `x` in the price of `y` is positive (p. 147, where "negative" is printed). -/
theorem claim_10_6_strict_substitutes (h : SimpleIARURep P ε ρ)
    (hf : HasContinuousPositiveDensity P ε)
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) (w p : X → ℝ) {x y : X}
    (hxy : x ≠ y) : 0 < sharePartial (priceDemand ρ w) x y p :=
  (claim_10_5_footnote_9 w).2.1.1 (h.strict_signs hf hC).1 p x y hxy

/-! ### Logit -/

/-- **The elasticity** of the demand for `x` with respect to the price of `z`. -/
noncomputable def elasticity (ρ : DemandSystem X) (x z : X) (p : X → ℝ) : ℝ :=
  p z / ρ.P p x * sharePartial ρ x z p

/-- **Proportional substitution in logit** (Strzalecki, p. 145): for `x ≠ z` the derivative of the
demand for `x` in the price of `z` is `ρ(x, p) ρ(z, p)`. -/
theorem claim_10_6_logit [Nonempty X] (w p : X → ℝ) {x z : X} (hxz : x ≠ z) :
    sharePartial (priceDemand (logitDemand X) w) x z p =
      (priceDemand (logitDemand X) w).P p x * (priceDemand (logitDemand X) w).P p z := by
  rw [sharePartial_price]
  have h1 := (softmax_hasDerivAt (w - p) (Finset.mem_univ x) (Finset.mem_univ z) hxz).deriv
  change -deriv (fun t => softmax (Function.update (w - p) z t) Finset.univ x) ((w - p) z) = _
  rw [h1, neg_neg]
  rfl

/-- **In logit all goods have the same elasticity with respect to the price of `z`** (Strzalecki,
p. 145), whatever their characteristics: it equals `p_z ρ(z, p)`. -/
theorem claim_10_6_logit_elasticity [Nonempty X] (w p : X → ℝ) {x z : X} (hxz : x ≠ z) :
    elasticity (priceDemand (logitDemand X) w) x z p =
      p z * (priceDemand (logitDemand X) w).P p z := by
  have h1 : 0 < (priceDemand (logitDemand X) w).P p x := softmax_pos _ (Finset.mem_univ x)
  rw [elasticity, claim_10_6_logit w p hxz]
  field_simp

/-! ### Independent and identically distributed shocks -/

/-- **The formula of Appendix A.10.2** (Strzalecki, p. 174): with i.i.d. shocks with distribution
`μ` the share of `x` at the net utilities `u` is `∫ ∏_{z ≠ x} G(u_x - u_z + e) dμ(e)`, where `G` is
the distribution function. No density is needed. -/
theorem claim_A_10_2_formula {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    (u : X → ℝ) (x : X) : ρ.P u x =
      ∫ e, ∏ z ∈ Finset.univ.erase x, μ.real (Set.Iic (u x - u z + e)) ∂μ := by
  have := hi.isProb
  have hT : ∀ y, MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Iic (u x - u y + q.1)} := fun y =>
    measurableSet_le measurable_snd (measurable_fst.const_add _)
  rw [h.prob_eq, ← CE.StochasticChoice.iid_probability hi.indep (measurable_pi_iff.1 h.measurable)
    hi.law _ hT]
  congr 1
  ext ω
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true,
    true_implies, Set.mem_Iic]
  refine ⟨fun h1 y _ => by linarith [h1 y], fun h1 y => ?_⟩
  by_cases hy : y = x
  · rw [hy]
  · linarith [h1 y hy]

/-- The probability that a good beats all others, given its shock `e`. -/
noncomputable def winProb (μ : Measure ℝ) (u : X → ℝ) (x : X) (e : ℝ) : ℝ :=
  ∏ z ∈ Finset.univ.erase x, μ.real (Set.Iic (u x - u z + e))

/-- The conditional probability is integrable. -/
theorem integrable_winProb (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : X → ℝ) (x : X) :
    Integrable (winProb μ u x) μ := by
  have h1 : ∀ z, Measurable fun e => μ.real (Set.Iic (u x - u z + e)) := fun z =>
    Monotone.measurable fun s t hst =>
      measureReal_mono (Set.Iic_subset_Iic.2 (add_le_add_right hst _))
  refine Integrable.of_bound (Finset.measurable_prod _ fun z _ => h1 z).aestronglyMeasurable 1
    (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, winProb, abs_of_nonneg (Finset.prod_nonneg fun z _ => measureReal_nonneg)]
  exact Finset.prod_le_one₀ (fun z _ => measureReal_nonneg) fun z _ => measureReal_le_one

omit [DecidableEq X] in
/-- **With i.i.d. shocks a higher net utility means a strictly higher share**, unless the share of
the worse good is zero. -/
theorem iid_share_lt {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    {u : X → ℝ} {x y : X} (hu : u y < u x) (hy : 0 < ρ.P u y) : ρ.P u y < ρ.P u x := by
  classical
  have := hi.isProb
  have hxy : x ≠ y := fun e => by
    rw [e] at hu
    exact lt_irrefl _ hu
  set R := (Finset.univ.erase x).erase y with hR
  have hR' : (Finset.univ.erase y).erase x = R := Finset.erase_right_comm
  have ex : ∀ e, winProb μ u x e = μ.real (Set.Iic (u x - u y + e)) *
      ∏ z ∈ R, μ.real (Set.Iic (u x - u z + e)) := fun e =>
    (Finset.mul_prod_erase _ _ (by simp [hxy.symm])).symm
  have ey : ∀ e, winProb μ u y e = μ.real (Set.Iic (u y - u x + e)) *
      ∏ z ∈ R, μ.real (Set.Iic (u y - u z + e)) := fun e => by
    rw [← hR']
    exact (Finset.mul_prod_erase _ _ (by simp [hxy])).symm
  have hprod : ∀ e, ∏ z ∈ R, μ.real (Set.Iic (u y - u z + e)) ≤
      ∏ z ∈ R, μ.real (Set.Iic (u x - u z + e)) := fun e =>
    Finset.prod_le_prod₀ (fun z _ => measureReal_nonneg) fun z _ =>
      measureReal_mono (Set.Iic_subset_Iic.2 (by linarith))
  have hle : ∀ e, winProb μ u y e ≤ winProb μ u x e := fun e => by
    rw [ex, ey]
    exact mul_le_mul (measureReal_mono (Set.Iic_subset_Iic.2 (by linarith))) (hprod e)
      (Finset.prod_nonneg fun z _ => measureReal_nonneg) measureReal_nonneg
  have h1 : ρ.P u x = ∫ e, winProb μ u x e ∂μ := claim_A_10_2_formula h hi u x
  have h2 : ρ.P u y = ∫ e, winProb μ u y e ∂μ := claim_A_10_2_formula h hi u y
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · rw [h1, h2]
    exact integral_mono (integrable_winProb μ u y) (integrable_winProb μ u x) hle
  · rw [h1, h2] at heq
    have h3 := (integral_eq_iff_of_ae_le (integrable_winProb μ u y) (integrable_winProb μ u x)
      (Eventually.of_forall hle)).1 heq
    have h4 : winProb μ u y =ᵐ[μ] 0 := by
      filter_upwards [h3, Measure.support_mem_ae (μ := μ)] with e he hs
      by_contra hne
      have h5 : 0 < winProb μ u y e := lt_of_le_of_ne
        (Finset.prod_nonneg fun z _ => measureReal_nonneg) (Ne.symm hne)
      have h6 : 0 < ∏ z ∈ R, μ.real (Set.Iic (u y - u z + e)) := by
        rw [ey] at h5
        exact pos_of_mul_pos_right h5 measureReal_nonneg
      have h7 : μ.real (Set.Iic (u y - u x + e)) < μ.real (Set.Iic (u x - u y + e)) := by
        have h8 : 0 < μ.real (Set.Ioc (u y - u x + e) (u x - u y + e)) := by
          rw [measureReal_def]
          refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
          exact (Measure.mem_support_iff_forall e).1 hs _
            (Ioc_mem_nhds (by linarith) (by linarith))
        have h9 : Set.Iic (u x - u y + e) =
            Set.Iic (u y - u x + e) ∪ Set.Ioc (u y - u x + e) (u x - u y + e) :=
          (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
        rw [h9, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
        linarith
      rw [ex, ey] at he
      have h10 := mul_lt_mul_of_pos_right h7 h6
      have h11 := mul_le_mul_of_nonneg_left (hprod e)
        (measureReal_nonneg (μ := μ) (s := Set.Iic (u x - u y + e)))
      linarith
    rw [h2, integral_congr_ae h4] at hy
    simp at hy

omit [DecidableEq X] in
/-- **Equal positive shares imply equal net utilities** (Strzalecki, Appendix A.10.2, p. 174), if
the shocks are i.i.d.; the printed text omits "positive". -/
theorem claim_A_10_2_equal_utilities {μ : Measure ℝ} (h : SimpleIARURep P ε ρ)
    (hi : IIDShocks P μ ε) {u : X → ℝ} {x y : X} (hxy : ρ.P u x = ρ.P u y) (hpos : 0 < ρ.P u x) :
    u x = u y := by
  rcases lt_trichotomy (u x) (u y) with h1 | h1 | h1
  · exact absurd hxy (iid_share_lt h hi h1 hpos).ne
  · exact h1
  · exact absurd hxy (iid_share_lt h hi h1 (hxy ▸ hpos)).ne'

omit [DecidableEq X] in
/-- With i.i.d. shocks goods with equal net utilities have equal shares. -/
theorem iid_share_eq {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    {u : X → ℝ} {x y : X} (hu : u x = u y) : ρ.P u x = ρ.P u y := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
  · rw [claim_A_10_2_formula h hi, claim_A_10_2_formula h hi]
    congr 1
    funext e
    rw [← Finset.mul_prod_erase (Finset.univ.erase x) _ (show y ∈ _ by simp [Ne.symm hxy]),
      ← Finset.mul_prod_erase (Finset.univ.erase y) _ (show x ∈ _ by simp [hxy]),
      Finset.erase_right_comm, hu]

/-- Equal shares of `x` and `y` imply equal derivatives in the price of a third good. -/
theorem iid_sharePartial_eq {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    {u : X → ℝ} {x y z : X} (hxz : x ≠ z) (hyz : y ≠ z) (hxy : ρ.P u x = ρ.P u y) :
    sharePartial ρ x z u = sharePartial ρ y z u := by
  rcases (ρ.nonneg u x).lt_or_eq with hpos | h0
  · have h1 := claim_A_10_2_equal_utilities h hi hxy hpos
    refine congrArg (fun f => deriv f (u z)) (funext fun t => iid_share_eq h hi ?_)
    rw [Function.update_of_ne hxz, Function.update_of_ne hyz, h1]
  · have h1 : ∀ a, ρ.P u a = 0 → sharePartial ρ a z u = 0 := fun a ha => by
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => ?_)
      beta_reduce
      rw [Function.update_eq_self, ha]
      exact ρ.nonneg _ _
    rw [h1 x h0.symm, h1 y (hxy ▸ h0.symm)]

/-- **Proposition 10.7** (Strzalecki, p. 145). In a quasilinear IARU with i.i.d. shocks, two goods
`x` and `y` with equal demand at the prices `p` have the same derivative, and hence the same
elasticity, with respect to the price of any third good `z`. -/
theorem proposition_10_7 {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    (w p : X → ℝ) {x y z : X} (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy : (priceDemand ρ w).P p x = (priceDemand ρ w).P p y) :
    sharePartial (priceDemand ρ w) x z p = sharePartial (priceDemand ρ w) y z p ∧
      elasticity (priceDemand ρ w) x z p = elasticity (priceDemand ρ w) y z p := by
  have h1 : sharePartial (priceDemand ρ w) x z p = sharePartial (priceDemand ρ w) y z p := by
    rw [sharePartial_price, sharePartial_price, iid_sharePartial_eq h hi hxz hyz hxy]
  exact ⟨h1, by rw [elasticity, elasticity, h1, hxy]⟩

omit [DecidableEq X] in
/-- If the shocks lie in `[0, 1]`, a good that is worse by more than one is never chosen. -/
theorem bounded_share_zero (h : SimpleIARURep P ε ρ)
    (hb : ∀ x, ∀ᵐ ω ∂P, ε ω x ∈ Set.Icc (0 : ℝ) 1) {u : X → ℝ} {x y : X} (hu : u x + 1 < u y) :
    ρ.P u x = 0 := by
  rw [h.prob_eq, measureReal_def, measure_eq_zero_iff_ae_notMem.2 ?_, ENNReal.toReal_zero]
  filter_upwards [hb x, hb y] with ω h1 h2 h3
  have h4 := h3 y (Finset.mem_univ y)
  beta_reduce at h4
  linarith [h1.2, h2.1]

/-- **The step in the printed proof of Proposition 10.7 fails for zero shares** (Strzalecki,
p. 174). With i.i.d. shocks that are uniform on `[0, 1]` and three goods with net utilities
`(5, 0, 2)` the goods `1` and `2` have the same share, zero, but different net utilities; and when
the net utility of good `0` falls to `-5`, their shares are `0` and `1`. -/
theorem proposition_10_7_step_printed_false : ∃ (μ : Measure ℝ) (P : Measure (Fin 3 → ℝ))
    (ε : (Fin 3 → ℝ) → Fin 3 → ℝ) (ρ : DemandSystem (Fin 3)), SimpleIARURep P ε ρ ∧
      IIDShocks P μ ε ∧ ∃ u : Fin 3 → ℝ, ρ.P u 1 = ρ.P u 2 ∧ u 1 ≠ u 2 ∧
        ρ.P (Function.update u 0 (-5)) 1 ≠ ρ.P (Function.update u 0 (-5)) 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let P : Measure (Fin 3 → ℝ) := Measure.infinitePi fun _ : Fin 3 => μ
  obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := Fin 3) μ
  have hs : IsSmooth P (fun (e : Fin 3 → ℝ) x => e x) :=
    isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => by
      rw [hlaw x]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hm : Measurable fun (e : Fin 3 → ℝ) x => e x := measurable_id
  have h := simpleDemand_rep P hm hs
  have hb : ∀ x, ∀ᵐ e ∂P, e x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    have h1 : ∀ᵐ t ∂(P.map fun e => e x), t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hlaw x]
      exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (measurable_pi_apply x).aemeasurable h1
  refine ⟨μ, P, _, _, h, ⟨hμ, hind, hlaw⟩, ![5, 0, 2], ?_, by simp, fun he => ?_⟩
  · rw [bounded_share_zero h hb (x := 1) (y := 0) (by norm_num),
      bounded_share_zero h hb (x := 2) (y := 0) (by simp; norm_num)]
  · have e0 : Function.update ![(5 : ℝ), 0, 2] 0 (-5) = ![-5, 0, 2] := by
      funext i
      fin_cases i <;> rfl
    rw [e0] at he
    have h0 := bounded_share_zero h hb (u := ![-5, 0, 2]) (x := 0) (y := 1) (by norm_num)
    have h1 := bounded_share_zero h hb (u := ![-5, 0, 2]) (x := 1) (y := 2) (by norm_num)
    have h2 := (simpleDemand P hm hs).sum_eq_one ![-5, 0, 2]
    rw [Fin.sum_univ_three, h0, ← he, h1] at h2
    norm_num at h2

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random coefficients and pure characteristics

Strzalecki, *Stochastic Choice Theory*, Sections 10.6.1-10.6.3 (pp. 146-147).

* Mixed logit with attributes, `U(x, ξ) = v_ω(x, ξ_x) + ε_x`, and the random coefficient model
  `U(x, ξ) = ⟨β, ξ_x⟩ + ε_x` with random `β`, as mixtures over logits.
* If utility is quasilinear in prices, such a model is a simple IARU in the prices, so that all
  goods are gross substitutes (Section 10.6.3).
* Pure characteristics models are the limits of mixed logits as the noise goes to zero. They give
  zero demand to dominated products, while mixed logits give positive demand to every product.
* A probit with independent normal random intercepts is a probit.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory ProbabilityTheory Strzalecki.RandomUtility
  Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] {E : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Mixed logit with attributes -/

/-- **Mixed logit with attributes** (Strzalecki, p. 146): `ρ(x, ξ)` is the average over `ω` of the
logit choice probabilities for the utilities `v ω y (ξ_y)`. -/
structure MixedAttributeLogit (P : Measure Ω) (v : Ω → X → E → ℝ) (ρ : AttributeSCF X E) where
  isProb : IsProbabilityMeasure P
  measurable : ∀ x e, Measurable fun ω => v ω x e
  prob_eq : ∀ ξ x, ρ.P ξ x = ∫ ω, softmax (fun y => v ω y (ξ y)) Finset.univ x ∂P

/-- The logit choice probabilities with a random utility are integrable. -/
theorem integrable_softmax [IsFiniteMeasure P] {u : Ω → X → ℝ} (hu : ∀ x, Measurable fun ω => u ω x)
    (x : X) : Integrable (fun ω => softmax (u ω) Finset.univ x) P := by
  refine Integrable.of_bound ((measurable_softmax Finset.univ x).comp
    (measurable_pi_iff.2 hu)).aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg _ _ _)]
  exact softmax_le_one _ (Finset.mem_univ x)

/-- The mixed logit with given random utilities. -/
noncomputable def mixedAttributeLogit [Nonempty X] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Ω → X → E → ℝ) (hv : ∀ x e, Measurable fun ω => v ω x e) : AttributeSCF X E where
  P ξ x := ∫ ω, softmax (fun y => v ω y (ξ y)) Finset.univ x ∂P
  nonneg ξ x := integral_nonneg fun ω => softmax_nonneg _ _ _
  sum_eq_one ξ := by
    rw [← integral_finsetSum _ fun x _ => integrable_softmax (fun y => hv y (ξ y)) x]
    simp [sum_softmax _ (Finset.univ_nonempty (α := X))]

/-- Random utilities define a mixed logit. -/
theorem mixedAttributeLogit_rep [Nonempty X] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Ω → X → E → ℝ) (hv : ∀ x e, Measurable fun ω => v ω x e) :
    MixedAttributeLogit P v (mixedAttributeLogit P v hv) :=
  ⟨inferInstance, hv, fun _ _ => rfl⟩

/-- A random utility plus independent i.i.d. TIEV shocks gives a mixture of logits. -/
theorem real_gumbel_argmaxEvent [IsProbabilityMeasure P] {u : Ω → X → ℝ}
    (hu : ∀ x, Measurable fun ω => u ω x) (x : X) :
    (P.prod (gumbelNoise X)).real
      (argmaxEvent (fun (s : Ω × (X → ℝ)) y => u s.1 y + s.2 y) Finset.univ x) =
        ∫ ω, softmax (u ω) Finset.univ x ∂P := by
  have := isProbabilityMeasure_gumbelNoise X
  have hm : MeasurableSet (argmaxEvent (fun (s : Ω × (X → ℝ)) y => u s.1 y + s.2 y)
      Finset.univ x) := measurableSet_argmaxEvent (measurable_pi_iff.2 fun y =>
    ((hu y).comp measurable_fst).add ((measurable_pi_apply y).comp measurable_snd)) _ _
  rw [← integral_indicator_one hm, integral_prod _ ((integrable_const 1).indicator hm)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact (integral_indicator_one (measurable_prodMk_left hm)).trans
    (shockProb_gumbel (u ω) (Finset.mem_univ x))

/-! ### Random coefficients -/

variable {n : ℕ}

/-- **The random coefficient model** (Strzalecki, p. 146): `ρ` is represented by the random utility
`U(x, ξ) = ⟨β, ξ_x⟩ + ε_x` with a random vector `β` of coefficients and i.i.d. TIEV shocks `ε` that
are independent of `β`. -/
structure RandomCoefficients (P : Measure Ω) (β : Ω → Fin n → ℝ) (ρ : AttributeSCF X _) where
  isProb : IsProbabilityMeasure P
  measurable : Measurable β
  prob_eq : ∀ ξ x, ρ.P ξ x = (P.prod (gumbelNoise X)).real
    (argmaxEvent (fun (s : Ω × (X → ℝ)) y => β s.1 ⬝ᵥ ξ y + s.2 y) Finset.univ x)

/-- **Random coefficients are a mixed logit over linear utility functions** (Strzalecki,
p. 146). -/
theorem claim_10_6_random_coefficients {β : Ω → Fin n → ℝ} (hβ : Measurable β)
    (ρ : AttributeSCF X (Fin n → ℝ)) :
    RandomCoefficients P β ρ ↔ MixedAttributeLogit P (fun ω _ e => β ω ⬝ᵥ e) ρ := by
  have hm : ∀ e : Fin n → ℝ, Measurable fun ω => β ω ⬝ᵥ e := fun e => by
    unfold dotProduct
    exact Finset.measurable_fun_sum _ fun i _ => (measurable_pi_iff.1 hβ i).mul_const _
  constructor
  · intro h
    have := h.isProb
    exact ⟨h.isProb, fun _ e => hm e, fun ξ x => (h.prob_eq ξ x).trans
      (real_gumbel_argmaxEvent (fun y => hm (ξ y)) x)⟩
  · intro h
    have := h.isProb
    exact ⟨h.isProb, hβ, fun ξ x => (h.prob_eq ξ x).trans
      (real_gumbel_argmaxEvent (fun y => hm (ξ y)) x).symm⟩

/-- Every distribution of the coefficients defines a random coefficient model. -/
theorem claim_10_6_random_coefficients_exists [Nonempty X] (P : Measure Ω)
    [IsProbabilityMeasure P] {β : Ω → Fin n → ℝ} (hβ : Measurable β) :
    ∃ ρ : AttributeSCF X (Fin n → ℝ), RandomCoefficients P β ρ := by
  have hm : ∀ (_ : X) (e : Fin n → ℝ), Measurable fun ω => β ω ⬝ᵥ e := fun _ e => by
    unfold dotProduct
    exact Finset.measurable_fun_sum _ fun i _ => (measurable_pi_iff.1 hβ i).mul_const _
  exact ⟨_, (claim_10_6_random_coefficients hβ _).2 (mixedAttributeLogit_rep P _ hm)⟩

/-- **Conditional logit is the case of deterministic coefficients** (Strzalecki, p. 146). -/
theorem claim_10_6_deterministic_coefficients (β : Fin n → ℝ)
    (ρ : AttributeSCF X (Fin n → ℝ)) : RandomCoefficients (Measure.dirac ()) (fun _ => β) ρ ↔
      ∀ ξ x, ρ.P ξ x = softmax (fun y => β ⬝ᵥ ξ y) Finset.univ x := by
  rw [claim_10_6_random_coefficients measurable_const]
  constructor
  · intro h ξ x
    rw [h.prob_eq, integral_dirac]
  · intro h
    refine ⟨inferInstance, fun _ _ => measurable_const, fun ξ x => ?_⟩
    rw [h, integral_dirac]

/-! ### No complementarities -/

/-- **Mixed logits that are quasilinear in prices are simple IARU in the prices** (Strzalecki,
p. 147): for fixed other attributes let `w ω x` be the random utility of `x` without its price. Then
the demand as a function of the prices is the quasilinear demand of a simple IARU, whose shocks
contain the heterogeneity of preferences. -/
theorem claim_10_6_mixed_is_iaru [Nonempty X] [IsProbabilityMeasure P] {w : Ω → X → ℝ}
    (hw : ∀ x, Measurable fun ω => w ω x) : ∃ (P' : Measure ((X → ℝ) × (X → ℝ)))
      (ε : (X → ℝ) × (X → ℝ) → X → ℝ) (ρ₀ : DemandSystem X), SimpleIARURep P' ε ρ₀ ∧
        ∀ p x, (priceDemand ρ₀ 0).P p x = ∫ ω, softmax (w ω - p) Finset.univ x ∂P := by
  have hw' : Measurable w := measurable_pi_iff.2 hw
  have : IsProbabilityMeasure (P.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw'.aemeasurable).2 inferInstance
  have hg := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have := isProbabilityMeasure_gumbelNoise X
  have hs := mixed_isSmooth (X := X) gumbel_absolutelyContinuous (P.map w)
  have h := simpleDemand_rep _ (measurable_mixedUtility (X := X)) hs
  refine ⟨_, _, _, h, fun p x => ?_⟩
  have hsub : Measurable fun v : X → ℝ => v - p := measurable_id.sub_const p
  have h1 := real_gumbel_argmaxEvent (P := P.map w) (u := fun v : X → ℝ => v - p)
    (measurable_pi_iff.1 hsub) x
  have h0 : ∫ v, softmax (v - p) Finset.univ x ∂(P.map w) =
      ∫ ω, softmax (w ω - p) Finset.univ x ∂P :=
    integral_map hw'.aemeasurable ((measurable_softmax Finset.univ x).comp
      hsub).aestronglyMeasurable
  rw [h0] at h1
  rw [← h1]
  refine (h.prob_eq (0 - p) x).trans (congrArg
    ((P.map w).prod (gumbelNoise X)).real (Set.ext fun s => ?_))
  simp only [argmaxEvent, Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply]
  refine forall₂_congr fun y _ => ?_
  constructor <;> intro h2 <;> linarith

/-- **All goods are gross substitutes in random coefficient models** (Strzalecki, p. 147): a higher
price of `z` does not lower the demand for the other goods. -/
theorem claim_10_6_mixed_substitutes [Nonempty X] [DecidableEq X] [IsProbabilityMeasure P]
    {w : Ω → X → ℝ} (hw : ∀ x, Measurable fun ω => w ω x) (p : X → ℝ) {y z : X} (hyz : y ≠ z) :
    Monotone fun t => ∫ ω, softmax (w ω - Function.update p z t) Finset.univ y ∂P := by
  obtain ⟨P', ε, ρ₀, h, he⟩ := claim_10_6_mixed_is_iaru (P := P) hw
  have h1 := (claim_10_6_substitutes h 0 p z).1 y hyz
  simpa only [he] using h1

/-! ### Convergence of mixed logits -/

/-- If the advantage of `z` over every other good goes to infinity, its logit choice probability
goes to one. -/
theorem tendsto_softmax_one {ι : Type*} {l : Filter ι} {u : ι → X → ℝ} {z : X}
    (h : ∀ y, y ≠ z → Tendsto (fun i => u i z - u i y) l atTop) :
    Tendsto (fun i => softmax (u i) Finset.univ z) l (𝓝 1) := by
  classical
  have h1 : Tendsto (fun i => ∑ y, Real.exp (u i y - u i z)) l
      (𝓝 (∑ y, if y = z then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun y _ => ?_
    by_cases hy : y = z
    · simpa [hy] using tendsto_const_nhds
    · simp only [hy, ↓reduceIte]
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_neg_atTop_atBot.comp (h y hy)).congr fun i => neg_sub _ _
  rw [Finset.sum_ite_eq' Finset.univ z, ite_eq_left (Finset.mem_univ z)] at h1
  simpa only [softmax_eq_inv, inv_one] using h1.inv₀ one_ne_zero

/-- In that case the choice probabilities of the other goods go to zero. -/
theorem tendsto_softmax_other {ι : Type*} {l : Filter ι} {u : ι → X → ℝ} {x z : X} (hxz : x ≠ z)
    (h : ∀ y, y ≠ z → Tendsto (fun i => u i z - u i y) l atTop) :
    Tendsto (fun i => softmax (u i) Finset.univ x) l (𝓝 0) := by
  classical
  have h1 : Tendsto (fun i => 1 - softmax (u i) Finset.univ z) l (𝓝 0) := by
    simpa using (tendsto_softmax_one h).const_sub 1
  refine squeeze_zero (fun i => softmax_nonneg _ _ _) (fun i => ?_) h1
  have h2 := sum_softmax (u i) (⟨z, Finset.mem_univ z⟩ : (Finset.univ : Finset X).Nonempty)
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {x, z})
    fun y _ _ => softmax_nonneg (u i) Finset.univ y
  rw [Finset.sum_pair hxz, h2] at h3
  linarith

/-- **Convergence of mixed logits to random utility**: if for almost all `ω` the advantage of one
good goes to infinity, and `B` is the event that this good is `x`, then the mixed logit probability
of `x` goes to `P(B)`. -/
theorem tendsto_mixed_logit [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → Ω → X → ℝ} (hu : ∀ i x, Measurable fun ω => u i ω x) {x : X}
    {B : Set Ω} (hB : MeasurableSet B) (h : ∀ᵐ ω ∂P, ∃ z, (ω ∈ B ↔ x = z) ∧
      ∀ y, y ≠ z → Tendsto (fun i => u i ω z - u i ω y) l atTop) :
    Tendsto (fun i => ∫ ω, softmax (u i ω) Finset.univ x ∂P) l (𝓝 (P.real B)) := by
  rw [← integral_indicator_one hB]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun i => (integrable_softmax (hu i) x).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_) (integrable_const 1) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg _ _ _)]
    exact softmax_le_one _ (Finset.mem_univ x)
  · filter_upwards [h] with ω ⟨z, hz, h1⟩
    by_cases hx : x = z
    · subst hx
      rw [Set.indicator_of_mem (hz.2 rfl)]
      exact tendsto_softmax_one h1
    · rw [Set.indicator_of_notMem fun hm => hx (hz.1 hm)]
      exact tendsto_softmax_other hx h1

/-! ### Pure characteristics -/

/-- **Random utility with attributes, the pure characteristics model** (Strzalecki, p. 147): a
distribution over deterministic utility functions `U ω`, where the utility of `x` depends on its own
attributes, and ties have probability zero at every profile. -/
structure PureCharacteristics (P : Measure Ω) (U : Ω → X → E → ℝ) (ρ : AttributeSCF X E) where
  isProb : IsProbabilityMeasure P
  measurable : ∀ x e, Measurable fun ω => U ω x e
  noTies : ∀ ξ : X → E, ∀ᵐ ω ∂P, ∀ x y, x ≠ y → U ω x (ξ x) ≠ U ω y (ξ y)
  prob_eq : ∀ ξ x, ρ.P ξ x = P.real (argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x)

/-- `ρ` has a random utility representation. -/
def HasAttributeRU (ρ : AttributeSCF X E) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
  (P : Measure Ω) (U : Ω → X → E → ℝ), PureCharacteristics P U ρ

/-- The event that `x` is best is measurable. -/
theorem PureCharacteristics.measurableSet {U : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : PureCharacteristics P U ρ) (ξ : X → E) (x : X) :
    MeasurableSet (argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x) :=
  measurableSet_argmaxEvent (measurable_pi_iff.2 fun y => h.measurable y (ξ y)) _ _

/-- For almost all `ω` there is a unique best good. -/
theorem PureCharacteristics.exists_best {U : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : PureCharacteristics P U ρ) (ξ : X → E) : ∀ᵐ ω ∂P, ∃ z, (∀ y, y ≠ z →
      U ω y (ξ y) < U ω z (ξ z)) ∧
        ∀ x, ω ∈ argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x ↔ x = z := by
  have : Nonempty X := ρ.nonempty ξ
  filter_upwards [h.noTies ξ] with ω hω
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun y => U ω y (ξ y))
    Finset.univ_nonempty
  have h1 : ∀ y, y ≠ z → U ω y (ξ y) < U ω z (ξ z) := fun y hy =>
    lt_of_le_of_ne (hz y (Finset.mem_univ y)) (hω y z hy)
  refine ⟨z, h1, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_contra hne
    exact absurd (hx z (Finset.mem_univ z)) (not_le.2 (h1 x hne))
  · rintro rfl
    exact hz

/-- **Pure characteristics as the limit of vanishing noise** (Strzalecki, p. 147): if the shocks are
multiplied by `lam`, the choice probabilities of the mixed logit converge to those of the pure
characteristics model as `lam → 0`. -/
theorem claim_10_6_pure_characteristics_limit {U : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : PureCharacteristics P U ρ) (ξ : X → E) (x : X) :
    Tendsto (fun lam : ℝ => ∫ ω, softmax (fun y => U ω y (ξ y) / lam) Finset.univ x ∂P) (𝓝[>] 0)
      (𝓝 (ρ.P ξ x)) := by
  have := h.isProb
  rw [h.prob_eq]
  refine tendsto_mixed_logit (u := fun (lam : ℝ) ω y => U ω y (ξ y) / lam)
    (fun lam y => (h.measurable y (ξ y)).div_const lam) (h.measurableSet ξ x) ?_
  filter_upwards [h.exists_best ξ] with ω ⟨z, h1, h2⟩
  refine ⟨z, h2 x, fun y hy => ?_⟩
  have h3 := tendsto_inv_nhdsGT_zero (𝕜 := ℝ).atTop_mul_const (sub_pos.2 (h1 y hy))
  refine h3.congr fun lam => ?_
  rw [← sub_div, div_eq_inv_mul]

/-- **Pure characteristics models give zero demand to dominated products** (Strzalecki, p. 147). -/
theorem claim_10_6_dominated_zero {U : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : PureCharacteristics P U ρ) {ξ : X → E} {x y : X}
    (hd : ∀ ω, U ω x (ξ x) < U ω y (ξ y)) : ρ.P ξ x = 0 := by
  rw [h.prob_eq, show argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x = ∅ from
    Set.eq_empty_of_forall_notMem fun ω hω => absurd (hω y (Finset.mem_univ y)) (not_le.2 (hd ω)),
    measureReal_empty]

/-- **Mixed logits give positive demand to every product**, also to dominated ones (Strzalecki,
p. 147). -/
theorem claim_10_6_dominated_positive {v : Ω → X → E → ℝ} {ρ : AttributeSCF X E}
    (h : MixedAttributeLogit P v ρ) (ξ : X → E) (x : X) : 0 < ρ.P ξ x := by
  have := h.isProb
  rw [h.prob_eq, integral_pos_iff_support_of_nonneg (fun ω => softmax_nonneg _ _ _)
    (integrable_softmax (fun y => h.measurable y (ξ y)) x)]
  have h1 : (Function.support fun ω => softmax (fun y => v ω y (ξ y)) Finset.univ x) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (softmax_pos _ (Finset.mem_univ x)).ne'
  rw [h1, measure_univ]
  exact one_pos

omit [Fintype X] in
/-- **A probit with normal random intercepts is a probit** (Strzalecki, p. 146): if the intercepts
`η` and the shocks `ε` are jointly normal and independent of each other, the shocks `η + ε` of the
resulting additive random utility model are jointly normal. -/
theorem claim_10_6_probit_intercepts [Finite X] {η ε : Ω → X → ℝ} (hη : Measurable η)
    (hε : Measurable ε) (h1 : IsGaussian (P.map η)) (h2 : IsGaussian (P.map ε))
    (h3 : IndepFun η ε P) : IsGaussian (P.map (η + ε)) := by
  have := Fintype.ofFinite X
  rw [h3.map_add_eq_map_conv_map₀' hη.aemeasurable hε.aemeasurable]
  · infer_instance
  · exact IsFiniteMeasure.toSigmaFinite _
  · exact IsFiniteMeasure.toSigmaFinite _

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixed polynomial logit

Strzalecki, *Stochastic Choice Theory*, Definition 10.8 and the approximation results after it
(p. 146). The space of attributes is a set `S ⊆ ℝⁿ`.

* Every random utility is a limit of mixed polynomial logits (McFadden and Train): pointwise on
  every finite set of profiles without further assumptions, and uniformly in the profile if `S` is
  compact and utility is continuous in the attributes. Without continuity uniform convergence can
  fail.
* The degrees of the polynomials cannot be bounded, even if `S` is finite (Chang, Narita and Saito):
  for every `d` there are a finite `S ⊆ ℝ` and a random utility for two goods that is bounded away
  from all mixed polynomial logits of degree at most `d`.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory ProbabilityTheory Strzalecki.RandomUtility
  Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] {n : ℕ} {S : Set (Fin n → ℝ)}

/-! ### Definition 10.8 -/

/-- The mixed logit in which the utility of `x` is the polynomial `q ω x` of its attributes. -/
def PolynomialLogitRep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : Ω → X → MvPolynomial (Fin n) ℝ) (ρ : AttributeSCF X S) : Prop :=
  MixedAttributeLogit P (fun ω x (e : S) => MvPolynomial.eval (e : Fin n → ℝ) (q ω x)) ρ

/-- **Definition 10.8** (Strzalecki, p. 146): `ρ` has a **mixed polynomial logit representation**, a
mixed logit representation in which all utility functions are polynomials of the attributes. -/
def HasMixedPolynomialLogit (ρ : AttributeSCF X S) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
  (P : Measure Ω) (q : Ω → X → MvPolynomial (Fin n) ℝ), PolynomialLogitRep P q ρ

/-- `ρ` has a mixed polynomial logit representation with polynomials of degree at most `d`. -/
def HasMixedPolynomialLogitOfDegree (d : ℕ) (ρ : AttributeSCF X S) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (q : Ω → X → MvPolynomial (Fin n) ℝ),
    PolynomialLogitRep P q ρ ∧ ∀ ω x, (q ω x).totalDegree ≤ d

/-- **Random coefficient models are mixed polynomial logits of degree one** (Strzalecki, p. 146). -/
theorem claim_10_6_linear_polynomials {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {β : Ω → Fin n → ℝ} (hβ : Measurable β) {ρ : AttributeSCF X (Fin n → ℝ)}
    (h : RandomCoefficients P β ρ) {τ : AttributeSCF X S}
    (hτ : ∀ ξ x, τ.P ξ x = ρ.P (fun y => (ξ y : Fin n → ℝ)) x) :
    HasMixedPolynomialLogitOfDegree 1 τ := by
  have h1 := (claim_10_6_random_coefficients hβ ρ).1 h
  have he : ∀ (ω : Ω) (e : Fin n → ℝ), MvPolynomial.eval e
      (∑ i, MvPolynomial.C (β ω i) * MvPolynomial.X i) = β ω ⬝ᵥ e := fun ω e => by
    simp [dotProduct]
  refine ⟨Ω, inferInstance, P, fun ω _ => ∑ i, MvPolynomial.C (β ω i) * MvPolynomial.X i,
    ⟨h1.isProb, fun x e => ?_, fun ξ x => ?_⟩, fun ω _ => ?_⟩
  · simp only [he]
    exact h1.measurable x e
  · simp only [he]
    rw [hτ, h1.prob_eq]
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-! ### Approximation on finite sets of profiles -/

/-- **Interpolation**: for a finite set `A` of points of `ℝⁿ` and a point `a` there is a polynomial
that is one at `a` and zero at the other points of `A`. -/
theorem exists_interpolation (A : Finset (Fin n → ℝ)) (a : Fin n → ℝ) :
    ∃ q : MvPolynomial (Fin n) ℝ, MvPolynomial.eval a q = 1 ∧
      ∀ b ∈ A, b ≠ a → MvPolynomial.eval b q = 0 := by
  classical
  have h1 : ∀ b : Fin n → ℝ, ∃ q : MvPolynomial (Fin n) ℝ, MvPolynomial.eval a q = 1 ∧
      (b ≠ a → MvPolynomial.eval b q = 0) := fun b => by
    by_cases hb : b = a
    · exact ⟨1, by simp, fun h => absurd hb h⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      have hi' : a i - b i ≠ 0 := sub_ne_zero.2 (Ne.symm hi)
      refine ⟨MvPolynomial.C (a i - b i)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (b i)), ?_, ?_⟩
      · simp [inv_mul_cancel₀ hi']
      · intro _
        simp
  choose q hq hq' using h1
  refine ⟨∏ b ∈ A, q b, ?_, fun b hb hne => ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun b _ => hq b
  · rw [map_prod]
    exact Finset.prod_eq_zero hb (hq' b hne)

/-- **Every random utility is a pointwise limit of mixed polynomial logits** (Strzalecki, p. 146,
the result of McFadden and Train): for every finite set of profiles and every `δ > 0` some mixed
polynomial logit is within `δ` of `ρ` at these profiles. Compactness and continuity are not
needed. -/
theorem claim_10_6_mcfadden_train_pointwise {ρ : AttributeSCF X S} (h : HasAttributeRU ρ)
    (F : Finset (X → S)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : AttributeSCF X S, HasMixedPolynomialLogit τ ∧
      ∀ ξ ∈ F, ∀ x, |τ.P ξ x - ρ.P ξ x| < δ := by
  classical
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  rcases F.eq_empty_or_nonempty with rfl | ⟨ξ₀, -⟩
  · by_cases hX : Nonempty X
    · refine ⟨mixedAttributeLogit P (fun _ x (e : S) => MvPolynomial.eval (e : Fin n → ℝ)
        (0 : MvPolynomial (Fin n) ℝ)) fun _ _ => measurable_const,
        ⟨Ω, m, P, fun _ _ => 0, mixedAttributeLogit_rep P _ _⟩, by simp⟩
    · exact absurd (ρ.nonempty fun x => absurd ⟨x⟩ hX) hX
  have hX : Nonempty X := ρ.nonempty ξ₀
  let A : Finset S := F.biUnion fun ξ => Finset.univ.image ξ
  have hA : ∀ ξ ∈ F, ∀ x, ξ x ∈ A := fun ξ hξ x =>
    Finset.mem_biUnion.2 ⟨ξ, hξ, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  choose L hL hL' using fun a : S => exists_interpolation (A.image Subtype.val) (a : Fin n → ℝ)
  let q : ℕ → Ω → X → MvPolynomial (Fin n) ℝ := fun k ω x =>
    ∑ a ∈ A, MvPolynomial.C (k * U ω x a) * L a
  have hq : ∀ k ω x, ∀ e ∈ A, MvPolynomial.eval (e : Fin n → ℝ) (q k ω x) = k * U ω x e :=
    fun k ω x e he => by
      simp only [q, map_sum, map_mul, MvPolynomial.eval_C]
      rw [Finset.sum_eq_single_of_mem e he fun a ha hae => ?_, hL, mul_one]
      rw [hL' a e (Finset.mem_image_of_mem _ he) fun h => hae (Subtype.ext h.symm), mul_zero]
  have hm : ∀ k x (e : S), Measurable fun ω => MvPolynomial.eval (e : Fin n → ℝ) (q k ω x) :=
    fun k x e => by
      simp only [q, map_sum, map_mul, MvPolynomial.eval_C]
      exact Finset.measurable_fun_sum _ fun a _ =>
        ((h.measurable x a).const_mul (k : ℝ)).mul_const _
  let τ : ℕ → AttributeSCF X S := fun k => mixedAttributeLogit P _ (hm k)
  have hlim : ∀ ξ ∈ F, ∀ x, Tendsto (fun k => (τ k).P ξ x) atTop (𝓝 (ρ.P ξ x)) := fun ξ hξ x => by
    rw [h.prob_eq]
    refine tendsto_mixed_logit
      (u := fun (k : ℕ) ω y => MvPolynomial.eval (ξ y : Fin n → ℝ) (q k ω y))
      (fun k y => hm k y (ξ y)) (h.measurableSet ξ x) ?_
    filter_upwards [h.exists_best ξ] with ω ⟨z, h1, h2⟩
    refine ⟨z, h2 x, fun y hy => ?_⟩
    simp only [hq _ ω _ _ (hA ξ hξ _), ← mul_sub]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (h1 y hy))
  have hev : ∀ᶠ k in atTop, ∀ ξ ∈ F, ∀ x, |(τ k).P ξ x - ρ.P ξ x| < δ := by
    refine (Finset.eventually_all F).2 fun ξ hξ => eventually_all.2 fun x => ?_
    simpa [Real.dist_eq] using (hlim ξ hξ x).eventually (Metric.ball_mem_nhds _ hδ)
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨τ k, ⟨Ω, m, P, q k, mixedAttributeLogit_rep P _ (hm k)⟩, hk⟩

/-! ### Uniform approximation -/

/-- A polynomial as a continuous function on `S`. -/
noncomputable def polynomialMap (S : Set (Fin n → ℝ)) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(S, ℝ) :=
  MvPolynomial.aeval fun i =>
    ⟨fun s => (s : Fin n → ℝ) i, (continuous_apply i).comp continuous_subtype_val⟩

/-- The values of the continuous function. -/
theorem polynomialMap_apply (q : MvPolynomial (Fin n) ℝ) (s : S) :
    polynomialMap S q s = MvPolynomial.eval (s : Fin n → ℝ) q := by
  have h1 : (ContinuousMap.evalAlgHom ℝ ℝ s).comp (polynomialMap S) =
      MvPolynomial.aeval (s : Fin n → ℝ) := by
    ext i
    rw [AlgHom.comp_apply, polynomialMap, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h1 q

/-- **A countable family of polynomials is dense** in the continuous functions on a compact set, by
the theorem of Stone and Weierstrass. -/
theorem exists_dense_polynomials [CompactSpace S] : ∃ e : ℕ → MvPolynomial (Fin n) ℝ,
    ∀ f : S → ℝ, Continuous f → ∀ δ > 0, ∃ m, ∀ s : S,
      |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f s| < δ := by
  have h1 : (polynomialMap S).range.topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro s t hst
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h => hst (Subtype.ext h)
    refine ⟨_, ⟨polynomialMap S (MvPolynomial.X i), ⟨_, rfl⟩, rfl⟩, ?_⟩
    simpa [polynomialMap_apply] using hi
  have h2 : Dense (Set.range (polynomialMap S)) := fun f => by
    have h3 : f ∈ (polynomialMap S).range.topologicalClosure := by
      rw [h1]
      exact Algebra.mem_top
    exact h3
  obtain ⟨t, ht, htc, htd⟩ := h2.exists_countable_dense_subset
  obtain ⟨g, hg⟩ := htc.exists_eq_range htd.nonempty
  have h4 : ∀ m, ∃ q, polynomialMap S q = g m := fun m => ht (hg ▸ Set.mem_range_self m)
  choose e he using h4
  refine ⟨e, fun f hf δ hδ => ?_⟩
  obtain ⟨g', hg', hd⟩ := htd.exists_dist_lt ⟨f, hf⟩ hδ
  obtain ⟨m, rfl⟩ : g' ∈ Set.range g := hg ▸ hg'
  refine ⟨m, fun s => ?_⟩
  have h5 := (ContinuousMap.dist_apply_le_dist (f := g m) (g := ⟨f, hf⟩) s).trans_lt
    (by rwa [dist_comm])
  rwa [Real.dist_eq, ← he, polynomialMap_apply] at h5

/-- **A measurable choice of approximating polynomials**: a random continuous function on a compact
set is within one of a random polynomial, which depends measurably on `ω`. -/
theorem exists_random_polynomial [CompactSpace S] {Ω : Type*} [MeasurableSpace Ω] {f : Ω → S → ℝ}
    (hf : ∀ s, Measurable fun ω => f ω s) (hc : ∀ ω, Continuous (f ω)) :
    ∃ q : Ω → MvPolynomial (Fin n) ℝ,
      (∀ s : S, Measurable fun ω => MvPolynomial.eval (s : Fin n → ℝ) (q ω)) ∧
      ∀ ω (s : S), |MvPolynomial.eval (s : Fin n → ℝ) (q ω) - f ω s| ≤ 1 := by
  classical
  obtain ⟨e, he⟩ := exists_dense_polynomials (S := S)
  have h1 : ∀ ω, ∃ m, ∀ s : S, |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1 := fun ω => by
    obtain ⟨m, hm⟩ := he (f ω) (hc ω) 1 one_pos
    exact ⟨m, fun s => (hm s).le⟩
  have hcont : ∀ m ω, Continuous fun s : S =>
      |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| := fun m ω => by
    have h2 : Continuous fun s : S => MvPolynomial.eval (s : Fin n → ℝ) (e m) :=
      (polynomialMap S (e m)).continuous.congr fun s => polynomialMap_apply _ _
    exact (h2.sub (hc ω)).abs
  obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense S
  have h2 : ∀ m, MeasurableSet
      {ω | ∀ s : S, |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1} := fun m => by
    have h3 : {ω | ∀ s : S, |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1} =
        ⋂ s ∈ t, {ω | |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h s _ => h s, fun h s => ?_⟩
      have h4 : closure t ⊆ {s : S | |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1} :=
        closure_minimal h (isClosed_le (hcont m ω) continuous_const)
      exact h4 (htd s)
    rw [h3]
    exact MeasurableSet.biInter htc fun s _ =>
      measurableSet_le (continuous_abs.measurable.comp ((hf s).const_sub _)) measurable_const
  refine ⟨fun ω => e (Nat.find (h1 ω)), fun s => ?_, fun ω => Nat.find_spec (h1 ω)⟩
  exact (measurable_from_nat (f := fun m => MvPolynomial.eval (s : Fin n → ℝ) (e m))).comp
    (measurable_find h1 h2)

/-- **The theorem of McFadden and Train** (Strzalecki, p. 146): if the set `S` of attributes is
compact and the random utility function is continuous in the attributes, `ρ` is the limit of mixed
polynomial logits, uniformly in the profile of attributes. -/
theorem claim_10_6_mcfadden_train_uniform [CompactSpace S] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → X → S → ℝ} {ρ : AttributeSCF X S} (h : PureCharacteristics P U ρ)
    (hc : ∀ ω x, Continuous (U ω x)) : ∃ τ : ℕ → AttributeSCF X S,
      (∀ k, HasMixedPolynomialLogit (τ k)) ∧
        ∀ x, TendstoUniformly (fun k ξ => (τ k).P ξ x) (fun ξ => ρ.P ξ x) atTop := by
  classical
  have := h.isProb
  by_cases hE : Nonempty (X → S)
  swap
  · by_cases hX : Nonempty X
    · refine ⟨fun _ => mixedAttributeLogit P (fun _ x (e : S) => MvPolynomial.eval (e : Fin n → ℝ)
        (0 : MvPolynomial (Fin n) ℝ)) fun _ _ => measurable_const,
        fun _ => ⟨Ω, _, P, fun _ _ => 0, mixedAttributeLogit_rep P _ _⟩, fun x V hV => ?_⟩
      exact Eventually.of_forall fun k ξ => absurd ⟨ξ⟩ hE
    · exact absurd ⟨fun x => absurd ⟨x⟩ hX⟩ hE
  have hX : Nonempty X := ρ.nonempty hE.some
  choose q hqm hq using fun (k : ℕ) (x : X) => exists_random_polynomial
    (f := fun ω s => (k : ℝ) * U ω x s) (fun s => (h.measurable x s).const_mul _)
    fun ω => continuous_const.mul (hc ω x)
  let τ : ℕ → AttributeSCF X S := fun k => mixedAttributeLogit P
    (fun ω x (e : S) => MvPolynomial.eval (e : Fin n → ℝ) (q k x ω)) fun x e => hqm k x e
  refine ⟨τ, fun k => ⟨Ω, _, P, fun ω x => q k x ω, mixedAttributeLogit_rep P _ _⟩, fun x => ?_⟩
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro ξ
  have hdiff : ∀ ω y z, Tendsto (fun ζ : X → S => U ω z (ζ z) - U ω y (ζ y)) (𝓝 ξ)
      (𝓝 (U ω z (ξ z) - U ω y (ξ y))) := fun ω y z =>
    (((hc ω z).comp (continuous_apply z)).sub ((hc ω y).comp (continuous_apply y))).tendsto ξ
  -- the mixed logits
  have h1 : Tendsto (fun a : ℕ × (X → S) => (τ a.1).P a.2 x) (atTop ×ˢ 𝓝 ξ) (𝓝 (ρ.P ξ x)) := by
    rw [h.prob_eq]
    refine tendsto_mixed_logit
      (u := fun (a : ℕ × (X → S)) ω y => MvPolynomial.eval (a.2 y : Fin n → ℝ) (q a.1 y ω))
      (fun a y => hqm a.1 y (a.2 y)) (h.measurableSet ξ x) ?_
    filter_upwards [h.exists_best ξ] with ω ⟨z, h2, h3⟩
    refine ⟨z, h3 x, fun y hy => ?_⟩
    have h4 : Tendsto (fun a : ℕ × (X → S) => (a.1 : ℝ) * (U ω z (a.2 z) - U ω y (a.2 y)))
        (atTop ×ˢ 𝓝 ξ) atTop :=
      (tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_pos (sub_pos.2 (h2 y hy))
        ((hdiff ω y z).comp tendsto_snd)
    refine tendsto_atTop_mono (fun a => ?_) (tendsto_atTop_add_const_right _ (-2) h4)
    have h5 := abs_le.1 (hq a.1 z ω (a.2 z))
    have h6 := abs_le.1 (hq a.1 y ω (a.2 y))
    linarith [h5.1, h6.2]
  -- the random utility
  have h2 : Tendsto (fun a : ℕ × (X → S) => ρ.P a.2 x) (atTop ×ˢ 𝓝 ξ) (𝓝 (ρ.P ξ x)) := by
    refine Tendsto.comp (g := fun ζ : X → S => ρ.P ζ x) ?_ tendsto_snd
    simp only [h.prob_eq, ← integral_indicator_one (h.measurableSet _ x)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun ζ =>
        (measurable_const.indicator (h.measurableSet ζ x)).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => Eventually.of_forall fun ω => ?_) (integrable_const 1) ?_
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      simp
    · filter_upwards [h.exists_best ξ] with ω ⟨z, h3, h4⟩
      refine tendsto_const_nhds.congr' ?_
      have h5 : ∀ᶠ ζ in 𝓝 ξ, ∀ y, y ≠ z → U ω y (ζ y) < U ω z (ζ z) := by
        refine eventually_all.2 fun y => ?_
        by_cases hy : y = z
        · exact Eventually.of_forall fun ζ hne => absurd hy hne
        · filter_upwards [(hdiff ω y z).eventually (lt_mem_nhds (sub_pos.2 (h3 y hy)))]
            with ζ hζ _
          exact sub_pos.1 hζ
      filter_upwards [h5] with ζ hζ
      have h6 : ω ∈ argmaxEvent (fun ω y => U ω y (ζ y)) Finset.univ x ↔ x = z := by
        refine ⟨fun hx => ?_, ?_⟩
        · by_contra hne
          exact absurd (hx z (Finset.mem_univ z)) (not_le.2 (hζ x hne))
        · rintro rfl y _
          by_cases hy : y = x
          · rw [hy]
          · exact (hζ y hy).le
      by_cases hx : x = z
      · rw [Set.indicator_of_mem ((h4 x).2 hx), Set.indicator_of_mem (h6.2 hx)]
      · rw [Set.indicator_of_notMem fun hm => hx ((h4 x).1 hm),
          Set.indicator_of_notMem fun hm => hx (h6.1 hm)]
  exact (h2.prodMk_nhds h1).mono_right (nhds_le_uniformity _)

/-- Mixed polynomial logit probabilities are continuous in the attributes. -/
theorem HasMixedPolynomialLogit.continuous {ρ : AttributeSCF X S} (h : HasMixedPolynomialLogit ρ)
    (x : X) : Continuous fun ξ => ρ.P ξ x := by
  obtain ⟨Ω, m, P, q, h⟩ := h
  have := h.isProb
  simp only [h.prob_eq]
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun ξ => (integrable_softmax (fun y => h.measurable y (ξ y)) x).aestronglyMeasurable)
    (fun ξ => Eventually.of_forall fun ω => ?_) (integrable_const 1)
    (Eventually.of_forall fun ω => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg _ _ _)]
    exact softmax_le_one _ (Finset.mem_univ x)
  · have h1 : ∀ y, Continuous fun ξ : X → S => MvPolynomial.eval (ξ y : Fin n → ℝ) (q ω y) :=
      fun y => ((polynomialMap S (q ω y)).continuous.comp (continuous_apply y)).congr
        fun ξ => polynomialMap_apply _ _
    unfold softmax
    exact (h1 x).rexp.div (continuous_finsetSum _ fun y _ => (h1 y).rexp) fun ξ =>
      (softmax_den_pos (fun y => MvPolynomial.eval (ξ y : Fin n → ℝ) (q ω y))
        ⟨x, Finset.mem_univ x⟩).ne'

/-- **A uniform limit of mixed polynomial logits is continuous in the attributes.** So the
continuity assumption of the uniform theorem of McFadden and Train cannot be dropped, although the
text does not mention it (Strzalecki, p. 146). -/
theorem claim_10_6_uniform_limit_continuous {ρ : AttributeSCF X S} {τ : ℕ → AttributeSCF X S}
    (hτ : ∀ k, HasMixedPolynomialLogit (τ k)) {x : X}
    (h : TendstoUniformly (fun k ξ => (τ k).P ξ x) (fun ξ => ρ.P ξ x) atTop) :
    Continuous fun ξ => ρ.P ξ x :=
  h.continuous (Frequently.of_forall fun k => (hτ k).continuous x)

/-! ### Two examples of random utility -/

/-- Good `0` is chosen if its attributes are in `G`, and good `1` otherwise. -/
noncomputable def thresholdDemand (G : Set S) : AttributeSCF (Fin 2) S := by
  classical
  exact
    { P := fun ξ x => if x = 0 then (if ξ 0 ∈ G then 1 else 0) else (if ξ 0 ∈ G then 0 else 1)
      nonneg := fun ξ x => by split_ifs <;> norm_num
      sum_eq_one := fun ξ => by
        rw [Fin.sum_univ_two]
        by_cases h : ξ 0 ∈ G <;> simp [h] }

open Classical in
/-- The demand for good `0`. -/
theorem thresholdDemand_apply_zero (G : Set S) (ξ : Fin 2 → S) :
    (thresholdDemand G).P ξ 0 = if ξ 0 ∈ G then 1 else 0 := by
  simp [thresholdDemand]

/-- This demand comes from a deterministic utility: good `1` has utility one, and good `0` has
utility two if its attributes are in `G` and zero otherwise. -/
theorem thresholdDemand_hasAttributeRU (G : Set S) : HasAttributeRU (thresholdDemand G) := by
  classical
  let U : Unit → Fin 2 → S → ℝ := fun _ x e => if x = 0 then (if e ∈ G then 2 else 0) else 1
  refine ⟨Unit, inferInstance, Measure.dirac (), U, inferInstance,
    fun _ _ => measurable_of_countable _, fun ξ => ?_, fun ξ x => ?_⟩
  · refine Eventually.of_forall fun _ x y hxy => ?_
    by_cases h : ξ 0 ∈ G <;> fin_cases x <;> fin_cases y <;> simp [U, h] at hxy ⊢
  · have h1 : (Measure.dirac ()).real (argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x) =
        if () ∈ argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x then 1 else 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
      by_cases h : () ∈ argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x <;> simp [h]
    rw [h1]
    by_cases h : ξ 0 ∈ G <;> fin_cases x <;>
      simp [thresholdDemand, U, h, argmaxEvent, Fin.forall_fin_two]

/-- **The uniform theorem needs continuity**: on the compact set `[0, 1]` there is a random utility
that is not a uniform limit of mixed polynomial logits. Good `0` is chosen if and only if its
attribute is positive. -/
theorem claim_10_6_uniform_needs_continuity : ∃ (S : Set (Fin 1 → ℝ)) (ρ : AttributeSCF (Fin 2) S),
    IsCompact S ∧ HasAttributeRU ρ ∧ ∀ τ : ℕ → AttributeSCF (Fin 2) S,
      (∀ k, HasMixedPolynomialLogit (τ k)) →
        ¬ TendstoUniformly (fun k ξ => (τ k).P ξ 0) (fun ξ => ρ.P ξ 0) atTop := by
  classical
  let e : (t : ℝ) → t ∈ Set.Icc (0 : ℝ) 1 → Set.Icc (0 : Fin 1 → ℝ) 1 := fun t ht =>
    ⟨fun _ => t, fun _ => ht.1, fun _ => ht.2⟩
  let G : Set (Set.Icc (0 : Fin 1 → ℝ) 1) := {a | 0 < (a : Fin 1 → ℝ) 0}
  refine ⟨Set.Icc 0 1, thresholdDemand G, isCompact_Icc, thresholdDemand_hasAttributeRU G,
    fun τ hτ h => ?_⟩
  have hc := claim_10_6_uniform_limit_continuous hτ h
  have hmem : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)])⟩
  have h1 : Tendsto (fun k : ℕ => fun _ : Fin 2 => e _ (hmem k)) atTop
      (𝓝 fun _ => e 0 ⟨le_rfl, zero_le_one⟩) :=
    tendsto_pi_nhds.2 fun _ => tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun _ =>
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (hc.tendsto _).comp h1
  have h3 : (fun ξ => (thresholdDemand G).P ξ 0) ∘
      (fun k : ℕ => fun _ : Fin 2 => e _ (hmem k)) = fun _ => 1 := by
    funext k
    have h4 : e _ (hmem k) ∈ G := by
      change (0 : ℝ) < 1 / ((k : ℝ) + 1)
      positivity
    exact (thresholdDemand_apply_zero G _).trans (ite_eq_left h4)
  have h5 : (thresholdDemand G).P (fun _ => e 0 ⟨le_rfl, zero_le_one⟩) 0 = 0 := by
    have h4 : e 0 ⟨le_rfl, zero_le_one⟩ ∉ G := fun h6 => lt_irrefl (0 : ℝ) h6
    exact (thresholdDemand_apply_zero G _).trans (ite_eq_right h4)
  rw [h3, h5] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- **An instance of the uniform theorem**: good `0` has a standard normal utility `ω`, and the
utility of good `1` is its attribute, a number between zero and one. All conditions of
`claim_10_6_mcfadden_train_uniform` hold. -/
theorem claim_10_6_mcfadden_train_instance :
    ∃ ρ : AttributeSCF (Fin 2) (Set.Icc (0 : Fin 1 → ℝ) 1),
      PureCharacteristics (gaussianReal 0 1)
        (fun ω (x : Fin 2) (e : Set.Icc (0 : Fin 1 → ℝ) 1) => if x = 0 then ω else e.1 0) ρ ∧
      CompactSpace (Set.Icc (0 : Fin 1 → ℝ) 1) ∧ ∀ (ω : ℝ) (x : Fin 2), Continuous
        fun e : Set.Icc (0 : Fin 1 → ℝ) 1 => if x = 0 then ω else (e : Fin 1 → ℝ) 0 := by
  have hna : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let U : ℝ → Fin 2 → Set.Icc (0 : Fin 1 → ℝ) 1 → ℝ :=
    fun ω x e => if x = 0 then ω else (e : Fin 1 → ℝ) 0
  have h0 : ∀ ξ : Fin 2 → Set.Icc (0 : Fin 1 → ℝ) 1,
      argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ 0 = Set.Ici ((ξ 1 : Fin 1 → ℝ) 0) :=
    fun ξ => by
      ext ω
      simp [U, argmaxEvent, Fin.forall_fin_two]
  have h1 : ∀ ξ : Fin 2 → Set.Icc (0 : Fin 1 → ℝ) 1,
      argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ 1 = Set.Iic ((ξ 1 : Fin 1 → ℝ) 0) :=
    fun ξ => by
      ext ω
      simp [U, argmaxEvent, Fin.forall_fin_two]
  refine ⟨⟨fun ξ x => (gaussianReal 0 1).real (argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x),
    fun _ _ => measureReal_nonneg, fun ξ => ?_⟩, ⟨inferInstance, fun x e => ?_, fun ξ => ?_,
      fun _ _ => rfl⟩, isCompact_iff_compactSpace.1 isCompact_Icc, fun ω x => ?_⟩
  · rw [Fin.sum_univ_two, h0, h1, measureReal_congr Iio_ae_eq_Iic.symm, ← Set.compl_Ici,
      probReal_compl_eq_one_sub measurableSet_Ici]
    ring
  · by_cases hx : x = 0
    · simpa [hx] using measurable_id'
    · simp [hx]
  · have h2 : ∀ᵐ ω ∂(gaussianReal 0 1), ω ≠ (ξ 1 : Fin 1 → ℝ) 0 :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton ((ξ 1 : Fin 1 → ℝ) 0))
    filter_upwards [h2] with ω hω x y hxy
    fin_cases x <;> fin_cases y <;> simp [hω, hω.symm] at hxy ⊢
  · by_cases hx : x = 0
    · simpa [hx] using continuous_const
    · simp only [hx, ↓reduceIte]
      exact (continuous_apply (0 : Fin 1)).comp continuous_subtype_val

/-! ### Bounded degrees -/

/-- The attributes `0, 1, …, d + 1` on the real line. -/
def integerAttributes (d : ℕ) : Set (Fin 1 → ℝ) := {e | ∃ i : ℕ, i ≤ d + 1 ∧ e = fun _ => (i : ℝ)}

/-- The set of attributes is finite. -/
theorem integerAttributes_finite (d : ℕ) : (integerAttributes d).Finite := by
  refine ((Finset.range (d + 2)).finite_toSet.image
    fun i : ℕ => fun _ : Fin 1 => (i : ℝ)).subset ?_
  rintro e ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), rfl⟩

/-- The attribute `i`. -/
def integerAttribute (d : ℕ) (i : ℕ) (hi : i ≤ d + 1) : integerAttributes d :=
  ⟨fun _ => (i : ℝ), i, hi, rfl⟩

/-- **A polynomial of degree at most `d` cannot alternate in sign** at the `d + 2` points
`0, 1, …, d + 1`. -/
theorem not_alternating {d : ℕ} (g : Polynomial ℝ) (hg : g.natDegree ≤ d) :
    ¬ ∀ i ≤ d + 1, 0 < (-1 : ℝ) ^ (d + 1 - i) * g.eval (i : ℝ) := by
  intro h
  have h1 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hg)) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  have h2 : 0 < ∑ k ∈ Finset.range (d.succ + 1),
      ((-1 : ℤ) ^ (d.succ - k) * (d.succ.choose k : ℤ)) • g.eval ((0 : ℝ) + k • (1 : ℝ)) := by
    refine Finset.sum_pos (fun k hk => ?_) ⟨0, by simp⟩
    have hk' : k ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h3 := mul_pos (h k hk') (Nat.cast_pos (α := ℝ).2 (Nat.choose_pos hk'))
    rw [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul]
    push_cast
    refine h3.trans_eq ?_
    rw [Nat.succ_eq_add_one]
    ring
  exact h2.ne' h1

/-- **The degree of the polynomials cannot be bounded** (Strzalecki, p. 146, the result of Chang,
Narita and Saito): for every `d` there are a finite set `S` of attributes and a random utility for
two goods, even a deterministic one, such that every mixed polynomial logit with polynomials of
degree at most `d` differs from it by at least `1 / (2 (d + 2))` at some profile. -/
theorem claim_10_6_bounded_degree (d : ℕ) : ∃ (S : Set (Fin 1 → ℝ)) (ρ : AttributeSCF (Fin 2) S),
    S.Finite ∧ HasAttributeRU ρ ∧ ∀ τ : AttributeSCF (Fin 2) S,
      HasMixedPolynomialLogitOfDegree d τ →
        ∃ ξ x, 1 / (2 * ((d : ℝ) + 2)) ≤ |τ.P ξ x - ρ.P ξ x| := by
  classical
  -- good `0` has utility `2` if `d + 1 - e` is even and `0` otherwise, good `1` has utility `1`
  let G : Set (integerAttributes d) := {e | ∃ i : ℕ, i ≤ d + 1 ∧ Even (d + 1 - i) ∧
    (e : Fin 1 → ℝ) = fun _ => (i : ℝ)}
  let ρ : AttributeSCF (Fin 2) (integerAttributes d) := thresholdDemand G
  refine ⟨integerAttributes d, ρ, integerAttributes_finite d,
    thresholdDemand_hasAttributeRU G, fun τ ⟨Ω, m, P, q, hτ, hdeg⟩ => ?_⟩
  have := hτ.isProb
  by_contra hcon
  push Not at hcon
  set δ : ℝ := 1 / (2 * ((d : ℝ) + 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  let prof : (i : ℕ) → i ≤ d + 1 → Fin 2 → integerAttributes d := fun i hi x =>
    if x = 0 then integerAttribute d i hi else integerAttribute d 0 (Nat.zero_le _)
  -- the difference of the two utilities as a polynomial in the first attribute
  let g : Ω → Polynomial ℝ := fun ω => MvPolynomial.aeval (fun _ => Polynomial.X) (q ω 0) -
    Polynomial.C (MvPolynomial.eval (fun _ => (0 : ℝ)) (q ω 1))
  have hgd : ∀ ω, (g ω).natDegree ≤ d := fun ω => by
    refine (Polynomial.natDegree_sub_C (p := _) (a := _)).trans_le ?_
    have h1 := MvPolynomial.aeval_natDegree_le (q ω 0) (hdeg ω 0)
      (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ)) (n := 1) fun _ => Polynomial.natDegree_X_le
    simpa using h1
  have hge : ∀ ω (t : ℝ), (g ω).eval t = MvPolynomial.eval (fun _ => t) (q ω 0) -
      MvPolynomial.eval (fun _ => (0 : ℝ)) (q ω 1) := fun ω t => by
    have h1 : (Polynomial.evalRingHom t).comp
        (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ))).toRingHom =
          MvPolynomial.eval fun _ => t := by
      ext <;> simp
    have h2 := RingHom.congr_fun h1 (q ω 0)
    simp only [g, Polynomial.eval_sub, Polynomial.eval_C]
    exact congrArg (· - _) h2
  -- the bad events
  let bad : ℕ → Set Ω := fun i => {ω | (-1 : ℝ) ^ (d + 1 - i) * (g ω).eval (i : ℝ) ≤ 0}
  have hbad : ∀ i (hi : i ≤ d + 1), P.real (bad i) < 2 * δ := fun i hi => by
    -- the good that `ρ` does not choose at this profile
    have hG : integerAttribute d i hi ∈ G ↔ Even (d + 1 - i) := by
      constructor
      · rintro ⟨j, -, hj, he⟩
        have h1 : (i : ℝ) = j := congrFun he 0
        rwa [Nat.cast_injective h1]
      · exact fun h => ⟨i, hi, h, rfl⟩
    have hlog : ∀ ω, (fun y => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y)) 0 -
        (fun y => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y)) 1 = (g ω).eval (i : ℝ) :=
      fun ω => by
        rw [hge]
        simp [prof, integerAttribute]
    obtain ⟨x, hx0, hxb⟩ : ∃ x : Fin 2, ρ.P (prof i hi) x = 0 ∧ ∀ ω ∈ bad i, 1 / 2 ≤
        softmax (fun y => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y)) Finset.univ x := by
      have hhalf : ∀ (u : Fin 2 → ℝ) (x : Fin 2), (∀ y, u y ≤ u x) →
          1 / 2 ≤ softmax u Finset.univ x := fun u x hu => by
        rw [softmax, div_le_div_iff₀ two_pos (softmax_den_pos u ⟨x, Finset.mem_univ x⟩), one_mul]
        have h1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => Real.exp_le_exp.2 (hu y)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        push_cast at h1
        linarith
      by_cases he : Even (d + 1 - i)
      · refine ⟨1, by simp [ρ, thresholdDemand, prof, hG, he], fun ω hω => hhalf _ _ fun y => ?_⟩
        have h1 : (-1 : ℝ) ^ (d + 1 - i) * (g ω).eval (i : ℝ) ≤ 0 := hω
        rw [he.neg_one_pow, one_mul, ← hlog ω] at h1
        fin_cases y
        · exact sub_nonpos.1 h1
        · exact le_rfl
      · refine ⟨0, by simp [ρ, thresholdDemand, prof, hG, he], fun ω hω => hhalf _ _ fun y => ?_⟩
        have h1 : (-1 : ℝ) ^ (d + 1 - i) * (g ω).eval (i : ℝ) ≤ 0 := hω
        rw [(Nat.not_even_iff_odd.1 he).neg_one_pow, neg_one_mul, neg_nonpos, ← hlog ω] at h1
        fin_cases y
        · exact le_rfl
        · exact sub_nonneg.1 h1
    have h1 := hcon (prof i hi) x
    rw [hx0, sub_zero, abs_of_nonneg (τ.nonneg _ _), hτ.prob_eq] at h1
    have hmeas : ∀ y, Measurable fun ω => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y) :=
      fun y => hτ.measurable y _
    have hbm : MeasurableSet (bad i) := by
      simp only [bad, ← hlog]
      exact measurableSet_le (((hmeas 0).sub (hmeas 1)).const_mul _) measurable_const
    have h2 : 1 / 2 * P.real (bad i) ≤ ∫ ω, softmax
        (fun y => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y)) Finset.univ x ∂P := by
      have h3 : ∫ ω, (bad i).indicator (fun _ => (1 / 2 : ℝ)) ω ∂P = 1 / 2 * P.real (bad i) := by
        rw [integral_indicator_const _ hbm, smul_eq_mul, mul_comm]
      rw [← h3]
      refine integral_mono ((integrable_const _).indicator hbm) (integrable_softmax hmeas x)
        fun ω => ?_
      by_cases hω : ω ∈ bad i
      · rw [Set.indicator_of_mem hω]
        exact hxb ω hω
      · rw [Set.indicator_of_notMem hω]
        exact softmax_nonneg _ _ _
    linarith
  -- some `ω` avoids all bad events
  have hunion : P.real (⋃ i ∈ Finset.range (d + 2), bad i) < 1 := by
    refine (measureReal_biUnion_finset_le _ _).trans_lt ?_
    refine (Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun i hi =>
      hbad i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
    push_cast
    field_simp
    ring
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ ⋃ i ∈ Finset.range (d + 2), bad i := by
    by_contra hall
    push Not at hall
    rw [Set.eq_univ_of_forall hall, probReal_univ] at hunion
    exact lt_irrefl _ hunion
  refine not_alternating (g ω) (hgd ω) fun i hi => ?_
  by_contra hle
  exact hω (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    (not_lt.1 hle))

end Strzalecki.DiscreteChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Endogenous prices and instrumental variables

Strzalecki, *Stochastic Choice Theory*, Section 10.7 (pp. 148-149).

* The inversion (10.2) of the logit market shares, with an outside good `o`.
* The naive regression. If prices are `p = π + η` and mean utilities `δ = b - π`, the text says that
  the regression of `δ` on `p` gives a zero price effect. The slope is
  `-Var π / (Var π + Var η)`, which is not zero if `Var π > 0`. It lies between the true value `-1`
  and zero, so the price effect is underestimated. The shock `π` is written `m` in the code.
* Instrumental variables, in the population version: validity `E[η | z] = 0` gives a zero
  covariance, and the coefficients are identified by the zero covariances if and only if the
  covariance matrix of regressors and instruments has a trivial kernel. With one price this is
  relevance.
-/

namespace Strzalecki.DiscreteChoice

open MeasureTheory ProbabilityTheory Strzalecki.LogitMixtures

/-! ### Inversion of the logit shares -/

variable {X : Type*} [Fintype X]

/-- **The inversion of the logit** (Strzalecki, (10.2), p. 148): if the mean utility of the outside
good `o` is normalised to zero, the mean utilities are the log ratios of the market shares. -/
theorem claim_10_7_logit_inversion {δ s : X → ℝ} {o : X} (h0 : δ o = 0)
    (hs : ∀ x, s x = softmax δ Finset.univ x) (x : X) :
    δ x = Real.log (s x) - Real.log (s o) := by
  have hd := (softmax_den_pos δ ⟨x, Finset.mem_univ x⟩).ne'
  rw [hs, hs, softmax, softmax, Real.log_div (Real.exp_pos _).ne' hd,
    Real.log_div (Real.exp_pos _).ne' hd, Real.log_exp, Real.log_exp, h0]
  ring

/-- **All positive market shares can be inverted**: the log ratios of positive shares generate these
shares in the logit model. -/
theorem claim_10_7_logit_inversion_onto {s : X → ℝ} (hs : ∀ x, 0 < s x) (h1 : ∑ x, s x = 1)
    (o x : X) : softmax (fun y => Real.log (s y) - Real.log (s o)) Finset.univ x = s x := by
  have h2 : ∀ y, Real.exp (Real.log (s y) - Real.log (s o)) = s y / s o := fun y => by
    rw [Real.exp_sub, Real.exp_log (hs y), Real.exp_log (hs o)]
  simp only [softmax, h2]
  rw [← Finset.sum_div, h1, div_div_div_cancel_right₀ (hs o).ne', div_one]

/-! ### The naive regression -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The population coefficient of the regression of `d` on `p` and a constant. -/
noncomputable def regressionSlope (P : Measure Ω) (d p : Ω → ℝ) : ℝ := cov[d, p; P] / Var[p; P]

/-- The variance of the residual for the coefficient `b`. -/
theorem variance_residual [IsProbabilityMeasure P] {d p : Ω → ℝ} (hd : MemLp d 2 P)
    (hp : MemLp p 2 P) (b : ℝ) :
    Var[d - b • p; P] = Var[d; P] - 2 * b * cov[d, p; P] + b ^ 2 * Var[p; P] := by
  rw [variance_sub hd (hp.const_smul b), covariance_smul_right, variance_smul]
  ring

/-- **The regression coefficient minimises the variance of the residual**. -/
theorem regressionSlope_optimal [IsProbabilityMeasure P] {d p : Ω → ℝ} (hd : MemLp d 2 P)
    (hp : MemLp p 2 P) (hv : 0 < Var[p; P]) (b : ℝ) :
    Var[d - regressionSlope P d p • p; P] ≤ Var[d - b • p; P] := by
  rw [variance_residual hd hp, variance_residual hd hp]
  have h1 : regressionSlope P d p * Var[p; P] = cov[d, p; P] := div_mul_cancel₀ _ hv.ne'
  rw [← h1]
  nlinarith [mul_nonneg hv.le (sq_nonneg (b - regressionSlope P d p))]

/-- **The naive regression of the inverted shares on prices** (Strzalecki, p. 148, corrected): if
firms raise prices by the full demand shock, `p = m + η` and `δ = b - m` with a constant `b` and
independent `m` and `η`, the coefficient of the price is `-Var m / (Var m + Var η)`. -/
theorem claim_10_7_naive_regression [IsProbabilityMeasure P] {m η : Ω → ℝ} (hm : MemLp m 2 P)
    (hη : MemLp η 2 P) (hi : IndepFun m η P) (b : ℝ) :
    regressionSlope P (fun ω => b - m ω) (m + η) = -Var[m; P] / (Var[m; P] + Var[η; P]) := by
  have hc := hi.covariance_eq_zero hm hη
  have h1 : cov[fun ω => b - m ω, m + η; P] = -Var[m; P] := by
    rw [covariance_const_sub_left (hm.integrable (by norm_num)), covariance_add_right hm hm hη, hc,
      covariance_self hm.aemeasurable, add_zero]
  rw [regressionSlope, h1, variance_add hm hη, hc, mul_zero, add_zero]

/-- **The price effect is underestimated but not zero**: the coefficient lies strictly between the
true value `-1` and zero. -/
theorem claim_10_7_naive_regression_bias [IsProbabilityMeasure P] {m η : Ω → ℝ} (hm : MemLp m 2 P)
    (hη : MemLp η 2 P) (hi : IndepFun m η P) (b : ℝ) (h1 : 0 < Var[m; P]) (h2 : 0 < Var[η; P]) :
    -1 < regressionSlope P (fun ω => b - m ω) (m + η) ∧
      regressionSlope P (fun ω => b - m ω) (m + η) < 0 := by
  rw [claim_10_7_naive_regression hm hη hi]
  have h3 := add_pos h1 h2
  exact ⟨by rw [lt_div_iff₀ h3]; linarith, div_neg_of_neg_of_pos (neg_neg_of_pos h1) h3⟩

/-- **The naive regression does not give a zero price effect** (Strzalecki, p. 148): with
independent standard normal `m` and `η` the coefficient of the price is `-1/2`. -/
theorem claim_10_7_naive_regression_printed_false : ∃ (P : Measure (ℝ × ℝ)) (m η : ℝ × ℝ → ℝ),
    IsProbabilityMeasure P ∧ MemLp m 2 P ∧ MemLp η 2 P ∧ IndepFun m η P ∧
      ∀ b : ℝ, regressionSlope P (fun ω => b - m ω) (m + η) = -1 / 2 := by
  have h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving measurePreserving_snd
  have h3 : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := indepFun_prod measurable_id measurable_id
  have h4 : Var[(Prod.fst : ℝ × ℝ → ℝ); (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    have h := variance_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) (X := id)
      (Y := Prod.fst) aemeasurable_id measurable_fst.aemeasurable
    rw [measurePreserving_fst.map_eq, variance_id_gaussianReal] at h
    simpa using h.symm
  have h5 : Var[(Prod.snd : ℝ × ℝ → ℝ); (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    have h := variance_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) (X := id)
      (Y := Prod.snd) aemeasurable_id measurable_snd.aemeasurable
    rw [measurePreserving_snd.map_eq, variance_id_gaussianReal] at h
    simpa using h.symm
  refine ⟨_, Prod.fst, Prod.snd, inferInstance, h1, h2, h3, fun b => ?_⟩
  rw [claim_10_7_naive_regression h1 h2 h3, h4, h5]
  norm_num

/-! ### Instrumental variables -/

/-- **A valid instrument is uncorrelated with the demand shock** (Strzalecki, p. 149):
`E[η | z] = 0` gives `cov(η, z) = 0`. -/
theorem claim_10_7_valid_instrument [IsProbabilityMeasure P] {η z : Ω → ℝ} (hη : MemLp η 2 P)
    (hz : MemLp z 2 P) (hzm : Measurable z)
    (h : P[η | MeasurableSpace.comap z inferInstance] =ᵐ[P] 0) : cov[η, z; P] = 0 := by
  have hle : MeasurableSpace.comap z inferInstance ≤ ‹MeasurableSpace Ω› := hzm.comap_le
  have h1 : ∫ ω, η ω ∂P = 0 := by
    rw [← integral_condExp hle, integral_congr_ae h]
    simp
  have h2 : ∫ ω, (z * η) ω ∂P = 0 := by
    rw [← integral_condExp hle]
    have h3 := condExp_mul_of_stronglyMeasurable_left
      (comap_measurable (m := inferInstance) z).stronglyMeasurable (hz.integrable_mul hη)
      (hη.integrable (by norm_num))
    rw [integral_congr_ae h3]
    have h4 : (z * P[η | MeasurableSpace.comap z inferInstance]) =ᵐ[P] 0 := by
      filter_upwards [h] with ω hω
      rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae h4]
    simp
  rw [covariance_comm, covariance_eq_sub hz hη, h1, h2, mul_zero, sub_zero]

/-- **Instrumental variables identify the coefficients** (Strzalecki, p. 149): let
`δ = ∑ i, θ i * w i + η`, where the regressors `w` contain the price and the other attributes, and
let the instruments `z` be uncorrelated with `η`. Then `θ` is the only vector of coefficients for
which the imputed shocks are uncorrelated with the instruments if and only if the covariance matrix
of the regressors and the instruments has a trivial kernel. -/
theorem claim_10_7_instrumental_variables [IsProbabilityMeasure P] {I J : Type*} [Fintype I]
    {w : I → Ω → ℝ} {z : J → Ω → ℝ} {η : Ω → ℝ} (θ : I → ℝ) (hw : ∀ i, MemLp (w i) 2 P)
    (hz : ∀ j, MemLp (z j) 2 P) (hη : MemLp η 2 P) (hv : ∀ j, cov[η, z j; P] = 0) :
    (∀ θ' : I → ℝ, (∀ j, cov[(∑ i, θ i • w i + η) - ∑ i, θ' i • w i, z j; P] = 0) → θ' = θ) ↔
      ∀ c : I → ℝ, (∀ j, ∑ i, c i * cov[w i, z j; P] = 0) → c = 0 := by
  have hs : ∀ c : I → ℝ, MemLp (∑ i, c i • w i) 2 P := fun c =>
    memLp_finsetSum' _ fun i _ => (hw i).const_smul (c i)
  have hc : ∀ (c : I → ℝ) j, cov[∑ i, c i • w i, z j; P] = ∑ i, c i * cov[w i, z j; P] :=
    fun c j => by
      rw [covariance_sum_left (fun i => (hw i).const_smul (c i)) (hz j)]
      exact Finset.sum_congr rfl fun i _ => covariance_smul_left _
  have hd : ∀ (θ' : I → ℝ) j, cov[(∑ i, θ i • w i + η) - ∑ i, θ' i • w i, z j; P] =
      ∑ i, (θ i - θ' i) * cov[w i, z j; P] := fun θ' j => by
    rw [covariance_sub_left ((hs θ).add hη) (hs θ') (hz j), covariance_add_left (hs θ) hη (hz j),
      hv, add_zero, hc, hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hd]
  constructor
  · intro h c h1
    have h2 := h (θ - c) fun j => by simpa using h1 j
    simpa using h2
  · intro h θ' h1
    exact (sub_eq_zero.1 (h (θ - θ') h1)).symm

/-- **One price and one instrument** (Strzalecki, p. 149): with `δ = -a * p + η` and a valid
instrument the coefficient is identified if and only if the instrument is correlated with the price.
It is then the ratio of the covariances. -/
theorem claim_10_7_instrument_relevance [IsProbabilityMeasure P] {p z η : Ω → ℝ} (a : ℝ)
    (hp : MemLp p 2 P) (hz : MemLp z 2 P) (hη : MemLp η 2 P) (hv : cov[η, z; P] = 0) :
    ((∀ a' : ℝ, cov[((-a) • p + η) - (-a') • p, z; P] = 0 → a' = a) ↔ cov[p, z; P] ≠ 0) ∧
      (cov[p, z; P] ≠ 0 → a = -(cov[(-a) • p + η, z; P] / cov[p, z; P])) := by
  have h1 : cov[(-a) • p + η, z; P] = -a * cov[p, z; P] := by
    rw [covariance_add_left (hp.const_smul _) hη hz, hv, add_zero, covariance_smul_left]
  have h2 : ∀ a' : ℝ, cov[((-a) • p + η) - (-a') • p, z; P] = (a' - a) * cov[p, z; P] :=
    fun a' => by
    rw [covariance_sub_left ((hp.const_smul _).add hη) (hp.const_smul _) hz, h1,
      covariance_smul_left]
    ring
  refine ⟨⟨fun h h0 => ?_, fun h a' h3 => ?_⟩, fun h => ?_⟩
  · have h4 := h (a + 1) (by rw [h2, h0, mul_zero])
    linarith
  · rw [h2] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h)
  · rw [h1, mul_div_cancel_right₀ _ h, neg_neg]

/-- **A cost shock is a valid and relevant instrument** (Strzalecki, p. 149): if the price is
`p = z + η` with a cost shock `z` that is independent of the demand shock `η`, the coefficient of
the price is identified although the price is correlated with `η`. -/
theorem claim_10_7_cost_shock [IsProbabilityMeasure P] {z η : Ω → ℝ} (a : ℝ) (hz : MemLp z 2 P)
    (hη : MemLp η 2 P) (hi : IndepFun η z P) (h0 : 0 < Var[z; P]) (a' : ℝ)
    (h : cov[((-a) • (z + η) + η) - (-a') • (z + η), z; P] = 0) : a' = a := by
  have hv := hi.covariance_eq_zero hη hz
  refine ((claim_10_7_instrument_relevance a (hz.add hη) hz hη hv).1.2 ?_) a' h
  rw [covariance_add_left hz hη hz, hv, add_zero, covariance_self hz.aemeasurable]
  exact h0.ne'

end Strzalecki.DiscreteChoice

set_option linter.style.longLine false
#print axioms Strzalecki.DiscreteChoice.AttributeSCF
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.mk
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.P
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.nonneg
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.sum_eq_one
#print axioms Strzalecki.DiscreteChoice.DemandSystem
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.le_one
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.add_le_one
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.nonempty
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.ext_P
#print axioms Strzalecki.DiscreteChoice.attributeMenu
#print axioms Strzalecki.DiscreteChoice.mem_attributeMenu
#print axioms Strzalecki.DiscreteChoice.attributeMenu_injective
#print axioms Strzalecki.DiscreteChoice.claim_10_1_menu_form
#print axioms Strzalecki.DiscreteChoice.LabelFree
#print axioms Strzalecki.DiscreteChoice.LabelFreePrinted
#print axioms Strzalecki.DiscreteChoice.claim_10_1_footnote_2_printed_false
#print axioms Strzalecki.DiscreteChoice.claim_10_1_identical_attributes
#print axioms Strzalecki.DiscreteChoice.claim_10_1_brands
#print axioms Strzalecki.DiscreteChoice.IARURep
#print axioms Strzalecki.DiscreteChoice.IARURep.mk
#print axioms Strzalecki.DiscreteChoice.IARURep.isProb
#print axioms Strzalecki.DiscreteChoice.IARURep.measurable
#print axioms Strzalecki.DiscreteChoice.IARURep.smooth
#print axioms Strzalecki.DiscreteChoice.IARURep.prob_eq
#print axioms Strzalecki.DiscreteChoice.HasIARU
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.mk
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.isProb
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.measurable
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.smooth
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.prob_eq
#print axioms Strzalecki.DiscreteChoice.HasSimpleIARU
#print axioms Strzalecki.DiscreteChoice.claim_10_2_simple_is_iaru
#print axioms Strzalecki.DiscreteChoice.simpleDemand
#print axioms Strzalecki.DiscreteChoice.simpleDemand_rep
#print axioms Strzalecki.DiscreteChoice.claim_10_2_intermediate
#print axioms Strzalecki.DiscreteChoice.IARURep.exists_aru
#print axioms Strzalecki.DiscreteChoice.claim_10_2_footnote_4
#print axioms Strzalecki.DiscreteChoice.logitDemand
#print axioms Strzalecki.DiscreteChoice.claim_10_2_logit
#print axioms Strzalecki.DiscreteChoice.logitDemand_hasSimpleIARU
#print axioms Strzalecki.DiscreteChoice.claim_10_2_conditional_logit
#print axioms Strzalecki.DiscreteChoice.claim_10_2_mother_logit
#print axioms Strzalecki.DiscreteChoice.hasDerivAt_update_comp
#print axioms Strzalecki.DiscreteChoice.mixedPartial_cons_eq
#print axioms Strzalecki.DiscreteChoice.contDiff_mixedPartial
#print axioms Strzalecki.DiscreteChoice.hasDerivAt_mixedPartial
#print axioms Strzalecki.DiscreteChoice.mixedPartial_update
#print axioms Strzalecki.DiscreteChoice.mixedPartial_sub
#print axioms Strzalecki.DiscreteChoice.mixedPartial_linear
#print axioms Strzalecki.DiscreteChoice.TranslationInvariance
#print axioms Strzalecki.DiscreteChoice.ZeroLimitDemand
#print axioms Strzalecki.DiscreteChoice.FullLimitDemand
#print axioms Strzalecki.DiscreteChoice.sharePartial
#print axioms Strzalecki.DiscreteChoice.SymmetricPartials
#print axioms Strzalecki.DiscreteChoice.GrossSubstitutes
#print axioms Strzalecki.DiscreteChoice.AlternatingSigns
#print axioms Strzalecki.DiscreteChoice.WeakGrossSubstitutes
#print axioms Strzalecki.DiscreteChoice.WeakAlternatingSigns
#print axioms Strzalecki.DiscreteChoice.jacobianForm
#print axioms Strzalecki.DiscreteChoice.PosSemidefJacobian
#print axioms Strzalecki.DiscreteChoice.PosDefJacobian
#print axioms Strzalecki.DiscreteChoice.CyclicMonotonicity
#print axioms Strzalecki.DiscreteChoice.mixedPartial_singleton
#print axioms Strzalecki.DiscreteChoice.signs_iff
#print axioms Strzalecki.DiscreteChoice.weak_signs_iff
#print axioms Strzalecki.DiscreteChoice.GrossSubstitutes.weak
#print axioms Strzalecki.DiscreteChoice.AlternatingSigns.weak
#print axioms Strzalecki.DiscreteChoice.contDiff_share
#print axioms Strzalecki.DiscreteChoice.sharePartial_eq
#print axioms Strzalecki.DiscreteChoice.fderiv_eq_sum
#print axioms Strzalecki.DiscreteChoice.jacobianForm_eq
#print axioms Strzalecki.DiscreteChoice.sum_fderiv
#print axioms Strzalecki.DiscreteChoice.TranslationInvariance.fderiv_const
#print axioms Strzalecki.DiscreteChoice.mixedDiff
#print axioms Strzalecki.DiscreteChoice.mixedDiff_congr
#print axioms Strzalecki.DiscreteChoice.boxVolume
#print axioms Strzalecki.DiscreteChoice.boxVolume_congr
#print axioms Strzalecki.DiscreteChoice.boxVolume_nonneg
#print axioms Strzalecki.DiscreteChoice.deriv_le_neg
#print axioms Strzalecki.DiscreteChoice.contDiff_comp_update
#print axioms Strzalecki.DiscreteChoice.mixedPartial_decrease
#print axioms Strzalecki.DiscreteChoice.mixedPartial_ge_of_mixedDiff
#print axioms Strzalecki.DiscreteChoice.coordBox
#print axioms Strzalecki.DiscreteChoice.measurableSet_coordBox
#print axioms Strzalecki.DiscreteChoice.lintegral_neg_deriv
#print axioms Strzalecki.DiscreteChoice.lmarginal_mixedPartial
#print axioms Strzalecki.DiscreteChoice.boxCorner
#print axioms Strzalecki.DiscreteChoice.mixedDiff_eq_sum
#print axioms Strzalecki.DiscreteChoice.tendsto_mixedDiff
#print axioms Strzalecki.DiscreteChoice.pairing
#print axioms Strzalecki.DiscreteChoice.pairing_apply
#print axioms Strzalecki.DiscreteChoice.IsGradient
#print axioms Strzalecki.DiscreteChoice.IsSubgradient
#print axioms Strzalecki.DiscreteChoice.IsGradient.hasDerivAt_line
#print axioms Strzalecki.DiscreteChoice.IsGradient.hasDerivAt_update
#print axioms Strzalecki.DiscreteChoice.IsGradient.isSubgradient
#print axioms Strzalecki.DiscreteChoice.IsSubgradient.convexOn
#print axioms Strzalecki.DiscreteChoice.AttributeSCF.norm_sub_le
#print axioms Strzalecki.DiscreteChoice.IsSubgradient.isGradient
#print axioms Strzalecki.DiscreteChoice.IsGradient.symm
#print axioms Strzalecki.DiscreteChoice.IsGradient.symmetricPartials
#print axioms Strzalecki.DiscreteChoice.SymmetricPartials.symm
#print axioms Strzalecki.DiscreteChoice.SymmetricPartials.exists_gradient
#print axioms Strzalecki.DiscreteChoice.claim_10_5_symmetric_iff_gradient
#print axioms Strzalecki.DiscreteChoice.jacobianForm_laplacian
#print axioms Strzalecki.DiscreteChoice.claim_10_5_posSemidef
#print axioms Strzalecki.DiscreteChoice.claim_10_8_posDef
#print axioms Strzalecki.DiscreteChoice.PosDefJacobian.posSemidef
#print axioms Strzalecki.DiscreteChoice.IsGradient.add_const
#print axioms Strzalecki.DiscreteChoice.IsGradient.translationInvariance
#print axioms Strzalecki.DiscreteChoice.SymmetricPartials.translationInvariance
#print axioms Strzalecki.DiscreteChoice.IsGradient.exists_eq
#print axioms Strzalecki.DiscreteChoice.cyclicMonotonicity_iff
#print axioms Strzalecki.DiscreteChoice.cyclicMonotonicity_iff_subgradient
#print axioms Strzalecki.DiscreteChoice.theorem_A_10_1_continuous
#print axioms Strzalecki.DiscreteChoice.hasDerivAt_share_line
#print axioms Strzalecki.DiscreteChoice.IsGradient.convexOn_iff
#print axioms Strzalecki.DiscreteChoice.theorem_A_10_1
#print axioms Strzalecki.DiscreteChoice.claim_10_5_convex_gradient
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.ae_unique
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.measurable_utility
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.tendsto_share
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.continuous
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.translationInvariance
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.zeroLimitDemand
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.fullLimitDemand
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.antitone_other
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.monotone_own
#print axioms Strzalecki.DiscreteChoice.sup'_le_add_norm
#print axioms Strzalecki.DiscreteChoice.relativeSurplus
#print axioms Strzalecki.DiscreteChoice.integrable_relative
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.isSubgradient
#print axioms Strzalecki.DiscreteChoice.claim_10_5_footnote_8
#print axioms Strzalecki.DiscreteChoice.socialSurplus_eq_relative
#print axioms Strzalecki.DiscreteChoice.lemma_10_4
#print axioms Strzalecki.DiscreteChoice.claim_10_4_logit
#print axioms Strzalecki.DiscreteChoice.claim_10_4_logit_surplus
#print axioms Strzalecki.DiscreteChoice.claim_10_3_identified
#print axioms Strzalecki.DiscreteChoice.claim_10_3_onto
#print axioms Strzalecki.DiscreteChoice.claim_10_3_inversion
#print axioms Strzalecki.DiscreteChoice.WeakGrossSubstitutes.share_le
#print axioms Strzalecki.DiscreteChoice.FullLimitDemand.tendsto_other
#print axioms Strzalecki.DiscreteChoice.FullLimitDemand.zeroLimitDemand
#print axioms Strzalecki.DiscreteChoice.demand_eq_of_share_eq
#print axioms Strzalecki.DiscreteChoice.otherGoods
#print axioms Strzalecki.DiscreteChoice.mem_otherGoods
#print axioms Strzalecki.DiscreteChoice.nodup_otherGoods
#print axioms Strzalecki.DiscreteChoice.length_otherGoods
#print axioms Strzalecki.DiscreteChoice.topPartial
#print axioms Strzalecki.DiscreteChoice.continuous_topPartial
#print axioms Strzalecki.DiscreteChoice.topPartial_nonneg
#print axioms Strzalecki.DiscreteChoice.topPartial_pos
#print axioms Strzalecki.DiscreteChoice.lmarginal_congr_outside
#print axioms Strzalecki.DiscreteChoice.lmarginal_topPartial
#print axioms Strzalecki.DiscreteChoice.shockDensity
#print axioms Strzalecki.DiscreteChoice.continuous_shockDensity
#print axioms Strzalecki.DiscreteChoice.shock_probability
#print axioms Strzalecki.DiscreteChoice.shock_isProbability
#print axioms Strzalecki.DiscreteChoice.simpleIARURep_of_conditions
#print axioms Strzalecki.DiscreteChoice.beatEvent
#print axioms Strzalecki.DiscreteChoice.measurableSet_beatEvent
#print axioms Strzalecki.DiscreteChoice.bandEvent
#print axioms Strzalecki.DiscreteChoice.measurableSet_bandEvent
#print axioms Strzalecki.DiscreteChoice.mixedDiff_beatEvent
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.mixedDiff_eq
#print axioms Strzalecki.DiscreteChoice.contDiff_share_list
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.weak_signs
#print axioms Strzalecki.DiscreteChoice.HasContinuousPositiveDensity
#print axioms Strzalecki.DiscreteChoice.HasContinuousPositiveDensity.hasPositiveDensity
#print axioms Strzalecki.DiscreteChoice.shearMap
#print axioms Strzalecki.DiscreteChoice.measurePreserving_shearMap
#print axioms Strzalecki.DiscreteChoice.shearBox
#print axioms Strzalecki.DiscreteChoice.volume_shearBox
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.strict_signs
#print axioms Strzalecki.DiscreteChoice.SimpleIARURep.symmetricPartials
#print axioms Strzalecki.DiscreteChoice.differentiable_of_card
#print axioms Strzalecki.DiscreteChoice.theorem_10_5
#print axioms Strzalecki.DiscreteChoice.theorem_10_5_density
#print axioms Strzalecki.DiscreteChoice.theorem_10_5_strict
#print axioms Strzalecki.DiscreteChoice.theorem_10_5_printed_conditions
#print axioms Strzalecki.DiscreteChoice.ZeroLimitDemand.fullLimitDemand
#print axioms Strzalecki.DiscreteChoice.theorem_10_5_two_goods
#print axioms Strzalecki.DiscreteChoice.softmax_hasDerivAt
#print axioms Strzalecki.DiscreteChoice.softmax_update_of_notMem
#print axioms Strzalecki.DiscreteChoice.prod_softmax_hasDerivAt
#print axioms Strzalecki.DiscreteChoice.mixedPartial_softmax
#print axioms Strzalecki.DiscreteChoice.mixedPartial_softmax_zero
#print axioms Strzalecki.DiscreteChoice.mixedPartial_softmax_pos
#print axioms Strzalecki.DiscreteChoice.contDiff_softmax
#print axioms Strzalecki.DiscreteChoice.claim_10_5_logit
#print axioms Strzalecki.DiscreteChoice.halfLogit
#print axioms Strzalecki.DiscreteChoice.halfLogit_le
#print axioms Strzalecki.DiscreteChoice.halfLogit_not_fullLimit
#print axioms Strzalecki.DiscreteChoice.softmax_tendsto_zero
#print axioms Strzalecki.DiscreteChoice.halfLogit_conditions
#print axioms Strzalecki.DiscreteChoice.theorem_10_5_printed_false_if
#print axioms Strzalecki.DiscreteChoice.binaryDemand
#print axioms Strzalecki.DiscreteChoice.binaryDemand_partial
#print axioms Strzalecki.DiscreteChoice.binaryDemand_conditions
#print axioms Strzalecki.DiscreteChoice.binaryDemand_hasSimpleIARU
#print axioms Strzalecki.DiscreteChoice.theorem_10_5_printed_false_only_if
#print axioms Strzalecki.DiscreteChoice.theorem_10_5_printed_false_one_good
#print axioms Strzalecki.DiscreteChoice.claim_10_5_infinite_moments
#print axioms Strzalecki.DiscreteChoice.positiveOrthant
#print axioms Strzalecki.DiscreteChoice.openSimplex
#print axioms Strzalecki.DiscreteChoice.isOpen_positiveOrthant
#print axioms Strzalecki.DiscreteChoice.openSimplex_subset
#print axioms Strzalecki.DiscreteChoice.IsSimpleCost
#print axioms Strzalecki.DiscreteChoice.IsSimpleCost.mk
#print axioms Strzalecki.DiscreteChoice.IsSimpleCost.contDiffOn
#print axioms Strzalecki.DiscreteChoice.IsSimpleCost.posDef
#print axioms Strzalecki.DiscreteChoice.IsSimpleCost.steep
#print axioms Strzalecki.DiscreteChoice.SimplePURep
#print axioms Strzalecki.DiscreteChoice.SimplePURep.mk
#print axioms Strzalecki.DiscreteChoice.SimplePURep.isCost
#print axioms Strzalecki.DiscreteChoice.SimplePURep.mem
#print axioms Strzalecki.DiscreteChoice.SimplePURep.isMax
#print axioms Strzalecki.DiscreteChoice.HasSimplePU
#print axioms Strzalecki.DiscreteChoice.hasDerivAt_dotProduct_line
#print axioms Strzalecki.DiscreteChoice.hasDerivAt_line_id
#print axioms Strzalecki.DiscreteChoice.eventually_mem_openSimplex
#print axioms Strzalecki.DiscreteChoice.IsSimpleCost.hasFDerivAt
#print axioms Strzalecki.DiscreteChoice.IsSimpleCost.hasFDerivAt_fderiv
#print axioms Strzalecki.DiscreteChoice.SimplePURep.foc
#print axioms Strzalecki.DiscreteChoice.SimplePURep.second_order
#print axioms Strzalecki.DiscreteChoice.SimplePURep.posDefJacobian
#print axioms Strzalecki.DiscreteChoice.SimplePURep.symmetricPartials
#print axioms Strzalecki.DiscreteChoice.SimplePURep.compare
#print axioms Strzalecki.DiscreteChoice.exists_openSimplex
#print axioms Strzalecki.DiscreteChoice.SimplePURep.fullLimitDemand
#print axioms Strzalecki.DiscreteChoice.SimplePURep.zeroLimitDemand
#print axioms Strzalecki.DiscreteChoice.SimplePURep.unique
#print axioms Strzalecki.DiscreteChoice.PosDefJacobian.pos
#print axioms Strzalecki.DiscreteChoice.PosDefJacobian.share_pos
#print axioms Strzalecki.DiscreteChoice.PosDefJacobian.eq_add_const
#print axioms Strzalecki.DiscreteChoice.scaledShare
#print axioms Strzalecki.DiscreteChoice.sum_scaledShare
#print axioms Strzalecki.DiscreteChoice.hasFDerivAt_scaledShare
#print axioms Strzalecki.DiscreteChoice.scaledShare_injective_fderiv
#print axioms Strzalecki.DiscreteChoice.exists_inverse_share
#print axioms Strzalecki.DiscreteChoice.conjugateCost
#print axioms Strzalecki.DiscreteChoice.hasFDerivAt_conjugateCost
#print axioms Strzalecki.DiscreteChoice.hasSimplePU_of_conditions
#print axioms Strzalecki.DiscreteChoice.theorem_10_11
#print axioms Strzalecki.DiscreteChoice.theorem_10_11_only_if
#print axioms Strzalecki.DiscreteChoice.theorem_10_11_printed_false
#print axioms Strzalecki.DiscreteChoice.claim_10_8_of_grossSubstitutes
#print axioms Strzalecki.DiscreteChoice.claim_10_8_iaru
#print axioms Strzalecki.DiscreteChoice.claim_10_8_logit
#print axioms Strzalecki.DiscreteChoice.pairSum
#print axioms Strzalecki.DiscreteChoice.pairSum_pos
#print axioms Strzalecki.DiscreteChoice.pairDemand
#print axioms Strzalecki.DiscreteChoice.contDiff_pairSum
#print axioms Strzalecki.DiscreteChoice.contDiff_pairDemand
#print axioms Strzalecki.DiscreteChoice.isGradient_pairDemand
#print axioms Strzalecki.DiscreteChoice.posDef_pairDemand
#print axioms Strzalecki.DiscreteChoice.tendsto_exp_neg_half
#print axioms Strzalecki.DiscreteChoice.fullLimit_pairDemand
#print axioms Strzalecki.DiscreteChoice.hasDerivAt_pairSum
#print axioms Strzalecki.DiscreteChoice.pairDemand_partial
#print axioms Strzalecki.DiscreteChoice.claim_10_8_not_grossSubstitutes
#print axioms Strzalecki.DiscreteChoice.closedSimplex
#print axioms Strzalecki.DiscreteChoice.HeterogeneousPU
#print axioms Strzalecki.DiscreteChoice.HeterogeneousPU.mk
#print axioms Strzalecki.DiscreteChoice.HeterogeneousPU.isProb
#print axioms Strzalecki.DiscreteChoice.HeterogeneousPU.measurable
#print axioms Strzalecki.DiscreteChoice.HeterogeneousPU.mem
#print axioms Strzalecki.DiscreteChoice.HeterogeneousPU.isMax
#print axioms Strzalecki.DiscreteChoice.HeterogeneousPU.integrable
#print axioms Strzalecki.DiscreteChoice.IsAssignment
#print axioms Strzalecki.DiscreteChoice.IsAssignment.mk
#print axioms Strzalecki.DiscreteChoice.IsAssignment.measurable
#print axioms Strzalecki.DiscreteChoice.IsAssignment.mem
#print axioms Strzalecki.DiscreteChoice.IsAssignment.average
#print axioms Strzalecki.DiscreteChoice.IsAssignment.integrable
#print axioms Strzalecki.DiscreteChoice.averageCost
#print axioms Strzalecki.DiscreteChoice.integrable_simplex
#print axioms Strzalecki.DiscreteChoice.integral_dotProduct
#print axioms Strzalecki.DiscreteChoice.averageDemand
#print axioms Strzalecki.DiscreteChoice.averageSurplus
#print axioms Strzalecki.DiscreteChoice.averageSurplus_eq
#print axioms Strzalecki.DiscreteChoice.HeterogeneousPU.assignment_le
#print axioms Strzalecki.DiscreteChoice.claim_10_8_representative_agent
#print axioms Strzalecki.DiscreteChoice.claim_10_8_generalised_wdz
#print axioms Strzalecki.DiscreteChoice.claim_10_8_generalised_wdz_gradient
#print axioms Strzalecki.DiscreteChoice.claim_10_8_heterogeneous_instance
#print axioms Strzalecki.DiscreteChoice.claim_10_8_no_bite
#print axioms Strzalecki.DiscreteChoice.claim_10_8_no_bite_unique
#print axioms Strzalecki.DiscreteChoice.priceDemand
#print axioms Strzalecki.DiscreteChoice.claim_10_6_quasilinear
#print axioms Strzalecki.DiscreteChoice.sub_update
#print axioms Strzalecki.DiscreteChoice.mixedPartial_price
#print axioms Strzalecki.DiscreteChoice.sharePartial_price
#print axioms Strzalecki.DiscreteChoice.claim_10_5_footnote_9
#print axioms Strzalecki.DiscreteChoice.claim_10_6_substitutes
#print axioms Strzalecki.DiscreteChoice.claim_10_6_strict_substitutes
#print axioms Strzalecki.DiscreteChoice.elasticity
#print axioms Strzalecki.DiscreteChoice.claim_10_6_logit
#print axioms Strzalecki.DiscreteChoice.claim_10_6_logit_elasticity
#print axioms Strzalecki.DiscreteChoice.claim_A_10_2_formula
#print axioms Strzalecki.DiscreteChoice.winProb
#print axioms Strzalecki.DiscreteChoice.integrable_winProb
#print axioms Strzalecki.DiscreteChoice.iid_share_lt
#print axioms Strzalecki.DiscreteChoice.claim_A_10_2_equal_utilities
#print axioms Strzalecki.DiscreteChoice.iid_share_eq
#print axioms Strzalecki.DiscreteChoice.iid_sharePartial_eq
#print axioms Strzalecki.DiscreteChoice.proposition_10_7
#print axioms Strzalecki.DiscreteChoice.bounded_share_zero
#print axioms Strzalecki.DiscreteChoice.proposition_10_7_step_printed_false
#print axioms Strzalecki.DiscreteChoice.attentionValue
#print axioms Strzalecki.DiscreteChoice.AttentionPlan
#print axioms Strzalecki.DiscreteChoice.AttentionPlan.good
#print axioms Strzalecki.DiscreteChoice.AttentionPlan.payoff
#print axioms Strzalecki.DiscreteChoice.AttentionPlan.IsOptimal
#print axioms Strzalecki.DiscreteChoice.AttentionPlan.demand
#print axioms Strzalecki.DiscreteChoice.learnBoth
#print axioms Strzalecki.DiscreteChoice.buySafe
#print axioms Strzalecki.DiscreteChoice.payoff_inl
#print axioms Strzalecki.DiscreteChoice.payoff_inr
#print axioms Strzalecki.DiscreteChoice.learn_ext
#print axioms Strzalecki.DiscreteChoice.attention_zero_prices
#print axioms Strzalecki.DiscreteChoice.attention_higher_price
#print axioms Strzalecki.DiscreteChoice.example_10_9
#print axioms Strzalecki.DiscreteChoice.example_10_9_printed_false
#print axioms Strzalecki.DiscreteChoice.claim_10_6_attention_not_iaru
#print axioms Strzalecki.DiscreteChoice.MixedAttributeLogit
#print axioms Strzalecki.DiscreteChoice.MixedAttributeLogit.mk
#print axioms Strzalecki.DiscreteChoice.MixedAttributeLogit.isProb
#print axioms Strzalecki.DiscreteChoice.MixedAttributeLogit.measurable
#print axioms Strzalecki.DiscreteChoice.MixedAttributeLogit.prob_eq
#print axioms Strzalecki.DiscreteChoice.integrable_softmax
#print axioms Strzalecki.DiscreteChoice.mixedAttributeLogit
#print axioms Strzalecki.DiscreteChoice.mixedAttributeLogit_rep
#print axioms Strzalecki.DiscreteChoice.real_gumbel_argmaxEvent
#print axioms Strzalecki.DiscreteChoice.RandomCoefficients
#print axioms Strzalecki.DiscreteChoice.RandomCoefficients.mk
#print axioms Strzalecki.DiscreteChoice.RandomCoefficients.isProb
#print axioms Strzalecki.DiscreteChoice.RandomCoefficients.measurable
#print axioms Strzalecki.DiscreteChoice.RandomCoefficients.prob_eq
#print axioms Strzalecki.DiscreteChoice.claim_10_6_random_coefficients
#print axioms Strzalecki.DiscreteChoice.claim_10_6_random_coefficients_exists
#print axioms Strzalecki.DiscreteChoice.claim_10_6_deterministic_coefficients
#print axioms Strzalecki.DiscreteChoice.claim_10_6_mixed_is_iaru
#print axioms Strzalecki.DiscreteChoice.claim_10_6_mixed_substitutes
#print axioms Strzalecki.DiscreteChoice.tendsto_softmax_one
#print axioms Strzalecki.DiscreteChoice.tendsto_softmax_other
#print axioms Strzalecki.DiscreteChoice.tendsto_mixed_logit
#print axioms Strzalecki.DiscreteChoice.PureCharacteristics
#print axioms Strzalecki.DiscreteChoice.PureCharacteristics.mk
#print axioms Strzalecki.DiscreteChoice.PureCharacteristics.isProb
#print axioms Strzalecki.DiscreteChoice.PureCharacteristics.measurable
#print axioms Strzalecki.DiscreteChoice.PureCharacteristics.noTies
#print axioms Strzalecki.DiscreteChoice.PureCharacteristics.prob_eq
#print axioms Strzalecki.DiscreteChoice.HasAttributeRU
#print axioms Strzalecki.DiscreteChoice.PureCharacteristics.measurableSet
#print axioms Strzalecki.DiscreteChoice.PureCharacteristics.exists_best
#print axioms Strzalecki.DiscreteChoice.claim_10_6_pure_characteristics_limit
#print axioms Strzalecki.DiscreteChoice.claim_10_6_dominated_zero
#print axioms Strzalecki.DiscreteChoice.claim_10_6_dominated_positive
#print axioms Strzalecki.DiscreteChoice.claim_10_6_probit_intercepts
#print axioms Strzalecki.DiscreteChoice.PolynomialLogitRep
#print axioms Strzalecki.DiscreteChoice.HasMixedPolynomialLogit
#print axioms Strzalecki.DiscreteChoice.HasMixedPolynomialLogitOfDegree
#print axioms Strzalecki.DiscreteChoice.claim_10_6_linear_polynomials
#print axioms Strzalecki.DiscreteChoice.exists_interpolation
#print axioms Strzalecki.DiscreteChoice.claim_10_6_mcfadden_train_pointwise
#print axioms Strzalecki.DiscreteChoice.polynomialMap
#print axioms Strzalecki.DiscreteChoice.polynomialMap_apply
#print axioms Strzalecki.DiscreteChoice.exists_dense_polynomials
#print axioms Strzalecki.DiscreteChoice.exists_random_polynomial
#print axioms Strzalecki.DiscreteChoice.claim_10_6_mcfadden_train_uniform
#print axioms Strzalecki.DiscreteChoice.HasMixedPolynomialLogit.continuous
#print axioms Strzalecki.DiscreteChoice.claim_10_6_uniform_limit_continuous
#print axioms Strzalecki.DiscreteChoice.thresholdDemand
#print axioms Strzalecki.DiscreteChoice.thresholdDemand_apply_zero
#print axioms Strzalecki.DiscreteChoice.thresholdDemand_hasAttributeRU
#print axioms Strzalecki.DiscreteChoice.claim_10_6_uniform_needs_continuity
#print axioms Strzalecki.DiscreteChoice.claim_10_6_mcfadden_train_instance
#print axioms Strzalecki.DiscreteChoice.integerAttributes
#print axioms Strzalecki.DiscreteChoice.integerAttributes_finite
#print axioms Strzalecki.DiscreteChoice.integerAttribute
#print axioms Strzalecki.DiscreteChoice.not_alternating
#print axioms Strzalecki.DiscreteChoice.claim_10_6_bounded_degree
#print axioms Strzalecki.DiscreteChoice.claim_10_7_logit_inversion
#print axioms Strzalecki.DiscreteChoice.claim_10_7_logit_inversion_onto
#print axioms Strzalecki.DiscreteChoice.regressionSlope
#print axioms Strzalecki.DiscreteChoice.variance_residual
#print axioms Strzalecki.DiscreteChoice.regressionSlope_optimal
#print axioms Strzalecki.DiscreteChoice.claim_10_7_naive_regression
#print axioms Strzalecki.DiscreteChoice.claim_10_7_naive_regression_bias
#print axioms Strzalecki.DiscreteChoice.claim_10_7_naive_regression_printed_false
#print axioms Strzalecki.DiscreteChoice.claim_10_7_valid_instrument
#print axioms Strzalecki.DiscreteChoice.claim_10_7_instrumental_variables
#print axioms Strzalecki.DiscreteChoice.claim_10_7_instrument_relevance
#print axioms Strzalecki.DiscreteChoice.claim_10_7_cost_shock
