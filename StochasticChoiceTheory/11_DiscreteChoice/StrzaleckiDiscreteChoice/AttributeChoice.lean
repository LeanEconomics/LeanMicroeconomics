/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiLogitMixtures.LuceLogit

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
