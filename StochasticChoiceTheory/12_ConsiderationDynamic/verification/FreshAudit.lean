import Mathlib.Probability.ProductMeasure
import StrzaleckiRandomUtility.StochasticChoice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import StrzaleckiRandomUtility.RandomUtilityForms
import StrzaleckiRandomUtility.TieBreaking
import Mathlib.Order.Extension.Linear
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Gamma
import StrzaleckiRandomUtility.AdditiveUtility
import StrzaleckiRandomUtility.IndependentShocks
import StrzaleckiRandomUtility.SocialSurplus
import CEStochasticChoice.LogitModel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Integral.Layercake
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random consideration sets

Strzalecki, *Stochastic Choice Theory*, Section 11.2 (pp. 151-153). Definitions: random
consideration sets (11.1), random consideration (11.2), independent (11.3), constant (11.5) and
Luce (11.7) random consideration. Proved here: the general model has no content; the statements on
independent consideration on p. 152; for every family of distributions there is a random
consideration set with these distributions.

* The status quo is `o`, and `defaultMenus o` is the collection `𝒜ᵒ` of the menus that contain it.
  The definitions are written for any collection `𝒜` of menus, because Section 11.2 also uses the
  collection of all nonempty menus, without a status quo (p. 154).
* A stochastic choice function is an `SCF X`; its values on menus outside `𝒜` play no role.
* The set `X` is arbitrary. The book's `m_A(C)` is `considerationLaw P Γ A C`.
* The book writes the Luce formula of Definition 11.7 for all `C ∈ 𝒜ᵒ`; it can only hold for
  `C ⊆ A` (`definition_11_7_printed_false`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω]

/-! ### Definitions 11.1 and 11.2 -/

/-- The collection `𝒜ᵒ` of the menus that contain the status quo `o` (Strzalecki, p. 151). -/
def defaultMenus (o : X) : Set (Finset X) := {A | o ∈ A}

theorem mem_defaultMenus {o : X} {A : Finset X} : A ∈ defaultMenus o ↔ o ∈ A := Iff.rfl

variable (𝒜 : Set (Finset X)) (P : Measure Ω) in
/-- **Definition 11.1** (Strzalecki, p. 151), for a collection `𝒜` of menus: a **random
consideration set** assigns to every state and every menu `A ∈ 𝒜` a set `Γ(A) ∈ 𝒜`, and
`Γ(A) ⊆ A` with probability one. The book has `𝒜 = 𝒜ᵒ`, which is `defaultMenus o`. -/
structure IsRandomConsideration (Γ : Ω → Finset X → Finset X) : Prop where
  isProb : IsProbabilityMeasure P
  measurable : ∀ A ∈ 𝒜, ∀ C, MeasurableSet {ω | Γ ω A = C}
  mem : ∀ A ∈ 𝒜, ∀ ω, Γ ω A ∈ 𝒜
  subset : ∀ A ∈ 𝒜, ∀ᵐ ω ∂P, Γ ω A ⊆ A

/-- The distribution `m_A(C) = P(Γ(A) = C)` of a random consideration set (Strzalecki, p. 151). -/
noncomputable def considerationLaw (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (A C : Finset X) : ℝ := P.real {ω | Γ ω A = C}

/-- The event that `x` is considered and has the highest utility among the considered alternatives
(Strzalecki, p. 152). -/
def choiceEvent (Γ : Ω → Finset X → Finset X) (U : Ω → X → ℝ) (A : Finset X) (x : X) : Set Ω :=
  {ω | x ∈ Γ ω A ∧ ∀ y ∈ Γ ω A, U ω y ≤ U ω x}

variable (𝒜 : Set (Finset X)) (P : Measure Ω) (Γ : Ω → Finset X → Finset X) in
/-- **Definition 11.2** (Strzalecki, p. 152): the random consideration set `Γ` and the random
utility `U`, defined on the same probability space, represent `ρ` on the menus in `𝒜`. -/
structure RCRep (U : Ω → X → ℝ) (ρ : SCF X) : Prop where
  consideration : IsRandomConsideration 𝒜 P Γ
  measurable : Measurable U
  prob_eq : ∀ A ∈ 𝒜, ∀ x ∈ A, ρ.P A x = P.real (choiceEvent Γ U A x)

/-- **Definition 11.2** (Strzalecki, p. 152): `ρ ∼ RC`, for the collection `𝒜` of menus. -/
def HasRC (𝒜 : Set (Finset X)) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (U : Ω → X → ℝ), RCRep 𝒜 P Γ U ρ

/-- Utility and consideration are **independent**, menu by menu. The book does not state such a
condition; it holds if the utility is deterministic (`independentTastes_const`). -/
def IndependentTastes (𝒜 : Set (Finset X)) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (U : Ω → X → ℝ) : Prop :=
  ∀ A ∈ 𝒜, ∀ (C : Finset X) (S : Set (X → ℝ)), MeasurableSet S →
    P.real ({ω | Γ ω A = C} ∩ U ⁻¹' S) = considerationLaw P Γ A C * P.real (U ⁻¹' S)

/-- A deterministic utility is independent of every random consideration set. -/
theorem independentTastes_const (𝒜 : Set (Finset X)) (P : Measure Ω) [IsProbabilityMeasure P]
    (Γ : Ω → Finset X → Finset X) (v : X → ℝ) : IndependentTastes 𝒜 P Γ fun _ => v := by
  intro A _ C S _
  by_cases hv : v ∈ S
  · have h : (fun _ : Ω => v) ⁻¹' S = Set.univ := by
      ext ω
      simp [hv]
    rw [h, Set.inter_univ, probReal_univ, mul_one, considerationLaw]
  · have h : (fun _ : Ω => v) ⁻¹' S = ∅ := by
      ext ω
      simp [hv]
    rw [h, Set.inter_empty, measureReal_empty, mul_zero]

/-! ### Probabilities as sums over consideration sets -/

theorem considerationLaw_nonneg (P : Measure Ω) (Γ : Ω → Finset X → Finset X) (A C : Finset X) :
    0 ≤ considerationLaw P Γ A C := measureReal_nonneg

/-- Sets outside `𝒜` are never considered. -/
theorem IsRandomConsideration.law_eq_zero {𝒜 : Set (Finset X)} {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} (h : IsRandomConsideration 𝒜 P Γ) {A : Finset X} (hA : A ∈ 𝒜)
    {C : Finset X} (hC : C ∉ 𝒜) : considerationLaw P Γ A C = 0 := by
  have h1 : {ω | Γ ω A = C} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact hC (h.mem A hA ω)
  rw [considerationLaw, h1, measureReal_empty]

/-- Sets that are not contained in the menu are considered with probability zero. -/
theorem IsRandomConsideration.law_eq_zero_of_not_subset {𝒜 : Set (Finset X)} {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} (h : IsRandomConsideration 𝒜 P Γ) {A : Finset X} (hA : A ∈ 𝒜)
    {C : Finset X} (hC : ¬ C ⊆ A) : considerationLaw P Γ A C = 0 := by
  have := h.isProb
  rw [considerationLaw, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  exact (h.subset A hA).mono fun ω hω he => hC (he ▸ hω)

/-- The probability of an event that depends on the consideration set and the utility, split over
the possible consideration sets. -/
theorem IsRandomConsideration.real_inter {𝒜 : Set (Finset X)} {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} (h : IsRandomConsideration 𝒜 P Γ) {A : Finset X} (hA : A ∈ 𝒜)
    (T : Finset X → Set Ω) (hT : ∀ C, MeasurableSet (T C)) :
    P.real {ω | ω ∈ T (Γ ω A)} = ∑ C ∈ A.powerset, P.real ({ω | Γ ω A = C} ∩ T C) := by
  have := h.isProb
  rw [← measureReal_biUnion_finset]
  · refine measureReal_congr ?_
    filter_upwards [h.subset A hA] with ω hω
    refine propext ⟨fun hm => ?_, fun hm => ?_⟩
    · exact Set.mem_iUnion₂.2 ⟨Γ ω A, Finset.mem_powerset.2 hω, rfl, hm⟩
    · obtain ⟨C, -, hC, hm⟩ := Set.mem_iUnion₂.1 hm
      have hC' : Γ ω A = C := hC
      change ω ∈ T (Γ ω A)
      rwa [hC']
  · intro C _ D _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    exact h1.1.symm.trans h2.1
  · exact fun C _ => (h.measurable A hA C).inter (hT C)

open Classical in
/-- The probability that the consideration set has a given property. -/
theorem IsRandomConsideration.real_setOf {𝒜 : Set (Finset X)} {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} (h : IsRandomConsideration 𝒜 P Γ) {A : Finset X} (hA : A ∈ 𝒜)
    (q : Finset X → Prop) :
    P.real {ω | q (Γ ω A)} = ∑ C ∈ A.powerset with q C, considerationLaw P Γ A C := by
  have h1 := h.real_inter hA (fun C => {_ω | q C}) fun C => MeasurableSet.const _
  refine h1.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hq : q C
  · simp [hq, considerationLaw]
  · simp [hq]

/-- The distribution of the consideration set has total mass one on the subsets of the menu. -/
theorem IsRandomConsideration.sum_law {𝒜 : Set (Finset X)} {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} (h : IsRandomConsideration 𝒜 P Γ) {A : Finset X} (hA : A ∈ 𝒜) :
    ∑ C ∈ A.powerset, considerationLaw P Γ A C = 1 := by
  have := h.isProb
  have h1 := h.real_setOf hA fun _ => True
  simpa using h1.symm

open Classical in
/-- **Choice probabilities if utility and consideration are independent**:
`ρ(x, A) = ∑_C m_A(C) P(x is best in C)`. -/
theorem IsRandomConsideration.real_choiceEvent {𝒜 : Set (Finset X)} {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} (h : IsRandomConsideration 𝒜 P Γ) {U : Ω → X → ℝ}
    (hU : Measurable U) (hi : IndependentTastes 𝒜 P Γ U) {A : Finset X} (hA : A ∈ 𝒜) (x : X) :
    P.real (choiceEvent Γ U A x) =
      ∑ C ∈ A.powerset with x ∈ C, considerationLaw P Γ A C * P.real (argmaxEvent U C x) := by
  have h1 := h.real_inter hA (fun C => {ω | x ∈ C ∧ ω ∈ argmaxEvent U C x}) fun C =>
    (MeasurableSet.const _).inter (measurableSet_argmaxEvent hU C x)
  refine h1.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hx : x ∈ C
  · simp only [hx, true_and, ↓reduceIte]
    exact hi A hA C _ (measurableSet_utilityEvent C x)
  · simp [hx]

open Classical in
/-- **Choice probabilities with a deterministic utility**: `ρ(x, A)` is the sum of `m_A(C)` over
the sets `C` in which `x` is best. -/
theorem RCRep.det {𝒜 : Set (Finset X)} {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {v : X → ℝ}
    {ρ : SCF X} (h : RCRep 𝒜 P Γ (fun _ => v) ρ) {A : Finset X} (hA : A ∈ 𝒜) {x : X}
    (hx : x ∈ A) : ρ.P A x =
      ∑ C ∈ A.powerset with x ∈ C ∧ ∀ y ∈ C, v y ≤ v x, considerationLaw P Γ A C := by
  rw [h.prob_eq A hA x hx]
  refine (h.consideration.real_setOf hA fun C => x ∈ C ∧ ∀ y ∈ C, v y ≤ v x).trans ?_
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-! ### Existence of random consideration sets -/

/-- **Every family of distributions comes from a random consideration set**: if for each menu
`A ∈ 𝒜` the numbers `m_A(C)` are a probability distribution on the subsets of `A` that belong to
`𝒜`, then they are the distributions of a random consideration set. -/
theorem exists_consideration {𝒜 : Set (Finset X)} (m : Finset X → Finset X → ℝ)
    (h0 : ∀ A ∈ 𝒜, ∀ C, 0 ≤ m A C) (h1 : ∀ A ∈ 𝒜, ∑ C ∈ A.powerset, m A C = 1)
    (h2 : ∀ A ∈ 𝒜, ∀ C, C ∉ 𝒜 → m A C = 0) :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (Γ : Ψ → Finset X → Finset X),
      IsRandomConsideration 𝒜 Q Γ ∧
        ∀ A ∈ 𝒜, ∀ C ∈ A.powerset, considerationLaw Q Γ A C = m A C := by
  classical
  let _ : MeasurableSpace (Finset X) := ⊤
  let ν : Finset X → Measure (Finset X) := fun A =>
    if A ∈ 𝒜 then ∑ C ∈ A.powerset, ENNReal.ofReal (m A C) • Measure.dirac C
    else Measure.dirac A
  have hν : ∀ A ∈ 𝒜, ∀ T : Set (Finset X), ν A T =
      ∑ C ∈ A.powerset, if C ∈ T then ENNReal.ofReal (m A C) else 0 := by
    intro A hA T
    simp only [ν, hA, ↓reduceIte, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Measure.dirac_apply' _ (show MeasurableSet[⊤] T from trivial)]
    by_cases h : C ∈ T <;> simp [h]
  have hp : ∀ A, IsProbabilityMeasure (ν A) := by
    intro A
    by_cases hA : A ∈ 𝒜
    · refine ⟨?_⟩
      rw [hν A hA]
      simp only [Set.mem_univ, ↓reduceIte]
      rw [← ENNReal.ofReal_sum_of_nonneg fun C _ => h0 A hA C, h1 A hA, ENNReal.ofReal_one]
    · simp only [ν, hA, ↓reduceIte]
      infer_instance
  let Q : Measure (Finset X → Finset X) := Measure.infinitePi ν
  have hQ : ∀ A (T : Set (Finset X)), Q {ω | ω A ∈ T} = ν A T := by
    intro A T
    have hT : MeasurableSet T := trivial
    rw [← Measure.infinitePi_map_eval ν A, Measure.map_apply (measurable_pi_apply A) hT]
    rfl
  let Γ : (Finset X → Finset X) → Finset X → Finset X := fun ω A => if ω A ∈ 𝒜 then ω A else A
  refine ⟨Finset X → Finset X, inferInstance, Q, Γ, ⟨inferInstance, ?_, ?_, ?_⟩, ?_⟩
  · intro A _ C
    have hT : MeasurableSet {D : Finset X | (if D ∈ 𝒜 then D else A) = C} := trivial
    exact (measurable_pi_apply (X := fun _ : Finset X => Finset X) A) hT
  · intro A hA ω
    dsimp only [Γ]
    split_ifs with h
    · exact h
    · exact hA
  · intro A hA
    change Q {ω | ω A ∈ {D : Finset X | ¬ (if D ∈ 𝒜 then D else A) ⊆ A}} = 0
    rw [hQ, hν A hA]
    refine Finset.sum_eq_zero fun C hC => ite_eq_right ?_
    simp only [Set.mem_ofPred_eq, not_not]
    split_ifs
    · exact Finset.mem_powerset.1 hC
    · exact subset_rfl
  · intro A hA C hC
    change (Q {ω | ω A ∈ {D : Finset X | (if D ∈ 𝒜 then D else A) = C}}).toReal = m A C
    rw [hQ, hν A hA, Finset.sum_eq_single_of_mem C hC]
    · by_cases hC' : C ∈ 𝒜
      · simp [hC', ENNReal.toReal_ofReal (h0 A hA C)]
      · simp [hC', h2 A hA C hC']
    · intro D _ hne
      by_cases hD : D ∈ 𝒜
      · simp [hD, hne]
      · simp [h2 A hA D hD]

open Classical in
/-- **A random consideration set and a random utility on different probability spaces** can be
realised on the product space; they are then independent, and the choice probabilities depend only
on the two distributions. -/
theorem IsRandomConsideration.prod {𝒜 : Set (Finset X)} {Ψ : Type*} [MeasurableSpace Ψ]
    {Q : Measure Ψ} {Γ : Ψ → Finset X → Finset X} (h : IsRandomConsideration 𝒜 Q Γ)
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → X → ℝ} (hU : Measurable U) :
    IsRandomConsideration 𝒜 (Q.prod P) (fun s : Ψ × Ω => Γ s.1) ∧
      Measurable (fun s : Ψ × Ω => U s.2) ∧
      IndependentTastes 𝒜 (Q.prod P) (fun s : Ψ × Ω => Γ s.1) (fun s => U s.2) ∧
      ∀ A ∈ 𝒜, ∀ x, (Q.prod P).real (choiceEvent (fun s : Ψ × Ω => Γ s.1) (fun s => U s.2) A x) =
        ∑ C ∈ A.powerset with x ∈ C, considerationLaw Q Γ A C * P.real (argmaxEvent U C x) := by
  have := h.isProb
  have hlaw : ∀ A C, considerationLaw (Q.prod P) (fun s => Γ s.1) A C =
      considerationLaw Q Γ A C := by
    intro A C
    have h3 : {s : Ψ × Ω | Γ s.1 A = C} = {ω | Γ ω A = C} ×ˢ Set.univ := by
      ext s
      simp
    rw [considerationLaw, h3, measureReal_prod_prod, probReal_univ, mul_one, considerationLaw]
  have hV : ∀ S : Set (X → ℝ), (Q.prod P).real ((fun s : Ψ × Ω => U s.2) ⁻¹' S) =
      P.real (U ⁻¹' S) := by
    intro S
    have h3 : (fun s : Ψ × Ω => U s.2) ⁻¹' S = Set.univ ×ˢ (U ⁻¹' S) := by
      ext s
      simp
    rw [h3, measureReal_prod_prod, probReal_univ, one_mul]
  have hc : IsRandomConsideration 𝒜 (Q.prod P) fun s : Ψ × Ω => Γ s.1 :=
    ⟨inferInstance, fun A hA C => measurable_fst (h.measurable A hA C),
      fun A hA s => h.mem A hA s.1,
      fun A hA => Measure.quasiMeasurePreserving_fst.ae (h.subset A hA)⟩
  have hi : IndependentTastes 𝒜 (Q.prod P) (fun s : Ψ × Ω => Γ s.1) fun s => U s.2 := by
    intro A _ C S _
    have h3 : {s : Ψ × Ω | Γ s.1 A = C} ∩ (fun s : Ψ × Ω => U s.2) ⁻¹' S =
        {ω | Γ ω A = C} ×ˢ (U ⁻¹' S) := by
      ext s
      simp
    rw [h3, measureReal_prod_prod, hlaw, hV, considerationLaw]
  refine ⟨hc, hU.comp measurable_snd, hi, fun A hA x => ?_⟩
  refine (hc.real_choiceEvent (hU.comp measurable_snd) hi hA x).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [hlaw]
  exact congrArg _ (hV (utilityEvent C x))

open Classical in
/-- **Representation with given consideration probabilities and a deterministic utility.** -/
theorem exists_rcRep_det {𝒜 : Set (Finset X)} (m : Finset X → Finset X → ℝ)
    (h0 : ∀ A ∈ 𝒜, ∀ C, 0 ≤ m A C) (h1 : ∀ A ∈ 𝒜, ∑ C ∈ A.powerset, m A C = 1)
    (h2 : ∀ A ∈ 𝒜, ∀ C, C ∉ 𝒜 → m A C = 0) (v : X → ℝ) (ρ : SCF X)
    (hρ : ∀ A ∈ 𝒜, ∀ x ∈ A,
      ρ.P A x = ∑ C ∈ A.powerset with x ∈ C ∧ ∀ y ∈ C, v y ≤ v x, m A C) :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (Γ : Ψ → Finset X → Finset X),
      RCRep 𝒜 Q Γ (fun _ => v) ρ ∧
        ∀ A ∈ 𝒜, ∀ C ∈ A.powerset, considerationLaw Q Γ A C = m A C := by
  obtain ⟨Ψ, mΨ, Q, Γ, h, hm⟩ := exists_consideration m h0 h1 h2
  refine ⟨Ψ, mΨ, Q, Γ, ⟨h, measurable_const, fun A hA x hx => ?_⟩, hm⟩
  refine Eq.trans ?_ (h.real_setOf hA fun C => x ∈ C ∧ ∀ y ∈ C, v y ≤ v x).symm
  refine (hρ A hA x hx).trans (Finset.sum_congr (by ext; simp) fun C hC => ?_)
  simp only [Finset.mem_filter] at hC
  exact (hm A hA C hC.1).symm

/-- **Without ties a random consideration set and a random utility define a stochastic choice
function**: if the utilities are one-to-one, the choice probabilities on every menu of `𝒜` sum to
one. -/
theorem exists_scf_of_injective {𝒜 : Set (Finset X)} (h𝒜 : ∀ A ∈ 𝒜, A.Nonempty) {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} (h : IsRandomConsideration 𝒜 P Γ) {U : Ω → X → ℝ}
    (hU : Measurable U) (hinj : ∀ ω, Function.Injective (U ω)) : ∃ ρ : SCF X, RCRep 𝒜 P Γ U ρ := by
  classical
  have := h.isProb
  let r : Finset X → X → ℝ := fun A x => if A ∈ 𝒜 then P.real (choiceEvent Γ U A x)
    else if hA : A.Nonempty then (if x = hA.choose then 1 else 0) else 0
  refine ⟨SCF.mk' r (fun A x _ => ?_) fun A hA => ?_, h, hU, fun A hA x hx => ?_⟩
  · dsimp only [r]
    split_ifs
    · exact measureReal_nonneg
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · by_cases hA' : A ∈ 𝒜
    · simp only [r, hA', ↓reduceIte]
      let T : Finset X → X → Set Ω := fun C x => {ω | x ∈ C ∧ ω ∈ argmaxEvent U C x}
      have hT : ∀ C x, MeasurableSet (T C x) := fun C x =>
        (MeasurableSet.const _).inter (measurableSet_argmaxEvent hU C x)
      have h1 : ∀ x, P.real (choiceEvent Γ U A x) =
          ∑ C ∈ A.powerset, P.real ({ω | Γ ω A = C} ∩ T C x) := fun x =>
        h.real_inter hA' (fun C => T C x) fun C => hT C x
      simp only [h1]
      rw [Finset.sum_comm, ← h.sum_law hA']
      refine Finset.sum_congr rfl fun C hC => ?_
      have hCA := Finset.mem_powerset.1 hC
      by_cases hC' : C ∈ 𝒜
      · rw [← measureReal_biUnion_finset]
        · congr 1
          ext ω
          simp only [Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨x, -, hω, -⟩
            exact hω
          · intro hω
            obtain ⟨x, hx, hmax⟩ := C.exists_max_image (U ω) (h𝒜 C hC')
            exact ⟨x, hCA hx, hω, hx, hmax⟩
        · intro x _ y _ hne
          refine Set.disjoint_left.2 fun ω hx hy => hne (hinj ω ?_)
          exact le_antisymm (hy.2.2 x hx.2.1) (hx.2.2 y hy.2.1)
        · exact fun x _ => (h.measurable A hA' C).inter (hT C x)
      · rw [h.law_eq_zero hA' hC']
        refine Finset.sum_eq_zero fun x _ => le_antisymm ?_ measureReal_nonneg
        exact (measureReal_mono Set.inter_subset_left).trans (h.law_eq_zero hA' hC').le
    · simp only [r, hA', ↓reduceIte, hA, ↓reduceDIte]
      rw [Finset.sum_ite_eq' A, ite_eq_left hA.choose_spec]
  · rw [SCF.mk'_apply hx]
    simp only [r, hA, ↓reduceIte]

/-- A deterministic utility that ranks the status quo last: `o` is chosen iff nothing else is
considered. -/
theorem RCRep.default {o : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {v : X → ℝ}
    {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : ∀ x, x ≠ o → v o < v x)
    {A : Finset X} (hA : o ∈ A) : ρ.P A o = considerationLaw P Γ A {o} := by
  rw [h.prob_eq A hA o hA, considerationLaw]
  congr 1
  ext ω
  have ho : o ∈ Γ ω A := h.consideration.mem A hA ω
  constructor
  · rintro ⟨-, h1⟩
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨ho, fun x hx => ?_⟩
    by_contra hne
    exact absurd (hv x hne) (not_lt.2 (h1 x hx))
  · intro h1
    have h1' : Γ ω A = {o} := h1
    refine ⟨ho, fun y hy => ?_⟩
    rw [h1', Finset.mem_singleton] at hy
    rw [hy]

/-! ### The general model has no content -/

/-- **Random consideration "does not have any bite"** (Strzalecki, p. 152; Manski, 1977): every
stochastic choice function has a random consideration representation, and the utility can be any
given deterministic function that ranks the status quo last. The set `X` is arbitrary. -/
theorem claim_11_2_no_bite (o : X) (ρ : SCF X) (v : X → ℝ) (hv : ∀ x, x ≠ o → v o < v x) :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (Γ : Ψ → Finset X → Finset X),
      RCRep (defaultMenus o) Q Γ (fun _ => v) ρ := by
  classical
  let m : Finset X → Finset X → ℝ := fun A C => ∑ x ∈ A, if C = {o, x} then ρ.P A x else 0
  have hsub : ∀ A : Finset X, o ∈ A → ∀ x ∈ A, ({o, x} : Finset X) ∈ A.powerset := by
    intro A hA x hx
    simp only [Finset.mem_powerset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hA, hx⟩
  have hswap : ∀ (A : Finset X), o ∈ A → ∀ q : Finset X → Prop,
      ∑ C ∈ A.powerset with q C, m A C = ∑ x ∈ A with q {o, x}, ρ.P A x := by
    intro A hA q
    simp only [m]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq' _ ({o, x} : Finset X)]
    simp only [Finset.mem_filter, hsub A hA x hx, true_and]
  obtain ⟨Ψ, mΨ, Q, Γ, h, -⟩ := exists_rcRep_det (𝒜 := defaultMenus o) m
    (fun A _ C => Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact ρ.nonneg A x
      · exact le_rfl)
    (fun A hA => by
      have h3 := hswap A hA fun _ => True
      simp only [Finset.filter_true] at h3
      rw [h3, ρ.sum_eq_one A ⟨o, hA⟩])
    (fun A _ C hC => Finset.sum_eq_zero fun x _ => ite_eq_right fun he => hC (by
      rw [he, mem_defaultMenus]
      exact Finset.mem_insert_self o _)) v ρ fun A hA x hx => by
        refine Eq.trans ?_ ((Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans
          (hswap A hA fun C => x ∈ C ∧ ∀ y ∈ C, v y ≤ v x)).symm
        have h3 : (A.filter fun z => x ∈ ({o, z} : Finset X) ∧
            ∀ y ∈ ({o, z} : Finset X), v y ≤ v x) = {x} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            forall_eq_or_imp, forall_eq]
          constructor
          · rintro ⟨-, h4 | h4, h5, h6⟩
            · by_contra hne
              rw [h4] at h6
              exact absurd (hv z fun h7 => hne (h7.trans h4.symm)) (not_lt.2 h6)
            · exact h4.symm
          · rintro rfl
            refine ⟨hx, Or.inr rfl, ?_, le_rfl⟩
            by_cases h4 : z = o
            · rw [h4]
            · exact (hv z h4).le
        refine Eq.trans ?_ (Finset.sum_congr (h3.symm.trans (by ext; simp)) fun _ _ => rfl)
        rw [Finset.sum_singleton]
  exact ⟨Ψ, mΨ, Q, Γ, h⟩

/-- Every stochastic choice function has a random consideration representation (Strzalecki,
p. 152). -/
theorem claim_11_2_no_bite_rc (o : X) (ρ : SCF X) : HasRC (defaultMenus o) ρ := by
  classical
  obtain ⟨Ψ, m, Q, Γ, h⟩ := claim_11_2_no_bite o ρ (fun x => if x = o then 0 else 1)
    fun x hx => by simp [hx]
  exact ⟨Ψ, m, Q, Γ, _, h⟩

/-! ### Definition 11.3: independent random consideration -/

variable [DecidableEq X]

/-- The numbers `γ` of **Definition 11.3** (Strzalecki, p. 152): they lie between zero and one, and
the status quo is always considered. The end points are allowed; results that need `0 < γ x` or
`γ x < 1` say so. -/
structure IsAttention (o : X) (γ : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ γ x
  le_one : ∀ x, γ x ≤ 1
  default : γ o = 1

/-- The distribution of **Definition 11.3** (Strzalecki, p. 152): on the menu `A` the set `C` is
considered with probability `∏_{x ∈ C} γ x ∏_{x ∈ A \ C} (1 - γ x)`. -/
def IndependentLaw (o : X) (γ : X → ℝ) (m : Finset X → Finset X → ℝ) : Prop :=
  ∀ A, o ∈ A → ∀ C, o ∈ C → C ⊆ A → m A C = (∏ x ∈ C, γ x) * ∏ x ∈ A \ C, (1 - γ x)

/-- **Definition 11.3** (Strzalecki, p. 152): `ρ ∼ IRC`, independent random consideration. As in
the book the utility may be random. -/
def HasIRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (U : Ω → X → ℝ) (γ : X → ℝ), RCRep (defaultMenus o) P Γ U ρ ∧ IsAttention o γ ∧
      IndependentLaw o γ (considerationLaw P Γ)

/-- The sum over the subsets of `A` that contain `o`, as a sum over the subsets of `A \ {o}`. -/
theorem sum_default_subsets {o : X} {A : Finset X} (hA : o ∈ A) (f : Finset X → ℝ) :
    ∑ C ∈ A.powerset with o ∈ C, f C = ∑ D ∈ (A.erase o).powerset, f (insert o D) := by
  refine Finset.sum_bij' (fun C _ => C.erase o) (fun D _ => insert o D) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    exact Finset.mem_powerset.2 (Finset.erase_subset_erase o hC.1)
  · intro D hD
    rw [Finset.mem_powerset] at hD
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, Finset.mem_insert_self o D⟩
    exact Finset.insert_subset hA (hD.trans (Finset.erase_subset o A))
  · intro C hC
    exact Finset.insert_erase (Finset.mem_filter.1 hC).2
  · intro D hD
    refine Finset.erase_insert fun h => ?_
    exact Finset.notMem_erase o A (Finset.mem_powerset.1 hD h)
  · intro C hC
    rw [Finset.insert_erase (Finset.mem_filter.1 hC).2]

/-- The probabilities of Definition 11.3 sum to one over the sets between `o` and any `D ⊆ A`,
up to the factor for the alternatives outside `D`. -/
theorem sum_independent {o : X} {γ : X → ℝ} (hγ : γ o = 1) {A D : Finset X} (hD : o ∈ D)
    (hDA : D ⊆ A) : ∑ C ∈ D.powerset with o ∈ C,
      (∏ x ∈ C, γ x) * ∏ x ∈ A \ C, (1 - γ x) = ∏ x ∈ A \ D, (1 - γ x) := by
  rw [sum_default_subsets hD]
  have h1 : ∀ E ∈ (D.erase o).powerset, (∏ x ∈ insert o E, γ x) *
      ∏ x ∈ A \ insert o E, (1 - γ x) = ((∏ x ∈ E, γ x) * ∏ x ∈ D.erase o \ E, (1 - γ x)) *
        ∏ x ∈ A \ D, (1 - γ x) := by
    intro E hE
    have hE' := Finset.mem_powerset.1 hE
    have ho : o ∉ E := fun h => Finset.notMem_erase o D (hE' h)
    have h2 : A \ insert o E = (D.erase o \ E) ∪ (A \ D) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨h3, h4⟩
        push Not at h4
        by_cases h5 : x ∈ D
        · exact Or.inl ⟨⟨h4.1, h5⟩, h4.2⟩
        · exact Or.inr ⟨h3, h5⟩
      · rintro (⟨⟨h3, h4⟩, h5⟩ | ⟨h3, h4⟩)
        · exact ⟨hDA h4, fun h => h.elim h3 h5⟩
        · refine ⟨h3, fun h => h4 ?_⟩
          rcases h with rfl | h
          · exact hD
          · exact Finset.mem_of_mem_erase (hE' h)
    have h3 : Disjoint (D.erase o \ E) (A \ D) := by
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hx).1)
    rw [Finset.prod_insert ho, hγ, one_mul, h2, Finset.prod_union h3, mul_assoc]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.prod_add]
  simp

/-- **Under independent consideration only the status quo is considered with probability
`∏_{x ∈ A \ {o}} (1 - γ x)`** (Strzalecki, p. 152). -/
theorem claim_11_2_only_default {o : X} {γ : X → ℝ} (hγ : IsAttention o γ)
    {m : Finset X → Finset X → ℝ} (hm : IndependentLaw o γ m) {A : Finset X} (hA : o ∈ A) :
    m A {o} = ∏ x ∈ A \ {o}, (1 - γ x) := by
  rw [hm A hA {o} (Finset.mem_singleton_self o) (Finset.singleton_subset_iff.2 hA),
    Finset.prod_singleton, hγ.default, one_mul]

/-- **Under independent consideration the events `x ∈ Γ(A)` are independent and have the
probabilities `γ x`** (Strzalecki, p. 152): all alternatives of `D ⊆ A` are considered with
probability `∏_{x ∈ D} γ x`. For `D = {x}` this is the probability that `x` is considered. -/
theorem claim_11_2_independent {o : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {γ : X → ℝ}
    (h : IsRandomConsideration (defaultMenus o) P Γ) (hγ : IsAttention o γ)
    (hm : IndependentLaw o γ (considerationLaw P Γ)) {A D : Finset X} (hA : o ∈ A)
    (hD : D ⊆ A) : P.real {ω | D ⊆ Γ ω A} = ∏ x ∈ D, γ x := by
  have key : ∀ D : Finset X, o ∉ D → D ⊆ A → P.real {ω | D ⊆ Γ ω A} = ∏ x ∈ D, γ x := by
    intro D hoD hD
    refine (h.real_setOf hA fun C => D ⊆ C).trans ?_
    -- sets that contain `D ∪ {o}` correspond to subsets of the rest
    have h1 : ∑ C ∈ A.powerset with D ⊆ C, considerationLaw P Γ A C =
        ∑ C ∈ (A \ D).powerset with o ∈ C, considerationLaw P Γ A (D ∪ C) := by
      symm
      refine Finset.sum_bij_ne_zero (fun C _ _ => D ∪ C) ?_ ?_ ?_ ?_
      · intro C hC _
        rw [Finset.mem_filter, Finset.mem_powerset] at hC
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, Finset.subset_union_left⟩
        exact Finset.union_subset hD (hC.1.trans Finset.sdiff_subset)
      · intro C hC _ C' hC' _ he
        rw [Finset.mem_filter, Finset.mem_powerset] at hC hC'
        have h3 : ∀ E : Finset X, E ⊆ A \ D → (D ∪ E) \ D = E := by
          intro E hE
          rw [Finset.union_sdiff_left]
          exact Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_left.2 fun x hx hx' =>
            (Finset.mem_sdiff.1 (hE hx)).2 hx')
        rw [← h3 C hC.1, ← h3 C' hC'.1]
        exact congrArg (· \ D) he
      · intro C hC hne
        rw [Finset.mem_filter, Finset.mem_powerset] at hC
        have h3 : D ∪ C \ D = C := Finset.union_sdiff_of_subset hC.2
        have hoC : o ∈ C := by
          by_contra hoC
          exact hne (h.law_eq_zero hA hoC)
        refine ⟨C \ D, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩, ?_, h3⟩
        · exact Finset.sdiff_subset_sdiff hC.1 subset_rfl
        · exact Finset.mem_sdiff.2 ⟨hoC, hoD⟩
        · rwa [h3]
      · intro C _ _
        rfl
    refine Eq.trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl) (h1.trans ?_)
    have h2 : ∀ C ∈ (A \ D).powerset.filter (o ∈ ·), considerationLaw P Γ A (D ∪ C) =
        (∏ x ∈ D, γ x) * ((∏ x ∈ C, γ x) * ∏ x ∈ (A \ D) \ C, (1 - γ x)) := by
      intro C hC
      rw [Finset.mem_filter, Finset.mem_powerset] at hC
      rw [hm A hA (D ∪ C) (Finset.mem_union_right D hC.2)
        (Finset.union_subset hD (hC.1.trans Finset.sdiff_subset)),
        Finset.prod_union (Finset.disjoint_left.2 fun x hx hx' =>
          (Finset.mem_sdiff.1 (hC.1 hx')).2 hx), Finset.sdiff_sdiff_left', mul_assoc]
      congr 3
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum,
      sum_independent hγ.default (Finset.mem_sdiff.2 ⟨hA, hoD⟩) subset_rfl]
    simp
  by_cases hoD : o ∈ D
  · have h1 := key (D.erase o) (Finset.notMem_erase o D) ((Finset.erase_subset o D).trans hD)
    have h2 : {ω | D ⊆ Γ ω A} = {ω | D.erase o ⊆ Γ ω A} := by
      ext ω
      refine ⟨fun h3 => (Finset.erase_subset o D).trans h3, fun h3 x hx => ?_⟩
      by_cases hxo : x = o
      · rw [hxo]
        exact h.mem A hA ω
      · exact h3 (Finset.mem_erase.2 ⟨hxo, hx⟩)
    rw [h2, h1, ← Finset.mul_prod_erase D γ hoD, hγ.default, one_mul]
  · exact key D hoD hD

/-- The numbers of Definition 11.3, extended by zero. -/
noncomputable def independentWeights (o : X) (γ : X → ℝ) (A C : Finset X) : ℝ :=
  if o ∈ C then (∏ x ∈ C, γ x) * ∏ x ∈ A \ C, (1 - γ x) else 0

theorem independentWeights_nonneg {o : X} {γ : X → ℝ} (hγ : IsAttention o γ) (A C : Finset X) :
    0 ≤ independentWeights o γ A C := by
  rw [independentWeights]
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun x _ => hγ.nonneg x)
      (Finset.prod_nonneg fun x _ => sub_nonneg.2 (hγ.le_one x))
  · exact le_rfl

/-- **The formula of Definition 11.3 defines a probability distribution** (Strzalecki, p. 152). -/
theorem claim_11_2_irc_distribution {o : X} {γ : X → ℝ} (hγ : IsAttention o γ) {A : Finset X}
    (hA : o ∈ A) : ∑ C ∈ A.powerset, independentWeights o γ A C = 1 := by
  simp only [independentWeights]
  rw [← Finset.sum_filter, sum_independent hγ.default hA subset_rfl]
  simp

/-! ### Definitions 11.5 and 11.7: constant and Luce random consideration -/

omit [DecidableEq X] in
open Classical in
/-- The intersection `B ∩ A` of a set and a menu, as a menu (Strzalecki, p. 152). -/
noncomputable def traceMenu (B : Set X) (A : Finset X) : Finset X := A.filter (· ∈ B)

omit [DecidableEq X] in
theorem mem_traceMenu {B : Set X} {A : Finset X} {x : X} :
    x ∈ traceMenu B A ↔ x ∈ A ∧ x ∈ B := by
  classical
  exact Finset.mem_filter

omit [DecidableEq X] in
/-- **Definition 11.5** (Strzalecki, p. 152): `ρ ∼ CRC`, constant random consideration. There is a
random menu `B` with values in `𝒜ᵒ` such that the consideration set on every menu `A` is
`B ∩ A`. -/
def HasCRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Ω → Finset X) (U : Ω → X → ℝ),
    RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) U ρ

omit [DecidableEq X] in
/-- Definition 11.5 where `B` may be any random subset of `X`, finite or not. For a finite set `X`
this is the same as `HasCRC` (`hasCRCSet_iff`). -/
def HasCRCSet (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Ω → Set X) (U : Ω → X → ℝ),
    RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) U ρ

omit [DecidableEq X] in
/-- For a finite set `X` every subset is a menu. -/
theorem hasCRCSet_iff [Finite X] (o : X) (ρ : SCF X) : HasCRCSet o ρ ↔ HasCRC o ρ := by
  classical
  constructor
  · rintro ⟨Ω, m, P, B, U, h⟩
    refine ⟨Ω, m, P, fun ω => (B ω).toFinite.toFinset, U, ?_⟩
    simpa using h
  · rintro ⟨Ω, m, P, B, U, h⟩
    exact ⟨Ω, m, P, fun ω => B ω, U, h⟩

/-- The sum of the weights of the sets considered in the menu `A` (Strzalecki, p. 153). -/
def luceTotal (o : X) (α : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ C ∈ A.powerset with o ∈ C, α C

/-- The distribution of **Definition 11.7** (Strzalecki, p. 153): positive weights `α`, and on the
menu `A` the set `C ⊆ A` is considered with probability `α_C / ∑_{C' ⊆ A} α_{C'}`; the sums are
over sets that contain `o`. -/
def LuceLaw (o : X) (α : Finset X → ℝ) (m : Finset X → Finset X → ℝ) : Prop :=
  (∀ C, o ∈ C → 0 < α C) ∧
    ∀ A, o ∈ A → ∀ C, o ∈ C → C ⊆ A → m A C = α C / luceTotal o α A

/-- **Definition 11.7** (Strzalecki, p. 153): `ρ` has a Luce random consideration representation,
`ρ ∼ LRC`. -/
def HasLRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (U : Ω → X → ℝ) (α : Finset X → ℝ), RCRep (defaultMenus o) P Γ U ρ ∧
      LuceLaw o α (considerationLaw P Γ)

theorem luceTotal_pos {o : X} {α : Finset X → ℝ} (hα : ∀ C, o ∈ C → 0 < α C) {A : Finset X}
    (hA : o ∈ A) : 0 < luceTotal o α A := by
  refine Finset.sum_pos (fun C hC => hα C (Finset.mem_filter.1 hC).2) ⟨A, ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset_self A, hA⟩

/-- **Definition 11.7 as printed cannot be satisfied** if there is an alternative besides the
status quo: the book asks for the Luce formula for every `C ∈ 𝒜ᵒ`, also for `C` that are not
contained in `A`; such sets have probability zero, but the formula gives a positive number. -/
theorem definition_11_7_printed_false {o x : X} (hx : x ≠ o) {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} (h : IsRandomConsideration (defaultMenus o) P Γ) :
    ¬ ∃ α : Finset X → ℝ, (∀ C, o ∈ C → 0 < α C) ∧ ∀ A, o ∈ A → ∀ C, o ∈ C →
      considerationLaw P Γ A C = α C / luceTotal o α A := by
  rintro ⟨α, h0, h1⟩
  have ho : o ∈ ({o} : Finset X) := Finset.mem_singleton_self o
  have hC : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
  have h2 := h1 {o} ho {o, x} hC
  rw [h.law_eq_zero_of_not_subset ho fun hs => hx (by
    have := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
    exact Finset.mem_singleton.1 this)] at h2
  exact (div_pos (h0 _ hC) (luceTotal_pos h0 ho)).ne h2

/-- The formula of Definition 11.7 defines a probability distribution. -/
theorem claim_11_2_lrc_distribution {o : X} {α : Finset X → ℝ} (hα : ∀ C, o ∈ C → 0 < α C)
    {A : Finset X} (hA : o ∈ A) :
    ∑ C ∈ A.powerset, (if o ∈ C then α C / luceTotal o α A else 0) = 1 := by
  rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self (luceTotal_pos hα hA).ne'

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Relations between the models of random consideration

Strzalecki, *Stochastic Choice Theory*, Section 11.2 (pp. 152-154): the sleeping agent
(Example 11.4), Proposition 11.6 (independent consideration is constant consideration, and constant
consideration is random utility), Remark 11.10, Definition 11.11 (monotone consideration) and the
claim that the three models of the section are monotone.

* Proposition 11.6, first half: as printed it is false, because Definition 11.2 lets the utility be
  correlated with the consideration set (`proposition_11_6_printed_false`), and because a random
  menu is finite, so that it also fails for infinite `X` (`proposition_11_6_infinite_false`). It is
  true for a finite set `X` if utility and consideration are independent, in particular if the
  utility is deterministic; and for every `X` if `B` may be an infinite set.
* The random utility representation in the second half is a representation on the menus that contain
  the status quo (`HasDefaultRU`), because `ρ` is only defined there. For a finite set `X` this is
  the same as being the restriction of a random utility model on all menus
  (`hasDefaultRU_iff`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω]

/-! ### Random sets -/

/-- A random set that always contains the status quo gives a random consideration set. -/
theorem isRandomConsideration_trace {o : X} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → Set X} (hB : ∀ x, MeasurableSet {ω | x ∈ B ω}) (ho : ∀ ω, o ∈ B ω) :
    IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω) := by
  refine ⟨inferInstance, fun A _ C => ?_, fun A hA ω => mem_traceMenu.2 ⟨hA, ho ω⟩,
    fun A _ => Filter.Eventually.of_forall fun ω x hx => (mem_traceMenu.1 hx).1⟩
  have h1 : {ω | traceMenu (B ω) A = C} =
      ({_ω | C ⊆ A} ∩ ⋂ x ∈ A, {ω | x ∈ B ω ↔ x ∈ C}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro rfl
      exact ⟨fun x hx => (mem_traceMenu.1 hx).1,
        fun x hx => ⟨fun h => mem_traceMenu.2 ⟨hx, h⟩, fun h => (mem_traceMenu.1 h).2⟩⟩
    · rintro ⟨h2, h3⟩
      ext x
      rw [mem_traceMenu]
      exact ⟨fun h => (h3 x h.1).1 h.2, fun h => ⟨h2 h, (h3 x (h2 h)).2 h⟩⟩
  rw [h1]
  refine (MeasurableSet.const _).inter (Finset.measurableSet_biInter A fun x _ => ?_)
  by_cases hx : x ∈ C
  · simpa [hx] using hB x
  · have h2 : {ω | x ∈ B ω ↔ x ∈ C} = {ω | x ∈ B ω}ᶜ := by
      ext ω
      simp [hx]
    rw [h2]
    exact (hB x).compl

/-- In a constant random consideration representation the status quo belongs to the random set. -/
theorem default_mem_of_trace {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) (ω : Ω) : o ∈ B ω :=
  (mem_traceMenu.1 (mem_defaultMenus.1 (h.mem {o} (Finset.mem_singleton_self o) ω))).2

/-- In a constant random consideration representation the events `x ∈ B` are measurable. -/
theorem measurableSet_mem_of_trace {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) (x : X) :
    MeasurableSet {ω | x ∈ B ω} := by
  classical
  have h1 : {ω | x ∈ B ω} = {ω | traceMenu (B ω) {o, x} = {o, x}} := by
    ext ω
    have ho := default_mem_of_trace h ω
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_traceMenu, Finset.mem_insert,
      Finset.mem_singleton, and_iff_left_iff_imp]
    refine ⟨fun hx y hy => ?_, fun h2 => h2 x (Or.inr rfl)⟩
    rcases hy with rfl | rfl
    · exact ho
    · exact hx
  rw [h1]
  exact h.measurable _ (Finset.mem_insert_self o _) _

/-- **Independent random sets exist**: a random set `B ∋ o` that contains every `x` with probability
`γ x`, independently, so that the sets `B ∩ A` have the distribution of Definition 11.3. The set
`X` is arbitrary. -/
theorem exists_independent_set [DecidableEq X] {o : X} {γ : X → ℝ} (hγ : IsAttention o γ) :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (B : Ψ → Set X),
      IsRandomConsideration (defaultMenus o) Q (fun ω => traceMenu (B ω)) ∧
        IndependentLaw o γ (considerationLaw Q fun ω => traceMenu (B ω)) := by
  let ν : X → Measure Bool := fun x =>
    ENNReal.ofReal (γ x) • Measure.dirac true + ENNReal.ofReal (1 - γ x) • Measure.dirac false
  have hν : ∀ x, IsProbabilityMeasure (ν x) := by
    intro x
    refine ⟨?_⟩
    simp only [ν, Measure.coe_add, Pi.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (hγ.nonneg x) (sub_nonneg.2 (hγ.le_one x))]
    simp
  have hν1 : ∀ x, (ν x).real {true} = γ x := by
    intro x
    simp [ν, measureReal_def, ENNReal.toReal_ofReal (hγ.nonneg x)]
  have hν0 : ∀ x, (ν x).real {false} = 1 - γ x := by
    intro x
    simp [ν, measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.2 (hγ.le_one x))]
  let Q : Measure (X → Bool) := Measure.infinitePi ν
  let B : (X → Bool) → Set X := fun b => {x | x = o ∨ b x = true}
  have hB : ∀ x, MeasurableSet {b : X → Bool | x ∈ B b} := by
    intro x
    exact (MeasurableSet.const _).union
      (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)
  refine ⟨X → Bool, inferInstance, Q, B, isRandomConsideration_trace hB fun _ => Or.inl rfl, ?_⟩
  intro A hA C hC hCA
  let t : X → Set Bool := fun x => if x = o then Set.univ else if x ∈ C then {true} else {false}
  have h1 : {b : X → Bool | traceMenu (B b) A = C} = Set.pi (A : Set X) t := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.ext_iff, mem_traceMenu]
    constructor
    · intro h x hx
      by_cases hxo : x = o
      · simp [t, hxo]
      · by_cases hxC : x ∈ C
        · rcases ((h x).2 hxC).2 with h2 | h2
          · exact absurd h2 hxo
          · simp [t, hxo, hxC, h2]
        · have h2 : b x ≠ true := fun h2 => hxC ((h x).1 ⟨hx, Or.inr h2⟩)
          simp [t, hxo, hxC, h2]
    · intro h x
      constructor
      · rintro ⟨hx, h2⟩
        by_contra hxC
        have hxo : x ≠ o := fun he => hxC (he ▸ hC)
        have h3 := h x hx
        rcases h2 with h2 | h2
        · exact hxo h2
        · simp [t, hxo, hxC, h2] at h3
      · intro hxC
        refine ⟨hCA hxC, ?_⟩
        by_cases hxo : x = o
        · exact Or.inl hxo
        · have h3 := h x (hCA hxC)
          simp only [t, hxo, hxC, ↓reduceIte, Set.mem_singleton_iff] at h3
          exact Or.inr h3
  have h2 : ∀ x, (ν x).real (t x) = if x ∈ C then γ x else 1 - γ x := by
    intro x
    by_cases hxo : x = o
    · simp only [t, hxo, hC, ↓reduceIte, hγ.default, probReal_univ]
    · by_cases hxC : x ∈ C
      · simp only [t, hxo, hxC, ↓reduceIte, hν1]
      · simp only [t, hxo, hxC, ↓reduceIte, hν0]
  rw [considerationLaw, h1, measureReal_def,
    Measure.infinitePi_pi ν fun x _ => MeasurableSet.of_discrete, ENNReal.toReal_prod]
  change ∏ x ∈ A, (ν x).real (t x) = _
  simp only [h2]
  rw [← Finset.prod_sdiff hCA, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun x hx => ite_eq_left hx
  · exact Finset.prod_congr rfl fun x hx => ite_eq_right (Finset.mem_sdiff.1 hx).2

/-! ### Proposition 11.6, first half -/

/-- If two random consideration sets have the same distributions, utility being independent, then
they give the same choice probabilities. -/
theorem RCRep.transfer {𝒜 : Set (Finset X)} {P : Measure Ω} {Γ : Ω → Finset X → Finset X}
    {U : Ω → X → ℝ} {ρ : SCF X} (h : RCRep 𝒜 P Γ U ρ) (hi : IndependentTastes 𝒜 P Γ U)
    {Ψ : Type*} [MeasurableSpace Ψ] {Q : Measure Ψ} {Δ : Ψ → Finset X → Finset X}
    (hΔ : IsRandomConsideration 𝒜 Q Δ)
    (hlaw : ∀ A ∈ 𝒜, ∀ C ∈ 𝒜, C ⊆ A → considerationLaw Q Δ A C = considerationLaw P Γ A C) :
    RCRep 𝒜 (Q.prod P) (fun s => Δ s.1) (fun s => U s.2) ρ := by
  classical
  have := h.consideration.isProb
  obtain ⟨h1, h2, -, h3⟩ := hΔ.prod P h.measurable
  refine ⟨h1, h2, fun A hA x hx => ?_⟩
  refine (h.prob_eq A hA x hx).trans ((h.consideration.real_choiceEvent h.measurable hi hA x).trans
    (Eq.trans ?_ (h3 A hA x).symm))
  refine Finset.sum_congr rfl fun C hC => ?_
  by_cases hC' : C ∈ 𝒜
  · rw [hlaw A hA C hC' (Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1)]
  · rw [h.consideration.law_eq_zero hA hC', hΔ.law_eq_zero hA hC']

/-- **Proposition 11.6, first half, for an arbitrary set `X`** (Strzalecki, p. 152): an
independent random consideration representation with utility independent of consideration has a
constant random consideration representation, if the random set `B` may be infinite. -/
theorem proposition_11_6_irc_crc_set [DecidableEq X] {Ω : Type u} [MeasurableSpace Ω] {o : X}
    {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {U : Ω → X → ℝ} {ρ : SCF X} {γ : X → ℝ}
    (h : RCRep (defaultMenus o) P Γ U ρ) (hi : IndependentTastes (defaultMenus o) P Γ U)
    (hγ : IsAttention o γ) (hm : IndependentLaw o γ (considerationLaw P Γ)) : HasCRCSet o ρ := by
  obtain ⟨Ψ, m, Q, B, h1, h2⟩ := exists_independent_set hγ
  refine ⟨Ψ × Ω, inferInstance, Q.prod P, fun s => B s.1, fun s => U s.2, h.transfer hi h1 ?_⟩
  intro A hA C hC hCA
  rw [h2 A hA C hC hCA, hm A hA C hC hCA]

/-- **Proposition 11.6, first half** (Strzalecki, p. 152), for a finite set `X`: an independent
random consideration representation in which utility is independent of consideration, for example
deterministic, has a constant random consideration representation. -/
theorem proposition_11_6_irc_crc [Finite X] [DecidableEq X] {Ω : Type u} [MeasurableSpace Ω]
    {o : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {U : Ω → X → ℝ} {ρ : SCF X} {γ : X → ℝ}
    (h : RCRep (defaultMenus o) P Γ U ρ) (hi : IndependentTastes (defaultMenus o) P Γ U)
    (hγ : IsAttention o γ) (hm : IndependentLaw o γ (considerationLaw P Γ)) : HasCRC o ρ :=
  (hasCRCSet_iff o ρ).1 (proposition_11_6_irc_crc_set h hi hγ hm)

/-! ### Proposition 11.6, second half -/

/-- `ρ` has a random utility representation on the menus that contain the status quo. -/
def HasDefaultRU (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ),
    IsProbabilityMeasure P ∧ Measurable U ∧
      ∀ A, o ∈ A → ∀ x ∈ A, ρ.P A x = P.real (argmaxEvent U A x)

/-- **Proposition 11.6, second half** (Strzalecki, p. 152): constant random consideration has a
random utility representation. The set `X` is arbitrary, the utility may be random and correlated
with consideration, and the random set may be infinite. -/
theorem proposition_11_6_crc_ru_set {o : X} {ρ : SCF X} (h : HasCRCSet o ρ) :
    HasDefaultRU o ρ := by
  classical
  obtain ⟨Ω, m, P, B, U, h⟩ := h
  have hB := measurableSet_mem_of_trace h.consideration
  have ho := default_mem_of_trace h.consideration
  have hU := measurable_pi_iff.1 h.measurable
  refine ⟨Ω, m, P, fun ω x => if x ∈ B ω then Real.arctan (U ω x) else -2,
    h.consideration.isProb, measurable_pi_iff.2 fun x =>
      Measurable.ite (hB x) (Real.continuous_arctan.measurable.comp (hU x)) measurable_const, ?_⟩
  intro A hA x hx
  rw [h.prob_eq A hA x hx]
  congr 1
  ext ω
  have hlow : ∀ t, -2 < Real.arctan t := fun t => by
    linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four]
  constructor
  · rintro ⟨h1, h2⟩ y hy
    have hxB := (mem_traceMenu.1 h1).2
    simp only [hxB, ↓reduceIte]
    split_ifs with hyB
    · exact Real.arctan_strictMono.monotone (h2 y (mem_traceMenu.2 ⟨hy, hyB⟩))
    · exact (hlow _).le
  · intro h1
    have hxB : x ∈ B ω := by
      by_contra hxB
      have h2 := h1 o hA
      simp only [hxB, ho ω, ↓reduceIte] at h2
      exact absurd (hlow _) (not_lt.2 h2)
    refine ⟨mem_traceMenu.2 ⟨hx, hxB⟩, fun y hy => ?_⟩
    have h2 := h1 y (mem_traceMenu.1 hy).1
    simp only [hxB, (mem_traceMenu.1 hy).2, ↓reduceIte] at h2
    exact Real.arctan_strictMono.le_iff_le.1 h2

/-- **Proposition 11.6, second half** (Strzalecki, p. 152), with a random menu as in
Definition 11.5. -/
theorem proposition_11_6_crc_ru {o : X} {ρ : SCF X} (h : HasCRC o ρ) : HasDefaultRU o ρ := by
  obtain ⟨Ω, m, P, B, U, h⟩ := h
  exact proposition_11_6_crc_ru_set ⟨Ω, m, P, fun ω => B ω, U, h⟩

/-- **Random utility on the menus with the status quo**, for a finite set `X`: `ρ` has such a
representation iff it agrees on these menus with a random utility model for all menus. -/
theorem hasDefaultRU_iff [Finite X] (o : X) (ρ : SCF X) : HasDefaultRU o ρ ↔
    ∃ τ : SCF X, HasRU τ ∧ ∀ A, o ∈ A → ∀ x ∈ A, τ.P A x = ρ.P A x := by
  constructor
  · rintro ⟨Ω, m, P, U, hP, hU, h⟩
    obtain ⟨τ, hτ⟩ := claim_1_6_uniform_well_defined P hU
    refine ⟨τ, ?_, fun A hA => ?_⟩
    · obtain ⟨Ψ, m', Q, W, hW⟩ := hτ.exists_tieBreaker
      exact hW.hasRU
    · have hle : ∀ x ∈ A, τ.P A x ≤ ρ.P A x := by
        intro x hx
        rw [hτ.prob_eq A x hx, h A hA x hx,
          ← integral_indicator_one (measurableSet_argmaxEvent hU A x)]
        refine integral_mono (integrable_uniformChoice hU A x)
          ((integrable_const (1 : ℝ)).indicator (measurableSet_argmaxEvent hU A x)) fun ω => ?_
        by_cases hω : ω ∈ argmaxEvent U A x
        · rw [Set.indicator_of_mem hω]
          have hm : x ∈ maximizers (U ω) A := mem_maximizers.2 ⟨hx, hω⟩
          simp only [uniformChoice, hm, ↓reduceIte]
          exact Nat.cast_inv_le_one _
        · rw [Set.indicator_of_notMem hω]
          have hm : x ∉ maximizers (U ω) A := fun hm => hω (mem_maximizers.1 hm).2
          simp only [uniformChoice, hm, ↓reduceIte, le_refl]
      refine (Finset.sum_eq_sum_iff_of_le hle).1 ?_
      rw [τ.sum_eq_one A ⟨o, hA⟩, ρ.sum_eq_one A ⟨o, hA⟩]
  · rintro ⟨τ, ⟨Ω, m, P, U, h⟩, h1⟩
    exact ⟨Ω, m, P, U, h.isProb, h.measurable, fun A hA x hx =>
      (h1 A hA x hx).symm.trans (h.prob_eq A x hx)⟩

/-- A random utility representation on the menus with the status quo implies regularity there. -/
theorem HasDefaultRU.regular {o : X} {ρ : SCF X} (h : HasDefaultRU o ρ) {A B : Finset X}
    (hA : o ∈ A) (hAB : A ⊆ B) {x : X} (hx : x ∈ A) : ρ.P B x ≤ ρ.P A x := by
  obtain ⟨Ω, m, P, U, hP, -, h⟩ := h
  rw [h A hA x hx, h B (hAB hA) x (hAB hx)]
  exact measureReal_mono fun ω hω y hy => hω y (hAB hy)

/-! ### Counterexamples to the first half -/

/-- The utility in the counterexample to Proposition 11.6: alternative `1` is better than the status
quo `0` in the states `0` and `1`, and alternative `2` is always the worst. -/
noncomputable def correlatedUtility (ω : Fin 4) (x : Fin 3) : ℝ :=
  if x = 0 then 1 else if x = 2 then 0 else if ω = 0 ∨ ω = 1 then 2 else 1 / 2

/-- The consideration set in the counterexample to Proposition 11.6: on `{0, 1}` the alternative
`1` is considered when it is worse than the status quo, on `{0, 1, 2}` when it is better. -/
def correlatedMenu (ω : Fin 4) (A : Finset (Fin 3)) : Finset (Fin 3) :=
  if A = {0, 1} then (if ω = 2 ∨ ω = 3 then {0, 1} else {0})
  else A.filter fun x => x = 0 ∨ (x = 1 ∧ (ω = 0 ∨ ω = 1)) ∨ (x = 2 ∧ (ω = 0 ∨ ω = 2))

/-- The consideration probabilities in the counterexample to Proposition 11.6. -/
noncomputable def correlatedAttention (x : Fin 3) : ℝ := if x = 0 then 1 else 1 / 2

/-- **Proposition 11.6 is false as printed**, even for three alternatives and `γ x = 1/2`:
Definition 11.2 allows the utility to be correlated with consideration, in a way that depends on
the menu. There is a `ρ` with an independent random consideration representation that has no
constant random consideration representation and no random utility representation. -/
theorem proposition_11_6_printed_false : ∃ ρ : SCF (Fin 3),
    HasIRC 0 ρ ∧ ¬ HasCRC 0 ρ ∧ ¬ HasDefaultRU 0 ρ := by
  have h0 : ∀ _ : Fin 4, (0 : ℝ) ≤ 1 / 4 := fun _ => by norm_num
  have := isProbabilityMeasure_finiteLaw h0 (by norm_num)
  let P : Measure (Fin 4) := finiteLaw fun _ => 1 / 4
  have hc : IsRandomConsideration (defaultMenus (0 : Fin 3)) P correlatedMenu := by
    refine ⟨this, fun _ _ _ => MeasurableSet.of_discrete, ?_, fun A _ => ?_⟩
    · have key : ∀ A : Finset (Fin 3), 0 ∈ A → ∀ ω, 0 ∈ correlatedMenu ω A := by decide
      exact key
    · have key : ∀ (A : Finset (Fin 3)) (ω : Fin 4), correlatedMenu ω A ⊆ A := by decide
      exact Filter.Eventually.of_forall (key A)
  have hU : Measurable correlatedUtility := measurable_of_finite _
  have hinj : ∀ ω, Function.Injective (correlatedUtility ω) := by
    intro ω x y hxy
    fin_cases x <;> fin_cases y <;> simp [correlatedUtility] at hxy ⊢ <;>
      split_ifs at hxy <;> norm_num at hxy
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) hc hU hinj
  have hlaw : IndependentLaw 0 correlatedAttention (considerationLaw P correlatedMenu) := by
    intro A hA C hC hCA
    rw [considerationLaw, finiteLaw_real_setOf h0]
    have key : ∀ A : Finset (Fin 3), 0 ∈ A → ∀ C, 0 ∈ C → C ⊆ A →
        (∑ ω : Fin 4 with correlatedMenu ω A = C, (1 / 4 : ℚ)) =
          (∏ x ∈ C, if x = 0 then 1 else 1 / 2) *
            ∏ x ∈ A \ C, (1 - if x = 0 then 1 else 1 / 2) := by
      decide +kernel
    have h1 := congrArg (Rat.cast : ℚ → ℝ) (key A hA C hC hCA)
    push_cast at h1
    have h2 : ∀ x : Fin 3, ((if x = 0 then 1 else 1 / 2 : ℚ) : ℝ) = correlatedAttention x := by
      intro x
      rw [correlatedAttention]
      split_ifs <;> norm_num
    simpa only [h2] using h1
  have hatt : IsAttention 0 correlatedAttention := by
    refine ⟨fun x => ?_, fun x => ?_, by simp [correlatedAttention]⟩ <;>
      · rw [correlatedAttention]
        split_ifs <;> norm_num
  have hru : ¬ HasDefaultRU 0 ρ := by
    intro h
    have h1 := h.regular (A := {0, 1}) (B := {0, 1, 2}) (x := 1) (by decide) (by decide) (by decide)
    have m1 : ({0, 1} : Finset (Fin 3)) ∈ defaultMenus (0 : Fin 3) :=
      mem_defaultMenus.2 (by decide)
    have m2 : ({0, 1, 2} : Finset (Fin 3)) ∈ defaultMenus (0 : Fin 3) :=
      mem_defaultMenus.2 (by decide)
    rw [hρ.prob_eq {0, 1} m1 1 (by decide), hρ.prob_eq {0, 1, 2} m2 1 (by decide)] at h1
    have h2 : choiceEvent correlatedMenu correlatedUtility {0, 1} 1 = ∅ := by
      ext ω
      simp only [choiceEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h3 h4
      have h5 := h4 0 (hc.mem {0, 1} m1 ω)
      fin_cases ω <;> simp [correlatedMenu, correlatedUtility] at h3 h5
      · norm_num at h5
      · norm_num at h5
    have h3 : ({0} : Set (Fin 4)) ⊆ choiceEvent correlatedMenu correlatedUtility {0, 1, 2} 1 := by
      rintro ω rfl
      refine ⟨by decide, fun y _ => ?_⟩
      fin_cases y <;> norm_num [correlatedUtility]
    have h4 : P.real {0} ≤ 0 := by
      rw [h2, measureReal_empty] at h1
      exact (measureReal_mono h3).trans h1
    have h5 : P.real {0} = 1 / 4 := by
      have h6 := finiteLaw_real_setOf h0 (· = 0)
      rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)] at h6
      exact h6
    rw [h5] at h4
    norm_num at h4
  exact ⟨ρ, ⟨Fin 4, inferInstance, P, _, _, _, hρ, hatt, hlaw⟩,
    fun h => hru (proposition_11_6_crc_ru h), hru⟩

/-- **Proposition 11.6 also fails for infinite `X`**, even with a deterministic utility that ranks
the status quo last: Definition 11.5 asks for a random menu, that is, a finite set. If infinitely
many alternatives are considered with probability `1/2`, independently, then the random set is
infinite with positive probability. -/
theorem proposition_11_6_infinite_false : ∃ ρ : SCF ℕ,
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset ℕ → Finset ℕ)
      (γ : ℕ → ℝ), RCRep (defaultMenus 0) P Γ (fun _ n => (n : ℝ)) ρ ∧ IsAttention 0 γ ∧
        IndependentLaw 0 γ (considerationLaw P Γ)) ∧ ¬ HasCRC 0 ρ := by
  have hγ : IsAttention (0 : ℕ) fun n => if n = 0 then 1 else 1 / 2 := by
    refine ⟨fun x => ?_, fun x => ?_, by simp⟩ <;>
      · split_ifs <;> norm_num
  obtain ⟨Ω, m, P, B, h1, h2⟩ := exists_independent_set hγ
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ n => (n : ℝ)) measurable_const fun _ => Nat.cast_injective
  refine ⟨ρ, ⟨Ω, m, P, _, _, hρ, hγ, h2⟩, ?_⟩
  have hhalf : ∀ n : ℕ, n ≠ 0 → ρ.P {0, n} n = 1 / 2 := by
    intro n hn
    have h3 := ρ.pair_add hn.symm
    rw [hρ.default (fun x hx => by exact_mod_cast Nat.pos_of_ne_zero hx)
      (Finset.mem_insert_self 0 _),
      claim_11_2_only_default hγ h2 (Finset.mem_insert_self 0 _)] at h3
    have h4 : ({0, n} : Finset ℕ) \ {0} = {n} := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hn⟩
    rw [h4, Finset.prod_singleton, ite_eq_right hn] at h3
    linarith
  rintro ⟨Ω', m', Q, B', U, hQ⟩
  have := hQ.consideration.isProb
  have hB := measurableSet_mem_of_trace hQ.consideration
  let T : ℕ → Set Ω' := fun k => ⋃ n ∈ {n | k ≤ n}, {ω | n ∈ (B' ω : Set ℕ)}
  have hT : ∀ k, MeasurableSet (T k) := fun k =>
    MeasurableSet.biUnion (Set.to_countable _) fun n _ => hB n
  have hanti : Antitone T := fun j k hjk =>
    Set.biUnion_subset_biUnion_left fun n hn => le_trans hjk hn
  have hempty : ⋂ k, T k = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨(B' ω).sup id + 1, fun h => ?_⟩
    obtain ⟨n, hn, hω⟩ := Set.mem_iUnion₂.1 h
    have h5 : n ≤ (B' ω).sup id := Finset.le_sup (f := id) (Finset.mem_coe.1 hω)
    have h6 : (B' ω).sup id + 1 ≤ n := hn
    omega
  have hlim := tendsto_measure_iInter_atTop (μ := Q) (fun k => (hT k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  have hlow : ∀ k, ENNReal.ofReal (1 / 2) ≤ Q (T k) := by
    intro k
    have h3 := hhalf (k + 1) (Nat.succ_ne_zero k)
    rw [hQ.prob_eq _ (Finset.mem_insert_self 0 _) (k + 1) (by simp)] at h3
    rw [← h3, ofReal_measureReal]
    refine measure_mono fun ω hω => ?_
    exact Set.mem_iUnion₂.2 ⟨k + 1, Nat.le_succ k, (mem_traceMenu.1 hω.1).2⟩
  have h7 := ge_of_tendsto' hlim hlow
  simp at h7

/-! ### Example 11.4: the sleeping agent -/

open Classical in
/-- The random set of **Example 11.4** (Strzalecki, p. 152): everything in the event `E` that the
agent is awake, and only the status quo otherwise. -/
noncomputable def sleepingSet (o : X) (E : Set Ω) (ω : Ω) : Set X := if ω ∈ E then Set.univ else {o}

/-- **Example 11.4** (Strzalecki, p. 152), the sleeping agent, as constant random consideration: the
consideration set `B ∩ A` is the whole menu if the agent is awake and `{o}` otherwise. With the
probability `α = P(E)` of waking up, the whole menu is considered with probability `α` and only the
status quo with probability `1 - α`, for every menu. -/
theorem example_11_4 (o : X) (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω}
    (hE : MeasurableSet E) :
    IsRandomConsideration (defaultMenus o) P (fun ω => traceMenu (sleepingSet o E ω)) ∧
      (∀ A : Finset X, o ∈ A → (∀ ω ∈ E, traceMenu (sleepingSet o E ω) A = A) ∧
        ∀ ω ∉ E, traceMenu (sleepingSet o E ω) A = {o}) ∧
      ∀ A : Finset X, o ∈ A → A ≠ {o} →
        considerationLaw P (fun ω => traceMenu (sleepingSet o E ω)) A A = P.real E ∧
          considerationLaw P (fun ω => traceMenu (sleepingSet o E ω)) A {o} = 1 - P.real E := by
  have h1 : ∀ A : Finset X, o ∈ A → (∀ ω ∈ E, traceMenu (sleepingSet o E ω) A = A) ∧
      ∀ ω ∉ E, traceMenu (sleepingSet o E ω) A = {o} := by
    refine fun A hA => ⟨fun ω hω => ?_, fun ω hω => ?_⟩
    · ext x
      simp [mem_traceMenu, sleepingSet, hω]
    · ext x
      simp only [mem_traceMenu, sleepingSet, hω, ↓reduceIte, Set.mem_singleton_iff,
        Finset.mem_singleton, and_iff_right_iff_imp]
      rintro rfl
      exact hA
  refine ⟨isRandomConsideration_trace (fun x => ?_) (fun ω => ?_), h1, fun A hA hne => ⟨?_, ?_⟩⟩
  · by_cases hx : x = o
    · have h2 : {ω | x ∈ sleepingSet o E ω} = Set.univ := by
        ext ω
        by_cases hω : ω ∈ E <;> simp [sleepingSet, hx]
      rw [h2]
      exact MeasurableSet.univ
    · have h2 : {ω | x ∈ sleepingSet o E ω} = E := by
        ext ω
        by_cases hω : ω ∈ E <;> simp [sleepingSet, hω, hx]
      rwa [h2]
  · by_cases hω : ω ∈ E <;> simp [sleepingSet, hω]
  · rw [considerationLaw]
    congr 1
    ext ω
    refine ⟨fun h => ?_, fun h => (h1 A hA).1 ω h⟩
    by_contra hω
    exact hne (h.symm.trans ((h1 A hA).2 ω hω))
  · rw [considerationLaw, ← probReal_compl_eq_one_sub hE]
    congr 1
    ext ω
    refine ⟨fun h hω => ?_, fun h => (h1 A hA).2 ω h⟩
    exact hne (((h1 A hA).1 ω hω).symm.trans h)

/-- **Independent consideration rules out the sleeping agent** (Strzalecki, p. 152): if there are at
least two alternatives besides the status quo and the agent wakes up with a probability strictly
between zero and one, then the distribution of the consideration sets is not of the form of
Definition 11.3. -/
theorem example_11_4_not_independent [DecidableEq X] {o x y : X} (hx : x ≠ o) (hy : y ≠ o)
    (hxy : x ≠ y) (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    (h0 : 0 < P.real E) (h1 : P.real E < 1) (γ : X → ℝ) (hγ : IsAttention o γ) :
    ¬ IndependentLaw o γ (considerationLaw P fun ω => traceMenu (sleepingSet o E ω)) := by
  intro h
  obtain ⟨-, -, hlaw⟩ := example_11_4 o P hE
  have hne : ∀ z, z ≠ o → ({o, z} : Finset X) ≠ {o} := by
    intro z hz he
    have : z ∈ ({o} : Finset X) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    exact hz (Finset.mem_singleton.1 this)
  have hpair : ∀ z, z ≠ o → 1 - γ z = 1 - P.real E := by
    intro z hz
    have h2 := claim_11_2_only_default hγ h (Finset.mem_insert_self o {z})
    rw [(hlaw _ (Finset.mem_insert_self o {z}) (hne z hz)).2] at h2
    rw [h2]
    have h3 : ({o, z} : Finset X) \ {o} = {z} := by
      rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self o)]
      exact Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_singleton.2 hz)
    rw [h3, Finset.prod_singleton]
  have h4 := claim_11_2_only_default hγ h (Finset.mem_insert_self o {x, y})
  rw [(hlaw _ (Finset.mem_insert_self o _) fun he => hx (by
    have : x ∈ ({o} : Finset X) := he ▸ (by simp)
    exact Finset.mem_singleton.1 this)).2] at h4
  have h5 : ({o, x, y} : Finset X) \ {o} = {x, y} := by
    rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self o)]
    refine Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_singleton_right.2 ?_)
    simp [hx.symm, hy.symm]
  rw [h5, Finset.prod_pair hxy, hpair x hx, hpair y hy] at h4
  nlinarith

/-- **The sleeping agent at the level of choices** (Strzalecki, p. 152): with a deterministic
utility that ranks the status quo last, the choices of the sleeping agent have no independent random
consideration representation with such a utility. -/
theorem example_11_4_not_irc [DecidableEq X] {o x y : X} (hx : x ≠ o) (hy : y ≠ o)
    (hxy : x ≠ y) {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    (h0 : 0 < P.real E) (h1 : P.real E < 1) {v : X → ℝ} (hv : ∀ x, x ≠ o → v o < v x) {ρ : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (sleepingSet o E ω)) (fun _ => v) ρ) :
    ¬ ∃ (Ψ : Type*) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (Γ : Ψ → Finset X → Finset X)
      (w : X → ℝ) (γ : X → ℝ), RCRep (defaultMenus o) Q Γ (fun _ => w) ρ ∧
        (∀ x, x ≠ o → w o < w x) ∧ IsAttention o γ ∧ IndependentLaw o γ (considerationLaw Q Γ) := by
  rintro ⟨Ψ, m, Q, Γ, w, γ, h2, hw, hγ, hm⟩
  obtain ⟨-, -, hlaw⟩ := example_11_4 o P hE
  have key : ∀ A : Finset X, o ∈ A → A ≠ {o} → ∏ x ∈ A \ {o}, (1 - γ x) = 1 - P.real E := by
    intro A hA hne
    rw [← claim_11_2_only_default hγ hm hA, ← h2.default hw hA, h.default hv hA,
      (hlaw A hA hne).2]
  have hpair : ∀ z, z ≠ o → 1 - γ z = 1 - P.real E := by
    intro z hz
    have h3 : ({o, z} : Finset X) \ {o} = {z} := by
      rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self o)]
      exact Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_singleton.2 hz)
    have h4 := key {o, z} (Finset.mem_insert_self o _) fun he => hz (by
      have : z ∈ ({o} : Finset X) := he ▸ (by simp)
      exact Finset.mem_singleton.1 this)
    rwa [h3, Finset.prod_singleton] at h4
  have h5 : ({o, x, y} : Finset X) \ {o} = {x, y} := by
    rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self o)]
    refine Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_singleton_right.2 ?_)
    simp [hx.symm, hy.symm]
  have h4 := key {o, x, y} (Finset.mem_insert_self o _) fun he => hx (by
    have : x ∈ ({o} : Finset X) := he ▸ (by simp)
    exact Finset.mem_singleton.1 this)
  rw [h5, Finset.prod_pair hxy, hpair x hx, hpair y hy] at h4
  nlinarith

/-! ### Definition 11.11: monotone random consideration -/

variable [DecidableEq X]

/-- The condition of **Definition 11.11** (Strzalecki, p. 154): removing from the menu an
alternative that is not in `C` does not lower the probability that `C` is the consideration set,
`m_A(C) ≤ m_{A \ {x}}(C)`. -/
def MonotoneLaw (𝒜 : Set (Finset X)) (m : Finset X → Finset X → ℝ) : Prop :=
  ∀ A ∈ 𝒜, ∀ C ∈ 𝒜, C ⊆ A → ∀ x ∈ A \ C, m A C ≤ m (A.erase x) C

/-- **Definition 11.11** (Strzalecki, p. 154): `ρ ∼ MRC`, monotone random consideration, on the
collection `𝒜` of menus. As in the paper that the book describes, the preference is deterministic
and strict. -/
def HasMRC (𝒜 : Set (Finset X)) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (v : X → ℝ), RCRep 𝒜 P Γ (fun _ => v) ρ ∧ Function.Injective v ∧
      MonotoneLaw 𝒜 (considerationLaw P Γ)

/-- **Independent random consideration is monotone** (Strzalecki, p. 154): in fact
`m_A(C) = (1 - γ x) m_{A \ {x}}(C)`. -/
theorem claim_11_2_irc_monotone {o : X} {γ : X → ℝ} (hγ : IsAttention o γ)
    {m : Finset X → Finset X → ℝ} (hm : IndependentLaw o γ m) :
    (∀ A, o ∈ A → ∀ C, o ∈ C → C ⊆ A → ∀ x ∈ A \ C, m A C = (1 - γ x) * m (A.erase x) C) ∧
      MonotoneLaw (defaultMenus o) m := by
  have key : ∀ A, o ∈ A → ∀ C, o ∈ C → C ⊆ A → ∀ x ∈ A \ C,
      m A C = (1 - γ x) * m (A.erase x) C ∧ 0 ≤ m (A.erase x) C := by
    intro A hA C hC hCA x hx
    obtain ⟨hxA, hxC⟩ := Finset.mem_sdiff.1 hx
    have hCA' : C ⊆ A.erase x := fun y hy =>
      Finset.mem_erase.2 ⟨fun he => hxC (he ▸ hy), hCA hy⟩
    rw [hm A hA C hC hCA, hm _ (hCA' hC) C hC hCA', Finset.erase_sdiff_comm,
      ← Finset.mul_prod_erase (A \ C) _ hx]
    refine ⟨by ring, mul_nonneg (Finset.prod_nonneg fun y _ => hγ.nonneg y)
      (Finset.prod_nonneg fun y _ => sub_nonneg.2 (hγ.le_one y))⟩
  refine ⟨fun A hA C hC hCA x hx => (key A hA C hC hCA x hx).1, fun A hA C hC hCA x hx => ?_⟩
  obtain ⟨h1, h2⟩ := key A hA C hC hCA x hx
  rw [h1]
  nlinarith [hγ.nonneg x]

omit [MeasurableSpace Ω] in
/-- **Constant random consideration is monotone** (Strzalecki, p. 154). -/
theorem claim_11_2_crc_monotone [MeasurableSpace Ω] {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) :
    MonotoneLaw (defaultMenus o) (considerationLaw P fun ω => traceMenu (B ω)) := by
  have := h.isProb
  intro A _ C _ _ x hx
  refine measureReal_mono fun ω hω => ?_
  have hω' : traceMenu (B ω) A = C := hω
  have hxC := (Finset.mem_sdiff.1 hx).2
  change traceMenu (B ω) (A.erase x) = C
  ext y
  rw [mem_traceMenu, Finset.mem_erase, ← hω', mem_traceMenu]
  refine ⟨fun h1 => ⟨h1.1.2, h1.2⟩, fun h1 => ⟨⟨?_, h1.1⟩, h1.2⟩⟩
  rintro rfl
  exact hxC (hω' ▸ mem_traceMenu.2 h1)

/-- **Luce random consideration is monotone** (Strzalecki, p. 154): a smaller menu has a smaller
denominator. -/
theorem claim_11_2_lrc_monotone {o : X} {α : Finset X → ℝ} {m : Finset X → Finset X → ℝ}
    (hm : LuceLaw o α m) : MonotoneLaw (defaultMenus o) m := by
  intro A hA C hC hCA x hx
  have hxC := (Finset.mem_sdiff.1 hx).2
  have hCA' : C ⊆ A.erase x := fun y hy => Finset.mem_erase.2 ⟨fun he => hxC (he ▸ hy), hCA hy⟩
  rw [hm.2 A hA C hC hCA, hm.2 _ (hCA' hC) C hC hCA']
  refine div_le_div_of_nonneg_left (hm.1 C hC).le (luceTotal_pos hm.1 (hCA' hC)) ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun D hD _ => (hm.1 D
    (Finset.mem_filter.1 hD).2).le
  exact Finset.filter_subset_filter _ (Finset.powerset_mono.2 (Finset.erase_subset x A))

/-! ### Remark 11.10 -/

/-- **Remark 11.10** (Strzalecki, p. 153): the same `ρ` can have an independent random consideration
representation with a deterministic utility `v` and a random utility representation in which every
alternative is considered. Here `X` is finite, `v` is any one-to-one utility that ranks the status
quo last and `γ` is arbitrary; if some `x` is considered with a probability strictly between zero
and one, then the utility in the second representation is truly random: no deterministic one-to-one
utility gives `ρ`. -/
theorem remark_11_10 [Finite X] {o : X} {v : X → ℝ} (hv : ∀ x, x ≠ o → v o < v x)
    (hinj : Function.Injective v) {γ : X → ℝ} (hγ : IsAttention o γ) :
    ∃ ρ : SCF X, (∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ)
      (Γ : Ψ → Finset X → Finset X), RCRep (defaultMenus o) Q Γ (fun _ => v) ρ ∧
        IndependentLaw o γ (considerationLaw Q Γ)) ∧
      (∃ τ : SCF X, HasRU τ ∧ ∀ A, o ∈ A → ∀ x ∈ A, τ.P A x = ρ.P A x) ∧
      ((∃ x, 0 < γ x ∧ γ x < 1) → ¬ ∃ w : X → ℝ, Function.Injective w ∧
        ∀ A, o ∈ A → ∀ x ∈ A, (∀ y ∈ A, w y ≤ w x) → ρ.P A x = 1) := by
  obtain ⟨Ψ, m, Q, B, h1, h2⟩ := exists_independent_set hγ
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨o, hA⟩) h1
    (U := fun _ => v) measurable_const fun _ => hinj
  refine ⟨ρ, ⟨Ψ, m, Q, _, hρ, h2⟩, (hasDefaultRU_iff o ρ).1
    (proposition_11_6_crc_ru_set ⟨Ψ, m, Q, B, _, hρ⟩), ?_⟩
  rintro ⟨x, hx0, hx1⟩ ⟨w, -, hw⟩
  have hxo : x ≠ o := by
    rintro rfl
    rw [hγ.default] at hx1
    exact lt_irrefl _ hx1
  have ho : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
  have hx : x ∈ ({o, x} : Finset X) := Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
  have h3 : ρ.P {o, x} o = 1 - γ x := by
    rw [hρ.default hv ho, claim_11_2_only_default hγ h2 ho,
      Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self o),
      Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_singleton.2 hxo), Finset.prod_singleton]
  have h4 := ρ.pair_add hxo.symm
  rcases le_total (w x) (w o) with h5 | h5
  · have h6 := hw _ ho o ho (by simp [h5])
    linarith
  · have h6 := hw _ ho x hx (by simp [h5])
    linarith

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent, constant and Luce consideration: characterisation and uniqueness

Strzalecki, *Stochastic Choice Theory*, Section 11.2 (p. 153): Proposition 11.8 (independent
consideration is the same as constant and Luce consideration), the version of Kovach and Suleymanov
for a given random consideration set, Proposition 11.9 (uniqueness) and the remark on smaller
domains.

* The utility is deterministic and ranks the status quo last, `v o < v x` for `x ≠ o`. The book says
  so in Proposition 11.9 but not in Proposition 11.8.
* Uniqueness results are stated for two stochastic choice functions `ρ` and `ρ'` that agree on some
  menus; this contains the uniqueness for one `ρ` and shows which menus are needed.
* Proposition 11.8 needs `0 < γ x < 1` for `x ≠ o`: with `γ x = 1` there is no Luce representation
  (`proposition_11_8_one_false`). Proposition 11.9 (i) needs `0 < γ x` for the utility
  (`proposition_11_9_i_zero_false`); the probabilities `γ` are always unique.
* Proposition 11.9 (ii) is false as printed: the ranking of `x` and `y` is not determined if they
  are never considered together (`proposition_11_9_ii_printed_false`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u} [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω] {Ψ : Type*}
  [MeasurableSpace Ψ]

/-! ### Tools -/

/-- A deterministic utility ranks the status quo last. -/
def RanksLast (o : X) (v : X → ℝ) : Prop := ∀ x, x ≠ o → v o < v x

/-- **Inversion of sums over subsets**: two set functions are equal on the sets that contain `o`
if their sums over subsets are equal. -/
theorem eq_of_luceTotal_eq {o : X} {f g : Finset X → ℝ} {A : Finset X}
    (h : ∀ D, o ∈ D → D ⊆ A → luceTotal o f D = luceTotal o g D) :
    ∀ C, o ∈ C → C ⊆ A → f C = g C := by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hC hCA
    have h1 := h C hC hCA
    have hmem : C ∈ C.powerset.filter (o ∈ ·) :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset_self C, hC⟩
    rw [luceTotal, luceTotal, ← Finset.add_sum_erase _ _ hmem,
      ← Finset.add_sum_erase _ _ hmem] at h1
    have h2 : ∑ D ∈ (C.powerset.filter (o ∈ ·)).erase C, f D =
        ∑ D ∈ (C.powerset.filter (o ∈ ·)).erase C, g D := by
      refine Finset.sum_congr rfl fun D hD => ?_
      obtain ⟨hne, hD⟩ := Finset.mem_erase.1 hD
      obtain ⟨hDC, hoD⟩ := Finset.mem_filter.1 hD
      have hDC' := Finset.mem_powerset.1 hDC
      exact ih D (Finset.ssubset_iff_subset_ne.2 ⟨hDC', hne⟩) hoD (hDC'.trans hCA)
    linarith

/-- The probability of being chosen, for an alternative that is ranked above the status quo, on the
menu `{o, x}`: it is the probability of being considered. -/
theorem RCRep.pair {o x : X} (hx : x ≠ o) {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {v : X → ℝ}
    {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v) :
    ρ.P {o, x} x = 1 - considerationLaw P Γ {o, x} {o} := by
  have h1 := ρ.pair_add hx.symm
  rw [h.default hv (Finset.mem_insert_self o _)] at h1
  linarith

/-- `{o, x} \ {o} = {x}`. -/
theorem pair_sdiff_default {o x : X} (hx : x ≠ o) : ({o, x} : Finset X) \ {o} = {x} := by
  rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self o)]
  exact Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_singleton.2 hx)

omit [DecidableEq X] in
/-- The probability of an event about the consideration set, split according to a second one. -/
theorem IsRandomConsideration.real_split
    {𝒜 : Set (Finset X)} {P : Measure Ω} {Γ : Ω → Finset X → Finset X}
    (h : IsRandomConsideration 𝒜 P Γ) {A : Finset X} (hA : A ∈ 𝒜) (q r : Finset X → Prop) :
    P.real {ω | q (Γ ω A) ∧ r (Γ ω A)} + P.real {ω | q (Γ ω A) ∧ ¬ r (Γ ω A)} =
      P.real {ω | q (Γ ω A)} := by
  classical
  rw [h.real_setOf hA q, h.real_setOf hA fun C => q C ∧ r C,
    h.real_setOf hA fun C => q C ∧ ¬ r C]
  have h1 := Finset.sum_filter_add_sum_filter_not (A.powerset.filter q) r (considerationLaw P Γ A)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  convert h1

/-- Choice from a menu `{o, x, y}`: `x` is chosen if it is considered and `y` is not considered or
not better. -/
theorem RCRep.triple {o x y : X} (hx : x ≠ o) {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} {v : X → ℝ} {ρ : SCF X}
    (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v) :
    (v y ≤ v x → ρ.P {o, x, y} x = P.real {ω | x ∈ Γ ω {o, x, y}}) ∧
      (v x < v y → ρ.P {o, x, y} x = P.real {ω | x ∈ Γ ω {o, x, y} ∧ y ∉ Γ ω {o, x, y}}) := by
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  have hae := h.consideration.subset _ (mem_defaultMenus.2 hA)
  have hxA : x ∈ ({o, x, y} : Finset X) := by simp
  constructor
  · intro hyx
    rw [h.prob_eq _ hA x hxA]
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    refine propext ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun z hz => ?_⟩⟩
    have h2 := hω hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    · exact (hv x hx).le
    · exact le_rfl
    · exact hyx
  · intro hxy
    rw [h.prob_eq _ hA x hxA]
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    refine propext ⟨fun h1 => ⟨h1.1, fun h2 => absurd hxy (not_lt.2 (h1.2 y h2))⟩, fun h1 =>
      ⟨h1.1, fun z hz => ?_⟩⟩
    have h2 := hω hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    · exact (hv x hx).le
    · exact le_rfl
    · exact absurd hz h1.2

/-- **Comparing two representations on a menu `{o, x, y}`.** If in both representations `x` is
considered with probabilities `p` and `p'`, and the choice probabilities of `x` are the same, then
`v x < v y` and `v' y ≤ v' x` are only possible if the probability that both are considered in the
first representation is `p - p'`. -/
theorem RCRep.compare {o x y : X} (hx : x ≠ o) {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ} {ρ ρ' : SCF X}
    (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ') (hv' : RanksLast o v')
    (heq : ρ.P {o, x, y} x = ρ'.P {o, x, y} x) (h1 : v x < v y) (h2 : v' y ≤ v' x) :
    P.real {ω | {x, y} ⊆ Γ ω {o, x, y}} =
      P.real {ω | x ∈ Γ ω {o, x, y}} - Q.real {ω | x ∈ Δ ω {o, x, y}} := by
  have := h.consideration.isProb
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  rw [(h.triple hx hv).2 h1, (h'.triple hx hv').1 h2] at heq
  have h3 := h.consideration.real_split (mem_defaultMenus.2 hA) (fun C => x ∈ C) fun C => y ∈ C
  have h4 : {ω | {x, y} ⊆ Γ ω {o, x, y}} =
      {ω | x ∈ Γ ω {o, x, y} ∧ y ∈ Γ ω {o, x, y}} := by
    ext ω
    simp [Finset.insert_subset_iff]
  rw [heq] at h3
  rw [h4]
  linarith

omit [DecidableEq X] in
/-- If the ranking of `x` and `y` cannot be reversed in either direction, two utilities agree on
it. -/
theorem lt_iff_of_no_reversal {v v' : X → ℝ} {x y : X}
    (h1 : ¬ (v x < v y ∧ v' y ≤ v' x)) (h2 : ¬ (v' x < v' y ∧ v y ≤ v x)) :
    v x < v y ↔ v' x < v' y :=
  ⟨fun h => not_le.1 fun h3 => h1 ⟨h, h3⟩, fun h => not_le.1 fun h3 => h2 ⟨h, h3⟩⟩

omit [DecidableEq X] in
/-- Two utilities that rank the status quo last agree on all comparisons if they agree on the
comparisons between different alternatives other than `o`. -/
theorem ordinal_of_pairs {o : X} {v v' : X → ℝ} (hv : RanksLast o v) (hv' : RanksLast o v')
    (h : ∀ x y, x ≠ o → y ≠ o → x ≠ y → (v x < v y ↔ v' x < v' y)) (x y : X) :
    v x < v y ↔ v' x < v' y := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
    simp
  by_cases hx : x = o
  · rw [hx]
    have hy : y ≠ o := fun hy => hxy (hx.trans hy.symm)
    exact ⟨fun _ => hv' y hy, fun _ => hv y hy⟩
  by_cases hy : y = o
  · rw [hy]
    exact ⟨fun h1 => absurd h1 (hv x hx).asymm, fun h1 => absurd h1 (hv' x hx).asymm⟩
  exact h x y hx hy hxy

/-! ### Proposition 11.9 (i): independent consideration -/

/-- **Proposition 11.9 (i)** (Strzalecki, p. 153), with the menus that are needed. Let `ρ` and `ρ'`
have independent random consideration representations with deterministic utilities that rank `o`
last. If they agree on the menus `{o, x}`, then `γ = γ'`. If they also agree on the menus
`{o, x, y}` and all `γ x` are positive, then the utilities are ordinally the same. -/
theorem proposition_11_9_i_domain {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ} {γ γ' : X → ℝ}
    {ρ ρ' : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v)
    (hγ : IsAttention o γ) (hm : IndependentLaw o γ (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ') (hv' : RanksLast o v')
    (hγ' : IsAttention o γ') (hm' : IndependentLaw o γ' (considerationLaw Q Δ))
    (h2 : ∀ x, x ≠ o → ρ.P {o, x} x = ρ'.P {o, x} x) :
    γ = γ' ∧ ((∀ x, 0 < γ x) → (∀ x y, x ≠ o → y ≠ o → x ≠ y →
      ρ.P {o, x, y} x = ρ'.P {o, x, y} x) → ∀ x y, v x < v y ↔ v' x < v' y) := by
  have hγγ : γ = γ' := by
    funext x
    by_cases hx : x = o
    · rw [hx, hγ.default, hγ'.default]
    · have h3 := h2 x hx
      have ho : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
      rw [h.pair hx hv, h'.pair hx hv', claim_11_2_only_default hγ hm ho,
        claim_11_2_only_default hγ' hm' ho, pair_sdiff_default hx, Finset.prod_singleton,
        Finset.prod_singleton] at h3
      linarith
  refine ⟨hγγ, fun hpos h3 => ordinal_of_pairs hv hv' fun x y hx hy hxy => ?_⟩
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  have hxA : ({x} : Finset X) ⊆ {o, x, y} := by simp
  have hxyA : ({x, y} : Finset X) ⊆ {o, x, y} := Finset.subset_insert o _
  have e1 : P.real {ω | x ∈ Γ ω {o, x, y}} = γ x := by
    have h4 := claim_11_2_independent h.consideration hγ hm hA hxA
    rw [Finset.prod_singleton] at h4
    rw [← h4]
    congr 1
    ext ω
    simp
  have e2 : Q.real {ω | x ∈ Δ ω {o, x, y}} = γ x := by
    have h4 := claim_11_2_independent h'.consideration hγ' hm' hA hxA
    rw [Finset.prod_singleton] at h4
    rw [hγγ, ← h4]
    congr 1
    ext ω
    simp
  have e3 : P.real {ω | {x, y} ⊆ Γ ω {o, x, y}} = γ x * γ y := by
    rw [claim_11_2_independent h.consideration hγ hm hA hxyA, Finset.prod_pair hxy]
  have e4 : Q.real {ω | {x, y} ⊆ Δ ω {o, x, y}} = γ x * γ y := by
    rw [claim_11_2_independent h'.consideration hγ' hm' hA hxyA, Finset.prod_pair hxy, hγγ]
  have hp : 0 < γ x * γ y := mul_pos (hpos x) (hpos y)
  refine lt_iff_of_no_reversal ?_ ?_
  · rintro ⟨h4, h5⟩
    have h6 := h.compare hx hv h' hv' (h3 x y hx hy hxy) h4 h5
    rw [e1, e2, e3, sub_self] at h6
    exact hp.ne' h6
  · rintro ⟨h4, h5⟩
    have h6 := h'.compare hx hv' h hv (h3 x y hx hy hxy).symm h4 h5
    rw [e1, e2, e4, sub_self] at h6
    exact hp.ne' h6

/-- **Proposition 11.9 (i)** (Strzalecki, p. 153): if `ρ` has an independent random consideration
representation with a deterministic utility that ranks `o` last, then the probabilities `γ` are
unique; if they are all positive, the utility is ordinally unique. The value `γ x = 1` is
allowed. -/
theorem proposition_11_9_i {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ} {γ γ' : X → ℝ}
    {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v)
    (hγ : IsAttention o γ) (hm : IndependentLaw o γ (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ) (hv' : RanksLast o v')
    (hγ' : IsAttention o γ') (hm' : IndependentLaw o γ' (considerationLaw Q Δ)) :
    γ = γ' ∧ ((∀ x, 0 < γ x) → ∀ x y, v x < v y ↔ v' x < v' y) := by
  obtain ⟨h1, h2⟩ := proposition_11_9_i_domain h hv hγ hm h' hv' hγ' hm' fun _ _ => rfl
  exact ⟨h1, fun h3 => h2 h3 fun _ _ _ _ _ => rfl⟩

/-- **Proposition 11.9 (i) needs `γ x > 0`**: if nothing but the status quo is ever considered, then
every utility that ranks the status quo last represents `ρ`. -/
theorem proposition_11_9_i_zero_false : ∃ (ρ : SCF (Fin 3)) (v v' : Fin 3 → ℝ) (γ : Fin 3 → ℝ),
    RanksLast 0 v ∧ RanksLast 0 v' ∧ IsAttention 0 γ ∧ (v 1 < v 2 ∧ v' 2 < v' 1) ∧
      ∀ w ∈ ({v, v'} : Set (Fin 3 → ℝ)), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (Γ : Ω → Finset (Fin 3) → Finset (Fin 3)), RCRep (defaultMenus 0) P Γ (fun _ => w) ρ ∧
          IndependentLaw 0 γ (considerationLaw P Γ) := by
  let γ : Fin 3 → ℝ := ![1, 0, 0]
  have hγ : IsAttention 0 γ := by
    refine ⟨fun x => ?_, fun x => ?_, rfl⟩ <;> fin_cases x <;> simp [γ]
  obtain ⟨Ω, m, P, B, h1, h2⟩ := exists_independent_set hγ
  have hinj : Function.Injective (![0, 1, 2] : Fin 3 → ℝ) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ => ![0, 1, 2]) measurable_const fun _ => hinj
  have hlast : RanksLast 0 (![0, 1, 2] : Fin 3 → ℝ) := by
    intro x hx
    fin_cases x <;> simp at hx ⊢
  have hlast' : RanksLast 0 (![0, 2, 1] : Fin 3 → ℝ) := by
    intro x hx
    fin_cases x <;> simp at hx ⊢
  have hinj' : Function.Injective (![0, 2, 1] : Fin 3 → ℝ) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp
  obtain ⟨ρ', hρ'⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ => ![0, 2, 1]) measurable_const fun _ => hinj'
  refine ⟨ρ, ![0, 1, 2], ![0, 2, 1], γ, hlast, hlast', hγ, by simp, ?_⟩
  have hone : ∀ A : Finset (Fin 3), 0 ∈ A → ρ.P A 0 = 1 ∧ ρ'.P A 0 = 1 := by
    intro A hA
    rw [hρ.default hlast hA, hρ'.default hlast' hA, claim_11_2_only_default hγ h2 hA, and_self]
    refine Finset.prod_eq_one fun x hx => ?_
    have hx0 : x ≠ 0 := fun h => (Finset.mem_sdiff.1 hx).2 (Finset.mem_singleton.2 h)
    fin_cases x <;> simp [γ] at hx0 ⊢
  have hzero : ∀ (τ : SCF (Fin 3)) (A : Finset (Fin 3)), 0 ∈ A → τ.P A 0 = 1 → ∀ x ∈ A, x ≠ 0 →
      τ.P A x = 0 := by
    intro τ A hA h3 x hx hne
    have h4 := τ.sum_eq_one A ⟨0, hA⟩
    rw [← Finset.add_sum_erase A _ hA, h3] at h4
    have h5 : ∑ x ∈ A.erase 0, τ.P A x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => τ.nonneg A y).1 h5 x
      (Finset.mem_erase.2 ⟨hne, hx⟩)
  have heq : ∀ A : Finset (Fin 3), 0 ∈ A → ∀ x ∈ A, ρ.P A x = ρ'.P A x := by
    intro A hA x hx
    by_cases hx0 : x = 0
    · rw [hx0, (hone A hA).1, (hone A hA).2]
    · rw [hzero ρ A hA (hone A hA).1 x hx hx0, hzero ρ' A hA (hone A hA).2 x hx hx0]
  intro w hw
  rcases hw with rfl | rfl
  · exact ⟨Ω, m, P, _, hρ, h2⟩
  · exact ⟨Ω, m, P, _, ⟨hρ'.consideration, hρ'.measurable, fun A hA x hx =>
      (heq A hA x hx).trans (hρ'.prob_eq A hA x hx)⟩, h2⟩

/-! ### Proposition 11.9 (ii): constant consideration -/

/-- For a constant random consideration set, the probability that everything considered in `A`
belongs to `D` is the probability that only `o` is considered in `{o} ∪ (A \ D)`. -/
theorem luceTotal_trace {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) {A D : Finset X}
    (hA : o ∈ A) (hD : o ∈ D) (hDA : D ⊆ A) :
    luceTotal o (considerationLaw P (fun ω => traceMenu (B ω)) A) D =
      considerationLaw P (fun ω => traceMenu (B ω)) (insert o (A \ D)) {o} := by
  have h1 := h.real_setOf hA fun C => C ⊆ D
  have h2 : luceTotal o (considerationLaw P (fun ω => traceMenu (B ω)) A) D =
      P.real {ω | traceMenu (B ω) A ⊆ D} := by
    rw [h1, luceTotal]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
      exact ⟨hC.1.trans hDA, hC.1⟩
    · intro C hC
      refine h.law_eq_zero hA fun hoC => ?_
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hC
      exact hC.2 ⟨hC.1.2, hoC⟩
  rw [h2, considerationLaw]
  congr 1
  ext ω
  have hoE := default_mem_of_trace h ω
  simp only [Set.mem_ofPred_eq, Finset.subset_iff, Finset.ext_iff, mem_traceMenu,
    Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · intro h3 x
    refine ⟨fun h4 => ?_, fun h4 => ⟨Or.inl h4, h4 ▸ hoE⟩⟩
    rcases h4 with ⟨h4 | h4, h5⟩
    · exact h4
    · exact absurd (h3 ⟨h4.1, h5⟩) h4.2
  · intro h3 x hx
    by_contra hxD
    have h4 := (h3 x).1 ⟨Or.inr ⟨hx.1, hxD⟩, hx.2⟩
    exact hxD (h4 ▸ hD)

omit [DecidableEq X] in
/-- **Proposition 11.9 (ii), the distribution of the random set** (Strzalecki, p. 153; the book
writes `C` for `B`). If two stochastic choice functions with constant random consideration
representations, with deterministic utilities that rank `o` last, agree on the menus `D ⊆ A` that
contain `o` (it is enough that they agree on the probability of `o`), then the sets `B ∩ A` have the
same distribution. The set `X` is arbitrary and `B` may be infinite. -/
theorem proposition_11_9_ii_domain {o : X} {P : Measure Ω} {Q : Measure Ψ} {B : Ω → Set X}
    {B' : Ψ → Set X} {v v' : X → ℝ} {ρ ρ' : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q (fun ω => traceMenu (B' ω)) (fun _ => v') ρ')
    (hv' : RanksLast o v') {A : Finset X} (hA : o ∈ A)
    (heq : ∀ D ⊆ A, o ∈ D → ρ.P D o = ρ'.P D o) (C : Finset X) :
    P.real {ω | traceMenu (B ω) A = C} = Q.real {ω | traceMenu (B' ω) A = C} := by
  classical
  have h1 : ∀ D, o ∈ D → D ⊆ A →
      luceTotal o (considerationLaw P (fun ω => traceMenu (B ω)) A) D =
        luceTotal o (considerationLaw Q (fun ω => traceMenu (B' ω)) A) D := by
    intro D hD hDA
    have hoE : o ∈ insert o (A \ D) := Finset.mem_insert_self o _
    rw [luceTotal_trace h.consideration hA hD hDA, luceTotal_trace h'.consideration hA hD hDA,
      ← h.default hv hoE, ← h'.default hv' hoE]
    exact heq _ (Finset.insert_subset hA Finset.sdiff_subset) hoE
  by_cases hC : o ∈ C
  · by_cases hCA : C ⊆ A
    · exact eq_of_luceTotal_eq h1 C hC hCA
    · exact (h.consideration.law_eq_zero_of_not_subset hA hCA).trans
        (h'.consideration.law_eq_zero_of_not_subset hA hCA).symm
  · exact (h.consideration.law_eq_zero hA hC).trans (h'.consideration.law_eq_zero hA hC).symm

omit [DecidableEq X] in
/-- **Proposition 11.9 (ii), corrected** (Strzalecki, p. 153). If `ρ` has two constant random
consideration representations with deterministic utilities that rank `o` last, then the random sets
have the same distribution on every menu. The two utilities agree on every pair `x, y` that is
considered together with positive probability; if this is true for all pairs, then the utility is
ordinally unique. -/
theorem proposition_11_9_ii {o : X} {P : Measure Ω} {Q : Measure Ψ} {B : Ω → Set X}
    {B' : Ψ → Set X} {v v' : X → ℝ} {ρ : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q (fun ω => traceMenu (B' ω)) (fun _ => v') ρ)
    (hv' : RanksLast o v') :
    (∀ A : Finset X, o ∈ A → ∀ C : Finset X,
      P.real {ω | traceMenu (B ω) A = C} = Q.real {ω | traceMenu (B' ω) A = C}) ∧
    (∀ x y, x ≠ o → y ≠ o → x ≠ y → 0 < P.real {ω | x ∈ B ω ∧ y ∈ B ω} →
      (v x < v y ↔ v' x < v' y)) ∧
    ((∀ x y, x ≠ o → y ≠ o → x ≠ y → 0 < P.real {ω | x ∈ B ω ∧ y ∈ B ω}) →
      ∀ x y, v x < v y ↔ v' x < v' y) := by
  classical
  have hlaw : ∀ A : Finset X, o ∈ A → ∀ C : Finset X,
      P.real {ω | traceMenu (B ω) A = C} = Q.real {ω | traceMenu (B' ω) A = C} := fun A hA C =>
    proposition_11_9_ii_domain h hv h' hv' hA (fun _ _ _ => rfl) C
  have hpair : ∀ x y, x ≠ o → y ≠ o → x ≠ y → 0 < P.real {ω | x ∈ B ω ∧ y ∈ B ω} →
      (v x < v y ↔ v' x < v' y) := by
    intro x y hx hy hxy hpos
    have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
    have heq : ∀ q : Finset X → Prop, P.real {ω | q (traceMenu (B ω) {o, x, y})} =
        Q.real {ω | q (traceMenu (B' ω) {o, x, y})} := by
      intro q
      rw [h.consideration.real_setOf hA q, h'.consideration.real_setOf hA q]
      exact Finset.sum_congr rfl fun C _ => hlaw _ hA C
    have e1 := heq fun C => x ∈ C
    have e2 := heq fun C => {x, y} ⊆ C
    have e3 : 0 < P.real {ω | {x, y} ⊆ traceMenu (B ω) {o, x, y}} := by
      refine hpos.trans_eq (congrArg _ ?_)
      ext ω
      simp [Finset.insert_subset_iff, mem_traceMenu]
    refine lt_iff_of_no_reversal ?_ ?_
    · rintro ⟨h4, h5⟩
      have h6 := h.compare hx hv h' hv' rfl h4 h5
      rw [e1, sub_self] at h6
      exact e3.ne' h6
    · rintro ⟨h4, h5⟩
      have h6 := h'.compare hx hv' h hv rfl h4 h5
      rw [e1, sub_self, ← e2] at h6
      exact e3.ne' h6
  exact ⟨hlaw, hpair, fun hall => ordinal_of_pairs hv hv' fun x y hx hy hxy =>
    hpair x y hx hy hxy (hall x y hx hy hxy)⟩

omit [DecidableEq X] in
/-- **Proposition 11.9 (ii) for a finite set `X`**: the distribution of the random set itself is
unique. -/
theorem proposition_11_9_ii_finite [Finite X] {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {B : Ω → Set X} {B' : Ψ → Set X} {v v' : X → ℝ} {ρ : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q (fun ω => traceMenu (B' ω)) (fun _ => v') ρ)
    (hv' : RanksLast o v') (C : Set X) : P.real {ω | B ω = C} = Q.real {ω | B' ω = C} := by
  classical
  have := Fintype.ofFinite X
  have h1 := (proposition_11_9_ii h hv h' hv').1 Finset.univ (Finset.mem_univ o)
    C.toFinite.toFinset
  have h2 : ∀ E : Set X, traceMenu E Finset.univ = C.toFinite.toFinset ↔ E = C := by
    intro E
    simp [Finset.ext_iff, Set.ext_iff, mem_traceMenu]
  simpa only [h2] using h1

/-- The random set in the counterexample to Proposition 11.9 (ii): `{o, x}` or `{o, y}`. -/
def exclusiveSet (b : Bool) : Set (Fin 3) := if b then {0, 1} else {0, 2}

/-- **Proposition 11.9 (ii) is false as printed**: let the random set be `{o, x}` or `{o, y}`, each
with probability `1/2`. Then `x` and `y` are never considered together, and the utilities with
`x ≻ y ≻ o` and `y ≻ x ≻ o` represent the same `ρ`. -/
theorem proposition_11_9_ii_printed_false : ∃ (ρ : SCF (Fin 3)) (v v' : Fin 3 → ℝ)
    (P : Measure Bool), RanksLast 0 v ∧ RanksLast 0 v' ∧
      RCRep (defaultMenus 0) P (fun ω => traceMenu (exclusiveSet ω)) (fun _ => v) ρ ∧
      RCRep (defaultMenus 0) P (fun ω => traceMenu (exclusiveSet ω)) (fun _ => v') ρ ∧
      v 1 < v 2 ∧ v' 2 < v' 1 ∧ P.real {true} = 1 / 2 ∧ P.real {false} = 1 / 2 := by
  have h0 : ∀ _ : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hP := isProbabilityMeasure_finiteLaw h0 (by norm_num)
  have h1 : IsRandomConsideration (defaultMenus (0 : Fin 3)) (finiteLaw fun _ : Bool => 1 / 2)
      fun ω => traceMenu (exclusiveSet ω) := by
    refine isRandomConsideration_trace (fun _ => MeasurableSet.of_discrete) fun ω => ?_
    cases ω <;> simp [exclusiveSet]
  have hinj : Function.Injective (![0, 1, 2] : Fin 3 → ℝ) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ => ![0, 1, 2]) measurable_const fun _ => hinj
  refine ⟨ρ, ![0, 1, 2], ![0, 2, 1], _, ?_, ?_, hρ, ⟨h1, measurable_const, fun A hA x hx => ?_⟩,
    by simp, by simp, ?_, ?_⟩
  · intro x hx
    fin_cases x <;> simp at hx ⊢
  · intro x hx
    fin_cases x <;> simp at hx ⊢
  · rw [hρ.prob_eq A hA x hx]
    congr 1
    ext ω
    refine and_congr_right fun hxB => ?_
    have h2 := (mem_traceMenu.1 hxB).2
    refine forall_congr' fun y => imp_congr_right fun hy => ?_
    have h3 := (mem_traceMenu.1 hy).2
    cases ω <;> fin_cases x <;> fin_cases y <;> simp [exclusiveSet] at h2 h3 ⊢ <;> norm_num
  · have h2 := finiteLaw_real_setOf h0 (· = true)
    rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)] at h2
    exact h2
  · have h2 := finiteLaw_real_setOf h0 (· = false)
    rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)] at h2
    exact h2

/-! ### Proposition 11.9 (iii): Luce consideration -/

/-- Under the Luce formula an event has probability `∑ α_C / ∑ α_C`, the sum in the numerator over
the sets `C ∋ o` in the event. -/
theorem LuceLaw.real_setOf {o : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X}
    {α : Finset X → ℝ} (h : IsRandomConsideration (defaultMenus o) P Γ)
    (hα : LuceLaw o α (considerationLaw P Γ)) {A : Finset X} (hA : o ∈ A) (q : Finset X → Prop)
    [DecidablePred q] : P.real {ω | q (Γ ω A)} =
      (∑ C ∈ A.powerset with o ∈ C ∧ q C, α C) / luceTotal o α A := by
  classical
  rw [h.real_setOf hA q, Finset.sum_div]
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_filter] at hC ⊢
    exact ⟨hC.1, hC.2.2⟩
  · intro C hC
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hC
    exact h.law_eq_zero hA fun hoC => hC.2 ⟨hC.1.1, hoC, hC.1.2⟩
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    exact (hα.2 A hA C hC.2.1 hC.1).symm

/-- With a Luce random consideration set and a utility that ranks `o` last, the probability of `o`
is `α_{o} / ∑_{C ⊆ A} α_C`. -/
theorem LuceLaw.default {o : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {v : X → ℝ}
    {ρ : SCF X} {α : Finset X → ℝ} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ)
    (hv : RanksLast o v) (hα : LuceLaw o α (considerationLaw P Γ)) {A : Finset X} (hA : o ∈ A) :
    ρ.P A o = α {o} / luceTotal o α A := by
  rw [h.default hv hA, hα.2 A hA {o} (Finset.mem_singleton_self o)
    (Finset.singleton_subset_iff.2 hA)]

/-- **Proposition 11.9 (iii)** (Strzalecki, p. 153), with the menus that are needed. Let `𝒟` be a
collection of menus that contain `o`, closed under inclusion among such menus. If `ρ` and `ρ'` have
Luce random consideration representations with deterministic utilities that rank `o` last and agree
on `𝒟`, then `α` and `α'` are proportional on `𝒟`. If `𝒟` contains all menus `{o, x, y}`, then the
utilities are ordinally the same. -/
theorem proposition_11_9_iii_domain {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ}
    {α α' : Finset X → ℝ} {ρ ρ' : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ)
    (hv : RanksLast o v) (hα : LuceLaw o α (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ') (hv' : RanksLast o v')
    (hα' : LuceLaw o α' (considerationLaw Q Δ)) {𝒟 : Set (Finset X)}
    (hclosed : ∀ A ∈ 𝒟, ∀ C ⊆ A, o ∈ C → C ∈ 𝒟)
    (heq : ∀ A ∈ 𝒟, o ∈ A → ∀ x ∈ A, ρ.P A x = ρ'.P A x) :
    (∀ C ∈ 𝒟, o ∈ C → α' C = α' {o} / α {o} * α C) ∧
      ((∀ x y, {o, x, y} ∈ 𝒟) → ∀ x y, v x < v y ↔ v' x < v' y) := by
  have ho : o ∈ ({o} : Finset X) := Finset.mem_singleton_self o
  have a0 := hα.1 {o} ho
  have a0' := hα'.1 {o} ho
  have hT : ∀ A ∈ 𝒟, o ∈ A → luceTotal o α' A = α' {o} / α {o} * luceTotal o α A := by
    intro A hA hoA
    have h1 := heq A hA hoA o hoA
    rw [LuceLaw.default h hv hα hoA, LuceLaw.default h' hv' hα' hoA] at h1
    have h2 := luceTotal_pos hα.1 hoA
    have h3 := luceTotal_pos hα'.1 hoA
    field_simp at h1 ⊢
    linarith
  have hprop : ∀ C ∈ 𝒟, o ∈ C → α' C = α' {o} / α {o} * α C := by
    intro C hC hoC
    refine eq_of_luceTotal_eq (o := o) (f := α') (g := fun D => α' {o} / α {o} * α D)
      (A := C) (fun D hoD hDC => ?_) C hoC subset_rfl
    rw [hT D (hclosed C hC D hDC hoD) hoD]
    simp only [luceTotal, Finset.mul_sum]
  refine ⟨hprop, fun htriple => ordinal_of_pairs hv hv' fun x y hx hy hxy => ?_⟩
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  have hAD := htriple x y
  have hc : 0 < α' {o} / α {o} := div_pos a0' a0
  have hreal : ∀ q : Finset X → Prop, P.real {ω | q (Γ ω {o, x, y})} =
      Q.real {ω | q (Δ ω {o, x, y})} := by
    classical
    intro q
    rw [LuceLaw.real_setOf h.consideration hα hA q, LuceLaw.real_setOf h'.consideration hα' hA q,
      hT _ hAD hA]
    have h1 : ∑ C ∈ ({o, x, y} : Finset X).powerset with o ∈ C ∧ q C, α' C =
        α' {o} / α {o} * ∑ C ∈ ({o, x, y} : Finset X).powerset with o ∈ C ∧ q C, α C := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hC
      exact hprop C (hclosed _ hAD C hC.1 hC.2.1) hC.2.1
    rw [h1, mul_div_mul_left _ _ hc.ne']
  have hpos : 0 < P.real {ω | {x, y} ⊆ Γ ω {o, x, y}} := by
    classical
    rw [LuceLaw.real_setOf h.consideration hα hA fun C => {x, y} ⊆ C]
    refine div_pos (Finset.sum_pos (fun C hC => ?_) ⟨{o, x, y}, ?_⟩) (luceTotal_pos hα.1 hA)
    · simp only [Finset.mem_filter] at hC
      exact hα.1 C hC.2.1
    · simp only [Finset.mem_filter]
      exact ⟨Finset.mem_powerset_self _, hA, Finset.subset_insert o _⟩
  have hxA : x ∈ ({o, x, y} : Finset X) := by simp
  refine lt_iff_of_no_reversal ?_ ?_
  · rintro ⟨h4, h5⟩
    have h6 := h.compare hx hv h' hv' (heq _ hAD hA x hxA) h4 h5
    rw [hreal fun C => x ∈ C, sub_self] at h6
    exact hpos.ne' h6
  · rintro ⟨h4, h5⟩
    have h6 := h'.compare hx hv' h hv (heq _ hAD hA x hxA).symm h4 h5
    rw [hreal fun C => x ∈ C, sub_self, ← hreal fun C => {x, y} ⊆ C] at h6
    exact hpos.ne' h6

/-- **Proposition 11.9 (iii)** (Strzalecki, p. 153): if `ρ` has a Luce random consideration
representation with a deterministic utility that ranks `o` last, then the utility is ordinally
unique, and the weights `α` are unique up to a common factor. -/
theorem proposition_11_9_iii {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ}
    {α α' : Finset X → ℝ} {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ)
    (hv : RanksLast o v) (hα : LuceLaw o α (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ) (hv' : RanksLast o v')
    (hα' : LuceLaw o α' (considerationLaw Q Δ)) :
    (∀ x y, v x < v y ↔ v' x < v' y) ∧ ∃ c > 0, ∀ C, o ∈ C → α' C = c * α C := by
  have h1 := proposition_11_9_iii_domain h hv hα h' hv' hα' (𝒟 := Set.univ)
    (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ => rfl
  exact ⟨h1.2 fun _ _ => trivial, _, div_pos (hα'.1 _ (Finset.mem_singleton_self o))
    (hα.1 _ (Finset.mem_singleton_self o)), fun C hC => h1.1 C trivial hC⟩

/-- Luce random consideration representations exist for all positive weights and all one-to-one
utilities. -/
theorem exists_lrc {o : X} {α : Finset X → ℝ} (hα : ∀ C, o ∈ C → 0 < α C) {v : X → ℝ}
    (hv : Function.Injective v) : ∃ (ρ : SCF X) (Ω : Type u) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (Γ : Ω → Finset X → Finset X), RCRep (defaultMenus o) P Γ (fun _ => v) ρ ∧
        LuceLaw o α (considerationLaw P Γ) := by
  obtain ⟨Ω, m, P, Γ, h1, h2⟩ := exists_consideration (𝒜 := defaultMenus o)
    (fun A C => if o ∈ C then α C / luceTotal o α A else 0) (fun A hA C => by
      split_ifs with hC
      · exact (div_pos (hα C hC) (luceTotal_pos hα hA)).le
      · exact le_rfl) (fun A hA => claim_11_2_lrc_distribution hα hA)
    fun A _ C hC => ite_eq_right hC
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨o, hA⟩) h1 (U := fun _ => v)
    measurable_const fun _ => hv
  refine ⟨ρ, Ω, m, P, Γ, hρ, hα, fun A hA C hC hCA => ?_⟩
  rw [h2 A hA C (Finset.mem_powerset.2 hCA), ite_eq_left hC]

/-- **On a smaller domain only the weights of the menus in the domain are unique** (Strzalecki,
p. 153, on part (iii)): the weights of other sets do not influence the choices on a domain that is
closed under inclusion. For `𝒟` the menus with at most three elements, and four alternatives, the
weight of the whole set is not determined. -/
theorem claim_11_2_domain_weights {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v : X → ℝ}
    {α α' : Finset X → ℝ} {ρ ρ' : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ)
    (hα : LuceLaw o α (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v) ρ')
    (hα' : LuceLaw o α' (considerationLaw Q Δ)) {A : Finset X} (hA : o ∈ A)
    (heq : ∀ C ⊆ A, o ∈ C → α C = α' C) : ∀ x ∈ A, ρ.P A x = ρ'.P A x := by
  classical
  intro x hx
  have hT : luceTotal o α A = luceTotal o α' A := by
    refine Finset.sum_congr rfl fun C hC => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    exact heq C hC.1 hC.2
  rw [h.det hA hx, h'.det hA hx]
  refine Finset.sum_congr rfl fun C hC => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hC
  by_cases hoC : o ∈ C
  · rw [hα.2 A hA C hoC hC.1, hα'.2 A hA C hoC hC.1, heq C hC.1 hoC, hT]
  · rw [h.consideration.law_eq_zero hA hoC, h'.consideration.law_eq_zero hA hoC]

/-! ### Proposition 11.8 -/

/-- The weights of a Luce form for independent consideration: `∏_{x ∈ C \ {o}} γ x / (1 - γ x)`. -/
noncomputable def oddsWeights (o : X) (γ : X → ℝ) (C : Finset X) : ℝ :=
  ∏ x ∈ C.erase o, γ x / (1 - γ x)

/-- **Independent consideration with `0 < γ x < 1` has the Luce form** with the weights
`∏_{x ∈ C \ {o}} γ x / (1 - γ x)`. -/
theorem independentLaw_luceLaw {o : X} {γ : X → ℝ} (hγ : IsAttention o γ)
    (hpos : ∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) {m : Finset X → Finset X → ℝ}
    (hm : IndependentLaw o γ m) : LuceLaw o (oddsWeights o γ) m := by
  have h1 : ∀ C, 0 < oddsWeights o γ C := fun C => Finset.prod_pos fun x hx => by
    obtain ⟨h2, h3⟩ := hpos x (Finset.mem_erase.1 hx).1
    exact div_pos h2 (sub_pos.2 h3)
  have h2 : ∀ A, o ∈ A → ∀ C, o ∈ C → C ⊆ A →
      m A C = oddsWeights o γ C * ∏ x ∈ A.erase o, (1 - γ x) := by
    intro A hA C hC hCA
    have h3 : A.erase o \ C.erase o = A \ C := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, not_and]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6⟩
        exact ⟨h5, h6 h4⟩
      · rintro ⟨h4, h5⟩
        exact ⟨⟨fun he => h5 (he ▸ hC), h4⟩, fun _ => h5⟩
    rw [hm A hA C hC hCA, ← Finset.mul_prod_erase C γ hC, hγ.default, one_mul, oddsWeights,
      ← Finset.prod_sdiff (Finset.erase_subset_erase o hCA), h3, Finset.prod_div_distrib]
    have h4 : ∏ x ∈ C.erase o, (1 - γ x) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
      (sub_pos.2 (hpos x (Finset.mem_erase.1 hx).1).2).ne'
    field_simp
  refine ⟨fun C _ => h1 C, fun A hA C hC hCA => ?_⟩
  have h3 : luceTotal o (oddsWeights o γ) A * ∏ x ∈ A.erase o, (1 - γ x) = 1 := by
    have h4 := sum_independent hγ.default hA (subset_refl A)
    rw [Finset.sdiff_self, Finset.prod_empty] at h4
    rw [luceTotal, Finset.sum_mul]
    refine Eq.trans ?_ h4
    refine Finset.sum_congr rfl fun D hD => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hD
    rw [← h2 A hA D hD.2 hD.1, hm A hA D hD.2 hD.1]
  rw [h2 A hA C hC hCA, eq_div_iff (luceTotal_pos (fun C _ => h1 C) hA).ne', mul_assoc,
    mul_comm (∏ x ∈ A.erase o, (1 - γ x)), h3, mul_one]

/-- The key step: if dropping `x` from the menu changes the total weight by a factor `p x` that does
not depend on the menu, then the total weight is a product. The hypothesis is only used for one
alternative of each menu. -/
theorem luceTotal_eq_prod {o : X} {α : Finset X → ℝ} {p : X → ℝ}
    (h : ∀ A : Finset X, o ∈ A → A ≠ {o} → ∃ x ∈ A, x ≠ o ∧
      luceTotal o α (A.erase x) = p x * luceTotal o α A) :
    ∀ A : Finset X, o ∈ A → (∏ x ∈ A.erase o, p x) * luceTotal o α A = α {o} := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA
    by_cases hne : A = {o}
    · rw [hne]
      have h1 : ({o} : Finset X).powerset.filter (o ∈ ·) = {{o}} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
          Finset.subset_singleton_iff]
        constructor
        · rintro ⟨rfl | h2, h3⟩
          · exact absurd h3 (Finset.notMem_empty o)
          · exact h2
        · rintro rfl
          exact ⟨Or.inr rfl, Finset.mem_singleton_self o⟩
      rw [luceTotal, h1, Finset.sum_singleton]
      simp
    · obtain ⟨x, hx, hxo, h1⟩ := h A hA hne
      have h2 := ih (A.erase x) (Finset.erase_ssubset hx) (Finset.mem_erase.2 ⟨hxo.symm, hA⟩)
      rw [h1, Finset.erase_right_comm] at h2
      rw [← Finset.mul_prod_erase (A.erase o) p (Finset.mem_erase.2 ⟨hxo, hx⟩), ← h2]
      ring

omit [DecidableEq X] in
/-- The best alternative of a menu is chosen iff it is considered. -/
theorem RCRep.best {o x : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {v : X → ℝ}
    {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) {A : Finset X} (hA : o ∈ A)
    (hx : x ∈ A) (hmax : ∀ y ∈ A, v y ≤ v x) : ρ.P A x = P.real {ω | x ∈ Γ ω A} := by
  rw [h.prob_eq A hA x hx]
  refine measureReal_congr ?_
  filter_upwards [h.consideration.subset A hA] with ω hω
  exact propext ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun y hy => hmax y (hω hy)⟩⟩

/-- Under the Luce formula `x` is not considered with probability `∑_{C ⊆ A \ {x}} α_C / ∑_{C ⊆ A}
α_C`. -/
theorem LuceLaw.real_mem {o x : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X}
    {α : Finset X → ℝ} (h : IsRandomConsideration (defaultMenus o) P Γ)
    (hα : LuceLaw o α (considerationLaw P Γ)) {A : Finset X} (hA : o ∈ A) :
    P.real {ω | x ∈ Γ ω A} = 1 - luceTotal o α (A.erase x) / luceTotal o α A := by
  have := h.isProb
  have h1 := h.real_split (mem_defaultMenus.2 hA) (fun _ => True) fun C => x ∈ C
  have h2 := LuceLaw.real_setOf h hα hA fun C => x ∉ C
  have h3 : A.powerset.filter (fun C => o ∈ C ∧ x ∉ C) = (A.erase x).powerset.filter (o ∈ ·) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h4, h5, h6⟩
      exact ⟨fun y hy => Finset.mem_erase.2 ⟨fun he => h6 (he ▸ hy), h4 hy⟩, h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨h4.trans (Finset.erase_subset x A), h5, fun h6 => Finset.notMem_erase x A (h4 h6)⟩
  rw [h3] at h2
  simp only [true_and] at h1
  rw [h2] at h1
  have h4 : P.real {_ω : Ω | True} = 1 := by
    rw [Set.ofPred_true, probReal_univ]
  rw [h4] at h1
  rw [luceTotal, ← h1]
  ring

/-- The total weight of the menu `{o}`. -/
theorem luceTotal_singleton (o : X) (α : Finset X → ℝ) : luceTotal o α {o} = α {o} := by
  rw [luceTotal, sum_default_subsets (Finset.mem_singleton_self o), Finset.erase_singleton,
    Finset.powerset_empty, Finset.sum_singleton]
  rfl

/-- The total weight of a menu `{o, x}`. -/
theorem luceTotal_pair {o x : X} (hx : x ≠ o) (α : Finset X → ℝ) :
    luceTotal o α {o, x} = α {o} + α {o, x} := by
  have h1 : ({o, x} : Finset X).erase o = {x} := by
    rw [← Finset.sdiff_singleton_eq_erase, pair_sdiff_default hx]
  rw [luceTotal, sum_default_subsets (Finset.mem_insert_self o _), h1, ← insert_empty_eq x,
    Finset.sum_powerset_insert (Finset.notMem_empty x), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton]
  rfl

/-- If the probability that only `o` is considered is a product, then a constant random
consideration set is independent. -/
theorem independentLaw_of_default {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) {γ : X → ℝ}
    (hγ : IsAttention o γ) (hdef : ∀ A : Finset X, o ∈ A →
      considerationLaw P (fun ω => traceMenu (B ω)) A {o} = ∏ x ∈ A \ {o}, (1 - γ x)) :
    IndependentLaw o γ (considerationLaw P fun ω => traceMenu (B ω)) := by
  obtain ⟨Ψ, m, Q, B', h1, h2⟩ := exists_independent_set hγ
  intro A hA C hC hCA
  rw [← h2 A hA C hC hCA]
  refine eq_of_luceTotal_eq (A := A) (fun D hD hDA => ?_) C hC hCA
  have hoE : o ∈ insert o (A \ D) := Finset.mem_insert_self o _
  rw [luceTotal_trace h hA hD hDA, luceTotal_trace h1 hA hD hDA, hdef _ hoE,
    claim_11_2_only_default hγ h2 hoE]

/-- The common last step of Proposition 11.8 and of its version for a given random consideration
set. -/
theorem independentLaw_of_factor {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) {α : Finset X → ℝ}
    (hα : ∀ C, o ∈ C → 0 < α C) (hdef : ∀ A : Finset X, o ∈ A →
      considerationLaw P (fun ω => traceMenu (B ω)) A {o} = α {o} / luceTotal o α A)
    (hfac : ∀ A : Finset X, o ∈ A → A ≠ {o} → ∃ x ∈ A, x ≠ o ∧
      luceTotal o α (A.erase x) = α {o} / luceTotal o α {o, x} * luceTotal o α A) :
    ∃ γ : X → ℝ, IsAttention o γ ∧ (∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) ∧
      IndependentLaw o γ (considerationLaw P fun ω => traceMenu (B ω)) := by
  let p : X → ℝ := fun x => α {o} / luceTotal o α {o, x}
  have h0 := hα {o} (Finset.mem_singleton_self o)
  have hp : ∀ x, x ≠ o → 0 < p x ∧ p x < 1 := by
    intro x hx
    have h1 := hα {o, x} (Finset.mem_insert_self o _)
    simp only [p, luceTotal_pair hx]
    exact ⟨div_pos h0 (add_pos h0 h1), (div_lt_one (add_pos h0 h1)).2 (by linarith)⟩
  have hγ : IsAttention o fun x => if x = o then 1 else 1 - p x := by
    refine ⟨fun x => ?_, fun x => ?_, by simp⟩
    · split_ifs with hx
      · exact zero_le_one
      · linarith [(hp x hx).2]
    · split_ifs with hx
      · exact le_rfl
      · linarith [(hp x hx).1]
  refine ⟨_, hγ, fun x hx => ?_, independentLaw_of_default h hγ fun A hA => ?_⟩
  · simp only [hx, ↓reduceIte]
    constructor <;> linarith [(hp x hx).1, (hp x hx).2]
  · rw [hdef A hA, div_eq_iff (luceTotal_pos hα hA).ne', ← luceTotal_eq_prod (p := p) hfac A hA,
      Finset.sdiff_singleton_eq_erase]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [(Finset.mem_erase.1 hx).1, ↓reduceIte]
    ring

/-- **The characterisation for a given random consideration set** (Strzalecki, p. 153; Kovach and
Suleymanov, 2021): a constant random consideration set `B ∩ A` has the Luce form iff it is
independent with `0 < γ x < 1` for all `x ≠ o`. The set `X` is arbitrary. -/
theorem claim_11_2_given_representation {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) :
    (∃ α, LuceLaw o α (considerationLaw P fun ω => traceMenu (B ω))) ↔
      ∃ γ : X → ℝ, IsAttention o γ ∧ (∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) ∧
        IndependentLaw o γ (considerationLaw P fun ω => traceMenu (B ω)) := by
  constructor
  · rintro ⟨α, hα⟩
    refine independentLaw_of_factor h hα.1 (fun A hA => hα.2 A hA {o}
      (Finset.mem_singleton_self o) (Finset.singleton_subset_iff.2 hA)) fun A hA hne => ?_
    have h1 : ∃ x ∈ A, x ≠ o := by
      by_contra h2
      push Not at h2
      exact hne (Finset.eq_singleton_iff_unique_mem.2 ⟨hA, h2⟩)
    obtain ⟨x, hx, hxo⟩ := h1
    refine ⟨x, hx, hxo, ?_⟩
    have hop : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
    have h2 := LuceLaw.real_mem (x := x) h hα hA
    have h3 := LuceLaw.real_mem (x := x) h hα hop
    have h4 : {ω | x ∈ traceMenu (B ω) A} = {ω | x ∈ traceMenu (B ω) {o, x}} := by
      ext ω
      simp [mem_traceMenu, hx]
    have h5 : ({o, x} : Finset X).erase x = {o} := by
      rw [Finset.pair_comm, Finset.erase_insert]
      simpa using hxo
    rw [h4, h3, h5, luceTotal_singleton] at h2
    have h7 := luceTotal_pos hα.1 hA
    have h8 : luceTotal o α (A.erase x) / luceTotal o α A = α {o} / luceTotal o α {o, x} := by
      linarith
    exact (div_eq_iff h7.ne').1 h8
  · rintro ⟨γ, hγ, hpos, hm⟩
    exact ⟨_, independentLaw_luceLaw hγ hpos hm⟩

/-- In a Luce random consideration representation with a utility that ranks `o` last there are no
ties. -/
theorem LuceLaw.no_tie {o x y : X} (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y) {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} {v : X → ℝ} {ρ : SCF X} {α : Finset X → ℝ}
    (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v)
    (hα : LuceLaw o α (considerationLaw P Γ)) : v x ≠ v y := by
  intro he
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  have h1 := ρ.sum_eq_one {o, x, y} ⟨o, hA⟩
  rw [Finset.sum_insert (by simp [hx.symm, hy.symm]), Finset.sum_pair hxy,
    LuceLaw.default h hv hα hA] at h1
  have hmax : ∀ z ∈ ({o, x, y} : Finset X), v z ≤ v x ∧ v z ≤ v y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨(hv x hx).le, (hv y hy).le⟩
    · exact ⟨le_rfl, he.le⟩
    · exact ⟨he.ge, le_rfl⟩
  rw [h.best hA (by simp) fun z hz => (hmax z hz).1, h.best hA (by simp) fun z hz => (hmax z hz).2]
    at h1
  have hc := h.consideration
  have := hc.isProb
  -- the three events cover the space, and `{x, y} ⊆ Γ` is counted twice
  have h2 := hc.real_split (mem_defaultMenus.2 hA) (fun _ => True) fun C => x ∈ C ∨ y ∈ C
  have h3 := hc.real_split (mem_defaultMenus.2 hA) (fun C => x ∈ C ∨ y ∈ C) fun C => x ∈ C
  have h4 := hc.real_split (mem_defaultMenus.2 hA) (fun C => y ∈ C) fun C => x ∈ C
  have h5 : {ω | (x ∈ Γ ω {o, x, y} ∨ y ∈ Γ ω {o, x, y}) ∧ x ∈ Γ ω {o, x, y}} =
      {ω | x ∈ Γ ω {o, x, y}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    tauto
  have h6 : {ω | (x ∈ Γ ω {o, x, y} ∨ y ∈ Γ ω {o, x, y}) ∧ ¬ x ∈ Γ ω {o, x, y}} =
      {ω | y ∈ Γ ω {o, x, y} ∧ ¬ x ∈ Γ ω {o, x, y}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    tauto
  have h7 : P.real {ω | True ∧ ¬ (x ∈ Γ ω {o, x, y} ∨ y ∈ Γ ω {o, x, y})} =
      α {o} / luceTotal o α {o, x, y} := by
    rw [← hα.2 _ hA {o} (Finset.mem_singleton_self o) (Finset.singleton_subset_iff.2 hA)]
    refine measureReal_congr ?_
    filter_upwards [hc.subset _ (mem_defaultMenus.2 hA)] with ω hω
    have ho : o ∈ Γ ω {o, x, y} := hc.mem _ hA ω
    refine propext ⟨fun h8 => ?_, fun h8 => ?_⟩
    · refine Finset.eq_singleton_iff_unique_mem.2 ⟨ho, fun z hz => ?_⟩
      have h9 := hω hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h9
      rcases h9 with h9 | rfl | rfl
      · exact h9
      · exact absurd (Or.inl hz) h8.2
      · exact absurd (Or.inr hz) h8.2
    · have h8' : Γ ω {o, x, y} = {o} := h8
      refine ⟨trivial, ?_⟩
      rw [h8']
      simp [hx, hy]
  have h8 : 0 < P.real {ω | y ∈ Γ ω {o, x, y} ∧ x ∈ Γ ω {o, x, y}} := by
    rw [LuceLaw.real_setOf hc hα hA fun C => y ∈ C ∧ x ∈ C]
    refine div_pos (Finset.sum_pos (fun C hC => ?_) ⟨{o, x, y}, ?_⟩) (luceTotal_pos hα.1 hA)
    · simp only [Finset.mem_filter] at hC
      exact hα.1 C hC.2.1
    · simp
  have h9 : P.real {_ω : Ω | True} = 1 := by
    rw [Set.ofPred_true, probReal_univ]
  simp only [true_and] at h2 h7
  rw [h5, h6] at h3
  rw [h9, h7] at h2
  linarith

/-- **Proposition 11.8, "if"** (Strzalecki, p. 153; Suleymanov, 2023). Let `ρ` have a constant
random consideration representation and a Luce random consideration representation, both with
deterministic utilities that rank `o` last; the two representations may be different. Then the
utilities are ordinally the same, and the constant representation is an independent one, with
`0 < γ x < 1` for `x ≠ o`. The set `X` is arbitrary and the random set may be infinite. -/
theorem proposition_11_8_if {o : X} {P : Measure Ω} {Q : Measure Ψ} {B : Ω → Set X}
    {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ} {α : Finset X → ℝ} {ρ : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ) (hv' : RanksLast o v')
    (hα : LuceLaw o α (considerationLaw Q Δ)) :
    (∀ x y, v x < v y ↔ v' x < v' y) ∧
      ∃ γ : X → ℝ, IsAttention o γ ∧ (∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) ∧
        IndependentLaw o γ (considerationLaw P fun ω => traceMenu (B ω)) := by
  have hc := h.consideration
  have hc' := h'.consideration
  have := hc.isProb
  -- the best alternative of a menu is chosen with the same probability as from `{o, x}`
  have hbest : ∀ (A : Finset X) (x : X), o ∈ A → x ∈ A → x ≠ o → (∀ y ∈ A, v y ≤ v x) →
      ρ.P A x = 1 - α {o} / luceTotal o α {o, x} := by
    intro A x hA hx hxo hmax
    have hop : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
    have hxp : x ∈ ({o, x} : Finset X) := by simp
    have h1 : ρ.P {o, x} x = P.real {ω | x ∈ traceMenu (B ω) {o, x}} :=
      h.best hop hxp fun y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (hv x hxo).le
        · exact le_rfl
    have h2 : {ω | x ∈ traceMenu (B ω) A} = {ω | x ∈ traceMenu (B ω) {o, x}} := by
      ext ω
      simp [mem_traceMenu, hx]
    rw [h.best hA hx hmax, h2, ← h1, h'.pair hxo hv', hα.2 _ hop {o} (Finset.mem_singleton_self o)
      (Finset.singleton_subset_iff.2 hop)]
  have hlt : ∀ x y, x ≠ o → y ≠ o → x ≠ y → v y ≤ v x → v' y < v' x := by
    intro x y hx hy hxy hyx
    have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
    refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (LuceLaw.no_tie hx hy hxy h' hv' hα).symm
    have h2 := hbest {o, x, y} x hA (by simp) hx fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (hv x hx).le
      · exact le_rfl
      · exact hyx
    rw [(h'.triple hx hv').2 h1] at h2
    -- under the Luce form the set is `{o, x}` in this event
    have h3 : Q.real {ω | x ∈ Δ ω {o, x, y} ∧ y ∉ Δ ω {o, x, y}} =
        α {o, x} / luceTotal o α {o, x, y} := by
      have hop : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
      rw [← hα.2 _ hA {o, x} hop (Finset.insert_subset_insert o (by simp))]
      refine measureReal_congr ?_
      filter_upwards [hc'.subset _ (mem_defaultMenus.2 hA)] with ω hω
      have ho : o ∈ Δ ω {o, x, y} := hc'.mem _ hA ω
      refine propext ⟨fun h8 => ?_, fun h8 => ?_⟩
      · ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          have h9 := hω hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at h9
          rcases h9 with h9 | h9 | rfl
          · exact Or.inl h9
          · exact Or.inr h9
          · exact absurd hz h8.2
        · rintro (rfl | rfl)
          · exact ho
          · exact h8.1
      · have h8' : Δ ω {o, x, y} = {o, x} := h8
        change x ∈ Δ ω {o, x, y} ∧ y ∉ Δ ω {o, x, y}
        rw [h8']
        simp [hy, hxy.symm]
    have hop : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
    have a0 := hα.1 {o} (Finset.mem_singleton_self o)
    have a1 := hα.1 {o, x} hop
    have a2 := hα.1 {o, x, y} hA
    have h4 : luceTotal o α {o, x} < luceTotal o α {o, x, y} := by
      refine Finset.sum_lt_sum_of_subset (i := {o, x, y}) ?_ ?_ ?_ a2 ?_
      · exact Finset.filter_subset_filter _
          (Finset.powerset_mono.2 (Finset.insert_subset_insert o (by simp)))
      · simp
      · simp only [Finset.mem_filter, Finset.mem_powerset, not_and]
        intro h5
        have h6 : y ∈ ({o, x} : Finset X) := h5 (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h6
        exact absurd h6 (not_or.2 ⟨hy, hxy.symm⟩)
      · intro C hC _
        exact (hα.1 C (Finset.mem_filter.1 hC).2).le
    rw [h3, luceTotal_pair hx] at h2
    rw [luceTotal_pair hx] at h4
    have h5 : 1 - α {o} / (α {o} + α {o, x}) = α {o, x} / (α {o} + α {o, x}) := by
      field_simp
      ring
    rw [h5] at h2
    exact absurd h2 (div_lt_div_of_pos_left a1 (add_pos a0 a1) h4).ne
  have hord : ∀ x y, v x < v y ↔ v' x < v' y := ordinal_of_pairs hv hv' fun x y hx hy hxy =>
    ⟨fun h1 => hlt y x hy hx hxy.symm h1.le, fun h1 => not_le.1 fun h2 =>
      (hlt x y hx hy hxy h2).asymm h1⟩
  refine ⟨hord, independentLaw_of_factor hc hα.1 (fun A hA => ?_) fun A hA hne => ?_⟩
  · rw [← h.default hv hA, LuceLaw.default h' hv' hα hA]
  · obtain ⟨x, hx, hmax⟩ := A.exists_max_image v ⟨o, hA⟩
    have hxo : x ≠ o := by
      rintro rfl
      refine hne (Finset.eq_singleton_iff_unique_mem.2 ⟨hA, fun y hy => ?_⟩)
      by_contra hy'
      exact absurd (hv y hy') (not_lt.2 (hmax y hy))
    refine ⟨x, hx, hxo, ?_⟩
    have hmax' : ∀ y ∈ A, v' y ≤ v' x := fun y hy => not_lt.1 fun h1 =>
      absurd ((hord x y).2 h1) (not_lt.2 (hmax y hy))
    have h1 := hbest A x hA hx hxo hmax
    rw [h'.best hA hx hmax', LuceLaw.real_mem hc' hα hA] at h1
    have h2 : luceTotal o α (A.erase x) / luceTotal o α A = α {o} / luceTotal o α {o, x} := by
      linarith
    exact (div_eq_iff (luceTotal_pos hα.1 hA).ne').1 h2

/-- **Proposition 11.8, "only if"** (Strzalecki, p. 153), for a finite set `X`: an independent
random consideration representation with `0 < γ x < 1` for `x ≠ o`, in which utility is independent
of consideration, also has the Luce form, and `ρ` has a constant random consideration
representation. -/
theorem proposition_11_8_only_if [Finite X] {Ω : Type u} [MeasurableSpace Ω] {o : X}
    {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {U : Ω → X → ℝ} {ρ : SCF X} {γ : X → ℝ}
    (h : RCRep (defaultMenus o) P Γ U ρ) (hi : IndependentTastes (defaultMenus o) P Γ U)
    (hγ : IsAttention o γ) (hpos : ∀ x, x ≠ o → 0 < γ x ∧ γ x < 1)
    (hm : IndependentLaw o γ (considerationLaw P Γ)) : HasCRC o ρ ∧ HasLRC o ρ :=
  ⟨proposition_11_6_irc_crc h hi hγ hm,
    Ω, inferInstance, P, Γ, U, _, h, independentLaw_luceLaw hγ hpos hm⟩

/-- `ρ` has an independent random consideration representation with a deterministic utility that
ranks the status quo last and with probabilities `0 < γ x < 1` for `x ≠ o`. -/
def HasDetIRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (v : X → ℝ) (γ : X → ℝ), RCRep (defaultMenus o) P Γ (fun _ => v) ρ ∧ RanksLast o v ∧
      IsAttention o γ ∧ (∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) ∧
        IndependentLaw o γ (considerationLaw P Γ)

omit [DecidableEq X] in
/-- `ρ` has a constant random consideration representation with a random menu and a deterministic
utility that ranks the status quo last. -/
def HasDetCRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Ω → Finset X) (v : X → ℝ),
    RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ ∧ RanksLast o v

/-- `ρ` has a Luce random consideration representation with a deterministic utility that ranks the
status quo last. -/
def HasDetLRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (v : X → ℝ) (α : Finset X → ℝ), RCRep (defaultMenus o) P Γ (fun _ => v) ρ ∧ RanksLast o v ∧
      LuceLaw o α (considerationLaw P Γ)

/-- **Proposition 11.8** (Strzalecki, p. 153), for a finite set `X`, deterministic utilities that
rank the status quo last, and probabilities `γ x` strictly between zero and one: `ρ` has an
independent random consideration representation iff it has a constant one and a Luce one. -/
theorem proposition_11_8 [Finite X] (o : X) (ρ : SCF X) :
    HasDetIRC o ρ ↔ HasDetCRC o ρ ∧ HasDetLRC o ρ := by
  classical
  constructor
  · rintro ⟨Ω, m, P, Γ, v, γ, h, hv, hγ, hpos, hm⟩
    refine ⟨?_, Ω, m, P, Γ, v, _, h, hv, independentLaw_luceLaw hγ hpos hm⟩
    have := h.consideration.isProb
    obtain ⟨Ψ, m', Q, B, h1, h2⟩ := exists_independent_set hγ
    have h3 := h.transfer (independentTastes_const _ P Γ v) h1 fun A hA C hC hCA => by
      rw [h2 A hA C hC hCA, hm A hA C hC hCA]
    refine ⟨Ψ × Ω, inferInstance, Q.prod P, fun s => (B s.1).toFinite.toFinset, v, ?_, hv⟩
    simpa using h3
  · rintro ⟨⟨Ω, m, P, B, v, h, hv⟩, Ψ, m', Q, Δ, v', α, h', hv', hα⟩
    obtain ⟨-, γ, hγ, hpos, hm⟩ := proposition_11_8_if h hv h' hv' hα
    exact ⟨Ω, m, P, _, v, γ, h, hv, hγ, hpos, hm⟩

/-- In a Luce random consideration representation the status quo is always chosen with positive
probability, also if the utility is random. -/
theorem HasLRC.default_pos {o : X} {ρ : SCF X} (h : HasLRC o ρ) {A : Finset X} (hA : o ∈ A) :
    0 < ρ.P A o := by
  obtain ⟨Ω, m, P, Γ, U, α, h, hα⟩ := h
  have := h.consideration.isProb
  have h1 := hα.2 A hA {o} (Finset.mem_singleton_self o) (Finset.singleton_subset_iff.2 hA)
  have h2 : 0 < considerationLaw P Γ A {o} := by
    rw [h1]
    exact div_pos (hα.1 _ (Finset.mem_singleton_self o)) (luceTotal_pos hα.1 hA)
  rw [h.prob_eq A hA o hA]
  refine h2.trans_le (measureReal_mono fun ω hω => ?_)
  have hω' : Γ ω A = {o} := hω
  change o ∈ Γ ω A ∧ ∀ y ∈ Γ ω A, U ω y ≤ U ω o
  rw [hω']
  simp

/-- **Proposition 11.8 fails if `γ x = 1` is allowed** for an alternative `x ≠ o` ("between zero and
one" on p. 152 can be read in this way): if everything is always considered, then `ρ` has an
independent and a constant representation, but no Luce representation, because in the latter the
status quo is chosen with positive probability. -/
theorem proposition_11_8_one_false : ∃ ρ : SCF (Fin 2),
    HasIRC 0 ρ ∧ HasDetCRC 0 ρ ∧ ¬ HasLRC 0 ρ := by
  have hγ : IsAttention (0 : Fin 2) fun _ => 1 :=
    ⟨fun _ => zero_le_one, fun _ => le_rfl, rfl⟩
  obtain ⟨Ω, m, P, B, h1, h2⟩ := exists_independent_set hγ
  have hinj : Function.Injective fun x : Fin 2 => ((x : ℕ) : ℝ) := fun x y hxy =>
    Fin.ext (Nat.cast_injective hxy)
  have hlast : RanksLast (0 : Fin 2) fun x => ((x : ℕ) : ℝ) := by
    intro x hx
    have : 0 < (x : ℕ) := Nat.pos_of_ne_zero fun h => hx (Fin.ext h)
    simpa using this
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ x => ((x : ℕ) : ℝ)) measurable_const fun _ => hinj
  refine ⟨ρ, ⟨Ω, m, P, _, _, _, hρ, hγ, h2⟩, ?_, fun h => ?_⟩
  · classical
    refine ⟨Ω, m, P, fun ω => (B ω).toFinite.toFinset, _, ?_, hlast⟩
    have h4 : (fun ω => traceMenu ((B ω).toFinite.toFinset : Set (Fin 2))) =
        fun ω => traceMenu (B ω) := by
      funext ω
      rw [Set.Finite.coe_toFinset]
    rw [h4]
    exact hρ
  · have h3 := h.default_pos (A := {0, 1}) (by simp)
    rw [hρ.default hlast (mem_defaultMenus.2 (by simp)),
      claim_11_2_only_default hγ h2 (by simp), pair_sdiff_default (by simp)] at h3
    simp at h3

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Monotone random consideration and revealed preference

Strzalecki, *Stochastic Choice Theory*, Section 11.2 (p. 154), on Cattaneo, Ma, Masatlioglu and
Suleymanov (2020): `x ≻* y` if adding `y` to a menu causes `x` to be chosen strictly more often.
The book states two results without proof; both are proved here for a finite set `X`.

* The model has no status quo: the menus are all nonempty finite sets, and the consideration sets
  are nonempty. The preference is deterministic and strict (a one-to-one utility).
* The monotone class is characterised by acyclicity of `≻*` (`claim_11_2_mrc_iff_acyclic`).
* The book says that `x ≻* y` iff the utility of `x` is above that of `y` in all monotone
  representations. "Only if" is true. "If" is false (`claim_11_2_mrc_identified_printed_false`): the
  correct relation is the transitive closure of `≻*` (`claim_11_2_mrc_identified`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u} [DecidableEq X]

omit [DecidableEq X] in
/-- All nonempty finite menus: the collection of menus if there is no status quo (Strzalecki,
p. 154). -/
def allMenus (X : Type*) : Set (Finset X) := {A | A.Nonempty}

/-- **Revealed preference** (Strzalecki, p. 154): `x ≻* y` if adding `y` to some menu causes `x` to
be chosen strictly more often. -/
def RevealedPreferred (ρ : SCF X) (x y : X) : Prop :=
  ∃ A : Finset X, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ ρ.P (A.erase y) x < ρ.P A x

/-- The utility `v` belongs to a monotone random consideration representation of `ρ`, on the
collection `𝒜` of menus. -/
def IsMRCUtility (𝒜 : Set (Finset X)) (ρ : SCF X) (v : X → ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X),
    RCRep 𝒜 P Γ (fun _ => v) ρ ∧ Function.Injective v ∧ MonotoneLaw 𝒜 (considerationLaw P Γ)

/-- `ρ ∼ MRC` iff some utility belongs to a monotone representation. -/
theorem hasMRC_iff (𝒜 : Set (Finset X)) (ρ : SCF X) :
    HasMRC 𝒜 ρ ↔ ∃ v, IsMRCUtility 𝒜 ρ v :=
  ⟨fun ⟨Ω, m, P, Γ, v, h⟩ => ⟨v, Ω, m, P, Γ, h⟩, fun ⟨v, Ω, m, P, Γ, h⟩ => ⟨Ω, m, P, Γ, v, h⟩⟩

/-- **Revealed preference is preference** (Strzalecki, p. 154): in every monotone random
consideration representation `x ≻* y` implies that the utility of `x` is above that of `y`. The set
`X` is arbitrary. -/
theorem claim_11_2_mrc_revealed {ρ : SCF X} {v : X → ℝ} (h : IsMRCUtility (allMenus X) ρ v)
    {x y : X} (hxy : RevealedPreferred ρ x y) : v y < v x := by
  classical
  obtain ⟨Ω, m, P, Γ, hr, hinj, hmono⟩ := h
  obtain ⟨A, hx, hy, hne, hlt⟩ := hxy
  by_contra hle
  have hvxy : v x < v y := lt_of_le_of_ne (not_lt.1 hle) fun he => hne (hinj he)
  have hA : A ∈ allMenus X := ⟨x, hx⟩
  have hx' : x ∈ A.erase y := Finset.mem_erase.2 ⟨hne, hx⟩
  have hA' : A.erase y ∈ allMenus X := ⟨x, hx'⟩
  refine absurd hlt (not_lt.2 ?_)
  have hmem : ∀ C ∈ A.powerset.filter (fun C => x ∈ C ∧ ∀ z ∈ C, v z ≤ v x), y ∉ C := by
    intro C hC hyC
    simp only [Finset.mem_filter] at hC
    exact absurd (hC.2.2 y hyC) (not_le.2 hvxy)
  have hstep : ∑ C ∈ A.powerset with x ∈ C ∧ ∀ z ∈ C, v z ≤ v x, considerationLaw P Γ A C ≤
      ∑ C ∈ A.powerset with x ∈ C ∧ ∀ z ∈ C, v z ≤ v x, considerationLaw P Γ (A.erase y) C := by
    refine Finset.sum_le_sum fun C hC => ?_
    have hyC := hmem C hC
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    exact hmono A hA C ⟨x, hC.2.1⟩ hC.1 y (Finset.mem_sdiff.2 ⟨hy, hyC⟩)
  have hsub : ∑ C ∈ A.powerset with x ∈ C ∧ ∀ z ∈ C, v z ≤ v x,
      considerationLaw P Γ (A.erase y) C ≤ ∑ C ∈ (A.erase y).powerset with
        x ∈ C ∧ ∀ z ∈ C, v z ≤ v x, considerationLaw P Γ (A.erase y) C := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) fun C _ _ =>
      considerationLaw_nonneg P Γ _ C
    have hyC := hmem C hC
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
    exact ⟨fun z hz => Finset.mem_erase.2 ⟨fun he => hyC (he ▸ hz), hC.1 hz⟩, hC.2⟩
  have e1 := hr.det hA hx
  have e2 := hr.det hA' hx'
  have e3 := hstep.trans hsub
  calc ρ.P A x = _ := e1
    _ = _ := Finset.sum_congr (by ext; simp) fun _ _ => rfl
    _ ≤ _ := e3
    _ = _ := Finset.sum_congr (by ext; simp) fun _ _ => rfl
    _ = _ := e2.symm

/-- The alternatives of `A` that are not better than `x`. -/
noncomputable def notBetter (v : X → ℝ) (A : Finset X) (x : X) : Finset X :=
  A.filter fun y => v y ≤ v x

/-- **Construction of a monotone representation** (Cattaneo et al., 2020): a strict utility that
agrees with `≻*` belongs to a monotone random consideration representation, in which the agent
considers the alternatives that are not better than `x` with probability `ρ(x, A)`. The set `X` is
arbitrary. -/
theorem isMRCUtility_of_agrees {ρ : SCF X} {v : X → ℝ} (hinj : Function.Injective v)
    (h : ∀ x y, RevealedPreferred ρ x y → v y < v x) : IsMRCUtility (allMenus X) ρ v := by
  classical
  have hself : ∀ (A : Finset X), ∀ x ∈ A, x ∈ notBetter v A x := fun A x hx =>
    Finset.mem_filter.2 ⟨hx, le_rfl⟩
  have huniq : ∀ (A : Finset X), ∀ x ∈ A, ∀ y ∈ A, notBetter v A x = notBetter v A y → x = y := by
    intro A x hx y hy he
    have h1 := hself A x hx
    have h2 := hself A y hy
    rw [he] at h1
    rw [← he] at h2
    exact hinj (le_antisymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)
  let m : Finset X → Finset X → ℝ := fun A C =>
    ∑ x ∈ A, if C = notBetter v A x then ρ.P A x else 0
  have hnn : ∀ A C, 0 ≤ m A C := fun A C => Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact ρ.nonneg A x
    · exact le_rfl
  have hswap : ∀ (A : Finset X) (q : Finset X → Prop),
      ∑ C ∈ A.powerset with q C, m A C = ∑ x ∈ A with q (notBetter v A x), ρ.P A x := by
    intro A q
    simp only [m]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq' _ (notBetter v A x)]
    have h1 : notBetter v A x ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    simp only [Finset.mem_filter, h1, true_and]
  obtain ⟨Ψ, mΨ, Q, Γ, hr, hlaw⟩ := exists_rcRep_det (𝒜 := allMenus X) m
    (fun A _ C => hnn A C)
    (fun A hA => by
      have h3 := hswap A fun _ => True
      simp only [Finset.filter_true] at h3
      rw [h3, ρ.sum_eq_one A hA])
    (fun A _ C hC => Finset.sum_eq_zero fun x hx => ite_eq_right fun he =>
      hC ⟨x, by rw [he]; exact hself A x hx⟩) v ρ fun A hA x hx => by
        refine Eq.trans ?_ ((Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans
          (hswap A fun C => x ∈ C ∧ ∀ y ∈ C, v y ≤ v x)).symm
        have h3 : (A.filter fun z => x ∈ notBetter v A z ∧
            ∀ y ∈ notBetter v A z, v y ≤ v x) = {x} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨h4, h5, h6⟩
            exact hinj (le_antisymm (h6 z (hself A z h4)) (Finset.mem_filter.1 h5).2)
          · rintro rfl
            exact ⟨hx, hself A z hx, fun y hy => (Finset.mem_filter.1 hy).2⟩
        refine Eq.trans ?_ (Finset.sum_congr (h3.symm.trans (by ext; simp)) fun _ _ => rfl)
        rw [Finset.sum_singleton]
  refine ⟨Ψ, mΨ, Q, Γ, hr, hinj, fun A hA C hC hCA z hz => ?_⟩
  obtain ⟨hzA, hzC⟩ := Finset.mem_sdiff.1 hz
  have hCA' : C ⊆ A.erase z := fun y hy => Finset.mem_erase.2 ⟨fun he => hzC (he ▸ hy), hCA hy⟩
  have hA' : A.erase z ∈ allMenus X := hC.mono hCA'
  rw [hlaw A hA C (Finset.mem_powerset.2 hCA), hlaw _ hA' C (Finset.mem_powerset.2 hCA')]
  by_cases hex : ∃ x ∈ A, C = notBetter v A x
  · obtain ⟨x, hx, hCx⟩ := hex
    have h1 : m A C = ρ.P A x := by
      simp only [m]
      rw [Finset.sum_eq_single_of_mem x hx, ite_eq_left hCx]
      exact fun y hy hne => ite_eq_right fun he => hne (huniq A y hy x hx (he.symm.trans hCx))
    have hvz : v x < v z := by
      refine not_le.1 fun h2 => hzC ?_
      rw [hCx]
      exact Finset.mem_filter.2 ⟨hzA, h2⟩
    have hne : x ≠ z := fun he => absurd hvz (he ▸ lt_irrefl _)
    have hx' : x ∈ A.erase z := Finset.mem_erase.2 ⟨hne, hx⟩
    have hCx' : C = notBetter v (A.erase z) x := by
      rw [hCx]
      ext y
      simp only [notBetter, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun h2 => ⟨⟨fun he => ?_, h2.1⟩, h2.2⟩, fun h2 => ⟨h2.1.2, h2.2⟩⟩
      exact absurd (he ▸ h2.2) (not_le.2 hvz)
    have h2 : ρ.P (A.erase z) x ≤ m (A.erase z) C := by
      have h3 := Finset.single_le_sum
        (f := fun y => if C = notBetter v (A.erase z) y then ρ.P (A.erase z) y else 0)
        (fun y _ => by
          split_ifs
          · exact ρ.nonneg _ y
          · exact le_rfl) hx'
      simp only [← hCx', ↓reduceIte] at h3
      exact h3
    rw [h1]
    refine le_trans (not_lt.1 fun h3 => ?_) h2
    exact absurd (h x z ⟨A, hx, hzA, hne, h3⟩) hvz.asymm
  · have h1 : m A C = 0 := Finset.sum_eq_zero fun x hx => ite_eq_right fun he => hex ⟨x, hx, he⟩
    rw [h1]
    exact hnn _ C

omit [DecidableEq X] in
/-- An acyclic relation on a finite set is contained in the strict order of a one-to-one utility. -/
theorem exists_utility_of_acyclic [Finite X] {R : X → X → Prop}
    (h : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ v : X → ℝ, Function.Injective v ∧ ∀ x y, R x y → v y < v x := by
  classical
  have := Fintype.ofFinite X
  let r : X → X → Prop := fun x y => Relation.ReflTransGen R y x
  have hr : IsPartialOrder X r :=
    { refl := fun x => Relation.ReflTransGen.refl
      trans := fun x y z h1 h2 => h2.trans h1
      antisymm := fun x y h1 h2 => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h3 | h3
        · exact h3
        · exact absurd (h3.trans_left h2) (h y) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  let v : X → ℝ := fun x => ((Finset.univ.filter fun z => s z x).card : ℝ)
  have hlt : ∀ x y, s x y → x ≠ y → v x < v y := by
    intro x y hxy hne
    refine Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, ?_⟩))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hs.trans _ _ _ hz hxy
    · intro he
      have h1 : y ∈ Finset.univ.filter fun z => s z y := by
        simpa using hs.refl y
      rw [← he] at h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact hne (hs.antisymm _ _ hxy h1)
  refine ⟨v, fun x y he => ?_, fun x y hxy => ?_⟩
  · by_contra hne
    rcases hs.total x y with h1 | h1
    · exact (hlt x y h1 hne).ne he
    · exact (hlt y x h1 (Ne.symm hne)).ne he.symm
  · refine hlt y x (hrs _ _ (Relation.ReflTransGen.single hxy)) ?_
    rintro rfl
    exact h y (Relation.TransGen.single hxy)

omit [DecidableEq X] in
/-- If `a` is not above `b` in the transitive closure of an acyclic relation, then `b` can be put
above `a` without creating a cycle. -/
theorem acyclic_insert {R : X → X → Prop} (h : ∀ x, ¬ Relation.TransGen R x x) {a b : X}
    (hne : a ≠ b) (hab : ¬ Relation.TransGen R a b) :
    ∀ x, ¬ Relation.TransGen (fun x y => R x y ∨ (x = b ∧ y = a)) x x := by
  have key : ∀ x y, Relation.TransGen (fun x y => R x y ∨ (x = b ∧ y = a)) x y →
      Relation.TransGen R x y ∨ (Relation.ReflTransGen R x b ∧ Relation.ReflTransGen R a y) := by
    intro x y hxy
    induction hxy with
    | single h1 =>
      rcases h1 with h1 | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.TransGen.single h1)
      · exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | tail _ h1 ih =>
      rcases h1 with h1 | ⟨rfl, rfl⟩
      · rcases ih with h2 | ⟨h2, h3⟩
        · exact Or.inl (h2.tail h1)
        · exact Or.inr ⟨h2, h3.tail h1⟩
      · refine Or.inr ⟨?_, Relation.ReflTransGen.refl⟩
        rcases ih with h2 | ⟨h2, -⟩
        · exact h2.to_reflTransGen
        · exact h2
  intro x hx
  rcases key x x hx with h1 | ⟨h1, h2⟩
  · exact h x h1
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 (h2.trans h1) with h3 | h3
    · exact hne h3.symm
    · exact hab h3

/-- Along the transitive closure of `≻*` the utility of every monotone representation falls. -/
theorem mrc_transGen {ρ : SCF X} {v : X → ℝ} (h : IsMRCUtility (allMenus X) ρ v) {x y : X}
    (hxy : Relation.TransGen (RevealedPreferred ρ) x y) : v y < v x := by
  induction hxy with
  | single h1 => exact claim_11_2_mrc_revealed h h1
  | tail _ h1 ih => exact (claim_11_2_mrc_revealed h h1).trans ih

/-- **The monotone class is characterised by acyclicity of `≻*`** (Strzalecki, p. 154; Cattaneo et
al., 2020), for a finite set `X`. -/
theorem claim_11_2_mrc_iff_acyclic [Finite X] (ρ : SCF X) :
    HasMRC (allMenus X) ρ ↔ ∀ x, ¬ Relation.TransGen (RevealedPreferred ρ) x x := by
  rw [hasMRC_iff]
  constructor
  · rintro ⟨v, hv⟩ x hx
    exact lt_irrefl _ (mrc_transGen hv hx)
  · intro h
    obtain ⟨v, hinj, hv⟩ := exists_utility_of_acyclic h
    exact ⟨v, isMRCUtility_of_agrees hinj hv⟩

/-- **What monotone consideration reveals, corrected** (Strzalecki, p. 154; Cattaneo et al., 2020),
for a finite set `X`: if `ρ` belongs to the monotone class, then the utility of `x` is above that of
`y` in all monotone representations iff `x` is above `y` in the transitive closure of `≻*`. -/
theorem claim_11_2_mrc_identified [Finite X] {ρ : SCF X} (h : HasMRC (allMenus X) ρ) (x y : X) :
    (∀ v, IsMRCUtility (allMenus X) ρ v → v y < v x) ↔
      Relation.TransGen (RevealedPreferred ρ) x y := by
  have hac := (claim_11_2_mrc_iff_acyclic ρ).1 h
  refine ⟨fun hall => ?_, fun hxy v hv => mrc_transGen hv hxy⟩
  by_contra hxy
  have hne : x ≠ y := by
    rintro rfl
    obtain ⟨v, hv⟩ := (hasMRC_iff _ ρ).1 h
    exact lt_irrefl _ (hall v hv)
  obtain ⟨v, hinj, hv⟩ := exists_utility_of_acyclic (acyclic_insert hac hne hxy)
  have h1 := hall v (isMRCUtility_of_agrees hinj fun a b hab => hv a b (Or.inl hab))
  exact lt_asymm h1 (hv y x (Or.inr ⟨rfl, rfl⟩))

/-- The choice probabilities of the counterexample on p. 154: `.9` and `.1` from `{0, 1}`, `.2` and
`.8` from `{0, 2}`, `.5` and `.5` from `{1, 2}`, and `.5`, `.3`, `.2` from `{0, 1, 2}`. -/
def chainProbabilities (A : Finset (Fin 3)) (x : Fin 3) : ℚ :=
  if x ∉ A then 0
  else if A = {0, 1} then ![9 / 10, 1 / 10, 0] x
  else if A = {0, 2} then ![1 / 5, 0, 4 / 5] x
  else if A = {1, 2} then ![0, 1 / 2, 1 / 2] x
  else if A = {0, 1, 2} then ![1 / 2, 3 / 10, 1 / 5] x
  else 1

/-- The stochastic choice function of the counterexample on p. 154. -/
noncomputable def chainChoice : SCF (Fin 3) where
  P A x := (chainProbabilities A x : ℝ)
  nonneg A x := by
    have h : ∀ A x, 0 ≤ chainProbabilities A x := by decide +kernel
    exact_mod_cast h A x
  eq_zero A x hx := by
    have h : ∀ A x, x ∉ A → chainProbabilities A x = 0 := by decide +kernel
    exact_mod_cast h A x hx
  sum_eq_one A hA := by
    have h : ∀ A : Finset (Fin 3), A.Nonempty → ∑ x ∈ A, chainProbabilities A x = 1 := by
      decide +kernel
    exact_mod_cast h A hA

/-- **The statement on p. 154 is false as printed**: `x ≻* y` is not implied if the utility of `x`
is above that of `y` in all monotone representations. In the example `0 ≻* 1` and `1 ≻* 2`, so every
monotone representation ranks `0` above `2`, but `0 ≻* 2` does not hold. -/
theorem claim_11_2_mrc_identified_printed_false : HasMRC (allMenus (Fin 3)) chainChoice ∧
    (∀ v, IsMRCUtility (allMenus (Fin 3)) chainChoice v → v 2 < v 0) ∧
      ¬ RevealedPreferred chainChoice 0 2 := by
  have hiff : ∀ x y, RevealedPreferred chainChoice x y ↔ ∃ A : Finset (Fin 3), x ∈ A ∧ y ∈ A ∧
      x ≠ y ∧ chainProbabilities (A.erase y) x < chainProbabilities A x := by
    intro x y
    refine exists_congr fun A => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    exact Rat.cast_lt
  have h01 : RevealedPreferred chainChoice 0 1 := (hiff 0 1).2 ⟨{0, 1, 2}, by decide +kernel⟩
  have h12 : RevealedPreferred chainChoice 1 2 := (hiff 1 2).2 ⟨{0, 1, 2}, by decide +kernel⟩
  have hinj : Function.Injective fun x : Fin 3 => -((x : ℕ) : ℝ) := fun x y hxy =>
    Fin.ext (Nat.cast_injective (neg_injective hxy))
  have hrep : IsMRCUtility (allMenus (Fin 3)) chainChoice fun x => -((x : ℕ) : ℝ) := by
    refine isMRCUtility_of_agrees hinj fun x y hxy => ?_
    have h : ∀ x y : Fin 3, (∃ A : Finset (Fin 3), x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
        chainProbabilities (A.erase y) x < chainProbabilities A x) → (x : ℕ) < y := by
      decide +kernel
    exact neg_lt_neg (Nat.cast_lt.2 (h x y ((hiff x y).1 hxy)))
  refine ⟨(hasMRC_iff _ _).2 ⟨_, hrep⟩, fun v hv => mrc_transGen hv
    ((Relation.TransGen.single h01).tail h12), fun h => ?_⟩
  have h1 : ¬ ∃ A : Finset (Fin 3), (0 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A ∧ (0 : Fin 3) ≠ 2 ∧
      chainProbabilities (A.erase 2) 0 < chainProbabilities A 0 := by
    decide +kernel
  exact h1 ((hiff 0 2).1 h)

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random consideration with attribute variation

Strzalecki, *Stochastic Choice Theory*, Section 11.3 (pp. 154-155): the menu is a fixed finite set
`X` and the attributes `ξ` vary. Definition 11.12, the claim that the general model has no content,
the averaged choice probabilities in the experiment of Abaluck and Adams-Prassl (2021), and the
asymmetry of the cross-partial derivatives caused by limited attention, in a two-alternative logit
model with a sleeping agent.

* The formula of Definition 11.12 omits the condition that `x` is considered, which
  Definition 11.2 has. Without it the probabilities need not sum to one
  (`definition_11_12_printed_false`). `RCAttributesRep` includes the condition.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u w

variable {X : Type u} [Fintype X] {E : Type w}

/-- **Choice probabilities with attribute variation** (Strzalecki, p. 154): for every attribute
profile `ξ` a probability distribution `ρ(·, ξ)` on the fixed menu `X`. -/
structure AttributeChoice (X : Type u) [Fintype X] (E : Type w) where
  P : E → X → ℝ
  nonneg : ∀ ξ x, 0 ≤ P ξ x
  sum_eq_one : ∀ ξ, ∑ x, P ξ x = 1

variable {Ω : Type*} [MeasurableSpace Ω] (o : X) (P : Measure Ω) (Γ : Ω → E → Finset X) in
/-- **Definition 11.12** (Strzalecki, p. 154): random consideration with attributes. The
consideration set `Γ(ξ)` contains the status quo, and `ρ(x, ξ)` is the probability that `x` is
considered and has the highest utility `U(x, ξ)` in the consideration set. -/
structure RCAttributesRep (U : Ω → X → E → ℝ) (ρ : AttributeChoice X E) : Prop where
  isProb : IsProbabilityMeasure P
  measurable_set : ∀ ξ C, MeasurableSet {ω | Γ ω ξ = C}
  mem : ∀ ω ξ, o ∈ Γ ω ξ
  measurable : ∀ x ξ, Measurable fun ω => U ω x ξ
  prob_eq : ∀ ξ x, ρ.P ξ x = P.real {ω | x ∈ Γ ω ξ ∧ ∀ y ∈ Γ ω ξ, U ω y ξ ≤ U ω x ξ}

/-- **The general model with attributes "has no bite"** (Strzalecki, p. 154): all choice
probabilities have a representation, and the utility can be any deterministic function that ranks
the status quo last. The set of attribute profiles is arbitrary. -/
theorem claim_11_3_no_bite (o : X) (ρ : AttributeChoice X E) (v : X → ℝ)
    (hv : ∀ x, x ≠ o → v o < v x) :
    ∃ (Ω : Type (max u w)) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → E → Finset X),
      RCAttributesRep o P Γ (fun _ x _ => v x) ρ := by
  classical
  let _ : MeasurableSpace X := ⊤
  let ν : E → Measure X := fun ξ => finiteLaw (ρ.P ξ)
  have hν : ∀ ξ, IsProbabilityMeasure (ν ξ) := fun ξ =>
    isProbabilityMeasure_finiteLaw (ρ.nonneg ξ) (ρ.sum_eq_one ξ)
  refine ⟨E → X, inferInstance, Measure.infinitePi ν, fun ω ξ => {o, ω ξ}, inferInstance,
    fun ξ C => ?_, fun ω ξ => Finset.mem_insert_self o _, fun _ _ => measurable_const,
    fun ξ x => ?_⟩
  · have hT : MeasurableSet {z : X | ({o, z} : Finset X) = C} := trivial
    exact (measurable_pi_apply (X := fun _ : E => X) ξ) hT
  · have h1 : {ω : E → X | x ∈ ({o, ω ξ} : Finset X) ∧ ∀ y ∈ ({o, ω ξ} : Finset X), v y ≤ v x} =
        {ω | ω ξ = x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
        forall_eq]
      constructor
      · rintro ⟨h2 | h2, h3, h4⟩
        · by_contra hne
          rw [h2] at h4
          exact absurd (hv (ω ξ) fun h5 => hne (h5.trans h2.symm)) (not_lt.2 h4)
        · exact h2.symm
      · rintro rfl
        refine ⟨Or.inr rfl, ?_, le_rfl⟩
        by_cases h2 : ω ξ = o
        · rw [h2]
        · exact (hv _ h2).le
    have hT : MeasurableSet {z : X | z = x} := trivial
    have h2 : (Measure.infinitePi ν).real {ω : E → X | ω ξ = x} = (ν ξ).real {z | z = x} := by
      rw [← Measure.infinitePi_map_eval ν ξ,
        map_measureReal_apply (measurable_pi_apply (X := fun _ : E => X) ξ) hT]
      rfl
    rw [h1, h2, finiteLaw_real_setOf (ρ.nonneg ξ), Finset.sum_filter,
      Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ x)]

/-- **The formula in Definition 11.12 as printed** does not ask that `x` is considered. If only the
status quo is considered and all utilities are the same, then the printed probabilities are equal to
one for every alternative, so they are not choice probabilities if there are two alternatives. With
the condition `x ∈ Γ(ξ)` of Definition 11.2 the same model represents choice probabilities. -/
theorem definition_11_12_printed_false [Nontrivial X] [Nonempty E] (o : X) :
    (¬ ∃ ρ : AttributeChoice X E, ∀ ξ x, ρ.P ξ x = (Measure.dirac ()).real
      {ω : Unit | ∀ y ∈ (fun _ _ => {o} : Unit → E → Finset X) ω ξ,
        (fun _ _ _ => 0 : Unit → X → E → ℝ) ω y ξ ≤
          (fun _ _ _ => 0 : Unit → X → E → ℝ) ω x ξ}) ∧
      ∃ ρ : AttributeChoice X E,
        RCAttributesRep o (Measure.dirac ()) (fun _ _ => {o}) (fun _ _ _ => 0) ρ := by
  classical
  constructor
  · rintro ⟨ρ, h⟩
    obtain ⟨ξ⟩ := ‹Nonempty E›
    have h1 : ∀ x, ρ.P ξ x = 1 := by
      intro x
      rw [h ξ x]
      simp
    have h2 := ρ.sum_eq_one ξ
    simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h2
    have h3 : 1 < Fintype.card X := Fintype.one_lt_card
    rw [Nat.cast_eq_one] at h2
    omega
  · refine ⟨⟨fun _ x => if x = o then 1 else 0, fun _ x => ?_, fun _ => ?_⟩, inferInstance,
      fun _ _ => MeasurableSet.of_discrete, fun _ _ => Finset.mem_singleton_self o,
      fun _ _ => measurable_const, fun ξ x => ?_⟩
    · split_ifs
      · exact zero_le_one
      · exact le_rfl
    · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ o)]
    · by_cases hx : x = o <;> simp [hx]

omit [Fintype X] in
/-- **The recorded choices in the experiment of Abaluck and Adams-Prassl** (Strzalecki, p. 155): if
the consideration set is drawn with probabilities `m_A(C)` independently of the random utility that
represents `ρ`, then the recorded choice probabilities are
`ρ*(x, A) = ∑_{C ⊆ A} ρ(x, C) m_A(C)`. -/
theorem claim_11_3_average {Ω : Type*} [MeasurableSpace Ω] {𝒜 : Set (Finset X)} {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} {U : Ω → X → ℝ} {ρ ρstar : SCF X} (hρ : RURep P U ρ)
    (h : RCRep 𝒜 P Γ U ρstar) (hi : IndependentTastes 𝒜 P Γ U) {A : Finset X} (hA : A ∈ 𝒜)
    {x : X} (hx : x ∈ A) :
    ρstar.P A x = ∑ C ∈ A.powerset, ρ.P C x * considerationLaw P Γ A C := by
  classical
  rw [h.prob_eq A hA x hx]
  refine (h.consideration.real_choiceEvent h.measurable hi hA x).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hxC : x ∈ C
  · rw [ite_eq_left hxC, hρ.prob_eq C x hxC, mul_comm]
  · rw [ite_eq_right hxC, ρ.eq_zero C x hxC, zero_mul]

omit [Fintype X] in
/-- **Averaging choice probabilities over consideration sets gives choice probabilities**
(Strzalecki, p. 155), for arbitrary weights `m_A(C)` on the nonempty subsets of `A`. -/
theorem claim_11_3_average_scf (ρ : SCF X) (m : Finset X → Finset X → ℝ)
    (h0 : ∀ A C, 0 ≤ m A C) (h1 : ∀ A : Finset X, A.Nonempty → ∑ C ∈ A.powerset, m A C = 1)
    (h2 : ∀ A, m A ∅ = 0) :
    ∃ ρstar : SCF X, ∀ A : Finset X, ∀ x ∈ A,
      ρstar.P A x = ∑ C ∈ A.powerset, ρ.P C x * m A C := by
  refine ⟨SCF.mk' (fun A x => ∑ C ∈ A.powerset, ρ.P C x * m A C)
    (fun A x _ => Finset.sum_nonneg fun C _ => mul_nonneg (ρ.nonneg C x) (h0 A C)) fun A hA => ?_,
    fun A x hx => SCF.mk'_apply hx⟩
  rw [Finset.sum_comm, ← h1 A hA]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [← Finset.sum_mul]
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rw [h2, mul_zero]
  · have h3 : ∑ x ∈ A, ρ.P C x = 1 := by
      rw [← ρ.sum_eq_one C hne]
      exact (Finset.sum_subset (Finset.mem_powerset.1 hC) fun x _ hx => ρ.eq_zero C x hx).symm
    rw [h3, one_mul]

/-- The probability of choosing the alternative `x` over the status quo `o` in a logit model with a
sleeping agent who wakes up with a probability `α` that depends on the status quo only (Strzalecki,
p. 155); `s` is the utility of the status quo and `t` that of the alternative. -/
noncomputable def sleepingLogit (α : ℝ → ℝ) (s t : ℝ) : ℝ := α s * Real.sigmoid (t - s)

/-- **Limited attention leads to asymmetric partial derivatives, and attention can be found from the
asymmetry** (Strzalecki, p. 155; Abaluck and Adams-Prassl, 2021), in the logit model with a sleeping
agent: the derivative of the probability of `x` in the utility of `o`, minus the derivative of the
probability of `o` in the utility of `x`, is `α'(s) σ(t - s)`. So the partial derivatives are
symmetric iff the probability of waking up does not react to the status quo. -/
theorem claim_11_3_asymmetric_partials {α : ℝ → ℝ} {α' s : ℝ} (hα : HasDerivAt α α' s) (t : ℝ) :
    ∃ d₁ d₂ : ℝ, HasDerivAt (fun r => sleepingLogit α r t) d₁ s ∧
      HasDerivAt (fun r => 1 - sleepingLogit α s r) d₂ t ∧
        d₁ - d₂ = α' * Real.sigmoid (t - s) ∧ (d₁ = d₂ ↔ α' = 0) := by
  have h1 : HasDerivAt (fun r => Real.sigmoid (t - r))
      (Real.sigmoid (t - s) * (1 - Real.sigmoid (t - s)) * -1) s :=
    (Real.hasDerivAt_sigmoid (t - s)).comp s ((hasDerivAt_id s).const_sub t)
  have h2 : HasDerivAt (fun r => Real.sigmoid (r - s))
      (Real.sigmoid (t - s) * (1 - Real.sigmoid (t - s)) * 1) t :=
    HasDerivAt.comp (h₂ := Real.sigmoid) t (Real.hasDerivAt_sigmoid (t - s))
      ((hasDerivAt_id t).sub_const s)
  have h4 := Real.sigmoid_pos (t - s)
  have h5 : (α' * Real.sigmoid (t - s) +
      α s * (Real.sigmoid (t - s) * (1 - Real.sigmoid (t - s)) * -1)) -
        -(α s * (Real.sigmoid (t - s) * (1 - Real.sigmoid (t - s)) * 1)) =
          α' * Real.sigmoid (t - s) := by ring
  refine ⟨_, _, hα.mul h1, (h2.const_mul (α s)).const_sub 1, h5, ?_⟩
  rw [← sub_eq_zero, h5]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_right h4.ne', fun h => by rw [h, zero_mul]⟩

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Elimination by aspects

Strzalecki, *Stochastic Choice Theory*, Section 11.4 (p. 156): Tversky's model of elimination by
aspects. Every alternative has a set of aspects. The agent draws an aspect that some but not all
remaining alternatives have, with probability proportional to its weight, and eliminates the
alternatives without it; if all remaining alternatives have the same aspects, the agent chooses one
of them at random. The book states without proof that the model is a special case of random utility;
this is `claim_11_4_eba_random_utility`, for a finite set `X`.

* The process is described by its recursion on the menu, `IsEBA`. The recursion has exactly one
  solution (`claim_11_4_eba_exists_unique`).
* Aspects that all or none of the remaining alternatives have are not drawn. An aspect that all of
  them have would eliminate nothing, and the agent would draw again, which gives the same
  probabilities; an aspect that none of them has would eliminate everything.
* The proof is by induction on the set of aspects: draw one aspect from all of them, rank the
  alternatives with this aspect above the others, and break ties by the model for the remaining
  aspects.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u} {S : Type*}

open Classical in
/-- The aspects in `T` that some but not all alternatives of `A` have. Here `H a` is the set of the
alternatives with aspect `a`. -/
noncomputable def usefulAspects (H : S → Set X) (T : Finset S) (A : Finset X) : Finset S :=
  T.filter fun a => (∃ x ∈ A, x ∈ H a) ∧ ∃ x ∈ A, x ∉ H a

theorem mem_usefulAspects {H : S → Set X} {T : Finset S} {A : Finset X} {a : S} :
    a ∈ usefulAspects H T A ↔ a ∈ T ∧ (∃ x ∈ A, x ∈ H a) ∧ ∃ x ∈ A, x ∉ H a := by
  classical
  exact Finset.mem_filter

open Classical in
/-- The alternatives of `A` with aspect `a`. -/
noncomputable def withAspect (H : S → Set X) (A : Finset X) (a : S) : Finset X :=
  A.filter (· ∈ H a)

theorem mem_withAspect {H : S → Set X} {A : Finset X} {a : S} {x : X} :
    x ∈ withAspect H A a ↔ x ∈ A ∧ x ∈ H a := by
  classical
  exact Finset.mem_filter

/-- The recursion of elimination by aspects at the menu `A`, for the set `T` of aspects with weights
`w`. -/
def IsEBAAt (H : S → Set X) (w : S → ℝ) (T : Finset S) (ρ : SCF X) (A : Finset X) : Prop :=
  (usefulAspects H T A = ∅ → ∀ x ∈ A, ρ.P A x = (A.card : ℝ)⁻¹) ∧
    (usefulAspects H T A ≠ ∅ → ∀ x ∈ A, ρ.P A x = ∑ a ∈ usefulAspects H T A,
      w a / (∑ b ∈ usefulAspects H T A, w b) * ρ.P (withAspect H A a) x)

/-- **Elimination by aspects** (Strzalecki, p. 156; Tversky, 1972): the choice probabilities satisfy
the recursion on every menu. -/
def IsEBA (H : S → Set X) (w : S → ℝ) (T : Finset S) (ρ : SCF X) : Prop :=
  ∀ A : Finset X, A.Nonempty → IsEBAAt H w T ρ A

/-- A useful aspect leaves a nonempty proper subset of the menu. -/
theorem withAspect_ssubset {H : S → Set X} {T : Finset S} {A : Finset X} {a : S}
    (ha : a ∈ usefulAspects H T A) : withAspect H A a ⊂ A ∧ (withAspect H A a).Nonempty := by
  obtain ⟨-, ⟨x, hx, hxa⟩, ⟨y, hy, hya⟩⟩ := mem_usefulAspects.1 ha
  refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => (mem_withAspect.1 hz).1, fun he => ?_⟩,
    x, mem_withAspect.2 ⟨hx, hxa⟩⟩
  rw [← he] at hy
  exact hya (mem_withAspect.1 hy).2

/-- **The recursion determines the choice probabilities**, also for two different sets of aspects,
as long as the useful aspects are the same on all smaller menus. -/
theorem eba_unique {H : S → Set X} {w : S → ℝ} {T T' : Finset S} {ρ τ : SCF X} :
    ∀ A : Finset X, (∀ B ⊆ A, B.Nonempty → IsEBAAt H w T ρ B) →
      (∀ B ⊆ A, B.Nonempty → IsEBAAt H w T' τ B) →
        (∀ B ⊆ A, usefulAspects H T B = usefulAspects H T' B) → ∀ x, ρ.P A x = τ.P A x := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro h1 h2 h3 x
    by_cases hx : x ∈ A
    · have hA : A.Nonempty := ⟨x, hx⟩
      have e := h3 A subset_rfl
      by_cases hD : usefulAspects H T A = ∅
      · rw [(h1 A subset_rfl hA).1 hD x hx, (h2 A subset_rfl hA).1 (e ▸ hD) x hx]
      · rw [(h1 A subset_rfl hA).2 hD x hx, (h2 A subset_rfl hA).2 (e ▸ hD) x hx, ← e]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hs := (withAspect_ssubset ha).1
        rw [ih _ hs (fun B hB => h1 B (hB.trans hs.subset)) (fun B hB => h2 B (hB.trans hs.subset))
          (fun B hB => h3 B (hB.trans hs.subset)) x]
    · rw [ρ.eq_zero A x hx, τ.eq_zero A x hx]

/-! ### Operations on random utility models -/

/-- A mixture of random utility models is a random utility model. -/
theorem hasUtilityRep_mixture {T : Finset S} {c : S → ℝ} (h0 : ∀ a ∈ T, 0 ≤ c a)
    (h1 : ∑ a ∈ T, c a = 1) {τ : S → SCF X} (hτ : ∀ a ∈ T, HasUtilityRep (τ a)) {ρ : SCF X}
    (hρ : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∑ a ∈ T, c a * (τ a).P A x) : HasUtilityRep ρ := by
  choose! μ hμ hrep using hτ
  let ν : Measure (X → ℝ) := ∑ a ∈ T, ENNReal.ofReal (c a) • μ a
  have hν : ∀ s, ν s = ∑ a ∈ T, ENNReal.ofReal (c a) * μ a s := by
    intro s
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine ⟨ν, ⟨?_⟩, fun A x hx => ?_⟩
  · rw [hν]
    have h2 : ∀ a ∈ T, ENNReal.ofReal (c a) * μ a Set.univ = ENNReal.ofReal (c a) := by
      intro a ha
      have := hμ a ha
      rw [measure_univ, mul_one]
    rw [Finset.sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg h0, h1, ENNReal.ofReal_one]
  · have h2 : ∀ a ∈ T, ENNReal.ofReal (c a) * μ a (utilityEvent A x) =
        ENNReal.ofReal (c a * (τ a).P A x) := by
      intro a ha
      have := hμ a ha
      rw [hrep a ha A x hx, ENNReal.ofReal_mul (h0 a ha), ofReal_measureReal]
    have h3 : ∀ a ∈ T, 0 ≤ c a * (τ a).P A x := fun a ha =>
      mul_nonneg (h0 a ha) ((τ a).nonneg A x)
    rw [hρ A x hx, measureReal_def, hν, Finset.sum_congr rfl h2,
      ← ENNReal.ofReal_sum_of_nonneg h3, ENNReal.toReal_ofReal (Finset.sum_nonneg h3)]

open Classical in
/-- The alternatives of `A` with the aspect `G` if there are any, and all of `A` otherwise. -/
noncomputable def firstAspect (G : Set X) (A : Finset X) : Finset X :=
  if (A.filter (· ∈ G)).Nonempty then A.filter (· ∈ G) else A

theorem firstAspect_spec (G : Set X) {A : Finset X} (hA : A.Nonempty) :
    (firstAspect G A).Nonempty ∧ firstAspect G A ⊆ A := by
  classical
  rw [firstAspect]
  split_ifs with h
  · exact ⟨h, Finset.filter_subset _ _⟩
  · exact ⟨hA, subset_rfl⟩

/-- **Ranking the alternatives with a given aspect first**: if `τ` is a random utility model, then
so is the rule that first eliminates the alternatives without the aspect `G` (if some have it) and
then applies `τ`. -/
theorem exists_firstAspect {τ : SCF X} (hτ : HasUtilityRep τ) (G : Set X) :
    ∃ ρ : SCF X, HasUtilityRep ρ ∧ ∀ A x, ρ.P A x = τ.P (firstAspect G A) x := by
  classical
  let ρ : SCF X :=
    { P := fun A x => τ.P (firstAspect G A) x
      nonneg := fun A x => τ.nonneg _ x
      eq_zero := fun A x hx => by
        refine τ.eq_zero _ x fun h => hx ?_
        rw [firstAspect] at h
        split_ifs at h
        · exact (Finset.mem_filter.1 h).1
        · exact h
      sum_eq_one := fun A hA => by
        obtain ⟨h1, h2⟩ := firstAspect_spec G hA
        rw [← τ.sum_eq_one _ h1]
        exact (Finset.sum_subset h2 fun x _ hx => τ.eq_zero _ x hx).symm }
  refine ⟨ρ, ?_, fun _ _ => rfl⟩
  obtain ⟨μ, hμ, hrep⟩ := hτ
  let f : (X → ℝ) → X → ℝ := fun u x => Real.arctan (u x) + if x ∈ G then 4 else 0
  have hf : Measurable f := measurable_pi_iff.2 fun x =>
    (Real.continuous_arctan.measurable.comp (measurable_pi_apply x)).add_const _
  have hb : ∀ s t : ℝ, Real.arctan s < Real.arctan t + 4 := fun s t => by
    linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two s, Real.pi_le_four]
  refine ⟨μ.map f, inferInstance, fun A x hx => ?_⟩
  rw [map_measureReal_apply hf (measurableSet_utilityEvent A x)]
  change τ.P (firstAspect G A) x = _
  by_cases hG : (A.filter (· ∈ G)).Nonempty
  · have hfa : firstAspect G A = A.filter (· ∈ G) := by rw [firstAspect, ite_eq_left hG]
    rw [hfa]
    by_cases hxG : x ∈ G
    · rw [hrep _ x (Finset.mem_filter.2 ⟨hx, hxG⟩)]
      congr 1
      ext u
      simp only [utilityEvent, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_filter, f]
      constructor
      · intro h y hy
        by_cases hyG : y ∈ G
        · simp only [hxG, hyG, ↓reduceIte]
          exact add_le_add (Real.arctan_strictMono.monotone (h y ⟨hy, hyG⟩)) le_rfl
        · simp only [hxG, hyG, ↓reduceIte, add_zero]
          exact (hb _ _).le
      · rintro h y ⟨hy, hyG⟩
        have h1 := h y hy
        simp only [hxG, hyG, ↓reduceIte] at h1
        exact Real.arctan_strictMono.le_iff_le.1 (by linarith)
    · rw [τ.eq_zero _ x fun h => hxG (Finset.mem_filter.1 h).2]
      obtain ⟨y, hy⟩ := hG
      obtain ⟨hyA, hyG⟩ := Finset.mem_filter.1 hy
      have h1 : f ⁻¹' utilityEvent A x = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h
        have h2 := h y hyA
        simp only [f, hxG, hyG, ↓reduceIte, add_zero] at h2
        exact absurd (hb (u x) (u y)) (not_lt.2 h2)
      rw [h1, measureReal_empty]
  · have hfa : firstAspect G A = A := by rw [firstAspect, ite_eq_right hG]
    rw [hfa, hrep A x hx]
    have hno : ∀ y ∈ A, y ∉ G := fun y hy hyG => hG ⟨y, Finset.mem_filter.2 ⟨hy, hyG⟩⟩
    congr 1
    ext u
    simp only [utilityEvent, Set.mem_ofPred_eq, Set.mem_preimage, f]
    refine forall₂_congr fun y hy => ?_
    simp only [hno y hy, hno x hx, ↓reduceIte, add_zero]
    exact Real.arctan_strictMono.le_iff_le.symm

/-- Choosing uniformly at random from every menu is a random utility model, for a finite set
`X`. -/
theorem exists_uniform_scf [Finite X] : ∃ ρ : SCF X, HasUtilityRep ρ ∧
    ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = (A.card : ℝ)⁻¹ := by
  obtain ⟨ρ, h⟩ := claim_1_6_uniform_well_defined (Measure.dirac PUnit.unit)
    (U := fun (_ : PUnit.{u + 1}) (_ : X) => (0 : ℝ)) measurable_const
  obtain ⟨Ψ, m, Q, W, hW⟩ := h.exists_tieBreaker
  refine ⟨ρ, (hasUtilityRep_iff_hasRU ρ).2 hW.hasRU, fun A x hx => ?_⟩
  have h1 : maximizers (fun _ : X => (0 : ℝ)) A = A := by
    ext y
    simp [mem_maximizers]
  rw [h.prob_eq A x hx]
  simp [uniformChoice, h1, hx]

/-! ### Elimination by aspects is random utility -/

/-- The recursion of elimination by aspects has a solution, which is a random utility model. -/
theorem exists_eba [Finite X] (H : S → Set X) (w : S → ℝ) :
    ∀ T : Finset S, (∀ a ∈ T, 0 < w a) → ∃ ρ : SCF X, HasUtilityRep ρ ∧ IsEBA H w T ρ := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hw
  rcases T.eq_empty_or_nonempty with rfl | hT
  · obtain ⟨ρ, h1, h2⟩ := exists_uniform_scf (X := X)
    refine ⟨ρ, h1, fun A _ => ⟨fun _ => h2 A, fun hD => absurd ?_ hD⟩⟩
    ext a
    simp [mem_usefulAspects]
  · have hne : Nonempty (SCF X) := ⟨(exists_uniform_scf (X := X)).choose⟩
    have hih : ∀ a ∈ T, ∃ ρ : SCF X, HasUtilityRep ρ ∧ IsEBA H w (T.erase a) ρ := fun a ha =>
      ih _ (Finset.erase_ssubset ha) fun b hb => hw b (Finset.mem_of_mem_erase hb)
    choose! τ hτru hτ using hih
    have hσ : ∀ a ∈ T, ∃ ρ : SCF X, HasUtilityRep ρ ∧
        ∀ A x, ρ.P A x = (τ a).P (firstAspect (H a) A) x := fun a ha =>
      exists_firstAspect (hτru a ha) (H a)
    choose! σ hσru hσ using hσ
    let W := ∑ a ∈ T, w a
    have hW : 0 < W := Finset.sum_pos hw hT
    have hc0 : ∀ a ∈ T, 0 ≤ w a / W := fun a ha => (div_pos (hw a ha) hW).le
    have hc1 : ∑ a ∈ T, w a / W = 1 := by
      rw [← Finset.sum_div]
      exact div_self hW.ne'
    let ρ : SCF X := SCF.mk' (fun A x => ∑ a ∈ T, w a / W * (σ a).P A x)
      (fun A x _ => Finset.sum_nonneg fun a ha => mul_nonneg (hc0 a ha) ((σ a).nonneg A x))
      fun A hA => by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (σ _).sum_eq_one A hA, mul_one]
        exact hc1
    have hρ : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∑ a ∈ T, w a / W * (σ a).P A x :=
      fun A x hx => SCF.mk'_apply hx
    refine ⟨ρ, hasUtilityRep_mixture hc0 hc1 hσru hρ, fun A => ?_⟩
    induction A using Finset.strongInduction with
    | H A ihA =>
    intro hA
    have hskip : ∀ a ∈ T, a ∉ usefulAspects H T A → firstAspect (H a) A = A := by
      intro a ha hna
      rw [firstAspect]
      split_ifs with hne
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨hxA, hxa⟩ := Finset.mem_filter.1 hx
        refine Finset.filter_true_of_mem fun y hy => ?_
        by_contra hya
        exact hna (mem_usefulAspects.2 ⟨ha, ⟨x, hxA, hxa⟩, y, hy, hya⟩)
      · rfl
    have huse : ∀ a ∈ usefulAspects H T A, firstAspect (H a) A = withAspect H A a := by
      intro a ha
      have h1 := (withAspect_ssubset ha).2
      rw [firstAspect, withAspect]
      exact ite_eq_left h1
    -- removing an aspect that is not useful on `B` does not change the useful aspects below `B`
    have herase : ∀ (B : Finset X) (a : S), a ∉ usefulAspects H T B → a ∈ T → ∀ C ⊆ B,
        usefulAspects H (T.erase a) C = usefulAspects H T C := by
      intro B a hna haT C hCB
      ext b
      simp only [mem_usefulAspects, Finset.mem_erase]
      refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => hna ?_, h.1⟩, h.2⟩⟩
      obtain ⟨-, ⟨x, hx, hxa⟩, ⟨y, hy, hya⟩⟩ := h
      rw [he] at hxa hya
      exact mem_usefulAspects.2 ⟨haT, ⟨x, hCB hx, hxa⟩, y, hCB hy, hya⟩
    have hsmall : ∀ (a : S), a ∈ T → ∀ b ∈ usefulAspects H T A,
        a ∉ usefulAspects H T (withAspect H A b) → ∀ x,
          (τ a).P (withAspect H A b) x = ρ.P (withAspect H A b) x := by
      intro a ha b hb hna x
      have hs := (withAspect_ssubset hb).1
      exact eba_unique _ (fun B _ hBne => hτ a ha B hBne)
        (fun B hB hBne => ihA B (Finset.ssubset_of_subset_of_ssubset hB hs) hBne)
        (herase _ a hna ha) x
    refine ⟨fun hD x hx => ?_, fun hD x hx => ?_⟩
    · have h1 : ∀ a ∈ T, w a / W * (σ a).P A x = w a / W * (A.card : ℝ)⁻¹ := by
        intro a ha
        have hna : a ∉ usefulAspects H T A := hD ▸ Finset.notMem_empty a
        rw [hσ a ha, hskip a ha hna,
          (hτ a ha A hA).1 ((herase A a hna ha A subset_rfl).trans hD) x hx]
      rw [hρ A x hx, Finset.sum_congr rfl h1, ← Finset.sum_mul, hc1, one_mul]
    · let D := usefulAspects H T A
      let R := ∑ b ∈ D, w b / (∑ b ∈ D, w b) * ρ.P (withAspect H A b) x
      have hDT : D ⊆ T := fun a ha => (mem_usefulAspects.1 ha).1
      have hD' : D.Nonempty := Finset.nonempty_iff_ne_empty.2 hD
      have hWD : 0 < ∑ b ∈ D, w b := Finset.sum_pos (fun b hb => hw b (hDT hb)) hD'
      have h1 : ∀ a ∈ D, (σ a).P A x = ρ.P (withAspect H A a) x := by
        intro a ha
        have hna : a ∉ usefulAspects H T (withAspect H A a) := by
          intro h
          obtain ⟨-, -, y, hy, hya⟩ := mem_usefulAspects.1 h
          exact hya (mem_withAspect.1 hy).2
        rw [hσ a (hDT ha), huse a ha, hsmall a (hDT ha) a ha hna]
      have h2 : ∀ a ∈ T \ D, (σ a).P A x = R := by
        intro a ha
        obtain ⟨haT, hna⟩ := Finset.mem_sdiff.1 ha
        have h3 := herase A a hna haT A subset_rfl
        rw [hσ a haT, hskip a haT hna, (hτ a haT A hA).2 (h3 ▸ hD) x hx, h3]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hsmall a haT b hb fun h => ?_]
        obtain ⟨h4, ⟨y, hy, hya⟩, z, hz, hza⟩ := mem_usefulAspects.1 h
        exact hna (mem_usefulAspects.2 ⟨h4, ⟨y, (mem_withAspect.1 hy).1, hya⟩, z,
          (mem_withAspect.1 hz).1, hza⟩)
      have h5 : ∑ a ∈ D, w a / W * ρ.P (withAspect H A a) x = (∑ b ∈ D, w b) / W * R := by
        simp only [R, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
      have h6 : ∑ a ∈ T \ D, w a / W = 1 - (∑ b ∈ D, w b) / W := by
        rw [← hc1, ← Finset.sum_sdiff hDT, Finset.sum_div]
        ring
      change ρ.P A x = R
      have h7 : ∑ a ∈ T \ D, w a / W * (σ a).P A x = ∑ a ∈ T \ D, w a / W * R :=
        Finset.sum_congr rfl fun a ha => by rw [h2 a ha]
      have h8 : ∑ a ∈ D, w a / W * (σ a).P A x =
          ∑ a ∈ D, w a / W * ρ.P (withAspect H A a) x :=
        Finset.sum_congr rfl fun a ha => by rw [h1 a ha]
      rw [hρ A x hx, ← Finset.sum_sdiff hDT, h7, h8, ← Finset.sum_mul, h6, h5]
      ring

/-- **The process of elimination by aspects is well defined** (Strzalecki, p. 156): for positive
weights there is exactly one stochastic choice function that satisfies its recursion. The set `X` is
finite. -/
theorem claim_11_4_eba_exists_unique [Finite X] (H : S → Set X) (w : S → ℝ) (T : Finset S)
    (hw : ∀ a ∈ T, 0 < w a) : ∃! ρ : SCF X, IsEBA H w T ρ := by
  obtain ⟨ρ, -, h⟩ := exists_eba H w T hw
  exact ⟨ρ, h, fun τ hτ => SCF.ext_of_mem fun A x _ => eba_unique A (fun B _ => hτ B)
    (fun B _ => h B) (fun _ _ => rfl) x⟩

/-- **Elimination by aspects is a special case of random utility** (Strzalecki, p. 156; Tversky,
1972), for a finite set `X`. -/
theorem claim_11_4_eba_random_utility [Finite X] {H : S → Set X} {w : S → ℝ} {T : Finset S}
    (hw : ∀ a ∈ T, 0 < w a) {ρ : SCF X} (h : IsEBA H w T ρ) : HasRU ρ := by
  obtain ⟨τ, hτ, h'⟩ := exists_eba H w T hw
  have h1 : ρ = τ := SCF.ext_of_mem fun A x _ => eba_unique A (fun B _ => h B) (fun B _ => h' B)
    (fun _ _ => rfl) x
  rw [h1]
  exact (hasUtilityRep_iff_hasRU τ).1 hτ

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Shocks that are independent and identically distributed across alternatives

Tools for Strzalecki, *Stochastic Choice Theory*, Chapter 12: the consequences of the assumption
that the shocks of the alternatives of a menu are independent with the same distribution `ν`.

* `diffProb ν t`: the probability that an alternative whose deterministic utility is higher by `t`
  is at least as good as another one.
* `gain ν a = E (a + ε₁ - ε₂)⁺`: the expected gain from adding an alternative whose deterministic
  utility is higher by `a` to a menu with one alternative.
* For shocks with an extreme value type I (Gumbel) distribution: the expected maximum is the
  logarithm of the sum of the exponentials, plus the mean of a shock (the "log-sum" expression that
  is used on p. 162).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility

universe u

/-! ### The difference of two shocks -/

/-- A probability measure on the real line has **full support** if every nonempty open interval has
positive probability. -/
def FullSupport (ν : Measure ℝ) : Prop := ∀ a b : ℝ, a < b → 0 < ν.real (Set.Ioo a b)

/-- A probability measure on the real line has **unbounded support** if shocks above every bound, or
shocks below every bound, have positive probability (Strzalecki, p. 162). -/
def UnboundedSupport (ν : Measure ℝ) : Prop :=
  (∀ K : ℝ, 0 < ν.real (Set.Ioi K)) ∨ ∀ K : ℝ, 0 < ν.real (Set.Iio K)

/-- The probability that `t + ε₁ ≥ ε₂` for two independent shocks with the distribution `ν`. -/
noncomputable def diffProb (ν : Measure ℝ) (t : ℝ) : ℝ :=
  (ν.prod ν).real {p | p.2 - p.1 ≤ t}

/-- The **expected gain** `E (a + ε₁ - ε₂)⁺` for two independent shocks with the distribution
`ν`. -/
noncomputable def gain (ν : Measure ℝ) (a : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, max (a + (p.1 - p.2)) 0 ∂ν.prod ν

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Full support implies unbounded support. -/
theorem FullSupport.unbounded (h : FullSupport ν) : UnboundedSupport ν :=
  Or.inl fun K => lt_of_lt_of_le (h K (K + 1) (lt_add_one K))
    (measureReal_mono fun _ ht => ht.1)

/-- With unbounded support one shock exceeds another one by more than any given number, with
positive probability. -/
theorem UnboundedSupport.exists_gap (h : UnboundedSupport ν) (K : ℝ) :
    ∃ s : ℝ, 0 < ν.real (Set.Iio s) ∧ 0 < ν.real (Set.Ioi (s + K)) := by
  have h1 : ∃ s : ℝ, 0 < ν.real (Set.Iio s) := by
    by_contra hno
    push Not at hno
    have h2 : ν (⋃ n : ℕ, Set.Iio (n : ℝ)) = 0 := measure_iUnion_null fun n =>
      (measureReal_eq_zero_iff).1 (le_antisymm (hno n) measureReal_nonneg)
    have h3 : (⋃ n : ℕ, Set.Iio (n : ℝ)) = Set.univ :=
      Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 (exists_nat_gt t)
    rw [h3, measure_univ] at h2
    exact one_ne_zero h2
  have h1' : ∃ s : ℝ, 0 < ν.real (Set.Ioi s) := by
    by_contra hno
    push Not at hno
    have h2 : ν (⋃ n : ℕ, Set.Ioi (-(n : ℝ))) = 0 := measure_iUnion_null fun n =>
      (measureReal_eq_zero_iff).1 (le_antisymm (hno _) measureReal_nonneg)
    have h3 : (⋃ n : ℕ, Set.Ioi (-(n : ℝ))) = Set.univ :=
      Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 <| by
        obtain ⟨n, hn⟩ := exists_nat_gt (-t)
        exact ⟨n, neg_lt.1 hn⟩
    rw [h3, measure_univ] at h2
    exact one_ne_zero h2
  rcases h with h | h
  · obtain ⟨s, hs⟩ := h1
    exact ⟨s, hs, h _⟩
  · obtain ⟨s, hs⟩ := h1'
    exact ⟨s - K, h _, by rwa [sub_add_cancel]⟩

theorem integrable_diff (hν : Integrable id ν) :
    Integrable (fun p : ℝ × ℝ => p.1 - p.2) (ν.prod ν) :=
  (hν.comp_fst ν).sub (hν.comp_snd ν)

theorem integrable_gain (hν : Integrable id ν) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (a + (p.1 - p.2)) 0) (ν.prod ν) :=
  ((integrable_const a).add (integrable_diff hν)).sup (integrable_const 0)

omit [IsProbabilityMeasure ν] in
theorem gain_nonneg (ν : Measure ℝ) (a : ℝ) : 0 ≤ gain ν a :=
  integral_nonneg fun _ => le_max_right _ _

theorem gain_mono (hν : Integrable id ν) : Monotone (gain ν) := fun a b hab =>
  integral_mono (integrable_gain hν a) (integrable_gain hν b) fun p =>
    max_le_max (by simpa using hab) le_rfl

theorem integral_diff (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ∂ν.prod ν = 0 := by
  have h1 := integral_prod_swap (μ := ν) (ν := ν) (fun p : ℝ × ℝ => p.1 - p.2)
  have h2 : ∫ p : ℝ × ℝ, (p.swap.1 - p.swap.2) ∂ν.prod ν = -∫ p : ℝ × ℝ, (p.1 - p.2) ∂ν.prod ν := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => (neg_sub _ _).symm)
  linarith

/-- The two alternatives play symmetric roles. -/
theorem gain_neg (hν : Integrable id ν) (a : ℝ) : gain ν (-a) = gain ν a - a := by
  have h1 := integral_prod_swap (μ := ν) (ν := ν) (fun p : ℝ × ℝ => max (-a + (p.1 - p.2)) 0)
  have h2 : ∀ p : ℝ × ℝ, max (-a + (p.swap.1 - p.swap.2)) 0 =
      max (a + (p.1 - p.2)) 0 - (a + (p.1 - p.2)) := by
    intro p
    have h3 : -a + (p.swap.1 - p.swap.2) = -(a + (p.1 - p.2)) := by
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    rw [h3]
    rcases le_total 0 (a + (p.1 - p.2)) with h4 | h4
    · rw [max_eq_left h4, max_eq_right (neg_nonpos.2 h4), sub_self]
    · rw [max_eq_right h4, max_eq_left (neg_nonneg.2 h4), zero_sub]
  have h5 : Integrable (fun p : ℝ × ℝ => a + (p.1 - p.2)) (ν.prod ν) :=
    (integrable_const a).add (integrable_diff hν)
  rw [gain, ← h1, integral_congr_ae (Filter.Eventually.of_forall h2),
    integral_sub (integrable_gain hν a) h5,
    integral_add (integrable_const a) (integrable_diff hν), integral_diff, integral_const,
    probReal_univ, one_smul, add_zero]
  rfl

theorem real_rectangle (S T : Set ℝ) : (ν.prod ν).real (S ×ˢ T) = ν.real S * ν.real T :=
  measureReal_prod_prod S T

/-- With full support every nondegenerate interval of differences has positive probability. -/
theorem FullSupport.diff_pos (h : FullSupport ν) {a b : ℝ} (hab : a < b) :
    0 < (ν.prod ν).real {p | a < p.1 - p.2 ∧ p.1 - p.2 < b} := by
  let c := (a + b) / 2
  let r := (b - a) / 4
  have hr : 0 < r := by simp only [r]; linarith
  have h1 : Set.Ioo (c - r) (c + r) ×ˢ Set.Ioo (-r) r ⊆
      {p : ℝ × ℝ | a < p.1 - p.2 ∧ p.1 - p.2 < b} := by
    rintro ⟨x, y⟩ ⟨⟨h2, h3⟩, h4, h5⟩
    simp only [c, r] at h2 h3 h4 h5
    constructor
    · simp only
      linarith
    · simp only
      linarith
  refine lt_of_lt_of_le ?_ (measureReal_mono h1)
  rw [real_rectangle]
  exact mul_pos (h _ _ (by linarith)) (h _ _ (by linarith))

/-- With unbounded support the difference of two shocks exceeds any given number, with positive
probability. -/
theorem UnboundedSupport.diff_pos (h : UnboundedSupport ν) (K : ℝ) :
    0 < (ν.prod ν).real {p | K < p.1 - p.2} := by
  obtain ⟨s, h1, h2⟩ := h.exists_gap K
  have h3 : Set.Ioi (s + K) ×ˢ Set.Iio s ⊆ {p : ℝ × ℝ | K < p.1 - p.2} := by
    rintro ⟨x, y⟩ ⟨h4, h5⟩
    simp only [Set.mem_Ioi, Set.mem_Iio] at h4 h5
    simp only [Set.mem_ofPred_eq]
    linarith
  refine lt_of_lt_of_le ?_ (measureReal_mono h3)
  rw [real_rectangle]
  exact mul_pos h2 h1

/-- **Two i.i.d. shocks are arbitrarily close to each other with positive probability**, for every
distribution. -/
theorem diff_near_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] {D : ℝ} (hD : 0 < D) :
    0 < (ν.prod ν).real {p | -D < p.1 - p.2 ∧ p.1 - p.2 < D} := by
  have h1 : ∃ q : ℚ, 0 < ν.real (Set.Ioo ((q : ℝ) - D / 2) (q + D / 2)) := by
    by_contra hno
    push Not at hno
    have h2 : ν (⋃ q : ℚ, Set.Ioo ((q : ℝ) - D / 2) (q + D / 2)) = 0 :=
      measure_iUnion_null fun q =>
        (measureReal_eq_zero_iff).1 (le_antisymm (hno q) measureReal_nonneg)
    have h3 : (⋃ q : ℚ, Set.Ioo ((q : ℝ) - D / 2) (q + D / 2)) = Set.univ :=
      Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 <| by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - D / 2 < t + D / 2 by linarith)
        exact ⟨q, by linarith, by linarith⟩
    rw [h3, measure_univ] at h2
    exact one_ne_zero h2
  obtain ⟨q, hq⟩ := h1
  have h3 : Set.Ioo ((q : ℝ) - D / 2) (q + D / 2) ×ˢ Set.Ioo ((q : ℝ) - D / 2) (q + D / 2) ⊆
      {p : ℝ × ℝ | -D < p.1 - p.2 ∧ p.1 - p.2 < D} := by
    rintro ⟨x, y⟩ ⟨⟨h4, h5⟩, h6, h7⟩
    simp only at h4 h5 h6 h7
    constructor <;> simp only <;> linarith
  refine lt_of_lt_of_le ?_ (measureReal_mono h3)
  rw [real_rectangle]
  exact mul_pos hq hq

/-- With unbounded support the expected gain is positive. -/
theorem gain_pos (hν : Integrable id ν) (h : UnboundedSupport ν) (a : ℝ) : 0 < gain ν a := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => le_max_right _ _)
    (integrable_gain hν a)).2 ?_
  have h1 := h.diff_pos (-a)
  refine lt_of_lt_of_le ((measureReal_ne_zero_iff (by finiteness)).1 h1.ne').bot_lt
    (measure_mono ?_)
  intro p h2
  have h3 : -a < p.1 - p.2 := h2
  exact (lt_max_of_lt_left (by linarith) : (0 : ℝ) < _).ne'

/-- With full support the expected gain is strictly convex. -/
theorem gain_strictConvexOn (hν : Integrable id ν) (h : FullSupport ν) :
    StrictConvexOn ℝ Set.univ (gain ν) := by
  have key : ∀ a b : ℝ, a < b → ∀ s t : ℝ, 0 < s → 0 < t → s + t = 1 →
      gain ν (s * a + t * b) < s * gain ν a + t * gain ν b := by
    intro a b hab s t hs ht hst
    have h1 := integrable_gain hν (s * a + t * b)
    have h2 : Integrable (fun p : ℝ × ℝ => s * max (a + (p.1 - p.2)) 0 +
        t * max (b + (p.1 - p.2)) 0) (ν.prod ν) :=
      ((integrable_gain hν a).const_mul s).add ((integrable_gain hν b).const_mul t)
    have h3 : 0 < ∫ p : ℝ × ℝ, ((s * max (a + (p.1 - p.2)) 0 + t * max (b + (p.1 - p.2)) 0) -
        max (s * a + t * b + (p.1 - p.2)) 0) ∂ν.prod ν := by
      have h4 : ∀ p : ℝ × ℝ, s * a + t * b + (p.1 - p.2) =
          s * (a + (p.1 - p.2)) + t * (b + (p.1 - p.2)) := by
        intro p
        linear_combination (-(p.1 - p.2)) * hst
      refine (integral_pos_iff_support_of_nonneg (fun p => ?_) (h2.sub h1)).2 ?_
      · refine sub_nonneg.2 (max_le ?_ ?_)
        · rw [h4]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs.le)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le)
        · exact add_nonneg (mul_nonneg hs.le (le_max_right _ _))
            (mul_nonneg ht.le (le_max_right _ _))
      · have h5 := h.diff_pos (neg_lt_neg hab)
        refine lt_of_lt_of_le ((measureReal_ne_zero_iff (by finiteness)).1 h5.ne').bot_lt
          (measure_mono ?_)
        rintro p ⟨h6, h7⟩
        refine (sub_pos.2 ?_).ne'
        beta_reduce
        rw [max_eq_right (by linarith : a + (p.1 - p.2) ≤ 0),
          max_eq_left (by linarith : 0 ≤ b + (p.1 - p.2)), mul_zero, zero_add]
        refine max_lt ?_ (mul_pos ht (by linarith))
        rw [h4]
        have h8 : s * (a + (p.1 - p.2)) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
        linarith
    rw [integral_sub h2 h1, integral_add ((integrable_gain hν a).const_mul s)
      ((integrable_gain hν b).const_mul t), integral_const_mul, integral_const_mul] at h3
    exact sub_pos.1 h3
  refine ⟨convex_univ, fun a _ b _ hne s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact key a b hab s t hs ht hst
  · have h1 := key b a hab t s ht hs ((add_comm t s).trans hst)
    linarith [add_comm (t * b) (s * a) ▸ h1]

/-- With full support the expected gain is strictly increasing. -/
theorem gain_strictMono (hν : Integrable id ν) (h : FullSupport ν) : StrictMono (gain ν) := by
  intro a b hab
  have h1 := (gain_strictConvexOn hν h).2 (Set.mem_univ (a - (b - a))) (Set.mem_univ b)
    (by linarith) one_half_pos one_half_pos (add_halves 1)
  have h2 := gain_mono hν (show a - (b - a) ≤ a by linarith)
  simp only [smul_eq_mul] at h1
  rw [show 1 / 2 * (a - (b - a)) + 1 / 2 * b = a by ring] at h1
  linarith

theorem diffProb_mono (ν : Measure ℝ) [IsProbabilityMeasure ν] : Monotone (diffProb ν) :=
  fun _ _ hab => measureReal_mono fun _ hp => le_trans hp hab

/-- The choice probability increases strictly if differences of the shocks between the two bounds
have positive probability. -/
theorem diffProb_lt {a b : ℝ} (hab : a < b)
    (h1 : 0 < (ν.prod ν).real {p | -b < p.1 - p.2 ∧ p.1 - p.2 < -a}) :
    diffProb ν a < diffProb ν b := by
  have h2 : Disjoint {p : ℝ × ℝ | p.2 - p.1 ≤ a} {p | -b < p.1 - p.2 ∧ p.1 - p.2 < -a} := by
    refine Set.disjoint_left.2 fun p hp hq => ?_
    have h3 : p.2 - p.1 ≤ a := hp
    linarith [hq.2]
  have h3 : MeasurableSet {p : ℝ × ℝ | -b < p.1 - p.2 ∧ p.1 - p.2 < -a} :=
    (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)).inter
      (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const)
  have h4 : {p : ℝ × ℝ | p.2 - p.1 ≤ a} ∪ {p | -b < p.1 - p.2 ∧ p.1 - p.2 < -a} ⊆
      {p | p.2 - p.1 ≤ b} := by
    rintro p (hp | hp)
    · exact le_trans hp hab.le
    · change p.2 - p.1 ≤ b
      linarith [hp.1]
  have h5 := measureReal_mono (μ := ν.prod ν) h4
  rw [measureReal_union h2 h3] at h5
  exact lt_of_lt_of_le (lt_add_of_pos_right _ h1) h5

/-- With full support the choice probability is strictly increasing in the difference of the
utilities. -/
theorem FullSupport.diffProb_strictMono (h : FullSupport ν) : StrictMono (diffProb ν) := by
  intro a b hab
  exact diffProb_lt hab (h.diff_pos (neg_lt_neg hab))

/-- With unbounded support no difference of utilities leads to a certain choice. -/
theorem UnboundedSupport.diffProb_pos (h : UnboundedSupport ν) (t : ℝ) : 0 < diffProb ν t := by
  refine lt_of_lt_of_le (h.diff_pos (-t)) (measureReal_mono fun p hp => ?_)
  have h1 : -t < p.1 - p.2 := hp
  change p.2 - p.1 ≤ t
  linarith

/-! ### Scaling the shocks -/

omit [IsProbabilityMeasure ν] in
theorem integrable_scaled (hν : Integrable id ν) (c : ℝ) :
    Integrable id (ν.map fun t => c * t) :=
  (integrable_map_measure aestronglyMeasurable_id (measurable_const_mul c).aemeasurable).2
    (hν.const_mul c)

theorem scaled_prod (c : ℝ) : (ν.map fun t => c * t).prod (ν.map fun t => c * t) =
    (ν.prod ν).map (Prod.map (fun t => c * t) fun t => c * t) :=
  Measure.map_prod_map ν ν (measurable_const_mul c) (measurable_const_mul c)

/-- The choice probability for shocks that are multiplied by `c`. -/
theorem diffProb_scaled {c : ℝ} (hc : 0 < c) (t : ℝ) :
    diffProb (ν.map fun t => c * t) t = diffProb ν (t / c) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ≤ t} :=
    measurableSet_le (measurable_snd.sub measurable_fst) measurable_const
  rw [diffProb, scaled_prod, map_measureReal_apply (by fun_prop) h1, diffProb]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd]
  rw [le_div_iff₀ hc, ← mul_sub, mul_comm]

/-- The expected gain for shocks that are multiplied by `c`. -/
theorem gain_scaled {c : ℝ} (hc : 0 < c) (a : ℝ) :
    gain (ν.map fun t => c * t) a = c * gain ν (a / c) := by
  have h1 : Measurable fun p : ℝ × ℝ => max (a + (p.1 - p.2)) 0 := by fun_prop
  rw [gain, scaled_prod, integral_map (by fun_prop) h1.aestronglyMeasurable, gain,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Prod.map_fst, Prod.map_snd]
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  congr 1
  field_simp

omit [IsProbabilityMeasure ν] in
/-- Scaling keeps full support. -/
theorem FullSupport.scaled (h : FullSupport ν) {c : ℝ} (hc : 0 < c) :
    FullSupport (ν.map fun t => c * t) := by
  intro a b hab
  rw [map_measureReal_apply (measurable_const_mul c) measurableSet_Ioo]
  have h1 : (fun t => c * t) ⁻¹' Set.Ioo a b = Set.Ioo (a / c) (b / c) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo, div_lt_iff₀ hc, lt_div_iff₀ hc, mul_comm c]
  rw [h1]
  exact h _ _ (div_lt_div_of_pos_right hab hc)

/-! ### Shocks for every alternative -/

/-- The joint distribution of shocks that are independent and identically distributed across the
alternatives. The set of alternatives is arbitrary. -/
noncomputable def iidShocks (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : Type u) :
    Measure (X → ℝ) := Measure.infinitePi fun _ => ν

variable {X : Type u}

theorem isProbabilityMeasure_iidShocks (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : Type u) :
    IsProbabilityMeasure (iidShocks ν X) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

theorem iidShocks_eval (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : X) :
    (iidShocks ν X).map (fun e => e x) = ν := Measure.infinitePi_map_eval (fun _ => ν) x

/-- The joint distribution of the shocks of two alternatives. -/
theorem iidShocks_pair (ν : Measure ℝ) [IsProbabilityMeasure ν] {x y : X} (hxy : x ≠ y) :
    (iidShocks ν X).map (fun e => (e x, e y)) = ν.prod ν := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  have h1 := (CE.StochasticChoice.canonical_shocks (X := X) ν).1.indepFun hxy
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply x).aemeasurable
    (measurable_pi_apply y).aemeasurable).1 h1
  refine h2.trans ?_
  rw [(CE.StochasticChoice.canonical_shocks (X := X) ν).2 x,
    (CE.StochasticChoice.canonical_shocks (X := X) ν).2 y]

/-- Independent shocks of the alternatives of a finite set take values in given events with positive
probability if each event has positive probability. -/
theorem iidShocks_box (ν : Measure ℝ) [IsProbabilityMeasure ν] (A : Finset X) (S : X → Set ℝ)
    (hS : ∀ x, MeasurableSet (S x)) (h : ∀ x, 0 < ν.real (S x)) :
    0 < iidShocks ν X (⋂ x ∈ A, (fun e : X → ℝ => e x) ⁻¹' S x) := by
  have h1 := (CE.StochasticChoice.canonical_shocks (X := X) ν).1.measure_inter_preimage_eq_mul A
    fun x _ => hS x
  refine lt_of_lt_of_eq ?_ h1.symm
  refine (Finset.prod_ne_zero_iff.2 fun x _ => ?_).bot_lt
  have h2 := Measure.map_apply (μ := iidShocks ν X) (measurable_pi_apply x) (hS x)
  rw [iidShocks_eval] at h2
  refine fun h3 => (h x).ne' ?_
  rw [measureReal_def, h2]
  exact (congrArg ENNReal.toReal h3).trans ENNReal.toReal_zero

theorem integrable_shock (hν : Integrable id ν) (x : X) :
    Integrable (fun e : X → ℝ => e x) (iidShocks ν X) := by
  have h1 : Integrable id ((iidShocks ν X).map fun e => e x) := by rwa [iidShocks_eval]
  exact (integrable_map_measure aestronglyMeasurable_id
    (measurable_pi_apply x).aemeasurable).1 h1

theorem integral_shock (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : X) :
    ∫ e, e x ∂iidShocks ν X = ∫ t, t ∂ν := by
  have h1 := integral_map (μ := iidShocks ν X) (φ := fun e => e x)
    (measurable_pi_apply x).aemeasurable (f := fun t : ℝ => t) aestronglyMeasurable_id
  rw [iidShocks_eval] at h1
  exact h1.symm

/-- The expected utility of a menu with one alternative. -/
theorem surplus_single (hν : Integrable id ν) (w : X → ℝ) (x : X) :
    socialSurplus (iidShocks ν X) (fun e x => w x + e x) ⟨{x}, Finset.singleton_nonempty x⟩ =
      w x + ∫ t, t ∂ν := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  simp only [socialSurplus, Finset.sup'_singleton]
  rw [integral_add (integrable_const _) (integrable_shock hν x), integral_const, probReal_univ,
    one_smul, integral_shock]

/-- The expected utility of a menu with two alternatives. -/
theorem surplus_pair [DecidableEq X] (hν : Integrable id ν) (w : X → ℝ) {x y : X} (hxy : x ≠ y) :
    socialSurplus (iidShocks ν X) (fun e x => w x + e x) ⟨{x, y}, Finset.insert_nonempty x _⟩ =
      w y + ∫ t, t ∂ν + gain ν (w x - w y) := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  have hm : Measurable fun e : X → ℝ => (e x, e y) := by fun_prop
  have hg : Measurable fun p : ℝ × ℝ => max (w x - w y + (p.1 - p.2)) 0 := by fun_prop
  have h1 : gain ν (w x - w y) = ∫ e, max (w x - w y + (e x - e y)) 0 ∂iidShocks ν X := by
    rw [gain, ← iidShocks_pair ν hxy, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  have h2 : Integrable (fun e : X → ℝ => max (w x - w y + (e x - e y)) 0) (iidShocks ν X) :=
    ((integrable_const _).add ((integrable_shock hν x).sub (integrable_shock hν y))).sup
      (integrable_const 0)
  rw [← surplus_single hν w y, h1, socialSurplus, socialSurplus, ← integral_add ?_ h2]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    have h3 : (({x, y} : Finset X).sup' (Finset.insert_nonempty x _) fun x => w x + e x) =
        max (w x + e x) (w y + e y) := by
      rw [Finset.sup'_insert (Finset.singleton_nonempty y), Finset.sup'_singleton]
    simp only [h3, Finset.sup'_singleton]
    rw [← max_add_add_left, add_zero]
    congr 1
    ring
  · simp only [Finset.sup'_singleton]
    exact (integrable_const _).add (integrable_shock hν y)

/-- The choice probabilities from a menu with two alternatives. -/
theorem choice_pair [DecidableEq X] {w : X → ℝ} {ρ : SCF X}
    (h : RURep (iidShocks ν X) (fun e x => w x + e x) ρ) {x y : X} (hxy : x ≠ y) :
    ρ.P {x, y} x = diffProb ν (w x - w y) := by
  have hm : Measurable fun e : X → ℝ => (e x, e y) := by fun_prop
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ≤ w x - w y} :=
    measurableSet_le (measurable_snd.sub measurable_fst) measurable_const
  rw [h.prob_eq _ x (Finset.mem_insert_self x _), diffProb, ← iidShocks_pair ν hxy,
    map_measureReal_apply hm hS]
  congr 1
  ext e
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, le_refl, true_and, Set.mem_preimage]
  constructor <;> intro h1 <;> linarith

/-- **An alternative is chosen from a pair with a probability above one half iff its utility is
higher**, for every distribution of the shocks. -/
theorem half_lt_choice_pair [DecidableEq X] {w : X → ℝ} {ρ : SCF X}
    (h : RURep (iidShocks ν X) (fun e x => w x + e x) ρ) {x y : X}
    (hxy : x ≠ y) : 1 / 2 < ρ.P {x, y} x ↔ w y < w x := by
  have h1 := ρ.pair_add hxy
  have h2 := choice_pair h hxy
  have h3 := choice_pair h hxy.symm
  rw [Finset.pair_comm] at h3
  constructor
  · intro h4
    by_contra hle
    have h5 := diffProb_mono ν (show w x - w y ≤ w y - w x by linarith)
    rw [← h2, ← h3] at h5
    linarith
  · intro hlt
    have h5 := diffProb_lt (show w y - w x < w x - w y by linarith)
      (by simpa only [neg_sub] using diff_near_zero ν (sub_pos.2 hlt))
    rw [← h2, ← h3] at h5
    linarith

/-- **I.i.d. shocks without atoms cause no ties**, for every deterministic utility and every set of
alternatives. -/
theorem isProper_iid [NullSingletonClass ν] (w : X → ℝ) :
    IsProper (iidShocks ν X) fun e x => w x + e x := by
  refine isProper_iff.2 fun x y hxy => ?_
  have hm : Measurable fun e : X → ℝ => (e x, e y) := by fun_prop
  have hS : MeasurableSet {p : ℝ × ℝ | w x + p.1 = w y + p.2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h1 : (ν.prod ν) {p : ℝ × ℝ | w x + p.1 = w y + p.2} = 0 := by
    refine (Measure.measure_prod_null hS).2 (Filter.Eventually.of_forall fun s => ?_)
    have h2 : Prod.mk s ⁻¹' {p : ℝ × ℝ | w x + p.1 = w y + p.2} = {w x + s - w y} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h3 <;> linarith
    change ν (Prod.mk s ⁻¹' {p : ℝ × ℝ | w x + p.1 = w y + p.2}) = 0
    rw [h2]
    exact measure_singleton _
  rw [← iidShocks_pair ν hxy, Measure.map_apply hm hS] at h1
  exact measure_eq_zero_iff_ae_notMem.1 h1

/-- I.i.d. shocks without atoms represent a stochastic choice function, for every deterministic
utility. -/
theorem exists_iid_rep [NullSingletonClass ν] (w : X → ℝ) :
    ∃ ρ : SCF X, RURep (iidShocks ν X) (fun e x => w x + e x) ρ := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  have h1 : Measurable fun (e : X → ℝ) x => w x + e x := by fun_prop
  exact ⟨_, ruRep_scfOfProper _ _ h1 (isProper_iid w)⟩

/-! ### Gumbel shocks -/

/-- The Gumbel distribution has full support. -/
theorem fullSupport_gumbel : FullSupport (CE.StochasticChoice.gumbelMeasure 1) := by
  intro a b hab
  have h0 := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  refine lt_of_le_of_ne measureReal_nonneg fun h1 => ?_
  have h2 := volume_absolutelyContinuous_gumbel ((measureReal_eq_zero_iff).1 h1.symm)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- The mean of the Gumbel distribution exists. -/
theorem integrable_gumbel : Integrable id (CE.StochasticChoice.gumbelMeasure 1) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-t)) (CE.StochasticChoice.gumbelMeasure 1) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [CE.StochasticChoice.integral_gumbel one_pos (by fun_prop)]
    have h2 : ∫ d in Set.Ioi (0 : ℝ), 1 * Real.exp (-(1 * d)) * Real.exp (-(-Real.log d)) =
        Real.Gamma 2 := by
      rw [Real.Gamma_eq_integral two_pos]
      refine setIntegral_congr_fun measurableSet_Ioi fun d hd => ?_
      simp only [one_mul, neg_neg]
      rw [Real.exp_log hd, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [h2]
    exact (Real.Gamma_pos_of_pos two_pos).ne'
  have h3 : Integrable (fun t : ℝ => Real.exp (t / 2)) (CE.StochasticChoice.gumbelMeasure 1) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [CE.StochasticChoice.integral_gumbel one_pos (by fun_prop)]
    have h2 : ∫ d in Set.Ioi (0 : ℝ), 1 * Real.exp (-(1 * d)) * Real.exp (-Real.log d / 2) =
        Real.Gamma (1 / 2) := by
      rw [Real.Gamma_eq_integral one_half_pos]
      refine setIntegral_congr_fun measurableSet_Ioi fun d hd => ?_
      simp only [one_mul]
      rw [Real.rpow_def_of_pos hd]
      congr 2
      ring
    rw [h2]
    exact (Real.Gamma_pos_of_pos one_half_pos).ne'
  refine Integrable.mono' (h1.add (h3.const_mul 2)) aestronglyMeasurable_id
    (Filter.Eventually.of_forall fun t => ?_)
  have h4 := Real.add_one_le_exp (-t)
  have h5 := Real.add_one_le_exp (t / 2)
  have h6 := Real.exp_pos (-t)
  have h7 := Real.exp_pos (t / 2)
  simp only [id, Real.norm_eq_abs, Pi.add_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The maximal utility in a menu is a measurable function of the shocks. -/
theorem measurable_menu_max (w : X → ℝ) (A : Menu X) :
    Measurable fun e : X → ℝ => A.1.sup' A.2 fun x => w x + e x := by
  have h1 := Finset.measurable_sup' A.2 (f := fun x (e : X → ℝ) => w x + e x)
    fun x _ => measurable_const.add (measurable_pi_apply x)
  convert h1 using 1
  ext e
  simp

/-- The maximal utility in a menu has a finite expected value. -/
theorem integrable_menu_max (hν : Integrable id ν) (w : X → ℝ) (A : Menu X) :
    Integrable (fun e : X → ℝ => A.1.sup' A.2 fun x => w x + e x) (iidShocks ν X) := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  exact claim_1_8_integrable (U := fun (e : X → ℝ) x => w x + e x) A fun x _ =>
    (integrable_const _).add (integrable_shock hν x)

/-- **A larger menu has a strictly higher expected maximum** if the shocks have unbounded support.
-/
theorem surplus_strictMono (hν : Integrable id ν) (h : UnboundedSupport ν) (w : X → ℝ)
    {A B : Menu X} (hAB : A.1 ⊂ B.1) :
    socialSurplus (iidShocks ν X) (fun e x => w x + e x) A <
      socialSurplus (iidShocks ν X) (fun e x => w x + e x) B := by
  classical
  have h0 := isProbabilityMeasure_iidShocks ν X
  obtain ⟨b, hbB, hbA⟩ := Finset.exists_of_ssubset hAB
  let M := A.1.sup' A.2 w
  obtain ⟨s, h1, h2⟩ := h.exists_gap (M - w b)
  have hiA := integrable_menu_max hν w A
  have hiB := integrable_menu_max hν w B
  refine sub_pos.1 ?_
  rw [socialSurplus, socialSurplus, ← integral_sub hiB hiA]
  refine (integral_pos_iff_support_of_nonneg (fun e => sub_nonneg.2
    (Finset.sup'_mono _ hAB.subset A.2)) (hiB.sub hiA)).2 ?_
  refine lt_of_lt_of_le (iidShocks_box ν B.1
    (fun x => if x = b then Set.Ioi (s + (M - w b)) else Set.Iio s) (fun x => ?_) fun x => ?_)
    (measure_mono fun e he => ?_)
  · split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  · split_ifs
    · exact h2
    · exact h1
  · simp only [Set.mem_iInter, Set.mem_preimage] at he
    have h3 := he b hbB
    rw [ite_eq_left rfl] at h3
    have h4 : s + (M - w b) < e b := h3
    refine (sub_pos.2 (lt_of_lt_of_le ?_
      (Finset.le_sup' (fun x => w x + e x) hbB))).ne'
    refine (Finset.sup'_lt_iff A.2).2 fun x hx => ?_
    have h5 := he x (hAB.subset hx)
    rw [ite_eq_right fun h6 => hbA (by rw [← h6]; exact hx)] at h5
    have h6 : e x < s := h5
    have h7 : w x ≤ M := Finset.le_sup' w hx
    linarith

/-- **The maximum of independent Gumbel shocks with different locations** has a Gumbel distribution,
shifted by `log ∑ exp`. The set of alternatives is arbitrary. -/
theorem gumbel_max_law (w : X → ℝ) (A : Menu X) :
    letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
    (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X).map (fun e =>
      A.1.sup' A.2 (fun x => w x + e x) - Real.log (∑ x ∈ A.1, Real.exp (w x))) =
        CE.StochasticChoice.gumbelMeasure 1 := by
  have h0 := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have hP := isProbabilityMeasure_iidShocks (CE.StochasticChoice.gumbelMeasure 1) X
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (CE.StochasticChoice.gumbelMeasure 1)
  let S := ∑ x ∈ A.1, Real.exp (w x)
  have hS : 0 < S := Finset.sum_pos (fun x _ => Real.exp_pos _) A.2
  have hm : Measurable fun e : X → ℝ => A.1.sup' A.2 (fun x => w x + e x) - Real.log S :=
    (measurable_menu_max w A).sub_const _
  refine map_eq_gumbel hm fun t => ?_
  have h1 : {e : X → ℝ | A.1.sup' A.2 (fun x => w x + e x) - Real.log S ≤ t} =
      ⋂ x ∈ A.1, (fun e : X → ℝ => e x) ⁻¹' Set.Iic (t + Real.log S - w x) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
      sub_le_iff_le_add, Finset.sup'_le_iff]
    exact forall₂_congr fun x _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have h2 : ∀ x, (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X)
      ((fun e : X → ℝ => e x) ⁻¹' Set.Iic (t + Real.log S - w x)) =
        ENNReal.ofReal (Real.exp (-(Real.exp (-t) * (Real.exp (w x) / S)))) := by
    intro x
    have h3 := map_measureReal_apply (μ := iidShocks (CE.StochasticChoice.gumbelMeasure 1) X)
      (measurable_pi_apply x) (measurableSet_Iic (a := t + Real.log S - w x))
    rw [show (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X).map (fun e => e x) = _ from
      hlaw x, CE.StochasticChoice.gumbel_real_Iic one_pos] at h3
    rw [← ofReal_measureReal]
    refine congrArg _ (h3.symm.trans ?_)
    congr 1
    rw [neg_one_mul, show -(t + Real.log S - w x) = -t + (w x - Real.log S) by ring, Real.exp_add,
      Real.exp_sub, Real.exp_log hS]
  rw [h1, measureReal_def]
  refine (congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul A.1
    fun x _ => measurableSet_Iic)).trans ?_
  refine (congrArg ENNReal.toReal (Finset.prod_congr rfl fun x _ => h2 x)).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun x _ => (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun x _ => (Real.exp_pos _).le),
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, div_self hS.ne',
    mul_one]

/-- **The log-sum expression** for the expected maximum of utilities with independent Gumbel shocks,
which the book uses on p. 162. The constant is the mean of a shock. -/
theorem gumbel_surplus (w : X → ℝ) (A : Menu X) :
    letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
    socialSurplus (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X) (fun e x => w x + e x) A =
      Real.log (∑ x ∈ A.1, Real.exp (w x)) + ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 := by
  have h0 := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have hP := isProbabilityMeasure_iidShocks (CE.StochasticChoice.gumbelMeasure 1) X
  have hi := integrable_menu_max integrable_gumbel w A
  have hm : Measurable fun e : X → ℝ =>
      A.1.sup' A.2 (fun x => w x + e x) - Real.log (∑ x ∈ A.1, Real.exp (w x)) :=
    (measurable_menu_max w A).sub_const _
  have h1 := integral_map (μ := iidShocks (CE.StochasticChoice.gumbelMeasure 1) X)
    hm.aemeasurable (f := fun t : ℝ => t) aestronglyMeasurable_id
  have h2 := gumbel_max_law w A
  have h3 : ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 = ∫ e : X → ℝ,
      (A.1.sup' A.2 (fun x => w x + e x) - Real.log (∑ x ∈ A.1, Real.exp (w x)))
        ∂iidShocks (CE.StochasticChoice.gumbelMeasure 1) X := by
    refine Eq.trans ?_ h1
    exact congrArg (fun m : Measure ℝ => ∫ t, t ∂m) h2.symm
  rw [h3, integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    socialSurplus]
  ring

/-- The logit formula for the choice probabilities with independent Gumbel shocks. -/
theorem gumbel_choice {w : X → ℝ} {ρ : SCF X}
    (h : letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
      RURep (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X) (fun e x => w x + e x) ρ)
    {A : Finset X} {x : X} (hx : x ∈ A) :
    ρ.P A x = Real.exp (w x) / ∑ y ∈ A, Real.exp (w y) := by
  have h0 := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (CE.StochasticChoice.gumbelMeasure 1)
  rw [h.prob_eq A x hx]
  exact CE.StochasticChoice.gumbel_choice_probability one_pos hind
    (fun x => measurable_pi_apply x) hlaw w hx

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniform shocks: Recursivity is specific to the extreme value distribution

Strzalecki, *Stochastic Choice Theory*, Section 12.5 (p. 162): Axiom 12.4 does not hold for all
i.i.d. models. The book gives no example. Here the shocks are uniform on `[0, 1]`, and in the last
period there are three payoffs `0`, `0` and `21/125`. The expected maximum of the menu with the two
payoffs zero is `2/3`, which is below the expected utility `21/125 + 1/2` of the third payoff; but
the third payoff is chosen from all three with a probability below one half.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def uniformLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_uniformLaw : IsProbabilityMeasure uniformLaw := by
  refine ⟨?_⟩
  rw [uniformLaw, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem nullSingletonClass_uniformLaw : NullSingletonClass uniformLaw :=
  inferInstanceAs (NullSingletonClass (volume.restrict _))

theorem integrable_uniformLaw : Integrable id uniformLaw :=
  (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)

theorem integral_uniformLaw (f : ℝ → ℝ) : ∫ t, f t ∂uniformLaw = ∫ t in (0 : ℝ)..1, f t := by
  rw [uniformLaw, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- The expected gain is `1/6` for two alternatives with the same utility. -/
theorem gain_uniform_zero : gain uniformLaw 0 = 1 / 6 := by
  have h0 := isProbabilityMeasure_uniformLaw
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      ∫ t, max (0 + (s - t)) 0 ∂uniformLaw = s ^ 2 / 2 := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hc : Continuous fun t : ℝ => max (0 + (s - t)) 0 := by fun_prop
    rw [integral_uniformLaw, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s 1)]
    have h2 : ∫ t in (0 : ℝ)..s, max (0 + (s - t)) 0 = ∫ t in (0 : ℝ)..s, (s - t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs.1] at ht
      rw [max_eq_left (by linarith [ht.2]), zero_add]
    have h3 : ∫ t in s..1, max (0 + (s - t)) 0 = ∫ _ in s..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs.2] at ht
      rw [max_eq_right (by linarith [ht.1])]
    rw [h2, h3, intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_sub
      (by simp) (by simp), intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [gain, integral_prod _ (integrable_gain integrable_uniformLaw 0), integral_uniformLaw,
    intervalIntegral.integral_congr h1, intervalIntegral.integral_div, integral_pow]
  norm_num

/-- For an advantage of at least one the shocks do not matter. -/
theorem gain_uniform_of_one_le {a : ℝ} (ha : 1 ≤ a) : gain uniformLaw a = a := by
  have h0 := isProbabilityMeasure_uniformLaw
  have h1 : ∀ᵐ p ∂uniformLaw.prod uniformLaw, max (a + (p.1 - p.2)) 0 = a + (p.1 - p.2) := by
    have h2 : ∀ᵐ t ∂uniformLaw, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
      Measure.quasiMeasurePreserving_snd.ae h2] with p h3 h4
    exact max_eq_left (by linarith [h3.1, h4.2])
  rw [gain, integral_congr_ae h1, integral_add (integrable_const a)
    (integrable_diff integrable_uniformLaw), integral_diff, integral_const, probReal_univ,
    one_smul, add_zero]

/-- A disadvantage of more than one cannot be made up by the shocks. -/
theorem diffProb_uniform_of_lt {t : ℝ} (ht : t < -1) : diffProb uniformLaw t = 0 := by
  have h0 := isProbabilityMeasure_uniformLaw
  have h2 : ∀ᵐ t ∂uniformLaw, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  refine (measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
    Measure.quasiMeasurePreserving_snd.ae h2] with p h3 h4 h5
  have h6 : p.2 - p.1 ≤ t := h5
  linarith [h3.2, h4.1]

theorem uniformLaw_real_Iic {t : ℝ} (ht : 0 ≤ t) : uniformLaw.real (Set.Iic t) = min t 1 := by
  rw [uniformLaw, measureReal_restrict_apply measurableSet_Iic]
  have h1 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [h1, Real.volume_real_Icc_of_le (le_min ht zero_le_one), sub_zero]

/-- The payoffs of the counterexample to Recursivity: `0`, `0` and `21/125` in the last period and
zero before. -/
noncomputable def recursivityPayoff (n : ℕ) (z : Fin 3) : ℝ :=
  if n = 0 ∧ z = 2 then 21 / 125 else 0

/-- **Recursivity does not hold for all i.i.d. models** (Strzalecki, p. 162): it fails for shocks
that are uniform on `[0, 1]`, the discount factor one, and three payoffs. -/
theorem claim_12_5_recursivity_not_iid :
    letI := isProbabilityMeasure_uniformLaw
    ∃ ρ : ∀ n, SCF (Node (Fin 3) n), IIDRep uniformLaw recursivityPayoff 1 ρ ∧
      ¬ Recursivity ρ := by
  classical
  have h0 := isProbabilityMeasure_uniformLaw
  have ha := nullSingletonClass_uniformLaw
  obtain ⟨ρ, hρ⟩ := exists_iidRep uniformLaw recursivityPayoff 1
  refine ⟨ρ, hρ, fun hr => ?_⟩
  let x : Node (Fin 3) 0 := (0 : Fin 3)
  let y : Node (Fin 3) 0 := (1 : Fin 3)
  let t : Node (Fin 3) 0 := (2 : Fin 3)
  have hxy : x ≠ y := show (0 : Fin 3) ≠ 1 by decide
  have hxt : x ≠ t := show (0 : Fin 3) ≠ 2 by decide
  have hyt : y ≠ t := show (1 : Fin 3) ≠ 2 by decide
  let A : Menu (Node (Fin 3) 0) := ⟨{x, y}, Finset.insert_nonempty _ _⟩
  let B : Menu (Node (Fin 3) 0) := ⟨{t}, Finset.singleton_nonempty _⟩
  let w := treeValue recursivityPayoff 1 fun n => iidShocks uniformLaw (Node (Fin 3) n)
  have hwx : w 0 x = 0 := by
    change recursivityPayoff 0 0 = 0
    simp [recursivityPayoff]
  have hwy : w 0 y = 0 := by
    change recursivityPayoff 0 1 = 0
    simp [recursivityPayoff]
  have hwt : w 0 t = 21 / 125 := by
    change recursivityPayoff 0 2 = 21 / 125
    simp [recursivityPayoff]
  have hne : act 0 A ≠ act 0 B := by
    intro he
    have h1 : x ∈ B.1 := by
      rw [← (act_injective he).2]
      exact Finset.mem_insert_self _ _
    exact hxt (Finset.mem_singleton.1 h1)
  have hlt : w 1 (act 0 A) < w 1 (act 0 B) := by
    simp only [w, treeValue_act, A, B]
    rw [surplus_single integrable_uniformLaw, surplus_pair integrable_uniformLaw _ hxy]
    change _ + 1 * (w 0 y + _ + gain uniformLaw (w 0 x - w 0 y)) < _ + 1 * (w 0 t + _)
    rw [hwx, hwy, hwt, sub_self, gain_uniform_zero]
    linarith
  -- the third payoff is chosen from all three with probability below one half
  have hthird : (ρ 0).P {x, y, t} t < 1 / 2 := by
    obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := Node (Fin 3) 0) uniformLaw
    have h1 : (ρ 0).P {x, y, t} t = ∫ s, ∏ z ∈ ({x, y, t} : Finset (Node (Fin 3) 0)).erase t,
        uniformLaw.real (Set.Iic (w 0 t - w 0 z + s)) ∂uniformLaw := by
      rw [(hρ 0).prob_eq _ t (by simp)]
      exact CE.StochasticChoice.weak_choice_eq_integral hind (fun z => measurable_pi_apply z) hlaw
        (w 0) {x, y, t} t
    have h2 : ({x, y, t} : Finset (Node (Fin 3) 0)).erase t = {x, y} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact ⟨hxt, Or.inl rfl⟩
        · exact ⟨hyt, Or.inr (Or.inl rfl)⟩
    have h3 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∏ z ∈ ({x, y} : Finset (Node (Fin 3) 0)),
        uniformLaw.real (Set.Iic (w 0 t - w 0 z + s)) = min (21 / 125 + s) 1 ^ 2 := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [Finset.prod_pair hxy, hwx, hwy, hwt, sub_zero,
        uniformLaw_real_Iic (by linarith [hs.1]), sq]
    have hc : Continuous fun s : ℝ => min (21 / 125 + s) 1 ^ 2 := by fun_prop
    rw [h1, h2, integral_uniformLaw, intervalIntegral.integral_congr h3,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 104 / 125)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h4 : ∫ s in (0 : ℝ)..104 / 125, min (21 / 125 + s) 1 ^ 2 =
        ∫ s in (0 : ℝ)..104 / 125, (21 / 125 + s) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      rw [min_eq_left (by linarith [hs.2])]
    have h5 : ∫ s in (104 / 125 : ℝ)..1, min (21 / 125 + s) 1 ^ 2 =
        ∫ _ in (104 / 125 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      rw [min_eq_right (by linarith [hs.1]), one_pow]
    rw [h4, h5, intervalIntegral.integral_const,
      intervalIntegral.integral_comp_add_left (fun s => s ^ 2), integral_pow]
    norm_num
  have h1 := (hr 0 0 A B {act 0 A, act 0 B} {x, y, t} (fun s => by
    rw [Finset.mem_insert, Finset.mem_singleton, or_comm]) (fun s => by
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton]
      tauto)).2 (by
        have h2 := (ρ 0).sum_eq_one {x, y, t} (Finset.insert_nonempty _ _)
        rw [Finset.sum_insert (by simp [hxy, hxt]), Finset.sum_pair hyt] at h2
        simp only [A, B, Finset.sum_singleton, Finset.sum_pair hxy]
        linarith)
  have h2 := (half_lt_choice_pair (hρ 1) hne.symm).2 hlt
  have h3 := (ρ 1).pair_add hne
  rw [Finset.pair_comm] at h2
  linarith

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consequences of the i.i.d. assumption: option value and the timing of decisions

Strzalecki, *Stochastic Choice Theory*, Section 12.6 (pp. 162-165), on decision trees without
observable attributes.

* **Proposition 12.5** needs a positive discount factor and shocks with full support:
  `proposition_12_5_delta_zero_false` and `proposition_12_5_bounded_false` show that it fails
  otherwise. The larger variance also makes the choice probabilities differ less from one half; the
  proof shows that the total effect always favours the smaller menu.
* **Proposition 12.6** needs a positive discount factor, and shocks with unbounded support for the
  bounds and full support for the strict comparison. "Modulo ties" means that the two alternatives
  have different payoffs; if they have the same payoff, then the probability does not depend on the
  scale (`proposition_12_6_ties`).
* The shocks need not have mean zero. The formula on p. 165 omits the expected shock at the choice
  of the menu, which is the same for mean zero (`claim_12_6_early_max`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility

universe u

variable {Z : Type u} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-! ### The option value for normal shocks -/

theorem integral_id_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) = 1 / (2 * b) := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) two_pos (by norm_num) hb
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_one, Real.rpow_two]
  rw [h2, h1, show -((1 : ℝ) + 1) / 2 = -1 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    Real.Gamma_one, Real.rpow_neg_one]
  field_simp

/-- The difference of two independent standard normal shocks is normal with variance two. -/
theorem gaussian_diff : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ => p.1 - p.2) = gaussianReal 0 2 := by
  have h1 : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h2 := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 1)
  rw [add_zero, one_add_one_eq_two] at h2
  have h3 : (gaussianReal 0 1).prod (gaussianReal 0 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map id fun x : ℝ => -x) := by
    have h4 := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) measurable_id
      (measurable_neg (G := ℝ))
    rw [Measure.map_id] at h4
    refine Eq.trans ?_ h4
    exact congrArg _ h1.symm
  rw [← h2, Measure.conv]
  conv_rhs => rw [h3]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- The expected maximum of two independent standard normal variables is `1/√π`. -/
theorem gain_gaussian : gain (gaussianReal 0 1) 0 = 1 / Real.sqrt Real.pi := by
  have hm : Measurable fun x : ℝ => max x 0 := by fun_prop
  have hd : Measurable fun p : ℝ × ℝ => p.1 - p.2 := by fun_prop
  have h1 : gain (gaussianReal 0 1) 0 = ∫ x, max x 0 ∂gaussianReal 0 2 := by
    rw [← gaussian_diff, integral_map hd.aemeasurable hm.aestronglyMeasurable, gain]
    simp only [zero_add]
  have h2 : ∀ x : ℝ, gaussianPDFReal 0 2 x • max x 0 = (Set.Ioi (0 : ℝ)).indicator
      (fun x => (Real.sqrt (4 * Real.pi))⁻¹ * (x * Real.exp (-(1 / 4) * x ^ 2))) x := by
    intro x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hx), max_eq_left hx.le, gaussianPDFReal, smul_eq_mul,
        sub_zero]
      have h3 : ((2 : NNReal) : ℝ) = 2 := rfl
      rw [h3, show 2 * Real.pi * 2 = 4 * Real.pi by ring,
        show -x ^ 2 / (2 * 2) = -(1 / 4) * x ^ 2 by ring]
      ring
    · rw [Set.indicator_of_notMem (by simpa using hx), max_eq_right (not_lt.1 hx), smul_zero]
  have h4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [h1, integral_gaussianReal_eq_integral_smul (by norm_num), integral_congr_ae
    (Filter.Eventually.of_forall h2), integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_id_mul_exp_neg_mul_sq (by norm_num), h4]
  have h5 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp
  norm_num

/-- **The option value of a second alternative increases with the variance of the shocks**
(Strzalecki, p. 163): for normal shocks with mean zero and standard deviation `c` and payoffs zero,
the expected utility is zero for a menu with one alternative and `c / √π` for a menu with two. -/
theorem claim_12_6_normal_option_value {X : Type u} [DecidableEq X] {x y : X} (hxy : x ≠ y) {c : ℝ}
    (hc : 0 < c) :
    socialSurplus (iidShocks (gaussianReal 0 (Real.toNNReal (c ^ 2))) X) (fun e x => 0 + e x)
        ⟨{x}, Finset.singleton_nonempty x⟩ = 0 ∧
      socialSurplus (iidShocks (gaussianReal 0 (Real.toNNReal (c ^ 2))) X) (fun e x => 0 + e x)
        ⟨{x, y}, Finset.insert_nonempty x _⟩ = c / Real.sqrt Real.pi := by
  have hv : Real.toNNReal (c ^ 2) ≠ 0 := (Real.toNNReal_pos.2 (pow_pos hc 2)).ne'
  have hi : Integrable id (gaussianReal 0 (Real.toNNReal (c ^ 2))) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : gaussianReal 0 (Real.toNNReal (c ^ 2)) = (gaussianReal 0 1).map fun t => c * t := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Real.toNNReal_of_nonneg (sq_nonneg c)
  have h2 := surplus_single hi (fun _ : X => (0 : ℝ)) x
  have h3 := surplus_pair hi (fun _ : X => (0 : ℝ)) hxy
  rw [integral_id_gaussianReal, add_zero] at h2
  rw [integral_id_gaussianReal, add_zero, zero_add, sub_zero] at h3
  refine ⟨h2, h3.trans ?_⟩
  rw [h1, gain_scaled hc, zero_div, gain_gaussian, mul_one_div]

/-! ### Proposition 12.5 -/

/-- The menu with the single payoff `z`. -/
def oneMenu {X : Type u} (z : X) : Menu X := ⟨{z}, Finset.singleton_nonempty z⟩

open Classical in
/-- The menu with the two payoffs `z` and `z'`. -/
noncomputable def twoMenu {X : Type u} (z z' : X) : Menu X :=
  ⟨{z, z'}, Finset.insert_nonempty z _⟩

theorem mem_oneMenu {X : Type u} {z x : X} : x ∈ (oneMenu z).1 ↔ x = z := Finset.mem_singleton

theorem mem_twoMenu {X : Type u} {z z' x : X} : x ∈ (twoMenu z z').1 ↔ x = z ∨ x = z' := by
  simp [twoMenu]

/-- The expected utility of a menu with two alternatives. -/
theorem surplus_twoMenu {X : Type u} (hν : Integrable id ν) (w : X → ℝ) {x y : X} (hxy : x ≠ y) :
    socialSurplus (iidShocks ν X) (fun e x => w x + e x) (twoMenu x y) =
      w y + ∫ t, t ∂ν + gain ν (w x - w y) := by
  classical
  refine Eq.trans ?_ (surplus_pair hν w hxy)
  congr 1

theorem act_oneMenu_ne {z₁ z z' : Z} (hz : z ≠ z') :
    act (n := 0) z₁ (oneMenu z) ≠ act (n := 0) z₁ (twoMenu z' z) := by
  intro he
  have h1 : z' ∈ (oneMenu z).1 := by
    have h2 : oneMenu z = twoMenu z' z := (act_injective he).2
    rw [h2]
    exact mem_twoMenu.2 (Or.inl rfl)
  exact hz (mem_oneMenu.1 h1).symm

/-- The probability of the smaller menu, for shocks that are multiplied by `c`. -/
theorem smaller_menu_prob [DecidableEq (Node Z 1)] (hν : Integrable id ν) {v : ℕ → Z → ℝ} {δ c : ℝ}
    (hc : 0 < c) {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep (ν.map fun t => c * t) v δ ρ) {z₁ z z' : Z}
    (hz : z ≠ z') :
    (ρ 1).P {act (n := 0) z₁ (oneMenu z), act (n := 0) z₁ (twoMenu z' z)}
        (act (n := 0) z₁ (oneMenu z)) =
      diffProb ν (-(δ * gain ν ((v 0 z' - v 0 z) / c))) := by
  have hi := integrable_scaled hν c
  rw [choice_pair (h 1) (act_oneMenu_ne hz), treeValue_act, treeValue_act, diffProb_scaled hc]
  have h1 := surplus_single (X := Node Z 0) hi (treeValue v δ
    (fun n => iidShocks (ν.map fun t => c * t) (Node Z n)) 0) z
  have h2 := surplus_twoMenu (X := Node Z 0) hi (treeValue v δ
    (fun n => iidShocks (ν.map fun t => c * t) (Node Z n)) 0) (x := z') (y := z) hz.symm
  have h3 : ∀ a b m g : ℝ, (a + δ * (b + m) - (a + δ * (b + m + c * g))) / c = -(δ * g) := by
    intro a b m g
    field_simp
    ring
  rw [gain_scaled hc] at h2
  refine congrArg (diffProb ν) (Eq.trans ?_
    (h3 (v 1 z₁) (v 0 z) (∫ t, t ∂ν.map fun t => c * t) (gain ν ((v 0 z' - v 0 z) / c))))
  exact congrArg₂ (fun s t => (v 1 z₁ + δ * s - (v 1 z₁ + δ * t)) / c) h1 h2

/-- **Proposition 12.5** (Strzalecki, p. 163; Frick, Iijima and Strzalecki, 2019). There are two
periods and i.i.d. shocks with full support, multiplied by `c`. In the last period the menu is
either `{z}` or `{z, z'}`, where the payoff of `z'` is higher. If the discount factor is positive,
then the probability of choosing the smaller menu strictly increases in `c`. -/
theorem proposition_12_5 [DecidableEq (Node Z 1)] (hν : Integrable id ν) (hf : FullSupport ν)
    {v : ℕ → Z → ℝ} {δ : ℝ} (hδ : 0 < δ) {ρ : ℝ → ∀ n, SCF (Node Z n)}
    (h : ∀ c : ℝ, 0 < c → IIDRep (ν.map fun t => c * t) v δ (ρ c)) (z₁ : Z) {z z' : Z}
    (hz : v 0 z < v 0 z') :
    StrictMonoOn (fun c => (ρ c 1).P {act (n := 0) z₁ (oneMenu z), act (n := 0) z₁ (twoMenu z' z)}
      (act (n := 0) z₁ (oneMenu z))) (Set.Ioi 0) := by
  intro c hc c' hc' hcc
  have hne : z ≠ z' := fun he => hz.ne (congrArg (v 0) he)
  simp only
  rw [smaller_menu_prob hν hc (h c hc) hne, smaller_menu_prob hν hc' (h c' hc') hne]
  refine hf.diffProb_strictMono (neg_lt_neg (mul_lt_mul_of_pos_left ?_ hδ))
  exact gain_strictMono hν hf (div_lt_div_of_pos_left (sub_pos.2 hz) hc hcc)

/-- **Proposition 12.5 fails for the discount factor zero**: then the probability is one half for
every scale of the shocks. -/
theorem proposition_12_5_delta_zero_false [DecidableEq (Node Z 1)] {v : ℕ → Z → ℝ} {c : ℝ}
    {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep (ν.map fun t => c * t) v 0 ρ) {z₁ z z' : Z}
    (hz : z ≠ z') :
    (ρ 1).P {act (n := 0) z₁ (oneMenu z), act (n := 0) z₁ (twoMenu z' z)}
      (act (n := 0) z₁ (oneMenu z)) = 1 / 2 := by
  have hne := act_oneMenu_ne (z₁ := z₁) hz
  have h1 := choice_pair (h 1) hne
  have h2 := choice_pair (h 1) hne.symm
  have h3 := (ρ 1).pair_add hne
  rw [Finset.pair_comm] at h2
  simp only [treeValue_act, zero_mul, sub_self] at h1 h2
  linarith

/-- **Proposition 12.5 fails for shocks with bounded support**: for uniform shocks on `[0, 1]` and
payoffs zero and ten the smaller menu is chosen with probability zero for the scales one and two of
the shocks. -/
theorem proposition_12_5_bounded_false :
    letI := isProbabilityMeasure_uniformLaw
    ∃ (v : ℕ → Bool → ℝ) (ρ : ℝ → ∀ n, SCF (Node Bool n)), v 0 false < v 0 true ∧
      (∀ c : ℝ, 0 < c → IIDRep (uniformLaw.map fun t => c * t) v 1 (ρ c)) ∧
      ∀ _ : DecidableEq (Node Bool 1), ∀ c : ℝ, c = 1 ∨ c = 2 →
        (ρ c 1).P {act (n := 0) false (oneMenu false), act (n := 0) false (twoMenu true false)}
          (act (n := 0) false (oneMenu false)) = 0 := by
  classical
  have h0 := isProbabilityMeasure_uniformLaw
  have ha := nullSingletonClass_uniformLaw
  let v : ℕ → Bool → ℝ := fun _ b => if b then 10 else 0
  have hex : ∀ c : ℝ, ∃ ρ : ∀ n, SCF (Node Bool n),
      0 < c → IIDRep (uniformLaw.map fun t => c * t) v 1 ρ := by
    intro c
    by_cases hc : 0 < c
    · have hb : NullSingletonClass (uniformLaw.map fun t => c * t) := by
        refine ⟨fun s => ?_⟩
        rw [Measure.map_apply (measurable_const_mul c) (measurableSet_singleton s)]
        have h1 : (fun t => c * t) ⁻¹' {s} = {s / c} := by
          ext t
          simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_div_iff hc.ne', mul_comm c]
        rw [h1]
        exact measure_singleton _
      obtain ⟨ρ, hρ⟩ := exists_iidRep (uniformLaw.map fun t => c * t) v 1
      exact ⟨ρ, fun _ => hρ⟩
    · obtain ⟨ρ, -⟩ := exists_iidRep uniformLaw v 1
      exact ⟨ρ, fun hc' => absurd hc' hc⟩
  choose ρ hρ using hex
  refine ⟨v, ρ, by simp [v], hρ, fun _ c hc => ?_⟩
  have hc0 : 0 < c := by
    rcases hc with rfl | rfl
    · exact one_pos
    · exact two_pos
  have hd : 5 ≤ (v 0 true - v 0 false) / c := by
    rcases hc with rfl | rfl <;> norm_num [v]
  rw [smaller_menu_prob integrable_uniformLaw hc0 (hρ c hc0) Bool.false_ne_true,
    gain_uniform_of_one_le (by linarith)]
  exact diffProb_uniform_of_lt (by linarith)

/-! ### Proposition 12.6 -/

/-- Packing early: in period 2 the agent chooses between the menus `{g}` and `{r}` (Strzalecki,
p. 164). Here `z₁` and `z₂` are the payoffs before the trip. -/
noncomputable def early (z₁ z₂ g r : Z) : Node Z 2 :=
  act z₁ (twoMenu (act (n := 0) z₂ (oneMenu g)) (act (n := 0) z₂ (oneMenu r)))

/-- Packing late: in period 2 the only menu is `{g, r}` (Strzalecki, p. 164). -/
noncomputable def late (z₁ z₂ g r : Z) : Node Z 2 :=
  act z₁ (oneMenu (act (n := 0) z₂ (twoMenu g r)))

theorem act_oneMenu_injective {z₂ g r : Z} (hgr : g ≠ r) :
    act (n := 0) z₂ (oneMenu g) ≠ act (n := 0) z₂ (oneMenu r) := by
  intro he
  have h1 : g ∈ (oneMenu r).1 := by
    have h2 : oneMenu g = oneMenu r := (act_injective he).2
    rw [← h2]
    exact mem_oneMenu.2 rfl
  exact hgr (mem_oneMenu.1 h1)

theorem early_ne_late {z₁ z₂ g r : Z} (hgr : g ≠ r) :
    early z₁ z₂ g r ≠ late z₁ z₂ g r := by
  intro he
  have h1 : act (n := 0) z₂ (oneMenu g) ∈ (oneMenu (act (n := 0) z₂ (twoMenu g r))).1 := by
    have h2 : twoMenu (act (n := 0) z₂ (oneMenu g)) (act (n := 0) z₂ (oneMenu r)) =
      oneMenu (act (n := 0) z₂ (twoMenu g r)) := (act_injective he).2
    rw [← h2]
    exact mem_twoMenu.2 (Or.inl rfl)
  have h3 := act_oneMenu_ne (z₁ := z₂) hgr
  have h4 := mem_oneMenu.1 h1
  have h5 : oneMenu g = twoMenu g r := (act_injective h4).2
  have h6 : r ∈ (oneMenu g).1 := by
    rw [h5]
    exact mem_twoMenu.2 (Or.inr rfl)
  exact hgr (mem_oneMenu.1 h6).symm

/-- **The utilities of packing early and late.** The first two periods have the payoffs `z₁`, `z₂`;
`m` is the mean of a shock and `d` the difference of the payoffs of the two objects. -/
theorem early_late_value (hν : Integrable id ν) (v : ℕ → Z → ℝ) (δ : ℝ)
    (z₁ z₂ : Z) {g r : Z} (hgr : g ≠ r) :
    treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (early z₁ z₂ g r) =
        v 2 z₁ + δ * (v 1 z₂ + δ * (v 0 r + ∫ t, t ∂ν) + ∫ t, t ∂ν +
          gain ν (δ * (v 0 g - v 0 r))) ∧
      treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (late z₁ z₂ g r) =
        v 2 z₁ + δ * (v 1 z₂ + δ * (v 0 r + ∫ t, t ∂ν + gain ν (v 0 g - v 0 r)) + ∫ t, t ∂ν) := by
  have h1 : ∀ x : Z, treeValue v δ (fun n => iidShocks ν (Node Z n)) 1
      (act (n := 0) z₂ (oneMenu x)) = v 1 z₂ + δ * (v 0 x + ∫ t, t ∂ν) := fun x =>
    congrArg (fun s => v 1 z₂ + δ * s) (surplus_single (X := Node Z 0) hν
      (treeValue v δ (fun n => iidShocks ν (Node Z n)) 0) x)
  have h2 : treeValue v δ (fun n => iidShocks ν (Node Z n)) 1
      (act (n := 0) z₂ (twoMenu g r)) =
        v 1 z₂ + δ * (v 0 r + ∫ t, t ∂ν + gain ν (v 0 g - v 0 r)) :=
    congrArg (fun s => v 1 z₂ + δ * s) (surplus_twoMenu (X := Node Z 0) hν
      (treeValue v δ (fun n => iidShocks ν (Node Z n)) 0) (x := g) (y := r) hgr)
  constructor
  · rw [early, treeValue_act, surplus_twoMenu hν _ (act_oneMenu_injective hgr), h1, h1]
    congr 4
    ring
  · rw [late, treeValue_act, oneMenu, surplus_single hν, h2]

/-- The probability of packing early, for shocks that are multiplied by `c`. -/
theorem early_prob [DecidableEq (Node Z 2)] (hν : Integrable id ν)
    {v : ℕ → Z → ℝ} {δ c : ℝ} (hc : 0 < c) {ρ : ∀ n, SCF (Node Z n)}
    (h : IIDRep (ν.map fun t => c * t) v δ ρ) {z₁ z₂ g r : Z} (hgr : g ≠ r) :
    (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) =
      diffProb ν (δ * (gain ν (δ * ((v 0 g - v 0 r) / c)) -
        δ * gain ν ((v 0 g - v 0 r) / c))) := by
  obtain ⟨h1, h2⟩ := early_late_value (integrable_scaled hν c) v δ z₁ z₂ hgr
  rw [choice_pair (h 2) (early_ne_late hgr), h1, h2, diffProb_scaled hc, gain_scaled hc,
    gain_scaled hc]
  congr 1
  rw [mul_div_assoc]
  field_simp
  ring

/-- **Early decisions bring the largest shock forward** (Strzalecki, p. 165): for a discount factor
below one the discounted option value is smaller. -/
theorem gain_discount_pos (hν : Integrable id ν) (hu : UnboundedSupport ν) {δ : ℝ}
    (h1 : δ < 1) (d : ℝ) : 0 < gain ν (δ * d) - δ * gain ν d := by
  have key : ∀ d : ℝ, d ≤ 0 → 0 < gain ν (δ * d) - δ * gain ν d := by
    intro d hd
    have h2 : gain ν d ≤ gain ν (δ * d) := gain_mono hν (by
      linarith [mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.2 h1.le)])
    have h3 := mul_lt_mul_of_pos_right h1 (gain_pos hν hu d)
    linarith
  rcases le_total d 0 with hd | hd
  · exact key d hd
  · have h2 := key (-d) (neg_nonpos.2 hd)
    rw [mul_neg, gain_neg hν, gain_neg hν] at h2
    linarith

/-- With full support the effect becomes strictly smaller if the payoffs differ more. -/
theorem gain_discount_strictAnti (hν : Integrable id ν) (hf : FullSupport ν) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ < 1) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    gain ν (δ * t) - δ * gain ν t < gain ν (δ * s) - δ * gain ν s := by
  have hc := gain_strictConvexOn hν hf
  have ht : 0 < t := hs.trans hst
  have e1 : δ * s < δ * t := mul_lt_mul_of_pos_left hst h0
  have e2 : δ * s < s := mul_lt_of_lt_one_left hs h1
  have e3 : δ * t < t := mul_lt_of_lt_one_left ht h1
  have h2 := hc.secant_strict_mono (Set.mem_univ (δ * s)) (Set.mem_univ (δ * t)) (Set.mem_univ t)
    e1.ne' (e1.trans e3).ne' e3
  have h3 := hc.secant_strict_mono (Set.mem_univ t) (Set.mem_univ (δ * s)) (Set.mem_univ s)
    (e1.trans e3).ne hst.ne e2
  have h4 : (gain ν (δ * s) - gain ν t) / (δ * s - t) =
      (gain ν t - gain ν (δ * s)) / (t - δ * s) := by
    rw [← neg_sub (gain ν t), ← neg_sub t, neg_div_neg_eq]
  have h5 : (gain ν s - gain ν t) / (s - t) = (gain ν t - gain ν s) / (t - s) := by
    rw [← neg_sub (gain ν t), ← neg_sub t, neg_div_neg_eq]
  rw [h4, h5] at h3
  have h6 := h2.trans h3
  rw [← mul_sub, div_lt_div_iff₀ (mul_pos h0 (sub_pos.2 hst)) (sub_pos.2 hst)] at h6
  have h7 : 0 < t - s := sub_pos.2 hst
  have h8 : gain ν (δ * t) - gain ν (δ * s) < δ * (gain ν t - gain ν s) := by
    refine lt_of_mul_lt_mul_right (a := t - s) ?_ h7.le
    linarith
  linarith

/-- **Proposition 12.6, the i.i.d. agent decides early** (Strzalecki, p. 165; Fudenberg and
Strzalecki, 2015; Frick, Iijima and Strzalecki, 2019): for shocks with a mean and unbounded support,
and a discount factor strictly between zero and one, the probability of packing early is strictly
between one half and one. -/
theorem proposition_12_6 [DecidableEq (Node Z 2)] (hν : Integrable id ν)
    (hu : UnboundedSupport ν) {v : ℕ → Z → ℝ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {ρ : ∀ n, SCF (Node Z n)} (h : IIDRep ν v δ ρ) (z₁ z₂ : Z) {g r : Z} (hgr : g ≠ r) :
    1 / 2 < (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) ∧
      (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) < 1 := by
  have hne := early_ne_late (z₁ := z₁) (z₂ := z₂) hgr
  obtain ⟨e1, e2⟩ := early_late_value hν v δ z₁ z₂ hgr
  constructor
  · refine (half_lt_choice_pair (h 2) hne).2 ?_
    rw [e1, e2]
    have h2 := mul_pos h0 (gain_discount_pos hν hu h1 (v 0 g - v 0 r))
    linarith
  · have h2 := (ρ 2).pair_add hne
    have h3 := choice_pair (h 2) hne.symm
    have h4 := hu.diffProb_pos (treeValue v δ (fun n => iidShocks ν (Node Z n)) 2
      (late z₁ z₂ g r) - treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (early z₁ z₂ g r))
    rw [← h3, Finset.pair_comm] at h4
    linarith

/-- **Proposition 12.6, larger shocks lead to earlier decisions** (Strzalecki, p. 165; Frick, Iijima
and Strzalecki, 2019): if the payoffs of the two objects differ and the shocks have full support,
then the probability of packing early strictly increases in the scale `c` of the shocks. -/
theorem proposition_12_6_scale [DecidableEq (Node Z 2)]
    (hν : Integrable id ν) (hf : FullSupport ν) {v : ℕ → Z → ℝ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {ρ : ℝ → ∀ n, SCF (Node Z n)}
    (h : ∀ c : ℝ, 0 < c → IIDRep (ν.map fun t => c * t) v δ (ρ c)) (z₁ z₂ : Z) {g r : Z}
    (hgr : v 0 g ≠ v 0 r) :
    StrictMonoOn (fun c => (ρ c 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r))
      (Set.Ioi 0) := by
  intro c hc c' hc' hcc
  have hne : g ≠ r := fun he => hgr (congrArg (v 0) he)
  simp only
  rw [early_prob hν hc (h c hc) hne, early_prob hν hc' (h c' hc') hne]
  refine hf.diffProb_strictMono (mul_lt_mul_of_pos_left ?_ h0)
  have key : ∀ d : ℝ, 0 < d → gain ν (δ * (d / c)) - δ * gain ν (d / c) <
      gain ν (δ * (d / c')) - δ * gain ν (d / c') := fun d hd =>
    gain_discount_strictAnti hν hf h0 h1 (div_pos hd hc') (div_lt_div_of_pos_left hd hc hcc)
  rcases lt_or_gt_of_ne (sub_ne_zero.2 hgr) with hd | hd
  · have h2 := key _ (neg_pos.2 hd)
    rw [neg_div, neg_div, mul_neg, mul_neg, gain_neg hν, gain_neg hν, gain_neg hν,
      gain_neg hν] at h2
    linarith
  · exact key _ hd

/-- **Ties in Proposition 12.6** (Strzalecki, p. 165): if the two objects have the same payoff, then
the probability of packing early does not depend on the scale of the shocks. -/
theorem proposition_12_6_ties [DecidableEq (Node Z 2)]
    (hν : Integrable id ν) {v : ℕ → Z → ℝ} {δ c : ℝ} (hc : 0 < c) {ρ : ∀ n, SCF (Node Z n)}
    (h : IIDRep (ν.map fun t => c * t) v δ ρ) {z₁ z₂ g r : Z} (hgr : g ≠ r)
    (hv : v 0 g = v 0 r) :
    (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) =
      diffProb ν (δ * ((1 - δ) * gain ν 0)) := by
  rw [early_prob hν hc h hgr, hv, sub_self, zero_div, mul_zero]
  congr 1
  ring

/-- **Proposition 12.6 fails for the discount factor zero** (and one half is also the probability
for the discount factor one). -/
theorem proposition_12_6_boundary [DecidableEq (Node Z 2)]
    (hν : Integrable id ν) {v : ℕ → Z → ℝ} {δ : ℝ} (hδ : δ = 0 ∨ δ = 1) {ρ : ∀ n, SCF (Node Z n)}
    (h : IIDRep ν v δ ρ) (z₁ z₂ : Z) {g r : Z} (hgr : g ≠ r) :
    (ρ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) = 1 / 2 := by
  have hne := early_ne_late (z₁ := z₁) (z₂ := z₂) hgr
  obtain ⟨e1, e2⟩ := early_late_value hν v δ z₁ z₂ hgr
  have h1 := choice_pair (h 2) hne
  have h2 := choice_pair (h 2) hne.symm
  have h3 := (ρ 2).pair_add hne
  have h4 : treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (early z₁ z₂ g r) =
      treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (late z₁ z₂ g r) := by
    rw [e1, e2]
    rcases hδ with rfl | rfl
    · ring
    · simp only [one_mul]
      ring
  rw [Finset.pair_comm] at h2
  rw [h4, sub_self] at h1 h2
  linarith

/-- **Proposition 12.6 fails for shocks with bounded support**: for uniform shocks on `[0, 1]`, the
discount factor one half, and payoffs zero and ten, the probability of packing early is one half. -/
theorem proposition_12_6_bounded_false :
    letI := isProbabilityMeasure_uniformLaw
    ∃ (v : ℕ → Bool → ℝ) (ρ : ∀ n, SCF (Node Bool n)), IIDRep uniformLaw v (1 / 2) ρ ∧
      ∀ _ : DecidableEq (Node Bool 2),
        (ρ 2).P {early false false true false, late false false true false}
          (early false false true false) = 1 / 2 := by
  have h0 := isProbabilityMeasure_uniformLaw
  have ha := nullSingletonClass_uniformLaw
  let v : ℕ → Bool → ℝ := fun _ b => if b then 10 else 0
  obtain ⟨ρ, hρ⟩ := exists_iidRep uniformLaw v (1 / 2)
  refine ⟨v, ρ, hρ, fun _ => ?_⟩
  have hgr : true ≠ false := Bool.false_ne_true.symm
  have hne := early_ne_late (z₁ := false) (z₂ := false) hgr
  obtain ⟨e1, e2⟩ := early_late_value integrable_uniformLaw v (1 / 2) false false hgr
  have h1 := choice_pair (hρ 2) hne
  have h2 := choice_pair (hρ 2) hne.symm
  have h3 := (ρ 2).pair_add hne
  have hd : v 0 true - v 0 false = 10 := by norm_num [v]
  rw [hd] at e1 e2
  rw [gain_uniform_of_one_le (by norm_num)] at e1 e2
  rw [Finset.pair_comm] at h2
  rw [e1, e2] at h1 h2
  ring_nf at h1 h2 h3 ⊢
  linarith

/-- **The computation on p. 165** (Strzalecki): if both objects have the payoff `v`, the payoffs
before the trip are zero, and the shocks have mean zero, then late packing has the value
`δ² v + δ² E max(ε(g), ε(r))` and early packing the value `δ² v + δ E max(ε(g), ε(r))`, which is at
least as large. -/
theorem claim_12_6_early_max (hν : Integrable id ν)
    (hm : ∫ t, t ∂ν = 0) {v : ℕ → Z → ℝ} {δ a : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {z₁ z₂ g r : Z}
    (hgr : g ≠ r) (hz₁ : v 2 z₁ = 0) (hz₂ : v 1 z₂ = 0) (hg : v 0 g = a) (hr : v 0 r = a) :
    let M := socialSurplus (iidShocks ν Z) (fun e x => 0 + e x) (twoMenu g r)
    treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (late z₁ z₂ g r) = δ ^ 2 * a + δ ^ 2 * M ∧
      treeValue v δ (fun n => iidShocks ν (Node Z n)) 2 (early z₁ z₂ g r) = δ ^ 2 * a + δ * M ∧
      δ ^ 2 * a + δ ^ 2 * M ≤ δ ^ 2 * a + δ * M := by
  obtain ⟨e1, e2⟩ := early_late_value hν v δ z₁ z₂ hgr
  have h2 : socialSurplus (iidShocks ν Z) (fun e x => 0 + e x) (twoMenu g r) = gain ν 0 := by
    refine (surplus_twoMenu hν (fun _ => 0) hgr).trans ?_
    rw [hm, sub_self]
    ring
  intro M
  have h3 : 0 ≤ M := by
    simp only [M, h2]
    exact gain_nonneg ν 0
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, hz₁, hz₂, hg, hr, hm, sub_self]
    simp only [M, h2]
    ring
  · rw [e1, hz₁, hz₂, hg, hr, hm, sub_self, mul_zero]
    simp only [M, h2]
    ring
  · have h4 : δ ^ 2 ≤ δ := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h4 h3]

/-- **The agent of Chapter 8 decides late** (Strzalecki, pp. 164-165): if the utilities `g`, `r` of
the two objects are random and the agent learns `m₁` in period 1 and `m₂` in period 2, then the
value of choosing with the full information is at least as large as the value of choosing in period
2. This holds by the conditional Jensen inequality. -/
theorem claim_12_6_late_preferred {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω} (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    {g r : Ω → ℝ} (hg : Integrable g P) (hr : Integrable r P) :
    P[fun ω => max ((P[g|m₂]) ω) ((P[r|m₂]) ω)|m₁] ≤ᵐ[P] P[fun ω => max (g ω) (r ω)|m₁] := by
  have hM : Integrable (fun ω => max (g ω) (r ω)) P := hg.sup hr
  have h1 : P[g|m₂] ≤ᵐ[P] P[fun ω => max (g ω) (r ω)|m₂] :=
    condExp_mono hg hM (Filter.Eventually.of_forall fun ω => le_max_left _ _)
  have h2 : P[r|m₂] ≤ᵐ[P] P[fun ω => max (g ω) (r ω)|m₂] :=
    condExp_mono hr hM (Filter.Eventually.of_forall fun ω => le_max_right _ _)
  have h3 : (fun ω => max ((P[g|m₂]) ω) ((P[r|m₂]) ω)) ≤ᵐ[P]
      P[fun ω => max (g ω) (r ω)|m₂] := by
    filter_upwards [h1, h2] with ω h4 h5
    exact max_le h4 h5
  exact (condExp_mono (integrable_condExp.sup integrable_condExp) integrable_condExp h3).trans
    (condExp_condExp_of_le h₁₂ h₂).le

/-- **The agent of Chapter 8 is indifferent if the forecast is perfect** (Strzalecki, p. 165): if
the utilities are known in period 2, then the two values are equal. -/
theorem claim_12_6_perfect_forecast {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω} (h₂ : m₂ ≤ m₀)
    {g r : Ω → ℝ} (hg : Integrable g P) (hr : Integrable r P) (hg' : StronglyMeasurable[m₂] g)
    (hr' : StronglyMeasurable[m₂] r) :
    P[fun ω => max ((P[g|m₂]) ω) ((P[r|m₂]) ω)|m₁] = P[fun ω => max (g ω) (r ω)|m₁] := by
  rw [condExp_of_stronglyMeasurable h₂ hg' hg, condExp_of_stronglyMeasurable h₂ hr' hr]

/-! ### Permanent unobserved heterogeneity -/

/-- The average of a measurable function with values strictly between `a` and `b` is strictly
between `a` and `b`. -/
theorem average_mem_Ioo {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    {f : Θ → ℝ} (hf : Measurable f) {a b : ℝ} (h : ∀ θ, a < f θ ∧ f θ < b) :
    a < ∫ θ, f θ ∂π₀ ∧ ∫ θ, f θ ∂π₀ < b := by
  have hi : Integrable f π₀ := by
    refine Integrable.mono' (integrable_const (max |a| |b|)) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    exact abs_le_max_abs_abs (h θ).1.le (h θ).2.le
  have hu : π₀ Set.univ ≠ 0 := by
    rw [measure_univ]
    exact one_ne_zero
  have key : ∀ g : Θ → ℝ, Integrable g π₀ → (∀ θ, 0 < g θ) → 0 < ∫ θ, g θ ∂π₀ := by
    intro g hg hpos
    refine (integral_pos_iff_support_of_nonneg (fun θ => (hpos θ).le) hg).2 ?_
    have h1 : Function.support g = Set.univ := Set.eq_univ_of_forall fun θ => (hpos θ).ne'
    rw [h1]
    exact hu.bot_lt
  have h1 := key (fun θ => f θ - a) (hi.sub (integrable_const a)) fun θ => sub_pos.2 (h θ).1
  have h2 := key (fun θ => b - f θ) ((integrable_const b).sub hi) fun θ => sub_pos.2 (h θ).2
  rw [integral_sub hi (integrable_const a), integral_const, probReal_univ, one_smul] at h1
  rw [integral_sub (integrable_const b) hi, integral_const, probReal_univ, one_smul] at h2
  exact ⟨sub_pos.1 h1, sub_pos.1 h2⟩

/-- **Mixtures inherit Weak Preference for Flexibility** (Strzalecki, p. 163): the axiom holds if
every type `θ` of the agent satisfies it, where the type is permanent and not observed. -/
theorem claim_12_6_mixture_flexibility {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] {ρ : Θ → ∀ n, SCF (Node Z n)} {τ : ∀ n, SCF (Node Z n)}
    (hm : ∀ n A x, Measurable fun θ => (ρ θ n).P A x)
    (hτ : ∀ n A x, (τ n).P A x = ∫ θ, (ρ θ n).P A x ∂π₀)
    (h : ∀ θ, WeakPreferenceForFlexibility (ρ θ)) : WeakPreferenceForFlexibility τ := by
  intro n z A B hAB C hC
  rw [hτ]
  exact average_mem_Ioo π₀ (hm _ _ _) fun θ => h θ n z A B hAB C hC

/-- **Mixtures inherit the effects of the scale of the shocks** (Strzalecki, p. 163): let `f θ c` be
a choice probability of type `θ` if the shocks are multiplied by `c`. If it strictly increases in
`c` for all types, as in Propositions 12.5 and 12.6, then so does the choice probability of the
mixture. -/
theorem claim_12_6_mixture_scale {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] {f : Θ → ℝ → ℝ} (hm : ∀ c, Measurable fun θ => f θ c)
    (h01 : ∀ θ c, 0 ≤ f θ c ∧ f θ c ≤ 1) (h : ∀ θ, StrictMonoOn (f θ) (Set.Ioi 0)) :
    StrictMonoOn (fun c => ∫ θ, f θ c ∂π₀) (Set.Ioi 0) := by
  intro c hc c' hc' hcc
  have hi : ∀ c, Integrable (fun θ => f θ c) π₀ := fun c =>
    Integrable.mono' (integrable_const 1) (hm c).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h01 θ c).1]
        exact (h01 θ c).2)
  have hd : Measurable fun θ => f θ c' - f θ c := (hm c').sub (hm c)
  have h1 := average_mem_Ioo π₀ hd (a := 0) (b := 2) fun θ =>
    ⟨sub_pos.2 (h θ hc hc' hcc), by linarith [(h01 θ c).1, (h01 θ c').2]⟩
  have h2 := h1.1
  rw [integral_sub (hi c') (hi c)] at h2
  exact sub_pos.1 h2

/-- **Mixtures inherit the preference for early decisions** (Strzalecki, p. 163): Proposition 12.6
holds if every type has an i.i.d. representation; payoffs, discount factors and the distributions of
the shocks may depend on the type. -/
theorem claim_12_6_mixture_early [DecidableEq (Node Z 2)] {Θ : Type*}
    [MeasurableSpace Θ] (π₀ : Measure Θ) [IsProbabilityMeasure π₀] {κ : Θ → Measure ℝ}
    [∀ θ, IsProbabilityMeasure (κ θ)] (hκ : ∀ θ, Integrable id (κ θ))
    (hu : ∀ θ, UnboundedSupport (κ θ)) {v : Θ → ℕ → Z → ℝ} {δ : Θ → ℝ}
    (hδ : ∀ θ, 0 < δ θ ∧ δ θ < 1) {ρ : Θ → ∀ n, SCF (Node Z n)} {τ : ∀ n, SCF (Node Z n)}
    (h : ∀ θ, IIDRep (κ θ) (v θ) (δ θ) (ρ θ)) (hm : ∀ n A x, Measurable fun θ => (ρ θ n).P A x)
    (hτ : ∀ n A x, (τ n).P A x = ∫ θ, (ρ θ n).P A x ∂π₀) (z₁ z₂ : Z) {g r : Z} (hgr : g ≠ r) :
    1 / 2 < (τ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) ∧
      (τ 2).P {early z₁ z₂ g r, late z₁ z₂ g r} (early z₁ z₂ g r) < 1 := by
  rw [hτ]
  exact average_mem_Ioo π₀ (hm _ _ _) fun θ =>
    proposition_12_6 (hκ θ) (hu θ) (hδ θ).1 (hδ θ).2 (h θ) z₁ z₂ hgr

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Panel data with permanent unobserved heterogeneity

Strzalecki, *Stochastic Choice Theory*, Section 12.1 (p. 157): the shocks are `α(x) + η_t(x)`, where
`α` is permanent and the `η_t` are independent over time and of `α`.

* `claim_12_1_spurious_dependence`: past choices seem to influence future choices, although they
  only carry information about `α`.
* `claim_12_1_conditional_logit`: the core of the argument of Chamberlain (1984) for two periods and
  two alternatives. The full identification results of Chamberlain (1984, 2010) and Manski (1987)
  are only cited in the book.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-- The probability that a type with the permanent utilities `a` chooses `x` from `A` in a period
with the deterministic utilities `v`, if `κ` is the distribution of the transitory shocks. -/
noncomputable def typeChoice (κ : Measure (X → ℝ)) (v : X → ℝ) (A : Finset X) (x : X)
    (a : X → ℝ) : ℝ := κ.real (argmaxEvent (fun e y => v y + (a y + e y)) A x)

/-- The event that `x` is chosen is measurable in the type and the transitory shocks. -/
theorem measurableSet_typeEvent (v : X → ℝ) (A : Finset X) (x : X) :
    MeasurableSet {q : (X → ℝ) × (X → ℝ) | ∀ y ∈ A, v y + (q.1 y + q.2 y) ≤
      v x + (q.1 x + q.2 x)} := by
  have h1 : Measurable fun q : (X → ℝ) × (X → ℝ) => fun y => v y + (q.1 y + q.2 y) := by fun_prop
  exact h1 (measurableSet_utilityEvent A x)

theorem measurable_typeChoice (κ : Measure (X → ℝ)) [IsProbabilityMeasure κ] (v : X → ℝ)
    (A : Finset X) (x : X) : Measurable (typeChoice κ v A x) :=
  (measurable_measure_prodMk_left (measurableSet_typeEvent v A x)).ennreal_toReal

/-- **Past choices seem to influence future choices** (Strzalecki, p. 157): let the shocks be
`α(x) + η_t(x)`, where `α` has the distribution `μ`, and `η₁`, `η₂` have the distribution `κ` and
`α, η₁, η₂` are independent. The probability that `x` is chosen from `A` in both periods is the
average of the squared choice probabilities of the types, so it is at least as large as the square
of the probability of `x` in one period, with equality iff all types choose `x` with the same
probability. -/
theorem claim_12_1_spurious_dependence (μ κ : Measure (X → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure κ] (v : X → ℝ) (A : Finset X) (x : X) :
    let U : Fin 2 → (X → ℝ) × (X → ℝ) × (X → ℝ) → X → ℝ := fun t ω y =>
      v y + (ω.1 y + if t = 0 then ω.2.1 y else ω.2.2 y)
    let P := μ.prod (κ.prod κ)
    let p := typeChoice κ v A x
    (∀ t, P.real (argmaxEvent (U t) A x) = ∫ a, p a ∂μ) ∧
      P.real (argmaxEvent (U 0) A x ∩ argmaxEvent (U 1) A x) = ∫ a, p a ^ 2 ∂μ ∧
      (∫ a, p a ∂μ) ^ 2 ≤ ∫ a, p a ^ 2 ∂μ ∧
      ((∫ a, p a ∂μ) ^ 2 = ∫ a, p a ^ 2 ∂μ ↔ ∀ᵐ a ∂μ, p a = ∫ b, p b ∂μ) := by
  intro U P p
  have hpm : Measurable p := measurable_typeChoice κ v A x
  have hp0 : ∀ a, 0 ≤ p a := fun a => measureReal_nonneg
  have hp1 : ∀ a, p a ≤ 1 := fun a => measureReal_le_one
  have hpi : Integrable p μ := Integrable.mono' (integrable_const 1) hpm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp0 a)]
      exact hp1 a)
  have hpi2 : Integrable (fun a => p a ^ 2) μ :=
    Integrable.mono' (integrable_const 1) (hpm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hp0 a) (hp1 a))
  have hU : ∀ t, Measurable (U t) := by
    intro t
    refine measurable_pi_iff.2 fun y => ?_
    refine measurable_const.add (Measurable.add (by fun_prop) ?_)
    split_ifs
    · fun_prop
    · fun_prop
  have hE : ∀ t, MeasurableSet (argmaxEvent (U t) A x) := fun t =>
    measurableSet_argmaxEvent (hU t) A x
  let S : (X → ℝ) → Set (X → ℝ) := fun a => argmaxEvent (fun e y => v y + (a y + e y)) A x
  have hS : ∀ a, κ (S a) = ENNReal.ofReal (p a) := fun a => (ofReal_measureReal).symm
  have hs0 : ∀ a, Prod.mk a ⁻¹' argmaxEvent (U 0) A x = S a ×ˢ Set.univ := by
    intro a
    ext q
    simp [argmaxEvent, U, S]
  have hs1 : ∀ a, Prod.mk a ⁻¹' argmaxEvent (U 1) A x = Set.univ ×ˢ S a := by
    intro a
    ext q
    simp [argmaxEvent, U, S]
  have hlin : ∀ f : (X → ℝ) → ℝ, Integrable f μ → (∀ a, 0 ≤ f a) →
      (∫⁻ a, ENNReal.ofReal (f a) ∂μ).toReal = ∫ a, f a ∂μ := fun f hf h0 =>
    (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
      hf.aestronglyMeasurable).symm
  have hvar : ∫ a, (p a - ∫ b, p b ∂μ) ^ 2 ∂μ = ∫ a, p a ^ 2 ∂μ - (∫ a, p a ∂μ) ^ 2 := by
    have h1 : ∀ a, (p a - ∫ b, p b ∂μ) ^ 2 =
        p a ^ 2 - (2 * (∫ b, p b ∂μ) * p a - (∫ b, p b ∂μ) ^ 2) := fun a => by ring
    have h2 : Integrable (fun a => 2 * (∫ b, p b ∂μ) * p a - (∫ b, p b ∂μ) ^ 2) μ :=
      (hpi.const_mul _).sub (integrable_const _)
    simp only [h1]
    rw [integral_sub hpi2 h2,
      integral_sub (hpi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  have hvi : Integrable (fun a => (p a - ∫ b, p b ∂μ) ^ 2) μ := by
    have h1 : ∀ a, (p a - ∫ b, p b ∂μ) ^ 2 =
        p a ^ 2 - (2 * (∫ b, p b ∂μ) * p a - (∫ b, p b ∂μ) ^ 2) := fun a => by ring
    simp only [h1]
    exact hpi2.sub ((hpi.const_mul _).sub (integrable_const _))
  refine ⟨fun t => ?_, ?_, ?_, ?_⟩
  · rw [measureReal_def, Measure.prod_apply (hE t), ← hlin p hpi hp0]
    congr 1
    refine lintegral_congr fun a => ?_
    rcases Fin.exists_fin_two.1 ⟨t, rfl⟩ with h | h
    · rw [h, hs0, Measure.prod_prod, measure_univ, mul_one, hS]
    · rw [h, hs1, Measure.prod_prod, measure_univ, one_mul, hS]
  · rw [measureReal_def, Measure.prod_apply ((hE 0).inter (hE 1)),
      ← hlin _ hpi2 fun a => sq_nonneg _]
    congr 1
    refine lintegral_congr fun a => ?_
    rw [Set.preimage_inter, hs0, hs1, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
      Measure.prod_prod, hS, ← ENNReal.ofReal_mul (hp0 a), sq]
  · have h1 : 0 ≤ ∫ a, (p a - ∫ b, p b ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [hvar] at h1
    exact sub_nonneg.1 h1
  · have h2 := integral_eq_zero_iff_of_nonneg (μ := μ)
      (f := fun a => (p a - ∫ b, p b ∂μ) ^ 2) (fun _ => sq_nonneg _) hvi
    rw [hvar, sub_eq_zero] at h2
    rw [eq_comm, h2]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun a => ?_)
    simp only [Pi.zero_apply]
    rw [sq_eq_zero_iff, sub_eq_zero]

/-- **The conditional logit argument** (Strzalecki, p. 157; Chamberlain, 1984) for two periods and
two alternatives: with TIEV shocks a type `a` chooses the second alternative in period `t` with
probability `σ(a + u_t)`, where `u_t` is the part of the utility difference that depends on the
attributes. For every distribution `μ` of the types, the probabilities of the two sequences with
exactly one choice of the second alternative determine the difference `u₁ - u₂`; so the linear
coefficients of the attributes are identified without a restriction on `μ`. -/
theorem claim_12_1_conditional_logit (μ : Measure ℝ) [IsProbabilityMeasure μ] (u₁ u₂ : ℝ) :
    let q₁₀ := ∫ a, Real.sigmoid (a + u₁) * (1 - Real.sigmoid (a + u₂)) ∂μ
    let q₀₁ := ∫ a, (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂) ∂μ
    0 < q₁₀ ∧ 0 < q₀₁ ∧ q₁₀ / (q₁₀ + q₀₁) = Real.sigmoid (u₁ - u₂) ∧
      u₁ - u₂ = Real.log (q₁₀ / q₀₁) := by
  intro q₁₀ q₀₁
  have hodds : ∀ s, Real.sigmoid s = Real.exp s * (1 - Real.sigmoid s) := by
    intro s
    have h1 : 0 < 1 + Real.exp (-s) := by positivity
    rw [Real.sigmoid_def, Real.exp_neg]
    have h2 := Real.exp_pos s
    field_simp
    ring
  have h1 : ∀ a, Real.sigmoid (a + u₁) * (1 - Real.sigmoid (a + u₂)) =
      Real.exp (u₁ - u₂) * ((1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂)) := by
    intro a
    have h2 : Real.exp (a + u₁) = Real.exp (u₁ - u₂) * Real.exp (a + u₂) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.sigmoid (a + u₁) * (1 - Real.sigmoid (a + u₂))
        = Real.exp (a + u₁) * (1 - Real.sigmoid (a + u₁)) * (1 - Real.sigmoid (a + u₂)) := by
          rw [← hodds]
      _ = Real.exp (u₁ - u₂) * ((1 - Real.sigmoid (a + u₁)) *
            (Real.exp (a + u₂) * (1 - Real.sigmoid (a + u₂)))) := by
          rw [h2]
          ring
      _ = _ := by rw [← hodds]
  have hpos : ∀ a, 0 < (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂) := fun a =>
    mul_pos (sub_pos.2 (Real.sigmoid_lt_one _)) (Real.sigmoid_pos _)
  have hc : Continuous fun a => (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂) := by
    have := continuous_sigmoid
    fun_prop
  have hi : Integrable (fun a => (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂)) μ := by
    refine Integrable.mono' (integrable_const 1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos a)]
    exact (mul_le_of_le_one_left (Real.sigmoid_pos _).le
      (sub_le_self _ (Real.sigmoid_pos _).le)).trans (Real.sigmoid_lt_one _).le
  have h01 : 0 < q₀₁ := by
    refine (integral_pos_iff_support_of_nonneg (fun a => (hpos a).le) hi).2 ?_
    have h2 : Function.support (fun a => (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂)) =
        Set.univ := Set.eq_univ_of_forall fun a => (hpos a).ne'
    rw [h2, measure_univ]
    exact one_pos
  have h10 : q₁₀ = Real.exp (u₁ - u₂) * q₀₁ := by
    simp only [q₁₀, q₀₁, h1]
    exact integral_const_mul _ _
  have hE := Real.exp_pos (u₁ - u₂)
  refine ⟨h10 ▸ mul_pos hE h01, h01, ?_, ?_⟩
  · have h2 := hodds (u₁ - u₂)
    have h3 : Real.sigmoid (u₁ - u₂) * (1 + Real.exp (u₁ - u₂)) = Real.exp (u₁ - u₂) := by
      linear_combination h2
    rw [h10, div_eq_iff (by positivity)]
    linear_combination (-q₀₁) * h3
  · rw [h10, mul_div_assoc, div_self h01.ne', mul_one, Real.log_exp]

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Markov decision problems with shocks that are private to the agent

Strzalecki, *Stochastic Choice Theory*, Sections 12.2 and 12.4 (pp. 158-161), after Rust (1994).

* The set `X` of actions is finite, and the set `E` of observable states is an arbitrary measurable
  space. `MDP` contains the menus `A(ξ)`, the transition probabilities of `ξ`, which depend on the
  action and on `ξ`, and the distribution of the shocks conditional on `ξ`. The conditional
  independence assumption (CI) says that the next state is drawn in this way.
* The payoffs may be unbounded below, as in Example 12.1, as long as every state has an action with
  a payoff above a common bound (`IsPayoff`).
* `bellman` is the Bellman operator for the value before the shocks are known,
  `V(ξ) = E max U(x, ξ)`. For `0 ≤ δ < 1` it has exactly one bounded measurable fixed point
  (`claim_12_2_value`), which is the limit of the values for finite horizons.
* Identification: `claim_12_4_delta_not_identified` (for every transition and every distribution of
  the shocks), and for logit shocks and a known discount factor `claim_12_4_equivalent_payoffs`,
  which shows that exactly one normalisation for every state is needed.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility

universe u w

/-! ### Bounded measurable functions and contractions -/

variable {E : Type w} [MeasurableSpace E]

/-- A bounded measurable function. -/
def BddMeas (V : E → ℝ) : Prop := Measurable V ∧ ∃ C, ∀ ξ, |V ξ| ≤ C

theorem bddMeas_const (c : ℝ) : BddMeas fun _ : E => c :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem BddMeas.add {V W : E → ℝ} (hV : BddMeas V) (hW : BddMeas W) :
    BddMeas fun ξ => V ξ + W ξ := by
  obtain ⟨hV, C, hC⟩ := hV
  obtain ⟨hW, D, hD⟩ := hW
  exact ⟨hV.add hW, C + D, fun ξ => (abs_add_le _ _).trans (add_le_add (hC ξ) (hD ξ))⟩

theorem BddMeas.const_mul {V : E → ℝ} (hV : BddMeas V) (c : ℝ) : BddMeas fun ξ => c * V ξ := by
  obtain ⟨hV, C, hC⟩ := hV
  refine ⟨hV.const_mul c, |c| * C, fun ξ => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC ξ) (abs_nonneg c)

theorem BddMeas.sub {V W : E → ℝ} (hV : BddMeas V) (hW : BddMeas W) :
    BddMeas fun ξ => V ξ - W ξ := by
  have h := hV.add (hW.const_mul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem BddMeas.integrable {V : E → ℝ} (hV : BddMeas V) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable V μ := by
  obtain ⟨hm, C, hC⟩ := hV
  exact Integrable.mono' (integrable_const C) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

omit [MeasurableSpace E] in
/-- The average of a bounded function has the same bound. -/
theorem abs_average_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {C : ℝ} (h : ∀ ζ, |f ζ| ≤ C) : |∫ ζ, f ζ ∂μ| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Filter.Eventually.of_forall h)
  rwa [probReal_univ, mul_one] at h1

/-- The average of a bounded measurable function over a Markov kernel. -/
theorem BddMeas.average {V : E → ℝ} (hV : BddMeas V) (κ : Kernel E E) [IsMarkovKernel κ] :
    BddMeas fun ξ => ∫ ζ, V ζ ∂κ ξ := by
  obtain ⟨hm, C, hC⟩ := hV
  refine ⟨(hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable, C, fun ξ => ?_⟩
  exact abs_average_le (κ ξ) hC

omit [MeasurableSpace E] in
/-- A number that is bounded by all terms of a geometric sequence is zero. -/
theorem eq_zero_of_geometric {x C δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (h : ∀ n : ℕ, |x| ≤ C * δ ^ n) : x = 0 := by
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C
  rw [mul_zero] at h2
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' h2 h) (abs_nonneg x))

/-- **A contraction on the bounded measurable functions has exactly one fixed point**, and the
iterations from zero converge to it at a geometric rate, uniformly. -/
theorem exists_bounded_fixedPoint (T : (E → ℝ) → E → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hT : ∀ V, BddMeas V → BddMeas (T V))
    (hc : ∀ V W, BddMeas V → BddMeas W → ∀ C, (∀ ξ, |V ξ - W ξ| ≤ C) →
      ∀ ξ, |T V ξ - T W ξ| ≤ δ * C) :
    ∃ V, BddMeas V ∧ T V = V ∧ (∀ W, BddMeas W → T W = W → W = V) ∧
      ∃ C, ∀ n ξ, |T^[n] (fun _ => 0) ξ - V ξ| ≤ C * δ ^ n := by
  let f : ℕ → E → ℝ := fun n => T^[n] fun _ => 0
  have hfs : ∀ n, f (n + 1) = T (f n) := fun n => Function.iterate_succ_apply' T n _
  have hf : ∀ n, BddMeas (f n) := by
    intro n
    induction n with
    | zero => exact bddMeas_const 0
    | succ n ih =>
      rw [hfs]
      exact hT _ ih
  obtain ⟨C, hC⟩ := ((hf 0).sub (hf 1)).2
  have hstep : ∀ n ξ, |f n ξ - f (n + 1) ξ| ≤ C * δ ^ n := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro ξ
      rw [hfs n, hfs (n + 1), pow_succ, ← mul_assoc, mul_comm _ δ]
      exact hc _ _ (hf n) (hf (n + 1)) _ ih ξ
  have hcau : ∀ ξ, CauchySeq fun n => f n ξ := fun ξ =>
    cauchySeq_of_le_geometric δ C h1 fun n => by
      rw [Real.dist_eq]
      exact hstep n ξ
  choose V hV using fun ξ => cauchySeq_tendsto_of_complete (hcau ξ)
  let D := C / (1 - δ)
  have hD : ∀ n ξ, |f n ξ - V ξ| ≤ D * δ ^ n := by
    intro n ξ
    have h2 := dist_le_of_le_geometric_of_tendsto δ C h1 (fun n => by
      rw [Real.dist_eq]
      exact hstep n ξ) (hV ξ) n
    rw [Real.dist_eq] at h2
    exact h2.trans_eq (mul_div_right_comm _ _ _)
  have hVb : BddMeas V := by
    refine ⟨measurable_of_tendsto_metrizable (fun n => (hf n).1) (tendsto_pi_nhds.2 hV), D,
      fun ξ => ?_⟩
    have h2 := hD 0 ξ
    have h3 : f 0 ξ = 0 := rfl
    rwa [h3, zero_sub, abs_neg, pow_zero, mul_one] at h2
  refine ⟨V, hVb, ?_, fun W hW hTW => ?_, D, hD⟩
  · funext ξ
    refine sub_eq_zero.1 (eq_zero_of_geometric (C := 2 * D * δ) h0 h1 fun n => ?_)
    have h2 := hc V (f n) hVb (hf n) (D * δ ^ n) (fun ζ => by
      rw [abs_sub_comm]
      exact hD n ζ) ξ
    have h3 := hD (n + 1) ξ
    rw [hfs] at h3
    refine (abs_sub_le (T V ξ) (T (f n) ξ) (V ξ)).trans ((add_le_add h2 h3).trans_eq ?_)
    ring
  · funext ξ
    obtain ⟨B, hB⟩ := (hW.sub hVb).2
    have h2 : ∀ n ζ, |W ζ - f n ζ| ≤ (B + D) * δ ^ n := by
      intro n
      induction n with
      | zero =>
        intro ζ
        rw [pow_zero, mul_one]
        refine (abs_sub_le _ (V ζ) _).trans (add_le_add (hB ζ) ?_)
        have h3 := hD 0 ζ
        rwa [abs_sub_comm, pow_zero, mul_one] at h3
      | succ n ih =>
        intro ζ
        have h3 := hc W (f n) hW (hf n) _ ih ζ
        rw [hTW, ← hfs] at h3
        refine h3.trans_eq ?_
        ring
    refine sub_eq_zero.1 (eq_zero_of_geometric (C := B + D + D) h0 h1 fun n => ?_)
    refine (abs_sub_le _ (f n ξ) _).trans ((add_le_add (h2 n ξ) (hD n ξ)).trans_eq ?_)
    ring

/-! ### Markov decision problems -/

variable {X : Type u}

/-- A **Markov decision problem** without the payoffs (Strzalecki, p. 158): the menu `A(ξ)`, the
transition probability of the observable state for every action, and the distribution of the shocks
conditional on the observable state. -/
structure MDP (X : Type u) (E : Type w) [MeasurableSpace E] where
  menu : E → Menu X
  measurable_menu : ∀ x, MeasurableSet {ξ | x ∈ (menu ξ).1}
  trans : X → Kernel E E
  trans_markov : ∀ x, IsMarkovKernel (trans x)
  shock : Kernel E (X → ℝ)
  shock_markov : IsMarkovKernel shock

/-- The shocks have a mean, uniformly in the observable state. -/
def ShockMean (M : MDP X E) : Prop :=
  ∃ K : ℝ, ∀ ξ x, Integrable (fun e : X → ℝ => e x) (M.shock ξ) ∧ ∫ e, |e x| ∂M.shock ξ ≤ K

/-- The payoffs are measurable and bounded above, and every state has a feasible action with a
payoff above a common bound. -/
def IsPayoff (M : MDP X E) (v : X → E → ℝ) : Prop :=
  (∀ x, Measurable (v x)) ∧ ∃ K : ℝ, (∀ ξ, ∀ x ∈ (M.menu ξ).1, v x ξ ≤ K) ∧
    ∀ ξ, ∃ x ∈ (M.menu ξ).1, -K ≤ v x ξ

/-- The utility of an action without the current shock: the payoff plus the discounted expected
continuation value (Strzalecki, formula (12.3)). -/
noncomputable def meanUtility (M : MDP X E) (v : X → E → ℝ) (δ : ℝ) (V : E → ℝ) (x : X) (ξ : E) :
    ℝ := v x ξ + δ * ∫ ζ, V ζ ∂M.trans x ξ

/-- The **Bellman operator** for the value before the shocks are known. -/
noncomputable def bellman (M : MDP X E) (v : X → E → ℝ) (δ : ℝ) (V : E → ℝ) (ξ : E) : ℝ :=
  socialSurplus (M.shock ξ) (fun e x => meanUtility M v δ V x ξ + e x) (M.menu ξ)

/-- The function `V` solves the infinite horizon problem: it is bounded and measurable and satisfies
the Bellman equation. -/
def Solves (M : MDP X E) (v : X → E → ℝ) (δ : ℝ) (V : E → ℝ) : Prop :=
  BddMeas V ∧ bellman M v δ V = V

/-- The **observed choice probability** `ρ(x, ξ)`, formula (12.2) (Strzalecki, p. 158). -/
noncomputable def mdpChoice (M : MDP X E) (v : X → E → ℝ) (δ : ℝ) (V : E → ℝ) (x : X) (ξ : E) : ℝ :=
  (M.shock ξ).real (argmaxEvent (fun e y => meanUtility M v δ V y ξ + e y) (M.menu ξ).1 x)

theorem measurable_meanUtility {M : MDP X E} {v : X → E → ℝ} (hv : ∀ x, Measurable (v x)) (δ : ℝ)
    {V : E → ℝ} (hV : BddMeas V) (x : X) : Measurable (meanUtility M v δ V x) := by
  have h0 := M.trans_markov x
  exact (hv x).add ((hV.average (M.trans x)).1.const_mul δ)

/-- The largest utility in the menu is jointly measurable in the state and the shocks. -/
theorem measurable_max [Finite X] {M : MDP X E} {f : X → E → ℝ} (hf : ∀ x, Measurable (f x)) :
    Measurable fun p : E × (X → ℝ) => (M.menu p.1).1.sup' (M.menu p.1).2
      fun x => f x p.1 + p.2 x := by
  refine measurable_of_Iic fun t => ?_
  have h1 : (fun p : E × (X → ℝ) => (M.menu p.1).1.sup' (M.menu p.1).2
      fun x => f x p.1 + p.2 x) ⁻¹' Set.Iic t =
        ⋂ x, ({p : E × (X → ℝ) | x ∈ (M.menu p.1).1}ᶜ ∪ {p | f x p.1 + p.2 x ≤ t}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, Finset.sup'_le_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact forall_congr' fun x => imp_iff_not_or
  rw [h1]
  refine MeasurableSet.iInter fun x => ?_
  refine (measurable_fst (M.measurable_menu x)).compl.union (measurableSet_le ?_ measurable_const)
  exact ((hf x).comp measurable_fst).add ((measurable_pi_apply x).comp measurable_snd)

/-- The integrability of the maximum. -/
theorem integrable_max {M : MDP X E} (hM : ShockMean M) (f : X → ℝ) (ξ : E) :
    Integrable (fun e : X → ℝ => (M.menu ξ).1.sup' (M.menu ξ).2 fun x => f x + e x)
      (M.shock ξ) := by
  have h0 := M.shock_markov
  obtain ⟨K, hK⟩ := hM
  exact claim_1_8_integrable (U := fun (e : X → ℝ) x => f x + e x) (M.menu ξ) fun x _ =>
    (integrable_const _).add (hK ξ x).1

/-- The Bellman operator maps bounded measurable functions to bounded measurable functions. -/
theorem bellman_bddMeas [Finite X] {M : MDP X E} (hM : ShockMean M) {v : X → E → ℝ}
    (hv : IsPayoff M v) (δ : ℝ) {V : E → ℝ} (hV : BddMeas V) : BddMeas (bellman M v δ V) := by
  have := Fintype.ofFinite X
  have h0 := M.shock_markov
  have hm := measurable_max (M := M) fun x => measurable_meanUtility (M := M) hv.1 δ hV x
  refine ⟨(hm.stronglyMeasurable.integral_kernel_prod_right' (κ := M.shock)).measurable, ?_⟩
  obtain ⟨-, K, hup, hlow⟩ := hv
  obtain ⟨K', hK'⟩ := hM
  obtain ⟨C, hC⟩ := hV.2
  have hav : ∀ x ξ, |δ * ∫ ζ, V ζ ∂M.trans x ξ| ≤ |δ| * C := by
    intro x ξ
    have h1 := M.trans_markov x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_average_le _ hC) (abs_nonneg δ)
  refine ⟨K + |δ| * C + Fintype.card X * K', fun ξ => ?_⟩
  have hsum : Integrable (fun e : X → ℝ => ∑ x, |e x|) (M.shock ξ) :=
    integrable_finsetSum _ fun x _ => (hK' ξ x).1.abs
  have h1 : ∀ e : X → ℝ, |(M.menu ξ).1.sup' (M.menu ξ).2 fun x => meanUtility M v δ V x ξ + e x| ≤
      K + |δ| * C + ∑ x, |e x| := by
    intro e
    have h2 : ∀ x, |e x| ≤ ∑ y, |e y| := fun x =>
      Finset.single_le_sum (f := fun y => |e y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    refine abs_le.2 ⟨?_, Finset.sup'_le _ _ fun x hx => ?_⟩
    · obtain ⟨x, hx, hxK⟩ := hlow ξ
      refine le_trans ?_ (Finset.le_sup' (fun x => meanUtility M v δ V x ξ + e x) hx)
      have h3 := (abs_le.1 (hav x ξ)).1
      have h4 := (abs_le.1 (h2 x)).1
      simp only [meanUtility]
      linarith
    · have h3 := (abs_le.1 (hav x ξ)).2
      have h4 := (abs_le.1 (h2 x)).2
      have h5 := hup ξ x hx
      simp only [meanUtility]
      linarith
  have hg : Integrable (fun e : X → ℝ => K + |δ| * C + ∑ x, |e x|) (M.shock ξ) :=
    (integrable_const _).add hsum
  have h5 : |bellman M v δ V ξ| ≤ ∫ e : X → ℝ, (K + |δ| * C + ∑ x, |e x|) ∂M.shock ξ :=
    norm_integral_le_of_norm_le (f := fun e : X → ℝ =>
      (M.menu ξ).1.sup' (M.menu ξ).2 fun x => meanUtility M v δ V x ξ + e x) hg
        (Filter.Eventually.of_forall h1)
  refine h5.trans ?_
  have h6 := integral_add (μ := M.shock ξ) (integrable_const (K + |δ| * C)) hsum
  refine h6.le.trans ?_
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun x _ => (hK' ξ x).1.abs]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_card_nsmul Finset.univ _ K' fun x _ => (hK' ξ x).2).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_univ]

/-- The Bellman operator is a contraction with the modulus `δ`. -/
theorem bellman_contraction {M : MDP X E} (hM : ShockMean M) (v : X → E → ℝ) {δ : ℝ} (h0 : 0 ≤ δ)
    {V W : E → ℝ} (hV : BddMeas V) (hW : BddMeas W) {C : ℝ} (h : ∀ ξ, |V ξ - W ξ| ≤ C) (ξ : E) :
    |bellman M v δ V ξ - bellman M v δ W ξ| ≤ δ * C := by
  have hs := M.shock_markov
  have key : ∀ V W : E → ℝ, BddMeas V → BddMeas W → (∀ ξ, V ξ - W ξ ≤ C) →
      bellman M v δ V ξ - bellman M v δ W ξ ≤ δ * C := by
    intro V W hV hW h
    have h1 : ∀ x, meanUtility M v δ V x ξ ≤ meanUtility M v δ W x ξ + δ * C := by
      intro x
      have hx := M.trans_markov x
      have h2 : ∫ ζ, V ζ ∂M.trans x ξ ≤ ∫ ζ, W ζ ∂M.trans x ξ + C := by
        have h3 := integral_mono (hV.integrable (M.trans x ξ))
          ((hW.integrable (M.trans x ξ)).add (integrable_const C)) fun ζ => by
            have := h ζ
            simp only [Pi.add_apply]
            linarith
        refine h3.trans_eq ?_
        rw [integral_add' (hW.integrable (M.trans x ξ)) (integrable_const C), integral_const,
          probReal_univ, one_smul]
      have h4 := mul_le_mul_of_nonneg_left h2 h0
      simp only [meanUtility]
      linarith
    have h5 : bellman M v δ V ξ ≤ ∫ e, ((M.menu ξ).1.sup' (M.menu ξ).2 (fun x =>
        meanUtility M v δ W x ξ + e x) + δ * C) ∂M.shock ξ := by
      refine integral_mono (integrable_max hM _ ξ)
        ((integrable_max hM _ ξ).add (integrable_const _)) fun e => ?_
      refine Finset.sup'_le _ _ fun x hx => ?_
      have h6 := Finset.le_sup' (fun x => meanUtility M v δ W x ξ + e x) hx
      have h7 := h1 x
      linarith
    rw [integral_add (integrable_max hM _ ξ) (integrable_const _), integral_const, probReal_univ,
      one_smul] at h5
    exact sub_le_iff_le_add'.2 h5
  refine abs_sub_le_iff.2 ⟨key V W hV hW fun ζ => (abs_le.1 (h ζ)).2, key W V hW hV fun ζ => ?_⟩
  have h1 := (abs_le.1 (h ζ)).1
  linarith

/-- **The infinite horizon problem has exactly one bounded measurable solution** (Strzalecki,
pp. 158-159), for a discount factor `0 ≤ δ < 1`, and the values of the problems with `n` periods
converge to it at the rate `δ^n`, uniformly in the state. -/
theorem claim_12_2_value [Finite X] {M : MDP X E} (hM : ShockMean M) {v : X → E → ℝ}
    (hv : IsPayoff M v) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∃ V, Solves M v δ V ∧ (∀ W, Solves M v δ W → W = V) ∧
      ∃ C, ∀ n ξ, |(bellman M v δ)^[n] (fun _ => 0) ξ - V ξ| ≤ C * δ ^ n := by
  obtain ⟨V, hV, hT, hu, hC⟩ := exists_bounded_fixedPoint (bellman M v δ) h0 h1
    (fun V hV => bellman_bddMeas hM hv δ hV)
    fun V W hV hW C hC ξ => bellman_contraction hM v h0 hV hW hC ξ
  exact ⟨V, ⟨hV, hT⟩, fun W hW => hu W hW.1 hW.2, hC⟩

/-- The value of the problem with `n` periods, where the payoffs may depend on the number of the
remaining periods. -/
noncomputable def finiteValue (M : MDP X E) (v : ℕ → X → E → ℝ) (δ : ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 0
  | n + 1 => bellman M (v n) δ (finiteValue M v δ n)

/-- **The value recursion for a finite horizon** (Strzalecki, p. 158) is well defined for every
discount factor: all values are bounded and measurable. -/
theorem claim_12_2_finite_value [Finite X] {M : MDP X E} (hM : ShockMean M)
    {v : ℕ → X → E → ℝ} (hv : ∀ n, IsPayoff M (v n)) (δ : ℝ) (n : ℕ) :
    BddMeas (finiteValue M v δ n) := by
  induction n with
  | zero => exact bddMeas_const 0
  | succ n ih => exact bellman_bddMeas hM (hv n) δ ih

/-- **Formula (12.3)** (Strzalecki, p. 158): for a solution `V`, the utility
`U(x, ξ, ε) = v(x, ξ) + ε(x) + δ E V` satisfies the Bellman equation of the book, where the
expectation is over the next state and over the shocks of the next period given this state. -/
theorem claim_12_2_bellman {M : MDP X E} {v : X → E → ℝ} {δ : ℝ} {V : E → ℝ}
    (h : Solves M v δ V) :
    let U : X → E → (X → ℝ) → ℝ := fun x ξ e => meanUtility M v δ V x ξ + e x
    ∀ x ξ e, U x ξ e = v x ξ + e x +
      δ * ∫ ζ, ∫ e', (M.menu ζ).1.sup' (M.menu ζ).2 (fun y => U y ζ e') ∂M.shock ζ
        ∂M.trans x ξ := by
  intro U x ξ e
  have h1 : ∀ ζ, ∫ e', (M.menu ζ).1.sup' (M.menu ζ).2 (fun y => U y ζ e') ∂M.shock ζ = V ζ :=
    fun ζ => congrFun h.2 ζ
  rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
  simp only [U, meanUtility]
  ring

/-! ### Conditional independence and histories -/

/-- **Choices do not depend on the history** (Strzalecki, p. 158): let `L` be any joint distribution
of a history `h` and the current observable state `ξ`; the history may contain the past states,
shocks and actions. By (CI) the current shocks depend on the history only through `ξ`. Then the
probability that `x` is chosen and `(h, ξ)` belongs to `S` is the integral of `ρ(x, ξ)` over `S`, so
that `ρ(x, ξ)` is the conditional probability of `x` given the history and the state. -/
theorem claim_12_2_history_independent [Finite X] {M : MDP X E} {v : X → E → ℝ}
    (hv : ∀ x, Measurable (v x)) {δ : ℝ} {V : E → ℝ} (hV : BddMeas V) {H : Type*}
    [MeasurableSpace H] (L : Measure (H × E)) [SFinite L] {S : Set (H × E)}
    (hS : MeasurableSet S) (x : X) :
    letI := M.shock_markov
    (L ⊗ₘ M.shock.comap Prod.snd measurable_snd) {q | q.1 ∈ S ∧
      q.2 ∈ argmaxEvent (fun e y => meanUtility M v δ V y q.1.2 + e y) (M.menu q.1.2).1 x} =
        ∫⁻ p in S, ENNReal.ofReal (mdpChoice M v δ V x p.2) ∂L := by
  classical
  have h0 := M.shock_markov
  have hu := fun y => measurable_meanUtility (M := M) hv δ hV y
  have hN : MeasurableSet {q : (H × E) × (X → ℝ) |
      q.2 ∈ argmaxEvent (fun e y => meanUtility M v δ V y q.1.2 + e y) (M.menu q.1.2).1 x} := by
    have h1 : {q : (H × E) × (X → ℝ) |
        q.2 ∈ argmaxEvent (fun e y => meanUtility M v δ V y q.1.2 + e y) (M.menu q.1.2).1 x} =
          ⋂ y, ({q : (H × E) × (X → ℝ) | y ∈ (M.menu q.1.2).1}ᶜ ∪
            {q | meanUtility M v δ V y q.1.2 + q.2 y ≤ meanUtility M v δ V x q.1.2 + q.2 x}) := by
      ext q
      simp only [argmaxEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      exact forall_congr' fun y => imp_iff_not_or
    have hs : Measurable fun q : (H × E) × (X → ℝ) => q.1.2 := measurable_snd.comp measurable_fst
    have hU : ∀ y, Measurable fun q : (H × E) × (X → ℝ) =>
        meanUtility M v δ V y q.1.2 + q.2 y := fun y =>
      ((hu y).comp hs).add ((measurable_pi_apply y).comp measurable_snd)
    rw [h1]
    exact MeasurableSet.iInter fun y =>
      (hs (M.measurable_menu y)).compl.union (measurableSet_le (hU y) (hU x))
  have hSq : MeasurableSet {q : (H × E) × (X → ℝ) | q.1 ∈ S} := measurable_fst hS
  refine (Measure.compProd_apply (hSq.inter hN)).trans ?_
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun p => ?_
  rw [Kernel.comap_apply]
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, mdpChoice, ofReal_measureReal]
    congr 1
    ext e
    exact and_iff_right hp
  · rw [Set.indicator_of_notMem hp]
    refine measure_mono_null (t := ∅) (fun e he => ?_) measure_empty
    exact hp he.1

/-! ### Identification -/

/-- **The discount factor is not identified** (Strzalecki, p. 160; Manski, 1993; Rust, 1994): every
discount factor `δ'` leads to the same utilities and the same choice probabilities, for the payoffs
`v̂(x, ξ) = v(x, ξ) + (δ - δ') E[max U | x, ξ]`; the book has `δ' = 0`. The transition
probabilities, the menus and the distribution of the shocks are arbitrary, and the new payoffs
satisfy the assumptions on payoffs, too. -/
theorem claim_12_4_delta_not_identified {M : MDP X E} {v : X → E → ℝ} (hv : IsPayoff M v) {δ : ℝ}
    {V : E → ℝ} (h : Solves M v δ V) (δ' : ℝ) :
    let v' : X → E → ℝ := fun x ξ => v x ξ + (δ - δ') * ∫ ζ, V ζ ∂M.trans x ξ
    IsPayoff M v' ∧ Solves M v' δ' V ∧
      (∀ x ξ, meanUtility M v' δ' V x ξ = meanUtility M v δ V x ξ) ∧
      ∀ x ξ, mdpChoice M v' δ' V x ξ = mdpChoice M v δ V x ξ := by
  intro v'
  have h1 : ∀ x ξ, meanUtility M v' δ' V x ξ = meanUtility M v δ V x ξ := by
    intro x ξ
    simp only [meanUtility, v']
    ring
  refine ⟨?_, ⟨h.1, ?_⟩, h1, fun x ξ => by simp only [mdpChoice, h1]⟩
  · obtain ⟨hm, K, hup, hlow⟩ := hv
    obtain ⟨C, hC⟩ := h.1.2
    have hav : ∀ x ξ, |(δ - δ') * ∫ ζ, V ζ ∂M.trans x ξ| ≤ |δ - δ'| * C := by
      intro x ξ
      have h1 := M.trans_markov x
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_average_le _ hC) (abs_nonneg _)
    refine ⟨fun x => ?_, K + |δ - δ'| * C, fun ξ x hx => ?_, fun ξ => ?_⟩
    · have h2 := M.trans_markov x
      exact (hm x).add ((h.1.average (M.trans x)).1.const_mul _)
    · exact add_le_add (hup ξ x hx) (abs_le.1 (hav x ξ)).2
    · obtain ⟨x, hx, hK⟩ := hlow ξ
      refine ⟨x, hx, ?_⟩
      have h2 := (abs_le.1 (hav x ξ)).1
      simp only [v']
      linarith
  · refine Eq.trans ?_ h.2
    funext ξ
    simp only [bellman, h1]

/-- **A shift of the payoffs that cannot be observed** (Strzalecki, p. 161): for every bounded
measurable function `a` of the state, the payoffs `v(x, ξ) + a(ξ) - δ E[a(ξ') | x, ξ]` lead to the
value `V + a` and to the same choice probabilities, for every distribution of the shocks. So one
normalisation for every state is necessary. -/
theorem claim_12_4_shift {M : MDP X E} (hM : ShockMean M) {v v' : X → E → ℝ} {δ : ℝ} {V a : E → ℝ}
    (h : Solves M v δ V) (ha : BddMeas a)
    (hv' : ∀ ξ, ∀ x ∈ (M.menu ξ).1, v' x ξ = v x ξ + a ξ - δ * ∫ ζ, a ζ ∂M.trans x ξ) :
    Solves M v' δ (fun ξ => V ξ + a ξ) ∧
      ∀ ξ, ∀ x ∈ (M.menu ξ).1,
        mdpChoice M v' δ (fun ξ => V ξ + a ξ) x ξ = mdpChoice M v δ V x ξ := by
  have hs := M.shock_markov
  have h1 : ∀ ξ, ∀ x ∈ (M.menu ξ).1, meanUtility M v' δ (fun ξ => V ξ + a ξ) x ξ =
      meanUtility M v δ V x ξ + a ξ := by
    intro ξ x hx
    have h2 := M.trans_markov x
    simp only [meanUtility]
    rw [hv' ξ x hx, integral_add (h.1.integrable _) (ha.integrable _)]
    ring
  refine ⟨⟨h.1.add ha, ?_⟩, fun ξ x hx => ?_⟩
  · funext ξ
    have h2 : bellman M v' δ (fun ξ => V ξ + a ξ) ξ = ∫ e, ((M.menu ξ).1.sup' (M.menu ξ).2 (fun x =>
        meanUtility M v δ V x ξ + e x) + a ξ) ∂M.shock ξ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
      refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_) ?_
      · have h3 := Finset.le_sup' (fun x => meanUtility M v δ V x ξ + e x) hx
        have h4 := h1 ξ x hx
        beta_reduce
        linarith
      · rw [← le_sub_iff_add_le]
        refine Finset.sup'_le _ _ fun x hx => ?_
        have h3 := Finset.le_sup' (fun x => meanUtility M v' δ (fun ξ => V ξ + a ξ) x ξ + e x) hx
        have h4 := h1 ξ x hx
        beta_reduce at h3
        linarith
    rw [h2, integral_add (integrable_max hM _ ξ) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact congrArg (· + a ξ) (congrFun h.2 ξ)
  · rw [mdpChoice, mdpChoice]
    congr 1
    ext e
    simp only [argmaxEvent, Set.mem_ofPred_eq]
    refine forall₂_congr fun y hy => ?_
    rw [h1 ξ x hx, h1 ξ y hy]
    constructor <;> intro h3 <;> linarith

/-- The shocks of **dynamic logit** (Strzalecki, p. 159): independent across actions and of the
observable state, with the TIEV distribution. -/
def IsLogitMDP (M : MDP X E) : Prop :=
  letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  ∀ ξ, M.shock ξ = iidShocks (CE.StochasticChoice.gumbelMeasure 1) X

theorem IsLogitMDP.shockMean [Finite X] {M : MDP X E} (h : IsLogitMDP M) : ShockMean M := by
  have := Fintype.ofFinite X
  have hp := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  refine ⟨∑ x : X, ∫ e, |e x| ∂iidShocks (CE.StochasticChoice.gumbelMeasure 1) X, fun ξ x => ?_⟩
  rw [h ξ]
  exact ⟨integrable_shock integrable_gumbel x, Finset.single_le_sum
    (f := fun x : X => ∫ e, |e x| ∂iidShocks (CE.StochasticChoice.gumbelMeasure 1) X)
    (fun y _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ x)⟩

/-- **The choice probabilities of dynamic logit** (Strzalecki, p. 159). -/
theorem claim_12_2_logit_formula {M : MDP X E} (hL : IsLogitMDP M) (v : X → E → ℝ) (δ : ℝ)
    (V : E → ℝ) {ξ : E} {x : X} (hx : x ∈ (M.menu ξ).1) :
    mdpChoice M v δ V x ξ = Real.exp (meanUtility M v δ V x ξ) /
      ∑ y ∈ (M.menu ξ).1, Real.exp (meanUtility M v δ V y ξ) := by
  have hp := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have ha := CE.StochasticChoice.gumbel_noAtoms one_pos
  obtain ⟨ρ, hρ⟩ := exists_iid_rep (ν := CE.StochasticChoice.gumbelMeasure 1)
    fun y => meanUtility M v δ V y ξ
  rw [← gumbel_choice hρ hx, hρ.prob_eq _ x hx, mdpChoice, hL ξ]

/-- **The continuation value can be computed from the choice probabilities** (Strzalecki, p. 159;
Hotz and Miller, 1993), for dynamic logit: for every feasible action `x`,
`V(ξ) = u(x, ξ) - log ρ(x, ξ) + E ε`, where `u` is the utility without the shock. -/
theorem claim_12_2_hotz_miller {M : MDP X E} (hL : IsLogitMDP M) {v : X → E → ℝ} {δ : ℝ}
    {V : E → ℝ} (h : Solves M v δ V) {ξ : E} {x : X} (hx : x ∈ (M.menu ξ).1) :
    0 < mdpChoice M v δ V x ξ ∧ V ξ = meanUtility M v δ V x ξ - Real.log (mdpChoice M v δ V x ξ) +
      ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 := by
  have hS : 0 < ∑ y ∈ (M.menu ξ).1, Real.exp (meanUtility M v δ V y ξ) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) (M.menu ξ).2
  rw [claim_12_2_logit_formula hL v δ V hx]
  refine ⟨div_pos (Real.exp_pos _) hS, ?_⟩
  have h1 : V ξ = Real.log (∑ y ∈ (M.menu ξ).1, Real.exp (meanUtility M v δ V y ξ)) +
      ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 := by
    rw [← gumbel_surplus, ← hL ξ]
    exact (congrFun h.2 ξ).symm
  rw [Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp, h1]
  ring

/-- A bounded function that equals its discounted average is zero. -/
theorem eq_zero_of_discounted {M : MDP X E} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {a : E → ℝ}
    (ha : BddMeas a) (h : ∀ ξ, ∃ x, a ξ = δ * ∫ ζ, a ζ ∂M.trans x ξ) (ξ : E) : a ξ = 0 := by
  obtain ⟨C, hC⟩ := ha.2
  have key : ∀ n : ℕ, ∀ ξ, |a ξ| ≤ C * δ ^ n := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro ξ
      obtain ⟨x, hx⟩ := h ξ
      have h2 := M.trans_markov x
      have h3 := abs_average_le (M.trans x ξ) ih
      rw [hx, abs_mul, abs_of_nonneg h0, pow_succ, ← mul_assoc, mul_comm _ δ]
      exact mul_le_mul_of_nonneg_left h3 h0
  exact eq_zero_of_geometric h0 h1 fun n => key n ξ

/-- **What dynamic logit identifies if the discount factor is known** (Strzalecki, p. 161): two
payoff functions lead to the same choice probabilities iff they differ by a shift
`a(ξ) - δ E[a(ξ') | x, ξ]` with a bounded measurable function `a` of the state. -/
theorem claim_12_4_equivalent_payoffs [Finite X] {M : MDP X E} (hL : IsLogitMDP M)
    {v v' : X → E → ℝ} {δ : ℝ} (hv' : IsPayoff M v') (h0 : 0 ≤ δ) (h1 : δ < 1) {V V' : E → ℝ}
    (h : Solves M v δ V) (h' : Solves M v' δ V') :
    (∀ ξ, ∀ x ∈ (M.menu ξ).1, mdpChoice M v δ V x ξ = mdpChoice M v' δ V' x ξ) ↔
      ∃ a : E → ℝ, BddMeas a ∧
        ∀ ξ, ∀ x ∈ (M.menu ξ).1, v' x ξ = v x ξ + a ξ - δ * ∫ ζ, a ζ ∂M.trans x ξ := by
  constructor
  · intro heq
    refine ⟨fun ξ => V' ξ - V ξ, h'.1.sub h.1, fun ξ x hx => ?_⟩
    have h2 := M.trans_markov x
    have h3 := (claim_12_2_hotz_miller hL h hx).2
    have h4 := (claim_12_2_hotz_miller hL h' hx).2
    rw [heq ξ x hx] at h3
    rw [integral_sub (h'.1.integrable _) (h.1.integrable _)]
    simp only [meanUtility] at h3 h4
    linarith
  · rintro ⟨a, ha, hva⟩
    obtain ⟨h2, h3⟩ := claim_12_4_shift hL.shockMean h ha hva
    obtain ⟨W, -, hW, -⟩ := claim_12_2_value hL.shockMean hv' h0 h1
    intro ξ x hx
    rw [hW V' h', ← hW _ h2]
    exact (h3 ξ x hx).symm

/-- **Different shifts give different payoffs** (Strzalecki, p. 161), so that the payoffs with given
choice probabilities are described by exactly one number for every observable state: `k` normalising
assumptions are needed if there are `k` states. -/
theorem claim_12_4_count {M : MDP X E} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {a b : E → ℝ}
    (ha : BddMeas a) (hb : BddMeas b)
    (h : ∀ ξ, ∀ x ∈ (M.menu ξ).1, a ξ - δ * ∫ ζ, a ζ ∂M.trans x ξ =
      b ξ - δ * ∫ ζ, b ζ ∂M.trans x ξ) : a = b := by
  funext ξ
  refine sub_eq_zero.1 (eq_zero_of_discounted (M := M) h0 h1 (ha.sub hb) (fun ζ => ?_) ξ)
  obtain ⟨x, hx⟩ := (M.menu ζ).2
  have h2 := M.trans_markov x
  refine ⟨x, ?_⟩
  rw [integral_sub (ha.integrable _) (hb.integrable _)]
  linarith [h ζ x hx]

/-- **Point identification with a reference action** (Strzalecki, p. 161), for dynamic logit and a
known discount factor: if the payoff of an action `x₀` that is always feasible is normalised to zero
for all states, then the choice probabilities determine the payoffs of all feasible actions. -/
theorem claim_12_4_reference_action [Finite X] {M : MDP X E} (hL : IsLogitMDP M)
    {v v' : X → E → ℝ} {δ : ℝ} (hv' : IsPayoff M v') (h0 : 0 ≤ δ) (h1 : δ < 1) {V V' : E → ℝ}
    (h : Solves M v δ V) (h' : Solves M v' δ V') {x₀ : X}
    (hx₀ : ∀ ξ, x₀ ∈ (M.menu ξ).1) (hn : ∀ ξ, v x₀ ξ = 0) (hn' : ∀ ξ, v' x₀ ξ = 0)
    (heq : ∀ ξ, ∀ x ∈ (M.menu ξ).1, mdpChoice M v δ V x ξ = mdpChoice M v' δ V' x ξ) :
    ∀ ξ, ∀ x ∈ (M.menu ξ).1, v x ξ = v' x ξ := by
  obtain ⟨a, ha, hva⟩ := (claim_12_4_equivalent_payoffs hL hv' h0 h1 h h').1 heq
  have h2 : ∀ ξ, a ξ = 0 := eq_zero_of_discounted (M := M) h0 h1 ha fun ξ => ⟨x₀, by
    have h3 := hva ξ x₀ (hx₀ ξ)
    rw [hn, hn'] at h3
    linarith⟩
  intro ξ x hx
  rw [hva ξ x hx]
  simp only [h2, integral_zero, mul_zero, add_zero, sub_zero]

/-- **The normalisation of a reference action is without loss of generality** (Strzalecki, p. 161):
if the payoff of `x₀` is bounded, then some payoffs with the same choice probabilities have the
payoff zero for `x₀` in all states. The distribution of the shocks is arbitrary. -/
theorem claim_12_4_normalisation {M : MDP X E} (hM : ShockMean M) {v : X → E → ℝ} {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) {V : E → ℝ} (h : Solves M v δ V) {x₀ : X} (hb : BddMeas (v x₀)) :
    ∃ (v' : X → E → ℝ) (V' : E → ℝ), Solves M v' δ V' ∧ (∀ ξ, v' x₀ ξ = 0) ∧
      ∀ ξ, ∀ x ∈ (M.menu ξ).1, mdpChoice M v' δ V' x ξ = mdpChoice M v δ V x ξ := by
  have h2 := M.trans_markov x₀
  obtain ⟨a, ha, hT, -⟩ := exists_bounded_fixedPoint
    (fun a ξ => δ * ∫ ζ, a ζ ∂M.trans x₀ ξ - v x₀ ξ) h0 h1
    (fun a ha => ((ha.average (M.trans x₀)).const_mul δ).sub hb) fun a b ha hb' C hC ξ => by
      have h3 : δ * ∫ ζ, a ζ ∂M.trans x₀ ξ - v x₀ ξ - (δ * ∫ ζ, b ζ ∂M.trans x₀ ξ - v x₀ ξ) =
          δ * ∫ ζ, (a ζ - b ζ) ∂M.trans x₀ ξ := by
        rw [integral_sub (ha.integrable _) (hb'.integrable _)]
        ring
      have h4 := abs_average_le (M.trans x₀ ξ) hC
      rw [h3, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left h4 h0
  obtain ⟨h5, h6⟩ := claim_12_4_shift hM h ha
    (v' := fun x ξ => v x ξ + a ξ - δ * ∫ ζ, a ζ ∂M.trans x ξ) fun _ _ _ => rfl
  refine ⟨_, _, h5, fun ξ => ?_, h6⟩
  have h7 := congrFun hT ξ
  linarith

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bus engine replacement

Strzalecki, *Stochastic Choice Theory*, Example 12.1 (p. 159), after Rust (1987): the state is the
mileage `ξ ≥ 0` of a bus. The action `1` replaces the engine, the action `0` keeps it. The mileage
of the next period is `ξ (1 - x) + η` with a random increment `η`.

* The maintenance cost `c` is measurable and bounded below; it may be unbounded above. The mileage
  is finite.
* The two equations of the example have exactly one solution with a bounded value function for
  `0 ≤ δ < 1` (`example_12_1`). This is also the instance of the assumptions on Markov decision
  problems in `MarkovDecision`.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility NNReal

/-- Independent TIEV shocks for all alternatives. -/
noncomputable def gumbelShocks (X : Type*) : Measure (X → ℝ) :=
  letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  iidShocks (CE.StochasticChoice.gumbelMeasure 1) X

theorem isProbabilityMeasure_gumbelShocks (X : Type*) : IsProbabilityMeasure (gumbelShocks X) :=
  letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  isProbabilityMeasure_iidShocks (CE.StochasticChoice.gumbelMeasure 1) X

/-- The transition of the mileage (Strzalecki, p. 159): `ξ (1 - x) + η`, where `η` has the
distribution `μ`. -/
noncomputable def busTransition (μ : Measure ℝ≥0) (x : Fin 2) : Kernel ℝ≥0 ℝ≥0 :=
  if x = 1 then Kernel.const _ μ else (Kernel.id ×ₖ Kernel.const _ μ).map fun p => p.1 + p.2

theorem busTransition_one (μ : Measure ℝ≥0) (ξ : ℝ≥0) : busTransition μ 1 ξ = μ := by
  rw [busTransition, ite_eq_left rfl, Kernel.const_apply]

theorem busTransition_zero (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (ξ : ℝ≥0) :
    busTransition μ 0 ξ = μ.map fun η => ξ + η := by
  rw [busTransition, ite_eq_right (by decide), Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The Markov decision problem of **Example 12.1** (Strzalecki, p. 159). -/
noncomputable def busMDP (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : MDP (Fin 2) ℝ≥0 where
  menu _ := ⟨Finset.univ, Finset.univ_nonempty⟩
  measurable_menu x := by simp
  trans := busTransition μ
  trans_markov x := by
    refine ⟨fun ξ => ?_⟩
    rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with h | h
    · rw [h, busTransition_zero]
      infer_instance
    · rw [h, busTransition_one]
      infer_instance
  shock := Kernel.const _ (gumbelShocks (Fin 2))
  shock_markov := by
    have := isProbabilityMeasure_gumbelShocks (Fin 2)
    infer_instance

/-- The payoffs of **Example 12.1**: `-c(ξ)` if the engine is kept, `-c(0) - RC` if it is
replaced. -/
noncomputable def busPayoff (c : ℝ≥0 → ℝ) (RC : ℝ) (x : Fin 2) (ξ : ℝ≥0) : ℝ :=
  if x = 1 then -c 0 - RC else -c ξ

theorem isLogitMDP_bus (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : IsLogitMDP (busMDP μ) :=
  fun _ => rfl

theorem isPayoff_bus (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {c : ℝ≥0 → ℝ} (hc : Measurable c)
    {b : ℝ} (hb : ∀ ξ, b ≤ c ξ) (RC : ℝ) : IsPayoff (busMDP μ) (busPayoff c RC) := by
  refine ⟨fun x => ?_, max (-b) |(-c 0 - RC)|, fun ξ x _ => ?_, fun ξ =>
    ⟨1, Finset.mem_univ _, ?_⟩⟩
  · unfold busPayoff
    split_ifs
    · exact measurable_const
    · exact hc.neg
  · simp only [busPayoff]
    split_ifs
    · exact (le_abs_self _).trans (le_max_right _ _)
    · exact (neg_le_neg (hb ξ)).trans (le_max_left _ _)
  · simp only [busPayoff, ↓reduceIte]
    exact (neg_le_neg (le_max_right _ _)).trans (neg_abs_le _)

/-- **Example 12.1 (Bus engine replacement)** (Strzalecki, p. 159; Rust, 1987). For a discount
factor `0 ≤ δ < 1` and a measurable maintenance cost that is bounded below, there is exactly one
bounded measurable value function. The utilities of keeping and of replacing the engine satisfy the
two equations of the example, and the probability of replacing the engine is given by the logit
formula. -/
theorem example_12_1 (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {c : ℝ≥0 → ℝ} (hc : Measurable c)
    {b : ℝ} (hb : ∀ ξ, b ≤ c ξ) (RC : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∃ V, Solves (busMDP μ) (busPayoff c RC) δ V ∧
      (∀ W, Solves (busMDP μ) (busPayoff c RC) δ W → W = V) ∧
      let u : Fin 2 → ℝ≥0 → ℝ := meanUtility (busMDP μ) (busPayoff c RC) δ V
      let U : Fin 2 → ℝ≥0 → (Fin 2 → ℝ) → ℝ := fun x ξ e => u x ξ + e x
      (∀ ξ e, U 0 ξ e = -c ξ + e 0 +
        δ * ∫ η, ∫ e', max (U 0 (ξ + η) e') (U 1 (ξ + η) e') ∂gumbelShocks (Fin 2) ∂μ) ∧
      (∀ ξ e, U 1 ξ e = -c 0 - RC + e 1 +
        δ * ∫ η, ∫ e', max (U 0 η e') (U 1 η e') ∂gumbelShocks (Fin 2) ∂μ) ∧
      ∀ ξ, mdpChoice (busMDP μ) (busPayoff c RC) δ V 1 ξ =
        Real.exp (u 1 ξ) / (Real.exp (u 0 ξ) + Real.exp (u 1 ξ)) := by
  have hL := isLogitMDP_bus μ
  obtain ⟨V, hV, hu, -⟩ := claim_12_2_value hL.shockMean (isPayoff_bus μ hc hb RC) h0 h1
  refine ⟨V, hV, hu, ?_⟩
  intro u U
  have h2 : ∀ ζ, ∫ e', max (U 0 ζ e') (U 1 ζ e') ∂gumbelShocks (Fin 2) = V ζ := by
    intro ζ
    refine Eq.trans ?_ (congrFun hV.2 ζ)
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    refine le_antisymm (max_le ?_ ?_) (Finset.sup'_le _ _ fun x _ => ?_)
    · exact Finset.le_sup' (fun x => U x ζ e) (Finset.mem_univ 0)
    · exact Finset.le_sup' (fun x => U x ζ e) (Finset.mem_univ 1)
    · rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with h | h
      · subst h
        exact le_max_left (U 0 ζ e) (U 1 ζ e)
      · subst h
        exact le_max_right (U 0 ζ e) (U 1 ζ e)
  refine ⟨fun ξ e => ?_, fun ξ e => ?_, fun ξ => ?_⟩
  · simp only [h2]
    have h3 : ∫ ζ, V ζ ∂busTransition μ 0 ξ = ∫ η, V (ξ + η) ∂μ := by
      rw [busTransition_zero, integral_map (by fun_prop) hV.1.1.aestronglyMeasurable]
    change busPayoff c RC 0 ξ + δ * ∫ ζ, V ζ ∂busTransition μ 0 ξ + e 0 = _
    rw [h3, busPayoff, ite_eq_right (by decide)]
    ring
  · simp only [h2]
    change busPayoff c RC 1 ξ + δ * ∫ ζ, V ζ ∂busTransition μ 1 ξ + e 1 = _
    rw [busTransition_one, busPayoff, ite_eq_left rfl]
    ring
  · rw [claim_12_2_logit_formula hL _ δ V (Finset.mem_univ 1)]
    congr 1
    exact Fin.sum_univ_two _

end Strzalecki.ConsiderationDynamic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Patent renewal

Strzalecki, *Stochastic Choice Theory*, Example 12.2 (p. 160), after Pakes (1986): in every period
the owner of a patent can renew it at the cost `c_t` and receive the reward `ε_t`, or let it lapse
forever. The rewards follow a Markov process.

* The horizon is finite; `renewalValue n` is the utility of renewing if `n` further periods follow,
  and `c n` is the cost in this period.
* The optimal decision has a threshold (`example_12_2_threshold`) if a higher reward today makes
  high rewards tomorrow more likely (`StochMono`). The book does not state this assumption, and
  without it the claim fails (`example_12_2_no_threshold`).
* The book says that the thresholds decrease. This is false even for independent uniform rewards and
  a constant cost (`example_12_2_decreasing_printed_false`). If the costs do not fall over time and
  the Markov process is the same in all periods, then the thresholds do not decrease
  (`example_12_2_thresholds_increase`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory

/-- The **utility of renewing the patent** in Example 12.2 (Strzalecki, p. 160) if `n` further
periods follow and the current reward is `s`: the reward minus the cost plus the discounted expected
value of the better decision in the next period, where lapsing has the value zero. -/
noncomputable def renewalValue (κ : Kernel ℝ ℝ) (c : ℕ → ℝ) (δ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => s - c 0
  | n + 1 => fun s => s - c (n + 1) + δ * ∫ t, max (renewalValue κ c δ n t) 0 ∂κ s

/-- A Markov kernel is **stochastically monotone** if a higher state today makes high states
tomorrow more likely. -/
def StochMono (κ : Kernel ℝ ℝ) : Prop :=
  ∀ s s' : ℝ, s ≤ s' → ∀ S : Set ℝ, IsUpperSet S → κ s S ≤ κ s' S

/-- The expected size of the reward tomorrow is finite and grows at most linearly in the reward
today. -/
def LinearGrowth (κ : Kernel ℝ ℝ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, Integrable id (κ s) ∧ ∫ t, |t| ∂κ s ≤ A + B * |s|

/-- **Autoregressive rewards** `ε' = a ε + η` with `a ≥ 0`, where `η` has the distribution `μ` with
a mean, are an instance of the two assumptions. -/
theorem autoregressive_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {a : ℝ} (ha : 0 ≤ a) : ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
      (∀ s, κ s = μ.map fun t => a * s + t) ∧ LinearGrowth κ ∧ StochMono κ := by
  let κ : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ μ).map fun p => a * p.1 + p.2
  have h1 : ∀ s, κ s = μ.map fun t => a * s + t := by
    intro s
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine ⟨κ, Kernel.IsMarkovKernel.map _ (by fun_prop), h1,
    ⟨∫ t, |t| ∂μ, a, integral_nonneg fun _ => abs_nonneg _, ha, fun s => ?_⟩,
    fun s s' hs S hS => ?_⟩
  · have hi : Integrable (fun t => a * s + t) μ := (integrable_const _).add hμ
    rw [h1]
    refine ⟨(integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2 hi, ?_⟩
    rw [integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
    have h2 : Integrable (fun t : ℝ => |t|) μ := hμ.abs
    refine (integral_mono hi.abs ((integrable_const (a * |s|)).add h2) fun t => ?_).trans_eq ?_
    · refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg ha]
      rfl
    · rw [integral_add' (integrable_const _) h2, integral_const, probReal_univ, one_smul, add_comm]
  · have hm : MeasurableSet S := hS.ordConnected.measurableSet
    rw [h1, h1, Measure.map_apply (by fun_prop) hm, Measure.map_apply (by fun_prop) hm]
    refine measure_mono fun t ht => hS ?_ ht
    have h2 := mul_le_mul_of_nonneg_left hs ha
    simp only
    linarith

/-- Under a stochastically monotone kernel the expectation of a nonnegative increasing function is
increasing. -/
theorem StochMono.integral_mono {κ : Kernel ℝ ℝ} (h : StochMono κ) {f : ℝ → ℝ} (hf : Monotone f)
    (h0 : ∀ t, 0 ≤ f t) (hi : ∀ s, Integrable f (κ s)) : Monotone fun s => ∫ t, f t ∂κ s := by
  intro s s' hs
  have key : ∀ s, ∫⁻ t, ENNReal.ofReal (f t) ∂κ s = ∫⁻ a in Set.Ioi (0 : ℝ), κ s {t | a < f t} :=
    fun s => lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall h0)
      hf.measurable.aemeasurable
  simp only
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
      hf.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
      hf.measurable.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal (hi s') (Filter.Eventually.of_forall h0)]
    exact ENNReal.ofReal_ne_top
  · rw [key, key]
    exact lintegral_mono fun a => h s s' hs _ fun t t' ht hat => lt_of_lt_of_le hat (hf ht)

variable {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]

/-- The utility of renewing is measurable and grows at most linearly, so that all expectations are
finite. -/
theorem renewalValue_growth (hg : LinearGrowth κ) (c : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    Measurable (renewalValue κ c δ n) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, |renewalValue κ c δ n s| ≤ A + B * |s|) ∧
      ∀ s, Integrable (fun t => max (renewalValue κ c δ n t) 0) (κ s) := by
  obtain ⟨A, B, hA, hB, hκ⟩ := hg
  have hint : ∀ {f : ℝ → ℝ}, Measurable f →
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, |f s| ≤ A + B * |s|) →
        ∀ s, Integrable (fun t => max (f t) 0) (κ s) := by
    rintro f hf ⟨A', B', -, -, hf'⟩ s
    have h1 : Integrable (fun t : ℝ => A' + B' * |t|) (κ s) :=
      (integrable_const A').add ((hκ s).1.abs.const_mul B')
    refine (Integrable.mono' h1 hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hf')).sup (integrable_const 0)
  induction n with
  | zero =>
    have hm : Measurable (renewalValue κ c δ 0) := measurable_id.sub_const (c 0)
    have hb : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, |renewalValue κ c δ 0 s| ≤ A + B * |s| := by
      refine ⟨|c 0|, 1, abs_nonneg _, zero_le_one, fun s => ?_⟩
      change |s - c 0| ≤ _
      rw [one_mul, add_comm]
      exact abs_sub s (c 0)
    exact ⟨hm, hb, hint hm hb⟩
  | succ n ih =>
    obtain ⟨hm, ⟨A', B', hA', hB', hW⟩, hi⟩ := ih
    have hmax : Measurable fun t => max (renewalValue κ c δ n t) 0 := hm.max measurable_const
    have hm' : Measurable (renewalValue κ c δ (n + 1)) :=
      (measurable_id.sub_const (c (n + 1))).add
        ((hmax.stronglyMeasurable.integral_kernel (κ := κ)).measurable.const_mul δ)
    have hb : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ s, |renewalValue κ c δ (n + 1) s| ≤ A + B * |s| := by
      refine ⟨|c (n + 1)| + |δ| * (A' + B' * A), 1 + |δ| * (B' * B), by positivity, by positivity,
        fun s => ?_⟩
      have h1 : |∫ t, max (renewalValue κ c δ n t) 0 ∂κ s| ≤ A' + B' * (A + B * |s|) := by
        have h2 : Integrable (fun t : ℝ => A' + B' * |t|) (κ s) :=
          (integrable_const A').add ((hκ s).1.abs.const_mul B')
        have h3 : |∫ t, max (renewalValue κ c δ n t) 0 ∂κ s| ≤ ∫ t, (A' + B' * |t|) ∂κ s :=
          norm_integral_le_of_norm_le (f := fun t => max (renewalValue κ c δ n t) 0) h2
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              exact max_le ((le_abs_self _).trans (hW t))
                (add_nonneg hA' (mul_nonneg hB' (abs_nonneg t))))
        refine h3.trans ?_
        have h6 : Integrable (fun t : ℝ => |t|) (κ s) := (hκ s).1.abs
        rw [integral_add (integrable_const A') (h6.const_mul B'), integral_const,
          probReal_univ, one_smul, integral_const_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hκ s).2 hB')
      have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
      change |s - c (n + 1) + δ * ∫ t, max (renewalValue κ c δ n t) 0 ∂κ s| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h5 := abs_sub s (c (n + 1))
      nlinarith
    exact ⟨hm', hb, hint hm' hb⟩

/-- The utility of renewing increases in the reward at least one for one. -/
theorem renewalValue_mono (hg : LinearGrowth κ) (hκ : StochMono κ) (c : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (n : ℕ) : Monotone fun s => renewalValue κ c δ n s - s := by
  induction n with
  | zero =>
    intro s s' _
    change s - c 0 - s ≤ s' - c 0 - s'
    linarith
  | succ n ih =>
    intro s s' hs
    have h1 : Monotone fun t => max (renewalValue κ c δ n t) 0 := by
      intro t t' ht
      have h2 := ih ht
      simp only at h2
      exact max_le_max (by linarith) le_rfl
    have h3 := mul_le_mul_of_nonneg_left (hκ.integral_mono h1 (fun _ => le_max_right _ _)
      (renewalValue_growth hg c δ n).2.2 hs) hδ
    simp only at h3
    change s - c (n + 1) + δ * _ - s ≤ s' - c (n + 1) + δ * _ - s'
    linarith

/-- The number `τ` is the **threshold** of the decision with `n` further periods: renewing is
strictly better above `τ` and strictly worse below `τ`. -/
def IsThreshold (κ : Kernel ℝ ℝ) (c : ℕ → ℝ) (δ : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  (∀ s, τ < s → 0 < renewalValue κ c δ n s) ∧ ∀ s, s < τ → renewalValue κ c δ n s < 0

/-- **Example 12.2, the optimal decision has a threshold** (Strzalecki, p. 160; Pakes, 1986), for a
stochastically monotone Markov process of the rewards and every horizon. The threshold is
deterministic, unique and at most the cost. -/
theorem example_12_2_threshold (hg : LinearGrowth κ) (hκ : StochMono κ) (c : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (n : ℕ) : ∃ τ, IsThreshold κ c δ n τ ∧ τ ≤ c n ∧
      ∀ τ', IsThreshold κ c δ n τ' → τ' = τ := by
  have hm := renewalValue_mono hg hκ c hδ n
  have hstrict : ∀ s s', s < s' → renewalValue κ c δ n s < renewalValue κ c δ n s' := by
    intro s s' hs
    have h1 := hm hs.le
    simp only at h1
    linarith
  let S : Set ℝ := {s | 0 ≤ renewalValue κ c δ n s}
  have hcS : c n ∈ S := by
    cases n with
    | zero =>
      change 0 ≤ c 0 - c 0
      rw [sub_self]
    | succ n =>
      change 0 ≤ c (n + 1) - c (n + 1) + δ * _
      rw [sub_self, zero_add]
      exact mul_nonneg hδ (integral_nonneg fun _ => le_max_right _ _)
  have hlow : BddBelow S := by
    refine ⟨min 0 (-renewalValue κ c δ n 0), fun s hs => ?_⟩
    by_contra hlt
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (not_le.1 hlt)
    have h3 := hm h1.le
    simp only at h3
    have h4 : 0 ≤ renewalValue κ c δ n s := hs
    linarith
  have hτ : IsThreshold κ c δ n (sInf S) := by
    constructor
    · intro s hs
      obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨_, hcS⟩ hs
      exact lt_of_le_of_lt ht (hstrict t s hts)
    · intro s hs
      exact not_le.1 fun h1 => absurd (csInf_le hlow h1) (not_le.2 hs)
  refine ⟨sInf S, hτ, csInf_le hlow hcS, fun τ' hτ' => ?_⟩
  rcases lt_trichotomy τ' (sInf S) with h1 | h1 | h1
  · obtain ⟨s, h2, h3⟩ := exists_between h1
    exact absurd (hτ'.1 s h2) (not_lt.2 (hτ.2 s h3).le)
  · exact h1
  · obtain ⟨s, h2, h3⟩ := exists_between h1
    exact absurd (hτ.1 s h2) (not_lt.2 (hτ'.2 s h3).le)

/-- **Example 12.2, the thresholds do not decrease over time** if the cost of renewing does not
fall over time and the Markov process of the rewards is the same in all periods: with `n + 1`
further periods the threshold is at most as high as with `n` further periods. -/
theorem example_12_2_thresholds_increase (hg : LinearGrowth κ) {c : ℕ → ℝ} (hc : Antitone c)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} {τ τ' : ℝ} (hτ : IsThreshold κ c δ n τ)
    (hτ' : IsThreshold κ c δ (n + 1) τ') : τ' ≤ τ := by
  have key : ∀ n s, renewalValue κ c δ n s ≤ renewalValue κ c δ (n + 1) s := by
    intro n
    induction n with
    | zero =>
      intro s
      have h1 : 0 ≤ δ * ∫ t, max (renewalValue κ c δ 0 t) 0 ∂κ s :=
        mul_nonneg hδ (integral_nonneg fun _ => le_max_right _ _)
      have h2 := hc (Nat.zero_le 1)
      change s - c 0 ≤ s - c 1 + _
      linarith
    | succ n ih =>
      intro s
      have h1 := mul_le_mul_of_nonneg_left (integral_mono
        ((renewalValue_growth hg c δ n).2.2 s) ((renewalValue_growth hg c δ (n + 1)).2.2 s)
          fun t => max_le_max (ih t) le_rfl) hδ
      have h2 := hc (Nat.le_succ (n + 1))
      change s - c (n + 1) + δ * _ ≤ s - c (n + 2) + δ * _
      linarith
  by_contra hlt
  obtain ⟨s, h1, h2⟩ := exists_between (not_le.1 hlt)
  exact absurd ((hτ.1 s h1).trans_le (key n s)) (not_lt.2 (hτ'.2 s h2).le)

omit κ in
theorem integral_uniform_option : ∫ t, max (t - 1 / 2) 0 ∂uniformLaw = 1 / 8 := by
  have hc : Continuous fun t : ℝ => max (t - 1 / 2) 0 := by fun_prop
  rw [integral_uniformLaw, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ t in (0 : ℝ)..1 / 2, max (t - 1 / 2) 0 = ∫ _ in (0 : ℝ)..1 / 2, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact max_eq_right (by linarith [ht.2])
  have h2 : ∫ t in (1 / 2 : ℝ)..1, max (t - 1 / 2) 0 = ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact max_eq_left (by linarith [ht.1])
  rw [h1, h2, intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_sub (by simp)
    (by simp), integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

omit κ in
/-- **The thresholds need not decrease** (Strzalecki, p. 160, claims that they do): for two periods,
independent rewards that are uniform on `[0, 1]`, the constant cost `1/2` and no discounting, the
threshold is `3/8` in the first period and `1/2` in the second period. The process satisfies the
assumptions of `example_12_2_threshold`. -/
theorem example_12_2_decreasing_printed_false :
    letI := isProbabilityMeasure_uniformLaw
    LinearGrowth (Kernel.const ℝ uniformLaw) ∧ StochMono (Kernel.const ℝ uniformLaw) ∧
      IsThreshold (Kernel.const ℝ uniformLaw) (fun _ => 1 / 2) 1 1 (3 / 8) ∧
      IsThreshold (Kernel.const ℝ uniformLaw) (fun _ => 1 / 2) 1 0 (1 / 2) := by
  have h0 := isProbabilityMeasure_uniformLaw
  have h1 : ∀ s, renewalValue (Kernel.const ℝ uniformLaw) (fun _ => 1 / 2) 1 1 s = s - 3 / 8 := by
    intro s
    change s - 1 / 2 + 1 * ∫ t, max (t - 1 / 2) 0 ∂Kernel.const ℝ uniformLaw s = _
    rw [Kernel.const_apply, integral_uniform_option]
    ring
  refine ⟨⟨∫ t, |t| ∂uniformLaw, 0, integral_nonneg fun _ => abs_nonneg _, le_rfl, fun s => ?_⟩,
    fun s s' _ S _ => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rw [Kernel.const_apply, zero_mul, add_zero]
    exact ⟨integrable_uniformLaw, le_rfl⟩
  · rw [Kernel.const_apply, Kernel.const_apply]
  · rw [h1]
    linarith
  · rw [h1]
    linarith
  · exact sub_pos.2 hs
  · exact sub_neg.2 hs

omit κ in
/-- **Without stochastic monotonicity there need not be a threshold**: if the reward `s` today
implies the reward `-2s` tomorrow, the costs are `1` today and `0` tomorrow, and there is no
discounting, then the owner renews for `s = -2` and lets the patent lapse for `s = 0`. -/
theorem example_12_2_no_threshold :
    let κ : Kernel ℝ ℝ := Kernel.deterministic (fun s => -2 * s) (by fun_prop)
    LinearGrowth κ ∧ ¬ ∃ τ, IsThreshold κ (fun n => n) 1 1 τ := by
  intro κ
  have h1 : ∀ s, renewalValue κ (fun n => n) 1 1 s = s - 1 + max (-2 * s) 0 := by
    intro s
    have hm : StronglyMeasurable fun t : ℝ => max (t - ((0 : ℕ) : ℝ)) 0 :=
      (by fun_prop : Measurable fun t : ℝ => max (t - ((0 : ℕ) : ℝ)) 0).stronglyMeasurable
    change s - ((1 : ℕ) : ℝ) + 1 * ∫ t, max (t - ((0 : ℕ) : ℝ)) 0 ∂κ s = _
    rw [Kernel.integral_deterministic' (by fun_prop) hm]
    simp
  refine ⟨⟨0, 2, le_rfl, two_pos.le, fun s => ?_⟩, ?_⟩
  · have hs : StronglyMeasurable fun t : ℝ => |t| := continuous_abs.stronglyMeasurable
    refine ⟨?_, ?_⟩
    · rw [Kernel.deterministic_apply]
      exact integrable_dirac (by finiteness)
    · rw [Kernel.integral_deterministic' (by fun_prop) hs, abs_mul, abs_neg, abs_two, zero_add]
  · rintro ⟨τ, h2, h3⟩
    have h4 : 0 < renewalValue κ (fun n => n) 1 1 (-2) := by
      rw [h1]
      norm_num
    have h5 : renewalValue κ (fun n => n) 1 1 0 < 0 := by
      rw [h1]
      norm_num
    have h6 : τ ≤ -2 := not_lt.1 fun h => lt_asymm h4 (h3 _ h)
    have h7 : 0 ≤ τ := not_lt.1 fun h => lt_asymm h5 (h2 _ h)
    linarith

end Strzalecki.ConsiderationDynamic

set_option linter.style.longLine false
#print axioms Strzalecki.ConsiderationDynamic.defaultMenus
#print axioms Strzalecki.ConsiderationDynamic.mem_defaultMenus
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.mk
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.isProb
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.measurable
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.mem
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.subset
#print axioms Strzalecki.ConsiderationDynamic.considerationLaw
#print axioms Strzalecki.ConsiderationDynamic.choiceEvent
#print axioms Strzalecki.ConsiderationDynamic.RCRep
#print axioms Strzalecki.ConsiderationDynamic.RCRep.mk
#print axioms Strzalecki.ConsiderationDynamic.RCRep.consideration
#print axioms Strzalecki.ConsiderationDynamic.RCRep.measurable
#print axioms Strzalecki.ConsiderationDynamic.RCRep.prob_eq
#print axioms Strzalecki.ConsiderationDynamic.HasRC
#print axioms Strzalecki.ConsiderationDynamic.IndependentTastes
#print axioms Strzalecki.ConsiderationDynamic.independentTastes_const
#print axioms Strzalecki.ConsiderationDynamic.considerationLaw_nonneg
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.law_eq_zero
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.law_eq_zero_of_not_subset
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.real_inter
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.real_setOf
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.sum_law
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.real_choiceEvent
#print axioms Strzalecki.ConsiderationDynamic.RCRep.det
#print axioms Strzalecki.ConsiderationDynamic.exists_consideration
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.prod
#print axioms Strzalecki.ConsiderationDynamic.exists_rcRep_det
#print axioms Strzalecki.ConsiderationDynamic.exists_scf_of_injective
#print axioms Strzalecki.ConsiderationDynamic.RCRep.default
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_no_bite
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_no_bite_rc
#print axioms Strzalecki.ConsiderationDynamic.IsAttention
#print axioms Strzalecki.ConsiderationDynamic.IsAttention.mk
#print axioms Strzalecki.ConsiderationDynamic.IsAttention.nonneg
#print axioms Strzalecki.ConsiderationDynamic.IsAttention.le_one
#print axioms Strzalecki.ConsiderationDynamic.IsAttention.default
#print axioms Strzalecki.ConsiderationDynamic.IndependentLaw
#print axioms Strzalecki.ConsiderationDynamic.HasIRC
#print axioms Strzalecki.ConsiderationDynamic.sum_default_subsets
#print axioms Strzalecki.ConsiderationDynamic.sum_independent
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_only_default
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_independent
#print axioms Strzalecki.ConsiderationDynamic.independentWeights
#print axioms Strzalecki.ConsiderationDynamic.independentWeights_nonneg
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_irc_distribution
#print axioms Strzalecki.ConsiderationDynamic.traceMenu
#print axioms Strzalecki.ConsiderationDynamic.mem_traceMenu
#print axioms Strzalecki.ConsiderationDynamic.HasCRC
#print axioms Strzalecki.ConsiderationDynamic.HasCRCSet
#print axioms Strzalecki.ConsiderationDynamic.hasCRCSet_iff
#print axioms Strzalecki.ConsiderationDynamic.luceTotal
#print axioms Strzalecki.ConsiderationDynamic.LuceLaw
#print axioms Strzalecki.ConsiderationDynamic.HasLRC
#print axioms Strzalecki.ConsiderationDynamic.luceTotal_pos
#print axioms Strzalecki.ConsiderationDynamic.definition_11_7_printed_false
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_lrc_distribution
#print axioms Strzalecki.ConsiderationDynamic.isRandomConsideration_trace
#print axioms Strzalecki.ConsiderationDynamic.default_mem_of_trace
#print axioms Strzalecki.ConsiderationDynamic.measurableSet_mem_of_trace
#print axioms Strzalecki.ConsiderationDynamic.exists_independent_set
#print axioms Strzalecki.ConsiderationDynamic.RCRep.transfer
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_6_irc_crc_set
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_6_irc_crc
#print axioms Strzalecki.ConsiderationDynamic.HasDefaultRU
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_6_crc_ru_set
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_6_crc_ru
#print axioms Strzalecki.ConsiderationDynamic.hasDefaultRU_iff
#print axioms Strzalecki.ConsiderationDynamic.HasDefaultRU.regular
#print axioms Strzalecki.ConsiderationDynamic.correlatedUtility
#print axioms Strzalecki.ConsiderationDynamic.correlatedMenu
#print axioms Strzalecki.ConsiderationDynamic.correlatedAttention
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_6_printed_false
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_6_infinite_false
#print axioms Strzalecki.ConsiderationDynamic.sleepingSet
#print axioms Strzalecki.ConsiderationDynamic.example_11_4
#print axioms Strzalecki.ConsiderationDynamic.example_11_4_not_independent
#print axioms Strzalecki.ConsiderationDynamic.example_11_4_not_irc
#print axioms Strzalecki.ConsiderationDynamic.MonotoneLaw
#print axioms Strzalecki.ConsiderationDynamic.HasMRC
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_irc_monotone
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_crc_monotone
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_lrc_monotone
#print axioms Strzalecki.ConsiderationDynamic.remark_11_10
#print axioms Strzalecki.ConsiderationDynamic.RanksLast
#print axioms Strzalecki.ConsiderationDynamic.eq_of_luceTotal_eq
#print axioms Strzalecki.ConsiderationDynamic.RCRep.pair
#print axioms Strzalecki.ConsiderationDynamic.pair_sdiff_default
#print axioms Strzalecki.ConsiderationDynamic.IsRandomConsideration.real_split
#print axioms Strzalecki.ConsiderationDynamic.RCRep.triple
#print axioms Strzalecki.ConsiderationDynamic.RCRep.compare
#print axioms Strzalecki.ConsiderationDynamic.lt_iff_of_no_reversal
#print axioms Strzalecki.ConsiderationDynamic.ordinal_of_pairs
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_i_domain
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_i
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_i_zero_false
#print axioms Strzalecki.ConsiderationDynamic.luceTotal_trace
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_ii_domain
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_ii
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_ii_finite
#print axioms Strzalecki.ConsiderationDynamic.exclusiveSet
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_ii_printed_false
#print axioms Strzalecki.ConsiderationDynamic.LuceLaw.real_setOf
#print axioms Strzalecki.ConsiderationDynamic.LuceLaw.default
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_iii_domain
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_9_iii
#print axioms Strzalecki.ConsiderationDynamic.exists_lrc
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_domain_weights
#print axioms Strzalecki.ConsiderationDynamic.oddsWeights
#print axioms Strzalecki.ConsiderationDynamic.independentLaw_luceLaw
#print axioms Strzalecki.ConsiderationDynamic.luceTotal_eq_prod
#print axioms Strzalecki.ConsiderationDynamic.RCRep.best
#print axioms Strzalecki.ConsiderationDynamic.LuceLaw.real_mem
#print axioms Strzalecki.ConsiderationDynamic.luceTotal_singleton
#print axioms Strzalecki.ConsiderationDynamic.luceTotal_pair
#print axioms Strzalecki.ConsiderationDynamic.independentLaw_of_default
#print axioms Strzalecki.ConsiderationDynamic.independentLaw_of_factor
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_given_representation
#print axioms Strzalecki.ConsiderationDynamic.LuceLaw.no_tie
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_8_if
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_8_only_if
#print axioms Strzalecki.ConsiderationDynamic.HasDetIRC
#print axioms Strzalecki.ConsiderationDynamic.HasDetCRC
#print axioms Strzalecki.ConsiderationDynamic.HasDetLRC
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_8
#print axioms Strzalecki.ConsiderationDynamic.HasLRC.default_pos
#print axioms Strzalecki.ConsiderationDynamic.proposition_11_8_one_false
#print axioms Strzalecki.ConsiderationDynamic.allMenus
#print axioms Strzalecki.ConsiderationDynamic.RevealedPreferred
#print axioms Strzalecki.ConsiderationDynamic.IsMRCUtility
#print axioms Strzalecki.ConsiderationDynamic.hasMRC_iff
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_mrc_revealed
#print axioms Strzalecki.ConsiderationDynamic.notBetter
#print axioms Strzalecki.ConsiderationDynamic.isMRCUtility_of_agrees
#print axioms Strzalecki.ConsiderationDynamic.exists_utility_of_acyclic
#print axioms Strzalecki.ConsiderationDynamic.acyclic_insert
#print axioms Strzalecki.ConsiderationDynamic.mrc_transGen
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_mrc_iff_acyclic
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_mrc_identified
#print axioms Strzalecki.ConsiderationDynamic.chainProbabilities
#print axioms Strzalecki.ConsiderationDynamic.chainChoice
#print axioms Strzalecki.ConsiderationDynamic.claim_11_2_mrc_identified_printed_false
#print axioms Strzalecki.ConsiderationDynamic.AttributeChoice
#print axioms Strzalecki.ConsiderationDynamic.AttributeChoice.mk
#print axioms Strzalecki.ConsiderationDynamic.AttributeChoice.P
#print axioms Strzalecki.ConsiderationDynamic.AttributeChoice.nonneg
#print axioms Strzalecki.ConsiderationDynamic.AttributeChoice.sum_eq_one
#print axioms Strzalecki.ConsiderationDynamic.RCAttributesRep
#print axioms Strzalecki.ConsiderationDynamic.RCAttributesRep.mk
#print axioms Strzalecki.ConsiderationDynamic.RCAttributesRep.isProb
#print axioms Strzalecki.ConsiderationDynamic.RCAttributesRep.measurable_set
#print axioms Strzalecki.ConsiderationDynamic.RCAttributesRep.mem
#print axioms Strzalecki.ConsiderationDynamic.RCAttributesRep.measurable
#print axioms Strzalecki.ConsiderationDynamic.RCAttributesRep.prob_eq
#print axioms Strzalecki.ConsiderationDynamic.claim_11_3_no_bite
#print axioms Strzalecki.ConsiderationDynamic.definition_11_12_printed_false
#print axioms Strzalecki.ConsiderationDynamic.claim_11_3_average
#print axioms Strzalecki.ConsiderationDynamic.claim_11_3_average_scf
#print axioms Strzalecki.ConsiderationDynamic.sleepingLogit
#print axioms Strzalecki.ConsiderationDynamic.claim_11_3_asymmetric_partials
#print axioms Strzalecki.ConsiderationDynamic.usefulAspects
#print axioms Strzalecki.ConsiderationDynamic.mem_usefulAspects
#print axioms Strzalecki.ConsiderationDynamic.withAspect
#print axioms Strzalecki.ConsiderationDynamic.mem_withAspect
#print axioms Strzalecki.ConsiderationDynamic.IsEBAAt
#print axioms Strzalecki.ConsiderationDynamic.IsEBA
#print axioms Strzalecki.ConsiderationDynamic.withAspect_ssubset
#print axioms Strzalecki.ConsiderationDynamic.eba_unique
#print axioms Strzalecki.ConsiderationDynamic.hasUtilityRep_mixture
#print axioms Strzalecki.ConsiderationDynamic.firstAspect
#print axioms Strzalecki.ConsiderationDynamic.firstAspect_spec
#print axioms Strzalecki.ConsiderationDynamic.exists_firstAspect
#print axioms Strzalecki.ConsiderationDynamic.exists_uniform_scf
#print axioms Strzalecki.ConsiderationDynamic.exists_eba
#print axioms Strzalecki.ConsiderationDynamic.claim_11_4_eba_exists_unique
#print axioms Strzalecki.ConsiderationDynamic.claim_11_4_eba_random_utility
#print axioms Strzalecki.ConsiderationDynamic.FullSupport
#print axioms Strzalecki.ConsiderationDynamic.UnboundedSupport
#print axioms Strzalecki.ConsiderationDynamic.diffProb
#print axioms Strzalecki.ConsiderationDynamic.gain
#print axioms Strzalecki.ConsiderationDynamic.FullSupport.unbounded
#print axioms Strzalecki.ConsiderationDynamic.UnboundedSupport.exists_gap
#print axioms Strzalecki.ConsiderationDynamic.integrable_diff
#print axioms Strzalecki.ConsiderationDynamic.integrable_gain
#print axioms Strzalecki.ConsiderationDynamic.gain_nonneg
#print axioms Strzalecki.ConsiderationDynamic.gain_mono
#print axioms Strzalecki.ConsiderationDynamic.integral_diff
#print axioms Strzalecki.ConsiderationDynamic.gain_neg
#print axioms Strzalecki.ConsiderationDynamic.real_rectangle
#print axioms Strzalecki.ConsiderationDynamic.FullSupport.diff_pos
#print axioms Strzalecki.ConsiderationDynamic.UnboundedSupport.diff_pos
#print axioms Strzalecki.ConsiderationDynamic.diff_near_zero
#print axioms Strzalecki.ConsiderationDynamic.gain_pos
#print axioms Strzalecki.ConsiderationDynamic.gain_strictConvexOn
#print axioms Strzalecki.ConsiderationDynamic.gain_strictMono
#print axioms Strzalecki.ConsiderationDynamic.diffProb_mono
#print axioms Strzalecki.ConsiderationDynamic.diffProb_lt
#print axioms Strzalecki.ConsiderationDynamic.FullSupport.diffProb_strictMono
#print axioms Strzalecki.ConsiderationDynamic.UnboundedSupport.diffProb_pos
#print axioms Strzalecki.ConsiderationDynamic.integrable_scaled
#print axioms Strzalecki.ConsiderationDynamic.scaled_prod
#print axioms Strzalecki.ConsiderationDynamic.diffProb_scaled
#print axioms Strzalecki.ConsiderationDynamic.gain_scaled
#print axioms Strzalecki.ConsiderationDynamic.FullSupport.scaled
#print axioms Strzalecki.ConsiderationDynamic.iidShocks
#print axioms Strzalecki.ConsiderationDynamic.isProbabilityMeasure_iidShocks
#print axioms Strzalecki.ConsiderationDynamic.iidShocks_eval
#print axioms Strzalecki.ConsiderationDynamic.iidShocks_pair
#print axioms Strzalecki.ConsiderationDynamic.iidShocks_box
#print axioms Strzalecki.ConsiderationDynamic.integrable_shock
#print axioms Strzalecki.ConsiderationDynamic.integral_shock
#print axioms Strzalecki.ConsiderationDynamic.surplus_single
#print axioms Strzalecki.ConsiderationDynamic.surplus_pair
#print axioms Strzalecki.ConsiderationDynamic.choice_pair
#print axioms Strzalecki.ConsiderationDynamic.half_lt_choice_pair
#print axioms Strzalecki.ConsiderationDynamic.isProper_iid
#print axioms Strzalecki.ConsiderationDynamic.exists_iid_rep
#print axioms Strzalecki.ConsiderationDynamic.fullSupport_gumbel
#print axioms Strzalecki.ConsiderationDynamic.integrable_gumbel
#print axioms Strzalecki.ConsiderationDynamic.measurable_menu_max
#print axioms Strzalecki.ConsiderationDynamic.integrable_menu_max
#print axioms Strzalecki.ConsiderationDynamic.surplus_strictMono
#print axioms Strzalecki.ConsiderationDynamic.gumbel_max_law
#print axioms Strzalecki.ConsiderationDynamic.gumbel_surplus
#print axioms Strzalecki.ConsiderationDynamic.gumbel_choice
#print axioms Strzalecki.ConsiderationDynamic.Node
#print axioms Strzalecki.ConsiderationDynamic.act
#print axioms Strzalecki.ConsiderationDynamic.payoff
#print axioms Strzalecki.ConsiderationDynamic.treeValue
#print axioms Strzalecki.ConsiderationDynamic.ADRURep
#print axioms Strzalecki.ConsiderationDynamic.IIDRep
#print axioms Strzalecki.ConsiderationDynamic.DynamicLogitRep
#print axioms Strzalecki.ConsiderationDynamic.treeValue_zero
#print axioms Strzalecki.ConsiderationDynamic.treeValue_act
#print axioms Strzalecki.ConsiderationDynamic.act_injective
#print axioms Strzalecki.ConsiderationDynamic.exists_iidRep
#print axioms Strzalecki.ConsiderationDynamic.exists_dynamicLogit
#print axioms Strzalecki.ConsiderationDynamic.futureValue
#print axioms Strzalecki.ConsiderationDynamic.claim_12_5_delta_not_identified
#print axioms Strzalecki.ConsiderationDynamic.WeakPreferenceForFlexibility
#print axioms Strzalecki.ConsiderationDynamic.claim_12_5_weak_flexibility
#print axioms Strzalecki.ConsiderationDynamic.axiom_12_3_delta_zero_false
#print axioms Strzalecki.ConsiderationDynamic.DynamicLogitRep.formula
#print axioms Strzalecki.ConsiderationDynamic.claim_12_5_logit_iia
#print axioms Strzalecki.ConsiderationDynamic.Recursivity
#print axioms Strzalecki.ConsiderationDynamic.claim_12_5_logit_recursivity
#print axioms Strzalecki.ConsiderationDynamic.claim_12_5_logit_axioms
#print axioms Strzalecki.ConsiderationDynamic.axiom_12_4_delta_zero_false
#print axioms Strzalecki.ConsiderationDynamic.claim_12_5_identified
#print axioms Strzalecki.ConsiderationDynamic.claim_12_5_logit_identified
#print axioms Strzalecki.ConsiderationDynamic.uniformLaw
#print axioms Strzalecki.ConsiderationDynamic.isProbabilityMeasure_uniformLaw
#print axioms Strzalecki.ConsiderationDynamic.nullSingletonClass_uniformLaw
#print axioms Strzalecki.ConsiderationDynamic.integrable_uniformLaw
#print axioms Strzalecki.ConsiderationDynamic.integral_uniformLaw
#print axioms Strzalecki.ConsiderationDynamic.gain_uniform_zero
#print axioms Strzalecki.ConsiderationDynamic.gain_uniform_of_one_le
#print axioms Strzalecki.ConsiderationDynamic.diffProb_uniform_of_lt
#print axioms Strzalecki.ConsiderationDynamic.uniformLaw_real_Iic
#print axioms Strzalecki.ConsiderationDynamic.recursivityPayoff
#print axioms Strzalecki.ConsiderationDynamic.claim_12_5_recursivity_not_iid
#print axioms Strzalecki.ConsiderationDynamic.integral_id_mul_exp_neg_mul_sq
#print axioms Strzalecki.ConsiderationDynamic.gaussian_diff
#print axioms Strzalecki.ConsiderationDynamic.gain_gaussian
#print axioms Strzalecki.ConsiderationDynamic.claim_12_6_normal_option_value
#print axioms Strzalecki.ConsiderationDynamic.oneMenu
#print axioms Strzalecki.ConsiderationDynamic.twoMenu
#print axioms Strzalecki.ConsiderationDynamic.mem_oneMenu
#print axioms Strzalecki.ConsiderationDynamic.mem_twoMenu
#print axioms Strzalecki.ConsiderationDynamic.surplus_twoMenu
#print axioms Strzalecki.ConsiderationDynamic.act_oneMenu_ne
#print axioms Strzalecki.ConsiderationDynamic.smaller_menu_prob
#print axioms Strzalecki.ConsiderationDynamic.proposition_12_5
#print axioms Strzalecki.ConsiderationDynamic.proposition_12_5_delta_zero_false
#print axioms Strzalecki.ConsiderationDynamic.proposition_12_5_bounded_false
#print axioms Strzalecki.ConsiderationDynamic.early
#print axioms Strzalecki.ConsiderationDynamic.late
#print axioms Strzalecki.ConsiderationDynamic.act_oneMenu_injective
#print axioms Strzalecki.ConsiderationDynamic.early_ne_late
#print axioms Strzalecki.ConsiderationDynamic.early_late_value
#print axioms Strzalecki.ConsiderationDynamic.early_prob
#print axioms Strzalecki.ConsiderationDynamic.gain_discount_pos
#print axioms Strzalecki.ConsiderationDynamic.gain_discount_strictAnti
#print axioms Strzalecki.ConsiderationDynamic.proposition_12_6
#print axioms Strzalecki.ConsiderationDynamic.proposition_12_6_scale
#print axioms Strzalecki.ConsiderationDynamic.proposition_12_6_ties
#print axioms Strzalecki.ConsiderationDynamic.proposition_12_6_boundary
#print axioms Strzalecki.ConsiderationDynamic.proposition_12_6_bounded_false
#print axioms Strzalecki.ConsiderationDynamic.claim_12_6_early_max
#print axioms Strzalecki.ConsiderationDynamic.claim_12_6_late_preferred
#print axioms Strzalecki.ConsiderationDynamic.claim_12_6_perfect_forecast
#print axioms Strzalecki.ConsiderationDynamic.average_mem_Ioo
#print axioms Strzalecki.ConsiderationDynamic.claim_12_6_mixture_flexibility
#print axioms Strzalecki.ConsiderationDynamic.claim_12_6_mixture_scale
#print axioms Strzalecki.ConsiderationDynamic.claim_12_6_mixture_early
#print axioms Strzalecki.ConsiderationDynamic.typeChoice
#print axioms Strzalecki.ConsiderationDynamic.measurableSet_typeEvent
#print axioms Strzalecki.ConsiderationDynamic.measurable_typeChoice
#print axioms Strzalecki.ConsiderationDynamic.claim_12_1_spurious_dependence
#print axioms Strzalecki.ConsiderationDynamic.claim_12_1_conditional_logit
#print axioms Strzalecki.ConsiderationDynamic.BddMeas
#print axioms Strzalecki.ConsiderationDynamic.bddMeas_const
#print axioms Strzalecki.ConsiderationDynamic.BddMeas.add
#print axioms Strzalecki.ConsiderationDynamic.BddMeas.const_mul
#print axioms Strzalecki.ConsiderationDynamic.BddMeas.sub
#print axioms Strzalecki.ConsiderationDynamic.BddMeas.integrable
#print axioms Strzalecki.ConsiderationDynamic.abs_average_le
#print axioms Strzalecki.ConsiderationDynamic.BddMeas.average
#print axioms Strzalecki.ConsiderationDynamic.eq_zero_of_geometric
#print axioms Strzalecki.ConsiderationDynamic.exists_bounded_fixedPoint
#print axioms Strzalecki.ConsiderationDynamic.MDP
#print axioms Strzalecki.ConsiderationDynamic.MDP.mk
#print axioms Strzalecki.ConsiderationDynamic.MDP.menu
#print axioms Strzalecki.ConsiderationDynamic.MDP.measurable_menu
#print axioms Strzalecki.ConsiderationDynamic.MDP.trans
#print axioms Strzalecki.ConsiderationDynamic.MDP.trans_markov
#print axioms Strzalecki.ConsiderationDynamic.MDP.shock
#print axioms Strzalecki.ConsiderationDynamic.MDP.shock_markov
#print axioms Strzalecki.ConsiderationDynamic.ShockMean
#print axioms Strzalecki.ConsiderationDynamic.IsPayoff
#print axioms Strzalecki.ConsiderationDynamic.meanUtility
#print axioms Strzalecki.ConsiderationDynamic.bellman
#print axioms Strzalecki.ConsiderationDynamic.Solves
#print axioms Strzalecki.ConsiderationDynamic.mdpChoice
#print axioms Strzalecki.ConsiderationDynamic.measurable_meanUtility
#print axioms Strzalecki.ConsiderationDynamic.measurable_max
#print axioms Strzalecki.ConsiderationDynamic.integrable_max
#print axioms Strzalecki.ConsiderationDynamic.bellman_bddMeas
#print axioms Strzalecki.ConsiderationDynamic.bellman_contraction
#print axioms Strzalecki.ConsiderationDynamic.claim_12_2_value
#print axioms Strzalecki.ConsiderationDynamic.finiteValue
#print axioms Strzalecki.ConsiderationDynamic.claim_12_2_finite_value
#print axioms Strzalecki.ConsiderationDynamic.claim_12_2_bellman
#print axioms Strzalecki.ConsiderationDynamic.claim_12_2_history_independent
#print axioms Strzalecki.ConsiderationDynamic.claim_12_4_delta_not_identified
#print axioms Strzalecki.ConsiderationDynamic.claim_12_4_shift
#print axioms Strzalecki.ConsiderationDynamic.IsLogitMDP
#print axioms Strzalecki.ConsiderationDynamic.IsLogitMDP.shockMean
#print axioms Strzalecki.ConsiderationDynamic.claim_12_2_logit_formula
#print axioms Strzalecki.ConsiderationDynamic.claim_12_2_hotz_miller
#print axioms Strzalecki.ConsiderationDynamic.eq_zero_of_discounted
#print axioms Strzalecki.ConsiderationDynamic.claim_12_4_equivalent_payoffs
#print axioms Strzalecki.ConsiderationDynamic.claim_12_4_count
#print axioms Strzalecki.ConsiderationDynamic.claim_12_4_reference_action
#print axioms Strzalecki.ConsiderationDynamic.claim_12_4_normalisation
#print axioms Strzalecki.ConsiderationDynamic.gumbelShocks
#print axioms Strzalecki.ConsiderationDynamic.isProbabilityMeasure_gumbelShocks
#print axioms Strzalecki.ConsiderationDynamic.busTransition
#print axioms Strzalecki.ConsiderationDynamic.busTransition_one
#print axioms Strzalecki.ConsiderationDynamic.busTransition_zero
#print axioms Strzalecki.ConsiderationDynamic.busMDP
#print axioms Strzalecki.ConsiderationDynamic.busPayoff
#print axioms Strzalecki.ConsiderationDynamic.isLogitMDP_bus
#print axioms Strzalecki.ConsiderationDynamic.isPayoff_bus
#print axioms Strzalecki.ConsiderationDynamic.example_12_1
#print axioms Strzalecki.ConsiderationDynamic.renewalValue
#print axioms Strzalecki.ConsiderationDynamic.StochMono
#print axioms Strzalecki.ConsiderationDynamic.LinearGrowth
#print axioms Strzalecki.ConsiderationDynamic.autoregressive_kernel
#print axioms Strzalecki.ConsiderationDynamic.StochMono.integral_mono
#print axioms Strzalecki.ConsiderationDynamic.renewalValue_growth
#print axioms Strzalecki.ConsiderationDynamic.renewalValue_mono
#print axioms Strzalecki.ConsiderationDynamic.IsThreshold
#print axioms Strzalecki.ConsiderationDynamic.example_12_2_threshold
#print axioms Strzalecki.ConsiderationDynamic.example_12_2_thresholds_increase
#print axioms Strzalecki.ConsiderationDynamic.integral_uniform_option
#print axioms Strzalecki.ConsiderationDynamic.example_12_2_decreasing_printed_false
#print axioms Strzalecki.ConsiderationDynamic.example_12_2_no_threshold
