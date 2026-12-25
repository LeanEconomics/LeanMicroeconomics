/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.ProductMeasure
import StrzaleckiRandomUtility.StochasticChoice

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
