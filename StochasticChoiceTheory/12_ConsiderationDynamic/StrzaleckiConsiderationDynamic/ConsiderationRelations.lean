/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import StrzaleckiConsiderationDynamic.ConsiderationSets
import StrzaleckiRandomUtility.RandomUtilityForms
import StrzaleckiRandomUtility.TieBreaking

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
