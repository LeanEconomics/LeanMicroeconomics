/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import StrzaleckiConsiderationDynamic.ConsiderationRelations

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
