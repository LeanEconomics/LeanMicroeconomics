/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.AdditiveFlexibility
import DynamicChoice.MenuExamples
import StrzaleckiMenusExpectations.DekelLipmanRustichini

/-!
# Preference for flexibility and the Koopmans representation

Strzalecki, *Stochastic Choice Theory*, Section 8.2.1 (pp. 114-115). The primitive is a preference
over the nonempty finite menus of a set `X`.

* `KoopmansRep` is Definition 8.3, `PreferenceForFlexibility` and `Modularity` are Axioms 8.4
  and 8.5.
* `theorem_8_6` is the theorem of Kreps (1979) for a finite set of alternatives. Sufficiency uses
  the additive representation `Kreps.DynamicChoice.problem_7_4_additive_iff` of Volume 1, whose
  finite sum is turned into an expectation. Necessity holds for all sets and all state spaces.
* `claim_8_2_dominated` is the remark on p. 114: adding items has no value iff with probability one
  each of them is dominated by an item of the menu.
* `claim_8_2_temptation`: agents who foresee their temptation, or who resist it at a cost, violate
  Preference for Flexibility (p. 115); the two agents are those of the examples in Volume 1.
* `claim_8_2_not_identified` is the remark on p. 115: neither the distribution of the utility nor
  the set of preferences is identified.
-/

namespace Strzalecki.MenusExpectations

open MeasureTheory Kreps.DynamicChoice

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → X → ℝ}
  {r : Menu X → Menu X → Prop}

variable (P U r) in
/-- **Definition 8.3** (Strzalecki, p. 115): the random utility `U` on `(Ω, P)` is a **Koopmans
representation** of the preference `r` over menus: `V(A) = E max_{x ∈ A} U(x)` is well defined and
represents `r`. -/
structure KoopmansRep : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable U
  integrable : ∀ A : Menu X, Integrable (fun ω => menuValue (U ω) A) P
  represents : ∀ A B : Menu X,
    r A B ↔ ∫ ω, menuValue (U ω) B ∂P ≤ ∫ ω, menuValue (U ω) A ∂P

/-- The preference `r` **has a Koopmans representation**. -/
def HasKoopmans (r : Menu X → Menu X → Prop) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ), KoopmansRep P U r

/-- **Axiom 8.4, Preference for Flexibility** (Strzalecki, p. 115): if `A ⊇ B`, then `A ≽ B`. -/
def PreferenceForFlexibility (r : Menu X → Menu X → Prop) : Prop :=
  ∀ A B : Menu X, B.1 ⊆ A.1 → r A B

/-- **Axiom 8.5, Modularity** (Strzalecki, p. 115): if `A ∼ A ∪ B`, then `A ∪ C ∼ A ∪ B ∪ C`. -/
def Modularity (r : Menu X → Menu X → Prop) : Prop :=
  ∀ A B C : Menu X, Indifferent r A (menuUnion A B) →
    Indifferent r (menuUnion A C) (menuUnion (menuUnion A B) C)

theorem KoopmansRep.flexibility (h : KoopmansRep P U r) : PreferenceForFlexibility r :=
  fun A B hAB => (h.represents A B).2 (integral_mono (h.integrable B) (h.integrable A)
    fun ω => menuValue_mono (U ω) hAB)

theorem KoopmansRep.rational (h : KoopmansRep P U r) : Rational r := by
  refine ⟨fun A B => ?_, fun A B C h1 h2 => ?_⟩
  · rw [h.represents, h.represents]
    exact le_total _ _
  · rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1

/-- Adding `B` to `A` has no value iff with probability one the maximum does not change. -/
theorem KoopmansRep.indifferent_union_iff (h : KoopmansRep P U r) (A B : Menu X) :
    Indifferent r A (menuUnion A B) ↔
      ∀ᵐ ω ∂P, menuValue (U ω) A = menuValue (U ω) (menuUnion A B) := by
  have h1 : ∀ᵐ ω ∂P, menuValue (U ω) A ≤ menuValue (U ω) (menuUnion A B) :=
    Filter.Eventually.of_forall fun ω => by
      rw [menuValue_union]
      exact le_max_left _ _
  have h2 := integral_eq_iff_of_ae_le (h.integrable A) (h.integrable (menuUnion A B)) h1
  rw [Indifferent, h.represents, h.represents]
  refine Iff.trans ?_ h2
  exact ⟨fun h3 => le_antisymm h3.2 h3.1, fun h3 => ⟨h3.ge, h3.le⟩⟩

theorem KoopmansRep.modularity (h : KoopmansRep P U r) : Modularity r := by
  intro A B C h1
  rw [h.indifferent_union_iff] at h1
  have h2 : ∀ᵐ ω ∂P, menuValue (U ω) (menuUnion A C) =
      menuValue (U ω) (menuUnion (menuUnion A B) C) := by
    filter_upwards [h1] with ω h3
    rw [menuValue_union _ A C, menuValue_union _ (menuUnion A B) C, h3]
  have h3 := integral_congr_ae h2
  rw [Indifferent, h.represents, h.represents]
  exact ⟨h3.ge, h3.le⟩

/-- **When a superset is not better** (Strzalecki, p. 114): the agent is indifferent between a menu
and the menu with added items iff with probability one each added item is dominated by something
that is already in the menu. -/
theorem claim_8_2_dominated (h : KoopmansRep P U r) (A B : Menu X) :
    Indifferent r A (menuUnion A B) ↔ ∀ᵐ ω ∂P, ∀ b ∈ B.1, ∃ a ∈ A.1, U ω b ≤ U ω a := by
  rw [h.indifferent_union_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω => ?_)
  rw [menuValue_union, left_eq_sup]
  exact (Finset.sup'_le_iff _ _).trans (forall₂_congr fun b _ => Finset.le_sup'_iff _)

/-- **Theorem 8.6** (Strzalecki, p. 115; Kreps, 1979): a preference over the menus of a finite set
satisfies Preference for Flexibility and Modularity iff it has a Koopmans representation. -/
theorem theorem_8_6 [Finite X] (hr : Rational r) :
    (PreferenceForFlexibility r ∧ Modularity r) ↔ HasKoopmans r := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : MenuFlexibility r := by
      refine ⟨fun s t => h1 t s, fun s t hst h4 v => ?_⟩
      have h5 : menuUnion s t = t := Subtype.ext (by
        classical
        exact Finset.union_eq_right.2 hst)
      have h6 := h2 s t v (by
        rw [h5]
        exact ⟨h4.2, h4.1⟩)
      rwa [h5] at h6
    obtain ⟨S, _, w, hw⟩ := (problem_7_4_additive_iff r hr).1 h3
    let _ : MeasurableSpace (Option S) := ⊤
    have _ : DiscreteMeasurableSpace (Option S) := ⟨fun _ => trivial⟩
    let c : ℝ := (Fintype.card (Option S) : ℝ)⁻¹
    have hc : 0 < c := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    let W : Option S → X → ℝ := fun o x => o.elim 0 (w x)
    have hP : IsProbabilityMeasure (finMeasure fun _ : Option S => c) :=
      isProbabilityMeasure_finMeasure (fun _ => hc.le) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    have h0 : ∀ A : Menu X, menuValue (W none) A = 0 := fun A => Finset.sup'_const A.2 0
    have hV : ∀ A : Menu X, ∫ o, menuValue (W o) A ∂(finMeasure fun _ : Option S => c) =
        c * ∑ s, menuValue (fun x => w x s) A := fun A => by
      rw [integral_finMeasure fun _ => hc.le, ← Finset.mul_sum, Fintype.sum_option, h0, zero_add]
      rfl
    refine ⟨Option S, ⊤, _, W, hP, measurable_from_top, fun A => .of_finite, fun A B => ?_⟩
    rw [hV, hV, mul_le_mul_iff_right₀ hc]
    exact hw A B
  · rintro ⟨Ω, _, P, U, h⟩
    exact ⟨h.flexibility, h.modularity⟩

/-- **Theorem 8.6** with completeness and transitivity among the axioms. -/
theorem theorem_8_6_preference [Finite X] :
    (Rational r ∧ PreferenceForFlexibility r ∧ Modularity r) ↔ HasKoopmans r := by
  constructor
  · exact fun h => (theorem_8_6 h.1).1 h.2
  · intro h
    have hr : Rational r := by
      obtain ⟨Ω, _, P, U, h⟩ := h
      exact h.rational
    exact ⟨hr, (theorem_8_6 hr).2 h⟩

/-- **Temptation** (Strzalecki, p. 115): a sophisticated agent whose preference changes between the
periods (Strotz) and an agent with costly self-control (Gul and Pesendorfer) can violate Preference
for Flexibility, because they want to exclude tempting options from the menu. The two agents are
those of `DynamicChoice.MenuExamples`. -/
theorem claim_8_2_temptation : ¬ PreferenceForFlexibility (UtilityPref changingTasteValue) ∧
    ¬ PreferenceForFlexibility (UtilityPref selfControlValue) := by
  have hsub : fishMenu.1 ⊆ fishSteak.1 := by decide
  constructor
  · intro h
    have h1 : changingTasteValue fishMenu ≤ changingTasteValue fishSteak := h _ _ hsub
    obtain ⟨h2, -, -, -, h3, -⟩ := changing_tastes_literal_values
    linarith
  · intro h
    have h1 : selfControlValue fishMenu ≤ selfControlValue fishSteak := h _ _ hsub
    obtain ⟨h2, -, -, -, h3, -⟩ := self_control_literal_values
    linarith

/-! ### Weak uniqueness -/

/-- The two cyclic utilities on three alternatives used in `claim_8_2_not_identified`. -/
def cyclicUp (s x : Fin 3) : ℕ := (x - s).val

/-- The reversed cyclic utility. -/
def cyclicDown (s x : Fin 3) : ℕ := (s - x).val

theorem menuValue_natCast (f : X → ℕ) (A : Menu X) :
    menuValue (fun x => (f x : ℝ)) A = (A.1.sup f : ℕ) := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx => Nat.cast_le.2 (Finset.le_sup hx)) ?_
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup A.1 A.2 f
  rw [h]
  exact Finset.le_sup' (fun x => (f x : ℝ)) hx

theorem sum_cyclic (A : Finset (Fin 3)) :
    ∑ s, A.sup (cyclicUp s) = ∑ s, A.sup (cyclicDown s) := by
  revert A
  decide

theorem cyclic_disjoint : ∀ s t, ∃ x y, cyclicUp s x ≤ cyclicUp s y ∧
    ¬ cyclicDown t x ≤ cyclicDown t y := by decide

/-- **The Koopmans representation is not unique** (Strzalecki, p. 115): with three alternatives, two
random utilities with three equally likely states represent the same preference over menus, although
no preference over alternatives occurs in both of them. -/
theorem claim_8_2_not_identified : ∃ (P : Measure (Fin 3)) (U U' : Fin 3 → Fin 3 → ℝ)
    (r : Menu (Fin 3) → Menu (Fin 3) → Prop), KoopmansRep P U r ∧ KoopmansRep P U' r ∧
      Disjoint (Set.range fun s x y => U s y ≤ U s x) (Set.range fun s x y => U' s y ≤ U' s x) := by
  have hc : ∀ _s : Fin 3, (0 : ℝ) ≤ 1 / 3 := fun _ => by norm_num
  have hP : IsProbabilityMeasure (finMeasure fun _ : Fin 3 => (1 : ℝ) / 3) :=
    isProbabilityMeasure_finMeasure hc (by norm_num)
  have hV : ∀ (f : Fin 3 → Fin 3 → ℕ) (A : Menu (Fin 3)),
      ∫ s, menuValue (fun x => (f s x : ℝ)) A ∂(finMeasure fun _ : Fin 3 => (1 : ℝ) / 3) =
        1 / 3 * ((∑ s, A.1.sup (f s) : ℕ) : ℝ) := fun f A => by
    rw [integral_finMeasure hc, ← Finset.mul_sum, Nat.cast_sum]
    simp only [menuValue_natCast]
  refine ⟨_, fun s x => (cyclicUp s x : ℝ), fun s x => (cyclicDown s x : ℝ), _,
    ⟨hP, .of_discrete, fun A => .of_finite, fun A B => Iff.rfl⟩,
    ⟨hP, .of_discrete, fun A => .of_finite, fun A B => ?_⟩, ?_⟩
  · rw [hV, hV, hV, hV, sum_cyclic, sum_cyclic]
  · rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨x, y, h1, h2⟩ := cyclic_disjoint s t
    have h3 := congrFun (congrFun ht y) x
    simp only [Nat.cast_le] at h3
    exact h2 (h3 ▸ h1)

end Strzalecki.MenusExpectations
