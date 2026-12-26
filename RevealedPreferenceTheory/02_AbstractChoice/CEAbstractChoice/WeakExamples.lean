/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.WeakObservations

/-!
# Weak rationalization: instances and counterexamples

Chambers and Echenique, *Revealed Preference Theory*, §2.3, pp. 25-28. Concrete choice functions
that satisfy the hypotheses of Theorems 2.19 and 2.21 (one of them with uncountably many budgets),
the contrast between complete relations and preference relations announced after Theorem 2.21, and
examples showing that neither comprehensive budgets nor the condition `x > y ≥ z → x > z` can be
dropped from Theorem 2.19.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

/-- An instance with uncountably many budgets: on the real line, choose the largest element `t` of
each budget `(-∞, t]`. Theorem 2.19 applies with a countable order-dense set, and yields a strictly
increasing utility. -/
theorem claim_2_3_instance_real :
    ∃ c : ChoiceFunction ℝ, ¬ c.budgets.Countable ∧
      (∀ B ∈ c.budgets, Comprehensive (fun a b : ℝ => b ≤ a) B) ∧
      (∃ Y : Set ℝ, Y.Countable ∧ ∀ a b : ℝ, b < a → ∃ y ∈ Y, y < a ∧ b < y) ∧
      c.GeneralizedAxiom (fun a b => b < a) ∧
      ∃ u : ℝ → ℝ, StrictMono u ∧
        ChoiceFunction.WeaklyRationalizes (fun x y => u y ≤ u x) c := by
  have hw : ChoiceFunction.WeaklyRationalizes (fun x y : ℝ => id y ≤ id x)
      (ChoiceFunction.ofObservations (id : ℝ → ℝ) Set.Iic fun _ => Set.self_mem_Iic) :=
    weak_rationalizes_ofObservations.2 fun _ _ hy => hy
  refine ⟨ChoiceFunction.ofObservations id Set.Iic fun _ => Set.self_mem_Iic,
    fun hc => ?_, ?_, ?_, ?_, id, strictMono_id, hw⟩
  · have huniv : (Set.univ : Set ℝ) ⊆ Set.Iic ⁻¹' Set.range (Set.Iic : ℝ → Set ℝ) :=
      fun t _ => ⟨t, rfl⟩
    exact Cardinal.not_countable_real ((hc.preimage Set.Iic_injective).mono huniv)
  · rintro _ ⟨t, rfl⟩ a ha b hb
    exact hb.trans ha
  · refine ⟨Set.range fun q : ℚ => (q : ℝ), Set.countable_range _, fun a b hab => ?_⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    exact ⟨q, ⟨q, rfl⟩, h2, h1⟩
  · exact theorem_2_19_necessity (weak_utility_isPreference id).trans
      ⟨fun _ _ hab => hab, fun a b hab => (strictPart_ge a b).2 hab⟩ hw

/-- The generalized axiom can fail: choosing `0` from the budget `(-∞, 1]`. Weak rationalization by
monotonic preferences is a testable hypothesis. -/
theorem claim_2_3_axiom_testable :
    ∃ c : ChoiceFunction ℝ, (∀ B ∈ c.budgets, Comprehensive (fun a b : ℝ => b ≤ a) B) ∧
      ¬ c.GeneralizedAxiom (fun a b => b < a) := by
  refine ⟨ChoiceFunction.ofObservations (fun _ : Unit => (0 : ℝ)) (fun _ => Set.Iic 1)
    fun _ => Set.mem_Iic.2 zero_le_one, ?_, fun hg => ?_⟩
  · rintro _ ⟨_, rfl⟩ a ha b hb
    exact hb.trans ha
  · exact hg 0 0 ReflTransGen.refl (weak_strictlyRevealed_ofObservations.2
      ⟨(), rfl, Set.mem_Iic.2 zero_le_one, 1, Set.self_mem_Iic, zero_lt_one⟩)

/-- The contrast announced on p. 28: a choice function with comprehensive budgets that is weakly
rationalizable by a complete, quasitransitive, monotonic relation but by no monotonic preference
relation. The order pair has `1 > 0` and `3 > 2`; `0` is chosen from `{0, 2, 3}` and `2` from
`{0, 1, 2}`. -/
theorem claim_2_3_preference_has_content :
    ∃ (ge gt : Fin 4 → Fin 4 → Prop) (c : ChoiceFunction (Fin 4)),
      IsOrderPair ge gt ∧ AcyclicPair ge gt ∧ StrictWeakTrans ge gt ∧
      (∀ B ∈ c.budgets, Comprehensive ge B) ∧
      (∃ R : Fin 4 → Fin 4 → Prop, CompleteRel R ∧ Quasitransitive R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c) ∧
      ¬ ∃ R : Fin 4 → Fin 4 → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c := by
  let ge : Fin 4 → Fin 4 → Prop := fun a b => a = b ∨ (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)
  let gt : Fin 4 → Fin 4 → Prop := fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)
  let x : Bool → Fin 4 := fun k => bif k then 0 else 2
  let B : Bool → Set (Fin 4) := fun k => {a | a ≠ bif k then 1 else 3}
  have hx : ∀ k, x k ∈ B k := by
    change ∀ k, x k ≠ bif k then 1 else 3
    decide
  have hp : IsOrderPair ge gt := fun _ _ => Or.inr
  have ha : AcyclicPair ge gt := by
    refine AcyclicPair.of_extends (R' := fun a b : Fin 4 => b ≤ a)
      (P' := StrictPart fun a b : Fin 4 => b ≤ a)
      (TransitiveRel.acyclicPair fun _ _ _ h1 h2 => h2.trans h1) ⟨?_, ?_⟩
    · decide
    · unfold StrictPart
      decide
  have ht : StrictWeakTrans ge gt := by
    unfold StrictWeakTrans
    decide
  refine ⟨ge, gt, ChoiceFunction.ofObservations x B hx, hp, ha, ht, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    change ∀ a, (a ≠ bif k then 1 else 3) → ∀ b, ge a b → b ≠ bif k then 1 else 3
    revert k
    decide
  · obtain ⟨h1, h2, h3⟩ := proposition_2_20 hp ha ht
    refine ⟨_, h1, h2, h3, weak_rationalizes_ofObservations.2 ?_⟩
    change ∀ k, ∀ y, (y ≠ bif k then 1 else 3) → ¬ gt y (x k)
    decide
  · rintro ⟨R, hR, hm, hw⟩
    have hw' := weak_rationalizes_ofObservations.1 hw
    have h1 : R 0 3 := hw' true 3 (by change (3 : Fin 4) ≠ 1; decide)
    have h2 : R 2 1 := hw' false 1 (by change (1 : Fin 4) ≠ 3; decide)
    have h3 := hm.2 1 0 (Or.inl ⟨rfl, rfl⟩)
    have h4 := hm.2 3 2 (Or.inr ⟨rfl, rfl⟩)
    exact (hR.trans.weak_strict h1 h4).2 (hR.trans.weak_strict h2 h3).1

/-- Comprehensive budgets are needed in Theorem 2.19. Here `1 > 2`, `0` is chosen from `{0, 1}` and
`2` from `{0, 2}`: the generalized axiom holds, but `0 ≽ 1 ≻ 2 ≽ 0` for every monotonic preference
relation that weakly rationalizes the choices. -/
theorem theorem_2_19_needs_comprehensive :
    ∃ (ge gt : Fin 3 → Fin 3 → Prop) (c : ChoiceFunction (Fin 3)),
      IsOrderPair ge gt ∧ AcyclicPair ge gt ∧ StrictWeakTrans ge gt ∧ c.GeneralizedAxiom gt ∧
      ¬ ∃ R : Fin 3 → Fin 3 → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c := by
  let gt : Fin 3 → Fin 3 → Prop := fun a b => a = 1 ∧ b = 2
  let x : Bool → Fin 3 := fun k => bif k then 0 else 2
  let B : Bool → Set (Fin 3) := fun k => {a | a ≠ bif k then 2 else 1}
  have hx : ∀ k, x k ∈ B k := by
    change ∀ k, x k ≠ bif k then 2 else 1
    decide
  refine ⟨gt, gt, ChoiceFunction.ofObservations x B hx, fun _ _ => id, ?_, ?_, ?_, ?_⟩
  · refine AcyclicPair.of_extends (R' := fun a b : Fin 3 => a ≤ b)
      (P' := StrictPart fun a b : Fin 3 => a ≤ b)
      (TransitiveRel.acyclicPair fun _ _ _ h1 h2 => h1.trans h2) ⟨?_, ?_⟩
    · decide
    · unfold StrictPart
      decide
  · unfold StrictWeakTrans
    decide
  · intro a b hab hba
    clear hab
    obtain ⟨k, _, ha, z, hz, hza⟩ := weak_strictlyRevealed_ofObservations.1 hba
    change a ≠ bif k then 2 else 1 at ha
    change z ≠ bif k then 2 else 1 at hz
    clear hba
    revert b k a z
    decide
  · rintro ⟨R, hR, hm, hw⟩
    have hw' := weak_rationalizes_ofObservations.1 hw
    have h1 : R 0 1 := hw' true 1 (by change (1 : Fin 3) ≠ 2; decide)
    have h2 : R 2 0 := hw' false 0 (by change (0 : Fin 3) ≠ 1; decide)
    exact (hR.trans.weak_strict h1 (hm.2 1 2 ⟨rfl, rfl⟩)).2 h2

/-- The condition `x > y ≥ z → x > z` is needed in Theorem 2.19. Here `1 > 2 ≥ 3` but not `1 > 3`,
`0` is chosen from `{0, 1, 2, 3}` and `3` from `{0, 3}`. -/
theorem theorem_2_19_needs_strictWeakTrans :
    ∃ (ge gt : Fin 4 → Fin 4 → Prop) (c : ChoiceFunction (Fin 4)),
      IsOrderPair ge gt ∧ AcyclicPair ge gt ∧ (∀ B ∈ c.budgets, Comprehensive ge B) ∧
      c.GeneralizedAxiom gt ∧
      ¬ ∃ R : Fin 4 → Fin 4 → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧
        ChoiceFunction.WeaklyRationalizes R c := by
  let ge : Fin 4 → Fin 4 → Prop := fun a b => (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3)
  let gt : Fin 4 → Fin 4 → Prop := fun a b => a = 1 ∧ b = 2
  let x : Bool → Fin 4 := fun k => bif k then 0 else 3
  let B : Bool → Set (Fin 4) := fun k => {a | k = true ∨ a = 0 ∨ a = 3}
  have hx : ∀ k, x k ∈ B k := by
    change ∀ k, k = true ∨ x k = 0 ∨ x k = 3
    decide
  refine ⟨ge, gt, ChoiceFunction.ofObservations x B hx, fun _ _ => Or.inl, ?_, ?_, ?_, ?_⟩
  · refine AcyclicPair.of_extends (R' := fun a b : Fin 4 => a ≤ b)
      (P' := StrictPart fun a b : Fin 4 => a ≤ b)
      (TransitiveRel.acyclicPair fun _ _ _ h1 h2 => h1.trans h2) ⟨?_, ?_⟩
    · decide
    · unfold StrictPart
      decide
  · rintro _ ⟨k, rfl⟩
    change ∀ a, (k = true ∨ a = 0 ∨ a = 3) → ∀ b, ge a b → (k = true ∨ b = 0 ∨ b = 3)
    revert k
    decide
  · intro a b hab hba
    obtain ⟨k, hk, -, z, -, hza⟩ := weak_strictlyRevealed_ofObservations.1 hba
    obtain rfl : a = 2 := hza.2
    rcases ReflTransGen.cases_head hab with rfl | ⟨d, h2d, _⟩
    · revert k
      decide
    · obtain ⟨l, hl, -⟩ := weak_revealed_ofObservations.1 h2d
      revert l
      decide
  · rintro ⟨R, hR, hm, hw⟩
    have hw' := weak_rationalizes_ofObservations.1 hw
    have h1 : R 0 1 := hw' true 1 (Or.inl rfl)
    have h2 : R 3 0 := hw' false 0 (Or.inr (Or.inl rfl))
    exact (hR.trans.weak_strict h1 (hm.2 1 2 ⟨rfl, rfl⟩)).2
      (hR.trans _ _ _ (hm.1 2 3 (Or.inr ⟨rfl, rfl⟩)) h2)

end CE.AbstractChoice
