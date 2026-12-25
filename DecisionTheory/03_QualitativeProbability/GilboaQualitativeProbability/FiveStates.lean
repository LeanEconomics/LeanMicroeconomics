/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.FourStates
import GilboaQualitativeProbability.UltrafilterDensity

/-!
# Five states: a qualitative probability that no probability represents

Gilboa, p. 159: de Finetti's conjecture fails for five states (Kraft, Pratt and Seidenberg, 1959).
The draft gives no numbers. Here is an explicit ranking of the 32 events of five states
`0, 1, 2, 3, 4`. Give the states the weights `2, 6, 10, 13, 22`. All 32 events have different
weights, and the complementary events `{0, 2, 3}` (weight 25) and `{1, 4}` (weight 28) are
neighbours in the order of weights. Exchange these two events and keep all other comparisons
(`fiveScore`, `fiveRel`).

Exchanging two complementary neighbours does not disturb Cancellation. But now
`{3} ≻ {0, 2}`, `{1, 2} ≻ {0, 3}`, `{0, 4} ≻ {2, 3}` and `{0, 2, 3} ≻ {1, 4}`, and on both sides of
these four comparisons each state occurs equally often, so no additive function agrees with them.

`claim_11_7_deFinetti_conjecture`: every qualitative probability on all subsets of `S` has a
representing probability iff `S` has at most four elements.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

/-- The weights of the five states. -/
def fiveWeight : Fin 5 → ℕ := ![2, 6, 10, 13, 22]

/-- The score of a set of states: its weight, except that `{0, 2, 3}` and `{1, 4}` exchange their
weights 25 and 28. -/
def fiveScore (F : Finset (Fin 5)) : ℕ :=
  if F = {0, 2, 3} then 28 else if F = {1, 4} then 25 else ∑ i ∈ F, fiveWeight i

open Classical in
/-- **The ranking of Kraft, Pratt and Seidenberg type** on the events of five states. -/
noncomputable def fiveRel (A B : Set (Fin 5)) : Prop :=
  fiveScore (Finset.univ.filter (· ∈ B)) ≤ fiveScore (Finset.univ.filter (· ∈ A))

theorem fiveRel_coe (F G : Finset (Fin 5)) :
    fiveRel (F : Set (Fin 5)) (G : Set (Fin 5)) ↔ fiveScore G ≤ fiveScore F := by
  unfold fiveRel
  have h : ∀ F : Finset (Fin 5), ∀ (d : DecidablePred (· ∈ (F : Set (Fin 5)))),
      (@Finset.filter _ (· ∈ (F : Set (Fin 5))) d Finset.univ) = F := by
    intro F d
    ext i
    simp
  rw [h, h]

/-- Different events have different scores, so the ranking has no ties. -/
theorem fiveScore_injective : ∀ F G : Finset (Fin 5), fiveScore F = fiveScore G → F = G := by
  decide +kernel

/-- Cancellation for the scores. -/
theorem fiveScore_cancel : ∀ C F G : Finset (Fin 5), Disjoint F C → Disjoint G C →
    (fiveScore G ≤ fiveScore F ↔ fiveScore (G ∪ C) ≤ fiveScore (F ∪ C)) := by
  decide +kernel

/-- The ranking satisfies de Finetti's four conditions. -/
theorem fiveRel_isQualitativeProb : IsQualitativeProb Set.univ fiveRel := by
  classical
  have hc : ∀ A : Set (Fin 5), ∃ F : Finset (Fin 5), (F : Set (Fin 5)) = A := fun A =>
    ⟨Finset.univ.filter (· ∈ A), by ext; simp⟩
  refine ⟨fun A _ B _ => le_total _ _, fun A _ B _ C _ h1 h2 => le_trans h2 h1,
    fun A _ B _ C _ hd => ?_, fun A _ => ?_, ?_⟩
  · obtain ⟨F, rfl⟩ := hc A
    obtain ⟨G, rfl⟩ := hc B
    obtain ⟨H, rfl⟩ := hc C
    rw [← Finset.coe_union, ← Finset.coe_union, fiveRel_coe, fiveRel_coe]
    rw [← Finset.coe_union, ← Finset.coe_inter, Finset.coe_eq_empty,
      ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_union_left] at hd
    exact fiveScore_cancel H F G hd.1 hd.2
  · obtain ⟨F, rfl⟩ := hc A
    rw [← Finset.coe_empty, fiveRel_coe]
    exact Nat.zero_le _
  · unfold StrictPart
    rw [← Finset.coe_empty, ← Finset.coe_univ, fiveRel_coe, fiveRel_coe]
    decide +kernel

/-- **The counterexample to de Finetti's conjecture** (Gilboa, p. 159): `fiveRel` is a qualitative
probability on the subsets of a set of five states, any two different events are strictly ranked,
and no probability represents it. Not even an additive function that keeps the strict comparisons
exists. -/
theorem claim_11_7_five_states :
    IsQualitativeProb Set.univ fiveRel ∧ (∀ A B, IndiffPart fiveRel A B → A = B) ∧
      ¬ ∃ μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ fiveRel μ := by
  classical
  refine ⟨fiveRel_isQualitativeProb, fun A B hAB => ?_, ?_⟩
  · have := fiveScore_injective _ _ (le_antisymm hAB.2 hAB.1)
    ext i
    have h1 := Finset.ext_iff.1 this i
    simpa using h1
  · rintro ⟨μ, hμ, hr⟩
    have hs : ∀ F : Finset (Fin 5), μ F = ∑ i ∈ F, μ {i} := by
      intro F
      have := hμ.biUnion isSetAlgebra_univ F (fun i => {i}) (fun _ _ => Set.mem_univ _)
        fun i _ j _ hij => Set.disjoint_singleton.2 hij
      rw [← this]
      congr 1
      ext i
      simp
    have hlt : ∀ F G : Finset (Fin 5), fiveScore G < fiveScore F →
        ∑ i ∈ G, μ {i} < ∑ i ∈ F, μ {i} := by
      intro F G hFG
      rw [← hs, ← hs]
      by_contra hle
      have := (hr G (Set.mem_univ _) F (Set.mem_univ _)).2 (not_lt.1 hle)
      rw [fiveRel_coe] at this
      omega
    have h1 := hlt {3} {0, 2} (by decide +kernel)
    have h2 := hlt {1, 2} {0, 3} (by decide +kernel)
    have h3 := hlt {0, 4} {2, 3} (by decide +kernel)
    have h4 := hlt {0, 2, 3} {1, 4} (by decide +kernel)
    simp only [Finset.sum_singleton] at h1
    rw [Finset.sum_pair (by decide)] at h1 h2 h3 h4
    rw [Finset.sum_pair (by decide)] at h2 h3
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h4
    linarith

/-- The counterexample on every set with at least five elements: the additional states are null. -/
theorem exists_not_represented {S : Type*} {f : Fin 5 → S} (hf : Function.Injective f) :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧
      ¬ ∃ μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ := by
  have q := fiveRel_isQualitativeProb
  refine ⟨fun A B => fiveRel (f ⁻¹' A) (f ⁻¹' B), ⟨fun A _ B _ => q.tot _ _,
    fun A _ B _ C _ => q.tr, fun A _ B _ C _ hd => ?_, fun A _ => q.nonneg _ (Set.mem_univ _), ?_⟩,
    ?_⟩
  · refine q.cancel _ (Set.mem_univ _) _ (Set.mem_univ _) _ (Set.mem_univ _) ?_
    have h1 : f ⁻¹' ((A ∪ B) ∩ C) = ∅ := by rw [hd, Set.preimage_empty]
    exact h1
  · exact q.nontrivial
  · rintro ⟨μ, hμ, hr⟩
    refine claim_11_7_five_states.2.2 ⟨fun A => μ (f '' A),
      ⟨fun A _ => hμ.nonneg _ (Set.mem_univ _), fun A _ B _ hd => ?_, ?_⟩, fun A _ B _ => ?_⟩
    · rw [Set.image_union, hμ.add _ (Set.mem_univ _) _ (Set.mem_univ _)
        ((Set.disjoint_image_iff hf).2 hd)]
    · refine le_antisymm (hμ.le_one isSetAlgebra_univ (Set.mem_univ _)) ?_
      rw [← hμ.univ_eq]
      refine (hr _ (Set.mem_univ _) _ (Set.mem_univ _)).1 ?_
      change fiveRel (f ⁻¹' (f '' Set.univ)) (f ⁻¹' Set.univ)
      rw [Set.preimage_image_eq _ hf]
      exact q.refl _
    · rw [← hr _ (Set.mem_univ _) _ (Set.mem_univ _)]
      change _ ↔ fiveRel (f ⁻¹' (f '' A)) (f ⁻¹' (f '' B))
      rw [Set.preimage_image_eq _ hf, Set.preimage_image_eq _ hf]

/-- **De Finetti's conjecture** (Gilboa, p. 159) holds for `S` iff `S` is finite with at most four
elements. -/
theorem claim_11_7_deFinetti_conjecture {S : Type*} :
    (∀ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r →
      ∃ μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ) ↔
      Finite S ∧ Nat.card S ≤ 4 := by
  constructor
  · intro h
    by_contra hn
    have hf : ∃ f : Fin 5 → S, Function.Injective f := by
      by_cases hS : Finite S
      · have h5 : 5 ≤ Nat.card S := by
          by_contra hlt
          exact hn ⟨hS, by omega⟩
        exact ⟨fun i => (Finite.equivFin S).symm (Fin.castLE h5 i),
          (Finite.equivFin S).symm.injective.comp (Fin.castLE_injective h5)⟩
      · have : Infinite S := not_finite_iff_infinite.1 hS
        exact ⟨fun i => Infinite.natEmbedding S i,
          (Infinite.natEmbedding S).injective.comp Fin.val_injective⟩
    obtain ⟨f, hf⟩ := hf
    obtain ⟨r, hq, hr⟩ := exists_not_represented hf
    exact hr (h r hq)
  · rintro ⟨_, hS⟩ r hq
    exact claim_11_7_at_most_four_states hS hq

end Gilboa.QualitativeProbability
