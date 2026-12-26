/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.EventProbabilities
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finitely additive probabilities

Gilboa, Section 11.4.1, pp. 151-153: additivity for two events, for finitely many events (18) and
for countably many events (17), and σ-additivity as continuity along increasing sequences.

Events form an algebra `𝒜` of subsets of `S`; Savage's case, in which every subset is an event, is
`𝒜 = Set.univ`. A probability is a real function on all sets, of which only the values on `𝒜`
matter. `isFiniteProb_iff_kreps` compares this with the definition of the Kreps project, whose
functions live on the subtype of events.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology

variable {S : Type*} {𝒜 : Set (Set S)} {μ : Set S → ℝ}

/-- A finitely additive probability on the events `𝒜` (Gilboa, p. 151). -/
structure IsFiniteProb (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop where
  nonneg : ∀ A ∈ 𝒜, 0 ≤ μ A
  add : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Disjoint A B → μ (A ∪ B) = μ A + μ B
  univ_eq : μ Set.univ = 1

/-- Condition (17), σ-additivity on the events `𝒜` (Gilboa, p. 151). -/
def SigmaAdditive (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop :=
  ∀ A : ℕ → Set S, (∀ n, A n ∈ 𝒜) → Pairwise (Function.onFun Disjoint A) →
    HasSum (fun n => μ (A n)) (μ (⋃ n, A n))

/-- A σ-algebra of events: an algebra closed under countable unions. -/
structure IsSigmaAlgebra (𝒜 : Set (Set S)) : Prop where
  alg : IsSetAlgebra 𝒜
  iUnion_mem : ∀ A : ℕ → Set S, (∀ n, A n ∈ 𝒜) → ⋃ n, A n ∈ 𝒜

/-- All subsets of `S` form an algebra. -/
theorem isSetAlgebra_univ : IsSetAlgebra (Set.univ : Set (Set S)) :=
  ⟨Set.mem_univ _, fun _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩

/-- All subsets of `S` form a σ-algebra, Savage's `2^S` (Gilboa, p. 137). -/
theorem isSigmaAlgebra_univ : IsSigmaAlgebra (Set.univ : Set (Set S)) :=
  ⟨isSetAlgebra_univ, fun _ _ => Set.mem_univ _⟩

/-- The measurable sets of a measurable space form a σ-algebra in the present sense. -/
theorem isSigmaAlgebra_measurable [MeasurableSpace S] :
    IsSigmaAlgebra {A : Set S | MeasurableSet A} :=
  ⟨⟨MeasurableSet.empty, fun _ h => h.compl, fun _ _ h k => h.union k⟩,
    fun _ h => MeasurableSet.iUnion h⟩

/-- A σ-additive probability measure, seen as a finitely additive one. -/
theorem isFiniteProb_measure [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P] :
    IsFiniteProb {A : Set S | MeasurableSet A} P.real :=
  ⟨fun _ _ => measureReal_nonneg, fun _ _ _ hB hd => measureReal_union hd hB, by simp⟩

/-- A probability measure satisfies (17). -/
theorem sigmaAdditive_measure [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P] :
    SigmaAdditive {A : Set S | MeasurableSet A} P.real := by
  intro A hA hd
  have h := measure_iUnion (μ := P) hd hA
  have hs : ∑' n, P (A n) ≠ ⊤ := h ▸ measure_ne_top _ _
  have h2 := ENNReal.hasSum_toReal hs
  rw [← ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _, ← h] at h2
  exact h2

namespace IsFiniteProb

/-- A finitely additive probability on more events is one on fewer events. -/
theorem restrict {ℬ : Set (Set S)} (h : IsFiniteProb 𝒜 μ) (hs : ℬ ⊆ 𝒜) : IsFiniteProb ℬ μ :=
  ⟨fun A hA => h.nonneg A (hs hA), fun A hA B hB => h.add A (hs hA) B (hs hB), h.univ_eq⟩

theorem empty (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) : μ ∅ = 0 := by
  have := h.add ∅ ha.empty_mem ∅ ha.empty_mem (Set.disjoint_empty _)
  rw [Set.union_empty] at this
  linarith

theorem sdiff_add_inter (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {A B : Set S} (hA : A ∈ 𝒜)
    (hB : B ∈ 𝒜) : μ (A \ B) + μ (A ∩ B) = μ A := by
  rw [← h.add _ (ha.sdiff_mem hA hB) _ (ha.inter_mem hA hB)
    (Set.disjoint_left.2 fun x hx hy => hx.2 hy.2), Set.sdiff_union_inter]

theorem sdiff (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {A B : Set S} (hA : A ∈ 𝒜)
    (hB : B ∈ 𝒜) (hs : B ⊆ A) : μ (A \ B) = μ A - μ B := by
  have := h.sdiff_add_inter ha hA hB
  rw [Set.inter_eq_self_of_subset_right hs] at this
  linarith

theorem mono (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {A B : Set S} (hA : A ∈ 𝒜)
    (hB : B ∈ 𝒜) (hs : A ⊆ B) : μ A ≤ μ B := by
  have h1 := h.sdiff ha hB hA hs
  have h2 := h.nonneg _ (ha.sdiff_mem hB hA)
  linarith

theorem compl (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {A : Set S} (hA : A ∈ 𝒜) :
    μ Aᶜ = 1 - μ A := by
  rw [Set.compl_eq_univ_sdiff, h.sdiff ha ha.univ_mem hA (Set.subset_univ _), h.univ_eq]

theorem le_one (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {A : Set S} (hA : A ∈ 𝒜) :
    μ A ≤ 1 := by
  rw [← h.univ_eq]
  exact h.mono ha hA ha.univ_mem (Set.subset_univ _)

theorem union_add_inter (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {A B : Set S} (hA : A ∈ 𝒜)
    (hB : B ∈ 𝒜) : μ (A ∪ B) + μ (A ∩ B) = μ A + μ B := by
  have h1 := h.sdiff_add_inter ha hA hB
  have h2 := h.add _ (ha.sdiff_mem hA hB) _ hB Set.disjoint_sdiff_left
  rw [Set.sdiff_union_self] at h2
  linarith

theorem union_le (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {A B : Set S} (hA : A ∈ 𝒜)
    (hB : B ∈ 𝒜) : μ (A ∪ B) ≤ μ A + μ B := by
  linarith [h.union_add_inter ha hA hB, h.nonneg _ (ha.inter_mem hA hB)]

/-- Condition (18) over any finite set of indices (Gilboa, p. 151). -/
theorem biUnion (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {ι : Type*} (s : Finset ι)
    (A : ι → Set S) (hA : ∀ i ∈ s, A i ∈ 𝒜) (hd : (s : Set ι).PairwiseDisjoint A) :
    μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.empty ha
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.set_biUnion_insert,
      h.add _ (hA a (Finset.mem_insert_self a s)) _
        (ha.biUnion_mem s fun i hi => hA i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        (hd.subset (by simp))]
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) fun h0 => has (h0 ▸ hi)

/-- Condition (18) for a finite family of events. -/
theorem iUnion (h : IsFiniteProb 𝒜 μ) (ha : IsSetAlgebra 𝒜) {ι : Type*} [Fintype ι]
    (A : ι → Set S) (hA : ∀ i, A i ∈ 𝒜) (hd : Pairwise (Function.onFun Disjoint A)) :
    μ (⋃ i, A i) = ∑ i, μ (A i) := by
  have := h.biUnion ha Finset.univ A (fun i _ => hA i) fun i _ j _ hij => hd hij
  simpa using this

end IsFiniteProb

/-- Additivity for two disjoint events is the same as (18), additivity for any finite number of
pairwise disjoint events (Gilboa, p. 151). -/
theorem claim_11_4_finite_additivity (ha : IsSetAlgebra 𝒜) :
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Disjoint A B → μ (A ∪ B) = μ A + μ B) ↔
      ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, A i ∈ 𝒜) → Pairwise (Function.onFun Disjoint A) →
        μ (⋃ i, A i) = ∑ i, μ (A i) := by
  constructor
  · intro h n
    induction n with
    | zero =>
      intro A _ _
      have := h ∅ ha.empty_mem ∅ ha.empty_mem (Set.disjoint_empty _)
      rw [Set.union_empty] at this
      simp only [Set.iUnion_of_empty, Finset.univ_eq_empty, Finset.sum_empty]
      linarith
    | succ n ih =>
      intro A hA hd
      have hU : ⋃ i, A i = A 0 ∪ ⋃ i : Fin n, A i.succ := by
        ext x
        simp [Fin.exists_fin_succ]
      have hm : ⋃ i : Fin n, A i.succ ∈ 𝒜 := by
        have := ha.biUnion_mem Finset.univ (s := fun i : Fin n => A i.succ) fun i _ => hA _
        simpa using this
      rw [hU, h _ (hA 0) _ hm, ih _ (fun i => hA _) fun i j hij => hd (by simpa using hij),
        Fin.sum_univ_succ]
      rw [Set.disjoint_iUnion_right]
      exact fun i => hd (Fin.succ_ne_zero i).symm
  · intro h A hA B hB hd
    have := h 2 ![A, B] (by simp [Fin.forall_fin_two, hA, hB]) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, hd.symm])
    have hU : ⋃ i, (![A, B] : Fin 2 → Set S) i = A ∪ B := by
      ext x
      simp [Fin.exists_fin_two]
    rw [hU] at this
    simpa using this

/-- **σ-additivity is continuity** (Gilboa, p. 151): a finitely additive probability on a σ-algebra
satisfies (17) iff the probability of the union of every increasing sequence of events is the limit
of their probabilities. -/
theorem claim_11_4_sigma_additivity_iff_continuity (hσ : IsSigmaAlgebra 𝒜) (h : IsFiniteProb 𝒜 μ) :
    SigmaAdditive 𝒜 μ ↔ ∀ B : ℕ → Set S, (∀ n, B n ∈ 𝒜) → Monotone B →
      Tendsto (fun n => μ (B n)) atTop (𝓝 (μ (⋃ n, B n))) := by
  have ha := hσ.alg
  constructor
  · intro hs B hB hm
    have hd : ∀ n, disjointed B n ∈ 𝒜 := fun n =>
      disjointedRec (p := fun A => A ∈ 𝒜) (fun {_} {i} hA => ha.sdiff_mem hA (hB i)) (hB n)
    have h1 := (hs (disjointed B) hd (disjoint_disjointed B)).tendsto_sum_nat
    rw [iUnion_disjointed] at h1
    have h2 := (tendsto_add_atTop_iff_nat 1).2 h1
    refine h2.congr fun n => ?_
    rw [← h.biUnion ha _ _ (fun i _ => hd i) fun i _ j _ hij => disjoint_disjointed B hij]
    congr 1
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact hm (Nat.lt_succ_iff.1 hi) (disjointed_subset B i hx)
    · intro hx
      have : x ∈ ⋃ i ∈ Finset.Iic n, disjointed B i := by
        rw [biUnion_Iic_disjointed]
        exact le_partialSups B n hx
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 this
      exact ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.1 hi), hx⟩
  · intro hc A hA hd
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n => h.nonneg _ (hA n)]
    have h1 := hc (fun n => ⋃ i ∈ Finset.range n, A i)
      (fun n => ha.biUnion_mem _ fun i _ => hA i) (by
        intro m n hmn
        exact Set.biUnion_subset_biUnion_left fun i hi =>
          Finset.mem_coe.1 (Finset.range_mono hmn hi))
    have hU : ⋃ n, ⋃ i ∈ Finset.range n, A i = ⋃ n, A n := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨_, i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨i + 1, i, i.lt_succ_self, hx⟩⟩
    rw [hU] at h1
    exact h1.congr fun n => h.biUnion ha _ _ (fun i _ => hA i) fun i _ j _ hij => hd hij

/-- The definition used here agrees with the one of the Kreps project, whose probabilities are
functions on the subtype of events. -/
theorem isFiniteProb_iff_kreps (ha : IsSetAlgebra 𝒜) :
    IsFiniteProb 𝒜 μ ↔
      Kreps.ChoiceUnderUncertainty.FinitelyAdditiveProbability ha fun E : 𝒜 => μ E.val := by
  constructor
  · intro h
    exact ⟨fun E => ⟨h.nonneg _ E.2, h.le_one ha E.2⟩, h.univ_eq, h.empty ha,
      fun E D hd => h.add _ E.2 _ D.2 hd⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact ⟨fun A hA => (h1 ⟨A, hA⟩).1, fun A hA B hB hd => h4 ⟨A, hA⟩ ⟨B, hB⟩ hd, h2⟩

end Gilboa.QualitativeProbability
