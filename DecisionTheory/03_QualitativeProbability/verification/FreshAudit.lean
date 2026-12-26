import ChoiceUnderUncertainty.EventProbabilities
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Card
import CEFoundations.Relations
import ChoiceUnderUncertainty.ActSeparability
import Mathlib.Data.Fin.Tuple.Sort
import CEFoundations.IntegerAlternative
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Non-atomic probabilities

Gilboa, Section 11.4.2, p. 154. The book gives three definitions of "non-atomic": there is no atom
(`HasNoAtoms`); every event of positive probability has a part with between one third and two thirds
of its probability (`HasMiddleThirds`); every event has parts of every proportion `r ∈ [0, 1]`
(`IsNonAtomic`, the book's own definition).

* Each definition implies the previous one.
* The last two agree on every σ-algebra, in particular when all subsets are events, although the
  probability is only finitely additive (`claim_11_4_thirds_iff_nonAtomic`).
* All three agree for σ-additive probabilities (`claim_11_4_sigma_additive_coincide`).
* Where they differ is shown in `NonAtomicExamples`.

A fourth form, partitions of `S` into events of arbitrarily small probability
(`HasSmallPartitions`), is the one closest to Savage's P6. `IsNonAtomic.exists_partition` cuts an
event into parts of prescribed probabilities.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology

variable {S : Type*} {𝒜 : Set (Set S)} {μ : Set S → ℝ}

/-! ### Definitions -/

/-- `P` is a partition of `S` into finitely many (possibly empty) events (Gilboa, footnote 79). -/
structure IsEventPartition {n : ℕ} (P : Fin n → Set S) : Prop where
  disjoint : Pairwise (Function.onFun Disjoint P)
  iUnion_eq : ⋃ i, P i = Set.univ

/-- `A` is an atom: positive probability, and every part has probability `0` or `μ A`
(Gilboa, p. 154, (i) and (ii)). -/
def IsAtomEvent (𝒜 : Set (Set S)) (μ : Set S → ℝ) (A : Set S) : Prop :=
  A ∈ 𝒜 ∧ 0 < μ A ∧ ∀ B ∈ 𝒜, B ⊆ A → μ B = 0 ∨ μ B = μ A

/-- First definition of non-atomicity (Gilboa, p. 154): there are no atoms. -/
def HasNoAtoms (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop := ∀ A, ¬ IsAtomEvent 𝒜 μ A

/-- Second definition (Gilboa, p. 154): every event of positive probability has a part with between
one third and two thirds of its probability. -/
def HasMiddleThirds (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop :=
  ∀ A ∈ 𝒜, 0 < μ A → ∃ B ∈ 𝒜, B ⊆ A ∧ 1 / 3 * μ A ≤ μ B ∧ μ B ≤ 2 / 3 * μ A

/-- Third definition, the one the book adopts (Gilboa, p. 154): every event of positive probability
has parts of every proportion `r ∈ [0, 1]`. -/
def IsNonAtomic (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop :=
  ∀ A ∈ 𝒜, 0 < μ A → ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ B ∈ 𝒜, B ⊆ A ∧ μ B = r * μ A

/-- For every `ε > 0` there is a finite partition of `S` into events of probability below `ε`. -/
def HasSmallPartitions (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (P : Fin n → Set S), (∀ i, P i ∈ 𝒜) ∧ IsEventPartition P ∧ ∀ i, μ (P i) < ε

/-! ### The simple implications -/

/-- The third definition implies the second. -/
theorem claim_11_4_nonAtomic_thirds (h : IsNonAtomic 𝒜 μ) : HasMiddleThirds 𝒜 μ := by
  intro A hA hp
  obtain ⟨B, hB, hs, he⟩ := h A hA hp (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨B, hB, hs, by linarith, by linarith⟩

/-- The second definition implies the first. -/
theorem claim_11_4_thirds_noAtoms (h : HasMiddleThirds 𝒜 μ) : HasNoAtoms 𝒜 μ := by
  rintro A ⟨hA, hp, hat⟩
  obtain ⟨B, hB, hs, h1, h2⟩ := h A hA hp
  rcases hat B hB hs with h0 | h0 <;> linarith

/-- For a finitely additive probability the third definition also covers events of probability
zero. -/
theorem IsNonAtomic.exists_part (hn : IsNonAtomic 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) {A : Set S} (hA : A ∈ 𝒜) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ μ A) :
    ∃ B ∈ 𝒜, B ⊆ A ∧ μ B = t := by
  rcases (h.nonneg A hA).eq_or_lt with hz | hp
  · exact ⟨∅, ha.empty_mem, Set.empty_subset _, by rw [h.empty ha]; linarith⟩
  · obtain ⟨B, hB, hs, he⟩ := hn A hA hp (t / μ A)
      ⟨div_nonneg h0 hp.le, (div_le_one hp).2 h1⟩
    exact ⟨B, hB, hs, by rw [he, div_mul_cancel₀ _ hp.ne']⟩

/-- **Prescribed probabilities.** A non-atomic probability cuts every event `A` into parts with any
given nonnegative probabilities that add up to `μ A`. -/
theorem IsNonAtomic.exists_partition (hn : IsNonAtomic 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) (n : ℕ) : ∀ {A : Set S}, A ∈ 𝒜 → ∀ w : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ w i) → ∑ i, w i = μ A →
      ∃ P : Fin (n + 1) → Set S, (∀ i, P i ∈ 𝒜) ∧ Pairwise (Function.onFun Disjoint P) ∧
        ⋃ i, P i = A ∧ ∀ i, μ (P i) = w i := by
  induction n with
  | zero =>
    intro A hA w _ hs
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨fun _ => A, fun _ => hA, fun i j hij => (hij (Subsingleton.elim i j)).elim,
      Set.iUnion_const A, fun i => ?_⟩
    rw [← hs, Subsingleton.elim i 0]
    simp
  | succ n ih =>
    intro A hA w hw hs
    rw [Fin.sum_univ_succ] at hs
    have hr : 0 ≤ ∑ i : Fin (n + 1), w i.succ := Finset.sum_nonneg fun i _ => hw _
    obtain ⟨B, hB, hBA, hBw⟩ := hn.exists_part h ha hA (hw 0) (by linarith)
    obtain ⟨P, hP, hd, hU, hPw⟩ := ih (ha.sdiff_mem hA hB) (fun i => w i.succ)
      (fun i => hw _) (by rw [h.sdiff ha hA hB hBA]; linarith)
    have hsub : ∀ i, P i ⊆ A \ B := fun i => hU ▸ Set.subset_iUnion P i
    refine ⟨Fin.cons B P, fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hB
      · exact hP j
    · revert hij
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun hij => (hij rfl).elim
      · exact fun _ => Set.disjoint_left.2 fun x hx hy => (hsub j' hy).2 hx
      · exact fun _ => Set.disjoint_left.2 fun x hx hy => (hsub i' hx).2 hy
      · exact fun hij => hd fun h0 => hij (congrArg Fin.succ h0)
    · have : ⋃ i, (Fin.cons B P : Fin (n + 2) → Set S) i = B ∪ ⋃ i, P i := by
        ext x
        simp [Fin.exists_fin_succ]
      rw [this, hU, Set.union_sdiff_cancel hBA]
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hBw
      · exact hPw j

/-- A non-atomic probability has, for every `n ≥ 1`, a partition of `S` into `n` events of
probability `1 / n`. -/
theorem IsNonAtomic.exists_uniform_partition (hn : IsNonAtomic 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) {n : ℕ} (hpos : 0 < n) :
    ∃ P : Fin n → Set S, (∀ i, P i ∈ 𝒜) ∧ IsEventPartition P ∧ ∀ i, μ (P i) = 1 / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨P, hP, hd, hU, hw⟩ := hn.exists_partition h ha m ha.univ_mem
    (fun _ => 1 / ((m + 1 : ℕ) : ℝ)) (fun _ => by positivity) (by
      rw [h.univ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp)
  exact ⟨P, hP, ⟨hd, hU⟩, hw⟩

/-- A non-atomic probability has partitions into events of arbitrarily small probability. -/
theorem IsNonAtomic.smallPartitions (hn : IsNonAtomic 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) : HasSmallPartitions 𝒜 μ := by
  intro ε hε
  obtain ⟨n, hlt⟩ := exists_nat_one_div_lt hε
  obtain ⟨P, hP, hpart, hw⟩ := hn.exists_uniform_partition h ha n.succ_pos
  exact ⟨n + 1, P, hP, hpart, fun i => by rw [hw]; push_cast; exact hlt⟩

/-! ### Recursion and crossing -/

/-- Dependent choice: a step that preserves `p` and relates neighbours can be iterated. -/
theorem exists_seq_of_step {α : Type*} {p : α → Prop} {q : α → α → Prop} (a : α) (ha : p a)
    (h : ∀ x, p x → ∃ y, p y ∧ q x y) :
    ∃ f : ℕ → α, f 0 = a ∧ ∀ n, p (f n) ∧ q (f n) (f (n + 1)) := by
  choose! g hg using h
  have hp : ∀ n, p (g^[n] a) := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hg _ ih).1
  refine ⟨fun n => g^[n] a, rfl, fun n => ⟨hp n, ?_⟩⟩
  change q _ (g^[n + 1] a)
  rw [Function.iterate_succ_apply']
  exact (hg _ (hp n)).2

/-- Partitions into small events give middle thirds: add the pieces inside `A` one by one until one
third of the probability of `A` is reached. -/
theorem HasSmallPartitions.middleThirds (hp : HasSmallPartitions 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) : HasMiddleThirds 𝒜 μ := by
  classical
  intro A hA hpos
  obtain ⟨n, P, hP, hpart, hlt⟩ := hp (1 / 3 * μ A) (by linarith)
  let U : ℕ → Set S := fun k => A ∩ ⋃ i ∈ (Finset.univ : Finset (Fin n)).filter (·.val < k), P i
  have hU : ∀ k, U k ∈ 𝒜 := fun k => ha.inter_mem hA (ha.biUnion_mem _ fun i _ => hP i)
  have hex : ∃ k, 1 / 3 * μ A ≤ μ (U k) := by
    refine ⟨n, ?_⟩
    have : U n = A := by
      refine Set.inter_eq_self_of_subset_left fun x _ => ?_
      have hx : x ∈ ⋃ i, P i := hpart.iUnion_eq ▸ Set.mem_univ x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion₂.2 ⟨i, by simp, hi⟩
    rw [this]
    linarith
  have hk := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (m := m) hex
  generalize Nat.find hex = k at hk hmin
  rcases k with _ | k
  · have : U 0 = ∅ := by simp [U]
    rw [this, h.empty ha] at hk
    linarith
  · refine ⟨U (k + 1), hU _, Set.inter_subset_left, hk, ?_⟩
    have h1 := not_le.1 (hmin k k.lt_succ_self)
    by_cases hkn : k < n
    · have hs : U (k + 1) ⊆ U k ∪ P ⟨k, hkn⟩ := by
        rintro x ⟨hxA, hx⟩
        obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
        rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi) with hlt | heq
        · exact Or.inl ⟨hxA, Set.mem_iUnion₂.2 ⟨i, by simpa using hlt, hx⟩⟩
        · right
          have : i = ⟨k, hkn⟩ := Fin.ext heq
          exact this ▸ hx
      have h2 := h.mono ha (hU _) (ha.union_mem (hU k) (hP ⟨k, hkn⟩)) hs
      have h3 := h.union_le ha (hU k) (hP ⟨k, hkn⟩)
      linarith [hlt ⟨k, hkn⟩]
    · have hs : U (k + 1) ⊆ U k := by
        rintro x ⟨hxA, hx⟩
        obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
        exact ⟨hxA, Set.mem_iUnion₂.2 ⟨i, by simpa using by omega, hx⟩⟩
      linarith [h.mono ha (hU _) (hU _) hs]

/-! ### Where the definitions agree -/

/-- One step of the approximation of `t` from both sides. -/
theorem HasMiddleThirds.squeeze_step (hm : HasMiddleThirds 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) {L U : Set S} {t : ℝ} (hL : L ∈ 𝒜) (hU : U ∈ 𝒜) (hLU : L ⊆ U)
    (h1 : μ L ≤ t) (h2 : t ≤ μ U) :
    ∃ L' U' : Set S, L' ∈ 𝒜 ∧ U' ∈ 𝒜 ∧ L' ⊆ U' ∧ μ L' ≤ t ∧ t ≤ μ U' ∧ L ⊆ L' ∧ U' ⊆ U ∧
      μ U' - μ L' ≤ 2 / 3 * (μ U - μ L) := by
  have hD := ha.sdiff_mem hU hL
  have hd := h.sdiff ha hU hL hLU
  rcases (h.nonneg _ hD).eq_or_lt with hz | hp
  · exact ⟨L, U, hL, hU, hLU, h1, h2, subset_rfl, subset_rfl, by linarith⟩
  · obtain ⟨B, hB, hBD, hB1, hB2⟩ := hm _ hD hp
    have hLB := h.add L hL B hB (Set.disjoint_left.2 fun x hx hy => (hBD hy).2 hx)
    have hBU : L ∪ B ⊆ U := Set.union_subset hLU fun x hx => (hBD hx).1
    rcases le_total (μ (L ∪ B)) t with hle | hle
    · exact ⟨L ∪ B, U, ha.union_mem hL hB, hU, hBU, hle, h2, Set.subset_union_left, subset_rfl,
        by linarith⟩
    · exact ⟨L, L ∪ B, hL, ha.union_mem hL hB, Set.subset_union_left, h1, hle, subset_rfl, hBU,
        by linarith⟩

/-- On a σ-algebra the second definition implies the third, for finitely additive probabilities. -/
theorem HasMiddleThirds.nonAtomic (hm : HasMiddleThirds 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (hσ : IsSigmaAlgebra 𝒜) : IsNonAtomic 𝒜 μ := by
  have ha := hσ.alg
  intro A hA hpos r hr
  have ht0 : 0 ≤ r * μ A := mul_nonneg hr.1 hpos.le
  have ht1 : r * μ A ≤ μ A := mul_le_of_le_one_left hpos.le hr.2
  obtain ⟨f, hf0, hf⟩ := exists_seq_of_step
    (p := fun x : Set S × Set S => x.1 ∈ 𝒜 ∧ x.2 ∈ 𝒜 ∧ x.1 ⊆ x.2 ∧ μ x.1 ≤ r * μ A ∧
      r * μ A ≤ μ x.2)
    (q := fun x y => x.1 ⊆ y.1 ∧ y.2 ⊆ x.2 ∧ μ y.2 - μ y.1 ≤ 2 / 3 * (μ x.2 - μ x.1))
    (∅, A) ⟨ha.empty_mem, hA, Set.empty_subset _, by rw [h.empty ha]; exact ht0, ht1⟩
    (by
      rintro ⟨L, U⟩ ⟨hL, hU, hs, h1, h2⟩
      obtain ⟨L', U', h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.squeeze_step h ha hL hU hs h1 h2
      exact ⟨(L', U'), ⟨h3, h4, h5, h6, h7⟩, h8, h9, h10⟩)
  have hgap : ∀ n, μ (f n).2 - μ (f n).1 ≤ (2 / 3) ^ n * μ A := by
    intro n
    induction n with
    | zero => simp [hf0, h.empty ha]
    | succ n ih =>
      have := (hf n).2.2.2
      rw [pow_succ]
      linarith
  have hLm : Monotone fun n => (f n).1 := monotone_nat_of_le_succ fun n => (hf n).2.1
  have hUm : Antitone fun n => (f n).2 := antitone_nat_of_succ_le fun n => (hf n).2.2.1
  have hB : ⋃ n, (f n).1 ∈ 𝒜 := hσ.iUnion_mem _ fun n => (hf n).1.1
  have hBU : ∀ n, ⋃ k, (f k).1 ⊆ (f n).2 := by
    intro n x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    exact hUm (le_max_right k n) ((hf (max k n)).1.2.2.1 (hLm (le_max_left k n) hk))
  refine ⟨⋃ n, (f n).1, hB, ?_, ?_⟩
  · have := hBU 0
    rwa [hf0] at this
  · have hlim : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * μ A) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
        (by norm_num)).mul_const (μ A)
    have hbd : ∀ n, |μ (⋃ n, (f n).1) - r * μ A| ≤ (2 / 3 : ℝ) ^ n * μ A := by
      intro n
      have h1 := h.mono ha (hf n).1.1 hB (Set.subset_iUnion (fun n => (f n).1) n)
      have h2 := h.mono ha hB (hf n).1.2.1 (hBU n)
      have h3 := (hf n).1.2.2.2
      rw [abs_le]
      constructor <;> linarith [hgap n]
    have := ge_of_tendsto' hlim hbd
    linarith [abs_nonpos_iff.1 this]

/-- **The second and the third definition agree** for finitely additive probabilities on a
σ-algebra (Gilboa, p. 154). -/
theorem claim_11_4_thirds_iff_nonAtomic (h : IsFiniteProb 𝒜 μ) (hσ : IsSigmaAlgebra 𝒜) :
    HasMiddleThirds 𝒜 μ ↔ IsNonAtomic 𝒜 μ :=
  ⟨fun hm => hm.nonAtomic h hσ, claim_11_4_nonAtomic_thirds⟩

/-- In particular they agree when all subsets of `S` are events, Savage's case. -/
theorem claim_11_4_thirds_iff_nonAtomic_all_subsets (h : IsFiniteProb Set.univ μ) :
    HasMiddleThirds Set.univ μ ↔ IsNonAtomic Set.univ μ :=
  claim_11_4_thirds_iff_nonAtomic h isSigmaAlgebra_univ

/-- On a σ-algebra, a finitely additive probability is non-atomic iff `S` has finite partitions
into events of arbitrarily small probability. -/
theorem nonAtomic_iff_smallPartitions (h : IsFiniteProb 𝒜 μ) (hσ : IsSigmaAlgebra 𝒜) :
    IsNonAtomic 𝒜 μ ↔ HasSmallPartitions 𝒜 μ :=
  ⟨fun hn => hn.smallPartitions h hσ.alg, fun hp => (hp.middleThirds h hσ.alg).nonAtomic h hσ⟩

/-- Without atoms every event of positive probability has parts of small positive probability. -/
theorem HasNoAtoms.exists_small (hn : HasNoAtoms 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) {A : Set S} (hA : A ∈ 𝒜) (hpos : 0 < μ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ∈ 𝒜, B ⊆ A ∧ 0 < μ B ∧ μ B < ε := by
  have key : ∀ n : ℕ, ∃ B ∈ 𝒜, B ⊆ A ∧ 0 < μ B ∧ μ B ≤ (1 / 2) ^ n * μ A := by
    intro n
    induction n with
    | zero => exact ⟨A, hA, subset_rfl, hpos, by simp⟩
    | succ n ih =>
      obtain ⟨B, hB, hBA, hB0, hBn⟩ := ih
      have hnot := hn B
      unfold IsAtomEvent at hnot
      push Not at hnot
      obtain ⟨C, hC, hCB, hC0, hC1⟩ := hnot hB hB0
      have h1 := h.sdiff ha hB hC hCB
      have h2 := h.mono ha hC hB hCB
      have h3 : 0 < μ C := lt_of_le_of_ne (h.nonneg C hC) (Ne.symm hC0)
      have h4 : μ C < μ B := lt_of_le_of_ne h2 hC1
      rw [pow_succ]
      rcases le_total (μ C) (1 / 2 * μ B) with hle | hle
      · exact ⟨C, hC, hCB.trans hBA, h3, by linarith⟩
      · exact ⟨B \ C, ha.sdiff_mem hB hC, Set.sdiff_subset.trans hBA, by linarith, by linarith⟩
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * μ A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (μ A)
  obtain ⟨n, hlt⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨B, hB, hBA, hB0, hBn⟩ := key n
  exact ⟨B, hB, hBA, hB0, hBn.trans_lt hlt⟩

/-- **Sierpinski's theorem**: for a σ-additive probability on a σ-algebra the first definition
implies the third. -/
theorem HasNoAtoms.nonAtomic (hn : HasNoAtoms 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (hσ : IsSigmaAlgebra 𝒜) (hs : SigmaAdditive 𝒜 μ) : IsNonAtomic 𝒜 μ := by
  have ha := hσ.alg
  intro A hA hpos r hr
  have ht0 : 0 ≤ r * μ A := mul_nonneg hr.1 hpos.le
  have ht1 : r * μ A ≤ μ A := mul_le_of_le_one_left hpos.le hr.2
  generalize r * μ A = t at ht0 ht1
  have step : ∀ X : Set S, (X ∈ 𝒜 ∧ X ⊆ A ∧ μ X ≤ t) → ∃ Y : Set S, (Y ∈ 𝒜 ∧ Y ⊆ A ∧ μ Y ≤ t) ∧
      (X ⊆ Y ∧ ∀ C ∈ 𝒜, C ⊆ A \ X → μ (X ∪ C) ≤ t → μ C ≤ 2 * (μ Y - μ X)) := by
    rintro X ⟨hX, hXA, hXt⟩
    let T : Set ℝ := {c | ∃ C ∈ 𝒜, C ⊆ A \ X ∧ μ (X ∪ C) ≤ t ∧ μ C = c}
    have hT0 : (0 : ℝ) ∈ T :=
      ⟨∅, ha.empty_mem, Set.empty_subset _, by rwa [Set.union_empty], h.empty ha⟩
    have hTb : BddAbove T := ⟨1, by
      rintro c ⟨C, hC, -, -, rfl⟩
      exact h.le_one ha hC⟩
    have h0 : 0 ≤ sSup T := le_csSup hTb hT0
    rcases h0.eq_or_lt with hz | hp
    · refine ⟨X, ⟨hX, hXA, hXt⟩, subset_rfl, fun C hC hCA hCt => ?_⟩
      rw [sub_self, mul_zero, hz]
      exact le_csSup hTb ⟨C, hC, hCA, hCt, rfl⟩
    · obtain ⟨c, ⟨D, hD, hDA, hDt, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup ⟨0, hT0⟩ (half_lt_self hp)
      refine ⟨X ∪ D, ⟨ha.union_mem hX hD, Set.union_subset hXA fun x hx => (hDA hx).1, hDt⟩,
        Set.subset_union_left, fun C hC hCA hCt => ?_⟩
      have h1 := le_csSup hTb ⟨C, hC, hCA, hCt, rfl⟩
      rw [h.add X hX D hD (Set.disjoint_left.2 fun x hx hy => (hDA hy).2 hx)]
      linarith
  obtain ⟨f, hf0, hf⟩ := exists_seq_of_step
    (p := fun X : Set S => X ∈ 𝒜 ∧ X ⊆ A ∧ μ X ≤ t)
    (q := fun X Y => X ⊆ Y ∧ ∀ C ∈ 𝒜, C ⊆ A \ X → μ (X ∪ C) ≤ t → μ C ≤ 2 * (μ Y - μ X))
    ∅ ⟨ha.empty_mem, Set.empty_subset _, by rwa [h.empty ha]⟩ step
  have hm : Monotone f := monotone_nat_of_le_succ fun n => (hf n).2.1
  have hB : ⋃ n, f n ∈ 𝒜 := hσ.iUnion_mem _ fun n => (hf n).1.1
  have hBA : ⋃ n, f n ⊆ A := Set.iUnion_subset fun n => (hf n).1.2.1
  have hlim := (claim_11_4_sigma_additivity_iff_continuity hσ h).1 hs f (fun n => (hf n).1.1) hm
  have hle : μ (⋃ n, f n) ≤ t := le_of_tendsto' hlim fun n => (hf n).1.2.2
  refine ⟨⋃ n, f n, hB, hBA, le_antisymm hle ?_⟩
  by_contra hlt
  have hlt := not_le.1 hlt
  have hR := h.sdiff ha hA hB hBA
  obtain ⟨C, hC, hCR, hC0, hCε⟩ := hn.exists_small h ha (ha.sdiff_mem hA hB) (by linarith)
    (sub_pos.2 hlt)
  have h1 : ∀ n, μ C ≤ 2 * (μ (f (n + 1)) - μ (f n)) := by
    intro n
    refine (hf n).2.2 C hC (fun x hx => ⟨(hCR hx).1, fun hy =>
      (hCR hx).2 (Set.mem_iUnion.2 ⟨n, hy⟩)⟩) ?_
    have h2 := h.union_le ha (hf n).1.1 hC
    have h3 := h.mono ha (hf n).1.1 hB (Set.subset_iUnion f n)
    linarith
  have h2 : Tendsto (fun n => 2 * (μ (f (n + 1)) - μ (f n))) atTop (𝓝 0) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 hlim).sub hlim
    simpa using this.const_mul 2
  linarith [ge_of_tendsto' h2 h1]

/-- **For σ-additive probabilities the three definitions coincide** (Gilboa, p. 154). -/
theorem claim_11_4_sigma_additive_coincide (h : IsFiniteProb 𝒜 μ) (hσ : IsSigmaAlgebra 𝒜)
    (hs : SigmaAdditive 𝒜 μ) :
    (HasNoAtoms 𝒜 μ ↔ HasMiddleThirds 𝒜 μ) ∧ (HasMiddleThirds 𝒜 μ ↔ IsNonAtomic 𝒜 μ) :=
  ⟨⟨fun hn => claim_11_4_nonAtomic_thirds (hn.nonAtomic h hσ hs), claim_11_4_thirds_noAtoms⟩,
    claim_11_4_thirds_iff_nonAtomic h hσ⟩

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A non-atomic probability on all subsets of the natural numbers

Gilboa, Sections 11.4.1-11.4.2, pp. 152-154, uses finitely additive probabilities that are defined
on all subsets of `S` and non-atomic. The book does not show that they exist. Here `density A` is
the limit, along an ultrafilter that contains all cofinite sets, of the frequency of `A` among the
first `n` natural numbers.

* `density` is a finitely additive probability on all subsets of `ℕ` and it is non-atomic; a
  residue class modulo `m` has probability `1 / m`.
* It is not σ-additive: every single number has probability zero.
* A set `S` carries a non-atomic finitely additive probability on all its subsets iff `S` is
  infinite (`exists_nonAtomic_iff_infinite`).

The limit operator `ultraLim` is also used for the measure in Savage's theorem.
-/

namespace Gilboa.QualitativeProbability

open Filter Topology

variable {S : Type*}

/-! ### Limits along an ultrafilter -/

/-- The limit of a real sequence along a fixed ultrafilter finer than `atTop`. -/
noncomputable def ultraLim (f : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) f

/-- A bounded sequence converges to its `ultraLim` along the ultrafilter. -/
theorem tendsto_ultraLim {f : ℕ → ℝ} {a b : ℝ} (h : ∀ n, f n ∈ Set.Icc a b) :
    Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 (ultraLim f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map f) (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall h)))
  exact tendsto_nhds_limUnder ⟨x, hx⟩

/-- If a sequence converges in the usual sense, `ultraLim` is its limit. -/
theorem ultraLim_eq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) : ultraLim f = x :=
  (h.mono_left Nat.hyperfilter_le_atTop).limUnder_eq

/-! ### Density -/

open Classical in
/-- The number of elements of `A` below `n`. -/
noncomputable def countBelow (A : Set ℕ) (n : ℕ) : ℕ := ((Finset.range n).filter (· ∈ A)).card

/-- The frequency of `A` among the first `n` natural numbers. -/
noncomputable def frequency (A : Set ℕ) (n : ℕ) : ℝ := countBelow A n / n

/-- The density of a set of natural numbers along the ultrafilter. -/
noncomputable def density (A : Set ℕ) : ℝ := ultraLim (frequency A)

theorem frequency_mem (A : Set ℕ) (n : ℕ) : frequency A n ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by unfold frequency; positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)⟩
  have := Finset.card_filter_le (Finset.range n) (· ∈ A)
  rw [Finset.card_range] at this
  exact Nat.cast_le.2 (by unfold countBelow; convert this)

theorem tendsto_density (A : Set ℕ) :
    Tendsto (frequency A) (hyperfilter ℕ : Filter ℕ) (𝓝 (density A)) :=
  tendsto_ultraLim (frequency_mem A)

/-- **A finitely additive probability on all subsets of a countable set** (cf. Gilboa, p. 152). -/
theorem density_isFiniteProb : IsFiniteProb Set.univ density := by
  classical
  refine ⟨fun A _ => ge_of_tendsto' (tendsto_density A) fun n => (frequency_mem A n).1,
    fun A _ B _ hd => ?_, ?_⟩
  · refine tendsto_nhds_unique (tendsto_density (A ∪ B))
      (((tendsto_density A).add (tendsto_density B)).congr fun n => ?_)
    have : countBelow (A ∪ B) n = countBelow A n + countBelow B n := by
      unfold countBelow
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]
        tauto
      · exact Finset.disjoint_left.2 fun x hx hy =>
          Set.disjoint_left.1 hd (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
    unfold frequency
    rw [this]
    push_cast
    ring
  · refine ultraLim_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : countBelow Set.univ n = n := by simp [countBelow]
    unfold frequency
    rw [this, div_self (by positivity)]

/-- A residue class modulo `m` has density `1 / m`. -/
theorem density_residue {m r : ℕ} (hr : r < m) : density {k | k % m = r} = 1 / m := by
  classical
  have hm : 0 < m := by omega
  have hc : ∀ n, countBelow {k | k % m = r} n = n / m + if r < n % m then 1 else 0 := by
    intro n
    have := Nat.count_modEq_card (b := n) (v := r) hm
    rw [Nat.mod_eq_of_lt hr, Nat.count_eq_card_filter_range] at this
    rw [← this]
    unfold countBelow
    congr 1
    ext x
    simp [Nat.ModEq, Nat.mod_eq_of_lt hr]
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  refine ultraLim_eq ?_
  have h1 : Tendsto (fun n : ℕ => 1 / (m : ℝ) - 1 / n) atTop (𝓝 (1 / m)) := by
    simpa using (tendsto_const_nhds (x := 1 / (m : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => 1 / (m : ℝ) + 1 / n) atTop (𝓝 (1 / m)) := by
    simpa using (tendsto_const_nhds (x := 1 / (m : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiv : (m : ℝ) * (n / m : ℕ) + (n % m : ℕ) = n := by exact_mod_cast Nat.div_add_mod n m
    have hmod : ((n % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt n hm
    have hmod0 : (0 : ℝ) ≤ (n % m : ℕ) := Nat.cast_nonneg _
    unfold frequency
    rw [hc]
  · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hmr hnr]
    split_ifs <;> push_cast <;> nlinarith
  · rw [div_add_div _ _ hmr.ne' hnr.ne', div_le_div_iff₀ hnr (by positivity)]
    split_ifs with hlt
    · push_cast
      nlinarith
    · push_cast
      nlinarith

/-- A periodic set of natural numbers has as density the share of its elements in one period. -/
theorem density_periodic {A : Set ℕ} {m : ℕ} (hm : 0 < m) (hA : ∀ k, k ∈ A ↔ k % m ∈ A) :
    density A = countBelow A m / m := by
  classical
  have hU : A = ⋃ r ∈ (Finset.range m).filter (· ∈ A), {k | k % m = r} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
      exists_eq_right']
    exact ⟨fun h => ⟨Nat.mod_lt k hm, (hA k).1 h⟩, fun h => (hA k).2 h.2⟩
  have h1 := density_isFiniteProb.biUnion isSetAlgebra_univ ((Finset.range m).filter (· ∈ A))
    (fun r => {k | k % m = r}) (fun _ _ => Set.mem_univ _) fun i _ j _ hij =>
      Set.disjoint_left.2 fun x hx hy => hij (hx.symm.trans hy)
  rw [← hU] at h1
  rw [h1, Finset.sum_congr rfl fun r hr =>
    density_residue (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rfl

/-- The residue classes modulo `m` partition the natural numbers. -/
theorem residue_isEventPartition {m : ℕ} (hm : 0 < m) :
    IsEventPartition fun r : Fin m => {k : ℕ | k % m = r} :=
  ⟨fun _ _ hij => Set.disjoint_left.2 fun _ hx hy => hij (Fin.ext (hx.symm.trans hy)),
    Set.eq_univ_of_forall fun k => Set.mem_iUnion.2 ⟨⟨k % m, Nat.mod_lt k hm⟩, rfl⟩⟩

/-- **Density is non-atomic** in the strongest of the three senses of Gilboa, p. 154: every set of
positive density has subsets of every proportion. -/
theorem density_isNonAtomic : IsNonAtomic Set.univ density := by
  rw [nonAtomic_iff_smallPartitions density_isFiniteProb isSigmaAlgebra_univ]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n + 1, _, fun _ => Set.mem_univ _, residue_isEventPartition n.succ_pos, fun r => ?_⟩
  rw [density_residue r.2]
  exact_mod_cast hn

/-! ### Which sets carry a non-atomic probability -/

/-- Under a non-atomic probability on all subsets every single state has probability zero. -/
theorem IsNonAtomic.singleton {μ : Set S → ℝ} (hn : IsNonAtomic Set.univ μ)
    (h : IsFiniteProb Set.univ μ) (s : S) : μ {s} = 0 := by
  by_contra h0
  have hp : 0 < μ {s} := lt_of_le_of_ne (h.nonneg _ (Set.mem_univ _)) (Ne.symm h0)
  obtain ⟨B, -, hB, he⟩ := hn {s} (Set.mem_univ _) hp (1 / 2) ⟨by norm_num, by norm_num⟩
  rcases Set.subset_singleton_iff_eq.1 hB with rfl | rfl
  · rw [h.empty isSetAlgebra_univ] at he
    linarith
  · linarith

/-- A finitely additive probability on all subsets need not be σ-additive: density is not, since
the natural numbers are a countable union of sets of density zero (cf. Gilboa, pp. 151-153). -/
theorem density_not_sigmaAdditive : ¬ SigmaAdditive Set.univ density := by
  intro h
  have h1 := h (fun n => {n}) (fun _ => Set.mem_univ _) fun i j hij =>
    Set.disjoint_singleton.2 hij
  simp only [density_isNonAtomic.singleton density_isFiniteProb, Set.iUnion_of_singleton,
    density_isFiniteProb.univ_eq] at h1
  exact zero_ne_one (hasSum_zero.unique h1)

/-- The image of a non-atomic probability under an injective map is one on the larger set. -/
theorem exists_nonAtomic_of_injective {T : Type*} {ν : Set T → ℝ} (h : IsFiniteProb Set.univ ν)
    (hn : IsNonAtomic Set.univ ν) {f : T → S} (hf : Function.Injective f) :
    IsFiniteProb Set.univ (fun A : Set S => ν (f ⁻¹' A)) ∧
      IsNonAtomic Set.univ fun A : Set S => ν (f ⁻¹' A) := by
  refine ⟨⟨fun A _ => h.nonneg _ (Set.mem_univ _), fun A _ B _ hd =>
    h.add _ (Set.mem_univ _) _ (Set.mem_univ _) (hd.preimage f), h.univ_eq⟩, ?_⟩
  intro A _ hp r hr
  obtain ⟨B, -, hB, he⟩ := hn _ (Set.mem_univ _) hp r hr
  refine ⟨f '' B, Set.mem_univ _, Set.image_subset_iff.2 hB, ?_⟩
  change ν (f ⁻¹' (f '' B)) = _
  rw [Set.preimage_image_eq B hf, he]

/-- **Existence.** All subsets of `S` can be given a finitely additive probability that is
non-atomic in the sense of the book exactly when `S` is infinite (cf. Gilboa, pp. 148-149, 154). -/
theorem exists_nonAtomic_iff_infinite :
    (∃ μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ) ↔ Infinite S := by
  constructor
  · rintro ⟨μ, h, hn⟩
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    cases nonempty_fintype S
    have h1 := h.iUnion isSetAlgebra_univ (fun s : S => {s}) (fun _ => Set.mem_univ _)
      fun i j hij => Set.disjoint_singleton.2 hij
    simp only [hn.singleton h, Set.iUnion_of_singleton, h.univ_eq, Finset.sum_const_zero] at h1
    exact one_ne_zero h1
  · intro _
    exact ⟨_, exists_nonAtomic_of_injective density_isFiniteProb density_isNonAtomic
      (Infinite.natEmbedding S).injective⟩

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The three definitions of a non-atomic probability differ

Gilboa, Section 11.4.2, p. 154, states that the three definitions coincide for σ-additive
probabilities but not for finitely additive ones. The two examples show where they part.

* The second does not imply the third on an algebra of events that is not a σ-algebra: the density
  of periodic sets of natural numbers can be halved, but takes only rational values
  (`claim_11_4_thirds_not_nonAtomic`). By `claim_11_4_thirds_iff_nonAtomic` this cannot happen on a
  σ-algebra.
* The first does not imply the second even if all subsets are events
  (`claim_11_4_noAtoms_not_thirds`): mix a non-atomic probability with a zero-one probability that
  gives probability one only to events that the first one does not neglect.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory

/-! ### Periodic sets -/

/-- The periodic sets of natural numbers. -/
def periodicEvents : Set (Set ℕ) := {A | ∃ m > 0, ∀ k, k ∈ A ↔ k % m ∈ A}

/-- The periodic sets form an algebra. -/
theorem periodicEvents_isSetAlgebra : IsSetAlgebra periodicEvents := by
  refine ⟨⟨1, one_pos, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · rintro A ⟨m, hm, hA⟩
    exact ⟨m, hm, fun k => not_congr (hA k)⟩
  · rintro A B ⟨m, hm, hA⟩ ⟨n, hn, hB⟩
    refine ⟨m * n, Nat.mul_pos hm hn, fun k => ?_⟩
    simp only [Set.mem_union]
    rw [hA k, hB k, hA (k % (m * n)), hB (k % (m * n)), Nat.mod_mul_right_mod,
      Nat.mod_mul_left_mod]

theorem density_periodic_isFiniteProb : IsFiniteProb periodicEvents density :=
  density_isFiniteProb.restrict (Set.subset_univ _)

/-- Every periodic set has a periodic part of half its density. -/
theorem density_periodic_half {A : Set ℕ} (hA : A ∈ periodicEvents) :
    ∃ B ∈ periodicEvents, B ⊆ A ∧ density B = 1 / 2 * density A := by
  classical
  obtain ⟨m, hm, hA⟩ := hA
  have h2 : 0 < 2 * m := by omega
  have hB : ∀ k, k ∈ {k | k ∈ A ∧ k % (2 * m) < m} ↔
      k % (2 * m) ∈ {k | k ∈ A ∧ k % (2 * m) < m} := by
    intro k
    simp only [Set.mem_ofPred_eq, Nat.mod_mod]
    rw [hA k, hA (k % (2 * m)), Nat.mod_mul_left_mod]
  refine ⟨_, ⟨2 * m, h2, hB⟩, fun k hk => hk.1, ?_⟩
  rw [density_periodic h2 hB, density_periodic hm hA]
  have hc : countBelow {k | k ∈ A ∧ k % (2 * m) < m} (2 * m) = countBelow A m := by
    unfold countBelow
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h3, h4⟩
      rw [Nat.mod_eq_of_lt h1] at h4
      exact ⟨h4, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨by omega, h3, ?_⟩
      rwa [Nat.mod_eq_of_lt (by omega)]
  rw [hc]
  push_cast
  field_simp

/-- **The second definition does not imply the third on an algebra** (Gilboa, p. 154): on the
periodic sets of natural numbers, density has middle thirds but is not non-atomic. -/
theorem claim_11_4_thirds_not_nonAtomic :
    IsSetAlgebra periodicEvents ∧ IsFiniteProb periodicEvents density ∧
      HasMiddleThirds periodicEvents density ∧ ¬ IsNonAtomic periodicEvents density := by
  refine ⟨periodicEvents_isSetAlgebra, density_periodic_isFiniteProb, fun A hA hp => ?_,
    fun hn => ?_⟩
  · obtain ⟨B, hB, hBA, he⟩ := density_periodic_half hA
    exact ⟨B, hB, hBA, by linarith, by linarith⟩
  · have h2 : (1 : ℝ) ≤ √2 := by
      rw [Real.one_le_sqrt]
      norm_num
    have h3 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    obtain ⟨B, ⟨m, hm, hB⟩, -, he⟩ := hn Set.univ periodicEvents_isSetAlgebra.univ_mem
      (by rw [density_isFiniteProb.univ_eq]; exact zero_lt_one) (√2 - 1)
      ⟨by linarith, by linarith⟩
    rw [density_isFiniteProb.univ_eq, mul_one, density_periodic hm hB] at he
    refine irrational_sqrt_two ⟨countBelow B m / m + 1, ?_⟩
    push_cast
    linarith

/-! ### No atoms, but no middle thirds -/

/-- The events of probability one form a proper filter. -/
theorem exists_ultrafilter_pos {S : Type*} {ν : Set S → ℝ} (h : IsFiniteProb Set.univ ν) :
    ∃ V : Ultrafilter S, ∀ A ∈ V, 0 < ν A := by
  let F : Filter S :=
    { sets := {A | ν A = 1}
      univ_sets := h.univ_eq
      sets_of_superset := fun {A B} hA hs => le_antisymm
        (h.le_one isSetAlgebra_univ (Set.mem_univ B))
        ((show ν A = 1 from hA) ▸ h.mono isSetAlgebra_univ (Set.mem_univ A) (Set.mem_univ B) hs)
      inter_sets := fun {A B} hA hB => by
        have h1 := h.union_add_inter isSetAlgebra_univ (Set.mem_univ A) (Set.mem_univ B)
        have h2 := h.le_one isSetAlgebra_univ (Set.mem_univ (A ∪ B))
        have h3 := h.le_one isSetAlgebra_univ (Set.mem_univ (A ∩ B))
        change ν A = 1 at hA
        change ν B = 1 at hB
        change ν (A ∩ B) = 1
        linarith }
  have hF : F.NeBot := ⟨fun h0 => by
    have h1 : ∅ ∈ F := h0 ▸ Filter.mem_bot
    have h2 : ν ∅ = 1 := h1
    rw [h.empty isSetAlgebra_univ] at h2
    exact zero_ne_one h2⟩
  refine ⟨Ultrafilter.of F, fun A hA => lt_of_le_of_ne (h.nonneg A (Set.mem_univ _)) fun h0 => ?_⟩
  have h1 : Aᶜ ∈ F := by
    change ν Aᶜ = 1
    rw [h.compl isSetAlgebra_univ (Set.mem_univ A), ← h0, sub_zero]
  exact Ultrafilter.compl_notMem_iff.2 hA (Ultrafilter.of_le F h1)

open Classical in
/-- Nine tenths of a zero-one probability plus one tenth of `ν`. -/
noncomputable def lopsided {S : Type*} (V : Ultrafilter S) (ν : Set S → ℝ) (A : Set S) : ℝ :=
  9 / 10 * (if A ∈ V then 1 else 0) + 1 / 10 * ν A

theorem lopsided_isFiniteProb {S : Type*} (V : Ultrafilter S) {ν : Set S → ℝ}
    (h : IsFiniteProb Set.univ ν) : IsFiniteProb Set.univ (lopsided V ν) := by
  classical
  refine ⟨fun A hA => ?_, fun A hA B hB hd => ?_, ?_⟩
  · have := h.nonneg A hA
    unfold lopsided
    split_ifs <;> linarith
  · have h1 : ¬ (A ∈ V ∧ B ∈ V) := fun hV => by
      have := V.inter_mem hV.1 hV.2
      rw [Set.disjoint_iff_inter_eq_empty.1 hd] at this
      exact V.empty_notMem this
    have h2 : A ∪ B ∈ V ↔ A ∈ V ∨ B ∈ V := Ultrafilter.union_mem_iff
    unfold lopsided
    rw [h.add A hA B hB hd]
    by_cases h3 : A ∈ V <;> by_cases h4 : B ∈ V
    · exact (h1 ⟨h3, h4⟩).elim
    all_goals
      simp only [h2, h3, h4, or_true, or_false, or_self, ite_true, ite_false]
      ring
  · unfold lopsided
    have hu : Set.univ ∈ V := Filter.univ_mem
    simp only [h.univ_eq, hu, ite_true]
    norm_num

/-- **The first definition does not imply the second, even when all subsets are events** (Gilboa,
p. 154). Every infinite set `S` has a finitely additive probability on all its subsets with no atom,
for which no event at all has probability between one third and two thirds. -/
theorem claim_11_4_noAtoms_not_thirds {S : Type*} [Infinite S] :
    ∃ μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ HasNoAtoms Set.univ μ ∧
      ¬ HasMiddleThirds Set.univ μ := by
  classical
  obtain ⟨ν, hν, hn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  obtain ⟨V, hV⟩ := exists_ultrafilter_pos hν
  have hμ := lopsided_isFiniteProb V hν
  have hpos : ∀ A, 0 < ν A → 0 < lopsided V ν A := fun A hA => by
    unfold lopsided
    split_ifs <;> linarith
  refine ⟨lopsided V ν, hμ, ?_, fun hm => ?_⟩
  · rintro A ⟨-, hA, hat⟩
    have hνA : 0 < ν A := by
      by_contra h0
      have h1 : A ∉ V := fun hAV => h0 (hV A hAV)
      unfold lopsided at hA
      simp only [h1, ite_false] at hA
      linarith
    obtain ⟨B, -, hB, he⟩ := hn A (Set.mem_univ _) hνA (1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 := hpos B (by linarith)
    have h2 := hpos (A \ B) (by
      rw [hν.sdiff isSetAlgebra_univ (Set.mem_univ _) (Set.mem_univ _) hB]
      linarith)
    rw [hμ.sdiff isSetAlgebra_univ (Set.mem_univ _) (Set.mem_univ _) hB] at h2
    rcases hat B (Set.mem_univ _) hB with h3 | h3 <;> linarith
  · obtain ⟨B, -, -, h1, h2⟩ := hm Set.univ (Set.mem_univ _)
      (by rw [hμ.univ_eq]; exact zero_lt_one)
    have h3 := hν.nonneg B (Set.mem_univ _)
    have h4 := hν.le_one isSetAlgebra_univ (Set.mem_univ B)
    rw [hμ.univ_eq] at h1 h2
    unfold lopsided at h1 h2
    split_ifs at h1 h2 <;> linarith

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Length on all subsets: σ-additive is impossible, finitely additive is possible

Gilboa, Section 11.4.1, pp. 151-152 and footnote 83.

* `claim_11_4_vitali`, `claim_11_4_vitali_unit_interval`: no σ-additive measure on all subsets of
  the line, or of `[0, 1]`, gives every interval its length and is invariant under shifts.
* `claim_11_4_lebesgue`: Lebesgue measure does so on a σ-algebra.
* `claim_11_4_finitely_additive_extension`: every probability measure on a σ-algebra extends to a
  finitely additive probability on all subsets; in particular Lebesgue measure on `[0, 1]`
  (`claim_11_4_lebesgue_extension`). The proof extends the integral to all bounded functions as a
  positive linear functional (M. Riesz).
* The extension of Lebesgue measure on `[0, 1]` is non-atomic, a second example for Savage's theorem
  besides the density of sets of natural numbers.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology
open scoped ENNReal unitInterval

/-! ### Vitali's argument -/

/-- The core of Vitali's argument: no σ-additive set function on the subsets of `[0, 1]` gives
`[0, 1]` and `[1/3, 2/3]` their lengths and is invariant under shifts inside `[0, 1]`. -/
theorem vitali_core {μ : Set ℝ → ℝ≥0∞}
    (hσ : ∀ A : ℕ → Set ℝ, (∀ n, A n ⊆ Set.Icc 0 1) → Pairwise (Function.onFun Disjoint A) →
      μ (⋃ n, A n) = ∑' n, μ (A n))
    (h1 : μ (Set.Icc 0 1) = 1) (h2 : μ (Set.Icc (1 / 3) (2 / 3)) = ENNReal.ofReal (1 / 3))
    (hs : ∀ (A : Set ℝ) (x : ℝ), A ⊆ Set.Icc 0 1 → (fun a => a + x) '' A ⊆ Set.Icc 0 1 →
      μ ((fun a => a + x) '' A) = μ A) : False := by
  classical
  have mono : ∀ A B : Set ℝ, A ⊆ B → B ⊆ Set.Icc 0 1 → μ A ≤ μ B := by
    intro A B hAB hB
    let C : ℕ → Set ℝ := fun n => if n = 0 then A else if n = 1 then B \ A else ∅
    have hU : ⋃ n, C n = B := by
      ext x
      simp only [Set.mem_iUnion, C]
      constructor
      · rintro ⟨n, hn⟩
        split_ifs at hn
        · exact hAB hn
        · exact hn.1
        · exact hn.elim
      · intro hx
        by_cases hxA : x ∈ A
        · exact ⟨0, by simpa using hxA⟩
        · exact ⟨1, by simp [hx, hxA]⟩
    have h := hσ C (fun n => (hU ▸ Set.subset_iUnion C n).trans hB) (by
      intro i j hij
      refine Set.disjoint_left.2 fun x hx hy => ?_
      simp only [C] at hx hy
      split_ifs at hx hy <;> simp_all)
    rw [hU] at h
    rw [h]
    exact ENNReal.le_tsum (f := fun n => μ (C n)) 0
  -- choose one point of the middle third in each class of numbers with rational differences
  let J : Set ℝ := Set.Icc (1 / 3) (2 / 3)
  have hrep : ∀ x : ℝ, ∃ v : ℝ, x ∈ J → v ∈ J ∧ ∃ q : ℚ, x - v = q := fun x =>
    ⟨x, fun hx => ⟨hx, 0, by simp⟩⟩
  let c : Set ℝ → ℝ := fun K => if h : K.Nonempty then h.choose else 0
  let cls : ℝ → Set ℝ := fun x => {v | v ∈ J ∧ ∃ q : ℚ, x - v = q}
  let ρ : ℝ → ℝ := fun x => c (cls x)
  have hρ : ∀ x ∈ J, ρ x ∈ cls x := by
    intro x hx
    have hne : (cls x).Nonempty := ⟨x, hx, 0, by simp⟩
    simp only [ρ, c, hne, ↓reduceDIte]
    exact hne.choose_spec
  have hcls : ∀ x y : ℝ, (∃ q : ℚ, x - y = q) → cls x = cls y := by
    rintro x y ⟨q, hq⟩
    ext v
    constructor
    · rintro ⟨hv, p, hp⟩
      exact ⟨hv, p - q, by push_cast; linarith⟩
    · rintro ⟨hv, p, hp⟩
      exact ⟨hv, p + q, by push_cast; linarith⟩
  let V : Set ℝ := ρ '' J
  have hVJ : V ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hρ x hx).1
  have hV : ∀ v ∈ V, ∀ w ∈ V, (∃ q : ℚ, v - w = q) → v = w := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨q, hq⟩
    obtain ⟨-, a, ha⟩ := hρ x hx
    obtain ⟨-, b, hb⟩ := hρ y hy
    have : cls x = cls y := hcls x y ⟨a + q - b, by push_cast; linarith⟩
    simp only [ρ, this]
  -- the rational shifts of size at most one third
  have hQ : {q : ℚ | |q| ≤ 1 / 3}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (1 : ℚ) / (n + 3)) ?_ ?_
    · intro m n hmn
      have h3 : ((m : ℚ) + 3) = n + 3 := by
        have hm : ((m : ℚ) + 3) ≠ 0 := by positivity
        have hn : ((n : ℚ) + 3) ≠ 0 := by positivity
        field_simp at hmn
        linarith
      have h4 : (m : ℚ) = n := by linarith
      exact_mod_cast h4
    · intro n
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℚ)])
  have := hQ.to_subtype
  obtain ⟨_⟩ := nonempty_denumerable {q : ℚ | |q| ≤ 1 / 3}
  let e := (Denumerable.eqv {q : ℚ | |q| ≤ 1 / 3}).symm
  let A : ℕ → Set ℝ := fun n => (fun a => a + ((e n : ℚ) : ℝ)) '' V
  have he : ∀ n, -(1 / 3) ≤ ((e n : ℚ) : ℝ) ∧ ((e n : ℚ) : ℝ) ≤ 1 / 3 := by
    intro n
    have h3 : |(e n : ℚ)| ≤ 1 / 3 := (e n).2
    rw [abs_le] at h3
    constructor
    · have := h3.1
      have h4 : ((-(1 / 3) : ℚ) : ℝ) ≤ ((e n : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h4
      exact h4
    · have := h3.2
      have h4 : ((e n : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h4
      exact h4
  have hV1 : V ⊆ Set.Icc 0 1 := fun v hv =>
    ⟨by linarith [(hVJ hv).1], by linarith [(hVJ hv).2]⟩
  have hA1 : ∀ n, A n ⊆ Set.Icc 0 1 := by
    rintro n _ ⟨v, hv, rfl⟩
    have h3 := hVJ hv
    have h4 := he n
    exact ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    simp only at hvw
    have hvw' : v = w := hV v hv w hw ⟨e n - e m, by push_cast; linarith⟩
    subst hvw'
    have h3 : ((e n : ℚ) : ℝ) = ((e m : ℚ) : ℝ) := by linarith
    have h4 : (e n : ℚ) = (e m : ℚ) := by exact_mod_cast h3
    exact hmn (e.injective (Subtype.ext h4)).symm
  have hcover : J ⊆ ⋃ n, A n := by
    intro x hx
    obtain ⟨h3, q, hq⟩ := hρ x hx
    have hq' : |q| ≤ 1 / 3 := by
      have : |(q : ℝ)| ≤ 1 / 3 := by
        rw [← hq, abs_le]
        constructor <;> linarith [hx.1, hx.2, h3.1, h3.2]
      have h4 : ((|q| : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by
        push_cast
        exact this
      exact_mod_cast h4
    refine Set.mem_iUnion.2 ⟨e.symm ⟨q, hq'⟩, ρ x, ⟨x, hx, rfl⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    linarith
  have hsum := hσ A hA1 hd
  have hshift : ∀ n, μ (A n) = μ V := fun n => hs V _ hV1 (hA1 n)
  simp only [hshift] at hsum
  have hU1 : ⋃ n, A n ⊆ Set.Icc 0 1 := Set.iUnion_subset hA1
  by_cases h0 : μ V = 0
  · rw [h0, tsum_zero] at hsum
    have := mono _ _ hcover hU1
    rw [hsum, h2, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at hsum
    have := mono _ _ hU1 subset_rfl
    rw [hsum, h1] at this
    exact absurd this (by simp)

/-- **Lebesgue's observation for the line** (Gilboa, pp. 151-152, footnote 83): no σ-additive
measure on all subsets of the real line has `μ [a, b] = b - a` for `a ≤ b` and `μ (A + x) = μ A`. -/
theorem claim_11_4_vitali :
    ¬ ∃ μ : Set ℝ → ℝ≥0∞,
      (∀ A : ℕ → Set ℝ, Pairwise (Function.onFun Disjoint A) → μ (⋃ n, A n) = ∑' n, μ (A n)) ∧
        (∀ a b : ℝ, a ≤ b → μ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          ∀ (A : Set ℝ) (x : ℝ), μ ((fun a => a + x) '' A) = μ A := by
  rintro ⟨μ, h1, h2, h3⟩
  refine vitali_core (fun A _ hd => h1 A hd) ?_ ?_ fun A x _ _ => h3 A x
  · rw [h2 0 1 zero_le_one, sub_zero, ENNReal.ofReal_one]
  · rw [h2 _ _ (by norm_num)]
    norm_num

/-- **The same for `[0, 1]`** (Gilboa, p. 152): no σ-additive measure on all subsets of `[0, 1]`
gives every interval its length and is invariant under the shifts that stay in `[0, 1]`. -/
theorem claim_11_4_vitali_unit_interval :
    ¬ ∃ μ : Set ℝ → ℝ≥0∞,
      (∀ A : ℕ → Set ℝ, (∀ n, A n ⊆ Set.Icc 0 1) → Pairwise (Function.onFun Disjoint A) →
        μ (⋃ n, A n) = ∑' n, μ (A n)) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          ∀ (A : Set ℝ) (x : ℝ), A ⊆ Set.Icc 0 1 → (fun a => a + x) '' A ⊆ Set.Icc 0 1 →
            μ ((fun a => a + x) '' A) = μ A := by
  rintro ⟨μ, h1, h2, h3⟩
  refine vitali_core h1 ?_ ?_ h3
  · rw [h2 0 1 le_rfl zero_le_one le_rfl, sub_zero, ENNReal.ofReal_one]
  · rw [h2 _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- **Lebesgue's solution** (Gilboa, p. 152): the Lebesgue measurable sets (`NullMeasurableSet`)
form a σ-algebra that contains the intervals. On it there is a σ-additive measure that gives
intervals their length and is invariant under shifts. -/
theorem claim_11_4_lebesgue :
    IsSigmaAlgebra {A : Set ℝ | NullMeasurableSet A} ∧
      (∀ a b : ℝ, NullMeasurableSet (Set.Icc a b)) ∧
      (∀ A : ℕ → Set ℝ, (∀ n, NullMeasurableSet (A n)) →
        Pairwise (Function.onFun Disjoint A) →
        volume (⋃ n, A n) = ∑' n, volume (A n)) ∧
        (∀ a b : ℝ, volume (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          ∀ (A : Set ℝ) (x : ℝ), volume ((fun a => a + x) '' A) = volume A :=
  ⟨⟨⟨MeasurableSet.empty.nullMeasurableSet, fun _ h => h.compl, fun _ _ h k => h.union k⟩,
      fun _ h => NullMeasurableSet.iUnion h⟩, fun _ _ => measurableSet_Icc.nullMeasurableSet,
    fun _ hA hd => measure_iUnion₀ (fun _ _ hij => (hd hij).aedisjoint) hA,
    fun _ _ => Real.volume_Icc,
    fun A x => by simp⟩

/-! ### Extension to all subsets -/

variable {S : Type*}

/-- The bounded real functions on `S`. -/
def boundedFns (S : Type*) : Submodule ℝ (S → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ s, |f s| ≤ C}
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun s => (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩
  zero_mem' := ⟨0, fun s => by simp⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨|c| * C, fun s => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg c)

/-- The measurable functions among the bounded ones. -/
def boundedMeasurable (S : Type*) [MeasurableSpace S] : Submodule ℝ (boundedFns S) where
  carrier := {f | Measurable (f : S → ℝ)}
  add_mem' := fun {_ _} hf hg => Measurable.add hf hg
  zero_mem' := measurable_const
  smul_mem' := fun c {_} hf => Measurable.const_smul hf c

theorem integrable_of_bounded [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : boundedMeasurable S) : Integrable (fun s => (f : boundedFns S).1 s) P := by
  obtain ⟨C, hC⟩ := (f : boundedFns S).2
  exact Integrable.of_bound (Measurable.aestronglyMeasurable f.2) C
    (Eventually.of_forall fun s => by simpa using hC s)

/-- The integral as a linear functional on the bounded measurable functions. -/
noncomputable def integralFunctional [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P] :
    boundedFns S →ₗ.[ℝ] ℝ where
  domain := boundedMeasurable S
  toFun :=
    { toFun := fun f => ∫ s, (f : boundedFns S).1 s ∂P
      map_add' := fun f g => integral_add (integrable_of_bounded P f) (integrable_of_bounded P g)
      map_smul' := fun c _ => integral_const_mul c _ }

/-- The cone of nonnegative bounded functions. -/
def nonnegCone (S : Type*) : PointedCone ℝ (boundedFns S) where
  carrier := {f | ∀ s, 0 ≤ f.1 s}
  add_mem' := fun {_ _} hf hg s => add_nonneg (hf s) (hg s)
  zero_mem' := fun _ => le_rfl
  smul_mem' := fun c {_} hf s => mul_nonneg c.2 (hf s)

open Classical in
/-- The indicator of a set as a bounded function. -/
noncomputable def indicatorFn (A : Set S) : boundedFns S :=
  ⟨fun s => if s ∈ A then 1 else 0, 1, fun s => by
    by_cases h : s ∈ A <;> simp [h]⟩

/-- **Finitely additive extension** (Gilboa, p. 152): every probability measure on a σ-algebra
extends to a finitely additive probability on all subsets. -/
theorem claim_11_4_finitely_additive_extension [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] :
    ∃ μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ ∀ A, MeasurableSet A → μ A = P.real A := by
  classical
  obtain ⟨g, hg1, hg2⟩ := riesz_extension (nonnegCone S) (integralFunctional P)
    (fun _ hf => integral_nonneg fun s => hf s) (by
      rintro ⟨f, C, hC⟩
      refine ⟨⟨⟨fun _ => C, |C|, fun _ => le_rfl⟩, measurable_const⟩, fun s => ?_⟩
      have := (abs_le.1 (hC s)).1
      change 0 ≤ C + f s
      linarith)
  have hmeas : ∀ A, MeasurableSet A → g (indicatorFn A) = P.real A := by
    intro A hA
    have hm : indicatorFn A ∈ boundedMeasurable S :=
      Measurable.ite hA measurable_const measurable_const
    have h1 := hg1 ⟨indicatorFn A, hm⟩
    refine h1.trans ?_
    change ∫ s, (if s ∈ A then (1 : ℝ) else 0) ∂P = P.real A
    have h2 : (fun s => if s ∈ A then (1 : ℝ) else 0) = A.indicator 1 := by
      funext s
      simp [Set.indicator]
    rw [h2, integral_indicator_one hA]
  refine ⟨fun A => g (indicatorFn A), ⟨fun A _ => hg2 _ fun s => ?_, fun A _ B _ hd => ?_, ?_⟩,
    hmeas⟩
  · change (0 : ℝ) ≤ if s ∈ A then 1 else 0
    split_ifs <;> norm_num
  · have : indicatorFn (A ∪ B) = indicatorFn A + indicatorFn B := by
      apply Subtype.ext
      funext s
      change (indicatorFn (A ∪ B)).1 s = (indicatorFn A).1 s + (indicatorFn B).1 s
      simp only [indicatorFn, Set.mem_union]
      have hn : ¬ (s ∈ A ∧ s ∈ B) := fun h => Set.disjoint_left.1 hd h.1 h.2
      by_cases h1 : s ∈ A <;> by_cases h2 : s ∈ B
      · exact (hn ⟨h1, h2⟩).elim
      all_goals simp [h1, h2]
    rw [this, map_add]
  · rw [hmeas _ MeasurableSet.univ]
    simp

/-! ### Lebesgue measure on the unit interval -/

/-- The unit interval has finite partitions into Borel sets of arbitrarily small length. -/
theorem lebesgue_smallPartitions :
    HasSmallPartitions {A : Set I | MeasurableSet A} (volume : Measure I).real := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let q : I → ℕ := fun x => ⌊(x : ℝ) * (n + 1)⌋₊
  have hq : Measurable q := Measurable.nat_floor (measurable_subtype_coe.mul_const _)
  refine ⟨n + 2, fun i => q ⁻¹' {i.val}, fun i => hq (measurableSet_singleton _), ⟨?_, ?_⟩, ?_⟩
  · exact fun i j hij => Set.disjoint_left.2 fun x hx hy => hij (Fin.ext (hx.symm.trans hy))
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⟨q x, ?_⟩, rfl⟩
    have h1 : q x ≤ n + 1 := Nat.floor_le_of_le (by
      push_cast
      nlinarith [x.2.2])
    omega
  · intro i
    refine lt_of_le_of_lt ?_ hn
    have hsub : (Subtype.val '' (q ⁻¹' {i.val}) : Set ℝ) ⊆
        Set.Ico ((i.val : ℝ) / (n + 1)) ((i.val : ℝ) / (n + 1) + 1 / (n + 1)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : ⌊(x : ℝ) * (n + 1)⌋₊ = i.val := hx
      have h1 := Nat.floor_le (mul_nonneg x.2.1 hn1.le)
      have h2 := Nat.lt_floor_add_one ((x : ℝ) * (n + 1))
      rw [hx'] at h1 h2
      refine ⟨(div_le_iff₀ hn1).2 h1, ?_⟩
      rw [← add_div]
      exact (lt_div_iff₀ hn1).2 h2
    unfold Measure.real
    rw [unitInterval.volume_apply]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans ?_)
    rw [Real.volume_Ico]
    simp

/-- Lebesgue measure on the unit interval is non-atomic in all three senses of Gilboa, p. 154. -/
theorem claim_11_4_lebesgue_nonAtomic :
    IsNonAtomic {A : Set I | MeasurableSet A} (volume : Measure I).real :=
  (nonAtomic_iff_smallPartitions (isFiniteProb_measure _) isSigmaAlgebra_measurable).2
    lebesgue_smallPartitions

/-- An extension that agrees with a probability measure on the σ-algebra also agrees with it on the
completed σ-algebra. -/
theorem extension_nullMeasurable [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ) (he : ∀ A, MeasurableSet A → μ A = P.real A)
    {A : Set S} (hA : NullMeasurableSet A P) : μ A = P.real A := by
  obtain ⟨B, hBA, hB, hBe⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨C, hAC, hC, hCe⟩ := hA.exists_measurable_superset_ae_eq
  have h1 := hμ.mono isSetAlgebra_univ (Set.mem_univ B) (Set.mem_univ A) hBA
  have h2 := hμ.mono isSetAlgebra_univ (Set.mem_univ A) (Set.mem_univ C) hAC
  rw [he B hB, measureReal_congr hBe] at h1
  rw [he C hC, measureReal_congr hCe] at h2
  exact le_antisymm h2 h1

/-- **Lebesgue measure on all subsets** (Gilboa, p. 152): there is a finitely additive probability
on all subsets of `[0, 1]` that coincides with Lebesgue measure on the Lebesgue measurable subsets.
Every such probability is non-atomic in the sense of the book, so it satisfies the requirements of
Savage's theorem. -/
theorem claim_11_4_lebesgue_extension :
    (∃ μ : Set I → ℝ, IsFiniteProb Set.univ μ ∧
      ∀ A, NullMeasurableSet A volume → μ A = (volume : Measure I).real A) ∧
      ∀ μ : Set I → ℝ, IsFiniteProb Set.univ μ →
        (∀ A, NullMeasurableSet A volume → μ A = (volume : Measure I).real A) →
          IsNonAtomic Set.univ μ := by
  obtain ⟨ν, hν, hνe⟩ := claim_11_4_finitely_additive_extension (volume : Measure I)
  refine ⟨⟨ν, hν, fun A hA => extension_nullMeasurable hν hνe hA⟩, fun μ hμ he => ?_⟩
  rw [nonAtomic_iff_smallPartitions hμ isSigmaAlgebra_univ]
  intro ε hε
  obtain ⟨n, P, hP, hpart, hlt⟩ := lebesgue_smallPartitions ε hε
  refine ⟨n, P, fun _ => Set.mem_univ _, hpart, fun i => ?_⟩
  rw [he _ (MeasurableSet.nullMeasurableSet (hP i))]
  exact hlt i

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The integral for a finitely additive probability

Gilboa, Section 11.4.1, p. 152: the integral of a bounded function with respect to a finitely
additive probability on all subsets is defined much like the usual one and keeps many of its
properties, but Fubini's theorem fails.

* `simpleInt μ g` is the sum `∑ y * μ (g = y)` for functions with finitely many values, and
  `faIntegral μ f` is the supremum of these sums over the functions with finitely many values below
  `f`.
* For bounded functions the integral is monotone, additive and homogeneous, constants and indicators
  have the expected integrals, and uniformly close functions have close integrals.
* `claim_11_4_integral_agrees`: it is the usual integral of a bounded measurable function if `μ`
  extends a probability measure.
* `claim_11_4_fubini_fails`: for the density of sets of natural numbers and the function that is `1`
  for `m ≤ n` and `0` otherwise, the two iterated integrals are `1` and `0`.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology

variable {S : Type*} {μ : Set S → ℝ}

/-! ### Functions with finitely many values -/

/-- The integral of a function with finitely many values. -/
noncomputable def simpleInt (μ : Set S → ℝ) (g : S → ℝ) : ℝ := ∑ᶠ y, y * μ (g ⁻¹' {y})

/-- Change of variables: the integral of `k ∘ φ` is a sum over the values of `φ`. -/
theorem simpleInt_comp (h : IsFiniteProb Set.univ μ) {T : Type*} (φ : S → T) (k : T → ℝ)
    (F : Finset T) (hF : ∀ s, φ s ∈ F) :
    simpleInt μ (fun s => k (φ s)) = ∑ t ∈ F, k t * μ (φ ⁻¹' {t}) := by
  classical
  have h0 : μ ∅ = 0 := h.empty isSetAlgebra_univ
  unfold simpleInt
  rw [finsum_eq_sum_of_support_subset (s := F.image k)]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := F.image k)
      fun t ht => Finset.mem_image_of_mem k ht]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 := h.biUnion isSetAlgebra_univ (F.filter fun t => k t = y) (fun t => φ ⁻¹' {t})
      (fun _ _ => Set.mem_univ _) fun i _ j _ hij =>
        Set.disjoint_left.2 fun s hs ht => hij (hs.symm.trans ht)
    have h2 : (⋃ t ∈ F.filter fun t => k t = y, φ ⁻¹' {t}) = (fun s => k (φ s)) ⁻¹' {y} := by
      ext s
      simp only [Finset.mem_filter, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun ⟨t, ht, hs⟩ => hs ▸ ht.2, fun hs => ⟨φ s, ⟨hF s, hs⟩, rfl⟩⟩
    rw [h2] at h1
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
  · intro y hy
    by_contra hn
    refine hy ?_
    have : (fun s => k (φ s)) ⁻¹' {y} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun s hs => hn ?_
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨φ s, hF s, hs⟩)
    simp only [this, h0, mul_zero]

theorem simpleInt_const (h : IsFiniteProb Set.univ μ) (c : ℝ) : simpleInt μ (fun _ => c) = c := by
  have h1 := simpleInt_comp h (fun _ : S => ()) (fun _ => c) {()} (by simp)
  have h2 : (fun _ : S => ()) ⁻¹' {()} = Set.univ := by
    ext
    simp
  rw [h1, Finset.sum_singleton, h2, h.univ_eq, mul_one]

theorem simpleInt_add (h : IsFiniteProb Set.univ μ) {g k : S → ℝ} (hg : (Set.range g).Finite)
    (hk : (Set.range k).Finite) :
    simpleInt μ (fun s => g s + k s) = simpleInt μ g + simpleInt μ k := by
  have hF : ∀ s, (g s, k s) ∈ hg.toFinset ×ˢ hk.toFinset := fun s => by simp
  have h1 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.1 + p.2) _ hF
  have h2 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.1) _ hF
  have h3 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.2) _ hF
  change simpleInt μ g = _ at h2
  change simpleInt μ k = _ at h3
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem simpleInt_mono (h : IsFiniteProb Set.univ μ) {g k : S → ℝ} (hg : (Set.range g).Finite)
    (hk : (Set.range k).Finite) (hle : ∀ s, g s ≤ k s) : simpleInt μ g ≤ simpleInt μ k := by
  have hF : ∀ s, (g s, k s) ∈ hg.toFinset ×ˢ hk.toFinset := fun s => by simp
  have h2 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.1) _ hF
  have h3 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.2) _ hF
  change simpleInt μ g = _ at h2
  change simpleInt μ k = _ at h3
  rw [h2, h3]
  refine Finset.sum_le_sum fun p _ => ?_
  rcases Set.eq_empty_or_nonempty ((fun s => (g s, k s)) ⁻¹' {p}) with he | ⟨s, hs⟩
  · rw [he, h.empty isSetAlgebra_univ, mul_zero, mul_zero]
  · have hs' : (g s, k s) = p := hs
    rw [← hs']
    exact mul_le_mul_of_nonneg_right (hle s) (h.nonneg _ (Set.mem_univ _))

theorem simpleInt_mul (h : IsFiniteProb Set.univ μ) {g : S → ℝ} (hg : (Set.range g).Finite)
    (c : ℝ) : simpleInt μ (fun s => c * g s) = c * simpleInt μ g := by
  have hF : ∀ s, g s ∈ hg.toFinset := fun s => by simp
  have h1 := simpleInt_comp h g (fun y => c * y) _ hF
  have h2 := simpleInt_comp h g (fun y => y) _ hF
  change simpleInt μ g = _ at h2
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-! ### Bounded functions -/

/-- `f` is bounded. -/
def IsBoundedFn (f : S → ℝ) : Prop := ∃ C : ℝ, ∀ s, |f s| ≤ C

/-- **The integral with respect to a finitely additive probability** (Gilboa, p. 152): the supremum
of the integrals of the functions with finitely many values below `f`. -/
noncomputable def faIntegral (μ : Set S → ℝ) (f : S → ℝ) : ℝ :=
  sSup {x | ∃ g : S → ℝ, (Set.range g).Finite ∧ (∀ s, g s ≤ f s) ∧ simpleInt μ g = x}

theorem IsBoundedFn.of_finite {g : S → ℝ} (hg : (Set.range g).Finite) : IsBoundedFn g := by
  obtain ⟨C, hC⟩ := (hg.image abs).bddAbove
  exact ⟨C, fun s => hC ⟨g s, ⟨s, rfl⟩, rfl⟩⟩

theorem IsBoundedFn.add {f k : S → ℝ} (hf : IsBoundedFn f) (hk : IsBoundedFn k) :
    IsBoundedFn fun s => f s + k s := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hk
  exact ⟨C + D, fun s => (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩

theorem IsBoundedFn.mul {f : S → ℝ} (hf : IsBoundedFn f) (c : ℝ) :
    IsBoundedFn fun s => c * f s := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨|c| * C, fun s => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg c)⟩

theorem range_add_finite {g k : S → ℝ} (hg : (Set.range g).Finite) (hk : (Set.range k).Finite) :
    (Set.range fun s => g s + k s).Finite :=
  ((hg.prod hk).image fun p => p.1 + p.2).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨(g s, k s), ⟨⟨s, rfl⟩, ⟨s, rfl⟩⟩, rfl⟩)

theorem range_mul_finite {g : S → ℝ} (hg : (Set.range g).Finite) (c : ℝ) :
    (Set.range fun s => c * g s).Finite :=
  (hg.image fun y => c * y).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨g s, ⟨s, rfl⟩, rfl⟩)

theorem range_const_finite (c : ℝ) : (Set.range fun _ : S => c).Finite :=
  (Set.finite_singleton c).subset (by
    rintro _ ⟨_, rfl⟩
    rfl)

/-- The integral lies between the integrals of functions with finitely many values below and
above. -/
theorem faIntegral_between (h : IsFiniteProb Set.univ μ) {f g k : S → ℝ}
    (hg : (Set.range g).Finite) (hk : (Set.range k).Finite) (hgf : ∀ s, g s ≤ f s)
    (hfk : ∀ s, f s ≤ k s) : simpleInt μ g ≤ faIntegral μ f ∧ faIntegral μ f ≤ simpleInt μ k := by
  have hb : ∀ x ∈ {x | ∃ g : S → ℝ, (Set.range g).Finite ∧ (∀ s, g s ≤ f s) ∧
      simpleInt μ g = x}, x ≤ simpleInt μ k := by
    rintro _ ⟨g', hg', hle, rfl⟩
    exact simpleInt_mono h hg' hk fun s => (hle s).trans (hfk s)
  exact ⟨le_csSup ⟨_, hb⟩ ⟨g, hg, hgf, rfl⟩, csSup_le ⟨_, g, hg, hgf, rfl⟩ hb⟩

/-- For functions with finitely many values the two definitions agree. -/
theorem faIntegral_eq_simpleInt (h : IsFiniteProb Set.univ μ) {g : S → ℝ}
    (hg : (Set.range g).Finite) : faIntegral μ g = simpleInt μ g :=
  have := faIntegral_between h hg hg (fun _ => le_rfl) fun _ => le_rfl
  le_antisymm this.2 this.1

/-- The staircase function `⌊(n + 1) f⌋ / (n + 1)`. -/
noncomputable def staircase (n : ℕ) (f : S → ℝ) (s : S) : ℝ := ⌊f s * (n + 1)⌋ / (n + 1)

theorem staircase_le (n : ℕ) (f : S → ℝ) (s : S) : staircase n f s ≤ f s :=
  (div_le_iff₀ (by positivity)).2 (Int.floor_le _)

theorem le_staircase (n : ℕ) (f : S → ℝ) (s : S) : f s ≤ staircase n f s + 1 / (n + 1) := by
  unfold staircase
  rw [← add_div, le_div_iff₀ (by positivity)]
  exact (Int.lt_floor_add_one _).le

theorem staircase_finite (n : ℕ) {f : S → ℝ} (hf : IsBoundedFn f) :
    (Set.range (staircase n f)).Finite := by
  obtain ⟨C, hC⟩ := hf
  refine ((Set.finite_Icc ⌊-C * (n + 1)⌋ ⌊C * (n + 1)⌋).image
    fun z : ℤ => (z : ℝ) / (n + 1)).subset ?_
  rintro _ ⟨s, rfl⟩
  have h1 := abs_le.1 (hC s)
  have h2 : (0 : ℝ) ≤ n + 1 := by positivity
  exact ⟨_, ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_right h1.1 h2),
    Int.floor_le_floor (mul_le_mul_of_nonneg_right h1.2 h2)⟩, rfl⟩

/-- The integral is approximated by the integrals of the staircase functions. -/
theorem faIntegral_staircase (h : IsFiniteProb Set.univ μ) {f : S → ℝ} (hf : IsBoundedFn f)
    (n : ℕ) : simpleInt μ (staircase n f) ≤ faIntegral μ f ∧
      faIntegral μ f ≤ simpleInt μ (staircase n f) + 1 / (n + 1) := by
  have h1 := staircase_finite n hf
  have h2 := range_const_finite (S := S) (1 / ((n : ℝ) + 1))
  have h3 := faIntegral_between h h1 (range_add_finite h1 h2) (staircase_le n f)
    (le_staircase n f)
  rwa [simpleInt_add h h1 h2, simpleInt_const h] at h3

/-- A real number that is within a constant times `1 / (n + 1)` of another for all `n` equals it. -/
theorem eq_of_forall_abs_le {a b C : ℝ} (h : ∀ n : ℕ, |a - b| ≤ C * (1 / ((n : ℝ) + 1))) :
    a = b := by
  have h1 : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at h1
  linarith [abs_nonpos_iff.1 (ge_of_tendsto' h1 h)]

/-- **Monotonicity.** -/
theorem faIntegral_mono (h : IsFiniteProb Set.univ μ) {f k : S → ℝ} (hf : IsBoundedFn f)
    (hk : IsBoundedFn k) (hle : ∀ s, f s ≤ k s) : faIntegral μ f ≤ faIntegral μ k := by
  obtain ⟨C, hC⟩ := hk
  refine csSup_le ⟨_, staircase 0 f, staircase_finite 0 hf, staircase_le 0 f, rfl⟩ ?_
  rintro _ ⟨g, hg, hgf, rfl⟩
  exact (faIntegral_between h hg (range_const_finite C) (fun s => (hgf s).trans (hle s))
    fun s => (abs_le.1 (hC s)).2).1

/-- **Constants.** -/
theorem faIntegral_const (h : IsFiniteProb Set.univ μ) (c : ℝ) : faIntegral μ (fun _ => c) = c := by
  rw [faIntegral_eq_simpleInt h (range_const_finite c), simpleInt_const h]

/-- **Additivity.** -/
theorem faIntegral_add (h : IsFiniteProb Set.univ μ) {f k : S → ℝ} (hf : IsBoundedFn f)
    (hk : IsBoundedFn k) :
    faIntegral μ (fun s => f s + k s) = faIntegral μ f + faIntegral μ k := by
  refine eq_of_forall_abs_le (C := 2) fun n => ?_
  have h1 := faIntegral_staircase h hf n
  have h2 := faIntegral_staircase h hk n
  have f1 := staircase_finite n hf
  have f2 := staircase_finite n hk
  have f3 := range_const_finite (S := S) (2 * (1 / ((n : ℝ) + 1)))
  have h3 := faIntegral_between h (f := fun s => f s + k s) (range_add_finite f1 f2)
    (range_add_finite (range_add_finite f1 f2) f3)
    (fun s => add_le_add (staircase_le n f s) (staircase_le n k s))
    (fun s => by linarith [le_staircase n f s, le_staircase n k s])
  rw [simpleInt_add h (range_add_finite f1 f2) f3, simpleInt_add h f1 f2, simpleInt_const h] at h3
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Homogeneity.** -/
theorem faIntegral_mul (h : IsFiniteProb Set.univ μ) {f : S → ℝ} (hf : IsBoundedFn f) (c : ℝ) :
    faIntegral μ (fun s => c * f s) = c * faIntegral μ f := by
  have key : ∀ c : ℝ, 0 ≤ c → faIntegral μ (fun s => c * f s) = c * faIntegral μ f := by
    intro c hc
    refine eq_of_forall_abs_le (C := c) fun n => ?_
    have h1 := faIntegral_staircase h hf n
    have f1 := range_mul_finite (staircase_finite n hf) c
    have f3 := range_const_finite (S := S) (c * (1 / ((n : ℝ) + 1)))
    have h3 := faIntegral_between h (f := fun s => c * f s) f1 (range_add_finite f1 f3)
      (fun s => mul_le_mul_of_nonneg_left (staircase_le n f s) hc)
      (fun s => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (le_staircase n f s) hc)
    rw [simpleInt_add h f1 f3, simpleInt_const h, simpleInt_mul h (staircase_finite n hf)] at h3
    have h4 := mul_le_mul_of_nonneg_left h1.1 hc
    have h5 := mul_le_mul_of_nonneg_left h1.2 hc
    rw [mul_add] at h5
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  rcases le_total 0 c with hc | hc
  · exact key c hc
  · have h1 := faIntegral_add h (hf.mul c) (hf.mul (-c))
    have h2 : (fun s => c * f s + -c * f s) = fun _ => 0 := by
      funext s
      ring
    rw [h2, faIntegral_const h, key (-c) (by linarith)] at h1
    linarith

/-- **Indicators**: the integral of the indicator of an event is its probability. -/
theorem faIntegral_indicator (h : IsFiniteProb Set.univ μ) (A : Set S)
    [DecidablePred fun s => s ∈ A] :
    faIntegral μ (fun s => if s ∈ A then 1 else 0) = μ A := by
  have hfin : (Set.range fun s => if s ∈ A then (1 : ℝ) else 0).Finite :=
    (Set.toFinite {0, 1}).subset (by
      rintro _ ⟨s, rfl⟩
      by_cases hs : s ∈ A <;> simp [hs])
  rw [faIntegral_eq_simpleInt h hfin]
  have h1 := simpleInt_comp h (fun s => decide (s ∈ A)) (fun b => if b then (1 : ℝ) else 0)
    Finset.univ (fun _ => Finset.mem_univ _)
  have h2 : (fun s => decide (s ∈ A)) ⁻¹' {true} = A := by
    ext s
    simp
  simp only [decide_eq_true_eq] at h1
  rw [h1, Fintype.sum_bool, h2]
  simp

/-- **Continuity**: functions that differ by at most `ε` have integrals that differ by at most
`ε`. -/
theorem faIntegral_sub_le (h : IsFiniteProb Set.univ μ) {f k : S → ℝ} (hf : IsBoundedFn f)
    (hk : IsBoundedFn k) {ε : ℝ} (hε : ∀ s, |f s - k s| ≤ ε) :
    |faIntegral μ f - faIntegral μ k| ≤ ε := by
  have hc : IsBoundedFn fun _ : S => ε := IsBoundedFn.of_finite (range_const_finite ε)
  have h1 := faIntegral_mono h hf (hk.add hc) fun s => by linarith [(abs_le.1 (hε s)).2]
  have h2 := faIntegral_mono h hk (hf.add hc) fun s => by linarith [(abs_le.1 (hε s)).1]
  rw [faIntegral_add h hk hc, faIntegral_const h] at h1
  rw [faIntegral_add h hf hc, faIntegral_const h] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **The usual integral is a special case** (Gilboa, p. 152): if `μ` extends a probability measure
`P` to all subsets, then the two integrals of a bounded measurable function are equal. -/
theorem claim_11_4_integral_agrees [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    (h : IsFiniteProb Set.univ μ) (he : ∀ A, MeasurableSet A → μ A = P.real A) {f : S → ℝ}
    (hf : IsBoundedFn f) (hm : Measurable f) : faIntegral μ f = ∫ s, f s ∂P := by
  refine eq_of_forall_abs_le (C := 1) fun n => ?_
  have h1 := faIntegral_staircase h hf n
  have hsm : Measurable (staircase n f) :=
    (measurable_from_top.comp (Int.measurable_floor.comp (hm.mul_const _))).div_const _
  let φ : SimpleFunc S ℝ :=
    ⟨staircase n f, fun y => hsm (measurableSet_singleton y), staircase_finite n hf⟩
  have hint : Integrable f P := by
    obtain ⟨C, hC⟩ := hf
    exact Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hφ : Integrable (staircase n f) P := φ.integrable_of_isFiniteMeasure
  have h2 : simpleInt μ (staircase n f) = ∫ s, staircase n f s ∂P := by
    have h3 := φ.integral_eq_integral hφ
    change _ = ∫ s, staircase n f s ∂P at h3
    rw [← h3, SimpleFunc.integral_eq]
    have h4 := simpleInt_comp h (staircase n f) (fun y => y) φ.range
      fun s => SimpleFunc.mem_range_self φ s
    change simpleInt μ (staircase n f) = _ at h4
    rw [h4]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [he _ (hsm (measurableSet_singleton y)), smul_eq_mul, mul_comm]
    rfl
  have h3 : ∫ s, staircase n f s ∂P ≤ ∫ s, f s ∂P :=
    integral_mono hφ hint (staircase_le n f)
  have h4 : ∫ s, f s ∂P ≤ ∫ s, staircase n f s ∂P + 1 / (n + 1) := by
    have h5 := integral_mono hint (hφ.add (integrable_const (1 / ((n : ℝ) + 1)))) (le_staircase n f)
    have h6 := integral_add hφ (integrable_const (μ := P) (1 / ((n : ℝ) + 1)))
    rw [integral_const, probReal_univ, one_smul] at h6
    exact h5.trans h6.le
  rw [h2] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-! ### Fubini's theorem fails -/

/-- Finite sets of natural numbers have density zero. -/
theorem density_finite {A : Set ℕ} (hA : A.Finite) : density A = 0 := by
  have h1 := density_isFiniteProb.biUnion isSetAlgebra_univ hA.toFinset (fun n => {n})
    (fun _ _ => Set.mem_univ _) fun i _ j _ hij => Set.disjoint_singleton.2 hij
  have h2 : (⋃ n ∈ hA.toFinset, ({n} : Set ℕ)) = A := by
    ext n
    simp
  rw [h2] at h1
  rw [h1]
  exact Finset.sum_eq_zero fun n _ => density_isNonAtomic.singleton density_isFiniteProb n

/-- **Fubini's theorem fails for finitely additive probabilities** (Gilboa, p. 152): for the density
of sets of natural numbers and the bounded function `1` if `m ≤ n`, `0` if `n < m`, integrating
first over `n` gives `1` and integrating first over `m` gives `0`. -/
theorem claim_11_4_fubini_fails :
    faIntegral density (fun m => faIntegral density fun n => if m ≤ n then 1 else 0) = 1 ∧
      faIntegral density (fun n => faIntegral density fun m => if m ≤ n then 1 else 0) = 0 := by
  have h := density_isFiniteProb
  constructor
  · have h1 : ∀ m : ℕ, faIntegral density (fun n => if m ≤ n then (1 : ℝ) else 0) = 1 := by
      intro m
      refine (faIntegral_indicator h {n | m ≤ n}).trans ?_
      have h3 : {n | m ≤ n} = {n | n < m}ᶜ := by
        ext n
        simp
      rw [h3, h.compl isSetAlgebra_univ (Set.mem_univ _), density_finite (Set.finite_lt_nat m),
        sub_zero]
    simp only [h1]
    exact faIntegral_const h 1
  · have h1 : ∀ n : ℕ, faIntegral density (fun m => if m ≤ n then (1 : ℝ) else 0) = 0 := by
      intro n
      exact (faIntegral_indicator h {m | m ≤ n}).trans (density_finite (Set.finite_le_nat n))
    simp only [h1]
    exact faIntegral_const h 0

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Events that propositions can describe

Gilboa, Section 11.4.1, p. 153. Start with countably many atomic propositions and let a state be a
truth assignment to all of them. A proposition is mapped to the event that it is true. The events
described by countable conjunctions, disjunctions and negations form the σ-algebra generated by
these events, and the ones described by finite combinations form the algebra generated by them.

* Not every subset of the state space is described by a countable combination
  (`claim_11_4_countable_combinations`).
* Finite combinations describe fewer events still: the event that all propositions are true needs an
  infinite conjunction (`claim_11_4_finite_combinations`).

The book speaks of consistent truth assignments. Here the propositions are logically independent, so
all assignments are consistent.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Cardinal

/-- A state: a truth assignment to the propositions `0, 1, 2, ...`. -/
abbrev TruthAssignment := ℕ → Bool

/-- The event that proposition `n` is true. -/
def propositionEvent (n : ℕ) : Set TruthAssignment := {s | s n = true}

/-- The events described by countable combinations of propositions: the generated σ-algebra. -/
def describableEvents : Set (Set TruthAssignment) :=
  {A | MeasurableSet[MeasurableSpace.generateFrom (Set.range propositionEvent)] A}

/-- The events described by finite combinations of propositions: the generated algebra. -/
def finitelyDescribableEvents : Set (Set TruthAssignment) :=
  generateSetAlgebra (Set.range propositionEvent)

/-- **Not every subset of the state space is an event one can describe** (Gilboa, p. 153): the
σ-algebra generated by countably many propositions is not the family of all sets of truth
assignments. -/
theorem claim_11_4_countable_combinations :
    IsSigmaAlgebra describableEvents ∧ describableEvents ≠ Set.univ := by
  refine ⟨@isSigmaAlgebra_measurable _ (MeasurableSpace.generateFrom _), fun h => ?_⟩
  have h1 : #(describableEvents) ≤ 𝔠 :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      ((Cardinal.mk_range_le.trans mk_le_aleph0).trans aleph0_le_continuum)
  rw [h, mk_univ, mk_set] at h1
  have h2 : #TruthAssignment = 𝔠 := by simp [TruthAssignment]
  rw [h2] at h1
  exact absurd h1 (not_le.2 (cantor 𝔠))

/-- An event described by a finite combination depends on finitely many propositions. -/
theorem finitelyDescribable_finite {A : Set TruthAssignment} (hA : A ∈ finitelyDescribableEvents) :
    ∃ n, ∀ s t : TruthAssignment, (∀ i < n, s i = t i) → (s ∈ A ↔ t ∈ A) := by
  induction hA using generateSetAlgebra_induction with
  | base A hA =>
    obtain ⟨k, rfl⟩ := hA
    refine ⟨k + 1, fun s t h => ?_⟩
    simp only [propositionEvent, Set.mem_ofPred_eq, h k k.lt_succ_self]
  | empty => exact ⟨0, fun _ _ _ => Iff.rfl⟩
  | compl A _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun s t h => not_congr (hn s t h)⟩
  | union A B _ _ hA hB =>
    obtain ⟨m, hm⟩ := hA
    obtain ⟨n, hn⟩ := hB
    exact ⟨max m n, fun s t h => or_congr (hm s t fun i hi => h i (lt_max_of_lt_left hi))
      (hn s t fun i hi => h i (lt_max_of_lt_right hi))⟩

/-- **Finite combinations describe fewer events than countable ones** (Gilboa, p. 153): the event
that all propositions are true is described by a countable conjunction but by no finite
combination. -/
theorem claim_11_4_finite_combinations :
    IsSetAlgebra finitelyDescribableEvents ∧ finitelyDescribableEvents ⊆ describableEvents ∧
      (⋂ n, propositionEvent n) ∈ describableEvents ∧
        (⋂ n, propositionEvent n) ∉ finitelyDescribableEvents := by
  have hgen : ∀ n, propositionEvent n ∈ describableEvents := fun n =>
    MeasurableSpace.measurableSet_generateFrom ⟨n, rfl⟩
  refine ⟨isSetAlgebra_generateSetAlgebra, ?_, ?_, fun h => ?_⟩
  · refine IsSetAlgebra.generateSetAlgebra_subset ?_ claim_11_4_countable_combinations.1.alg
    rintro _ ⟨n, rfl⟩
    exact hgen n
  · exact @MeasurableSet.iInter _ _ (MeasurableSpace.generateFrom _) _ _ hgen
  · obtain ⟨n, hn⟩ := finitelyDescribable_finite h
    have h1 : (fun _ => true : TruthAssignment) ∈ ⋂ n, propositionEvent n :=
      Set.mem_iInter.2 fun _ => rfl
    have h2 := (hn (fun _ => true) (fun i => decide (i < n)) fun i hi => by simp [hi]).1 h1
    have h3 := Set.mem_iInter.1 h2 n
    simp [propositionEvent] at h3

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Qualitative probabilities

Gilboa, Section 11.7, pp. 158-160. A qualitative probability (de Finetti) is a relation "at least as
likely as" on an algebra of events that is a weak order, satisfies Cancellation, puts every event
weakly above the empty event, and puts `S` strictly above it.

The module has the definitions, the comparison of events by a finitely additive probability (which
is always a qualitative probability), and the calculus of qualitative probabilities on all subsets
of `S`: monotonicity, adding comparisons, complements, null events. It then treats the conditions
that Savage's axiom P6 imposes on events:

* `SmallAdditions`: if `B ≻ C` then `S` has a finite partition such that adding any one of its cells
  to `C` keeps `B` strictly more likely (Savage's P6');
* `SmallChanges`: the same, and also removing any one cell from `B` (this is P6 for two outcomes);
* `IsFine` and `IsTight`, Savage's two conditions, which the draft names without defining. The
  definitions are those of Savage, *The Foundations of Statistics*, Section 3.3.

`claim_11_7_fine_and_tight`: `SmallAdditions` holds iff the relation is fine and tight.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S : Type*} {𝒜 : Set (Set S)} {μ : Set S → ℝ} {r : Set S → Set S → Prop}

/-! ### Definitions -/

/-- **Qualitative probability** (de Finetti; Gilboa, p. 158, (i)-(iv)): a weak order on the events
that satisfies Cancellation, with `A ≿ ∅` for every event and `S ≻ ∅`. -/
structure IsQualitativeProb (𝒜 : Set (Set S)) (r : Set S → Set S → Prop) : Prop where
  complete : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B ∨ r B A
  trans : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ C ∈ 𝒜, r A B → r B C → r A C
  cancel : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ C ∈ 𝒜, (A ∪ B) ∩ C = ∅ → (r A B ↔ r (A ∪ C) (B ∪ C))
  nonneg : ∀ A ∈ 𝒜, r A ∅
  nontrivial : StrictPart r Set.univ ∅

/-- The probability `μ` represents the relation, condition (20) (Gilboa, p. 158). -/
def RepresentsEvents (𝒜 : Set (Set S)) (r : Set S → Set S → Prop) (μ : Set S → ℝ) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B ↔ μ B ≤ μ A

/-- The probability `μ` almost agrees with the relation, condition (21) (Gilboa, p. 160). -/
def AlmostAgrees (𝒜 : Set (Set S)) (r : Set S → Set S → Prop) (μ : Set S → ℝ) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B → μ B ≤ μ A

/-- The comparison of events by a set function. -/
def rankBy (μ : Set S → ℝ) (A B : Set S) : Prop := μ B ≤ μ A

/-- Savage's P6': if `B ≻ C`, then `S` has a finite partition such that `B ≻ C ∪ P i` for every
cell `P i`. -/
def SmallAdditions (r : Set S → Set S → Prop) : Prop :=
  ∀ B C, StrictPart r B C → ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, StrictPart r B (C ∪ P i)

/-- Axiom P6 for events: if `B ≻ C`, then `S` has a finite partition such that, for every cell
`P i`, both `B ≻ C ∪ P i` and `B \ P i ≻ C`. -/
def SmallChanges (r : Set S → Set S → Prop) : Prop :=
  ∀ B C, StrictPart r B C → ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, StrictPart r B (C ∪ P i) ∧ StrictPart r (B \ P i) C

/-- Savage's fineness (named in Gilboa, p. 160): for every event `B ≻ ∅` there is a finite partition
of `S` into events less likely than `B`. -/
def IsFine (r : Set S → Set S → Prop) : Prop :=
  ∀ B, StrictPart r B ∅ → ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, StrictPart r B (P i)

/-- Savage's almost equivalence: each of the two events, enlarged by any disjoint event that is
not null, is at least as likely as the other. -/
def AlmostEquivalent (r : Set S → Set S → Prop) (B C : Set S) : Prop :=
  (∀ G, StrictPart r G ∅ → Disjoint B G → r (B ∪ G) C) ∧
    ∀ G, StrictPart r G ∅ → Disjoint C G → r (C ∪ G) B

/-- Savage's tightness (named in Gilboa, p. 160): almost equivalent events are equivalent. -/
def IsTight (r : Set S → Set S → Prop) : Prop :=
  ∀ B C, AlmostEquivalent r B C → IndiffPart r B C

/-! ### Comparison by a probability -/

/-- **Every finitely additive probability gives a qualitative probability**, on every algebra of
events (Gilboa, p. 158). -/
theorem claim_11_7_probability_gives_qualitative (ha : IsSetAlgebra 𝒜) (h : IsFiniteProb 𝒜 μ) :
    IsQualitativeProb 𝒜 (rankBy μ) := by
  refine ⟨fun A _ B _ => le_total _ _, fun A _ B _ C _ h1 h2 => le_trans h2 h1,
    fun A hA B hB C hC hd => ?_, fun A hA => ?_, ?_, ?_⟩
  · have h1 : Disjoint A C := Set.disjoint_left.2 fun x hx hy =>
      Set.eq_empty_iff_forall_notMem.1 hd x ⟨Or.inl hx, hy⟩
    have h2 : Disjoint B C := Set.disjoint_left.2 fun x hx hy =>
      Set.eq_empty_iff_forall_notMem.1 hd x ⟨Or.inr hx, hy⟩
    unfold rankBy
    rw [h.add A hA C hC h1, h.add B hB C hC h2, add_le_add_iff_right]
  · unfold rankBy
    rw [h.empty ha]
    exact h.nonneg A hA
  · unfold rankBy
    rw [h.empty ha, h.univ_eq]
    exact zero_le_one
  · unfold rankBy
    rw [h.empty ha, h.univ_eq]
    exact not_le.2 zero_lt_one

/-- A relation represented by a finitely additive probability is a qualitative probability: the four
conditions are necessary. -/
theorem claim_11_7_conditions_necessary (ha : IsSetAlgebra 𝒜) (h : IsFiniteProb 𝒜 μ)
    (hr : RepresentsEvents 𝒜 r μ) : IsQualitativeProb 𝒜 r := by
  have q := claim_11_7_probability_gives_qualitative ha h
  have e : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B ↔ rankBy μ A B := hr
  refine ⟨fun A hA B hB => ?_, fun A hA B hB C hC => ?_, fun A hA B hB C hC hd => ?_,
    fun A hA => ?_, ?_⟩
  · rw [e A hA B hB, e B hB A hA]
    exact q.complete A hA B hB
  · rw [e A hA B hB, e B hB C hC, e A hA C hC]
    exact q.trans A hA B hB C hC
  · rw [e A hA B hB, e _ (ha.union_mem hA hC) _ (ha.union_mem hB hC)]
    exact q.cancel A hA B hB C hC hd
  · rw [e A hA _ ha.empty_mem]
    exact q.nonneg A hA
  · unfold StrictPart
    rw [e _ ha.univ_mem _ ha.empty_mem, e _ ha.empty_mem _ ha.univ_mem]
    exact q.nontrivial

/-- For a complete relation, representation means weak and strict preservation: (21) and its
converse for `≻` (Gilboa, p. 160). -/
theorem representsEvents_iff (hc : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, r A B ∨ r B A) :
    RepresentsEvents 𝒜 r μ ↔
      AlmostAgrees 𝒜 r μ ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, StrictPart r A B → μ B < μ A := by
  constructor
  · intro h
    refine ⟨fun A hA B hB => (h A hA B hB).1, fun A hA B hB hs => ?_⟩
    exact not_le.1 fun hle => hs.2 ((h B hB A hA).2 hle)
  · rintro ⟨h1, h2⟩ A hA B hB
    refine ⟨h1 A hA B hB, fun hle => ?_⟩
    by_contra hn
    exact absurd (h2 B hB A hA ⟨(hc A hA B hB).resolve_left hn, hn⟩) (not_lt.2 hle)

/-! ### Calculus on all subsets -/

namespace IsQualitativeProb

theorem tot (h : IsQualitativeProb Set.univ r) (A B : Set S) : r A B ∨ r B A :=
  h.complete A (Set.mem_univ _) B (Set.mem_univ _)

theorem tr (h : IsQualitativeProb Set.univ r) {A B C : Set S} (h1 : r A B) (h2 : r B C) : r A C :=
  h.trans A (Set.mem_univ _) B (Set.mem_univ _) C (Set.mem_univ _) h1 h2

theorem refl (h : IsQualitativeProb Set.univ r) (A : Set S) : r A A := (h.tot A A).elim id id

theorem of_not (h : IsQualitativeProb Set.univ r) {A B : Set S} (hn : ¬ r A B) : r B A :=
  (h.tot A B).resolve_left hn

/-- On all subsets, a qualitative probability is a weak order in the sense of the Foundations
project. -/
theorem isPreference (h : IsQualitativeProb Set.univ r) : IsPreference r :=
  ⟨h.tot, fun _ _ _ => h.tr⟩

theorem strict_iff (h : IsQualitativeProb Set.univ r) {A B : Set S} :
    StrictPart r A B ↔ ¬ r B A := ⟨fun hs => hs.2, fun hn => ⟨h.of_not hn, hn⟩⟩

theorem can (h : IsQualitativeProb Set.univ r) {A B C : Set S} (h1 : Disjoint A C)
    (h2 : Disjoint B C) : r A B ↔ r (A ∪ C) (B ∪ C) :=
  h.cancel A (Set.mem_univ _) B (Set.mem_univ _) C (Set.mem_univ _)
    (Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_union_left.2 ⟨h1, h2⟩))

/-- A larger event is at least as likely. -/
theorem mono (h : IsQualitativeProb Set.univ r) {A B : Set S} (hs : A ⊆ B) : r B A := by
  have h1 := (h.can (A := B \ A) (B := ∅) (C := A) Set.disjoint_sdiff_left
    (Set.empty_disjoint _)).1 (h.nonneg _ (Set.mem_univ _))
  rwa [Set.sdiff_union_of_subset hs, Set.empty_union] at h1

/-- Adding a strict and a weak comparison: `A ≻ B`, `C ≿ D` and `A ∩ C = ∅` give
`A ∪ C ≻ B ∪ D`. -/
theorem strict_add (h : IsQualitativeProb Set.univ r) {A B C D : Set S} (h1 : ¬ r B A)
    (h2 : r C D) (hd : Disjoint A C) : ¬ r (B ∪ D) (A ∪ C) := by
  intro h3
  apply h1
  have hD : r C (D \ B) := h.tr h2 (h.mono Set.sdiff_subset)
  rw [h.can (C := C \ B) Set.disjoint_sdiff_right (hd.mono_right Set.sdiff_subset),
    Set.union_sdiff_self]
  have e1 : B ∪ C = C ∪ B \ C := by rw [Set.union_sdiff_self, Set.union_comm]
  rw [e1]
  refine h.tr ((h.can (C := B \ C) Set.disjoint_sdiff_right (B := D \ B)
    (Set.disjoint_left.2 fun x hx hy => hx.2 hy.1)).1 hD) ?_
  rw [h.can (C := B ∩ C)]
  · convert h3 using 1 <;> ext x <;> simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] <;>
      tauto
  · exact Set.disjoint_left.2 fun x hx hy => hx.elim (fun hx => hx.2 hy.1) fun hx => hx.2 hy.2
  · exact Set.disjoint_left.2 fun x hx hy => hx.elim (fun hx => Set.disjoint_left.1 hd hx hy.2)
      fun hx => hx.2 hy.1

/-- Adding weak comparisons: `A ≿ B`, `C ≿ D` and `A ∩ C = ∅` give `A ∪ C ≿ B ∪ D`. -/
theorem add (h : IsQualitativeProb Set.univ r) {A B C D : Set S} (h1 : r A B)
    (h2 : r C D) (hd : Disjoint A C) : r (A ∪ C) (B ∪ D) := by
  have hD : r C (D \ B) := h.tr h2 (h.mono Set.sdiff_subset)
  have e0 : B ∪ D = D \ B ∪ B \ C ∪ B ∩ C := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have e1 : A ∪ C = A ∪ C \ B ∪ B ∩ C ∪ A := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have e2 : A ∪ C \ B ∪ B ∩ C ∪ A = A ∪ C \ B ∪ B ∩ C := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [e0, e1, e2]
  rw [← h.can (C := B ∩ C)]
  · refine h.tr ((h.can (C := C \ B) (hd.mono_right Set.sdiff_subset)
      Set.disjoint_sdiff_right).1 h1) ?_
    rw [Set.union_sdiff_self]
    have e3 : B ∪ C = C ∪ B \ C := by rw [Set.union_sdiff_self, Set.union_comm]
    rw [e3]
    exact (h.can (C := B \ C) Set.disjoint_sdiff_right (B := D \ B)
      (Set.disjoint_left.2 fun x hx hy => hx.2 hy.1)).1 hD
  · exact Set.disjoint_left.2 fun x hx hy => hx.elim (fun hx => Set.disjoint_left.1 hd hx hy.2)
      fun hx => hx.2 hy.1
  · exact Set.disjoint_left.2 fun x hx hy => hx.elim (fun hx => hx.2 hy.1) fun hx => hx.2 hy.2

/-- Subtracting comparisons: if `A' ⊆ A`, `B' ⊆ B`, `A ≿ B` and `B' ≿ A'` then
`A \ A' ≿ B \ B'`. -/
theorem sub (h : IsQualitativeProb Set.univ r) {A B A' B' : Set S} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h1 : r A B) (h2 : r B' A') : r (A \ A') (B \ B') := by
  by_contra hn
  have := h.strict_add hn h2 Set.disjoint_sdiff_left
  rw [Set.sdiff_union_of_subset hA, Set.sdiff_union_of_subset hB] at this
  exact this h1

/-- Complements reverse the comparison. -/
theorem compl_iff (h : IsQualitativeProb Set.univ r) {A B : Set S} : r A B ↔ r Bᶜ Aᶜ := by
  have key : ∀ A B : Set S, r A B → r Bᶜ Aᶜ := fun A B h1 => by
    rw [Set.compl_eq_univ_sdiff, Set.compl_eq_univ_sdiff]
    exact h.sub (Set.subset_univ _) (Set.subset_univ _) (h.refl _) h1
  exact ⟨key A B, fun h1 => by simpa using key _ _ h1⟩

/-- Two events that are no more likely than `∅` have a union that is no more likely than `∅`. -/
theorem null_union (h : IsQualitativeProb Set.univ r) {A B : Set S} (h1 : r ∅ A) (h2 : r ∅ B) :
    r ∅ (A ∪ B) := by
  simpa using h.add h1 h2 (Set.empty_disjoint _)

/-- A finite union of null events is null (cf. Gilboa, p. 149). -/
theorem null_iUnion (h : IsQualitativeProb Set.univ r) {n : ℕ} (P : Fin n → Set S)
    (hP : ∀ i, r ∅ (P i)) : r ∅ (⋃ i, P i) := by
  induction n with
  | zero => simpa using h.refl ∅
  | succ n ih =>
    have : ⋃ i, P i = P 0 ∪ ⋃ i : Fin n, P i.succ := by
      ext x
      simp [Fin.exists_fin_succ]
    rw [this]
    exact h.null_union (hP 0) (ih _ fun i => hP _)

theorem not_null_univ (h : IsQualitativeProb Set.univ r) : ¬ r ∅ Set.univ := h.nontrivial.2

/-! ### Savage's fineness and tightness -/

/-- Under P6' a strict comparison `B ≻ C` leaves room for a disjoint event that is not null. -/
theorem exists_gap (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {B C : Set S}
    (hBC : ¬ r C B) : ∃ H, ¬ r ∅ H ∧ Disjoint C H ∧ ¬ r (C ∪ H) B := by
  obtain ⟨n, P, hP, hlt⟩ := hs B C (h.strict_iff.2 hBC)
  by_contra! hno
  have hnull : ∀ i, r ∅ (P i \ C) := by
    intro i
    by_contra hi
    refine (hlt i).2 ?_
    have := hno (P i \ C) hi Set.disjoint_sdiff_right
    rwa [Set.union_sdiff_self] at this
  have h1 := h.null_iUnion _ hnull
  have h2 : (⋃ i, P i \ C) = Cᶜ := by
    rw [← Set.iUnion_sdiff, hP.iUnion_eq, Set.compl_eq_univ_sdiff]
  rw [h2] at h1
  apply hBC
  have h3 := h.add (h.refl C) h1 (Set.disjoint_empty C)
  rw [Set.union_empty, Set.union_compl_self] at h3
  exact h.tr h3 (h.mono (Set.subset_univ B))

/-- P6' gives fineness. -/
theorem fine_of_smallAdditions (hs : SmallAdditions r) : IsFine r := by
  intro B hB
  obtain ⟨n, P, hP, hlt⟩ := hs B ∅ hB
  exact ⟨n, P, hP, fun i => by simpa using hlt i⟩

/-- P6' gives tightness. -/
theorem tight_of_smallAdditions (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) :
    IsTight r := by
  have key : ∀ B C : Set S, (∀ G, StrictPart r G ∅ → Disjoint C G → r (C ∪ G) B) → r C B := by
    intro B C hG
    by_contra hn
    obtain ⟨H, hH, hd, hlt⟩ := h.exists_gap hs hn
    exact hlt (hG H (h.strict_iff.2 hH) hd)
  exact fun B C hBC => ⟨key C B hBC.1, key B C hBC.2⟩

/-- Fineness and tightness together give P6'. -/
theorem smallAdditions_of_fine_tight (h : IsQualitativeProb Set.univ r) (hf : IsFine r)
    (ht : IsTight r) : SmallAdditions r := by
  intro B C hBC
  have h1 : ¬ AlmostEquivalent r B C := fun ha => hBC.2 (ht B C ha).2
  have h2 : ∃ H, StrictPart r H ∅ ∧ Disjoint C H ∧ ¬ r (C ∪ H) B := by
    by_contra! hno
    exact h1 ⟨fun G _ _ => h.tr (h.mono Set.subset_union_left) hBC.1, hno⟩
  obtain ⟨H, hH, hd, hlt⟩ := h2
  obtain ⟨n, P, hP, hs⟩ := hf H hH
  refine ⟨n, P, hP, fun i => h.strict_iff.2 fun hle => hlt ?_⟩
  exact h.tr (h.add (h.refl C) (hs i).1 hd) hle

/-- **P6 is fineness plus tightness** (Gilboa, p. 160): a qualitative probability on all subsets
satisfies the event form P6' of Savage's axiom iff it is fine and tight. The book states that P6
implies the two conditions. -/
theorem claim_11_7_fine_and_tight (h : IsQualitativeProb Set.univ r) :
    SmallAdditions r ↔ IsFine r ∧ IsTight r :=
  ⟨fun hs => ⟨fine_of_smallAdditions hs, h.tight_of_smallAdditions hs⟩,
    fun hft => h.smallAdditions_of_fine_tight hft.1 hft.2⟩

end IsQualitativeProb

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Savage's representation of a qualitative probability

Gilboa, Section 11.7, pp. 158-160. A relation on all subsets of `S` is a qualitative probability
that satisfies the event form of P6 iff it is represented by a finitely additive probability that is
non-atomic (every event has parts of every proportion). The probability is unique.

The book gives the strategy only. The proof here is complete and goes as follows.

1. There is a decreasing sequence of events `E n`, none of them null, each at most as likely as what
   is left of the previous one (`exists_halving_seq`). Every event that is not null is eventually
   more likely than `E n`, because finitely many events less likely than it cover `S`.
2. A squeeze between two sequences of events gives an intermediate value theorem: if `A ≿ B` then
   `A` has a part equivalent to `B` (`exists_equiv_part`).
3. `packNumber r E A` counts how many disjoint events at least as likely as `E` fit into `A`. It is
   additive up to an error of one. The probability of `A` is the limit of
   `packNumber r (E n) A / packNumber r (E n) S` along an ultrafilter.
4. P6 makes the comparison strict where the relation is strict, and gives non-atomicity.

The equivalent halves, the partitions into `2 ^ n` equivalent events and the bounds `k / 2 ^ n` of
the book's outline are proved in `RepresentationStrategy`.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory Filter Topology

variable {S : Type*} {r : Set S → Set S → Prop}

/-! ### Counting disjoint copies -/

/-- `n` disjoint events, each at least as likely as `E`, fit into `A`. -/
def Packs (r : Set S → Set S → Prop) (E : Set S) : ℕ → Set S → Prop
  | 0, _ => True
  | n + 1, A => ∃ X ⊆ A, r X E ∧ Packs r E n (A \ X)

/-- `A` is covered by `n` events, each at most as likely as `E`. -/
def CoveredBy (r : Set S → Set S → Prop) (E : Set S) : ℕ → Set S → Prop
  | 0, A => A = ∅
  | n + 1, A => ∃ X ⊆ A, r E X ∧ CoveredBy r E n (A \ X)

theorem Packs.of_succ {E : Set S} {n : ℕ} : ∀ {A : Set S}, Packs r E (n + 1) A → Packs r E n A := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    rintro A ⟨X, hX, hr, h⟩
    exact ⟨X, hX, hr, ih h⟩

theorem Packs.of_le {E : Set S} {m n : ℕ} (hmn : m ≤ n) {A : Set S} (h : Packs r E n A) :
    Packs r E m A := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.of_succ

theorem Packs.subset {E : Set S} {n : ℕ} : ∀ {A B : Set S}, Packs r E n A → A ⊆ B →
    Packs r E n B := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rintro A B ⟨X, hX, hr, h⟩ hs
    exact ⟨X, hX.trans hs, hr, ih h (Set.sdiff_subset_sdiff_left hs)⟩

/-- Copies in disjoint events add up. -/
theorem Packs.union {E : Set S} {m n : ℕ} : ∀ {A B : Set S}, Packs r E m A → Packs r E n B →
    Disjoint A B → Packs r E (m + n) (A ∪ B) := by
  induction m with
  | zero =>
    intro A B _ h _
    rw [Nat.zero_add]
    exact h.subset Set.subset_union_right
  | succ m ih =>
    rintro A B ⟨X, hX, hr, h⟩ hB hd
    rw [Nat.succ_add]
    refine ⟨X, hX.trans Set.subset_union_left, hr, ?_⟩
    have e : (A ∪ B) \ X = A \ X ∪ B := by
      rw [Set.union_sdiff_distrib, (hd.mono_left hX).symm.sdiff_eq_left]
    rw [e]
    exact ih h hB (hd.mono_left Set.sdiff_subset)

theorem CoveredBy.of_iUnion (h : IsQualitativeProb Set.univ r) {E : Set S} {n : ℕ} :
    ∀ P : Fin n → Set S, (∀ i, r E (P i)) → CoveredBy r E n (⋃ i, P i) := by
  induction n with
  | zero => exact fun P _ => Set.iUnion_of_empty P
  | succ n ih =>
    intro P hP
    refine ⟨P 0, Set.subset_iUnion P 0, hP 0, ?_⟩
    have : (⋃ i, P i) \ P 0 = ⋃ i : Fin n, P i.succ \ P 0 := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, Fin.exists_fin_succ]
      tauto
    rw [this]
    exact ih _ fun i => h.tr (hP _) (h.mono Set.sdiff_subset)

/-- `n` copies of `E` are at least as likely as `n` events no more likely than `E`. -/
theorem Packs.ge_coveredBy (h : IsQualitativeProb Set.univ r) {E : Set S} {n : ℕ} :
    ∀ {A B : Set S}, Packs r E n A → CoveredBy r E n B → r A B := by
  induction n with
  | zero =>
    intro A B _ hB
    rw [show B = ∅ from hB]
    exact h.nonneg A (Set.mem_univ _)
  | succ n ih =>
    rintro A B ⟨X, hX, hr, hA⟩ ⟨Y, hY, hs, hB⟩
    have := h.add (h.tr hr hs) (ih hA hB) Set.disjoint_sdiff_right
    rwa [Set.union_sdiff_cancel hX, Set.union_sdiff_cancel hY] at this

/-- If `n` events no more likely than `E` cover `S`, then `n + 1` copies of `E` do not fit. -/
theorem not_packs_of_coveredBy (h : IsQualitativeProb Set.univ r) {E : Set S} (hE : ¬ r ∅ E)
    {n : ℕ} (hc : CoveredBy r E n Set.univ) (A : Set S) : ¬ Packs r E (n + 1) A := by
  rintro ⟨X, hX, hr, hA⟩
  have h1 := hA.ge_coveredBy h hc
  have h2 : ¬ r (∅ ∪ A \ X) (X ∪ A \ X) := fun h3 =>
    hE (h.tr ((h.can (Set.empty_disjoint _) Set.disjoint_sdiff_right).2 h3) hr)
  rw [Set.empty_union] at h2
  exact h2 (h.tr h1 (h.mono (Set.subset_univ _)))

/-! ### Small events -/

/-- An event that is not null splits into two parts, the smaller of which is not null. -/
theorem exists_half (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {A : Set S}
    (hA : ¬ r ∅ A) : ∃ X, ¬ r ∅ X ∧ X ⊆ A ∧ r (A \ X) X := by
  obtain ⟨n, P, hP, hlt⟩ := hf A (h.strict_iff.2 hA)
  have hex : ∃ i, ¬ r ∅ (A ∩ P i) := by
    by_contra! hno
    have := h.null_iUnion _ hno
    rw [← Set.inter_iUnion, hP.iUnion_eq, Set.inter_univ] at this
    exact hA this
  obtain ⟨i, hi⟩ := hex
  have hY : ¬ r ∅ (A \ (A ∩ P i)) := by
    intro h0
    have h1 := h.add (h.mono (Set.inter_subset_right (s := A) (t := P i))) h0
      (Set.disjoint_empty _)
    rw [Set.union_sdiff_cancel Set.inter_subset_left, Set.union_empty] at h1
    exact (hlt i).2 h1
  rcases h.tot (A \ (A ∩ P i)) (A ∩ P i) with hle | hle
  · exact ⟨_, hi, Set.inter_subset_left, hle⟩
  · refine ⟨_, hY, Set.sdiff_subset, ?_⟩
    rwa [Set.sdiff_sdiff_cancel_left Set.inter_subset_left]

/-- A decreasing sequence of events, none null, each at most as likely as the rest of the previous
one. -/
theorem exists_halving_seq (h : IsQualitativeProb Set.univ r) (hf : IsFine r) :
    ∃ E : ℕ → Set S, E 0 = Set.univ ∧ (∀ n, ¬ r ∅ (E n)) ∧ (∀ n, E (n + 1) ⊆ E n) ∧
      ∀ n, r (E n \ E (n + 1)) (E (n + 1)) := by
  obtain ⟨E, h0, hE⟩ := exists_seq_of_step (p := fun A : Set S => ¬ r ∅ A)
    (q := fun A X => X ⊆ A ∧ r (A \ X) X) Set.univ h.not_null_univ
    fun A hA => (exists_half h hf hA).imp fun X hX => ⟨hX.1, hX.2⟩
  exact ⟨E, h0, fun n => (hE n).1, fun n => (hE n).2.1, fun n => (hE n).2.2⟩

/-- In a halving sequence the first event contains `n` copies of the `n`-th. -/
theorem packs_of_halving (h : IsQualitativeProb Set.univ r) {E : ℕ → Set S}
    (hs : ∀ n, E (n + 1) ⊆ E n) (hr : ∀ n, r (E n \ E (n + 1)) (E (n + 1))) (n : ℕ) :
    Packs r (E n) n (E 0) := by
  have hm : Antitone E := antitone_nat_of_succ_le hs
  have key : ∀ j i, Packs r (E (i + j)) j (E i) := by
    intro j
    induction j with
    | zero => exact fun _ => trivial
    | succ j ih =>
      intro i
      refine ⟨E i \ E (i + 1), Set.sdiff_subset, h.tr (hr i) (h.mono (hm (by omega))), ?_⟩
      rw [Set.sdiff_sdiff_cancel_left (hs i)]
      have := ih (i + 1)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this
  simpa using key n 0

/-- Every event that is not null is eventually more likely than the halving sequence. -/
theorem exists_halving_lt (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {E : ℕ → Set S}
    (hs : ∀ n, E (n + 1) ⊆ E n) (hr : ∀ n, r (E n \ E (n + 1)) (E (n + 1))) {F : Set S}
    (hF : ¬ r ∅ F) : ∃ n, r F (E n) := by
  by_contra! hno
  obtain ⟨m, P, hP, hlt⟩ := hf F (h.strict_iff.2 hF)
  have hc := CoveredBy.of_iUnion h P fun i => (hlt i).1
  rw [hP.iUnion_eq] at hc
  have mono : ∀ k (A : Set S), Packs r (E (m + 1)) k A → Packs r F k A := by
    intro k
    induction k with
    | zero => exact fun _ _ => trivial
    | succ k ih =>
      rintro A ⟨X, hX, hrX, hA⟩
      exact ⟨X, hX, h.tr hrX (h.of_not (hno _)), ih _ hA⟩
  exact not_packs_of_coveredBy h hF hc _ (mono _ _ (packs_of_halving h hs hr (m + 1)))

/-! ### The squeeze -/

/-- One step: the gap between a "low" event and a "high" event can be made as small as any event
that is not null. -/
theorem squeeze_step (h : IsQualitativeProb Set.univ r) {lo hi : Set S → Prop} {A F : Set S}
    (hlh : ∀ X, X ⊆ A → lo X ∨ hi X) (hF : ¬ r ∅ F) {n : ℕ} :
    ∀ (P : Fin n → Set S), (∀ i, r F (P i)) → ∀ L U : Set S, L ⊆ U → U ⊆ A → lo L → hi U →
      U ⊆ L ∪ ⋃ i, P i →
      ∃ L' U', L ⊆ L' ∧ L' ⊆ U' ∧ U' ⊆ U ∧ lo L' ∧ hi U' ∧ r F (U' \ L') := by
  induction n with
  | zero =>
    intro P _ L U hLU _ hl hh hs
    rw [Set.iUnion_of_empty, Set.union_empty] at hs
    refine ⟨L, U, subset_rfl, hLU, subset_rfl, hl, hh, ?_⟩
    rw [Set.sdiff_eq_empty.2 hs]
    exact h.of_not hF
  | succ n ih =>
    intro P hP L U hLU hUA hl hh hs
    have hX : L ∪ U ∩ P 0 ⊆ U := Set.union_subset hLU Set.inter_subset_left
    rcases hlh _ (hX.trans hUA) with hlX | hhX
    · obtain ⟨L', U', h1, h2, h3, h4⟩ := ih (fun i => P i.succ) (fun i => hP _) _ U hX hUA hlX hh
        (by
          intro x hx
          rcases hs hx with hx' | hx'
          · exact Or.inl (Or.inl hx')
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx'
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact Or.inl (Or.inr ⟨hx, hi⟩)
            · exact Or.inr (Set.mem_iUnion.2 ⟨j, hi⟩))
      exact ⟨L', U', Set.subset_union_left.trans h1, h2, h3, h4⟩
    · refine ⟨L, L ∪ U ∩ P 0, subset_rfl, Set.subset_union_left, hX, hl, hhX, ?_⟩
      refine h.tr (hP 0) (h.mono ?_)
      rintro x ⟨hx | hx, hn⟩
      · exact (hn hx).elim
      · exact hx.2

/-- **Squeeze.** If every part of `A` is "low" or "high", `∅` is low and `A` is high, then some part
`M` of `A` lies between a low event and a high event whose difference is as small as desired. -/
theorem exists_squeeze (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {lo hi : Set S → Prop}
    {A : Set S} (hlh : ∀ X, X ⊆ A → lo X ∨ hi X) (h0 : lo ∅) (h1 : hi A) :
    ∃ M ⊆ A, ∀ F, ¬ r ∅ F → ∃ L U, L ⊆ M ∧ M ⊆ U ∧ U ⊆ A ∧ lo L ∧ hi U ∧ r F (U \ L) := by
  obtain ⟨E, -, hE, hs, hr⟩ := exists_halving_seq h hf
  obtain ⟨f, hf0, hfn⟩ := exists_seq_of_step
    (p := fun x : ℕ × Set S × Set S => x.2.1 ⊆ x.2.2 ∧ x.2.2 ⊆ A ∧ lo x.2.1 ∧ hi x.2.2)
    (q := fun x y => y.1 = x.1 + 1 ∧ x.2.1 ⊆ y.2.1 ∧ y.2.2 ⊆ x.2.2 ∧ r (E x.1) (y.2.2 \ y.2.1))
    (0, ∅, A) ⟨Set.empty_subset _, subset_rfl, h0, h1⟩ (by
      rintro ⟨n, L, U⟩ ⟨hLU, hUA, hl, hh⟩
      obtain ⟨m, P, hP, hlt⟩ := hf (E n) (h.strict_iff.2 (hE n))
      obtain ⟨L', U', h1, h2, h3, h4, h5, h6⟩ := squeeze_step h hlh (hE n) P
        (fun i => (hlt i).1) L U hLU hUA hl hh (by
          rw [hP.iUnion_eq, Set.union_univ]
          exact Set.subset_univ _)
      exact ⟨(n + 1, L', U'), ⟨h2, h3.trans hUA, h4, h5⟩, rfl, h1, h3, h6⟩)
  have hidx : ∀ n, (f n).1 = n := by
    intro n
    induction n with
    | zero => rw [hf0]
    | succ n ih => rw [(hfn n).2.1, ih]
  have hLm : Monotone fun n => (f n).2.1 := monotone_nat_of_le_succ fun n => (hfn n).2.2.1
  have hUm : Antitone fun n => (f n).2.2 := antitone_nat_of_succ_le fun n => (hfn n).2.2.2.1
  have hMU : ∀ n, ⋃ k, (f k).2.1 ⊆ (f n).2.2 := by
    intro n x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    exact hUm (le_max_right k n) ((hfn (max k n)).1.1 (hLm (le_max_left k n) hk))
  refine ⟨⋃ n, (f n).2.1, (hMU 0).trans (hfn 0).1.2.1, fun F hF => ?_⟩
  obtain ⟨n, hn⟩ := exists_halving_lt h hf hs hr hF
  refine ⟨(f (n + 1)).2.1, (f (n + 1)).2.2, Set.subset_iUnion (fun n => (f n).2.1) (n + 1),
    hMU (n + 1), (hfn (n + 1)).1.2.1, (hfn (n + 1)).1.2.2.1, (hfn (n + 1)).1.2.2.2, ?_⟩
  have := (hfn n).2.2.2.2
  rw [hidx] at this
  exact h.tr hn this

/-- **Intermediate values.** Under P6', if `A ≿ B` then some part of `A` is equivalent to `B`. -/
theorem exists_equiv_part (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {A B : Set S}
    (hAB : r A B) : ∃ X ⊆ A, IndiffPart r X B := by
  obtain ⟨M, hMA, hM⟩ := exists_squeeze h (IsQualitativeProb.fine_of_smallAdditions hs)
    (lo := fun X => r B X) (hi := fun X => r X B) (A := A) (fun X _ => h.tot B X)
    (h.nonneg B (Set.mem_univ _)) hAB
  refine ⟨M, hMA, ?_, ?_⟩
  · by_contra hn
    obtain ⟨H, hH, hd, hlt⟩ := h.exists_gap hs hn
    obtain ⟨L, U, hLM, -, -, -, hU, hD⟩ := hM H hH
    refine hlt (h.tr (h.tr (h.add (h.refl M) hD hd) (h.mono ?_)) hU)
    exact fun x hx => or_iff_not_imp_left.2 fun hxM => ⟨hx, fun hxL => hxM (hLM hxL)⟩
  · by_contra hn
    obtain ⟨H, hH, hd, hlt⟩ := h.exists_gap hs hn
    obtain ⟨L, U, -, hMU, -, hL, -, hD⟩ := hM H hH
    refine hlt (h.tr (h.add hL hD hd) (h.mono ?_))
    exact fun x hx => or_iff_not_imp_left.2 fun hxL => ⟨hMU hx, hxL⟩

/-! ### The number of copies -/

/-- If `B ≿ A` then `B` has room for as many copies as `A`. -/
theorem Packs.of_ge (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E : Set S} {n : ℕ} :
    ∀ {A B : Set S}, Packs r E n A → r B A → Packs r E n B := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rintro A B ⟨X, hX, hr, hA⟩ hBA
    obtain ⟨Y, hY, hYX⟩ := exists_equiv_part h hs (h.tr hBA (h.mono hX))
    exact ⟨Y, hY, h.tr hYX.1 hr, ih hA (h.sub hY hX hBA hYX.2)⟩

/-- Removing an event no more likely than `E` costs at most one copy. -/
theorem Packs.remove (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E A X : Set S}
    {n : ℕ} (hA : Packs r E (n + 1) A) (hX : X ⊆ A) (hr : r E X) : Packs r E n (A \ X) := by
  obtain ⟨Y, hY, hYE, hAY⟩ := hA
  exact hAY.of_ge h hs (h.sub hX hY (h.refl A) (h.tr hYE hr))

/-- The number of copies is subadditive up to an error of one. -/
theorem packs_union_le (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E B : Set S}
    {j : ℕ} : ∀ {k m : ℕ} {A : Set S}, Disjoint A B → ¬ Packs r E (j + 1) A →
      ¬ Packs r E (k + 1) B → Packs r E m (A ∪ B) → m ≤ j + k + 1 := by
  induction j with
  | zero =>
    intro k m A hd hA hB hm
    rcases m with _ | m
    · omega
    · have h1 : r E A := h.of_not fun h2 => hA ⟨A, subset_rfl, h2, trivial⟩
      have h2 := hm.remove h hs Set.subset_union_left h1
      rw [Set.union_sdiff_left, hd.symm.sdiff_eq_left] at h2
      by_contra hlt
      exact hB (h2.of_le (by omega))
  | succ j ih =>
    intro k m A hd hA hB hm
    by_cases h1 : Packs r E (j + 1) A
    · rcases m with _ | m
      · omega
      · obtain ⟨X, hX, hXE, -⟩ := h1
        obtain ⟨Y, hY, hYE⟩ := exists_equiv_part h hs (h.tr (h.mono hX) hXE)
        have h2 := hm.remove h hs (hY.trans Set.subset_union_left) hYE.2
        rw [Set.union_sdiff_distrib, (hd.mono_left hY).symm.sdiff_eq_left] at h2
        have := ih (hd.mono_left Set.sdiff_subset) (fun h3 => hA ⟨Y, hY, hYE.1, h3⟩) hB h2
        omega
    · have := ih hd h1 hB hm
      omega

/-- The largest number of disjoint events at least as likely as `E` that fit into `A`. -/
noncomputable def packNumber (r : Set S → Set S → Prop) (E A : Set S) : ℕ :=
  sSup {k | Packs r E k A}

/-- For an event `E` that is not null the number of copies is bounded. -/
theorem packs_bddAbove (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {E : Set S}
    (hE : ¬ r ∅ E) (A : Set S) : BddAbove {k | Packs r E k A} := by
  obtain ⟨m, P, hP, hlt⟩ := hf E (h.strict_iff.2 hE)
  have hc := CoveredBy.of_iUnion h P fun i => (hlt i).1
  rw [hP.iUnion_eq] at hc
  refine ⟨m, fun k hk => ?_⟩
  by_contra hlt
  exact not_packs_of_coveredBy h hE hc A (Packs.of_le (by omega) hk)

theorem le_packNumber (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {E : Set S}
    (hE : ¬ r ∅ E) {A : Set S} {k : ℕ} : k ≤ packNumber r E A ↔ Packs r E k A := by
  have hb := packs_bddAbove h hf hE A
  constructor
  · intro hk
    exact Packs.of_le hk (Nat.sSup_mem (s := {k | Packs r E k A}) ⟨0, trivial⟩ hb)
  · exact fun hk => le_csSup hb hk

theorem packNumber_add_le (h : IsQualitativeProb Set.univ r) (hf : IsFine r) {E : Set S}
    (hE : ¬ r ∅ E) {A B : Set S} (hd : Disjoint A B) :
    packNumber r E A + packNumber r E B ≤ packNumber r E (A ∪ B) := by
  rw [le_packNumber h hf hE]
  exact ((le_packNumber h hf hE).1 le_rfl).union ((le_packNumber h hf hE).1 le_rfl) hd

theorem packNumber_union_le (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E : Set S}
    (hE : ¬ r ∅ E) {A B : Set S} (hd : Disjoint A B) :
    packNumber r E (A ∪ B) ≤ packNumber r E A + packNumber r E B + 1 := by
  have hf := IsQualitativeProb.fine_of_smallAdditions hs
  refine packs_union_le h hs hd ?_ ?_ ((le_packNumber h hf hE).1 le_rfl)
  · rw [← le_packNumber h hf hE]
    omega
  · rw [← le_packNumber h hf hE]
    omega

theorem packNumber_mono (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) {E : Set S}
    (hE : ¬ r ∅ E) {A B : Set S} (hAB : r A B) : packNumber r E B ≤ packNumber r E A := by
  have hf := IsQualitativeProb.fine_of_smallAdditions hs
  rw [le_packNumber h hf hE]
  exact ((le_packNumber h hf hE).1 le_rfl).of_ge h hs hAB

/-! ### Existence -/

/-- **An almost agreeing probability exists** under P6' (Gilboa, p. 160, (21)). -/
theorem exists_almostAgrees (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) :
    ∃ μ, IsFiniteProb Set.univ μ ∧ AlmostAgrees Set.univ r μ := by
  have hf := IsQualitativeProb.fine_of_smallAdditions hs
  obtain ⟨E, h0, hE, hsub, hr⟩ := exists_halving_seq h hf
  let c : ℕ → Set S → ℕ := fun n A => packNumber r (E n) A
  let q : Set S → ℕ → ℝ := fun A n => (c n A : ℝ) / c n Set.univ
  have hcu : ∀ n, n ≤ c n Set.univ := fun n => by
    rw [le_packNumber h hf (hE n), ← h0]
    exact packs_of_halving h hsub hr n
  have hq : ∀ A n, q A n ∈ Set.Icc (0 : ℝ) 1 := fun A n =>
    ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 (packNumber_mono h hs (hE n)
      (h.mono (Set.subset_univ A)))) (Nat.cast_nonneg _)⟩
  have ht : ∀ A, Tendsto (q A) (hyperfilter ℕ : Filter ℕ) (𝓝 (ultraLim (q A))) := fun A =>
    tendsto_ultraLim (hq A)
  refine ⟨fun A => ultraLim (q A), ⟨fun A _ => ge_of_tendsto' (ht A) fun n => (hq A n).1,
    fun A _ B _ hd => ?_, ?_⟩, fun A _ B _ hAB => ?_⟩
  · have h1 := (ht (A ∪ B)).sub ((ht A).add (ht B))
    have h2 : Tendsto (fun n => q (A ∪ B) n - (q A n + q B n)) (hyperfilter ℕ : Filter ℕ)
        (𝓝 0) := by
      refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
      refine squeeze_zero' (g := fun n : ℕ => 1 / (n : ℝ)) ?_ ?_
        tendsto_one_div_atTop_nhds_zero_nat
      all_goals
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hc0 : (0 : ℝ) < c n Set.univ := by exact_mod_cast hn.trans_le (hcu n)
        have hle : ((c n A : ℝ) + c n B) ≤ c n (A ∪ B) := by
          exact_mod_cast packNumber_add_le h hf (hE n) hd
        have hge : (c n (A ∪ B) : ℝ) ≤ c n A + c n B + 1 := by
          exact_mod_cast packNumber_union_le h hs (hE n) hd
        have e : q (A ∪ B) n - (q A n + q B n) =
            (c n (A ∪ B) - (c n A + c n B)) / c n Set.univ := by
          change (_ / _ : ℝ) - (_ / _ + _ / _) = _
          ring
        rw [e]
      · exact div_nonneg (by linarith) hc0.le
      · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        have hcn : (n : ℝ) ≤ c n Set.univ := by exact_mod_cast hcu n
        exact div_le_div₀ zero_le_one (by linarith) hnr hcn
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  · refine ultraLim_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hc0 : (0 : ℝ) < c n Set.univ := by exact_mod_cast hn.trans_le (hcu n)
    exact (div_self hc0.ne').symm
  · refine le_of_tendsto_of_tendsto' (ht B) (ht A) fun n => ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (packNumber_mono h hs (hE n) hAB))
      (Nat.cast_nonneg _)

/-! ### From almost agreement to representation -/

/-- Under fineness an almost agreeing probability gives a positive value to every event that is not
null. -/
theorem AlmostAgrees.pos (hf : IsFine r) {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (ha : AlmostAgrees Set.univ r μ) {H : Set S} (hH : StrictPart r H ∅) : 0 < μ H := by
  obtain ⟨n, P, hP, hlt⟩ := hf H hH
  have h1 := hμ.iUnion isSetAlgebra_univ P (fun _ => Set.mem_univ _) hP.disjoint
  rw [hP.iUnion_eq, hμ.univ_eq] at h1
  refine lt_of_le_of_ne (hμ.nonneg H (Set.mem_univ _)) fun h0 => ?_
  have h2 : ∑ i, μ (P i) ≤ 0 := Finset.sum_nonpos fun i _ => by
    rw [h0]
    exact ha H (Set.mem_univ _) (P i) (Set.mem_univ _) (hlt i).1
  linarith

/-- **The converse of (21)** (Gilboa, p. 160): under P6 a finitely additive probability with
`B ≿ C → μ B ≥ μ C` also satisfies `B ≻ C → μ B > μ C`. The second inequality is misprinted in the
draft as `μ(B) > μ(B)`. -/
theorem claim_11_7_strict_agreement (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ) (ha : AlmostAgrees Set.univ r μ) {B C : Set S}
    (hBC : StrictPart r B C) : μ C < μ B := by
  obtain ⟨H, hH, hd, hlt⟩ := h.exists_gap hs hBC.2
  have h1 := ha.pos (IsQualitativeProb.fine_of_smallAdditions hs) hμ (h.strict_iff.2 hH)
  have h2 := ha B (Set.mem_univ _) (C ∪ H) (Set.mem_univ _) (h.of_not hlt)
  rw [hμ.add C (Set.mem_univ _) H (Set.mem_univ _) hd] at h2
  linarith

/-- Under P6 almost agreement, (21), is already representation, (20) (Gilboa, p. 160). -/
theorem claim_11_7_almostAgrees_represents (h : IsQualitativeProb Set.univ r)
    (hs : SmallAdditions r) {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (ha : AlmostAgrees Set.univ r μ) : RepresentsEvents Set.univ r μ :=
  (representsEvents_iff h.complete).2
    ⟨ha, fun _ _ _ _ hBC => claim_11_7_strict_agreement h hs hμ ha hBC⟩

/-- Under fineness every almost agreeing probability is non-atomic. -/
theorem AlmostAgrees.isNonAtomic (h : IsQualitativeProb Set.univ r) (hf : IsFine r)
    {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ) (ha : AlmostAgrees Set.univ r μ) :
    IsNonAtomic Set.univ μ := by
  rw [nonAtomic_iff_smallPartitions hμ isSigmaAlgebra_univ]
  intro ε hε
  obtain ⟨E, h0, hE, hsub, hr⟩ := exists_halving_seq h hf
  have key : ∀ (F : Set S) (n : ℕ) (A : Set S), Packs r F n A → n * μ F ≤ μ A := by
    intro F n
    induction n with
    | zero =>
      intro A _
      simpa using hμ.nonneg A (Set.mem_univ _)
    | succ n ih =>
      rintro A ⟨X, hX, hXF, hA⟩
      have h1 := ih _ hA
      have h2 := ha X (Set.mem_univ _) F (Set.mem_univ _) hXF
      rw [hμ.sdiff isSetAlgebra_univ (Set.mem_univ _) (Set.mem_univ _) hX] at h1
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h1 := key _ _ _ (packs_of_halving h hsub hr (n + 1))
  rw [h0, hμ.univ_eq] at h1
  have h2 : μ (E (n + 1)) ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast at h1
    linarith
  obtain ⟨m, P, hP, hlt⟩ := hf (E (n + 1)) (h.strict_iff.2 (hE (n + 1)))
  exact ⟨m, P, fun _ => Set.mem_univ _, hP, fun i =>
    ((ha _ (Set.mem_univ _) _ (Set.mem_univ _) (hlt i).1).trans h2).trans_lt hn⟩

/-! ### Uniqueness -/

/-- A finitely additive probability that weakly preserves the strict comparisons of a non-atomic one
is equal to it. -/
theorem IsNonAtomic.eq_of_weakly_monotone {𝒜 : Set (Set S)} (hσ : IsSetAlgebra 𝒜) {μ ν : Set S → ℝ}
    (hμ : IsFiniteProb 𝒜 μ) (hn : IsNonAtomic 𝒜 μ) (hν : IsFiniteProb 𝒜 ν)
    (hm : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, μ B < μ A → ν B ≤ ν A) : ∀ A ∈ 𝒜, ν A = μ A := by
  have small : ∀ (n : ℕ) (A : Set S), A ∈ 𝒜 → 0 < n → μ A < 1 / n → ν A ≤ 1 / n := by
    intro n A hA hn0 hlt
    obtain ⟨P, hP, hpart, hw⟩ := hn.exists_uniform_partition hμ hσ hn0
    have h1 := hν.iUnion hσ P hP hpart.disjoint
    rw [hpart.iUnion_eq, hν.univ_eq] at h1
    have h2 : ∑ _i : Fin n, ν A ≤ ∑ i, ν (P i) := Finset.sum_le_sum fun i _ =>
      hm _ (hP i) _ hA (by rw [hw]; exact hlt)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← h1] at h2
    rw [le_div_iff₀ (by exact_mod_cast hn0)]
    linarith
  have key : ∀ A ∈ 𝒜, ν A ≤ μ A := by
    intro A hA
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hlt⟩ := exists_nat_one_div_lt hε
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    -- cut `A` into `k` events of probability below `1 / (n + 1)`, where `k / (n + 1)` is near `μ A`
    let k := ⌊μ A * (n + 1 : ℕ)⌋₊
    have hk1 : (k : ℝ) ≤ μ A * (n + 1 : ℕ) :=
      Nat.floor_le (mul_nonneg (hμ.nonneg A hA) hn1.le)
    have hk2 : μ A * (n + 1 : ℕ) < k + 1 := Nat.lt_floor_add_one _
    obtain ⟨P, hP, hd, hU, hw⟩ := hn.exists_partition hμ hσ k hA (fun _ => μ A / (k + 1))
      (fun _ => div_nonneg (hμ.nonneg A hA) (by positivity)) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp)
    have h1 := hν.iUnion hσ P hP hd
    rw [hU] at h1
    have h2 : ∑ i, ν (P i) ≤ ∑ _i : Fin (k + 1), 1 / ((n + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum fun i _ => small (n + 1) _ (hP i) n.succ_pos (by
        rw [hw, div_lt_div_iff₀ (by positivity) hn1]
        linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ≤ μ A + 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [mul_one_div, div_le_iff₀ hn1, add_mul, div_mul_cancel₀ _ hn1.ne']
      push_cast at hk1 ⊢
      linarith
    push_cast at h2 h3
    linarith
  intro A hA
  have h1 := key A hA
  have h2 := key Aᶜ (hσ.compl_mem hA)
  rw [hν.compl hσ hA, hμ.compl hσ hA] at h2
  linarith

/-- Two finitely additive probabilities that represent the same relation are equal if one of them is
non-atomic. -/
theorem representsEvents_unique {𝒜 : Set (Set S)} (hσ : IsSetAlgebra 𝒜) {μ ν : Set S → ℝ}
    (hμ : IsFiniteProb 𝒜 μ) (hn : IsNonAtomic 𝒜 μ) (hr : RepresentsEvents 𝒜 r μ)
    (hν : IsFiniteProb 𝒜 ν) (ha : AlmostAgrees 𝒜 r ν) : ∀ A ∈ 𝒜, ν A = μ A :=
  hn.eq_of_weakly_monotone hσ hμ hν fun A hA B hB hlt => ha A hA B hB ((hr A hA B hB).2 hlt.le)

/-! ### The theorem -/

/-- **The relation of a non-atomic probability satisfies P6** in its event form. -/
theorem smallChanges_of_represents {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (hn : IsNonAtomic Set.univ μ) (hr : RepresentsEvents Set.univ r μ) : SmallChanges r := by
  have q := claim_11_7_conditions_necessary isSetAlgebra_univ hμ hr
  intro B C hBC
  have hlt : μ C < μ B := not_le.1 fun hle =>
    hBC.2 ((hr _ (Set.mem_univ _) _ (Set.mem_univ _)).2 hle)
  obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions hμ isSetAlgebra_univ (μ B - μ C) (sub_pos.2 hlt)
  refine ⟨n, P, hP, fun i => ⟨q.strict_iff.2 ?_, q.strict_iff.2 ?_⟩⟩
  · rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _), not_le]
    linarith [hs i, hμ.union_le isSetAlgebra_univ (Set.mem_univ C) (Set.mem_univ (P i))]
  · rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _), not_le]
    have h1 := hμ.sdiff_add_inter isSetAlgebra_univ (Set.mem_univ B) (Set.mem_univ (P i))
    have h2 := hμ.mono isSetAlgebra_univ (Set.mem_univ (B ∩ P i)) (Set.mem_univ (P i))
      Set.inter_subset_right
    linarith [hs i]

/-- **Savage's representation theorem for events** (Gilboa, pp. 159-160). A qualitative probability
on all subsets of `S` that satisfies the event form of P6 is represented by exactly one finitely
additive probability, and this probability is non-atomic: every event has parts of every
proportion. -/
theorem claim_11_7_representation (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) :
    ∃ μ, (IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ) ∧ IsNonAtomic Set.univ μ ∧
      ∀ ν, IsFiniteProb Set.univ ν → AlmostAgrees Set.univ r ν → ν = μ := by
  obtain ⟨μ, hμ, ha⟩ := exists_almostAgrees h hs
  have hr := claim_11_7_almostAgrees_represents h hs hμ ha
  have hn := ha.isNonAtomic h (IsQualitativeProb.fine_of_smallAdditions hs) hμ
  exact ⟨μ, ⟨hμ, hr⟩, hn, fun ν hν haν =>
    funext fun A => representsEvents_unique isSetAlgebra_univ hμ hn hr hν haν A (Set.mem_univ _)⟩

/-- The two event forms of P6 are equivalent for a qualitative probability on all subsets. -/
theorem smallChanges_iff_smallAdditions (h : IsQualitativeProb Set.univ r) :
    SmallChanges r ↔ SmallAdditions r := by
  constructor
  · intro hs B C hBC
    obtain ⟨n, P, hP, hi⟩ := hs B C hBC
    exact ⟨n, P, hP, fun i => (hi i).1⟩
  · intro hs
    obtain ⟨μ, ⟨hμ, hr⟩, hn, -⟩ := claim_11_7_representation h hs
    exact smallChanges_of_represents hμ hn hr

/-- **Characterization** (Gilboa, pp. 158-160): de Finetti's conditions and the event form of P6 are
necessary and sufficient for representation by a non-atomic finitely additive probability on all
subsets of `S`; and then the probability is unique. -/
theorem claim_11_7_representation_iff :
    (IsQualitativeProb Set.univ r ∧ SmallChanges r) ↔
      ∃! μ, IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧ RepresentsEvents Set.univ r μ := by
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨μ, ⟨hμ, hr⟩, hn, hu⟩ :=
      claim_11_7_representation h ((smallChanges_iff_smallAdditions h).1 hs)
    exact ⟨μ, ⟨hμ, hn, hr⟩, fun ν hν => hu ν hν.1 fun A hA B hB => (hν.2.2 A hA B hB).1⟩
  · rintro ⟨μ, ⟨hμ, hn, hr⟩, -⟩
    exact ⟨claim_11_7_conditions_necessary isSetAlgebra_univ hμ hr,
      smallChanges_of_represents hμ hn hr⟩

/-- **The theorem is not about an empty class**: on every infinite set there is a qualitative
probability on all subsets that satisfies the event form of P6. -/
theorem exists_qualitativeProb_smallChanges [Infinite S] :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧ SmallChanges r := by
  obtain ⟨μ, hμ, hn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  exact ⟨rankBy μ, claim_11_7_probability_gives_qualitative isSetAlgebra_univ hμ,
    smallChanges_of_represents hμ hn fun _ _ _ _ => Iff.rfl⟩

/-- A qualitative probability that satisfies the event form of P6 lives on an infinite set
(Gilboa, p. 159). -/
theorem claim_11_7_infinite (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r) :
    Infinite S := by
  obtain ⟨μ, ⟨hμ, -⟩, hn, -⟩ := claim_11_7_representation h hs
  exact exists_nonAtomic_iff_infinite.1 ⟨μ, hμ, hn⟩

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The steps of the book's outline of Savage's proof

Gilboa, Section 11.7, pp. 159-160. For a qualitative probability on all subsets of `S` that
satisfies P6:

* every event splits into two equivalent parts;
* for every `n`, `S` has a partition into `2 ^ n` equivalent events;
* unions of equally many cells of such a partition are equivalent (this uses Cancellation only);
* a representing probability gives a union of `k` cells the probability `k / 2 ^ n`;
* for `S ≻ B` there is exactly one `k` with `A₁ ∪ ... ∪ A_{k+1} ≻ B ≿ A₁ ∪ ... ∪ A_k`, and then
  `(k + 1) / 2 ^ n > μ B ≥ k / 2 ^ n`;
* exactly one number satisfies these inequalities for all `n`.

The first two are deduced from the representation theorem, which `SavageRepresentation` proves
without them.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory Filter Topology

variable {S : Type*} {r : Set S → Set S → Prop}

/-- **Equivalent halves** (Gilboa, p. 159): under P6 every event `A` has a part `B` with
`B ∼ A \ B`. -/
theorem claim_11_7_equivalent_halves (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    (A : Set S) : ∃ B ⊆ A, IndiffPart r B (A \ B) := by
  obtain ⟨μ, ⟨hμ, hr⟩, hn, -⟩ := claim_11_7_representation h hs
  have h0 := hμ.nonneg A (Set.mem_univ _)
  obtain ⟨B, -, hB, he⟩ := hn.exists_part hμ isSetAlgebra_univ (Set.mem_univ A)
    (t := μ A / 2) (by linarith) (by linarith)
  have h1 := hμ.sdiff isSetAlgebra_univ (Set.mem_univ A) (Set.mem_univ B) hB
  refine ⟨B, hB, ?_, ?_⟩ <;> rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _)] <;> linarith

/-- **Partitions into equivalent events**: under P6, for every `m ≥ 1`, `S` has a partition into `m`
equivalent events. -/
theorem claim_11_7_equivalent_partition (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    {m : ℕ} (hm : 0 < m) :
    ∃ P : Fin m → Set S, IsEventPartition P ∧ ∀ i j, IndiffPart r (P i) (P j) := by
  obtain ⟨μ, ⟨hμ, hr⟩, hn, -⟩ := claim_11_7_representation h hs
  obtain ⟨P, -, hP, hw⟩ := hn.exists_uniform_partition hμ isSetAlgebra_univ hm
  refine ⟨P, hP, fun i j => ⟨?_, ?_⟩⟩ <;>
    rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _), hw, hw]

/-- The partitions `Π_n` into `2 ^ n` equivalent events (Gilboa, p. 159). -/
theorem claim_11_7_dyadic_partition (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    (n : ℕ) : ∃ P : Fin (2 ^ n) → Set S, IsEventPartition P ∧ ∀ i j, IndiffPart r (P i) (P j) :=
  claim_11_7_equivalent_partition h hs (by positivity)

/-- The union of the cells with indices in `I`. -/
def cellUnion {m : ℕ} (P : Fin m → Set S) (I : Finset (Fin m)) : Set S := ⋃ i ∈ I, P i

/-- The union of the first `k` cells. -/
def initialUnion {m : ℕ} (P : Fin m → Set S) (k : ℕ) : Set S :=
  cellUnion P (Finset.univ.filter (·.val < k))

theorem cellUnion_insert {m : ℕ} (P : Fin m → Set S) (I : Finset (Fin m)) (a : Fin m) :
    cellUnion P (insert a I) = P a ∪ cellUnion P I := Finset.set_biUnion_insert a I P

theorem disjoint_cellUnion {m : ℕ} {P : Fin m → Set S} (hP : IsEventPartition P)
    {I : Finset (Fin m)} {a : Fin m} (ha : a ∉ I) : Disjoint (P a) (cellUnion P I) := by
  unfold cellUnion
  rw [Set.disjoint_iUnion₂_right]
  exact fun i hi => hP.disjoint fun h0 => ha (h0 ▸ hi)

/-- More cells are at least as likely, for every qualitative probability. -/
theorem cellUnion_ge_of_card_le (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) (he : ∀ i j, IndiffPart r (P i) (P j)) (I : Finset (Fin m)) :
    ∀ J : Finset (Fin m), I.card ≤ J.card → r (cellUnion P J) (cellUnion P I) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro J _
    have : cellUnion P ∅ = ∅ := by simp [cellUnion]
    rw [this]
    exact h.nonneg _ (Set.mem_univ _)
  | insert a I ha ih =>
    intro J hJ
    rw [Finset.card_insert_of_notMem ha] at hJ
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
    have h1 := ih (J.erase b) (by rw [Finset.card_erase_of_mem hb]; omega)
    rw [← Finset.insert_erase hb, cellUnion_insert, cellUnion_insert]
    exact h.add (he b a).1 h1 (disjoint_cellUnion hP (Finset.notMem_erase b J))

/-- **Unions of equally many cells are equivalent** (Gilboa, p. 159). This holds for every
qualitative probability and every partition into equivalent events; it needs Cancellation (P2) but
not P6. -/
theorem claim_11_7_equal_unions (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) (he : ∀ i j, IndiffPart r (P i) (P j)) {I J : Finset (Fin m)}
    (hIJ : I.card = J.card) : IndiffPart r (cellUnion P I) (cellUnion P J) :=
  ⟨cellUnion_ge_of_card_le h hP he J I hIJ.ge, cellUnion_ge_of_card_le h hP he I J hIJ.le⟩

/-- More cells are strictly more likely. -/
theorem cellUnion_strict_of_card_lt (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) (he : ∀ i j, IndiffPart r (P i) (P j)) {I J : Finset (Fin m)}
    (hIJ : I.card < J.card) : StrictPart r (cellUnion P J) (cellUnion P I) := by
  classical
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
  have h1 := cellUnion_ge_of_card_le h hP he I (J.erase b)
    (by rw [Finset.card_erase_of_mem hb]; omega)
  have h2 : ¬ r ∅ (P b) := by
    intro h0
    have := h.null_iUnion P fun i => h.tr h0 (he b i).1
    rw [hP.iUnion_eq] at this
    exact h.not_null_univ this
  have h3 := h.strict_add h2 h1 (disjoint_cellUnion hP (Finset.notMem_erase b J))
  rw [Set.empty_union, ← cellUnion_insert, Finset.insert_erase hb] at h3
  exact h.strict_iff.2 h3

/-- **Forced probabilities** (Gilboa, p. 159): a finitely additive probability that represents the
relation gives a union of `k` of `m` equivalent cells the probability `k / m`. -/
theorem claim_11_7_cell_probability {m : ℕ} {P : Fin m → Set S} (hP : IsEventPartition P)
    (he : ∀ i j, IndiffPart r (P i) (P j)) {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (ha : AlmostAgrees Set.univ r μ) (I : Finset (Fin m)) :
    μ (cellUnion P I) = I.card / m := by
  have heq : ∀ i j, μ (P i) = μ (P j) := fun i j => le_antisymm
    (ha _ (Set.mem_univ _) _ (Set.mem_univ _) (he j i).1)
    (ha _ (Set.mem_univ _) _ (Set.mem_univ _) (he i j).1)
  have h1 := hμ.iUnion isSetAlgebra_univ P (fun _ => Set.mem_univ _) hP.disjoint
  rw [hP.iUnion_eq, hμ.univ_eq] at h1
  have h2 := hμ.biUnion isSetAlgebra_univ I P (fun _ _ => Set.mem_univ _)
    fun i _ j _ hij => hP.disjoint hij
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at h1
  · have hi : ∀ i, μ (P i) = 1 / m := by
      intro i
      rw [Finset.sum_congr rfl fun j _ => heq j i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      rw [eq_div_iff (by positivity), h1, mul_comm]
    unfold cellUnion
    rw [h2, Finset.sum_congr rfl fun j _ => hi j, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem initialUnion_zero {m : ℕ} (P : Fin m → Set S) : initialUnion P 0 = ∅ := by
  simp [initialUnion, cellUnion]

theorem initialUnion_all {m : ℕ} {P : Fin m → Set S} (hP : IsEventPartition P) {k : ℕ}
    (hk : m ≤ k) : initialUnion P k = Set.univ := by
  have : (Finset.univ.filter fun i : Fin m => i.val < k) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.2.trans_le hk
  unfold initialUnion cellUnion
  rw [this, ← hP.iUnion_eq]
  simp

theorem initialUnion_mono {m : ℕ} (P : Fin m → Set S) {j k : ℕ} (hjk : j ≤ k) :
    initialUnion P j ⊆ initialUnion P k := by
  refine Set.biUnion_subset_biUnion_left fun i hi => ?_
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
  omega

theorem card_initial {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m => i.val < k).card = k := by
  rw [Fin.card_filter_val_lt, min_eq_right hk]

/-- **The bracket of an event** (Gilboa, p. 159): if `S ≻ B`, then for every partition of `S` there
is exactly one `k` with `A₁ ∪ ... ∪ A_{k+1} ≻ B ≿ A₁ ∪ ... ∪ A_k`, and `k` is less than the number
of cells. -/
theorem claim_11_7_bracket (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) {B : Set S} (hB : StrictPart r Set.univ B) :
    ∃! k, StrictPart r (initialUnion P (k + 1)) B ∧ r B (initialUnion P k) := by
  classical
  have hex : ∃ k, ¬ r B (initialUnion P (k + 1)) :=
    ⟨m, by rw [initialUnion_all hP (by omega)]; exact hB.2⟩
  refine ⟨Nat.find hex, ⟨h.strict_iff.2 (Nat.find_spec hex), ?_⟩, ?_⟩
  · rcases hk : Nat.find hex with _ | k
    · rw [initialUnion_zero]
      exact h.nonneg B (Set.mem_univ _)
    · exact not_not.1 (Nat.find_min hex (by omega : k < Nat.find hex))
  · rintro j ⟨h1, h2⟩
    refine ((Nat.find_eq_iff hex).2 ⟨h1.2, fun i hi => not_not.2 ?_⟩).symm
    exact h.tr h2 (h.mono (initialUnion_mono P (by omega)))

theorem bracket_lt (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) {B : Set S} {k : ℕ}
    (hk : StrictPart r (initialUnion P (k + 1)) B ∧ r B (initialUnion P k)) : k < m := by
  by_contra hlt
  refine hk.1.2 (h.tr hk.2 ?_)
  rw [initialUnion_all hP (not_lt.1 hlt)]
  exact h.mono (Set.subset_univ _)

/-- **The bounds on the probability** (Gilboa, p. 160): with `m` equivalent cells, a representing
probability satisfies `(k + 1) / m > μ B ≥ k / m`. The book has `m = 2 ^ n`. -/
theorem claim_11_7_bounds (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) (he : ∀ i j, IndiffPart r (P i) (P j)) {μ : Set S → ℝ}
    (hμ : IsFiniteProb Set.univ μ) (hr : RepresentsEvents Set.univ r μ) {B : Set S} {k : ℕ}
    (hk : StrictPart r (initialUnion P (k + 1)) B ∧ r B (initialUnion P k)) :
    (k : ℝ) / m ≤ μ B ∧ μ B < ((k : ℝ) + 1) / m := by
  have hlt := bracket_lt h hP hk
  have ha : AlmostAgrees Set.univ r μ := fun A hA B hB => (hr A hA B hB).1
  have e : ∀ j ≤ m, μ (initialUnion P j) = j / m := fun j hj => by
    unfold initialUnion
    rw [claim_11_7_cell_probability hP he hμ ha, card_initial hj]
  constructor
  · rw [← e k hlt.le]
    exact ha _ (Set.mem_univ _) _ (Set.mem_univ _) hk.2
  · have := e (k + 1) hlt
    push_cast at this
    rw [← this]
    exact ((representsEvents_iff h.complete).1 hr).2 _ (Set.mem_univ _) _ (Set.mem_univ _) hk.1

/-- **The number `μ(B)`** (Gilboa, p. 160): let `Π n` be partitions of `S` into `2 ^ n` equivalent
events and `k n` the bracket of `B` in `Π n`. Exactly one number `x` satisfies
`(k n + 1) / 2 ^ n > x ≥ k n / 2 ^ n` for all `n`. -/
theorem claim_11_7_unique_value (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    (Q : ∀ n : ℕ, Fin (2 ^ n) → Set S) (hQ : ∀ n, IsEventPartition (Q n))
    (he : ∀ n i j, IndiffPart r (Q n i) (Q n j)) {B : Set S} (k : ℕ → ℕ)
    (hk : ∀ n, StrictPart r (initialUnion (Q n) (k n + 1)) B ∧ r B (initialUnion (Q n) (k n))) :
    ∃! x : ℝ, ∀ n, (k n : ℝ) / 2 ^ n ≤ x ∧ x < ((k n : ℝ) + 1) / 2 ^ n := by
  obtain ⟨μ, ⟨hμ, hr⟩, -, -⟩ := claim_11_7_representation h hs
  have hb : ∀ n, (k n : ℝ) / 2 ^ n ≤ μ B ∧ μ B < ((k n : ℝ) + 1) / 2 ^ n := fun n => by
    have := claim_11_7_bounds h (hQ n) (he n) hμ hr (hk n)
    push_cast at this
    exact this
  refine ⟨μ B, hb, fun y hy => ?_⟩
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd : ∀ n, |y - μ B| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have h1 := hy n
    have h2 := hb n
    have e : ((k n : ℝ) + 1) / 2 ^ n = k n / 2 ^ n + (1 / 2) ^ n := by
      rw [add_div, one_div_pow]
    rw [e] at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith [abs_nonpos_iff.1 (ge_of_tendsto' hlim hd)]

/-- **There is exactly one almost agreeing probability** under P6 (Gilboa, p. 160, (21)), and it
represents the relation. -/
theorem claim_11_7_unique_almostAgrees (h : IsQualitativeProb Set.univ r)
    (hs : SmallAdditions r) :
    (∃! μ, IsFiniteProb Set.univ μ ∧ AlmostAgrees Set.univ r μ) ∧
      ∃! μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ := by
  obtain ⟨μ, ⟨hμ, hr⟩, -, hu⟩ := claim_11_7_representation h hs
  have ha : ∀ ν, RepresentsEvents Set.univ r ν → AlmostAgrees Set.univ r ν :=
    fun ν hν A hA B hB => (hν A hA B hB).1
  exact ⟨⟨μ, ⟨hμ, ha μ hr⟩, fun ν hν => hu ν hν.1 hν.2⟩,
    ⟨μ, ⟨hμ, hr⟩, fun ν hν => hu ν hν.1 (ha ν hν.2)⟩⟩

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rankings with a unique almost agreeing probability that does not represent them

Gilboa, p. 160 and footnote 88. The draft says that Savage has examples of qualitative
probabilities for which exactly one probability satisfies (21) but the converse fails, that one of
them is fine but not tight, another tight but not fine, and that neither is represented by a
probability. The draft gives no construction. The examples here are our own and exist on all subsets
of every infinite set.

They compare events first by a non-atomic probability `μ` and then, for events with the same `μ`,
by a second probability `ν` (`lexRank μ ν`):

* `ν` is `μ` conditional on an event of probability one half: fine, not tight;
* `μ` and `ν` are conditional probabilities on an event and on its complement: tight, not fine;
* `ν` is concentrated on one state: neither fine nor tight.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S : Type*} {μ ν : Set S → ℝ}

/-! ### Conditional and point probabilities -/

/-- The conditional probability given `E`. -/
noncomputable def condProb (μ : Set S → ℝ) (E A : Set S) : ℝ := μ (A ∩ E) / μ E

open Classical in
/-- The probability concentrated on the state `s`. -/
noncomputable def pointProb (s : S) (A : Set S) : ℝ := if s ∈ A then 1 else 0

theorem condProb_isFiniteProb (h : IsFiniteProb Set.univ μ) {E : Set S} (hE : 0 < μ E) :
    IsFiniteProb Set.univ (condProb μ E) := by
  refine ⟨fun A _ => div_nonneg (h.nonneg _ (Set.mem_univ _)) hE.le, fun A _ B _ hd => ?_, ?_⟩
  · unfold condProb
    rw [Set.union_inter_distrib_right, h.add _ (Set.mem_univ _) _ (Set.mem_univ _)
      (hd.mono Set.inter_subset_left Set.inter_subset_left), add_div]
  · unfold condProb
    rw [Set.univ_inter, div_self hE.ne']

/-- Conditional probabilities of a non-atomic probability are non-atomic. -/
theorem condProb_isNonAtomic (hn : IsNonAtomic Set.univ μ) {E : Set S} (hE : 0 < μ E) :
    IsNonAtomic Set.univ (condProb μ E) := by
  intro A _ hp q hq
  have hAE : 0 < μ (A ∩ E) := by
    unfold condProb at hp
    exact (div_pos_iff_of_pos_right hE).1 hp
  obtain ⟨B, -, hB, he⟩ := hn _ (Set.mem_univ _) hAE q hq
  refine ⟨B, Set.mem_univ _, hB.trans Set.inter_subset_left, ?_⟩
  unfold condProb
  rw [Set.inter_eq_self_of_subset_left (hB.trans Set.inter_subset_right), he, mul_div_assoc]

theorem pointProb_isFiniteProb (s : S) : IsFiniteProb Set.univ (pointProb s) := by
  classical
  refine ⟨fun A _ => ?_, fun A _ B _ hd => ?_, by simp [pointProb]⟩
  · unfold pointProb
    split_ifs <;> norm_num
  · have : ¬ (s ∈ A ∧ s ∈ B) := fun hs => Set.disjoint_left.1 hd hs.1 hs.2
    unfold pointProb
    by_cases h1 : s ∈ A <;> by_cases h2 : s ∈ B <;> simp_all

/-! ### Lexicographic comparison -/

/-- Compare events by `μ`, and by `ν` if they have the same `μ`. -/
def lexRank (μ ν : Set S → ℝ) (A B : Set S) : Prop := μ B < μ A ∨ (μ A = μ B ∧ ν B ≤ ν A)

theorem not_lexRank {A B : Set S} : ¬ lexRank μ ν B A ↔ μ B < μ A ∨ (μ A = μ B ∧ ν B < ν A) := by
  unfold lexRank
  constructor
  · intro h
    push Not at h
    rcases h.1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, h.2 h1⟩
  · rintro (h | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;> linarith

/-- The lexicographic comparison by two finitely additive probabilities is a qualitative
probability. -/
theorem lexRank_isQualitativeProb (hμ : IsFiniteProb Set.univ μ) (hν : IsFiniteProb Set.univ ν) :
    IsQualitativeProb Set.univ (lexRank μ ν) := by
  refine ⟨fun A _ B _ => ?_, fun A _ B _ C _ => ?_, fun A _ B _ C _ hd => ?_, fun A _ => ?_, ?_⟩
  · by_contra! hn
    have h1 := not_lexRank.1 hn.1
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact hn.2 (Or.inl h1)
    · exact hn.2 (Or.inr ⟨h1, h2.le⟩)
  · rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact Or.inl (h3.trans h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h4.trans h2⟩
  · have h1 : Disjoint A C := Set.disjoint_left.2 fun x hx hy =>
      Set.eq_empty_iff_forall_notMem.1 hd x ⟨Or.inl hx, hy⟩
    have h2 : Disjoint B C := Set.disjoint_left.2 fun x hx hy =>
      Set.eq_empty_iff_forall_notMem.1 hd x ⟨Or.inr hx, hy⟩
    unfold lexRank
    rw [hμ.add A (Set.mem_univ _) C (Set.mem_univ _) h1,
      hμ.add B (Set.mem_univ _) C (Set.mem_univ _) h2,
      hν.add A (Set.mem_univ _) C (Set.mem_univ _) h1,
      hν.add B (Set.mem_univ _) C (Set.mem_univ _) h2, add_lt_add_iff_right, add_le_add_iff_right,
      add_left_inj]
  · unfold lexRank
    rw [hμ.empty isSetAlgebra_univ, hν.empty isSetAlgebra_univ]
    rcases (hμ.nonneg A (Set.mem_univ _)).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, hν.nonneg A (Set.mem_univ _)⟩
  · have h1 : μ ∅ < μ Set.univ := by
      rw [hμ.empty isSetAlgebra_univ, hμ.univ_eq]
      exact zero_lt_one
    exact ⟨Or.inl h1, not_lexRank.2 (Or.inl h1)⟩

/-- `μ` almost agrees with the comparison, and it is the only probability that does. -/
theorem lexRank_unique_almostAgrees (hμ : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ) :
    ∃! p, IsFiniteProb Set.univ p ∧ AlmostAgrees Set.univ (lexRank μ ν) p := by
  refine ⟨μ, ⟨hμ, fun A _ B _ hAB => ?_⟩, fun p hp => ?_⟩
  · rcases hAB with h1 | h1
    · exact h1.le
    · exact h1.1.ge
  · exact funext fun A => hn.eq_of_weakly_monotone isSetAlgebra_univ hμ hp.1
      (fun A hA B hB hlt => hp.2 A hA B hB (Or.inl hlt)) A (Set.mem_univ _)

/-- No probability represents the comparison if `ν` separates two events with the same `μ`. -/
theorem lexRank_not_represented (hμ : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    {A B : Set S} (h1 : μ A = μ B) (h2 : ν B < ν A) :
    ¬ ∃ p, IsFiniteProb Set.univ p ∧ RepresentsEvents Set.univ (lexRank μ ν) p := by
  rintro ⟨p, hp, hr⟩
  have hpμ : p = μ := funext fun A => hn.eq_of_weakly_monotone isSetAlgebra_univ hμ hp
    (fun A hA B hB hlt => (hr A hA B hB).1 (Or.inl hlt)) A (Set.mem_univ _)
  subst hpμ
  exact not_lexRank.2 (Or.inr ⟨h1, h2⟩) ((hr B (Set.mem_univ _) A (Set.mem_univ _)).2 h1.le)

/-- An event with `μ`-probability zero that is not null destroys fineness. -/
theorem lexRank_not_fine (hμ : IsFiniteProb Set.univ μ) (hν : IsFiniteProb Set.univ ν)
    {Z : Set S} (h1 : μ Z = 0) (h2 : 0 < ν Z) : ¬ IsFine (lexRank μ ν) := by
  intro hf
  have q := lexRank_isQualitativeProb hμ hν
  obtain ⟨n, P, hP, hlt⟩ := hf Z (q.strict_iff.2 (not_lexRank.2 (Or.inr
    ⟨by rw [h1, hμ.empty isSetAlgebra_univ], by rwa [hν.empty isSetAlgebra_univ]⟩)))
  have h3 := hμ.iUnion isSetAlgebra_univ P (fun _ => Set.mem_univ _) hP.disjoint
  rw [hP.iUnion_eq, hμ.univ_eq] at h3
  have h4 : ∑ i, μ (P i) ≤ 0 := Finset.sum_nonpos fun i _ => by
    rcases (hlt i).1 with h5 | h5
    · linarith
    · linarith [h5.1]
  linarith

/-! ### The three examples -/

/-- **Fine but not tight** (Gilboa, p. 160 and footnote 88): on all subsets of every infinite set
there is a qualitative probability that is fine but not tight, with exactly one almost agreeing
probability and no representing probability. -/
theorem claim_11_7_fine_not_tight [Infinite S] :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧ IsFine r ∧ ¬ IsTight r ∧
      (∃! p, IsFiniteProb Set.univ p ∧ AlmostAgrees Set.univ r p) ∧
      ¬ ∃ p, IsFiniteProb Set.univ p ∧ RepresentsEvents Set.univ r p := by
  obtain ⟨μ, hμ, hn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  obtain ⟨E, -, -, hE⟩ := hn.exists_part hμ isSetAlgebra_univ (Set.mem_univ Set.univ)
    (t := 1 / 2) (by norm_num) (by rw [hμ.univ_eq]; norm_num)
  have hEp : 0 < μ E := by rw [hE]; norm_num
  have hν := condProb_isFiniteProb hμ hEp
  have hEc : μ E = μ Eᶜ := by
    rw [hμ.compl isSetAlgebra_univ (Set.mem_univ _), hE]
    norm_num
  have h1 : condProb μ E Eᶜ < condProb μ E E := by
    unfold condProb
    rw [Set.inter_self, Set.compl_inter_self, hμ.empty isSetAlgebra_univ, zero_div,
      div_self hEp.ne']
    exact zero_lt_one
  have q := lexRank_isQualitativeProb hμ hν
  -- an event that is not null has positive `μ`
  have hpos : ∀ G, StrictPart (lexRank μ (condProb μ E)) G ∅ → 0 < μ G := by
    intro G hG
    rcases not_lexRank.1 hG.2 with h2 | ⟨h2, h3⟩
    · rwa [hμ.empty isSetAlgebra_univ] at h2
    · rw [hμ.empty isSetAlgebra_univ] at h2
      have h4 := hμ.mono isSetAlgebra_univ (Set.mem_univ (G ∩ E)) (Set.mem_univ G)
        Set.inter_subset_left
      have h5 := hμ.nonneg (G ∩ E) (Set.mem_univ _)
      have h6 : condProb μ E G = 0 := by
        unfold condProb
        rw [le_antisymm (h4.trans h2.le) h5, zero_div]
      rw [h6, hν.empty isSetAlgebra_univ] at h3
      exact absurd h3 (lt_irrefl _)
  have hgap : ∀ A B G : Set S, μ A = μ B → StrictPart (lexRank μ (condProb μ E)) G ∅ →
      Disjoint A G → lexRank μ (condProb μ E) (A ∪ G) B := by
    intro A B G hAB hG hd
    left
    rw [hμ.add A (Set.mem_univ _) G (Set.mem_univ _) hd]
    linarith [hpos G hG]
  refine ⟨lexRank μ (condProb μ E), q, ?_, ?_, lexRank_unique_almostAgrees hμ hn,
    lexRank_not_represented hμ hn hEc h1⟩
  · intro B hB
    obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions hμ isSetAlgebra_univ (μ B) (hpos B hB)
    exact ⟨n, P, hP, fun i => q.strict_iff.2 (not_lexRank.2 (Or.inl (hs i)))⟩
  · intro ht
    have := ht E Eᶜ ⟨fun G hG hd => hgap _ _ _ hEc hG hd, fun G hG hd =>
      hgap _ _ _ hEc.symm hG hd⟩
    exact not_lexRank.2 (Or.inr ⟨hEc, h1⟩) this.2

/-- **Tight but not fine** (Gilboa, footnote 88): on all subsets of every infinite set there is a
qualitative probability that is tight but not fine, with exactly one almost agreeing probability and
no representing probability. -/
theorem claim_11_7_tight_not_fine [Infinite S] :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧ IsTight r ∧ ¬ IsFine r ∧
      (∃! p, IsFiniteProb Set.univ p ∧ AlmostAgrees Set.univ r p) ∧
      ¬ ∃ p, IsFiniteProb Set.univ p ∧ RepresentsEvents Set.univ r p := by
  obtain ⟨m, hm, hmn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  obtain ⟨E, -, -, hE⟩ := hmn.exists_part hm isSetAlgebra_univ (Set.mem_univ Set.univ)
    (t := 1 / 2) (by norm_num) (by rw [hm.univ_eq]; norm_num)
  have hE1 : 0 < m E := by rw [hE]; norm_num
  have hE2 : 0 < m Eᶜ := by
    rw [hm.compl isSetAlgebra_univ (Set.mem_univ _), hE]
    norm_num
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = condProb m E := ⟨_, rfl⟩
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = condProb m Eᶜ := ⟨_, rfl⟩
  have hμ : IsFiniteProb Set.univ μ := hμdef ▸ condProb_isFiniteProb hm hE1
  have hν : IsFiniteProb Set.univ ν := hνdef ▸ condProb_isFiniteProb hm hE2
  have hμn : IsNonAtomic Set.univ μ := hμdef ▸ condProb_isNonAtomic hmn hE1
  have hνn : IsNonAtomic Set.univ ν := hνdef ▸ condProb_isNonAtomic hmn hE2
  have hμ0 : ∀ A : Set S, μ (A ∩ Eᶜ) = 0 := fun A => by
    rw [hμdef]
    unfold condProb
    rw [Set.inter_assoc, Set.compl_inter_self, Set.inter_empty, hm.empty isSetAlgebra_univ,
      zero_div]
  have hν1 : ∀ A : Set S, ν (A ∩ Eᶜ) = ν A := fun A => by
    rw [hνdef]
    unfold condProb
    rw [Set.inter_assoc, Set.inter_self]
  have hZ1 : μ Eᶜ = 0 := by simpa using hμ0 Set.univ
  have hZ2 : ν Eᶜ = 1 := by
    have := hν1 Set.univ
    rwa [Set.univ_inter, hν.univ_eq] at this
  have q := lexRank_isQualitativeProb hμ hν
  have key : ∀ B C : Set S, (∀ G, StrictPart (lexRank μ ν) G ∅ → Disjoint C G →
      lexRank μ ν (C ∪ G) B) → lexRank μ ν C B := by
    intro B C hG
    by_contra hn
    rcases not_lexRank.1 hn with h1 | ⟨h1, h2⟩
    · obtain ⟨H, -, hH, he⟩ := hμn.exists_part hμ isSetAlgebra_univ (Set.mem_univ Cᶜ)
        (t := (μ B - μ C) / 2) (by linarith) (by
          rw [hμ.compl isSetAlgebra_univ (Set.mem_univ _)]
          linarith [hμ.le_one isSetAlgebra_univ (Set.mem_univ B),
            hμ.le_one isSetAlgebra_univ (Set.mem_univ C)])
      have hd : Disjoint C H := Set.disjoint_left.2 fun x hx hy => hH hy hx
      refine not_lexRank.2 (Or.inl ?_) (hG H (q.strict_iff.2 (not_lexRank.2 (Or.inl ?_))) hd)
      · rw [hμ.add C (Set.mem_univ _) H (Set.mem_univ _) hd]
        linarith
      · rw [hμ.empty isSetAlgebra_univ]
        linarith
    · obtain ⟨H, -, hH, he⟩ := hνn.exists_part hν isSetAlgebra_univ (Set.mem_univ Cᶜ)
        (t := (ν B - ν C) / 2) (by linarith) (by
          rw [hν.compl isSetAlgebra_univ (Set.mem_univ _)]
          linarith [hν.le_one isSetAlgebra_univ (Set.mem_univ B),
            hν.le_one isSetAlgebra_univ (Set.mem_univ C)])
      have hd : Disjoint C (H ∩ Eᶜ) := Set.disjoint_left.2 fun x hx hy => hH hy.1 hx
      refine not_lexRank.2 (Or.inr ⟨?_, ?_⟩)
        (hG (H ∩ Eᶜ) (q.strict_iff.2 (not_lexRank.2 (Or.inr ⟨?_, ?_⟩))) hd)
      · rw [hμ.add C (Set.mem_univ _) _ (Set.mem_univ _) hd, hμ0]
        linarith
      · rw [hν.add C (Set.mem_univ _) _ (Set.mem_univ _) hd, hν1]
        linarith
      · rw [hμ0, hμ.empty isSetAlgebra_univ]
      · rw [hν1, hν.empty isSetAlgebra_univ]
        linarith
  refine ⟨lexRank μ ν, q, fun B C hBC => ⟨key C B hBC.1, key B C hBC.2⟩,
    lexRank_not_fine hμ hν hZ1 (by rw [hZ2]; exact zero_lt_one),
    lexRank_unique_almostAgrees hμ hμn, lexRank_not_represented hμ hμn (A := Eᶜ) (B := ∅) ?_ ?_⟩
  · rw [hZ1, hμ.empty isSetAlgebra_univ]
  · rw [hZ2, hν.empty isSetAlgebra_univ]
    exact zero_lt_one

/-- **Neither fine nor tight**: on all subsets of every infinite set there is a qualitative
probability that is neither, again with exactly one almost agreeing probability and no representing
probability (cf. Gilboa, p. 160). -/
theorem claim_11_7_neither_fine_nor_tight [Infinite S] :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧ ¬ IsFine r ∧ ¬ IsTight r ∧
      (∃! p, IsFiniteProb Set.univ p ∧ AlmostAgrees Set.univ r p) ∧
      ¬ ∃ p, IsFiniteProb Set.univ p ∧ RepresentsEvents Set.univ r p := by
  obtain ⟨μ, hμ, hn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  obtain ⟨s⟩ : Nonempty S := inferInstance
  have hν := pointProb_isFiniteProb s
  have h0 : μ {s} = μ ∅ := by rw [hn.singleton hμ, hμ.empty isSetAlgebra_univ]
  have h1 : pointProb s ∅ < pointProb s {s} := by simp [pointProb]
  have q := lexRank_isQualitativeProb hμ hν
  refine ⟨lexRank μ (pointProb s), q,
    lexRank_not_fine hμ hν (hn.singleton hμ s) (by simp [pointProb]), fun ht => ?_,
    lexRank_unique_almostAgrees hμ hn, lexRank_not_represented hμ hn h0 h1⟩
  refine not_lexRank.2 (Or.inr ⟨h0, h1⟩) (ht {s} ∅ ⟨fun G _ _ => q.nonneg _ (Set.mem_univ _),
    fun G hG _ => ?_⟩).2
  rw [Set.empty_union]
  rcases not_lexRank.1 hG.2 with h2 | ⟨h2, h3⟩
  · exact Or.inl (h0 ▸ h2)
  · refine Or.inr ⟨h2.trans h0.symm, ?_⟩
    have hs : s ∈ G := by
      by_contra hs
      simp [pointProb, hs] at h3
    simp [pointProb, hs]

/-- Fineness and tightness are independent conditions (Gilboa, footnote 88). -/
theorem claim_11_7_fine_tight_independent :
    (∃ r : Set ℕ → Set ℕ → Prop, IsQualitativeProb Set.univ r ∧ IsFine r ∧ ¬ IsTight r) ∧
      ∃ r : Set ℕ → Set ℕ → Prop, IsQualitativeProb Set.univ r ∧ IsTight r ∧ ¬ IsFine r := by
  obtain ⟨r, h1, h2, h3, -⟩ := claim_11_7_fine_not_tight (S := ℕ)
  obtain ⟨r', h1', h2', h3', -⟩ := claim_11_7_tight_not_fine (S := ℕ)
  exact ⟨⟨r, h1, h2, h3⟩, ⟨r', h1', h2', h3'⟩⟩

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Savage's axioms and the ranking of events by bets

Gilboa, Sections 11.3 and 11.4.3 (statements of P1-P7, pp. 139-155) and Section 11.7, p. 158: for
two outcomes `1 ≻ 0`, acts are events, and P1-P5 say exactly that the relation is a qualitative
probability.

* The axioms are stated for any set of states `S` and any set of outcomes `X`.
* `betRel r x y` compares events by bets that pay `x` on the event and `y` off it. For every `X`,
  P1-P3 with `x ≻ y` make it a qualitative probability, and P6 gives it the event form of P6.
* `claim_11_7_two_outcomes` is the equivalence of p. 158 and `claim_11_7_two_outcomes_P6` adds P6.
  The assumption `1 ≻ 0` of the text is needed: P1-P5 also allow `0 ≻ 1`.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S X : Type*} {r : (S → X) → (S → X) → Prop}

/-! ### Acts and axioms -/

open Classical in
/-- The act `f` with the values of `g` on the event `A`, the book's `f_A^g` (Gilboa, p. 141). -/
noncomputable def splice (f g : S → X) (A : Set S) : S → X := fun s => if s ∈ A then g s else f s

/-- The constant act (Gilboa, p. 138). -/
def constAct (S : Type*) {X : Type*} (x : X) : S → X := fun _ => x

/-- Preference between `f` and `g` given `A` (Gilboa, p. 140): preference between the acts that
equal `f` and `g` on `A` and equal each other off `A`. Under P2 the common part does not matter. -/
def CondPref (r : (S → X) → (S → X) → Prop) (A : Set S) (f g : S → X) : Prop :=
  ∀ h, r (splice h f A) (splice h g A)

/-- A null event (Gilboa, p. 142): all acts are equivalent given the event. -/
def IsNullEvent (r : (S → X) → (S → X) → Prop) (A : Set S) : Prop :=
  ∀ f g, CondPref r A f g ∧ CondPref r A g f

/-- P1 (Gilboa, pp. 139, 154): weak order. -/
def AxiomP1 (r : (S → X) → (S → X) → Prop) : Prop := IsPreference r

/-- P2 (Gilboa, pp. 141, 155): the ranking of two acts that agree off `A` does not depend on their
common values there. -/
def AxiomP2 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ (f g h h' : S → X) (A : Set S),
    r (splice f h Aᶜ) (splice g h Aᶜ) ↔ r (splice f h' Aᶜ) (splice g h' Aᶜ)

/-- P3 (Gilboa, pp. 144, 155): on an event that is not null, outcomes are ranked as constant
acts. -/
def AxiomP3 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ (f : S → X) (A : Set S), ¬ IsNullEvent r A → ∀ x y : X,
    r (constAct S x) (constAct S y) ↔ r (splice f (constAct S x) A) (splice f (constAct S y) A)

/-- P4 (Gilboa, pp. 146, 155): the ranking of two events by bets does not depend on the prizes. -/
def AxiomP4 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ (A B : Set S) (x y z w : X), StrictPart r (constAct S x) (constAct S y) →
    StrictPart r (constAct S z) (constAct S w) →
    (r (splice (constAct S y) (constAct S x) A) (splice (constAct S y) (constAct S x) B) ↔
      r (splice (constAct S w) (constAct S z) A) (splice (constAct S w) (constAct S z) B))

/-- P5 (Gilboa, pp. 146, 155): some act is strictly better than another. -/
def AxiomP5 (r : (S → X) → (S → X) → Prop) : Prop := ∃ f g, StrictPart r f g

/-- P6 (Gilboa, pp. 148, 155): if `f ≻ g`, then for every `h` the states have a finite partition
such that replacing either act by `h` on any one cell keeps the strict preference. -/
def AxiomP6 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ f g h, StrictPart r f g → ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, StrictPart r (splice f h (P i)) g ∧ StrictPart r f (splice g h (P i))

/-- P7 (Gilboa, pp. 150, 155): an act that is, given `A`, weakly better (worse) than each outcome of
`g` on `A` is, given `A`, weakly better (worse) than `g`. -/
def AxiomP7 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ (f g : S → X) (A : Set S),
    ((∀ s ∈ A, CondPref r A f (constAct S (g s))) → CondPref r A f g) ∧
      ((∀ s ∈ A, CondPref r A (constAct S (g s)) f) → CondPref r A g f)

theorem splice_mem (f g : S → X) {A : Set S} {s : S} (hs : s ∈ A) : splice f g A s = g s := by
  simp [splice, hs]

theorem splice_notMem (f g : S → X) {A : Set S} {s : S} (hs : s ∉ A) : splice f g A s = f s := by
  simp [splice, hs]

/-- The book's P2 is the Sure-Thing Principle of the Kreps project. -/
theorem axiomP2_iff_sureThing : AxiomP2 r ↔ Kreps.ChoiceUnderUncertainty.SureThing r := by
  have e : ∀ {f h g : S → X} {A : Set S}, (∀ s ∈ A, g s = f s) → (∀ s ∉ A, g s = h s) →
      splice f h Aᶜ = g := by
    intro f h g A h1 h2
    funext s
    by_cases hs : s ∈ A
    · rw [splice_notMem _ _ (show s ∉ Aᶜ from fun hc => hc hs), h1 s hs]
    · rw [splice_mem _ _ hs, h2 s hs]
  constructor
  · intro h T a a' b b' h1 h2
    have := h a b a a' T
    rwa [e (g := a) (fun _ _ => rfl) (fun _ _ => rfl),
      e (g := b) (fun _ _ => rfl) (fun s hs => (h2 s hs).1.symm),
      e (g := a') (fun s hs => (h1 s hs).1.symm) (fun _ _ => rfl),
      e (g := b') (fun s hs => (h1 s hs).2.symm) (fun s hs => (h2 s hs).2.symm)] at this
  · intro h f g k k' A
    refine h A _ _ _ _ (fun s hs => ?_) fun s hs => ?_
    · have : s ∉ Aᶜ := fun hc => hc hs
      exact ⟨by rw [splice_notMem _ _ this, splice_notMem _ _ this],
        by rw [splice_notMem _ _ this, splice_notMem _ _ this]⟩
    · exact ⟨by rw [splice_mem _ _ hs, splice_mem _ _ hs],
        by rw [splice_mem _ _ hs, splice_mem _ _ hs]⟩

/-! ### Bets -/

/-- The bet that pays `x` on `A` and `y` off `A`, the book's `y_A^x` (Gilboa, p. 146). -/
noncomputable def bet (x y : X) (A : Set S) : S → X := splice (constAct S y) (constAct S x) A

/-- Events ranked by bets with prizes `x` and `y`. -/
def betRel (r : (S → X) → (S → X) → Prop) (x y : X) (A B : Set S) : Prop :=
  r (bet x y A) (bet x y B)

theorem bet_mem {x y : X} {A : Set S} {s : S} (hs : s ∈ A) : bet x y A s = x := splice_mem _ _ hs

theorem bet_notMem {x y : X} {A : Set S} {s : S} (hs : s ∉ A) : bet x y A s = y :=
  splice_notMem _ _ hs

theorem bet_univ (x y : X) : bet x y Set.univ = constAct S x :=
  funext fun _ => bet_mem (Set.mem_univ _)

theorem bet_empty (x y : X) : bet x y ∅ = constAct S y :=
  funext fun _ => bet_notMem (Set.notMem_empty _)

/-- Paying `x` on `C` as well enlarges the event of a bet. -/
theorem splice_bet_good (x y : X) (A C : Set S) :
    splice (bet x y A) (constAct S x) C = bet x y (A ∪ C) := by
  funext s
  by_cases hC : s ∈ C
  · rw [splice_mem _ _ hC, bet_mem (show s ∈ A ∪ C from Or.inr hC)]
    rfl
  · rw [splice_notMem _ _ hC]
    by_cases hA : s ∈ A
    · rw [bet_mem hA, bet_mem (show s ∈ A ∪ C from Or.inl hA)]
    · rw [bet_notMem hA, bet_notMem (show s ∉ A ∪ C from fun h => h.elim hA hC)]

/-- Paying `y` on `C` removes `C` from the event of a bet. -/
theorem splice_bet_bad (x y : X) (A C : Set S) :
    splice (bet x y A) (constAct S y) C = bet x y (A \ C) := by
  funext s
  by_cases hC : s ∈ C
  · rw [splice_mem _ _ hC, bet_notMem (show s ∉ A \ C from fun h => h.2 hC)]
    rfl
  · rw [splice_notMem _ _ hC]
    by_cases hA : s ∈ A
    · rw [bet_mem hA, bet_mem (show s ∈ A \ C from ⟨hA, hC⟩)]
    · rw [bet_notMem hA, bet_notMem (show s ∉ A \ C from fun h => hA h.1)]

/-- P2 for bets is Cancellation (Gilboa, p. 158). -/
theorem betRel_cancel (h2 : AxiomP2 r) (x y : X) {A B C : Set S} (hd : (A ∪ B) ∩ C = ∅) :
    betRel r x y A B ↔ betRel r x y (A ∪ C) (B ∪ C) := by
  have hA : A \ C = A := by
    ext s
    have := Set.eq_empty_iff_forall_notMem.1 hd s
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] at this ⊢
    tauto
  have hB : B \ C = B := by
    ext s
    have := Set.eq_empty_iff_forall_notMem.1 hd s
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] at this ⊢
    tauto
  have := h2 (bet x y A) (bet x y B) (constAct S y) (constAct S x) Cᶜ
  rwa [compl_compl, splice_bet_bad, splice_bet_bad, splice_bet_good, splice_bet_good, hA, hB]
    at this

/-- **Bets give a qualitative probability**, for every set of outcomes: if `x ≻ y`, then P1, P2 and
P3 make the ranking of events by bets a qualitative probability (Gilboa, p. 158). -/
theorem betRel_isQualitativeProb (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r) {x y : X}
    (hxy : StrictPart r (constAct S x) (constAct S y)) :
    IsQualitativeProb Set.univ (betRel r x y) := by
  refine ⟨fun A _ B _ => h1.complete _ _, fun A _ B _ C _ => h1.trans _ _ _,
    fun A _ B _ C _ hd => betRel_cancel h2 x y hd, fun A _ => ?_, ?_⟩
  · unfold betRel
    rw [bet_empty]
    by_cases hA : IsNullEvent r A
    · have := (hA (constAct S x) (constAct S y)).1 (constAct S y)
      have e : splice (constAct S y) (constAct S y) A = constAct S y := by
        funext s
        by_cases hs : s ∈ A
        · rw [splice_mem _ _ hs]
        · rw [splice_notMem _ _ hs]
      rwa [e] at this
    · have := (h3 (constAct S y) A hA x y).1 hxy.1
      have e : splice (constAct S y) (constAct S y) A = constAct S y := by
        funext s
        by_cases hs : s ∈ A
        · rw [splice_mem _ _ hs]
        · rw [splice_notMem _ _ hs]
      rwa [e] at this
  · unfold StrictPart betRel
    rw [bet_univ, bet_empty]
    exact hxy

/-- P6 for bets with prizes `x` and `y` gives Savage's P6' for events. -/
theorem betRel_smallAdditions (h6 : AxiomP6 r) (x y : X) : SmallAdditions (betRel r x y) := by
  intro B C hBC
  obtain ⟨n, P, hP, hi⟩ := h6 (bet x y B) (bet x y C) (constAct S x) hBC
  refine ⟨n, P, hP, fun i => ?_⟩
  have := (hi i).2
  rwa [splice_bet_good] at this

/-- **Subjective probability from bets**, for every set of outcomes: under P1-P3 and P6, if `x ≻ y`,
exactly one finitely additive probability represents the ranking of events by bets, and it is
non-atomic (Gilboa, pp. 158-160). -/
theorem claim_11_7_probability_from_bets (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r)
    (h6 : AxiomP6 r) {x y : X} (hxy : StrictPart r (constAct S x) (constAct S y)) :
    ∃ μ, (IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ (betRel r x y) μ) ∧
      IsNonAtomic Set.univ μ ∧
      ∀ ν, IsFiniteProb Set.univ ν → AlmostAgrees Set.univ (betRel r x y) ν → ν = μ :=
  claim_11_7_representation (betRel_isQualitativeProb h1 h2 h3 hxy) (betRel_smallAdditions h6 x y)

/-! ### Two outcomes -/

/-- With two outcomes every act is the bet on the event where it pays `1`. -/
theorem eq_bet (f : S → Bool) : f = bet true false {s | f s = true} := by
  funext s
  by_cases hs : f s = true
  · rw [bet_mem (show s ∈ {s | f s = true} from hs), hs]
  · rw [bet_notMem (show s ∉ {s | f s = true} from hs)]
    simpa using hs

theorem event_splice (f g : S → Bool) (A : Set S) : {s | splice f g A s = true} =
    {s | g s = true} ∩ A ∪ {s | f s = true} \ A := by
  ext s
  by_cases hs : s ∈ A
  · simp [splice_mem _ _ hs, hs]
  · simp [splice_notMem _ _ hs, hs]

/-- **P1-P5 for two outcomes** (Gilboa, p. 158): with the outcomes `1 = true` and `0 = false`, the
relation satisfies P1-P5 and `1 ≻ 0` iff the ranking of events `A` by the acts `1_A` is a
qualitative probability. -/
theorem claim_11_7_two_outcomes {r : (S → Bool) → (S → Bool) → Prop} :
    (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧
      StrictPart r (constAct S true) (constAct S false)) ↔
      IsQualitativeProb Set.univ (betRel r true false) := by
  constructor
  · rintro ⟨h1, h2, h3, -, -, h⟩
    exact betRel_isQualitativeProb h1 h2 h3 h
  · intro q
    have e : ∀ f g, r f g ↔ betRel r true false {s | f s = true} {s | g s = true} := by
      intro f g
      unfold betRel
      rw [← eq_bet, ← eq_bet]
    have h10 : StrictPart r (constAct S true) (constAct S false) := by
      have := q.nontrivial
      unfold StrictPart betRel at this
      rwa [bet_univ, bet_empty] at this
    have h2 : AxiomP2 r := by
      have key : ∀ (f g h : S → Bool) (A : Set S), r (splice f h Aᶜ) (splice g h Aᶜ) ↔
          betRel r true false ({s | f s = true} ∩ A) ({s | g s = true} ∩ A) := by
        intro f g h A
        rw [e, event_splice, event_splice, Set.sdiff_compl, Set.sdiff_compl, Set.union_comm,
          Set.union_comm _ ({s | g s = true} ∩ A)]
        exact (q.can (Set.disjoint_left.2 fun s hs hc => hc.2 hs.2)
          (Set.disjoint_left.2 fun s hs hc => hc.2 hs.2)).symm
      exact fun f g h h' A => by rw [key, key]
    refine ⟨⟨fun f g => ?_, fun f g h => ?_⟩, h2, fun f A hA x y => ?_, ?_, ⟨_, _, h10⟩, h10⟩
    · rw [e, e]
      exact q.tot _ _
    · rw [e, e, e]
      exact q.tr
    · have hc : ∀ x : Bool, {s | constAct S x s = true} = if x then Set.univ else ∅ := by
        intro x
        cases x <;> simp [constAct]
      have hup : r (splice f (constAct S true) A) (splice f (constAct S false) A) := by
        rw [e, event_splice, event_splice, hc, hc]
        refine q.mono ?_
        simp only [ite_true, Bool.false_eq_true, ite_false, Set.univ_inter, Set.empty_inter,
          Set.empty_union]
        exact Set.sdiff_subset.trans (by rw [Set.union_sdiff_self]; exact Set.subset_union_right)
      have hdown : ¬ r (splice f (constAct S false) A) (splice f (constAct S true) A) := by
        rw [e, event_splice, event_splice, hc, hc]
        simp only [ite_true, Bool.false_eq_true, ite_false, Set.univ_inter, Set.empty_inter]
        intro h0
        have h1 := (q.can (Set.empty_disjoint _) Set.disjoint_sdiff_right).2 h0
        refine hA fun g g' => ?_
        have key : ∀ g g' h : S → Bool, r (splice h g A) (splice h g' A) := by
          intro g g' h
          rw [e, event_splice, event_splice]
          refine q.add (q.tr (q.nonneg _ (Set.mem_univ _)) (q.tr h1
            (q.mono Set.inter_subset_right))) (q.refl _) ?_
          exact Set.disjoint_left.2 fun s hs hc => hc.2 hs.2
        exact ⟨key g g', key g' g⟩
      have hr : ∀ f, r f f := fun f => (e f f).2 (q.refl _)
      cases x <;> cases y
      · exact ⟨fun _ => hr _, fun _ => hr _⟩
      · exact ⟨fun h => (h10.2 h).elim, fun h => (hdown h).elim⟩
      · exact ⟨fun _ => hup, fun _ => h10.1⟩
      · exact ⟨fun _ => hr _, fun _ => hr _⟩
    · have key : ∀ x y : Bool, StrictPart r (constAct S x) (constAct S y) →
          x = true ∧ y = false := by
        intro x y hxy
        cases x <;> cases y
        · exact (hxy.2 hxy.1).elim
        · exact (h10.2 hxy.1).elim
        · exact ⟨rfl, rfl⟩
        · exact (hxy.2 hxy.1).elim
      intro A B x y z w hxy hzw
      obtain ⟨rfl, rfl⟩ := key x y hxy
      obtain ⟨rfl, rfl⟩ := key z w hzw
      exact Iff.rfl

/-- Without the convention `1 ≻ 0`, P1, P3 and P5 for two outcomes give only that one of the two
outcomes is better than the other. -/
theorem claim_11_7_two_outcomes_strict {r : (S → Bool) → (S → Bool) → Prop} (h1 : AxiomP1 r)
    (h3 : AxiomP3 r) (h5 : AxiomP5 r) :
    StrictPart r (constAct S true) (constAct S false) ∨
      StrictPart r (constAct S false) (constAct S true) := by
  by_contra hn
  have ht : r (constAct S true) (constAct S false) := by
    by_contra h0
    exact hn (Or.inr ⟨(h1.complete _ _).resolve_left h0, h0⟩)
  have hf : r (constAct S false) (constAct S true) := by
    by_contra h0
    exact hn (Or.inl ⟨ht, h0⟩)
  obtain ⟨f, g, hfg⟩ := h5
  -- every act is equivalent to the constant act `0`
  have key : ∀ A : Set S, r (bet true false A) (constAct S false) ∧
      r (constAct S false) (bet true false A) := by
    intro A
    have e : splice (constAct S false) (constAct S false) A = constAct S false := by
      funext s
      by_cases hs : s ∈ A
      · rw [splice_mem _ _ hs]
      · rw [splice_notMem _ _ hs]
    by_cases hA : IsNullEvent r A
    · have := hA (constAct S true) (constAct S false)
      have h4 := this.1 (constAct S false)
      have h5 := this.2 (constAct S false)
      rw [e] at h4 h5
      exact ⟨h4, h5⟩
    · have h4 := (h3 (constAct S false) A hA true false).1 ht
      have h5 := (h3 (constAct S false) A hA false true).1 hf
      rw [e] at h4 h5
      exact ⟨h4, h5⟩
  apply hfg.2
  rw [eq_bet f, eq_bet g]
  exact h1.trans _ _ _ (key _).1 (key _).2

/-- **P6 for two outcomes** (Gilboa, p. 159): for a qualitative probability, P6 on acts with two
outcomes is the condition `SmallChanges` on events. -/
theorem claim_11_7_two_outcomes_P6 {r : (S → Bool) → (S → Bool) → Prop}
    (q : IsQualitativeProb Set.univ (betRel r true false)) :
    AxiomP6 r ↔ SmallChanges (betRel r true false) := by
  constructor
  · exact fun h6 => (smallChanges_iff_smallAdditions q).2 (betRel_smallAdditions h6 _ _)
  · intro hs f g h hfg
    have e : ∀ f g, StrictPart r f g ↔
        StrictPart (betRel r true false) {s | f s = true} {s | g s = true} := by
      intro f g
      unfold StrictPart betRel
      rw [← eq_bet, ← eq_bet]
    obtain ⟨n, P, hP, hi⟩ := hs _ _ ((e f g).1 hfg)
    refine ⟨n, P, hP, fun i => ⟨?_, ?_⟩⟩
    · rw [e, event_splice, q.strict_iff]
      exact fun h0 => (hi i).2.2 (q.tr h0 (q.mono Set.subset_union_right))
    · rw [e, event_splice, q.strict_iff]
      refine fun h0 => (hi i).1.2 (q.tr (q.mono ?_) h0)
      rintro s (hs | hs)
      · exact Or.inr hs.2
      · exact Or.inl hs.1

/-- **Savage's theorem for two outcomes** (Gilboa, pp. 158-160): the relation on acts with outcomes
`1` and `0` satisfies P1-P6 and `1 ≻ 0` iff there is a non-atomic finitely additive probability `μ`
with `f ≿ g` iff `μ (f = 1) ≥ μ (g = 1)`; and then `μ` is unique. -/
theorem claim_11_7_savage_two_outcomes {r : (S → Bool) → (S → Bool) → Prop} :
    (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r ∧
      StrictPart r (constAct S true) (constAct S false)) ↔
      ∃! μ, IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
        ∀ f g, r f g ↔ μ {s | g s = true} ≤ μ {s | f s = true} := by
  have e : ∀ μ : Set S → ℝ, (∀ f g, r f g ↔ μ {s | g s = true} ≤ μ {s | f s = true}) ↔
      RepresentsEvents Set.univ (betRel r true false) μ := by
    intro μ
    have h0 : ∀ A : Set S, {s | bet true false A s = true} = A := by
      intro A
      ext s
      by_cases hs : s ∈ A
      · simp [bet_mem hs, hs]
      · simp [bet_notMem hs, hs]
    constructor
    · intro h A _ B _
      unfold betRel
      rw [h, h0, h0]
    · intro h f g
      rw [← h _ (Set.mem_univ _) _ (Set.mem_univ _)]
      unfold betRel
      rw [← eq_bet, ← eq_bet]
  simp only [e]
  rw [← claim_11_7_representation_iff, ← claim_11_7_two_outcomes]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h7⟩, (claim_11_7_two_outcomes_P6
      (claim_11_7_two_outcomes.1 ⟨h1, h2, h3, h4, h5, h7⟩)).1 h6⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h7⟩, hs⟩
    exact ⟨h1, h2, h3, h4, h5, (claim_11_7_two_outcomes_P6
      (claim_11_7_two_outcomes.1 ⟨h1, h2, h3, h4, h5, h7⟩)).2 hs, h7⟩

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# At most four states: every qualitative probability is represented

Gilboa, p. 159: de Finetti's conjecture, that a probability represents every qualitative
probability, is true if `S` has at most four elements. The book gives no proof.

`S` is cut into four events `E 0 ≿ E 1 ≿ E 2 ≿ E 3` with at most one state each. A subset `X` of
`{0, 1, 2, 3}` is coded by the number with binary digits `X`, so the relation becomes a table of
signs `cmpCode r E X Y` for `X, Y < 16`. By Cancellation the 40 pairs of disjoint subsets determine
the table. `search` runs through the possible signs of these pairs one after the other. It drops a
branch as soon as a listed instance of transitivity fails, and checks at the end that one of 99
listed weight vectors has exactly these signs. `search_eq_true` evaluates it in the kernel, and
`search_sound` transfers the outcome to every qualitative probability.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S : Type*} {r : Set S → Set S → Prop}

/-! ### The search -/

/-- The sign of a comparison of natural numbers: `2` for more, `1` for equal, `0` for less. -/
def natSign (x y : ℕ) : ℕ := if y < x then 2 else if x = y then 1 else 0

/-- The weight of a coded subset of `{0, 1, 2, 3}`. -/
def codeWeight (w : ℕ × ℕ × ℕ × ℕ) (X : ℕ) : ℕ :=
  (if X.testBit 0 then w.1 else 0) + (if X.testBit 1 then w.2.1 else 0) +
    (if X.testBit 2 then w.2.2.1 else 0) + if X.testBit 3 then w.2.2.2 else 0

/-- Transitivity for signs, in both directions. -/
def transSign (p q s : ℕ) : Bool :=
  (!(1 ≤ p && 1 ≤ q) || (if p = 2 || q = 2 then s = 2 else 1 ≤ s)) &&
    (!(p ≤ 1 && q ≤ 1) || (if p = 0 || q = 0 then s = 0 else s ≤ 1))

/-- Look up the sign of a pair in a table of signs of disjoint pairs, after cancelling the common
part; the larger code comes first in the table. -/
def signLookup (T : List ((ℕ × ℕ) × ℕ)) (X Y : ℕ) : Option ℕ :=
  let X' := X ^^^ (X &&& Y)
  let Y' := Y ^^^ (X &&& Y)
  if Y' ≤ X' then (T.find? fun e => e.1 == (X', Y')).map fun e => e.2
  else (T.find? fun e => e.1 == (Y', X')).map fun e => 2 - e.2

/-- An instance of transitivity holds in the table, or concerns pairs not yet in it. -/
def transOk (T : List ((ℕ × ℕ) × ℕ)) (t : ℕ × ℕ × ℕ) : Bool :=
  match signLookup T t.1 t.2.1, signLookup T t.2.1 t.2.2, signLookup T t.1 t.2.2 with
  | some p, some q, some s => transSign p q s
  | _, _, _ => true

/-- Search through all tables of signs. Each entry of the plan has a pair, the signs it may have,
and the instances of transitivity to test once its sign is known. -/
def search (W : List (ℕ × ℕ × ℕ × ℕ)) :
    List ((ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ)) → List ((ℕ × ℕ) × ℕ) → Bool
  | [], T => W.any fun w => T.all fun e =>
      natSign (codeWeight w e.1.1) (codeWeight w e.1.2) == e.2
  | (p, vals, ts) :: L, T => vals.all fun v =>
      !(ts.all fun t => transOk ((p, v) :: T) t) || search W L ((p, v) :: T)

/-- The 40 pairs of disjoint subsets, in the order of the search. -/
def searchPlan : List ((ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ)) :=
  [((2, 1), [0, 1], []),
    ((4, 2), [0, 1], []),
    ((8, 4), [0, 1], []),
    ((8, 0), [1, 2], []),
    ((1, 0), [0, 1, 2], []),
    ((2, 0), [0, 1, 2], [(0, 1, 2)]),
    ((4, 0), [0, 1, 2], [(0, 4, 8), (0, 2, 4)]),
    ((3, 0), [0, 1, 2], [(0, 1, 3)]),
    ((4, 1), [0, 1, 2], [(1, 2, 4)]),
    ((5, 0), [0, 1, 2], [(0, 1, 5)]),
    ((6, 0), [0, 1, 2], [(0, 2, 6)]),
    ((8, 1), [0, 1, 2], [(1, 4, 8)]),
    ((8, 2), [0, 1, 2], [(2, 4, 8)]),
    ((9, 0), [0, 1, 2], [(0, 1, 9)]),
    ((10, 0), [0, 1, 2], [(0, 2, 10)]),
    ((12, 0), [0, 1, 2], [(0, 4, 12)]),
    ((4, 3), [0, 1, 2], [(1, 3, 4)]),
    ((5, 2), [0, 1, 2], [(1, 2, 5)]),
    ((6, 1), [0, 1, 2], [(1, 2, 6)]),
    ((7, 0), [0, 1, 2], [(0, 1, 7)]),
    ((8, 3), [0, 1, 2], [(1, 3, 8)]),
    ((8, 5), [0, 1, 2], [(1, 5, 8)]),
    ((8, 6), [0, 1, 2], [(2, 6, 8)]),
    ((9, 2), [0, 1, 2], [(1, 2, 9)]),
    ((9, 4), [0, 1, 2], [(1, 4, 9)]),
    ((10, 1), [0, 1, 2], [(1, 6, 10), (1, 2, 10)]),
    ((10, 4), [0, 1, 2], [(2, 4, 10)]),
    ((11, 0), [0, 1, 2], [(0, 1, 11)]),
    ((12, 1), [0, 1, 2], [(1, 10, 12)]),
    ((12, 2), [0, 1, 2], [(2, 4, 12), (1, 2, 12)]),
    ((13, 0), [0, 1, 2], [(0, 1, 13)]),
    ((14, 0), [0, 1, 2], [(0, 2, 14)]),
    ((8, 7), [0, 1, 2], [(1, 7, 8)]),
    ((9, 6), [0, 1, 2], [(1, 6, 9), (5, 6, 9)]),
    ((10, 5), [0, 1, 2], [(5, 6, 10)]),
    ((11, 4), [0, 1, 2], [(1, 4, 11)]),
    ((12, 3), [0, 1, 2], [(3, 5, 12)]),
    ((13, 2), [0, 1, 2], [(1, 2, 13)]),
    ((14, 1), [0, 1, 2], [(1, 6, 14)]),
    ((15, 0), [2], [(0, 1, 15)])]

/-- One weight vector for each of the 99 tables of signs. -/
def searchWeights : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (2, 1, 0, 0), (1, 1, 1, 1), (2, 1, 1, 0),
    (2, 1, 1, 1), (2, 2, 1, 0), (3, 1, 1, 0), (2, 2, 1, 1), (3, 1, 1, 1), (3, 2, 1, 0),
    (2, 2, 2, 1), (3, 2, 1, 1), (3, 2, 2, 0), (4, 1, 1, 1), (4, 2, 1, 0), (3, 2, 2, 1),
    (3, 3, 1, 1), (4, 2, 1, 1), (3, 2, 2, 2), (3, 3, 2, 1), (4, 2, 2, 1), (4, 3, 1, 1),
    (4, 3, 2, 0), (5, 2, 1, 1), (3, 3, 2, 2), (4, 3, 2, 1), (5, 2, 2, 1), (5, 3, 1, 1),
    (4, 3, 2, 2), (4, 3, 3, 1), (4, 4, 2, 1), (5, 2, 2, 2), (5, 3, 2, 1), (6, 2, 2, 1),
    (6, 3, 1, 1), (4, 3, 3, 2), (5, 3, 2, 2), (5, 3, 3, 1), (5, 4, 2, 1), (6, 3, 2, 1),
    (4, 4, 3, 2), (5, 3, 3, 2), (5, 4, 2, 2), (5, 4, 3, 1), (6, 3, 2, 2), (6, 4, 2, 1),
    (7, 3, 2, 1), (5, 4, 3, 2), (6, 4, 3, 1), (7, 3, 2, 2), (7, 4, 2, 1), (5, 4, 3, 3),
    (5, 4, 4, 2), (6, 4, 3, 2), (6, 4, 4, 1), (6, 5, 2, 2), (6, 5, 3, 1), (7, 3, 3, 2),
    (7, 4, 2, 2), (8, 3, 2, 2), (8, 4, 2, 1), (6, 5, 3, 2), (7, 4, 3, 2), (7, 5, 3, 1),
    (6, 4, 4, 3), (6, 5, 4, 2), (7, 4, 4, 2), (7, 5, 3, 2), (7, 5, 4, 1), (8, 4, 3, 2),
    (8, 5, 2, 2), (6, 5, 4, 3), (7, 5, 3, 3), (7, 5, 4, 2), (7, 6, 3, 2), (9, 4, 3, 2),
    (7, 5, 4, 3), (7, 6, 4, 2), (8, 5, 4, 2), (8, 6, 3, 2), (8, 6, 4, 1), (9, 5, 3, 2),
    (10, 4, 3, 2), (7, 6, 5, 3), (8, 6, 4, 3), (8, 6, 5, 2), (8, 7, 4, 2), (9, 6, 4, 2),
    (10, 6, 3, 2), (9, 6, 5, 2), (8, 6, 5, 4), (9, 7, 4, 3), (10, 7, 4, 2), (9, 7, 5, 3),
    (10, 7, 6, 2), (10, 8, 4, 3), (10, 8, 6, 3)]

/-- The search succeeds: every table of signs that passes the tests comes from weights. -/
theorem search_eq_true : search searchWeights searchPlan [] = true := by decide +kernel

/-- A sign function that agrees with a table is found by `signLookup`. -/
theorem signLookup_sound {F : ℕ → ℕ → ℕ} (hF : ∀ X Y, F Y X = 2 - F X Y)
    (hc : ∀ X Y, F X Y = F (X ^^^ (X &&& Y)) (Y ^^^ (X &&& Y))) {T : List ((ℕ × ℕ) × ℕ)}
    (hT : ∀ e ∈ T, F e.1.1 e.1.2 = e.2) {X Y v : ℕ} (h : signLookup T X Y = some v) :
    F X Y = v := by
  unfold signLookup at h
  rw [hc]
  generalize X ^^^ (X &&& Y) = X' at h ⊢
  generalize Y ^^^ (X &&& Y) = Y' at h ⊢
  simp only at h
  split_ifs at h
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := hT e (List.mem_of_find?_eq_some he)
    have h2 : e.1 = (X', Y') := by simpa using List.find?_some he
    rwa [h2] at h1
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := hT e (List.mem_of_find?_eq_some he)
    have h2 : e.1 = (Y', X') := by simpa using List.find?_some he
    rw [h2] at h1
    rw [hF Y' X', h1]

/-- **Soundness of the search**: a transitive, antisymmetric and cancellative sign function with
allowed values agrees with one of the weight vectors on all listed pairs. -/
theorem search_sound {F : ℕ → ℕ → ℕ} (hF : ∀ X Y, F Y X = 2 - F X Y)
    (hc : ∀ X Y, F X Y = F (X ^^^ (X &&& Y)) (Y ^^^ (X &&& Y)))
    (ht : ∀ X Y Z, transSign (F X Y) (F Y Z) (F X Z) = true) {W : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ (L : List ((ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ))) (T : List ((ℕ × ℕ) × ℕ)),
      (∀ e ∈ T, F e.1.1 e.1.2 = e.2) → (∀ e ∈ L, F e.1.1 e.1.2 ∈ e.2.1) → search W L T = true →
      ∃ w ∈ W, (∀ e ∈ T, natSign (codeWeight w e.1.1) (codeWeight w e.1.2) = F e.1.1 e.1.2) ∧
        ∀ e ∈ L, natSign (codeWeight w e.1.1) (codeWeight w e.1.2) = F e.1.1 e.1.2 := by
  intro L
  induction L with
  | nil =>
    intro T hT _ hs
    obtain ⟨w, hw, hall⟩ := List.any_eq_true.1 hs
    refine ⟨w, hw, fun e he => ?_, by simp⟩
    rw [hT e he]
    simpa using List.all_eq_true.1 hall e he
  | cons a L ih =>
    obtain ⟨p, vals, ts⟩ := a
    intro T hT hL hs
    have hv : F p.1 p.2 ∈ vals := hL (p, vals, ts) (by simp)
    have h1 := List.all_eq_true.1 hs _ hv
    have hT' : ∀ e ∈ (p, F p.1 p.2) :: T, F e.1.1 e.1.2 = e.2 := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · exact hT e he
    have h2 : (ts.all fun t => transOk ((p, F p.1 p.2) :: T) t) = true := by
      rw [List.all_eq_true]
      intro t _
      unfold transOk
      split
      · rename_i u v s hu hv hs'
        rw [← signLookup_sound hF hc hT' hu, ← signLookup_sound hF hc hT' hv,
          ← signLookup_sound hF hc hT' hs']
        exact ht _ _ _
      · rfl
    rw [h2, Bool.not_true, Bool.false_or] at h1
    obtain ⟨w, hw, h3, h4⟩ := ih _ hT' (fun e he => hL e (by simp [he])) h1
    refine ⟨w, hw, fun e he => h3 e (by simp [he]), fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact h3 (p, F p.1 p.2) (by simp)
    · exact h4 e he

/-! ### Coding events -/

/-- The union of the events whose index is a binary digit of `X`. -/
def codeEvent (E : Fin 4 → Set S) (X : ℕ) : Set S := {s | ∃ i : Fin 4, X.testBit i ∧ s ∈ E i}

open Classical in
/-- The sign of a comparison: `2` for strictly more likely, `1` for equally likely, `0` for strictly
less likely. -/
noncomputable def cmpCode (r : Set S → Set S → Prop) (E : Fin 4 → Set S) (X Y : ℕ) : ℕ :=
  if r (codeEvent E X) (codeEvent E Y) then if r (codeEvent E Y) (codeEvent E X) then 1 else 2
  else 0

theorem cmpCode_swap (h : IsQualitativeProb Set.univ r) (E : Fin 4 → Set S) (X Y : ℕ) :
    cmpCode r E Y X = 2 - cmpCode r E X Y := by
  unfold cmpCode
  by_cases h1 : r (codeEvent E X) (codeEvent E Y) <;>
    by_cases h2 : r (codeEvent E Y) (codeEvent E X)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (h.of_not h1) h2

theorem codeEvent_cancel (E : Fin 4 → Set S) (hd : Pairwise (Function.onFun Disjoint E))
    (X Y : ℕ) : codeEvent E (X ^^^ (X &&& Y)) = codeEvent E X \ codeEvent E Y := by
  ext s
  simp only [codeEvent, Set.mem_ofPred_eq, Set.mem_sdiff, Nat.testBit_xor, Nat.testBit_and]
  constructor
  · rintro ⟨i, hi, hs⟩
    refine ⟨⟨i, by by_contra h0; simp [h0] at hi, hs⟩, ?_⟩
    rintro ⟨j, hj, hs'⟩
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) hs hs'
    subst hij
    simp [hj] at hi
  · rintro ⟨⟨i, hi, hs⟩, hn⟩
    refine ⟨i, ?_, hs⟩
    have : ¬ Y.testBit i := fun hj => hn ⟨i, hj, hs⟩
    simp [hi, this]

/-- Cancelling the common part does not change a comparison. -/
theorem sdiff_iff (h : IsQualitativeProb Set.univ r) (A B : Set S) :
    r (A \ B) (B \ A) ↔ r A B := by
  have h1 := h.can (A := A \ B) (B := B \ A) (C := A ∩ B)
    (Set.disjoint_left.2 fun x hx hy => hx.2 hy.2) (Set.disjoint_left.2 fun x hx hy => hx.2 hy.1)
  have e1 : A \ B ∪ A ∩ B = A := Set.sdiff_union_inter A B
  have e2 : B \ A ∪ A ∩ B = B := by
    rw [Set.inter_comm]
    exact Set.sdiff_union_inter B A
  rwa [e1, e2] at h1

theorem cmpCode_cancel (h : IsQualitativeProb Set.univ r) {E : Fin 4 → Set S}
    (hd : Pairwise (Function.onFun Disjoint E)) (X Y : ℕ) :
    cmpCode r E X Y = cmpCode r E (X ^^^ (X &&& Y)) (Y ^^^ (X &&& Y)) := by
  have h1 := codeEvent_cancel E hd X Y
  have h2 := codeEvent_cancel E hd Y X
  rw [Nat.and_comm] at h2
  have h3 := sdiff_iff h (codeEvent E X) (codeEvent E Y)
  have h4 := sdiff_iff h (codeEvent E Y) (codeEvent E X)
  unfold cmpCode
  rw [h1, h2]
  rw [propext h3, propext h4]

theorem cmpCode_trans (h : IsQualitativeProb Set.univ r) (E : Fin 4 → Set S) (X Y Z : ℕ) :
    transSign (cmpCode r E X Y) (cmpCode r E Y Z) (cmpCode r E X Z) = true := by
  unfold cmpCode
  generalize codeEvent E X = A
  generalize codeEvent E Y = B
  generalize codeEvent E Z = C
  have t1 : r A B → r B C → r A C := h.tr
  have t2 : r C B → r B A → r C A := h.tr
  have t3 : r B C → r C A → r B A := h.tr
  have t4 : r C A → r A B → r C B := h.tr
  have t5 : r A C → r C B → r A B := h.tr
  have t6 : r B A → r A C → r B C := h.tr
  have c1 := h.tot A B
  have c2 := h.tot B C
  have c3 := h.tot A C
  by_cases h1 : r A B <;> by_cases h2 : r B A <;> by_cases h3 : r B C <;> by_cases h4 : r C B <;>
    by_cases h5 : r A C <;> by_cases h6 : r C A <;> simp_all [transSign]

theorem codeWeight_cancel (w : ℕ × ℕ × ℕ × ℕ) (X Y : ℕ) :
    natSign (codeWeight w X) (codeWeight w Y) =
      natSign (codeWeight w (X ^^^ (X &&& Y))) (codeWeight w (Y ^^^ (X &&& Y))) := by
  have key : ∃ c, codeWeight w X = codeWeight w (X ^^^ (X &&& Y)) + c ∧
      codeWeight w Y = codeWeight w (Y ^^^ (X &&& Y)) + c := by
    refine ⟨codeWeight w (X &&& Y), ?_, ?_⟩ <;>
      (unfold codeWeight
       simp only [Nat.testBit_xor, Nat.testBit_and]
       cases X.testBit 0 <;> cases X.testBit 1 <;> cases X.testBit 2 <;> cases X.testBit 3 <;>
         cases Y.testBit 0 <;> cases Y.testBit 1 <;> cases Y.testBit 2 <;> cases Y.testBit 3 <;>
         simp <;> omega)
  obtain ⟨c, h1, h2⟩ := key
  rw [h1, h2]
  unfold natSign
  split_ifs <;> omega

/-- Every pair of codes below 16 reduces to a listed pair, to the reverse of one, or to `(0, 0)`. -/
theorem searchPlan_covers : ∀ X < 16, ∀ Y < 16,
    (X ^^^ (X &&& Y), Y ^^^ (X &&& Y)) ∈ searchPlan.map (fun e => e.1) ∨
      (Y ^^^ (X &&& Y), X ^^^ (X &&& Y)) ∈ searchPlan.map (fun e => e.1) ∨
      (X ^^^ (X &&& Y) = 0 ∧ Y ^^^ (X &&& Y) = 0) := by decide +kernel

/-- The signs allowed in the plan are all signs, except for the five comparisons known in
advance. -/
theorem searchPlan_values : ∀ e ∈ searchPlan, e.2.1 = [0, 1, 2] ∨
    (e.1 = (2, 1) ∨ e.1 = (4, 2) ∨ e.1 = (8, 4)) ∧ e.2.1 = [0, 1] ∨
    e.1 = (8, 0) ∧ e.2.1 = [1, 2] ∨ e.1 = (15, 0) ∧ e.2.1 = [2] := by decide +kernel

/-! ### Representation -/

/-- Four disjoint events in decreasing order of likelihood that cover `S`: there are weights that
order all unions of these events as the relation does. -/
theorem exists_weights (h : IsQualitativeProb Set.univ r) {E : Fin 4 → Set S}
    (hE : IsEventPartition E) (h1 : r (E 0) (E 1)) (h2 : r (E 1) (E 2)) (h3 : r (E 2) (E 3)) :
    ∃ w : ℕ × ℕ × ℕ × ℕ, ∀ X < 16, ∀ Y < 16,
      (r (codeEvent E X) (codeEvent E Y) ↔ codeWeight w Y ≤ codeWeight w X) := by
  have e0 : codeEvent E 0 = ∅ := by
    ext s
    simp [codeEvent]
  have e1 : codeEvent E 1 = E 0 := by
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have e2 : codeEvent E 2 = E 1 := by
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have e4 : codeEvent E 4 = E 2 := by
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have e8 : codeEvent E 8 = E 3 := by
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have e15 : codeEvent E 15 = Set.univ := by
    rw [← hE.iUnion_eq]
    ext s
    simp [codeEvent, Fin.exists_fin_succ, Nat.testBit]
  have hF := cmpCode_swap h E
  have hc := cmpCode_cancel h hE.disjoint
  have hval : ∀ e ∈ searchPlan, cmpCode r E e.1.1 e.1.2 ∈ e.2.1 := by
    intro e he
    have hle : ∀ X Y, r (codeEvent E Y) (codeEvent E X) → cmpCode r E X Y ∈ [0, 1] := by
      intro X Y hr
      unfold cmpCode
      simp only [hr, ite_true]
      split_ifs <;> simp
    rcases searchPlan_values e he with hv | ⟨hp, hv⟩ | ⟨hp, hv⟩ | ⟨hp, hv⟩
    · rw [hv]
      unfold cmpCode
      split_ifs <;> simp
    · rw [hv]
      rcases hp with hp | hp | hp <;> rw [hp]
      · exact hle _ _ (by rwa [e1, e2])
      · exact hle _ _ (by rwa [e2, e4])
      · exact hle _ _ (by rwa [e4, e8])
    · rw [hv, hp]
      unfold cmpCode
      have : r (codeEvent E 8) (codeEvent E 0) := by
        rw [e0]
        exact h.nonneg _ (Set.mem_univ _)
      simp only [this, ite_true]
      split_ifs <;> simp
    · rw [hv, hp]
      unfold cmpCode
      simp only [e0, e15, h.nontrivial.1, h.nontrivial.2, ite_true, ite_false, List.mem_singleton]
  obtain ⟨w, -, -, hw⟩ := search_sound hF hc (cmpCode_trans h E) searchPlan [] (by simp) hval
    search_eq_true
  refine ⟨w, fun X hX Y hY => ?_⟩
  have key : natSign (codeWeight w X) (codeWeight w Y) = cmpCode r E X Y := by
    rw [codeWeight_cancel, hc]
    rcases searchPlan_covers X hX Y hY with hp | hp | ⟨hp1, hp2⟩
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hp
      have := hw e he
      rwa [hee] at this
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hp
      have := hw e he
      rw [hee] at this
      dsimp only at this
      rw [hF, ← this]
      unfold natSign
      split_ifs <;> omega
    · rw [hp1, hp2]
      unfold cmpCode natSign
      simp [h.refl]
  unfold natSign cmpCode at key
  by_cases hr : r (codeEvent E X) (codeEvent E Y)
  · refine ⟨fun _ => ?_, fun _ => hr⟩
    simp only [hr, ite_true] at key
    split_ifs at key <;> omega
  · refine ⟨fun h0 => absurd h0 hr, fun h0 => ?_⟩
    simp only [hr, ite_false] at key
    split_ifs at key
    omega

/-- A set with at most four elements is cut into four events with at most one state each, in
decreasing order of likelihood. -/
theorem exists_sorted_cells (h : IsQualitativeProb Set.univ r) (hS : Nat.card S ≤ 4) [Finite S] :
    ∃ E : Fin 4 → Set S, IsEventPartition E ∧ (∀ i, (E i).Subsingleton) ∧
      r (E 0) (E 1) ∧ r (E 1) (E 2) ∧ r (E 2) (E 3) := by
  classical
  let g : S → Fin 4 := fun s => Fin.castLE hS (Finite.equivFin S s)
  have hg : Function.Injective g := fun s t hst =>
    (Finite.equivFin S).injective (Fin.castLE_injective hS hst)
  let F : Fin 4 → Set S := fun i => g ⁻¹' {i}
  let u : Fin 4 → ℕ := fun i => (Finset.univ.filter fun j => r (F i) (F j)).card
  have hu : ∀ i j, u j ≤ u i → r (F i) (F j) := by
    intro i j hle
    by_contra hn
    refine absurd hle (not_le.2 (Finset.card_lt_card ⟨fun k hk => ?_, fun hs => ?_⟩))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact h.tr (h.of_not hn) hk
    · have := hs (Finset.mem_filter.2 ⟨Finset.mem_univ j, h.refl _⟩)
      exact hn (Finset.mem_filter.1 this).2
  let σ : Equiv.Perm (Fin 4) := Tuple.sort fun i => OrderDual.toDual (u i)
  have hσ : ∀ i j, i ≤ j → r (F (σ i)) (F (σ j)) := fun i j hij =>
    hu _ _ (Tuple.monotone_sort (fun i => OrderDual.toDual (u i)) hij)
  refine ⟨fun i => F (σ i), ⟨fun i j hij => ?_, ?_⟩, fun i s hs t ht => hg (hs.trans ht.symm),
    hσ 0 1 (by decide), hσ 1 2 (by decide), hσ 2 3 (by decide)⟩
  · exact Set.disjoint_left.2 fun s hs ht => hij (σ.injective (hs.symm.trans ht))
  · exact Set.eq_univ_of_forall fun s => Set.mem_iUnion.2 ⟨σ.symm (g s), by simp [F]⟩

/-- **At most four states** (Gilboa, p. 159): if `S` has at most four elements, then every
qualitative probability on all its subsets is represented by a probability. -/
theorem claim_11_7_at_most_four_states [Finite S] (hS : Nat.card S ≤ 4)
    (h : IsQualitativeProb Set.univ r) :
    ∃ μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ := by
  classical
  obtain ⟨E, hE, hsub, h1, h2, h3⟩ := exists_sorted_cells h hS
  obtain ⟨w, hw⟩ := exists_weights h hE h1 h2 h3
  let v : Fin 4 → ℕ := ![w.1, w.2.1, w.2.2.1, w.2.2.2]
  let m : Set S → ℕ := fun A => ∑ i, if (E i ∩ A).Nonempty then v i else 0
  -- every event is a union of the four cells
  have hcode : ∀ A : Set S, ∃ X < 16, codeEvent E X = A ∧ codeWeight w X = m A := by
    intro A
    let b : Fin 4 → Bool := fun i => decide (E i ∩ A).Nonempty
    have hX : ∀ b : Fin 4 → Bool, ∃ X < 16, ∀ i : Fin 4, X.testBit i = b i := by decide +kernel
    obtain ⟨X, hX16, hXb⟩ := hX b
    refine ⟨X, hX16, ?_, ?_⟩
    · ext s
      simp only [codeEvent, Set.mem_ofPred_eq, hXb, b, decide_eq_true_eq]
      constructor
      · rintro ⟨i, ⟨t, ht, htA⟩, hs⟩
        rwa [hsub i hs ht]
      · intro hs
        have : s ∈ ⋃ i, E i := hE.iUnion_eq ▸ Set.mem_univ s
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
        exact ⟨i, ⟨s, hi, hs⟩, hi⟩
    · have t0 := hXb 0
      have t1 := hXb 1
      have t2 := hXb 2
      have t3 := hXb 3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at t0 t1 t2
      change X.testBit 3 = b 3 at t3
      unfold codeWeight
      rw [t0, t1, t2, t3]
      simp [m, v, b, Fin.sum_univ_four]
  have hrep : ∀ A B, r A B ↔ m B ≤ m A := by
    intro A B
    obtain ⟨X, hX, rfl, hXw⟩ := hcode A
    obtain ⟨Y, hY, rfl, hYw⟩ := hcode B
    rw [hw X hX Y hY, hXw, hYw]
  have hm0 : m ∅ = 0 := by simp [m]
  have hmpos : 0 < m Set.univ := by
    have := h.nontrivial.2
    rw [hrep, hm0] at this
    omega
  have hmr : (0 : ℝ) < m Set.univ := by exact_mod_cast hmpos
  refine ⟨fun A => m A / m Set.univ, ⟨fun A _ => by positivity, fun A _ B _ hd => ?_,
    div_self hmr.ne'⟩, fun A _ B _ => ?_⟩
  · have hadd : m (A ∪ B) = m A + m B := by
      simp only [m]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu : (E i ∩ (A ∪ B)).Nonempty ↔ (E i ∩ A).Nonempty ∨ (E i ∩ B).Nonempty := by
        rw [Set.inter_union_distrib_left, Set.union_nonempty]
      have hn : ¬ ((E i ∩ A).Nonempty ∧ (E i ∩ B).Nonempty) := by
        rintro ⟨⟨s, hs, hsA⟩, ⟨t, ht, htB⟩⟩
        exact Set.disjoint_left.1 hd hsA (hsub i ht hs ▸ htB)
      by_cases hA : (E i ∩ A).Nonempty <;> by_cases hB : (E i ∩ B).Nonempty
      · exact (hn ⟨hA, hB⟩).elim
      all_goals simp [hu, hA, hB]
    rw [hadd]
    push_cast
    rw [add_div]
  · rw [hrep, div_le_div_iff_of_pos_right hmr, Nat.cast_le]

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite sets of states: the exact condition, and the set of representing probabilities

Gilboa, p. 159. The book reports that Kraft, Pratt and Seidenberg (1959) have a necessary and
sufficient condition for a representing probability, without stating it, and that a representing
probability is typically not unique, since the representing probabilities are given by finitely many
inequalities.

* `claim_11_7_representability_condition`: the condition, in the form due to Scott (1964): in
  finitely many comparisons `A i ≿ B i` in which every state occurs equally often on both sides, all
  comparisons are equivalences.
* `claim_11_7_finitely_many_inequalities`: the representing probabilities, as vectors of state
  probabilities, are given by finitely many linear inequalities.
* `claim_11_7_not_unique`: with at least two states, if a relation without ties is represented by a
  probability then it is represented by more than one. So uniqueness needs an equality `μ A = μ B`
  for two different events. `claim_11_7_unique_example` has such a case.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S : Type*} {r : Set S → Set S → Prop}

/-! ### Probabilities on a finite set -/

open Classical in
/-- The set function that adds up state probabilities. -/
noncomputable def sumProb [Fintype S] (p : S → ℝ) (A : Set S) : ℝ := ∑ s, if s ∈ A then p s else 0

theorem sumProb_singleton [Fintype S] (p : S → ℝ) (s : S) : sumProb p {s} = p s := by
  classical
  unfold sumProb
  rw [Finset.sum_eq_single s]
  · simp
  · exact fun t _ hts => by simp [hts]
  · exact fun hs => (hs (Finset.mem_univ s)).elim

theorem sumProb_isFiniteProb [Fintype S] {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) :
    IsFiniteProb Set.univ (sumProb p) := by
  classical
  refine ⟨fun A _ => Finset.sum_nonneg fun s _ => ?_, fun A _ B _ hd => ?_, ?_⟩
  · split_ifs
    · exact h0 s
    · exact le_rfl
  · unfold sumProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hn : ¬ (s ∈ A ∧ s ∈ B) := fun h => Set.disjoint_left.1 hd h.1 h.2
    by_cases hA : s ∈ A <;> by_cases hB : s ∈ B
    · exact (hn ⟨hA, hB⟩).elim
    all_goals simp [hA, hB]
  · simpa [sumProb] using h1

/-- On a finite set a finitely additive probability adds up its state probabilities. -/
theorem IsFiniteProb.eq_sumProb [Fintype S] {μ : Set S → ℝ} (h : IsFiniteProb Set.univ μ)
    (A : Set S) : μ A = sumProb (fun s => μ {s}) A := by
  classical
  have h1 := h.biUnion isSetAlgebra_univ (Finset.univ.filter (· ∈ A)) (fun s => {s})
    (fun _ _ => Set.mem_univ _) fun i _ j _ hij => Set.disjoint_singleton.2 hij
  have h2 : (⋃ s ∈ Finset.univ.filter (· ∈ A), ({s} : Set S)) = A := by
    ext s
    simp
  rw [h2] at h1
  rw [h1, Finset.sum_filter]
  rfl

theorem IsFiniteProb.sum_singletons [Fintype S] {μ : Set S → ℝ} (h : IsFiniteProb Set.univ μ) :
    ∑ s, μ {s} = 1 := by
  have := h.eq_sumProb Set.univ
  rw [h.univ_eq] at this
  simpa [sumProb] using this.symm

/-! ### The condition of Kraft, Pratt, Seidenberg and Scott -/

/-- In every finite list of comparisons `A i ≿ B i` in which each state occurs equally often on both
sides, all comparisons are equivalences. -/
def BalancedCondition (r : Set S → Set S → Prop) : Prop :=
  ∀ (n : ℕ) (A B : Fin n → Set S),
    (∀ s, Nat.card {i // s ∈ A i} = Nat.card {i // s ∈ B i}) → (∀ i, r (A i) (B i)) →
      ∀ i, r (B i) (A i)

/-- The condition for lists with any finite set of indices. -/
theorem BalancedCondition.of_finite (h : BalancedCondition r) {J : Type*} [Finite J]
    (A B : J → Set S) (hc : ∀ s, Nat.card {j // s ∈ A j} = Nat.card {j // s ∈ B j})
    (hr : ∀ j, r (A j) (B j)) (j : J) : r (B j) (A j) := by
  let e := Finite.equivFin J
  have key : ∀ (C : J → Set S) (s : S), Nat.card {i // s ∈ C (e.symm i)} =
      Nat.card {j // s ∈ C j} := fun C s =>
    Nat.card_congr (e.symm.subtypeEquiv fun i => Iff.rfl)
  have := h (Nat.card J) (fun i => A (e.symm i)) (fun i => B (e.symm i))
    (fun s => by rw [key A s, key B s, hc s]) (fun i => hr _) (e j)
  simpa using this

theorem card_mem_eq_sum {J : Type*} [Fintype J] (A : J → Set S) (s : S)
    [∀ j, Decidable (s ∈ A j)] :
    (Nat.card {j // s ∈ A j} : ℝ) = ∑ j, if s ∈ A j then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- The condition is necessary. -/
theorem balancedCondition_of_represents [Finite S] {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (hr : RepresentsEvents Set.univ r μ) : BalancedCondition r := by
  classical
  cases nonempty_fintype S
  intro n A B hc hAB i
  have hs : ∀ C : Fin n → Set S, ∑ i, μ (C i) = ∑ s, (Nat.card {i // s ∈ C i} : ℝ) * μ {s} := by
    intro C
    rw [Finset.sum_congr rfl fun i _ => hμ.eq_sumProb (C i)]
    unfold sumProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [card_mem_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h1 : ∑ i, μ (A i) = ∑ i, μ (B i) := by
    rw [hs, hs]
    exact Finset.sum_congr rfl fun s _ => by rw [hc]
  have h2 : ∀ i ∈ Finset.univ, μ (B i) ≤ μ (A i) := fun i _ =>
    (hr _ (Set.mem_univ _) _ (Set.mem_univ _)).1 (hAB i)
  rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _)]
  exact ((Finset.sum_eq_sum_iff_of_le h2).1 h1.symm i (Finset.mem_univ i)).ge

/-- **The necessary and sufficient condition for finite `S`** (Gilboa, p. 159, crediting Kraft,
Pratt and Seidenberg; the form is Scott's): a relation on the subsets of a finite set is represented
by a probability iff it is complete, `A ≿ ∅` for all `A`, `S ≻ ∅`, and balanced lists of weak
comparisons contain only equivalences. Transitivity and Cancellation follow. -/
theorem claim_11_7_representability_condition [Finite S] :
    (∃ μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ) ↔
      CompleteRel r ∧ (∀ A, r A ∅) ∧ StrictPart r Set.univ ∅ ∧ BalancedCondition r := by
  classical
  cases nonempty_fintype S
  constructor
  · rintro ⟨μ, hμ, hr⟩
    have q := claim_11_7_conditions_necessary isSetAlgebra_univ hμ hr
    exact ⟨q.tot, fun A => q.nonneg A (Set.mem_univ _), q.nontrivial,
      balancedCondition_of_represents hμ hr⟩
  · rintro ⟨hc, h0, hS, hb⟩
    let ι := {x : Set S × Set S // r x.1 x.2}
    have : Fintype ι := Fintype.ofFinite ι
    let M : ι → S → ℚ := fun x s =>
      (if s ∈ x.1.1 then 1 else 0) - if s ∈ x.1.2 then 1 else 0
    obtain ⟨θ, hθ1, hθ2⟩ := (integer_marked ℝ M fun x => ¬ r x.1.2 x.1.1).2 (by
      rintro ⟨z, hz, x, hx, hzx⟩
      -- repeat the comparison `x` as often as its coefficient says
      let J := Σ x : ι, Fin (z x)
      have hcard : ∀ (C : ι → Set S) (s : S),
          (Nat.card {j : J // s ∈ C j.1} : ℚ) = ∑ x, (z x : ℚ) * if s ∈ C x then 1 else 0 := by
        intro C s
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole,
          Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hsx : s ∈ C x <;> simp [hsx]
      refine hx (hb.of_finite (fun j : J => j.1.1.1) (fun j : J => j.1.1.2) (fun s => ?_)
        (fun j => j.1.2) ⟨x, ⟨0, hzx⟩⟩)
      have h1 := hz s
      simp only [M, mul_sub, Finset.sum_sub_distrib] at h1
      have h2 := hcard (fun x => x.1.1) s
      have h3 := hcard (fun x => x.1.2) s
      have : (Nat.card {j : J // s ∈ j.1.1.1} : ℚ) = Nat.card {j : J // s ∈ j.1.1.2} := by
        rw [h2, h3]
        linarith
      exact_mod_cast this)
    have hdot : ∀ A B (h : r A B), (fun s => (M ⟨(A, B), h⟩ s : ℝ)) ⬝ᵥ θ =
        sumProb θ A - sumProb θ B := by
      intro A B h
      unfold sumProb dotProduct
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hA : s ∈ A <;> by_cases hB : s ∈ B <;> simp [M, hA, hB]
    have hstrict : ∀ A B, r A B → ¬ r B A → sumProb θ B < sumProb θ A := fun A B h1 h2 => by
      have := hθ2 ⟨(A, B), h1⟩ h2
      rw [hdot] at this
      linarith
    have hweak : ∀ A B, r A B → sumProb θ B ≤ sumProb θ A := fun A B h1 => by
      by_cases h2 : r B A
      · have := hθ1 ⟨(A, B), h1⟩ (not_not.2 h2)
        rw [hdot] at this
        linarith
      · exact (hstrict A B h1 h2).le
    have he : sumProb θ ∅ = 0 := by simp [sumProb]
    have hu : sumProb θ Set.univ = ∑ s, θ s := by simp [sumProb]
    have hθ0 : ∀ s, 0 ≤ θ s := fun s => by
      have := hweak {s} ∅ (h0 _)
      rw [he] at this
      simpa [sumProb] using this
    have hpos : 0 < ∑ s, θ s := by
      have := hstrict _ _ hS.1 hS.2
      rwa [he, hu] at this
    refine ⟨sumProb fun s => θ s / ∑ t, θ t, sumProb_isFiniteProb
      (fun s => div_nonneg (hθ0 s) hpos.le) (by rw [← Finset.sum_div, div_self hpos.ne']),
      fun A _ B _ => ?_⟩
    have hdiv : ∀ A, sumProb (fun s => θ s / ∑ t, θ t) A = sumProb θ A / ∑ t, θ t := by
      intro A
      unfold sumProb
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    rw [hdiv, hdiv, div_le_div_iff_of_pos_right hpos]
    refine ⟨hweak A B, fun hle => ?_⟩
    by_contra hn
    exact absurd hle (not_le.2 (hstrict B A ((hc A B).resolve_left hn) hn))

/-! ### The set of representing probabilities -/

/-- **Finitely many inequalities** (Gilboa, p. 159): on a finite set, the vectors of state
probabilities that represent a complete relation are the solutions of a finite system: `p s ≥ 0`,
`∑ p s = 1`, a weak inequality for every pair with `A ≿ B` and a strict one for every pair with
`A ≻ B`. -/
theorem claim_11_7_finitely_many_inequalities [Fintype S] (hc : CompleteRel r) (p : S → ℝ) :
    (IsFiniteProb Set.univ (sumProb p) ∧ RepresentsEvents Set.univ r (sumProb p)) ↔
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
        (∀ x : {x : Set S × Set S // r x.1 x.2}, sumProb p x.1.2 ≤ sumProb p x.1.1) ∧
          ∀ x : {x : Set S × Set S // StrictPart r x.1 x.2},
            sumProb p x.1.2 < sumProb p x.1.1 := by
  constructor
  · rintro ⟨h, hr⟩
    refine ⟨fun s => ?_, ?_, fun x => (hr _ (Set.mem_univ _) _ (Set.mem_univ _)).1 x.2,
      fun x => ((representsEvents_iff fun A _ B _ => hc A B).1 hr).2 _ (Set.mem_univ _) _
        (Set.mem_univ _) x.2⟩
    · have := h.nonneg {s} (Set.mem_univ _)
      rwa [sumProb_singleton] at this
    · simpa [sumProb] using h.univ_eq
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨sumProb_isFiniteProb h0 h1, (representsEvents_iff fun A _ B _ => hc A B).2
      ⟨fun A _ B _ h => h2 ⟨(A, B), h⟩, fun A _ B _ h => h3 ⟨(A, B), h⟩⟩⟩

/-- **A representing probability is typically not unique** (Gilboa, p. 159): on a finite set with at
least two states, if a probability represents a relation without indifference between different
events, then a different probability represents it too. Equivalently, the representation can be
unique only if the probability takes the same value at two different events. -/
theorem claim_11_7_not_unique [Finite S] [Nontrivial S] {μ : Set S → ℝ}
    (hμ : IsFiniteProb Set.univ μ) (hr : RepresentsEvents Set.univ r μ)
    (ht : ∀ A B, IndiffPart r A B → A = B) :
    ∃ ν, IsFiniteProb Set.univ ν ∧ RepresentsEvents Set.univ r ν ∧ ν ≠ μ := by
  classical
  cases nonempty_fintype S
  have q := claim_11_7_conditions_necessary isSetAlgebra_univ hμ hr
  -- the smallest positive difference
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ A B, μ A < μ B → μ A + δ ≤ μ B := by
    have hfin : (Set.range fun x : {x : Set S × Set S // μ x.1 < μ x.2} =>
      μ x.1.2 - μ x.1.1).Finite := Set.finite_range _
    rcases isEmpty_or_nonempty {x : Set S × Set S // μ x.1 < μ x.2} with he | hne
    · exact ⟨1, one_pos, fun A B hAB => (he.false ⟨(A, B), hAB⟩).elim⟩
    · obtain ⟨x, hx⟩ := Finite.exists_min fun x : {x : Set S × Set S // μ x.1 < μ x.2} =>
        μ x.1.2 - μ x.1.1
      exact ⟨μ x.1.2 - μ x.1.1, sub_pos.2 x.2, fun A B hAB => by linarith [hx ⟨(A, B), hAB⟩]⟩
  obtain ⟨s, t, hst⟩ := exists_pair_ne S
  have hs : 0 < μ {s} := by
    have h1 := hμ.nonneg {s} (Set.mem_univ _)
    refine lt_of_le_of_ne h1 fun h0 => Set.singleton_ne_empty s (ht _ _ ?_)
    have he := hμ.empty isSetAlgebra_univ
    exact ⟨(hr _ (Set.mem_univ _) _ (Set.mem_univ _)).2 (by linarith),
      (hr _ (Set.mem_univ _) _ (Set.mem_univ _)).2 (by linarith)⟩
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε > 0, ε ≤ μ {s} ∧ 2 * ε < δ :=
    ⟨min (μ {s}) (δ / 3), lt_min hs (by linarith), min_le_left _ _, by
      linarith [min_le_right (μ {s}) (δ / 3)]⟩
  -- move `ε` from `s` to `t`
  let d : Set S → ℝ := fun A => (if t ∈ A then ε else 0) - if s ∈ A then ε else 0
  have hd : ∀ A, |d A| ≤ ε := fun A => by
    simp only [d]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hν : IsFiniteProb Set.univ fun A => μ A + d A := by
    refine ⟨fun A _ => ?_, fun A _ B _ hdj => ?_, ?_⟩
    · have h0 := hμ.nonneg A (Set.mem_univ _)
      by_cases hsA : s ∈ A
      · have := hμ.mono isSetAlgebra_univ (Set.mem_univ {s}) (Set.mem_univ A)
          (Set.singleton_subset_iff.2 hsA)
        simp only [d, hsA, ite_true]
        split_ifs <;> linarith
      · simp only [d, hsA, ite_false]
        split_ifs <;> linarith
    · have h1 : ¬ (s ∈ A ∧ s ∈ B) := fun h => Set.disjoint_left.1 hdj h.1 h.2
      have h2 : ¬ (t ∈ A ∧ t ∈ B) := fun h => Set.disjoint_left.1 hdj h.1 h.2
      have h3 : d (A ∪ B) = d A + d B := by
        simp only [d, Set.mem_union]
        by_cases a1 : s ∈ A <;> by_cases a2 : s ∈ B <;> by_cases a3 : t ∈ A <;>
          by_cases a4 : t ∈ B <;> simp_all
      rw [h3, hμ.add A (Set.mem_univ _) B (Set.mem_univ _) hdj]
      ring
    · simp [d, hμ.univ_eq]
  refine ⟨_, hν, (representsEvents_iff q.complete).2 ?_, fun he => ?_⟩
  · have key : ∀ A B, StrictPart r A B → μ B + d B < μ A + d A := by
      intro A B hAB
      have h1 : μ B < μ A := not_le.1 fun hle =>
        hAB.2 ((hr _ (Set.mem_univ _) _ (Set.mem_univ _)).2 hle)
      have h2 := hδ B A h1
      have h3 := abs_le.1 (hd A)
      have h4 := abs_le.1 (hd B)
      linarith
    refine ⟨fun A _ B _ hAB => ?_, fun A _ B _ hAB => key A B hAB⟩
    by_cases hBA : r B A
    · rw [ht A B ⟨hAB, hBA⟩]
    · exact (key A B ⟨hAB, hBA⟩).le
  · have h1 := congrFun he {t}
    have h2 : d {t} = ε := by simp [d, hst]
    change μ {t} + d {t} = μ {t} at h1
    linarith

/-- The representing probability can be unique on a finite set, although it typically is not: two
equally likely states have only the probability with `1 / 2` for each. -/
theorem claim_11_7_unique_example :
    ∃! μ : Set (Fin 2) → ℝ, IsFiniteProb Set.univ μ ∧
      RepresentsEvents Set.univ (rankBy (sumProb fun _ : Fin 2 => 1 / 2)) μ := by
  have h0 : IsFiniteProb Set.univ (sumProb fun _ : Fin 2 => (1 / 2 : ℝ)) :=
    sumProb_isFiniteProb (fun _ => by norm_num) (by simp)
  refine ⟨_, ⟨h0, fun _ _ _ _ => Iff.rfl⟩, fun ν hν => ?_⟩
  have h1 : ν {0} = ν {1} := by
    have e : sumProb (fun _ : Fin 2 => (1 / 2 : ℝ)) {0} =
        sumProb (fun _ : Fin 2 => (1 / 2 : ℝ)) {1} := by
      rw [sumProb_singleton, sumProb_singleton]
    exact le_antisymm ((hν.2 _ (Set.mem_univ _) _ (Set.mem_univ _)).1 e.le)
      ((hν.2 _ (Set.mem_univ _) _ (Set.mem_univ _)).1 e.ge)
  have h2 := hν.1.sum_singletons
  rw [Fin.sum_univ_two] at h2
  have h3 : (fun s : Fin 2 => ν {s}) = fun _ => 1 / 2 := by
    funext s
    fin_cases s
    · change ν {0} = 1 / 2
      linarith
    · change ν {1} = 1 / 2
      linarith
  funext A
  rw [hν.1.eq_sumProb A, h3]

end Gilboa.QualitativeProbability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A condition on the relation that gives σ-additivity

Gilboa, Section 11.4.1, p. 153: one may add conditions that imply that the measure obtained is
σ-additive (Villegas, 1964). The condition is monotone continuity of the comparison of events: if
`A` is at least as likely as each event of an increasing sequence, it is at least as likely as their
union. For a non-atomic probability that represents the comparison it is necessary and sufficient.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology
open scoped unitInterval

variable {S : Type*} {𝒜 : Set (Set S)} {μ : Set S → ℝ} {r : Set S → Set S → Prop}

/-- Monotone continuity (Villegas): if `A` is at least as likely as every event of an increasing
sequence, then it is at least as likely as their union. -/
def MonotoneContinuity (𝒜 : Set (Set S)) (r : Set S → Set S → Prop) : Prop :=
  ∀ A ∈ 𝒜, ∀ B : ℕ → Set S, (∀ n, B n ∈ 𝒜) → Monotone B → (∀ n, r A (B n)) → r A (⋃ n, B n)

/-- **Monotone continuity is the condition for σ-additivity** (Gilboa, p. 153, after Villegas): on a
σ-algebra, a non-atomic probability that represents the comparison of events is σ-additive if and
only if the comparison is monotonely continuous. -/
theorem claim_11_4_monotone_continuity (hσ : IsSigmaAlgebra 𝒜) (h : IsFiniteProb 𝒜 μ)
    (hn : IsNonAtomic 𝒜 μ) (hr : RepresentsEvents 𝒜 r μ) :
    SigmaAdditive 𝒜 μ ↔ MonotoneContinuity 𝒜 r := by
  rw [claim_11_4_sigma_additivity_iff_continuity hσ h]
  constructor
  · intro hc A hA B hB hm hle
    exact (hr A hA _ (hσ.iUnion_mem B hB)).2
      (le_of_tendsto' (hc B hB hm) fun n => (hr A hA _ (hB n)).1 (hle n))
  · intro hM B hB hm
    have hU := hσ.iUnion_mem B hB
    have hmono : Monotone fun n => μ (B n) := fun m n hmn =>
      h.mono hσ.alg (hB m) (hB n) (hm hmn)
    have hle : ∀ n, μ (B n) ≤ μ (⋃ n, B n) := fun n =>
      h.mono hσ.alg (hB n) hU (Set.subset_iUnion B n)
    have hbdd : BddAbove (Set.range fun n => μ (B n)) := ⟨_, by
      rintro _ ⟨n, rfl⟩
      exact hle n⟩
    have hlim := tendsto_atTop_ciSup hmono hbdd
    have hL : ⨆ n, μ (B n) ≤ μ (⋃ n, B n) := ciSup_le hle
    rcases hL.eq_or_lt with he | hlt
    · rwa [he] at hlim
    · exfalso
      have h0 : 0 ≤ ⨆ n, μ (B n) := (h.nonneg _ (hB 0)).trans (le_ciSup hbdd 0)
      have hpos : 0 < μ (⋃ n, B n) := h0.trans_lt hlt
      obtain ⟨A, hA, -, hAe⟩ := hn _ hU hpos ((⨆ n, μ (B n)) / μ (⋃ n, B n))
        ⟨div_nonneg h0 hpos.le, (div_le_one hpos).2 hL⟩
      rw [div_mul_cancel₀ _ hpos.ne'] at hAe
      have h1 := hM A hA B hB hm fun n => (hr A hA _ (hB n)).2 (hAe ▸ le_ciSup hbdd n)
      have h2 := (hr A hA _ hU).1 h1
      linarith

/-- Lebesgue measure on the unit interval meets all the hypotheses, so the comparison of Borel sets
by their length is monotonely continuous. -/
theorem monotoneContinuity_lebesgue :
    MonotoneContinuity {A : Set I | MeasurableSet A} (rankBy (volume : Measure I).real) :=
  (claim_11_4_monotone_continuity isSigmaAlgebra_measurable (isFiniteProb_measure _)
    claim_11_4_lebesgue_nonAtomic fun _ _ _ _ => Iff.rfl).1 (sigmaAdditive_measure _)

end Gilboa.QualitativeProbability

set_option linter.style.longLine false
#print axioms Gilboa.QualitativeProbability.IsFiniteProb
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.mk
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.nonneg
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.add
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.univ_eq
#print axioms Gilboa.QualitativeProbability.SigmaAdditive
#print axioms Gilboa.QualitativeProbability.IsSigmaAlgebra
#print axioms Gilboa.QualitativeProbability.IsSigmaAlgebra.mk
#print axioms Gilboa.QualitativeProbability.IsSigmaAlgebra.alg
#print axioms Gilboa.QualitativeProbability.IsSigmaAlgebra.iUnion_mem
#print axioms Gilboa.QualitativeProbability.isSetAlgebra_univ
#print axioms Gilboa.QualitativeProbability.isSigmaAlgebra_univ
#print axioms Gilboa.QualitativeProbability.isSigmaAlgebra_measurable
#print axioms Gilboa.QualitativeProbability.isFiniteProb_measure
#print axioms Gilboa.QualitativeProbability.sigmaAdditive_measure
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.restrict
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.empty
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.sdiff_add_inter
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.sdiff
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.mono
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.compl
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.le_one
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.union_add_inter
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.union_le
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.biUnion
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.iUnion
#print axioms Gilboa.QualitativeProbability.claim_11_4_finite_additivity
#print axioms Gilboa.QualitativeProbability.claim_11_4_sigma_additivity_iff_continuity
#print axioms Gilboa.QualitativeProbability.isFiniteProb_iff_kreps
#print axioms Gilboa.QualitativeProbability.IsEventPartition
#print axioms Gilboa.QualitativeProbability.IsEventPartition.mk
#print axioms Gilboa.QualitativeProbability.IsEventPartition.disjoint
#print axioms Gilboa.QualitativeProbability.IsEventPartition.iUnion_eq
#print axioms Gilboa.QualitativeProbability.IsAtomEvent
#print axioms Gilboa.QualitativeProbability.HasNoAtoms
#print axioms Gilboa.QualitativeProbability.HasMiddleThirds
#print axioms Gilboa.QualitativeProbability.IsNonAtomic
#print axioms Gilboa.QualitativeProbability.HasSmallPartitions
#print axioms Gilboa.QualitativeProbability.claim_11_4_nonAtomic_thirds
#print axioms Gilboa.QualitativeProbability.claim_11_4_thirds_noAtoms
#print axioms Gilboa.QualitativeProbability.IsNonAtomic.exists_part
#print axioms Gilboa.QualitativeProbability.IsNonAtomic.exists_partition
#print axioms Gilboa.QualitativeProbability.IsNonAtomic.exists_uniform_partition
#print axioms Gilboa.QualitativeProbability.IsNonAtomic.smallPartitions
#print axioms Gilboa.QualitativeProbability.exists_seq_of_step
#print axioms Gilboa.QualitativeProbability.HasSmallPartitions.middleThirds
#print axioms Gilboa.QualitativeProbability.HasMiddleThirds.squeeze_step
#print axioms Gilboa.QualitativeProbability.HasMiddleThirds.nonAtomic
#print axioms Gilboa.QualitativeProbability.claim_11_4_thirds_iff_nonAtomic
#print axioms Gilboa.QualitativeProbability.claim_11_4_thirds_iff_nonAtomic_all_subsets
#print axioms Gilboa.QualitativeProbability.nonAtomic_iff_smallPartitions
#print axioms Gilboa.QualitativeProbability.HasNoAtoms.exists_small
#print axioms Gilboa.QualitativeProbability.HasNoAtoms.nonAtomic
#print axioms Gilboa.QualitativeProbability.claim_11_4_sigma_additive_coincide
#print axioms Gilboa.QualitativeProbability.ultraLim
#print axioms Gilboa.QualitativeProbability.tendsto_ultraLim
#print axioms Gilboa.QualitativeProbability.ultraLim_eq
#print axioms Gilboa.QualitativeProbability.countBelow
#print axioms Gilboa.QualitativeProbability.frequency
#print axioms Gilboa.QualitativeProbability.density
#print axioms Gilboa.QualitativeProbability.frequency_mem
#print axioms Gilboa.QualitativeProbability.tendsto_density
#print axioms Gilboa.QualitativeProbability.density_isFiniteProb
#print axioms Gilboa.QualitativeProbability.density_residue
#print axioms Gilboa.QualitativeProbability.density_periodic
#print axioms Gilboa.QualitativeProbability.residue_isEventPartition
#print axioms Gilboa.QualitativeProbability.density_isNonAtomic
#print axioms Gilboa.QualitativeProbability.IsNonAtomic.singleton
#print axioms Gilboa.QualitativeProbability.density_not_sigmaAdditive
#print axioms Gilboa.QualitativeProbability.exists_nonAtomic_of_injective
#print axioms Gilboa.QualitativeProbability.exists_nonAtomic_iff_infinite
#print axioms Gilboa.QualitativeProbability.periodicEvents
#print axioms Gilboa.QualitativeProbability.periodicEvents_isSetAlgebra
#print axioms Gilboa.QualitativeProbability.density_periodic_isFiniteProb
#print axioms Gilboa.QualitativeProbability.density_periodic_half
#print axioms Gilboa.QualitativeProbability.claim_11_4_thirds_not_nonAtomic
#print axioms Gilboa.QualitativeProbability.exists_ultrafilter_pos
#print axioms Gilboa.QualitativeProbability.lopsided
#print axioms Gilboa.QualitativeProbability.lopsided_isFiniteProb
#print axioms Gilboa.QualitativeProbability.claim_11_4_noAtoms_not_thirds
#print axioms Gilboa.QualitativeProbability.vitali_core
#print axioms Gilboa.QualitativeProbability.claim_11_4_vitali
#print axioms Gilboa.QualitativeProbability.claim_11_4_vitali_unit_interval
#print axioms Gilboa.QualitativeProbability.claim_11_4_lebesgue
#print axioms Gilboa.QualitativeProbability.boundedFns
#print axioms Gilboa.QualitativeProbability.boundedMeasurable
#print axioms Gilboa.QualitativeProbability.integrable_of_bounded
#print axioms Gilboa.QualitativeProbability.integralFunctional
#print axioms Gilboa.QualitativeProbability.nonnegCone
#print axioms Gilboa.QualitativeProbability.indicatorFn
#print axioms Gilboa.QualitativeProbability.claim_11_4_finitely_additive_extension
#print axioms Gilboa.QualitativeProbability.lebesgue_smallPartitions
#print axioms Gilboa.QualitativeProbability.claim_11_4_lebesgue_nonAtomic
#print axioms Gilboa.QualitativeProbability.extension_nullMeasurable
#print axioms Gilboa.QualitativeProbability.claim_11_4_lebesgue_extension
#print axioms Gilboa.QualitativeProbability.simpleInt
#print axioms Gilboa.QualitativeProbability.simpleInt_comp
#print axioms Gilboa.QualitativeProbability.simpleInt_const
#print axioms Gilboa.QualitativeProbability.simpleInt_add
#print axioms Gilboa.QualitativeProbability.simpleInt_mono
#print axioms Gilboa.QualitativeProbability.simpleInt_mul
#print axioms Gilboa.QualitativeProbability.IsBoundedFn
#print axioms Gilboa.QualitativeProbability.faIntegral
#print axioms Gilboa.QualitativeProbability.IsBoundedFn.of_finite
#print axioms Gilboa.QualitativeProbability.IsBoundedFn.add
#print axioms Gilboa.QualitativeProbability.IsBoundedFn.mul
#print axioms Gilboa.QualitativeProbability.range_add_finite
#print axioms Gilboa.QualitativeProbability.range_mul_finite
#print axioms Gilboa.QualitativeProbability.range_const_finite
#print axioms Gilboa.QualitativeProbability.faIntegral_between
#print axioms Gilboa.QualitativeProbability.faIntegral_eq_simpleInt
#print axioms Gilboa.QualitativeProbability.staircase
#print axioms Gilboa.QualitativeProbability.staircase_le
#print axioms Gilboa.QualitativeProbability.le_staircase
#print axioms Gilboa.QualitativeProbability.staircase_finite
#print axioms Gilboa.QualitativeProbability.faIntegral_staircase
#print axioms Gilboa.QualitativeProbability.eq_of_forall_abs_le
#print axioms Gilboa.QualitativeProbability.faIntegral_mono
#print axioms Gilboa.QualitativeProbability.faIntegral_const
#print axioms Gilboa.QualitativeProbability.faIntegral_add
#print axioms Gilboa.QualitativeProbability.faIntegral_mul
#print axioms Gilboa.QualitativeProbability.faIntegral_indicator
#print axioms Gilboa.QualitativeProbability.faIntegral_sub_le
#print axioms Gilboa.QualitativeProbability.claim_11_4_integral_agrees
#print axioms Gilboa.QualitativeProbability.density_finite
#print axioms Gilboa.QualitativeProbability.claim_11_4_fubini_fails
#print axioms Gilboa.QualitativeProbability.TruthAssignment
#print axioms Gilboa.QualitativeProbability.propositionEvent
#print axioms Gilboa.QualitativeProbability.describableEvents
#print axioms Gilboa.QualitativeProbability.finitelyDescribableEvents
#print axioms Gilboa.QualitativeProbability.claim_11_4_countable_combinations
#print axioms Gilboa.QualitativeProbability.finitelyDescribable_finite
#print axioms Gilboa.QualitativeProbability.claim_11_4_finite_combinations
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.mk
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.complete
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.trans
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.cancel
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.nonneg
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.nontrivial
#print axioms Gilboa.QualitativeProbability.RepresentsEvents
#print axioms Gilboa.QualitativeProbability.AlmostAgrees
#print axioms Gilboa.QualitativeProbability.rankBy
#print axioms Gilboa.QualitativeProbability.SmallAdditions
#print axioms Gilboa.QualitativeProbability.SmallChanges
#print axioms Gilboa.QualitativeProbability.IsFine
#print axioms Gilboa.QualitativeProbability.AlmostEquivalent
#print axioms Gilboa.QualitativeProbability.IsTight
#print axioms Gilboa.QualitativeProbability.claim_11_7_probability_gives_qualitative
#print axioms Gilboa.QualitativeProbability.claim_11_7_conditions_necessary
#print axioms Gilboa.QualitativeProbability.representsEvents_iff
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.tot
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.tr
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.refl
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.of_not
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.isPreference
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.strict_iff
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.can
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.mono
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.strict_add
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.add
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.sub
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.compl_iff
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.null_union
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.null_iUnion
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.not_null_univ
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.exists_gap
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.fine_of_smallAdditions
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.tight_of_smallAdditions
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.smallAdditions_of_fine_tight
#print axioms Gilboa.QualitativeProbability.IsQualitativeProb.claim_11_7_fine_and_tight
#print axioms Gilboa.QualitativeProbability.Packs
#print axioms Gilboa.QualitativeProbability.CoveredBy
#print axioms Gilboa.QualitativeProbability.Packs.of_succ
#print axioms Gilboa.QualitativeProbability.Packs.of_le
#print axioms Gilboa.QualitativeProbability.Packs.subset
#print axioms Gilboa.QualitativeProbability.Packs.union
#print axioms Gilboa.QualitativeProbability.CoveredBy.of_iUnion
#print axioms Gilboa.QualitativeProbability.Packs.ge_coveredBy
#print axioms Gilboa.QualitativeProbability.not_packs_of_coveredBy
#print axioms Gilboa.QualitativeProbability.exists_half
#print axioms Gilboa.QualitativeProbability.exists_halving_seq
#print axioms Gilboa.QualitativeProbability.packs_of_halving
#print axioms Gilboa.QualitativeProbability.exists_halving_lt
#print axioms Gilboa.QualitativeProbability.squeeze_step
#print axioms Gilboa.QualitativeProbability.exists_squeeze
#print axioms Gilboa.QualitativeProbability.exists_equiv_part
#print axioms Gilboa.QualitativeProbability.Packs.of_ge
#print axioms Gilboa.QualitativeProbability.Packs.remove
#print axioms Gilboa.QualitativeProbability.packs_union_le
#print axioms Gilboa.QualitativeProbability.packNumber
#print axioms Gilboa.QualitativeProbability.packs_bddAbove
#print axioms Gilboa.QualitativeProbability.le_packNumber
#print axioms Gilboa.QualitativeProbability.packNumber_add_le
#print axioms Gilboa.QualitativeProbability.packNumber_union_le
#print axioms Gilboa.QualitativeProbability.packNumber_mono
#print axioms Gilboa.QualitativeProbability.exists_almostAgrees
#print axioms Gilboa.QualitativeProbability.AlmostAgrees.pos
#print axioms Gilboa.QualitativeProbability.claim_11_7_strict_agreement
#print axioms Gilboa.QualitativeProbability.claim_11_7_almostAgrees_represents
#print axioms Gilboa.QualitativeProbability.AlmostAgrees.isNonAtomic
#print axioms Gilboa.QualitativeProbability.IsNonAtomic.eq_of_weakly_monotone
#print axioms Gilboa.QualitativeProbability.representsEvents_unique
#print axioms Gilboa.QualitativeProbability.smallChanges_of_represents
#print axioms Gilboa.QualitativeProbability.claim_11_7_representation
#print axioms Gilboa.QualitativeProbability.smallChanges_iff_smallAdditions
#print axioms Gilboa.QualitativeProbability.claim_11_7_representation_iff
#print axioms Gilboa.QualitativeProbability.exists_qualitativeProb_smallChanges
#print axioms Gilboa.QualitativeProbability.claim_11_7_infinite
#print axioms Gilboa.QualitativeProbability.claim_11_7_equivalent_halves
#print axioms Gilboa.QualitativeProbability.claim_11_7_equivalent_partition
#print axioms Gilboa.QualitativeProbability.claim_11_7_dyadic_partition
#print axioms Gilboa.QualitativeProbability.cellUnion
#print axioms Gilboa.QualitativeProbability.initialUnion
#print axioms Gilboa.QualitativeProbability.cellUnion_insert
#print axioms Gilboa.QualitativeProbability.disjoint_cellUnion
#print axioms Gilboa.QualitativeProbability.cellUnion_ge_of_card_le
#print axioms Gilboa.QualitativeProbability.claim_11_7_equal_unions
#print axioms Gilboa.QualitativeProbability.cellUnion_strict_of_card_lt
#print axioms Gilboa.QualitativeProbability.claim_11_7_cell_probability
#print axioms Gilboa.QualitativeProbability.initialUnion_zero
#print axioms Gilboa.QualitativeProbability.initialUnion_all
#print axioms Gilboa.QualitativeProbability.initialUnion_mono
#print axioms Gilboa.QualitativeProbability.card_initial
#print axioms Gilboa.QualitativeProbability.claim_11_7_bracket
#print axioms Gilboa.QualitativeProbability.bracket_lt
#print axioms Gilboa.QualitativeProbability.claim_11_7_bounds
#print axioms Gilboa.QualitativeProbability.claim_11_7_unique_value
#print axioms Gilboa.QualitativeProbability.claim_11_7_unique_almostAgrees
#print axioms Gilboa.QualitativeProbability.condProb
#print axioms Gilboa.QualitativeProbability.pointProb
#print axioms Gilboa.QualitativeProbability.condProb_isFiniteProb
#print axioms Gilboa.QualitativeProbability.condProb_isNonAtomic
#print axioms Gilboa.QualitativeProbability.pointProb_isFiniteProb
#print axioms Gilboa.QualitativeProbability.lexRank
#print axioms Gilboa.QualitativeProbability.not_lexRank
#print axioms Gilboa.QualitativeProbability.lexRank_isQualitativeProb
#print axioms Gilboa.QualitativeProbability.lexRank_unique_almostAgrees
#print axioms Gilboa.QualitativeProbability.lexRank_not_represented
#print axioms Gilboa.QualitativeProbability.lexRank_not_fine
#print axioms Gilboa.QualitativeProbability.claim_11_7_fine_not_tight
#print axioms Gilboa.QualitativeProbability.claim_11_7_tight_not_fine
#print axioms Gilboa.QualitativeProbability.claim_11_7_neither_fine_nor_tight
#print axioms Gilboa.QualitativeProbability.claim_11_7_fine_tight_independent
#print axioms Gilboa.QualitativeProbability.splice
#print axioms Gilboa.QualitativeProbability.constAct
#print axioms Gilboa.QualitativeProbability.CondPref
#print axioms Gilboa.QualitativeProbability.IsNullEvent
#print axioms Gilboa.QualitativeProbability.AxiomP1
#print axioms Gilboa.QualitativeProbability.AxiomP2
#print axioms Gilboa.QualitativeProbability.AxiomP3
#print axioms Gilboa.QualitativeProbability.AxiomP4
#print axioms Gilboa.QualitativeProbability.AxiomP5
#print axioms Gilboa.QualitativeProbability.AxiomP6
#print axioms Gilboa.QualitativeProbability.AxiomP7
#print axioms Gilboa.QualitativeProbability.splice_mem
#print axioms Gilboa.QualitativeProbability.splice_notMem
#print axioms Gilboa.QualitativeProbability.axiomP2_iff_sureThing
#print axioms Gilboa.QualitativeProbability.bet
#print axioms Gilboa.QualitativeProbability.betRel
#print axioms Gilboa.QualitativeProbability.bet_mem
#print axioms Gilboa.QualitativeProbability.bet_notMem
#print axioms Gilboa.QualitativeProbability.bet_univ
#print axioms Gilboa.QualitativeProbability.bet_empty
#print axioms Gilboa.QualitativeProbability.splice_bet_good
#print axioms Gilboa.QualitativeProbability.splice_bet_bad
#print axioms Gilboa.QualitativeProbability.betRel_cancel
#print axioms Gilboa.QualitativeProbability.betRel_isQualitativeProb
#print axioms Gilboa.QualitativeProbability.betRel_smallAdditions
#print axioms Gilboa.QualitativeProbability.claim_11_7_probability_from_bets
#print axioms Gilboa.QualitativeProbability.eq_bet
#print axioms Gilboa.QualitativeProbability.event_splice
#print axioms Gilboa.QualitativeProbability.claim_11_7_two_outcomes
#print axioms Gilboa.QualitativeProbability.claim_11_7_two_outcomes_strict
#print axioms Gilboa.QualitativeProbability.claim_11_7_two_outcomes_P6
#print axioms Gilboa.QualitativeProbability.claim_11_7_savage_two_outcomes
#print axioms Gilboa.QualitativeProbability.natSign
#print axioms Gilboa.QualitativeProbability.codeWeight
#print axioms Gilboa.QualitativeProbability.transSign
#print axioms Gilboa.QualitativeProbability.signLookup
#print axioms Gilboa.QualitativeProbability.transOk
#print axioms Gilboa.QualitativeProbability.search
#print axioms Gilboa.QualitativeProbability.searchPlan
#print axioms Gilboa.QualitativeProbability.searchWeights
#print axioms Gilboa.QualitativeProbability.search_eq_true
#print axioms Gilboa.QualitativeProbability.signLookup_sound
#print axioms Gilboa.QualitativeProbability.search_sound
#print axioms Gilboa.QualitativeProbability.codeEvent
#print axioms Gilboa.QualitativeProbability.cmpCode
#print axioms Gilboa.QualitativeProbability.cmpCode_swap
#print axioms Gilboa.QualitativeProbability.codeEvent_cancel
#print axioms Gilboa.QualitativeProbability.sdiff_iff
#print axioms Gilboa.QualitativeProbability.cmpCode_cancel
#print axioms Gilboa.QualitativeProbability.cmpCode_trans
#print axioms Gilboa.QualitativeProbability.codeWeight_cancel
#print axioms Gilboa.QualitativeProbability.searchPlan_covers
#print axioms Gilboa.QualitativeProbability.searchPlan_values
#print axioms Gilboa.QualitativeProbability.exists_weights
#print axioms Gilboa.QualitativeProbability.exists_sorted_cells
#print axioms Gilboa.QualitativeProbability.claim_11_7_at_most_four_states
#print axioms Gilboa.QualitativeProbability.fiveWeight
#print axioms Gilboa.QualitativeProbability.fiveScore
#print axioms Gilboa.QualitativeProbability.fiveRel
#print axioms Gilboa.QualitativeProbability.fiveRel_coe
#print axioms Gilboa.QualitativeProbability.fiveScore_injective
#print axioms Gilboa.QualitativeProbability.fiveScore_cancel
#print axioms Gilboa.QualitativeProbability.fiveRel_isQualitativeProb
#print axioms Gilboa.QualitativeProbability.claim_11_7_five_states
#print axioms Gilboa.QualitativeProbability.exists_not_represented
#print axioms Gilboa.QualitativeProbability.claim_11_7_deFinetti_conjecture
#print axioms Gilboa.QualitativeProbability.sumProb
#print axioms Gilboa.QualitativeProbability.sumProb_singleton
#print axioms Gilboa.QualitativeProbability.sumProb_isFiniteProb
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.eq_sumProb
#print axioms Gilboa.QualitativeProbability.IsFiniteProb.sum_singletons
#print axioms Gilboa.QualitativeProbability.BalancedCondition
#print axioms Gilboa.QualitativeProbability.BalancedCondition.of_finite
#print axioms Gilboa.QualitativeProbability.card_mem_eq_sum
#print axioms Gilboa.QualitativeProbability.balancedCondition_of_represents
#print axioms Gilboa.QualitativeProbability.claim_11_7_representability_condition
#print axioms Gilboa.QualitativeProbability.claim_11_7_finitely_many_inequalities
#print axioms Gilboa.QualitativeProbability.claim_11_7_not_unique
#print axioms Gilboa.QualitativeProbability.claim_11_7_unique_example
#print axioms Gilboa.QualitativeProbability.MonotoneContinuity
#print axioms Gilboa.QualitativeProbability.claim_11_4_monotone_continuity
#print axioms Gilboa.QualitativeProbability.monotoneContinuity_lebesgue
