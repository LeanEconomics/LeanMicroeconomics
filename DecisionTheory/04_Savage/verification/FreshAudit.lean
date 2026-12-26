import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Preorder.Finite
import GilboaQualitativeProbability.SavageAxioms
import GilboaQualitativeProbability.FiniteIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import GilboaLotteriesBets.Lotteries
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independence of irrelevant alternatives

Gilboa, Section 13.1.1, pp. 176-178: a small example on what counts as a violation of an axiom.

* `claim_13_1_second_best`: the choice of the second best alternative violates the independence of
  irrelevant alternatives (IIA).
* `claim_13_1_utility_IIA`: the maximisation of a utility satisfies IIA.
* `claim_13_1_richer`: every choice function is the maximisation of a utility, hence satisfies IIA,
  on a richer set of alternatives that records also the set from which the alternative is chosen.
-/

namespace Gilboa.Savage

variable {X : Type*}

/-- A choice function on nonempty finite sets (Gilboa, p. 176): nonempty subsets of them. -/
def IsChoice (C : Set X → Set X) : Prop :=
  ∀ A : Set X, A.Finite → A.Nonempty → C A ⊆ A ∧ (C A).Nonempty

/-- **IIA** (Gilboa, p. 176): if `x, y ∈ A ∩ B`, `y ∈ C(A)` and `x ∈ C(B)`, then `y ∈ C(B)`. -/
def AxiomIIA (C : Set X → Set X) : Prop :=
  ∀ (A B : Set X) (x y : X), x ∈ A ∩ B → y ∈ A ∩ B → y ∈ C A → x ∈ C B → y ∈ C B

/-- The alternatives in `A` with the highest utility. -/
def maximisers (u : X → ℝ) (A : Set X) : Set X := {x ∈ A | ∀ y ∈ A, u y ≤ u x}

/-- The second best alternatives: those with exactly one better one, or the only one. -/
def secondBest [LinearOrder X] (A : Set X) : Set X :=
  {x ∈ A | (∃ y ∈ A, x < y ∧ ∀ z ∈ A, x < z → z = y) ∨ A = {x}}

theorem secondBest_isChoice [LinearOrder X] : IsChoice (secondBest : Set X → Set X) := by
  intro A hA hne
  refine ⟨fun x hx => hx.1, ?_⟩
  obtain ⟨M, hM⟩ := hA.exists_maximal hne
  have hle : ∀ z ∈ A, z ≤ M := fun z hz => (le_total z M).elim id fun h => hM.2 hz h
  by_cases h : (A \ {M}).Nonempty
  · obtain ⟨N, hN⟩ := (hA.subset Set.sdiff_subset).exists_maximal h
    refine ⟨N, hN.1.1, Or.inl ⟨M, hM.1, (hle N hN.1.1).lt_of_ne hN.1.2, fun z hz hlt => ?_⟩⟩
    by_contra hzM
    exact absurd (hN.2 ⟨hz, hzM⟩ hlt.le) (not_le.2 hlt)
  · refine ⟨M, hM.1, Or.inr (Set.eq_singleton_iff_unique_mem.2 ⟨hM.1, fun z hz => ?_⟩)⟩
    by_contra hzM
    exact h ⟨z, hz, hzM⟩

/-- **Taking the second best violates IIA** (Gilboa, p. 177): if `c < b < a`, then `b` is chosen
from `{a, b, c}` and `c` from `{b, c}`. -/
theorem claim_13_1_second_best [LinearOrder X] {a b c : X} (hba : b < a) (hcb : c < b) :
    secondBest {a, b, c} = {b} ∧ secondBest {b, c} = {c} ∧
      ¬ AxiomIIA (secondBest : Set X → Set X) := by
  have hca := hcb.trans hba
  have h1 : secondBest {a, b, c} = {b} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      rcases hx with rfl | rfl | rfl
      · rcases h with ⟨y, hy, hlt, -⟩ | h
        · rcases hy with rfl | rfl | rfl
          exacts [(lt_irrefl _ hlt).elim, (hlt.asymm hba).elim, (hlt.asymm hca).elim]
        · have : b ∈ ({x} : Set X) := h ▸ Or.inr (Or.inl rfl)
          exact (hba.ne this).elim
      · rfl
      · rcases h with ⟨y, -, -, hy⟩ | h
        · exact (hba.ne ((hy b (Or.inr (Or.inl rfl)) hcb).trans
            (hy a (Or.inl rfl) hca).symm)).elim
        · have : b ∈ ({x} : Set X) := h ▸ Or.inr (Or.inl rfl)
          exact (hcb.ne' this).elim
    · rintro rfl
      refine ⟨Or.inr (Or.inl rfl), Or.inl ⟨a, Or.inl rfl, hba, ?_⟩⟩
      rintro z (rfl | rfl | rfl) hz
      exacts [rfl, (lt_irrefl _ hz).elim, (hz.asymm hcb).elim]
  have h2 : secondBest {b, c} = {c} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      rcases hx with rfl | rfl
      · rcases h with ⟨y, hy, hlt, -⟩ | h
        · rcases hy with rfl | rfl
          exacts [(lt_irrefl _ hlt).elim, (hlt.asymm hcb).elim]
        · have : c ∈ ({x} : Set X) := h ▸ Or.inr rfl
          exact (hcb.ne this).elim
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, Or.inl ⟨b, Or.inl rfl, hcb, ?_⟩⟩
      rintro z (rfl | rfl) hz
      exacts [rfl, (lt_irrefl _ hz).elim]
  refine ⟨h1, h2, fun h => ?_⟩
  have := h {a, b, c} {b, c} c b ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩
    ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩ (by rw [h1]; rfl) (by rw [h2]; rfl)
  rw [h2] at this
  exact hcb.ne' this

/-- **Utility maximisation satisfies IIA** (Gilboa, p. 178). -/
theorem claim_13_1_utility_IIA (u : X → ℝ) : AxiomIIA (maximisers u) :=
  fun _ _ x _ hx hy hyA hxB => ⟨hy.2, fun z hz => (hxB.2 z hz).trans (hyA.2 x hx.1)⟩

theorem maximisers_isChoice (u : X → ℝ) : IsChoice (maximisers u) := by
  intro A hA hne
  refine ⟨fun x hx => hx.1, ?_⟩
  obtain ⟨M, hM⟩ := (hA.image u).exists_maximal (hne.image u)
  obtain ⟨x, hx, rfl⟩ := hM.1
  exact ⟨x, hx, fun y hy => (le_total (u y) (u x)).elim id fun h => hM.2 ⟨y, hy, rfl⟩ h⟩

/-- **A richer set of alternatives restores IIA** (Gilboa, pp. 177-178): for every choice function
there is a utility on pairs, of an alternative and the set from which it is taken, such that the
chosen alternatives are those that maximise the utility. The choice between pairs satisfies IIA. -/
theorem claim_13_1_richer {C : Set X → Set X} (hC : IsChoice C) : ∃ u : X × Set X → ℝ,
    (∀ A : Set X, A.Finite → A.Nonempty →
      ∀ x, x ∈ C A ↔ (x, A) ∈ maximisers u ((fun y => (y, A)) '' A)) ∧ AxiomIIA (maximisers u) := by
  classical
  refine ⟨fun p => if p.1 ∈ C p.2 then 1 else 0, fun A hA hne x => ⟨fun hx => ?_, ?_⟩,
    claim_13_1_utility_IIA _⟩
  · refine ⟨⟨x, (hC A hA hne).1 hx, rfl⟩, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    simp only [hx, ↓reduceIte]
    split_ifs <;> norm_num
  · rintro ⟨-, h⟩
    obtain ⟨y, hy⟩ := (hC A hA hne).2
    have := h (y, A) ⟨y, (hC A hA hne).1 hy, rfl⟩
    by_contra hx
    simp only [hy, hx, ↓reduceIte] at this
    exact absurd this (not_le.2 one_pos)

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Integrals over events

Tools for Gilboa, Sections 11.3-11.5: finitely additive probabilities on all subsets of `S`, and the
integral of a bounded function over an event, `evInt μ k A`. The integral is additive in the event,
so the expected utility of the spliced act `f_A^g` splits into a part on `A` and a part off `A`.
The integral itself is `faIntegral` from the project on qualitative probability.

`faIntegral_comp` is the change of variables: the integral of `u ∘ f` depends only on the
distribution of `f`.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability

variable {S X : Type*} {μ : Set S → ℝ}

/-! ### Probabilities on all subsets -/

theorem prob_nonneg (h : IsFiniteProb Set.univ μ) (A : Set S) : 0 ≤ μ A := h.nonneg A trivial

theorem prob_empty (h : IsFiniteProb Set.univ μ) : μ ∅ = 0 := h.empty isSetAlgebra_univ

theorem prob_mono (h : IsFiniteProb Set.univ μ) {A B : Set S} (hs : A ⊆ B) : μ A ≤ μ B :=
  h.mono isSetAlgebra_univ trivial trivial hs

theorem prob_le_one (h : IsFiniteProb Set.univ μ) (A : Set S) : μ A ≤ 1 :=
  h.le_one isSetAlgebra_univ trivial

theorem prob_add (h : IsFiniteProb Set.univ μ) {A B : Set S} (hd : Disjoint A B) :
    μ (A ∪ B) = μ A + μ B := h.add A trivial B trivial hd

theorem prob_compl (h : IsFiniteProb Set.univ μ) (A : Set S) : μ Aᶜ = 1 - μ A :=
  h.compl isSetAlgebra_univ trivial

theorem prob_split (h : IsFiniteProb Set.univ μ) (A B : Set S) : μ (A \ B) + μ (A ∩ B) = μ A :=
  h.sdiff_add_inter isSetAlgebra_univ trivial trivial

theorem prob_part (hn : IsNonAtomic Set.univ μ) (h : IsFiniteProb Set.univ μ) (A : Set S) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ μ A) : ∃ B ⊆ A, μ B = t := by
  obtain ⟨B, -, hB, he⟩ := hn.exists_part h isSetAlgebra_univ (A := A) trivial h0 h1
  exact ⟨B, hB, he⟩

/-- A finite partition splits the probability of an event. -/
theorem prob_partition (h : IsFiniteProb Set.univ μ) {n : ℕ} {P : Fin n → Set S}
    (hP : IsEventPartition P) (A : Set S) : ∑ i, μ (A ∩ P i) = μ A := by
  rw [← h.iUnion isSetAlgebra_univ (fun i => A ∩ P i) (fun _ => trivial) fun i j hij =>
    (hP.disjoint hij).mono Set.inter_subset_right Set.inter_subset_right, ← Set.inter_iUnion,
    hP.iUnion_eq, Set.inter_univ]

/-- An event of positive probability has a part of positive probability in some cell. -/
theorem exists_cell_pos (h : IsFiniteProb Set.univ μ) {n : ℕ} {P : Fin n → Set S}
    (hP : IsEventPartition P) {A : Set S} (hA : 0 < μ A) : ∃ i, 0 < μ (A ∩ P i) := by
  by_contra hc
  simp only [not_exists, not_lt] at hc
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hc i
  rw [prob_partition h hP] at this
  linarith

/-! ### Integrals over events -/

/-- The integral of `k` over the event `A`. -/
noncomputable def evInt (μ : Set S → ℝ) (k : S → ℝ) (A : Set S) : ℝ :=
  faIntegral μ (A.indicator k)

theorem bounded_indicator {k : S → ℝ} (hk : IsBoundedFn k) (A : Set S) :
    IsBoundedFn (A.indicator k) := by
  obtain ⟨C, hC⟩ := hk
  refine ⟨C, fun s => ?_⟩
  by_cases hs : s ∈ A
  · rw [Set.indicator_of_mem hs]
    exact hC s
  · rw [Set.indicator_of_notMem hs, abs_zero]
    exact (abs_nonneg _).trans (hC s)

theorem evInt_univ (μ : Set S → ℝ) (k : S → ℝ) : evInt μ k Set.univ = faIntegral μ k := by
  unfold evInt
  rw [Set.indicator_univ]

theorem evInt_union (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) {A B : Set S}
    (hd : Disjoint A B) : evInt μ k (A ∪ B) = evInt μ k A + evInt μ k B := by
  unfold evInt
  rw [Set.indicator_union_of_disjoint hd]
  exact faIntegral_add h (bounded_indicator hk A) (bounded_indicator hk B)

theorem evInt_compl (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) (A : Set S) :
    evInt μ k Aᶜ + evInt μ k A = faIntegral μ k := by
  rw [← evInt_union h hk (disjoint_compl_left (a := A)), Set.compl_union_self, evInt_univ]

theorem evInt_congr {k l : S → ℝ} {A : Set S} (hkl : ∀ s ∈ A, k s = l s) :
    evInt μ k A = evInt μ l A := by
  unfold evInt
  rw [Set.indicator_congr hkl]

theorem evInt_const (h : IsFiniteProb Set.univ μ) (c : ℝ) (A : Set S) :
    evInt μ (fun _ => c) A = c * μ A := by
  classical
  have hb : IsBoundedFn fun s => if s ∈ A then (1 : ℝ) else 0 :=
    ⟨1, fun s => by by_cases hs : s ∈ A <;> simp [hs]⟩
  rw [← faIntegral_indicator h A, ← faIntegral_mul h hb]
  unfold evInt
  congr 1
  funext s
  by_cases hs : s ∈ A <;> simp [hs]

theorem evInt_empty (h : IsFiniteProb Set.univ μ) (k : S → ℝ) : evInt μ k ∅ = 0 := by
  unfold evInt
  rw [Set.indicator_empty]
  exact faIntegral_const h 0

theorem evInt_mono (h : IsFiniteProb Set.univ μ) {k l : S → ℝ} (hk : IsBoundedFn k)
    (hl : IsBoundedFn l) {A : Set S} (hkl : ∀ s ∈ A, k s ≤ l s) : evInt μ k A ≤ evInt μ l A := by
  refine faIntegral_mono h (bounded_indicator hk A) (bounded_indicator hl A) fun s => ?_
  by_cases hs : s ∈ A
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    exact hkl s hs
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]

theorem bounded_const (c : ℝ) : IsBoundedFn fun _ : S => c := ⟨|c|, fun _ => le_rfl⟩

theorem evInt_le (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) {A : Set S} {c : ℝ}
    (hc : ∀ s ∈ A, k s ≤ c) : evInt μ k A ≤ c * μ A := by
  rw [← evInt_const h]
  exact evInt_mono h hk (bounded_const c) hc

theorem le_evInt (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) {A : Set S} {c : ℝ}
    (hc : ∀ s ∈ A, c ≤ k s) : c * μ A ≤ evInt μ k A := by
  rw [← evInt_const h]
  exact evInt_mono h (bounded_const c) hk hc

theorem abs_evInt_le (h : IsFiniteProb Set.univ μ) {k : S → ℝ} {C : ℝ} (hC : ∀ s, |k s| ≤ C)
    (A : Set S) : |evInt μ k A| ≤ C * μ A := by
  have h1 := evInt_le h ⟨C, hC⟩ (A := A) fun s _ => (abs_le.1 (hC s)).2
  have h2 := le_evInt h ⟨C, hC⟩ (A := A) fun s _ => (abs_le.1 (hC s)).1
  rw [abs_le]
  constructor <;> linarith

theorem evInt_null (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) {A : Set S}
    (hA : μ A = 0) : evInt μ k A = 0 := by
  obtain ⟨C, hC⟩ := hk
  have := abs_evInt_le h hC A
  rw [hA, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- The integral over an event is the sum of the integrals over the level sets of a function with
finitely many values. -/
theorem evInt_fibers (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) {T : Type*}
    (v : S → T) (A : Set S) (F : Finset T) :
    evInt μ k (A ∩ v ⁻¹' F) = ∑ t ∈ F, evInt μ k (A ∩ v ⁻¹' {t}) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [evInt_empty h]
  | insert a F ha ih =>
    have e : A ∩ v ⁻¹' (insert a F : Finset T) = (A ∩ v ⁻¹' {a}) ∪ (A ∩ v ⁻¹' F) := by
      ext s
      simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_preimage, Set.mem_insert_iff,
        Set.mem_union, Set.mem_singleton_iff]
      tauto
    rw [e, evInt_union h hk, ih, Finset.sum_insert ha]
    refine Set.disjoint_left.2 fun s hs ht => ha ?_
    have h1 : v s = a := hs.2
    exact Finset.mem_coe.1 (h1 ▸ ht.2)

/-- The integral over the cells of a finite partition. -/
theorem evInt_partition (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) {n : ℕ}
    {P : Fin n → Set S} (hP : IsEventPartition P) : ∑ i, evInt μ k (P i) = faIntegral μ k := by
  classical
  have key : ∀ F : Finset (Fin n), evInt μ k (⋃ i ∈ F, P i) = ∑ i ∈ F, evInt μ k (P i) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [evInt_empty h]
    | insert a F ha ih =>
      rw [Finset.set_biUnion_insert, evInt_union h hk, ih, Finset.sum_insert ha]
      rw [Set.disjoint_iUnion₂_right]
      exact fun i hi => hP.disjoint fun h0 => ha (h0 ▸ hi)
  have := key Finset.univ
  simp only [Finset.mem_univ, Set.iUnion_true, hP.iUnion_eq, evInt_univ] at this
  exact this.symm

/-! ### Spliced functions -/

/-- **The integral of a spliced act** splits into the parts on and off the event. -/
theorem faIntegral_splice (h : IsFiniteProb Set.univ μ) (u : X → ℝ) {f g : S → X}
    (hf : IsBoundedFn fun s => u (f s)) (hg : IsBoundedFn fun s => u (g s)) (A : Set S) :
    faIntegral μ (fun s => u (splice f g A s)) =
      evInt μ (fun s => u (f s)) Aᶜ + evInt μ (fun s => u (g s)) A := by
  have hb : IsBoundedFn fun s => u (splice f g A s) := by
    obtain ⟨C, hC⟩ := hf
    obtain ⟨D, hD⟩ := hg
    refine ⟨max C D, fun s => ?_⟩
    by_cases hs : s ∈ A
    · simp only [splice_mem f g hs]
      exact (hD s).trans (le_max_right _ _)
    · simp only [splice_notMem f g hs]
      exact (hC s).trans (le_max_left _ _)
  rw [← evInt_compl h hb A]
  congr 1
  · exact evInt_congr fun s hs => by rw [splice_notMem f g hs]
  · exact evInt_congr fun s hs => by rw [splice_mem f g hs]

theorem bounded_splice {u : X → ℝ} {f g : S → X} (hf : IsBoundedFn fun s => u (f s))
    (hg : IsBoundedFn fun s => u (g s)) (A : Set S) :
    IsBoundedFn fun s => u (splice f g A s) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨max C D, fun s => ?_⟩
  by_cases hs : s ∈ A
  · simp only [splice_mem f g hs]
    exact (hD s).trans (le_max_right _ _)
  · simp only [splice_notMem f g hs]
    exact (hC s).trans (le_max_left _ _)

/-- An act with finitely many values has a bounded utility, whatever the utility function. -/
theorem bounded_of_finite_range (u : X → ℝ) {f : S → X} (hf : (Set.range f).Finite) :
    IsBoundedFn fun s => u (f s) :=
  IsBoundedFn.of_finite ((hf.image u).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨f s, ⟨s, rfl⟩, rfl⟩))

theorem finite_range_splice {f g : S → X} (hf : (Set.range f).Finite) (hg : (Set.range g).Finite)
    (A : Set S) : (Set.range (splice f g A)).Finite :=
  (hf.union hg).subset (by
    rintro _ ⟨s, rfl⟩
    by_cases hs : s ∈ A
    · rw [splice_mem f g hs]
      exact Or.inr ⟨s, rfl⟩
    · rw [splice_notMem f g hs]
      exact Or.inl ⟨s, rfl⟩)

theorem finite_range_const (x : X) : (Set.range (constAct S x)).Finite :=
  (Set.finite_singleton x).subset (by
    rintro _ ⟨_, rfl⟩
    rfl)

theorem finite_range_bet (x y : X) (A : Set S) : (Set.range (bet x y A)).Finite :=
  finite_range_splice (finite_range_const y) (finite_range_const x) A

/-- The integral of the utility of a bet. -/
theorem faIntegral_bet (h : IsFiniteProb Set.univ μ) (u : X → ℝ) (x y : X) (A : Set S) :
    faIntegral μ (fun s => u (bet x y A s)) = u y + (u x - u y) * μ A := by
  refine (faIntegral_splice h u (bounded_of_finite_range u (finite_range_const y))
    (bounded_of_finite_range u (finite_range_const x)) A).trans ?_
  have h1 : evInt μ (fun s => u (constAct S y s)) Aᶜ = u y * μ Aᶜ := evInt_const h (u y) Aᶜ
  have h2 : evInt μ (fun s => u (constAct S x s)) A = u x * μ A := evInt_const h (u x) A
  rw [h1, h2, prob_compl h]
  ring

/-- The integral of the utility of a bet over an event. -/
theorem evInt_bet (h : IsFiniteProb Set.univ μ) (u : X → ℝ) (x y : X) (A E : Set S) :
    evInt μ (fun s => u (bet x y E s)) A = u y * μ A + (u x - u y) * μ (A ∩ E) := by
  have hb := bounded_of_finite_range u (finite_range_bet x y E)
  have h0 := evInt_union h hb (A := A \ E) (B := A ∩ E)
    (Set.disjoint_left.2 fun s hs hs' => hs.2 hs'.2)
  rw [Set.sdiff_union_inter] at h0
  have h1 : evInt μ (fun s => u (bet x y E s)) (A \ E) = u y * μ (A \ E) := by
    rw [← evInt_const h]
    exact evInt_congr fun s hs => by rw [bet_notMem hs.2]
  have h2 : evInt μ (fun s => u (bet x y E s)) (A ∩ E) = u x * μ (A ∩ E) := by
    rw [← evInt_const h]
    exact evInt_congr fun s hs => by rw [bet_mem hs.2]
  rw [h0, h1, h2, ← prob_split h A E]
  ring

/-! ### Change of variables and change of the probability -/

/-- **Change of variables**: the integral of `u ∘ f` is the integral of `u` for the distribution of
`f`. -/
theorem faIntegral_comp (h : IsFiniteProb Set.univ μ) (f : S → X) {u : X → ℝ}
    (hu : IsBoundedFn u) :
    faIntegral μ (fun s => u (f s)) = faIntegral (fun B => μ (f ⁻¹' B)) u := by
  have h' : IsFiniteProb Set.univ fun B : Set X => μ (f ⁻¹' B) :=
    ⟨fun _ _ => prob_nonneg h _, fun _ _ _ _ hd => prob_add h (hd.preimage f), h.univ_eq⟩
  have hb : IsBoundedFn fun s => u (f s) := by
    obtain ⟨C, hC⟩ := hu
    exact ⟨C, fun s => hC (f s)⟩
  refine eq_of_forall_abs_le (C := 1) fun n => ?_
  have h1 := faIntegral_staircase h hb n
  have h2 := faIntegral_staircase h' hu n
  have h3 : simpleInt μ (staircase n fun s => u (f s)) =
      simpleInt (fun B => μ (f ⁻¹' B)) (staircase n u) := rfl
  rw [h3] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- If `ν` is `c` times `μ` on the parts of `A`, so is the integral over `A`. -/
theorem evInt_scale (h : IsFiniteProb Set.univ μ) {ν : Set S → ℝ} (h' : IsFiniteProb Set.univ ν)
    {A : Set S} {c : ℝ} (hc : ∀ B ⊆ A, ν B = c * μ B) {k : S → ℝ} (hk : IsBoundedFn k) :
    evInt ν k A = c * evInt μ k A := by
  have hb := bounded_indicator hk A
  refine eq_of_forall_abs_le (C := 1 + |c|) fun n => ?_
  have h1 := faIntegral_staircase h hb n
  have h2 := faIntegral_staircase h' hb n
  have h3 : simpleInt ν (staircase n (A.indicator k)) =
      c * simpleInt μ (staircase n (A.indicator k)) := by
    have hF : ∀ s, staircase n (A.indicator k) s ∈ (staircase_finite n hb).toFinset :=
      fun s => by simp
    have e1 := simpleInt_comp h (staircase n (A.indicator k)) (fun y => y) _ hF
    have e2 := simpleInt_comp h' (staircase n (A.indicator k)) (fun y => y) _ hF
    change simpleInt μ (staircase n (A.indicator k)) = _ at e1
    change simpleInt ν (staircase n (A.indicator k)) = _ at e2
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = 0
    · rw [hy]
      ring
    · rw [hc]
      · ring
      · intro s hs
        by_contra hsA
        refine hy ?_
        have : staircase n (A.indicator k) s = y := hs
        rw [← this]
        simp [staircase, Set.indicator_of_notMem hsA]
  rw [h3] at h2
  change |faIntegral ν (A.indicator k) - c * faIntegral μ (A.indicator k)| ≤ _
  have e : faIntegral ν (A.indicator k) - c * faIntegral μ (A.indicator k) =
      (faIntegral ν (A.indicator k) - c * simpleInt μ (staircase n (A.indicator k))) -
        c * (faIntegral μ (A.indicator k) - simpleInt μ (staircase n (A.indicator k))) := by ring
  rw [e, add_mul, one_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_le]
    have : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
    constructor <;> linarith [h2.1, h2.2]
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Expected utility satisfies Savage's axioms

Gilboa, Section 11.4.3 and Section 11.5, pp. 154-156: the "only if" parts of Theorems 5 and 6. If a
relation on acts is represented by the expectation of a bounded utility for a finitely additive
probability, then P1, P2, P3, P4 and P7 hold; P5 holds if the utility is not constant, and P6 if the
probability is non-atomic. An event is null if and only if its probability is zero.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-- Representation (19) by expected utility (Gilboa, pp. 155-156): `f ≿ g` iff
`∫ u(f) dμ ≥ ∫ u(g) dμ`. -/
def RepresentsEU (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ f g, r f g ↔ faIntegral μ (fun s => u (g s)) ≤ faIntegral μ (fun s => u (f s))

/-- The relation given by expected utility. -/
def euPref (μ : Set S → ℝ) (u : X → ℝ) (f g : S → X) : Prop :=
  faIntegral μ (fun s => u (g s)) ≤ faIntegral μ (fun s => u (f s))

theorem euPref_represents (μ : Set S → ℝ) (u : X → ℝ) : RepresentsEU μ u (euPref μ u) :=
  fun _ _ => Iff.rfl

theorem bounded_act (hb : IsBoundedFn u) (f : S → X) : IsBoundedFn fun s => u (f s) := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, fun s => hC (f s)⟩

theorem RepresentsEU.strict (hr : RepresentsEU μ u r) {f g : S → X} : StrictPart r f g ↔
    faIntegral μ (fun s => u (g s)) < faIntegral μ (fun s => u (f s)) := by
  unfold StrictPart
  rw [hr, hr, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- The ranking of constant acts is the ranking of their utilities. -/
theorem RepresentsEU.const (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ) (x y : X) :
    r (constAct S x) (constAct S y) ↔ u y ≤ u x := by
  have h1 : ∀ x, faIntegral μ (fun s => u (constAct S x s)) = u x := fun x =>
    faIntegral_const h (u x)
  rw [hr, h1, h1]

theorem RepresentsEU.const_strict (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (x y : X) : StrictPart r (constAct S x) (constAct S y) ↔ u y < u x := by
  unfold StrictPart
  rw [hr.const h, hr.const h, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Acts that agree off an event are compared by the integrals over the event. -/
theorem RepresentsEU.splice_iff (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) (k f g : S → X) (A : Set S) : r (splice k f A) (splice k g A) ↔
      evInt μ (fun s => u (g s)) A ≤ evInt μ (fun s => u (f s)) A := by
  rw [hr, faIntegral_splice h u (bounded_act hb k) (bounded_act hb f),
    faIntegral_splice h u (bounded_act hb k) (bounded_act hb g), add_le_add_iff_left]

/-- Conditional preference is the comparison of the integrals over the event. -/
theorem RepresentsEU.condPref_iff (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) (f g : S → X) (A : Set S) : CondPref r A f g ↔
      evInt μ (fun s => u (g s)) A ≤ evInt μ (fun s => u (f s)) A :=
  ⟨fun hc => (hr.splice_iff h hb f f g A).1 (hc f), fun hc k => (hr.splice_iff h hb k f g A).2 hc⟩

/-- P1 holds for expected utility. -/
theorem RepresentsEU.p1 (hr : RepresentsEU μ u r) : AxiomP1 r := by
  refine ⟨fun f g => ?_, fun f g k => ?_⟩
  · rw [hr, hr]
    exact le_total _ _
  · rw [hr, hr, hr]
    exact fun h1 h2 => h2.trans h1

/-- P2 holds for expected utility. -/
theorem RepresentsEU.p2 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) : AxiomP2 r := by
  have key : ∀ (f g k : S → X) (A : Set S), r (splice f k Aᶜ) (splice g k Aᶜ) ↔
      evInt μ (fun s => u (g s)) A ≤ evInt μ (fun s => u (f s)) A := by
    intro f g k A
    rw [hr, faIntegral_splice h u (bounded_act hb f) (bounded_act hb k),
      faIntegral_splice h u (bounded_act hb g) (bounded_act hb k), add_le_add_iff_right,
      compl_compl]
  exact fun f g k k' A => by rw [key, key]

/-- **Null events have probability zero** (Gilboa, p. 156): under expected utility with a bounded
utility that is not constant, an event is null iff its probability is zero. -/
theorem RepresentsEU.null_iff (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) (hc : ∃ x y, u x ≠ u y) (A : Set S) : IsNullEvent r A ↔ μ A = 0 := by
  have e : ∀ x, evInt μ (fun s => u (constAct S x s)) A = u x * μ A := fun x =>
    evInt_const h (u x) A
  constructor
  · intro hA
    obtain ⟨x, y, hxy⟩ := hc
    have h1 := (hr.condPref_iff h hb _ _ A).1 (hA (constAct S x) (constAct S y)).1
    have h2 := (hr.condPref_iff h hb _ _ A).1 (hA (constAct S x) (constAct S y)).2
    rw [e, e] at h1 h2
    have h3 : (u x - u y) * μ A = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hxy)
  · intro hA f g
    rw [hr.condPref_iff h hb, hr.condPref_iff h hb, evInt_null h (bounded_act hb f) hA,
      evInt_null h (bounded_act hb g) hA]
    exact ⟨le_rfl, le_rfl⟩

/-- An event of probability zero is null; here the utility may be constant. -/
theorem RepresentsEU.null_of_zero (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) {A : Set S} (hA : μ A = 0) : IsNullEvent r A := by
  intro f g
  rw [hr.condPref_iff h hb, hr.condPref_iff h hb, evInt_null h (bounded_act hb f) hA,
    evInt_null h (bounded_act hb g) hA]
  exact ⟨le_rfl, le_rfl⟩

/-- P3 holds for expected utility. -/
theorem RepresentsEU.p3 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) : AxiomP3 r := by
  intro f A hA x y
  have hp : 0 < μ A := (prob_nonneg h A).lt_of_ne fun h0 => hA (hr.null_of_zero h hb h0.symm)
  have e : ∀ x, evInt μ (fun s => u (constAct S x s)) A = u x * μ A := fun x =>
    evInt_const h (u x) A
  rw [hr.const h, hr.splice_iff h hb, e, e, mul_le_mul_iff_left₀ hp]

/-- P4 holds for expected utility. -/
theorem RepresentsEU.p4 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ) : AxiomP4 r := by
  have key : ∀ (A B : Set S) (x y : X), StrictPart r (constAct S x) (constAct S y) →
      (r (bet x y A) (bet x y B) ↔ μ B ≤ μ A) := by
    intro A B x y hxy
    rw [hr, faIntegral_bet h, faIntegral_bet h, add_le_add_iff_left,
      mul_le_mul_iff_right₀ (sub_pos.2 ((hr.const_strict h x y).1 hxy))]
  exact fun A B x y z w hxy hzw => (key A B x y hxy).trans (key A B z w hzw).symm

/-- P5 holds if the utility is not constant. -/
theorem RepresentsEU.p5 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hc : ∃ x y, u x ≠ u y) : AxiomP5 r := by
  obtain ⟨x, y, hxy⟩ := hc
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨_, _, (hr.const_strict h y x).2 hlt⟩
  · exact ⟨_, _, (hr.const_strict h x y).2 hlt⟩

/-- P6 holds if the probability is non-atomic. -/
theorem RepresentsEU.p6 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hn : IsNonAtomic Set.univ μ) (hb : IsBoundedFn u) : AxiomP6 r := by
  intro f g k hfg
  obtain ⟨C, hC⟩ := id hb
  have hlt := hr.strict.1 hfg
  have hC0 : 0 ≤ C := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
    · have := h.univ_eq
      rw [Set.univ_eq_empty_iff.2 hS, prob_empty h] at this
      norm_num at this
    · exact (abs_nonneg _).trans (hC (f s))
  obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions h isSetAlgebra_univ
    ((faIntegral μ (fun s => u (f s)) - faIntegral μ (fun s => u (g s))) / (2 * C + 1))
    (div_pos (sub_pos.2 hlt) (by positivity))
  have key : ∀ (a : S → X) (i : Fin n),
      |faIntegral μ (fun s => u (splice a k (P i) s)) - faIntegral μ (fun s => u (a s))| <
        faIntegral μ (fun s => u (f s)) - faIntegral μ (fun s => u (g s)) := by
    intro a i
    rw [faIntegral_splice h u (bounded_act hb a) (bounded_act hb k),
      ← evInt_compl h (bounded_act hb a) (P i)]
    have h1 := abs_le.1 (abs_evInt_le h (fun s => hC (a s)) (P i))
    have h2 := abs_le.1 (abs_evInt_le h (fun s => hC (k s)) (P i))
    have h3 := (lt_div_iff₀ (by positivity)).1 (hs i)
    have h4 := prob_nonneg h (P i)
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨n, P, hP, fun i => ⟨hr.strict.2 ?_, hr.strict.2 ?_⟩⟩
  · linarith [(abs_lt.1 (key f i)).1]
  · linarith [(abs_lt.1 (key g i)).2]

/-- P7 holds for expected utility with a bounded utility. -/
theorem RepresentsEU.p7 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) : AxiomP7 r := by
  intro f g A
  have e : ∀ x, evInt μ (fun s => u (constAct S x s)) A = u x * μ A := fun x =>
    evInt_const h (u x) A
  simp only [hr.condPref_iff h hb, e]
  rcases (prob_nonneg h A).eq_or_lt with h0 | hp
  · rw [evInt_null h (bounded_act hb f) h0.symm, evInt_null h (bounded_act hb g) h0.symm]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · constructor
    · intro hs
      have := evInt_le h (bounded_act hb g) (A := A) fun s hsA => (le_div_iff₀ hp).2 (hs s hsA)
      rwa [div_mul_cancel₀ _ hp.ne'] at this
    · intro hs
      have := le_evInt h (bounded_act hb g) (A := A) fun s hsA => (div_le_iff₀ hp).2 (hs s hsA)
      rwa [div_mul_cancel₀ _ hp.ne'] at this

/-- **The axioms are consistent**: on every infinite set of states, and for every set with at least
two outcomes, there is a relation on acts that satisfies P1-P7. -/
theorem savage_axioms_satisfiable [Infinite S] [Nontrivial X] :
    ∃ r : (S → X) → (S → X) → Prop, AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧
      AxiomP6 r ∧ AxiomP7 r := by
  classical
  obtain ⟨μ, h, hn⟩ := exists_nonAtomic_iff_infinite.2 ‹Infinite S›
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let u : X → ℝ := fun z => if z = x then 1 else 0
  have hb : IsBoundedFn u := ⟨1, fun z => by by_cases hz : z = x <;> simp [u, hz]⟩
  have hc : ∃ x y, u x ≠ u y := ⟨x, y, by simp [u, hxy.symm]⟩
  have hr := euPref_represents μ u
  exact ⟨_, hr.p1, hr.p2 h hb, hr.p3 h hb, hr.p4 h, hr.p5 h hc, hr.p6 h hn hb, hr.p7 h hb⟩

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Calibrating outcomes and acts by bets

First half of the proof of Theorems 5 and 6 (Gilboa, pp. 155-161). Fix outcomes `x ≻ y` and the
non-atomic probability `μ` that represents the ranking of events by bets.

* `calibrate`: by P6 every act between `y` and a bet on `E` is equivalent to a bet on a part of `E`.
* `exists_calibration`: for an outcome `z` between `y` and `x` there is a number `κ` such that, on
  every event `E`, getting `z` on `E` is worth the same as getting `x` on a part of `E` of
  probability `κ * μ E` and `y` on the rest of `E`. P4 makes the number depend only on `μ E`, P2
  makes it additive, and an additive nonnegative function on `[0, 1]` is linear.
* `simple_act_bet`: an act with finitely many values between `y` and `x` is equivalent to a bet
  whose event has the expected calibration as its probability.

The book's outline goes through lotteries and the theorem of von Neumann and Morgenstern; the
calibration above is shorter, and the statements about lotteries follow from it.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {r : (S → X) → (S → X) → Prop}

/-- The relation on outcomes: outcomes are compared as constant acts (Gilboa, p. 138). -/
def OutPref (r : (S → X) → (S → X) → Prop) (x y : X) : Prop := r (constAct S x) (constAct S y)

/-! ### Weak orders -/

theorem pref_refl (h1 : AxiomP1 r) (f : S → X) : r f f := (h1.complete f f).elim id id

theorem strict_of_not (h1 : AxiomP1 r) {f g : S → X} (h : ¬ r g f) : StrictPart r f g :=
  ⟨(h1.complete f g).resolve_right h, h⟩

theorem strict_pref_trans (h1 : AxiomP1 r) {f g k : S → X} (h : StrictPart r f g) (h' : r g k) :
    StrictPart r f k := ⟨h1.trans _ _ _ h.1 h', fun hc => h.2 (h1.trans _ _ _ h' hc)⟩

theorem pref_strict_trans (h1 : AxiomP1 r) {f g k : S → X} (h : r f g) (h' : StrictPart r g k) :
    StrictPart r f k := ⟨h1.trans _ _ _ h h'.1, fun hc => h'.2 (h1.trans _ _ _ hc h)⟩

theorem indiff_refl (h1 : AxiomP1 r) (f : S → X) : IndiffPart r f f :=
  ⟨pref_refl h1 f, pref_refl h1 f⟩

theorem indiff_trans (h1 : AxiomP1 r) {f g k : S → X} (h : IndiffPart r f g)
    (h' : IndiffPart r g k) : IndiffPart r f k :=
  ⟨h1.trans _ _ _ h.1 h'.1, h1.trans _ _ _ h'.2 h.2⟩

/-- Equivalent acts can replace each other in a comparison. -/
theorem indiff_iff (h1 : AxiomP1 r) {f f' g g' : S → X} (h : IndiffPart r f f')
    (h' : IndiffPart r g g') : r f g ↔ r f' g' :=
  ⟨fun hr => h1.trans _ _ _ h.2 (h1.trans _ _ _ hr h'.1),
    fun hr => h1.trans _ _ _ h.1 (h1.trans _ _ _ hr h'.2)⟩

/-! ### Consequences of P2 and P3 -/

/-- P2 for two pairs of acts: the pairs agree on `T`, and the acts of each pair agree off `T`. -/
theorem sure_thing (h2 : AxiomP2 r) (T : Set S) {a a' b b' : S → X}
    (hin : ∀ s ∈ T, a s = a' s ∧ b s = b' s) (hout : ∀ s ∉ T, a s = b s ∧ a' s = b' s) :
    r a b ↔ r a' b' := axiomP2_iff_sureThing.1 h2 T a a' b b' hin hout

/-- Under P2 one common act decides a conditional preference (Gilboa, p. 140). -/
theorem condPref_iff_splice (h2 : AxiomP2 r) (A : Set S) (f g k : S → X) :
    CondPref r A f g ↔ r (splice k f A) (splice k g A) := by
  refine ⟨fun h => h k, fun h k' => (sure_thing h2 A (fun s hs => ?_) fun s hs => ?_).1 h⟩
  · simp [splice_mem _ _ hs]
  · simp [splice_notMem _ _ hs]

theorem indiff_combine (h1 : AxiomP1 r) (h2 : AxiomP2 r) {k f f' g g' : S → X} {D E : Set S}
    (hd : Disjoint D E) (hf : IndiffPart r (splice k f D) (splice k f' D))
    (hg : IndiffPart r (splice k g E) (splice k g' E)) :
    IndiffPart r (splice (splice k f D) g E) (splice (splice k f' D) g' E) := by
  have hDE : ∀ s ∈ D, s ∉ E := fun s hs hs' => Set.disjoint_left.1 hd hs hs'
  have s1 : ∀ f f' : S → X, r (splice k f D) (splice k f' D) →
      r (splice (splice k f D) g E) (splice (splice k f' D) g E) := by
    intro f f' h
    refine (sure_thing h2 D (fun s hs => ?_) fun s hs => ?_).1 h
    · simp [splice_notMem _ _ (hDE s hs)]
    · by_cases hE : s ∈ E
      · simp [splice_notMem _ _ hs, splice_mem _ _ hE]
      · simp [splice_notMem _ _ hs, splice_notMem _ _ hE]
  have s2 : ∀ g g' : S → X, r (splice k g E) (splice k g' E) →
      r (splice (splice k f' D) g E) (splice (splice k f' D) g' E) := by
    intro g g' h
    refine (sure_thing h2 E (fun s hs => ?_) fun s hs => ?_).1 h
    · simp [splice_mem _ _ hs]
    · simp [splice_notMem _ _ hs]
  exact indiff_trans h1 ⟨s1 _ _ hf.1, s1 _ _ hf.2⟩ ⟨s2 _ _ hg.1, s2 _ _ hg.2⟩

/-- Replacing an outcome by a weakly better one on any event weakly improves the act; for null
events this is part of the definition, for the others it is P3. -/
theorem splice_const_mono (h3 : AxiomP3 r) {a b : X} (hab : OutPref r a b) (f : S → X)
    (E : Set S) : r (splice f (constAct S a) E) (splice f (constAct S b) E) := by
  by_cases hE : IsNullEvent r E
  · exact (hE (constAct S a) (constAct S b)).1 f
  · exact (h3 f E hE a b).1 hab

theorem bet_self (y : X) (E : Set S) : bet y y E = constAct S y := by
  funext s
  by_cases hs : s ∈ E
  · rw [bet_mem hs]
    rfl
  · rw [bet_notMem hs]
    rfl

theorem splice_bet_subset (x y : X) {A D : Set S} (h : A ⊆ D) :
    splice (constAct S y) (bet x y A) D = bet x y A := by
  funext s
  by_cases hs : s ∈ D
  · rw [splice_mem _ _ hs]
  · rw [splice_notMem _ _ hs, bet_notMem fun hA => hs (h hA)]
    rfl

theorem splice_bet_bet (x y : X) {A A' D E : Set S} (hd : Disjoint D E) (hA : A ⊆ D)
    (hA' : A' ⊆ E) : splice (bet x y A) (bet x y A') E = bet x y (A ∪ A') := by
  funext s
  by_cases hs : s ∈ E
  · have : s ∉ A := fun h => Set.disjoint_left.1 hd (hA h) hs
    rw [splice_mem _ _ hs]
    by_cases h' : s ∈ A'
    · rw [bet_mem h', bet_mem (show s ∈ A ∪ A' from Or.inr h')]
    · rw [bet_notMem h', bet_notMem (show s ∉ A ∪ A' from fun h => h.elim this h')]
  · have : s ∉ A' := fun h => hs (hA' h)
    rw [splice_notMem _ _ hs]
    by_cases h' : s ∈ A
    · rw [bet_mem h', bet_mem (show s ∈ A ∪ A' from Or.inl h')]
    · rw [bet_notMem h', bet_notMem (show s ∉ A ∪ A' from fun h => h.elim h' this)]

/-! ### Calibration by bets -/

/-- **Continuity from P6**: an act between `y` and the bet on `E` is equivalent to the bet on some
part of `E`. -/
theorem calibrate (h1 : AxiomP1 r) (h6 : AxiomP6 r) (h : IsFiniteProb Set.univ μ)
    (hn : IsNonAtomic Set.univ μ) {x y : X}
    (hb : ∀ A B : Set S, r (bet x y A) (bet x y B) ↔ μ B ≤ μ A) {E : Set S} {p : S → X}
    (hu : r (bet x y E) p) (hl : r p (constAct S y)) :
    ∃ A ⊆ E, IndiffPart r p (bet x y A) := by
  let T : Set ℝ := {t | ∃ A ⊆ E, μ A = t ∧ r p (bet x y A)}
  have h0 : (0 : ℝ) ∈ T := ⟨∅, Set.empty_subset _, prob_empty h, by rwa [bet_empty]⟩
  have hT : ∀ t ∈ T, t ≤ μ E := by
    rintro _ ⟨A, hA, rfl, -⟩
    exact prob_mono h hA
  have hbdd : BddAbove T := ⟨_, hT⟩
  obtain ⟨A, hA, hAt⟩ := prob_part hn h E (le_csSup hbdd h0) (csSup_le ⟨0, h0⟩ hT)
  refine ⟨A, hA, ?_⟩
  by_contra hc
  by_cases hp : r p (bet x y A)
  · -- then `p` is strictly better
    have hs : StrictPart r p (bet x y A) := ⟨hp, fun h' => hc ⟨hp, h'⟩⟩
    have hlt : μ A < μ E := by
      by_contra hle
      exact hs.2 (h1.trans _ _ _ ((hb A E).2 (not_lt.1 hle)) hu)
    have hpos : 0 < μ (E \ A) := by
      have := prob_split h E A
      rw [Set.inter_eq_self_of_subset_right hA] at this
      linarith
    obtain ⟨n, P, hP, hi⟩ := h6 _ _ (constAct S x) hs
    obtain ⟨i, hi'⟩ := exists_cell_pos h hP hpos
    have h3 := (hi i).2.1
    rw [splice_bet_good] at h3
    have hd : Disjoint A ((E \ A) ∩ P i) :=
      Set.disjoint_left.2 fun s hs hs' => hs'.1.2 hs
    have h4 : μ (A ∪ (E \ A) ∩ P i) ∈ T := by
      refine ⟨_, Set.union_subset hA fun s hs => hs.1.1, rfl, h1.trans _ _ _ h3 ((hb _ _).2 ?_)⟩
      exact prob_mono h (Set.union_subset_union_right A Set.inter_subset_right)
    have := le_csSup hbdd h4
    rw [prob_add h hd] at this
    linarith
  · have hs : StrictPart r (bet x y A) p := strict_of_not h1 hp
    have hpos : 0 < μ A := by
      refine (prob_nonneg h A).lt_of_ne fun h0 => hs.2 (h1.trans _ _ _ hl ?_)
      rw [← bet_empty x y, hb, ← h0, prob_empty h]
    obtain ⟨n, P, hP, hi⟩ := h6 _ _ (constAct S y) hs
    obtain ⟨i, hi'⟩ := exists_cell_pos h hP hpos
    have h3 := (hi i).1
    rw [splice_bet_bad] at h3
    have h4 := prob_split h A (P i)
    obtain ⟨_, ⟨B, -, rfl, hB⟩, hlt⟩ := exists_lt_of_lt_csSup (s := T) ⟨0, h0⟩
      (show μ (A \ P i) < sSup T by linarith)
    exact h3.2 (h1.trans _ _ _ hB ((hb _ _).2 hlt.le))

/-- An additive nonnegative function on `[0, 1]` is linear. -/
theorem additive_linear {φ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ φ t)
    (ha : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → φ (s + t) = φ s + φ t) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : φ t = t * φ 1 := by
  have hmul : ∀ (k : ℕ) (s : ℝ), 0 ≤ s → k * s ≤ 1 → φ (k * s) = k * φ s := by
    intro k
    induction k with
    | zero =>
      intro s _ _
      have := ha 0 0 le_rfl le_rfl (by norm_num)
      simp only [add_zero] at this
      simp only [Nat.cast_zero, zero_mul]
      linarith
    | succ k ih =>
      intro s hs hk
      push_cast at hk ⊢
      have hk' : (k : ℝ) * s + s ≤ 1 := by linarith
      rw [add_mul, one_mul, ha _ _ (by positivity) hs hk', ih s hs (by linarith)]
      ring
  refine eq_of_forall_abs_le (C := φ 1) fun n => ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e1 := hmul (n + 1) (1 / (n + 1)) (by positivity) (by
    push_cast
    rw [mul_one_div_cancel hn.ne'])
  push_cast at e1
  rw [mul_one_div_cancel hn.ne'] at e1
  set d : ℝ := 1 / (n + 1) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : ((n : ℝ) + 1) * d = 1 := mul_one_div_cancel hn.ne'
  set k := ⌊t * (n + 1)⌋₊ with hk
  have k1 : (k : ℝ) ≤ t * (n + 1) := Nat.floor_le (by positivity)
  have k2 : t * (n + 1) < k + 1 := Nat.lt_floor_add_one _
  have k3 : (k : ℝ) * d ≤ t := by nlinarith
  have k4 : t - k * d ≤ d := by nlinarith
  have e2 := hmul k d hd0.le (k3.trans ht1)
  have e3 := ha (k * d) (t - k * d) (by positivity) (by linarith) (by linarith)
  rw [add_sub_cancel, e2] at e3
  have hdle : d ≤ 1 := by nlinarith
  have e4 := ha (t - k * d) (d - (t - k * d)) (by linarith) (by linarith) (by linarith)
  rw [add_sub_cancel] at e4
  have p1 := h0 (t - k * d) (by linarith) (by linarith)
  have p2 := h0 (d - (t - k * d)) (by linarith) (by linarith)
  have p3 : φ d = d * φ 1 := by
    rw [e1, ← mul_assoc, mul_comm d, hd1, one_mul]
  have p4 : 0 ≤ φ 1 := h0 1 zero_le_one le_rfl
  have p5 : t * φ 1 - k * d * φ 1 ≤ d * φ 1 := by nlinarith
  have p6 : 0 ≤ t * φ 1 - k * d * φ 1 := by nlinarith
  rw [p3] at e3 e4
  rw [abs_le]
  constructor <;> nlinarith

/-- **Calibration of an outcome** `z` between `y` and `x`: on every event `E`, the outcome `z` is
worth as much as `x` on a part of `E` of probability `κ * μ E` and `y` on the rest. -/
theorem exists_calibration (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r) (h6 : AxiomP6 r)
    (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : ∀ x y, StrictPart r (constAct S x) (constAct S y) →
      ∀ A B : Set S, r (bet x y A) (bet x y B) ↔ μ B ≤ μ A)
    {x y z : X} (hxy : StrictPart r (constAct S x) (constAct S y)) (hxz : OutPref r x z)
    (hzy : OutPref r z y) :
    ∃ κ : ℝ, ∀ E : Set S, ∃ A ⊆ E, IndiffPart r (bet z y E) (bet x y A) ∧ μ A = κ * μ E := by
  have hbx := hb x y hxy
  have hex : ∀ E : Set S, ∃ A ⊆ E, IndiffPart r (bet z y E) (bet x y A) := by
    intro E
    refine calibrate h1 h6 h hn hbx (splice_const_mono h3 hxz _ E) ?_
    have := splice_const_mono h3 hzy (constAct S y) E
    rwa [show splice (constAct S y) (constAct S y) E = constAct S y from bet_self y E] at this
  choose c hcs hci using hex
  -- the probability of `c E` depends only on the probability of `E`
  have hsame : ∀ E F : Set S, μ E = μ F → IndiffPart r (bet z y E) (bet z y F) := by
    intro E F hEF
    by_cases hyz : r (constAct S y) (constAct S z)
    · have key : ∀ E : Set S, IndiffPart r (bet z y E) (constAct S y) := by
        intro E
        rw [← bet_self y E]
        exact ⟨splice_const_mono h3 hzy _ E, splice_const_mono h3 hyz _ E⟩
      exact indiff_trans h1 (key E) ⟨(key F).2, (key F).1⟩
    · have := hb z y ⟨hzy, hyz⟩
      exact ⟨(this _ _).2 hEF.ge, (this _ _).2 hEF.le⟩
  have hprob : ∀ {A B : Set S}, IndiffPart r (bet x y A) (bet x y B) → μ A = μ B := fun hAB =>
    le_antisymm ((hbx _ _).1 hAB.2) ((hbx _ _).1 hAB.1)
  have hc : ∀ E F : Set S, μ E = μ F → μ (c E) = μ (c F) := fun E F hEF =>
    hprob (indiff_trans h1 ⟨(hci E).2, (hci E).1⟩ (indiff_trans h1 (hsame E F hEF) (hci F)))
  have hadd : ∀ E F : Set S, Disjoint E F → μ (c (E ∪ F)) = μ (c E) + μ (c F) := by
    intro E F hd
    have h4 := indiff_combine h1 h2 (k := constAct S y) (f := constAct S z) (g := constAct S z)
      (f' := bet x y (c E)) (g' := bet x y (c F)) hd
      (by rw [splice_bet_subset x y (hcs E)]; exact hci E)
      (by rw [splice_bet_subset x y (hcs F)]; exact hci F)
    rw [splice_bet_subset x y (hcs E), splice_bet_bet x y hd (hcs E) (hcs F)] at h4
    have h5 : splice (splice (constAct S y) (constAct S z) E) (constAct S z) F = bet z y (E ∪ F) :=
      splice_bet_good z y E F
    rw [h5] at h4
    rw [← prob_add h (hd.mono (hcs E) (hcs F))]
    exact hprob (indiff_trans h1 ⟨(hci _).2, (hci _).1⟩ h4)
  have hpart : ∀ t : ℝ, ∃ E : Set S, 0 ≤ t → t ≤ 1 → μ E = t := by
    intro t
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · obtain ⟨E, -, hE⟩ := prob_part hn h Set.univ ht.1 (by rw [h.univ_eq]; exact ht.2)
      exact ⟨E, fun _ _ => hE⟩
    · exact ⟨∅, fun h0 h1 => (ht ⟨h0, h1⟩).elim⟩
  choose e he using hpart
  have hφ : ∀ E : Set S, μ (c E) = μ (c (e (μ E))) := fun E =>
    hc _ _ (he _ (prob_nonneg h E) (prob_le_one h E)).symm
  have hlin : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → μ (c (e t)) = t * μ (c (e 1)) := additive_linear
    (φ := fun t => μ (c (e t))) (fun _ _ _ => prob_nonneg h _) (by
    intro s t hs ht hst
    obtain ⟨E, -, hE⟩ := prob_part hn h Set.univ (add_nonneg hs ht) (by rw [h.univ_eq]; exact hst)
    obtain ⟨F, hF, hFs⟩ := prob_part hn h E hs (by linarith)
    have h5 := prob_split h E F
    rw [Set.inter_eq_self_of_subset_right hF] at h5
    have h6 := hadd F (E \ F) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel hF, hφ E, hφ F, hφ (E \ F), hE, hFs,
      show μ (E \ F) = t by linarith] at h6
    exact h6)
  refine ⟨μ (c (e 1)), fun E => ⟨c E, hcs E, hci E, ?_⟩⟩
  rw [hφ E, hlin (prob_nonneg h E) (prob_le_one h E), mul_comm]

/-- **Acts with finitely many values are worth a bet**: with calibrations `κ`, the act that equals
`f` where `f` takes values in `F`, and `y` elsewhere, is equivalent to a bet on an event with
probability `∑ κ v * μ (f = v)`. -/
theorem simple_act_bet (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h : IsFiniteProb Set.univ μ) {x y : X}
    {κ : X → ℝ} (f : S → X) (F : Finset X)
    (hκ : ∀ v ∈ F, ∀ E : Set S, ∃ A ⊆ E, IndiffPart r (bet v y E) (bet x y A) ∧ μ A = κ v * μ E) :
    ∃ A ⊆ f ⁻¹' F, IndiffPart r (splice (constAct S y) f (f ⁻¹' F)) (bet x y A) ∧
      μ A = ∑ v ∈ F, κ v * μ (f ⁻¹' {v}) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅, Set.empty_subset _, ?_, by simp [prob_empty h]⟩
    have e : splice (constAct S y) f (f ⁻¹' (∅ : Finset X)) = bet x y ∅ := by
      funext s
      rw [bet_empty, splice_notMem _ _ (by simp)]
    rw [e]
    exact indiff_refl h1 _
  | insert a F ha ih =>
    obtain ⟨A, hA, hiA, hmA⟩ := ih fun v hv => hκ v (Finset.mem_insert_of_mem hv)
    obtain ⟨B, hB, hiB, hmB⟩ := hκ a (Finset.mem_insert_self a F) (f ⁻¹' {a})
    have hd : Disjoint (f ⁻¹' (F : Set X)) (f ⁻¹' {a}) := by
      refine Set.disjoint_left.2 fun s hs ht => ha ?_
      have h1 : f s = a := ht
      exact Finset.mem_coe.1 (h1 ▸ hs)
    have h4 := indiff_combine h1 h2 (k := constAct S y) (f := f) (g := constAct S a)
      (f' := bet x y A) (g' := bet x y B) hd
      (by rw [splice_bet_subset x y hA]; exact hiA)
      (by rw [splice_bet_subset x y hB]; exact hiB)
    rw [splice_bet_subset x y hA, splice_bet_bet x y hd hA hB] at h4
    have e : splice (splice (constAct S y) f (f ⁻¹' F)) (constAct S a) (f ⁻¹' {a}) =
        splice (constAct S y) f (f ⁻¹' (insert a F : Finset X)) := by
      funext s
      by_cases hs : s ∈ f ⁻¹' {a}
      · have hs' : f s = a := hs
        rw [splice_mem _ _ hs, splice_mem _ _ (by simp [hs']), hs']
        rfl
      · have hs' : f s ≠ a := hs
        rw [splice_notMem _ _ hs]
        by_cases hF : f s ∈ F
        · rw [splice_mem _ _ (show s ∈ f ⁻¹' (F : Set X) from hF), splice_mem _ _ (by simp [hF])]
        · rw [splice_notMem _ _ (show s ∉ f ⁻¹' (F : Set X) from hF),
            splice_notMem _ _ (by simp [hF, hs'])]
    rw [e] at h4
    refine ⟨A ∪ B, ?_, h4, ?_⟩
    · refine Set.union_subset (fun s hs => ?_) fun s hs => ?_
      · have : f s ∈ F := hA hs
        simp [this]
      · have : f s = a := hB hs
        simp [this]
    · rw [prob_add h (hd.mono hA hB), Finset.sum_insert ha, hmA, hmB, add_comm]

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Expected utility for acts with finitely many values

Second part of the proof of Theorems 5 and 6 (Gilboa, pp. 155-161). For an arbitrary set of
outcomes, P1-P4 and P6 together with two outcomes `x ≻ y` give a non-atomic finitely additive
probability and a utility that represent the relation on all acts with finitely many values
(`simple_acts_utility`). Both are unique in the usual sense (`simpleRep_unique`). The utility need
not be bounded, and nothing is said about acts with infinitely many values: that takes P7.

The utility is first constructed for the outcomes between a worst and a best one. The local
utilities agree after normalisation at `x` and `y`, so they fit together.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ ν : Set S → ℝ} {u v : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-- The probability `μ` and the utility `u` represent the relation on the acts with finitely many
values. -/
def SimpleRep (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ f g, (Set.range f).Finite → (Set.range g).Finite →
    (r f g ↔ faIntegral μ (fun s => u (g s)) ≤ faIntegral μ (fun s => u (f s)))

/-- `z` lies between `lo` and `hi`. -/
def Between (r : (S → X) → (S → X) → Prop) (lo hi z : X) : Prop :=
  OutPref r hi z ∧ OutPref r z lo

/-- Representation on the acts with finitely many values, all between `lo` and `hi`. -/
def SimpleRepOn (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop) (lo hi : X) : Prop :=
  ∀ f g, (Set.range f).Finite → (Set.range g).Finite → (∀ s, Between r lo hi (f s)) →
    (∀ s, Between r lo hi (g s)) →
    (r f g ↔ faIntegral μ (fun s => u (g s)) ≤ faIntegral μ (fun s => u (f s)))

theorem SimpleRep.on (hr : SimpleRep μ u r) (lo hi : X) : SimpleRepOn μ u r lo hi :=
  fun f g hf hg _ _ => hr f g hf hg

theorem SimpleRepOn.const {lo hi : X} (hr : SimpleRepOn μ u r lo hi)
    (h : IsFiniteProb Set.univ μ) {a b : X} (ha : Between r lo hi a) (hb : Between r lo hi b) :
    OutPref r a b ↔ u b ≤ u a := by
  have e : ∀ x, faIntegral μ (fun s => u (constAct S x s)) = u x := fun x =>
    faIntegral_const h (u x)
  unfold OutPref
  rw [hr _ _ (finite_range_const a) (finite_range_const b) (fun _ => ha) (fun _ => hb), e, e]

theorem SimpleRep.const (hr : SimpleRep μ u r) (h : IsFiniteProb Set.univ μ) (a b : X) :
    OutPref r a b ↔ u b ≤ u a := by
  have e : ∀ x, faIntegral μ (fun s => u (constAct S x s)) = u x := fun x =>
    faIntegral_const h (u x)
  unfold OutPref
  rw [hr _ _ (finite_range_const a) (finite_range_const b), e, e]

theorem SimpleRep.const_strict (hr : SimpleRep μ u r) (h : IsFiniteProb Set.univ μ) (a b : X) :
    StrictPart r (constAct S a) (constAct S b) ↔ u b < u a := by
  have h1 := hr.const h a b
  have h2 := hr.const h b a
  unfold OutPref at h1 h2
  unfold StrictPart
  rw [h1, h2, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

theorem bounded_affine {k : S → ℝ} (hk : IsBoundedFn k) (a b : ℝ) :
    IsBoundedFn fun s => a * k s + b := (hk.mul a).add (bounded_const b)

theorem faIntegral_affine (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k)
    (a b : ℝ) : faIntegral μ (fun s => a * k s + b) = a * faIntegral μ k + b := by
  rw [faIntegral_add h (hk.mul a) (bounded_const b), faIntegral_mul h hk, faIntegral_const h]

/-- A positive affine transformation of the utility represents the same relation. -/
theorem SimpleRepOn.affine {lo hi : X} (hr : SimpleRepOn μ u r lo hi) (h : IsFiniteProb Set.univ μ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) : SimpleRepOn μ (fun x => a * u x + b) r lo hi := by
  intro f g hf hg hf' hg'
  rw [hr f g hf hg hf' hg', faIntegral_affine h (bounded_of_finite_range u hf),
    faIntegral_affine h (bounded_of_finite_range u hg), add_le_add_iff_right,
    mul_le_mul_iff_right₀ ha]

theorem between_bet {lo hi : X} (hh : Between r lo hi hi) (hl : Between r lo hi lo) (A : Set S)
    (s : S) : Between r lo hi (bet hi lo A s) := by
  by_cases hs : s ∈ A
  · rwa [bet_mem hs]
  · rwa [bet_notMem hs]

/-- **Uniqueness between two outcomes**: two utilities for the same probability that agree at two
outcomes `x ≻ y` between `lo` and `hi` agree at every outcome between `lo` and `hi`. -/
theorem SimpleRepOn.unique {lo hi : X} (hu : SimpleRepOn μ u r lo hi)
    (hv : SimpleRepOn μ v r lo hi) (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hh : Between r lo hi hi) (hl : Between r lo hi lo) {x y z : X} (hx : Between r lo hi x)
    (hy : Between r lo hi y) (hz : Between r lo hi z) (hxy : ¬ OutPref r y x) (h1 : u x = v x)
    (h2 : u y = v y) : u z = v z := by
  have hlt : u y < u x := not_le.1 fun hle => hxy ((hu.const h hy hx).2 hle)
  have hrange : ∀ z, Between r lo hi z → u lo ≤ u z ∧ u z ≤ u hi := fun z hz =>
    ⟨(hu.const h hz hl).1 hz.2, (hu.const h hh hz).1 hz.1⟩
  have hD : 0 < u hi - u lo := by linarith [(hrange x hx).2, (hrange y hy).1]
  -- every outcome is equivalent to a bet, whose event has the same probability for `u` and `v`
  have key : ∀ z, Between r lo hi z →
      ∃ t, u z = u lo + (u hi - u lo) * t ∧ v z = v lo + (v hi - v lo) * t := by
    intro z hz
    have hz' := hrange z hz
    obtain ⟨A, -, hA⟩ := prob_part hn h Set.univ (t := (u z - u lo) / (u hi - u lo))
      (div_nonneg (by linarith) hD.le) (by
        rw [h.univ_eq, div_le_one hD]
        linarith)
    refine ⟨μ A, by rw [hA, mul_div_cancel₀ _ hD.ne']; ring, ?_⟩
    have hbf := finite_range_bet hi lo A
    have hzf := finite_range_const (S := S) z
    have hbb := between_bet hh hl A
    have eu : faIntegral μ (fun s => u (constAct S z s)) = u z := faIntegral_const h (u z)
    have ev : faIntegral μ (fun s => v (constAct S z s)) = v z := faIntegral_const h (v z)
    have e1 : faIntegral μ (fun s => u (bet hi lo A s)) = u z := by
      rw [faIntegral_bet h, hA, mul_div_cancel₀ _ hD.ne']
      ring
    have r1 := (hu _ _ hbf hzf hbb fun _ => hz).2 (by rw [eu, e1])
    have r2 := (hu _ _ hzf hbf (fun _ => hz) hbb).2 (by rw [eu, e1])
    have s1 := (hv _ _ hbf hzf hbb fun _ => hz).1 r1
    have s2 := (hv _ _ hzf hbf (fun _ => hz) hbb).1 r2
    rw [ev, faIntegral_bet h] at s1 s2
    exact le_antisymm s1 s2
  obtain ⟨a, ha, ha'⟩ := key x hx
  obtain ⟨b, hb, hb'⟩ := key y hy
  obtain ⟨c, hc, hc'⟩ := key z hz
  have hab : a - b ≠ 0 := by
    intro h0
    have : a = b := by linarith
    rw [ha, hb, this] at hlt
    exact lt_irrefl _ hlt
  have e1 : (u hi - u lo) * (a - b) = (v hi - v lo) * (a - b) := by linarith
  have e2 := mul_right_cancel₀ hab e1
  rw [e2] at hb hc
  linarith

/-- A finite set of outcomes that is not empty has a worst and a best element. -/
theorem exists_worst_best (h1 : AxiomP1 r) (F : Finset X) (hF : F.Nonempty) :
    ∃ lo ∈ F, ∃ hi ∈ F, ∀ z ∈ F, Between r lo hi z := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, by simp, a, by simp, fun z hz => ?_⟩
    rw [Finset.mem_singleton.1 hz]
    exact ⟨pref_refl h1 _, pref_refl h1 _⟩
  | cons a F ha hF ih =>
    obtain ⟨lo, hlo, hi, hhi, hb⟩ := ih
    have h2 : ∃ hi' ∈ Finset.cons a F ha, OutPref r hi' a ∧ OutPref r hi' hi := by
      rcases h1.complete (constAct S a) (constAct S hi) with hc | hc
      · exact ⟨a, by simp, pref_refl h1 _, hc⟩
      · exact ⟨hi, by simp [hhi], hc, pref_refl h1 _⟩
    have h3 : ∃ lo' ∈ Finset.cons a F ha, OutPref r a lo' ∧ OutPref r lo lo' := by
      rcases h1.complete (constAct S lo) (constAct S a) with hc | hc
      · exact ⟨a, by simp, pref_refl h1 _, hc⟩
      · exact ⟨lo, by simp [hlo], hc, pref_refl h1 _⟩
    obtain ⟨hi', hm, h4, h5⟩ := h2
    obtain ⟨lo', hm', h6, h7⟩ := h3
    refine ⟨lo', hm', hi', hm, fun z hz => ?_⟩
    rcases Finset.mem_cons.1 hz with rfl | hz
    · exact ⟨h4, h6⟩
    · exact ⟨h1.trans _ _ _ h5 (hb z hz).1, h1.trans _ _ _ (hb z hz).2 h7⟩

/-- **Utility between two outcomes** `hi ≻ lo`. -/
theorem exists_local_utility (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r) (h6 : AxiomP6 r)
    (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : ∀ x y, StrictPart r (constAct S x) (constAct S y) →
      ∀ A B : Set S, r (bet x y A) (bet x y B) ↔ μ B ≤ μ A)
    {lo hi : X} (hlh : StrictPart r (constAct S hi) (constAct S lo)) :
    ∃ κ : X → ℝ, SimpleRepOn μ κ r lo hi := by
  have hex : ∀ z, ∃ κ : ℝ, Between r lo hi z → ∀ E : Set S,
      ∃ A ⊆ E, IndiffPart r (bet z lo E) (bet hi lo A) ∧ μ A = κ * μ E := by
    intro z
    by_cases hz : Between r lo hi z
    · obtain ⟨κ, hκ⟩ := exists_calibration h1 h2 h3 h6 h hn hb hlh hz.1 hz.2
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose κ hκ using hex
  have key : ∀ f : S → X, (Set.range f).Finite → (∀ s, Between r lo hi (f s)) →
      ∃ A, IndiffPart r f (bet hi lo A) ∧ μ A = faIntegral μ fun s => κ (f s) := by
    intro f hf hfb
    obtain ⟨A, -, hi1, hm⟩ := simple_act_bet h1 h2 h (x := hi) (y := lo) (κ := κ) f hf.toFinset
      fun v hv => by
        obtain ⟨s, rfl⟩ := (Set.Finite.mem_toFinset hf).1 hv
        exact hκ _ (hfb s)
    have e : splice (constAct S lo) f (f ⁻¹' hf.toFinset) = f :=
      funext fun s => splice_mem _ _ (by simp)
    rw [e] at hi1
    refine ⟨A, hi1, ?_⟩
    rw [hm, faIntegral_eq_simpleInt h ((hf.image κ).subset (by
      rintro _ ⟨s, rfl⟩
      exact ⟨f s, ⟨s, rfl⟩, rfl⟩)), simpleInt_comp h f κ hf.toFinset fun s => by simp]
  refine ⟨κ, fun f g hf hg hfb hgb => ?_⟩
  obtain ⟨A, hA, hmA⟩ := key f hf hfb
  obtain ⟨B, hB, hmB⟩ := key g hg hgb
  rw [indiff_iff h1 hA hB, hb hi lo hlh, hmA, hmB]

/-- **Expected utility for acts with finitely many values** (Gilboa, pp. 160-161), for every set of
outcomes: P1-P4 and P6 and two outcomes `x ≻ y` give a non-atomic probability and a utility that
represent the relation on the acts with finitely many values. -/
theorem simple_acts_utility (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r) (h4 : AxiomP4 r)
    (h6 : AxiomP6 r) {x y : X} (hxy : StrictPart r (constAct S x) (constAct S y)) :
    ∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
      u x = 1 ∧ u y = 0 ∧ SimpleRep μ u r := by
  classical
  obtain ⟨μ, ⟨h, hrep⟩, hn, -⟩ := claim_11_7_probability_from_bets h1 h2 h3 h6 hxy
  have hb : ∀ x y, StrictPart r (constAct S x) (constAct S y) →
      ∀ A B : Set S, r (bet x y A) (bet x y B) ↔ μ B ≤ μ A := fun z w hzw A B =>
    (h4 A B z w x y hzw hxy).trans (hrep A trivial B trivial)
  -- local utilities, normalised at `x` and `y`
  have hloc : ∀ lo hi, ∃ κ : X → ℝ, Between r lo hi x → Between r lo hi y →
      κ x = 1 ∧ κ y = 0 ∧ SimpleRepOn μ κ r lo hi := by
    intro lo hi
    by_cases hB : Between r lo hi x ∧ Between r lo hi y
    · have hs := pref_strict_trans h1 hB.1.1 (strict_pref_trans h1 hxy hB.2.2)
      obtain ⟨κ, hκ⟩ := exists_local_utility h1 h2 h3 h6 h hn hb hs
      have hlt : 0 < κ x - κ y :=
        sub_pos.2 (not_le.1 fun hle => hxy.2 ((hκ.const h hB.2 hB.1).2 hle))
      refine ⟨fun z => 1 / (κ x - κ y) * κ z + -(κ y / (κ x - κ y)), fun _ _ => ⟨?_, ?_,
        hκ.affine h (one_div_pos.2 hlt) _⟩⟩
      · field_simp
        ring
      · field_simp
        ring
    · exact ⟨0, fun h h' => (hB ⟨h, h'⟩).elim⟩
  choose K hK using hloc
  have hends : ∀ z, ∃ lo ∈ ({x, y, z} : Finset X), ∃ hi ∈ ({x, y, z} : Finset X),
      ∀ w ∈ ({x, y, z} : Finset X), Between r lo hi w := fun z =>
    exists_worst_best h1 _ ⟨x, by simp⟩
  choose lo hlo hi hhi hbd using hends
  have hagree : ∀ lo' hi' z, Between r lo' hi' x → Between r lo' hi' y → Between r lo' hi' z →
      K (lo z) (hi z) z = K lo' hi' z := by
    intro lo' hi' z hx hy hz
    have hall : ∀ w ∈ ({x, y, z} : Finset X), Between r lo' hi' w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [hx, hy, hz]
    have bx := hbd z x (by simp)
    have bY := hbd z y (by simp)
    obtain ⟨k1, k2, k3⟩ := hK (lo z) (hi z) bx bY
    obtain ⟨l1, l2, l3⟩ := hK lo' hi' hx hy
    have hsub : ∀ w, Between r (lo z) (hi z) w → Between r lo' hi' w := fun w hw =>
      ⟨h1.trans _ _ _ (hall _ (hhi z)).1 hw.1, h1.trans _ _ _ hw.2 (hall _ (hlo z)).2⟩
    have l4 : SimpleRepOn μ (K lo' hi') r (lo z) (hi z) := fun f g hf hg hf' hg' =>
      l3 f g hf hg (fun s => hsub _ (hf' s)) fun s => hsub _ (hg' s)
    exact k3.unique l4 h hn (hbd z _ (hhi z)) (hbd z _ (hlo z)) bx bY (hbd z z (by simp)) hxy.2
      (k1.trans l1.symm) (k2.trans l2.symm)
  refine ⟨μ, fun z => K (lo z) (hi z) z, h, hn, (hK _ _ (hbd x x (by simp)) (hbd x y (by simp))).1,
    (hK _ _ (hbd y x (by simp)) (hbd y y (by simp))).2.1, fun f g hf hg => ?_⟩
  obtain ⟨lo', -, hi', -, hB⟩ := exists_worst_best h1
    (({x, y} : Finset X) ∪ (hf.toFinset ∪ hg.toFinset)) ⟨x, by simp⟩
  have bx := hB x (by simp)
  have bY := hB y (by simp)
  have hf' : ∀ s, Between r lo' hi' (f s) := fun s => hB _ (by simp)
  have hg' : ∀ s, Between r lo' hi' (g s) := fun s => hB _ (by simp)
  have ef : (fun s => K (lo (f s)) (hi (f s)) (f s)) = fun s => K lo' hi' (f s) :=
    funext fun s => hagree lo' hi' _ bx bY (hf' s)
  have eg : (fun s => K (lo (g s)) (hi (g s)) (g s)) = fun s => K lo' hi' (g s) :=
    funext fun s => hagree lo' hi' _ bx bY (hg' s)
  rw [ef, eg]
  exact (hK lo' hi' bx bY).2.2 f g hf hg hf' hg'

theorem SimpleRep.p1_outcomes (hr : SimpleRep μ u r) (h : IsFiniteProb Set.univ μ) (F : Finset X)
    (hF : F.Nonempty) : ∃ lo ∈ F, ∃ hi ∈ F, ∀ z ∈ F, Between r lo hi z := by
  obtain ⟨hi, h1, h2⟩ := F.exists_max_image u hF
  obtain ⟨lo, h3, h4⟩ := F.exists_min_image u hF
  exact ⟨lo, h3, hi, h1, fun z hz => ⟨(hr.const h _ _).2 (h2 z hz), (hr.const h _ _).2 (h4 z hz)⟩⟩

/-- **Uniqueness**: the acts with finitely many values already determine the probability, and the
utility up to a positive affine transformation. -/
theorem simpleRep_unique (hu : SimpleRep μ u r) (h : IsFiniteProb Set.univ μ)
    (hn : IsNonAtomic Set.univ μ) (hc : ∃ x y, u x ≠ u y) (hv : SimpleRep ν v r)
    (h' : IsFiniteProb Set.univ ν) : ν = μ ∧ ∃ a > 0, ∃ b, ∀ x, v x = a * u x + b := by
  classical
  obtain ⟨x, y, hlt⟩ : ∃ x y, u y < u x := by
    obtain ⟨x, y, hxy⟩ := hc
    rcases lt_or_gt_of_ne hxy with hl | hl
    exacts [⟨y, x, hl⟩, ⟨x, y, hl⟩]
  have hxy := (hu.const_strict h x y).2 hlt
  have hlt' := (hv.const_strict h' x y).1 hxy
  have hbet : ∀ {μ : Set S → ℝ} {u : X → ℝ}, SimpleRep μ u r → IsFiniteProb Set.univ μ →
      u y < u x → RepresentsEvents Set.univ (betRel r x y) μ := by
    intro μ u hu h hlt A _ B _
    unfold betRel
    rw [hu _ _ (finite_range_bet x y A) (finite_range_bet x y B), faIntegral_bet h,
      faIntegral_bet h, add_le_add_iff_left, mul_le_mul_iff_right₀ (sub_pos.2 hlt)]
  have hμν : ν = μ := funext fun A => representsEvents_unique isSetAlgebra_univ h hn
    (hbet hu h hlt) h' (fun A hA B hB hAB => (hbet hv h' hlt' A hA B hB).1 hAB) A trivial
  subst hμν
  refine ⟨rfl, (v x - v y) / (u x - u y), div_pos (sub_pos.2 hlt') (sub_pos.2 hlt),
    v y - (v x - v y) / (u x - u y) * u y, fun z => ?_⟩
  obtain ⟨lo, hlo, hi, hhi, hB⟩ := hu.p1_outcomes h ({x, y, z} : Finset X) ⟨x, by simp⟩
  have e := (hv.on lo hi).unique
    ((hu.on lo hi).affine h (div_pos (sub_pos.2 hlt') (sub_pos.2 hlt))
      (v y - (v x - v y) / (u x - u y) * u y)) h hn (hB _ hhi) (hB _ hlo) (hB x (by simp))
    (hB y (by simp)) (hB z (by simp)) hxy.2 (by
      have : u x - u y ≠ 0 := (sub_pos.2 hlt).ne'
      field_simp
      ring) (by ring)
  exact e

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# From acts with finitely many values to all acts

Last part of the proof of Theorem 6 (Gilboa, pp. 155-161). `SimpleModel μ u r` collects what is
known after `simple_acts_utility`: `μ` and `u` represent the relation on acts with finitely many
values, and P1, P2, P6 and P7 hold. The reversed relation with utility `-u` is again such a model,
so every statement about upper bounds gives one about lower bounds.

* `SimpleModel.not_big`: by P7, an act that has a value that can be improved on an event of positive
  probability is not weakly better, given a larger event, than every outcome.
* `SimpleModel.bounded`: so the utility is bounded. With an unbounded utility there would be an act
  as in the St. Petersburg paradox that is weakly better than every outcome.
* `SimpleModel.represents`: the expected utility represents the relation on all acts.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-- A relation with P1, P2, P6 and P7 whose restriction to acts with finitely many values is given
by expected utility. -/
structure SimpleModel (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop) : Prop where
  prob : IsFiniteProb Set.univ μ
  nonAtomic : IsNonAtomic Set.univ μ
  p1 : AxiomP1 r
  p2 : AxiomP2 r
  p6 : AxiomP6 r
  p7 : AxiomP7 r
  rep : SimpleRep μ u r

theorem faIntegral_neg (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) :
    faIntegral μ (fun s => -k s) = -faIntegral μ k := by
  have := faIntegral_mul h hk (-1)
  simpa only [neg_one_mul] using this

theorem splice_self (f : S → X) (A : Set S) : splice f f A = f := by
  funext s
  by_cases hs : s ∈ A
  · rw [splice_mem _ _ hs]
  · rw [splice_notMem _ _ hs]

theorem splice_univ (f g : S → X) : splice f g Set.univ = g :=
  funext fun _ => splice_mem _ _ trivial

/-- Two conditional preferences on disjoint events combine: the sure-thing principle for a common
background. -/
theorem condPref_union (h1 : AxiomP1 r) {f g : S → X} {A B : Set S} (hd : Disjoint A B)
    (hA : CondPref r A f g) (hB : CondPref r B f g) : CondPref r (A ∪ B) f g := by
  intro k
  have e1 : splice (splice k f B) f A = splice k f (A ∪ B) := by
    funext s
    by_cases ha : s ∈ A <;> by_cases hb : s ∈ B <;> simp [splice, ha, hb]
  have e2 : splice (splice k g A) f B = splice (splice k f B) g A := by
    funext s
    by_cases ha : s ∈ A
    · have hb : s ∉ B := Set.disjoint_left.1 hd ha
      simp [splice, ha, hb]
    · by_cases hb : s ∈ B <;> simp [splice, ha, hb]
  have e3 : splice (splice k g A) g B = splice k g (A ∪ B) := by
    funext s
    by_cases ha : s ∈ A <;> by_cases hb : s ∈ B <;> simp [splice, ha, hb]
  have h3 := hA (splice k f B)
  have h4 := hB (splice k g A)
  rw [e1] at h3
  rw [e2, e3] at h4
  exact h1.trans _ _ _ h3 h4

theorem condPref_empty (h1 : AxiomP1 r) (f g : S → X) : CondPref r ∅ f g := by
  intro k
  have e : ∀ f : S → X, splice k f ∅ = k := fun f =>
    funext fun s => splice_notMem _ _ (Set.notMem_empty s)
  rw [e, e]
  exact pref_refl h1 k

theorem condPref_cover (h1 : AxiomP1 r) {f g : S → X} {T : Type*} (v : S → T) (F : Finset T)
    (hF : ∀ s, v s ∈ F) (hc : ∀ t ∈ F, CondPref r (v ⁻¹' {t}) f g) : r f g := by
  classical
  have key : ∀ G : Finset T, G ⊆ F → CondPref r (v ⁻¹' G) f g := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      simpa using condPref_empty h1 f g
    | insert a G ha ih =>
      intro hG
      have e : v ⁻¹' (insert a G : Finset T) = v ⁻¹' {a} ∪ v ⁻¹' G := by
        ext s
        simp
      rw [e]
      refine condPref_union h1 (Set.disjoint_left.2 fun s hs ht => ha ?_)
        (hc a (hG (Finset.mem_insert_self a G)))
        (ih fun t ht => hG (Finset.mem_insert_of_mem ht))
      have h1 : v s = a := hs
      exact Finset.mem_coe.1 (h1 ▸ ht)
  have h2 := key F subset_rfl f
  rwa [show v ⁻¹' (F : Set T) = Set.univ from Set.eq_univ_of_forall fun s => hF s, splice_univ,
    splice_univ] at h2

/-- **An act as in the St. Petersburg paradox**: for a non-atomic probability and any sequence of
outcomes there is an act that gives the `n`-th outcome with probability `(1 / 2) ^ (n + 1)`. -/
theorem exists_petersburg_act (hn : IsNonAtomic Set.univ μ) (h : IsFiniteProb Set.univ μ)
    (z : ℕ → X) : ∃ (f : S → X) (D : ℕ → Set S), (∀ n, μ (D n) = (1 / 2) ^ (n + 1)) ∧
      (∀ m n, m < n → Disjoint (D m) (D n)) ∧ (∀ n, ∀ s ∈ D n, f s = z n) ∧
      ∀ s, ∃ m, f s = z m := by
  classical
  obtain ⟨R, hR0, hR⟩ := exists_seq_of_step (α := ℕ × Set S)
    (p := fun p => μ p.2 = (1 / 2) ^ p.1)
    (q := fun p p' => p'.1 = p.1 + 1 ∧ p'.2 ⊆ p.2) (0, Set.univ) (by simp [h.univ_eq]) (by
      rintro ⟨n, A⟩ hA
      obtain ⟨B, hB, hm⟩ := prob_part hn h A (t := (1 / 2) ^ (n + 1)) (by positivity) (by
        change μ A = _ at hA
        rw [hA]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))
      exact ⟨(n + 1, B), hm, rfl, hB⟩)
  have hR1 : ∀ n, (R n).1 = n := by
    intro n
    induction n with
    | zero => rw [hR0]
    | succ n ih => rw [(hR n).2.1, ih]
  have hRm : ∀ n, μ (R n).2 = (1 / 2) ^ n := fun n => by rw [(hR n).1, hR1]
  have hRs : Antitone fun n => (R n).2 := antitone_nat_of_succ_le fun n => (hR n).2.2
  let f : S → X := fun s => if h : ∃ n, s ∉ (R n).2 then z (Nat.find h - 1) else z 0
  refine ⟨f, fun n => (R n).2 \ (R (n + 1)).2, fun n => ?_, fun m n hmn => ?_, fun n s hs => ?_,
    fun s => ?_⟩
  · have := prob_split h (R n).2 (R (n + 1)).2
    rw [Set.inter_eq_self_of_subset_right (hR n).2.2, hRm, hRm] at this
    rw [pow_succ] at this ⊢
    linarith
  · exact Set.disjoint_left.2 fun s hs hs' => hs.2 (hRs hmn hs'.1)
  · have hex : ∃ n, s ∉ (R n).2 := ⟨n + 1, hs.2⟩
    have : Nat.find hex = n + 1 := by
      rw [Nat.find_eq_iff]
      exact ⟨hs.2, fun m hm => not_not.2 (hRs (Nat.lt_succ_iff.1 hm) hs.1)⟩
    simp only [f, hex, ↓reduceDIte, this, Nat.add_sub_cancel]
  · by_cases hs : ∃ n, s ∉ (R n).2
    · exact ⟨_, by simp only [f, hs, ↓reduceDIte]; rfl⟩
    · exact ⟨0, by simp only [f, hs, ↓reduceDIte]⟩

namespace SimpleModel

/-- The reversed relation is a model with the negative utility. -/
theorem dual (M : SimpleModel μ u r) : SimpleModel μ (fun x => -u x) (fun f g => r g f) where
  prob := M.prob
  nonAtomic := M.nonAtomic
  p1 := ⟨fun f g => (M.p1.complete f g).symm, fun f g k h1 h2 => M.p1.trans _ _ _ h2 h1⟩
  p2 := fun f g k k' A => M.p2 g f k k' A
  p6 := by
    intro f g k hfg
    obtain ⟨n, P, hP, hi⟩ := M.p6 g f k hfg
    exact ⟨n, P, hP, fun i => ⟨(hi i).2, (hi i).1⟩⟩
  p7 := fun f g A => ⟨(M.p7 f g A).2, (M.p7 f g A).1⟩
  rep := by
    intro f g hf hg
    have hbf := bounded_of_finite_range u hf
    have hbg := bounded_of_finite_range u hg
    change r g f ↔ faIntegral μ (fun s => -u (g s)) ≤ faIntegral μ (fun s => -u (f s))
    rw [M.rep g f hg hf, faIntegral_neg M.prob hbf, faIntegral_neg M.prob hbg, neg_le_neg_iff]

theorem cond_iff (M : SimpleModel μ u r) {f g : S → X} (hf : (Set.range f).Finite)
    (hg : (Set.range g).Finite) (A : Set S) : CondPref r A f g ↔
      evInt μ (fun s => u (g s)) A ≤ evInt μ (fun s => u (f s)) A := by
  have hbf := bounded_of_finite_range u hf
  have hbg := bounded_of_finite_range u hg
  rw [condPref_iff_splice M.p2 A f g f, M.rep _ _ (finite_range_splice hf hf A)
    (finite_range_splice hf hg A), faIntegral_splice M.prob u hbf hbf,
    faIntegral_splice M.prob u hbf hbg, add_le_add_iff_left]

theorem cond_const (M : SimpleModel μ u r) {f : S → X} (hf : (Set.range f).Finite) (x : X)
    (A : Set S) : (CondPref r A f (constAct S x) ↔ u x * μ A ≤ evInt μ (fun s => u (f s)) A) ∧
      (CondPref r A (constAct S x) f ↔ evInt μ (fun s => u (f s)) A ≤ u x * μ A) := by
  have e : evInt μ (fun s => u (constAct S x s)) A = u x * μ A := evInt_const M.prob (u x) A
  rw [M.cond_iff hf (finite_range_const x), M.cond_iff (finite_range_const x) hf, e]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem const_cond_const (M : SimpleModel μ u r) (x y : X) (A : Set S) :
    CondPref r A (constAct S x) (constAct S y) ↔ u y * μ A ≤ u x * μ A := by
  have e : evInt μ (fun s => u (constAct S x s)) A = u x * μ A := evInt_const M.prob (u x) A
  rw [(M.cond_const (finite_range_const x) y A).1, e]

theorem cond_total (M : SimpleModel μ u r) {A : Set S} {f g : S → X} (h : ¬ CondPref r A f g) :
    CondPref r A g f := by
  rw [condPref_iff_splice M.p2 A f g f] at h
  rw [condPref_iff_splice M.p2 A g f f]
  exact (M.p1.complete _ _).resolve_right h

/-- Events of probability zero are null, for all acts. -/
theorem null (M : SimpleModel μ u r) {A : Set S} (hA : μ A = 0) : IsNullEvent r A := by
  have key : ∀ f g, CondPref r A f g := by
    refine fun f g => (M.p7 f g A).1 fun s _ => (M.p7 (constAct S (g s)) f A).2 fun t _ => ?_
    rw [M.const_cond_const, hA, mul_zero, mul_zero]
  exact fun f g => ⟨key f g, key g f⟩

/-- **P7 rules out unbeatable acts**: if `f` has the value `y` on a part `W` of `T` with positive
probability and some outcome is better than `y`, then `f` is not weakly better given `T` than all
outcomes. -/
theorem not_big (M : SimpleModel μ u r) {T W : Set S} (hW : W ⊆ T) (hp : 0 < μ W) {f : S → X}
    {y x : X} (hf : ∀ s ∈ W, f s = y) (hlt : u y < u x) :
    ∃ z, ¬ CondPref r T f (constAct S z) := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have h1 := (M.p7 f (splice f (constAct S x) W) T).1 fun s _ => hc _
  have h2 := h1 f
  have e : splice f (splice f (constAct S x) W) T = splice f (constAct S x) W := by
    funext s
    by_cases hs : s ∈ T
    · rw [splice_mem _ _ hs]
    · rw [splice_notMem _ _ hs, splice_notMem _ _ fun h => hs (hW h)]
  rw [splice_self, e] at h2
  have h3 : r (constAct S y) (bet x y W) := by
    refine (sure_thing M.p2 W (fun s hs => ⟨hf s hs, ?_⟩) fun s hs => ⟨?_, ?_⟩).1 h2
    · rw [splice_mem _ _ hs, bet_mem hs]
      rfl
    · rw [splice_notMem _ _ hs]
    · rw [bet_notMem hs]
  have h4 := (M.rep _ _ (finite_range_const y) (finite_range_bet x y W)).1 h3
  have e2 : faIntegral μ (fun s => u (constAct S y s)) = u y := faIntegral_const M.prob (u y)
  rw [faIntegral_bet M.prob, e2] at h4
  nlinarith [mul_pos (sub_pos.2 hlt) hp]

/-- **The utility is bounded above** (Gilboa, p. 156). Otherwise some act, built as in the
St. Petersburg paradox, is weakly better than every outcome although it can still be improved on an
event of positive probability, and this contradicts P7. -/
theorem bddAbove (M : SimpleModel μ u r) : ∃ C, ∀ x, u x ≤ C := by
  classical
  by_contra hc
  simp only [not_exists, not_forall, not_le] at hc
  have h := M.prob
  obtain ⟨w, -⟩ := hc 0
  choose z hz using fun m : ℕ => hc (u w + m * 2 ^ (m + 1))
  obtain ⟨f, D, hD, -, hfD, hfz⟩ := exists_petersburg_act M.nonAtomic h z
  have hge : ∀ s, u w ≤ u (f s) := by
    intro s
    obtain ⟨m, hm⟩ := hfz s
    rw [hm]
    have : (0 : ℝ) ≤ m * 2 ^ (m + 1) := by positivity
    linarith [hz m]
  -- `f` is weakly better than every outcome
  have hbig : ∀ x, CondPref r Set.univ f (constAct S x) := by
    intro x k
    rw [splice_univ, splice_univ]
    obtain ⟨n, hn⟩ := exists_nat_ge (u x - u w)
    have h1 := (M.p7 (constAct S w) f (D n)ᶜ).2 fun s _ =>
      (M.const_cond_const _ _ _).2 (mul_le_mul_of_nonneg_right (hge s) (prob_nonneg h _))
    have h2 := h1 f
    have e : splice f (constAct S w) (D n)ᶜ = bet (z n) w (D n) := by
      funext s
      by_cases hs : s ∈ D n
      · rw [splice_notMem _ _ (show s ∉ (D n)ᶜ from fun h => h hs), bet_mem hs, hfD n s hs]
      · rw [splice_mem _ _ (show s ∈ (D n)ᶜ from hs), bet_notMem hs]
        rfl
    rw [splice_self, e] at h2
    refine M.p1.trans _ _ _ h2
      ((M.rep _ _ (finite_range_bet _ _ _) (finite_range_const x)).2 ?_)
    have e2 : faIntegral μ (fun s => u (constAct S x s)) = u x := faIntegral_const h (u x)
    rw [e2, faIntegral_bet h, hD]
    have h3 := hz n
    have h4 : (n : ℝ) ≤ (u (z n) - u w) * (1 / 2) ^ (n + 1) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨x, hx⟩ := hc (u (z 0))
  obtain ⟨y, hy⟩ := M.not_big (Set.subset_univ (D 0)) (by rw [hD]; positivity) (hfD 0) hx
  exact hy (hbig y)

/-- **The utility is bounded** (Gilboa, p. 156): this uses P7, for the act and for the reversed
relation. -/
theorem bounded (M : SimpleModel μ u r) : IsBoundedFn u := by
  obtain ⟨C, hC⟩ := M.bddAbove
  obtain ⟨D, hD⟩ := M.dual.bddAbove
  refine ⟨max C D, fun x => abs_le.2 ⟨?_, (hC x).trans (le_max_left _ _)⟩⟩
  have h1 := hD x
  have h2 := le_max_right C D
  linarith

/-- An act whose values are at most `x` is weakly worse than some act with two values and nearly
the same expected utility. -/
theorem upper_approx (M : SimpleModel μ u r) {f : S → X} {x y : X} (hlt : u y < u x)
    (hx : ∀ s, u (f s) ≤ u x) {δ : ℝ} (hδ : 0 < δ) (hy : ∀ s, u y ≤ u (f s) + δ) :
    ∃ q : S → X, (Set.range q).Finite ∧ r q f ∧
      faIntegral μ (fun s => u (q s)) ≤ faIntegral μ (fun s => u (f s)) + δ := by
  classical
  have h := M.prob
  have hb : IsBoundedFn fun s => u (f s) := bounded_act M.bounded f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let φ : ℝ → ℝ := fun c => min (u x) (max (u y) (c + 1 / (n + 1)))
  let v : S → ℝ := fun s => φ (staircase n (fun s => u (f s)) s)
  have hvfin : (Set.range v).Finite := ((staircase_finite n hb).image φ).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, rfl⟩)
  have hv1 : ∀ s, u (f s) ≤ v s := fun s =>
    le_min (hx s) ((le_staircase n (fun s => u (f s)) s).trans (le_max_right _ _))
  have hv2 : ∀ s, v s ≤ u (f s) + δ := fun s =>
    (min_le_right _ _).trans (max_le (hy s) (by
      have := staircase_le n (fun s => u (f s)) s
      linarith))
  have hv3 : ∀ s, u y ≤ v s ∧ v s ≤ u x := fun s =>
    ⟨le_min hlt.le (le_max_left _ _), min_le_left _ _⟩
  have hD : 0 < u x - u y := sub_pos.2 hlt
  have hex : ∀ c : ℝ, ∃ E ⊆ v ⁻¹' {c}, (u x - u y) * μ E = (c - u y) * μ (v ⁻¹' {c}) := by
    intro c
    rcases Set.eq_empty_or_nonempty (v ⁻¹' {c}) with he | ⟨s, hs⟩
    · exact ⟨∅, Set.empty_subset _, by rw [he, prob_empty h, mul_zero, mul_zero]⟩
    · have hc : v s = c := hs
      have h3 := hv3 s
      rw [hc] at h3
      have hp := prob_nonneg h (v ⁻¹' {c})
      obtain ⟨E, hE, hm⟩ := prob_part M.nonAtomic h (v ⁻¹' {c})
        (t := (c - u y) / (u x - u y) * μ (v ⁻¹' {c}))
        (mul_nonneg (div_nonneg (by linarith) hD.le) hp)
        (mul_le_of_le_one_left hp ((div_le_one hD).2 (by linarith)))
      exact ⟨E, hE, by rw [hm, ← mul_assoc, mul_div_cancel₀ _ hD.ne']⟩
  choose E hE hEm using hex
  let A : Set S := {s | s ∈ E (v s)}
  have hA : ∀ c, v ⁻¹' {c} ∩ A = E c := by
    intro c
    ext s
    constructor
    · rintro ⟨hs, hs'⟩
      have hc : v s = c := hs
      exact hc ▸ hs'
    · intro hs
      have hc : v s = c := hE c hs
      exact ⟨hc, show s ∈ E (v s) from hc.symm ▸ hs⟩
  have hcell : ∀ c, evInt μ (fun s => u (bet x y A s)) (v ⁻¹' {c}) = c * μ (v ⁻¹' {c}) := by
    intro c
    rw [evInt_bet h, hA, hEm]
    ring
  have hqf := finite_range_bet (S := S) x y A
  have hmem : ∀ s, v s ∈ hvfin.toFinset := fun s => by simp
  refine ⟨bet x y A, hqf, ?_, ?_⟩
  · refine condPref_cover M.p1 v hvfin.toFinset hmem fun c _ => (M.p7 _ _ _).1 fun s hs => ?_
    rw [(M.cond_const hqf _ _).1, hcell]
    have hc : v s = c := hs
    exact mul_le_mul_of_nonneg_right (hc ▸ hv1 s) (prob_nonneg h _)
  · have hvb : IsBoundedFn v := IsBoundedFn.of_finite hvfin
    have hsum : ∀ k : S → ℝ, IsBoundedFn k →
        faIntegral μ k = ∑ c ∈ hvfin.toFinset, evInt μ k (v ⁻¹' {c}) := by
      intro k hk
      have := evInt_fibers h hk v Set.univ hvfin.toFinset
      simp only [Set.univ_inter] at this
      rw [← this, ← evInt_univ,
        show v ⁻¹' (hvfin.toFinset : Set ℝ) = Set.univ from
          Set.eq_univ_of_forall fun s => hmem s]
    have e : faIntegral μ (fun s => u (bet x y A s)) = faIntegral μ v := by
      rw [hsum _ (bounded_of_finite_range u hqf), hsum v hvb]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hcell, ← evInt_const h]
      exact (evInt_congr fun s hs => hs).symm
    rw [e]
    have := faIntegral_mono h hvb (hb.add (bounded_const δ)) hv2
    rwa [faIntegral_add h hb (bounded_const δ), faIntegral_const h] at this

/-- An act with finitely many values and larger expected utility is weakly better. -/
theorem upper (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) {f p : S → X}
    (hp : (Set.range p).Finite)
    (hlt : faIntegral μ (fun s => u (f s)) < faIntegral μ (fun s => u (p s))) : r p f := by
  classical
  have h := M.prob
  have hbu := M.bounded
  have hbf := bounded_act hbu f
  obtain ⟨x₀, y₀, h0⟩ := hc
  set ε := (faIntegral μ (fun s => u (p s)) - faIntegral μ (fun s => u (f s))) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  -- outcomes close to the best and to the worst
  obtain ⟨x, hx0, hx⟩ : ∃ x, u x₀ ≤ u x ∧ ∀ z, u z ≤ u x + ε := by
    obtain ⟨C, hC⟩ := hbu
    have hbd : BddAbove (Set.range u) := ⟨C, by rintro _ ⟨z, rfl⟩; exact (abs_le.1 (hC z)).2⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (s := Set.range u) ⟨u x₀, x₀, rfl⟩
      (sub_lt_self (sSup (Set.range u)) hε0)
    rcases le_total (u x₀) (u x) with hle | hle
    · exact ⟨x, hle, fun z => by linarith [le_csSup hbd (Set.mem_range_self z)]⟩
    · exact ⟨x₀, le_rfl, fun z => by linarith [le_csSup hbd (Set.mem_range_self z)]⟩
  obtain ⟨y, hy0, hy⟩ : ∃ y, u y ≤ u y₀ ∧ ∀ z, u y ≤ u z + ε := by
    obtain ⟨C, hC⟩ := hbu
    have hbd : BddBelow (Set.range u) := ⟨-C, by rintro _ ⟨z, rfl⟩; exact (abs_le.1 (hC z)).1⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (s := Set.range u) ⟨u y₀, y₀, rfl⟩
      (lt_add_of_pos_right (sInf (Set.range u)) hε0)
    rcases le_total (u y) (u y₀) with hle | hle
    · exact ⟨y, hle, fun z => by linarith [csInf_le hbd (Set.mem_range_self z)]⟩
    · exact ⟨y₀, le_rfl, fun z => by linarith [csInf_le hbd (Set.mem_range_self z)]⟩
  -- it is enough to find an act that is better than `f`, has a best value and is not much better
  have finish : ∀ (g : S → X) (x' : X), u x ≤ u x' → (∀ s, u (g s) ≤ u x') →
      (∀ s, u (g s) ≤ u (f s) + ε) → StrictPart r p g := by
    intro g x' hx' hg hgf
    obtain ⟨q, hq, hqg, hqi⟩ := M.upper_approx (by linarith : u y < u x') hg hε0 fun s => hy _
    have h1 := faIntegral_mono h (bounded_act hbu g) (hbf.add (bounded_const ε)) hgf
    rw [faIntegral_add h hbf (bounded_const ε), faIntegral_const h] at h1
    have h2 : faIntegral μ (fun s => u (q s)) < faIntegral μ (fun s => u (p s)) := by
      rw [hε] at h1 hqi
      linarith
    exact strict_pref_trans M.p1 ⟨(M.rep p q hp hq).2 h2.le, fun h' =>
      absurd ((M.rep q p hq hp).1 h') (not_le.2 h2)⟩ hqg
  by_contra hn
  have hs : StrictPart r f p := strict_of_not M.p1 hn
  let T : Set S := {s | u x < u (f s)}
  rcases (prob_nonneg h T).eq_or_lt with hT | hT
  · have h1 := (M.null hT.symm f (constAct S x)).2 f
    rw [splice_self] at h1
    refine (finish (splice f (constAct S x) T) x le_rfl (fun s => ?_) fun s => ?_).2
      (M.p1.trans _ _ _ h1 hs.1)
    · by_cases hsT : s ∈ T
      · rw [splice_mem _ _ hsT]
        exact le_rfl
      · rw [splice_notMem _ _ hsT]
        exact not_lt.1 hsT
    · by_cases hsT : s ∈ T
      · rw [splice_mem _ _ hsT]
        have : u x < u (f s) := hsT
        change u x ≤ _
        linarith
      · rw [splice_notMem _ _ hsT]
        linarith
  · obtain ⟨n, P, hP, hi⟩ := M.p6 _ _ (constAct S y) hs
    obtain ⟨i, hi'⟩ := exists_cell_pos h hP hT
    set f' := splice f (constAct S y) (P i) with hf'
    obtain ⟨z, hz⟩ := M.not_big (T := T) (W := T ∩ P i) Set.inter_subset_left hi' (f := f')
      (y := y) (x := x) (fun s hs => splice_mem _ _ hs.2) (by linarith)
    have h1 := M.cond_total hz f'
    rw [splice_self] at h1
    refine (finish (splice f' (constAct S z) T) (if u x ≤ u z then z else x) ?_ (fun s => ?_)
      fun s => ?_).2 (M.p1.trans _ _ _ h1 (hi i).1.1)
    · split_ifs with hc
      exacts [hc, le_rfl]
    · have h2 : u x ≤ u (if u x ≤ u z then z else x) := by
        split_ifs with hc
        exacts [hc, le_rfl]
      by_cases hsT : s ∈ T
      · rw [splice_mem _ _ hsT]
        change u z ≤ _
        split_ifs with hc
        exacts [le_rfl, (not_le.1 hc).le]
      · rw [splice_notMem _ _ hsT]
        refine le_trans ?_ h2
        by_cases hsP : s ∈ P i
        · rw [hf', splice_mem _ _ hsP]
          change u y ≤ _
          linarith
        · rw [hf', splice_notMem _ _ hsP]
          exact not_lt.1 hsT
    · by_cases hsT : s ∈ T
      · rw [splice_mem _ _ hsT]
        have h3 : u x < u (f s) := hsT
        change u z ≤ _
        linarith [hx z]
      · rw [splice_notMem _ _ hsT]
        by_cases hsP : s ∈ P i
        · rw [hf', splice_mem _ _ hsP]
          exact hy _
        · rw [hf', splice_notMem _ _ hsP]
          linarith

/-- An act with finitely many values and smaller expected utility is weakly worse. -/
theorem lower (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) {f p : S → X}
    (hp : (Set.range p).Finite)
    (hlt : faIntegral μ (fun s => u (p s)) < faIntegral μ (fun s => u (f s))) : r f p := by
  obtain ⟨x, y, hxy⟩ := hc
  refine M.dual.upper ⟨y, x, neg_lt_neg hxy⟩ hp ?_
  rw [faIntegral_neg M.prob (bounded_act M.bounded f),
    faIntegral_neg M.prob (bounded_act M.bounded p)]
  exact neg_lt_neg hlt

/-- Larger expected utility means strict preference. -/
theorem strict (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) {f g : S → X}
    (hlt : faIntegral μ (fun s => u (g s)) < faIntegral μ (fun s => u (f s))) :
    StrictPart r f g := by
  have h := M.prob
  have hb := M.bounded
  obtain ⟨t₂, ht₂, ht₂'⟩ := exists_between hlt
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_between ht₂
  obtain ⟨lo, hlo⟩ : ∃ lo, u lo < t₁ := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have := faIntegral_mono h (bounded_const t₁) (bounded_act hb g) fun s => hn (g s)
    rw [faIntegral_const h] at this
    linarith
  obtain ⟨hi, hhi⟩ : ∃ hi, t₂ < u hi := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have := faIntegral_mono h (bounded_act hb f) (bounded_const t₂) fun s => hn (f s)
    rw [faIntegral_const h] at this
    linarith
  have hD : 0 < u hi - u lo := by linarith
  have hval : ∀ t, u lo < t → t < u hi → ∃ p : S → X, (Set.range p).Finite ∧
      faIntegral μ (fun s => u (p s)) = t := by
    intro t h1 h2
    obtain ⟨A, -, hA⟩ := prob_part M.nonAtomic h Set.univ (t := (t - u lo) / (u hi - u lo))
      (div_nonneg (by linarith) hD.le) (by
        rw [h.univ_eq, div_le_one hD]
        linarith)
    refine ⟨bet hi lo A, finite_range_bet _ _ _, ?_⟩
    rw [faIntegral_bet h, hA, mul_div_cancel₀ _ hD.ne']
    ring
  obtain ⟨p, hp, hpt⟩ := hval t₁ hlo (by linarith)
  obtain ⟨q, hq, hqt⟩ := hval t₂ (by linarith) hhi
  have h1 := M.upper hc (f := g) hp (by rw [hpt]; exact ht₁)
  have h2 := M.lower hc (f := f) hq (by rw [hqt]; exact ht₂')
  have h3 : StrictPart r q p := by
    unfold StrictPart
    rw [M.rep q p hq hp, M.rep p q hp hq, hpt, hqt]
    exact ⟨ht₁'.le, not_le.2 ht₁'⟩
  exact pref_strict_trans M.p1 h2 (strict_pref_trans M.p1 h3 h1)

/-- Equal expected utility means weak preference, in both directions; P6 breaks a tie otherwise. -/
theorem tie (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) {f g : S → X}
    (he : faIntegral μ (fun s => u (f s)) = faIntegral μ (fun s => u (g s))) : r f g := by
  have h := M.prob
  have hb := M.bounded
  by_contra hn
  have hs : StrictPart r g f := strict_of_not M.p1 hn
  obtain ⟨x₀, y₀, h0⟩ := id hc
  have hconst : ∀ (z : X) {n : ℕ} {P : Fin n → Set S}, IsEventPartition P →
      ∑ i, evInt μ (fun s => u (constAct S z s)) (P i) = u z := fun z n P hP =>
    (evInt_partition h (bounded_const (u z)) hP).trans (faIntegral_const h (u z))
  rcases lt_or_ge (u y₀) (faIntegral μ fun s => u (g s)) with hV | hV
  · obtain ⟨n, P, hP, hi⟩ := M.p6 _ _ (constAct S y₀) hs
    obtain ⟨i, -, hlt⟩ : ∃ i ∈ Finset.univ, evInt μ (fun s => u (constAct S y₀ s)) (P i) <
        evInt μ (fun s => u (g s)) (P i) := by
      refine Finset.exists_lt_of_sum_lt ?_
      rwa [hconst y₀ hP, evInt_partition h (bounded_act hb g) hP]
    refine (hi i).1.2 (M.strict hc ?_).1
    rw [he, faIntegral_splice h u (bounded_act hb _) (bounded_act hb _),
      ← evInt_compl h (bounded_act hb g) (P i)]
    linarith
  · obtain ⟨n, P, hP, hi⟩ := M.p6 _ _ (constAct S x₀) hs
    obtain ⟨i, -, hlt⟩ : ∃ i ∈ Finset.univ, evInt μ (fun s => u (f s)) (P i) <
        evInt μ (fun s => u (constAct S x₀ s)) (P i) := by
      refine Finset.exists_lt_of_sum_lt ?_
      rw [hconst x₀ hP, evInt_partition h (bounded_act hb f) hP]
      linarith
    refine (hi i).2.2 (M.strict hc ?_).1
    rw [← he, faIntegral_splice h u (bounded_act hb _) (bounded_act hb _),
      ← evInt_compl h (bounded_act hb f) (P i)]
    linarith

/-- **Expected utility for all acts** (Gilboa, p. 161): under P7 the representation extends from the
acts with finitely many values to all acts. -/
theorem represents (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) : RepresentsEU μ u r := by
  intro f g
  constructor
  · intro hr
    by_contra hn
    exact (M.strict hc (not_le.1 hn)).2 hr
  · intro hle
    rcases hle.eq_or_lt with he | hlt
    · exact M.tie hc he.symm
    · exact (M.strict hc hlt).1

end SimpleModel

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Savage's theorem

Gilboa, Sections 11.4.3 and 11.5, pp. 154-156, and the remarks on P5 and P7, pp. 146-150.

* `theorem_5`: for a finite set of outcomes, P1-P6 hold if and only if the relation is given by
  expected utility for a non-atomic finitely additive probability and a utility that is not
  constant. `theorem_5_unique` is the uniqueness statement.
* `theorem_6` and `theorem_6_unique`: for any set of outcomes, with P7 and a bounded utility.
* `claim_11_5_null_events`: null events are the events of probability zero.
* `claim_11_5_utility_bounded`: under P1-P7 every utility is bounded.
* `claim_11_3_without_P5`: the version without P5.
* `claim_11_3_P7_finite`: for finitely many outcomes P7 follows from the other axioms.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ ν : Set S → ℝ} {u v : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-! ### Two outcomes that are not equivalent -/

/-- If all outcomes are equivalent, P3 makes every act with finitely many values equivalent to an
outcome. -/
theorem finite_act_indiff (h1 : AxiomP1 r) (h3 : AxiomP3 r) (hall : ∀ x y : X, OutPref r x y)
    {f : S → X} (hf : (Set.range f).Finite) (y : X) : IndiffPart r f (constAct S y) := by
  classical
  have key : ∀ F : Finset X,
      IndiffPart r (splice (constAct S y) f (f ⁻¹' F)) (constAct S y) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have e : splice (constAct S y) f (f ⁻¹' (∅ : Finset X)) = constAct S y :=
        funext fun s => splice_notMem _ _ (by simp)
      rw [e]
      exact indiff_refl h1 _
    | insert a F ha ih =>
      set m := splice (constAct S y) f (f ⁻¹' F) with hm
      have e1 : splice (constAct S y) f (f ⁻¹' (insert a F : Finset X)) =
          splice m (constAct S a) (f ⁻¹' {a}) := by
        funext s
        by_cases hs : f s = a
        · rw [splice_mem _ _ (show s ∈ f ⁻¹' {a} from hs), splice_mem _ _ (by simp [hs]), hs]
          rfl
        · rw [splice_notMem _ _ (show s ∉ f ⁻¹' {a} from hs), hm]
          by_cases hF : f s ∈ F
          · rw [splice_mem _ _ (show s ∈ f ⁻¹' (F : Set X) from hF),
              splice_mem _ _ (by simp [hF])]
          · rw [splice_notMem _ _ (show s ∉ f ⁻¹' (F : Set X) from hF),
              splice_notMem _ _ (by simp [hF, hs])]
      have e2 : splice m (constAct S y) (f ⁻¹' {a}) = m := by
        funext s
        by_cases hs : f s = a
        · rw [splice_mem _ _ (show s ∈ f ⁻¹' {a} from hs), hm,
            splice_notMem _ _ (show s ∉ f ⁻¹' (F : Set X) from fun h => ha (by
              have h' : f s ∈ F := h
              rwa [hs] at h'))]
        · rw [splice_notMem _ _ (show s ∉ f ⁻¹' {a} from hs)]
      have h4 : IndiffPart r (splice m (constAct S a) (f ⁻¹' {a})) m := by
        have h5 := splice_const_mono h3 (hall a y) m (f ⁻¹' {a})
        have h6 := splice_const_mono h3 (hall y a) m (f ⁻¹' {a})
        rw [e2] at h5 h6
        exact ⟨h5, h6⟩
      rw [e1]
      exact indiff_trans h1 h4 ih
  have h2 := key hf.toFinset
  rwa [show splice (constAct S y) f (f ⁻¹' hf.toFinset) = f from
    funext fun s => splice_mem _ _ (by simp)] at h2

theorem outcomes_of_acts (h1 : AxiomP1 r) (h5 : AxiomP5 r)
    (h : (∀ x y : X, OutPref r x y) → ∀ (f : S → X) (y : X), IndiffPart r f (constAct S y)) :
    ∃ x y, StrictPart r (constAct S x) (constAct S y) := by
  by_contra hn
  simp only [not_exists] at hn
  have hall : ∀ x y : X, OutPref r x y := by
    intro x y
    by_contra hxy
    exact hn y x (strict_of_not h1 hxy)
  obtain ⟨f, g, hfg⟩ := h5
  have hne : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    have : f = g := funext fun s => (hS.false s).elim
    exact hfg.2 (this ▸ hfg.1)
  obtain ⟨s⟩ := hne
  exact hfg.2 (h1.trans _ _ _ (h hall g (f s)).1 (h hall f (f s)).2)

/-- With finitely many outcomes, P5 gives two outcomes `x ≻ y`. -/
theorem exists_better_outcome_finite [Finite X] (h1 : AxiomP1 r) (h3 : AxiomP3 r)
    (h5 : AxiomP5 r) : ∃ x y, StrictPart r (constAct S x) (constAct S y) :=
  outcomes_of_acts h1 h5 fun hall _ y => finite_act_indiff h1 h3 hall (Set.toFinite _) y

/-- With P7, P5 gives two outcomes `x ≻ y`, for every set of outcomes. -/
theorem exists_better_outcome (h1 : AxiomP1 r) (h5 : AxiomP5 r) (h7 : AxiomP7 r)
    (h3 : AxiomP3 r) : ∃ x y, StrictPart r (constAct S x) (constAct S y) := by
  refine outcomes_of_acts h1 h5 fun hall f y => ?_
  have hc : ∀ a b, CondPref r Set.univ (constAct S a) (constAct S b) := fun a b k =>
    splice_const_mono h3 (hall a b) k _
  have h8 := (h7 (constAct S y) f Set.univ).1 (fun s _ => hc _ _) f
  have h9 := (h7 (constAct S y) f Set.univ).2 (fun s _ => hc _ _) f
  rw [splice_univ, splice_univ] at h8 h9
  exact ⟨h9, h8⟩

theorem RepresentsEU.simple (hr : RepresentsEU μ u r) : SimpleRep μ u r := fun f g _ _ => hr f g

/-! ### Theorem 5 -/

/-- **Theorem 5** (Savage; Gilboa, p. 155). Let the set of outcomes be finite. The relation
satisfies P1-P6 if and only if there are a non-atomic finitely additive probability on all subsets
of `S` and a utility that is not constant whose expectation represents it. -/
theorem theorem_5 [Finite X] : (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧
      AxiomP6 r) ↔
    ∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
      (∃ x y, u x ≠ u y) ∧ ∀ f g, r f g ↔
        faIntegral μ (fun s => u (f s)) ≥ faIntegral μ (fun s => u (g s)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨x, y, hxy⟩ := exists_better_outcome_finite h1 h3 h5
    obtain ⟨μ, u, h, hn, hx, hy, hr⟩ := simple_acts_utility h1 h2 h3 h4 h6 hxy
    exact ⟨μ, u, h, hn, ⟨x, y, by rw [hx, hy]; norm_num⟩, fun f g =>
      hr f g (Set.toFinite _) (Set.toFinite _)⟩
  · rintro ⟨μ, u, h, hn, hc, hr'⟩
    have hb : IsBoundedFn u := IsBoundedFn.of_finite (Set.toFinite _)
    have hr : RepresentsEU μ u r := hr'
    exact ⟨hr.p1, hr.p2 h hb, hr.p3 h hb, hr.p4 h, hr.p5 h hc, hr.p6 h hn hb⟩

/-- A finitely additive probability and a utility represent the relation exactly if the probability
is the given one and the utility is a positive affine transformation of the given one. -/
theorem representsEU_unique (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : IsBoundedFn u) (hc : ∃ x y, u x ≠ u y) (hr : RepresentsEU μ u r) (ν : Set S → ℝ)
    (v : X → ℝ) : (IsFiniteProb Set.univ ν ∧ RepresentsEU ν v r) ↔
      ν = μ ∧ ∃ a > 0, ∃ b, ∀ x, v x = a * u x + b := by
  constructor
  · rintro ⟨h', hr'⟩
    exact simpleRep_unique hr.simple h hn hc hr'.simple h'
  · rintro ⟨rfl, a, ha, b, hv⟩
    refine ⟨h, fun f g => ?_⟩
    simp only [hv]
    rw [faIntegral_affine h (bounded_act hb f), faIntegral_affine h (bounded_act hb g),
      add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
    exact hr f g

/-- **Theorem 5, uniqueness** (Gilboa, p. 155): the probability is unique, and the utility is unique
up to positive affine transformations (the book's "positive linear"), all of which represent the
relation. -/
theorem theorem_5_unique [Finite X] (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hc : ∃ x y, u x ≠ u y) (hr : RepresentsEU μ u r) (ν : Set S → ℝ) (v : X → ℝ) :
    (IsFiniteProb Set.univ ν ∧ RepresentsEU ν v r) ↔
      ν = μ ∧ ∃ a > 0, ∃ b, ∀ x, v x = a * u x + b :=
  representsEU_unique h hn (IsBoundedFn.of_finite (Set.toFinite _)) hc hr ν v

/-! ### Theorem 6 -/

/-- **Theorem 6** (Savage; Gilboa, p. 156). For every set of outcomes, the relation satisfies P1-P7
if and only if there are a non-atomic finitely additive probability on all subsets of `S` and a
bounded utility that is not constant whose expectation represents it. -/
theorem theorem_6 : (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r ∧
      AxiomP7 r) ↔
    ∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
      (∃ x y, u x ≠ u y) ∧ IsBoundedFn u ∧ ∀ f g, r f g ↔
        faIntegral μ (fun s => u (f s)) ≥ faIntegral μ (fun s => u (g s)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h1 h5 h7 h3
    obtain ⟨μ, u, h, hn, hx, hy, hr⟩ := simple_acts_utility h1 h2 h3 h4 h6 hxy
    have M : SimpleModel μ u r := ⟨h, hn, h1, h2, h6, h7, hr⟩
    exact ⟨μ, u, h, hn, ⟨x, y, by rw [hx, hy]; norm_num⟩, M.bounded,
      M.represents ⟨x, y, by rw [hx, hy]; norm_num⟩⟩
  · rintro ⟨μ, u, h, hn, hc, hb, hr'⟩
    have hr : RepresentsEU μ u r := hr'
    exact ⟨hr.p1, hr.p2 h hb, hr.p3 h hb, hr.p4 h, hr.p5 h hc, hr.p6 h hn hb, hr.p7 h hb⟩

/-- **Theorem 6, uniqueness** (Gilboa, p. 156): the probability is unique, and the utility is unique
up to positive affine transformations, all of which represent the relation. -/
theorem theorem_6_unique (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : IsBoundedFn u) (hc : ∃ x y, u x ≠ u y) (hr : RepresentsEU μ u r) (ν : Set S → ℝ)
    (v : X → ℝ) : (IsFiniteProb Set.univ ν ∧ RepresentsEU ν v r) ↔
      ν = μ ∧ ∃ a > 0, ∃ b, ∀ x, v x = a * u x + b :=
  representsEU_unique h hn hb hc hr ν v

/-! ### Corollaries -/

/-- **Null events** (Gilboa, p. 156): under P1-P7 there is exactly one probability `μ` that, with
some bounded utility, represents the relation, and an event is null iff `μ A = 0`. -/
theorem claim_11_5_null_events (h : AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧
      AxiomP6 r ∧ AxiomP7 r) :
    (∃! μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ ∃ u : X → ℝ, IsBoundedFn u ∧
      RepresentsEU μ u r) ∧
    ∀ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ → IsBoundedFn u →
      RepresentsEU μ u r → ∀ A, IsNullEvent r A ↔ μ A = 0 := by
  obtain ⟨μ, u, hμ, hn, hc, hb, hr'⟩ := theorem_6.1 h
  have hr : RepresentsEU μ u r := hr'
  refine ⟨⟨μ, ⟨hμ, u, hb, hr⟩, fun ν ⟨hν, v, _, hrv⟩ =>
    ((theorem_6_unique hμ hn hb hc hr ν v).1 ⟨hν, hrv⟩).1⟩, fun ν v hν _ hrv A => ?_⟩
  rw [((theorem_6_unique hμ hn hb hc hr ν v).1 ⟨hν, hrv⟩).1]
  exact hr.null_iff hμ hb hc A

/-- **The utility is bounded** (Gilboa, p. 156): under P1-P7, a utility that represents the relation
for some finitely additive probability, if only on the acts with finitely many values, is bounded.
P7 cannot be dropped, see `claim_11_5_bounded_printed_false`. -/
theorem claim_11_5_utility_bounded (h : AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧
      AxiomP5 r ∧ AxiomP6 r ∧ AxiomP7 r) (hν : IsFiniteProb Set.univ ν) (hv : SimpleRep ν v r) :
    IsBoundedFn v := by
  obtain ⟨μ, u, hμ, hn, hc, hb, hr'⟩ := theorem_6.1 h
  have hr : RepresentsEU μ u r := hr'
  obtain ⟨-, a, -, b, he⟩ := simpleRep_unique hr.simple hμ hn hc hv hν
  obtain ⟨C, hC⟩ := bounded_affine hb a b
  exact ⟨C, fun x => by rw [he]; exact hC x⟩

/-- With finitely many outcomes every utility is bounded, so Theorem 5 need not say so (Gilboa,
p. 156). -/
theorem claim_11_5_finite_bounded [Finite X] (u : X → ℝ) : IsBoundedFn u :=
  IsBoundedFn.of_finite (Set.toFinite _)

/-! ### Without P5 -/

/-- Without P5 (and with P1) the relation is `F × F` (Gilboa, p. 146). -/
theorem claim_11_3_not_P5 (h1 : AxiomP1 r) : ¬ AxiomP5 r ↔ ∀ f g, r f g := by
  constructor
  · intro h5 f g
    by_contra hn
    exact h5 ⟨g, f, strict_of_not h1 hn⟩
  · rintro h ⟨f, g, hfg⟩
    exact hfg.2 (h g f)

/-- **The trivial relation** (Gilboa, pp. 146-147): it is represented by a probability and a bounded
utility exactly if the utility is constant, whatever the probability. So the utility is unique up to
a shift, and the probability is arbitrary. -/
theorem claim_11_3_trivial_relation (h : IsFiniteProb Set.univ μ) (hr : ∀ f g, r f g) :
    RepresentsEU μ u r ↔ ∃ c, ∀ x, u x = c := by
  constructor
  · intro hrep
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x => hX.elim x⟩
    · exact ⟨u x₀, fun x => le_antisymm ((hrep.const h _ _).1 (hr _ _))
        ((hrep.const h _ _).1 (hr _ _))⟩
  · rintro ⟨c, hc⟩ f g
    simp only [hc, le_refl, hr]

/-- The probability is far from unique for the trivial relation: on a set with two states there are
two different probabilities, each of which represents it. -/
theorem claim_11_3_trivial_not_unique [Nontrivial S] (hr : ∀ f g, r f g) :
    ∃ μ ν : Set S → ℝ, IsFiniteProb Set.univ μ ∧ IsFiniteProb Set.univ ν ∧ μ ≠ ν ∧
      RepresentsEU μ (fun _ => 0) r ∧ RepresentsEU ν (fun _ => 0) r := by
  classical
  obtain ⟨s, t, hst⟩ := exists_pair_ne S
  have hd : ∀ s : S, IsFiniteProb Set.univ fun A : Set S => if s ∈ A then (1 : ℝ) else 0 := by
    intro s
    refine ⟨fun A _ => by positivity, fun A _ B _ hAB => ?_, by simp⟩
    by_cases hA : s ∈ A
    · have hB := Set.disjoint_left.1 hAB hA
      simp [hA, hB]
    · simp [hA]
  refine ⟨_, _, hd s, hd t, fun he => ?_,
    (claim_11_3_trivial_relation (hd s) hr).2 ⟨0, fun _ => rfl⟩,
    (claim_11_3_trivial_relation (hd t) hr).2 ⟨0, fun _ => rfl⟩⟩
  have := congrFun he {s}
  simp [hst.symm] at this

/-- **Savage's theorem without P5** (Gilboa, p. 147): if there is a state, then P1-P4, P6 and P7
hold iff the relation is given by expected utility with a bounded utility, where the probability is
non-atomic unless the utility is constant; and the probability is unique unless the relation is
`F × F`. The exception for non-atomicity is needed, because the trivial relation satisfies the
axioms on finite sets of states too. -/
theorem claim_11_3_without_P5 [Nonempty S] : ((AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧
      AxiomP6 r ∧ AxiomP7 r) ↔
    ∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧
      ((∃ x y, u x ≠ u y) → IsNonAtomic Set.univ μ) ∧ IsBoundedFn u ∧ RepresentsEU μ u r) ∧
    ∀ (μ ν : Set S → ℝ) (u v : X → ℝ), IsFiniteProb Set.univ μ → IsFiniteProb Set.univ ν →
      ((∃ x y, u x ≠ u y) → IsNonAtomic Set.univ μ) → RepresentsEU μ u r → RepresentsEU ν v r →
      (∃ f g, ¬ r f g) → ν = μ := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h6, h7⟩
    by_cases h5 : AxiomP5 r
    · obtain ⟨μ, u, h, hn, -, hb, hr⟩ := theorem_6.1 ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨μ, u, h, fun _ => hn, hb, hr⟩
    · obtain ⟨s⟩ := ‹Nonempty S›
      have h : IsFiniteProb Set.univ fun A : Set S => if s ∈ A then (1 : ℝ) else 0 := by
        refine ⟨fun A _ => by positivity, fun A _ B _ hAB => ?_, by simp⟩
        by_cases hA : s ∈ A
        · have hB := Set.disjoint_left.1 hAB hA
          simp [hA, hB]
        · simp [hA]
      exact ⟨_, fun _ => 0, h, fun ⟨_, _, h⟩ => (h rfl).elim, bounded_const 0,
        (claim_11_3_trivial_relation h ((claim_11_3_not_P5 h1).1 h5)).2 ⟨0, fun _ => rfl⟩⟩
  · rintro ⟨μ, u, h, hn, hb, hr⟩
    refine ⟨hr.p1, hr.p2 h hb, hr.p3 h hb, hr.p4 h, ?_, hr.p7 h hb⟩
    by_cases hc : ∃ x y, u x ≠ u y
    · exact hr.p6 h (hn hc) hb
    · simp only [not_exists, not_not] at hc
      intro f g k hfg
      have := hr.strict.1 hfg
      obtain ⟨s⟩ := ‹Nonempty S›
      have e : ∀ f : S → X, (fun t => u (f t)) = fun _ => u (g s) := fun f => funext fun t => hc _ _
      rw [e f, e g] at this
      exact (lt_irrefl _ this).elim
  · rintro μ ν u v h h' hn hr hr' ⟨f, g, hfg⟩
    have hc : ∃ x y, u x ≠ u y := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      obtain ⟨s⟩ := ‹Nonempty S›
      have ht := (claim_11_3_trivial_relation (u := u) (r := fun _ _ => True) h
        fun _ _ => trivial).2 ⟨u (g s), fun x => hc _ _⟩
      exact hfg ((hr f g).2 ((ht f g).1 trivial))
    exact (simpleRep_unique hr.simple h (hn hc) hc hr'.simple h').1

/-- **P7 is not needed for finitely many outcomes** (Gilboa, p. 150): there it follows from P1-P4
and P6. -/
theorem claim_11_3_P7_finite [Finite X] (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r)
    (h4 : AxiomP4 r) (h6 : AxiomP6 r) : AxiomP7 r := by
  by_cases h5 : AxiomP5 r
  · obtain ⟨μ, u, h, -, -, hr'⟩ := theorem_5.1 ⟨h1, h2, h3, h4, h5, h6⟩
    have hr : RepresentsEU μ u r := hr'
    exact hr.p7 h (claim_11_5_finite_bounded u)
  · have hall := (claim_11_3_not_P5 h1).1 h5
    exact fun f g A => ⟨fun _ _ => hall _ _, fun _ _ => hall _ _⟩

/-- An instance of the structure `SimpleModel` used in the proof: every relation as in Theorem 6 is
one, and by `savage_axioms_satisfiable` there are such relations on every infinite set of states. -/
theorem simpleModel_instance [Infinite S] [Nontrivial X] :
    ∃ (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop), SimpleModel μ u r ∧
      ∃ x y, u x ≠ u y := by
  obtain ⟨r, hr⟩ := savage_axioms_satisfiable (S := S) (X := X)
  obtain ⟨μ, u, h, hn, hc, -, hrep⟩ := theorem_6.1 hr
  exact ⟨μ, u, r, ⟨h, hn, hr.1, hr.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2,
    fun f g _ _ => hrep f g⟩, hc⟩

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The text on the axioms

Gilboa, Section 11.1, p. 135, and Section 11.3, pp. 139-150: the claims that accompany the axioms.

* `claim_11_1_calibration`: comparing bets with the same prizes measures probability without
  knowledge of the utility.
* `claim_11_3_sure_thing`: with P1, an act that is weakly better given `A` and given `Aᶜ` is weakly
  better; `claim_11_3_splice_symm` is the symmetry of the notation `(g, A; f, Aᶜ)`.
* `claim_11_3_null_union`, `claim_11_3_state_null`, `claim_11_3_infinite_states`: P6 makes every
  state null, unions of null events are null, and so P5 and P6 require infinitely many states.
* `claim_11_3_P3_measurement`: P3 says that the ranking of outcomes is the same on all events that
  are not null.
* `claim_11_3_closeness`: the notion of closeness of acts behind P6.
* `claim_11_3_P7_all_states`: P7 for the event `S`.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-! ### Section 11.1 -/

/-- **Calibration without the utility** (Gilboa, p. 135): if `x` (100 dollars) is better than `y`
(0 dollars), then "`x` in case `A`" against "`x` in case `R`", where `R` is an event of the roulette
wheel, reveals how the probability of `A` compares with that of `R`, whatever the utility. If the
two outcomes are equivalent, the answers are uninformative. -/
theorem claim_11_1_calibration (h : IsFiniteProb Set.univ μ) (hr : RepresentsEU μ u r) (x y : X)
    (A R : Set S) :
    (OutPref r x y ∧ ¬ OutPref r y x → (r (bet x y A) (bet x y R) ↔ μ R ≤ μ A)) ∧
      (OutPref r x y ∧ OutPref r y x → r (bet x y A) (bet x y R)) := by
  unfold OutPref
  rw [hr.const h, hr.const h, hr, faIntegral_bet h, faIntegral_bet h]
  constructor
  · rintro ⟨-, hlt⟩
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ (sub_pos.2 (not_le.1 hlt))]
  · rintro ⟨h1, h2⟩
    rw [le_antisymm h1 h2, sub_self, zero_mul, zero_mul]

/-! ### P2 and splicing -/

/-- The notation `(g, A; f, Aᶜ)` is symmetric: `f_A^g = g_{Aᶜ}^f` (Gilboa, p. 142). -/
theorem claim_11_3_splice_symm (f g : S → X) (A : Set S) : splice f g A = splice g f Aᶜ := by
  funext s
  by_cases hs : s ∈ A <;> simp [splice, hs]

/-- **The sure-thing principle** (Gilboa, pp. 140-141): an act that is weakly better given `A` and
weakly better given `Aᶜ` is weakly better. -/
theorem claim_11_3_sure_thing (h1 : AxiomP1 r) {f g : S → X} {A : Set S} (hA : CondPref r A f g)
    (hc : CondPref r Aᶜ f g) : r f g := by
  have := condPref_union h1 disjoint_compl_right hA hc f
  rwa [Set.union_compl_self, splice_univ, splice_univ] at this

/-- The argument of footnote 75 (Gilboa, p. 141), through the act `h` that equals `g` on `A` and `f`
on `Aᶜ`; one common act off (on) `A` is enough for each conditional preference, by P2. -/
theorem footnote_75 (h1 : AxiomP1 r) (h2 : AxiomP2 r) {f g k k' : S → X} {A : Set S}
    (hA : r (splice k f A) (splice k g A)) (hc : r (splice k' f Aᶜ) (splice k' g Aᶜ)) :
    r f (splice f g A) ∧ r (splice f g A) g ∧ r f g := by
  have h3 := (condPref_iff_splice h2 A f g k).2 hA f
  have h4 := (condPref_iff_splice h2 Aᶜ f g k').2 hc g
  rw [splice_self] at h3 h4
  rw [← claim_11_3_splice_symm] at h4
  exact ⟨h3, h4, h1.trans _ _ _ h3 h4⟩

/-! ### Null events -/

/-- Parts of null events are null. -/
theorem claim_11_3_null_subset {A B : Set S} (hA : IsNullEvent r A) (hB : B ⊆ A) :
    IsNullEvent r B := by
  have key : ∀ f g, CondPref r B f g := by
    intro f g k
    have h := (hA (splice k f B) (splice k g B)).1 k
    have e : ∀ f, splice k (splice k f B) A = splice k f B := by
      intro f
      funext s
      by_cases hs : s ∈ A
      · rw [splice_mem _ _ hs]
      · rw [splice_notMem _ _ hs, splice_notMem _ _ fun h => hs (hB h)]
    rwa [e, e] at h
  exact fun f g => ⟨key f g, key g f⟩

/-- **The union of null events is null** (Gilboa, p. 149). -/
theorem claim_11_3_null_union (h1 : AxiomP1 r) {A B : Set S} (hA : IsNullEvent r A)
    (hB : IsNullEvent r B) : IsNullEvent r (A ∪ B) := by
  have hB' := claim_11_3_null_subset hB (Set.sdiff_subset (s := B) (t := A))
  rw [← Set.union_sdiff_self]
  exact fun f g => ⟨condPref_union h1 Set.disjoint_sdiff_right (hA f g).1 (hB' f g).1,
    condPref_union h1 Set.disjoint_sdiff_right (hA f g).2 (hB' f g).2⟩

/-- The union of finitely many null events is null. -/
theorem claim_11_3_null_biUnion (h1 : AxiomP1 r) {ι : Type*} (F : Finset ι) (A : ι → Set S)
    (hA : ∀ i ∈ F, IsNullEvent r (A i)) : IsNullEvent r (⋃ i ∈ F, A i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro f g
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨condPref_empty h1 f g, condPref_empty h1 g f⟩
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert]
    exact claim_11_3_null_union h1 (hA a (Finset.mem_insert_self a F))
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

/-- **P6 makes every state null** (Gilboa, pp. 148-149). -/
theorem claim_11_3_state_null (h1 : AxiomP1 r) (h6 : AxiomP6 r) (s : S) : IsNullEvent r {s} := by
  have key : ∀ f g, CondPref r {s} f g := by
    intro f g k
    by_contra hn
    obtain ⟨n, P, hP, hi⟩ := h6 _ _ (splice k f {s}) (strict_of_not h1 hn)
    have hs : s ∈ ⋃ i, P i := by rw [hP.iUnion_eq]; trivial
    obtain ⟨i, hsi⟩ := Set.mem_iUnion.1 hs
    have e : splice (splice k g {s}) (splice k f {s}) (P i) = splice k f {s} := by
      funext t
      by_cases ht : t ∈ P i
      · rw [splice_mem _ _ ht]
      · have : t ∉ ({s} : Set S) := fun h => ht (by
          rw [Set.mem_singleton_iff.1 h]
          exact hsi)
        rw [splice_notMem _ _ ht, splice_notMem _ _ this, splice_notMem _ _ this]
    have h2 := (hi i).1
    rw [e] at h2
    exact h2.2 h2.1
  exact fun f g => ⟨key f g, key g f⟩

/-- **P5 and P6 need infinitely many states** (Gilboa, pp. 148-149): with finitely many, `S` itself
would be null. -/
theorem claim_11_3_infinite_states (h1 : AxiomP1 r) (h5 : AxiomP5 r) (h6 : AxiomP6 r) :
    Infinite S := by
  by_contra hS
  rw [not_infinite_iff_finite] at hS
  have hf : (Set.univ : Set S).Finite := Set.toFinite _
  have h2 := claim_11_3_null_biUnion h1 hf.toFinset (fun s => {s})
    fun s _ => claim_11_3_state_null h1 h6 s
  have e : ⋃ i ∈ hf.toFinset, ({i} : Set S) = Set.univ := by
    ext s
    simp
  rw [e] at h2
  obtain ⟨f, g, hfg⟩ := h5
  have h3 := (h2 g f).1 f
  rw [splice_univ, splice_univ] at h3
  exact hfg.2 h3

/-! ### P3 -/

/-- On a null event a better outcome does not make the act strictly better, so P3 has to exclude
null events (Gilboa, p. 143). -/
theorem claim_11_3_P3_null {A : Set S} (hA : IsNullEvent r A) (f : S → X) (x y : X) :
    ¬ StrictPart r (splice f (constAct S x) A) (splice f (constAct S y) A) :=
  fun h => h.2 ((hA _ _).2 f)

/-- **P3 as independence of the measuring event** (Gilboa, p. 145): P3 holds iff the comparison of
two outcomes does not depend on the event, not null, on which they are received. -/
theorem claim_11_3_P3_measurement : AxiomP3 r ↔ ∀ (f : S → X) (A B : Set S), ¬ IsNullEvent r A →
    ¬ IsNullEvent r B → ∀ x y : X,
      (r (splice f (constAct S x) A) (splice f (constAct S y) A) ↔
        r (splice f (constAct S x) B) (splice f (constAct S y) B)) := by
  constructor
  · intro h3 f A B hA hB x y
    exact (h3 f A hA x y).symm.trans (h3 f B hB x y)
  · intro h f A hA x y
    have hS : ¬ IsNullEvent r (Set.univ : Set S) := fun hS =>
      hA (claim_11_3_null_subset hS (Set.subset_univ A))
    have := h f Set.univ A hS hA x y
    rwa [splice_univ, splice_univ] at this

/-! ### P6 and P7 -/

/-- **Closeness of acts** (Gilboa, p. 148): for expected utility with a bounded utility, `f ≻ g`
survives a change of either act on an event of small probability. -/
theorem claim_11_3_closeness (h : IsFiniteProb Set.univ μ) (hb : IsBoundedFn u)
    (hr : RepresentsEU μ u r) {f g : S → X} (hfg : StrictPart r f g) :
    ∃ ε > 0, ∀ f' : S → X, (μ {s | f s ≠ f' s} < ε → StrictPart r f' g) ∧
      (μ {s | g s ≠ f' s} < ε → StrictPart r f f') := by
  obtain ⟨C, hC⟩ := id hb
  have hlt := hr.strict.1 hfg
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hC' : ∀ x, |u x| ≤ |C| := fun x => (hC x).trans (le_abs_self C)
  set d := faIntegral μ (fun s => u (f s)) - faIntegral μ (fun s => u (g s)) with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  have key : ∀ k f' : S → X, μ {s | k s ≠ f' s} < d / (2 * |C| + 1) →
      |faIntegral μ (fun s => u (f' s)) - faIntegral μ (fun s => u (k s))| < d := by
    intro k f' hs
    rw [← evInt_compl h (bounded_act hb f') {s | k s ≠ f' s},
      ← evInt_compl h (bounded_act hb k) {s | k s ≠ f' s}]
    have e : evInt μ (fun s => u (f' s)) {s | k s ≠ f' s}ᶜ =
        evInt μ (fun s => u (k s)) {s | k s ≠ f' s}ᶜ :=
      evInt_congr fun s hs => by
        have : k s = f' s := not_not.1 hs
        rw [this]
    have h1 := abs_le.1 (abs_evInt_le h (fun s => hC' (f' s)) {s | k s ≠ f' s})
    have h2 := abs_le.1 (abs_evInt_le h (fun s => hC' (k s)) {s | k s ≠ f' s})
    have h3 := (lt_div_iff₀ (by positivity)).1 hs
    have h4 := prob_nonneg h {s | k s ≠ f' s}
    rw [e, abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨d / (2 * |C| + 1), by positivity, fun f' => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rw [hr.strict]
    linarith [(abs_lt.1 (key f f' hs)).1]
  · rw [hr.strict]
    linarith [(abs_lt.1 (key g f' hs)).2]

/-- **P7 for the event `S`** (Gilboa, p. 150): an act that is weakly better than every outcome `g`
may give is weakly better than `g`. -/
theorem claim_11_3_P7_all_states (h7 : AxiomP7 r) (f g : S → X) :
    ((∀ s, r f (constAct S (g s))) → r f g) ∧ ((∀ s, r (constAct S (g s)) f) → r g f) := by
  constructor
  · intro h
    have := (h7 f g Set.univ).1 (fun s _ k => by rw [splice_univ, splice_univ]; exact h s) f
    rwa [splice_univ, splice_univ] at this
  · intro h
    have := (h7 f g Set.univ).2 (fun s _ k => by rw [splice_univ, splice_univ]; exact h s) f
    rwa [splice_univ, splice_univ] at this

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Adding coin tosses to the state space

Gilboa, Section 11.3.8, pp. 149-150, with footnote 81.

* `claim_11_3_coin_extension`: every finitely additive probability on `S`, with or without atoms,
  extends to a non-atomic one on `S × T`, where `T` describes the tosses of a coin; nothing is
  assumed about the coin except that beliefs about it are non-atomic.
* `claim_11_3_preference_extension`: then an expected utility relation on acts on `S`, which need
  not satisfy P6, extends to a relation on acts on `S × T` that satisfies P1-P7.
* `footnote_81`: if the tosses are independent with the same unknown bias, then in consecutive
  pairs the patterns (Head, Tail) and (Tail, Head) are equally likely, one of them occurs with
  probability one, and each is the first to occur with probability one half.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations MeasureTheory

variable {S X : Type*}

/-! ### The product state space -/

/-- The product of two finitely additive probabilities: integrate the probability of the
sections. -/
noncomputable def coinProduct {T : Type*} (μ : Set S → ℝ) (ρ : Set T → ℝ) (C : Set (S × T)) : ℝ :=
  faIntegral μ fun s => ρ {t | (s, t) ∈ C}

theorem coinProduct_isFiniteProb {T : Type*} {μ : Set S → ℝ} {ρ : Set T → ℝ}
    (h : IsFiniteProb Set.univ μ) (h' : IsFiniteProb Set.univ ρ) :
    IsFiniteProb Set.univ (coinProduct μ ρ) := by
  have hb : ∀ C : Set (S × T), IsBoundedFn fun s => ρ {t | (s, t) ∈ C} := fun C =>
    ⟨1, fun s => abs_le.2 ⟨by linarith [prob_nonneg h' {t | (s, t) ∈ C}], prob_le_one h' _⟩⟩
  refine ⟨fun C _ => ?_, fun C _ D _ hd => ?_, ?_⟩
  · have := faIntegral_mono h (bounded_const 0) (hb C) fun s => prob_nonneg h' _
    rwa [faIntegral_const h] at this
  · unfold coinProduct
    rw [← faIntegral_add h (hb C) (hb D)]
    congr 1
    funext s
    exact prob_add h' (A := {t | (s, t) ∈ C}) (B := {t | (s, t) ∈ D})
      (Set.disjoint_left.2 fun t h1 h2 => Set.disjoint_left.1 hd h1 h2)
  · unfold coinProduct
    simp only [Set.mem_univ, Set.ofPred_true, h'.univ_eq]
    exact faIntegral_const h 1

/-- **Adding a coin removes the atoms** (Gilboa, p. 149): for every probability `μ` on `S` and every
non-atomic probability `ρ` on the tosses there is a non-atomic probability on the product space with
these two marginals. -/
theorem claim_11_3_coin_extension {T : Type*} {μ : Set S → ℝ} {ρ : Set T → ℝ}
    (h : IsFiniteProb Set.univ μ) (h' : IsFiniteProb Set.univ ρ) (hn : IsNonAtomic Set.univ ρ) :
    ∃ ν : Set (S × T) → ℝ, IsFiniteProb Set.univ ν ∧ IsNonAtomic Set.univ ν ∧
      (∀ A : Set S, ν (Prod.fst ⁻¹' A) = μ A) ∧ ∀ B : Set T, ν (Prod.snd ⁻¹' B) = ρ B := by
  classical
  have hsnd : ∀ B : Set T, coinProduct μ ρ (Prod.snd ⁻¹' B) = ρ B := fun B =>
    faIntegral_const h (ρ B)
  refine ⟨coinProduct μ ρ, coinProduct_isFiniteProb h h', ?_, fun A => ?_, hsnd⟩
  · rw [nonAtomic_iff_smallPartitions (coinProduct_isFiniteProb h h') isSigmaAlgebra_univ]
    intro ε hε
    obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions h' isSetAlgebra_univ ε hε
    refine ⟨n, fun i => Prod.snd ⁻¹' P i, fun _ => trivial, ⟨fun i j hij =>
      (hP.disjoint hij).preimage _, ?_⟩, fun i => ?_⟩
    · rw [← Set.preimage_iUnion, hP.iUnion_eq, Set.preimage_univ]
    · rw [hsnd]
      exact hs i
  · rw [← faIntegral_indicator h A]
    unfold coinProduct
    congr 1
    funext s
    by_cases hs : s ∈ A
    · simp [hs, h'.univ_eq]
    · simp [hs, prob_empty h']

/-- There are non-atomic beliefs about infinitely many tosses of a coin. -/
theorem coin_beliefs_exist : ∃ ρ : Set (ℕ → Bool) → ℝ, IsFiniteProb Set.univ ρ ∧
    IsNonAtomic Set.univ ρ := exists_nonAtomic_iff_infinite.2 inferInstance

/-- **Extending the preference** (Gilboa, pp. 149-150): a relation on acts on `S` given by expected
utility for any finitely additive probability, for example on a finite `S`, is the restriction to
acts that ignore the coin of a relation on acts on `S × {H, T}^ℕ` that satisfies P1-P7. -/
theorem claim_11_3_preference_extension {μ : Set S → ℝ} {u : X → ℝ}
    {r : (S → X) → (S → X) → Prop} (h : IsFiniteProb Set.univ μ) (hb : IsBoundedFn u)
    (hc : ∃ x y, u x ≠ u y) (hr : RepresentsEU μ u r) :
    ∃ r' : (S × (ℕ → Bool) → X) → (S × (ℕ → Bool) → X) → Prop,
      (AxiomP1 r' ∧ AxiomP2 r' ∧ AxiomP3 r' ∧ AxiomP4 r' ∧ AxiomP5 r' ∧ AxiomP6 r' ∧
        AxiomP7 r') ∧ ∀ f g : S → X, r' (fun p => f p.1) (fun p => g p.1) ↔ r f g := by
  obtain ⟨ρ, h', hn⟩ := coin_beliefs_exist
  obtain ⟨ν, hν, hνn, hfst, -⟩ := claim_11_3_coin_extension h h' hn
  refine ⟨euPref ν u, theorem_6.2 ⟨ν, u, hν, hνn, hc, hb, fun _ _ => Iff.rfl⟩, fun f g => ?_⟩
  have e : ∀ f : S → X, faIntegral ν (fun p => u (f p.1)) = faIntegral μ fun s => u (f s) := by
    intro f
    rw [faIntegral_comp hν Prod.fst (u := fun s => u (f s)) (bounded_act hb f)]
    congr 1
    funext A
    exact hfst A
  rw [hr, ← e f, ← e g]
  rfl

/-! ### Footnote 81 -/

/-- The first of the pairs of tosses that shows two different sides shows `(a, b)`: all earlier
pairs show equal sides. -/
def firstUnequalPair (a b : Bool) : Set (ℕ → Bool × Bool) :=
  {ω | ∃ n, ω n = (a, b) ∧ ∀ m < n, (ω m).1 = (ω m).2}

/-- **A fair coin from an unknown one** (Gilboa, p. 149, footnote 81). Let the pairs of tosses be
independent, each with two independent tosses of a coin that shows both sides with positive
probability. Then (Head, Tail) and (Tail, Head) have the same probability in each pair, and each of
them comes first with probability `1 / 2`. By `footnote_81_sure` one of the two occurs with
probability one, so `1 / 2` is also the conditional probability given that one occurs. -/
theorem footnote_81 (β : Measure Bool) [IsProbabilityMeasure β] (h1 : β {true} ≠ 0)
    (h0 : β {false} ≠ 0) :
    (β.prod β) {(true, false)} = (β.prod β) {(false, true)} ∧
      Measure.infinitePi (fun _ : ℕ => β.prod β) (firstUnequalPair true false) = 1 / 2 ∧
      Measure.infinitePi (fun _ : ℕ => β.prod β) (firstUnequalPair false true) = 1 / 2 := by
  classical
  have hpair : ∀ a b : Bool, (β.prod β) {(a, b)} = β {a} * β {b} := by
    intro a b
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hsum : β {true} + β {false} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton _), ← measure_univ (μ := β)]
    congr 1
    ext b
    cases b <;> simp
  let E : Set (Bool × Bool) := {p | p.1 = p.2}
  have hE : (β.prod β) E = β {true} * β {true} + β {false} * β {false} := by
    rw [← hpair, ← hpair, ← measure_union (by simp) (measurableSet_singleton _)]
    congr 1
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp [E]
  have key : ∀ a b : Bool, a ≠ b → β {a} * β {b} = β {true} * β {false} →
      Measure.infinitePi (fun _ : ℕ => β.prod β) (firstUnequalPair a b) = 1 / 2 := by
    intro a b hab hprod
    let t : ℕ → ℕ → Set (Bool × Bool) := fun n m => if m = n then {(a, b)} else E
    let B : ℕ → Set (ℕ → Bool × Bool) := fun n => Set.pi (Finset.range (n + 1)) (t n)
    have hB : ∀ n ω, ω ∈ B n ↔ ω n = (a, b) ∧ ∀ m < n, (ω m).1 = (ω m).2 := by
      intro n ω
      constructor
      · intro h
        refine ⟨?_, fun m hm => ?_⟩
        · have := h n (by simp)
          simpa [t] using this
        · have := h m (by simp; omega)
          simpa [t, hm.ne, E] using this
      · rintro ⟨h1, h2⟩ m hm
        have hm' : m < n + 1 := by simpa using hm
        by_cases hmn : m = n
        · subst hmn
          simp [t, h1]
        · have := h2 m (by omega)
          simpa [t, hmn, E] using this
    have hU : firstUnequalPair a b = ⋃ n, B n := by
      ext ω
      simp only [Set.mem_iUnion, hB]
      rfl
    have hd : Pairwise (Function.onFun Disjoint B) := by
      have aux : ∀ n m, n < m → Disjoint (B n) (B m) := by
        intro n m hnm
        refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
        have h3 := ((hB m ω).1 h2).2 n hnm
        rw [((hB n ω).1 h1).1] at h3
        exact h3
      intro n m hnm
      rcases lt_or_gt_of_ne hnm with h | h
      exacts [aux n m h, (aux m n h).symm]
    have hmt : ∀ n m, MeasurableSet (t n m) := fun n m => (Set.toFinite _).measurableSet
    have hBm : ∀ n, Measure.infinitePi (fun _ : ℕ => β.prod β) (B n) =
        ((β.prod β) E) ^ n * (β {true} * β {false}) := by
      intro n
      rw [Measure.infinitePi_pi _ fun m _ => hmt n m, Finset.prod_range_succ]
      congr 1
      · rw [Finset.prod_congr rfl fun m hm => by
          rw [show t n m = E by simp [t, (Finset.mem_range.1 hm).ne]]]
        simp
      · rw [show t n n = {(a, b)} by simp [t], hpair, hprod]
    rw [hU, measure_iUnion hd fun n => MeasurableSet.pi (Finset.countable_toSet _)
      fun m _ => hmt n m]
    simp only [hBm]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, hE]
    -- the geometric series
    have hf : ∀ c : Bool, β {c} ≠ ⊤ := fun c => measure_ne_top _ _
    lift β {true} to NNReal using hf true with p
    lift β {false} to NNReal using hf false with q
    have hp : p ≠ 0 := by simpa using h1
    have hq : q ≠ 0 := by simpa using h0
    have hpq : p + q = 1 := by exact_mod_cast hsum
    have e : (1 : ENNReal) - (p * p + q * q) = 2 * (p * q) := by
      refine ENNReal.sub_eq_of_eq_add (by finiteness) ?_
      have : (1 : NNReal) = 2 * (p * q) + (p * p + q * q) := by
        have h2 : (1 : NNReal) = (p + q) * (p + q) := by rw [hpq, one_mul]
        rw [h2]
        ring
      exact_mod_cast this
    have hpq0 : (p : ENNReal) * q ≠ 0 := by simp [hp, hq]
    rw [e, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel hpq0 (by finiteness), mul_one, one_div]
  exact ⟨by rw [hpair, hpair, mul_comm], key true false (by simp) rfl,
    key false true (by simp) (mul_comm _ _)⟩

theorem measurableSet_firstUnequalPair (a b : Bool) : MeasurableSet (firstUnequalPair a b) := by
  have e : firstUnequalPair a b = ⋃ n : ℕ, ((fun ω : ℕ → Bool × Bool => ω n) ⁻¹' {(a, b)} ∩
      ⋂ m : ℕ, ⋂ _ : m < n, (fun ω : ℕ → Bool × Bool => ω m) ⁻¹' {p | p.1 = p.2}) := by
    ext ω
    simp [firstUnequalPair]
  rw [e]
  refine MeasurableSet.iUnion fun n =>
    ((measurable_pi_apply n) (Set.toFinite _).measurableSet).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply m) (Set.toFinite _).measurableSet)

/-- The event on which footnote 81 conditions has probability one: some pair of tosses shows two
different sides. -/
theorem footnote_81_sure (β : Measure Bool) [IsProbabilityMeasure β] (h1 : β {true} ≠ 0)
    (h0 : β {false} ≠ 0) : Measure.infinitePi (fun _ : ℕ => β.prod β)
      (firstUnequalPair true false ∪ firstUnequalPair false true) = 1 := by
  rw [measure_union ?_ (measurableSet_firstUnequalPair _ _), (footnote_81 β h1 h0).2.1,
    (footnote_81 β h1 h0).2.2, ENNReal.add_halves]
  refine Set.disjoint_left.2 ?_
  rintro ω ⟨n, hn, hn'⟩ ⟨m, hm, hm'⟩
  rcases lt_trichotomy n m with h | h | h
  · have := hm' n h
    simp [hn] at this
  · subst h
    simp [hn] at hm
  · have := hn' m h
    simp [hm] at this

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why P7 is needed

Gilboa, Section 11.3.9, p. 150: Savage has an example in which P1-P6 hold, there are infinitely many
outcomes, and no expected utility formula represents the relation. The book only cites it.
`claim_11_3_P7_needed` constructs such an example on every infinite set of states and every infinite
set of outcomes, with a bounded utility.

An `EventEval μ u J` is a way to evaluate an act on an event, `J f A`, that is additive in the event
and agrees with `u x * μ A` for constant acts. The relation `J g S ≤ J f S` then satisfies P1-P6 and
is expected utility on acts with finitely many values. The integral is one such evaluation; the
example is the sum `∑ u x * μ (f = x)`, which loses the probability that a finitely additive `μ`
does not assign to any single outcome.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {J : (S → X) → Set S → ℝ}

/-- An evaluation of acts on events that is additive in the event, given by `u x * μ A` for constant
acts, zero on events of probability zero, and small on the cells of suitable partitions. -/
structure EventEval (μ : Set S → ℝ) (u : X → ℝ) (J : (S → X) → Set S → ℝ) : Prop where
  congr : ∀ f g A, (∀ s ∈ A, f s = g s) → J f A = J g A
  add : ∀ f A B, Disjoint A B → J f (A ∪ B) = J f A + J f B
  const : ∀ x A, J (constAct S x) A = u x * μ A
  zero : ∀ f A, μ A = 0 → J f A = 0
  small : ∀ f g k, ∀ ε > 0, ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, |J f (P i)| < ε ∧ |J g (P i)| < ε ∧ |J k (P i)| < ε

/-- The relation of an evaluation. -/
def evalPref (J : (S → X) → Set S → ℝ) (f g : S → X) : Prop := J g Set.univ ≤ J f Set.univ

namespace EventEval

theorem compl (E : EventEval μ u J) (f : S → X) (A : Set S) : J f Aᶜ + J f A = J f Set.univ := by
  rw [← E.add _ _ _ disjoint_compl_left, Set.compl_union_self]

theorem splice_eq (E : EventEval μ u J) (f g : S → X) (A : Set S) :
    J (splice f g A) Set.univ = J f Aᶜ + J g A := by
  rw [← E.compl _ A, E.congr (splice f g A) f Aᶜ fun s hs => splice_notMem _ _ hs,
    E.congr (splice f g A) g A fun s hs => splice_mem _ _ hs]

theorem univ_const (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) (x : X) :
    J (constAct S x) Set.univ = u x := by rw [E.const, h.univ_eq, mul_one]

theorem bet_eq (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) (x y : X) (A : Set S) :
    J (bet x y A) Set.univ = u y + (u x - u y) * μ A := by
  unfold bet
  rw [E.splice_eq, E.const, E.const, prob_compl h]
  ring

theorem const_strict (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) (x y : X) :
    StrictPart (evalPref J) (constAct S x) (constAct S y) ↔ u y < u x := by
  unfold StrictPart evalPref
  rw [E.univ_const h, E.univ_const h, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- The relation of an evaluation satisfies P1-P6 if the utility is not constant. -/
theorem axioms (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) (hc : ∃ x y, u x ≠ u y) :
    AxiomP1 (evalPref J) ∧ AxiomP2 (evalPref J) ∧ AxiomP3 (evalPref J) ∧ AxiomP4 (evalPref J) ∧
      AxiomP5 (evalPref J) ∧ AxiomP6 (evalPref J) := by
  refine ⟨⟨fun f g => le_total _ _, fun f g k h1 h2 => le_trans h2 h1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g k k' A
    unfold evalPref
    rw [E.splice_eq, E.splice_eq, E.splice_eq, E.splice_eq, add_le_add_iff_right,
      add_le_add_iff_right]
  · intro f A hA x y
    have hp : 0 < μ A := by
      refine (prob_nonneg h A).lt_of_ne fun h0 => hA fun f g => ?_
      have : ∀ f g, CondPref (evalPref J) A f g := by
        intro f g k
        unfold evalPref
        rw [E.splice_eq, E.splice_eq, E.zero f A h0.symm, E.zero g A h0.symm]
      exact ⟨this f g, this g f⟩
    unfold evalPref
    rw [E.univ_const h, E.univ_const h, E.splice_eq, E.splice_eq, E.const, E.const,
      add_le_add_iff_left, mul_le_mul_iff_left₀ hp]
  · have key : ∀ (A B : Set S) (x y : X),
        StrictPart (evalPref J) (constAct S x) (constAct S y) →
          (evalPref J (bet x y A) (bet x y B) ↔ μ B ≤ μ A) := by
      intro A B x y hxy
      unfold evalPref
      rw [E.bet_eq h, E.bet_eq h, add_le_add_iff_left,
        mul_le_mul_iff_right₀ (sub_pos.2 ((E.const_strict h x y).1 hxy))]
    exact fun A B x y z w hxy hzw => (key A B x y hxy).trans (key A B z w hzw).symm
  · obtain ⟨x, y, hxy⟩ := hc
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    exacts [⟨_, _, (E.const_strict h y x).2 hlt⟩, ⟨_, _, (E.const_strict h x y).2 hlt⟩]
  · intro f g k hfg
    have hlt : J g Set.univ < J f Set.univ := not_le.1 hfg.2
    obtain ⟨n, P, hP, hs⟩ := E.small f g k ((J f Set.univ - J g Set.univ) / 2) (by linarith)
    refine ⟨n, P, hP, fun i => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hs i
    rw [abs_lt] at h1 h2 h3
    have e1 := E.compl f (P i)
    have e2 := E.compl g (P i)
    have key : ∀ a b : S → X, J b Set.univ < J a Set.univ → StrictPart (evalPref J) a b :=
      fun a b hab => ⟨hab.le, not_le.2 hab⟩
    refine ⟨key _ _ ?_, key _ _ ?_⟩
    · rw [E.splice_eq]
      linarith [h1.1, h1.2, h3.1, h3.2]
    · rw [E.splice_eq]
      linarith [h2.1, h2.2, h3.1, h3.2]

/-- On acts with finitely many values the relation is expected utility. -/
theorem simpleRep (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) :
    SimpleRep μ u (evalPref J) := by
  classical
  have key : ∀ f : S → X, (Set.range f).Finite →
      J f Set.univ = faIntegral μ fun s => u (f s) := by
    intro f hf
    have h1 : ∀ F : Finset X, J f (f ⁻¹' F) = ∑ x ∈ F, u x * μ (f ⁻¹' {x}) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.coe_empty, Set.preimage_empty, Finset.sum_empty]
        exact E.zero f ∅ (prob_empty h)
      | insert a F ha ih =>
        have e : f ⁻¹' (insert a F : Finset X) = f ⁻¹' {a} ∪ f ⁻¹' F := by
          ext s
          simp
        rw [e, E.add, ih, Finset.sum_insert ha,
          E.congr f (constAct S a) (f ⁻¹' {a}) fun s hs => hs, E.const]
        refine Set.disjoint_left.2 fun s hs ht => ha ?_
        have h1 : f s = a := hs
        exact Finset.mem_coe.1 (h1 ▸ ht)
    have h2 := h1 hf.toFinset
    rw [show f ⁻¹' (hf.toFinset : Set X) = Set.univ from
      Set.eq_univ_of_forall fun s => by simp] at h2
    rw [h2, faIntegral_eq_simpleInt h ((hf.image u).subset (by
      rintro _ ⟨s, rfl⟩
      exact ⟨f s, ⟨s, rfl⟩, rfl⟩)), simpleInt_comp h f u hf.toFinset fun s => by simp]
  intro f g hf hg
  unfold evalPref
  rw [key f hf, key g hg]

end EventEval

/-- An infinite set of states has a non-atomic probability and, if the set of outcomes is infinite
too, an act that takes every single value with probability zero. -/
theorem exists_diffuse_act [Infinite S] [Infinite X] : ∃ (μ : Set S → ℝ) (f : S → X),
    IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧ ∀ x, μ (f ⁻¹' {x}) = 0 := by
  classical
  let i := Infinite.natEmbedding S
  let j := Infinite.natEmbedding X
  obtain ⟨h, hn⟩ := exists_nonAtomic_of_injective density_isFiniteProb density_isNonAtomic
    i.injective
  refine ⟨_, fun s => j (Function.invFun i s), h, hn, fun x => density_finite ?_⟩
  have e : i ⁻¹' ((fun s => j (Function.invFun i s)) ⁻¹' {x}) = {n | j n = x} := by
    ext n
    simp [Function.leftInverse_invFun i.injective n]
  rw [e]
  exact Set.Subsingleton.finite fun a ha b hb => j.injective (ha.trans hb.symm)

/-- The probabilities of the single values, within an event, have sum at most that of the event. -/
theorem sum_values_le (h : IsFiniteProb Set.univ μ) (f : S → X) (A : Set S) (F : Finset X) :
    ∑ x ∈ F, μ (f ⁻¹' {x} ∩ A) ≤ μ A := by
  rw [← h.biUnion isSetAlgebra_univ F (fun x => f ⁻¹' {x} ∩ A) (fun _ _ => trivial)
    fun x _ y _ hxy => Set.disjoint_left.2 fun s hs ht => hxy (hs.1.symm.trans ht.1)]
  exact prob_mono h (Set.iUnion₂_subset fun x _ => Set.inter_subset_right)

/-- The evaluation that adds up the utilities of the single values. -/
noncomputable def pointEval (μ : Set S → ℝ) (u : X → ℝ) (f : S → X) (A : Set S) : ℝ :=
  ∑' x, u x * μ (f ⁻¹' {x} ∩ A)

theorem pointEval_eventEval (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : IsBoundedFn u) : EventEval μ u (pointEval μ u) := by
  classical
  obtain ⟨C, hC⟩ := hb
  have hsum : ∀ (f : S → X) A, Summable fun x => μ (f ⁻¹' {x} ∩ A) := fun f A =>
    summable_of_sum_le (fun x => prob_nonneg h _) (sum_values_le h f A)
  have hle : ∀ (f : S → X) A x, ‖u x * μ (f ⁻¹' {x} ∩ A)‖ ≤ |C| * μ (f ⁻¹' {x} ∩ A) := by
    intro f A x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob_nonneg h _)]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (prob_nonneg h _)
  have hs : ∀ (f : S → X) A, Summable fun x => u x * μ (f ⁻¹' {x} ∩ A) := fun f A =>
    Summable.of_norm_bounded ((hsum f A).mul_left |C|) (hle f A)
  have hbd : ∀ (f : S → X) A, |pointEval μ u f A| ≤ |C| * μ A := by
    intro f A
    have h1 := tsum_of_norm_bounded ((hsum f A).mul_left |C|).hasSum (hle f A)
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((hsum f A).tsum_le_of_sum_le (sum_values_le h f A)) (abs_nonneg C))
  refine ⟨fun f g A hfg => ?_, fun f A B hd => ?_, fun x A => ?_, fun f A hA => ?_,
    fun f g k ε hε => ?_⟩
  · unfold pointEval
    refine tsum_congr fun x => ?_
    have e : f ⁻¹' {x} ∩ A = g ⁻¹' {x} ∩ A := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hfg s h2).symm.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hfg s h2).trans h1, h2⟩
    rw [e]
  · unfold pointEval
    rw [← (hs f A).tsum_add (hs f B)]
    refine tsum_congr fun x => ?_
    rw [Set.inter_union_distrib_left, prob_add h (hd.mono Set.inter_subset_right
      Set.inter_subset_right), mul_add]
  · unfold pointEval
    rw [tsum_eq_single x]
    · congr 2
      ext s
      simp [constAct]
    · intro y hy
      have e : constAct S x ⁻¹' {y} ∩ A = ∅ := by
        ext s
        simp [constAct, hy.symm]
      rw [e, prob_empty h, mul_zero]
  · have := hbd f A
    rw [hA, mul_zero] at this
    exact abs_nonpos_iff.1 this
  · obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions h isSetAlgebra_univ (ε / (|C| + 1))
      (by positivity)
    have key : ∀ (f : S → X) i, |pointEval μ u f (P i)| < ε := by
      intro f i
      have h1 := (lt_div_iff₀ (by positivity)).1 (hs i)
      have h2 := prob_nonneg h (P i)
      nlinarith [hbd f (P i)]
    exact ⟨n, P, hP, fun i => ⟨key f i, key g i, key k i⟩⟩

/-- **P7 cannot be dropped** (Gilboa, p. 150, after Savage): on every infinite set of states and
every infinite set of outcomes there is a relation that satisfies P1-P6, but no finitely additive
probability and utility represent it by expected utility. On acts with finitely many values it is
expected utility with a bounded utility. -/
theorem claim_11_3_P7_needed [Infinite S] [Infinite X] : ∃ r : (S → X) → (S → X) → Prop,
    (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r) ∧ ¬ AxiomP7 r ∧
      (∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
        IsBoundedFn u ∧ SimpleRep μ u r) ∧
      ¬ ∃ (ν : Set S → ℝ) (v : X → ℝ), IsFiniteProb Set.univ ν ∧ RepresentsEU ν v r := by
  classical
  obtain ⟨μ, f, h, hn, hf⟩ := exists_diffuse_act (S := S) (X := X)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let u : X → ℝ := fun z => if z = x then 2 else 1
  have hu : ∀ z, 1 ≤ u z ∧ u z ≤ 2 := by
    intro z
    by_cases hz : z = x <;> norm_num [u, hz]
  have hb : IsBoundedFn u := ⟨2, fun z => abs_le.2 ⟨by linarith [(hu z).1], (hu z).2⟩⟩
  have hc : ∃ x y, u x ≠ u y := ⟨x, y, by norm_num [u, hxy.symm]⟩
  have E := pointEval_eventEval h hn hb
  have hax := E.axioms h hc
  have hrep := E.simpleRep h
  have hno : ¬ ∃ (ν : Set S → ℝ) (v : X → ℝ), IsFiniteProb Set.univ ν ∧
      RepresentsEU ν v (evalPref (pointEval μ u)) := by
    rintro ⟨ν, v, hν, hr⟩
    obtain ⟨rfl, a, ha, b, hv⟩ := simpleRep_unique hrep h hn hc hr.simple hν
    -- the act `f` has the value zero in this evaluation, below every outcome
    have h0 : pointEval ν u f Set.univ = 0 := by
      unfold pointEval
      simp [hf]
    have h1 : ¬ evalPref (pointEval ν u) f (constAct S y) := by
      unfold evalPref
      rw [E.univ_const h, h0]
      linarith [(hu y).1]
    refine h1 ((hr _ _).2 ?_)
    have e1 : faIntegral ν (fun s => v (constAct S y s)) = v y := faIntegral_const h (v y)
    simp only [hv] at e1 ⊢
    rw [e1, faIntegral_affine h (bounded_act hb f)]
    have h2 := faIntegral_mono h (bounded_const 1) (bounded_act hb f) fun s => (hu (f s)).1
    rw [faIntegral_const h] at h2
    have h3 : u y = 1 := by simp [u, hxy.symm]
    rw [h3]
    nlinarith
  refine ⟨evalPref (pointEval μ u), hax, fun h7 => hno ?_, ⟨μ, u, h, hn, hb, hrep⟩, hno⟩
  obtain ⟨ν, v, hν, -, -, -, hr⟩ := theorem_6.1
    ⟨hax.1, hax.2.1, hax.2.2.1, hax.2.2.2.1, hax.2.2.2.2.1, hax.2.2.2.2.2, h7⟩
  exact ⟨ν, v, hν, hr⟩

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Splitting partitions evenly, and a linear limit for all sequences

Two tools for the example of `UnboundedUtility`: P1-P6 with an unbounded utility.

* `density_split`: for three functions `F G H : ℕ → ℕ` the natural numbers have a partition into
  `m` sets that split every level set `F = a`, `G = a`, `H = a` into `m` parts of equal density. A
  finitely additive probability need not have this property for infinitely many events at once; the
  density along an ultrafilter does. The cell of `k` is the number of earlier `k'` with the same
  pattern as `k`, modulo `m`; patterns are truncated at a slowly growing level so that there are few
  of them.
* `exists_limit_functional`: a linear functional on all real sequences that gives the limit of every
  convergent sequence. It is not monotone and has no limit meaning for divergent sequences.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability Filter Topology

/-! ### Counting along the classes of a function -/

open Classical in
/-- The number of earlier elements of the same class. -/
noncomputable def splitRank {T : Type*} (c : ℕ → T) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun l => c l = c k).card

open Classical in
theorem split_count_class {T : Type*} (c : ℕ → T) (t : T) (m j n : ℕ) :
    ((Finset.range n).filter fun k => c k = t ∧ splitRank c k % m = j).card =
      ((Finset.range ((Finset.range n).filter fun k => c k = t).card).filter
        fun i => i % m = j).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases hn : c n = t
    · have hr : splitRank c n = ((Finset.range n).filter fun k => c k = t).card := by
        unfold splitRank
        rw [hn]
      simp only [hn, true_and, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp), Finset.range_add_one, Finset.filter_insert, hr]
      split_ifs with hj
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), ih]
      · exact ih
    · simp only [hn, false_and, ↓reduceIte]
      exact ih

theorem split_count_mod {m j : ℕ} (hj : j < m) (n : ℕ) :
    |((((Finset.range n).filter fun i => i % m = j).card : ℕ) : ℝ) - n / m| ≤ 1 := by
  have h1 : ((Finset.range n).filter fun i => i % m = j).card = n.count (· ≡ j [MOD m]) := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp [Nat.ModEq, Nat.mod_eq_of_lt hj]
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [h1, Nat.count_modEq_card _ hm]
  have h2 := Nat.div_add_mod n m
  have h3 := Nat.mod_lt n hm
  have h4 : (n : ℝ) = m * (n / m : ℕ) + (n % m : ℕ) := by exact_mod_cast h2.symm
  have h5 : ((n % m : ℕ) : ℝ) < m := by exact_mod_cast h3
  have h6 : (0 : ℝ) ≤ ((n % m : ℕ) : ℝ) := Nat.cast_nonneg _
  have h7 : (n : ℝ) / m = (n / m : ℕ) + ((n % m : ℕ) : ℝ) / m := by
    rw [div_eq_iff hm'.ne', add_mul, div_mul_cancel₀ _ hm'.ne']
    linarith
  have h8 : ((n % m : ℕ) : ℝ) / m < 1 := (div_lt_one hm').2 h5
  have h9 : 0 ≤ ((n % m : ℕ) : ℝ) / m := by positivity
  rw [h7, abs_le]
  push_cast
  split_ifs <;> constructor <;> norm_num <;> linarith

theorem countBelow_fibers {T : Type*} [DecidableEq T] (c : ℕ → T) (A : Set ℕ) (n : ℕ) :
    countBelow A n = ∑ t ∈ (Finset.range n).image c, countBelow (A ∩ c ⁻¹' {t}) n := by
  classical
  unfold countBelow
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := (Finset.range n).image c)
    fun k hk => Finset.mem_coe.2 (Finset.mem_image_of_mem c (Finset.mem_filter.1 hk).1)]
  refine Finset.sum_congr rfl fun t _ => congrArg Finset.card (Finset.ext fun k => ?_)
  simp only [Finset.mem_filter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  tauto

theorem countBelow_eq_zero {A : Set ℕ} (hA : ∀ k, k ∉ A) (n : ℕ) : countBelow A n = 0 := by
  classical
  unfold countBelow
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ => hA k

open Classical in
theorem split_count {T : Type*} (c : ℕ → T) (C : Set T) {m j : ℕ} (hj : j < m) (n : ℕ) :
    |(countBelow {k | c k ∈ C ∧ splitRank c k % m = j} n : ℝ) -
      (countBelow {k | c k ∈ C} n : ℝ) / m| ≤ ((Finset.range n).image c).card := by
  have e1 : countBelow {k | c k ∈ C ∧ splitRank c k % m = j} n =
      ∑ t ∈ (Finset.range n).image c, if t ∈ C then
        ((Finset.range ((Finset.range n).filter fun k => c k = t).card).filter
          fun i => i % m = j).card else 0 := by
    rw [countBelow_fibers c]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rw [← split_count_class c t m j n]
      refine congrArg Finset.card (Finset.ext fun k => ?_)
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, ⟨-, h2⟩, h3⟩
        exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩
        exact ⟨h1, ⟨show c k ∈ C from h3.symm ▸ ht, h2⟩, h3⟩
    · refine countBelow_eq_zero ?_ n
      rintro k ⟨⟨h1, -⟩, h2⟩
      have h3 : c k = t := h2
      exact ht (h3 ▸ h1)
  have e2 : countBelow {k | c k ∈ C} n = ∑ t ∈ (Finset.range n).image c, if t ∈ C then
        ((Finset.range n).filter fun k => c k = t).card else 0 := by
    rw [countBelow_fibers c]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · refine congrArg Finset.card (Finset.ext fun k => ?_)
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, show c k ∈ C from h3.symm ▸ ht, h3⟩
    · refine countBelow_eq_zero ?_ n
      rintro k ⟨h1, h2⟩
      have h3 : c k = t := h2
      exact ht (h3 ▸ h1)
  rw [e1, e2]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
  split_ifs
  · exact split_count_mod hj _
  · simp

/-- If a function has few classes, the partition by rank splits every union of classes evenly. -/
theorem density_split_classes {T : Type*} [DecidableEq T] (c : ℕ → T)
    (hc : Tendsto (fun n : ℕ => (((Finset.range n).image c).card : ℝ) / n) atTop (𝓝 0))
    (C : Set T) {m j : ℕ} (hj : j < m) :
    density {k | c k ∈ C ∧ splitRank c k % m = j} = density {k | c k ∈ C} / m := by
  have h1 := (tendsto_density {k | c k ∈ C ∧ splitRank c k % m = j}).sub
    ((tendsto_density {k | c k ∈ C}).div_const (m : ℝ))
  have h2 : Tendsto (fun n => frequency {k | c k ∈ C ∧ splitRank c k % m = j} n -
      frequency {k | c k ∈ C} n / m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hc
    have h3 := split_count c C hj n
    have e : frequency {k | c k ∈ C ∧ splitRank c k % m = j} n - frequency {k | c k ∈ C} n / m =
        ((countBelow {k | c k ∈ C ∧ splitRank c k % m = j} n : ℝ) -
          (countBelow {k | c k ∈ C} n : ℝ) / m) / n := by
      unfold frequency
      ring
    rw [e, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    refine div_le_div_of_nonneg_right (h3.trans (le_of_eq ?_)) (Nat.cast_nonneg n)
    congr 2
    ext
    simp
  have := tendsto_nhds_unique h1 (h2.mono_left Nat.hyperfilter_le_atTop)
  linarith

/-- Events that agree outside a finite set have the same density. -/
theorem density_congr_finite {A B F : Set ℕ} (hF : F.Finite) (h : ∀ k ∉ F, k ∈ A ↔ k ∈ B) :
    density A = density B := by
  have key : ∀ A B : Set ℕ, (∀ k ∉ F, k ∈ A ↔ k ∈ B) → density A ≤ density B := by
    intro A B h
    have h1 := density_isFiniteProb.union_le isSetAlgebra_univ (A := B) (B := F) trivial trivial
    have h2 := prob_mono density_isFiniteProb (A := A) (B := B ∪ F) fun k hk => by
      by_cases hkF : k ∈ F
      · exact Or.inr hkF
      · exact Or.inl ((h k hkF).1 hk)
    rw [density_finite hF, add_zero] at h1
    exact h2.trans h1
  exact le_antisymm (key A B h) (key B A fun k hk => (h k hk).symm)

/-! ### A slowly growing level -/

/-- A level that grows slowly to infinity. -/
def splitLevel (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt k))

theorem splitLevel_mono : Monotone splitLevel := fun _ _ h =>
  Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h))

theorem splitLevel_lt {k b : ℕ} : splitLevel k < b ↔ k < b ^ 8 := by
  unfold splitLevel
  rw [Nat.sqrt_lt, Nat.sqrt_lt, Nat.sqrt_lt]
  ring_nf

theorem tendsto_splitLevel : Tendsto splitLevel atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 8)] with n hn
  by_contra h
  exact absurd (splitLevel_lt.1 (not_le.1 h)) (not_lt.2 hn)

theorem tendsto_splitLevel_ratio :
    Tendsto (fun n : ℕ => (((splitLevel n + 1) ^ 4 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 16 / (splitLevel n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_splitLevel)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hb : 1 ≤ splitLevel n := by
    by_contra h
    have := splitLevel_lt.1 (not_le.1 h)
    omega
  have h2 : splitLevel n ^ 8 ≤ n := by
    by_contra h
    exact lt_irrefl _ (splitLevel_lt.2 (not_le.1 h))
  set b := splitLevel n
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h2' : (b : ℝ) ^ 8 ≤ n := by exact_mod_cast h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hn' (by linarith)]
  push_cast
  have h3 : ((b : ℝ) + 1) ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h4 : (b : ℝ) ^ 5 ≤ b ^ 8 := pow_le_pow_right₀ hb' (by norm_num)
  calc ((b : ℝ) + 1) ^ 4 * b ≤ (2 * b) ^ 4 * b := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = 16 * (b : ℝ) ^ 5 := by ring
    _ ≤ 16 * n := by linarith

/-- **An even partition**: for three functions on the natural numbers there is a partition into `m`
sets each of which contains the fraction `1 / m` of every level set. -/
theorem density_split (F G H : ℕ → ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ P : Fin m → Set ℕ, IsEventPartition P ∧ ∀ i a,
      density (F ⁻¹' {a} ∩ P i) = density (F ⁻¹' {a}) / m ∧
      density (G ⁻¹' {a} ∩ P i) = density (G ⁻¹' {a}) / m ∧
      density (H ⁻¹' {a} ∩ P i) = density (H ⁻¹' {a}) / m := by
  let c : ℕ → ℕ × ℕ × ℕ × ℕ := fun k =>
    (splitLevel k, min (F k) (splitLevel k), min (G k) (splitLevel k), min (H k) (splitLevel k))
  have hc : Tendsto (fun n : ℕ => (((Finset.range n).image c).card : ℝ) / n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_splitLevel_ratio
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg n)
    let R := Finset.range (splitLevel n + 1)
    have hsub : (Finset.range n).image c ⊆ R ×ˢ R ×ˢ R ×ˢ R := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
      have h1 : splitLevel k ≤ splitLevel n := splitLevel_mono (Finset.mem_range.1 hk).le
      simp only [R, c, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨h1, (min_le_right _ _).trans h1, (min_le_right _ _).trans h1,
        (min_le_right _ _).trans h1⟩
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    simp only [R, Finset.card_product, Finset.card_range]
    ring
  let P : Fin m → Set ℕ := fun i => {k | splitRank c k % m = i}
  have key : ∀ (E : ℕ → ℕ) (C : ℕ → Set (ℕ × ℕ × ℕ × ℕ)),
      (∀ k a, c k ∈ C a ↔ a < splitLevel k ∧ min (E k) (splitLevel k) = a) → ∀ i a,
        density (E ⁻¹' {a} ∩ P i) = density (E ⁻¹' {a}) / m := by
    intro E C hC i a
    have hfin : {k | splitLevel k < a + 1}.Finite :=
      (Set.finite_lt_nat ((a + 1) ^ 8)).subset fun k hk => splitLevel_lt.1 hk
    have hiff : ∀ k ∉ {k | splitLevel k < a + 1}, (E k = a ↔ c k ∈ C a) := by
      intro k hk
      have hk' : a < splitLevel k := by
        have : ¬ splitLevel k < a + 1 := hk
        omega
      rw [hC]
      constructor
      · intro h
        exact ⟨hk', by rw [h]; exact min_eq_left hk'.le⟩
      · rintro ⟨-, h⟩
        rcases min_choice (E k) (splitLevel k) with h1 | h1 <;> omega
    have h1 : density (E ⁻¹' {a} ∩ P i) = density {k | c k ∈ C a ∧ splitRank c k % m = i} :=
      density_congr_finite hfin fun k hk => and_congr (hiff k hk) Iff.rfl
    have h2 : density (E ⁻¹' {a}) = density {k | c k ∈ C a} :=
      density_congr_finite hfin fun k hk => hiff k hk
    rw [h1, h2]
    exact density_split_classes c hc (C a) i.2
  refine ⟨P, ⟨fun i j hij => Set.disjoint_left.2 fun k hi hj => hij (Fin.ext (hi.symm.trans hj)),
    Set.eq_univ_of_forall fun k => Set.mem_iUnion.2 ⟨⟨_, Nat.mod_lt _ hm⟩, rfl⟩⟩, fun i a =>
    ⟨key F (fun a => {p | a < p.1 ∧ p.2.1 = a}) (fun _ _ => Iff.rfl) i a,
      key G (fun a => {p | a < p.1 ∧ p.2.2.1 = a}) (fun _ _ => Iff.rfl) i a,
      key H (fun a => {p | a < p.1 ∧ p.2.2.2 = a}) (fun _ _ => Iff.rfl) i a⟩⟩

/-! ### A linear extension of the limit -/

/-- There is a linear functional on all real sequences that extends the limit. -/
theorem exists_limit_functional : ∃ T : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ (s : ℕ → ℝ) (L : ℝ),
    Tendsto s atTop (𝓝 L) → T s = L := by
  let C : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {s | ∃ L, Tendsto s atTop (𝓝 L)}
      add_mem' := by
        rintro s t ⟨L, hL⟩ ⟨K, hK⟩
        exact ⟨L + K, hL.add hK⟩
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      smul_mem' := by
        rintro a s ⟨L, hL⟩
        exact ⟨a * L, hL.const_mul a⟩ }
  have hC : ∀ s : C, ∃ L, Tendsto s.1 atTop (𝓝 L) := fun s => s.2
  choose l hl using hC
  let f : C →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun s t => tendsto_nhds_unique (hl (s + t)) ((hl s).add (hl t))
      map_smul' := fun a s => tendsto_nhds_unique (hl (a • s)) ((hl s).const_mul a) }
  obtain ⟨T, hT⟩ := f.exists_extend
  refine ⟨T, fun s L hs => ?_⟩
  have h1 : T s = l ⟨s, L, hs⟩ := congrArg (fun g : C →ₗ[ℝ] ℝ => g ⟨s, L, hs⟩) hT
  rw [h1]
  exact tendsto_nhds_unique (hl ⟨s, L, hs⟩) hs

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Is the utility bounded because of P3?

Gilboa, Section 11.5, p. 156: "The boundedness of `u` follows from P3", because acts as in the
St. Petersburg paradox would have infinite expected utility and could not be improved.

* The argument is right if the relation is given by expected utility also when this is infinite:
  `claim_11_5_petersburg` and `claim_11_5_extended_not_P3`.
* The statement about the axioms is not: `claim_11_5_bounded_printed_false` gives, on every infinite
  set of states and every infinite set of outcomes, a relation with P1-P6 that is expected utility
  with an unbounded utility on the acts with finitely many values. The other acts are ranked by a
  linear functional that extends the limit of the truncated expected utilities.
* With P7 the utility is bounded: `claim_11_5_utility_bounded` in `SavageTheorem`.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations Filter Topology

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ}

/-! ### P1-P6 do not bound the utility -/

/-- The evaluation of an act by a linear functional `T` on the sequence of expected utilities
truncated at the outcomes numbered below `N`; the outcome with number `a` has utility `a`. -/
noncomputable def limitEval (T : (ℕ → ℝ) →ₗ[ℝ] ℝ) (μ : Set S → ℝ) (j : ℕ → X) (f : S → X)
    (A : Set S) : ℝ :=
  T fun N => ∑ a ∈ Finset.range N, (a : ℝ) * μ (f ⁻¹' {j a} ∩ A)

theorem limitEval_eventEval {T : (ℕ → ℝ) →ₗ[ℝ] ℝ}
    (hT : ∀ (s : ℕ → ℝ) (L : ℝ), Tendsto s atTop (𝓝 L) → T s = L) (h : IsFiniteProb Set.univ μ)
    {j : ℕ → X} (hj : Function.Injective j) (hu : ∀ a, u (j a) = a)
    (hu0 : ∀ x, (∀ a, j a ≠ x) → u x = 0)
    (hsplit : ∀ (f g k : S → X) (m : ℕ), 0 < m → ∃ P : Fin m → Set S, IsEventPartition P ∧
      ∀ i a, μ (f ⁻¹' {j a} ∩ P i) = μ (f ⁻¹' {j a}) / m ∧
        μ (g ⁻¹' {j a} ∩ P i) = μ (g ⁻¹' {j a}) / m ∧
        μ (k ⁻¹' {j a} ∩ P i) = μ (k ⁻¹' {j a}) / m) :
    EventEval μ u (limitEval T μ j) := by
  classical
  refine ⟨fun f g A hfg => ?_, fun f A B hd => ?_, fun x A => ?_, fun f A hA => ?_,
    fun f g k ε hε => ?_⟩
  · unfold limitEval
    congr 1
    funext N
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : f ⁻¹' {j a} ∩ A = g ⁻¹' {j a} ∩ A := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hfg s h2).symm.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hfg s h2).trans h1, h2⟩
    rw [e]
  · unfold limitEval
    rw [← map_add]
    congr 1
    funext N
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Set.inter_union_distrib_left, prob_add h (hd.mono Set.inter_subset_right
      Set.inter_subset_right), mul_add]
  · refine hT _ _ ?_
    by_cases hx : ∃ a, j a = x
    · obtain ⟨b, rfl⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop b] with N hN
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.2 hN), hu]
      · congr 2
        ext s
        simp [constAct]
      · intro a _ ha
        have e : constAct S (j b) ⁻¹' {j a} ∩ A = ∅ := by
          ext s
          simp [constAct, hj.eq_iff, ha.symm]
        rw [e, prob_empty h, mul_zero]
    · simp only [not_exists] at hx
      rw [hu0 x hx, zero_mul]
      refine tendsto_const_nhds.congr fun N => (Finset.sum_eq_zero fun a _ => ?_).symm
      have e : constAct S x ⁻¹' {j a} ∩ A = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs => hx a (show x = j a from hs.1).symm
      rw [e, prob_empty h, mul_zero]
  · refine hT _ _ (tendsto_const_nhds.congr fun N => (Finset.sum_eq_zero fun a _ => ?_).symm)
    have : μ (f ⁻¹' {j a} ∩ A) = 0 :=
      le_antisymm ((prob_mono h Set.inter_subset_right).trans hA.le) (prob_nonneg h _)
    rw [this, mul_zero]
  · obtain ⟨n, hn⟩ := exists_nat_gt ((|limitEval T μ j f Set.univ| +
      |limitEval T μ j g Set.univ| + |limitEval T μ j k Set.univ|) / ε)
    have hq := (div_lt_iff₀ hε).1 hn
    have n1 := abs_nonneg (limitEval T μ j f Set.univ)
    have n2 := abs_nonneg (limitEval T μ j g Set.univ)
    have n3 := abs_nonneg (limitEval T μ j k Set.univ)
    have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) ≤ _).trans_lt hn
    obtain ⟨P, hP, hs⟩ := hsplit f g k n (by exact_mod_cast hn0)
    have key : ∀ (f : S → X) i, (∀ a, μ (f ⁻¹' {j a} ∩ P i) = μ (f ⁻¹' {j a}) / n) →
        |limitEval T μ j f Set.univ| < n * ε → |limitEval T μ j f (P i)| < ε := by
      intro f i h1 h2
      have e : limitEval T μ j f (P i) = (1 / n : ℝ) * limitEval T μ j f Set.univ := by
        unfold limitEval
        rw [← smul_eq_mul, ← map_smul]
        congr 1
        funext N
        rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [h1, Set.inter_univ]
        ring
      rw [e, abs_mul, abs_of_pos (one_div_pos.2 hn0), one_div, inv_mul_lt_iff₀ hn0]
      exact h2
    exact ⟨n, P, hP, fun i => ⟨key f i (fun a => (hs i a).1) (by linarith),
      key g i (fun a => (hs i a).2.1) (by linarith),
      key k i (fun a => (hs i a).2.2) (by linarith)⟩⟩

/-- **"The boundedness of `u` follows from P3" is false for the axioms** (Gilboa, p. 156): on every
infinite set of states and every infinite set of outcomes there is a relation that satisfies P1-P6,
hence P3, and that is expected utility with an unbounded utility on acts with finitely many values.
Every utility that represents it on these acts is unbounded, so no bounded utility represents it. P7
fails. -/
theorem claim_11_5_bounded_printed_false [Infinite S] [Infinite X] :
    ∃ r : (S → X) → (S → X) → Prop,
      (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r) ∧ ¬ AxiomP7 r ∧
      (∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
        SimpleRep μ u r) ∧
      ∀ (ν : Set S → ℝ) (v : X → ℝ), IsFiniteProb Set.univ ν → SimpleRep ν v r →
        ¬ IsBoundedFn v := by
  classical
  let i := Infinite.natEmbedding S
  let j := Infinite.natEmbedding X
  obtain ⟨h, hn⟩ := exists_nonAtomic_of_injective density_isFiniteProb density_isNonAtomic
    i.injective
  set μ : Set S → ℝ := fun A => density (i ⁻¹' A) with hμ
  obtain ⟨T, hT⟩ := exists_limit_functional
  -- number the outcomes
  let φ : X → ℕ := fun x => if hx : ∃ a, j a = x then hx.choose + 1 else 0
  have hφ : ∀ x a, φ x = a + 1 ↔ x = j a := by
    intro x a
    by_cases hx : ∃ a, j a = x
    · have h1 : φ x = hx.choose + 1 := by simp only [φ, hx, ↓reduceDIte]
      rw [h1, Nat.add_right_cancel_iff]
      constructor
      · intro h2
        rw [← h2]
        exact hx.choose_spec.symm
      · intro h2
        exact j.injective (hx.choose_spec.trans h2)
    · have h1 : φ x = 0 := by simp only [φ, hx, ↓reduceDIte]
      rw [h1]
      exact ⟨fun h2 => by omega, fun h2 => (hx ⟨a, h2.symm⟩).elim⟩
  let u : X → ℝ := fun x => ((φ x - 1 : ℕ) : ℝ)
  have hu : ∀ a, u (j a) = a := by
    intro a
    have : φ (j a) = a + 1 := (hφ _ _).2 rfl
    simp [u, this]
  have hu0 : ∀ x, (∀ a, j a ≠ x) → u x = 0 := by
    intro x hx
    have : φ x = 0 := by
      by_contra h0
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact hx a ((hφ x a).1 ha).symm
    simp [u, this]
  have E : EventEval μ u (limitEval T μ j) := by
    refine limitEval_eventEval hT h j.injective hu hu0 fun f g k m hm => ?_
    obtain ⟨P, hP, hs⟩ := density_split (fun n => φ (f (i n))) (fun n => φ (g (i n)))
      (fun n => φ (k (i n))) hm
    refine ⟨fun q => {s | Function.invFun i s ∈ P q}, ⟨fun p q hpq =>
      (hP.disjoint hpq).preimage (Function.invFun i), Set.eq_univ_of_forall fun s => ?_⟩,
      fun q a => ?_⟩
    · have : Function.invFun i s ∈ ⋃ q, P q := by rw [hP.iUnion_eq]; trivial
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 this
      exact Set.mem_iUnion.2 ⟨q, hq⟩
    · have e1 : ∀ f : S → X, i ⁻¹' (f ⁻¹' {j a} ∩ {s | Function.invFun i s ∈ P q}) =
          (fun n => φ (f (i n))) ⁻¹' {a + 1} ∩ P q := by
        intro f
        ext n
        have h1 : Function.invFun i (i n) = n := Function.leftInverse_invFun i.injective n
        have h2 := hφ (f (i n)) a
        constructor
        · rintro ⟨h3, h4⟩
          have h4' : Function.invFun i (i n) ∈ P q := h4
          rw [h1] at h4'
          exact ⟨h2.2 h3, h4'⟩
        · rintro ⟨h3, h4⟩
          refine ⟨h2.1 h3, ?_⟩
          change Function.invFun i (i n) ∈ P q
          rwa [h1]
      have e2 : ∀ f : S → X, i ⁻¹' (f ⁻¹' {j a}) = (fun n => φ (f (i n))) ⁻¹' {a + 1} := by
        intro f
        ext n
        exact (hφ (f (i n)) a).symm
      simp only [hμ, e1, e2]
      exact hs q (a + 1)
  have hc : ∃ x y, u x ≠ u y := ⟨j 1, j 0, by rw [hu, hu]; norm_num⟩
  have hax := E.axioms h hc
  have hrep := E.simpleRep h
  have hunb : ¬ IsBoundedFn u := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have := (abs_le.1 (hC (j n))).2
    rw [hu] at this
    linarith
  have hall : ∀ (ν : Set S → ℝ) (v : X → ℝ), IsFiniteProb Set.univ ν →
      SimpleRep ν v (evalPref (limitEval T μ j)) → ¬ IsBoundedFn v := by
    intro ν v hν hv hvb
    obtain ⟨-, a, ha, b, he⟩ := simpleRep_unique hrep h hn hc hv hν
    refine hunb ?_
    have e : u = fun x => 1 / a * v x + -(b / a) := by
      funext x
      rw [he]
      field_simp
      ring
    rw [e]
    exact bounded_affine hvb _ _
  refine ⟨_, hax, fun h7 => ?_, ⟨μ, u, h, hn, hrep⟩, hall⟩
  exact hunb (claim_11_5_utility_bounded
    ⟨hax.1, hax.2.1, hax.2.2.1, hax.2.2.2.1, hax.2.2.2.2.1, hax.2.2.2.2.2, h7⟩ h hrep)

/-! ### The argument of the text: infinite expected utility -/

/-- Expected utility in `[0, ∞]` for a nonnegative utility: the limit of the truncated ones. -/
noncomputable def extEU (μ : Set S → ℝ) (u : X → ℝ) (f : S → X) : ENNReal :=
  ⨆ n : ℕ, ENNReal.ofReal (faIntegral μ fun s => min (u (f s)) n)

/-- The relation given by expected utility in `[0, ∞]`. -/
def extPref (μ : Set S → ℝ) (u : X → ℝ) (f g : S → X) : Prop := extEU μ u g ≤ extEU μ u f

theorem bounded_min (hu : ∀ x, 0 ≤ u x) (f : S → X) (n : ℕ) :
    IsBoundedFn fun s => min (u (f s)) n :=
  ⟨n, fun s => abs_le.2 ⟨by
    have h1 : (0 : ℝ) ≤ min (u (f s)) n := le_min (hu _) (Nat.cast_nonneg n)
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith, min_le_right _ _⟩⟩

/-- For acts with a bounded utility this is the usual expected utility. -/
theorem extEU_of_bounded (h : IsFiniteProb Set.univ μ) (hu : ∀ x, 0 ≤ u x) {f : S → X}
    (hf : IsBoundedFn fun s => u (f s)) :
    extEU μ u f = ENNReal.ofReal (faIntegral μ fun s => u (f s)) := by
  refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal
    (faIntegral_mono h (bounded_min hu f n) hf fun s => min_le_left _ _)) ?_
  obtain ⟨C, hC⟩ := hf
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine le_iSup_of_le n (le_of_eq ?_)
  congr 2
  funext s
  exact (min_eq_left (((abs_le.1 (hC s)).2).trans hn)).symm

/-- **The St. Petersburg act** (Gilboa, p. 156): if the utility is unbounded there are an act `f`,
an event `A` of probability one half and outcomes `x ≻ y` such that `f_A^x` and `f_A^y` both have
infinite expected utility. -/
theorem claim_11_5_petersburg (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hu : ∀ x, 0 ≤ u x) (hub : ¬ IsBoundedFn u) : ∃ (f : S → X) (A : Set S) (x y : X),
      μ A = 1 / 2 ∧ u y < u x ∧ extEU μ u (splice f (constAct S x) A) = ⊤ ∧
      extEU μ u (splice f (constAct S y) A) = ⊤ := by
  have hub' : ∀ C, ∃ x, C < u x := by
    intro C
    by_contra hC
    simp only [not_exists, not_lt] at hC
    exact hub ⟨C, fun x => abs_le.2 ⟨by linarith [hu x, hC x], hC x⟩⟩
  choose z hz using fun n : ℕ => hub' (n * 2 ^ (n + 1))
  obtain ⟨f, D, hD, hd, hfD, -⟩ := exists_petersburg_act hn h z
  obtain ⟨x, hx⟩ := hub' (u (z 0))
  have key : ∀ w, extEU μ u (splice f (constAct S w) (D 0)) = ⊤ := by
    intro w
    by_contra htop
    obtain ⟨n, hlt⟩ := ENNReal.exists_nat_gt htop
    obtain ⟨m, hm⟩ := exists_nat_ge (u (z (n + 1)))
    refine absurd hlt (not_lt.2 (le_iSup_of_le m ?_))
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := bounded_min hu (splice f (constAct S w) (D 0)) m
    rw [← evInt_compl h hb (D (n + 1))]
    have h1 := le_evInt h hb (A := (D (n + 1))ᶜ) (c := 0) fun s _ =>
      le_min (hu _) (Nat.cast_nonneg m)
    have h2 := le_evInt h hb (A := D (n + 1)) (c := u (z (n + 1))) fun s hs => by
      have h3 : s ∉ D 0 := fun h0 => Set.disjoint_left.1 (hd 0 (n + 1) n.succ_pos) h0 hs
      rw [splice_notMem _ _ h3, hfD _ s hs]
      exact le_min le_rfl hm
    rw [hD] at h2
    have h4 : ((n + 1 : ℕ) : ℝ) ≤ u (z (n + 1)) * (1 / 2) ^ (n + 1 + 1) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (hz (n + 1)).le
    push_cast at h4
    linarith
  exact ⟨f, D 0, x, z 0, by rw [hD]; norm_num, hx, key x, key (z 0)⟩

/-- **Expected utility with infinite values violates P3** (Gilboa, p. 156): this is the argument of
the text, for a relation that ranks all acts by expected utility in `[0, ∞]`. -/
theorem claim_11_5_extended_not_P3 (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hu : ∀ x, 0 ≤ u x) (hub : ¬ IsBoundedFn u) : ¬ AxiomP3 (extPref μ u : (S → X) → _ → Prop) := by
  intro h3
  obtain ⟨f, A, x, y, hA, hxy, h1, h2⟩ := claim_11_5_petersburg h hn hu hub
  have hc : ∀ x, extEU μ u (constAct S x) = ENNReal.ofReal (u x) := fun x =>
    (extEU_of_bounded (f := constAct S x) h hu (bounded_const (u x))).trans
      (congrArg ENNReal.ofReal (faIntegral_const h (u x)))
  have hx0 : 0 < u x := (hu y).trans_lt hxy
  have hnull : ¬ IsNullEvent (extPref μ u) A := by
    intro hN
    have h4 := (hN (constAct S y) (constAct S x)).1 (constAct S y)
    unfold extPref at h4
    rw [splice_self, hc] at h4
    change extEU μ u (bet x y A) ≤ _ at h4
    rw [extEU_of_bounded h hu (bounded_of_finite_range u (finite_range_bet x y A)),
      faIntegral_bet h, hA, ENNReal.ofReal_le_ofReal_iff (hu y)] at h4
    linarith
  have h5 := (h3 f A hnull y x).2 (by
    unfold extPref
    rw [h1, h2])
  unfold extPref at h5
  rw [hc, hc, ENNReal.ofReal_le_ofReal_iff (hu y)] at h5
  linarith

/-- An instance of the last two results: an unbounded nonnegative utility on the natural
numbers. -/
theorem petersburg_instance : ∃ (μ : Set ℕ → ℝ) (u : ℕ → ℝ), IsFiniteProb Set.univ μ ∧
    IsNonAtomic Set.univ μ ∧ (∀ x, 0 ≤ u x) ∧ ¬ IsBoundedFn u := by
  refine ⟨density, fun n => n, density_isFiniteProb, density_isNonAtomic,
    fun n => n.cast_nonneg, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  linarith [(abs_le.1 (hC n)).2]

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Distributions of acts

Gilboa, Section 11.7, pp. 160-161, on the last steps of Savage's proof, and Section 11.6, p. 157, on
probabilistic sophistication.

* `claim_11_7_same_distribution`: acts with finitely many values and the same distribution are
  equivalent.
* `claim_11_7_lottery_relation`: so the relation induces one on lotteries with finite support, and
  this relation satisfies the axioms of von Neumann and Morgenstern.
* `claim_11_6_sophisticated`: an expected utility maximiser is probabilistically sophisticated.
* `claim_11_6_median`: the ranking by the median is probabilistically sophisticated too, but it is
  not expected utility for any probability and utility.

The statements about lotteries are proved here from the representation, not on the way to it.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability Gilboa.LotteriesBets CE.Foundations
open Kreps.ChoiceUnderUncertainty

variable {S X : Type*} {μ ν : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-! ### Lotteries -/

/-- The act `f` has finitely many values and the lottery `P` is its distribution. -/
def HasLaw (μ : Set S → ℝ) (f : S → X) (P : SimpleLottery X) : Prop :=
  (Set.range f).Finite ∧ ∀ x, P.weights x = μ (f ⁻¹' {x})

/-- Expected utility of an act is the expected utility of its distribution. -/
theorem HasLaw.expectedUtility (h : IsFiniteProb Set.univ μ) {f : S → X} {P : SimpleLottery X}
    (hf : HasLaw μ f P) (u : X → ℝ) :
    faIntegral μ (fun s => u (f s)) = ExpectedUtility u P := by
  classical
  obtain ⟨hr, hw⟩ := hf
  have hfin : (Set.range fun s => u (f s)).Finite := (hr.image u).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨f s, ⟨s, rfl⟩, rfl⟩)
  rw [faIntegral_eq_simpleInt h hfin,
    simpleInt_comp h f u (hr.toFinset ∪ P.weights.support) fun s => by simp,
    expectedUtility_eq_finsum, finsum_eq_sum_of_support_subset (s := hr.toFinset ∪
      P.weights.support)]
  · exact Finset.sum_congr rfl fun x _ => by rw [hw, mul_comm]
  · intro x hx
    have : P.weights x ≠ 0 := left_ne_zero_of_mul hx
    simp [this]

/-- Every act with finitely many values has a distribution. -/
theorem exists_law (h : IsFiniteProb Set.univ μ) {f : S → X} (hf : (Set.range f).Finite) :
    ∃ P : SimpleLottery X, HasLaw μ f P := by
  classical
  have h0 : ∀ x, x ∉ Set.range f → μ (f ⁻¹' {x}) = 0 := by
    intro x hx
    have : f ⁻¹' {x} = ∅ := Set.eq_empty_of_forall_notMem fun s hs => hx ⟨s, hs⟩
    rw [this, prob_empty h]
  have hsupp : (Function.support fun x => μ (f ⁻¹' {x})) ⊆ Set.range f := fun x hx => by
    by_contra hn
    exact hx (h0 x hn)
  let w : X →₀ ℝ := Finsupp.ofSupportFinite (fun x => μ (f ⁻¹' {x})) (hf.subset hsupp)
  have hw : ∀ x, w x = μ (f ⁻¹' {x}) := fun x => rfl
  refine ⟨⟨w, fun x => by rw [Finsupp.coe_zero, Pi.zero_apply, hw]; exact prob_nonneg h _, ?_⟩,
    hf, hw⟩
  have h1 : w.sum (fun _ p => p) = ∑ x ∈ hf.toFinset, w x :=
    Finsupp.sum_of_support_subset _ (fun x hx => by
      have : w x ≠ 0 := Finsupp.mem_support_iff.1 hx
      exact (Set.Finite.mem_toFinset hf).2 (hsupp this)) _ fun _ _ => rfl
  rw [h1]
  have h2 := simpleInt_comp h f (fun _ => (1 : ℝ)) hf.toFinset fun s => by simp
  rw [simpleInt_const h] at h2
  simpa [hw] using h2.symm

/-- Every lottery is the distribution of an act, because the probability is non-atomic. -/
theorem exists_act_of_lottery (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (P : SimpleLottery X) : ∃ f : S → X, HasLaw μ f P := by
  classical
  have hne := P.support_weights_nonempty
  obtain ⟨n, hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hne)
  let e : Fin (n + 1) ≃ P.weights.support := (Finset.equivFinOfCardEq hcard).symm
  have hsum : ∑ i, P.weights (e i) = 1 := by
    rw [e.sum_comp fun x : P.weights.support => P.weights x,
      Finset.sum_coe_sort P.weights.support fun x => P.weights x]
    exact P.total
  obtain ⟨Q, -, hd, hU, hm⟩ := hn.exists_partition h isSetAlgebra_univ n (A := Set.univ) trivial
    (fun i => P.weights (e i)) (fun i => P.nonneg _) (by rw [hsum, h.univ_eq])
  have hex : ∀ s, ∃ i, s ∈ Q i := fun s => Set.mem_iUnion.1 (by rw [hU]; trivial)
  choose i hi using hex
  have huniq : ∀ s k, s ∈ Q k → i s = k := by
    intro s k hk
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) (hi s) hk
  refine ⟨fun s => e (i s), (P.weights.support.finite_toSet).subset (by
    rintro _ ⟨s, rfl⟩
    exact (e (i s)).2), fun x => ?_⟩
  by_cases hx : x ∈ P.weights.support
  · have h1 : (fun s => ((e (i s) : P.weights.support) : X)) ⁻¹' {x} = Q (e.symm ⟨x, hx⟩) := by
      ext s
      constructor
      · intro hs
        have h2 : e (i s) = ⟨x, hx⟩ := Subtype.ext hs
        rw [← h2, Equiv.symm_apply_apply]
        exact hi s
      · intro hs
        have h2 := huniq s _ hs
        change ((e (i s) : P.weights.support) : X) = x
        rw [h2, Equiv.apply_symm_apply]
    rw [h1, hm, Equiv.apply_symm_apply]
  · have h1 : (fun s => ((e (i s) : P.weights.support) : X)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hx (by
        have h2 : ((e (i s) : P.weights.support) : X) = x := hs
        exact h2 ▸ (e (i s)).2)
    rw [h1, prob_empty h]
    exact Finsupp.notMem_support_iff.1 hx

/-- **Only the distribution matters** (Gilboa, p. 160): let `μ` represent the ranking of events by
bets on some outcomes `x ≻ y`. Under P1-P4 and P6, two acts with finitely many values that have the
same distribution are equivalent. -/
theorem claim_11_7_same_distribution (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r)
    (h4 : AxiomP4 r) (h6 : AxiomP6 r) {x y : X} (hxy : StrictPart r (constAct S x) (constAct S y))
    (hν : IsFiniteProb Set.univ ν) (hr : RepresentsEvents Set.univ (betRel r x y) ν) {f g : S → X}
    (hf : (Set.range f).Finite) (hg : (Set.range g).Finite)
    (hfg : ∀ z, ν (f ⁻¹' {z}) = ν (g ⁻¹' {z})) : IndiffPart r f g := by
  classical
  obtain ⟨μ, u, h, hn, hx, hy, hrep⟩ := simple_acts_utility h1 h2 h3 h4 h6 hxy
  have hb : RepresentsEvents Set.univ (betRel r x y) μ := by
    intro A _ B _
    unfold betRel
    rw [hrep _ _ (finite_range_bet x y A) (finite_range_bet x y B), faIntegral_bet h,
      faIntegral_bet h, hx, hy]
    norm_num
  have hμν : ν = μ := funext fun A => representsEvents_unique isSetAlgebra_univ h hn hb hν
    (fun A hA B hB hAB => (hr A hA B hB).1 hAB) A trivial
  subst hμν
  obtain ⟨P, hP⟩ := exists_law h hf
  have hP' : HasLaw ν g P := ⟨hg, fun z => (hP.2 z).trans (hfg z)⟩
  have e := (hP.expectedUtility h u).trans (hP'.expectedUtility h u).symm
  exact ⟨(hrep f g hf hg).2 e.ge, (hrep g f hg hf).2 e.le⟩

/-- **The relation on lotteries** (Gilboa, pp. 160-161): under P1-P4 and P6 with outcomes `x ≻ y`
there is a non-atomic probability for which acts with finitely many values are ranked by their
distributions, exactly one relation on lotteries describes this ranking, and it satisfies the axioms
V1-V3 of von Neumann and Morgenstern. -/
theorem claim_11_7_lottery_relation (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r)
    (h4 : AxiomP4 r) (h6 : AxiomP6 r) {x y : X}
    (hxy : StrictPart r (constAct S x) (constAct S y)) :
    ∃ μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
      ∃ R : SimpleLottery X → SimpleLottery X → Prop, VNMAxioms R ∧
        (∀ f g P Q, HasLaw μ f P → HasLaw μ g Q → (r f g ↔ R P Q)) ∧
        ∀ R' : SimpleLottery X → SimpleLottery X → Prop,
          (∀ f g P Q, HasLaw μ f P → HasLaw μ g Q → (r f g ↔ R' P Q)) → R' = R := by
  obtain ⟨μ, u, h, hn, -, -, hrep⟩ := simple_acts_utility h1 h2 h3 h4 h6 hxy
  have key : ∀ f g P Q, HasLaw μ f P → HasLaw μ g Q →
      (r f g ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) := by
    intro f g P Q hP hQ
    rw [hrep f g hP.1 hQ.1, hP.expectedUtility h u, hQ.expectedUtility h u]
  refine ⟨μ, h, hn, _, theorem_3_necessity u, key, fun R' hR' => ?_⟩
  funext P Q
  obtain ⟨f, hf⟩ := exists_act_of_lottery h hn P
  obtain ⟨g, hg⟩ := exists_act_of_lottery h hn Q
  exact propext ((hR' f g P Q hf hg).symm.trans (key f g P Q hf hg))

/-! ### Probabilistic sophistication -/

/-- **Probabilistic sophistication** with respect to `μ` (Machina and Schmeidler; Gilboa, p. 157):
the comparison of two acts depends only on the distributions of outcomes that they induce. -/
def IsSophisticated (μ : Set S → ℝ) (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ f f' g g' : S → X, (∀ B : Set X, μ (f ⁻¹' B) = μ (f' ⁻¹' B)) →
    (∀ B : Set X, μ (g ⁻¹' B) = μ (g' ⁻¹' B)) → (r f g ↔ r f' g')

/-- An expected utility maximiser is probabilistically sophisticated (Gilboa, p. 157). -/
theorem claim_11_6_sophisticated (h : IsFiniteProb Set.univ μ) (hb : IsBoundedFn u)
    (hr : RepresentsEU μ u r) : IsSophisticated μ r := by
  have key : ∀ f f' : S → X, (∀ B : Set X, μ (f ⁻¹' B) = μ (f' ⁻¹' B)) →
      faIntegral μ (fun s => u (f s)) = faIntegral μ (fun s => u (f' s)) := by
    intro f f' hf
    rw [faIntegral_comp h f hb, faIntegral_comp h f' hb, funext hf]
  intro f f' g g' hf hg
  rw [hr, hr, key f f' hf, key g g' hg]

/-- The ranking of acts with outcomes `1` and `0` by the (upper) median: the median of `f` is `1`
iff `f = 1` has probability at least one half. -/
def medianPref (μ : Set S → ℝ) (f g : S → Bool) : Prop :=
  1 / 2 ≤ μ {s | g s = true} → 1 / 2 ≤ μ {s | f s = true}

/-- **A subjective probability without expected utility** (Gilboa, p. 157, on Rostek): for a
non-atomic probability the maximisation of the median is a weak order with `1 ≻ 0` that is
probabilistically sophisticated, but no probability and utility represent it by expected utility. -/
theorem claim_11_6_median (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ) :
    AxiomP1 (medianPref μ) ∧ StrictPart (medianPref μ) (constAct S true) (constAct S false) ∧
      IsSophisticated μ (medianPref μ) ∧
      ¬ ∃ (ν : Set S → ℝ) (v : Bool → ℝ), IsFiniteProb Set.univ ν ∧
        RepresentsEU ν v (medianPref μ) := by
  have ht : {s | constAct S true s = true} = Set.univ := by simp [constAct]
  have hf : {s | constAct S false s = true} = ∅ := by simp [constAct]
  have hs : StrictPart (medianPref μ) (constAct S true) (constAct S false) := by
    unfold StrictPart medianPref
    rw [ht, hf, h.univ_eq, prob_empty h]
    norm_num
  refine ⟨⟨fun f g => ?_, fun f g k h1 h2 h3 => h1 (h2 h3)⟩, hs, ?_, ?_⟩
  · by_cases hg : 1 / 2 ≤ μ {s | g s = true}
    · exact Or.inr fun _ => hg
    · exact Or.inl fun h => (hg h).elim
  · intro f f' g g' h1 h2
    have e1 : μ {s | f s = true} = μ {s | f' s = true} := h1 {true}
    have e2 : μ {s | g s = true} = μ {s | g' s = true} := h2 {true}
    unfold medianPref
    rw [e1, e2]
  · rintro ⟨ν, v, hν, hr⟩
    have hv := (hr.const_strict hν true false).1 hs
    obtain ⟨P, -, hP, hm⟩ := hn.exists_uniform_partition h isSetAlgebra_univ (n := 4) (by norm_num)
    -- bets on events of probability one quarter are worth nothing
    have hz : ∀ i, ν (P i) = 0 := by
      intro i
      have e : {s | bet true false (P i) s = true} = P i := by
        ext s
        by_cases hs : s ∈ P i
        · simp [bet_mem hs, hs]
        · simp [bet_notMem hs, hs]
      have h1 : medianPref μ (constAct S false) (bet true false (P i)) := by
        unfold medianPref
        rw [e, hm]
        norm_num
      have h2 := (hr _ _).1 h1
      have h3 : faIntegral ν (fun s => v (constAct S false s)) = v false :=
        faIntegral_const hν (v false)
      rw [faIntegral_bet hν, h3] at h2
      refine le_antisymm ?_ (prob_nonneg hν _)
      by_contra hpos
      nlinarith [mul_pos (sub_pos.2 hv) (not_le.1 hpos)]
    have h1 := prob_partition hν hP Set.univ
    simp only [Set.univ_inter, hz, Finset.sum_const_zero, hν.univ_eq] at h1
    norm_num at h1

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# State-dependent utility

Gilboa, Section 13.2, pp. 179-183: the critique of P3 and P4 and formula (22).

* `claim_13_2_order_on_outcomes`, `claim_13_2_P3_independence`, `claim_13_2_P4_independence`: P2
  gives every event an order on outcomes; P3 says that it does not depend on the event, and P4 that
  the order on events does not depend on the prizes.
* `claim_13_2_swimsuit`: the swimsuit and the umbrella violate P3 and P4, but not P1 and P2.
* `claim_13_2_P4_violation` and `claim_13_2_matching_no_violation`: which preferences between the
  two sure outcomes make the bets of the text contradict P4.
* `claim_13_2_rescaling`, `claim_13_2_any_prior`: in the state-dependent model the probability is
  determined up to its zero events.
* `claim_13_2_zero_events`: these agree if the utility is not constant in any state;
  `claim_13_2_zero_events_printed_false` shows that they need not agree otherwise.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {r : (S → X) → (S → X) → Prop}

/-! ### P3 and P4 as independence -/

/-- The order on outcomes that the event `A` defines (Gilboa, p. 180): `x ≿_A y` iff
`f_A^x ≿ f_A^y` for some act `f`. -/
def outcomeOrder (r : (S → X) → (S → X) → Prop) (A : Set S) (x y : X) : Prop :=
  ∃ f, r (splice f (constAct S x) A) (splice f (constAct S y) A)

/-- **The order defined by an event** (Gilboa, p. 180): under P1 and P2 the choice of the act does
not matter, the relation is complete and transitive, and its strict part is also given by one
act. -/
theorem claim_13_2_order_on_outcomes (h1 : AxiomP1 r) (h2 : AxiomP2 r) (A : Set S) :
    (∀ x y, outcomeOrder r A x y ↔
      ∀ f, r (splice f (constAct S x) A) (splice f (constAct S y) A)) ∧
    IsPreference (outcomeOrder r A) ∧
    ∀ x y, StrictPart (outcomeOrder r A) x y ↔
      ∃ f, StrictPart r (splice f (constAct S x) A) (splice f (constAct S y) A) := by
  have key : ∀ x y f, outcomeOrder r A x y ↔
      r (splice f (constAct S x) A) (splice f (constAct S y) A) := fun x y f =>
    ⟨fun ⟨k, hk⟩ => (condPref_iff_splice h2 A _ _ k).2 hk f, fun h => ⟨f, h⟩⟩
  refine ⟨fun x y => ⟨fun h f => (key x y f).1 h, fun h => ⟨_, h (constAct S x)⟩⟩,
    ⟨fun x y => ?_, fun x y z hxy hyz => ?_⟩, fun x y => ⟨fun h => ⟨constAct S x, ?_⟩, ?_⟩⟩
  · rw [key x y (constAct S x), key y x (constAct S x)]
    exact h1.complete _ _
  · rw [key _ _ (constAct S x)] at hxy hyz ⊢
    exact h1.trans _ _ _ hxy hyz
  · exact ⟨(key _ _ _).1 h.1, fun hc => h.2 ((key _ _ _).2 hc)⟩
  · rintro ⟨f, hf⟩
    exact ⟨(key _ _ _).2 hf.1, fun hc => hf.2 ((key _ _ f).1 hc)⟩

/-- **P3 is independence of the event** (Gilboa, p. 180): under P2, P3 holds iff all events that are
not null define the same order on outcomes. -/
theorem claim_13_2_P3_independence (h2 : AxiomP2 r) : AxiomP3 r ↔
    ∀ A B : Set S, ¬ IsNullEvent r A → ¬ IsNullEvent r B → outcomeOrder r A = outcomeOrder r B := by
  have key : ∀ A x y f, outcomeOrder r A x y ↔
      r (splice f (constAct S x) A) (splice f (constAct S y) A) := fun A x y f =>
    ⟨fun ⟨k, hk⟩ => (condPref_iff_splice h2 A _ _ k).2 hk f, fun h => ⟨f, h⟩⟩
  rw [claim_11_3_P3_measurement]
  constructor
  · intro h A B hA hB
    funext x y
    rw [key A x y (constAct S x), key B x y (constAct S x)]
    exact propext (h _ A B hA hB x y)
  · intro h f A B hA hB x y
    rw [← key A, ← key B, h A B hA hB]

/-- **P4 is independence of the prizes** (Gilboa, p. 180): P4 holds iff all pairs of outcomes
`x ≻ y` define the same relation on events. -/
theorem claim_13_2_P4_independence : AxiomP4 r ↔ ∀ x y z w : X,
    StrictPart r (constAct S x) (constAct S y) → StrictPart r (constAct S z) (constAct S w) →
      betRel r x y = betRel r z w :=
  ⟨fun h x y z w hxy hzw => funext fun A => funext fun B => propext (h A B x y z w hxy hzw),
    fun h A B x y z w hxy hzw => by
      have := congrFun (congrFun (h x y z w hxy hzw) A) B
      exact Iff.of_eq this⟩

/-- Betting on an event is betting against its complement. -/
theorem bet_compl (x y : X) (A : Set S) : bet x y Aᶜ = bet y x A :=
  (claim_11_3_splice_symm (constAct S x) (constAct S y) A).symm

/-- **The violation of P4** (Gilboa, p. 180): `x` is the swimsuit, `y` the umbrella, `A` rain and
`z ≻ w` the neutral prizes. If rain is found less likely by bets on `z` and `w`, the matched act
`x_A^y` is better than the mismatched `x_{Aᶜ}^y`, and the umbrella is better for sure, then P4
fails. -/
theorem claim_13_2_P4_violation {x y z w : X} {A : Set S}
    (hzw : StrictPart r (constAct S z) (constAct S w)) (hB : StrictPart r (bet z w Aᶜ) (bet z w A))
    (hm : StrictPart r (bet y x A) (bet y x Aᶜ))
    (hyx : StrictPart r (constAct S y) (constAct S x)) :
    ¬ AxiomP4 r := fun h4 => hB.2 ((h4 A Aᶜ y x z w hyx hzw).1 hm.1)

/-- If instead the swimsuit is better for sure, the bets of the text on these two outcomes say that
no rain is more likely than rain, in agreement with the neutral prizes: there is no contradiction.
The text leaves the preference between `x` and `y` open. -/
theorem claim_13_2_matching_no_violation {x y : X} {A : Set S}
    (hm : StrictPart r (bet y x A) (bet y x Aᶜ)) : StrictPart (betRel r x y) Aᶜ A := by
  unfold StrictPart betRel
  rw [bet_compl, ← bet_compl y x]
  exact hm

/-! ### State-dependent expected utility with finitely many states -/

/-- State-dependent expected utility, formula (22), with finitely many states. -/
def sdEU [Fintype S] (μ : S → ℝ) (u : X → S → ℝ) (f : S → X) : ℝ := ∑ i, u (f i) i * μ i

/-- The relation given by state-dependent expected utility. -/
def sdPref [Fintype S] (μ : S → ℝ) (u : X → S → ℝ) (f g : S → X) : Prop := sdEU μ u g ≤ sdEU μ u f

theorem sdPref_strict [Fintype S] {μ : S → ℝ} {u : X → S → ℝ} {f g : S → X} :
    StrictPart (sdPref μ u) f g ↔ sdEU μ u g < sdEU μ u f :=
  ⟨fun h => not_le.1 h.2, fun h => ⟨h.le, not_le.2 h⟩⟩

/-- State-dependent expected utility satisfies P1 and P2. -/
theorem sdPref_p1_p2 [Fintype S] (μ : S → ℝ) (u : X → S → ℝ) :
    AxiomP1 (sdPref μ u) ∧ AxiomP2 (sdPref μ u) := by
  classical
  refine ⟨⟨fun f g => le_total _ _, fun f g k h1 h2 => le_trans h2 h1⟩, ?_⟩
  have key : ∀ (f g k k' : S → X) (A : Set S),
      sdEU μ u (splice f k Aᶜ) - sdEU μ u (splice g k Aᶜ) =
        sdEU μ u (splice f k' Aᶜ) - sdEU μ u (splice g k' Aᶜ) := by
    intro f g k k' A
    unfold sdEU
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Aᶜ
    · simp [splice_mem _ _ hi]
    · simp [splice_notMem _ _ hi]
  intro f g k k' A
  unfold sdPref
  rw [← sub_nonneg, key f g k k' A, sub_nonneg]

/-- **Swimsuit and umbrella** (Gilboa, pp. 179-180): with the states rain (`true`) and no rain and
the outcomes `0` a swimsuit, `1` an umbrella, `2` 100 dollars and `3` 0 dollars, there is a
state-dependent expected utility relation with the preferences of the text. It satisfies P1, P2
and P5, and it violates P3 and P4. -/
theorem claim_13_2_swimsuit : ∃ (μ : Bool → ℝ) (u : Fin 4 → Bool → ℝ),
    (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧
      (AxiomP1 (sdPref μ u) ∧ AxiomP2 (sdPref μ u) ∧ AxiomP5 (sdPref μ u)) ∧
      -- umbrella better in rain, swimsuit better without rain
      StrictPart (outcomeOrder (sdPref μ u) {true}) 1 0 ∧
      StrictPart (outcomeOrder (sdPref μ u) {false}) 0 1 ∧
      -- bets on 100 dollars, and the matched against the mismatched act
      StrictPart (sdPref μ u) (bet 2 3 {false}) (bet 2 3 {true}) ∧
      StrictPart (sdPref μ u) (bet 1 0 {true}) (bet 1 0 {false}) ∧
      ¬ AxiomP3 (sdPref μ u) ∧ ¬ AxiomP4 (sdPref μ u) := by
  classical
  let μ : Bool → ℝ := fun i => if i then 2 / 5 else 3 / 5
  let u : Fin 4 → Bool → ℝ := fun x i => if x = 0 then (if i then 0 else 1) else
    if x = 1 then (if i then 4 else 0) else if x = 2 then 1 else 0
  have hU : ∀ f : Bool → Fin 4, sdEU μ u f =
      u (f true) true * (2 / 5) + u (f false) false * (3 / 5) := fun f => by simp [sdEU, μ]
  obtain ⟨h1, h2⟩ := sdPref_p1_p2 μ u
  have hst : ∀ f g : Bool → Fin 4, u (g true) true * (2 / 5) + u (g false) false * (3 / 5) <
      u (f true) true * (2 / 5) + u (f false) false * (3 / 5) → StrictPart (sdPref μ u) f g :=
    fun f g h => sdPref_strict.2 (by rwa [hU, hU])
  have ho := claim_13_2_order_on_outcomes h1 h2
  have a1 : StrictPart (outcomeOrder (sdPref μ u) {true}) 1 0 :=
    ((ho {true}).2.2 1 0).2 ⟨constAct Bool 0, hst _ _ (by norm_num [splice, constAct, u])⟩
  have a2 : StrictPart (outcomeOrder (sdPref μ u) {false}) 0 1 :=
    ((ho {false}).2.2 0 1).2 ⟨constAct Bool 0, hst _ _ (by norm_num [splice, constAct, u])⟩
  have a3 : StrictPart (sdPref μ u) (bet 2 3 {false}) (bet 2 3 {true}) :=
    hst _ _ (by norm_num [bet, splice, constAct, u])
  have a4 : StrictPart (sdPref μ u) (bet 1 0 {true}) (bet 1 0 {false}) :=
    hst _ _ (by norm_num [bet, splice, constAct, u])
  have a5 : StrictPart (sdPref μ u) (constAct Bool 1) (constAct Bool 0) :=
    hst _ _ (by norm_num [constAct, u])
  have a6 : StrictPart (sdPref μ u) (constAct Bool 2) (constAct Bool 3) :=
    hst _ _ (by norm_num [constAct, u])
  have hnull : ∀ (A : Set Bool) (x y : Fin 4), StrictPart (outcomeOrder (sdPref μ u) A) x y →
      ¬ IsNullEvent (sdPref μ u) A := fun A x y hs hN =>
    hs.2 ⟨constAct Bool x, (hN (constAct Bool y) (constAct Bool x)).1 _⟩
  refine ⟨μ, u, fun i => by cases i <;> norm_num [μ], by norm_num [μ], ⟨h1, h2, _, _, a5⟩, a1, a2,
    a3, a4, fun h3 => ?_, fun h4 => ?_⟩
  · have := (claim_13_2_P3_independence h2).1 h3 _ _ (hnull _ _ _ a1) (hnull _ _ _ a2)
    exact a2.2 (this ▸ a1.1)
  · exact a3.2 ((h4 {true} {false} 1 0 2 3 a5 a6).1 a4.1)

/-- **The probability is not unique in (22)** (Gilboa, p. 183): for all `λᵢ > 0`, dividing the
utility in state `i` by `λᵢ` and multiplying its probability by `λᵢ`, with a common factor that
makes the sum one, gives a probability and the same preferences. -/
theorem claim_13_2_rescaling [Fintype S] {μ : S → ℝ} (h0 : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    (u : X → S → ℝ) {l : S → ℝ} (hl : ∀ i, 0 < l i) :
    (∀ i, 0 ≤ l i * μ i / ∑ j, l j * μ j) ∧ ∑ i, l i * μ i / ∑ j, l j * μ j = 1 ∧
      ∀ f g : S → X, sdPref (fun i => l i * μ i / ∑ j, l j * μ j) (fun x i => u x i / l i) f g ↔
        sdPref μ u f g := by
  have hD : 0 < ∑ j, l j * μ j := by
    have h1 : ∀ j ∈ Finset.univ, 0 ≤ l j * μ j := fun j _ => mul_nonneg (hl j).le (h0 j)
    refine (Finset.sum_nonneg h1).lt_of_ne fun he => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 he.symm
    have h3 : ∑ i, μ i = 0 := Finset.sum_eq_zero fun i hi =>
      (mul_eq_zero.1 (h2 i hi)).resolve_left (hl i).ne'
    rw [h3] at hs
    norm_num at hs
  refine ⟨fun i => div_nonneg (mul_nonneg (hl i).le (h0 i)) hD.le, ?_, fun f g => ?_⟩
  · rw [← Finset.sum_div, div_self hD.ne']
  · have key : ∀ f : S → X, sdEU (fun i => l i * μ i / ∑ j, l j * μ j) (fun x i => u x i / l i) f =
        sdEU μ u f / ∑ j, l j * μ j := by
      intro f
      unfold sdEU
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hl i).ne'
      field_simp
    unfold sdPref
    rw [key, key, div_le_div_iff_of_pos_right hD]

/-- **Only the zero events are determined** (Gilboa, p. 183): every probability with the same states
of probability zero represents the same preferences, with another state-dependent utility. -/
theorem claim_13_2_any_prior [Fintype S] {μ ν : S → ℝ} (hz : ∀ i, μ i = 0 ↔ ν i = 0)
    (u : X → S → ℝ) : ∃ v : X → S → ℝ, ∀ f g : S → X, sdPref ν v f g ↔ sdPref μ u f g := by
  refine ⟨fun x i => u x i * (μ i / ν i), fun f g => ?_⟩
  have key : ∀ f : S → X, sdEU ν (fun x i => u x i * (μ i / ν i)) f = sdEU μ u f := by
    intro f
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ν i = 0
    · simp [hi, (hz i).2 hi]
    · field_simp
  unfold sdPref
  rw [key, key]

/-- **The zero events agree** (Gilboa, p. 183) if neither utility is constant in any state. -/
theorem claim_13_2_zero_events [Fintype S] {μ ν : S → ℝ} {u v : X → S → ℝ}
    (hu : ∀ i, ∃ x y, u x i ≠ u y i) (hv : ∀ i, ∃ x y, v x i ≠ v y i)
    (h : ∀ f g : S → X, sdPref μ u f g ↔ sdPref ν v f g) (i : S) : μ i = 0 ↔ ν i = 0 := by
  classical
  have key : ∀ {μ ν : S → ℝ} {u v : X → S → ℝ}, (∀ i, ∃ x y, u x i ≠ u y i) →
      (∀ f g : S → X, sdPref μ u f g ↔ sdPref ν v f g) → ν i = 0 → μ i = 0 := by
    intro μ ν u v hu h hi
    obtain ⟨x, y, hxy⟩ := hu i
    have hd : ∀ (μ : S → ℝ) (u : X → S → ℝ), sdEU μ u (Function.update (constAct S x) i x) -
        sdEU μ u (Function.update (constAct S x) i y) = (u x i - u y i) * μ i := by
      intro μ u
      unfold sdEU
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp only [Function.update_self]
        ring
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp
    have h1 := hd ν v
    rw [hi, mul_zero, sub_eq_zero] at h1
    have h2 := (h (Function.update (constAct S x) i x) (Function.update (constAct S x) i y)).2 h1.ge
    have h3 := (h (Function.update (constAct S x) i y) (Function.update (constAct S x) i x)).2 h1.le
    have h4 := hd μ u
    rw [sub_eq_zero.2 (le_antisymm h3 h2)] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left (sub_ne_zero.2 hxy)
  exact ⟨key hv fun f g => (h f g).symm, key hu h⟩

/-- **The agreement on zero events is not guaranteed in general** (against Gilboa, p. 183): if the
utility is constant in a state, the state may have probability one half in one representation and
zero in another one of the same preferences. -/
theorem claim_13_2_zero_events_printed_false : ∃ (μ ν : Bool → ℝ) (u v : Bool → Bool → ℝ),
    (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1 ∧
      (∀ f g, sdPref μ u f g ↔ sdPref ν v f g) ∧ (∃ f g, StrictPart (sdPref μ u) f g) ∧
      μ false ≠ 0 ∧ ν false = 0 := by
  let u : Bool → Bool → ℝ := fun x i => if x && i then 1 else 0
  refine ⟨fun _ => 1 / 2, fun i => if i then 1 else 0, u, u, fun _ => by norm_num, by norm_num,
    fun i => by cases i <;> norm_num, by simp, fun f g => ?_, ⟨fun _ => true, fun _ => false,
    sdPref_strict.2 (by simp [sdEU, u])⟩, by norm_num, by simp⟩
  unfold sdPref sdEU
  simp only [Fintype.sum_bool, u, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul,
    add_zero, mul_one]
  constructor <;> intro h <;> linarith

/-- **Mr. Jones** (Gilboa, p. 184): the state `true` is that his wife dies, and money is then worth
half. With probability one half for both states the acts `f` (0 if she survives, 3000 if she dies)
and `g` (1000) are equivalent, both with expected utility 750. An observer who assumes the identity
as utility in both states explains this by exactly one probability of her death, one third. -/
theorem claim_13_2_jones_indifference :
    let u : ℝ → Bool → ℝ := fun x i => if i then x / 2 else x
    let f : Bool → ℝ := fun i => if i then 3000 else 0
    let g : Bool → ℝ := fun _ => 1000
    sdEU (fun _ => 1 / 2) u f = 750 ∧ sdEU (fun _ => 1 / 2) u g = 750 ∧
      ∀ p : ℝ, sdEU (fun i => if i then p else 1 - p) (fun x _ => x) f =
        sdEU (fun i => if i then p else 1 - p) (fun x _ => x) g ↔ p = 1 / 3 := by
  refine ⟨by norm_num [sdEU], by norm_num [sdEU], fun p => ?_⟩
  simp only [sdEU, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

end Gilboa.Savage

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# What the probability of Savage's theorem measures

Gilboa, Section 13.2.4, pp. 183-185: the probability is unique relative to a utility that does not
depend on the state, so it need not be the belief of the decision maker.

* `tilt μ D a b` multiplies a probability by `a` on the event `D` and by `b` off it.
* `claim_13_2_jones`: the preferences of Mr. Jones satisfy P1-P7. His belief that his wife dies is
  one half, but the unique probability of Savage's theorem gives one third.
* `claim_13_2_uniqueness_lost`: for every relation as in Savage's theorem and every event `D` of
  probability in `(0, 1)`, any number in `(0, 1)` is the probability of `D` in some representation
  with a state-dependent utility.
* `claim_13_2_casualties`: with outcomes of which some have a state-dependent and some a
  state-independent value, P4 fails.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-- The probability `μ` multiplied by `a` on `D` and by `b` off `D`. -/
def tilt (μ : Set S → ℝ) (D : Set S) (a b : ℝ) (A : Set S) : ℝ := a * μ (A ∩ D) + b * μ (A ∩ Dᶜ)

theorem tilt_isFiniteProb (h : IsFiniteProb Set.univ μ) {D : Set S} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * μ D + b * μ Dᶜ = 1) : IsFiniteProb Set.univ (tilt μ D a b) := by
  refine ⟨fun A _ => add_nonneg (mul_nonneg ha (prob_nonneg h _)) (mul_nonneg hb (prob_nonneg h _)),
    fun A _ B _ hd => ?_, ?_⟩
  · unfold tilt
    rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right,
      prob_add h (hd.mono Set.inter_subset_left Set.inter_subset_left),
      prob_add h (hd.mono Set.inter_subset_left Set.inter_subset_left)]
    ring
  · unfold tilt
    rw [Set.univ_inter, Set.univ_inter, hab]

theorem tilt_isNonAtomic (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ) {D : Set S}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * μ D + b * μ Dᶜ = 1) :
    IsNonAtomic Set.univ (tilt μ D a b) := by
  refine (nonAtomic_iff_smallPartitions (tilt_isFiniteProb h ha hb hab) isSigmaAlgebra_univ).2 ?_
  intro ε hε
  obtain ⟨n, P, hP1, hP, hs⟩ := hn.smallPartitions h isSetAlgebra_univ (ε / (a + b + 1))
    (by positivity)
  refine ⟨n, P, hP1, hP, fun i => ?_⟩
  have h1 := (lt_div_iff₀ (by positivity)).1 (hs i)
  have h2 := mul_le_mul_of_nonneg_left (prob_mono h (Set.inter_subset_left (s := P i) (t := D))) ha
  have h3 := mul_le_mul_of_nonneg_left (prob_mono h (Set.inter_subset_left (s := P i) (t := Dᶜ))) hb
  have h4 := prob_nonneg h (P i)
  unfold tilt
  nlinarith

theorem tilt_event (h : IsFiniteProb Set.univ μ) (D : Set S) (a b : ℝ) :
    tilt μ D a b D = a * μ D := by
  unfold tilt
  rw [Set.inter_self, Set.inter_compl_self, prob_empty h, mul_zero, add_zero]

/-- The integral for the tilted probability. -/
theorem faIntegral_tilt (h : IsFiniteProb Set.univ μ) {D : Set S} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * μ D + b * μ Dᶜ = 1) {k : S → ℝ} (hk : IsBoundedFn k) :
    faIntegral (tilt μ D a b) k = a * evInt μ k D + b * evInt μ k Dᶜ := by
  have h' := tilt_isFiniteProb h ha hb hab
  rw [← evInt_compl h' hk D, evInt_scale h h' (c := b) (fun B hB => ?_) hk,
    evInt_scale h h' (c := a) (fun B hB => ?_) hk, add_comm]
  · unfold tilt
    have e : B ∩ Dᶜ = ∅ := Set.eq_empty_of_forall_notMem fun s hs => hs.2 (hB hs.1)
    rw [Set.inter_eq_self_of_subset_left hB, e, prob_empty h, mul_zero, add_zero]
  · unfold tilt
    have e : B ∩ D = ∅ := Set.eq_empty_of_forall_notMem fun s hs => hB hs.1 hs.2
    rw [Set.inter_eq_self_of_subset_left hB, e, prob_empty h, mul_zero, zero_add]

/-! ### Mr. Jones -/

/-- The utility of money for Mr. Jones: half of it if his wife dies, the event `D`. -/
noncomputable def jonesUtility (D : Set S) (x : ℝ) (s : S) : ℝ := by
  classical exact if s ∈ D then x / 2 else x

theorem jonesUtility_mem {D : Set S} {s : S} (hs : s ∈ D) (x : ℝ) : jonesUtility D x s = x / 2 := by
  simp [jonesUtility, hs]

theorem jonesUtility_notMem {D : Set S} {s : S} (hs : s ∉ D) (x : ℝ) : jonesUtility D x s = x := by
  simp [jonesUtility, hs]

/-- **Mr. Jones satisfies all axioms** (Gilboa, pp. 184-185): let his belief `μ` be non-atomic with
probability one half for the death of his wife, `D`, and let him maximise his state-dependent
expected utility of the amounts between 0 and 3000 dollars. His preferences satisfy P1-P7. There is
exactly one probability that represents them with a utility that does not depend on the state, and
it gives `D` the probability one third. -/
theorem claim_13_2_jones (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ) {D : Set S}
    (hD : μ D = 1 / 2) {r : (S → Set.Icc (0 : ℝ) 3000) → (S → Set.Icc (0 : ℝ) 3000) → Prop}
    (hr : ∀ f g, r f g ↔ faIntegral μ (fun s => jonesUtility D (g s) s) ≤
      faIntegral μ fun s => jonesUtility D (f s) s) :
    (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r ∧ AxiomP7 r) ∧
      ∃ ν : Set S → ℝ, IsFiniteProb Set.univ ν ∧
        RepresentsEU ν (fun x : Set.Icc (0 : ℝ) 3000 => (x : ℝ)) r ∧
        ν D = 1 / 3 ∧ ∀ (ν' : Set S → ℝ) (v : Set.Icc (0 : ℝ) 3000 → ℝ),
          IsFiniteProb Set.univ ν' → RepresentsEU ν' v r → ν' = ν := by
  have hDc : μ Dᶜ = 1 / 2 := by rw [prob_compl h, hD]; norm_num
  have hab : (2 / 3 : ℝ) * μ D + 4 / 3 * μ Dᶜ = 1 := by rw [hD, hDc]; norm_num
  have ha : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hb : (0 : ℝ) ≤ 4 / 3 := by norm_num
  have hbd : IsBoundedFn fun x : Set.Icc (0 : ℝ) 3000 => (x : ℝ) :=
    ⟨3000, fun x => abs_le.2 ⟨by linarith [x.2.1], x.2.2⟩⟩
  have key : ∀ f : S → Set.Icc (0 : ℝ) 3000, faIntegral μ (fun s => jonesUtility D (f s) s) =
      3 / 4 * faIntegral (tilt μ D (2 / 3) (4 / 3)) fun s => (f s : ℝ) := by
    intro f
    have hf := bounded_act hbd f
    have hj : IsBoundedFn fun s => jonesUtility D (f s) s := by
      refine ⟨3000, fun s => ?_⟩
      change |jonesUtility D (f s) s| ≤ 3000
      have h1 := (f s).2.1
      have h2 := (f s).2.2
      by_cases hs : s ∈ D
      · rw [jonesUtility_mem hs, abs_le]
        constructor <;> linarith
      · rw [jonesUtility_notMem hs, abs_le]
        constructor <;> linarith
    have e1 : evInt μ (fun s => jonesUtility D (f s) s) D =
        1 / 2 * evInt μ (fun s => (f s : ℝ)) D := by
      unfold evInt
      rw [← faIntegral_mul h (bounded_indicator hf D)]
      congr 1
      funext s
      by_cases hs : s ∈ D
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, jonesUtility_mem hs]
        ring
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
    have e2 : evInt μ (fun s => jonesUtility D (f s) s) Dᶜ = evInt μ (fun s => (f s : ℝ)) Dᶜ :=
      evInt_congr fun s hs => jonesUtility_notMem hs _
    rw [← evInt_compl h hj D, e1, e2, faIntegral_tilt h ha hb hab hf]
    ring
  have hrep : RepresentsEU (tilt μ D (2 / 3) (4 / 3))
      (fun x : Set.Icc (0 : ℝ) 3000 => (x : ℝ)) r := by
    intro f g
    rw [hr, key, key]
    constructor <;> intro h <;> linarith
  have hν := tilt_isFiniteProb h ha hb hab
  have hνn := tilt_isNonAtomic h hn ha hb hab
  have hc : ∃ x y : Set.Icc (0 : ℝ) 3000, (x : ℝ) ≠ y :=
    ⟨⟨3000, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
  refine ⟨theorem_6.2 ⟨_, _, hν, hνn, hc, hbd, hrep⟩, _, hν, hrep, ?_, fun ν' v h1 h2 =>
    ((theorem_6_unique hν hνn hbd hc hrep ν' v).1 ⟨h1, h2⟩).1⟩
  rw [tilt_event h, hD]
  norm_num

/-- An instance of the last theorem on every infinite set of states. -/
theorem jones_instance [Infinite S] : ∃ (μ : Set S → ℝ) (D : Set S), IsFiniteProb Set.univ μ ∧
    IsNonAtomic Set.univ μ ∧ μ D = 1 / 2 := by
  obtain ⟨μ, h, hn⟩ := exists_nonAtomic_iff_infinite.2 (inferInstance : Infinite S)
  obtain ⟨D, -, hD⟩ := prob_part hn h Set.univ (t := 1 / 2) (by norm_num)
    (by rw [h.univ_eq]; norm_num)
  exact ⟨μ, D, h, hn, hD⟩

/-! ### Uniqueness is lost in the more general framework -/

/-- **Uniqueness is relative to the representation** (Gilboa, p. 185): if a probability `μ` and a
bounded utility `u` represent the relation, then for every event `D` with `0 < μ D < 1` and every
`q` in `(0, 1)` there are a probability `ν` with `ν D = q` and a state-dependent utility, a positive
multiple of `u` in every state, that represent the same relation as in (22). -/
theorem claim_13_2_uniqueness_lost (h : IsFiniteProb Set.univ μ) (hb : IsBoundedFn u)
    (hr : RepresentsEU μ u r) {D : Set S} (h0 : 0 < μ D) (h1 : μ D < 1) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : ∃ (ν : Set S → ℝ) (c : S → ℝ), IsFiniteProb Set.univ ν ∧ ν D = q ∧
      (∀ s, 0 < c s) ∧ (IsNonAtomic Set.univ μ → IsNonAtomic Set.univ ν) ∧
      ∀ f g, r f g ↔ faIntegral ν (fun s => c s * u (g s)) ≤
        faIntegral ν fun s => c s * u (f s) := by
  classical
  have hDc := prob_compl h D
  have h2 : 0 < 1 - μ D := by linarith
  have h3 : 0 < 1 - q := by linarith
  have ha : 0 < q / μ D := div_pos hq0 h0
  have hb' : 0 < (1 - q) / (1 - μ D) := div_pos h3 h2
  have hab : q / μ D * μ D + (1 - q) / (1 - μ D) * μ Dᶜ = 1 := by
    rw [hDc, div_mul_cancel₀ _ h0.ne', div_mul_cancel₀ _ h2.ne']
    ring
  let c : S → ℝ := fun s => if s ∈ D then μ D / q else (1 - μ D) / (1 - q)
  have hν := tilt_isFiniteProb h ha.le hb'.le hab
  refine ⟨_, c, hν, ?_, fun s => ?_, fun hn => tilt_isNonAtomic h hn ha.le hb'.le hab,
    fun f g => ?_⟩
  · rw [tilt_event h, div_mul_cancel₀ _ h0.ne']
  · by_cases hs : s ∈ D
    · simp only [c, hs, ↓reduceIte]
      positivity
    · simp only [c, hs, ↓reduceIte]
      positivity
  · have key : ∀ f : S → X, faIntegral (tilt μ D (q / μ D) ((1 - q) / (1 - μ D)))
        (fun s => c s * u (f s)) = faIntegral μ fun s => u (f s) := by
      intro f
      have hf := bounded_act hb f
      have hcf : IsBoundedFn fun s => c s * u (f s) := by
        obtain ⟨C, hC⟩ := hf
        refine ⟨max (μ D / q) ((1 - μ D) / (1 - q)) * |C|, fun s => ?_⟩
        rw [abs_mul]
        refine mul_le_mul ?_ ((hC s).trans (le_abs_self C)) (abs_nonneg _) (by positivity)
        by_cases hs : s ∈ D
        · simp only [c, hs, ↓reduceIte]
          rw [abs_of_pos (by positivity)]
          exact le_max_left _ _
        · simp only [c, hs, ↓reduceIte]
          rw [abs_of_pos (by positivity)]
          exact le_max_right _ _
      have key : ∀ (E : Set S) (d : ℝ), (∀ s ∈ E, c s = d) →
          evInt μ (fun s => c s * u (f s)) E = d * evInt μ (fun s => u (f s)) E := by
        intro E d hd
        unfold evInt
        rw [← faIntegral_mul h (bounded_indicator hf E)]
        congr 1
        funext s
        by_cases hs : s ∈ E
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, hd s hs]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
      rw [faIntegral_tilt h ha.le hb'.le hab hcf, key D (μ D / q) fun s hs => by simp [c, hs],
        key Dᶜ ((1 - μ D) / (1 - q)) fun s hs => by simp [c, show s ∉ D from hs],
        ← evInt_compl h hf D]
      field_simp
      ring
    rw [hr, key, key]

/-! ### A richer set of outcomes -/

/-- Personal well-being `m`, multiplied by `t` on the event `D`, less the casualties `c`. -/
noncomputable def casualtyUtility (D : Set S) (t : ℝ) (m c : X → ℝ) (x : X) (s : S) : ℝ := by
  classical exact (if s ∈ D then t else 1) * m x - c x

/-- **A richer model reveals the state dependence** (Gilboa, p. 185): let the well-being `m` count
`t ≠ 1` times as much on `D` as off `D`, and let the casualties `c` of an earthquake count the same
in all states. If there are outcomes `x`, `x'` that differ only in well-being and outcomes `y`, `y'`
that differ only in casualties, then the preferences violate P4. -/
theorem claim_13_2_casualties (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    {D : Set S} (h0 : 0 < μ D) (h1 : μ D < 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) {m c : X → ℝ}
    {x x' y y' : X} (hx : m x' < m x) (hxc : c x = c x') (hy : c y < c y') (hym : m y = m y')
    {r : (S → X) → (S → X) → Prop}
    (hr : ∀ f g, r f g ↔ faIntegral μ (fun s => casualtyUtility D t m c (g s) s) ≤
      faIntegral μ fun s => casualtyUtility D t m c (f s) s) : ¬ AxiomP4 r := by
  classical
  have hDc := prob_compl h D
  set w := casualtyUtility D t m c with hw
  have win : ∀ z s, s ∈ D → w z s = t * m z - c z := fun z s hs => by simp [w, casualtyUtility, hs]
  have wout : ∀ z s, s ∉ D → w z s = m z - c z := fun z s hs => by simp [w, casualtyUtility, hs]
  -- the utility of bets is bounded
  have hbz : ∀ z, IsBoundedFn (w z) := fun z => by
    refine ⟨max |t * m z - c z| |m z - c z|, fun s => ?_⟩
    by_cases hs : s ∈ D
    · rw [win z s hs]
      exact le_max_left _ _
    · rw [wout z s hs]
      exact le_max_right _ _
  have hbb : ∀ z z' A, IsBoundedFn fun s => w (bet z z' A s) s := fun z z' A => by
    obtain ⟨C, hC⟩ := hbz z
    obtain ⟨C', hC'⟩ := hbz z'
    refine ⟨max C C', fun s => ?_⟩
    change |w (bet z z' A s) s| ≤ _
    by_cases hs : s ∈ A
    · rw [bet_mem hs]
      exact (hC s).trans (le_max_left _ _)
    · rw [bet_notMem hs]
      exact (hC' s).trans (le_max_right _ _)
  have hconst : ∀ z, faIntegral μ (fun s => w (constAct S z s) s) =
      (m z - c z) * μ Dᶜ + (t * m z - c z) * μ D := by
    intro z
    change faIntegral μ (w z) = _
    rw [← evInt_compl h (hbz z) D, ← evInt_const h, ← evInt_const h]
    exact congrArg₂ _ (evInt_congr fun s hs => wout z s hs) (evInt_congr fun s hs => win z s hs)
  -- the value of a bet on an event on which the utilities are constant
  have hbet : ∀ z z' A d d', (∀ s ∈ A, w z s = d) → (∀ s ∈ A, w z' s = d') →
      faIntegral μ (fun s => w (bet z z' A s) s) = faIntegral μ (w z') + (d - d') * μ A := by
    intro z z' A d d' hd hd'
    rw [← evInt_compl h (hbb z z' A) A, ← evInt_compl h (hbz z') A,
      evInt_congr (A := Aᶜ) (l := w z') fun s hs => by rw [bet_notMem hs],
      evInt_congr (A := A) (l := fun _ => d) fun s hs => by rw [bet_mem hs, hd s hs],
      evInt_congr (k := w z') (A := A) (l := fun _ => d') hd', evInt_const h, evInt_const h]
    ring
  -- two events of the same probability, one in `D` and one off `D`
  obtain ⟨p, hp0, hpD, hpDc⟩ : ∃ p, 0 < p ∧ p ≤ μ D ∧ p ≤ μ Dᶜ :=
    ⟨min (μ D) (μ Dᶜ), lt_min h0 (by rw [hDc]; linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨A, hA, hAp⟩ := prob_part hn h D hp0.le hpD
  obtain ⟨B, hB, hBp⟩ := prob_part hn h Dᶜ hp0.le hpDc
  have hstrict : ∀ z z', (m z' - c z') * μ Dᶜ + (t * m z' - c z') * μ D <
      (m z - c z) * μ Dᶜ + (t * m z - c z) * μ D → StrictPart r (constAct S z) (constAct S z') := by
    intro z z' hlt
    unfold StrictPart
    rw [hr, hr, hconst, hconst, not_le]
    exact ⟨hlt.le, hlt⟩
  have hsx : StrictPart r (constAct S x) (constAct S x') := by
    refine hstrict x x' ?_
    rw [hxc]
    have e1 : 0 < (m x - m x') * μ Dᶜ := mul_pos (sub_pos.2 hx) (by rw [hDc]; linarith)
    have e2 : 0 < t * (m x - m x') * μ D := mul_pos (mul_pos ht (sub_pos.2 hx)) h0
    linarith
  have hsy : StrictPart r (constAct S y) (constAct S y') := by
    refine hstrict y y' ?_
    rw [hym, hDc]
    linarith
  have xA := hbet x x' A _ _ (fun s hs => win x s (hA hs)) fun s hs => win x' s (hA hs)
  have xB := hbet x x' B _ _ (fun s hs => wout x s (hB hs)) fun s hs => wout x' s (hB hs)
  have yA := hbet y y' A _ _ (fun s hs => win y s (hA hs)) fun s hs => win y' s (hA hs)
  have yB := hbet y y' B _ _ (fun s hs => wout y s (hB hs)) fun s hs => wout y' s (hB hs)
  rw [hAp, hxc] at xA
  rw [hBp, hxc] at xB
  rw [hAp, hym] at yA
  rw [hBp, hym] at yB
  have hpos : 0 < (m x - m x') * p := mul_pos (sub_pos.2 hx) hp0
  intro h4
  have e1 := (h4 A B x x' y y' hsx hsy).2 ((hr _ _).2 (by
    change faIntegral μ (fun s => w (bet y y' B s) s) ≤ faIntegral μ fun s => w (bet y y' A s) s
    rw [yA, yB]
    linarith))
  have e2 := (h4 B A x x' y y' hsx hsy).2 ((hr _ _).2 (by
    change faIntegral μ (fun s => w (bet y y' A s) s) ≤ faIntegral μ fun s => w (bet y y' B s) s
    rw [yA, yB]
    linarith))
  have e3 : faIntegral μ (fun s => w (bet x x' B s) s) ≤
      faIntegral μ fun s => w (bet x x' A s) s := (hr _ _).1 e1
  have e4 : faIntegral μ (fun s => w (bet x x' A s) s) ≤
      faIntegral μ fun s => w (bet x x' B s) s := (hr _ _).1 e2
  rw [xA, xB] at e3 e4
  have e5 : (t - 1) * ((m x - m x') * p) = 0 := by linarith
  rcases mul_eq_zero.1 e5 with e6 | e6
  · exact ht1 (sub_eq_zero.1 e6)
  · exact hpos.ne' e6

/-- An instance of the last theorem on every infinite set of states: an outcome is a level of
well-being and a number of casualties, each `0` or `1`, and well-being counts half on `D`. -/
theorem casualties_instance [Infinite S] : ∃ (μ : Set S → ℝ) (D : Set S)
    (m c : Bool × Bool → ℝ) (x x' y y' : Bool × Bool), IsFiniteProb Set.univ μ ∧
      IsNonAtomic Set.univ μ ∧ 0 < μ D ∧ μ D < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≠ 1 ∧
      m x' < m x ∧ c x = c x' ∧ c y < c y' ∧ m y = m y' := by
  obtain ⟨μ, D, h, hn, hD⟩ := jones_instance (S := S)
  exact ⟨μ, D, fun x => if x.1 then 1 else 0, fun x => if x.2 then 1 else 0, (true, false),
    (false, false), (true, false), (true, true), h, hn, by rw [hD]; norm_num,
    by rw [hD]; norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num, rfl⟩

end Gilboa.Savage

set_option linter.style.longLine false
#print axioms Gilboa.Savage.IsChoice
#print axioms Gilboa.Savage.AxiomIIA
#print axioms Gilboa.Savage.maximisers
#print axioms Gilboa.Savage.secondBest
#print axioms Gilboa.Savage.secondBest_isChoice
#print axioms Gilboa.Savage.claim_13_1_second_best
#print axioms Gilboa.Savage.claim_13_1_utility_IIA
#print axioms Gilboa.Savage.maximisers_isChoice
#print axioms Gilboa.Savage.claim_13_1_richer
#print axioms Gilboa.Savage.prob_nonneg
#print axioms Gilboa.Savage.prob_empty
#print axioms Gilboa.Savage.prob_mono
#print axioms Gilboa.Savage.prob_le_one
#print axioms Gilboa.Savage.prob_add
#print axioms Gilboa.Savage.prob_compl
#print axioms Gilboa.Savage.prob_split
#print axioms Gilboa.Savage.prob_part
#print axioms Gilboa.Savage.prob_partition
#print axioms Gilboa.Savage.exists_cell_pos
#print axioms Gilboa.Savage.evInt
#print axioms Gilboa.Savage.bounded_indicator
#print axioms Gilboa.Savage.evInt_univ
#print axioms Gilboa.Savage.evInt_union
#print axioms Gilboa.Savage.evInt_compl
#print axioms Gilboa.Savage.evInt_congr
#print axioms Gilboa.Savage.evInt_const
#print axioms Gilboa.Savage.evInt_empty
#print axioms Gilboa.Savage.evInt_mono
#print axioms Gilboa.Savage.bounded_const
#print axioms Gilboa.Savage.evInt_le
#print axioms Gilboa.Savage.le_evInt
#print axioms Gilboa.Savage.abs_evInt_le
#print axioms Gilboa.Savage.evInt_null
#print axioms Gilboa.Savage.evInt_fibers
#print axioms Gilboa.Savage.evInt_partition
#print axioms Gilboa.Savage.faIntegral_splice
#print axioms Gilboa.Savage.bounded_splice
#print axioms Gilboa.Savage.bounded_of_finite_range
#print axioms Gilboa.Savage.finite_range_splice
#print axioms Gilboa.Savage.finite_range_const
#print axioms Gilboa.Savage.finite_range_bet
#print axioms Gilboa.Savage.faIntegral_bet
#print axioms Gilboa.Savage.evInt_bet
#print axioms Gilboa.Savage.faIntegral_comp
#print axioms Gilboa.Savage.evInt_scale
#print axioms Gilboa.Savage.RepresentsEU
#print axioms Gilboa.Savage.euPref
#print axioms Gilboa.Savage.euPref_represents
#print axioms Gilboa.Savage.bounded_act
#print axioms Gilboa.Savage.RepresentsEU.strict
#print axioms Gilboa.Savage.RepresentsEU.const
#print axioms Gilboa.Savage.RepresentsEU.const_strict
#print axioms Gilboa.Savage.RepresentsEU.splice_iff
#print axioms Gilboa.Savage.RepresentsEU.condPref_iff
#print axioms Gilboa.Savage.RepresentsEU.p1
#print axioms Gilboa.Savage.RepresentsEU.p2
#print axioms Gilboa.Savage.RepresentsEU.null_iff
#print axioms Gilboa.Savage.RepresentsEU.null_of_zero
#print axioms Gilboa.Savage.RepresentsEU.p3
#print axioms Gilboa.Savage.RepresentsEU.p4
#print axioms Gilboa.Savage.RepresentsEU.p5
#print axioms Gilboa.Savage.RepresentsEU.p6
#print axioms Gilboa.Savage.RepresentsEU.p7
#print axioms Gilboa.Savage.savage_axioms_satisfiable
#print axioms Gilboa.Savage.OutPref
#print axioms Gilboa.Savage.pref_refl
#print axioms Gilboa.Savage.strict_of_not
#print axioms Gilboa.Savage.strict_pref_trans
#print axioms Gilboa.Savage.pref_strict_trans
#print axioms Gilboa.Savage.indiff_refl
#print axioms Gilboa.Savage.indiff_trans
#print axioms Gilboa.Savage.indiff_iff
#print axioms Gilboa.Savage.sure_thing
#print axioms Gilboa.Savage.condPref_iff_splice
#print axioms Gilboa.Savage.indiff_combine
#print axioms Gilboa.Savage.splice_const_mono
#print axioms Gilboa.Savage.bet_self
#print axioms Gilboa.Savage.splice_bet_subset
#print axioms Gilboa.Savage.splice_bet_bet
#print axioms Gilboa.Savage.calibrate
#print axioms Gilboa.Savage.additive_linear
#print axioms Gilboa.Savage.exists_calibration
#print axioms Gilboa.Savage.simple_act_bet
#print axioms Gilboa.Savage.SimpleRep
#print axioms Gilboa.Savage.Between
#print axioms Gilboa.Savage.SimpleRepOn
#print axioms Gilboa.Savage.SimpleRep.on
#print axioms Gilboa.Savage.SimpleRepOn.const
#print axioms Gilboa.Savage.SimpleRep.const
#print axioms Gilboa.Savage.SimpleRep.const_strict
#print axioms Gilboa.Savage.bounded_affine
#print axioms Gilboa.Savage.faIntegral_affine
#print axioms Gilboa.Savage.SimpleRepOn.affine
#print axioms Gilboa.Savage.between_bet
#print axioms Gilboa.Savage.SimpleRepOn.unique
#print axioms Gilboa.Savage.exists_worst_best
#print axioms Gilboa.Savage.exists_local_utility
#print axioms Gilboa.Savage.simple_acts_utility
#print axioms Gilboa.Savage.SimpleRep.p1_outcomes
#print axioms Gilboa.Savage.simpleRep_unique
#print axioms Gilboa.Savage.SimpleModel
#print axioms Gilboa.Savage.SimpleModel.mk
#print axioms Gilboa.Savage.SimpleModel.prob
#print axioms Gilboa.Savage.SimpleModel.nonAtomic
#print axioms Gilboa.Savage.SimpleModel.p1
#print axioms Gilboa.Savage.SimpleModel.p2
#print axioms Gilboa.Savage.SimpleModel.p6
#print axioms Gilboa.Savage.SimpleModel.p7
#print axioms Gilboa.Savage.SimpleModel.rep
#print axioms Gilboa.Savage.faIntegral_neg
#print axioms Gilboa.Savage.splice_self
#print axioms Gilboa.Savage.splice_univ
#print axioms Gilboa.Savage.condPref_union
#print axioms Gilboa.Savage.condPref_empty
#print axioms Gilboa.Savage.condPref_cover
#print axioms Gilboa.Savage.exists_petersburg_act
#print axioms Gilboa.Savage.SimpleModel.dual
#print axioms Gilboa.Savage.SimpleModel.cond_iff
#print axioms Gilboa.Savage.SimpleModel.cond_const
#print axioms Gilboa.Savage.SimpleModel.const_cond_const
#print axioms Gilboa.Savage.SimpleModel.cond_total
#print axioms Gilboa.Savage.SimpleModel.null
#print axioms Gilboa.Savage.SimpleModel.not_big
#print axioms Gilboa.Savage.SimpleModel.bddAbove
#print axioms Gilboa.Savage.SimpleModel.bounded
#print axioms Gilboa.Savage.SimpleModel.upper_approx
#print axioms Gilboa.Savage.SimpleModel.upper
#print axioms Gilboa.Savage.SimpleModel.lower
#print axioms Gilboa.Savage.SimpleModel.strict
#print axioms Gilboa.Savage.SimpleModel.tie
#print axioms Gilboa.Savage.SimpleModel.represents
#print axioms Gilboa.Savage.finite_act_indiff
#print axioms Gilboa.Savage.outcomes_of_acts
#print axioms Gilboa.Savage.exists_better_outcome_finite
#print axioms Gilboa.Savage.exists_better_outcome
#print axioms Gilboa.Savage.RepresentsEU.simple
#print axioms Gilboa.Savage.theorem_5
#print axioms Gilboa.Savage.representsEU_unique
#print axioms Gilboa.Savage.theorem_5_unique
#print axioms Gilboa.Savage.theorem_6
#print axioms Gilboa.Savage.theorem_6_unique
#print axioms Gilboa.Savage.claim_11_5_null_events
#print axioms Gilboa.Savage.claim_11_5_utility_bounded
#print axioms Gilboa.Savage.claim_11_5_finite_bounded
#print axioms Gilboa.Savage.claim_11_3_not_P5
#print axioms Gilboa.Savage.claim_11_3_trivial_relation
#print axioms Gilboa.Savage.claim_11_3_trivial_not_unique
#print axioms Gilboa.Savage.claim_11_3_without_P5
#print axioms Gilboa.Savage.claim_11_3_P7_finite
#print axioms Gilboa.Savage.simpleModel_instance
#print axioms Gilboa.Savage.claim_11_1_calibration
#print axioms Gilboa.Savage.claim_11_3_splice_symm
#print axioms Gilboa.Savage.claim_11_3_sure_thing
#print axioms Gilboa.Savage.footnote_75
#print axioms Gilboa.Savage.claim_11_3_null_subset
#print axioms Gilboa.Savage.claim_11_3_null_union
#print axioms Gilboa.Savage.claim_11_3_null_biUnion
#print axioms Gilboa.Savage.claim_11_3_state_null
#print axioms Gilboa.Savage.claim_11_3_infinite_states
#print axioms Gilboa.Savage.claim_11_3_P3_null
#print axioms Gilboa.Savage.claim_11_3_P3_measurement
#print axioms Gilboa.Savage.claim_11_3_closeness
#print axioms Gilboa.Savage.claim_11_3_P7_all_states
#print axioms Gilboa.Savage.coinProduct
#print axioms Gilboa.Savage.coinProduct_isFiniteProb
#print axioms Gilboa.Savage.claim_11_3_coin_extension
#print axioms Gilboa.Savage.coin_beliefs_exist
#print axioms Gilboa.Savage.claim_11_3_preference_extension
#print axioms Gilboa.Savage.firstUnequalPair
#print axioms Gilboa.Savage.footnote_81
#print axioms Gilboa.Savage.measurableSet_firstUnequalPair
#print axioms Gilboa.Savage.footnote_81_sure
#print axioms Gilboa.Savage.EventEval
#print axioms Gilboa.Savage.EventEval.mk
#print axioms Gilboa.Savage.EventEval.congr
#print axioms Gilboa.Savage.EventEval.add
#print axioms Gilboa.Savage.EventEval.const
#print axioms Gilboa.Savage.EventEval.zero
#print axioms Gilboa.Savage.EventEval.small
#print axioms Gilboa.Savage.evalPref
#print axioms Gilboa.Savage.EventEval.compl
#print axioms Gilboa.Savage.EventEval.splice_eq
#print axioms Gilboa.Savage.EventEval.univ_const
#print axioms Gilboa.Savage.EventEval.bet_eq
#print axioms Gilboa.Savage.EventEval.const_strict
#print axioms Gilboa.Savage.EventEval.axioms
#print axioms Gilboa.Savage.EventEval.simpleRep
#print axioms Gilboa.Savage.exists_diffuse_act
#print axioms Gilboa.Savage.sum_values_le
#print axioms Gilboa.Savage.pointEval
#print axioms Gilboa.Savage.pointEval_eventEval
#print axioms Gilboa.Savage.claim_11_3_P7_needed
#print axioms Gilboa.Savage.splitRank
#print axioms Gilboa.Savage.split_count_class
#print axioms Gilboa.Savage.split_count_mod
#print axioms Gilboa.Savage.countBelow_fibers
#print axioms Gilboa.Savage.countBelow_eq_zero
#print axioms Gilboa.Savage.split_count
#print axioms Gilboa.Savage.density_split_classes
#print axioms Gilboa.Savage.density_congr_finite
#print axioms Gilboa.Savage.splitLevel
#print axioms Gilboa.Savage.splitLevel_mono
#print axioms Gilboa.Savage.splitLevel_lt
#print axioms Gilboa.Savage.tendsto_splitLevel
#print axioms Gilboa.Savage.tendsto_splitLevel_ratio
#print axioms Gilboa.Savage.density_split
#print axioms Gilboa.Savage.exists_limit_functional
#print axioms Gilboa.Savage.limitEval
#print axioms Gilboa.Savage.limitEval_eventEval
#print axioms Gilboa.Savage.claim_11_5_bounded_printed_false
#print axioms Gilboa.Savage.extEU
#print axioms Gilboa.Savage.extPref
#print axioms Gilboa.Savage.bounded_min
#print axioms Gilboa.Savage.extEU_of_bounded
#print axioms Gilboa.Savage.claim_11_5_petersburg
#print axioms Gilboa.Savage.claim_11_5_extended_not_P3
#print axioms Gilboa.Savage.petersburg_instance
#print axioms Gilboa.Savage.HasLaw
#print axioms Gilboa.Savage.HasLaw.expectedUtility
#print axioms Gilboa.Savage.exists_law
#print axioms Gilboa.Savage.exists_act_of_lottery
#print axioms Gilboa.Savage.claim_11_7_same_distribution
#print axioms Gilboa.Savage.claim_11_7_lottery_relation
#print axioms Gilboa.Savage.IsSophisticated
#print axioms Gilboa.Savage.claim_11_6_sophisticated
#print axioms Gilboa.Savage.medianPref
#print axioms Gilboa.Savage.claim_11_6_median
#print axioms Gilboa.Savage.outcomeOrder
#print axioms Gilboa.Savage.claim_13_2_order_on_outcomes
#print axioms Gilboa.Savage.claim_13_2_P3_independence
#print axioms Gilboa.Savage.claim_13_2_P4_independence
#print axioms Gilboa.Savage.bet_compl
#print axioms Gilboa.Savage.claim_13_2_P4_violation
#print axioms Gilboa.Savage.claim_13_2_matching_no_violation
#print axioms Gilboa.Savage.sdEU
#print axioms Gilboa.Savage.sdPref
#print axioms Gilboa.Savage.sdPref_strict
#print axioms Gilboa.Savage.sdPref_p1_p2
#print axioms Gilboa.Savage.claim_13_2_swimsuit
#print axioms Gilboa.Savage.claim_13_2_rescaling
#print axioms Gilboa.Savage.claim_13_2_any_prior
#print axioms Gilboa.Savage.claim_13_2_zero_events
#print axioms Gilboa.Savage.claim_13_2_zero_events_printed_false
#print axioms Gilboa.Savage.claim_13_2_jones_indifference
#print axioms Gilboa.Savage.tilt
#print axioms Gilboa.Savage.tilt_isFiniteProb
#print axioms Gilboa.Savage.tilt_isNonAtomic
#print axioms Gilboa.Savage.tilt_event
#print axioms Gilboa.Savage.faIntegral_tilt
#print axioms Gilboa.Savage.jonesUtility
#print axioms Gilboa.Savage.jonesUtility_mem
#print axioms Gilboa.Savage.jonesUtility_notMem
#print axioms Gilboa.Savage.claim_13_2_jones
#print axioms Gilboa.Savage.jones_instance
#print axioms Gilboa.Savage.claim_13_2_uniqueness_lost
#print axioms Gilboa.Savage.casualtyUtility
#print axioms Gilboa.Savage.claim_13_2_casualties
#print axioms Gilboa.Savage.casualties_instance
