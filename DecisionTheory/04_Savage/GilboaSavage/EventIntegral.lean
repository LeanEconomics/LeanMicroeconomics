/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.SavageAxioms
import GilboaQualitativeProbability.FiniteIntegral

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
