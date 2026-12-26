/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisNetworksPlanning.ClosureProblem

/-!
# The selection problem

Topkis, *Supermodularity and Complementarity*, Section 3.7.3, pp. 148-150: a firm selects a set of
activities with returns `r x` and pays `b x y ≥ 0` if it selects `x` but not `y`.

* `optimalSelections r b M` and `maxProfit r b M`: optimal selections from the set `M` of available
  activities, and their profit; `M = Finset.univ` is the problem of the book.
* `lemma_3_7_4`, `lemma_3_7_5`, `theorem_3_7_5`, `theorem_3_7_6` and the statements on the set of
  available activities.
* `claim_3_7_requirements`: requirements "`x` only with `y`" as large costs.
* `facilityValue`: the problem of Balinski and Rhys with projects and facilities;
  `claim_3_7_facilities` and `claim_3_7_facilities_closure` relate it to maximum closures.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {V : Type*}

/-! ### Lemmas 3.7.4 and 3.7.5 -/

/-- The collection of **optimal selections** from the available activities `M` (Topkis, pp. 148-149:
`M` is the whole set `N'`, or a subset `N''` of it). -/
def optimalSelections [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) (M : Finset V) :
    Set (Finset V) := argmaxOn (selectionProfit r b) {X | X ⊆ M}

/-- The **maximum profit** when the activities in `M` are available. -/
noncomputable def maxProfit [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ)
    (M : Finset V) : ℝ := sSup (selectionProfit r b '' {X | X ⊆ M})

/-- The profit is supermodular in the selection and the returns together. -/
theorem selectionProfit_supermodular [Fintype V] [DecidableEq V] {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) (X Y : Finset V) (r r' : V → ℝ) :
    selectionProfit r b X + selectionProfit r' b Y ≤
      selectionProfit (r ⊔ r') b (X ∪ Y) + selectionProfit (r ⊓ r') b (X ∩ Y) := by
  have h1 := closureWeight_supermodular X Y r r'
  have h2 := submodularOn_iff.1 (lemma_3_7_1_univ hb) (Set.mem_univ X) (Set.mem_univ Y)
  simp only [closureWeight, cutCapacity, Finset.sup_eq_union, Finset.inf_eq_inter] at h1 h2
  simp only [selectionProfit]
  linarith

/-- **Lemma 3.7.4** (Topkis, p. 149): the profit `F(X)` is supermodular in the set `X` of selected
activities. -/
theorem lemma_3_7_4 [Fintype V] [DecidableEq V] (r : V → ℝ) {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) : SupermodularOn (selectionProfit r b) Set.univ := fun X _ Y _ => by
  have h := selectionProfit_supermodular hb X Y r r
  rwa [sup_idem, inf_idem] at h

/-- The activities are complementary (Topkis, p. 149): adding the activity `x` raises the profit by
more if another activity `y` has been added before. -/
theorem claim_3_7_activities_complements [Fintype V] [DecidableEq V] (r : V → ℝ) {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) {X : Finset V} {x y : V} (hxy : x ≠ y) (hx : x ∉ X) :
    selectionProfit r b (insert x X) - selectionProfit r b X ≤
      selectionProfit r b (insert x (insert y X)) - selectionProfit r b (insert y X) := by
  have h := lemma_3_7_4 r hb (Set.mem_univ (insert x X)) (Set.mem_univ (insert y X))
  have h1 : insert x X ⊔ insert y X = insert x (insert y X) := by
    ext z
    simp only [Finset.sup_eq_union, Finset.mem_union, Finset.mem_insert]
    tauto
  have h2 : insert x X ⊓ insert y X = X := by
    ext z
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h1, h2 | h2⟩
      · exact absurd h2 hxy
      · exact h2
      · exact h1
      · exact h1
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  rw [h1, h2] at h
  linarith

/-- There is an optimal selection. -/
theorem optimalSelections_nonempty [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ)
    (M : Finset V) : (optimalSelections r b M).Nonempty := by
  obtain ⟨X, hX, h⟩ := Set.exists_max_image {X | X ⊆ M} (selectionProfit r b) (Set.toFinite _)
    ⟨∅, Finset.empty_subset M⟩
  exact ⟨X, hX, h⟩

/-- The maximum profit is the profit of each optimal selection. -/
theorem maxProfit_eq [Fintype V] [DecidableEq V] {r : V → ℝ} {b : V → V → ℝ} {M X : Finset V}
    (hX : X ∈ optimalSelections r b M) : maxProfit r b M = selectionProfit r b X :=
  IsGreatest.csSup_eq ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-- No selection has a higher profit than `maxProfit`. -/
theorem le_maxProfit [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) {M X : Finset V}
    (hX : X ⊆ M) : selectionProfit r b X ≤ maxProfit r b M := by
  obtain ⟨Y, hY⟩ := optimalSelections_nonempty r b M
  exact maxProfit_eq hY ▸ hY.2 X hX

/-- **Lemma 3.7.5** (Topkis, p. 149), first part: a set `X` of activities is an optimal selection if
and only if `X ∪ {s}` is a minimum cut in the corresponding capacitated network. -/
theorem lemma_3_7_5 [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) (X : Finset V) :
    X ∈ optimalSelections r b Finset.univ ↔
      addSource X ∈ minCuts (selectionNetwork r b) (Sum.inr false) (Sum.inr true) := by
  constructor
  · rintro ⟨-, hmax⟩
    refine ⟨addSource_isCut X, fun Z hZ => ?_⟩
    obtain ⟨Y, rfl⟩ := cut_eq_addSource hZ
    rw [claim_3_7_equation_1, claim_3_7_equation_1]
    linarith [hmax Y (Finset.subset_univ Y)]
  · rintro ⟨-, hmin⟩
    refine ⟨Finset.subset_univ X, fun Y _ => ?_⟩
    have h := hmin _ (addSource_isCut Y)
    rw [claim_3_7_equation_1, claim_3_7_equation_1] at h
    linarith

/-- **Lemma 3.7.5** (Topkis, p. 149), second part: the maximum profit is the sum of the positive
returns minus the minimum cut capacity in the corresponding network. -/
theorem lemma_3_7_5_value [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) :
    maxProfit r b Finset.univ = ∑ x with 0 < r x, r x -
      minCutValue (selectionNetwork r b) (Sum.inr false) (Sum.inr true) := by
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b Finset.univ
  rw [maxProfit_eq hX, minCutValue_eq ((lemma_3_7_5 r b X).1 hX), claim_3_7_equation_1]
  ring

/-! ### Theorems 3.7.5 and 3.7.6 -/

/-- The maximum profit is supermodular in the returns and the available activities together. -/
theorem maxProfit_supermodular [Fintype V] [DecidableEq V] {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) (r r' : V → ℝ) (M M' : Finset V) :
    maxProfit r b M + maxProfit r' b M' ≤
      maxProfit (r ⊔ r') b (M ∪ M') + maxProfit (r ⊓ r') b (M ∩ M') := by
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b M
  obtain ⟨Y, hY⟩ := optimalSelections_nonempty r' b M'
  have h1 := le_maxProfit (r ⊔ r') b (Finset.union_subset_union hX.1 hY.1)
  have h2 := le_maxProfit (r ⊓ r') b (Finset.inter_subset_inter hX.1 hY.1)
  rw [maxProfit_eq hX, maxProfit_eq hY]
  linarith [selectionProfit_supermodular hb X Y r r']

/-- The optimal selections increase with the returns and the available activities together. -/
theorem optimalSelections_inducedLE [Fintype V] [DecidableEq V] {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) {r r' : V → ℝ} (hr : r ≤ r') {M M' : Finset V} (hM : M ⊆ M') :
    InducedLE (optimalSelections r b M) (optimalSelections r' b M') := by
  intro X hX Y hY
  have h0 := selectionProfit_supermodular hb Y X r' r
  rw [sup_eq_left.2 hr, inf_eq_right.2 hr, Finset.union_comm, Finset.inter_comm] at h0
  have hU : X ∪ Y ⊆ M' := Finset.union_subset (hX.1.trans hM) hY.1
  have hI : X ∩ Y ⊆ M := Finset.inter_subset_left.trans hX.1
  have h1 := hX.2 _ hI
  have h2 := hY.2 _ hU
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter]
  exact ⟨⟨hI, fun Z hZ => by linarith [hX.2 Z hZ]⟩, hU, fun Z hZ => by linarith [hY.2 Z hZ]⟩

/-- **Theorem 3.7.5** (Topkis, p. 149): the maximum profit is a supermodular function of the vector
of returns. -/
theorem theorem_3_7_5 [Fintype V] [DecidableEq V] {b : V → V → ℝ} (hb : ∀ x y, 0 ≤ b x y) :
    SupermodularOn (fun r => maxProfit r b Finset.univ) Set.univ := fun r _ r' _ => by
  have h := maxProfit_supermodular hb r r' Finset.univ Finset.univ
  rwa [Finset.union_self, Finset.inter_self] at h

/-- The returns of the activities are complements (Topkis, p. 149): the increase of the maximum
profit due to an increase of one return is increasing in the other returns. -/
theorem claim_3_7_returns_complements [Fintype V] [DecidableEq V] {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) :
    IncreasingDiffPiOn (fun r : V → ℝ => maxProfit r b Finset.univ) Set.univ :=
  theorem_2_6_1 (theorem_3_7_5 hb)

/-- **Theorem 3.7.6** (Topkis, p. 149): the collection of optimal selections is nonempty and
increasing in the vector of returns. -/
theorem theorem_3_7_6 [Fintype V] [DecidableEq V] {b : V → V → ℝ} (hb : ∀ x y, 0 ≤ b x y) :
    (∀ r, (optimalSelections r b Finset.univ).Nonempty) ∧
      IncreasingCorrOn (fun r => optimalSelections r b Finset.univ) Set.univ :=
  ⟨fun r => optimalSelections_nonempty r b _,
    fun _ _ _ _ h => optimalSelections_inducedLE hb h subset_rfl⟩

/-- **Available activities** (Topkis, p. 149): the maximum profit is a supermodular function of the
set of available activities, and the collection of optimal selections is increasing in this set. -/
theorem claim_3_7_available_activities [Fintype V] [DecidableEq V] (r : V → ℝ) {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) :
    SupermodularOn (maxProfit r b) Set.univ ∧
      IncreasingCorrOn (optimalSelections r b) Set.univ := by
  refine ⟨fun M _ M' _ => ?_, fun _ _ _ _ h => optimalSelections_inducedLE hb le_rfl h⟩
  have h := maxProfit_supermodular hb r r M M'
  rwa [sup_idem, inf_idem] at h

/-! ### Requirements -/

/-- **Requirements** (Topkis, pp. 149-150): suppose that activity `x` may be selected only together
with activity `y` for each pair in `W`. If `b'` agrees with `b` outside `W` and exceeds the sum of
the positive returns on `W`, then the selection problem with the costs `b'` and without the
requirement has the same optimal selections, with the same profits, as the problem with the costs
`b` and with the requirement. -/
theorem claim_3_7_requirements [Fintype V] [DecidableEq V] {r : V → ℝ} {b b' : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) {W : V → V → Prop} (h1 : ∀ x y, ¬W x y → b' x y = b x y)
    (h2 : ∀ x y, W x y → ∑ z with 0 < r z, r z < b' x y) :
    optimalSelections r b' Finset.univ = argmaxOn (selectionProfit r b) {X | IsClosure W X} ∧
      ∀ X, IsClosure W X → selectionProfit r b' X = selectionProfit r b X := by
  have hpos : 0 ≤ ∑ z with 0 < r z, r z :=
    Finset.sum_nonneg fun z hz => (Finset.mem_filter.1 hz).2.le
  have hb' : ∀ x y, 0 ≤ b' x y := fun x y => by
    by_cases h : W x y
    · exact hpos.trans (h2 x y h).le
    · rw [h1 x y h]
      exact hb x y
  have hsame : ∀ X, IsClosure W X → selectionProfit r b' X = selectionProfit r b X := fun X hX => by
    have : edgeCapacity b' X Xᶜ = edgeCapacity b X Xᶜ :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
        h1 x y fun h => Finset.mem_compl.1 hy (hX x hx y h)
    rw [selectionProfit, selectionProfit, this]
  have hneg : ∀ X, ¬IsClosure W X → selectionProfit r b' X < 0 := fun X hX => by
    unfold IsClosure at hX
    push Not at hX
    obtain ⟨x, hx, y, hxy, hy⟩ := hX
    have h3 : b' x y ≤ edgeCapacity b' X Xᶜ := calc
      b' x y ≤ ∑ y ∈ Xᶜ, b' x y :=
        Finset.single_le_sum (fun z _ => hb' x z) (Finset.mem_compl.2 hy)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y ∈ Xᶜ, b' x y)
        (fun z _ => Finset.sum_nonneg fun y _ => hb' z y) hx
    have h4 : ∑ x ∈ X, r x ≤ ∑ z with 0 < r z, r z := by
      rw [Finset.sum_filter]
      calc ∑ x ∈ X, r x ≤ ∑ x ∈ X, if 0 < r x then r x else 0 :=
            Finset.sum_le_sum fun x _ => by
              split_ifs with h
              · exact le_rfl
              · exact not_lt.1 h
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun x _ _ => by
              split_ifs with h
              · exact h.le
              · exact le_rfl
    have h5 := h2 x y hxy
    rw [selectionProfit]
    linarith
  have hempty : selectionProfit r b' ∅ = 0 := by simp [selectionProfit, edgeCapacity]
  refine ⟨Set.ext fun X => ⟨?_, ?_⟩, hsame⟩
  · rintro ⟨-, hmax⟩
    have hX : IsClosure W X := by
      by_contra h
      have := hmax ∅ (Finset.empty_subset _)
      rw [hempty] at this
      exact absurd (hneg X h) (not_lt.2 this)
    refine ⟨hX, fun Y hY => ?_⟩
    rw [← hsame X hX, ← hsame Y hY]
    exact hmax Y (Finset.subset_univ Y)
  · rintro ⟨hX, hmax⟩
    refine ⟨Finset.subset_univ X, fun Y _ => ?_⟩
    rw [hsame X hX]
    by_cases hY : IsClosure W Y
    · rw [hsame Y hY]
      exact hmax Y hY
    · have h3 := hmax ∅ (isClosure_empty W)
      rw [← hsame ∅ (isClosure_empty W), hempty] at h3
      exact (hneg Y hY).le.trans h3

/-- The selection problem with requirements and without other costs is a maximum closure problem
(Picard; Topkis, p. 150). -/
theorem claim_3_7_requirements_closure [Fintype V] [DecidableEq V] (r : V → ℝ)
    (W : V → V → Prop) :
    argmaxOn (selectionProfit r fun _ _ => 0) {X | IsClosure W X} = maxClosures W r := by
  have h : selectionProfit r (fun _ _ => 0) = closureWeight r := by
    ext X
    simp [selectionProfit, closureWeight, edgeCapacity]
  rw [h, maxClosures]

/-! ### Projects and facilities -/

variable {P F : Type*}

/-- The requirement relation for projects `P` and facilities `F` (Balinski, Rhys; Topkis, p. 150):
project `p` needs facility `f` if `req p f`, and there are no other requirements. -/
def facilityRequirement (req : P → F → Prop) : P ⊕ F → P ⊕ F → Prop
  | Sum.inl p, Sum.inr f => req p f
  | _, _ => False

open Classical in
/-- The projects that can be carried out with the facilities in `Y`. -/
noncomputable def realizableProjects [Fintype P] (req : P → F → Prop) (Y : Finset F) : Finset P :=
  Finset.univ.filter fun p => ∀ f, req p f → f ∈ Y

/-- Membership in the set of projects that can be carried out. -/
theorem mem_realizableProjects [Fintype P] {req : P → F → Prop} {Y : Finset F} {p : P} :
    p ∈ realizableProjects req Y ↔ ∀ f, req p f → f ∈ Y := by
  simp [realizableProjects]

/-- The value of the projects that can be carried out with the facilities in `Y`, minus the costs of
these facilities (Topkis, p. 150). -/
noncomputable def facilityValue [Fintype P] (req : P → F → Prop) (v : P → ℝ) (k : F → ℝ)
    (Y : Finset F) : ℝ := ∑ p ∈ realizableProjects req Y, v p - ∑ f ∈ Y, k f

/-- The network of the special case is **bipartite** (Topkis, p. 150): in the network for the
requirements, without the source and the sink, each edge of positive capacity goes from a project to
a facility. -/
theorem claim_3_7_bipartite (req : P → F → Prop) (γ : ℝ) {x y : P ⊕ F}
    (h : 0 < closureCost (facilityRequirement req) γ x y) :
    ∃ p f, x = Sum.inl p ∧ y = Sum.inr f ∧ req p f := by
  have hA : facilityRequirement req x y := by
    by_contra hcon
    simp only [closureCost, hcon, ↓reduceIte, lt_irrefl] at h
  rcases x with p | f <;> rcases y with p' | f'
  · exact hA.elim
  · exact ⟨p, f', rfl, rfl, hA⟩
  · exact hA.elim
  · exact hA.elim

/-- The facilities in `Y` with the projects that they make possible form a closure, whose weight is
the value of `Y`. -/
theorem facility_closure [Fintype P] (req : P → F → Prop) (v : P → ℝ) (k : F → ℝ) (Y : Finset F) :
    IsClosure (facilityRequirement req) ((realizableProjects req Y).disjSum Y) ∧
      closureWeight (Sum.elim v fun f => -k f) ((realizableProjects req Y).disjSum Y) =
        facilityValue req v k Y := by
  constructor
  · rintro (p | f) hx (p' | f') hxy
    · exact hxy.elim
    · have h1 := Finset.inl_mem_disjSum.1 hx
      exact Finset.inr_mem_disjSum.2 (mem_realizableProjects.1 h1 f' hxy)
    · exact hxy.elim
    · exact hxy.elim
  · rw [closureWeight, Finset.sum_disjSum, facilityValue]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- With nonnegative project values the weight of a closure is at most the value of its facilities:
nothing is lost by carrying out all possible projects. -/
theorem facility_closure_le [Fintype P] {req : P → F → Prop} {v : P → ℝ} (hv : ∀ p, 0 ≤ v p)
    (k : F → ℝ) {X : Finset (P ⊕ F)} (hX : IsClosure (facilityRequirement req) X) :
    closureWeight (Sum.elim v fun f => -k f) X ≤ facilityValue req v k X.toRight := by
  have h1 : X = X.toLeft.disjSum X.toRight := Finset.toLeft_disjSum_toRight.symm
  have h2 : X.toLeft ⊆ realizableProjects req X.toRight := fun p hp =>
    mem_realizableProjects.2 fun f hf =>
      Finset.mem_toRight.2 (hX _ (Finset.mem_toLeft.1 hp) (Sum.inr f) hf)
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := v) h2 fun p _ _ => hv p
  have h4 : closureWeight (Sum.elim v fun f => -k f) X =
      ∑ p ∈ X.toLeft, v p - ∑ f ∈ X.toRight, k f := by
    rw [closureWeight]
    conv_lhs => rw [h1]
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h4, facilityValue]
  linarith

/-- **Projects and facilities as a maximum closure problem** (Balinski, Rhys, Picard; Topkis,
p. 150): with nonnegative project values, a set `Y` of facilities maximizes the value of the
projects that it makes possible minus its cost if and only if `Y` with these projects is a maximum
closure for the requirements. -/
theorem claim_3_7_facilities [Fintype P] {req : P → F → Prop} {v : P → ℝ} (hv : ∀ p, 0 ≤ v p)
    (k : F → ℝ) (Y : Finset F) :
    (∀ Y', facilityValue req v k Y' ≤ facilityValue req v k Y) ↔
      (realizableProjects req Y).disjSum Y ∈
        maxClosures (facilityRequirement req) (Sum.elim v fun f => -k f) := by
  obtain ⟨h1, h2⟩ := facility_closure req v k Y
  constructor
  · intro h
    refine ⟨h1, fun X hX => ?_⟩
    rw [h2]
    exact (facility_closure_le hv k hX).trans (h _)
  · rintro ⟨-, h⟩ Y'
    obtain ⟨h3, h4⟩ := facility_closure req v k Y'
    rw [← h2, ← h4]
    exact h _ h3

/-- The facilities in any maximum closure are an optimal set of facilities, and the maximum weight
of a closure is the maximum value (Topkis, p. 150). With Lemma 3.7.3 the problem is also a minimum
cut problem, as shown by Balinski and Rhys. -/
theorem claim_3_7_facilities_closure [Fintype P] {req : P → F → Prop} {v : P → ℝ}
    (hv : ∀ p, 0 ≤ v p) (k : F → ℝ) {X : Finset (P ⊕ F)}
    (hX : X ∈ maxClosures (facilityRequirement req) (Sum.elim v fun f => -k f)) :
    (∀ Y, facilityValue req v k Y ≤ facilityValue req v k X.toRight) ∧
      facilityValue req v k X.toRight =
        maxClosureWeight (facilityRequirement req) (Sum.elim v fun f => -k f) := by
  have h1 := facility_closure_le hv k hX.1
  have h2 : ∀ Y, facilityValue req v k Y ≤ closureWeight (Sum.elim v fun f => -k f) X :=
      fun Y => by
    obtain ⟨h3, h4⟩ := facility_closure req v k Y
    exact h4 ▸ hX.2 _ h3
  exact ⟨fun Y => (h2 Y).trans h1, by
    rw [maxClosureWeight_eq hX]
    exact le_antisymm (h2 _) h1⟩

end Topkis.NetworksPlanning
