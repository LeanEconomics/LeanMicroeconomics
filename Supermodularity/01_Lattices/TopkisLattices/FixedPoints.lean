/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.InducedOrder

/-!
# Fixed points of increasing correspondences

Topkis, *Supermodularity and Complementarity*, Section 2.5, pp. 38-42: Zhou's fixed-point theorem
(Theorem 2.5.1), Tarski's (Corollary 2.5.1), an example whose fixed points are not a sublattice
(Example 2.5.1), and the comparison of fixed points across a parameter (Theorem 2.5.2 and
Corollary 2.5.2).

Each result has two forms.

* The names ending in `_on` are for a correspondence on a nonempty subcomplete sublattice `S` of a
  lattice `α`, with values contained in `S`. For `α = ι → ℝ` a sublattice is subcomplete exactly
  when it is compact (`theorem_2_3_1`).
* The names without `_on` are the book's statements for a complete lattice, a Mathlib
  `CompleteLattice` type; they are the case `S = Set.univ`.

A fixed point of the correspondence `Y` is an `x` with `x ∈ Y x`. "The set of fixed points is a
complete lattice" is `IsCompleteLatticeOn`: each nonempty set of fixed points has a least upper
bound and a greatest lower bound among the fixed points.
-/

namespace Topkis.Lattices

/-- For a correspondence with one-point values the fixed points of the correspondence and of the
function are the same (Topkis, p. 39). -/
theorem claim_2_5_fixed_point_singleton {α : Type*} (f : α → α) (x : α) :
    x ∈ ({f x} : Set α) ↔ f x = x :=
  eq_comm

/-! ### Zhou's theorem -/

/-- The greatest fixed point of an increasing correspondence on a nonempty subcomplete sublattice.
Of the values only the existence of a greatest element is used. -/
theorem fixedPoint_greatest {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hg : ∀ x ∈ S, ∃ g, IsGreatest (Y x) g) :
    ∃ g, IsLUB {x | x ∈ S ∧ (Y x ∩ Set.Ici x).Nonempty} g ∧ IsGreatest {x | x ∈ S ∧ x ∈ Y x} g := by
  obtain ⟨b, hbS, hb⟩ := hS.exists_isLeast hne
  obtain ⟨gb, hgb, -⟩ := hg b hbS
  obtain ⟨g, hgS, hl⟩ := hS.exists_isLUB {x | x ∈ S ∧ (Y x ∩ Set.Ici x).Nonempty}
    (fun x hx => hx.1) ⟨b, hbS, gb, hgb, hb (hYS b hbS hgb)⟩
  obtain ⟨y, hy, hymax⟩ := hg g hgS
  have hyS : y ∈ S := hYS g hgS hy
  have hgy : g ≤ y := hl.2 fun x hx => by
    obtain ⟨z, hz, hxz⟩ := hx.2
    exact le_trans hxz (le_trans le_sup_left (hymax (hY hx.1 hgS (hl.1 hx) hz hy).2))
  obtain ⟨z, hz, -⟩ := hg y hyS
  have hyg : y ≤ g := hl.1 ⟨hyS, _, (hY hgS hyS hgy hy hz).2, le_sup_left⟩
  have hEq : g = y := le_antisymm hgy hyg
  refine ⟨g, hl, ⟨hgS, ?_⟩, fun x hx => hl.1 ⟨hx.1, x, hx.2, le_rfl⟩⟩
  rw [← hEq] at hy
  exact hy

/-- The least fixed point of an increasing correspondence on a nonempty subcomplete sublattice. Of
the values only the existence of a least element is used. -/
theorem fixedPoint_least {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hg : ∀ x ∈ S, ∃ g, IsLeast (Y x) g) :
    ∃ g, IsGLB {x | x ∈ S ∧ (Y x ∩ Set.Iic x).Nonempty} g ∧ IsLeast {x | x ∈ S ∧ x ∈ Y x} g := by
  obtain ⟨b, hbS, hb⟩ := hS.exists_isGreatest hne
  obtain ⟨gb, hgb, -⟩ := hg b hbS
  obtain ⟨g, hgS, hl⟩ := hS.exists_isGLB {x | x ∈ S ∧ (Y x ∩ Set.Iic x).Nonempty}
    (fun x hx => hx.1) ⟨b, hbS, gb, hgb, hb (hYS b hbS hgb)⟩
  obtain ⟨y, hy, hymin⟩ := hg g hgS
  have hyS : y ∈ S := hYS g hgS hy
  have hgy : y ≤ g := hl.2 fun x hx => by
    obtain ⟨z, hz, hxz⟩ := hx.2
    exact le_trans (le_trans (hymin (hY hgS hx.1 (hl.1 hx) hy hz).1) inf_le_right) hxz
  obtain ⟨z, hz, -⟩ := hg y hyS
  have hyg : g ≤ y := hl.1 ⟨hyS, _, (hY hyS hgS hgy hz hy).1, inf_le_right⟩
  have hEq : g = y := le_antisymm hyg hgy
  refine ⟨g, hl, ⟨hgS, ?_⟩, fun x hx => hl.1 ⟨hx.1, x, hx.2, le_rfl⟩⟩
  rw [← hEq] at hy
  exact hy

/-- **Theorem 2.5.1**(a), greatest fixed point, on a subcomplete sublattice (Topkis, p. 39; Zhou
1994). Let `Y` be an increasing correspondence from a nonempty subcomplete sublattice `S` into its
nonempty subcomplete sublattices. Then the supremum of the `x ∈ S` for which `Y x ∩ [x, ∞)` is
nonempty exists and is the greatest fixed point. -/
theorem theorem_2_5_1_a_greatest_on {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hYne : ∀ x ∈ S, (Y x).Nonempty)
    (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) :
    ∃ g, IsLUB {x | x ∈ S ∧ (Y x ∩ Set.Ici x).Nonempty} g ∧ IsGreatest {x | x ∈ S ∧ x ∈ Y x} g :=
  fixedPoint_greatest hS hne hY hYS fun x hx => (hYc x hx).exists_isGreatest (hYne x hx)

/-- **Theorem 2.5.1**(a), least fixed point, on a subcomplete sublattice (Topkis, p. 39; Zhou 1994).
The infimum of the `x ∈ S` for which `Y x ∩ (-∞, x]` is nonempty exists and is the least fixed
point. -/
theorem theorem_2_5_1_a_least_on {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hYne : ∀ x ∈ S, (Y x).Nonempty)
    (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) :
    ∃ g, IsGLB {x | x ∈ S ∧ (Y x ∩ Set.Iic x).Nonempty} g ∧ IsLeast {x | x ∈ S ∧ x ∈ Y x} g :=
  fixedPoint_least hS hne hY hYS fun x hx => (hYc x hx).exists_isLeast (hYne x hx)

/-- **Theorem 2.5.1**(b) on a subcomplete sublattice (Topkis, p. 39; Zhou 1994). The set of fixed
points is nonempty and is a complete lattice in its own order. -/
theorem theorem_2_5_1_b_on {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hYne : ∀ x ∈ S, (Y x).Nonempty)
    (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) :
    {x | x ∈ S ∧ x ∈ Y x}.Nonempty ∧ IsCompleteLatticeOn {x | x ∈ S ∧ x ∈ Y x} := by
  refine ⟨?_, fun A hA hAne => ?_, fun A hA hAne => ?_⟩
  · obtain ⟨g, -, hg⟩ := theorem_2_5_1_a_greatest_on hS hne hY hYS hYne hYc
    exact ⟨g, hg.1⟩
  · obtain ⟨s, hsS, hs⟩ := hS.exists_isLUB A (fun x hx => (hA hx).1) hAne
    have hinc : IncreasingCorrOn (fun x => Y x ∩ Set.Ici s) (S ∩ Set.Ici s) :=
      fun x hx y hy hxy => induced_inter (hY hx.1 hy.1 hxy)
        (claim_2_4_Ici_increasing trivial trivial le_rfl)
    have hZne : ∀ x ∈ S ∩ Set.Ici s, (Y x ∩ Set.Ici s).Nonempty := by
      intro x hx
      obtain ⟨g, hg, hgmax⟩ := (hYc x hx.1).exists_isGreatest (hYne x hx.1)
      refine ⟨g, hg, hs.2 fun a ha => ?_⟩
      exact le_trans le_sup_left
        (hgmax (hY (hA ha).1 hx.1 (le_trans (hs.1 ha) hx.2) (hA ha).2 hg).2)
    obtain ⟨l, -, hl⟩ := theorem_2_5_1_a_least_on (claim_2_5_inter_Ici hS s) ⟨s, hsS, le_rfl⟩ hinc
      (fun x hx y hy => ⟨hYS x hx.1 hy.1, hy.2⟩) hZne
      (fun x hx => claim_2_5_inter_Ici (hYc x hx.1) s)
    refine ⟨l, ⟨fun a ha => le_trans (hs.1 ha) hl.1.1.2, hl.1.1.1, hl.1.2.1⟩, fun y hy => ?_⟩
    have hsy : s ≤ y := hs.2 hy.1
    exact hl.2 ⟨⟨hy.2.1, hsy⟩, hy.2.2, hsy⟩
  · obtain ⟨s, hsS, hs⟩ := hS.exists_isGLB A (fun x hx => (hA hx).1) hAne
    have hinc : IncreasingCorrOn (fun x => Y x ∩ Set.Iic s) (S ∩ Set.Iic s) :=
      fun x hx y hy hxy => induced_inter (hY hx.1 hy.1 hxy)
        (claim_2_4_Iic_increasing trivial trivial le_rfl)
    have hZne : ∀ x ∈ S ∩ Set.Iic s, (Y x ∩ Set.Iic s).Nonempty := by
      intro x hx
      obtain ⟨g, hg, hgmin⟩ := (hYc x hx.1).exists_isLeast (hYne x hx.1)
      refine ⟨g, hg, hs.2 fun a ha => ?_⟩
      exact le_trans (hgmin (hY hx.1 (hA ha).1 (le_trans hx.2 (hs.1 ha)) hg (hA ha).2).1)
        inf_le_right
    obtain ⟨l, -, hl⟩ := theorem_2_5_1_a_greatest_on (claim_2_5_inter_Iic hS s)
      ⟨s, hsS, le_rfl⟩ hinc (fun x hx y hy => ⟨hYS x hx.1 hy.1, hy.2⟩) hZne
      (fun x hx => claim_2_5_inter_Iic (hYc x hx.1) s)
    refine ⟨l, ⟨fun a ha => le_trans hl.1.1.2 (hs.1 ha), hl.1.1.1, hl.1.2.1⟩, fun y hy => ?_⟩
    have hsy : y ≤ s := hs.2 hy.1
    exact hl.2 ⟨⟨hy.2.1, hsy⟩, hy.2.2, hsy⟩

/-- **Theorem 2.5.1**(a) (Topkis, p. 39; Zhou 1994). Let `Y` be an increasing correspondence from a
complete lattice into its nonempty subcomplete sublattices. The set of fixed points is nonempty,
`sup {x | Y x ∩ [x, ∞) ≠ ∅}` is the greatest fixed point and `inf {x | Y x ∩ (-∞, x] ≠ ∅}` is the
least fixed point. -/
theorem theorem_2_5_1_a {α : Type*} [CompleteLattice α] {Y : α → Set α}
    (hY : IncreasingCorrOn Y Set.univ) (hYne : ∀ x, (Y x).Nonempty)
    (hYc : ∀ x, IsSubcomplete (Y x)) :
    {x | x ∈ Y x}.Nonempty ∧
      IsGreatest {x | x ∈ Y x} (sSup {x | (Y x ∩ Set.Ici x).Nonempty}) ∧
      IsLeast {x | x ∈ Y x} (sInf {x | (Y x ∩ Set.Iic x).Nonempty}) := by
  obtain ⟨g, hg, hg'⟩ := theorem_2_5_1_a_greatest_on completeness_univ Set.univ_nonempty hY
    (fun x _ => Set.subset_univ _) (fun x _ => hYne x) (fun x _ => hYc x)
  obtain ⟨l, hl, hl'⟩ := theorem_2_5_1_a_least_on completeness_univ Set.univ_nonempty hY
    (fun x _ => Set.subset_univ _) (fun x _ => hYne x) (fun x _ => hYc x)
  simp only [Set.mem_univ, true_and] at hg hg' hl hl'
  rw [hg.sSup_eq, hl.sInf_eq]
  exact ⟨⟨g, hg'.1⟩, hg', hl'⟩

/-- **Theorem 2.5.1**(b) (Topkis, p. 39; Zhou 1994). The set of fixed points of an increasing
correspondence from a complete lattice into its nonempty subcomplete sublattices is a nonempty
complete lattice. -/
theorem theorem_2_5_1_b {α : Type*} [CompleteLattice α] {Y : α → Set α}
    (hY : IncreasingCorrOn Y Set.univ) (hYne : ∀ x, (Y x).Nonempty)
    (hYc : ∀ x, IsSubcomplete (Y x)) :
    {x | x ∈ Y x}.Nonempty ∧ IsCompleteLatticeOn {x | x ∈ Y x} := by
  have := theorem_2_5_1_b_on completeness_univ Set.univ_nonempty hY
    (fun x _ => Set.subset_univ _) (fun x _ => hYne x) (fun x _ => hYc x)
  simpa only [Set.mem_univ, true_and] using this

/-! ### Tarski's theorem -/

/-- **Corollary 2.5.1**(a) on a subcomplete sublattice (Topkis, p. 40; Tarski 1955). For an
increasing function `f` from a nonempty subcomplete sublattice `S` into itself, the supremum of
`{x ∈ S | x ≤ f x}` is the greatest fixed point and the infimum of `{x ∈ S | f x ≤ x}` is the least
fixed point. -/
theorem corollary_2_5_1_a_on {α : Type*} [Lattice α] {S : Set α} {f : α → α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hf : MonotoneOn f S) (hfS : Set.MapsTo f S S) :
    (∃ g, IsLUB {x | x ∈ S ∧ x ≤ f x} g ∧ IsGreatest {x | x ∈ S ∧ f x = x} g) ∧
      ∃ l, IsGLB {x | x ∈ S ∧ f x ≤ x} l ∧ IsLeast {x | x ∈ S ∧ f x = x} l := by
  have h1 := theorem_2_5_1_a_greatest_on (Y := fun x => {f x}) hS hne
    (induced_singleton_corr.2 hf) (fun x hx => Set.singleton_subset_iff.2 (hfS hx))
    (fun x _ => Set.singleton_nonempty _) (fun x _ => completeness_singleton _)
  have h2 := theorem_2_5_1_a_least_on (Y := fun x => {f x}) hS hne
    (induced_singleton_corr.2 hf) (fun x hx => Set.singleton_subset_iff.2 (hfS hx))
    (fun x _ => Set.singleton_nonempty _) (fun x _ => completeness_singleton _)
  simp only [Set.singleton_inter_nonempty, Set.mem_Ici, Set.mem_Iic,
    claim_2_5_fixed_point_singleton] at h1 h2
  exact ⟨h1, h2⟩

/-- **Corollary 2.5.1**(b) on a subcomplete sublattice (Topkis, p. 40; Tarski 1955). The set of
fixed points is a nonempty complete lattice in its own order. -/
theorem corollary_2_5_1_b_on {α : Type*} [Lattice α] {S : Set α} {f : α → α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hf : MonotoneOn f S) (hfS : Set.MapsTo f S S) :
    {x | x ∈ S ∧ f x = x}.Nonempty ∧ IsCompleteLatticeOn {x | x ∈ S ∧ f x = x} := by
  have h := theorem_2_5_1_b_on (Y := fun x => {f x}) hS hne
    (induced_singleton_corr.2 hf) (fun x hx => Set.singleton_subset_iff.2 (hfS hx))
    (fun x _ => Set.singleton_nonempty _) (fun x _ => completeness_singleton _)
  simpa only [claim_2_5_fixed_point_singleton] using h

/-- **Corollary 2.5.1**(a) (Topkis, p. 40; Tarski 1955). For an increasing function `f` from a
complete lattice into itself the set of fixed points is nonempty, `sup {x | x ≤ f x}` is the
greatest fixed point and `inf {x | f x ≤ x}` is the least fixed point. -/
theorem corollary_2_5_1_a {α : Type*} [CompleteLattice α] {f : α → α} (hf : Monotone f) :
    {x | f x = x}.Nonempty ∧ IsGreatest {x | f x = x} (sSup {x | x ≤ f x}) ∧
      IsLeast {x | f x = x} (sInf {x | f x ≤ x}) := by
  obtain ⟨⟨g, hg, hg'⟩, l, hl, hl'⟩ := corollary_2_5_1_a_on completeness_univ Set.univ_nonempty
    (hf.monotoneOn _) (Set.mapsTo_univ f _)
  simp only [Set.mem_univ, true_and] at hg hg' hl hl'
  rw [hg.sSup_eq, hl.sInf_eq]
  exact ⟨⟨g, hg'.1⟩, hg', hl'⟩

/-- **Corollary 2.5.1**(b) (Topkis, p. 40; Tarski 1955). The set of fixed points of an increasing
function from a complete lattice into itself is a nonempty complete lattice. -/
theorem corollary_2_5_1_b {α : Type*} [CompleteLattice α] {f : α → α} (hf : Monotone f) :
    {x | f x = x}.Nonempty ∧ IsCompleteLatticeOn {x | f x = x} := by
  have h := corollary_2_5_1_b_on completeness_univ Set.univ_nonempty
    (hf.monotoneOn _) (Set.mapsTo_univ f _)
  simpa only [Set.mem_univ, true_and] using h

/-! ### The fixed points need not form a sublattice -/

/-- The function of **Example 2.5.1** (Topkis, p. 40): it fixes `(1, 2)` and `(2, 1)`, and sends the
other points to `(0, 0)` or `(3, 3)` as `x 0 + x 1` is below `3` or not. -/
noncomputable def example251Fun (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  open Classical in
  if x = ![1, 2] then ![1, 2] else if x = ![2, 1] then ![2, 1]
    else if x 0 + x 1 < 3 then ![0, 0] else ![3, 3]

/-- **Example 2.5.1** (Topkis, pp. 40-41). The interval `X = [(0, 0), (3, 3)]` of the plane is a
nonempty subcomplete sublattice, `example251Fun` is an increasing function from `X` into `X`, and
its set of fixed points `{(0, 0), (1, 2), (2, 1), (3, 3)}` is not a sublattice. -/
theorem example_2_5_1 :
    IsSubcomplete (Set.Icc (![0, 0] : Fin 2 → ℝ) ![3, 3]) ∧
      (Set.Icc (![0, 0] : Fin 2 → ℝ) ![3, 3]).Nonempty ∧
      MonotoneOn example251Fun (Set.Icc ![0, 0] ![3, 3]) ∧
      Set.MapsTo example251Fun (Set.Icc ![0, 0] ![3, 3]) (Set.Icc ![0, 0] ![3, 3]) ∧
      {x | x ∈ Set.Icc (![0, 0] : Fin 2 → ℝ) ![3, 3] ∧ example251Fun x = x} =
        {![0, 0], ![1, 2], ![2, 1], ![3, 3]} ∧
      ¬ IsSublattice ({![0, 0], ![1, 2], ![2, 1], ![3, 3]} : Set (Fin 2 → ℝ)) := by
  have hle : ∀ a b c d : ℝ, a ≤ c → b ≤ d → (![a, b] : Fin 2 → ℝ) ≤ ![c, d] := by
    intro a b c d h1 h2 i
    fin_cases i
    · exact h1
    · exact h2
  have hinj : ∀ a b c d : ℝ, (![a, b] : Fin 2 → ℝ) = ![c, d] ↔ a = c ∧ b = d := by
    intro a b c d
    exact ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => by rw [h.1, h.2]⟩
  have hmem : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 3 → b ≤ 3 →
      (![a, b] : Fin 2 → ℝ) ∈ Set.Icc (![0, 0] : Fin 2 → ℝ) ![3, 3] :=
    fun a b h1 h2 h3 h4 => ⟨hle _ _ _ _ h1 h2, hle _ _ _ _ h3 h4⟩
  have hv : ∀ (x : Fin 2 → ℝ) (a b : ℝ), x = ![a, b] ↔ x 0 = a ∧ x 1 = b := by
    intro x a b
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ?_⟩
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  refine ⟨?_, ⟨![0, 0], hmem _ _ ?_ ?_ ?_ ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine (theorem_2_3_1 ?_).2 isCompact_Icc
    exact ⟨fun x hx y hy => ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩,
      fun x hx y hy => ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩⟩
  any_goals norm_num
  · intro x _ y _ hxy
    have h0 : x 0 ≤ y 0 := hxy 0
    have h1 : x 1 ≤ y 1 := hxy 1
    unfold example251Fun
    simp only [hv]
    clear hinj hmem hxy
    split_ifs <;>
      first
      | exact le_rfl
      | (exfalso; clear hle hv; grind)
      | exact hle _ _ _ _ (by norm_num) (by norm_num)
  · intro x _
    unfold example251Fun
    split_ifs <;> exact hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hx⟩
      unfold example251Fun at hx
      split_ifs at hx <;> simp [← hx]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
          simp [example251Fun, hinj]⟩
      · exact ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
          simp [example251Fun]⟩
      · exact ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
          simp [example251Fun, hinj]⟩
      · exact ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
          simp [example251Fun, hinj]⟩
  · intro h
    have h1 := h.supClosed (show (![1, 2] : Fin 2 → ℝ) ∈ _ by simp)
      (show (![2, 1] : Fin 2 → ℝ) ∈ _ by simp)
    have h2 : (![1, 2] ⊔ ![2, 1] : Fin 2 → ℝ) = ![2, 2] := by
      ext i
      fin_cases i <;> simp
    rw [h2] at h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hinj] at h1
    norm_num at h1

/-! ### Fixed points and a parameter -/

/-- For a fixed parameter `t ∈ D`, the correspondence of Theorem 2.5.2 is increasing in `x`. -/
theorem fixedPoint_corr_left {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D)) {t : τ}
    (ht : t ∈ D) : IncreasingCorrOn (fun x => Y x t) S :=
  fun x hx y hy hxy => hY (s := (x, t)) ⟨hx, ht⟩ (t := (y, t)) ⟨hy, ht⟩ ⟨hxy, le_rfl⟩

/-- **Theorem 2.5.2**(a) on a subcomplete sublattice (Topkis, p. 41). If `Y x t` is increasing in
`(x, t)` on `S × D` with nonempty subcomplete values contained in `S`, then for each `t ∈ D` there
are a greatest and a least fixed point. -/
theorem theorem_2_5_2_a_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYS : ∀ x ∈ S, ∀ t ∈ D, Y x t ⊆ S) (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t)) :
    ∀ t ∈ D, (∃ g, IsGreatest {x | x ∈ S ∧ x ∈ Y x t} g) ∧
      ∃ l, IsLeast {x | x ∈ S ∧ x ∈ Y x t} l := by
  intro t ht
  obtain ⟨g, -, hg⟩ := theorem_2_5_1_a_greatest_on hS hne (fixedPoint_corr_left hY ht)
    (fun x hx => hYS x hx t ht) (fun x hx => hYne x hx t ht) (fun x hx => hYc x hx t ht)
  obtain ⟨l, -, hl⟩ := theorem_2_5_1_a_least_on hS hne (fixedPoint_corr_left hY ht)
    (fun x hx => hYS x hx t ht) (fun x hx => hYne x hx t ht) (fun x hx => hYc x hx t ht)
  exact ⟨⟨g, hg⟩, l, hl⟩

/-- **Theorem 2.5.2**(b), greatest fixed point, on a subcomplete sublattice (Topkis, p. 41): the
greatest fixed point is increasing in the parameter. -/
theorem theorem_2_5_2_b_greatest_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYS : ∀ x ∈ S, ∀ t ∈ D, Y x t ⊆ S) (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t)) {g : τ → α}
    (hg : ∀ t ∈ D, IsGreatest {x | x ∈ S ∧ x ∈ Y x t} (g t)) : MonotoneOn g D := by
  intro s hs t ht hst
  obtain ⟨⟨hgS, hgY⟩, -⟩ := hg s hs
  obtain ⟨m, hm, hm'⟩ := theorem_2_5_1_a_greatest_on hS hne (fixedPoint_corr_left hY ht)
    (fun x hx => hYS x hx t ht) (fun x hx => hYne x hx t ht) (fun x hx => hYc x hx t ht)
  obtain ⟨z, hz⟩ := hYne _ hgS t ht
  rw [(hg t ht).unique hm']
  exact hm.1 ⟨hgS, _, (hY (s := (g s, s)) ⟨hgS, hs⟩ (t := (g s, t)) ⟨hgS, ht⟩ ⟨le_rfl, hst⟩
    hgY hz).2, le_sup_left⟩

/-- **Theorem 2.5.2**(b), least fixed point, on a subcomplete sublattice (Topkis, p. 41): the least
fixed point is increasing in the parameter. -/
theorem theorem_2_5_2_b_least_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYS : ∀ x ∈ S, ∀ t ∈ D, Y x t ⊆ S) (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t)) {l : τ → α}
    (hl : ∀ t ∈ D, IsLeast {x | x ∈ S ∧ x ∈ Y x t} (l t)) : MonotoneOn l D := by
  intro s hs t ht hst
  obtain ⟨⟨hgS, hgY⟩, -⟩ := hl t ht
  obtain ⟨m, hm, hm'⟩ := theorem_2_5_1_a_least_on hS hne (fixedPoint_corr_left hY hs)
    (fun x hx => hYS x hx s hs) (fun x hx => hYne x hx s hs) (fun x hx => hYc x hx s hs)
  obtain ⟨z, hz⟩ := hYne _ hgS s hs
  rw [(hl s hs).unique hm']
  exact hm.1 ⟨hgS, _, (hY (s := (l t, s)) ⟨hgS, hs⟩ (t := (l t, t)) ⟨hgS, ht⟩ ⟨le_rfl, hst⟩
    hz hgY).1, inf_le_right⟩

/-- The step of **Theorem 2.5.2**(c) (Topkis, p. 41): under its strictness hypothesis, fixed points
`x ≤ y` for parameters `s < t` satisfy `x < y`. -/
theorem fixedPoint_strict {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t))
    (hstrict : ∀ x ∈ S, ∀ s ∈ D, ∀ t ∈ D, s < t → ∀ a b, IsLUB (Y x s) a → IsGLB (Y x t) b →
      a < b) {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) {x y : α} (hx : x ∈ S)
    (hy : y ∈ S) (hxs : x ∈ Y x s) (hyt : y ∈ Y y t) (hxy : x ≤ y) : x < y := by
  obtain ⟨a, -, ha⟩ := (hYc x hx s hs).exists_isLUB _ subset_rfl (hYne x hx s hs)
  obtain ⟨b, -, hb⟩ := (hYc x hx t ht).exists_isGLB _ subset_rfl (hYne x hx t ht)
  obtain ⟨c, -, hc⟩ := (hYc y hy t ht).exists_isGLB _ subset_rfl (hYne y hy t ht)
  calc x ≤ a := ha.1 hxs
    _ < b := hstrict x hx s hs t ht hst a b ha hb
    _ ≤ c := lemma_2_4_2_inf (hYne x hx t ht) (fixedPoint_corr_left hY ht hx hy hxy) hb hc
    _ ≤ y := hc.1 hyt

/-- **Theorem 2.5.2**(c) on a subcomplete sublattice (Topkis, p. 41). If in addition
`sup (Y x s) < inf (Y x t)` for all `x ∈ S` and `s < t` in `D`, then the greatest fixed point and
the least fixed point are strictly increasing in the parameter. -/
theorem theorem_2_5_2_c_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYS : ∀ x ∈ S, ∀ t ∈ D, Y x t ⊆ S) (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t))
    (hstrict : ∀ x ∈ S, ∀ s ∈ D, ∀ t ∈ D, s < t → ∀ a b, IsLUB (Y x s) a → IsGLB (Y x t) b →
      a < b) {g l : τ → α} (hg : ∀ t ∈ D, IsGreatest {x | x ∈ S ∧ x ∈ Y x t} (g t))
    (hl : ∀ t ∈ D, IsLeast {x | x ∈ S ∧ x ∈ Y x t} (l t)) :
    StrictMonoOn g D ∧ StrictMonoOn l D := by
  constructor
  · intro s hs t ht hst
    exact fixedPoint_strict hY hYne hYc hstrict hs ht hst (hg s hs).1.1 (hg t ht).1.1
      (hg s hs).1.2 (hg t ht).1.2
      (theorem_2_5_2_b_greatest_on hS hne hY hYS hYne hYc hg hs ht hst.le)
  · intro s hs t ht hst
    exact fixedPoint_strict hY hYne hYc hstrict hs ht hst (hl s hs).1.1 (hl t ht).1.1
      (hl s hs).1.2 (hl t ht).1.2
      (theorem_2_5_2_b_least_on hS hne hY hYS hYne hYc hl hs ht hst.le)

/-- **Theorem 2.5.2** (Topkis, p. 41). Let `Y x t` be an increasing correspondence from `X × T` into
the nonempty subcomplete sublattices of a complete lattice `X`.
(a) For each `t` there are a greatest fixed point `g t` and a least fixed point `l t`, given by the
formulas of Theorem 2.5.1. (b) Both are increasing in `t`. (c) If also
`sup (Y x s) < inf (Y x t)` for all `x` and `s < t`, both are strictly increasing in `t`. -/
theorem theorem_2_5_2 {α τ : Type*} [CompleteLattice α] [Preorder τ] {Y : α → τ → Set α}
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) Set.univ)
    (hYne : ∀ x t, (Y x t).Nonempty) (hYc : ∀ x t, IsSubcomplete (Y x t)) :
    ∃ g l : τ → α, (∀ t, g t = sSup {x | (Y x t ∩ Set.Ici x).Nonempty}) ∧
      (∀ t, l t = sInf {x | (Y x t ∩ Set.Iic x).Nonempty}) ∧
      (∀ t, IsGreatest {x | x ∈ Y x t} (g t) ∧ IsLeast {x | x ∈ Y x t} (l t)) ∧
      (Monotone g ∧ Monotone l) ∧
      ((∀ x s t, s < t → sSup (Y x s) < sInf (Y x t)) → StrictMono g ∧ StrictMono l) := by
  rw [← Set.univ_prod_univ] at hY
  have h1 : ∀ t, IsGreatest {x | x ∈ Y x t} (sSup {x | (Y x t ∩ Set.Ici x).Nonempty}) ∧
      IsLeast {x | x ∈ Y x t} (sInf {x | (Y x t ∩ Set.Iic x).Nonempty}) := fun t =>
    (theorem_2_5_1_a (fixedPoint_corr_left hY (Set.mem_univ t)) (fun x => hYne x t)
      fun x => hYc x t).2
  refine ⟨_, _, fun t => rfl, fun t => rfl, h1, ⟨?_, ?_⟩, fun hstrict => ?_⟩
  · exact monotoneOn_univ.1 (theorem_2_5_2_b_greatest_on completeness_univ Set.univ_nonempty hY
      (fun _ _ _ _ => Set.subset_univ _) (fun x _ t _ => hYne x t) (fun x _ t _ => hYc x t)
      fun t _ => by simpa using (h1 t).1)
  · exact monotoneOn_univ.1 (theorem_2_5_2_b_least_on completeness_univ Set.univ_nonempty hY
      (fun _ _ _ _ => Set.subset_univ _) (fun x _ t _ => hYne x t) (fun x _ t _ => hYc x t)
      fun t _ => by simpa using (h1 t).2)
  · have := theorem_2_5_2_c_on completeness_univ Set.univ_nonempty hY
      (fun _ _ _ _ => Set.subset_univ _) (fun x _ t _ => hYne x t) (fun x _ t _ => hYc x t)
      (fun x _ s _ t _ hst a b ha hb => by
        rw [← ha.sSup_eq, ← hb.sInf_eq]; exact hstrict x s t hst)
      (fun t _ => by simpa using (h1 t).1) (fun t _ => by simpa using (h1 t).2)
    exact ⟨strictMonoOn_univ.1 this.1, strictMonoOn_univ.1 this.2⟩

/-- **Corollary 2.5.2** on a subcomplete sublattice (Topkis, p. 41; Milgrom and Roberts 1994). Let
`f x t` be increasing in `(x, t)` on `S × D` with values in `S`.
(a) For each `t ∈ D` there are a greatest and a least fixed point. (b) They are increasing in `t` on
`D`. (c) If also `f x t` is strictly increasing in `t` for each `x`, they are strictly
increasing. -/
theorem corollary_2_5_2_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {f : α → τ → α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hf : MonotoneOn (fun p : α × τ => f p.1 p.2) (S ×ˢ D))
    (hfS : ∀ x ∈ S, ∀ t ∈ D, f x t ∈ S) :
    (∀ t ∈ D, (∃ g, IsGreatest {x | x ∈ S ∧ f x t = x} g) ∧
      ∃ l, IsLeast {x | x ∈ S ∧ f x t = x} l) ∧
    ∀ g l : τ → α, (∀ t ∈ D, IsGreatest {x | x ∈ S ∧ f x t = x} (g t)) →
      (∀ t ∈ D, IsLeast {x | x ∈ S ∧ f x t = x} (l t)) →
      (MonotoneOn g D ∧ MonotoneOn l D) ∧
        ((∀ x ∈ S, StrictMonoOn (f x) D) → StrictMonoOn g D ∧ StrictMonoOn l D) := by
  have hY : IncreasingCorrOn (fun p : α × τ => ({f p.1 p.2} : Set α)) (S ×ˢ D) :=
    induced_singleton_corr.2 hf
  have hfix : ∀ t, {x | x ∈ S ∧ f x t = x} = {x | x ∈ S ∧ x ∈ ({f x t} : Set α)} := fun t => by
    ext x; exact and_congr_right fun _ => eq_comm
  simp only [hfix]
  have h1 : ∀ x ∈ S, ∀ t ∈ D, ({f x t} : Set α) ⊆ S := fun x hx t ht =>
    Set.singleton_subset_iff.2 (hfS x hx t ht)
  have h2 : ∀ x ∈ S, ∀ t ∈ D, ({f x t} : Set α).Nonempty := fun _ _ _ _ =>
    Set.singleton_nonempty _
  have h3 : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete ({f x t} : Set α) := fun _ _ _ _ =>
    completeness_singleton _
  refine ⟨theorem_2_5_2_a_on (Y := fun x t => {f x t}) hS hne hY h1 h2 h3, fun g l hg hl =>
    ⟨⟨theorem_2_5_2_b_greatest_on (Y := fun x t => {f x t}) hS hne hY h1 h2 h3 hg,
      theorem_2_5_2_b_least_on (Y := fun x t => {f x t}) hS hne hY h1 h2 h3 hl⟩, fun hs => ?_⟩⟩
  refine theorem_2_5_2_c_on (Y := fun x t => {f x t}) hS hne hY h1 h2 h3 ?_ hg hl
  intro x hx s hs' t ht hst a b ha hb
  rw [ha.unique isLUB_singleton, hb.unique isGLB_singleton]
  exact hs x hx hs' ht hst

/-- **Corollary 2.5.2** (Topkis, pp. 41-42; Milgrom and Roberts 1994). Let `f x t` be an increasing
function from `X × T` into the complete lattice `X`. (a) For each `t` there are a greatest fixed
point `g t` and a least fixed point `l t`. (b) Both are increasing in `t`. (c) If also `f x t` is
strictly increasing in `t` for each `x`, both are strictly increasing in `t`. -/
theorem corollary_2_5_2 {α τ : Type*} [CompleteLattice α] [Preorder τ] {f : α → τ → α}
    (hf : Monotone fun p : α × τ => f p.1 p.2) :
    ∃ g l : τ → α, (∀ t, g t = sSup {x | x ≤ f x t}) ∧ (∀ t, l t = sInf {x | f x t ≤ x}) ∧
      (∀ t, IsGreatest {x | f x t = x} (g t) ∧ IsLeast {x | f x t = x} (l t)) ∧
      (Monotone g ∧ Monotone l) ∧
      ((∀ x, StrictMono (f x)) → StrictMono g ∧ StrictMono l) := by
  have h1 : ∀ t, IsGreatest {x | f x t = x} (sSup {x | x ≤ f x t}) ∧
      IsLeast {x | f x t = x} (sInf {x | f x t ≤ x}) := fun t =>
    (corollary_2_5_1_a (f := fun x => f x t)
      fun x y hxy => hf (show ((x, t) : α × τ) ≤ (y, t) from ⟨hxy, le_rfl⟩)).2
  obtain ⟨⟨hg, hl⟩, hs⟩ := (corollary_2_5_2_on (S := Set.univ) (D := Set.univ) completeness_univ
    Set.univ_nonempty (hf.monotoneOn _) (fun _ _ _ _ => trivial)).2 _ _
    (fun t _ => by simpa using (h1 t).1) (fun t _ => by simpa using (h1 t).2)
  exact ⟨_, _, fun t => rfl, fun t => rfl, h1, ⟨monotoneOn_univ.1 hg, monotoneOn_univ.1 hl⟩,
    fun h => ⟨strictMonoOn_univ.1 (hs fun x _ => (h x).strictMonoOn _).1,
      strictMonoOn_univ.1 (hs fun x _ => (h x).strictMonoOn _).2⟩⟩

end Topkis.Lattices
