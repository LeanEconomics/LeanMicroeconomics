/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.Preservation
import TopkisConvexGames.CoreGreedy

/-!
# Convex games and large cores

Topkis, *Supermodularity and Complementarity*, Theorem 5.2.6 (pp. 220-221).

* `convexGame_largeCore`: the core of a convex game is large.
* `theorem_5_2_6`: a cooperative game is convex exactly when its core is totally large.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι]

/-- The core of a convex game is large (Topkis, p. 220): below every acceptable payoff vector there
is a vector of the core. -/
theorem convexGame_largeCore [Fintype ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    LargeCoreOn f Finset.univ := by
  intro y hy
  let F : Finset ι → ℝ := fun S => f S - ∑ i ∈ S, y i
  have hne : ∀ S : Finset ι, (Finset.univ.filter fun U => S ⊆ U).Nonempty := fun S =>
    ⟨S, by simp⟩
  let g : Finset ι → ℝ := fun S => (Finset.univ.filter fun U => S ⊆ U).sup' (hne S) F
  have hle : ∀ S U, S ⊆ U → F U ≤ g S := fun S U hSU =>
    Finset.le_sup' F (Finset.mem_filter.2 ⟨Finset.mem_univ U, hSU⟩)
  have hatt : ∀ S, ∃ U, S ⊆ U ∧ g S = F U := fun S => by
    obtain ⟨U, hU, he⟩ := Finset.exists_mem_eq_sup' (hne S) F
    exact ⟨U, (Finset.mem_filter.1 hU).2, he⟩
  have hanti : ∀ S U, S ⊆ U → g U ≤ g S := fun S U hSU => by
    obtain ⟨V, hV, he⟩ := hatt U
    rw [he]
    exact hle S V (hSU.trans hV)
  have hF : ∀ S, F S ≤ 0 := fun S => sub_nonpos.2 (hy S (Finset.subset_univ S))
  have hsub : IsSublattice {p : Finset ι × Finset ι | p.2 ≤ p.1} :=
    ⟨fun _ hp _ hq => Finset.union_subset_union hp hq,
      fun _ hp _ hq => Finset.inter_subset_inter hp hq⟩
  have hsm : SupermodularOn (fun p : Finset ι × Finset ι => F p.1)
      {p : Finset ι × Finset ι | p.2 ≤ p.1} := by
    intro p _ q _
    change F p.1 + F q.1 ≤ F (p.1 ∪ q.1) + F (p.1 ∩ q.1)
    have h1 := convexGame_union_inter h p.1 q.1
    have h2 := Finset.sum_union_inter (s₁ := p.1) (s₂ := q.1) (f := y)
    simp only [F]
    linarith
  have hgc : IsConvexGame g := by
    constructor
    · obtain ⟨U, _, he⟩ := hatt ∅
      refine le_antisymm (he ▸ hF U) ?_
      have := hle ∅ ∅ subset_rfl
      simpa [F, h.empty] using this
    · have himg : Prod.snd '' {p : Finset ι × Finset ι | p.2 ≤ p.1} = Set.univ :=
        Set.eq_univ_of_forall fun S => ⟨(S, S), Finset.Subset.refl S, rfl⟩
      have := theorem_2_7_6_max hsub hsm (g := g) fun S _ => by
        obtain ⟨U, hU, he⟩ := hatt S
        refine ⟨⟨U, hU, he.symm⟩, ?_⟩
        rintro _ ⟨V, hV, rfl⟩
        exact hle S V hV
      rwa [himg] at this
  obtain ⟨z, hz⟩ := theorem_5_2_1_b hgc
  have hz0 : ∀ i, z i ≤ 0 := fun i => by
    have h1 := (core_bounds hz i).2
    have h2 := hanti _ _ (Finset.erase_subset i Finset.univ)
    linarith
  rw [mem_core] at hz
  have hzy : (fun i => y i + z i) ∈ core f := by
    rw [mem_core]
    simp only [Finset.sum_add_distrib]
    refine ⟨?_, fun S => ?_⟩
    · obtain ⟨U, hU, he⟩ := hatt Finset.univ
      rw [hz.1, he, Finset.univ_subset_iff.1 hU]
      simp only [F]
      ring
    · have h1 := hz.2 S
      have h2 := hle S S subset_rfl
      simp only [F] at h2
      linarith
  exact ⟨_, hzy, fun i _ => by linarith [hz0 i]⟩

/-- **Theorem 5.2.6**, necessity: the core of each subgame of a convex game is large. -/
theorem theorem_5_2_6_large [Finite ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    TotallyLargeCore f := by
  have := Fintype.ofFinite ι
  intro N y hy
  obtain ⟨z, hz, hzy⟩ := convexGame_largeCore (claim_5_2_subgame_convex h N)
    (fun i => if i ∈ N then y i else 0) fun S _ => by
      rw [Finset.sum_ite_mem]
      exact hy _ Finset.inter_subset_right
  refine ⟨z, mem_coreOn_of_mem_core_restrict h.empty hz, fun i hi => ?_⟩
  have := hzy i (Finset.mem_univ i)
  simpa [hi] using this

omit [DecidableEq ι] in
/-- Payoffs that are acceptable for a subgame can be extended to an acceptable payoff vector for all
the players. -/
theorem exists_acceptable_extension [Fintype ι] {f : Finset ι → ℝ}
    {N : Finset ι} {y : ι → ℝ} (hy : AcceptableOn f N y) :
    ∃ x : ι → ℝ, (∀ i ∈ N, x i = y i) ∧ AcceptableOn f Finset.univ x := by
  classical
  let M : ℝ := ∑ S : Finset ι, |f S|
  have hM : ∀ S, |f S| ≤ M := fun S =>
    Finset.single_le_sum (f := fun S : Finset ι => |f S|) (fun S _ => abs_nonneg _)
      (Finset.mem_univ S)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅)
  refine ⟨fun i => if i ∈ N then y i else 2 * M, fun i hi => by simp [hi], fun S _ => ?_⟩
  have h1 : ∑ i ∈ S, (if i ∈ N then y i else 2 * M) =
      ∑ i ∈ S ∩ N, y i + ((S \ N).card : ℝ) * (2 * M) := by
    rw [← Finset.sum_inter_add_sum_sdiff S N]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_inter.1 hi).2]
    · rw [Finset.sum_congr rfl fun i hi => (by simp [(Finset.mem_sdiff.1 hi).2] :
        (if i ∈ N then y i else 2 * M) = 2 * M), Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  have h2 := hy (S ∩ N) Finset.inter_subset_right
  by_cases hS : S ⊆ N
  · rw [Finset.inter_eq_left.2 hS] at h2 ⊢
    have : (0 : ℝ) ≤ ((S \ N).card : ℝ) * (2 * M) := by positivity
    linarith
  · have h3 : (1 : ℝ) ≤ ((S \ N).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (Finset.sdiff_nonempty.2 hS)
    have h4 : 2 * M ≤ ((S \ N).card : ℝ) * (2 * M) :=
      le_mul_of_one_le_left (by linarith) h3
    have h5 := (abs_le.1 (hM (S ∩ N))).1
    have h6 := (abs_le.1 (hM S)).2
    linarith

/-- **Theorem 5.2.6**, sufficiency: a game with `f ∅ = 0` and a totally large core is convex. -/
theorem theorem_5_2_6_convex [Finite ι] {f : Finset ι → ℝ} (h0 : f ∅ = 0)
    (h : TotallyLargeCore f) : IsConvexGame f := by
  have := Fintype.ofFinite ι
  refine ⟨h0, fun S _ T _ => ?_⟩
  change f S + f T ≤ f (S ∪ T) + f (S ∩ T)
  have h00 : AcceptableOn f ∅ 0 := fun S hS => by rw [Finset.subset_empty.1 hS, h0]; simp
  obtain ⟨x, -, hx⟩ := exists_acceptable_extension h00
  obtain ⟨y, hy, -⟩ := h (S ∩ T) x fun R _ => hx R (Finset.subset_univ R)
  obtain ⟨x', hx', hacc⟩ := exists_acceptable_extension hy.2
  obtain ⟨z, hz, hzx⟩ := h (S ∪ T) x' fun R _ => hacc R (Finset.subset_univ R)
  have h1 := hz.2 S Finset.subset_union_left
  have h2 := hz.2 T Finset.subset_union_right
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := z)
  have h4 : ∑ i ∈ S ∩ T, z i ≤ ∑ i ∈ S ∩ T, y i := Finset.sum_le_sum fun i hi => by
    rw [← hx' i hi]
    exact hzx i (Finset.mem_union_left T (Finset.mem_inter.1 hi).1)
  have h5 := hz.1
  have h6 := hy.1
  linarith

/-- **Theorem 5.2.6** (Topkis, p. 220): a cooperative game is a convex game if and only if it has a
totally large core. -/
theorem theorem_5_2_6 [Finite ι] {f : Finset ι → ℝ} (h : IsCooperativeGame f) :
    IsConvexGame f ↔ TotallyLargeCore f :=
  ⟨theorem_5_2_6_large, theorem_5_2_6_convex h.empty⟩

end Topkis.ConvexGames
