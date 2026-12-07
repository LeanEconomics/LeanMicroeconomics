/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.Pareto
import SocialChoiceEfficiency.SinglePeakedDomain
import Mathlib.Topology.Compactness.Compact

/-!
# Efficient states on compact menus

Kreps I, Proposition 8.8(b), pp. 175–176. The proof follows the book's finite
sequence of compact maximizing menus. The one-preference compactness argument
adapts Chapter 1's `CompactChoice` proof at commit 1d3b13b.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*} [TopologicalSpace X]

/-- Closed upper contours suffice for attainment on compact nonempty menus. -/
theorem compact_best_nonempty {r : X → X → Prop} (hr : Rational r)
    (hc : ∀ y, IsClosed {x | r x y}) {A : Set X}
    (hA : IsCompact A) (hne : A.Nonempty) : (PrefChoice r A).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := hne
  have hfinite (s : Finset A) : (A ∩ ⋂ i ∈ s, {x | r x i.val}).Nonempty := by
    let B : Set X := insert a (Subtype.val '' (s : Set A))
    have hB : B.Finite := (s.finite_toSet.image Subtype.val).insert a
    obtain ⟨x, hx, hmax⟩ := rational_best_finite hr hB ⟨a, Set.mem_insert a _⟩
    refine ⟨x, ?_, ?_⟩
    · rcases hx with rfl | ⟨i, -, rfl⟩
      · exact ha
      · exact i.property
    · simp only [Set.mem_iInter]
      intro i hi
      exact hmax i.val (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨x, hx, hmax⟩ := hA.inter_iInter_nonempty
    (fun i : A => {x | r x i.val}) (fun i => hc i.val) hfinite
  exact ⟨x, hx, fun y hy => Set.mem_iInter.mp hmax ⟨y, hy⟩⟩

/-- The best alternatives form a compact set when upper contours are closed. -/
theorem compact_best_isCompact {r : X → X → Prop}
    (hc : ∀ y, IsClosed {x | r x y}) {A : Set X} (hA : IsCompact A) :
    IsCompact (PrefChoice r A) := by
  have he : PrefChoice r A = A ∩ ⋂ y ∈ A, {x | r x y} := by
    ext x
    simp [PrefChoice]
  rw [he]
  exact hA.inter_right (isClosed_iInter fun y => isClosed_iInter fun _ => hc y)

/-- Successively maximize over finitely many households, retaining all ties at each step. -/
theorem compact_sequential_selection {p : H → X → X → Prop}
    (hr : ∀ h, Rational (p h)) (hc : ∀ h y, IsClosed {x | p h x y})
    {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) (s : Finset H) :
    ∃ B : Set X, IsCompact B ∧ B.Nonempty ∧ B ⊆ A ∧
      ∀ x ∈ B, ∀ y ∈ A, (∀ h ∈ s, p h y x) → y ∈ B ∧ ∀ h ∈ s, p h x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, hA, hne, Set.Subset.rfl, fun _ _ _ hy _ => ⟨hy, by simp⟩⟩
  | @insert h s hnot ih =>
    obtain ⟨B, hBc, hBn, hBA, hB⟩ := ih
    refine ⟨PrefChoice (p h) B, compact_best_isCompact (hc h) hBc,
      compact_best_nonempty (hr h) (hc h) hBc hBn, fun x hx => hBA hx.1, ?_⟩
    intro x hx y hy hdom
    obtain ⟨hyB, hreverse⟩ := hB x hx.1 y hy (fun i hi => hdom i (by simp [hi]))
    have hyh : p h y x := hdom h (by simp)
    refine ⟨⟨hyB, fun z hz => (hr h).2 y x z hyh (hx.2 z hz)⟩, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hx.2 y hyB
    · exact hreverse i hi

/-- **Proposition 8.8(b)**, compact nonempty menus have efficient states under closed contours. -/
theorem proposition_8_8_compact [Finite H] {p : H → X → X → Prop}
    (hr : ∀ h, Rational (p h)) (hc : ∀ h y, IsClosed {x | p h x y})
    {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) : (ParetoFrontier p A).Nonempty := by
  let := Fintype.ofFinite H
  obtain ⟨B, -, ⟨x, hx⟩, hBA, hB⟩ := compact_sequential_selection hr hc hA hne Finset.univ
  refine ⟨x, hBA hx, fun y hy hdom => ?_⟩
  have hreverse := (hB x hx y hy (fun h _ => hdom.1 h)).2
  obtain ⟨i, hi⟩ := hdom.2
  exact hi.2 (hreverse i (Finset.mem_univ _))

omit [TopologicalSpace X] in
/-- The missing nonemptiness assumption cannot be dropped, even for finite compact menus. -/
theorem empty_pareto_frontier (p : H → X → X → Prop) : ParetoFrontier p ∅ = ∅ := by
  ext x
  simp [ParetoFrontier, ParetoEfficient]

end Kreps.SocialChoiceEfficiency
