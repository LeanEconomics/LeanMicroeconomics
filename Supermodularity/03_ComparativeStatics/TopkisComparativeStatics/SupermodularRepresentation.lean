/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSolutions
import TopkisSupermodularFunctions.Extensions
import TopkisSupermodularFunctions.Preservation

/-!
# Increasing sets as sets of maximizers of a supermodular function

Topkis, *Supermodularity and Complementarity*, Section 2.8.2, pp. 85-86: Theorem 2.8.9 and
Corollaries 2.8.4 and 2.8.5. Any increasing collection of nonempty compact subsets `S t` of `ℝⁿ`,
with `t` in a chain, is the collection of sets of maximizers of one function that is supermodular
in `(x, t)`. The function is minus the distance `∑ᵢ |xᵢ - zᵢ|` from `x` to `S t`. Closed sets are
enough.

The induced set order of the book is an order on nonempty sets, so "`S t` is increasing" includes
that each `S t` is nonempty; here this is an explicit hypothesis.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- **Theorem 2.8.9 for closed sets** (Topkis, p. 85): if `T` is a chain and the sets `S t` in `ℝⁿ`
are nonempty, closed and increasing in `t`, then there is a function `f x t`, supermodular on
`ℝⁿ × T`, whose set of maximizers over `ℝⁿ` at `t` is `S t`. -/
theorem theorem_2_8_9_closed {ι τ : Type*} [Finite ι] [LinearOrder τ] {S : τ → Set (ι → ℝ)}
    (hS : IncreasingCorrOn S Set.univ) (hne : ∀ t, (S t).Nonempty) (hc : ∀ t, IsClosed (S t)) :
    ∃ f : (ι → ℝ) → τ → ℝ, SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) Set.univ ∧
      ∀ t, argmaxOn (fun x => f x t) Set.univ = S t := by
  have := Fintype.ofFinite ι
  let P : Set ((ι → ℝ) × (ι → ℝ) × τ) := {q | q.1 ∈ S q.2.2}
  let F : (ι → ℝ) × (ι → ℝ) × τ → ℝ := fun q => -l1Dist q.1 q.2.1
  have hP : IsSublattice P := by
    have h := theorem_2_4_5_b (hS.mono (Set.subset_univ {t | (S t).Nonempty}))
    exact ⟨fun a ha b hb => h.supClosed (a := (a.1, a.2.2)) ha (b := (b.1, b.2.2)) hb,
      fun a ha b hb => h.infClosed (a := (a.1, a.2.2)) ha (b := (b.1, b.2.2)) hb⟩
  have hF : SupermodularOn F P := fun a _ b _ =>
    extension_l1_supermodular (x := (a.1, a.2.1)) (Set.mem_univ _) (y := (b.1, b.2.1))
      (Set.mem_univ _)
  have hproj : Prod.snd '' P = Set.univ := Set.eq_univ_of_forall fun q => by
    obtain ⟨z, hz⟩ := hne q.2
    exact ⟨(z, q), hz, rfl⟩
  have hle0 : ∀ x z : ι → ℝ, -l1Dist x z ≤ 0 := fun x z =>
    neg_nonpos.2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hbdd : ∀ q, BddAbove ((fun z => F (z, q)) '' sectionAt P q) := fun q =>
    ⟨0, by
      rintro _ ⟨z, -, rfl⟩
      exact hle0 _ _⟩
  have hsm := theorem_2_7_6 hP hF fun q _ => hbdd q
  rw [hproj] at hsm
  have hnonpos : ∀ q, partialSup F P q ≤ 0 := fun q => by
    obtain ⟨z, hz⟩ := hne q.2
    refine csSup_le ⟨_, z, hz, rfl⟩ ?_
    rintro _ ⟨z, -, rfl⟩
    exact hle0 _ _
  have hzero : ∀ t, ∀ x ∈ S t, partialSup F P (x, t) = 0 := fun t x hx =>
    (hnonpos _).antisymm (le_csSup (hbdd _) ⟨x, hx, by simp [F, l1Dist_self]⟩)
  have hneg : ∀ t, ∀ x ∉ S t, partialSup F P (x, t) < 0 := by
    intro t x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hc t).isOpen_compl x hx
    obtain ⟨z, hz⟩ := hne t
    have h1 : partialSup F P (x, t) ≤ -ε := csSup_le ⟨_, z, hz, rfl⟩ (by
      rintro _ ⟨v, hv, rfl⟩
      have h2 : ε ≤ dist v x := not_lt.1 fun h2 => hball h2 hv
      have h3 := dist_le_l1Dist v x
      change -l1Dist v x ≤ -ε
      linarith)
    linarith
  refine ⟨fun x t => partialSup F P (x, t), hsm, fun t => Set.ext fun x => ⟨fun hx => ?_,
    fun hx => ⟨Set.mem_univ _, fun y _ => ?_⟩⟩⟩
  · by_contra hxS
    obtain ⟨z, hz⟩ := hne t
    have h1 := hx.2 z (Set.mem_univ _)
    dsimp only at h1
    rw [hzero t z hz] at h1
    exact h1.not_gt (hneg t x hxS)
  · dsimp only
    rw [hzero t x hx]
    exact hnonpos _

/-- **Theorem 2.8.9** (Topkis, p. 85): if `T` is a chain and the sets `S t` in `ℝⁿ` are nonempty,
compact and increasing in `t`, then there is a function `f x t`, supermodular on `ℝⁿ × T`, whose
set of maximizers over `ℝⁿ` at `t` is `S t`. -/
theorem theorem_2_8_9 {ι τ : Type*} [Finite ι] [LinearOrder τ] {S : τ → Set (ι → ℝ)}
    (hne : ∀ t, (S t).Nonempty) (hc : ∀ t, IsCompact (S t)) (hS : IncreasingCorrOn S Set.univ) :
    ∃ f : (ι → ℝ) → τ → ℝ, SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) Set.univ ∧
      ∀ t, argmaxOn (fun x => f x t) Set.univ = S t :=
  theorem_2_8_9_closed hS hne fun t => (hc t).isClosed

/-- The maximizers over the whole space are the maximizers on a set that contains them, if there are
any. -/
theorem representation_argmax_subset {α β : Type*} [Preorder β] {F : α → β} {S : Set α}
    (h : argmaxOn F Set.univ ⊆ S) (hne : (argmaxOn F Set.univ).Nonempty) :
    argmaxOn F S = argmaxOn F Set.univ := by
  obtain ⟨a, ha⟩ := hne
  exact Set.ext fun x => ⟨fun hx => ⟨Set.mem_univ _, fun y hy =>
    (ha.2 y hy).trans (hx.2 a (h ha))⟩, fun hx => ⟨h hx, fun y _ => hx.2 y (Set.mem_univ _)⟩⟩

/-- The maximizers of an upper semicontinuous function on a nonempty compact set form a nonempty
compact set. -/
theorem representation_argmax_compact {α : Type*} [TopologicalSpace α] {g : α → ℝ} {S : Set α}
    (hne : S.Nonempty) (hc : IsCompact S) (hg : UpperSemicontinuousOn g S) :
    (argmaxOn g S).Nonempty ∧ IsCompact (argmaxOn g S) := by
  obtain ⟨x, hx, hmax⟩ := hg.exists_isMaxOn hne hc
  have heq : argmaxOn g S = S ∩ g ⁻¹' Set.Ici (g x) := Set.ext fun y =>
    ⟨fun hy => ⟨hy.1, hy.2 x hx⟩, fun hy => ⟨hy.1, fun z hz => (hmax hz).trans hy.2⟩⟩
  refine ⟨⟨x, hx, fun z hz => hmax hz⟩, ?_⟩
  obtain ⟨u, hu, he⟩ := (upperSemicontinuousOn_iff_preimage_Ici.1 hg) (g x)
  rw [heq, he]
  exact hc.inter_right hu

/-- **Corollary 2.8.4** (Topkis, p. 86). Let `T` be a chain, `S t` a nonempty compact subset of `ℝⁿ`
and `g x t` upper semicontinuous in `x` for each `t`. If the sets of maximizers of `g x t` on `S t`
are increasing in `t`, then there is a function `f x t`, supermodular on `ℝⁿ × T`, whose maximizers
on `S t` and on `ℝⁿ` are both the maximizers of `g x t` on `S t`. -/
theorem corollary_2_8_4 {ι τ : Type*} [Finite ι] [LinearOrder τ] {S : τ → Set (ι → ℝ)}
    {g : (ι → ℝ) → τ → ℝ} (hne : ∀ t, (S t).Nonempty) (hc : ∀ t, IsCompact (S t))
    (hg : ∀ t, UpperSemicontinuousOn (fun x => g x t) (S t))
    (hinc : IncreasingCorrOn (fun t => argmaxOn (fun x => g x t) (S t)) Set.univ) :
    ∃ f : (ι → ℝ) → τ → ℝ, SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) Set.univ ∧
      ∀ t, argmaxOn (fun x => f x t) (S t) = argmaxOn (fun x => f x t) Set.univ ∧
        argmaxOn (fun x => f x t) Set.univ = argmaxOn (fun x => g x t) (S t) := by
  have h1 := fun t => representation_argmax_compact (hne t) (hc t) (hg t)
  obtain ⟨f, hf, hfS⟩ := theorem_2_8_9 (fun t => (h1 t).1) (fun t => (h1 t).2) hinc
  refine ⟨f, hf, fun t => ⟨representation_argmax_subset ?_ ?_, hfS t⟩⟩
  · rw [hfS t]
    exact fun x hx => hx.1
  · rw [hfS t]
    exact (h1 t).1

/-- **Corollary 2.8.5** (Topkis, p. 86). Let `T` be a chain, `S t` a nonempty compact subset of `ℝⁿ`
increasing in `t`, and `g x t` upper semicontinuous and quasisupermodular in `x` for each `t`, with
the single crossing property in `(x, t)`. Then there is a function `f x t`, supermodular on
`ℝⁿ × T`, whose maximizers on `S t` and on `ℝⁿ` are both the maximizers of `g x t` on `S t`. The
conditions on `g` are needed only on a set `X` that contains the sets `S t`; the book has
`X = ℝⁿ`. -/
theorem corollary_2_8_5 {ι τ : Type*} [Finite ι] [LinearOrder τ] {S : τ → Set (ι → ℝ)}
    {g : (ι → ℝ) → τ → ℝ} {X : Set (ι → ℝ)} (hX : ∀ t, S t ⊆ X) (hne : ∀ t, (S t).Nonempty)
    (hc : ∀ t, IsCompact (S t)) (hS : IncreasingCorrOn S Set.univ)
    (hg : ∀ t, UpperSemicontinuousOn (fun x => g x t) (S t))
    (hq : ∀ t, QuasisupermodularOn (fun x => g x t) X)
    (hd : SingleCrossingOn g (X ×ˢ Set.univ)) :
    ∃ f : (ι → ℝ) → τ → ℝ, SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) Set.univ ∧
      ∀ t, argmaxOn (fun x => f x t) (S t) = argmaxOn (fun x => f x t) Set.univ ∧
        argmaxOn (fun x => f x t) Set.univ = argmaxOn (fun x => g x t) (S t) :=
  corollary_2_8_4 hne hc hg (problems_increasing_solvable_iff.1
    (theorem_2_8_6 hS (fun t _ => hX t) (fun t _ => hq t) hd))

end Topkis.ComparativeStatics
