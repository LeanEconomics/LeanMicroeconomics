/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.ProductConditions
import TopkisMatchingFirm.MatchingMarket

/-!
# Complementarity in the matching model

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 98, 100 and 101-102: what the
hypotheses of the theorems on matchings say about pairs of variables.

* `claim_3_2_complementarity_iff`, `claim_3_2_complementarity_iff_strict`: `f x j` is (strictly)
  supermodular in `(x, j)` exactly when the qualities of each two types of workers, and the quality
  of each type and the index of the firm, are complements.
* `claim_3_2_hypotheses_iff`: the remark before Theorem 3.2.4.
* `claim_3_2_operational_complementarity_iff`: the same for `g z x j`, with the operational
  decisions `z` in a product set that does not depend on `(x, j)`. The book states the equivalence
  (p. 102) for a general sublattice; there it fails, see
  `claim_3_2_operational_complementarity_printed_false`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- A function that is supermodular in `(x, t)` is supermodular in `x`. -/
theorem complementarity_section_left {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} (h : SupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T)) {t : τ}
    (ht : t ∈ T) : SupermodularOn (fun x => f x t) A := fun x hx y hy => by
  simpa using @h (x, t) ⟨hx, ht⟩ (y, t) ⟨hy, ht⟩

/-- A function that is supermodular in `(x, t)` is supermodular in `t`. -/
theorem complementarity_section_right {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} (h : SupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T)) {x : α}
    (hx : x ∈ A) : SupermodularOn (fun t => f x t) T := fun s hs t ht => by
  simpa using @h (x, s) ⟨hx, hs⟩ (x, t) ⟨hx, ht⟩

/-- A function that is strictly supermodular in `(x, t)` is strictly supermodular in `x`. -/
theorem complementarity_section_left_strict {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} (h : StrictSupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T))
    {t : τ} (ht : t ∈ T) : StrictSupermodularOn (fun x => f x t) A := fun x hx y hy h1 h2 => by
  simpa using @h (x, t) ⟨hx, ht⟩ (y, t) ⟨hy, ht⟩ (fun e => h1 e.1) fun e => h2 e.1

/-- Increasing differences in a vector `x` and `t` are increasing differences of each component of
`x` with `t`. -/
theorem complementarity_diff_iff {ι τ : Type*} [Finite ι] [DecidableEq ι] {Y : ι → Type*}
    [∀ i, Preorder (Y i)] [Preorder τ] {f : (∀ i, Y i) → τ → ℝ} {A : ∀ i, Set (Y i)} {T : Set τ} :
    IncreasingDiffOn f (Set.univ.pi A ×ˢ T) ↔ ∀ i, ∀ x ∈ Set.univ.pi A,
      IncreasingDiffOn (fun a t => f (Function.update x i a) t) (A i ×ˢ T) := by
  constructor
  · intro h i x hx a b s t hab hst h1 h2 h3 h4
    exact h (Function.update_mono hab) hst ⟨update_mem_box hx h1.1, h1.2⟩
      ⟨update_mem_box hx h2.1, h2.2⟩ ⟨update_mem_box hx h3.1, h3.2⟩
      ⟨update_mem_box hx h4.1, h4.2⟩
  · intro h x y s t hxy hst h1 h2 h3 _
    exact conditions_monotoneOn_box (g := fun z => f z t - f z s)
      (fun i z hz a ha a' ha' haa =>
        h i z hz haa hst ⟨ha, h1.2⟩ ⟨ha', h1.2⟩ ⟨ha, h3.2⟩ ⟨ha', h3.2⟩) h1.1 h2.1 hxy

/-- Strictly increasing differences in a vector `x` and `t` are strictly increasing differences of
each component of `x` with `t`. -/
theorem complementarity_diff_iff_strict {ι τ : Type*} [Finite ι] [DecidableEq ι] {Y : ι → Type*}
    [∀ i, PartialOrder (Y i)] [PartialOrder τ] {f : (∀ i, Y i) → τ → ℝ} {A : ∀ i, Set (Y i)}
    {T : Set τ} : StrictIncreasingDiffOn f (Set.univ.pi A ×ˢ T) ↔ ∀ i, ∀ x ∈ Set.univ.pi A,
      StrictIncreasingDiffOn (fun a t => f (Function.update x i a) t) (A i ×ˢ T) := by
  constructor
  · intro h i x hx a b s t hab hst h1 h2 h3 h4
    exact h (Function.update_strictMono hab) hst ⟨update_mem_box hx h1.1, h1.2⟩
      ⟨update_mem_box hx h2.1, h2.2⟩ ⟨update_mem_box hx h3.1, h3.2⟩
      ⟨update_mem_box hx h4.1, h4.2⟩
  · intro h x y s t hxy hst h1 h2 h3 _
    have hw := complementarity_diff_iff.2 fun i x hx => (h i x hx).increasingDiffOn
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
    have hz : Function.update x i (y i) ∈ Set.univ.pi A :=
      update_mem_box h1.1 (h2.1 i (Set.mem_univ i))
    have h4 := h i x h1.1 hi hst ⟨h1.1 i (Set.mem_univ i), h1.2⟩
      ⟨h2.1 i (Set.mem_univ i), h1.2⟩ ⟨h1.1 i (Set.mem_univ i), h3.2⟩
      ⟨h2.1 i (Set.mem_univ i), h3.2⟩
    have h5 := hw (update_le_iff.2 ⟨le_rfl, fun k _ => hle k⟩) hst.le ⟨hz, h1.2⟩
      ⟨h2.1, h1.2⟩ ⟨hz, h3.2⟩ ⟨h2.1, h3.2⟩
    simp only [Function.update_eq_self] at h4
    exact h4.trans_le h5

/-- The key hypothesis (Topkis, p. 98): `f x j` is supermodular in `(x, j)` on
`(×ᵢ Xᵢ) × {1, …, m}` exactly when it has increasing differences in the qualities of each pair of
distinct types of workers, and in the quality of each type and the index `j` of the firm. -/
theorem claim_3_2_complementarity_iff {ι : Type*} [Finite ι] [DecidableEq ι] {m : ℕ}
    {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ} :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) ↔
      (∀ j, IncreasingDiffPiOn (fun x => f x j) (qualityBox X)) ∧
        ∀ i, ∀ x ∈ qualityBox X, IncreasingDiffOn (fun a j => f (Function.update x i a) j)
          ({z | z ∈ X i} ×ˢ Set.univ) := by
  constructor
  · intro h
    exact ⟨fun j => theorem_2_6_1 (complementarity_section_left h (Set.mem_univ j)),
      complementarity_diff_iff.1 (theorem_2_6_1_prod h)⟩
  · rintro ⟨h1, h2⟩
    exact theorem_2_6_2_prod (qualityBox_isSublattice X)
      ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (complementarity_diff_iff.2 h2)
      (fun j _ => corollary_2_6_1_box.2 (h1 j))
      fun x _ => (strictSupermodularOn_of_linearOrder _ _).supermodularOn

/-- The strict version of the key hypothesis, as used in Theorem 3.2.5. -/
theorem claim_3_2_complementarity_iff_strict {ι : Type*} [Finite ι] [DecidableEq ι] {m : ℕ}
    {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ} :
    StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) ↔
      (∀ j, StrictIncreasingDiffPiOn (fun x => f x j) (qualityBox X)) ∧
        ∀ i, ∀ x ∈ qualityBox X, StrictIncreasingDiffOn (fun a j => f (Function.update x i a) j)
          ({z | z ∈ X i} ×ˢ Set.univ) := by
  constructor
  · intro h
    exact ⟨fun j => theorem_2_6_1_strict (complementarity_section_left_strict h (Set.mem_univ j)),
      complementarity_diff_iff_strict.1 (theorem_2_6_1_prod_strict h)⟩
  · rintro ⟨h1, h2⟩
    exact theorem_2_6_2_prod_strict (qualityBox_isSublattice X)
      ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (complementarity_diff_iff_strict.2 h2)
      (fun j _ => corollary_2_6_1_box_strict.2 (h1 j))
      fun x _ => strictSupermodularOn_of_linearOrder _ _

/-- The remark before Theorem 3.2.4 (Topkis, p. 100): `f x j` is supermodular in `(x, j)` and
strictly supermodular in `x` exactly when it has increasing differences in `(x, j)` and is strictly
supermodular in `x`. -/
theorem claim_3_2_hypotheses_iff {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} :
    (SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) ∧
        ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) ↔
      IncreasingDiffOn f (qualityBox X ×ˢ Set.univ) ∧
        ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X) :=
  and_congr_left fun hs => ⟨theorem_2_6_1_prod, fun h =>
    theorem_2_6_2_prod (qualityBox_isSublattice X)
      ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ h (fun j _ => (hs j).supermodularOn)
      fun _ _ => (strictSupermodularOn_of_linearOrder _ _).supermodularOn⟩

/-- The key hypothesis of Theorem 3.2.6 (Topkis, pp. 101-102) when the operational decision `z`
ranges over a product set `×ₖ Cₖ` that does not depend on `(x, j)`: `g z x j` is supermodular in
`(z, x, j)` exactly when each pair of components of `(z, x, j)` has increasing differences. -/
theorem claim_3_2_operational_complementarity_iff {ι κ : Type*} [Finite ι] [Finite κ]
    [DecidableEq ι] [DecidableEq κ] {m : ℕ} {X : ι → Multiset ℝ} {C : κ → Set ℝ}
    {g : (κ → ℝ) → (ι → ℝ) → Fin m → ℝ} :
    SupermodularOn (fun p : (κ → ℝ) × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
        (Set.univ.pi C ×ˢ (qualityBox X ×ˢ Set.univ)) ↔
      (∀ x ∈ qualityBox X, ∀ j, IncreasingDiffPiOn (fun z => g z x j) (Set.univ.pi C)) ∧
      (∀ z ∈ Set.univ.pi C, ∀ j, IncreasingDiffPiOn (fun x => g z x j) (qualityBox X)) ∧
      (∀ k i, ∀ z ∈ Set.univ.pi C, ∀ x ∈ qualityBox X, ∀ j, IncreasingDiffOn
        (fun a b => g (Function.update z k a) (Function.update x i b) j)
        (C k ×ˢ {b | b ∈ X i})) ∧
      (∀ k, ∀ z ∈ Set.univ.pi C, ∀ x ∈ qualityBox X, IncreasingDiffOn
        (fun a j => g (Function.update z k a) x j) (C k ×ˢ Set.univ)) ∧
      ∀ i, ∀ z ∈ Set.univ.pi C, ∀ x ∈ qualityBox X, IncreasingDiffOn
        (fun b j => g z (Function.update x i b) j) ({b | b ∈ X i} ×ˢ Set.univ) := by
  constructor
  · intro h
    have h1 := theorem_2_6_1_prod (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2) h
    have h2 : ∀ z ∈ Set.univ.pi C, _ := fun z hz => claim_3_2_complementarity_iff.1
      (complementarity_section_right (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2) h hz)
    refine ⟨fun x hx j => theorem_2_6_1 (complementarity_section_left
      (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2) h (t := (x, j)) ⟨hx, trivial⟩),
      fun z hz => (h2 z hz).1, fun k i z hz x hx j => ?_, fun k => ?_,
      fun i z hz => (h2 z hz).2 i⟩
    · have h3 : IncreasingDiffOn (fun z x => g z x j) (Set.univ.pi C ×ˢ qualityBox X) := fun
        z z' x x' hz hx h3 h4 h5 h6 => h1 hz (Prod.mk_le_mk.2 ⟨hx, le_rfl⟩)
        ⟨h3.1, h3.2, trivial⟩ ⟨h4.1, h4.2, trivial⟩ ⟨h5.1, h5.2, trivial⟩ ⟨h6.1, h6.2, trivial⟩
      exact conditions_increasingDiff_box_iff.1 h3 k i z hz x hx
    · intro z hz x hx
      have h3 : IncreasingDiffOn (fun z j => g z x j) (Set.univ.pi C ×ˢ Set.univ) := fun
        z z' s t hz hst h3 h4 h5 h6 => h1 hz (Prod.mk_le_mk.2 ⟨le_rfl, hst⟩)
        ⟨h3.1, hx, trivial⟩ ⟨h4.1, hx, trivial⟩ ⟨h5.1, hx, trivial⟩ ⟨h6.1, hx, trivial⟩
      exact complementarity_diff_iff.1 h3 k z hz
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine theorem_2_6_2_prod (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2)
      ⟨fun x hx y hy i hi => ?_, fun x hx y hy i hi => ?_⟩ ?_ ?_
      (fun p hp => corollary_2_6_1_box.2 (h1 p.1 hp.1 p.2))
      fun z hz => claim_3_2_complementarity_iff.2 ⟨h2 z hz, fun i => h5 i z hz⟩
    · rcases le_total (x i) (y i) with h | h
      · simpa [h] using hy i hi
      · simpa [h] using hx i hi
    · rcases le_total (x i) (y i) with h | h
      · simpa [h] using hx i hi
      · simpa [h] using hy i hi
    · have h := qualityBox_isSublattice X
      exact ⟨fun p hp q hq => ⟨h.supClosed hp.1 hq.1, trivial⟩,
        fun p hp q hq => ⟨h.infClosed hp.1 hq.1, trivial⟩⟩
    · rintro z z' ⟨x, s⟩ ⟨x', t⟩ hz hp h6 h7 h8 -
      have h9 : IncreasingDiffOn (fun z x => g z x s) (Set.univ.pi C ×ˢ qualityBox X) :=
        conditions_increasingDiff_box_iff.2 fun k i z hz x hx => h3 k i z hz x hx s
      have h10 : IncreasingDiffOn (fun z j => g z x' j) (Set.univ.pi C ×ˢ Set.univ) :=
        complementarity_diff_iff.2 fun k z hz => h4 k z hz x' h8.2.1
      have h9 := h9 hz (Prod.mk_le_mk.1 hp).1
        ⟨h6.1, h6.2.1⟩ ⟨h7.1, h6.2.1⟩ ⟨h6.1, h8.2.1⟩ ⟨h7.1, h8.2.1⟩
      have h10 := h10 hz (Prod.mk_le_mk.1 hp).2
        ⟨h6.1, trivial⟩ ⟨h7.1, trivial⟩ ⟨h6.1, trivial⟩ ⟨h7.1, trivial⟩
      dsimp only at h9 h10 ⊢
      linarith

end Topkis.MatchingFirm
