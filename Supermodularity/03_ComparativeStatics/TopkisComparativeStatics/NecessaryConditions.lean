/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSolutions
import TopkisSupermodularFunctions.MaximizerConverses
import TopkisSupermodularFunctions.OrdinalGeneralizations

/-!
# Necessary conditions for increasing optimal solutions

Topkis, *Supermodularity and Complementarity*, Section 2.8.2, pp. 83-91.

* Theorem 2.8.8: a function on a sublattice of `ℝⁿ` is supermodular if, on each sublattice, any two
  price vectors admit monotone optimal solutions.
* Theorems 2.8.10 and 2.8.11: the converses of Theorem 2.8.1, by linear perturbations.
* Theorems 2.8.13 and 2.8.14 (Milgrom and Shannon): the ordinal conditions of Theorem 2.8.6 are
  necessary.

The theorems on selections use `HasIncreasingSelectionOn`. Each has a version (`_solutions`) for
increasing sets of optimal solutions, and a characterization (`_iff`) that includes the
corresponding sufficient condition. In Theorem 2.8.8 the set `T` of the book is `ℝⁿ`.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Increasing selections on two parameters -/

/-- The correspondence `M` has an **increasing selection** on the set `D` of parameters
(Topkis, p. 35). -/
def HasIncreasingSelectionOn {α τ : Type*} [Preorder α] [Preorder τ] (M : τ → Set α) (D : Set τ) :
    Prop :=
  ∃ x : τ → α, IsSelectionOn x M D ∧ MonotoneOn x D

/-- An increasing selection on two parameters `s < t` is a pair of ordered points. -/
theorem necessary_selection_pair_iff {α τ : Type*} [Preorder α] [PartialOrder τ] {M : τ → Set α}
    {s t : τ} (hst : s < t) :
    HasIncreasingSelectionOn M {s, t} ↔ ∃ a ∈ M s, ∃ b ∈ M t, a ≤ b := by
  classical
  constructor
  · rintro ⟨x, hx, hm⟩
    exact ⟨x s, hx s (Or.inl rfl), x t, hx t (Or.inr rfl), hm (Or.inl rfl) (Or.inr rfl) hst.le⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨fun r => if r = s then a else b, ?_, ?_⟩
    · rintro r (rfl | rfl)
      · simpa using ha
      · simpa [hst.ne'] using hb
    · rintro r (rfl | rfl) q (rfl | rfl) hrq
      · exact le_rfl
      · simpa [hst.ne'] using hab
      · exact absurd hrq hst.not_ge
      · exact le_rfl

/-- **Increasing optimal selections are weaker than increasing sets of optimal solutions**
(Topkis, p. 84): if `M` is increasing on two parameters at which its values are nonempty, then it
has an increasing selection on them. -/
theorem claim_2_8_selection_of_solutions {α τ : Type*} [Lattice α] [PartialOrder τ]
    {M : τ → Set α} {s t : τ} (h : IncreasingCorrOn M {s, t}) (hs : (M s).Nonempty)
    (ht : (M t).Nonempty) : HasIncreasingSelectionOn M {s, t} := by
  classical
  have key : ∀ q r : τ, q < r → IncreasingCorrOn M {q, r} → (M q).Nonempty → (M r).Nonempty →
      HasIncreasingSelectionOn M {q, r} := by
    rintro q r hqr h ⟨a, ha⟩ ⟨b, hb⟩
    exact (necessary_selection_pair_iff hqr).2
      ⟨a ⊓ b, (h (Or.inl rfl) (Or.inr rfl) hqr.le ha hb).1, b, hb, inf_le_right⟩
  by_cases h1 : s ≤ t
  · rcases h1.eq_or_lt with rfl | h1
    · obtain ⟨a, ha⟩ := hs
      refine ⟨fun _ => a, ?_, fun _ _ _ _ _ => le_rfl⟩
      rintro r (rfl | rfl) <;> exact ha
    · exact key s t h1 h hs ht
  by_cases h2 : t ≤ s
  · rw [Set.pair_comm] at h ⊢
    exact key t s (h2.lt_of_not_ge h1) h ht hs
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have hne : t ≠ s := fun e => h1 e.ge
  refine ⟨fun r => if r = s then a else b, ?_, ?_⟩
  · rintro r (rfl | rfl)
    · simpa using ha
    · simpa [hne] using hb
  · rintro r (rfl | rfl) q (rfl | rfl) hrq
    exacts [le_rfl, absurd hrq h1, absurd hrq h2, le_rfl]

/-! ### Two-point sublattices -/

/-- Two ordered points form a sublattice. -/
theorem necessary_pair_isSublattice {α : Type*} [Lattice α] {x y : α} (h : x ≤ y) :
    IsSublattice ({x, y} : Set α) := by
  constructor
  · rintro a (rfl | rfl) b (rfl | rfl) <;> simp [h]
  · rintro a (rfl | rfl) b (rfl | rfl) <;> simp [h]

/-- The pairs `{x, x ⊓ y}` and `{y, x ⊔ y}` are ordered. -/
theorem necessary_pairs_inducedLE {α : Type*} [Lattice α] (x y : α) :
    InducedLE ({x, x ⊓ y} : Set α) {y, x ⊔ y} := by
  have h : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  rintro a (rfl | rfl) b (rfl | rfl)
  · exact ⟨Or.inr rfl, Or.inr rfl⟩
  · exact ⟨Or.inl (inf_eq_left.2 le_sup_left), Or.inr (sup_eq_right.2 le_sup_left)⟩
  · exact ⟨Or.inr (inf_eq_left.2 inf_le_right), Or.inl (sup_eq_right.2 inf_le_right)⟩
  · exact ⟨Or.inr (inf_eq_left.2 h), Or.inr (sup_eq_right.2 h)⟩

/-- The maximizers on two points, when the first is strictly better. -/
theorem necessary_argmax_pair {α β : Type*} [Preorder β] {F : α → β} {x y : α} (h : F y < F x) :
    argmaxOn F {x, y} = {x} := by
  ext z
  constructor
  · rintro ⟨rfl | rfl, hz⟩
    · rfl
    · exact absurd (hz x (Or.inl rfl)) h.not_ge
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro v (rfl | rfl)
    exacts [le_rfl, h.le]

/-! ### Theorem 2.8.8 -/

/-- **Theorem 2.8.8** (Topkis, p. 84). Let `f` be a real function on a sublattice `X` of `ℝⁿ`. If
for each sublattice `X'` of `X`, and any two distinct vectors `s` and `t` at which `f x + s · x` and
`f x + t · x` have maximizers on `X'`, there is an increasing selection on `{s, t}` from the sets of
maximizers, then `f` is supermodular on `X`. The book writes `T` for the set of vectors `t`. -/
theorem theorem_2_8_8 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ X' ⊆ X, IsSublattice X' → ∀ s t : ι → ℝ, s ≠ t →
      (argmaxOn (fun x => f x + ∑ i, s i * x i) X').Nonempty →
      (argmaxOn (fun x => f x + ∑ i, t i * x i) X').Nonempty →
      HasIncreasingSelectionOn (fun p : ι → ℝ => argmaxOn (fun x => f x + ∑ i, p i * x i) X')
        {s, t}) :
    SupermodularOn f X := by
  classical
  by_contra hf
  obtain ⟨x, -, y, -, hxy, hyx, hsub, t, ht⟩ := theorem_2_7_3_moreover hX hf
  obtain ⟨i, hi⟩ := not_forall.1 hyx
  rw [not_le] at hi
  set Q : Set (ι → ℝ) := {x, y, x ⊔ y, x ⊓ y} with hQ
  have hxm : x ∈ argmaxOn (fun z => f z + ∑ i, t i * z i) Q := ht ▸ Or.inl rfl
  have hym : y ∈ argmaxOn (fun z => f z + ∑ i, t i * z i) Q := ht ▸ Or.inr rfl
  have hbd : ∀ z ∈ Q, x i ≤ z i ∧ z i ≤ y i := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨le_rfl, hi.le⟩
    · exact ⟨hi.le, le_rfl⟩
    · exact ⟨le_sup_left, sup_le hi.le le_rfl⟩
    · exact ⟨le_inf le_rfl hi.le, inf_le_right⟩
  have e1 : ∀ z : ι → ℝ, ∑ k, (t - Pi.single i 1 : ι → ℝ) k * z k = ∑ k, t k * z k - z i :=
    fun z => by simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have e2 : ∀ z : ι → ℝ, ∑ k, (t + Pi.single i 1 : ι → ℝ) k * z k = ∑ k, t k * z k + z i :=
    fun z => by simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have hpos : (0 : ι → ℝ) < Pi.single i 1 := by
    rw [Pi.lt_def]
    exact ⟨Pi.single_nonneg.2 zero_le_one, i, by simp⟩
  have hst : t - Pi.single i 1 < t + Pi.single i 1 :=
    (sub_lt_self t hpos).trans (lt_add_of_pos_right t hpos)
  have hsel := h Q hsub (converses_four_isSublattice x y) _ _ hst.ne
    ⟨x, hxm.1, fun z hz => by
      have := hxm.2 z hz
      simp only [e1] at this ⊢
      linarith [(hbd z hz).1]⟩
    ⟨y, hym.1, fun z hz => by
      have := hym.2 z hz
      simp only [e2] at this ⊢
      linarith [(hbd z hz).2]⟩
  obtain ⟨a, ha, b, hb, hab⟩ := (necessary_selection_pair_iff hst).1 hsel
  have ha1 := ha.2 x hxm.1
  have ha2 := hxm.2 a ha.1
  have hb1 := hb.2 y hym.1
  have hb2 := hym.2 b hb.1
  simp only [e1] at ha1
  simp only [e2] at hb1
  dsimp only at ha2 hb2
  have ha3 : a ∈ ({x, y} : Set (ι → ℝ)) := ht ▸
    ⟨ha.1, fun z hz => (hxm.2 z hz).trans (by dsimp only; linarith [(hbd a ha.1).1])⟩
  have hb3 : b ∈ ({x, y} : Set (ι → ℝ)) := ht ▸
    ⟨hb.1, fun z hz => (hym.2 z hz).trans (by dsimp only; linarith [(hbd b hb.1).2])⟩
  have ha4 : a = x := ha3.resolve_right fun e => by subst e; linarith
  have hb4 : b = y := hb3.resolve_left fun e => by subst e; linarith
  exact hxy (ha4 ▸ hb4 ▸ hab)

/-- **Theorem 2.8.8 with Corollary 2.8.2** (Topkis, p. 84): a function on a sublattice `X` of `ℝⁿ`
is supermodular if and only if, for each sublattice of `X`, the optimal consumption levels for the
utility net of the acquisition cost `p · x` are decreasing in the price vector `p`. -/
theorem theorem_2_8_8_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) :
    SupermodularOn f X ↔ ∀ X' ⊆ X, IsSublattice X' →
      DecreasingCorrOn (fun p : ι → ℝ => argmaxOn (fun x => f x - ∑ i, p i * x i) X')
        {p | (argmaxOn (fun x => f x - ∑ i, p i * x i) X').Nonempty} := by
  have hneg : ∀ p x : ι → ℝ, f x - ∑ i, p i * x i = f x + ∑ i, (-p) i * x i := fun p x => by
    simp [sub_eq_add_neg]
  constructor
  · intro hf X' hsub hX'
    have h1 := theorem_2_8_1_decreasing (f := fun (x p : ι → ℝ) => f x - ∑ i, p i * x i)
      (S := fun _ => X') (D := Set.univ) (X := X')
      (fun _ _ _ _ _ => inducedLE_self_iff.2 hX') (fun _ _ => subset_rfl) (fun p _ => by
        simp only [hneg]
        exact converses_add_separable (fun _ hx _ hy => hf (hsub hx) (hsub hy))
          (claim_2_7_linear_separable _)) (by
        intro x y s t hxy hst _ _ _ _
        have h2 : ∑ i, (t i - s i) * x i ≤ ∑ i, (t i - s i) * y i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (sub_nonneg.2 (hst i))
        simp only [sub_mul, Finset.sum_sub_distrib] at h2
        dsimp only
        linarith)
    exact fun s hs t ht => h1 ⟨Set.mem_univ _, hs⟩ ⟨Set.mem_univ _, ht⟩
  · intro h
    refine theorem_2_8_8 hX fun X' hsub hX' s t _ hs ht =>
      claim_2_8_selection_of_solutions (fun q hq r hr hqr => ?_) hs ht
    have hne : ∀ q ∈ ({s, t} : Set (ι → ℝ)),
        (argmaxOn (fun x => f x + ∑ i, q i * x i) X').Nonempty := by
      rintro q (rfl | rfl)
      exacts [hs, ht]
    have hne' : ∀ q ∈ ({s, t} : Set (ι → ℝ)),
        (argmaxOn (fun x => f x - ∑ i, (-q) i * x i) X').Nonempty := fun q hq => by
      simp only [hneg, neg_neg]
      exact hne q hq
    have h1 := h X' hsub hX' (hne' r hr) (hne' q hq) (neg_le_neg hqr)
    simpa only [hneg, neg_neg] using h1

/-- **Theorem 2.8.8** (Topkis, p. 84) for sets of optimal solutions: `f` is supermodular if on each
sublattice of `X` the sets of maximizers of `f x - p · x` are decreasing in the price vector. -/
theorem theorem_2_8_8_solutions {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ X' ⊆ X, IsSublattice X' →
      DecreasingCorrOn (fun p : ι → ℝ => argmaxOn (fun x => f x - ∑ i, p i * x i) X')
        {p | (argmaxOn (fun x => f x - ∑ i, p i * x i) X').Nonempty}) :
    SupermodularOn f X := (theorem_2_8_8_iff hX).2 h

/-! ### Theorem 2.8.10 -/

/-- **Theorem 2.8.10** (Topkis, p. 87). Let `f` be a real function on a sublattice `X` of `ℝⁿ`. If
for each vector `p` and all `S₁ ⊑ S₂` in `X` on which `f x + p · x` has maximizers there is an
increasing selection from the two sets of maximizers (a maximizer on `S₁` below a maximizer on
`S₂`), then `f` is supermodular on `X`. Sublattices `S₁` and `S₂` are enough. -/
theorem theorem_2_8_10 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ (p : ι → ℝ) (S₁ S₂ : Set (ι → ℝ)), S₁ ⊆ X → S₂ ⊆ X → IsSublattice S₁ →
      IsSublattice S₂ → InducedLE S₁ S₂ →
      (argmaxOn (fun x => f x + ∑ i, p i * x i) S₁).Nonempty →
      (argmaxOn (fun x => f x + ∑ i, p i * x i) S₂).Nonempty →
      ∃ a ∈ argmaxOn (fun x => f x + ∑ i, p i * x i) S₁,
        ∃ b ∈ argmaxOn (fun x => f x + ∑ i, p i * x i) S₂, a ≤ b) :
    SupermodularOn f X := by
  intro x hx y hy
  by_contra hcon
  rw [not_le] at hcon
  have hxy : ¬x ≤ y := fun e => by
    rw [sup_eq_right.2 e, inf_eq_left.2 e] at hcon
    linarith
  have hv : y - x ⊔ y ≠ 0 := fun e => hxy ((sub_eq_zero.1 e) ▸ le_sup_left)
  obtain ⟨p, hp⟩ := exists_dot_eq hv ((f (x ⊔ y) - f y + (f x - f (x ⊓ y))) / 2)
  have h1 := converses_separable_eq (claim_2_7_linear_separable p) x y
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hp
  have a1 : argmaxOn (fun z => f z + ∑ i, p i * z i) {x, x ⊓ y} = {x} :=
    necessary_argmax_pair (by linarith)
  have a2 : argmaxOn (fun z => f z + ∑ i, p i * z i) {y, x ⊔ y} = {y} :=
    necessary_argmax_pair (by linarith)
  obtain ⟨a, ha, b, hb, hab⟩ := h p {x, x ⊓ y} {y, x ⊔ y}
    (by rintro z (rfl | rfl); exacts [hx, hX.infClosed hx hy])
    (by rintro z (rfl | rfl); exacts [hy, hX.supClosed hx hy])
    (Set.pair_comm (x ⊓ y) x ▸ necessary_pair_isSublattice inf_le_left)
    (necessary_pair_isSublattice le_sup_right) (necessary_pairs_inducedLE x y)
    (a1 ▸ Set.singleton_nonempty x) (a2 ▸ Set.singleton_nonempty y)
  rw [a1] at ha
  rw [a2] at hb
  exact hxy (ha ▸ hb ▸ hab)

/-! ### Theorem 2.8.11 -/

/-- **Theorem 2.8.11** (Topkis, p. 87). Let `X` be a subset of `ℝⁿ`, `T` an ordered set and `f x t`
a real function. If for each vector `p`, each sublattice `X'` of `X` and any two distinct
parameters at which `f x t + p · x` has maximizers on `X'` there is an increasing selection from the
sets of maximizers, then `f` has increasing differences in `(x, t)` on `X × T`. -/
theorem theorem_2_8_11 {ι τ : Type*} [Fintype ι] [PartialOrder τ] {f : (ι → ℝ) → τ → ℝ}
    {X : Set (ι → ℝ)}
    (h : ∀ (p : ι → ℝ), ∀ X' ⊆ X, IsSublattice X' → ∀ s t : τ, s ≠ t →
      (argmaxOn (fun x => f x s + ∑ i, p i * x i) X').Nonempty →
      (argmaxOn (fun x => f x t + ∑ i, p i * x i) X').Nonempty →
      HasIncreasingSelectionOn (fun r => argmaxOn (fun x => f x r + ∑ i, p i * x i) X') {s, t}) :
    IncreasingDiffOn f (X ×ˢ Set.univ) := by
  intro x y s t hxy hst hxs hys _ _
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  rcases hst.eq_or_lt with rfl | hst
  · simp
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨p, hp⟩ := exists_dot_eq (sub_ne_zero.2 hxy.ne)
    ((f y t - f x t + (f y s - f x s)) / 2)
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hp
  have a1 : argmaxOn (fun z => f z s + ∑ i, p i * z i) {x, y} = {y} := by
    rw [Set.pair_comm]
    exact necessary_argmax_pair (by linarith)
  have a2 : argmaxOn (fun z => f z t + ∑ i, p i * z i) {x, y} = {x} :=
    necessary_argmax_pair (by linarith)
  obtain ⟨a, ha, b, hb, hab⟩ := (necessary_selection_pair_iff hst).1
    (h p {x, y} (by rintro z (rfl | rfl); exacts [hxs.1, hys.1])
      (necessary_pair_isSublattice hxy.le) s t hst.ne (by rw [a1]; exact ⟨y, rfl⟩)
      (by rw [a2]; exact ⟨x, rfl⟩))
  rw [a1] at ha
  rw [a2] at hb
  exact hxy.not_ge (ha ▸ hb ▸ hab)

/-! ### Theorem 2.8.13 -/

/-- **Theorem 2.8.13** (Milgrom and Shannon; Topkis, p. 90). Let `f` be a function from a lattice
into a chain. If the sets of maximizers of `f` on `S t` are increasing in `t` for each increasing
collection of feasible sets, then `f` is quasisupermodular. The book quantifies over all ordered
sets `T` of parameters; the chain with two elements is enough. Here `X` is any sublattice of the
lattice; the book's statement is `X = Set.univ`. -/
theorem theorem_2_8_13 {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β} {X : Set α}
    (hX : IsSublattice X)
    (h : ∀ S : Fin 2 → Set α, (∀ t, S t ⊆ X) → (∀ t, (S t).Nonempty) →
      IncreasingCorrOn S Set.univ →
      IncreasingCorrOn (fun t => argmaxOn f (S t)) {t | (argmaxOn f (S t)).Nonempty}) :
    QuasisupermodularOn f X := by
  intro x hx y hy
  have h1 := h ![{x, x ⊓ y}, {y, x ⊔ y}] (by
      rw [Fin.forall_fin_two]
      constructor
      · rintro z (rfl | rfl)
        exacts [hx, hX.infClosed hx hy]
      · rintro z (rfl | rfl)
        exacts [hy, hX.supClosed hx hy])
    (by
      rw [Fin.forall_fin_two]
      exact ⟨⟨x, Or.inl rfl⟩, ⟨y, Or.inl rfl⟩⟩)
    (by
      have b1 : InducedLE ({x, x ⊓ y} : Set α) {x, x ⊓ y} := inducedLE_self_iff.2
        (Set.pair_comm (x ⊓ y) x ▸ necessary_pair_isSublattice inf_le_left)
      have b2 : InducedLE ({y, x ⊔ y} : Set α) {y, x ⊔ y} := inducedLE_self_iff.2
        (necessary_pair_isSublattice le_sup_right)
      intro s _ t _ hst
      fin_cases s <;> fin_cases t
      exacts [b1, necessary_pairs_inducedLE x y, absurd hst (by decide), b2])
    (s := 0) (t := 1)
  have h2 : (argmaxOn f {x, x ⊓ y}).Nonempty → (argmaxOn f {y, x ⊔ y}).Nonempty →
      InducedLE (argmaxOn f {x, x ⊓ y}) (argmaxOn f {y, x ⊔ y}) :=
    fun a b => h1 a b zero_le_one
  have hA : f (x ⊓ y) ≤ f x → x ∈ argmaxOn f {x, x ⊓ y} := fun hle => ⟨Or.inl rfl, by
    rintro z (rfl | rfl)
    exacts [le_rfl, hle]⟩
  constructor
  · intro hle
    by_contra hcon
    rw [not_le] at hcon
    have hB : y ∈ argmaxOn f {y, x ⊔ y} := ⟨Or.inl rfl, by
      rintro z (rfl | rfl)
      exacts [le_rfl, hcon.le]⟩
    exact ((h2 ⟨x, hA hle⟩ ⟨y, hB⟩ (hA hle) hB).2.2 y (Or.inl rfl)).not_gt hcon
  · intro hlt
    by_contra hcon
    rw [not_lt] at hcon
    have hB : y ∈ argmaxOn f {y, x ⊔ y} := ⟨Or.inl rfl, by
      rintro z (rfl | rfl)
      exacts [le_rfl, hcon]⟩
    exact ((h2 ⟨x, hA hlt.le⟩ ⟨y, hB⟩ (hA hlt.le) hB).1.2 x (Or.inl rfl)).not_gt hlt

/-- **Theorem 2.8.13** with the hypothesis as printed (Topkis, p. 90): `X` is the whole lattice, and
the sets of maximizers are increasing for every ordered set `T` and every increasing collection of
subsets. -/
theorem theorem_2_8_13_univ {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β}
    (h : ∀ (T : Type) [PartialOrder T] (S : T → Set α), IncreasingCorrOn S Set.univ →
      IncreasingCorrOn (fun t => argmaxOn f (S t)) {t | (argmaxOn f (S t)).Nonempty}) :
    QuasisupermodularOn f Set.univ :=
  theorem_2_8_13 isSublattice_univ fun S _ _ hS => h (Fin 2) S hS

/-- **Theorems 2.8.6 and 2.8.13** (Topkis, p. 90): a function from a sublattice `X` into a chain is
quasisupermodular if and only if, for every ordered set of parameters and every increasing
collection of subsets of `X`, the sets of maximizers are increasing. -/
theorem theorem_2_8_13_iff {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β} {X : Set α}
    (hX : IsSublattice X) :
    QuasisupermodularOn f X ↔ ∀ (T : Type) [PartialOrder T] (S : T → Set α), (∀ t, S t ⊆ X) →
      IncreasingCorrOn S Set.univ →
      IncreasingCorrOn (fun t => argmaxOn f (S t)) {t | (argmaxOn f (S t)).Nonempty} := by
  refine ⟨fun hf T _ S hSX hS => ?_,
    fun h => theorem_2_8_13 hX fun S hSX _ hS => h (Fin 2) S hSX hS⟩
  have h1 := theorem_2_8_6 (f := fun x (_ : T) => f x) hS (fun t _ => hSX t) (fun _ _ => hf)
    fun _ _ _ _ _ _ _ _ _ _ => ⟨id, id⟩
  exact fun s hs t ht => h1 ⟨Set.mem_univ _, hs⟩ ⟨Set.mem_univ _, ht⟩

/-! ### Theorem 2.8.14 -/

/-- **Theorem 2.8.14** (Milgrom and Shannon; Topkis, p. 91). Let `X` be a lattice, `T` an ordered
set and `f x t` a function into a chain. If for each sublattice `X'` of `X` the sets of maximizers
of `f x t` on `X'` are increasing in `t`, then `f` has the single crossing property in `(x, t)`.
Here `X` is any set in a lattice and the parameters range over any set `D`. -/
theorem theorem_2_8_14 {α τ β : Type*} [Lattice α] [PartialOrder τ] [LinearOrder β]
    {f : α → τ → β} {X : Set α} {D : Set τ}
    (h : ∀ X' ⊆ X, IsSublattice X' → X'.Nonempty →
      IncreasingCorrOn (fun t => argmaxOn (fun x => f x t) X')
        {t | t ∈ D ∧ (argmaxOn (fun x => f x t) X').Nonempty}) :
    SingleCrossingOn f (X ×ˢ D) := by
  intro x y s t hxy hst hxs hys hxt _
  have h1 := h {x, y} (by rintro z (rfl | rfl); exacts [hxs.1, hys.1])
    (necessary_pair_isSublattice hxy.le) ⟨x, Or.inl rfl⟩ (s := s) (t := t)
  have hA : f x s ≤ f y s → y ∈ argmaxOn (fun x => f x s) {x, y} := fun hle => ⟨Or.inr rfl, by
    rintro z (rfl | rfl)
    exacts [hle, le_rfl]⟩
  have hB : f y t ≤ f x t → x ∈ argmaxOn (fun x => f x t) {x, y} := fun hle => ⟨Or.inl rfl, by
    rintro z (rfl | rfl)
    exacts [le_rfl, hle]⟩
  constructor
  · intro hle
    by_contra hcon
    rw [not_le] at hcon
    have h2 := (h1 ⟨hxs.2, y, hA hle⟩ ⟨hxt.2, x, hB hcon.le⟩ hst.le (hA hle) (hB hcon.le)).2
    rw [sup_eq_left.2 hxy.le] at h2
    exact (h2.2 x (Or.inl rfl)).not_gt hcon
  · intro hlt
    by_contra hcon
    rw [not_lt] at hcon
    have h2 := (h1 ⟨hxs.2, y, hA hlt.le⟩ ⟨hxt.2, x, hB hcon⟩ hst.le (hA hlt.le) (hB hcon)).1
    rw [inf_eq_right.2 hxy.le] at h2
    exact (h2.2 y (Or.inr rfl)).not_gt hlt

/-- **The ordinal conditions of Theorem 2.8.6 characterize increasing optimal solutions**
(Topkis, p. 90). A function `f x t` into a chain is quasisupermodular in `x` and has the single
crossing property in `(x, t)` if and only if, for every collection of feasible sets that is
increasing in `t` and in a second parameter `k` with two values, the sets of maximizers of `f x t`
are increasing in `(t, k)`. The second parameter moves the feasible set with `f` unchanged, as in
Theorem 2.8.13. -/
theorem claim_2_8_ordinal_characterization {α τ β : Type*} [Lattice α] [PartialOrder τ]
    [LinearOrder β] {f : α → τ → β} {X : Set α} (hX : IsSublattice X) :
    ((∀ t, QuasisupermodularOn (fun x => f x t) X) ∧ SingleCrossingOn f (X ×ˢ Set.univ)) ↔
      ∀ S : τ × Fin 2 → Set α, (∀ q, S q ⊆ X) → IncreasingCorrOn S Set.univ →
        IncreasingCorrOn (fun q => argmaxOn (fun x => f x q.1) (S q))
          {q | (argmaxOn (fun x => f x q.1) (S q)).Nonempty} := by
  constructor
  · rintro ⟨hf, hd⟩ S hSX hS
    have h1 := theorem_2_8_6 (f := fun x (q : τ × Fin 2) => f x q.1) hS (fun t _ => hSX t)
      (fun q _ => hf q.1) (by
        intro x y s t hxy hst a b _ _
        rcases hst.le.1.eq_or_lt with e | e
        · dsimp only
          rw [e]
          exact ⟨id, id⟩
        · exact hd hxy e ⟨a.1, Set.mem_univ _⟩ ⟨b.1, Set.mem_univ _⟩ ⟨a.1, Set.mem_univ _⟩
            ⟨b.1, Set.mem_univ _⟩)
    exact fun s hs t ht => h1 ⟨Set.mem_univ _, hs⟩ ⟨Set.mem_univ _, ht⟩
  · intro h
    refine ⟨fun t => theorem_2_8_13 hX fun S hSX _ hS => ?_,
      theorem_2_8_14 fun X' hsub hX' _ => ?_⟩
    · have h1 := h (fun q => S q.2) (fun q => hSX q.2)
        fun a _ b _ hab => hS (Set.mem_univ _) (Set.mem_univ _) hab.2
      exact fun a ha b hb hab => h1 (s := (t, a)) (t := (t, b)) ha hb ⟨le_rfl, hab⟩
    · have h1 := h (fun _ => X') (fun _ => hsub) fun _ _ _ _ _ => inducedLE_self_iff.2 hX'
      exact fun a ha b hb hab => h1 (s := (a, 0)) (t := (b, 0)) ha.2 hb.2 ⟨hab, le_rfl⟩

/-! ### The cardinal conditions by increasing optimal solutions -/

/-- **Theorem 2.8.10 for increasing optimal solutions** (Milgrom and Shannon; Topkis, p. 86),
from Theorems 2.6.5 and 2.8.13: `f` is supermodular if for each vector `p` and each increasing pair
of subsets of `X` the sets of maximizers of `f x + p · x` are increasing. -/
theorem theorem_2_8_10_solutions {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ (p : ι → ℝ) (S : Fin 2 → Set (ι → ℝ)), (∀ t, S t ⊆ X) → (∀ t, (S t).Nonempty) →
      IncreasingCorrOn S Set.univ →
      IncreasingCorrOn (fun t => argmaxOn (fun x => f x + ∑ i, p i * x i) (S t))
        {t | (argmaxOn (fun x => f x + ∑ i, p i * x i) (S t)).Nonempty}) :
    SupermodularOn f X :=
  theorem_2_6_5.1 fun p => theorem_2_8_13 hX (h p)

/-- **Theorem 2.8.11 for increasing optimal solutions** (Milgrom and Shannon; Topkis, p. 86), from
Theorems 2.6.6 and 2.8.14: `f` has increasing differences if for each vector `p` and each sublattice
`X'` of `X` the sets of maximizers of `f x t + p · x` on `X'` are increasing in `t`. -/
theorem theorem_2_8_11_solutions {ι τ : Type*} [Fintype ι] [PartialOrder τ]
    {f : (ι → ℝ) → τ → ℝ} {X : Set (ι → ℝ)} {D : Set τ}
    (h : ∀ (p : ι → ℝ), ∀ X' ⊆ X, IsSublattice X' → X'.Nonempty →
      IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + ∑ i, p i * x i) X')
        {t | t ∈ D ∧ (argmaxOn (fun x => f x t + ∑ i, p i * x i) X').Nonempty}) :
    IncreasingDiffOn f (X ×ˢ D) :=
  theorem_2_6_6.1 fun p => theorem_2_8_14 (f := fun x t => f x t + ∑ i, p i * x i) (h p)

/-- **Theorem 2.8.10 is a converse of Theorem 2.8.1** (Topkis, p. 86): `f` is supermodular on a
sublattice `X` of `ℝⁿ` if and only if, for each linear perturbation and all sublattices `S₁ ⊑ S₂` of
`X` on which it has maximizers, there is an increasing selection from the sets of maximizers. -/
theorem theorem_2_8_10_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) :
    SupermodularOn f X ↔ ∀ (p : ι → ℝ) (S₁ S₂ : Set (ι → ℝ)), S₁ ⊆ X → S₂ ⊆ X →
      IsSublattice S₁ → IsSublattice S₂ → InducedLE S₁ S₂ →
      (argmaxOn (fun x => f x + ∑ i, p i * x i) S₁).Nonempty →
      (argmaxOn (fun x => f x + ∑ i, p i * x i) S₂).Nonempty →
      ∃ a ∈ argmaxOn (fun x => f x + ∑ i, p i * x i) S₁,
        ∃ b ∈ argmaxOn (fun x => f x + ∑ i, p i * x i) S₂, a ≤ b := by
  refine ⟨?_, theorem_2_8_10 hX⟩
  rintro hf p S₁ S₂ h1 h2 - - h12 ⟨a, ha⟩ ⟨b, hb⟩
  have hg := lemma_2_6_5_b (converses_add_separable hf (claim_2_7_linear_separable p))
  exact ⟨a ⊓ b, (problems_inducedLE h12 (fun x hx y hy => hg (h1 hx) (h2 hy)) ha hb).1, b, hb,
    inf_le_right⟩

/-- **The converse of Theorem 2.8.1** (Topkis, p. 86). A function `f x t` on `X × T`, with `X` a
sublattice of `ℝⁿ`, is supermodular in `x` and has increasing differences in `(x, t)` if and only
if, for each vector `p` and each collection of feasible sets in `X` increasing in `t`, the sets of
maximizers of `f x t + p · x` are increasing in `t`. -/
theorem claim_2_8_converse_theorem_2_8_1 {ι τ : Type*} [Fintype ι] [PartialOrder τ]
    {f : (ι → ℝ) → τ → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X) :
    ((∀ t, SupermodularOn (fun x => f x t) X) ∧ IncreasingDiffOn f (X ×ˢ Set.univ)) ↔
      ∀ (p : ι → ℝ) (S : τ → Set (ι → ℝ)), (∀ t, S t ⊆ X) → IncreasingCorrOn S Set.univ →
        IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + ∑ i, p i * x i) (S t))
          {t | (argmaxOn (fun x => f x t + ∑ i, p i * x i) (S t)).Nonempty} := by
  constructor
  · rintro ⟨hf, hd⟩ p S hSX hS
    have h1 := theorem_2_8_1 (f := fun x t => f x t + ∑ i, p i * x i) hS (fun t _ => hSX t)
      (fun t _ => converses_add_separable (hf t) (claim_2_7_linear_separable p)) (by
        intro x y s t hxy hst a b c d
        have := hd hxy hst a b c d
        dsimp only
        linarith)
    exact fun s hs t ht => h1 ⟨Set.mem_univ _, hs⟩ ⟨Set.mem_univ _, ht⟩
  · intro h
    have h1 : ∀ (p : ι → ℝ), ∀ X' ⊆ X, IsSublattice X' →
        IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + ∑ i, p i * x i) X')
          {t | (argmaxOn (fun x => f x t + ∑ i, p i * x i) X').Nonempty} := fun p X' hsub hX' =>
      h p (fun _ => X') (fun _ => hsub) fun _ _ _ _ _ => inducedLE_self_iff.2 hX'
    refine ⟨fun t => theorem_2_7_3 hX fun X' hsub hX' p => ?_,
      theorem_2_8_11_solutions fun p X' hsub hX' _ a ha b hb =>
        h1 p X' hsub hX' ha.2 hb.2⟩
    by_cases hne : (argmaxOn (fun x => f x t + ∑ i, p i * x i) X').Nonempty
    · exact (h1 p X' hsub hX').isSublattice hne
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact isSublattice_empty

end Topkis.ComparativeStatics
