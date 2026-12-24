/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.NecessaryConditionsSeparable

/-!
# The limits of the necessary conditions: Examples 2.8.5-2.8.8

Topkis, *Supermodularity and Complementarity*, Section 2.8.2, pp. 89-92.

* Example 2.8.5: linear perturbations on the whole domain are not enough in Theorems 2.8.11 and
  2.8.12.
* Example 2.8.6: in Theorem 2.8.12 increasing selections are not enough, unless the sets of
  maximizers are also assumed to be sublattices.
* Examples 2.8.7 and 2.8.8: Theorems 2.8.13 and 2.8.14 fail for increasing selections.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Example 2.8.5 -/

/-- The function of **Example 2.8.5** (Topkis, p. 90): `f x t = 1` for `x ∈ {0, 2}`, `f 1 0 = 0` and
`f 1 1 = δ`. -/
noncomputable def hiddenPointFunction (δ x t : ℝ) : ℝ :=
  if x = 1 then (if t = 1 then δ else 0) else 1

/-- **Example 2.8.5** (Topkis, p. 90): the maximizers of `f x t + p x` on `X = {0, 1, 2}`, for
`δ < 1`, are `2` for `p > 0`, both `0` and `2` for `p = 0`, and `0` for `p < 0`. -/
theorem example_2_8_5_argmax {δ : ℝ} (hδ : δ < 1) (p t : ℝ) :
    argmaxOn (fun x => hiddenPointFunction δ x t + p * x) {0, 1, 2} =
      if 0 < p then {2} else if p = 0 then {0, 2} else {0} := by
  have e0 : hiddenPointFunction δ 0 t = 1 := by simp [hiddenPointFunction]
  have e2 : hiddenPointFunction δ 2 t = 1 := by norm_num [hiddenPointFunction]
  have e1 : hiddenPointFunction δ 1 t < 1 := by
    simp only [hiddenPointFunction, ↓reduceIte]
    split_ifs
    exacts [hδ, one_pos]
  have key : ∀ z, z ∈ argmaxOn (fun x => hiddenPointFunction δ x t + p * x) {0, 1, 2} ↔
      (z = 0 ∧ p ≤ 0) ∨ (z = 2 ∧ 0 ≤ p) := by
    intro z
    constructor
    · rintro ⟨rfl | rfl | rfl, hz⟩
      · have := hz 2 (by simp)
        simp only [e0, e2] at this
        exact Or.inl ⟨rfl, by linarith⟩
      · have h0 := hz 0 (by simp)
        have h2 := hz 2 (by simp)
        simp only [e0, e2] at h0 h2
        linarith
      · have := hz 0 (by simp)
        simp only [e0, e2] at this
        exact Or.inr ⟨rfl, by linarith⟩
    · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩)
      · refine ⟨by simp, ?_⟩
        rintro v (rfl | rfl | rfl) <;> simp only [e0, e2] <;> linarith
      · refine ⟨by simp, ?_⟩
        rintro v (rfl | rfl | rfl) <;> simp only [e0, e2] <;> linarith
  ext z
  rw [key]
  split_ifs with h1 h2
  · simp [h1.le, h1.not_ge]
  · simp [h2]
  · have h3 : p < 0 := lt_of_le_of_ne (not_lt.1 h1) h2
    simp [h3.le, h3.not_ge]

/-- **Example 2.8.5** (Topkis, p. 90). On `X = {0, 1, 2}` and `T = {0, 1}`, with `δ < 1` and
`δ ≠ 0`: for each `p` the sets of maximizers of `f x t + p x` on `X` are nonempty and increasing in
`t`, and `f` has bounded differences; but `f` is not supermodular in `(x, t)` and does not have
increasing differences. So Theorem 2.8.12 fails with linear perturbations only, and Theorem 2.8.11
fails if `f` is maximized over its whole domain only. -/
theorem example_2_8_5 {δ : ℝ} (hδ : δ < 1) (h0 : δ ≠ 0) :
    (∀ p : ℝ, IncreasingCorrOn
      (fun t => argmaxOn (fun x => hiddenPointFunction δ x t + p * x) {0, 1, 2}) {0, 1}) ∧
    (∀ p t : ℝ, (argmaxOn (fun x => hiddenPointFunction δ x t + p * x) {0, 1, 2}).Nonempty) ∧
    (∃ γ : ℝ, ∀ t x y : ℝ, hiddenPointFunction δ y t - hiddenPointFunction δ x t < γ / 2) ∧
    ¬IncreasingDiffOn (hiddenPointFunction δ) (({0, 1, 2} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) ∧
    ¬SupermodularOn (fun q : ℝ × ℝ => hiddenPointFunction δ q.1 q.2)
      (({0, 1, 2} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) := by
  have hnot : ¬IncreasingDiffOn (hiddenPointFunction δ)
      (({0, 1, 2} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) := by
    intro h
    have h1 := h (x := 1) (y := 2) (s := 0) (t := 1) (by norm_num) (by norm_num) (by simp)
      (by simp) (by simp) (by simp)
    have h2 := h (x := 0) (y := 1) (s := 0) (t := 1) (by norm_num) (by norm_num) (by simp)
      (by simp) (by simp) (by simp)
    norm_num [hiddenPointFunction] at h1 h2
    exact h0 (h1.antisymm h2)
  refine ⟨fun p s _ t _ _ => ?_, fun p t => ?_, ⟨2 * (3 + |δ|), fun t x y => ?_⟩, hnot,
    fun h => hnot (theorem_2_6_1_prod h)⟩
  · dsimp only
    rw [example_2_8_5_argmax hδ, example_2_8_5_argmax hδ]
    exact inducedLE_self_iff.2 ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  · rw [example_2_8_5_argmax hδ]
    split_ifs
    exacts [⟨2, rfl⟩, ⟨0, Or.inl rfl⟩, ⟨0, rfl⟩]
  · have h1 := abs_le.1 (le_refl |δ|)
    simp only [hiddenPointFunction]
    split_ifs <;> linarith [h1.1, h1.2]

/-! ### Example 2.8.6 -/

/-- **Example 2.8.6** (Topkis, p. 90). Let `g` be a bounded function on a finite product `X` of
chains that is not supermodular, let `T` have one element and `f x t = g x`. Then for each separable
`w` there is an increasing selection from the sets of maximizers of `f x t + w x`, and the
differences of `f` are bounded; but `f` is not supermodular, and for some separable `w` the set of
maximizers is not a sublattice. -/
theorem example_2_8_6 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {g : (∀ i, X i) → ℝ} (hb : ∃ C, ∀ x, |g x| ≤ C) (hg : ¬SupermodularOn g Set.univ) :
    (∀ w : (∀ i, X i) → ℝ, IsSeparable w →
      HasIncreasingSelectionOn (fun _ : Unit => argmaxOn (fun x => g x + w x) Set.univ)
        {_t | (argmaxOn (fun x => g x + w x) Set.univ).Nonempty}) ∧
    (∃ γ : ℝ, ∀ x y, g y - g x < γ / 2) ∧
    ¬SupermodularOn (fun p : (∀ i, X i) × Unit => g p.1) Set.univ ∧
    ∃ w : (∀ i, X i) → ℝ, IsSeparable w ∧
      ¬IsSublattice (argmaxOn (fun x => g x + w x) Set.univ) := by
  obtain ⟨C, hC⟩ := hb
  have hγ : ∀ x y, g y - g x < (4 * C + 2) / 2 := fun x y => by
    linarith [(abs_le.1 (hC x)).1, (abs_le.1 (hC y)).2]
  refine ⟨fun w _ => ?_, ⟨_, hγ⟩, fun h => hg fun x _ y _ =>
    h (x := (x, ())) (Set.mem_univ _) (y := (y, ())) (Set.mem_univ _), ?_⟩
  · by_cases hne : (argmaxOn (fun x => g x + w x) Set.univ).Nonempty
    · exact ⟨fun _ => hne.some, fun _ _ => hne.some_mem, fun _ _ _ _ _ => le_rfl⟩
    · obtain ⟨x⟩ : Nonempty (∀ i, X i) := by
        by_contra hX
        exact hg fun x => absurd ⟨x⟩ hX
      exact ⟨fun _ => x, fun _ h => absurd h hne, fun _ _ _ _ _ => le_rfl⟩
  · by_contra h
    push Not at h
    exact hg (theorem_2_7_4 isSublattice_univ ⟨_, fun x _ y _ => hγ x y⟩ h)

/-- Example 2.8.6 is not vacuous: minus the product of two components on `{0, 1}²` is bounded and
not supermodular. -/
theorem example_2_8_6_instance : ∃ g : (Fin 2 → Fin 2) → ℝ, (∃ C, ∀ x, |g x| ≤ C) ∧
    ¬SupermodularOn g Set.univ := by
  refine ⟨fun x => if x = 1 then -1 else 0, ⟨1, fun x => ?_⟩, fun h => ?_⟩
  · dsimp only
    split_ifs <;> simp
  · have h1 := h (x := ![1, 0]) (Set.mem_univ _) (y := ![0, 1]) (Set.mem_univ _)
    have e1 : (![1, 0] : Fin 2 → Fin 2) ⊔ ![0, 1] = 1 := by decide
    have e2 : ¬(![1, 0] : Fin 2 → Fin 2) ⊓ ![0, 1] = 1 := by decide
    have e3 : ¬(![1, 0] : Fin 2 → Fin 2) = 1 := by decide
    have e4 : ¬(![0, 1] : Fin 2 → Fin 2) = 1 := by decide
    simp only [e1, e2, e3, e4, ↓reduceIte] at h1
    norm_num at h1

/-! ### Example 2.8.7 -/

/-- The function of **Example 2.8.7** (Topkis, p. 91) on `{0, 1}²`: `0` at `(0, 0)` and `1` at the
other points. -/
def anyActivityFunction (x : Fin 2 × Fin 2) : ℝ := if x = (0, 0) then 0 else 1

/-- The function of Example 2.8.7 is increasing. -/
theorem anyActivityFunction_mono : Monotone anyActivityFunction := by
  intro x y hxy
  simp only [anyActivityFunction]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact zero_le_one
  · subst h2
    exact absurd (hxy.antisymm ⟨Fin.zero_le _, Fin.zero_le _⟩) h1
  · exact le_rfl

/-- **Example 2.8.7** (Topkis, p. 91), first claim: the function is not quasisupermodular. -/
theorem example_2_8_7_not_quasisupermodular :
    ¬QuasisupermodularOn anyActivityFunction Set.univ := by
  intro h
  have h1 := (h (x := (0, 1)) (Set.mem_univ _) (y := (1, 0)) (Set.mem_univ _)).2
  have e1 : ((0, 1) : Fin 2 × Fin 2) ⊓ (1, 0) = (0, 0) := by decide
  have e2 : ((0, 1) : Fin 2 × Fin 2) ⊔ (1, 0) = (1, 1) := by decide
  rw [e1, e2] at h1
  norm_num [anyActivityFunction] at h1

/-- **Example 2.8.7** (Topkis, p. 91): for each ordered set `T` and each increasing collection of
nonempty feasible sets `S t`, the greatest element of `S t` exists and is an increasing selection
from the sets of maximizers. So Theorem 2.8.13 fails for increasing optimal selections. -/
theorem example_2_8_7 {τ : Type*} [PartialOrder τ] {S : τ → Set (Fin 2 × Fin 2)}
    (hne : ∀ t, (S t).Nonempty) (hS : IncreasingCorrOn S Set.univ) :
    ∃ x : τ → Fin 2 × Fin 2, (∀ t, IsGreatest (S t) (x t)) ∧
      IsSelectionOn x (fun t => argmaxOn anyActivityFunction (S t)) Set.univ ∧
      MonotoneOn x Set.univ := by
  have h1 := fun t => (lemma_2_2_1_greatest (hS.isSublattice (Set.mem_univ t)) (Set.toFinite _)
    (hne t)).1
  choose x hx using h1
  exact ⟨x, hx, fun t _ => ⟨(hx t).1, fun y hy => anyActivityFunction_mono ((hx t).2 hy)⟩,
    (theorem_2_4_3_greatest hS fun t _ => hx t).2⟩

/-- **Example 2.8.7** (Topkis, p. 91), last remark: with `S₁ = {(0, 0), (0, 1)}` and
`S₂ = {(1, 0), (1, 1)}` one has `S₁ ⊑ S₂`, the sets of maximizers are `{(0, 1)}` and
`{(1, 0), (1, 1)}`, and they are not ordered. -/
theorem example_2_8_7_sets :
    InducedLE ({(0, 0), (0, 1)} : Set (Fin 2 × Fin 2)) {(1, 0), (1, 1)} ∧
    argmaxOn anyActivityFunction {(0, 0), (0, 1)} = {(0, 1)} ∧
    argmaxOn anyActivityFunction {(1, 0), (1, 1)} = {(1, 0), (1, 1)} ∧
    ((0, 1) : Fin 2 × Fin 2) < (1, 1) ∧
    ¬InducedLE (argmaxOn anyActivityFunction {(0, 0), (0, 1)})
      (argmaxOn anyActivityFunction {(1, 0), (1, 1)}) := by
  have a1 : argmaxOn anyActivityFunction {(0, 0), (0, 1)} = {(0, 1)} := by
    rw [Set.pair_comm]
    exact necessary_argmax_pair (by simp [anyActivityFunction])
  have a2 : argmaxOn anyActivityFunction {(1, 0), (1, 1)} = {(1, 0), (1, 1)} := by
    refine Set.Subset.antisymm (fun _ h => h.1) fun z hz => ⟨hz, ?_⟩
    rcases hz with rfl | rfl <;> rintro v (rfl | rfl) <;> simp [anyActivityFunction]
  refine ⟨?_, a1, a2, lt_of_le_of_ne ⟨by decide, le_rfl⟩ (by decide), fun h => ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl) <;>
      simp [Prod.ext_iff]
  · rw [a1, a2] at h
    have h1 := (h (a := (0, 1)) rfl (b := (1, 0)) (Or.inl rfl)).1
    exact absurd h1 (by simp [Prod.ext_iff])

/-! ### Example 2.8.8 -/

/-- The function of **Example 2.8.8** (Topkis, p. 92) on `{0, 1} × {0, 1}`: `f 0 0 = 0` and `f = 1`
at the other points. -/
def anyActivityFunctionTwo (x t : Fin 2) : ℝ := if x = 0 ∧ t = 0 then 0 else 1

/-- **Example 2.8.8** (Topkis, p. 92). The function does not have the single crossing property, but
on each nonempty subset `X'` of `{0, 1}` the constant selection `1` (or `0`, if `1 ∉ X'`) is an
increasing selection from the sets of maximizers. So Theorem 2.8.14 fails for increasing optimal
selections. -/
theorem example_2_8_8 : ¬SingleCrossingOn anyActivityFunctionTwo Set.univ ∧
    ∀ X' : Set (Fin 2), X'.Nonempty →
      (1 ∈ X' → IsSelectionOn (fun _ => 1)
        (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X') Set.univ) ∧
      (1 ∉ X' → IsSelectionOn (fun _ => 0)
        (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X') Set.univ) ∧
      HasIncreasingSelectionOn (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X')
        Set.univ := by
  constructor
  · intro h
    have h1 := (h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) (Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).2
    norm_num [anyActivityFunctionTwo] at h1
  · intro X' hne
    have h1 : 1 ∈ X' → IsSelectionOn (fun _ => 1)
        (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X') Set.univ := fun h t _ => by
      refine ⟨h, fun y _ => ?_⟩
      simp only [anyActivityFunctionTwo]
      split_ifs <;> simp_all
    have h0 : 1 ∉ X' → IsSelectionOn (fun _ => 0)
        (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X') Set.univ := fun h t _ => by
      have h2 : ∀ y ∈ X', y = 0 := fun y hy => by
        rcases Fin.exists_fin_two.1 ⟨y, rfl⟩ with e | e
        · exact e
        · exact absurd (e ▸ hy) h
      obtain ⟨z, hz⟩ := hne
      refine ⟨h2 z hz ▸ hz, fun y hy => ?_⟩
      rw [h2 y hy]
    refine ⟨h1, h0, ?_⟩
    by_cases h : 1 ∈ X'
    · exact ⟨_, h1 h, fun _ _ _ _ _ => le_rfl⟩
    · exact ⟨_, h0 h, fun _ _ _ _ _ => le_rfl⟩

/-- **Example 2.8.8** (Topkis, p. 92), last remark: on `X = {0, 1}` the maximizers are `{1}` at
`t = 0` and `{0, 1}` at `t = 1`, and they are not increasing in `t`. -/
theorem example_2_8_8_sets :
    argmaxOn (fun x => anyActivityFunctionTwo x 0) Set.univ = {1} ∧
    argmaxOn (fun x => anyActivityFunctionTwo x 1) Set.univ = {0, 1} ∧
    ¬IncreasingCorrOn (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) Set.univ)
      Set.univ := by
  have hu : (Set.univ : Set (Fin 2)) = {1, 0} := by
    ext z
    fin_cases z <;> simp
  have a1 : argmaxOn (fun x => anyActivityFunctionTwo x 0) Set.univ = {1} := by
    rw [hu]
    exact necessary_argmax_pair (by simp [anyActivityFunctionTwo])
  have a2 : argmaxOn (fun x => anyActivityFunctionTwo x 1) Set.univ = {0, 1} := by
    rw [Set.pair_comm, ← hu]
    exact Set.eq_univ_of_forall fun z => ⟨Set.mem_univ _, fun v _ => by
      simp [anyActivityFunctionTwo]⟩
  refine ⟨a1, a2, fun h => ?_⟩
  have h1 := h (Set.mem_univ 0) (Set.mem_univ 1) zero_le_one
  dsimp only at h1
  rw [a1, a2] at h1
  have h2 := (h1 (a := 1) rfl (b := 0) (Or.inl rfl)).1
  exact absurd h2 (by decide)

end Topkis.ComparativeStatics
