/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.NecessaryConditions
import TopkisMatchingFirm.FirmVariablePrice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Necessary conditions for the firm: Theorem 3.3.6

Topkis, *Supermodularity and Complementarity*, pp. 121-123. The hypotheses of the theorems of
Section 3.3.2 are necessary for increasing optimal solutions, if these are required for a class of
linear perturbations of the profit.

* `ArgmaxIncreasing`: the set of optimal decisions is increasing in `(t, X)`, where the sets of
  feasible decisions are the sublattices of a given set. `necessity_iff` characterizes the functions
  for which this holds for all linear perturbations.
* `theorem_3_3_6_a`, `_b`, `_e`: these parts are proved as equivalences, so the hypotheses can be
  satisfied.
* `theorem_3_3_6_c`, `_d`: demand has increasing differences, and it is increasing in the decision
  (the parameter) at each price other than the least one. At the least price it need not be:
  `theorem_3_3_6_c_printed_false`, `theorem_3_3_6_d_printed_false`.
* `theorem_3_3_6_f`: the production cost is concave if the parameters fill an orthant or the whole
  space; for two parameters only this is false: `theorem_3_3_6_f_printed_false`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### Linear perturbations -/

/-- The set of optimal decisions is increasing in `(t, X)`: in the parameter `t` in `T` and in the
set of feasible decisions, which may be any sublattice contained in `X`. Nothing is required where
there is no optimal decision. -/
def ArgmaxIncreasing {α τ : Type*} [Lattice α] [LE τ] (F : α → τ → ℝ) (X : Set α) (T : Set τ) :
    Prop :=
  ∀ X₁ ⊆ X, ∀ X₂ ⊆ X, IsSublattice X₁ → IsSublattice X₂ → InducedLE X₁ X₂ → ∀ t₁ ∈ T, ∀ t₂ ∈ T,
    t₁ ≤ t₂ → InducedLE (argmaxOn (fun x => F x t₁) X₁) (argmaxOn (fun x => F x t₂) X₂)

/-- A linear function of one variable is a valuation. -/
theorem firm_max_add_min_mul (d a b : ℝ) : d * (a ⊔ b) + d * (a ⊓ b) = d * a + d * b := by
  rw [← mul_add, max_add_min, mul_add]

/-- A constant does not change the set of maximizers. -/
theorem necessity_argmax_congr {α : Type*} {F G : α → ℝ} {S : Set α} (C : ℝ)
    (h : ∀ x ∈ S, F x = G x + C) : argmaxOn F S = argmaxOn G S := by
  ext x
  constructor
  · rintro ⟨hx, ho⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := ho y hy
    rw [h x hx, h y hy] at this
    linarith
  · rintro ⟨hx, ho⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [h x hx, h y hy]
    linarith [ho y hy]

/-- **Theorems 2.8.10 and 2.8.11 with their converse, as used for Theorem 3.3.6**: the sets of
maximizers of `f x t + q · x` are increasing in `(t, X)` for each vector `q` if and only if `f` is
supermodular in `x` and has increasing differences in `(x, t)`. -/
theorem necessity_iff {ι τ : Type*} [Fintype ι] [Lattice τ] {f : (ι → ℝ) → τ → ℝ}
    {X : Set (ι → ℝ)} {T : Set τ} (hX : IsSublattice X) :
    (∀ q : ι → ℝ, ArgmaxIncreasing (fun x t => f x t + ∑ i, q i * x i) X T) ↔
      (∀ t ∈ T, SupermodularOn (fun x => f x t) X) ∧ IncreasingDiffOn f (X ×ˢ T) := by
  constructor
  · intro h
    refine ⟨fun t ht => theorem_2_8_10_solutions hX fun q S hSX _ hS s _ r _ hsr => ?_,
      theorem_2_8_11_solutions fun q X' hX' hs _ s hs' r hr hsr => ?_⟩
    · exact h q (S s) (hSX s) (S r) (hSX r)
        (inducedLE_self_iff.1 (hS (Set.mem_univ s) (Set.mem_univ s) le_rfl))
        (inducedLE_self_iff.1 (hS (Set.mem_univ r) (Set.mem_univ r) le_rfl))
        (hS (Set.mem_univ s) (Set.mem_univ r) hsr) t ht t ht le_rfl
    · exact h q X' hX' X' hX' hs hs (inducedLE_self_iff.2 hs) s hs'.1 r hr.1 hsr
  · rintro ⟨h1, h2⟩ q X₁ h₁ X₂ h₂ - - h12 t₁ ht₁ t₂ ht₂ ht
    have h3 := (claim_3_3_chain_convention (F := fun x t => f x t + ∑ i, q i * x i) hX
      (T := T)).2 ⟨fun t ht => converses_add_separable (h1 t ht) (claim_2_7_linear_separable q),
        fun x y s t hxy hst a b c d => by
          have := h2 hxy hst a b c d
          simp only
          linarith⟩
    exact firm_statics_argmax (F := fun x t => f x t + ∑ i, q i * x i) (h3.pair ht₁ ht₂ ht) h₁ h₂
      h12 (.inl rfl) (.inr rfl) ht

/-! ### Parts (a), (b) and (e) -/

/-- **Theorem 3.3.6(a)** (Topkis, p. 122), as an equivalence: let the production cost be `c z` with
`c ≠ p`, and let demand be `μ(p, t) + q · x`. The set of optimal decisions is increasing in `(t, X)`
for each vector `q` if and only if the cost `k(x, t)` is submodular in `x` and has decreasing
differences in `(x, t)`. The theorem in the book is the implication from left to right. -/
theorem theorem_3_3_6_a {ι τ : Type*} [Fintype ι] [Lattice τ] {μ : ℝ → τ → ℝ}
    {k : (ι → ℝ) → τ → ℝ} {p c : ℝ} (hc : c ≠ p) {X : Set (ι → ℝ)} {T : Set τ}
    (hX : IsSublattice X) :
    (∀ q : ι → ℝ, ArgmaxIncreasing (fun x t => firmProfit (fun p x t => μ p t + ∑ i, q i * x i)
      (fun z _ _ => c * z) k p x t) X T) ↔
      (∀ t ∈ T, SubmodularOn (fun x => k x t) X) ∧ DecreasingDiffOn k (X ×ˢ T) := by
  have hpc : p - c ≠ 0 := sub_ne_zero.2 hc.symm
  have h1 : ∀ q : ι → ℝ, (fun (x : ι → ℝ) t => firmProfit (fun p x t => μ p t + ∑ i, q i * x i)
      (fun z _ _ => c * z) k p x t) =
        fun x t => ((p - c) * μ p t - k x t) + ∑ i, ((p - c) * q i) * x i := by
    intro q
    funext x t
    simp only [firmProfit, mul_assoc, ← Finset.mul_sum]
    ring
  have h2 := necessity_iff (f := fun x t => (p - c) * μ p t - k x t) (T := T) hX
  simp only [h1]
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h2.1 fun q => by
      have h5 := h fun i => q i / (p - c)
      simpa only [mul_div_cancel₀ _ hpc] using h5
    refine ⟨fun t ht => submodularOn_iff.2 fun x hx y hy => ?_,
      decreasingDiffOn_iff.2 fun x y s t hxy hst a b c d => ?_⟩
    · have := h3 t ht hx hy
      simp only at this
      linarith
    · have := h4 hxy hst a b c d
      simp only at this
      linarith
  · rintro ⟨h3, h4⟩ q
    refine h2.2 ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst a b c d => ?_⟩ _
    · have := submodularOn_iff.1 (h3 t ht) hx hy
      simp only
      linarith
    · have := decreasingDiffOn_iff.1 h4 hxy hst a b c d
      simp only
      linarith

/-- **Theorem 3.3.6(b)** (Topkis, p. 122), as an equivalence: let the production cost be `c z` with
`c < p`, and let the other costs be `k(t) + q · x`. The set of optimal decisions is increasing in
`(t, X)` for each vector `q` if and only if demand is supermodular in `x` and has increasing
differences in `(x, t)`. -/
theorem theorem_3_3_6_b {ι τ : Type*} [Fintype ι] [Lattice τ] {μ : ℝ → (ι → ℝ) → τ → ℝ}
    {k : τ → ℝ} {p c : ℝ} (hc : c < p) {X : Set (ι → ℝ)} {T : Set τ} (hX : IsSublattice X) :
    (∀ q : ι → ℝ, ArgmaxIncreasing (fun x t => firmProfit μ (fun z _ _ => c * z)
      (fun x t => k t + ∑ i, q i * x i) p x t) X T) ↔
      (∀ t ∈ T, SupermodularOn (fun x => μ p x t) X) ∧
        IncreasingDiffOn (fun x t => μ p x t) (X ×ˢ T) := by
  have hpc : 0 < p - c := sub_pos.2 hc
  have h1 : ∀ q : ι → ℝ, (fun (x : ι → ℝ) t => firmProfit μ (fun z _ _ => c * z)
      (fun x t => k t + ∑ i, q i * x i) p x t) =
        fun x t => ((p - c) * μ p x t - k t) + ∑ i, (-q i) * x i := by
    intro q
    funext x t
    simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
    ring
  have h2 := necessity_iff (f := fun x t => (p - c) * μ p x t - k t) (T := T) hX
  simp only [h1]
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h2.1 fun q => by
      have h5 := h fun i => -q i
      simpa only [neg_neg] using h5
    refine ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst a b c d => ?_⟩
    · have := h3 t ht hx hy
      simp only at this
      exact le_of_mul_le_mul_left (by linarith) hpc
    · have := h4 hxy hst a b c d
      simp only at this
      exact le_of_mul_le_mul_left (by linarith) hpc
  · rintro ⟨h3, h4⟩ q
    refine h2.2 ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst a b c d => ?_⟩ _
    · have := mul_le_mul_of_nonneg_left (h3 t ht hx hy) hpc.le
      simp only at this ⊢
      linarith
    · have := mul_le_mul_of_nonneg_left (h4 hxy hst a b c d) hpc.le
      simp only at this ⊢
      linarith

/-- **Theorem 3.3.6(e)** (Topkis, p. 122), as an equivalence: let demand be a constant `u`, and let
the other costs be `k(t) + q · x`. The set of optimal decisions is increasing in `(t, X)` for each
vector `q` if and only if the production cost `c(u, x, t)` is submodular in `x` and has decreasing
differences in `(x, t)`. -/
theorem theorem_3_3_6_e {ι τ : Type*} [Fintype ι] [Lattice τ] {c : ℝ → (ι → ℝ) → τ → ℝ}
    {k : τ → ℝ} {p u : ℝ} {X : Set (ι → ℝ)} {T : Set τ} (hX : IsSublattice X) :
    (∀ q : ι → ℝ, ArgmaxIncreasing (fun x t => firmProfit (fun _ _ _ => u) c
      (fun x t => k t + ∑ i, q i * x i) p x t) X T) ↔
      (∀ t ∈ T, SubmodularOn (fun x => c u x t) X) ∧
        DecreasingDiffOn (fun x t => c u x t) (X ×ˢ T) := by
  have h1 : ∀ q : ι → ℝ, (fun (x : ι → ℝ) t => firmProfit (fun _ _ _ => u) c
      (fun x t => k t + ∑ i, q i * x i) p x t) =
        fun x t => (p * u - c u x t - k t) + ∑ i, (-q i) * x i := by
    intro q
    funext x t
    simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
    ring
  have h2 := necessity_iff (f := fun x t => p * u - c u x t - k t) (T := T) hX
  simp only [h1]
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h2.1 fun q => by
      have h5 := h fun i => -q i
      simpa only [neg_neg] using h5
    refine ⟨fun t ht => submodularOn_iff.2 fun x hx y hy => ?_,
      decreasingDiffOn_iff.2 fun x y s t hxy hst a b c d => ?_⟩
    · have := h3 t ht hx hy
      simp only at this
      linarith
    · have := h4 hxy hst a b c d
      simp only at this
      linarith
  · rintro ⟨h3, h4⟩ q
    refine h2.2 ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst a b c d => ?_⟩ _
    · have := submodularOn_iff.1 (h3 t ht) hx hy
      simp only
      linarith
    · have := decreasingDiffOn_iff.1 h4 hxy hst a b c d
      simp only at this ⊢
      linarith

/-! ### Parts (c) and (d) -/

/-- The step "letting `c` be sufficiently small" in the proof of Theorem 3.3.6(c) (Topkis, p. 123),
with `s` for `p' - c` and `g` for the difference of the two prices. -/
theorem necessity_scaling {g a b : ℝ} (hg : 0 < g) (h : ∀ s, 0 ≤ s → s * a ≤ (s + g) * b) :
    0 ≤ b ∧ a ≤ b := by
  have h0 : 0 ≤ b := by
    have h1 := h 0 le_rfl
    rw [zero_mul, zero_add] at h1
    exact nonneg_of_mul_nonneg_right h1 hg
  refine ⟨h0, ?_⟩
  by_contra hab
  rw [not_le] at hab
  have h1 : 0 < a - b := sub_pos.2 hab
  have h2 := h ((g * b + 1) / (a - b)) (div_nonneg (by nlinarith) h1.le)
  have h3 : (g * b + 1) / (a - b) * (a - b) = g * b + 1 := div_mul_cancel₀ _ h1.ne'
  nlinarith

/-- For two prices `p ≤ r` that are at least `c`, the increments `a` and `b` of demand at the two
prices give ordered increments of the operating profit. -/
theorem necessity_margin {p r c a b : ℝ} (hc : c ≤ p) (hpr : p ≤ r) (hb : 0 ≤ b) (hab : a ≤ b) :
    (p - c) * a ≤ (r - c) * b := by
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hab), mul_nonneg (sub_nonneg.2 hpr) hb]

/-- **Theorem 3.3.6(c), corrected** (Topkis, p. 122). Let the production cost be `c z` and let the
other costs be `k(t) + q · x`. Suppose that for each vector `q`, each unit cost `c` and each
sublattice of `X` the set of optimal decisions is increasing in the price, for the prices in `P`
that are at least `c`. Then demand has increasing differences in `(p, x)`, and it is increasing in
`x` at each price in `P` that is not the least one. -/
theorem theorem_3_3_6_c {ι τ : Type*} [Fintype ι] {μ : ℝ → (ι → ℝ) → τ → ℝ} {k : τ → ℝ}
    {P : Set ℝ} {X : Set (ι → ℝ)} {t : τ}
    (h : ∀ (q : ι → ℝ) (c : ℝ), ∀ X' ⊆ X, IsSublattice X' → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c ≤ p₁ →
      p₁ ≤ p₂ → InducedLE
        (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x t => k t + ∑ i, q i * x i)
          p₁ x t) X')
        (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x t => k t + ∑ i, q i * x i)
          p₂ x t) X')) :
    (∀ p ∈ P, (∃ r ∈ P, r < p) → MonotoneOn (fun x => μ p x t) X) ∧
      IncreasingDiffOn (fun p x => μ p x t) (P ×ˢ X) := by
  have h1 : ∀ c, IncreasingDiffOn (fun x p => (p - c) * μ p x t - k t) (X ×ˢ (P ∩ Set.Ici c)) := by
    intro c
    refine theorem_2_8_11_solutions fun q X' hX' hs _ p₁ hp₁ p₂ hp₂ hp => ?_
    have h2 := h (fun i => -q i) c X' hX' hs p₁ hp₁.1.1 p₂ hp₂.1.1 hp₁.1.2 hp
    have h3 : ∀ p : ℝ, (fun x : ι → ℝ => firmProfit μ (fun z _ _ => c * z)
        (fun x t => k t + ∑ i, -q i * x i) p x t) =
          fun x => (p - c) * μ p x t - k t + ∑ i, q i * x i := by
      intro p
      funext x
      simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [h3, h3] at h2
    exact h2
  have key : ∀ p ∈ P, ∀ r ∈ P, p < r → ∀ x ∈ X, ∀ y ∈ X, x ≤ y →
      0 ≤ μ r y t - μ r x t ∧ μ p y t - μ p x t ≤ μ r y t - μ r x t := by
    intro p hp r hr hpr x hx y hy hxy
    refine necessity_scaling (sub_pos.2 hpr) fun s hs => ?_
    have h2 := h1 (p - s) hxy hpr.le ⟨hx, hp, by simpa using hs⟩ ⟨hy, hp, by simpa using hs⟩
      ⟨hx, hr, by simp only [Set.mem_Ici]; linarith⟩ ⟨hy, hr, by simp only [Set.mem_Ici]; linarith⟩
    simp only at h2
    linarith
  refine ⟨fun p hp ⟨r, hr, hrp⟩ x hx y hy hxy => sub_nonneg.1 (key r hr p hp hrp x hx y hy hxy).1,
    fun p r x y hpr hxy a _ _ d => ?_⟩
  rcases hpr.eq_or_lt with rfl | hpr
  · exact le_rfl
  · exact (key p a.1 r d.1 hpr x a.2 y d.2 hxy).2

/-- **The converse of the corrected Theorem 3.3.6(c)**, for a demand that is supermodular in the
decision. So the hypotheses of `theorem_3_3_6_c` can be satisfied, and its conclusion cannot be
improved. -/
theorem theorem_3_3_6_c_converse {ι τ : Type*} [Fintype ι] {μ : ℝ → (ι → ℝ) → τ → ℝ} {k : τ → ℝ}
    {P : Set ℝ} {X : Set (ι → ℝ)} {t : τ} (hs : ∀ p ∈ P, SupermodularOn (fun x => μ p x t) X)
    (hm : ∀ p ∈ P, (∃ r ∈ P, r < p) → MonotoneOn (fun x => μ p x t) X)
    (hd : IncreasingDiffOn (fun p x => μ p x t) (P ×ˢ X)) (q : ι → ℝ) (c : ℝ) :
    ∀ X' ⊆ X, IsSublattice X' → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c ≤ p₁ → p₁ ≤ p₂ → InducedLE
      (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x t => k t + ∑ i, q i * x i)
        p₁ x t) X')
      (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x t => k t + ∑ i, q i * x i)
        p₂ x t) X') := by
  intro X' hX' hs' p₁ hp₁ p₂ hp₂ hc hp
  have h3 : ∀ p : ℝ, (fun x : ι → ℝ => firmProfit μ (fun z _ _ => c * z)
      (fun x t => k t + ∑ i, q i * x i) p x t) =
        fun x => (p - c) * μ p x t - k t + ∑ i, -q i * x i := by
    intro p
    funext x
    simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [h3, h3]
  have hsub : ({p₁, p₂} : Set ℝ) ⊆ P := by
    rintro p (rfl | rfl) <;> assumption
  have hcp : ∀ p ∈ ({p₁, p₂} : Set ℝ), c ≤ p := by
    rintro p (rfl | rfl)
    exacts [hc, hc.trans hp]
  refine (necessity_iff (f := fun x p => (p - c) * μ p x t - k t) (T := {p₁, p₂}) hs').2
    ⟨fun p hp' x hx y hy => ?_, fun x y p r hxy hpr a _ _ d => ?_⟩ (fun i => -q i) X' subset_rfl X'
    subset_rfl hs' hs' (inducedLE_self_iff.2 hs') p₁ (.inl rfl) p₂ (.inr rfl) hp
  · have h1 := mul_le_mul_of_nonneg_left (hs p (hsub hp') (hX' hx) (hX' hy))
      (sub_nonneg.2 (hcp p hp'))
    simp only at h1 ⊢
    linarith
  · rcases hpr.eq_or_lt with rfl | hpr
    · exact le_of_eq (by ring)
    have h1 := hm r (hsub d.2) ⟨p, hsub a.2, hpr⟩ (hX' a.1) (hX' d.1) hxy
    have h2 := hd hpr.le hxy ⟨hsub a.2, hX' a.1⟩ ⟨hsub d.2, hX' a.1⟩ ⟨hsub a.2, hX' d.1⟩
      ⟨hsub d.2, hX' d.1⟩
    simp only at h1 h2
    have h3 := necessity_margin (hcp p a.2) hpr.le (sub_nonneg.2 h1)
      (a := μ p y t - μ p x t) (by linarith)
    simp only
    linarith

/-- **Theorem 3.3.6(c) as printed is false**: demand need not be increasing in the decision at the
least price. For the prices `0` and `1`, one decision variable in `[0, 1]`, and the positive demand
`5 + (2 p - 1) x`, all hypotheses hold, but at the price `0` demand decreases in `x`. -/
theorem theorem_3_3_6_c_printed_false :
    ∃ (μ : ℝ → (Fin 1 → ℝ) → Unit → ℝ) (P : Set ℝ) (X : Set (Fin 1 → ℝ)),
      (∀ p ∈ P, ∀ x ∈ X, 0 < μ p x ()) ∧
      (∀ (q : Fin 1 → ℝ) (c : ℝ), ∀ X' ⊆ X, IsSublattice X' → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c ≤ p₁ →
        p₁ ≤ p₂ → InducedLE
          (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x _ => 0 + ∑ i, q i * x i)
            p₁ x ()) X')
          (argmaxOn (fun x => firmProfit μ (fun z _ _ => c * z) (fun x _ => 0 + ∑ i, q i * x i)
            p₂ x ()) X')) ∧
      ¬ ∀ p ∈ P, MonotoneOn (fun x => μ p x ()) X := by
  refine ⟨fun p x _ => 5 + (2 * p - 1) * x 0, {0, 1}, Set.Icc 0 1, ?_, ?_, fun h => ?_⟩
  · rintro p (rfl | rfl) x hx
    · linarith [hx.2 0, show (1 : Fin 1 → ℝ) 0 = 1 from rfl]
    · linarith [hx.1 0, show (0 : Fin 1 → ℝ) 0 = 0 from rfl]
  · refine theorem_3_3_6_c_converse (k := fun _ => 0) (fun p _ x _ y _ => ?_) ?_ ?_
    · have h1 := firm_max_add_min_mul (2 * p - 1) (x 0) (y 0)
      simp only [Pi.sup_apply, Pi.inf_apply]
      linarith
    · rintro p (rfl | rfl) ⟨r, rfl | rfl, hr⟩ x _ y _ hxy
      · exact absurd hr (lt_irrefl _)
      · exact absurd hr (by norm_num)
      · simp only
        linarith [hxy 0]
      · exact absurd hr (lt_irrefl _)
    · intro p r x y hpr hxy _ _ _ _
      simp only
      nlinarith [mul_nonneg (sub_nonneg.2 hpr) (sub_nonneg.2 (hxy 0))]
  · have h1 := h 0 (.inl rfl) (a := 0) ⟨le_rfl, zero_le_one⟩ (b := 1) ⟨zero_le_one, le_rfl⟩
      zero_le_one
    simp only [Pi.zero_apply, Pi.one_apply] at h1
    norm_num at h1

/-- Two prices suffice for increasing differences: if for each linear perturbation `q p` the sets of
maximizers on `{a, b}` are ordered, then so are the increments. -/
theorem necessity_two_prices {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ q : ℝ, InducedLE (argmaxOn (fun p => f p + q * p) {a, b})
      (argmaxOn (fun p => g p + q * p) {a, b})) : f b - f a ≤ g b - g a := by
  by_contra hcon
  rw [not_le] at hcon
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : (f b - f a) / (b - a) * (b - a) = f b - f a := div_mul_cancel₀ _ hba.ne'
  have h2 := h (-((f b - f a) / (b - a)))
  set s := (f b - f a) / (b - a)
  have h3 : b ∈ argmaxOn (fun p => f p + -s * p) {a, b} := by
    refine ⟨.inr rfl, ?_⟩
    rintro p (rfl | rfl)
    · simp only
      linarith
    · exact le_rfl
  have h4 : a ∈ argmaxOn (fun p => g p + -s * p) {a, b} := by
    refine ⟨.inl rfl, ?_⟩
    rintro p (rfl | rfl)
    · exact le_rfl
    · simp only
      linarith
  have h5 := (h2 h3 h4).2.2 a (.inl rfl)
  rw [sup_eq_left.2 hab.le] at h5
  simp only at h5
  linarith

/-- **Theorem 3.3.6(d), corrected** (Topkis, p. 122), as an equivalence. Let the production cost be
`c z` and let demand be `μ(p, x, t) + q`. For each number `q`, each unit cost `c` and each set `P'`
of prices in `P` that are at least `c`, the set of optimal prices is increasing in `t`, if and only
if `μ` has increasing differences in `(p, t)` and is increasing in `t` at each price in `P` that is
not the least one. -/
theorem theorem_3_3_6_d {α τ : Type*} [Lattice τ] {μ : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {P : Set ℝ}
    {T : Set τ} {x : α} :
    (∀ q c : ℝ, ∀ P' ⊆ P, (∀ p ∈ P', c ≤ p) → ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≤ t₂ → InducedLE
      (argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z) k p x t₁) P')
      (argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z) k p x t₂)
        P')) ↔
      (∀ p ∈ P, (∃ r ∈ P, r < p) → MonotoneOn (fun t => μ p x t) T) ∧
        IncreasingDiffOn (fun p t => μ p x t) (P ×ˢ T) := by
  have h0 : ∀ (q c : ℝ) (P' : Set ℝ) (t : τ),
      argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z) k p x t) P' =
        argmaxOn (fun p => (p - c) * μ p x t + q * p) P' := fun q c P' t =>
    necessity_argmax_congr (-(q * c) - k x t) fun p _ => by
      simp only [firmProfit]
      ring
  simp only [h0]
  constructor
  · intro h
    have key : ∀ p ∈ P, ∀ r ∈ P, p < r → ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
        0 ≤ μ r x t - μ r x s ∧ μ p x t - μ p x s ≤ μ r x t - μ r x s := by
      intro p hp r hr hpr s hs t ht hst
      refine necessity_scaling (sub_pos.2 hpr) fun u hu => ?_
      have h1 := necessity_two_prices (f := fun y => (y - (p - u)) * μ y x s)
        (g := fun y => (y - (p - u)) * μ y x t) hpr fun q => h q (p - u) {p, r}
          (by rintro y (rfl | rfl) <;> assumption)
          (by rintro y (rfl | rfl) <;> linarith) s hs t ht hst
      linarith
    refine ⟨fun p hp ⟨r, hr, hrp⟩ s hs t ht hst =>
      sub_nonneg.1 (key r hr p hp hrp s hs t ht hst).1, fun p r s t hpr hst a _ _ d => ?_⟩
    rcases hpr.eq_or_lt with rfl | hpr
    · exact le_rfl
    · exact (key p a.1 r d.1 hpr s a.2 t d.2 hst).2
  · rintro ⟨hm, hd⟩ q c P' hP' hc t₁ ht₁ t₂ ht₂ ht
    refine problems_inducedLE (inducedLE_self_iff.2 (LinearOrder.isSublattice P'))
      fun p hp r hr => ?_
    rcases le_total p r with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]
      exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
    · rw [inf_eq_right.2 h, sup_eq_left.2 h]
      rcases h.eq_or_lt with rfl | h
      · exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
      have h1 := hm p (hP' hp) ⟨r, hP' hr, h⟩ ht₁ ht₂ ht
      have h2 := hd h.le ht ⟨hP' hr, ht₁⟩ ⟨hP' hp, ht₁⟩ ⟨hP' hr, ht₂⟩ ⟨hP' hp, ht₂⟩
      simp only at h1 h2
      have h3 := necessity_margin (hc r hr) h.le (sub_nonneg.2 h1)
        (a := μ r x t₂ - μ r x t₁) (by linarith)
      exact ⟨fun h4 => by linarith, fun h4 => by linarith⟩

/-- **Theorem 3.3.6(d) as printed is false**: demand need not be increasing in the parameter at the
least price. For the prices `0` and `1` and the positive demand `5 + (2 p - 1) t`, `t` in `[0, 1]`,
all hypotheses hold, but at the price `0` demand decreases in `t`. -/
theorem theorem_3_3_6_d_printed_false :
    ∃ (μ : ℝ → Unit → ℝ → ℝ) (P T : Set ℝ),
      (∀ p ∈ P, ∀ t ∈ T, 0 < μ p () t) ∧
      (∀ q c : ℝ, ∀ P' ⊆ P, (∀ p ∈ P', c ≤ p) → ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≤ t₂ → InducedLE
        (argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z)
          (fun _ _ => 0) p () t₁) P')
        (argmaxOn (fun p => firmProfit (fun p x t => μ p x t + q) (fun z _ _ => c * z)
          (fun _ _ => 0) p () t₂) P')) ∧
      ¬ ∀ p ∈ P, MonotoneOn (fun t => μ p () t) T := by
  refine ⟨fun p _ t => 5 + (2 * p - 1) * t, {0, 1}, Set.Icc 0 1, ?_, theorem_3_3_6_d.2 ⟨?_, ?_⟩,
    fun h => ?_⟩
  · rintro p (rfl | rfl) t ht
    · linarith [ht.2]
    · linarith [ht.1]
  · rintro p (rfl | rfl) ⟨r, rfl | rfl, hr⟩ s _ t _ hst
    · exact absurd hr (lt_irrefl _)
    · exact absurd hr (by norm_num)
    · simp only
      linarith
    · exact absurd hr (lt_irrefl _)
  · intro p r s t hpr hst _ _ _ _
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 hpr) (sub_nonneg.2 hst)]
  · have h1 := h 0 (.inl rfl) (a := 0) ⟨le_rfl, zero_le_one⟩ (b := 1) ⟨zero_le_one, le_rfl⟩
      zero_le_one
    norm_num at h1

/-! ### Part (f) -/

/-- The linear demand of Theorem 3.3.6(f) (Topkis, p. 123). -/
def linearDemand {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (e : ℝ)
    (x : ι → ℝ) (t : κ → ℝ) : ℝ :=
  ∑ i, a i * x i + ∑ j, b j * t j + e

/-- A change of one coordinate of the vector in a linear form. -/
theorem necessity_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a x : ι → ℝ) (i : ι) (s : ℝ) :
    ∑ j, a j * (x + Pi.single i s : ι → ℝ) j = ∑ j, a j * x j + a i * s := by
  simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]

/-- **Theorem 3.3.6(f) on orthants** (Topkis, p. 123), as an equivalence. Let demand be linear and
strictly increasing in `(x, t)`, and let the production cost `c(z)` be continuous. The decision and
the parameter have the lower bounds `x₀` and `t₀` only. The set of optimal decisions is increasing
in `t` for each sublattice of feasible decisions and for each vector `q` if and only if the
production cost is concave on the set of all levels of demand. -/
theorem theorem_3_3_6_f {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {a : ι → ℝ}
    {b : κ → ℝ} {e p : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {c : ℝ → ℝ} {k : (κ → ℝ) → ℝ}
    {x₀ : ι → ℝ} {t₀ : κ → ℝ} (hc : ContinuousOn c (Set.Ici (linearDemand a b e x₀ t₀))) :
    (∀ q : ι → ℝ, ∀ X' ⊆ Set.Ici x₀, IsSublattice X' → X'.Nonempty → ∀ t₁ ∈ Set.Ici t₀,
      ∀ t₂ ∈ Set.Ici t₀, t₁ ≤ t₂ → InducedLE
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand a b e) (fun z _ _ => c z)
          (fun x t => k t + ∑ i, q i * x i) p x t₁) X')
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand a b e) (fun z _ _ => c z)
          (fun x t => k t + ∑ i, q i * x i) p x t₂) X')) ↔
      ConcaveOn ℝ (Set.Ici (linearDemand a b e x₀ t₀)) c := by
  classical
  have h1 : ∀ (q : ι → ℝ) (t : κ → ℝ), (fun x : ι → ℝ => firmProfit (fun _ => linearDemand a b e)
      (fun z _ _ => c z) (fun x t => k t + ∑ i, q i * x i) p x t) =
        fun x => (p * linearDemand a b e x t - c (linearDemand a b e x t) - k t) +
          ∑ i, -q i * x i := by
    intro q t
    funext x
    simp only [firmProfit, neg_mul, Finset.sum_neg_distrib]
    ring
  simp only [h1]
  constructor
  · intro h
    have h2 : IncreasingDiffOn (fun x t => p * linearDemand a b e x t -
        c (linearDemand a b e x t) - k t) (Set.Ici x₀ ×ˢ Set.Ici t₀) :=
      theorem_2_8_11_solutions fun q X' hX' hs hne t₁ ht₁ t₂ ht₂ ht => by
        have h3 := h (fun i => -q i) X' hX' hs hne t₁ ht₁.1 t₂ ht₂.1 ht
        simpa only [neg_neg] using h3
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨j⟩ := ‹Nonempty κ›
    have h4 : ConvexOn ℝ (Set.Ici (linearDemand a b e x₀ t₀)) fun z => -c z := by
      refine convexOn_of_midpoint (convex_Ici _) (hc.neg.mono interior_subset)
        fun y hy z _ hyz => ?_
      set m := linearDemand a b e x₀ t₀ with hm
      have hy : m ≤ y := hy
      have hs : 0 ≤ (y - m) / a i := div_nonneg (sub_nonneg.2 hy) (ha i).le
      have hu : 0 ≤ (z - y) / 2 / a i := div_nonneg (by linarith) (ha i).le
      have hv : 0 ≤ (z - y) / 2 / b j := div_nonneg (by linarith) (hb j).le
      have k1 : a i * ((y - m) / a i) = y - m := mul_div_cancel₀ _ (ha i).ne'
      have k2 : a i * ((z - y) / 2 / a i) = (z - y) / 2 := mul_div_cancel₀ _ (ha i).ne'
      have k3 : b j * ((z - y) / 2 / b j) = (z - y) / 2 := mul_div_cancel₀ _ (hb j).ne'
      have l1 : x₀ ≤ x₀ + Pi.single i ((y - m) / a i) :=
        le_add_of_nonneg_right (Pi.single_nonneg.2 hs)
      have l2 : x₀ + Pi.single i ((y - m) / a i) ≤
          x₀ + Pi.single i ((y - m) / a i) + Pi.single i ((z - y) / 2 / a i) :=
        le_add_of_nonneg_right (Pi.single_nonneg.2 hu)
      have l3 : t₀ ≤ t₀ + Pi.single j ((z - y) / 2 / b j) :=
        le_add_of_nonneg_right (Pi.single_nonneg.2 hv)
      have h5 := h2 l2 l3 ⟨l1, Set.mem_Ici.2 le_rfl⟩
        ⟨l1.trans l2, Set.mem_Ici.2 le_rfl⟩ ⟨l1, l3⟩ ⟨l1.trans l2, l3⟩
      have e1 : linearDemand a b e (x₀ + Pi.single i ((y - m) / a i)) t₀ = y := by
        simp only [linearDemand, necessity_sum_single, k1] at hm ⊢
        linarith
      have e2 : linearDemand a b e (x₀ + Pi.single i ((y - m) / a i) +
          Pi.single i ((z - y) / 2 / a i)) t₀ = (y + z) / 2 := by
        simp only [linearDemand, necessity_sum_single, k1, k2] at hm ⊢
        linarith
      have e3 : linearDemand a b e (x₀ + Pi.single i ((y - m) / a i))
          (t₀ + Pi.single j ((z - y) / 2 / b j)) = (y + z) / 2 := by
        simp only [linearDemand, necessity_sum_single, k1, k3] at hm ⊢
        linarith
      have e4 : linearDemand a b e (x₀ + Pi.single i ((y - m) / a i) +
          Pi.single i ((z - y) / 2 / a i)) (t₀ + Pi.single j ((z - y) / 2 / b j)) = z := by
        simp only [linearDemand, necessity_sum_single, k1, k2, k3] at hm ⊢
        linarith
      simp only [e1, e2, e3, e4] at h5
      linarith
    exact neg_convexOn_iff.1 h4
  · intro h q X' hX' hs _ t₁ ht₁ t₂ ht₂ ht
    have mono : ∀ x y : ι → ℝ, ∀ s t : κ → ℝ, x ≤ y → s ≤ t →
        linearDemand a b e x s ≤ linearDemand a b e y t := by
      intro x y s t hxy hst
      have h3 : ∑ i, a i * x i ≤ ∑ i, a i * y i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (ha i).le
      have h4 : ∑ j, b j * s j ≤ ∑ j, b j * t j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hst j) (hb j).le
      simp only [linearDemand]
      linarith
    have sumv : ∀ {ν : Type _} [Fintype ν] (d v w : ν → ℝ),
        ∑ i, d i * (v ⊔ w) i + ∑ i, d i * (v ⊓ w) i = ∑ i, d i * v i + ∑ i, d i * w i := by
      intro ν _ d v w
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := firm_max_add_min_mul (d i) (v i) (w i)
      simpa only [Pi.sup_apply, Pi.inf_apply] using this
    refine (necessity_iff (f := fun x t => p * linearDemand a b e x t -
      c (linearDemand a b e x t) - k t) (T := Set.Ici t₀) hs).2 ⟨fun t ht' x hx y hy => ?_,
        fun x y s t hxy hst k1 _ _ k4 => ?_⟩ (fun i => -q i) X' subset_rfl X' subset_rfl hs hs
        (inducedLE_self_iff.2 hs) t₁ ht₁ t₂ ht₂ ht
    · have h3 := sumv a x y
      have h4 := profit_convex_increment h.neg (a := linearDemand a b e (x ⊓ y) t)
        (b := linearDemand a b e x t) (d := linearDemand a b e (x ⊔ y) t)
        (mono _ _ _ _ (hX' (hs.infClosed hx hy)) ht') (mono _ _ _ _ (hX' (hs.supClosed hx hy)) ht')
        (mono _ _ _ _ inf_le_left le_rfl) (mono _ _ _ _ le_sup_left le_rfl)
      have h5 : linearDemand a b e (x ⊓ y) t + linearDemand a b e (x ⊔ y) t -
          linearDemand a b e x t = linearDemand a b e y t := by
        simp only [linearDemand]
        linarith
      rw [h5] at h4
      simp only [Pi.neg_apply] at h4
      have h6 : p * (linearDemand a b e (x ⊓ y) t + linearDemand a b e (x ⊔ y) t) =
          p * (linearDemand a b e x t + linearDemand a b e y t) := by
        rw [← h5]
        ring
      linarith
    · have h4 := profit_convex_increment h.neg (a := linearDemand a b e x s)
        (b := linearDemand a b e y s) (d := linearDemand a b e y t)
        (mono _ _ _ _ (hX' k1.1) k1.2) (mono _ _ _ _ (hX' k4.1) k4.2)
        (mono _ _ _ _ hxy le_rfl) (mono _ _ _ _ le_rfl hst)
      have h5 : linearDemand a b e x s + linearDemand a b e y t - linearDemand a b e y s =
          linearDemand a b e x t := by
        simp only [linearDemand]
        ring
      have h6 : p * (linearDemand a b e x s + linearDemand a b e y t) =
          p * (linearDemand a b e x t + linearDemand a b e y s) := by
        rw [← h5]
        ring
      rw [h5] at h4
      simp only [Pi.neg_apply] at h4
      simp only
      linarith

/-- **Theorem 3.3.6(f)** (Topkis, p. 123) for all vectors `x` in `ℝⁿ` and `t` in `ℝᵐ`: if demand is
linear and strictly increasing in `(x, t)`, the production cost `c(z)` is continuous, and the set of
optimal decisions is increasing in `t` for each nonempty sublattice of feasible decisions and for
each vector `q`, then `c` is concave. -/
theorem theorem_3_3_6_f_univ {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {a : ι → ℝ} {b : κ → ℝ} {e p : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {c : ℝ → ℝ}
    {k : (κ → ℝ) → ℝ} (hc : Continuous c)
    (h : ∀ q : ι → ℝ, ∀ X' : Set (ι → ℝ), IsSublattice X' → X'.Nonempty → ∀ t₁ t₂ : κ → ℝ,
      t₁ ≤ t₂ → InducedLE
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand a b e) (fun z _ _ => c z)
          (fun x t => k t + ∑ i, q i * x i) p x t₁) X')
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand a b e) (fun z _ _ => c z)
          (fun x t => k t + ∑ i, q i * x i) p x t₂) X')) :
    ConcaveOn ℝ Set.univ c := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have key : ∀ m : ℝ, ConcaveOn ℝ (Set.Ici m) c := by
    intro m
    have h1 : linearDemand a b e (0 + Pi.single i ((m - e) / a i)) 0 = m := by
      have k1 : a i * ((m - e) / a i) = m - e := mul_div_cancel₀ _ (ha i).ne'
      simp only [linearDemand, necessity_sum_single, k1, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero]
      ring
    have h2 := (theorem_3_3_6_f (p := p) (k := k) ha hb (e := e) (c := c)
      (x₀ := 0 + Pi.single i ((m - e) / a i)) (t₀ := 0) hc.continuousOn).1
        fun q X' _ hs hne t₁ _ t₂ _ ht => h q X' hs hne t₁ t₂ ht
    rwa [h1] at h2
  refine ⟨convex_univ, fun y _ z _ α β hα hβ hαβ => ?_⟩
  exact (key (y ⊓ z)).2 (Set.mem_Ici.2 inf_le_left) (Set.mem_Ici.2 inf_le_right) hα hβ hαβ

/-- **An instance of Theorem 3.3.6(f)** with a strictly concave cost: one decision, one parameter,
demand `x + t`, and `c(z) = -z²`. -/
theorem theorem_3_3_6_f_instance :
    ∀ q : Fin 1 → ℝ, ∀ X' ⊆ Set.Ici (0 : Fin 1 → ℝ), IsSublattice X' → X'.Nonempty →
      ∀ t₁ ∈ Set.Ici (0 : Fin 1 → ℝ), ∀ t₂ ∈ Set.Ici (0 : Fin 1 → ℝ), t₁ ≤ t₂ → InducedLE
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
          (fun z _ _ => -z ^ 2) (fun x _ => 0 + ∑ i, q i * x i) 1 x t₁) X')
        (argmaxOn (fun x => firmProfit (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
          (fun z _ _ => -z ^ 2) (fun x _ => 0 + ∑ i, q i * x i) 1 x t₂) X') := by
  refine (theorem_3_3_6_f (c := fun z => -z ^ 2) (k := fun _ => 0) (fun _ => one_pos)
    (fun _ => one_pos) (by fun_prop)).2 ⟨convex_Ici _, fun y _ z _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y - z))]

/-- **Theorem 3.3.6(f) as printed is false** if the set `T` of parameters may be any set, as in the
model of p. 103. For the two parameters `0` and `1`, demand `x + t`, and the production cost
`cos (2 π z)`, the set of optimal decisions does not depend on the parameter, so it is increasing;
the cost is continuous but not concave. -/
theorem theorem_3_3_6_f_printed_false :
    ∃ (c : ℝ → ℝ) (T : Set (Fin 1 → ℝ)), Continuous c ∧ T.Nontrivial ∧
      (∀ (p : ℝ) (q : Fin 1 → ℝ) (X' : Set (Fin 1 → ℝ)), IsSublattice X' → X'.Nonempty →
        ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≤ t₂ → InducedLE
          (argmaxOn (fun x => firmProfit (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
            (fun z _ _ => c z) (fun x _ => 0 + ∑ i, q i * x i) p x t₁) X')
          (argmaxOn (fun x => firmProfit (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
            (fun z _ _ => c z) (fun x _ => 0 + ∑ i, q i * x i) p x t₂) X')) ∧
      ¬ ConcaveOn ℝ Set.univ c := by
  refine ⟨fun z => Real.cos (z * (2 * Real.pi)), {0, 1}, by fun_prop,
    ⟨0, .inl rfl, 1, .inr rfl, zero_ne_one⟩, fun p q X' _ _ t₁ ht₁ t₂ ht₂ _ => ?_, fun h => ?_⟩
  · have hsub : ∀ S : Set (Fin 1 → ℝ), InducedLE S S := by
      intro S x hx y hy
      rcases le_total (x 0) (y 0) with h | h
      · have h' : x ≤ y := fun i => by rwa [Subsingleton.elim i 0]
        exact ⟨by rwa [inf_eq_left.2 h'], by rwa [sup_eq_right.2 h']⟩
      · have h' : y ≤ x := fun i => by rwa [Subsingleton.elim i 0]
        exact ⟨by rwa [inf_eq_right.2 h'], by rwa [sup_eq_left.2 h']⟩
    have key : ∀ t ∈ ({0, 1} : Set (Fin 1 → ℝ)), argmaxOn (fun x => firmProfit
        (fun _ => linearDemand (fun _ => 1) (fun _ => 1) 0)
          (fun z _ _ => Real.cos (z * (2 * Real.pi))) (fun x _ => 0 + ∑ i, q i * x i) p x t) X' =
        argmaxOn (fun x => p * x 0 - Real.cos (x 0 * (2 * Real.pi)) - q 0 * x 0) X' := by
      rintro t (rfl | rfl)
      · refine necessity_argmax_congr 0 fun x _ => ?_
        simp [firmProfit, linearDemand]
      · refine necessity_argmax_congr p fun x _ => ?_
        have h1 : (x 0 + 1) * (2 * Real.pi) = x 0 * (2 * Real.pi) + 2 * Real.pi := by ring
        simp only [firmProfit, linearDemand, Finset.univ_unique, Finset.sum_singleton,
          Fin.default_eq_zero, Fin.isValue, one_mul, Pi.one_apply, add_zero, zero_add, h1,
          Real.cos_add_two_pi]
        ring
    rw [key t₁ ht₁, key t₂ ht₂]
    exact hsub _
  · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 := h.2 (Set.mem_univ 0) (Set.mem_univ 1) h0 h0 (by norm_num)
    have h2 : ((1 : ℝ) / 2 * 0 + 1 / 2 * 1) * (2 * Real.pi) = Real.pi := by ring
    simp only [smul_eq_mul, h2, Real.cos_pi, zero_mul, one_mul, Real.cos_zero, Real.cos_two_pi]
      at h1
    norm_num at h1

end Topkis.MatchingFirm
