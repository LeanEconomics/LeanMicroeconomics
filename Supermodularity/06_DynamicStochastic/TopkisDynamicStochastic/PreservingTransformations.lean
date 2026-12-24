/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Layercake
import TopkisDynamicStochastic.StochasticOrderBasics
import TopkisSupermodularFunctions.ConvexComposition
import TopkisSupermodularFunctions.GeneralizedComposition
import TopkisSupermodularFunctions.IncreasingDifferences

/-!
# Supermodularity-preserving stochastic transformations (Topkis, Subsection 3.10.1, pp. 169-170)

* `theorem_3_10_1`: if `F_t` is stochastically increasing in `t`, and `f(x, t, w)` has increasing
  differences in `(x, w)` and is supermodular in `(x, t)`, then the expectation of `f(x, t, w)` is
  supermodular in `(x, t)`.
* `corollary_3_10_1`: the function `∫ f(x - w, t) dF_t(w)` on the line, with `f` concave in the
  first variable; `corollary_3_10_1_submodular` is the form used for costs.
* `corollary_3_10_2`: the function `∫ f(x + w, t) dF_t(w)` on `ℝⁿ`, with `f` convex in each `z_i`.

The book assumes on p. 169 that functions are Borel measurable and integrable with respect to
appropriate distribution functions. Here `f(x, t, w)` only has to be integrable with respect to
`F_t`, for the same `t`. The proof in the book also integrates a difference at `t''` with respect to
`F_{t'}`; `preserving_integrable` shows that this difference is integrable.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-- A nonnegative increasing function that is integrable for a distribution is integrable for each
stochastically smaller distribution. -/
theorem preserving_integrable_nonneg {E : Type*} [Preorder E] [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochLE μ ν) {D : E → ℝ}
    (hD : Monotone D) (hm : Measurable D) (h0 : ∀ w, 0 ≤ D w) (hi : Integrable D ν) :
    Integrable D μ := by
  have hset : ∀ s : ℝ, μ {w | s < D w} ≤ ν {w | s < D w} := fun s =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      (h (fun _ _ hab ha => lt_of_lt_of_le ha (hD hab)) (measurableSet_lt measurable_const hm))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
  have hν := hi.2
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)] at hν
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall h0) hm.aemeasurable] at hν ⊢
  exact lt_of_le_of_lt (lintegral_mono fun s => hset s) hν

/-- An increasing function that is integrable for a distribution, and that has an integrable lower
bound for a stochastically smaller distribution, is integrable for the smaller one. -/
theorem preserving_integrable {E : Type*} [Preorder E] [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochLE μ ν) {d D : E → ℝ}
    (hD : Monotone D) (hm : Measurable D) (hi : Integrable D ν) (hd : Integrable d μ)
    (hdD : ∀ w, d w ≤ D w) : Integrable D μ := by
  have h1 : Integrable (fun w => max (D w) 0) μ :=
    preserving_integrable_nonneg h (fun _ _ hab => max_le_max (hD hab) le_rfl)
      (hm.max measurable_const) (fun _ => le_max_right _ _) hi.pos_part
  refine (h1.add hd.abs).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  have h2 := hdD w
  have h3 := neg_abs_le (d w)
  have h4 := abs_nonneg (d w)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases le_total 0 (D w) with h5 | h5
  · rw [abs_of_nonneg h5, max_eq_left h5]
    linarith
  · rw [abs_of_nonpos h5, max_eq_right h5]
    linarith

/-- **Theorem 3.10.1** (Topkis, p. 169): let `F_t` be stochastically increasing in `t` on a subset
`T` of a chain, and let `f(x, t, w)` have increasing differences in `(x, w)` for each `t` and be
supermodular in `(x, t)` on `X × T` for each `w`. Then the expectation of `f(x, t, w)` with respect
to `F_t` is supermodular in `(x, t)` on `X × T`. The book has `X` in `ℝⁿ`, `T` in `ℝ` and `w` in
`ℝᵐ`. -/
theorem theorem_3_10_1 {α τ E : Type*} [Lattice α] [LinearOrder τ] [Preorder E] [MeasurableSpace E]
    {X : Set α} {T : Set τ} {μ : τ → Measure E} {f : α → τ → E → ℝ} (hX : IsSublattice X)
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hS : StochIncreasingOn μ T)
    (hd : ∀ t ∈ T, IncreasingDiffOn (fun x w => f x t w) (X ×ˢ Set.univ))
    (hf : ∀ w, SupermodularOn (fun p : α × τ => f p.1 p.2 w) (X ×ˢ T))
    (hm : ∀ x ∈ X, ∀ t ∈ T, Measurable (f x t))
    (hi : ∀ x ∈ X, ∀ t ∈ T, Integrable (f x t) (μ t)) :
    SupermodularOn (fun p : α × τ => ∫ w, f p.1 p.2 w ∂μ p.2) (X ×ˢ T) := by
  have key : ∀ x ∈ X, ∀ y ∈ X, ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      ∫ w, f x s w ∂μ s + ∫ w, f y t w ∂μ t ≤
        ∫ w, f (x ⊔ y) t w ∂μ t + ∫ w, f (x ⊓ y) s w ∂μ s := by
    intro x hx y hy s hs t ht hst
    have hj := hX.supClosed hx hy
    have hk := hX.infClosed hx hy
    have := hμ s hs
    have := hμ t ht
    have hD : Monotone fun w => f (x ⊔ y) t w - f y t w := by
      intro v w hvw
      have := hd t ht (le_sup_right : y ≤ x ⊔ y) hvw ⟨hy, trivial⟩ ⟨hj, trivial⟩ ⟨hy, trivial⟩
        ⟨hj, trivial⟩
      simp only at this ⊢
      linarith
    have hDm : Measurable fun w => f (x ⊔ y) t w - f y t w := (hm _ hj t ht).sub (hm y hy t ht)
    have hDi : Integrable (fun w => f (x ⊔ y) t w - f y t w) (μ t) :=
      (hi _ hj t ht).sub (hi y hy t ht)
    have hdi : Integrable (fun w => f x s w - f (x ⊓ y) s w) (μ s) :=
      (hi x hx s hs).sub (hi _ hk s hs)
    have hle : ∀ w, f x s w - f (x ⊓ y) s w ≤ f (x ⊔ y) t w - f y t w := by
      intro w
      have := hf w (x := (x, s)) ⟨hx, hs⟩ (y := (y, t)) ⟨hy, ht⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hst, inf_eq_left.2 hst] at this
      linarith
    have hle' := (stochIncreasingOn_iff.1 hS) s hs t ht hst
    have hDs : Integrable (fun w => f (x ⊔ y) t w - f y t w) (μ s) :=
      preserving_integrable hle' hD hDm hDi hdi hle
    have h1 : ∫ w, (f x s w - f (x ⊓ y) s w) ∂μ s ≤ ∫ w, (f (x ⊔ y) t w - f y t w) ∂μ s :=
      integral_mono hdi hDs hle
    have hpair : StochIncreasingOn μ {s, t} := by
      rw [stochIncreasingOn_iff] at hS ⊢
      have hsub : ∀ r ∈ ({s, t} : Set τ), r ∈ T := by
        rintro r (rfl | rfl)
        exacts [hs, ht]
      exact fun a ha b hb hab => hS a (hsub a ha) b (hsub b hb) hab
    have h2 : ∫ w, (f (x ⊔ y) t w - f y t w) ∂μ s ≤ ∫ w, (f (x ⊔ y) t w - f y t w) ∂μ t := by
      have h3 := (corollary_3_9_1_a (μ := μ) (T := {s, t}) (by
        rintro r (rfl | rfl)
        exacts [hμ _ hs, hμ _ ht])).1 hpair _ hD hDm (by
        rintro r (rfl | rfl)
        exacts [hDs, hDi])
      exact h3 (Or.inl rfl) (Or.inr rfl) hst
    rw [integral_sub (hi x hx s hs) (hi _ hk s hs)] at h1
    rw [integral_sub (hi _ hj t ht) (hi y hy t ht)] at h2
    linarith
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩
  simp only at hx hs hy ht
  rcases le_total s t with hst | hst
  · have := key x hx y hy s hs t ht hst
    simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hst, inf_eq_left.2 hst] using this
  · have := key y hy x hx t ht s hs hst
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hst, inf_eq_right.2 hst]
    rw [sup_comm x y, inf_comm x y]
    linarith

/-- Theorem 3.10.1 for submodular functions with decreasing differences in `(x, w)`. -/
theorem theorem_3_10_1_submodular {α τ E : Type*} [Lattice α] [LinearOrder τ] [Preorder E]
    [MeasurableSpace E] {X : Set α} {T : Set τ} {μ : τ → Measure E} {f : α → τ → E → ℝ}
    (hX : IsSublattice X) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hS : StochIncreasingOn μ T)
    (hd : ∀ t ∈ T, DecreasingDiffOn (fun x w => f x t w) (X ×ˢ Set.univ))
    (hf : ∀ w, SubmodularOn (fun p : α × τ => f p.1 p.2 w) (X ×ˢ T))
    (hm : ∀ x ∈ X, ∀ t ∈ T, Measurable (f x t))
    (hi : ∀ x ∈ X, ∀ t ∈ T, Integrable (f x t) (μ t)) :
    SubmodularOn (fun p : α × τ => ∫ w, f p.1 p.2 w ∂μ p.2) (X ×ˢ T) := by
  have := theorem_3_10_1 (f := fun x t w => -f x t w) hX hμ hS hd hf
    (fun x hx t ht => (hm x hx t ht).neg) fun x hx t ht => (hi x hx t ht).neg
  simpa only [SubmodularOn, integral_neg] using this

/-- For a concave `φ` on the line, `φ(x - w)` has increasing differences in `(x, w)`. -/
theorem preserving_concave_sub {φ : ℝ → ℝ} (h : ConcaveOn ℝ Set.univ φ) :
    IncreasingDiffOn (fun x w => φ (x - w)) Set.univ := by
  intro x y v w hxy hvw _ _ _ _
  have := convexOn_increment (φ := fun z => -φ z) h.neg (p := x - w) (q := x - v) (d := y - x)
    trivial trivial (by linarith) (by linarith)
  simp only [show x - w + (y - x) = y - w by ring, show x - v + (y - x) = y - v by ring] at this
  simp only
  linarith

/-- **Corollary 3.10.1** (Topkis, p. 170): if `F_t` is stochastically increasing on the line and
`f(z, t)` is supermodular in `(z, t)` and concave in `z`, then `∫ f(x - w, t) dF_t(w)` is
supermodular in `(x, t)`. -/
theorem corollary_3_10_1 {τ : Type*} [LinearOrder τ] {T : Set τ} {μ : τ → Measure ℝ}
    {f : ℝ → τ → ℝ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hS : StochIncreasingOn μ T)
    (hf : SupermodularOn (fun p : ℝ × τ => f p.1 p.2) (Set.univ ×ˢ T))
    (hc : ∀ t ∈ T, ConcaveOn ℝ Set.univ fun z => f z t)
    (hi : ∀ x, ∀ t ∈ T, Integrable (fun w => f (x - w) t) (μ t)) :
    SupermodularOn (fun p : ℝ × τ => ∫ w, f (p.1 - w) p.2 ∂μ p.2) (Set.univ ×ˢ T) := by
  refine theorem_3_10_1 (f := fun x t w => f (x - w) t) isSublattice_univ hμ hS ?_ ?_ ?_
    fun x _ t ht => hi x t ht
  · intro t ht x y v w hxy hvw _ _ _ _
    exact preserving_concave_sub (hc t ht) hxy hvw trivial trivial trivial trivial
  · rintro w ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩
    have := hf (x := (x - w, s)) ⟨trivial, hs⟩ (y := (y - w, t)) ⟨trivial, ht⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at this ⊢
    rwa [← max_sub_sub_right, ← min_sub_sub_right]
  · intro x _ t ht
    have h1 : Continuous fun z => f z t := by
      rw [← continuousOn_univ]
      exact (hc t ht).continuousOn isOpen_univ
    exact (h1.comp (continuous_const.sub continuous_id)).measurable

/-- **Corollary 3.10.1** for costs (Topkis, p. 170; used on p. 172): if `f(z, t)` is submodular in
`(z, t)` and convex in `z`, then `∫ f(x - w, t) dF_t(w)` is submodular in `(x, t)`. -/
theorem corollary_3_10_1_submodular {τ : Type*} [LinearOrder τ] {T : Set τ} {μ : τ → Measure ℝ}
    {f : ℝ → τ → ℝ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hS : StochIncreasingOn μ T)
    (hf : SubmodularOn (fun p : ℝ × τ => f p.1 p.2) (Set.univ ×ˢ T))
    (hc : ∀ t ∈ T, ConvexOn ℝ Set.univ fun z => f z t)
    (hi : ∀ x, ∀ t ∈ T, Integrable (fun w => f (x - w) t) (μ t)) :
    SubmodularOn (fun p : ℝ × τ => ∫ w, f (p.1 - w) p.2 ∂μ p.2) (Set.univ ×ˢ T) := by
  have := corollary_3_10_1 (f := fun z t => -f z t) hμ hS hf (fun t ht => (hc t ht).neg)
    fun x t ht => (hi x t ht).neg
  simpa only [SubmodularOn, integral_neg] using this

/-- **Corollary 3.10.2** (Topkis, p. 170): if `F_t` is stochastically increasing on `ℝⁿ` and
`f(z, t)` is supermodular in `(z, t)` and convex in each `z_i`, then `∫ f(x + w, t) dF_t(w)` is
supermodular in `(x, t)`. -/
theorem corollary_3_10_2 {ι τ : Type*} [Finite ι] [DecidableEq ι] [LinearOrder τ] {T : Set τ}
    {μ : τ → Measure (ι → ℝ)} {f : (ι → ℝ) → τ → ℝ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t))
    (hS : StochIncreasingOn μ T)
    (hf : SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) (Set.univ ×ˢ T))
    (hc : ∀ t ∈ T, ∀ i z, ConvexOn ℝ Set.univ fun a => f (Function.update z i a) t)
    (hm : ∀ t ∈ T, Measurable fun z => f z t)
    (hi : ∀ x, ∀ t ∈ T, Integrable (fun w => f (x + w) t) (μ t)) :
    SupermodularOn (fun p : (ι → ℝ) × τ => ∫ w, f (p.1 + w) p.2 ∂μ p.2) (Set.univ ×ˢ T) := by
  refine theorem_3_10_1 (f := fun x t w => f (x + w) t) isSublattice_univ hμ hS ?_ ?_ ?_
    fun x _ t ht => hi x t ht
  · intro t ht x y v w hxy hvw _ _ _ _
    have hsm : SupermodularOn (fun z => f z t) Set.univ := by
      intro a _ b _
      have := hf (x := (a, t)) ⟨trivial, ht⟩ (y := (b, t)) ⟨trivial, ht⟩
      simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] using this
    have hid := theorem_2_6_1 hsm
    rw [← Set.pi_univ Set.univ] at hid
    have := increment_le_of_increasingDiff_convex (G := fun z => f z t) hid
      (fun i z _ => hc t ht i z) (u := x + v) (v := y + v) (δ := w - v) (by simp) (by simp)
      (by simp) (by simp) (by gcongr) (sub_nonneg.2 hvw)
    simp only [show x + v + (w - v) = x + w by abel, show y + v + (w - v) = y + w by abel] at this
    exact this
  · rintro w ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩
    have := hf (x := (x + w, s)) ⟨trivial, hs⟩ (y := (y + w, t)) ⟨trivial, ht⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at this ⊢
    rwa [sup_add, inf_add]
  · intro x _ t ht
    exact (hm t ht).comp (measurable_const.add measurable_id)

end Topkis.DynamicStochastic
