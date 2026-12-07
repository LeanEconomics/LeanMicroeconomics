import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Bases
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixMC.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Mathematical Appendix M.C: concave and quasiconcave functions

MWG, Section M.C, pp. 930-935. Functions are `f : ℝ^N → ℝ` (`Fin N → ℝ`), studied on a convex
domain `A`; the gradient `∇f(x)` is the derivative `f' x : (Fin N → ℝ) →L[ℝ] ℝ`, so that
`∇f(x)·z = f' x z`.

* Definition M.C.1 is Mathlib's `ConcaveOn`/`StrictConcaveOn` (bridges `definition_M_C_1`,
  `definition_M_C_1_strict`); (M.C.2) is finite Jensen; convexity is concavity of `-f`.
* Theorem M.C.1: concavity is the gradient inequality `f(x + z) ≤ f(x) + ∇f(x)·z` (both
  directions; the strict inequality gives strict concavity), with the convex analogue.
  Only differentiability at the points of `A` is used (the book assumes `C¹`).
* Definition M.C.3: quasiconcavity is Mathlib's `QuasiconcaveOn`; strict quasiconcavity and
  quasiconvexity are defined here; (M.C.7) is the minimum form.
* Theorem M.C.3: all three assertions, including sufficiency of (M.C.8) (the book proves only
  necessity), the strict sufficiency, and the strict necessity under `∇f ≠ 0` on an open `A`;
  the cube `x³` shows the gradient condition cannot be dropped.
* Remarks: concave functions are quasiconcave, an increasing function is quasiconcave but need
  not be concave, quasiconcavity (unlike concavity) survives increasing transformations,
  `-x⁴` is strictly concave with zero second derivative at `0` (p. 933).
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

variable {N : ℕ}

/-- The derivative of `f` along the line `t ↦ x + t z` at `t = 0` is `∇f(x)·z`. -/
theorem mc_line_hasDerivAt {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) →L[ℝ] ℝ}
    {x : Fin N → ℝ} (hf : HasFDerivAt f f' x) (z : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • z)) (f' z) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
  have hf' : HasFDerivAt f f' (x + (0 : ℝ) • z) := by simpa using hf
  exact hf'.comp_hasDerivAt (0 : ℝ) h1

/-- The derivative along the line through `x` at any parameter `t`. -/
theorem mc_line_hasDerivAt_at {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) →L[ℝ] ℝ}
    {x z : Fin N → ℝ} {t : ℝ} (hf : HasFDerivAt f f' (x + t • z)) :
    HasDerivAt (fun s : ℝ => f (x + s • z)) (f' z) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • z) z t := by
    simpa using ((hasDerivAt_id t).smul_const z).const_add x
  exact hf.comp_hasDerivAt t h1

/-- A lower bound on all slopes over `(0, 1]` bounds the right derivative at `0`. -/
theorem mc_le_deriv_of_slope {g : ℝ → ℝ} {d c : ℝ} (hg : HasDerivAt g d 0)
    (h : ∀ t : ℝ, 0 < t → t < 1 → c ≤ (g t - g 0) / t) : c ≤ d := by
  apply ge_of_tendsto hg.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
  rw [zero_add, smul_eq_mul, inv_mul_eq_div]
  exact h t ht.1 ht.2

/-- **Definition M.C.1** (MWG, p. 930). `f` is concave on the convex set `A` iff
`f(αx' + (1-α)x) ≥ αf(x') + (1-α)f(x)` for `x, x' ∈ A`, `α ∈ [0, 1]` (Mathlib's `ConcaveOn`). -/
theorem definition_M_C_1 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) (f : (Fin N → ℝ) → ℝ) :
    ConcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      α * f x' + (1 - α) * f x ≤ f (α • x' + (1 - α) • x) := by
  constructor
  · intro h x hx x' hx' α h0 h1
    exact h.2 hx' hx h0 (by linarith) (by ring)
  · intro h
    refine ⟨hA, fun x' hx' x hx a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    exact h x hx x' hx' a ha (by linarith)

/-- **Definition M.C.1** (MWG, p. 930), strict concavity: strict inequality for `x' ≠ x` and
`α ∈ (0, 1)` (Mathlib's `StrictConcaveOn`). -/
theorem definition_M_C_1_strict {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    (f : (Fin N → ℝ) → ℝ) :
    StrictConcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ x' ∈ A, x' ≠ x → ∀ α : ℝ, 0 < α → α < 1 →
      α * f x' + (1 - α) * f x < f (α • x' + (1 - α) • x) := by
  constructor
  · intro h x hx x' hx' hne α h0 h1
    exact h.2 hx' hx hne h0 (by linarith) (by ring)
  · intro h
    refine ⟨hA, fun x' hx' x hx hne a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    exact h x hx x' hx' hne a ha (by linarith)

/-- **Equation (M.C.2)** (MWG, p. 931). A concave function satisfies the finite Jensen
inequality `f(∑ αₖ xᵏ) ≥ ∑ αₖ f(xᵏ)` for weights `αₖ ≥ 0` summing to one. -/
theorem equation_M_C_2 {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} (hf : ConcaveOn ℝ A f)
    {K : ℕ} (α : Fin K → ℝ) (xs : Fin K → Fin N → ℝ) (h0 : ∀ k, 0 ≤ α k)
    (h1 : ∑ k, α k = 1) (hmem : ∀ k, xs k ∈ A) :
    ∑ k, α k * f (xs k) ≤ f (∑ k, α k • xs k) :=
  hf.le_map_sum (fun k _ => h0 k) h1 (fun k _ => hmem k)

/-- **Section M.C** (MWG, p. 931). `f` is concave if and only if `-f` is convex. -/
theorem concaveOn_iff_neg_convexOn {A : Set (Fin N → ℝ)} (f : (Fin N → ℝ) → ℝ) :
    ConcaveOn ℝ A f ↔ ConvexOn ℝ A (-f) := neg_convexOn_iff.symm

/-- **Theorem M.C.1** (MWG, p. 931), necessity. If `f` is concave on `A` and differentiable at
the points of `A`, then `f(x + z) ≤ f(x) + ∇f(x)·z` whenever `x, x + z ∈ A`. -/
theorem theorem_M_C_1_necessity {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x)
    (hc : ConcaveOn ℝ A f) {x z : Fin N → ℝ} (hx : x ∈ A) (hxz : x + z ∈ A) :
    f (x + z) ≤ f x + f' x z := by
  have hd := mc_line_hasDerivAt (hf x hx) z
  have key : f (x + z) - f x ≤ f' x z := by
    apply mc_le_deriv_of_slope hd
    intro t ht0 ht1
    have hconc := hc.2 hxz hx ht0.le (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
    have heq : t • (x + z) + (1 - t) • x = x + t • z := by module
    rw [heq, smul_eq_mul, smul_eq_mul] at hconc
    simp only [zero_smul, add_zero]
    rw [le_div_iff₀ ht0]
    linarith
  linarith

/-- **Theorem M.C.1** (MWG, p. 931), sufficiency (not proved in the book). On a convex set,
the gradient inequality at every point implies concavity. -/
theorem theorem_M_C_1_sufficiency {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (h : ∀ x ∈ A, ∀ z, x + z ∈ A → f (x + z) ≤ f x + f' x z) : ConcaveOn ℝ A f := by
  refine ⟨hA, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  set m := a • x + (1 - a) • y with hm
  have hmA : m ∈ A := hA hx hy ha hb (by ring)
  have h1 := h m hmA (x - m) (by simpa using hx)
  have h2 := h m hmA (y - m) (by simpa using hy)
  simp only [add_sub_cancel] at h1 h2
  have hzero : a • (x - m) + (1 - a) • (y - m) = 0 := by rw [hm]; module
  have hlin : a * f' m (x - m) + (1 - a) * f' m (y - m) = 0 := by
    have := congrArg (f' m) hzero
    simpa [map_add, map_smul] using this
  simp only [smul_eq_mul]
  nlinarith

/-- **Theorem M.C.1** (MWG, p. 931), strict part. If the gradient inequality is strict for
every `z ≠ 0`, then `f` is strictly concave. -/
theorem theorem_M_C_1_strict {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (h : ∀ x ∈ A, ∀ z, z ≠ 0 → x + z ∈ A → f (x + z) < f x + f' x z) :
    StrictConcaveOn ℝ A f := by
  refine ⟨hA, fun x hx y hy hxy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  set m := a • x + (1 - a) • y with hm
  have hmA : m ∈ A := hA hx hy ha.le hb.le (by ring)
  have hxm : x - m = (1 - a) • (x - y) := by rw [hm]; module
  have hym : y - m = a • (y - x) := by rw [hm]; module
  have hne1 : x - m ≠ 0 := by
    rw [hxm]
    exact smul_ne_zero hb.ne' (sub_ne_zero.mpr hxy)
  have hne2 : y - m ≠ 0 := by
    rw [hym]
    exact smul_ne_zero ha.ne' (sub_ne_zero.mpr hxy.symm)
  have h1 := h m hmA (x - m) hne1 (by simpa using hx)
  have h2 := h m hmA (y - m) hne2 (by simpa using hy)
  simp only [add_sub_cancel] at h1 h2
  have hzero : a • (x - m) + (1 - a) • (y - m) = 0 := by rw [hm]; module
  have hlin : a * f' m (x - m) + (1 - a) * f' m (y - m) = 0 := by
    have := congrArg (f' m) hzero
    simpa [map_add, map_smul] using this
  simp only [smul_eq_mul]
  nlinarith

/-- **Theorem M.C.1** (MWG, p. 931). For `f` differentiable at the points of the convex set
`A`, `f` is concave if and only if `f(x + z) ≤ f(x) + ∇f(x)·z` for all `x, x + z ∈ A`. -/
theorem theorem_M_C_1 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x) :
    ConcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ z, x + z ∈ A → f (x + z) ≤ f x + f' x z :=
  ⟨fun hc _ hx _ hxz => theorem_M_C_1_necessity hf hc hx hxz, theorem_M_C_1_sufficiency hA⟩

/-- **Theorem M.C.1** for convex functions (MWG, p. 932): `f` is convex iff
`f(x + z) ≥ f(x) + ∇f(x)·z` for all `x, x + z ∈ A`. -/
theorem theorem_M_C_1_convex {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x) :
    ConvexOn ℝ A f ↔ ∀ x ∈ A, ∀ z, x + z ∈ A → f x + f' x z ≤ f (x + z) := by
  have hneg : ∀ x ∈ A, HasFDerivAt (-f) (-f' x) x := fun x hx => (hf x hx).neg
  rw [← neg_concaveOn_iff, theorem_M_C_1 hA hneg]
  constructor
  · intro h x hx z hxz
    have := h x hx z hxz
    simp only [Pi.neg_apply, neg_apply] at this
    linarith
  · intro h x hx z hxz
    have := h x hx z hxz
    simp only [Pi.neg_apply, neg_apply]
    linarith

/-- **Definition M.C.3** (MWG, p. 933). On a convex set, quasiconcavity (Mathlib's
`QuasiconcaveOn`: convex upper contour sets) is condition (M.C.6). -/
theorem definition_M_C_3 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) (f : (Fin N → ℝ) → ℝ) :
    QuasiconcaveOn ℝ A f ↔ ∀ t : ℝ, ∀ x ∈ A, ∀ x' ∈ A, t ≤ f x → t ≤ f x' →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → t ≤ f (α • x + (1 - α) • x') := by
  constructor
  · intro h t x hx x' hx' htx htx' α h0 h1
    exact (h t ⟨hx, htx⟩ ⟨hx', htx'⟩ h0 (by linarith) (by ring)).2
  · intro h t x hx x' hx' a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    exact ⟨hA hx.1 hx'.1 ha hb (by ring), h t x hx.1 x' hx'.1 hx.2 hx'.2 a ha (by linarith)⟩

/-- **Definition M.C.3** (MWG, p. 933). `f` is strictly quasiconcave on the convex set `A` if
the concluding inequality of (M.C.6) is strict whenever `x ≠ x'` and `α ∈ (0, 1)`. -/
def StrictlyQuasiconcaveOn (A : Set (Fin N → ℝ)) (f : (Fin N → ℝ) → ℝ) : Prop :=
  Convex ℝ A ∧ ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∀ α : ℝ, 0 < α → α < 1 → ∀ t : ℝ,
    t ≤ f x → t ≤ f x' → t < f (α • x + (1 - α) • x')

/-- **Definition M.C.3** (MWG, p. 933). `f` is strictly quasiconvex on `A` if `f(x) ≤ t` and
`f(x') ≤ t` imply `f(αx + (1-α)x') < t` for `x ≠ x'` and `α ∈ (0, 1)`. -/
def StrictlyQuasiconvexOn (A : Set (Fin N → ℝ)) (f : (Fin N → ℝ) → ℝ) : Prop :=
  Convex ℝ A ∧ ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∀ α : ℝ, 0 < α → α < 1 → ∀ t : ℝ,
    f x ≤ t → f x' ≤ t → f (α • x + (1 - α) • x') < t

/-- Strict quasiconcavity in minimum form: `f(αx + (1-α)x') > min {f(x), f(x')}`. -/
theorem strictlyQuasiconcaveOn_iff_min {A : Set (Fin N → ℝ)} (f : (Fin N → ℝ) → ℝ) :
    StrictlyQuasiconcaveOn A f ↔ Convex ℝ A ∧ ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∀ α : ℝ,
      0 < α → α < 1 → min (f x) (f x') < f (α • x + (1 - α) • x') := by
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun x hx x' hx' hne α h0 h1 =>
      h x hx x' hx' hne α h0 h1 _ (min_le_left _ _) (min_le_right _ _)⟩
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun x hx x' hx' hne α h0 h1 t ht ht' =>
      (le_min ht ht').trans_lt (h x hx x' hx' hne α h0 h1)⟩

/-- **Section M.C** (MWG, p. 933). `f` is quasiconcave iff `-f` is quasiconvex. -/
theorem quasiconcaveOn_iff_neg_quasiconvexOn {A : Set (Fin N → ℝ)} (f : (Fin N → ℝ) → ℝ) :
    QuasiconcaveOn ℝ A f ↔ QuasiconvexOn ℝ A (-f) := by
  constructor
  · intro h r
    have := h (-r)
    convert this using 2
    simp only [Pi.neg_apply, neg_le]
  · intro h r
    have := h (-r)
    convert this using 2
    simp only [Pi.neg_apply, neg_le_neg_iff]

/-- **Section M.C** (MWG, p. 933). `f` is strictly quasiconcave iff `-f` is strictly
quasiconvex. -/
theorem strictlyQuasiconcaveOn_iff_neg {A : Set (Fin N → ℝ)} (f : (Fin N → ℝ) → ℝ) :
    StrictlyQuasiconcaveOn A f ↔ StrictlyQuasiconvexOn A (-f) := by
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun x hx x' hx' hne α h0 h1 t ht ht' => ?_⟩
    simp only [Pi.neg_apply] at *
    have := h x hx x' hx' hne α h0 h1 (-t) (by linarith) (by linarith)
    linarith
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun x hx x' hx' hne α h0 h1 t ht ht' => ?_⟩
    have := h x hx x' hx' hne α h0 h1 (-t) (by simp; linarith) (by simp; linarith)
    simp only [Pi.neg_apply] at this
    linarith

/-- **Equation (M.C.7)** (MWG, p. 934). On a convex set, `f` is quasiconcave iff
`f(αx + (1-α)x') ≥ min {f(x), f(x')}`. -/
theorem equation_M_C_7 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) (f : (Fin N → ℝ) → ℝ) :
    QuasiconcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      min (f x) (f x') ≤ f (α • x + (1 - α) • x') := by
  rw [definition_M_C_3 hA]
  constructor
  · intro h x hx x' hx' α h0 h1
    exact h _ x hx x' hx' (min_le_left _ _) (min_le_right _ _) α h0 h1
  · intro h t x hx x' hx' ht ht' α h0 h1
    exact (le_min ht ht').trans (h x hx x' hx' α h0 h1)

/-- **Section M.C** (MWG, p. 934). A concave function is quasiconcave. -/
theorem quasiconcaveOn_of_concaveOn {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    (hf : ConcaveOn ℝ A f) : QuasiconcaveOn ℝ A f := hf.quasiconcaveOn

/-- **Section M.C** (MWG, p. 934). The converse fails: the increasing function `x³` of one
variable is quasiconcave but not concave. -/
theorem quasiconcave_not_concave_cube :
    QuasiconcaveOn ℝ Set.univ (fun x : ℝ => x ^ 3) ∧
      ¬ ConcaveOn ℝ Set.univ (fun x : ℝ => x ^ 3) := by
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).monotone.quasiconcaveOn, fun h => ?_⟩
  have := h.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  norm_num at this

/-- **Section M.C** (MWG, p. 934). Quasiconcavity is preserved by increasing transformations. -/
theorem quasiconcaveOn_monotone_comp {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    {g : ℝ → ℝ} (hg : Monotone g) (hf : QuasiconcaveOn ℝ A f) :
    QuasiconcaveOn ℝ A (g ∘ f) := hf.monotone_comp hg

/-- **Section M.C** (MWG, p. 934). Concavity is not preserved: `x ↦ x` is concave on `ℝ` but
its increasing transformation `x ↦ x³` is not. -/
theorem concave_not_preserved :
    ConcaveOn ℝ Set.univ (fun x : ℝ => x) ∧ Monotone (fun x : ℝ => x ^ 3) ∧
      ¬ ConcaveOn ℝ Set.univ ((fun x : ℝ => x ^ 3) ∘ fun x : ℝ => x) :=
  ⟨concaveOn_id convex_univ, (Odd.strictMono_pow (by decide : Odd 3)).monotone,
    quasiconcave_not_concave_cube.2⟩

/-- **Section M.C** (MWG, p. 933). `f(x) = -x⁴` is strictly concave, yet its second derivative
vanishes at `0`: negative definiteness of `D²f` is sufficient but not necessary for strict
concavity. -/
theorem neg_pow_four_strictConcave :
    StrictConcaveOn ℝ Set.univ (fun x : ℝ => -x ^ 4) ∧
      deriv (deriv (fun x : ℝ => -x ^ 4)) 0 = 0 := by
  refine ⟨(Even.strictConvexOn_pow (by decide : Even 4) (by norm_num)).neg, ?_⟩
  have h1 : deriv (fun x : ℝ => -x ^ 4) = fun x => -(4 * x ^ 3) := by
    ext x
    simp
  rw [h1]
  simp

/-- The line restriction of `f` to the segment from `x` towards `x'`. -/
theorem mc_segment_point (x x' : Fin N → ℝ) (t : ℝ) :
    x + t • (x' - x) = t • x' + (1 - t) • x := by module

/-- **Theorem M.C.3** (MWG, p. 934), necessity. If `f` is quasiconcave on `A` and
differentiable at `x ∈ A`, then `∇f(x)·(x' - x) ≥ 0` whenever `x' ∈ A` and `f(x') ≥ f(x)`. -/
theorem theorem_M_C_3_necessity {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) →L[ℝ] ℝ} (hq : QuasiconcaveOn ℝ A f) {x x' : Fin N → ℝ}
    (hx : x ∈ A) (hx' : x' ∈ A) (hf : HasFDerivAt f f' x) (hle : f x ≤ f x') :
    0 ≤ f' (x' - x) := by
  have hd := mc_line_hasDerivAt hf (x' - x)
  apply mc_le_deriv_of_slope hd
  intro t ht0 ht1
  have hmem := hq (f x) ⟨hx', hle⟩ ⟨hx, le_rfl⟩ ht0.le (by linarith : (0 : ℝ) ≤ 1 - t)
    (by ring)
  rw [← mc_segment_point] at hmem
  simp only [zero_smul, add_zero]
  exact div_nonneg (by linarith [hmem.2]) ht0.le

/-- **Theorem M.C.3** (MWG, p. 934), sufficiency (not proved in the book). If `f` is
differentiable on the convex set `A` and `∇f(x)·(x' - x) ≥ 0` whenever `x, x' ∈ A` and
`f(x') ≥ f(x)`, then `f` is quasiconcave. -/
theorem theorem_M_C_3_sufficiency {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x)
    (h : ∀ x ∈ A, ∀ x' ∈ A, f x ≤ f x' → 0 ≤ f' x (x' - x)) : QuasiconcaveOn ℝ A f := by
  rw [equation_M_C_7 hA]
  intro x hx x' hx' α h0 h1
  -- WLOG `f x' ≤ f x`; reduce to the segment from `y` (the worse endpoint) to `y'`.
  have main : ∀ y ∈ A, ∀ y' ∈ A, f y ≤ f y' → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      f y ≤ f (y + s • (y' - y)) := by
    intro y hy y' hy' hyy' s hs0 hs1
    set φ : ℝ → ℝ := fun t => f (y + t • (y' - y)) with hφ
    have hmemt : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • (y' - y) ∈ A := by
      intro t ht
      rw [mc_segment_point]
      exact hA hy' hy ht.1 (by linarith [ht.2]) (by ring)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (f' (y + t • (y' - y)) (y' - y)) t :=
      fun t ht => mc_line_hasDerivAt_at (hf _ (hmemt t ht))
    have hcont : ContinuousOn φ (Set.Icc 0 1) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hφ0 : φ 0 = f y := by simp [hφ]
    by_contra hlt
    push Not at hlt
    -- the last time before `s` at which `φ ≥ f y`
    set S := {t ∈ Set.Icc (0 : ℝ) s | f y ≤ φ t} with hS
    have hSne : S.Nonempty := ⟨0, ⟨le_rfl, hs0⟩, hφ0.ge⟩
    have hSbdd : BddAbove S := ⟨s, fun t ht => ht.1.2⟩
    set a := sSup S with ha
    have haS : a ∈ S := by
      have hclosed : IsClosed S := by
        have : S = Set.Icc 0 s ∩ φ ⁻¹' Set.Ici (f y) := rfl
        rw [this]
        exact (hcont.mono (Set.Icc_subset_Icc le_rfl hs1)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      exact hclosed.csSup_mem hSne hSbdd
    have has : a < s := by
      rcases haS.1.2.lt_or_eq with h | h
      · exact h
      · exfalso
        have := haS.2
        rw [h] at this
        exact absurd this (not_le.mpr hlt)
    have hlow : ∀ t ∈ Set.Ioc a s, φ t < f y := by
      intro t ht
      by_contra hge
      push Not at hge
      have : t ≤ a := le_csSup hSbdd ⟨⟨haS.1.1.trans ht.1.le, ht.2⟩, hge⟩
      linarith [ht.1]
    -- on `(a, s]`, both comparisons force `φ' = 0`
    have hzero : ∀ t ∈ Set.Ioo a s, HasDerivAt φ 0 t := by
      intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨haS.1.1.trans ht.1.le, ht.2.le.trans hs1⟩
      have hpt := hmemt t htI
      have hd := hderiv t htI
      have hlt' := hlow t ⟨ht.1, ht.2.le⟩
      have e1 := h _ hpt y hy hlt'.le
      have e2 := h _ hpt y' hy' (hlt'.le.trans hyy')
      have hy1 : y - (y + t • (y' - y)) = (-t) • (y' - y) := by module
      have hy2 : y' - (y + t • (y' - y)) = (1 - t) • (y' - y) := by module
      rw [hy1, map_smul, smul_eq_mul] at e1
      rw [hy2, map_smul, smul_eq_mul] at e2
      have ht0 : 0 < t := lt_of_le_of_lt haS.1.1 ht.1
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hs1
      have hval : f' (y + t • (y' - y)) (y' - y) = 0 := by
        apply le_antisymm
        · nlinarith
        · nlinarith
      rwa [hval] at hd
    have hconst : φ s = φ a := by
      have hcont' : ContinuousOn φ (Set.Icc a s) :=
        hcont.mono (Set.Icc_subset_Icc haS.1.1 hs1)
      obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ => (0 : ℝ)) has hcont' hzero
      have hsa : s - a ≠ 0 := sub_ne_zero.mpr has.ne'
      rw [eq_div_iff hsa, zero_mul] at hc
      linarith
    have := hlow s ⟨has, le_rfl⟩
    rw [hconst] at this
    exact absurd haS.2 (not_le.mpr this)
  rcases le_total (f x) (f x') with hxx | hxx
  · have := main x hx x' hx' hxx (1 - α) (by linarith) (by linarith)
    rw [mc_segment_point, sub_sub_cancel, add_comm] at this
    exact (min_le_left _ _).trans this
  · have := main x' hx' x hx hxx α h0 h1
    rw [mc_segment_point] at this
    exact (min_le_right _ _).trans this

/-- **Theorem M.C.3** (MWG, p. 934), strict sufficiency. If `∇f(x)·(x' - x) > 0` whenever
`f(x') ≥ f(x)` and `x' ≠ x`, then `f` is strictly quasiconcave. -/
theorem theorem_M_C_3_strict_sufficiency {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (h : ∀ x ∈ A, ∀ x' ∈ A, x' ≠ x → f x ≤ f x' → 0 < f' x (x' - x)) :
    StrictlyQuasiconcaveOn A f := by
  rw [strictlyQuasiconcaveOn_iff_min]
  refine ⟨hA, fun x hx x' hx' hne α h0 h1 => ?_⟩
  by_contra hle
  push Not at hle
  set z := α • x + (1 - α) • x' with hz
  have hzA : z ∈ A := hA hx hx' h0.le (by linarith) (by ring)
  have hzx : x ≠ z := by
    intro he
    apply hne
    have : (1 - α) • (x - x') = 0 := by
      have : x - z = 0 := sub_eq_zero.mpr he
      rw [hz] at this
      have e : x - (α • x + (1 - α) • x') = (1 - α) • (x - x') := by module
      rw [e] at this
      exact this
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h (by linarith)
    · exact sub_eq_zero.mp h
  have hzx' : x' ≠ z := by
    intro he
    apply hne
    have : α • (x - x') = 0 := by
      have : x' - z = 0 := sub_eq_zero.mpr he
      rw [hz] at this
      have e : x' - (α • x + (1 - α) • x') = (-α) • (x - x') := by module
      rw [e, neg_smul, neg_eq_zero] at this
      exact this
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h h0.ne'
    · exact sub_eq_zero.mp h
  have e1 := h z hzA x hx hzx (hle.trans (min_le_left _ _))
  have e2 := h z hzA x' hx' hzx' (hle.trans (min_le_right _ _))
  have hx1 : x - z = (1 - α) • (x - x') := by rw [hz]; module
  have hx2 : x' - z = (-α) • (x - x') := by rw [hz]; module
  rw [hx1, map_smul, smul_eq_mul] at e1
  rw [hx2, map_smul, smul_eq_mul] at e2
  have hp : 0 < f' z (x - x') := by
    by_contra hn
    push Not at hn
    nlinarith
  nlinarith

/-- **Theorem M.C.3** (MWG, p. 934). For `f` differentiable on the convex set `A`, `f` is
quasiconcave if and only if (M.C.8) holds. -/
theorem theorem_M_C_3 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x) :
    QuasiconcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ x' ∈ A, f x ≤ f x' → 0 ≤ f' x (x' - x) :=
  ⟨fun hq x hx _ hx' hle => theorem_M_C_3_necessity hq hx hx' (hf x hx) hle,
    theorem_M_C_3_sufficiency hA hf⟩

/-- **Theorem M.C.3** (MWG, p. 934), strict necessity. If `f` is strictly quasiconcave on the
open convex set `A`, differentiable there, and `∇f(x) ≠ 0` on `A`, then
`∇f(x)·(x' - x) > 0` whenever `f(x') ≥ f(x)` and `x' ≠ x`. -/
theorem theorem_M_C_3_strict_necessity {A : Set (Fin N → ℝ)} (hAo : IsOpen A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x) (hne : ∀ x ∈ A, f' x ≠ 0)
    (hs : StrictlyQuasiconcaveOn A f) {x x' : Fin N → ℝ} (hx : x ∈ A) (hx' : x' ∈ A)
    (hxx : x' ≠ x) (hle : f x ≤ f x') : 0 < f' x (x' - x) := by
  have hq : QuasiconcaveOn ℝ A f := by
    rw [equation_M_C_7 hs.1]
    intro y hy y' hy' α h0 h1
    rcases eq_or_ne y y' with rfl | hyy
    · rw [← add_smul, add_sub_cancel, one_smul, min_self]
    rcases h0.lt_or_eq with h0 | rfl
    · rcases h1.lt_or_eq with h1 | rfl
      · exact (hs.2 y hy y' hy' hyy α h0 h1 _ (min_le_left _ _) (min_le_right _ _)).le
      · simp
    · simp
  have hnn := theorem_M_C_3_necessity hq hx hx' (hf x hx) hle
  rcases hnn.lt_or_eq with hpos | hzero
  · exact hpos
  exfalso
  set m := (1 / 2 : ℝ) • x' + (1 - 1 / 2 : ℝ) • x with hm
  have hmA : m ∈ A := hs.1 hx' hx (by norm_num) (by norm_num) (by ring)
  have hfm : f x < f m :=
    hs.2 x' hx' x hx hxx (1 / 2) (by norm_num) (by norm_num) (f x) hle le_rfl
  -- a direction in which `∇f(x)` is positive
  obtain ⟨v, hv⟩ : ∃ v, 0 < f' x v := by
    by_contra hall
    push Not at hall
    apply hne x hx
    ext w
    have h1 := hall w
    have h2 := hall (-w)
    rw [map_neg] at h2
    simp only [zero_apply]
    linarith
  -- nearby points still beat `x` and stay in `A`
  have hcont : ContinuousAt f m := (hf m hmA).continuousAt
  have hev : ∀ᶠ δ in nhds (0 : ℝ), m - δ • v ∈ A ∧ f x < f (m - δ • v) := by
    have hpath : Filter.Tendsto (fun δ : ℝ => m - δ • v) (nhds 0) (nhds m) := by
      have : Continuous (fun δ : ℝ => m - δ • v) := by fun_prop
      simpa using this.tendsto 0
    exact (hpath.eventually (hAo.mem_nhds hmA)).and
      (hpath.eventually (hcont.eventually (lt_mem_nhds hfm)))
  obtain ⟨δ, hδ, hδpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  have hδ0 : 0 < δ := hδpos
  have hge := theorem_M_C_3_necessity hq hx hδ.1 (hf x hx) hδ.2.le
  have hdecomp : m - δ • v - x = (1 / 2 : ℝ) • (x' - x) - δ • v := by rw [hm]; module
  rw [hdecomp, map_sub, map_smul, map_smul, ← hzero, smul_eq_mul, smul_eq_mul] at hge
  nlinarith

/-- **Theorem M.C.3** (MWG, p. 934): the condition `∇f(x) ≠ 0` cannot be dropped. `f(x) = x³`
is strictly quasiconcave on `ℝ`, `f'(0) = 0`, and `f'(0)·(x' - 0) = 0` although `f(1) ≥ f(0)`. -/
theorem theorem_M_C_3_cube :
    (∀ x x' : ℝ, x ≠ x' → ∀ α : ℝ, 0 < α → α < 1 →
      min (x ^ 3) (x' ^ 3) < (α * x + (1 - α) * x') ^ 3) ∧
      HasDerivAt (fun x : ℝ => x ^ 3) 0 0 ∧ (0 : ℝ) ^ 3 ≤ 1 ^ 3 := by
  refine ⟨fun x x' hne α h0 h1 => ?_, by simpa using hasDerivAt_pow 3 (0 : ℝ), by norm_num⟩
  have hmono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left (hmono h).le]
    exact hmono (by nlinarith)
  · rw [min_eq_right (hmono h).le]
    exact hmono (by nlinarith)

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/Prerequisites.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Preference and consumption-domain prerequisites

Selected definitions and elementary results copied or adapted from Chapter 2,
commit `7d496c5`: `Basic`, `OrthantRepresentation`, `Monotonicity`,
`ConvexPreference`, and `ConcaveUtility`. Their economic conventions are unchanged.
Only the ingredients used by consumer demand are included in this independent
chapter package. The mathematical source is Kreps I, Chapters 1-2, pp. 1-44.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerDemand

variable {X : Type*}

/-- Every pair of alternatives can be compared, including an alternative with itself. -/
def Complete (r : X → X → Prop) : Prop := ∀ x y, r x y ∨ r y x

/-- Weak preference is transitive. -/
def TransitivePref (r : X → X → Prop) : Prop :=
  ∀ x y z, r x y → r y z → r x z

/-- The book's standing rationality assumption: complete and transitive preference. -/
def Rational (r : X → X → Prop) : Prop := Complete r ∧ TransitivePref r

/-- Alternatives at least as good as every feasible alternative. -/
def PrefChoice (r : X → X → Prop) (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∀ y ∈ A, r x y}

/-- Preference induced by utility, oriented with the preferred alternative first. -/
def UtilityPref (u : X → ℝ) (x y : X) : Prop := u y ≤ u x

/-- A utility represents exactly the given weak preference. -/
def Represents (u : X → ℝ) (r : X → X → Prop) : Prop :=
  ∀ x y, r x y ↔ u y ≤ u x

/-- Strict preference is weak preference without its reverse. -/
def Strict (r : X → X → Prop) (x y : X) : Prop := r x y ∧ ¬r y x

/-- Indifference is weak preference in both directions. -/
def Indifferent (r : X → X → Prop) (x y : X) : Prop := r x y ∧ r y x

/-- Utility-induced preferences satisfy the chapter's rationality assumption. -/
theorem utilityPref_rational (u : X → ℝ) : Rational (UtilityPref u) :=
  ⟨fun x y => le_total (u y) (u x), fun _ _ _ hxy hyz => hyz.trans hxy⟩

/-- The consumption domain includes every boundary bundle and the origin. -/
abbrev NonnegativeOrthant (k : ℕ) := {x : Fin k → ℝ // 0 ≤ x}

/-- Local insatiability uses the book's closed-ball inequality. -/
def LocallyInsatiable [PseudoMetricSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ Strict r y x

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- A convex combination as a point of its convex consumption domain. -/
def Mix (hS : Convex ℝ S) (x y : S) (a : ℝ) (ha : a ∈ Set.Icc 0 1) : S :=
  ⟨a • x.val + (1 - a) • y.val,
    hS x.property y.property ha.1 (sub_nonneg.mpr ha.2) (by ring)⟩

/-- Internal convexity of a feasible menu agrees with closure under mixtures. -/
def ConvexMenu (hS : Convex ℝ S) (A : Set S) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a, ∀ ha : a ∈ Set.Icc 0 1, Mix hS x y a ha ∈ A

/-- Mixtures are weakly better than the worse endpoint. -/
def ConvexPreference (hS : Convex ℝ S) (r : S → S → Prop) : Prop :=
  ∀ x y, r x y → ∀ a, ∀ ha : a ∈ Set.Icc 0 1, r (Mix hS x y a ha) y

/-- Distinct endpoints give strictly better interior mixtures than the worse endpoint. -/
def StrictlyConvexPreference (hS : Convex ℝ S) (r : S → S → Prop) : Prop :=
  ∀ x y, x ≠ y → r x y → ∀ a, ∀ ha : a ∈ Set.Ioo 0 1,
    Strict r (Mix hS x y a ⟨ha.1.le, ha.2.le⟩) y

/-- Jensen's concavity inequality, on the actual consumption domain. -/
def ConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y a, ∀ ha : a ∈ Set.Icc 0 1,
    a * u x + (1 - a) * u y ≤ u (Mix hS x y a ha)

/-- The mixture's utility is at least the lesser endpoint utility. -/
def QuasiConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y a, ∀ ha : a ∈ Set.Icc 0 1, min (u x) (u y) ≤ u (Mix hS x y a ha)

/-- Distinct endpoints give a strict utility improvement over the worse one. -/
def StrictlyQuasiConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y, x ≠ y → u y ≤ u x → ∀ a, ∀ ha : a ∈ Set.Ioo 0 1,
    u y < u (Mix hS x y a ⟨ha.1.le, ha.2.le⟩)

end Kreps.ProducerConsumerSurplus.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/BudgetSets.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Budget sets at positive prices

Kreps I, Section 3.1 and the budget-set arguments in Proposition 3.1, pp. 50-54.
Income is nonnegative and every commodity price is strictly positive. Feasibility
uses weak inequalities, so zero consumption and spending exactly the available
income are included. Nonemptiness, coordinate bounds, closedness and convexity
are established before optimizing any utility.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerDemand

open scoped NNReal

/-- The strictly positive finite-dimensional price vectors of Section 3.1. -/
abbrev PositivePrices (k : ℕ) := {p : Fin k → ℝ // ∀ j, 0 < p j}

/-- The zero consumption bundle, feasible at every nonnegative income. -/
def ZeroBundle (k : ℕ) : NonnegativeOrthant k := ⟨0, le_rfl⟩

/-- Expenditure at constant unit prices, the finite scalar product `p · x`. -/
def Expenditure {k : ℕ} (p : PositivePrices k) (x : NonnegativeOrthant k) : ℝ :=
  ∑ j, p.val j * x.val j

/-- The budget-feasible bundles at a strictly positive price vector and nonnegative income. -/
def BudgetSet {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) : Set (NonnegativeOrthant k) :=
  {x | Expenditure p x ≤ (y : ℝ)}

/-- The zero bundle costs nothing. -/
theorem expenditure_zero {k : ℕ} (p : PositivePrices k) :
    Expenditure p (ZeroBundle k) = 0 := by simp [Expenditure, ZeroBundle]

/-- Every feasible consumption expenditure is nonnegative. -/
theorem expenditure_nonneg {k : ℕ} (p : PositivePrices k) (x : NonnegativeOrthant k) :
    0 ≤ Expenditure p x :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (p.property j).le (x.property j))

/-- Every nonnegative-income budget set is nonempty. -/
theorem budgetSet_nonempty {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    (BudgetSet p y).Nonempty := by
  refine ⟨ZeroBundle k, ?_⟩
  change Expenditure p (ZeroBundle k) ≤ (y : ℝ)
  rw [expenditure_zero]
  exact y.property

/-- Spending on one good cannot exceed the total nonnegative expenditure. -/
theorem commodity_expenditure_le {k : ℕ} (p : PositivePrices k)
    (x : NonnegativeOrthant k) (j : Fin k) : p.val j * x.val j ≤ Expenditure p x :=
  Finset.single_le_sum (fun i _ => mul_nonneg (p.property i).le (x.property i))
    (Finset.mem_univ j)

/-- Each budget-feasible coordinate is bounded by income divided by its price. -/
theorem budgetSet_coordinate_bound {k : ℕ} (p : PositivePrices k) (y : ℝ≥0)
    {x : NonnegativeOrthant k} (hx : x ∈ BudgetSet p y) (j : Fin k) :
    x.val j ≤ (y : ℝ) / p.val j := by
  apply (le_div_iff₀ (p.property j)).mpr
  simpa only [mul_comm] using (commodity_expenditure_le p x j).trans hx

/-- At zero income the zero bundle is the only feasible consumption. -/
theorem budgetSet_zero {k : ℕ} (p : PositivePrices k) :
    BudgetSet p 0 = {ZeroBundle k} := by
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    funext j
    apply le_antisymm
    · change x.val j ≤ 0
      simpa only [NNReal.coe_zero, zero_div] using budgetSet_coordinate_bound p 0 hx j
    · exact x.property j
  · rintro rfl
    change Expenditure p (ZeroBundle k) ≤ 0
    exact (expenditure_zero p).le

/-- Expenditure is continuous in the consumption bundle. -/
theorem expenditure_continuous {k : ℕ} (p : PositivePrices k) : Continuous (Expenditure p) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)

/-- Feasibility is a closed condition inside the nonnegative orthant. -/
theorem budgetSet_isClosed {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    IsClosed (BudgetSet p y) := isClosed_le (expenditure_continuous p) continuous_const

/-- Positive prices put the closed budget set inside a compact coordinate box. -/
theorem budgetSet_isCompact {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    IsCompact (BudgetSet p y) := by
  let b : Fin k → ℝ := fun j => (y : ℝ) / p.val j
  have hbox : IsCompact ((Subtype.val : NonnegativeOrthant k → Fin k → ℝ) ⁻¹'
      Set.Icc 0 b) :=
    (isClosed_Ici (a := (0 : Fin k → ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      isCompact_Icc
  apply hbox.of_isClosed_subset (budgetSet_isClosed p y)
  intro x hx
  exact ⟨x.property, fun j => budgetSet_coordinate_bound p y hx j⟩

/-- Expenditure of a mixture is the corresponding mixture of expenditures. -/
theorem expenditure_mix {k : ℕ} (p : PositivePrices k) (x z : NonnegativeOrthant k)
    (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    Expenditure p (Mix (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) x z a ha) =
      a * Expenditure p x + (1 - a) * Expenditure p z := by
  change (∑ j, p.val j * (a * x.val j + (1 - a) * z.val j)) = _
  calc
    _ = ∑ j, (a * (p.val j * x.val j) + (1 - a) * (p.val j * z.val j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl

/-- Budget sets are convex, without any assumption on the consumer's utility. -/
theorem budgetSet_convex {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (BudgetSet p y) := by
  intro x hx z hz a ha
  have he := expenditure_mix p x z a ha
  change Expenditure p (Mix (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) x z a ha) ≤ (y : ℝ)
  rw [he]
  have hx' := mul_le_mul_of_nonneg_left hx ha.1
  have hz' := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha.2)
  linarith

/-- Multiply every commodity price by the same strictly positive factor. -/
def ScalePrices {k : ℕ} (a : ℝ) (ha : 0 < a) (p : PositivePrices k) : PositivePrices k :=
  ⟨fun j => a * p.val j, fun j => mul_pos ha (p.property j)⟩

/-- Scaling all unit prices scales expenditure by the same factor. -/
theorem expenditure_scalePrices {k : ℕ} (a : ℝ) (ha : 0 < a)
    (p : PositivePrices k) (x : NonnegativeOrthant k) :
    Expenditure (ScalePrices a ha p) x = a * Expenditure p x := by
  simp only [Expenditure, ScalePrices, mul_assoc, Finset.mul_sum]

/-- Simultaneous positive scaling of prices and income leaves the entire budget set unchanged. -/
theorem budgetSet_scale {k : ℕ} (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    BudgetSet (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = BudgetSet p y := by
  ext x
  change Expenditure (ScalePrices a ha p) x ≤ a * (y : ℝ) ↔ _
  rw [expenditure_scalePrices, mul_le_mul_iff_right₀ ha]
  rfl

end Kreps.ProducerConsumerSurplus.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Commodities.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Commodities and consumption sets

MWG, Sections 2.B and 2.C, pp. 17–20. A commodity vector is a point of `ℝ^L`, encoded as
`Fin L → ℝ`. The standard consumption set is the nonnegative orthant `ℝ^L_+`; it is convex
(p. 19). The six consumption sets drawn in Figures 2.C.1–2.C.6 are defined for `L = 2`
(good `0` is the horizontal axis, good `1` the vertical axis), and the text's claims on
p. 20 are proved: the sets of Figures 2.C.1, 2.C.4, 2.C.5 and 2.C.6 are convex, and those of
Figures 2.C.2 and 2.C.3 are not.

The orthant is bridged to Kreps' `NonnegativeOrthant` subtype (Kreps I, Chapter 3).
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

/-- **Section 2.C** (MWG, p. 19). The consumption set `ℝ^L_+ = {x ∈ ℝ^L : x_ℓ ≥ 0}`. -/
def nonnegOrthant (L : ℕ) : Set (Fin L → ℝ) := {x | ∀ l, 0 ≤ x l}

/-- Membership in `ℝ^L_+` is the pointwise order `0 ≤ x`. -/
theorem mem_nonnegOrthant_iff {L : ℕ} (x : Fin L → ℝ) : x ∈ nonnegOrthant L ↔ 0 ≤ x :=
  Iff.rfl

/-- Bridge: MWG's `ℝ^L_+` is exactly the carrier of Kreps' `NonnegativeOrthant L`. -/
theorem range_val_nonnegativeOrthant (L : ℕ) :
    Set.range (Subtype.val : Kreps.ProducerConsumerSurplus.ConsumerDemand.NonnegativeOrthant L → Fin
      L → ℝ) =
      nonnegOrthant L := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- **Footnote 2** (MWG, p. 19). The `ℓ`th entry of `αx + (1-α)x'` is `αx_ℓ + (1-α)x'_ℓ`. -/
theorem convexCombination_apply {L : ℕ} (x x' : Fin L → ℝ) (a : ℝ) (l : Fin L) :
    (a • x + (1 - a) • x') l = a * x l + (1 - a) * x' l := by
  simp [smul_eq_mul]

/-- **Section 2.C** (MWG, p. 19). The consumption set `ℝ^L_+` is convex. -/
theorem convex_nonnegOrthant (L : ℕ) : Convex ℝ (nonnegOrthant L) := by
  intro x hx y hy a b ha hb _ l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))

/-- **Figure 2.C.1** (MWG, p. 19). Bread (good `0`) and leisure (good `1`): both nonnegative
and at most 24 hours of leisure. -/
def figure_2_C_1_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 24}

/-- **Figure 2.C.2** (MWG, p. 19). Good `0` divisible, good `1` in nonnegative integer
amounts. -/
def figure_2_C_2_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ ∃ n : ℕ, x 1 = n}

/-- **Figure 2.C.3** (MWG, p. 19). Bread in Washington or bread in New York at noon, but not
both: one of the two coordinates is zero. -/
def figure_2_C_3_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (x 0 = 0 ∨ x 1 = 0)}

/-- **Figure 2.C.4** (MWG, p. 19). Survival needs: at least four slices of bread in total. -/
def figure_2_C_4_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 4 ≤ x 0 + x 1}

/-- **Figure 2.C.5** (MWG, p. 20). At most 16 hours of work, so leisure lies in `[8, 24]`. -/
def figure_2_C_5_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 8 ≤ x 1 ∧ x 1 ≤ 24}

/-- **Figure 2.C.6** (MWG, p. 20). The consumption set `ℝ²_+`. -/
def figure_2_C_6_set : Set (Fin 2 → ℝ) := nonnegOrthant 2

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.1 is convex. -/
theorem convex_figure_2_C_1 : Convex ℝ figure_2_C_1_set := by
  intro x hx y hy a b ha hb hab
  simp only [figure_2_C_1_set, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.4 is convex. -/
theorem convex_figure_2_C_4 : Convex ℝ figure_2_C_4_set := by
  intro x hx y hy a b ha hb hab
  simp only [figure_2_C_4_set, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.5 is convex. -/
theorem convex_figure_2_C_5 : Convex ℝ figure_2_C_5_set := by
  intro x hx y hy a b ha hb hab
  simp only [figure_2_C_5_set, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.6 is convex. -/
theorem convex_figure_2_C_6 : Convex ℝ figure_2_C_6_set := convex_nonnegOrthant 2

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.2 is not convex: the
midpoint of `(0,0)` and `(0,1)` has half a unit of the indivisible good. -/
theorem not_convex_figure_2_C_2 : ¬ Convex ℝ figure_2_C_2_set := by
  intro h
  have h0 : (![0, 0] : Fin 2 → ℝ) ∈ figure_2_C_2_set := ⟨le_rfl, 0, by simp⟩
  have h1 : (![0, 1] : Fin 2 → ℝ) ∈ figure_2_C_2_set := ⟨le_rfl, 1, by simp⟩
  have hm := h h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  obtain ⟨_, n, hn⟩ := hm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hn
  norm_num at hn
  rcases Nat.lt_or_ge n 1 with h' | h'
  · have : n = 0 := by omega
    subst this
    norm_num at hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h'
    linarith

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.3 is not convex: the
midpoint of `(1,0)` and `(0,1)` consumes both goods. -/
theorem not_convex_figure_2_C_3 : ¬ Convex ℝ figure_2_C_3_set := by
  intro h
  have h0 : (![1, 0] : Fin 2 → ℝ) ∈ figure_2_C_3_set := by
    refine ⟨by simp, by simp, Or.inr (by simp)⟩
  have h1 : (![0, 1] : Fin 2 → ℝ) ∈ figure_2_C_3_set := by
    refine ⟨by simp, by simp, Or.inl (by simp)⟩
  have hm := h h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  obtain ⟨_, _, hm⟩ := hm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hm
  norm_num at hm

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WalrasianBudget.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Competitive budgets

MWG, Section 2.D, pp. 20–23, and Exercises 2.D.1–2.D.4 (p. 36). The Walrasian budget set
`B_{p,w} = {x ∈ ℝ^L_+ : p·x ≤ w}` (Definition 2.D.1), the budget hyperplane and its
orthogonality to `p` (Figure 2.D.3), the effect of a price fall (Figure 2.D.2), the
degenerate zero-wealth budget, and convexity of `B_{p,w}`. The budget set over a general
consumption set `X` is convex when `X` is (Exercise 2.D.3(b)) and need not be otherwise
(Exercise 2.D.3(a)); the overtime-and-tax budget set of Figure 2.D.4 is not convex
(Exercise 2.D.4). The lifetime budget of Exercise 2.D.1 and the consumption–leisure budget
of Exercise 2.D.2 are shown to be Walrasian budget sets.

Prices are strictly positive (`p ≫ 0`, p. 20) whenever a result needs it. The set is bridged
to Kreps' `BudgetSet` at positive prices.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

/-- **Section 2.D** (MWG, p. 20). A price vector is strictly positive, `p ≫ 0`. -/
def StrictlyPositive {L : ℕ} (p : Fin L → ℝ) : Prop := ∀ l, 0 < p l

/-- **Definition 2.D.1** (MWG, p. 21). The Walrasian (competitive) budget set
`B_{p,w} = {x ∈ ℝ^L_+ : p·x ≤ w}`. -/
def budgetSet {L : ℕ} (p : Fin L → ℝ) (w : ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ nonnegOrthant L ∧ p ⬝ᵥ x ≤ w}

/-- **Definition 2.D.1** (MWG, p. 21), unfolded. -/
theorem definition_2_D_1 {L : ℕ} (p : Fin L → ℝ) (w : ℝ) (x : Fin L → ℝ) :
    x ∈ budgetSet p w ↔ (∀ l, 0 ≤ x l) ∧ ∑ l, p l * x l ≤ w := Iff.rfl

/-- **Section 2.D** (MWG, p. 21). The budget hyperplane `{x ∈ ℝ^L : p·x = w}`. -/
def budgetHyperplane {L : ℕ} (p : Fin L → ℝ) (w : ℝ) : Set (Fin L → ℝ) := {x | p ⬝ᵥ x = w}

/-- Bridge to Kreps I, Chapter 3: at strictly positive prices and nonnegative income, the
carrier of Kreps' `BudgetSet` is MWG's Walrasian budget set. -/
theorem image_val_krepsBudgetSet {L : ℕ} (p :
  Kreps.ProducerConsumerSurplus.ConsumerDemand.PositivePrices L)
    (y : NNReal) :
    Subtype.val '' Kreps.ProducerConsumerSurplus.ConsumerDemand.BudgetSet p y = budgetSet p.val (y :
      ℝ) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, hz⟩
  · rintro ⟨hx, hb⟩
    exact ⟨⟨x, hx⟩, hb, rfl⟩

/-- **Section 2.D** (MWG, p. 21). With `w = 0` and `p ≫ 0` the consumer can afford only
`x = 0`. -/
theorem budgetSet_zero_wealth {L : ℕ} {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    budgetSet p 0 = {0} := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    have hsum : ∀ l ∈ Finset.univ, 0 ≤ p l * x l := fun l _ => mul_nonneg (hp l).le (hx l)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hsum).mp
      (le_antisymm hb (Finset.sum_nonneg hsum))
    funext l
    have := hz l (Finset.mem_univ l)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hp l).ne'
    · simpa using h
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨fun _ => le_rfl, by simp⟩

/-- **Figure 2.D.3** (MWG, p. 22). The price vector is orthogonal to every displacement
`Δx = x' - x̄` within the budget hyperplane: `p·Δx = 0`. -/
theorem budgetHyperplane_orthogonal {L : ℕ} {p : Fin L → ℝ} {w : ℝ} {x x' : Fin L → ℝ}
    (hx : x ∈ budgetHyperplane p w) (hx' : x' ∈ budgetHyperplane p w) :
    p ⬝ᵥ (x' - x) = 0 := by
  have h1 : p ⬝ᵥ x = w := hx
  have h2 : p ⬝ᵥ x' = w := hx'
  rw [dotProduct_sub, h1, h2, sub_self]

/-- **Figure 2.D.1** (MWG, p. 21). For `L = 2` the budget line is
`x₂ = w/p₂ - (p₁/p₂) x₁`, with slope `-(p₁/p₂)`. -/
theorem budgetLine_two_goods {p : Fin 2 → ℝ} (hp : StrictlyPositive p) (w : ℝ)
    (x : Fin 2 → ℝ) :
    x ∈ budgetHyperplane p w ↔ x 1 = w / p 1 - (p 0 / p 1) * x 0 := by
  have h1 := (hp 1).ne'
  change p ⬝ᵥ x = w ↔ _
  simp only [dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **Figure 2.D.2** (MWG, p. 21). A fall in the price of good 2 (with `p₁` and `w` fixed)
enlarges the budget set. -/
theorem budgetSet_subset_of_price_fall {p : Fin 2 → ℝ} {w q : ℝ} (hq : q ≤ p 1) :
    budgetSet p w ⊆ budgetSet ![p 0, q] w := by
  rintro x ⟨hx, hb⟩
  refine ⟨hx, ?_⟩
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hb ⊢
  nlinarith [hx 1]

/-- **Figure 2.D.2** (MWG, p. 21). With `w > 0` and a strict fall `p̄₂ < p₂`, the budget set
grows strictly: the new vertex `(0, w/p̄₂)` was not affordable before. -/
theorem budgetSet_ssubset_of_price_fall {p : Fin 2 → ℝ} {w q : ℝ} (hw : 0 < w) (hq0 : 0 < q)
    (hq : q < p 1) : budgetSet p w ⊂ budgetSet ![p 0, q] w := by
  refine ⟨budgetSet_subset_of_price_fall hq.le, fun hsub => ?_⟩
  have hmem : (![0, w / q] : Fin 2 → ℝ) ∈ budgetSet ![p 0, q] w := by
    refine ⟨fun l => ?_, ?_⟩
    · fin_cases l
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        positivity
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      simp
  obtain ⟨_, hb⟩ := hsub hmem
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_add] at hb
  have : q * w < p 1 * w := mul_lt_mul_of_pos_right hq hw
  rw [mul_div_assoc', div_le_iff₀ hq0] at hb
  linarith

/-- **Figure 2.D.2** (MWG, p. 21). The new budget line is steeper: `p₁/p₂ < p₁/p̄₂`. -/
theorem budgetLine_steeper {p : Fin 2 → ℝ} (hp : StrictlyPositive p) {q : ℝ} (hq0 : 0 < q)
    (hq : q < p 1) : p 0 / p 1 < p 0 / q :=
  div_lt_div_of_pos_left (hp 0) hq0 hq

/-- **Section 2.D** (MWG, p. 22). The Walrasian budget set is convex (for every `p`, `w`). -/
theorem convex_budgetSet {L : ℕ} (p : Fin L → ℝ) (w : ℝ) : Convex ℝ (budgetSet p w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_nonnegOrthant L hx.1 hy.1 ha hb hab, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 := mul_le_mul_of_nonneg_left hy.2 hb
  calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * w + b * w := add_le_add h1 h2
    _ = w := by rw [← add_mul, hab, one_mul]

/-- **Exercise 2.D.3** (MWG, p. 36). The budget set over a general consumption set `X`,
`B_{p,w} = {x ∈ X : p·x ≤ w}`. -/
def budgetSetOn {L : ℕ} (X : Set (Fin L → ℝ)) (p : Fin L → ℝ) (w : ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ X ∧ p ⬝ᵥ x ≤ w}

/-- With `X = ℝ^L_+`, the general budget set is the Walrasian budget set. -/
theorem budgetSetOn_nonnegOrthant {L : ℕ} (p : Fin L → ℝ) (w : ℝ) :
    budgetSetOn (nonnegOrthant L) p w = budgetSet p w := rfl

/-- **Exercise 2.D.3(b)** (MWG, p. 36). If the consumption set `X` is convex, so is
`B_{p,w}`. -/
theorem exercise_2_D_3b {L : ℕ} {X : Set (Fin L → ℝ)} (hX : Convex ℝ X) (p : Fin L → ℝ)
    (w : ℝ) : Convex ℝ (budgetSetOn X p w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX hx.1 hy.1 ha hb hab, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 := mul_le_mul_of_nonneg_left hy.2 hb
  calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * w + b * w := add_le_add h1 h2
    _ = w := by rw [← add_mul, hab, one_mul]

/-- **Exercise 2.D.3(a)** (MWG, p. 36). With the consumption set of Figure 2.C.3 and
`(p, w) ≫ 0`, the budget set is not convex. -/
theorem exercise_2_D_3a {p : Fin 2 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 < w) :
    ¬ Convex ℝ (budgetSetOn figure_2_C_3_set p w) := by
  intro h
  have h0 := (hp 0).ne'
  have h1 := (hp 1).ne'
  have hA : (![w / p 0, 0] : Fin 2 → ℝ) ∈ budgetSetOn figure_2_C_3_set p w := by
    refine ⟨⟨by simp only [Matrix.cons_val_zero]; exact div_nonneg hw.le (hp 0).le,
      by simp, Or.inr (by simp)⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    simp
  have hB : (![0, w / p 1] : Fin 2 → ℝ) ∈ budgetSetOn figure_2_C_3_set p w := by
    refine ⟨⟨by simp, by simp only [Matrix.cons_val_one]; exact div_nonneg hw.le (hp 1).le,
      Or.inl (by simp)⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    simp
  obtain ⟨⟨_, _, hm⟩, _⟩ := h hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hm
  rcases hm with hm | hm
  · have : 0 < w / p 0 := div_pos hw (hp 0)
    linarith
  · have : 0 < w / p 1 := div_pos hw (hp 1)
    linarith

/-- **Figure 2.D.4** (MWG, p. 22). Pre-tax labour income with `ℓ` hours of leisure: wage `s`
for the first 8 hours of work and overtime wage `s'` beyond. -/
noncomputable def figure_2_D_4_income (s s' leisure : ℝ) : ℝ :=
  if 16 ≤ leisure then s * (24 - leisure) else 8 * s + s' * (16 - leisure)

/-- **Figure 2.D.4** (MWG, p. 22). Affordable consumption (price 1): labour income above
`M` is taxed at rate `t`. -/
noncomputable def figure_2_D_4_consumption (s s' t M leisure : ℝ) : ℝ :=
  min (figure_2_D_4_income s s' leisure)
    (M + (1 - t) * (figure_2_D_4_income s s' leisure - M))

/-- **Figure 2.D.4** (MWG, p. 22). The budget set in (consumption, leisure) space:
coordinate `0` is consumption, coordinate `1` is leisure hours. -/
def figure_2_D_4_set (s s' t M : ℝ) : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ figure_2_D_4_consumption s s' t M (x 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ 24}

/-- **Exercise 2.D.4** (MWG, p. 36). The budget set of Figure 2.D.4 (wages `0 < s < s'`, a
tax rate `t ≥ 0` on labour income above `M > 8s`) is not convex: the overtime kink at
16 hours of leisure is convex toward the origin. -/
theorem exercise_2_D_4 {s s' t M : ℝ} (hs : 0 < s) (hss : s < s') (ht0 : 0 ≤ t)
    (hM : 8 * s < M) : ¬ Convex ℝ (figure_2_D_4_set s s' t M) := by
  intro h
  have hs' : 0 < s' := hs.trans hss
  set e : ℝ := min 1 ((M - 8 * s) / s') with he
  have he0 : 0 < e := lt_min one_pos (div_pos (by linarith) hs')
  have he1 : e ≤ 1 := min_le_left _ _
  have heM : s' * e ≤ M - 8 * s := by
    have : e ≤ (M - 8 * s) / s' := min_le_right _ _
    rw [le_div_iff₀ hs'] at this
    linarith
  -- the corner with no work
  have hA : (![0, 24] : Fin 2 → ℝ) ∈ figure_2_D_4_set s s' t M := by
    refine ⟨by simp, ?_, by simp, by simp⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, figure_2_D_4_consumption,
      figure_2_D_4_income]
    norm_num
    nlinarith
  -- a point with a little overtime and untaxed income
  have hyB : figure_2_D_4_income s s' (16 - e) = 8 * s + s' * e := by
    simp only [figure_2_D_4_income]
    split_ifs with hc
    · linarith
    · ring
  have hcB : figure_2_D_4_consumption s s' t M (16 - e) = 8 * s + s' * e := by
    simp only [figure_2_D_4_consumption, hyB]
    apply min_eq_left
    nlinarith
  have hB : (![8 * s + s' * e, 16 - e] : Fin 2 → ℝ) ∈ figure_2_D_4_set s s' t M := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcB] <;> nlinarith
  obtain ⟨_, hm, _, _⟩ := h hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hm
  have hle : figure_2_D_4_consumption s s' t M (1 / 2 * 24 + 1 / 2 * (16 - e)) ≤
      s * (24 - (1 / 2 * 24 + 1 / 2 * (16 - e))) := by
    simp only [figure_2_D_4_consumption, figure_2_D_4_income]
    split_ifs with hc
    · exact min_le_left _ _
    · exfalso
      apply hc
      linarith
  nlinarith

/-- **Exercise 2.D.1** (MWG, p. 36). A consumer living two periods, with wealth `w` at
birth, who can save or borrow `σ` at interest rate `r > -1`: the lifetime budget set is the
Walrasian budget set at present-value prices `(p₁, p₂/(1+r))`. -/
theorem exercise_2_D_1 {p : Fin 2 → ℝ} {r w : ℝ} (hr : -1 < r) :
    {x : Fin 2 → ℝ | x ∈ nonnegOrthant 2 ∧ ∃ σ : ℝ, p 0 * x 0 + σ = w ∧
      p 1 * x 1 ≤ (1 + r) * σ} = budgetSet ![p 0, p 1 / (1 + r)] w := by
  have hr' : 0 < 1 + r := by linarith
  ext x
  simp only [budgetSet, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨hx, σ, h1, h2⟩
    refine ⟨hx, ?_⟩
    have : p 1 * x 1 / (1 + r) ≤ σ := by rw [div_le_iff₀ hr']; linarith
    have h3 : p 1 / (1 + r) * x 1 = p 1 * x 1 / (1 + r) := by ring
    linarith
  · rintro ⟨hx, hb⟩
    refine ⟨hx, w - p 0 * x 0, by ring, ?_⟩
    have h3 : p 1 / (1 + r) * x 1 = p 1 * x 1 / (1 + r) := by ring
    rw [h3] at hb
    have : p 1 * x 1 / (1 + r) ≤ w - p 0 * x 0 := by linarith
    rw [div_le_iff₀ hr'] at this
    linarith

/-- **Exercise 2.D.2** (MWG, p. 36). Consumption good `x` at price `p` and leisure `h`, with
wage `s = 1`, 24 hours and no other wealth: `p·x ≤ 1·(24 - h)`, `0 ≤ h ≤ 24`. This is the
Walrasian budget set at prices `(p, 1)` and wealth 24 (the bound `h ≤ 24` is implied). -/
theorem exercise_2_D_2 {p : ℝ} (hp : 0 < p) :
    {x : Fin 2 → ℝ | x ∈ nonnegOrthant 2 ∧ x 1 ≤ 24 ∧ p * x 0 ≤ 1 * (24 - x 1)} =
      budgetSet ![p, 1] 24 := by
  ext x
  simp only [budgetSet, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨hx, _, hb⟩
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hb⟩
    have := mul_nonneg hp.le (hx 0)
    exact ⟨hx, by linarith, by linarith⟩

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandBasics.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Walrasian demand: homogeneity, Walras' law and comparative-statics notation

MWG, Section 2.E, pp. 23–26, and Exercises 2.E.1 (p. 23) and 2.E.7 (p. 37).

* Walrasian demand correspondences and functions on the domain `p ≫ 0`, `w > 0`;
  homogeneity of degree zero (Definition 2.E.1) and Walras' law (Definition 2.E.2), with the
  single-valued case bridged to the singleton correspondence.
* `B_{αp,αw} = B_{p,w}` (p. 23); Walrasian budget sets determine `(p, w)` up to scale, so a
  homogeneous demand depends only on the budget set (the choice-structure remark, p. 24); no
  finite set (in particular no two- or three-element set) is a Walrasian budget set.
* Normalisations `p_ℓ = 1` and `w = 1` (p. 24).
* Notation for derivatives: a derivative `D` of `(p, w) ↦ x(p, w)` at `(p, w)` is a
  continuous linear map; `∂x_ℓ/∂p_k` and `∂x_ℓ/∂w` are its values at coordinate directions,
  `D_p x` and `D_w x` collect them (pp. 25–26), and `D(v, c) = D_p x · v + c D_w x`.
* Engel functions, wealth expansion paths, normal, inferior and Giffen goods (pp. 24–26).
* Exercise 2.E.1: the given demand is homogeneous of degree zero for every `β`, and satisfies
  Walras' law if and only if `β = 1`. Exercise 2.E.7.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

/-- **Section 2.D–2.E** (MWG, pp. 21, 23). The price–wealth domain `p ≫ 0`, `w > 0`. -/
def PWDomain {L : ℕ} (p : Fin L → ℝ) (w : ℝ) : Prop := StrictlyPositive p ∧ 0 < w

/-- **Section 2.E** (MWG, p. 23). A Walrasian demand correspondence `x(p, w)`. -/
abbrev DemandCorrespondence (L : ℕ) := (Fin L → ℝ) → ℝ → Set (Fin L → ℝ)

/-- **Section 2.E** (MWG, p. 23). A single-valued Walrasian demand function `x(p, w)`. -/
abbrev DemandFunction (L : ℕ) := (Fin L → ℝ) → ℝ → Fin L → ℝ

/-- **Definition 2.E.1** (MWG, p. 23). The demand correspondence is homogeneous of degree zero:
`x(αp, αw) = x(p, w)` for all `p ≫ 0`, `w > 0`, `α > 0`. -/
def HomogeneousZeroCorr {L : ℕ} (x : DemandCorrespondence L) : Prop :=
  ∀ p w α, PWDomain p w → 0 < α → x (α • p) (α * w) = x p w

/-- **Definition 2.E.2** (MWG, p. 23). Walras' law: `p·x = w` for every `x ∈ x(p, w)`,
`p ≫ 0`, `w > 0`. -/
def WalrasLawCorr {L : ℕ} (x : DemandCorrespondence L) : Prop :=
  ∀ p w, PWDomain p w → ∀ y ∈ x p w, p ⬝ᵥ y = w

/-- **Definition 2.E.1** (MWG, p. 23) for a demand function. -/
def HomogeneousZero {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w α, PWDomain p w → 0 < α → x (α • p) (α * w) = x p w

/-- **Definition 2.E.2** (MWG, p. 23) for a demand function. -/
def WalrasLaw {L : ℕ} (x : DemandFunction L) : Prop := ∀ p w, PWDomain p w → p ⬝ᵥ x p w = w

/-- The singleton correspondence of a demand function. -/
def toCorrespondence {L : ℕ} (x : DemandFunction L) : DemandCorrespondence L :=
  fun p w => {x p w}

/-- Homogeneity of a demand function is homogeneity of its singleton correspondence. -/
theorem homogeneousZero_iff_corr {L : ℕ} (x : DemandFunction L) :
    HomogeneousZero x ↔ HomogeneousZeroCorr (toCorrespondence x) := by
  constructor
  · intro h p w α hd ha
    simp only [toCorrespondence, h p w α hd ha]
  · intro h p w α hd ha
    have := h p w α hd ha
    simpa [toCorrespondence] using this

/-- Walras' law for a demand function is Walras' law for its singleton correspondence. -/
theorem walrasLaw_iff_corr {L : ℕ} (x : DemandFunction L) :
    WalrasLaw x ↔ WalrasLawCorr (toCorrespondence x) := by
  constructor
  · intro h p w hd y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact h p w hd
  · intro h p w hd
    exact h p w hd _ rfl

/-- Scaling preserves the domain. -/
theorem pwDomain_smul {L : ℕ} {p : Fin L → ℝ} {w α : ℝ} (hd : PWDomain p w) (ha : 0 < α) :
    PWDomain (α • p) (α * w) :=
  ⟨fun l => by simpa using mul_pos ha (hd.1 l), mul_pos ha hd.2⟩

/-- **Section 2.E** (MWG, p. 23). A proportional change in prices and wealth leaves the budget
set unchanged: `B_{αp,αw} = B_{p,w}` for `α > 0`. -/
theorem budgetSet_smul {L : ℕ} (p : Fin L → ℝ) (w : ℝ) {α : ℝ} (ha : 0 < α) :
    budgetSet (α • p) (α * w) = budgetSet p w := by
  ext y
  simp only [budgetSet, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨hy, hb⟩
    exact ⟨hy, le_of_mul_le_mul_left hb ha⟩
  · rintro ⟨hy, hb⟩
    exact ⟨hy, mul_le_mul_of_nonneg_left hb ha.le⟩

/-- The vertex `(w/p_ℓ) e_ℓ` is a budget point. -/
theorem vertex_mem_budgetSet {L : ℕ} {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) :
    Pi.single l (w / p l) ∈ budgetSet p w := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · subst hk
      simpa using div_nonneg hd.2.le (hd.1 k).le
    · simp [hk]
  · rw [dotProduct_single, mul_div_cancel₀ _ (hd.1 l).ne']

/-- Walrasian budget sets determine price–wealth pairs up to scale: `B_{p,w} = B_{p',w'}`
forces `(p', w') = (w'/w)(p, w)`. -/
theorem budgetSet_eq_imp_proportional {L : ℕ} {p p' : Fin L → ℝ} {w w' : ℝ}
    (hd : PWDomain p w) (hd' : PWDomain p' w') (h : budgetSet p w = budgetSet p' w') :
    p' = (w' / w) • p := by
  funext l
  have h1 : Pi.single l (w / p l) ∈ budgetSet p' w' := h ▸ vertex_mem_budgetSet hd l
  have h2 : Pi.single l (w' / p' l) ∈ budgetSet p w := h ▸ vertex_mem_budgetSet hd' l
  have b1 := h1.2
  have b2 := h2.2
  rw [dotProduct_single] at b1 b2
  have hp := hd.1 l
  have hp' := hd'.1 l
  have hw := hd.2
  have hw' := hd'.2
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', div_le_iff₀ hp] at b1
  rw [mul_div_assoc', div_le_iff₀ hp'] at b2
  field_simp
  linarith

/-- **Section 2.E** (MWG, p. 24). Under homogeneity of degree zero, demand depends only on the
budget set: `B_{p,w} = B_{p',w'}` implies `x(p, w) = x(p', w')`. Hence `(𝓑^W, x(·))` is a
choice structure. -/
theorem demand_depends_only_on_budget {L : ℕ} {x : DemandFunction L} (hx : HomogeneousZero x)
    {p p' : Fin L → ℝ} {w w' : ℝ} (hd : PWDomain p w) (hd' : PWDomain p' w')
    (h : budgetSet p w = budgetSet p' w') : x p w = x p' w' := by
  have hp := budgetSet_eq_imp_proportional hd hd' h
  have ha : 0 < w' / w := div_pos hd'.2 hd.2
  have hw : w' = (w' / w) * w := by field_simp [hd.2.ne']
  calc x p w = x ((w' / w) • p) ((w' / w) * w) := (hx p w _ hd ha).symm
    _ = x p' w' := by rw [← hp, ← hw]

/-- **Section 2.E** (MWG, p. 24). The family of Walrasian budget sets
`𝓑^W = {B_{p,w} : p ≫ 0, w > 0}`. -/
def walrasianBudgetFamily (L : ℕ) : Set (Set (Fin L → ℝ)) :=
  {B | ∃ p w, PWDomain p w ∧ B = budgetSet p w}

/-- With at least one good, every Walrasian budget set is infinite. -/
theorem budgetSet_infinite {L : ℕ} {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) :
    (budgetSet p w).Infinite := by
  have hpos : 0 < w / p l := div_pos hd.2 (hd.1 l)
  let f : ℕ → Fin L → ℝ := fun n => Pi.single l ((1 / ((n : ℝ) + 1)) * (w / p l))
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrFun hab l
    simp only [f, Pi.single_eq_same] at this
    have h2 := mul_right_cancel₀ hpos.ne' this
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    field_simp at h2
    exact_mod_cast (by linarith : (a : ℝ) = b)
  have hmem : ∀ n, f n ∈ budgetSet p w := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ht0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = l
      · subst hk
        simpa [f] using mul_nonneg ht0 hpos.le
      · simp [f, hk]
    · simp only [f]
      rw [dotProduct_single]
      have : p l * (1 / ((n : ℝ) + 1) * (w / p l)) = 1 / ((n : ℝ) + 1) * w := by
        field_simp [(hd.1 l).ne']
      rw [this]
      nlinarith [hd.2]
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- **Section 2.E** (MWG, p. 24). With at least one good, `𝓑^W` contains no finite set; in
particular no two- or three-element subset of `X` is a Walrasian budget set. -/
theorem finite_not_mem_walrasianBudgetFamily {L : ℕ} (l : Fin L) {B : Set (Fin L → ℝ)}
    (hB : B.Finite) : B ∉ walrasianBudgetFamily L := by
  rintro ⟨p, w, hd, rfl⟩
  exact budgetSet_infinite hd l hB

/-- **Section 2.E** (MWG, p. 24). Normalisation `p_ℓ = 1`: under homogeneity of degree zero,
`x(p, w) = x(p/p_ℓ, w/p_ℓ)`. -/
theorem normalize_price {L : ℕ} {x : DemandFunction L} (hx : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) :
    x ((p l)⁻¹ • p) (w / p l) = x p w ∧ ((p l)⁻¹ • p) l = 1 := by
  have hp := hd.1 l
  refine ⟨?_, by simp [hp.ne']⟩
  rw [div_eq_inv_mul]
  exact hx p w _ hd (inv_pos.mpr hp)

/-- **Section 2.E** (MWG, p. 24). Normalisation `w = 1`: `x(p, w) = x(p/w, 1)`. -/
theorem normalize_wealth {L : ℕ} {x : DemandFunction L} (hx : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) : x (w⁻¹ • p) 1 = x p w := by
  have := hx p w w⁻¹ hd (inv_pos.mpr hd.2)
  rwa [inv_mul_cancel₀ hd.2.ne'] at this

/-! ### Derivative notation -/

/-- **Section 2.E** (MWG, p. 26). The price effect `∂x_ℓ/∂p_k` read off a derivative `D` of
`(p, w) ↦ x(p, w)`. -/
def priceEffect {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (l k : Fin L) : ℝ :=
  D (Pi.single k 1, 0) l

/-- **Section 2.E** (MWG, p. 24). The wealth effect `∂x_ℓ/∂w` read off a derivative `D`. -/
def wealthEffect {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (l : Fin L) : ℝ :=
  D (0, 1) l

/-- **Section 2.E** (MWG, p. 26). The matrix `D_p x(p, w)` of price effects. -/
def priceJacobian {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun l k => priceEffect D l k

/-- **Section 2.E** (MWG, p. 25). The vector `D_w x(p, w)` of wealth effects. -/
def wealthJacobian {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) : Fin L → ℝ :=
  fun l => wealthEffect D l

/-- A direction `(v, c)` decomposes along the coordinate directions. -/
theorem prod_eq_sum_single {L : ℕ} (v : Fin L → ℝ) (c : ℝ) :
    ((v, c) : (Fin L → ℝ) × ℝ) =
      ∑ k, v k • ((Pi.single k 1, 0) : (Fin L → ℝ) × ℝ) + c • ((0, 1) : (Fin L → ℝ) × ℝ) := by
  ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_mk, smul_zero, add_zero]
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  · simp [Prod.snd_sum]

/-- The derivative in direction `(v, c)` is `D_p x · v + c · D_w x`, componentwise
`∑_k (∂x_ℓ/∂p_k) v_k + (∂x_ℓ/∂w) c`. -/
theorem deriv_apply_eq {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (v : Fin L → ℝ)
    (c : ℝ) (l : Fin L) :
    D (v, c) l = ∑ k, priceEffect D l k * v k + wealthEffect D l * c := by
  rw [prod_eq_sum_single v c, map_add, map_sum]
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    priceEffect, wealthEffect]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · ring

/-- Matrix form: `D(v, c) = D_p x · v + c · D_w x`. -/
theorem deriv_apply_eq_mulVec {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ))
    (v : Fin L → ℝ) (c : ℝ) : D (v, c) = Matrix.mulVec (priceJacobian D) v + c • wealthJacobian D
 := by
  funext l
  rw [deriv_apply_eq]
  simp [Matrix.mulVec, dotProduct, priceJacobian, wealthJacobian, mul_comm]

/-! ### Comparative statics vocabulary -/

/-- **Section 2.E** (MWG, p. 24). The Engel function `w ↦ x(p̄, w)` at fixed prices. -/
def engelFunction {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) : ℝ → Fin L → ℝ :=
  fun w => x p w

/-- **Section 2.E** (MWG, p. 24). The wealth expansion path `E_p̄ = {x(p̄, w) : w > 0}`. -/
def wealthExpansionPath {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) : Set (Fin L → ℝ) :=
  {y | ∃ w, 0 < w ∧ y = x p w}

/-- **Section 2.E** (MWG, p. 25). Good `ℓ` is normal at `(p, w)`: `∂x_ℓ/∂w ≥ 0`. -/
def NormalAt {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ) (l : Fin L) : Prop :=
  0 ≤ wealthEffect (fderiv ℝ (Function.uncurry x) (p, w)) l

/-- **Section 2.E** (MWG, p. 25). Good `ℓ` is inferior at `(p, w)`: `∂x_ℓ/∂w < 0`. -/
def InferiorAt {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ) (l : Fin L) : Prop :=
  wealthEffect (fderiv ℝ (Function.uncurry x) (p, w)) l < 0

/-- **Section 2.E** (MWG, p. 25). Demand is normal: every good is normal at every `(p, w)`. -/
def NormalDemand {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w, PWDomain p w → ∀ l, NormalAt x p w l

/-- **Section 2.E** (MWG, p. 26). Good `ℓ` is a Giffen good at `(p, w)`: `∂x_ℓ/∂p_ℓ > 0`. -/
def GiffenAt {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ) (l : Fin L) : Prop :=
  0 < priceEffect (fderiv ℝ (Function.uncurry x) (p, w)) l l

/-- A good is inferior exactly when it is not normal. -/
theorem inferiorAt_iff_not_normalAt {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ)
    (l : Fin L) : InferiorAt x p w l ↔ ¬ NormalAt x p w l := not_le.symm

/-- Reading the effects off a known derivative. -/
theorem priceEffect_fderiv {L : ℕ} {x : DemandFunction L} {p : Fin L → ℝ} {w : ℝ}
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    fderiv ℝ (Function.uncurry x) (p, w) = D := hD.fderiv

/-! ### Exercises -/

/-- **Exercise 2.E.1** (MWG, p. 23). The three-good demand function
`x₁ = p₂/(p₁+p₂+p₃) · w/p₁`, `x₂ = p₃/(p₁+p₂+p₃) · w/p₂`,
`x₃ = βp₁/(p₁+p₂+p₃) · w/p₃` (goods indexed `0, 1, 2`). -/
noncomputable def demand_2_E_1 (β : ℝ) : DemandFunction 3 := fun p w =>
  ![p 1 / (p 0 + p 1 + p 2) * (w / p 0), p 2 / (p 0 + p 1 + p 2) * (w / p 1),
    β * p 0 / (p 0 + p 1 + p 2) * (w / p 2)]

/-- **Exercise 2.E.1** (MWG, p. 23). The demand is homogeneous of degree zero for every `β`
(in particular for `β = 1` and for `β ∈ (0, 1)`). -/
theorem exercise_2_E_1_homogeneous (β : ℝ) : HomogeneousZero (demand_2_E_1 β) := by
  intro p w α hd ha
  have h0 := (hd.1 0).ne'
  have h1 := (hd.1 1).ne'
  have h2 := (hd.1 2).ne'
  have hP : p 0 + p 1 + p 2 ≠ 0 := by have := hd.1 0; have := hd.1 1; have := hd.1 2; positivity
  have hα := ha.ne'
  funext l
  fin_cases l <;> simp [demand_2_E_1] <;> field_simp

/-- Expenditure on the Exercise 2.E.1 demand: `p·x = w(p₂ + p₃ + βp₁)/(p₁+p₂+p₃)`. -/
theorem demand_2_E_1_expenditure (β : ℝ) {p : Fin 3 → ℝ} {w : ℝ} (hd : PWDomain p w) :
    p ⬝ᵥ demand_2_E_1 β p w = w * (p 1 + p 2 + β * p 0) / (p 0 + p 1 + p 2) := by
  have h0 := (hd.1 0).ne'
  have h1 := (hd.1 1).ne'
  have h2 := (hd.1 2).ne'
  have hP : p 0 + p 1 + p 2 ≠ 0 := by have := hd.1 0; have := hd.1 1; have := hd.1 2; positivity
  simp [dotProduct, Fin.sum_univ_three, demand_2_E_1]
  field_simp

/-- **Exercise 2.E.1** (MWG, p. 23). The demand satisfies Walras' law if and only if `β = 1`;
so it does for `β = 1` and does not for any `β ∈ (0, 1)`. -/
theorem exercise_2_E_1_walras_iff (β : ℝ) : WalrasLaw (demand_2_E_1 β) ↔ β = 1 := by
  constructor
  · intro h
    have hd : PWDomain (fun _ : Fin 3 => (1 : ℝ)) 1 := ⟨fun _ => one_pos, one_pos⟩
    have := h _ _ hd
    rw [demand_2_E_1_expenditure β hd] at this
    norm_num at this
    linarith
  · rintro rfl p w hd
    rw [demand_2_E_1_expenditure 1 hd]
    have hP : p 0 + p 1 + p 2 ≠ 0 := by
      have := hd.1 0; have := hd.1 1; have := hd.1 2; positivity
    field_simp
    ring

/-- **Exercise 2.E.7** (MWG, p. 37). In a two-good economy, Walras' law and
`x₁(p, w) = αw/p₁` force `x₂(p, w) = (1 - α)w/p₂`, and the demand is homogeneous of degree
zero. -/
theorem exercise_2_E_7 {x : DemandFunction 2} {α : ℝ} (hW : WalrasLaw x)
    (h1 : ∀ p w, PWDomain p w → x p w 0 = α * w / p 0) :
    (∀ p w, PWDomain p w → x p w 1 = (1 - α) * w / p 1) ∧ HomogeneousZero x := by
  have h2 : ∀ p w, PWDomain p w → x p w 1 = (1 - α) * w / p 1 := by
    intro p w hd
    have hw := hW p w hd
    simp only [dotProduct, Fin.sum_univ_two] at hw
    rw [h1 p w hd] at hw
    have hp0 := (hd.1 0).ne'
    have hp1 := (hd.1 1).ne'
    field_simp
    field_simp at hw
    linarith
  refine ⟨h2, fun p w a hd ha => ?_⟩
  have hd' := pwDomain_smul hd ha
  funext l
  fin_cases l
  · simp only [Fin.zero_eta]
    rw [h1 _ _ hd', h1 _ _ hd]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne', (hd.1 0).ne']
  · simp only [Fin.mk_one]
    rw [h2 _ _ hd', h2 _ _ hd]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne', (hd.1 1).ne']

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/Basic.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Choice, preference, and utility

Kreps I, §1.1, pp. 1-4: feasible choice, finite nonemptiness, choice coherence,
complete and transitive preferences, and equations (1.1)-(1.3).

Choice is extended to the empty menu by the empty set. Nonemptiness is a separate
hypothesis, imposed only on finite nonempty menus in `FiniteNonempty`.
`FeasibleOn` and `CoherentOn` retain restricted menu domains for Problems 1.15-1.16.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*}

/-- The complete collection of nonempty menus. -/
def FullMenus (X : Type*) : Set (Set X) := {A | A.Nonempty}

/-- A choice rule returns a set of acceptable alternatives from each menu. -/
abbrev ChoiceRule (X : Type*) := Set X → Set X

/-- Feasibility on an explicitly specified menu domain. -/
def FeasibleOn (menus : Set (Set X)) (c : ChoiceRule X) : Prop :=
  ∀ A ∈ menus, c A ⊆ A

/-- Feasibility for the full-domain extension, including the empty menu. -/
def Feasible (c : ChoiceRule X) : Prop := ∀ A, c A ⊆ A

/-- **Definition 1.1a.** Choice is nonempty on every finite nonempty menu. -/
def FiniteNonempty (c : ChoiceRule X) : Prop :=
  ∀ A, A.Finite → A.Nonempty → (c A).Nonempty

/-- **Definition 1.1b.** Coherence with an explicit admissible-menu domain. -/
def CoherentOn (menus : Set (Set X)) (c : ChoiceRule X) : Prop :=
  ∀ A ∈ menus, ∀ B ∈ menus, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B,
    x ∈ c A → y ∉ c A → y ∉ c B

/-- **Definition 1.1b.** Full-domain choice coherence. -/
def Coherent (c : ChoiceRule X) : Prop :=
  ∀ A B, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ∈ c A → y ∉ c A → y ∉ c B

/-- **Definition 1.1c.** Every pair of alternatives can be compared. -/
def Complete (r : X → X → Prop) : Prop := ∀ x y, r x y ∨ r y x

/-- **Definition 1.1d.** The preference relation is transitive. -/
def TransitivePref (r : X → X → Prop) : Prop :=
  ∀ x y z, r x y → r y z → r x z

/-- Complete and transitive weak preference; indifference is allowed. -/
def Rational (r : X → X → Prop) : Prop := Complete r ∧ TransitivePref r

/-- Equation (1.2): all alternatives at least as good as every menu member. -/
def PrefChoice (r : X → X → Prop) (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∀ y ∈ A, r x y}

/-- Equation (1.3): preference induced by a real-valued utility function. -/
def UtilityPref (u : X → ℝ) (x y : X) : Prop := u y ≤ u x

/-- Equation (1.1): the full set of utility-maximizing alternatives. -/
def UtilityChoice (u : X → ℝ) : ChoiceRule X := PrefChoice (UtilityPref u)

/-- A numerical function represents preference, with the book's orientation. -/
def Represents (u : X → ℝ) (r : X → X → Prop) : Prop :=
  ∀ x y, r x y ↔ u y ≤ u x

/-- Preference revealed by choice from pairs, including singleton pairs. -/
def Revealed (c : ChoiceRule X) (x y : X) : Prop := x ∈ c {x, y}

/-- Strict preference derived from weak preference. -/
def Strict (r : X → X → Prop) (x y : X) : Prop := r x y ∧ ¬r y x

/-- Indifference derived from weak preference. -/
def Indifferent (r : X → X → Prop) (x y : X) : Prop := r x y ∧ r y x

/-- **Definition 1.6**, p. 7: the alternatives no better than `x`. -/
def NoBetterThan (r : X → X → Prop) (x : X) : Set X := {y | r x y}

/-- Complete preferences are reflexive. -/
theorem complete_refl {r : X → X → Prop} (hc : Complete r) (x : X) : r x x :=
  (hc x x).elim id id

/-- Choice generated by a preference relation is feasible. -/
theorem prefChoice_feasible (r : X → X → Prop) : Feasible (PrefChoice r) :=
  fun _ _ h => h.1

/-- A feasible full-domain choice selects nothing from the empty menu. -/
theorem feasible_empty {c : ChoiceRule X} (hc : Feasible c) : c ∅ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hc ∅ hx

/-- Equal numerical representations give identical maximizing sets. -/
theorem represents_choice {u : X → ℝ} {r : X → X → Prop} (hu : Represents u r) :
    PrefChoice r = UtilityChoice u := by
  ext A x
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨hx, fun y hy => (hu x y).mp (hr y hy)⟩
  · rintro ⟨hx, hu'⟩
    exact ⟨hx, fun y hy => (hu x y).mpr (hu' y hy)⟩

/-- The full-domain coherence condition is exactly coherence on nonempty menus. -/
theorem coherent_iff_on_full {c : ChoiceRule X} :
    Coherent c ↔ CoherentOn (FullMenus X) c := by
  constructor
  · intro h A _ B _ x hx y hy
    exact h A B x hx y hy
  · intro h A B x hx y hy
    exact h A ⟨x, hx.1⟩ B ⟨x, hx.2⟩ x hx y hy

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/Basic.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Classical demand theory: the shared foundation

MWG, Sections 3.B-3.D, pp. 40-57. This module fixes the objects used throughout Chapter 3.

* The commodity space is `Fin L → ℝ` with the consumption set `X` a subset of it; the
  default consumption set is MWG Chapter 2's `nonnegOrthant L` (`ℝ^L_+`).
* A preference relation is a relation `r : (Fin L → ℝ) → (Fin L → ℝ) → Prop` (`r x y` reads
  `x ≿ y`). Every property is stated *on a consumption set* `X`, i.e. quantified over the
  bundles in `X` only, so one relation can be studied on `ℝ^L_+` or on the quasilinear domain
  `(-∞, ∞) × ℝ^{L-1}_+` (Definition 3.B.7). Strict preference and indifference are Kreps
  Chapter 2's `Strict` and `Indifferent` (they are the derived relations of MWG Chapter 1).
* Definitions 3.B.1-3.B.7 and 3.C.1: rationality, monotonicity, strong monotonicity, local
  nonsatiation (with the book's Euclidean distance, footnote 3), contour and indifference
  sets, convexity, strict convexity, homotheticity, quasilinearity and continuity.
* Section 3.D: the utility maximization problem on a consumption set, the Walrasian demand
  correspondence `x(p, w)` (from a utility or directly from a preference), and the indirect
  utility function `v(p, w) = sup {u(x) : x ∈ B_{p,w}}`.

Representation of a preference by a utility on a consumption set is `RepresentsOn`.
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {L : ℕ}

/-- **Footnote 3** (MWG, p. 42). The Euclidean distance `‖x - y‖ = (∑ (x_l - y_l)^2)^{1/2}`
between two commodity bundles. -/
noncomputable def euclidDist (x y : Fin L → ℝ) : ℝ := Real.sqrt (∑ l, (x l - y l) ^ 2)

/-- The Euclidean distance is nonnegative. -/
theorem euclidDist_nonneg (x y : Fin L → ℝ) : 0 ≤ euclidDist x y := Real.sqrt_nonneg _

/-- The Euclidean distance is symmetric. -/
theorem euclidDist_comm (x y : Fin L → ℝ) : euclidDist x y = euclidDist y x := by
  unfold euclidDist
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Each coordinate difference is bounded by the Euclidean distance. -/
theorem abs_sub_le_euclidDist (x y : Fin L → ℝ) (l : Fin L) : |x l - y l| ≤ euclidDist x y := by
  unfold euclidDist
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun l => (x l - y l) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ l)

/-- The sup-norm distance of Mathlib's `Fin L → ℝ` is at most the Euclidean distance. -/
theorem dist_le_euclidDist (x y : Fin L → ℝ) : dist x y ≤ euclidDist x y := by
  rw [dist_pi_le_iff (euclidDist_nonneg x y)]
  intro l
  rw [Real.dist_eq]
  exact abs_sub_le_euclidDist x y l

/-- The Euclidean distance is at most `√L` times the sup-norm distance. -/
theorem euclidDist_le_sqrt_mul_dist (x y : Fin L → ℝ) :
    euclidDist x y ≤ Real.sqrt L * dist x y := by
  unfold euclidDist
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg L)]
  apply Real.sqrt_le_sqrt
  have h : ∀ l, (x l - y l) ^ 2 ≤ dist x y ^ 2 := by
    intro l
    rw [← sq_abs]
    have := dist_le_pi_dist x y l
    rw [Real.dist_eq] at this
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc ∑ l, (x l - y l) ^ 2 ≤ ∑ _l : Fin L, dist x y ^ 2 := Finset.sum_le_sum fun l _ => h l
    _ = L * dist x y ^ 2 := by simp

/-- Translating a bundle by `c` in every coordinate moves it Euclidean distance `√L |c|`. -/
theorem euclidDist_add_const (x : Fin L → ℝ) (c : ℝ) :
    euclidDist (x + fun _ => c) x = Real.sqrt L * |c| := by
  unfold euclidDist
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Nat.cast_nonneg L)]
  congr 1
  simp

/-- A finite family of positive numbers has a common positive lower bound. -/
theorem exists_pos_le_of_pos (f : Fin L → ℝ) (hf : ∀ l, 0 < f l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l, ε ≤ f l := by
  classical
  refine ⟨(insert 1 (Finset.univ.image f)).min' (Finset.insert_nonempty _ _), ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp h
      exact hf l
  · intro l
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
      (Finset.mem_univ l)))

/-- **Definition 3.B.1** (MWG, p. 42). A preference relation is rational on the consumption set
`X` if it is complete and transitive on `X`. -/
def RationalOn (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, r x y ∨ r y x) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r x y → r y z → r x z)

/-- The restriction of a relation on commodity vectors to the bundles of `X`. -/
def restrictPref (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    X → X → Prop := fun a b => r a.1 b.1

/-- A utility function `u` represents `r` on `X`: `x ≿ y ⟺ u(x) ≥ u(y)` for `x, y ∈ X`
(MWG, Definition 1.B.2, used on the consumption set throughout Chapter 3). -/
def RepresentsOn (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ)
    (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, r x y ↔ u y ≤ u x

/-- The preference relation represented by a utility function: `x ≿ y ⟺ u(x) ≥ u(y)`. -/
def utilityPref (u : (Fin L → ℝ) → ℝ) (x y : Fin L → ℝ) : Prop := u y ≤ u x

/-- **Definition 3.B.2** (MWG, p. 42). `≿` is monotone on `X` if `x ∈ X` and `y ≫ x` imply
`y ≻ x`. (The book also assumes free disposal of `X`; the definition asks for `y ∈ X`.) -/
def PrefMonotone (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (∀ l, x l < y l) → Strict r y x

/-- **Definition 3.B.2** (MWG, p. 42). `≿` is strongly monotone on `X` if `y ≥ x` and `y ≠ x`
imply `y ≻ x`. -/
def PrefStronglyMonotone (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≤ y → y ≠ x → Strict r y x

/-- **Definition 3.B.3** (MWG, p. 42). `≿` is locally nonsatiated on `X` if for every `x ∈ X`
and `ε > 0` there is `y ∈ X` with `‖y - x‖ ≤ ε` (Euclidean distance) and `y ≻ x`. -/
def LocallyNonsatiated (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, ∀ ε : ℝ, 0 < ε → ∃ y ∈ X, euclidDist y x ≤ ε ∧ Strict r y x

/-- **Section 3.B** (MWG, p. 43). The upper contour set `{y ∈ X : y ≿ x}`. -/
def upperContour (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop)
    (x : Fin L → ℝ) : Set (Fin L → ℝ) := {y | y ∈ X ∧ r y x}

/-- **Section 3.B** (MWG, p. 43). The lower contour set `{y ∈ X : x ≿ y}`. -/
def lowerContour (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop)
    (x : Fin L → ℝ) : Set (Fin L → ℝ) := {y | y ∈ X ∧ r x y}

/-- **Section 3.B** (MWG, p. 43). The indifference set `{y ∈ X : y ∼ x}`. -/
def indifferenceSet (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop)
    (x : Fin L → ℝ) : Set (Fin L → ℝ) := {y | y ∈ X ∧ Indifferent r y x}

/-- **Definition 3.B.4** (MWG, p. 44). `≿` is convex on `X` if every upper contour set
`{y ∈ X : y ≿ x}`, `x ∈ X`, is convex. -/
def PrefConvex (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ x ∈ X, Convex ℝ (upperContour X r x)

/-- **Definition 3.B.5** (MWG, p. 44). `≿` is strictly convex on `X` if `y ≿ x`, `z ≿ x` and
`y ≠ z` imply `αy + (1 - α)z ≻ x` for all `α ∈ (0, 1)`. -/
def PrefStrictlyConvex (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r y x → r z x → y ≠ z → ∀ α : ℝ, 0 < α → α < 1 →
    Strict r (α • y + (1 - α) • z) x

/-- **Definition 3.B.6** (MWG, p. 45). `≿` is homothetic on `X` if `x ∼ y` implies
`αx ∼ αy` for every `α ≥ 0`. (The book defines homotheticity for monotone `≿` on `ℝ^L_+`;
monotonicity is a separate hypothesis wherever it is used.) -/
def Homothetic (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Indifferent r x y → ∀ α : ℝ, 0 ≤ α → Indifferent r (α • x) (α • y)

/-- **Definition 3.B.7** (MWG, p. 45). The quasilinear consumption set
`(-∞, ∞) × ℝ^{L-1}_+` with numeraire commodity `k`: every other coordinate is nonnegative
(footnote 5 allows any commodity as numeraire; the book's case is `k = 1`). -/
def quasilinearDomain (k : Fin L) : Set (Fin L → ℝ) := {x | ∀ l, l ≠ k → 0 ≤ x l}

/-- The unit vector `e_k`. -/
def unitVec (k : Fin L) : Fin L → ℝ := Pi.single k 1

/-- **Definition 3.B.7** (MWG, p. 45). `≿` on `(-∞, ∞) × ℝ^{L-1}_+` is quasilinear with
respect to commodity `k`: (i) `x ∼ y` implies `x + αe_k ∼ y + αe_k` for all `α ∈ ℝ`, and
(ii) good `k` is desirable, `x + αe_k ≻ x` for all `x` and `α > 0`. -/
def QuasilinearWrt (k : Fin L) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  (∀ x ∈ quasilinearDomain k, ∀ y ∈ quasilinearDomain k, Indifferent r x y →
      ∀ α : ℝ, Indifferent r (x + α • unitVec k) (y + α • unitVec k)) ∧
    ∀ x ∈ quasilinearDomain k, ∀ α : ℝ, 0 < α → Strict r (x + α • unitVec k) x

/-- **Definition 3.C.1** (MWG, p. 46). `≿` is continuous on `X` if it is preserved under
limits: whenever `xⁿ ≿ yⁿ` for all `n` with `xⁿ → x`, `yⁿ → y` (all in `X`), `x ≿ y`. -/
def PrefContinuous (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ (xs ys : ℕ → Fin L → ℝ) (x y : Fin L → ℝ), (∀ n, xs n ∈ X) → (∀ n, ys n ∈ X) →
    x ∈ X → y ∈ X → (∀ n, r (xs n) (ys n)) →
    Filter.Tendsto xs Filter.atTop (nhds x) → Filter.Tendsto ys Filter.atTop (nhds y) → r x y

/-- **Section 3.D** (MWG, p. 50). The solution set of the utility maximization problem on the
consumption set `X`: `max u(x)` subject to `x ∈ X`, `p·x ≤ w`. -/
def walrasianDemandOn (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ)
    (w : ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ budgetSetOn X p w ∧ ∀ y ∈ budgetSetOn X p w, u y ≤ u x}

/-- **Section 3.D** (MWG, p. 51). The Walrasian demand correspondence `x(p, w)`: the solution
set of the UMP `max_{x ≥ 0} u(x)` subject to `p·x ≤ w`. -/
def walrasianDemand (u : (Fin L → ℝ) → ℝ) : DemandCorrespondence L :=
  fun p w => walrasianDemandOn (nonnegOrthant L) u p w

/-- **Section 3.D** (MWG, p. 51). The Walrasian demand correspondence of a preference
relation: the `≿`-best elements of `B_{p,w}`. -/
def walrasianDemandPref (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : DemandCorrespondence L :=
  fun p w => {x | x ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, r x y}

/-- **Section 3.D** (MWG, p. 56). The value function of the UMP on `X`,
`sup {u(x) : x ∈ X, p·x ≤ w}`; it equals `u(x*)` at every solution `x*`. -/
noncomputable def indirectUtilityOn (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ)
    (p : Fin L → ℝ) (w : ℝ) : ℝ := sSup (u '' budgetSetOn X p w)

/-- **Section 3.D** (MWG, p. 56). The indirect utility function `v(p, w)`. -/
noncomputable def indirectUtility (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (w : ℝ) : ℝ :=
  indirectUtilityOn (nonnegOrthant L) u p w

/-- Membership in the Walrasian demand correspondence, unfolded. -/
theorem mem_walrasianDemand_iff (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (w : ℝ)
    (x : Fin L → ℝ) :
    x ∈ walrasianDemand u p w ↔ x ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, u y ≤ u x :=
  Iff.rfl

/-- The demand of a utility function is the demand of the preference it induces. -/
theorem walrasianDemand_eq_pref (u : (Fin L → ℝ) → ℝ) :
    walrasianDemand u = walrasianDemandPref (utilityPref u) := rfl

/-- If `u` represents `≿` on `ℝ^L_+`, the utility and preference demands coincide. -/
theorem walrasianDemand_eq_pref_of_represents {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn (nonnegOrthant L) u r)
    (p : Fin L → ℝ) (w : ℝ) : walrasianDemand u p w = walrasianDemandPref r p w := by
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy => (hu x hx.1 y hy.1).mpr (hmax y hy)⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy => (hu x hx.1 y hy.1).mp (hmax y hy)⟩

/-- The indirect utility equals the utility of any demanded bundle. -/
theorem indirectUtilityOn_eq_of_mem {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ walrasianDemandOn X u p w) :
    indirectUtilityOn X u p w = u x := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hx.2 y hy

/-- **Section 3.D** (MWG, p. 56). `v(p, w) = u(x*)` for any `x* ∈ x(p, w)`. -/
theorem indirectUtility_eq_of_mem {u : (Fin L → ℝ) → ℝ} {p : Fin L → ℝ} {w : ℝ}
    {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p w) : indirectUtility u p w = u x :=
  indirectUtilityOn_eq_of_mem hx

/-- Rationality on `X` is Kreps's rationality of the restricted relation. -/
theorem rationalOn_iff_rational (X : Set (Fin L → ℝ))
    (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    RationalOn X r ↔ Rational (restrictPref X r) := by
  constructor
  · rintro ⟨hc, ht⟩
    exact ⟨fun a b => hc a.1 a.2 b.1 b.2, fun a b c => ht a.1 a.2 b.1 b.2 c.1 c.2⟩
  · rintro ⟨hc, ht⟩
    exact ⟨fun x hx y hy => hc ⟨x, hx⟩ ⟨y, hy⟩,
      fun x hx y hy z hz => ht ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩⟩

/-- Representation on `X` is Kreps's representation of the restricted relation. -/
theorem representsOn_iff_represents (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ)
    (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    RepresentsOn X u r ↔ Represents (fun a : X => u a.1) (restrictPref X r) := by
  constructor
  · intro h a b
    exact h a.1 a.2 b.1 b.2
  · intro h x hx y hy
    exact h ⟨x, hx⟩ ⟨y, hy⟩

/-- A relation represented by a utility on `X` is rational on `X`. -/
theorem RepresentsOn.rationalOn {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) : RationalOn X r := by
  refine ⟨fun x hx y hy => ?_, fun x hx y hy z hz hxy hyz => ?_⟩
  · rcases le_total (u y) (u x) with h | h
    · exact Or.inl ((hu x hx y hy).mpr h)
    · exact Or.inr ((hu y hy x hx).mpr h)
  · exact (hu x hx z hz).mpr (((hu y hy z hz).mp hyz).trans ((hu x hx y hy).mp hxy))

/-- Strict preference through a representation: `x ≻ y ⟺ u(x) > u(y)`. -/
theorem RepresentsOn.strict_iff {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) {x y : Fin L → ℝ}
    (hx : x ∈ X) (hy : y ∈ X) : Strict r x y ↔ u y < u x := by
  rw [Strict, hu x hx y hy, hu y hy x hx, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Indifference through a representation: `x ∼ y ⟺ u(x) = u(y)`. -/
theorem RepresentsOn.indifferent_iff {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) {x y : Fin L → ℝ}
    (hx : x ∈ X) (hy : y ∈ X) : Indifferent r x y ↔ u x = u y := by
  rw [Indifferent, hu x hx y hy, hu y hy x hx]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- A utility function represents the preference it induces, on every consumption set. -/
theorem representsOn_utilityPref (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ) :
    RepresentsOn X u (utilityPref u) := fun _ _ _ _ => Iff.rfl

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/AppendixMA.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Matrix notation for derivatives

MWG, Mathematical Appendix, Section M.A, pp. 926–927.

Vectors of `ℝ^N` are columns (`Fin N → ℝ`); the inner product is `x·y = ∑ xₙyₙ = xᵀy`, and
`x·A` means `xᵀA`. For a differentiable `f : ℝ^N → ℝ^M` the derivative at `x` is a continuous
linear map `f'`; its matrix `Df(x)` has `mn` entry `∂fₘ/∂xₙ` (`jacobian`). For `M = 1` the
gradient is `∇f(x) = [Df(x)]ᵀ`. Partial derivative matrices `D_x f(x, y)` restrict the
derivative to the `x`-variables. The Hessian is the derivative matrix of the gradient.

Proved: the chain rule (M.A.1) in matrix form, and the product rules (M.A.2)–(M.A.5), including
that (M.A.4) is a special case of (M.A.5) and that `g(x) Dh(x)` has rank at most one.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

/-- **Section M.A** (MWG, p. 926). The inner product is `x·y = xᵀy`, the single entry of the
`1 × 1` matrix `xᵀ y`. -/
theorem dotProduct_eq_transpose_mul {N : ℕ} (x y : Fin N → ℝ) :
    x ⬝ᵥ y =
      (Matrix.transpose (Matrix.replicateCol Unit x) * Matrix.replicateCol Unit y) () () := by
  simp [Matrix.mul_apply, dotProduct]

/-- **Section M.A** (MWG, p. 926). `x·A` is `xᵀA`. -/
theorem vecMul_eq_transpose_mul {N M : ℕ} (x : Fin N → ℝ) (A : Matrix (Fin N) (Fin M) ℝ) :
    Matrix.vecMul x A = fun m => (Matrix.transpose (Matrix.replicateCol Unit x) * A) () m := by
  funext m
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- **Section M.A** (MWG, p. 926). The derivative matrix `Df(x)` of a linear map `f'`: the
`mn` entry is `∂fₘ/∂xₙ = f'(eₙ)ₘ`. -/
def jacobian {N M : ℕ} (f' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun m n => f' (Pi.single n 1) m

/-- The derivative acts on a direction by multiplication with its matrix:
`f'(v) = Df(x) v`. -/
theorem jacobian_mulVec {N M : ℕ} (f' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)) (v : Fin N → ℝ) :
    Matrix.mulVec (jacobian f') v = f' v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  funext m
  simp only [map_sum, Finset.sum_apply, jacobian, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : Pi.single n (v n) = v n • (Pi.single n (1 : ℝ) : Fin N → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Section M.A** (MWG, pp. 926–927). The gradient `∇f(x) ∈ ℝ^N` of a real-valued function,
the vector of partial derivatives `∂f/∂xₙ = f'(eₙ)`. -/
def gradientVec {N : ℕ} (f' : (Fin N → ℝ) →L[ℝ] ℝ) : Fin N → ℝ := fun n => f' (Pi.single n 1)

/-- **Section M.A** (MWG, p. 927). For `M = 1`, `∇f(x) = [Df(x)]ᵀ`: the `1 × N` derivative
matrix of `x ↦ (f x)` is the transpose of the gradient column. -/
theorem gradient_eq_transpose_jacobian {N : ℕ} (f' : (Fin N → ℝ) →L[ℝ] ℝ) :
    Matrix.replicateCol (Fin 1) (gradientVec f') =
      Matrix.transpose (jacobian (ContinuousLinearMap.pi fun _ : Fin 1 => f')) := by
  ext n u
  simp [gradientVec, jacobian]

/-- The gradient represents the derivative: `f'(v) = ∇f(x)·v`. -/
theorem fderiv_apply_eq_gradient_dot {N : ℕ} (f' : (Fin N → ℝ) →L[ℝ] ℝ) (v : Fin N → ℝ) :
    f' v = gradientVec f' ⬝ᵥ v := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  simp only [map_sum, gradientVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : Pi.single n (v n) = v n • (Pi.single n (1 : ℝ) : Fin N → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- **Section M.A** (MWG, p. 927). For `f : ℝ^{N+K} → ℝ^M`, the partial derivative matrix
`D_x f(x, y)`: the `M × N` matrix of `∂fₘ/∂xₙ`. -/
def partialJacobianFst {N K M : ℕ} (f' : ((Fin N → ℝ) × (Fin K → ℝ)) →L[ℝ] (Fin M → ℝ)) :
    Matrix (Fin M) (Fin N) ℝ :=
  jacobian (f'.comp (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin K → ℝ)))

/-- `D_x f(x, y)` has `mn` entry `∂fₘ(x, y)/∂xₙ`: the derivative in direction `(eₙ, 0)`. -/
theorem partialJacobianFst_apply {N K M : ℕ}
    (f' : ((Fin N → ℝ) × (Fin K → ℝ)) →L[ℝ] (Fin M → ℝ)) (m : Fin M) (n : Fin N) :
    partialJacobianFst f' m n = f' (Pi.single n 1, 0) m := rfl

/-- **Section M.A** (MWG, p. 927). The Hessian `D²f(x) = D[∇f(x)]`: the derivative matrix of the
gradient map `y ↦ ∇f(y)`. -/
noncomputable def hessianMatrix {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  jacobian (fderiv ℝ (fun y => gradientVec (fderiv ℝ f y)) x)

/-- **Equation (M.A.1)** (MWG, p. 927), the chain rule: if `g : ℝ^S → ℝ^N` is differentiable at
`x` and `f : ℝ^N → ℝ^M` at `g(x)`, then `f ∘ g` is differentiable at `x` and
`D_x f(g(x)) = Df(g(x)) Dg(x)`. -/
theorem equation_M_A_1 {S N M : ℕ} {g : (Fin S → ℝ) → (Fin N → ℝ)}
    {f : (Fin N → ℝ) → (Fin M → ℝ)} {x : Fin S → ℝ} {g' : (Fin S → ℝ) →L[ℝ] (Fin N → ℝ)}
    {f' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)} (hg : HasFDerivAt g g' x) (hf : HasFDerivAt f f' (g x)) :
    HasFDerivAt (f ∘ g) (f'.comp g') x ∧ jacobian (f'.comp g') = jacobian f' * jacobian g' := by
  refine ⟨hf.comp x hg, ?_⟩
  ext m s
  rw [Matrix.mul_apply]
  have := congrFun (jacobian_mulVec f' (g' (Pi.single s 1))) m
  simp only [jacobian, Matrix.of_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    at this ⊢
  rw [← this]
  simp [Matrix.mulVec, dotProduct]

/-- **Equation (M.A.2)** (MWG, p. 927), the product rule for `f = g h` with `g, h : ℝ^N → ℝ`:
`Df(x) = g(x) Dh(x) + h(x) Dg(x)`, equivalently `∇f(x) = g(x)∇h(x) + h(x)∇g(x)`. -/
theorem equation_M_A_2 {N : ℕ} {g h : (Fin N → ℝ) → ℝ} {x : Fin N → ℝ}
    {g' h' : (Fin N → ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g g' x) (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => g y * h y) (g x • h' + h x • g') x ∧
      gradientVec (g x • h' + h x • g') = g x • gradientVec h' + h x • gradientVec g' := by
  refine ⟨hg.fun_mul hh, ?_⟩
  funext n
  simp [gradientVec]

/-- **Equation (M.A.3)** (MWG, p. 927), the product rule for the inner product `f = g·h` of
`g, h : ℝ^N → ℝ^M`: `Df(x) = g(x)·Dh(x) + h(x)·Dg(x)`, where `h(x)·Dg(x) = [h(x)]ᵀDg(x)`. -/
theorem equation_M_A_3 {N M : ℕ} {g h : (Fin N → ℝ) → (Fin M → ℝ)} {x : Fin N → ℝ}
    {g' h' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)} (hg : HasFDerivAt g g' x)
    (hh : HasFDerivAt h h' x) :
    ∃ f' : (Fin N → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => g y ⬝ᵥ h y) f' x ∧
      gradientVec f' = Matrix.vecMul (g x) (jacobian h') + Matrix.vecMul (h x) (jacobian g') := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt (fun y => g y m * h y m)
        (g x m • (ContinuousLinearMap.proj m).comp h' +
          h x m • (ContinuousLinearMap.proj m).comp g') x := by
    intro m _
    exact (hasFDerivAt_pi'.mp hg m).fun_mul (hasFDerivAt_pi'.mp hh m)
  refine ⟨_, HasFDerivAt.fun_sum hterm, ?_⟩
  funext n
  simp [gradientVec, Matrix.vecMul, dotProduct, jacobian, Finset.sum_add_distrib]

/-- **Equation (M.A.5)** (MWG, p. 927), the product rule for `f = h g` with `h : ℝ^N → ℝ` and
`g : ℝ^N → ℝ^M`: `Df(x) = h(x) Dg(x) + g(x) Dh(x)`, where `g(x) Dh(x)` is the `M × N` outer
product. -/
theorem equation_M_A_5 {N M : ℕ} {h : (Fin N → ℝ) → ℝ} {g : (Fin N → ℝ) → (Fin M → ℝ)}
    {x : Fin N → ℝ} {h' : (Fin N → ℝ) →L[ℝ] ℝ} {g' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)}
    (hh : HasFDerivAt h h' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => h y • g y) (h x • g' + h'.smulRight (g x)) x ∧
      jacobian (h x • g' + h'.smulRight (g x)) =
        h x • jacobian g' + Matrix.vecMulVec (g x) (gradientVec h') := by
  refine ⟨hh.fun_smul hg, ?_⟩
  ext m n
  simp [jacobian, gradientVec, Matrix.vecMulVec, mul_comm]

/-- **Section M.A** (MWG, p. 927). The outer product `g(x) Dh(x)` has rank at most one. -/
theorem rank_vecMulVec_le_one {N M : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ) :
    Matrix.rank (Matrix.vecMulVec a b) ≤ 1 := by
  rw [Matrix.vecMulVec_eq (Fin 1)]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- **Equation (M.A.4)** (MWG, p. 927), the product rule for `f = α g` with `α : ℝ → ℝ` and
`g : ℝ → ℝ^M`: `Df(x) = α(x) Dg(x) + α'(x) g(x)`. It is the special case `N = 1` of (M.A.5). -/
theorem equation_M_A_4 {M : ℕ} {α : ℝ → ℝ} {g : ℝ → (Fin M → ℝ)} {x α' : ℝ}
    {g' : Fin M → ℝ} (hα : HasDerivAt α α' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => α y • g y) (α x • g' + α' • g x) x :=
  hα.smul hg

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/DualitySupport.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Duality: a mathematical introduction

MWG, Section 3.F, pp. 63-67. Half-spaces and hyperplanes, the support function
`μ_K(p) = inf {p·x : x ∈ K}` (Definition 3.F.1) and the duality theorem (Proposition 3.F.1).

* The book lets `μ_K(p) = -∞`. `supportFnE` is that extended-real function; `supportFn` is its
  real-valued version (Lean's `sInf` of an unbounded set is `0`), equal to `supportFnE` where
  `p·x` is bounded below on `K` (`supportFnE_eq_coe`, `supportFnE_eq_bot`).
* A closed convex set is the intersection of the half-spaces containing it, and for any `K`
  that intersection is the closed convex hull (`exercise_3_F_1`, `halfspace_inter_eq_closure`).
  A nonconvex closed set has a point outside it that cannot be separated (`exercise_3_F_2`).
* `μ_K` is homogeneous of degree one and concave (`supportFn_smul`, `supportFn_concaveOn`).
* The duality theorem. "Differentiable at `p̄`" for the extended-real `μ_K` means finite near
  `p̄` and differentiable there (`SupportDifferentiableAt`). For a nonempty closed **convex**
  `K`, a unique minimizer `x̄` at `p̄` exists iff `μ_K` is differentiable at `p̄`, and then
  `∇μ_K(p̄) = x̄` (`proposition_3_F_1`). The direction "differentiable ⇒ unique minimizer" holds
  for every nonempty closed `K` (`duality_unique_of_differentiable`), as does footnote 14. The
  converse is false for nonconvex closed sets, although the book states the theorem for all
  closed sets (`proposition_3_F_1_nonconvex_counterexample`; correction B1).
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Filter Topology

variable {L : ℕ}

/-- **Section 3.F** (MWG, p. 64). The half-space `{x ∈ ℝ^L : p·x ≥ c}` with normal `p`. -/
def halfSpace (p : Fin L → ℝ) (c : ℝ) : Set (Fin L → ℝ) := {x | c ≤ p ⬝ᵥ x}

/-- **Section 3.F** (MWG, p. 64). The hyperplane `{x ∈ ℝ^L : p·x = c}`, the boundary of
`halfSpace p c`. -/
def hyperplane (p : Fin L → ℝ) (c : ℝ) : Set (Fin L → ℝ) := {x | p ⬝ᵥ x = c}

/-- **Section 3.F** (MWG, p. 64). The normal `p` is orthogonal to the hyperplane:
`p·x = p·x' = c` implies `p·(x - x') = 0`. -/
theorem hyperplane_normal {p x x' : Fin L → ℝ} {c : ℝ} (hx : x ∈ hyperplane p c)
    (hx' : x' ∈ hyperplane p c) : p ⬝ᵥ (x - x') = 0 := by
  simp only [hyperplane, Set.mem_ofPred_eq] at hx hx'
  rw [dotProduct_sub, hx, hx', sub_self]

/-- **Section 3.F** (MWG, p. 64). Half-spaces are convex. -/
theorem convex_halfSpace (p : Fin L → ℝ) (c : ℝ) : Convex ℝ (halfSpace p c) := by
  intro x hx y hy a b ha hb hab
  simp only [halfSpace, Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- **Section 3.F** (MWG, p. 64). Hyperplanes are convex. -/
theorem convex_hyperplane (p : Fin L → ℝ) (c : ℝ) : Convex ℝ (hyperplane p c) := by
  intro x hx y hy a b _ _ hab
  simp only [hyperplane, Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
  rw [hx, hy, ← add_mul, hab, one_mul]

/-- **Section 3.F** (MWG, p. 64). Half-spaces are closed. -/
theorem isClosed_halfSpace (p : Fin L → ℝ) (c : ℝ) : IsClosed (halfSpace p c) :=
  isClosed_le continuous_const (by fun_prop)

/-- **Section 3.F** (MWG, p. 63). The intersection of two convex sets is convex. -/
theorem convex_inter_section_3_F {K K' : Set (Fin L → ℝ)} (hK : Convex ℝ K)
    (hK' : Convex ℝ K') : Convex ℝ (K ∩ K') := hK.inter hK'

/-- The continuous linear functional `q ↦ g·q`, whose gradient is `g`. -/
def dualityDotCLM (g : Fin L → ℝ) : (Fin L → ℝ) →L[ℝ] ℝ :=
  ∑ l, g l • ContinuousLinearMap.proj l

/-- `dualityDotCLM g q = g·q`. -/
theorem dualityDotCLM_apply (g q : Fin L → ℝ) : dualityDotCLM g q = g ⬝ᵥ q := by
  simp [dualityDotCLM, dotProduct]

/-- The gradient of `q ↦ g·q` is `g`. -/
theorem gradientVec_dualityDotCLM (g : Fin L → ℝ) : gradientVec (dualityDotCLM g) = g := by
  funext l
  simp [gradientVec, dualityDotCLM_apply, dotProduct, Pi.single_apply]

/-- A continuous linear functional is `q ↦ g·q` for its gradient `g`. -/
theorem dualityDotCLM_gradientVec (f : (Fin L → ℝ) →L[ℝ] ℝ) :
    dualityDotCLM (gradientVec f) = f := by
  ext q
  rw [dualityDotCLM_apply, ← fderiv_apply_eq_gradient_dot]

/-- `q ↦ g·q` determines `g`. -/
theorem dualityDotCLM_injective {g g' : Fin L → ℝ} (h : dualityDotCLM g = dualityDotCLM g') :
    g = g' := by
  rw [← gradientVec_dualityDotCLM g, h, gradientVec_dualityDotCLM]

/-- `q ↦ g·q` has derivative `q ↦ g·q`. -/
theorem duality_hasFDerivAt_dot_left (g p : Fin L → ℝ) :
    HasFDerivAt (fun q => q ⬝ᵥ g) (dualityDotCLM g) p := by
  have : (fun q => q ⬝ᵥ g) = dualityDotCLM g := by
    funext q
    rw [dualityDotCLM_apply, dotProduct_comm]
  rw [this]
  exact (dualityDotCLM g).hasFDerivAt

/-- The dot product is bounded by `L` times the product of the sup norms. -/
theorem duality_abs_dotProduct_le (a b : Fin L → ℝ) : |a ⬝ᵥ b| ≤ L * (‖a‖ * ‖b‖) := by
  unfold dotProduct
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin L, ‖a‖ * ‖b‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 := norm_le_pi_norm a i
        have h2 := norm_le_pi_norm b i
        rw [Real.norm_eq_abs] at h1 h2
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = L * (‖a‖ * ‖b‖) := by simp

/-- A continuous linear functional on `ℝ^L` is `x ↦ p·x` for some `p`. -/
theorem duality_exists_dot_of_clm (f : (Fin L → ℝ) →L[ℝ] ℝ) : ∃ p : Fin L → ℝ, ∀ x, f x = p ⬝ᵥ x :=
  ⟨gradientVec f, fun x => fderiv_apply_eq_gradient_dot f x⟩

/-- **Section 3.F** (MWG, p. 64), the separating hyperplane theorem in the form used there:
for a closed convex `K` and `x̄ ∉ K` there are `p` and `c` with `p·x̄ < c ≤ p·x` on `K`. -/
theorem separation_section_3_F {K : Set (Fin L → ℝ)} (hK : IsClosed K) (hKc : Convex ℝ K)
    {x : Fin L → ℝ} (hx : x ∉ K) : ∃ p : Fin L → ℝ, ∃ c : ℝ, p ⬝ᵥ x < c ∧ ∀ y ∈ K, c ≤ p ⬝ᵥ y := by
  obtain ⟨f, u, hfx, hfK⟩ := geometric_hahn_banach_point_closed hKc hK hx
  obtain ⟨p, hp⟩ := duality_exists_dot_of_clm f
  exact ⟨p, u, by rw [← hp]; exact hfx, fun y hy => by rw [← hp]; exact (hfK y hy).le⟩

/-- **Definition 3.F.1** (MWG, p. 64). The support function `μ_K(p) = inf {p·x : x ∈ K}`,
real-valued: it agrees with the book's extended-real `supportFnE` wherever `p·x` is bounded
below on `K`. -/
noncomputable def supportFn (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) : ℝ :=
  sInf ((fun x => p ⬝ᵥ x) '' K)

/-- **Definition 3.F.1** (MWG, pp. 64-65). The support function with values in `[-∞, ∞]`:
`μ_K(p) = -∞` when `p·x` is unbounded below on `K` (p. 65). -/
noncomputable def supportFnE (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) : EReal :=
  ⨅ x ∈ K, ((p ⬝ᵥ x : ℝ) : EReal)

/-- The minimizing set `{x ∈ K : p·x ≤ p·y for all y ∈ K}`. -/
def supportArgmin (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ K ∧ ∀ y ∈ K, p ⬝ᵥ x ≤ p ⬝ᵥ y}

/-- Where `p·x` is bounded below on a nonempty `K`, the two support functions agree. -/
theorem supportFnE_eq_coe {K : Set (Fin L → ℝ)} (hne : K.Nonempty) {p : Fin L → ℝ}
    (hb : BddBelow ((fun x => p ⬝ᵥ x) '' K)) : supportFnE K p = (supportFn K p : EReal) := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hr1' : supportFn K p < r := EReal.coe_lt_coe_iff.mp hr1
    have : r ≤ supportFn K p := by
      apply le_csInf (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      have h3 : (r : EReal) < (p ⬝ᵥ x : ℝ) := hr2.trans_le (iInf₂_le x hx)
      exact (EReal.coe_lt_coe_iff.mp h3).le
    linarith
  · refine le_iInf₂ fun x hx => ?_
    exact EReal.coe_le_coe_iff.mpr (csInf_le hb ⟨x, hx, rfl⟩)

/-- **Section 3.F** (MWG, p. 65). Where `p·x` is unbounded below on `K`, `μ_K(p) = -∞`. -/
theorem supportFnE_eq_bot {K : Set (Fin L → ℝ)} {p : Fin L → ℝ}
    (hb : ¬ BddBelow ((fun x => p ⬝ᵥ x) '' K)) : supportFnE K p = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro r
  rw [not_bddBelow_iff] at hb
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hb r
  exact (iInf₂_le x hx).trans_lt (EReal.coe_lt_coe_iff.mpr hlt)

/-- `p·x̄ = μ_K(p)` (extended-real) with `x̄ ∈ K` exactly when `x̄` is a minimizer. -/
theorem eq_supportFnE_iff {K : Set (Fin L → ℝ)} {p x : Fin L → ℝ} (hx : x ∈ K) :
    ((p ⬝ᵥ x : ℝ) : EReal) = supportFnE K p ↔ x ∈ supportArgmin K p := by
  constructor
  · intro h
    refine ⟨hx, fun y hy => ?_⟩
    have : ((p ⬝ᵥ x : ℝ) : EReal) ≤ (p ⬝ᵥ y : ℝ) := h ▸ iInf₂_le y hy
    exact EReal.coe_le_coe_iff.mp this
  · rintro ⟨-, hmin⟩
    exact le_antisymm (le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr (hmin y hy))
      (iInf₂_le x hx)

/-- A minimizer gives the value of the real support function. -/
theorem supportFn_eq_of_mem_argmin {K : Set (Fin L → ℝ)} {p x : Fin L → ℝ}
    (hx : x ∈ supportArgmin K p) : supportFn K p = p ⬝ᵥ x := by
  apply IsLeast.csInf_eq
  exact ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩

/-- `μ_K(p) ≤ p·x` for `x ∈ K` when `p·x` is bounded below on `K`. -/
theorem supportFn_le {K : Set (Fin L → ℝ)} {p x : Fin L → ℝ}
    (hb : BddBelow ((fun x => p ⬝ᵥ x) '' K)) (hx : x ∈ K) : supportFn K p ≤ p ⬝ᵥ x :=
  csInf_le hb ⟨x, hx, rfl⟩

/-- A lower bound on `K` bounds the support function. -/
theorem le_supportFn {K : Set (Fin L → ℝ)} (hne : K.Nonempty) {p : Fin L → ℝ} {c : ℝ}
    (h : ∀ x ∈ K, c ≤ p ⬝ᵥ x) : c ≤ supportFn K p := by
  apply le_csInf (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

open scoped Pointwise in
/-- **Section 3.F** (MWG, p. 65). `μ_K` is homogeneous of degree one:
`μ_K(αp) = α μ_K(p)` for `α ≥ 0`. -/
theorem supportFn_smul (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    supportFn K (α • p) = α * supportFn K p := by
  unfold supportFn
  have h : (fun x => (α • p) ⬝ᵥ x) '' K = α • ((fun x => p ⬝ᵥ x) '' K) := by
    rw [← Set.image_smul, Set.image_image]
    simp only [smul_dotProduct]
  rw [h, Real.sInf_smul_of_nonneg hα, smul_eq_mul]

/-- The set of `p` at which `μ_K(p)` is finite is convex. -/
theorem convex_supportDomain (K : Set (Fin L → ℝ)) :
    Convex ℝ {p : Fin L → ℝ | BddBelow ((fun x => p ⬝ᵥ x) '' K)} := by
  intro p hp p' hp' a b ha hb hab
  obtain ⟨m, hm⟩ := hp
  obtain ⟨m', hm'⟩ := hp'
  refine ⟨a * m + b * m', ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hm ⟨x, hx, rfl⟩
  have h2 := hm' ⟨x, hx, rfl⟩
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- **Section 3.F** (MWG, p. 65; Figure 3.F.3). The support function of a nonempty set is
concave on the convex set where it is finite: it is the lower envelope of the linear functions
`p ↦ p·x`, `x ∈ K`. (The book assumes the infimum attained; this is not needed.) -/
theorem supportFn_concaveOn {K : Set (Fin L → ℝ)} (hne : K.Nonempty) :
    ConcaveOn ℝ {p : Fin L → ℝ | BddBelow ((fun x => p ⬝ᵥ x) '' K)} (supportFn K) := by
  refine ⟨convex_supportDomain K, fun p hp p' hp' a b ha hb hab => ?_⟩
  apply le_supportFn hne
  intro x hx
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (supportFn_le hp hx) ha)
    (mul_le_mul_of_nonneg_left (supportFn_le hp' hx) hb)

/-- **Section 3.F** (MWG, p. 65). For every `p`, `{x : p·x ≥ μ_K(p)}` contains `K`. -/
theorem subset_supportHalfSpace (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    K ⊆ {x | supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} :=
  fun x hx => show supportFnE K p ≤ _ from iInf₂_le x hx

/-- **Section 3.F** (MWG, pp. 64-65). For any `K ⊆ ℝ^L`, the intersection of the half-spaces
`{x : p·x ≥ μ_K(p)}` over all `p` is the closed convex hull of `K`, the smallest closed convex
set containing `K`. -/
theorem halfspace_inter_eq_closure (K : Set (Fin L → ℝ)) :
    {x | ∀ p, supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} = closure (convexHull ℝ K) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxK
    obtain ⟨p, c, hpx, hc⟩ := separation_section_3_F isClosed_closure
      (convex_convexHull ℝ K).closure hxK
    have h1 : (c : EReal) ≤ supportFnE K p :=
      le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr
        (hc y (subset_closure (subset_convexHull ℝ K hy)))
    have h2 := h1.trans (hx p)
    exact absurd (EReal.coe_le_coe_iff.mp h2) (not_le.mpr hpx)
  · have hclosed : IsClosed {x : Fin L → ℝ | ∀ p, supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun p => ?_
      exact isClosed_le continuous_const
        (continuous_coe_real_ereal.comp (continuous_const.dotProduct continuous_id))
    have hconv : Convex ℝ {x : Fin L → ℝ | ∀ p, supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} := by
      intro x hx y hy a b ha hb hab p
      have hx' := hx p
      have hy' := hy p
      change supportFnE K p ≤ _
      rcases K.eq_empty_or_nonempty with hK | hne
      · simp [supportFnE, hK] at hx'
      by_cases hbd : BddBelow ((fun x => p ⬝ᵥ x) '' K)
      · rw [supportFnE_eq_coe hne hbd] at hx' hy' ⊢
        have h1 := EReal.coe_le_coe_iff.mp hx'
        have h2 := EReal.coe_le_coe_iff.mp hy'
        apply EReal.coe_le_coe_iff.mpr
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hc : supportFn K p = a * supportFn K p + b * supportFn K p := by
          rw [← add_mul, hab, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
      · rw [supportFnE_eq_bot hbd]
        exact bot_le
    refine closure_minimal ?_ hclosed
    exact convexHull_min (fun x hx p => subset_supportHalfSpace K p hx) hconv

/-- **Exercise 3.F.1** (MWG, pp. 65, 99). A closed convex set `K ⊆ ℝ^L` equals the
intersection of the half-spaces that contain it: `K = {x : p·x ≥ μ_K(p) for every p}`. -/
theorem exercise_3_F_1 {K : Set (Fin L → ℝ)} (hK : IsClosed K) (hKc : Convex ℝ K) :
    K = {x | ∀ p, supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} := by
  rw [halfspace_inter_eq_closure, hKc.convexHull_eq, hK.closure_eq]

/-- **Exercise 3.F.1** (MWG, p. 99), in terms of half-spaces: for `L ≥ 1`, a closed convex
`K ⊆ ℝ^L` is the intersection of all half-spaces `{x : p·x ≥ c}`, `p ≠ 0`, that contain it.
(For `L = 0` there is no `p ≠ 0` and `K = ∅` is not such an intersection.) -/
theorem exercise_3_F_1_halfspaces (hL : 0 < L) {K : Set (Fin L → ℝ)} (hK : IsClosed K)
    (hKc : Convex ℝ K) : K = ⋂₀ {H | ∃ p c, p ≠ 0 ∧ H = halfSpace p c ∧ K ⊆ H} := by
  apply Set.Subset.antisymm
  · intro x hx H ⟨p, c, _, hH, hKH⟩
    exact hKH hx
  · intro x hx
    by_contra hxK
    obtain ⟨p, c, hpx, hc⟩ := separation_section_3_F hK hKc hxK
    rcases K.eq_empty_or_nonempty with hK0 | ⟨y, hy⟩
    · subst hK0
      set e : Fin L → ℝ := Pi.single ⟨0, hL⟩ 1 with he_def
      have he : e ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hL⟩
        simp [e] at this
      have := hx (halfSpace e (e ⬝ᵥ x + 1)) ⟨e, _, he, rfl, Set.empty_subset _⟩
      simp only [halfSpace, Set.mem_ofPred_eq] at this
      linarith
    · have hp : p ≠ 0 := by
        rintro rfl
        have := hc y hy
        simp only [zero_dotProduct] at this hpx
        linarith
      have := hx (halfSpace p c) ⟨p, c, hp, rfl, fun y hy => hc y hy⟩
      exact absurd (show c ≤ p ⬝ᵥ x from this) (not_le.mpr hpx)

/-- **Exercise 3.F.2** (MWG, p. 99). If `K` is not convex (closed or not), some `x ∉ K`
cannot be separated from `K`: every half-space `{p·y ≥ c}` containing `K` also contains `x`. -/
theorem exercise_3_F_2 {K : Set (Fin L → ℝ)} (hKc : ¬ Convex ℝ K) :
    ∃ x ∉ K, ¬ ∃ p : Fin L → ℝ, ∃ c : ℝ, p ⬝ᵥ x < c ∧ ∀ y ∈ K, c ≤ p ⬝ᵥ y := by
  have hsub : K ⊆ closure (convexHull ℝ K) := subset_closure.trans' (subset_convexHull ℝ K)
  have hne : ¬ closure (convexHull ℝ K) ⊆ K := by
    intro h
    exact hKc ((Set.Subset.antisymm h hsub) ▸ (convex_convexHull ℝ K).closure)
  obtain ⟨x, hxC, hxK⟩ := Set.not_subset.mp hne
  refine ⟨x, hxK, ?_⟩
  rintro ⟨p, c, hpx, hc⟩
  rw [← halfspace_inter_eq_closure] at hxC
  have h1 : (c : EReal) ≤ supportFnE K p :=
    le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr (hc y hy)
  exact absurd (EReal.coe_le_coe_iff.mp (h1.trans (hxC p))) (not_le.mpr hpx)

/-- **Exercise 3.F.2** (MWG, p. 99), the graphic example: the separating hyperplane theorem
fails for the nonconvex closed set `K = {0, 2}` in `ℝ`: `1 ∉ K` cannot be separated. -/
theorem exercise_3_F_2_example :
    (1 : Fin 1 → ℝ) ∉ ({0, 2} : Set (Fin 1 → ℝ)) ∧
      ¬ ∃ p : Fin 1 → ℝ, ∃ c : ℝ, p ⬝ᵥ 1 < c ∧ ∀ y ∈ ({0, 2} : Set (Fin 1 → ℝ)),
        c ≤ p ⬝ᵥ y := by
  refine ⟨?_, ?_⟩
  · intro h
    rcases h with h | h
    · have := congrFun h 0
      simp at this
    · have := congrFun (show (1 : Fin 1 → ℝ) = 2 from h) 0
      norm_num at this
  · rintro ⟨p, c, hp, hc⟩
    have h0 := hc 0 (by simp)
    have h2 := hc 2 (by simp)
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Pi.one_apply, mul_one, Pi.zero_apply, mul_zero] at hp h0 h2
    have : (2 : Fin 1 → ℝ) 0 = 2 := rfl
    rw [this] at h2
    linarith

/-- **Proposition 3.F.1** (MWG, p. 66): the meaning of "`μ_K` is differentiable at `p̄`" for
the extended-real support function: it is finite near `p̄` and its real version is
differentiable at `p̄`. -/
def SupportDifferentiableAt (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) : Prop :=
  (∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' K)) ∧ DifferentiableAt ℝ (supportFn K) p

/-- **Footnote 14** and the argument on p. 66 (MWG). If `μ_K` is finite near `p̄`, has
derivative `f'` at `p̄`, and `x̄` is a minimizer at `p̄`, then `f'` is `p ↦ x̄·p`, i.e.
`∇μ_K(p̄) = x̄`: `ξ(p) = p·x̄ - μ_K(p) ≥ 0` has a minimum at `p̄`. -/
theorem footnote_3_F_14 {K : Set (Fin L → ℝ)} {p x : Fin L → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' K)) {f' : (Fin L → ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt (supportFn K) f' p) (hx : x ∈ supportArgmin K p) :
    f' = dualityDotCLM x := by
  have hmin : IsLocalMin (fun q => q ⬝ᵥ x - supportFn K q) p := by
    filter_upwards [hb] with q hq
    rw [supportFn_eq_of_mem_argmin hx, dotProduct_comm, sub_self]
    exact sub_nonneg.mpr (supportFn_le hq hx.1)
  have hd := (duality_hasFDerivAt_dot_left x p).sub hf
  have := hmin.hasFDerivAt_eq_zero hd
  exact (sub_eq_zero.mp this).symm

/-- If `μ_K` is finite near `p̄`, the near-minimizers of `p̄·x` on `K` are bounded. -/
theorem supportFn_bounded_sublevel {K : Set (Fin L → ℝ)}
    {p : Fin L → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' K)) (c : ℝ) :
    ∃ R : ℝ, ∀ y ∈ K, p ⬝ᵥ y ≤ c → ∀ l, |y l| ≤ R := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hb
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have hmem : ∀ (l : Fin L) (s : ℝ), |s| = 1 →
      BddBelow ((fun x => (p + (s * d) • Pi.single l 1) ⬝ᵥ x) '' K) := by
    intro l s hs
    apply hball
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_eq_abs, hs,
      Real.norm_eq_abs, abs_of_pos hd0]
    have : ‖(Pi.single l 1 : Fin L → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      by_cases h : i = l
      · subst h; simp
      · simp [h]
    calc 1 * d * ‖(Pi.single l 1 : Fin L → ℝ)‖ ≤ 1 * d * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ < δ := by rw [hd]; linarith
  choose m hm using fun (l : Fin L) (s : {s : ℝ // |s| = 1}) => hmem l s.1 s.2
  have hm' : ∀ l (s : {s : ℝ // |s| = 1}) y, y ∈ K →
      m l s ≤ p ⬝ᵥ y + s.1 * d * y l := by
    intro l s y hy
    have := hm l s ⟨y, hy, rfl⟩
    simp only [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at this
    linarith
  let M : ℝ := ∑ l, (|m l ⟨1, by simp⟩| + |m l ⟨-1, by simp⟩|)
  refine ⟨(M + |c|) / d, fun y hy hyc l => ?_⟩
  have hsum := Finset.single_le_sum
    (f := fun l => |m l ⟨1, by simp⟩| + |m l ⟨-1, by simp⟩|)
    (fun _ _ => by positivity) (Finset.mem_univ l)
  have hM1 : |m l ⟨1, by simp⟩| ≤ M := by
    have h2 := abs_nonneg (m l ⟨-1, by simp⟩)
    linarith
  have hM2 : |m l ⟨-1, by simp⟩| ≤ M := by
    have h2 := abs_nonneg (m l ⟨1, by simp⟩)
    linarith
  have h1 := hm' l ⟨1, by simp⟩ y hy
  have h2 := hm' l ⟨-1, by simp⟩ y hy
  have hc1 := le_abs_self c
  have hm1 := neg_abs_le (m l ⟨1, by simp⟩)
  have hm2 := neg_abs_le (m l ⟨-1, by simp⟩)
  rw [le_div_iff₀ hd0]
  rcases abs_cases (y l) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> push_cast at h1 h2 <;> nlinarith

/-- **Proposition 3.F.1** (MWG, p. 66), "if" part of the uniqueness claim read in the
direction proved for every closed set: if `μ_K` is differentiable at `p̄` (finite nearby),
there is a unique minimizer `x̄ ∈ K` with `p̄·x̄ = μ_K(p̄)`, and `∇μ_K(p̄) = x̄`. -/
theorem duality_unique_of_differentiable {K : Set (Fin L → ℝ)} (hK : IsClosed K)
    (hne : K.Nonempty) {p : Fin L → ℝ} (hd : SupportDifferentiableAt K p) :
    ∃ x, x ∈ supportArgmin K p ∧ (∀ y ∈ supportArgmin K p, y = x) ∧
      fderiv ℝ (supportFn K) p = dualityDotCLM x := by
  obtain ⟨hb, hdiff⟩ := hd
  have hb0 : BddBelow ((fun x => p ⬝ᵥ x) '' K) := hb.self_of_nhds
  set c := supportFn K p + 1
  obtain ⟨R, hR⟩ := supportFn_bounded_sublevel hb c
  set S := K ∩ {y | p ⬝ᵥ y ≤ c}
  have hSc : IsCompact S := by
    apply (isCompact_closedBall (0 : Fin L → ℝ) (max R 0)).of_isClosed_subset
    · exact hK.inter (isClosed_le (by fun_prop) continuous_const)
    · intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro l
      rw [Real.norm_eq_abs]
      exact (hR y hy.1 hy.2 l).trans (le_max_left _ _)
  have hSne : S.Nonempty := by
    have hlt : supportFn K p < c := by linarith
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt (hne.image _) hlt
    exact ⟨y, hy, hlt'.le⟩
  obtain ⟨x, hxS, hxmin⟩ :=
    hSc.exists_isMinOn hSne (by fun_prop : Continuous fun y => p ⬝ᵥ y).continuousOn
  have hxarg : x ∈ supportArgmin K p := by
    refine ⟨hxS.1, fun y hy => ?_⟩
    by_cases hyc : p ⬝ᵥ y ≤ c
    · exact hxmin ⟨hy, hyc⟩
    · exact hxS.2.trans (not_le.mp hyc).le
  have hgrad : ∀ y ∈ supportArgmin K p, fderiv ℝ (supportFn K) p = dualityDotCLM y :=
    fun y hy => footnote_3_F_14 hb hdiff.hasFDerivAt hy
  refine ⟨x, hxarg, fun y hy => ?_, hgrad x hxarg⟩
  exact dualityDotCLM_injective ((hgrad y hy).symm.trans (hgrad x hxarg))

/-- The key estimate for the converse of the duality theorem: if `x̄` is the unique minimizer
of `p̄·x` on a closed convex `K`, then for every `ε > 0` and `p` near `p̄`,
`p·y ≥ p·x̄ - ε‖p - p̄‖` on `K`. -/
theorem duality_key_estimate {K : Set (Fin L → ℝ)} (hK : IsClosed K) (hKc : Convex ℝ K)
    {p₀ x : Fin L → ℝ} (hx : x ∈ K) (huniq : ∀ y ∈ K, y ≠ x → p₀ ⬝ᵥ x < p₀ ⬝ᵥ y) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, p ⬝ᵥ x - ε * ‖p - p₀‖ ≤ p ⬝ᵥ y := by
  set c := ε / (L + 1) with hc
  have hc0 : 0 < c := by positivity
  have hLc : (L : ℝ) * c ≤ ε := by
    rw [hc, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set S := K ∩ Metric.sphere x c
  have hSc : IsCompact S := (isCompact_sphere x c).inter_left hK
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, m ≤ p₀ ⬝ᵥ (z - x) := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, fun z hz => by rw [hS] at hz; exact absurd hz (Set.notMem_empty z)⟩
    obtain ⟨z0, hz0, hzmin⟩ := hSc.exists_isMinOn hS
      (by fun_prop : Continuous fun z => p₀ ⬝ᵥ (z - x)).continuousOn
    have hne : z0 ≠ x := by
      intro h
      have := hz0.2
      rw [h, Metric.mem_sphere, dist_self] at this
      exact hc0.ne this
    refine ⟨p₀ ⬝ᵥ (z0 - x), ?_, fun z hz => hzmin hz⟩
    rw [dotProduct_sub, sub_pos]
    exact huniq z0 hz0.1 hne
  set δ := m / (L * c + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [Metric.ball_mem_nhds p₀ hδ0] with p hp
  rw [Metric.mem_ball, dist_eq_norm] at hp
  intro y hy
  have hsplit : p ⬝ᵥ (y - x) = p₀ ⬝ᵥ (y - x) + (p - p₀) ⬝ᵥ (y - x) := by
    rw [sub_dotProduct]; ring
  have hbound := duality_abs_dotProduct_le (p - p₀) (y - x)
  have hnp := norm_nonneg (p - p₀)
  suffices h : -(ε * ‖p - p₀‖) ≤ p ⬝ᵥ (y - x) by
    rw [dotProduct_sub] at h; linarith
  by_cases hyx : ‖y - x‖ ≤ c
  · have h0 : 0 ≤ p₀ ⬝ᵥ (y - x) := by
      by_cases hyx' : y = x
      · subst hyx'; simp
      · rw [dotProduct_sub, sub_nonneg]; exact (huniq y hy hyx').le
    have : (L : ℝ) * (‖p - p₀‖ * ‖y - x‖) ≤ ε * ‖p - p₀‖ := by
      calc (L : ℝ) * (‖p - p₀‖ * ‖y - x‖) ≤ L * (‖p - p₀‖ * c) := by
            gcongr
        _ = (L * c) * ‖p - p₀‖ := by ring
        _ ≤ ε * ‖p - p₀‖ := mul_le_mul_of_nonneg_right hLc hnp
    have := neg_abs_le ((p - p₀) ⬝ᵥ (y - x))
    linarith
  · rw [not_le] at hyx
    have hn0 : 0 < ‖y - x‖ := hc0.trans hyx
    set t := c / ‖y - x‖ with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hn0]; exact hyx.le
    have hz : x + t • (y - x) ∈ S := by
      refine ⟨hKc.add_smul_sub_mem hx hy ⟨ht0.le, ht1⟩, ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, ht, div_mul_cancel₀ _ hn0.ne']
    have hmz := hm _ hz
    rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul] at hmz
    have hyx_eq : ‖y - x‖ = c / t := by rw [ht, div_div_cancel₀ hc0.ne']
    -- p₀·(y - x) ≥ m / t and |(p - p₀)·(y - x)| ≤ L ‖p - p₀‖ c / t < m / t
    have h1 : m ≤ t * (p₀ ⬝ᵥ (y - x)) := hmz
    have h2 : t * |(p - p₀) ⬝ᵥ (y - x)| ≤ L * ‖p - p₀‖ * c := by
      calc t * |(p - p₀) ⬝ᵥ (y - x)| ≤ t * (L * (‖p - p₀‖ * ‖y - x‖)) :=
            mul_le_mul_of_nonneg_left hbound ht0.le
        _ = L * ‖p - p₀‖ * (t * ‖y - x‖) := by ring
        _ = L * ‖p - p₀‖ * c := by rw [hyx_eq, mul_div_cancel₀ _ ht0.ne']
    have h3 : (L : ℝ) * ‖p - p₀‖ * c < m := by
      have : (L : ℝ) * c * ‖p - p₀‖ ≤ (L * c) * δ :=
        mul_le_mul_of_nonneg_left hp.le (by positivity)
      have h4 : (L : ℝ) * c * δ < m := by
        rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h5 : 0 ≤ t * (p ⬝ᵥ (y - x)) := by
      rw [hsplit, mul_add]
      have := neg_abs_le ((p - p₀) ⬝ᵥ (y - x))
      nlinarith
    have h6 : 0 ≤ p ⬝ᵥ (y - x) := nonneg_of_mul_nonneg_right (by linarith) ht0
    have : 0 ≤ ε * ‖p - p₀‖ := mul_nonneg hε.le hnp
    linarith

/-- **Proposition 3.F.1** (MWG, p. 66), "only if" part for a closed convex set: if `x̄` is the
unique minimizer at `p̄`, then `μ_K` is finite near `p̄` and differentiable at `p̄` with
`∇μ_K(p̄) = x̄`. -/
theorem duality_differentiable_of_unique {K : Set (Fin L → ℝ)} (hK : IsClosed K)
    (hKc : Convex ℝ K) {p₀ x : Fin L → ℝ} (hx : x ∈ supportArgmin K p₀)
    (huniq : ∀ y ∈ supportArgmin K p₀, y = x) :
    (∀ᶠ q in 𝓝 p₀, BddBelow ((fun x => q ⬝ᵥ x) '' K)) ∧
      HasFDerivAt (supportFn K) (dualityDotCLM x) p₀ := by
  have hstrict : ∀ y ∈ K, y ≠ x → p₀ ⬝ᵥ x < p₀ ⬝ᵥ y := by
    intro y hy hyx
    rcases (hx.2 y hy).lt_or_eq with h | h
    · exact h
    · exact absurd (huniq y ⟨hy, fun z hz => h ▸ hx.2 z hz⟩) hyx
  have hb : ∀ᶠ q in 𝓝 p₀, BddBelow ((fun x => q ⬝ᵥ x) '' K) := by
    filter_upwards [duality_key_estimate hK hKc hx.1 hstrict one_pos] with q hq
    exact ⟨q ⬝ᵥ x - 1 * ‖q - p₀‖, by rintro _ ⟨y, hy, rfl⟩; exact hq y hy⟩
  refine ⟨hb, ?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [duality_key_estimate hK hKc hx.1 hstrict hε, hb] with q hq hqb
  have hlo : q ⬝ᵥ x - ε * ‖q - p₀‖ ≤ supportFn K q := le_supportFn ⟨x, hx.1⟩ hq
  have hhi : supportFn K q ≤ q ⬝ᵥ x := supportFn_le hqb hx.1
  rw [supportFn_eq_of_mem_argmin hx, dualityDotCLM_apply, Real.norm_eq_abs, abs_le]
  have : x ⬝ᵥ (q - p₀) = q ⬝ᵥ x - p₀ ⬝ᵥ x := by
    rw [dotProduct_sub, dotProduct_comm x q, dotProduct_comm x p₀]
  rw [this]
  have := mul_nonneg hε.le (norm_nonneg (q - p₀))
  constructor <;> linarith

/-- **Proposition 3.F.1 (the duality theorem)** (MWG, p. 66), for a nonempty closed convex
`K ⊆ ℝ^L`: there is a unique `x̄ ∈ K` with `p̄·x̄ = μ_K(p̄)` if and only if `μ_K` is
differentiable at `p̄`; in that case `∇μ_K(p̄) = x̄`. -/
theorem proposition_3_F_1 {K : Set (Fin L → ℝ)} (hK : IsClosed K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) (p₀ : Fin L → ℝ) :
    ((∃! x, x ∈ K ∧ ((p₀ ⬝ᵥ x : ℝ) : EReal) = supportFnE K p₀) ↔
        SupportDifferentiableAt K p₀) ∧
      ∀ x, x ∈ K → ((p₀ ⬝ᵥ x : ℝ) : EReal) = supportFnE K p₀ →
        SupportDifferentiableAt K p₀ → gradientVec (fderiv ℝ (supportFn K) p₀) = x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, ⟨hxK, hx⟩, huniq⟩
    rw [eq_supportFnE_iff hxK] at hx
    obtain ⟨hb, hd⟩ := duality_differentiable_of_unique hK hKc hx fun y hy =>
      huniq y ⟨hy.1, (eq_supportFnE_iff hy.1).mpr hy⟩
    exact ⟨hb, hd.differentiableAt⟩
  · intro hd
    obtain ⟨x, hx, huniq, -⟩ := duality_unique_of_differentiable hK hne hd
    refine ⟨x, ⟨hx.1, (eq_supportFnE_iff hx.1).mpr hx⟩, fun y hy => ?_⟩
    exact huniq y ((eq_supportFnE_iff hy.1).mp hy.2)
  · intro x hxK hx hd
    rw [eq_supportFnE_iff hxK] at hx
    rw [footnote_3_F_14 hd.1 hd.2.hasFDerivAt hx, gradientVec_dualityDotCLM]

/-- The nonconvex closed set `{0} ∪ {x : x₂ = 1}` in `ℝ²` used in correction B1. -/
def dualityCounterexampleSet : Set (Fin 2 → ℝ) := {0} ∪ {x | x 1 = 1}

/-- **Proposition 3.F.1** (MWG, p. 66) fails for nonconvex closed sets (correction B1):
`K = {0} ∪ {x : x₂ = 1}` is nonempty and closed, `0` is the unique minimizer of `p̄·x` for
`p̄ = (0, 1)`, but `μ_K(p) = -∞` at `p = (δ, 1)` for every `δ > 0`, so `μ_K` is not
differentiable at `p̄`. -/
theorem proposition_3_F_1_nonconvex_counterexample :
    IsClosed dualityCounterexampleSet ∧ dualityCounterexampleSet.Nonempty ∧
      ¬ Convex ℝ dualityCounterexampleSet ∧
      (∃! x, x ∈ dualityCounterexampleSet ∧
        ((![0, 1] ⬝ᵥ x : ℝ) : EReal) = supportFnE dualityCounterexampleSet ![0, 1]) ∧
      ¬ SupportDifferentiableAt dualityCounterexampleSet ![0, 1] := by
  have hclosed : IsClosed dualityCounterexampleSet :=
    isClosed_singleton.union (isClosed_eq (continuous_apply 1) continuous_const)
  have hmem0 : (0 : Fin 2 → ℝ) ∈ dualityCounterexampleSet := Or.inl rfl
  have hval : ∀ x : Fin 2 → ℝ, (![0, 1] : Fin 2 → ℝ) ⬝ᵥ x = x 1 := by
    intro x; simp [dotProduct, Fin.sum_univ_two]
  have harg : ∀ x, x ∈ supportArgmin dualityCounterexampleSet ![0, 1] ↔ x = 0 := by
    intro x
    constructor
    · rintro ⟨hx, hmin⟩
      have := hmin 0 hmem0
      rw [hval, hval] at this
      rcases hx with hx | hx
      · exact hx
      · simp only [Set.mem_ofPred_eq] at hx
        simp at this; linarith
    · rintro rfl
      refine ⟨hmem0, fun y hy => ?_⟩
      rw [hval, hval]
      rcases hy with hy | hy
      · rw [Set.mem_singleton_iff] at hy; simp [hy]
      · simp only [Set.mem_ofPred_eq] at hy; simp [hy]
  refine ⟨hclosed, ⟨0, hmem0⟩, ?_, ?_, ?_⟩
  · intro hconv
    have h1 : (![0, 1] : Fin 2 → ℝ) ∈ dualityCounterexampleSet := Or.inr (by simp)
    have := hconv hmem0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rcases this with h | h
    · have := congrFun h 1; simp at this
    · simp only [Set.mem_ofPred_eq] at h; simp at h
  · refine ⟨0, ⟨hmem0, (eq_supportFnE_iff hmem0).mpr ((harg 0).mpr rfl)⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    exact (harg y).mp ((eq_supportFnE_iff hy).mp hy')
  · rintro ⟨hb, -⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hb
    have hp : dist (![δ / 2, 1] : Fin 2 → ℝ) ![0, 1] < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      fin_cases i
      · simp [abs_of_pos hδ]; linarith
      · simpa using hδ
    obtain ⟨b, hb'⟩ := hball hp
    have hmem : (![(b - 2) / (δ / 2), 1] : Fin 2 → ℝ) ∈ dualityCounterexampleSet :=
      Or.inr (by simp)
    have := hb' ⟨_, hmem, rfl⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/PrefProperties.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Preference relations: basic properties

MWG, Section 3.B, pp. 41-45, and Exercises 3.B.1-3.B.3 (pp. 43, 96).

* Exercise 3.B.1: strong monotonicity implies monotonicity, and monotonicity (with free
  disposal) implies local nonsatiation. Both need at least one commodity (`0 < L`): on
  `ℝ^0_+ = {0}` the indifferent relation is strongly monotone but neither monotone nor locally
  nonsatiated (`exercise_3_B_1_needs_commodity`).
* Local nonsatiation rules out thick indifference sets and, on `ℝ^L_+`, preferences for which
  every commodity is a bad (p. 43).
* Definition 3.B.4 in its pointwise form; the small-type remark that convexity forces a
  convex consumption set (true for complete preferences); strict convexity implies convexity;
  the half-half mixture of indifferent bundles is no worse than either (p. 44); Figure 3.B.4.
* Exercise 3.B.2: on `ℝ^L_+`, transitive, locally nonsatiated, weakly monotone preferences
  are monotone.
* Exercise 3.B.3: a convex, locally nonsatiated, non-monotone preference.
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {L : ℕ}

/-- A relation with `y ≿ z` and `z ≻ x` has `y ≻ x`, when it is transitive on the bundles. -/
theorem prefs_strict_of_weak_strict {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (ht : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r x y → r y z → r x z) {x y z : Fin L → ℝ}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hyz : r y z) (hzx : Strict r z x) :
    Strict r y x :=
  ⟨ht y hy z hz x hx hyz hzx.1, fun hxy => hzx.2 (ht x hx y hy z hz hxy hyz)⟩

/-- **Exercise 3.B.1(a)** (MWG, pp. 43, 96). With at least one commodity, a strongly
monotone preference relation is monotone. -/
theorem exercise_3_B_1a (hL : 0 < L) {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (h : PrefStronglyMonotone X r) :
    PrefMonotone X r := by
  intro x hx y hy hxy
  refine h x hx y hy (fun l => (hxy l).le) ?_
  intro he
  have := hxy ⟨0, hL⟩
  rw [he] at this
  exact lt_irrefl _ this

/-- **Exercise 3.B.1(b)** (MWG, pp. 43, 96). With at least one commodity and a consumption set
closed under increases (the free-disposal assumption made for Definition 3.B.2), a monotone
preference relation is locally nonsatiated. -/
theorem exercise_3_B_1b (hL : 0 < L) {X : Set (Fin L → ℝ)}
    (hX : ∀ x ∈ X, ∀ y, x ≤ y → y ∈ X) {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (h : PrefMonotone X r) : LocallyNonsatiated X r := by
  intro x hx ε hε
  have hL' : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  set c := ε / Real.sqrt L with hc
  have hc0 : 0 < c := div_pos hε hL'
  have hmem : (x + fun _ => c) ∈ X := hX x hx _ fun l => by simp [hc0.le]
  refine ⟨x + fun _ => c, hmem, ?_, h x hx _ hmem fun l => by simp [hc0]⟩
  rw [euclidDist_add_const, abs_of_pos hc0, hc, mul_div_cancel₀ _ hL'.ne']

/-- `ℝ^L_+` is closed under increases. -/
theorem nonnegOrthant_upward {x : Fin L → ℝ} (hx : x ∈ nonnegOrthant L) {y : Fin L → ℝ}
    (hxy : x ≤ y) : y ∈ nonnegOrthant L := fun l => (hx l).trans (hxy l)

/-- **Exercise 3.B.1(b)** on `X = ℝ^L_+`. -/
theorem exercise_3_B_1b_orthant (hL : 0 < L) {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (h : PrefMonotone (nonnegOrthant L) r) : LocallyNonsatiated (nonnegOrthant L) r :=
  exercise_3_B_1b hL (fun _ hx _ hxy => nonnegOrthant_upward hx hxy) h

/-- **Exercise 3.B.1** (MWG, p. 43): the hypothesis `0 < L` cannot be dropped. With no
commodities, the relation that ranks everything indifferent is strongly monotone on
`ℝ^0_+`, but it is neither monotone nor locally nonsatiated. -/
theorem exercise_3_B_1_needs_commodity :
    PrefStronglyMonotone (nonnegOrthant 0) (fun _ _ => True) ∧
      ¬ PrefMonotone (nonnegOrthant 0) (fun _ _ => True) ∧
      ¬ LocallyNonsatiated (nonnegOrthant 0) (fun _ _ => True) := by
  have h0 : (0 : Fin 0 → ℝ) ∈ nonnegOrthant 0 := fun l => l.elim0
  refine ⟨fun x _ y _ _ hne => absurd (funext fun l => l.elim0) hne, fun h => ?_, fun h => ?_⟩
  · exact (h 0 h0 0 h0 fun l => l.elim0).2 trivial
  · obtain ⟨y, -, -, hy⟩ := h 0 h0 1 one_pos
    exact hy.2 trivial

/-- **Section 3.B** (MWG, p. 43). Local nonsatiation rules out "thick" indifference sets: no
indifference set contains all bundles of `X` within some positive distance of one of its
points (Figure 3.B.2(a)). -/
theorem locallyNonsatiated_no_thick_indifference {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (h : LocallyNonsatiated X r) {x : Fin L → ℝ}
    (hx : x ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ y ∈ X, euclidDist y x ≤ ε → y ∈ indifferenceSet X r x := by
  intro hthick
  obtain ⟨y, hy, hd, hs⟩ := h x hx ε hε
  exact hs.2 (hthick y hy hd).2.2

/-- **Section 3.B** (MWG, p. 43). On `X = ℝ^L_+`, local nonsatiation rules out preferences
for which all commodities are bads (less is weakly better), since then `0` would be a
satiation point. -/
theorem locallyNonsatiated_not_all_bads {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (h : LocallyNonsatiated (nonnegOrthant L) r)
    (hbad : ∀ x ∈ nonnegOrthant L, ∀ y ∈ nonnegOrthant L, x ≤ y → r x y) : False := by
  have h0 : (0 : Fin L → ℝ) ∈ nonnegOrthant L := fun _ => le_rfl
  obtain ⟨y, hy, -, hs⟩ := h 0 h0 1 one_pos
  exact hs.2 (hbad 0 h0 y hy hy)

/-- **Definition 3.B.4** (MWG, p. 44), pointwise form: `≿` is convex on `X` if and only if
`y ≿ x` and `z ≿ x` (all in `X`) imply that `αy + (1 - α)z` lies in `X` and `≿ x`, for
`α ∈ [0, 1]`. -/
theorem definition_3_B_4 (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    PrefConvex X r ↔ ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r y x → r z x → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      α • y + (1 - α) • z ∈ X ∧ r (α • y + (1 - α) • z) x := by
  constructor
  · intro h x hx y hy z hz hyx hzx α h0 h1
    exact h x hx ⟨hy, hyx⟩ ⟨hz, hzx⟩ h0 (by linarith) (by ring)
  · intro h x hx y hyx z hzx a b ha hb hab
    have hb' : b = 1 - a := by linarith
    rw [hb']
    exact h x hx y hyx.1 z hzx.1 hyx.2 hzx.2 a ha (by linarith)

/-- **Definition 3.B.4** on a convex consumption set: membership of the mixture is automatic. -/
theorem prefConvex_iff_of_convex {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    PrefConvex X r ↔ ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r y x → r z x → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      r (α • y + (1 - α) • z) x := by
  rw [definition_3_B_4]
  constructor
  · intro h x hx y hy z hz hyx hzx α h0 h1
    exact (h x hx y hy z hz hyx hzx α h0 h1).2
  · intro h x hx y hy z hz hyx hzx α h0 h1
    exact ⟨hX hy hz h0 (by linarith) (by ring), h x hx y hy z hz hyx hzx α h0 h1⟩

/-- **Section 3.B, small type** (MWG, p. 44). "The convexity assumption can hold only if `X`
is convex": a complete preference relation that is convex on `X` forces `X` to be convex. -/
theorem convex_of_prefConvex {X : Set (Fin L → ℝ)} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hc : ∀ x ∈ X, ∀ y ∈ X, r x y ∨ r y x) (h : PrefConvex X r) : Convex ℝ X := by
  intro y hy z hz a b ha hb hab
  have hrefl : ∀ v ∈ X, r v v := fun v hv => (hc v hv v hv).elim id id
  rcases hc y hy z hz with hyz | hzy
  · exact (h z hz ⟨hy, hyz⟩ ⟨hz, hrefl z hz⟩ ha hb hab).1
  · exact (h y hy ⟨hy, hrefl y hy⟩ ⟨hz, hzy⟩ ha hb hab).1

/-- **Section 3.B** (MWG, p. 44). Under convexity, if `x ∼ y` then the half-half mixture
`½x + ½y` is at least as good as `x` and as `y`. -/
theorem half_mixture_of_prefConvex {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hc : ∀ x ∈ X, ∀ y ∈ X, r x y ∨ r y x)
    (h : PrefConvex X r) {x y : Fin L → ℝ} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : Indifferent r x y) :
    r ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) x ∧ r ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) y := by
  have hrefl : ∀ v ∈ X, r v v := fun v hv => (hc v hv v hv).elim id id
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  exact ⟨(h x hx ⟨hx, hrefl x hx⟩ ⟨hy, hxy.2⟩ (by norm_num) (by norm_num) hhalf).2,
    (h y hy ⟨hx, hxy.1⟩ ⟨hy, hrefl y hy⟩ (by norm_num) (by norm_num) hhalf).2⟩

/-- **Definition 3.B.5** (MWG, p. 44): strict convexity strengthens convexity. On a convex
consumption set, a complete, strictly convex preference relation is convex. -/
theorem PrefStrictlyConvex.prefConvex {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (h : PrefStrictlyConvex X r) : PrefConvex X r := by
  rw [prefConvex_iff_of_convex hX]
  intro x hx y hy z hz hyx hzx α h0 h1
  rcases eq_or_ne y z with rfl | hne
  · rw [← add_smul, add_sub_cancel, one_smul]
    exact hyx
  rcases h0.lt_or_eq with h0 | rfl
  · rcases h1.lt_or_eq with h1 | rfl
    · exact (h x hx y hy z hz hyx hzx hne α h0 h1).1
    · simpa using hyx
  · simpa using hzx

/-- **Exercise 3.B.2** (MWG, p. 96). On `X = ℝ^L_+`, a transitive, locally nonsatiated and
weakly monotone (`x ≥ y ⟹ x ≿ y`) preference relation is monotone. -/
theorem exercise_3_B_2 {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (ht : ∀ x ∈ nonnegOrthant L, ∀ y ∈ nonnegOrthant L, ∀ z ∈ nonnegOrthant L,
      r x y → r y z → r x z)
    (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    (hweak : ∀ x ∈ nonnegOrthant L, ∀ y ∈ nonnegOrthant L, y ≤ x → r x y) :
    PrefMonotone (nonnegOrthant L) r := by
  intro x hx y hy hxy
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le_of_pos (fun l => y l - x l) fun l => by
    simp only [sub_pos]
    exact hxy l
  obtain ⟨z, hz, hzd, hzs⟩ := hlns x hx ε hε
  have hzy : z ≤ y := by
    intro l
    have h1 := (abs_le.mp ((abs_sub_le_euclidDist z x l).trans hzd)).2
    have h2 := hεle l
    linarith
  exact prefs_strict_of_weak_strict ht hx hy hz (hweak y hy z hz hzy) hzs

/-- The utility `u(x) = x₁ - x₂` of Exercise 3.B.3 (good 2 is a bad). -/
def exercise_3_B_3_utility (x : Fin 2 → ℝ) : ℝ := x 0 - x 1

/-- **Exercise 3.B.3** (MWG, p. 96). A preference relation on `ℝ²_+` that is convex and locally
nonsatiated but not monotone: the one represented by `u(x) = x₁ - x₂`. -/
theorem exercise_3_B_3 :
    PrefConvex (nonnegOrthant 2) (utilityPref exercise_3_B_3_utility) ∧
      LocallyNonsatiated (nonnegOrthant 2) (utilityPref exercise_3_B_3_utility) ∧
      ¬ PrefMonotone (nonnegOrthant 2) (utilityPref exercise_3_B_3_utility) := by
  have hrep := representsOn_utilityPref (nonnegOrthant 2) exercise_3_B_3_utility
  refine ⟨?_, ?_, ?_⟩
  · rw [prefConvex_iff_of_convex (convex_nonnegOrthant 2)]
    intro x _ y _ z _ hyx hzx α h0 h1
    simp only [utilityPref, exercise_3_B_3_utility, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at *
    nlinarith
  · intro x hx ε hε
    refine ⟨x + Pi.single 0 ε, ?_, ?_, ?_⟩
    · intro l
      fin_cases l <;> simp [hx 0, hx 1, hε.le, add_nonneg]
    · calc euclidDist (x + Pi.single 0 ε) x ≤ Real.sqrt (ε ^ 2) :=
            Real.sqrt_le_sqrt (by simp [Fin.sum_univ_two])
        _ = ε := Real.sqrt_sq hε.le
    · rw [hrep.strict_iff (fun l => by fin_cases l <;> simp [hx 0, hx 1, hε.le, add_nonneg])
        hx]
      simp [exercise_3_B_3_utility, hε]
  · intro h
    have h0 : (0 : Fin 2 → ℝ) ∈ nonnegOrthant 2 := fun _ => le_rfl
    have hy : (![1, 3] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
      intro l
      fin_cases l <;> norm_num
    have := (h 0 h0 ![1, 3] hy fun l => by fin_cases l <;> norm_num).1
    simp [utilityPref, exercise_3_B_3_utility] at this

/-- The linear utility `u(x) = x₁ + x₂` of Figure 3.B.4. -/
def figure_3_B_4_utility (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

/-- **Figure 3.B.4** (MWG, p. 45). A convex but not strictly convex preference relation on
`ℝ²_+`: the one represented by `u(x) = x₁ + x₂` (its indifference sets are line segments). -/
theorem figure_3_B_4 :
    PrefConvex (nonnegOrthant 2) (utilityPref figure_3_B_4_utility) ∧
      ¬ PrefStrictlyConvex (nonnegOrthant 2) (utilityPref figure_3_B_4_utility) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [prefConvex_iff_of_convex (convex_nonnegOrthant 2)]
    intro x _ y _ z _ hyx hzx α h0 h1
    simp only [utilityPref, figure_3_B_4_utility, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at *
    nlinarith
  · have hy : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
      intro l
      fin_cases l <;> norm_num
    have hz : (![0, 1] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
      intro l
      fin_cases l <;> norm_num
    have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by
      intro he
      have := congrFun he 0
      norm_num at this
    have := (h _ hy _ hy _ hz (by simp [utilityPref]) (by simp [utilityPref, figure_3_B_4_utility])
      hne (1 / 2) (by norm_num) (by norm_num)).2
    apply this
    simp [utilityPref, figure_3_B_4_utility]

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/StrictPreference.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Strict preference and indifference

Kreps I, §1.4, Propositions 1.9-1.10, pp. 9-10, and Problem 1.9, p. 26.
The two presentations of rational preference are equivalent: complete, transitive
weak preference, or asymmetric, negatively transitive strict preference.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*} {r : X → X → Prop}

/-- A strict preference cannot run both ways. -/
def AsymmetricPref (s : X → X → Prop) : Prop := ∀ x y, s x y → ¬s y x

/-- The book's disjunctive formulation of negative transitivity. -/
def NegativelyTransitive (s : X → X → Prop) : Prop :=
  ∀ x y z, s x y → s z y ∨ s x z

/-- Recover weak preference by denying the reversed strict preference. -/
def WeakFromStrict (s : X → X → Prop) (x y : X) : Prop := ¬s y x

/-- Recover indifference when neither strict comparison holds. -/
def IndifferenceFromStrict (s : X → X → Prop) (x y : X) : Prop :=
  ¬s x y ∧ ¬s y x

/-- **Proposition 1.9a**, p. 9. -/
theorem proposition_1_9a (hc : Complete r) (x y : X) : Strict r x y ↔ ¬r y x :=
  ⟨And.right, fun h => ⟨(hc x y).resolve_right h, h⟩⟩

/-- **Proposition 1.9b**, p. 9. No completeness assumption is needed. -/
theorem proposition_1_9b (r : X → X → Prop) : AsymmetricPref (Strict r) :=
  fun _ _ hxy hyx => hxy.2 hyx.1

/-- First half of **Proposition 1.9g**, p. 9. -/
theorem strict_weak_trans (ht : TransitivePref r) {x y z : X}
    (hxy : Strict r x y) (hyz : r y z) : Strict r x z :=
  ⟨ht x y z hxy.1 hyz, fun hzx => hxy.2 (ht y z x hyz hzx)⟩

/-- Second half of **Proposition 1.9g**, p. 9. -/
theorem weak_strict_trans (ht : TransitivePref r) {x y z : X}
    (hxy : r x y) (hyz : Strict r y z) : Strict r x z :=
  ⟨ht x y z hxy hyz.1, fun hzx => hyz.2 (ht z x y hzx hxy)⟩

/-- **Proposition 1.9c**, p. 9. -/
theorem proposition_1_9c (hr : Rational r) : NegativelyTransitive (Strict r) := by
  intro x y z hxy
  by_cases hzy : Strict r z y
  · exact Or.inl hzy
  · right
    have hyz : r y z := by
      by_contra h
      exact hzy ((proposition_1_9a hr.1 z y).mpr h)
    exact strict_weak_trans hr.2 hxy hyz

/-- **Proposition 1.9d**, p. 9: reflexivity of indifference. -/
theorem proposition_1_9d (hc : Complete r) (x : X) : Indifferent r x x :=
  ⟨complete_refl hc x, complete_refl hc x⟩

/-- **Proposition 1.9e**, p. 9: symmetry of indifference. -/
theorem proposition_1_9e {x y : X} (hxy : Indifferent r x y) : Indifferent r y x :=
  ⟨hxy.2, hxy.1⟩

/-- **Proposition 1.9f**, p. 9: transitivity of indifference. -/
theorem proposition_1_9f (ht : TransitivePref r) {x y z : X}
    (hxy : Indifferent r x y) (hyz : Indifferent r y z) : Indifferent r x z :=
  ⟨ht x y z hxy.1 hyz.1, ht z y x hyz.2 hxy.2⟩

/-- **Proposition 1.9g**, p. 9: both mixed transitivity statements. -/
theorem proposition_1_9g (ht : TransitivePref r) (x y z : X) :
    (Strict r x y → r y z → Strict r x z) ∧
      (r x y → Strict r y z → Strict r x z) :=
  ⟨fun hxy hyz => strict_weak_trans ht hxy hyz,
    fun hxy hyz => weak_strict_trans ht hxy hyz⟩

/-- **Proposition 1.9h**, p. 9: transitivity of strict preference. -/
theorem proposition_1_9h (ht : TransitivePref r) : TransitivePref (Strict r) :=
  fun _ _ _ hxy hyz => strict_weak_trans ht hxy hyz.1

/-- **Proposition 1.10**, p. 10: reconstruction, including both recovered relations. -/
theorem proposition_1_10 {s : X → X → Prop}
    (ha : AsymmetricPref s) (hn : NegativelyTransitive s) :
    Rational (WeakFromStrict s) ∧
      Strict (WeakFromStrict s) = s ∧
      Indifferent (WeakFromStrict s) = IndifferenceFromStrict s := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    by_cases h : s y x
    · exact Or.inr (ha y x h)
    · exact Or.inl h
  · intro x y z hxy hyz hzx
    exact (hn z x y hzx).elim hxy hyz
  · funext x y
    apply propext
    change (¬s y x ∧ ¬¬s x y) ↔ s x y
    exact ⟨fun h => not_not.mp h.2, fun h => ⟨ha x y h, not_not.mpr h⟩⟩
  · funext x y
    exact propext and_comm

/-- **Problem 1.9**, p. 26: the reconstructed weak relation is complete and transitive. -/
theorem problem_1_9 {s : X → X → Prop}
    (ha : AsymmetricPref s) (hn : NegativelyTransitive s) :
    Rational (WeakFromStrict s) ∧
      Strict (WeakFromStrict s) = s ∧
      Indifferent (WeakFromStrict s) = IndifferenceFromStrict s :=
  proposition_1_10 ha hn

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/CountableUtility.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Countable utility representation

Kreps I, §1.5, Propositions 1.11-1.12, pp. 10-12. Positive summable weights on a
countable separating subset give a utility representation. Conversely, rational
interval witnesses, together with attained minima above rational cutoffs, provide a
countable separating subset of any represented preference. This is the book's
countability argument with the gap case expressed without infimum notation.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*} {r : X → X → Prop}

/-- The separating-subset condition in **Proposition 1.12**, p. 11. -/
def OrderSeparating (r : X → X → Prop) (D : Set X) : Prop :=
  ∀ x y, Strict r x y → ∃ z ∈ D, r x z ∧ Strict r z y

/-- Every countable type has strictly positive summable real weights. -/
theorem exists_positive_summable (Y : Type*) [Countable Y] :
    ∃ w : Y → ℝ, (∀ y, 0 < w y) ∧ Summable w := by
  let := Encodable.ofCountable Y
  exact ⟨fun y => (1 / 2 : ℝ) ^ Encodable.encode y,
    fun _ => pow_pos (by norm_num) _, summable_geometric_two_encode⟩

/-- Sum the weights of separating alternatives no better than `x`. -/
noncomputable def WeightedUtility (r : X → X → Prop) (D : Set X)
    (w : D → ℝ) (x : X) : ℝ := ∑' z : D, {z : D | r x z}.indicator w z

/-- Termwise comparison of weighted no-better-than sets. -/
theorem weightedTerm_le {D : Set X} {w : D → ℝ} (hw : ∀ z, 0 < w z)
    (ht : TransitivePref r) {x y : X} (hxy : r x y) (z : D) :
    {z : D | r y z}.indicator w z ≤ {z : D | r x z}.indicator w z := by
  classical
  change (if r y z then w z else 0) ≤ if r x z then w z else 0
  by_cases hy : r y z
  · have hx := ht x y z hxy hy
    simp [hy, hx]
  · simp only [hy, ite_false]
    split_ifs
    · exact (hw z).le
    · exact le_rfl

/-- Weak preference increases the weighted sum. -/
theorem weightedUtility_mono {D : Set X} {w : D → ℝ} (hw : ∀ z, 0 < w z)
    (hs : Summable w) (ht : TransitivePref r) {x y : X} (hxy : r x y) :
    WeightedUtility r D w y ≤ WeightedUtility r D w x :=
  Summable.tsum_le_tsum (weightedTerm_le hw ht hxy)
    (hs.indicator _) (hs.indicator _)

/-- A separating witness makes the increase in utility strict. -/
theorem weightedUtility_strict {D : Set X} {w : D → ℝ} (hw : ∀ z, 0 < w z)
    (hs : Summable w) (ht : TransitivePref r) (hD : OrderSeparating r D)
    {x y : X} (hxy : Strict r x y) :
    WeightedUtility r D w y < WeightedUtility r D w x := by
  classical
  obtain ⟨z, hzD, hxz, hzy⟩ := hD x y hxy
  let zi : D := ⟨z, hzD⟩
  have hzi : {z : D | r y z}.indicator w zi < {z : D | r x z}.indicator w zi := by
    change (if r y z then w zi else 0) < if r x z then w zi else 0
    simp only [hzy.2, ite_false, hxz, ite_true]
    exact hw zi
  exact Summable.tsum_lt_tsum (weightedTerm_le hw ht hxy.1) hzi
    (hs.indicator _) (hs.indicator _)

/-- A positive weighted sum on a separating set represents rational preferences. -/
theorem weightedUtility_represents {D : Set X} {w : D → ℝ} (hw : ∀ z, 0 < w z)
    (hs : Summable w) (hr : Rational r) (hD : OrderSeparating r D) :
    Represents (WeightedUtility r D w) r := by
  intro x y
  constructor
  · exact weightedUtility_mono hw hs hr.2
  · intro h
    by_contra hxy
    have hstrict : Strict r y x := ⟨(hr.1 x y).resolve_left hxy, hxy⟩
    exact (not_lt_of_ge h) (weightedUtility_strict hw hs hr.2 hD hstrict)

/-- The sufficient direction of **Proposition 1.12**, p. 11. -/
theorem represents_of_countable_separating (hr : Rational r) {D : Set X}
    (hc : D.Countable) (hD : OrderSeparating r D) : ∃ u : X → ℝ, Represents u r := by
  let : Countable D := hc.to_subtype
  obtain ⟨w, hw, hs⟩ := exists_positive_summable D
  exact ⟨WeightedUtility r D w, weightedUtility_represents hw hs hr hD⟩

/-- **Proposition 1.11**, pp. 10-11: every rational countable preference is representable. -/
theorem proposition_1_11 [Countable X] (hr : Rational r) :
    ∃ u : X → ℝ, Represents u r := by
  apply represents_of_countable_separating hr (Set.to_countable Set.univ)
  exact fun x y hxy => ⟨x, Set.mem_univ x, complete_refl hr.1 x, hxy⟩

/-- A representing utility also represents the strict comparison by strict inequality. -/
theorem strict_iff_utility_lt {u : X → ℝ} (hu : Represents u r) (x y : X) :
    Strict r x y ↔ u y < u x := by
  constructor
  · intro h
    exact lt_of_not_ge (fun hle => h.2 ((hu y x).mpr hle))
  · intro h
    exact ⟨(hu x y).mpr h.le, fun hyx => (not_le_of_gt h) ((hu y x).mp hyx)⟩

/-- The necessary direction of **Proposition 1.12**, p. 12, including gaps in the range. -/
theorem countable_separating_of_represents {u : X → ℝ} (hu : Represents u r) :
    ∃ D : Set X, D.Countable ∧ OrderSeparating r D := by
  classical
  let I := {p : ℚ × ℚ // ∃ z : X, (p.1 : ℝ) < u z ∧ u z < (p.2 : ℝ)}
  let f : I → X := fun i => Classical.choose i.property
  have hf (i : I) : (i.val.1 : ℝ) < u (f i) ∧ u (f i) < (i.val.2 : ℝ) :=
    Classical.choose_spec i.property
  let J := {q : ℚ // ∃ z : X, (q : ℝ) < u z ∧ ∀ y, (q : ℝ) < u y → u z ≤ u y}
  let g : J → X := fun j => Classical.choose j.property
  have hg (j : J) : (j.val : ℝ) < u (g j) ∧
      ∀ y, (j.val : ℝ) < u y → u (g j) ≤ u y :=
    Classical.choose_spec j.property
  refine ⟨Set.range f ∪ Set.range g,
    (Set.countable_range f).union (Set.countable_range g), ?_⟩
  intro x y hxy
  have hlt := (strict_iff_utility_lt hu x y).mp hxy
  obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hlt
  by_cases hgap : ∃ z : X, (q : ℝ) < u z ∧ u z < u x
  · obtain ⟨z, hqz, hzx⟩ := hgap
    obtain ⟨t, hzt, htx⟩ := exists_rat_btwn hzx
    let i : I := ⟨(q, t), z, hqz, hzt⟩
    refine ⟨f i, Or.inl ⟨i, rfl⟩, (hu x (f i)).mpr ?_,
      (strict_iff_utility_lt hu (f i) y).mpr ?_⟩
    · exact ((hf i).2.trans htx).le
    · exact hyq.trans (hf i).1
  · have hmin : ∀ z : X, (q : ℝ) < u z → u x ≤ u z := by
      intro z hqz
      exact le_of_not_gt (fun hzx => hgap ⟨z, hqz, hzx⟩)
    let j : J := ⟨q, x, hqx, hmin⟩
    refine ⟨g j, Or.inr ⟨j, rfl⟩, (hu x (g j)).mpr ((hg j).2 x hqx),
      (strict_iff_utility_lt hu (g j) y).mpr ?_⟩
    exact hyq.trans (hg j).1

/-- **Proposition 1.12**, pp. 11-12: the full countable-subset criterion. -/
theorem proposition_1_12 (hr : Rational r) :
    (∃ u : X → ℝ, Represents u r) ↔ ∃ D : Set X, D.Countable ∧ OrderSeparating r D := by
  constructor
  · rintro ⟨u, hu⟩
    exact countable_separating_of_represents hu
  · rintro ⟨D, hc, hD⟩
    exact represents_of_countable_separating hr hc hD

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousPreference.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Continuous preferences

Kreps I, Definition 1.13 and Proposition 1.14, pp. 13-14; Problem 1.11.
Continuity is expressed by openness of the strict graph. The metric characterization
uses exactly the common-radius condition in the definition. The contour results hold
on any topological space; the sequence equivalences require a sequential space.
-/

open Filter Topology

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*} {r : X → X → Prop}

/-- The upper weak contour, denoted NWT in the book. -/
def NoWorseThan (r : X → X → Prop) (x : X) : Set X := {y | r y x}

/-- The strict upper contour, denoted SBT in the book. -/
def StrictlyBetterThan (r : X → X → Prop) (x : X) : Set X := {y | Strict r y x}

/-- The strict lower contour, denoted SWT in the book. -/
def StrictlyWorseThan (r : X → X → Prop) (x : X) : Set X := {y | Strict r x y}

/-- Topological form of **Definition 1.13**, without bundling rationality. -/
def ContinuousPreference [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  IsOpen {p : X × X | Strict r p.1 p.2}

/-- The common-radius condition in **Definition 1.13**, p. 13. -/
def MetricContinuousPreference [PseudoMetricSpace X] (r : X → X → Prop) : Prop :=
  ∀ x y, Strict r x y → ∃ ε > 0, ∀ x' y',
    dist x' x < ε → dist y' y < ε → Strict r x' y'

/-- The graph definition agrees with the book's metric definition. -/
theorem continuousPreference_iff_metric [PseudoMetricSpace X] :
    ContinuousPreference r ↔ MetricContinuousPreference r := by
  constructor
  · intro h x y hxy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h (x, y) hxy
    refine ⟨ε, hε, fun x' y' hx hy => hball (show (x', y') ∈ Metric.ball (x, y) ε from ?_)⟩
    change max (dist x' x) (dist y' y) < ε
    exact max_lt hx hy
  · intro h
    apply Metric.isOpen_iff.mpr
    rintro ⟨x, y⟩ hxy
    obtain ⟨ε, hε, hball⟩ := h x y hxy
    refine ⟨ε, hε, ?_⟩
    rintro ⟨x', y'⟩ hdist
    change max (dist x' x) (dist y' y) < ε at hdist
    exact hball x' y' (max_lt_iff.mp hdist).1 (max_lt_iff.mp hdist).2

/-- A continuous real utility induces a continuous preference. -/
theorem continuousPreference_of_continuous_utility [TopologicalSpace X]
    {u : X → ℝ} (hu : Continuous u) : ContinuousPreference (UtilityPref u) := by
  have heq : {p : X × X | Strict (UtilityPref u) p.1 p.2} =
      {p : X × X | u p.2 < u p.1} := by
    ext p
    exact lt_iff_le_not_ge.symm
  change IsOpen {p : X × X | Strict (UtilityPref u) p.1 p.2}
  rw [heq]
  exact isOpen_lt (hu.comp continuous_snd) (hu.comp continuous_fst)

/-- **Proposition 1.14c**, stated as a property of all weak contours. -/
def ClosedContours [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, IsClosed (NoBetterThan r x) ∧ IsClosed (NoWorseThan r x)

/-- **Proposition 1.14d**, stated as a property of all strict contours. -/
def OpenStrictContours [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, IsOpen (StrictlyBetterThan r x) ∧ IsOpen (StrictlyWorseThan r x)

/-- Strict graph continuity implies openness of each strict contour. -/
theorem continuousPreference_openStrictContours [TopologicalSpace X]
    (h : ContinuousPreference r) : OpenStrictContours r := by
  intro x
  exact ⟨h.preimage (continuous_id.prodMk continuous_const),
    h.preimage (continuous_const.prodMk continuous_id)⟩

/-- Closed weak contours and open strict contours are complementary descriptions. -/
theorem closedContours_iff_openStrictContours [TopologicalSpace X] (hc : Complete r) :
    ClosedContours r ↔ OpenStrictContours r := by
  have hu (x : X) : StrictlyBetterThan r x = (NoBetterThan r x)ᶜ := by
    ext y
    exact proposition_1_9a hc y x
  have hl (x : X) : StrictlyWorseThan r x = (NoWorseThan r x)ᶜ := by
    ext y
    exact proposition_1_9a hc x y
  constructor
  · intro h x
    exact ⟨hu x ▸ (h x).1.isOpen_compl, hl x ▸ (h x).2.isOpen_compl⟩
  · intro h x
    constructor
    · have hh := (h x).1.isClosed_compl
      simpa only [hu x, compl_compl] using hh
    · have hh := (h x).2.isClosed_compl
      simpa only [hl x, compl_compl] using hh

/-- Open strict contours imply joint continuity for a complete, transitive preference. -/
theorem openStrictContours_continuousPreference [TopologicalSpace X] (hr : Rational r)
    (h : OpenStrictContours r) : ContinuousPreference r := by
  apply isOpen_prod_iff.mpr
  intro x y hxy
  by_cases hm : ∃ z, Strict r x z ∧ Strict r z y
  · obtain ⟨z, hxz, hzy⟩ := hm
    refine ⟨StrictlyBetterThan r z, StrictlyWorseThan r z,
      (h z).1, (h z).2, hxz, hzy, ?_⟩
    intro p hp
    exact strict_weak_trans hr.2 hp.1 hp.2.1
  · refine ⟨StrictlyBetterThan r y, StrictlyWorseThan r x,
      (h y).1, (h x).2, hxy, hxy, ?_⟩
    intro p hp
    apply (proposition_1_9a hr.1 p.1 p.2).mpr
    intro hrev
    exact hm ⟨p.1, strict_weak_trans hr.2 hp.2 hrev, hp.1⟩

/-- **Proposition 1.14c**, both directions. -/
theorem proposition_1_14c [TopologicalSpace X] (hr : Rational r) :
    ContinuousPreference r ↔ ClosedContours r :=
  ⟨fun h => (closedContours_iff_openStrictContours hr.1).mpr
    (continuousPreference_openStrictContours h),
    fun h => openStrictContours_continuousPreference hr
      ((closedContours_iff_openStrictContours hr.1).mp h)⟩

/-- **Proposition 1.14d**, both directions. -/
theorem proposition_1_14d [TopologicalSpace X] (hr : Rational r) :
    ContinuousPreference r ↔ OpenStrictContours r :=
  ⟨continuousPreference_openStrictContours, openStrictContours_continuousPreference hr⟩

/-- **Proposition 1.14a**: both weak comparisons are preserved in a sequence limit. -/
def SequenceWeakContinuity [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ (u : ℕ → X) x y, Tendsto u atTop (𝓝 x) →
    ((∀ n, r (u n) y) → r x y) ∧ ((∀ n, r y (u n)) → r y x)

/-- **Proposition 1.14b**: both strict comparisons eventually hold along a convergent sequence. -/
def SequenceStrictContinuity [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ (u : ℕ → X) x y, Tendsto u atTop (𝓝 x) →
    (Strict r x y → ∀ᶠ n in atTop, Strict r (u n) y) ∧
      (Strict r y x → ∀ᶠ n in atTop, Strict r y (u n))

/-- **Proposition 1.14a**, both directions, on every sequential space. -/
theorem proposition_1_14a [TopologicalSpace X] [SequentialSpace X] (hr : Rational r) :
    ContinuousPreference r ↔ SequenceWeakContinuity r := by
  rw [proposition_1_14c hr]
  constructor
  · intro h u x y ht
    exact ⟨fun hn => (h y).2.mem_of_tendsto ht (Eventually.of_forall hn),
      fun hn => (h y).1.mem_of_tendsto ht (Eventually.of_forall hn)⟩
  · intro h y
    constructor
    · apply isSeqClosed_iff_isClosed.mp
      intro u x hn ht
      exact (h u x y ht).2 hn
    · apply isSeqClosed_iff_isClosed.mp
      intro u x hn ht
      exact (h u x y ht).1 hn

/-- **Proposition 1.14b**, both directions, on every sequential space. -/
theorem proposition_1_14b [TopologicalSpace X] [SequentialSpace X] (hr : Rational r) :
    ContinuousPreference r ↔ SequenceStrictContinuity r := by
  constructor
  · intro h u x y ht
    have ho := continuousPreference_openStrictContours h
    exact ⟨fun hxy => ht ((ho y).1.mem_nhds hxy),
      fun hyx => ht ((ho y).2.mem_nhds hyx)⟩
  · intro h
    apply (proposition_1_14a hr).mpr
    intro u x y ht
    constructor
    · intro hn
      by_contra hxy
      obtain ⟨n, hny⟩ := ((h u x y ht).2 ((proposition_1_9a hr.1 y x).mpr hxy)).exists
      exact hny.2 (hn n)
    · intro hn
      by_contra hyx
      obtain ⟨n, hny⟩ := ((h u x y ht).1 ((proposition_1_9a hr.1 x y).mpr hyx)).exists
      exact hny.2 (hn n)

/-- **Problem 1.11**: all four characterizations, including the definition's metric form. -/
theorem problem_1_11 [PseudoMetricSpace X] (hr : Rational r) :
    (MetricContinuousPreference r ↔ SequenceWeakContinuity r) ∧
      (MetricContinuousPreference r ↔ SequenceStrictContinuity r) ∧
      (MetricContinuousPreference r ↔ ClosedContours r) ∧
      (MetricContinuousPreference r ↔ OpenStrictContours r) :=
  ⟨continuousPreference_iff_metric.symm.trans (proposition_1_14a hr),
    continuousPreference_iff_metric.symm.trans (proposition_1_14b hr),
    continuousPreference_iff_metric.symm.trans (proposition_1_14c hr),
    continuousPreference_iff_metric.symm.trans (proposition_1_14d hr)⟩

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/OrthantRepresentation.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Utility representation on the nonnegative orthant

Kreps I, Proposition 1.15, pp. 14-15. Connectedness supplies an intermediate
strict preference, and a countable dense subset supplies the separator required
by Proposition 1.12. This uses the alternative topological argument invited on p. 15.
The conclusion asserts a utility representation, without claiming its continuity.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop}

/-- In a connected domain, a continuous preference has no adjacent strict ranks. -/
theorem exists_strict_between [PreconnectedSpace X] (hr : Rational r)
    (hc : ContinuousPreference r) {x y : X} (hxy : Strict r x y) :
    ∃ z, Strict r x z ∧ Strict r z y := by
  have ho := continuousPreference_openStrictContours hc
  have hcover : Set.univ ⊆ StrictlyWorseThan r x ∪ StrictlyBetterThan r y := by
    intro z _
    by_cases hxz : Strict r x z
    · exact Or.inl hxz
    · right
      have hzx : r z x := by
        by_contra h
        exact hxz ((proposition_1_9a hr.1 x z).mpr h)
      exact weak_strict_trans hr.2 hzx hxy
  obtain ⟨z, _, hxz, hzy⟩ := isPreconnected_univ
    (StrictlyWorseThan r x) (StrictlyBetterThan r y) (ho x).2 (ho y).1 hcover
      ⟨y, Set.mem_univ y, hxy⟩ ⟨x, Set.mem_univ x, hxy⟩
  exact ⟨z, hxz, hzy⟩

/-- A dense subset separates all strict comparisons on a connected domain. -/
theorem dense_orderSeparating [PreconnectedSpace X] (hr : Rational r)
    (hc : ContinuousPreference r) {D : Set X} (hD : Dense D) : OrderSeparating r D := by
  intro x y hxy
  obtain ⟨z, hxz, hzy⟩ := exists_strict_between hr hc hxy
  have ho := continuousPreference_openStrictContours hc
  obtain ⟨d, hd, hxd, hdy⟩ := hD.exists_mem_open ((ho x).2.inter (ho y).1) ⟨z, hxz, hzy⟩
  exact ⟨d, hd, hxd.1, hdy⟩

/-- General form of the countable-dense-set argument for Proposition 1.15. -/
theorem represents_of_continuous_connected [PreconnectedSpace X]
    [TopologicalSpace.SeparableSpace X] (hr : Rational r) (hc : ContinuousPreference r) :
    ∃ u : X → ℝ, Represents u r := by
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense X
  exact represents_of_countable_separating hr hcount (dense_orderSeparating hr hc hdense)

/-- The book's commodity domain, with its relative finite-dimensional topology. -/
abbrev NonnegativeOrthant (k : ℕ) := {x : Fin k → ℝ // 0 ≤ x}

/-- **Proposition 1.15**, pp. 14-15, for every finite number of commodities. -/
theorem proposition_1_15 (k : ℕ) {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hr : Rational r) (hc : ContinuousPreference r) :
    ∃ u : NonnegativeOrthant k → ℝ, Represents u r := by
  let : PreconnectedSpace (NonnegativeOrthant k) :=
    isPreconnected_iff_preconnectedSpace.mp
      (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)).isPreconnected
  exact represents_of_continuous_connected hr hc

/-- Proposition 1.15 with the common-radius continuity hypothesis from Definition 1.13. -/
theorem proposition_1_15_metric (k : ℕ)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hr : Rational r) (hc : MetricContinuousPreference r) :
    ∃ u : NonnegativeOrthant k → ℝ, Represents u r :=
  proposition_1_15 k hr (continuousPreference_iff_metric.mpr hc)

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/Monotonicity.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Monotonicity and insatiability

Kreps I, Section 2.1, pp. 31-32: Definitions 2.1 and 2.3, Proposition 2.2,
and the positive implications in Problem 2.6. Coordinatewise strict increases
are kept distinct from a weak increase with at least one strict coordinate.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*} {r : X → X → Prop}

/-- **Definition 2.1:** coordinatewise increases are weak preference improvements. -/
def MonotonePreference [PartialOrder X] (r : X → X → Prop) : Prop :=
  ∀ x y, y ≤ x → r x y

/-- **Definition 2.1:** a distinct weakly larger bundle is strictly preferred. -/
def StrictlyMonotonePreference [PartialOrder X] (r : X → X → Prop) : Prop :=
  ∀ x y, y ≤ x → x ≠ y → Strict r x y

/-- The intermediate condition on p. 32 requires a strict increase in every coordinate. -/
def StrictAllIncreasePreference {k : ℕ}
    (r : NonnegativeOrthant k → NonnegativeOrthant k → Prop) : Prop :=
  ∀ x y, (∀ j, y.val j < x.val j) → Strict r x y

/-- **Definition 2.3a:** every bundle has a strictly better alternative. -/
def GloballyInsatiable (r : X → X → Prop) : Prop := ∀ x, ∃ y, Strict r y x

/-- **Definition 2.3b:** a strict improvement exists at distance at most every positive radius. -/
def LocallyInsatiable [PseudoMetricSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ Strict r y x

/-- **Proposition 2.2**, first equivalence. -/
theorem proposition_2_2_monotone [PartialOrder X] {u : X → ℝ} (hu : Represents u r) :
    MonotonePreference r ↔ Monotone u := by
  constructor
  · intro h x y hxy
    exact (hu y x).mp (h y x hxy)
  · intro h x y hyx
    exact (hu x y).mpr (h hyx)

/-- **Proposition 2.2**, second equivalence. -/
theorem proposition_2_2_strict [PartialOrder X] {u : X → ℝ} (hu : Represents u r) :
    StrictlyMonotonePreference r ↔ StrictMono u := by
  constructor
  · intro h x y hxy
    exact (strict_iff_utility_lt hu y x).mp (h y x hxy.le (ne_of_gt hxy))
  · intro h x y hyx hne
    exact (strict_iff_utility_lt hu x y).mpr (h (lt_of_le_of_ne hyx hne.symm))

/-- The universal quantifier emphasized after Proposition 2.2 and in Problem 2.1. -/
theorem monotone_all_representations [PartialOrder X] (hr : MonotonePreference r) :
    ∀ u : X → ℝ, Represents u r → Monotone u :=
  fun _ hu => (proposition_2_2_monotone hu).mp hr

/-- Existence of one nondecreasing representation suffices for monotone preference. -/
theorem monotone_of_some_representation [PartialOrder X]
    (h : ∃ u : X → ℝ, Represents u r ∧ Monotone u) : MonotonePreference r := by
  obtain ⟨u, hu, hm⟩ := h
  exact (proposition_2_2_monotone hu).mpr hm

/-- Every representation of strictly monotone preference is strictly increasing. -/
theorem strict_all_representations [PartialOrder X] (hr : StrictlyMonotonePreference r) :
    ∀ u : X → ℝ, Represents u r → StrictMono u :=
  fun _ hu => (proposition_2_2_strict hu).mp hr

/-- Existence of one strictly increasing representation suffices. -/
theorem strict_of_some_representation [PartialOrder X]
    (h : ∃ u : X → ℝ, Represents u r ∧ StrictMono u) : StrictlyMonotonePreference r := by
  obtain ⟨u, hu, hm⟩ := h
  exact (proposition_2_2_strict hu).mpr hm

/-- Rational strictly monotone preferences are monotone, including equality of bundles. -/
theorem strictlyMonotone_monotone [PartialOrder X] (hc : Complete r)
    (hs : StrictlyMonotonePreference r) : MonotonePreference r := by
  intro x y hyx
  by_cases hxy : x = y
  · subst y
    exact complete_refl hc x
  · exact (hs x y hyx hxy).1

/-- A strict coordinatewise increase is a nontrivial weak increase in positive dimension. -/
theorem strictlyMonotone_strictAllIncrease {k : ℕ} (hk : 0 < k)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hs : StrictlyMonotonePreference r) : StrictAllIncreasePreference r := by
  intro x y hxy
  refine hs x y (fun j => (hxy j).le) ?_
  intro he
  have h := hxy ⟨0, hk⟩
  rw [he] at h
  exact (lt_irrefl _ h)

/-- The closed-radius definition is equivalent to using open balls. -/
theorem locallyInsatiable_iff_open [PseudoMetricSpace X] :
    LocallyInsatiable r ↔ ∀ x, ∀ ε > 0, ∃ y, dist y x < ε ∧ Strict r y x := by
  constructor
  · intro h x ε hε
    obtain ⟨y, hy, hr⟩ := h x (ε / 2) (by positivity)
    exact ⟨y, lt_of_le_of_lt hy (by linarith), hr⟩
  · intro h x ε hε
    obtain ⟨y, hy, hr⟩ := h x ε hε
    exact ⟨y, hy.le, hr⟩

/-- Local insatiability implies global insatiability. -/
theorem locallyInsatiable_global [PseudoMetricSpace X] (h : LocallyInsatiable r) :
    GloballyInsatiable r := by
  intro x
  obtain ⟨y, _, hy⟩ := h x 1 zero_lt_one
  exact ⟨y, hy⟩

/-- Insatiability in terms of any representing utility, as observed on p. 32. -/
theorem globallyInsatiable_iff_utility {u : X → ℝ} (hu : Represents u r) :
    GloballyInsatiable r ↔ ∀ x, ∃ y, u x < u y := by
  simp only [GloballyInsatiable, strict_iff_utility_lt hu]

/-- The corresponding local numerical restatement. -/
theorem locallyInsatiable_iff_utility [PseudoMetricSpace X] {u : X → ℝ}
    (hu : Represents u r) :
    LocallyInsatiable r ↔ ∀ x, ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ u x < u y := by
  simp only [LocallyInsatiable, strict_iff_utility_lt hu]

/-- Add the same positive amount to every component. -/
def RaisedBundle {k : ℕ} (x : NonnegativeOrthant k) (δ : ℝ) (hδ : 0 ≤ δ) :
    NonnegativeOrthant k := ⟨fun j => x.val j + δ, fun j => add_nonneg (x.property j) hδ⟩

/-- In the finite-product metric, the common coordinate increase bounds the distance. -/
theorem raisedBundle_dist_le {k : ℕ} (x : NonnegativeOrthant k) {δ : ℝ} (hδ : 0 ≤ δ) :
    dist (RaisedBundle x δ hδ) x ≤ δ := by
  change dist (fun j => x.val j + δ) x.val ≤ δ
  apply (dist_pi_le_iff hδ).mpr
  intro j
  simp [abs_of_nonneg hδ]

/-- **Problem 2.6:** strict all-coordinate improvement gives LNS without continuity. -/
theorem strictAllIncrease_locallyInsatiable {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hs : StrictAllIncreasePreference r) : LocallyInsatiable r := by
  intro x ε hε
  refine ⟨RaisedBundle x ε hε.le, raisedBundle_dist_le x hε.le, ?_⟩
  apply hs
  intro j
  change x.val j < x.val j + ε
  linarith

/-- Monotonicity and LNS give strict all-coordinate improvement without continuity. -/
theorem monotone_locallyInsatiable_strictAllIncrease {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hm : MonotonePreference r) (hl : LocallyInsatiable r) :
    StrictAllIncreasePreference r := by
  intro x y hyx
  let U : Set (NonnegativeOrthant k) := {z | ∀ j, z.val j < x.val j}
  have ho : IsOpen U := by
    have heq : U = ⋂ j, {z : NonnegativeOrthant k | z.val j < x.val j} := by
      ext z
      simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).comp continuous_subtype_val) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho y hyx
  obtain ⟨z, hz, hzy⟩ := locallyInsatiable_iff_open.mp hl y ε hε
  have hzx : z ≤ x := fun j => (hb hz j).le
  exact weak_strict_trans hr.2 (hm x z hzx) hzy

/-- Continuity supplies the missing weak monotonicity in **Problem 2.6**. -/
theorem continuous_strictAllIncrease_monotone {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hc : ContinuousPreference r) (hs : StrictAllIncreasePreference r) :
    MonotonePreference r := by
  intro x y hyx
  by_contra hnot
  have hyx' := (proposition_1_9a hr.1 y x).mpr hnot
  obtain ⟨ε, hε, hb⟩ := continuousPreference_iff_metric.mp hc y x hyx'
  let z := RaisedBundle x (ε / 2) (by positivity)
  have hz : dist z x < ε :=
    lt_of_le_of_lt (raisedBundle_dist_le x (by positivity)) (by linarith)
  have hyz := hb y z (by simpa using hε) hz
  have hzy : Strict r z y := hs z y (fun j => by
    change y.val j < x.val j + ε / 2
    have h := hyx j
    linarith)
  exact hyz.2 hzy.1

/-- **Problem 2.6**, full equivalence under the stated continuity assumption. -/
theorem problem_2_6 {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hc : ContinuousPreference r) :
    StrictAllIncreasePreference r ↔ MonotonePreference r ∧ LocallyInsatiable r :=
  ⟨fun hs => ⟨continuous_strictAllIncrease_monotone hr hc hs,
      strictAllIncrease_locallyInsatiable hs⟩,
    fun h => monotone_locallyInsatiable_strictAllIncrease hr h.1 h.2⟩

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/Lexicographic.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Lexicographic preferences have no real utility representation

Kreps I, Problem 1.10, p. 26. On the unit square these preferences are complete
and transitive. A putative representation would put disjoint nonempty utility
intervals above each first coordinate; selecting a rational inside each interval
would inject the uncountable unit interval into the rationals.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

/-- The closed real unit interval, including both endpoints. -/
abbrev UnitSegment := {t : ℝ // t ∈ Set.Icc (0 : ℝ) 1}

/-- Lexicographic weak preference on the unit square. -/
def LexicographicPreference (x y : UnitSegment × UnitSegment) : Prop :=
  y.1.val < x.1.val ∨ y.1.val = x.1.val ∧ y.2.val ≤ x.2.val

/-- **Problem 1.10**, completeness and transitivity. -/
theorem lexicographic_rational : Rational LexicographicPreference := by
  constructor
  · intro x y
    rcases lt_trichotomy x.1.val y.1.val with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total y.2.val x.2.val with hyx | hxy
      · exact Or.inl (Or.inr ⟨h.symm, hyx⟩)
      · exact Or.inr (Or.inr ⟨h, hxy⟩)
    · exact Or.inl (Or.inl h)
  · rintro x y z (hxy | ⟨hexy, hxy⟩) (hyz | ⟨heyz, hyz⟩)
    · exact Or.inl (hyz.trans hxy)
    · left
      linarith
    · left
      linarith
    · exact Or.inr ⟨heyz.trans hexy, hyz.trans hxy⟩

/-- **Problem 1.10**, impossibility of any real-valued utility representation. -/
theorem lexicographic_not_representable :
    ¬∃ u : UnitSegment × UnitSegment → ℝ, Represents u LexicographicPreference := by
  classical
  rintro ⟨u, hu⟩
  let zero : UnitSegment := ⟨0, by constructor <;> norm_num⟩
  let one : UnitSegment := ⟨1, by constructor <;> norm_num⟩
  have hv (x : UnitSegment) : u (x, zero) < u (x, one) := by
    apply (strict_iff_utility_lt hu (x, one) (x, zero)).mp
    constructor
    · right
      exact ⟨rfl, by norm_num [zero, one]⟩
    · rintro (h | ⟨_, h⟩)
      · exact (lt_irrefl _) h
      · norm_num [zero, one] at h
  choose q hqlo hqhi using fun x => exists_rat_btwn (hv x)
  have hqmono : StrictMono q := by
    intro x y hxy
    have hxy' : x.val < y.val := hxy
    have hs : Strict LexicographicPreference (y, zero) (x, one) := by
      constructor
      · exact Or.inl hxy'
      · rintro (h | ⟨h, _⟩) <;> dsimp at h <;> linarith
    have hsep := (strict_iff_utility_lt hu (y, zero) (x, one)).mp hs
    have hq : (q x : ℝ) < (q y : ℝ) := (hqhi x).trans (hsep.trans (hqlo y))
    exact_mod_cast hq
  have hcount : Countable UnitSegment := hqmono.injective.countable
  have hset : (Set.Icc (0 : ℝ) 1).Countable := hcount
  have hbad := Cardinal.Real.Icc_countable_iff.mp hset
  norm_num at hbad

/-- **Problem 1.10**, its two requested conclusions together. -/
theorem problem_1_10 : Rational LexicographicPreference ∧
    ¬∃ u : UnitSegment × UnitSegment → ℝ, Represents u LexicographicPreference :=
  ⟨lexicographic_rational, lexicographic_not_representable⟩

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousUtility.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Continuous utility and intermediate indifference

Kreps I, the forward direction of Proposition 2.9, the compact-choice consequence
on p. 35, and Lemma 2.10, pp. 36, 38. The connected-image lemma proves the path
crossing result without assuming a continuous numerical representation. It is an
ingredient of that representation construction, not a use of the desired conclusion.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop}

/-- **Proposition 2.9**, forward direction, from a continuous representation. -/
theorem proposition_2_9_forward {u : X → ℝ} (hu : Represents u r) (hc : Continuous u) :
    ContinuousPreference r := by
  have he : r = UtilityPref u := by
    funext x y
    exact propext (hu x y)
  rw [he]
  exact continuousPreference_of_continuous_utility hc

/-- The extreme-value proof of nonempty compact-menu choice described on p. 35. -/
theorem compact_choice_of_continuous_utility {u : X → ℝ} (hu : Represents u r)
    (hc : Continuous u) {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) :
    (PrefChoice r A).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn hne hc.continuousOn
  exact ⟨x, hx, fun y hy => (hu x y).mpr (hmax hy)⟩

/-- A connected continuous image crosses every weakly bracketed indifference class. -/
theorem indifference_on_connected_image {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (hr : Rational r) (hc : ContinuousPreference r)
    (f : T → X) (hf : Continuous f) (x : X) {a b : T}
    (ha : r (f a) x) (hb : r x (f b)) : ∃ t, Indifferent r (f t) x := by
  by_contra hn
  push Not at hn
  let U := f ⁻¹' StrictlyBetterThan r x
  let V := f ⁻¹' StrictlyWorseThan r x
  have ho := continuousPreference_openStrictContours hc
  have hU : IsOpen U := (ho x).1.preimage hf
  have hV : IsOpen V := (ho x).2.preimage hf
  have ha' : a ∈ U := ⟨ha, fun h => hn a ⟨ha, h⟩⟩
  have hb' : b ∈ V := ⟨hb, fun h => hn b ⟨h, hb⟩⟩
  have hcover : Set.univ ⊆ U ∪ V := by
    intro t _
    rcases hr.1 (f t) x with h | h
    · exact Or.inl ⟨h, fun h' => hn t ⟨h, h'⟩⟩
    · exact Or.inr ⟨h, fun h' => hn t ⟨h', h⟩⟩
  obtain ⟨t, _, htU, htV⟩ := isPreconnected_univ U V hU hV hcover
    ⟨a, Set.mem_univ a, ha'⟩ ⟨b, Set.mem_univ b, hb'⟩
  exact htU.2 htV.1

/-- **Lemma 2.10:** a continuous path between weak preference bounds meets the middle class. -/
theorem lemma_2_10 (hr : Rational r) (hc : ContinuousPreference r)
    (f : UnitSegment → X) (hf : Continuous f) (x : X)
    (h0 : r (f ⟨0, by norm_num⟩) x) (h1 : r x (f ⟨1, by norm_num⟩)) :
    ∃ t, Indifferent r (f t) x := by
  let : PreconnectedSpace UnitSegment := isPreconnected_iff_preconnectedSpace.mp
    (convex_Icc (0 : ℝ) 1).isPreconnected
  exact indifference_on_connected_image hr hc f hf x h0 h1

/-- Section 2.4: monotonicity converts coordinate bounds into the bounds in Lemma 2.10. -/
theorem monotone_path_crossing {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (f : UnitSegment → NonnegativeOrthant k) (hf : Continuous f) (x : NonnegativeOrthant k)
    (h0 : x ≤ f ⟨0, by norm_num⟩) (h1 : f ⟨1, by norm_num⟩ ≤ x) :
    ∃ t, Indifferent r (f t) x :=
  lemma_2_10 hr hc f hf x (hm _ _ h0) (hm _ _ h1)

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/DensePreferenceRanks.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Countable dense ranks for the general continuous-representation theorem

Kreps I, Proposition 2.9, pp. 35-38. The general proof here uses Cantor's
isomorphism theorem on the interior ranks of a countable dense subset. It handles
attained and unattained extrema without assuming monotonicity. Problem 2.14's
particular recursive assignment is a separate source-map obligation.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*}

/-- Every strict numerical gap contains a rank from the chosen subset. -/
def StrictRankSeparator (v : X → ℝ) (D : Set X) : Prop :=
  ∀ x y, v x < v y → ∃ d ∈ D, v x < v d ∧ v d < v y

/-- A dense subset strictly separates represented continuous preferences on a connected space. -/
theorem dense_strictRankSeparator [TopologicalSpace X] [PreconnectedSpace X]
    {r : X → X → Prop} {v : X → ℝ} (hr : Rational r) (hc : ContinuousPreference r)
    (hv : Represents v r) {D : Set X} (hD : Dense D) : StrictRankSeparator v D := by
  intro x y hxy
  obtain ⟨z, hyz, hzx⟩ := exists_strict_between hr hc
    ((strict_iff_utility_lt hv y x).mpr hxy)
  have ho := continuousPreference_openStrictContours hc
  obtain ⟨d, hd, hdx, hyd⟩ := hD.exists_mem_open ((ho x).1.inter (ho y).2) ⟨z, hzx, hyz⟩
  exact ⟨d, hd, (strict_iff_utility_lt hv d x).mp hdx,
    (strict_iff_utility_lt hv y d).mp hyd⟩

/-- Remove any globally best and worst ranks from the chosen countable set. -/
def InteriorRankSet (v : X → ℝ) (D : Set X) : Set ℝ :=
  {a | a ∈ v '' D ∧ (∃ x, v x < a) ∧ ∃ y, a < v y}

/-- Every interior rank is the utility of an actual bundle. -/
theorem interiorRank_witness {v : X → ℝ} {D : Set X} (a : InteriorRankSet v D) :
    ∃ x, v x = a.val := by
  obtain ⟨x, _, hx⟩ := a.property.1
  exact ⟨x, hx⟩

/-- Every strict comparison brackets an interior rank, including near global endpoints. -/
theorem interiorRank_between {v : X → ℝ} {D : Set X} (hs : StrictRankSeparator v D)
    {x y : X} (hxy : v x < v y) :
    ∃ a : InteriorRankSet v D, v x < a.val ∧ a.val < v y := by
  obtain ⟨d, hd, hxd, hdy⟩ := hs x y hxy
  exact ⟨⟨v d, ⟨d, hd, rfl⟩, ⟨x, hxd⟩, ⟨y, hdy⟩⟩, hxd, hdy⟩

/-- The rank set remains countable after excluding endpoints. -/
theorem interiorRankSet_countable {v : X → ℝ} {D : Set X} (hD : D.Countable) :
    (InteriorRankSet v D).Countable :=
  (hD.image v).mono (fun _ h => h.1)

/-- The bounded rational scale used to fill every numerical gap. -/
abbrev RationalUnit : Type := Set.Ioo (0 : ℚ) 1

/-- A nonconstant preference's interior countable ranks have exactly the order type of (0,1) ∩ ℚ. -/
theorem interiorRanks_orderIso {v : X → ℝ} {D : Set X} (hD : D.Countable)
    (hs : StrictRankSeparator v D) (hn : ∃ x y, v x < v y) :
    Nonempty (InteriorRankSet v D ≃o RationalUnit) := by
  let A : Type := InteriorRankSet v D
  let : Countable A := (interiorRankSet_countable hD).to_subtype
  let : Nonempty A := by
    obtain ⟨x, y, hxy⟩ := hn
    obtain ⟨a, _⟩ := interiorRank_between hs hxy
    exact ⟨a⟩
  let : DenselyOrdered A := ⟨by
    intro a b hab
    obtain ⟨x, hx⟩ := interiorRank_witness a
    obtain ⟨y, hy⟩ := interiorRank_witness b
    have hxy : v x < v y := by rw [hx, hy]; exact hab
    obtain ⟨c, hxc, hcy⟩ := interiorRank_between hs hxy
    rw [hx] at hxc
    rw [hy] at hcy
    exact ⟨c, hxc, hcy⟩⟩
  let : NoMinOrder A := ⟨by
    intro a
    obtain ⟨x, hxa⟩ := a.property.2.1
    obtain ⟨y, hy⟩ := interiorRank_witness a
    obtain ⟨b, _, hby⟩ := interiorRank_between hs (hy.symm ▸ hxa)
    rw [hy] at hby
    exact ⟨b, hby⟩⟩
  let : NoMaxOrder A := ⟨by
    intro a
    obtain ⟨y, hay⟩ := a.property.2.2
    obtain ⟨x, hx⟩ := interiorRank_witness a
    obtain ⟨b, hxb, _⟩ := interiorRank_between hs (hx.symm ▸ hay)
    rw [hx] at hxb
    exact ⟨b, hxb⟩⟩
  let : Nonempty RationalUnit := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  exact Order.iso_of_countable_dense A RationalUnit

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/RankCutUtility.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# A bounded utility from dense rational ranks

The construction supporting the general Proposition 2.9 assigns each bundle
the supremum of its lower rational ranks. Adding zero makes every cut nonempty;
the rational scale lies in (0,1), so all cuts are bounded, even at extreme ranks.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*} {v : X → ℝ} {D : Set X}

/-- A countable interior rank's rational value, viewed as a real number. -/
def RationalRankValue (e : InteriorRankSet v D ≃o RationalUnit)
    (a : InteriorRankSet v D) : ℝ := (e a).val

/-- All rational ranks are strictly between zero and one. -/
theorem rationalRankValue_bounds (e : InteriorRankSet v D ≃o RationalUnit)
    (a : InteriorRankSet v D) : 0 < RationalRankValue e a ∧ RationalRankValue e a < 1 := by
  have h := (e a).property
  change 0 < ((e a).val : ℝ) ∧ ((e a).val : ℝ) < 1
  exact_mod_cast h

/-- The real-valued rank scale preserves every strict comparison. -/
theorem rationalRankValue_strictMono (e : InteriorRankSet v D ≃o RationalUnit) :
    StrictMono (RationalRankValue e) := by
  intro a b hab
  have hq : (e a).val < (e b).val := e.strictMono hab
  change ((e a).val : ℝ) < ((e b).val : ℝ)
  exact_mod_cast hq

/-- A lower cut, with zero included to cover a possible worst bundle. -/
def RankCutSet (e : InteriorRankSet v D ≃o RationalUnit) (x : X) : Set ℝ :=
  {t | t = 0 ∨ ∃ a : InteriorRankSet v D, t = RationalRankValue e a ∧ a.val ≤ v x}

/-- Every lower cut contains zero. -/
theorem rankCutSet_nonempty (e : InteriorRankSet v D ≃o RationalUnit) (x : X) :
    (RankCutSet e x).Nonempty := ⟨0, Or.inl rfl⟩

/-- One bounds every lower cut, whether or not a best bundle exists. -/
theorem rankCutSet_bddAbove (e : InteriorRankSet v D ≃o RationalUnit) (x : X) :
    BddAbove (RankCutSet e x) := by
  refine ⟨1, ?_⟩
  intro t ht
  rcases ht with rfl | ⟨a, rfl, _⟩
  · exact zero_le_one
  · exact (rationalRankValue_bounds e a).2.le

/-- The supremum of the lower rational ranks is the new utility scale. -/
noncomputable def RankCutUtility (e : InteriorRankSet v D ≃o RationalUnit) (x : X) : ℝ :=
  sSup (RankCutSet e x)

/-- The completed scale never falls below zero. -/
theorem rankCutUtility_nonneg (e : InteriorRankSet v D ≃o RationalUnit) (x : X) :
    0 ≤ RankCutUtility e x :=
  le_csSup (rankCutSet_bddAbove e x) (Or.inl rfl)

/-- The completed scale never exceeds one. -/
theorem rankCutUtility_le_one (e : InteriorRankSet v D ≃o RationalUnit) (x : X) :
    RankCutUtility e x ≤ 1 := by
  apply csSup_le (rankCutSet_nonempty e x)
  intro t ht
  rcases ht with rfl | ⟨a, rfl, _⟩
  · exact zero_le_one
  · exact (rationalRankValue_bounds e a).2.le

/-- Larger original utility gives a larger lower cut. -/
theorem rankCutUtility_mono (e : InteriorRankSet v D ≃o RationalUnit) {x y : X}
    (hxy : v x ≤ v y) : RankCutUtility e x ≤ RankCutUtility e y := by
  apply csSup_le (rankCutSet_nonempty e x)
  intro t ht
  apply le_csSup (rankCutSet_bddAbove e y)
  rcases ht with h0 | ⟨a, ha, hax⟩
  · exact Or.inl h0
  · exact Or.inr ⟨a, ha, hax.trans hxy⟩

/-- An upper rational rank bounds the completed utility from above. -/
theorem rankCutUtility_upper (e : InteriorRankSet v D ≃o RationalUnit)
    {x : X} {a : InteriorRankSet v D} (hx : v x ≤ a.val) :
    RankCutUtility e x ≤ RationalRankValue e a := by
  apply csSup_le (rankCutSet_nonempty e x)
  intro t ht
  rcases ht with rfl | ⟨b, rfl, hbx⟩
  · exact (rationalRankValue_bounds e a).1.le
  · exact (rationalRankValue_strictMono e).monotone (hbx.trans hx)

/-- A lower rational rank bounds the completed utility from below. -/
theorem rankCutUtility_lower (e : InteriorRankSet v D ≃o RationalUnit)
    {x : X} {a : InteriorRankSet v D} (hx : a.val ≤ v x) :
    RationalRankValue e a ≤ RankCutUtility e x :=
  le_csSup (rankCutSet_bddAbove e x) (Or.inr ⟨a, rfl, hx⟩)

/-- The extension agrees exactly with every prescribed rational rank. -/
theorem rankCutUtility_at_rank (e : InteriorRankSet v D ≃o RationalUnit)
    {x : X} {a : InteriorRankSet v D} (hx : v x = a.val) :
    RankCutUtility e x = RationalRankValue e a :=
  le_antisymm (rankCutUtility_upper e hx.le) (rankCutUtility_lower e hx.ge)

/-- Two interior ranks between distinct preferences force a strict utility inequality. -/
theorem rankCutUtility_strict (e : InteriorRankSet v D ≃o RationalUnit)
    (hs : StrictRankSeparator v D) {x y : X} (hxy : v x < v y) :
    RankCutUtility e x < RankCutUtility e y := by
  obtain ⟨a, hxa, hay⟩ := interiorRank_between hs hxy
  obtain ⟨z, hz⟩ := interiorRank_witness a
  have hzy : v z < v y := by rw [hz]; exact hay
  obtain ⟨b, hzb, hby⟩ := interiorRank_between hs hzy
  have hab : a < b := by
    change a.val < b.val
    rwa [hz] at hzb
  exact (rankCutUtility_upper e hxa.le).trans_lt
    ((rationalRankValue_strictMono e hab).trans_le (rankCutUtility_lower e hby.le))

/-- Completing the rational scale preserves the original preference representation. -/
theorem rankCutUtility_represents (e : InteriorRankSet v D ≃o RationalUnit)
    (hs : StrictRankSeparator v D) {r : X → X → Prop} (hv : Represents v r) :
    Represents (RankCutUtility e) r := by
  intro x y
  constructor
  · intro hxy
    exact rankCutUtility_mono e ((hv x y).mp hxy)
  · intro hxy
    by_contra hn
    have hlt : v x < v y := lt_of_not_ge (fun h => hn ((hv x y).mpr h))
    exact (not_lt_of_ge hxy) (rankCutUtility_strict e hs hlt)

/-- Every rational point strictly between zero and one is attained by the new utility. -/
theorem rankCutUtility_attains_rationals (e : InteriorRankSet v D ≃o RationalUnit)
    (q : RationalUnit) : ∃ x, RankCutUtility e x = (q.val : ℝ) := by
  let a := e.symm q
  obtain ⟨x, hx⟩ := interiorRank_witness a
  refine ⟨x, ?_⟩
  calc
    RankCutUtility e x = RationalRankValue e a := rankCutUtility_at_rank e hx
    _ = (q.val : ℝ) := by simp [RationalRankValue, a]

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/GeneralContinuousRepresentation.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# The general continuous-representation theorem

Kreps I, Proposition 2.9, pp. 35-38. Countable dense ranks and their rational
completion give a continuous utility without any monotonicity assumption.
Open strict contours prove continuity at every bundle, including extreme ranks.
The proof works on any separable connected space and is specialized below to
every finite-dimensional nonnegative orthant, including dimension zero.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop}

/-- A bounded representation attaining all interior rational values has no discontinuous gaps. -/
theorem continuous_of_dense_rational_range {u : X → ℝ} (hu : Represents u r)
    (hc : ContinuousPreference r) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hq : ∀ q : ℚ, 0 < q → q < 1 → ∃ x, u x = (q : ℝ)) : Continuous u := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  have ho := continuousPreference_openStrictContours hc
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change a < u x at hx
    by_cases ha : a < 0
    · exact Filter.mem_of_superset Filter.univ_mem (fun y _ => ha.trans_le (hb y).1)
    · obtain ⟨q, haq, hqx⟩ := exists_rat_btwn hx
      have hq0 : (0 : ℝ) < q := (le_of_not_gt ha).trans_lt haq
      have hq1 : (q : ℝ) < 1 := hqx.trans_le (hb x).2
      obtain ⟨z, hz⟩ := hq q (by exact_mod_cast hq0) (by exact_mod_cast hq1)
      have hxz : Strict r x z := (strict_iff_utility_lt hu x z).mpr (hz.symm ▸ hqx)
      apply Filter.mem_of_superset ((ho z).1.mem_nhds hxz)
      intro y hy
      change a < u y
      have hzy := (strict_iff_utility_lt hu y z).mp hy
      rw [hz] at hzy
      exact haq.trans hzy
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change u x < a at hx
    by_cases ha : 1 < a
    · exact Filter.mem_of_superset Filter.univ_mem (fun y _ => (hb y).2.trans_lt ha)
    · obtain ⟨q, hxq, hqa⟩ := exists_rat_btwn hx
      have hq0 : (0 : ℝ) < q := (hb x).1.trans_lt hxq
      have hq1 : (q : ℝ) < 1 := hqa.trans_le (le_of_not_gt ha)
      obtain ⟨z, hz⟩ := hq q (by exact_mod_cast hq0) (by exact_mod_cast hq1)
      have hzx : Strict r z x := (strict_iff_utility_lt hu z x).mpr (hz.symm ▸ hxq)
      apply Filter.mem_of_superset ((ho z).2.mem_nhds hzx)
      intro y hy
      change u y < a
      have hyz := (strict_iff_utility_lt hu z y).mp hy
      rw [hz] at hyz
      exact hyz.trans hqa

/-- The completed rational-rank representation is continuous, even at its possible endpoints. -/
theorem rankCutUtility_continuous {v : X → ℝ} {D : Set X}
    (e : InteriorRankSet v D ≃o RationalUnit) (hs : StrictRankSeparator v D)
    (hv : Represents v r) (hc : ContinuousPreference r) : Continuous (RankCutUtility e) := by
  apply continuous_of_dense_rational_range (rankCutUtility_represents e hs hv) hc
    (fun x => ⟨rankCutUtility_nonneg e x, rankCutUtility_le_one e x⟩)
  intro q hq0 hq1
  exact rankCutUtility_attains_rationals e ⟨q, hq0, hq1⟩

/-- General Debreu representation on a connected separable domain, with a bounded utility. -/
theorem continuous_represents_of_continuous_connected [PreconnectedSpace X]
    [TopologicalSpace.SeparableSpace X] (hr : Rational r) (hc : ContinuousPreference r) :
    ∃ u : X → ℝ, Represents u r ∧ Continuous u ∧ ∀ x, 0 ≤ u x ∧ u x ≤ 1 := by
  obtain ⟨v, hv⟩ := represents_of_continuous_connected hr hc
  by_cases hn : ∃ x y, v x < v y
  · obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense X
    have hs := dense_strictRankSeparator hr hc hv hd
    obtain ⟨e⟩ := interiorRanks_orderIso hD hs hn
    exact ⟨RankCutUtility e, rankCutUtility_represents e hs hv,
      rankCutUtility_continuous e hs hv hc,
      fun x => ⟨rankCutUtility_nonneg e x, rankCutUtility_le_one e x⟩⟩
  · refine ⟨fun _ => 0, ?_, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    intro x y
    exact iff_of_true ((hv x y).mpr (le_of_not_gt (fun h => hn ⟨x, y, h⟩))) le_rfl

/-- **Proposition 2.9:** the full equivalence, with no monotonicity hypothesis. -/
theorem proposition_2_9 (k : ℕ)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r) :
    ContinuousPreference r ↔
      ∃ u : NonnegativeOrthant k → ℝ, Represents u r ∧ Continuous u := by
  constructor
  · intro hc
    let : PreconnectedSpace (NonnegativeOrthant k) :=
      isPreconnected_iff_preconnectedSpace.mp
        (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)).isPreconnected
    obtain ⟨u, hu, hc', _⟩ := continuous_represents_of_continuous_connected hr hc
    exact ⟨u, hu, hc'⟩
  · rintro ⟨u, hu, hc⟩
    exact proposition_2_9_forward hu hc

/-- The same equivalence using the common-radius metric continuity convention. -/
theorem proposition_2_9_metric (k : ℕ)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r) :
    MetricContinuousPreference r ↔
      ∃ u : NonnegativeOrthant k → ℝ, Represents u r ∧ Continuous u :=
  continuousPreference_iff_metric.symm.trans (proposition_2_9 k hr)

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalBounds.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Every indifference class meets the diagonal

Kreps I, the diagonal construction in Steps 2-3, pp. 37-38. The book brackets
a bundle between the diagonal bundles formed from its minimum and maximum
coordinates. Lemma 2.10 supplies an indifferent diagonal bundle. Positive dimension
is explicit because those coordinate extrema require a nonempty set of goods.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {k : ℕ}

/-- The diagonal bundle with the same nonnegative amount of every commodity. -/
def Diagonal (a : Set.Ici (0 : ℝ)) : NonnegativeOrthant k :=
  ⟨fun _ => a.val, fun _ => a.property⟩

/-- The diagonal parametrization is continuous. -/
theorem diagonal_continuous : Continuous (Diagonal (k := k)) :=
  (continuous_pi fun _ => continuous_subtype_val).subtype_mk _

/-- The smallest coordinate, in the positive-dimensional setting of the construction. -/
noncomputable def MinCoordinate (hk : 0 < k) (x : NonnegativeOrthant k) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ x.val

/-- The largest coordinate. -/
noncomputable def MaxCoordinate (hk : 0 < k) (x : NonnegativeOrthant k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ x.val

/-- A nonnegative bundle has nonnegative minimum coordinate. -/
theorem minCoordinate_nonneg (hk : 0 < k) (x : NonnegativeOrthant k) :
    0 ≤ MinCoordinate hk x := by
  unfold MinCoordinate
  exact Finset.le_inf' _ _ (fun j _ => x.property j)

/-- Each coordinate lies above the minimum. -/
theorem minCoordinate_le (hk : 0 < k) (x : NonnegativeOrthant k) (j : Fin k) :
    MinCoordinate hk x ≤ x.val j := Finset.inf'_le _ (Finset.mem_univ j)

/-- Each coordinate lies below the maximum. -/
theorem le_maxCoordinate (hk : 0 < k) (x : NonnegativeOrthant k) (j : Fin k) :
    x.val j ≤ MaxCoordinate hk x := Finset.le_sup' _ (Finset.mem_univ j)

/-- A nonnegative bundle has nonnegative maximum coordinate. -/
theorem maxCoordinate_nonneg (hk : 0 < k) (x : NonnegativeOrthant k) :
    0 ≤ MaxCoordinate hk x :=
  (x.property ⟨0, hk⟩).trans (le_maxCoordinate hk x ⟨0, hk⟩)

/-- Step 2: every bundle is indifferent to a point on the diagonal. -/
theorem diagonal_indifference_exists (hk : 0 < k)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r) (x : NonnegativeOrthant k) :
    ∃ a : Set.Ici (0 : ℝ), Indifferent r (Diagonal a) x := by
  let lo := MinCoordinate hk x
  let hi := MaxCoordinate hk x
  have hlo : 0 ≤ lo := minCoordinate_nonneg hk x
  have hhi : 0 ≤ hi := maxCoordinate_nonneg hk x
  let f (t : UnitSegment) : NonnegativeOrthant k :=
    ⟨fun _ => t.val * lo + (1 - t.val) * hi,
      fun _ => add_nonneg (mul_nonneg t.property.1 hlo)
        (mul_nonneg (sub_nonneg.mpr t.property.2) hhi)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  have h0 : r (f ⟨0, by norm_num⟩) x := by
    apply hm
    intro j
    simpa [f] using le_maxCoordinate hk x j
  have h1 : r x (f ⟨1, by norm_num⟩) := by
    apply hm
    intro j
    simpa [f] using minCoordinate_le hk x j
  obtain ⟨t, ht⟩ := lemma_2_10 hr hc f hf x h0 h1
  exact ⟨⟨t.val * lo + (1 - t.val) * hi,
    add_nonneg (mul_nonneg t.property.1 hlo)
      (mul_nonneg (sub_nonneg.mpr t.property.2) hhi)⟩, ht⟩

/-- Step 3: the diagonal's numerical coordinate represents its preference order. -/
theorem diagonal_weak_iff
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hm : MonotonePreference r) (hs : StrictAllIncreasePreference r)
    (a b : Set.Ici (0 : ℝ)) : r (Diagonal a) (Diagonal b) ↔ b.val ≤ a.val := by
  constructor
  · intro hab
    by_contra hnot
    exact (hs (Diagonal b) (Diagonal a) (fun _ => lt_of_not_ge hnot)).2 hab
  · intro hba
    exact hm _ _ (fun _ => hba)

/-- Equal diagonal ranks mean equal coordinates, including the boundary at zero. -/
theorem diagonal_indifferent_iff
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hm : MonotonePreference r) (hs : StrictAllIncreasePreference r)
    (a b : Set.Ici (0 : ℝ)) : Indifferent r (Diagonal a) (Diagonal b) ↔ a = b := by
  change (r (Diagonal a) (Diagonal b) ∧ r (Diagonal b) (Diagonal a)) ↔ a = b
  rw [diagonal_weak_iff hm hs, diagonal_weak_iff hm hs]
  exact ⟨fun h => Subtype.ext (le_antisymm h.2 h.1), fun h => by cases h; exact ⟨le_rfl, le_rfl⟩⟩

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalRepresentation.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# The diagonal continuous representation

Kreps I, Steps 3-5 of the construction on pp. 37-38. Each bundle has a unique
indifferent diagonal coordinate. That coordinate represents the preference and
is continuous. The continuity proof uses open strict contours and the exact
nonnegative range, including its zero endpoint. The extra monotonicity assumptions
remain explicit; this module does not claim the general converse of Proposition 2.9.
-/

namespace Kreps.ProducerConsumerSurplus.PreferenceProperties

variable {k : ℕ} {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}

/-- Step 4: two indifferent diagonal representatives of a bundle have the same coordinate. -/
theorem diagonal_indifference_unique (hr : Rational r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) {x : NonnegativeOrthant k}
    {a b : Set.Ici (0 : ℝ)} (ha : Indifferent r (Diagonal a) x)
    (hb : Indifferent r (Diagonal b) x) : a = b := by
  apply (diagonal_indifferent_iff hm hs a b).mp
  exact ⟨hr.2 _ x _ ha.1 hb.2, hr.2 _ x _ hb.1 ha.2⟩

/-- The existence and uniqueness needed to define the diagonal utility. -/
theorem diagonal_indifference_existsUnique (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) (x : NonnegativeOrthant k) :
    ∃! a : Set.Ici (0 : ℝ), Indifferent r (Diagonal a) x := by
  obtain ⟨a, ha⟩ := diagonal_indifference_exists hk hr hc hm x
  exact ⟨a, ha, fun b hb => diagonal_indifference_unique hr hm hs hb ha⟩

/-- Select the diagonal coordinate; the uniqueness theorem makes it canonical under strictness. -/
noncomputable def DiagonalCoordinate (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (x : NonnegativeOrthant k) : Set.Ici (0 : ℝ) :=
  Classical.choose (diagonal_indifference_exists hk hr hc hm x)

/-- The selected coordinate has precisely the required indifference property. -/
theorem diagonalCoordinate_spec (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r) (x : NonnegativeOrthant k) :
    Indifferent r (Diagonal (DiagonalCoordinate hk hr hc hm x)) x :=
  Classical.choose_spec (diagonal_indifference_exists hk hr hc hm x)

/-- Step 4's real-valued utility: the location of the indifferent diagonal bundle. -/
noncomputable def DiagonalUtility (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (x : NonnegativeOrthant k) : ℝ := (DiagonalCoordinate hk hr hc hm x).val

/-- The diagonal scale is nonnegative even when some goods have zero consumption. -/
theorem diagonalUtility_nonneg (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r) (x : NonnegativeOrthant k) :
    0 ≤ DiagonalUtility hk hr hc hm x := (DiagonalCoordinate hk hr hc hm x).property

/-- Step 5's ordinal representation assertion. -/
theorem diagonalUtility_represents (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) : Represents (DiagonalUtility hk hr hc hm) r := by
  intro x y
  have hx := diagonalCoordinate_spec hk hr hc hm x
  have hy := diagonalCoordinate_spec hk hr hc hm y
  constructor
  · intro hxy
    have hdiag := hr.2 _ x _ hx.1 (hr.2 x y _ hxy hy.2)
    exact (diagonal_weak_iff hm hs _ _).mp hdiag
  · intro hxy
    have hdiag := (diagonal_weak_iff hm hs
      (DiagonalCoordinate hk hr hc hm x) (DiagonalCoordinate hk hr hc hm y)).mpr hxy
    exact hr.2 x _ y hx.2 (hr.2 _ _ y hdiag hy.1)

/-- On the diagonal itself, utility is exactly the common commodity quantity. -/
theorem diagonalUtility_diagonal (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) (a : Set.Ici (0 : ℝ)) :
    DiagonalUtility hk hr hc hm (Diagonal a) = a.val := by
  have he := (diagonal_indifferent_iff hm hs _ a).mp
    (diagonalCoordinate_spec hk hr hc hm (Diagonal a))
  exact congrArg Subtype.val he

/-- An exact nonnegative utility range converts continuous strict contours into continuity. -/
theorem continuous_of_full_nonnegative_range {X : Type*} [TopologicalSpace X]
    {r : X → X → Prop} {u : X → ℝ} (hu : Represents u r)
    (hc : ContinuousPreference r) (hn : ∀ x, 0 ≤ u x)
    (hfull : ∀ a : ℝ, 0 ≤ a → ∃ x, u x = a) : Continuous u := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  have ho := continuousPreference_openStrictContours hc
  by_cases ha : 0 ≤ a
  · obtain ⟨z, hz⟩ := hfull a ha
    have hgt : u ⁻¹' Set.Ioi a = StrictlyBetterThan r z := by
      ext x
      change a < u x ↔ Strict r x z
      rw [strict_iff_utility_lt hu, hz]
    have hlt : u ⁻¹' Set.Iio a = StrictlyWorseThan r z := by
      ext x
      change u x < a ↔ Strict r z x
      rw [strict_iff_utility_lt hu, hz]
    exact ⟨hgt ▸ (ho z).1, hlt ▸ (ho z).2⟩
  · have hgt : u ⁻¹' Set.Ioi a = Set.univ := by
      ext x
      change (a < u x) ↔ True
      exact iff_true_intro (lt_of_lt_of_le (lt_of_not_ge ha) (hn x))
    have hlt : u ⁻¹' Set.Iio a = ∅ := by
      ext x
      change (u x < a) ↔ False
      exact iff_false_intro (not_lt_of_ge ((le_of_lt (lt_of_not_ge ha)).trans (hn x)))
    exact ⟨hgt ▸ isOpen_univ, hlt ▸ isOpen_empty⟩

/-- Step 5's continuity assertion, including the zero endpoint of the diagonal. -/
theorem diagonalUtility_continuous (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) : Continuous (DiagonalUtility hk hr hc hm) := by
  apply continuous_of_full_nonnegative_range (diagonalUtility_represents hk hr hc hm hs) hc
    (diagonalUtility_nonneg hk hr hc hm)
  intro a ha
  exact ⟨Diagonal ⟨a, ha⟩, diagonalUtility_diagonal hk hr hc hm hs ⟨a, ha⟩⟩

/-- **Proposition 2.9 with the extra assumptions**, proved by all five diagonal steps. -/
theorem proposition_2_9_monotone (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) :
    ∃ u : NonnegativeOrthant k → ℝ, Represents u r ∧ Continuous u :=
  ⟨DiagonalUtility hk hr hc hm, diagonalUtility_represents hk hr hc hm hs,
    diagonalUtility_continuous hk hr hc hm hs⟩

/-- Footnote 6, p. 36: weak monotonicity follows from the other assumptions. -/
theorem continuous_representation_strictAllIncrease (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hs : StrictAllIncreasePreference r) :
    ∃ u : NonnegativeOrthant k → ℝ, Represents u r ∧ Continuous u :=
  proposition_2_9_monotone hk hr hc (continuous_strictAllIncrease_monotone hr hc hs) hs

end Kreps.ProducerConsumerSurplus.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UtilityRepresentation.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Preference and utility

MWG, Section 3.C, pp. 46-50, and Exercises 3.C.1-3.C.4 (p. 96).

* Definition 3.C.1 (sequential continuity on `X`) is equivalent, for rational preferences,
  to Kreps's continuity (an open strict-preference graph on `X`); continuity implies closed
  contour sets (p. 47), and Exercise 3.C.3 is the converse for rational preferences. Without
  rationality Exercise 3.C.3 is false (`exercise_3_C_3_needs_rationality`).
* Example 3.C.1 and Exercise 3.C.1: the lexicographic order on `ℝ²_+` is complete,
  transitive, strongly monotone and strictly convex, has no utility representation (through
  Kreps's Problem 1.10) and is not continuous.
* Proposition 3.C.1: on `ℝ^L_+` (and on every convex consumption set) a continuous rational
  preference has a continuous utility representation (Kreps's Proposition 2.9, Debreu's
  theorem); with monotonicity, the book's own construction `u(x) = α(x)`, `α(x)e ∼ x`
  (Kreps's diagonal utility). The general (disconnected) `X` is open.
* Exercise 3.C.2 and the remarks on p. 49-50: transformations, discontinuous
  representations, Leontief preferences have no utility differentiable on `ℝ²_{++}`,
  monotonicity and (strict) convexity correspond to increasing and (strictly) quasiconcave
  utilities, and a convex preference with no concave utility. Exercise 3.C.4.
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties
  Filter Topology

variable {L : ℕ}

/-- A rational relation on `X` is reflexive on `X`. -/
theorem RationalOn.refl {X : Set (Fin L → ℝ)} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn X r) {x : Fin L → ℝ} (hx : x ∈ X) : r x x :=
  (hr.1 x hx x hx).elim id id

/-- For a complete relation, `¬ x ≿ y` means `y ≻ x`. -/
theorem RationalOn.strict_of_not {X : Set (Fin L → ℝ)} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn X r) {x y : Fin L → ℝ} (hx : x ∈ X) (hy : y ∈ X) (h : ¬ r x y) :
    Strict r y x :=
  ⟨(hr.1 x hx y hy).resolve_left h, h⟩

/-- **Definition 3.C.1** (MWG, p. 46). For a rational preference relation, MWG's sequential
continuity on `X` is Kreps's continuity: the strict-preference graph is open in `X × X`. -/
theorem prefContinuous_iff_continuousPreference {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hr : RationalOn X r) :
    PrefContinuous X r ↔ ContinuousPreference (restrictPref X r) := by
  have hr' := (rationalOn_iff_rational X r).mp hr
  constructor
  · intro hc
    apply (proposition_1_14a hr').mpr
    intro u x y hu
    have hu' : Tendsto (fun n => (u n : Fin L → ℝ)) atTop (𝓝 (x : Fin L → ℝ)) :=
      (continuous_subtype_val.tendsto x).comp hu
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · exact hc (fun n => u n) (fun _ => y) x y (fun n => (u n).2) (fun _ => y.2) x.2 y.2 hn hu'
        tendsto_const_nhds
    · exact hc (fun _ => y) (fun n => u n) y x (fun _ => y.2) (fun n => (u n).2) y.2 x.2 hn
        tendsto_const_nhds hu'
  · intro hc xs ys x y hxs hys hx hy hn hxt hyt
    by_contra hxy
    have hstrict : Strict (restrictPref X r) ⟨y, hy⟩ ⟨x, hx⟩ := hr.strict_of_not hx hy hxy
    have hpair : Tendsto (fun n => ((⟨ys n, hys n⟩ : X), (⟨xs n, hxs n⟩ : X))) atTop
        (𝓝 ((⟨y, hy⟩ : X), (⟨x, hx⟩ : X))) := by
      refine Tendsto.prodMk_nhds ?_ ?_
      · exact tendsto_subtype_rng.mpr hyt
      · exact tendsto_subtype_rng.mpr hxt
    obtain ⟨n, hnn⟩ := (hpair.eventually (hc.mem_nhds hstrict)).exists
    exact hnn.2 (hn n)

/-- **Section 3.C** (MWG, p. 47). If `≿` is continuous on a closed consumption set `X`, its
upper and lower contour sets are closed. -/
theorem PrefContinuous.isClosed_contours {X : Set (Fin L → ℝ)} (hX : IsClosed X)
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hc : PrefContinuous X r) {x : Fin L → ℝ}
    (hx : x ∈ X) : IsClosed (upperContour X r x) ∧ IsClosed (lowerContour X r x) := by
  constructor
  · apply isSeqClosed_iff_isClosed.mp
    intro u y hu hut
    have hy : y ∈ X := hX.mem_of_tendsto hut (Eventually.of_forall fun n => (hu n).1)
    exact ⟨hy, hc u (fun _ => x) y x (fun n => (hu n).1) (fun _ => hx) hy hx
      (fun n => (hu n).2) hut tendsto_const_nhds⟩
  · apply isSeqClosed_iff_isClosed.mp
    intro u y hu hut
    have hy : y ∈ X := hX.mem_of_tendsto hut (Eventually.of_forall fun n => (hu n).1)
    exact ⟨hy, hc (fun _ => x) u x y (fun _ => hx) (fun n => (hu n).1) hx hy
      (fun n => (hu n).2) tendsto_const_nhds hut⟩

/-- **Exercise 3.C.3** (MWG, p. 96). If `≿` is rational on `X` and all its upper and lower
contour sets are closed, then `≿` is continuous in the sense of Definition 3.C.1. -/
theorem exercise_3_C_3 {X : Set (Fin L → ℝ)} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn X r)
    (hcl : ∀ x ∈ X, IsClosed (upperContour X r x) ∧ IsClosed (lowerContour X r x)) :
    PrefContinuous X r := by
  rw [prefContinuous_iff_continuousPreference hr,
    proposition_1_14c ((rationalOn_iff_rational X r).mp hr)]
  intro x
  constructor
  · have h := (hcl x x.2).2.preimage (continuous_subtype_val (p := (· ∈ X)))
    convert h using 1
    ext y
    exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩
  · have h := (hcl x x.2).1.preimage (continuous_subtype_val (p := (· ∈ X)))
    convert h using 1
    ext y
    exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩

/-- The relation of `exercise_3_C_3_needs_rationality`: only the bundles `1/(n+1)` (in `ℝ¹`)
are related, each to itself. -/
def exercise_3_C_3_relation (x y : Fin 1 → ℝ) : Prop :=
  ∃ n : ℕ, x = (fun _ => 1 / ((n : ℝ) + 1)) ∧ y = fun _ => 1 / ((n : ℝ) + 1)

/-- **Exercise 3.C.3** (MWG, p. 96) needs rationality: a relation on `ℝ¹_+` whose upper and
lower contour sets are all closed (singletons or empty) but which is not continuous. -/
theorem exercise_3_C_3_needs_rationality :
    (∀ x ∈ nonnegOrthant 1, IsClosed (upperContour (nonnegOrthant 1) exercise_3_C_3_relation x)
      ∧ IsClosed (lowerContour (nonnegOrthant 1) exercise_3_C_3_relation x)) ∧
      ¬ PrefContinuous (nonnegOrthant 1) exercise_3_C_3_relation := by
  have hsub : ∀ x, upperContour (nonnegOrthant 1) exercise_3_C_3_relation x ⊆ {x} ∧
      lowerContour (nonnegOrthant 1) exercise_3_C_3_relation x ⊆ {x} := by
    intro x
    constructor
    · rintro y ⟨-, n, hy, hx⟩
      rw [Set.mem_singleton_iff, hy, hx]
    · rintro y ⟨-, n, hx, hy⟩
      rw [Set.mem_singleton_iff, hy, hx]
  refine ⟨fun x _ => ⟨(Set.subsingleton_singleton.anti (hsub x).1).isClosed,
    (Set.subsingleton_singleton.anti (hsub x).2).isClosed⟩, fun hc => ?_⟩
  have hmem : ∀ n : ℕ, (fun _ => 1 / ((n : ℝ) + 1) : Fin 1 → ℝ) ∈ nonnegOrthant 1 :=
    fun n _ => by positivity
  have hlim : Tendsto (fun n : ℕ => (fun _ => 1 / ((n : ℝ) + 1) : Fin 1 → ℝ)) atTop
      (𝓝 (0 : Fin 1 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro _
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn, -⟩ := hc _ _ 0 0 hmem hmem (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n => ⟨n, rfl, rfl⟩) hlim hlim
  have := congrFun hn 0
  simp only [Pi.zero_apply] at this
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- **Exercise 3.C.2** (MWG, p. 96). If a utility function continuous on `X` represents `≿`
on `X`, then `≿` is continuous on `X`. -/
theorem exercise_3_C_2 {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r)
    (hcont : ContinuousOn u X) : PrefContinuous X r := by
  intro xs ys x y hxs hys hx hy hn hxt hyt
  have hx' : Tendsto (fun n => u (xs n)) atTop (𝓝 (u x)) :=
    (hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxt, Eventually.of_forall hxs⟩)
  have hy' : Tendsto (fun n => u (ys n)) atTop (𝓝 (u y)) :=
    (hcont y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hyt, Eventually.of_forall hys⟩)
  exact (hu x hx y hy).mpr
    (le_of_tendsto_of_tendsto' hy' hx' fun n => (hu (xs n) (hxs n) (ys n) (hys n)).mp (hn n))

/-- **Example 3.C.1** (MWG, p. 46). The lexicographic preference relation on `ℝ²`:
`x ≿ y` iff `x₁ > y₁`, or `x₁ = y₁` and `x₂ ≥ y₂`. -/
def lexPref (x y : Fin 2 → ℝ) : Prop := y 0 < x 0 ∨ (x 0 = y 0 ∧ y 1 ≤ x 1)

/-- **Exercise 3.C.1** (MWG, pp. 46, 96). The lexicographic ordering is complete and
transitive. -/
theorem exercise_3_C_1_rational : RationalOn (nonnegOrthant 2) lexPref := by
  refine ⟨fun x _ y _ => ?_, fun x _ y _ z _ hxy hyz => ?_⟩
  · rcases lt_trichotomy (x 0) (y 0) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (y 1) (x 1) with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)
  · rcases hxy with h1 | ⟨h1, h1'⟩ <;> rcases hyz with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · left; linarith
    · left; linarith
    · exact Or.inr ⟨h1.trans h2, h2'.trans h1'⟩

/-- **Exercise 3.C.1** (MWG, p. 96). The lexicographic ordering is strongly monotone. -/
theorem exercise_3_C_1_stronglyMonotone : PrefStronglyMonotone (nonnegOrthant 2) lexPref := by
  intro x _ y _ hxy hne
  rcases (hxy 0).lt_or_eq with h0 | h0
  · exact ⟨Or.inl h0, fun h => by rcases h with h | ⟨h, -⟩ <;> linarith⟩
  · have h1 : x 1 < y 1 := by
      rcases (hxy 1).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hne
        funext l
        fin_cases l
        · exact h0.symm
        · exact h1.symm
    exact ⟨Or.inr ⟨h0.symm, h1.le⟩, fun h => by rcases h with h | ⟨-, h⟩ <;> linarith⟩

/-- **Exercise 3.C.1** (MWG, p. 96). The lexicographic ordering is strictly convex. -/
theorem exercise_3_C_1_strictlyConvex : PrefStrictlyConvex (nonnegOrthant 2) lexPref := by
  intro x _ y _ z _ hyx hzx hyz α h0 h1
  simp only [Strict, lexPref, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyx hzx ⊢
  have h1' : 0 < 1 - α := by linarith
  rcases hyx with hy | ⟨hy, hy'⟩
  · have : x 0 < α * y 0 + (1 - α) * z 0 := by
      rcases hzx with hz | ⟨hz, -⟩ <;> nlinarith
    exact ⟨Or.inl this, fun h => by rcases h with h | ⟨h, -⟩ <;> linarith⟩
  · rcases hzx with hz | ⟨hz, hz'⟩
    · have : x 0 < α * y 0 + (1 - α) * z 0 := by nlinarith
      exact ⟨Or.inl this, fun h => by rcases h with h | ⟨h, -⟩ <;> linarith⟩
    · have hne : y 1 ≠ z 1 := by
        intro h
        apply hyz
        funext l
        fin_cases l
        · simp only [Fin.zero_eta, Fin.isValue]; linarith
        · exact h
      have hlt : x 1 < α * y 1 + (1 - α) * z 1 := by
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      have heq : α * y 0 + (1 - α) * z 0 = x 0 := by rw [hy, hz]; ring
      exact ⟨Or.inr ⟨heq, hlt.le⟩, fun h => by rcases h with h | ⟨-, h⟩ <;> linarith⟩

/-- **Example 3.C.1** (MWG, p. 46). No utility function represents the lexicographic ordering
on `ℝ²_+`. The book's small-type argument (a rational between `u(x₁, 1)` and `u(x₁, 2)` for
each `x₁` injects an uncountable set into `ℚ`) is Kreps's Problem 1.10, which we apply to the
restriction to the unit square. -/
theorem example_3_C_1_not_representable :
    ¬ ∃ u : (Fin 2 → ℝ) → ℝ, RepresentsOn (nonnegOrthant 2) u lexPref := by
  rintro ⟨u, hu⟩
  apply lexicographic_not_representable
  refine ⟨fun p => u ![p.1.val, p.2.val], fun p q => ?_⟩
  have hp : ![p.1.val, p.2.val] ∈ nonnegOrthant 2 := by
    intro l
    fin_cases l
    · exact p.1.2.1
    · exact p.2.2.1
  have hq : ![q.1.val, q.2.val] ∈ nonnegOrthant 2 := by
    intro l
    fin_cases l
    · exact q.1.2.1
    · exact q.2.2.1
  rw [← hu _ hp _ hq]
  simp only [LexicographicPreference, lexPref, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩

/-- **Example 3.C.1 continued** (MWG, p. 47). Lexicographic preferences are not continuous:
`xⁿ = (1/n, 0) ≻ yⁿ = (0, 1)` for every `n`, but `(0, 1) ≻ (0, 0)` in the limit. -/
theorem example_3_C_1_not_continuous : ¬ PrefContinuous (nonnegOrthant 2) lexPref := by
  intro hc
  have hxs : ∀ n : ℕ, (![1 / ((n : ℝ) + 1), 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro n l
    fin_cases l
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      positivity
    · simp
  have hy : (![0, 1] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro l
    fin_cases l <;> norm_num
  have h0 : (![0, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro l
    fin_cases l <;> norm_num
  have hlim : Tendsto (fun n : ℕ => (![1 / ((n : ℝ) + 1), 0] : Fin 2 → ℝ)) atTop
      (𝓝 ![0, 0]) := by
    rw [tendsto_pi_nhds]
    intro l
    fin_cases l
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simp
  have := hc _ (fun _ => ![0, 1]) _ _ hxs (fun _ => hy) h0 hy
    (fun n => Or.inl (by simp only [Matrix.cons_val_zero]; positivity)) hlim tendsto_const_nhds
  rcases this with h | ⟨-, h⟩ <;> norm_num at h

/-- The ambient extension of a utility on Kreps's orthant subtype, constant along `x ↦ x ⊔ 0`. -/
noncomputable def extendOrthant (v :
  Kreps.ProducerConsumerSurplus.PreferenceProperties.NonnegativeOrthant L → ℝ)
    (x : Fin L → ℝ) : ℝ := v ⟨x ⊔ 0, le_sup_right⟩

/-- On `ℝ^L_+` the extension agrees with the subtype utility. -/
theorem extendOrthant_apply (v :
  Kreps.ProducerConsumerSurplus.PreferenceProperties.NonnegativeOrthant L → ℝ)
    {x : Fin L → ℝ} (hx : x ∈ nonnegOrthant L) : extendOrthant v x = v ⟨x, hx⟩ := by
  unfold extendOrthant
  congr
  exact sup_eq_left.mpr hx

/-- The extension of a continuous subtype utility is continuous on all of `ℝ^L`. -/
theorem extendOrthant_continuous {v :
  Kreps.ProducerConsumerSurplus.PreferenceProperties.NonnegativeOrthant L → ℝ}
    (hv : Continuous v) : Continuous (extendOrthant v) :=
  hv.comp ((continuous_pi fun l => (continuous_apply l).max continuous_const).subtype_mk _)

/-- A representation on Kreps's orthant subtype extends to a representation on `ℝ^L_+`. -/
theorem representsOn_extendOrthant {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    {v : Kreps.ProducerConsumerSurplus.PreferenceProperties.NonnegativeOrthant L → ℝ}
    (hv : Represents v (restrictPref (nonnegOrthant L) r)) :
    RepresentsOn (nonnegOrthant L) (extendOrthant v) r := by
  intro x hx y hy
  rw [extendOrthant_apply v hx, extendOrthant_apply v hy]
  exact hv ⟨x, hx⟩ ⟨y, hy⟩

/-- **Proposition 3.C.1** (MWG, p. 47) on `X = ℝ^L_+`. A continuous rational preference relation
has a continuous utility representation (Debreu's theorem; Kreps's Proposition 2.9, no
monotonicity needed). The utility is continuous on all of `ℝ^L`. -/
theorem proposition_3_C_1 {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn (nonnegOrthant L) r) (hc : PrefContinuous (nonnegOrthant L) r) :
    ∃ u : (Fin L → ℝ) → ℝ, Continuous u ∧ RepresentsOn (nonnegOrthant L) u r := by
  have hr' := (rationalOn_iff_rational _ r).mp hr
  have hc' := (prefContinuous_iff_continuousPreference hr).mp hc
  obtain ⟨v, hv, hvc⟩ := (proposition_2_9 L hr').mp hc'
  exact ⟨extendOrthant v, extendOrthant_continuous hvc, representsOn_extendOrthant hv⟩

/-- **Proposition 3.C.1** (MWG, p. 47) on any convex consumption set `X` (connected and
separable, as Kreps's general Debreu theorem requires): a continuous rational `≿` on `X` has a
utility representation continuous on `X`. -/
theorem proposition_3_C_1_convex {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hr : RationalOn X r) (hc : PrefContinuous X r) :
    ∃ u : (Fin L → ℝ) → ℝ, ContinuousOn u X ∧ RepresentsOn X u r := by
  classical
  have hr' := (rationalOn_iff_rational X r).mp hr
  have hc' := (prefContinuous_iff_continuousPreference hr).mp hc
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hX.isPreconnected
  obtain ⟨v, hv, hvc, -⟩ := continuous_represents_of_continuous_connected hr' hc'
  refine ⟨fun x => if h : x ∈ X then v ⟨x, h⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hvc using 1
    funext x
    simp [x.2]
  · intro x hx y hy
    simp only [hx, hy, ↓reduceDIte]
    exact hv ⟨x, hx⟩ ⟨y, hy⟩

/-- **Proposition 3.C.1, the book's proof** (MWG, pp. 47-49). For a continuous, rational and
monotone `≿` on `ℝ^L_+` (`L ≥ 1`), the diagonal utility `u(x) = α(x)`, where `α(x) ≥ 0` and
`α(x)e ∼ x`, is a continuous representation. Kreps's diagonal construction (Steps 2-5, pp.
37-38) carries out exactly the book's argument. -/
theorem proposition_3_C_1_monotone (hL : 0 < L) {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn (nonnegOrthant L) r) (hc : PrefContinuous (nonnegOrthant L) r)
    (hm : PrefMonotone (nonnegOrthant L) r) :
    ∃ u : (Fin L → ℝ) → ℝ, Continuous u ∧ RepresentsOn (nonnegOrthant L) u r ∧
      ∀ x ∈ nonnegOrthant L, 0 ≤ u x ∧ Indifferent r (fun _ => u x) x := by
  have hr' := (rationalOn_iff_rational _ r).mp hr
  have hc' := (prefContinuous_iff_continuousPreference hr).mp hc
  have hs : StrictAllIncreasePreference (restrictPref (nonnegOrthant L) r) :=
    fun x y hxy => hm y.1 y.2 x.1 x.2 hxy
  have hw := continuous_strictAllIncrease_monotone hr' hc' hs
  refine ⟨extendOrthant (DiagonalUtility hL hr' hc' hw),
    extendOrthant_continuous (diagonalUtility_continuous hL hr' hc' hw hs),
    representsOn_extendOrthant (diagonalUtility_represents hL hr' hc' hw hs), ?_⟩
  intro x hx
  rw [extendOrthant_apply _ hx]
  exact ⟨diagonalUtility_nonneg hL hr' hc' hw ⟨x, hx⟩,
    diagonalCoordinate_spec hL hr' hc' hw ⟨x, hx⟩⟩

/-- **Section 3.C** (MWG, p. 49). Any strictly increasing transformation `f ∘ u` of a utility
function representing `≿` also represents `≿`. -/
theorem representsOn_comp_strictMono {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) {f : ℝ → ℝ}
    (hf : StrictMono f) : RepresentsOn X (f ∘ u) r := by
  intro x hx y hy
  rw [hu x hx y hy, Function.comp_apply, Function.comp_apply, hf.le_iff_le]

/-- The strictly increasing but discontinuous transformation `t ↦ t + [t > 1]`. -/
noncomputable def jumpTransform (t : ℝ) : ℝ := t + if 1 < t then 1 else 0

/-- **Section 3.C** (MWG, p. 49). Not every utility representing a continuous `≿` is
continuous: on `ℝ¹_+`, `u(x) = x` and its discontinuous strictly increasing transformation
`x + [x > 1]` both represent the same continuous preference. -/
theorem discontinuous_representation :
    RepresentsOn (nonnegOrthant 1) (fun x => x 0) (utilityPref fun x => x 0) ∧
      RepresentsOn (nonnegOrthant 1) (jumpTransform ∘ fun x => x 0)
        (utilityPref fun x => x 0) ∧
      ¬ Continuous (jumpTransform ∘ fun x : Fin 1 → ℝ => x 0) := by
  have hmono : StrictMono jumpTransform := by
    intro a b hab
    unfold jumpTransform
    split_ifs <;> linarith
  refine ⟨representsOn_utilityPref _ _, representsOn_comp_strictMono
    (representsOn_utilityPref _ _) hmono, fun hcont => ?_⟩
  have hcont' : Continuous jumpTransform := by
    have : jumpTransform = (jumpTransform ∘ fun x : Fin 1 → ℝ => x 0) ∘ fun t => fun _ => t := by
      funext t
      rfl
    rw [this]
    exact hcont.comp (continuous_pi fun _ => continuous_id :
      Continuous fun t : ℝ => (fun _ : Fin 1 => t))
  have hlim : Tendsto jumpTransform (𝓝[>] 1) (𝓝 (jumpTransform 1)) :=
    hcont'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto jumpTransform (𝓝[>] 1) (𝓝 (1 + 1)) := by
    have : Tendsto (fun t : ℝ => t + 1) (𝓝[>] 1) (𝓝 (1 + 1)) :=
      ((continuous_id.add continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [jumpTransform, Set.mem_Ioi.mp ht]
  have := tendsto_nhds_unique hlim hlim2
  simp [jumpTransform] at this

/-- **Section 3.C** (MWG, p. 49). Monotonicity makes every representing utility increasing:
`u(x) > u(y)` whenever `x ≫ y`. -/
theorem utility_strict_of_monotone {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r)
    (hm : PrefMonotone X r) {x y : Fin L → ℝ} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : ∀ l, y l < x l) : u y < u x :=
  (hu.strict_iff hx hy).mp (hm y hy x hx hxy)

/-- **Section 3.C** (MWG, p. 49). On a convex consumption set, `≿` is convex iff any utility
representing it is quasiconcave. -/
theorem prefConvex_iff_quasiconcaveOn {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) :
    PrefConvex X r ↔ QuasiconcaveOn ℝ X u := by
  rw [prefConvex_iff_of_convex hX, definition_M_C_3 hX]
  constructor
  · intro h t x hx x' hx' htx htx' α h0 h1
    rcases le_total (u x) (u x') with hle | hle
    · have := h x hx x hx x' hx' ((hu x hx x hx).mpr le_rfl) ((hu x' hx' x hx).mpr hle) α h0 h1
      exact htx.trans ((hu _ (hX hx hx' h0
        (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)) x hx).mp this)
    · have := h x' hx' x hx x' hx' ((hu x hx x' hx').mpr hle) ((hu x' hx' x' hx').mpr le_rfl)
        α h0 h1
      exact htx'.trans ((hu _ (hX hx hx' h0
        (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)) x' hx').mp this)
  · intro h x hx y hy z hz hyx hzx α h0 h1
    exact (hu _ (hX hy hz h0 (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)) x hx).mpr
      (h (u x) y hy z hz ((hu y hy x hx).mp hyx) ((hu z hz x hx).mp hzx) α h0 h1)

/-- **Section 3.C** (MWG, p. 49). On a convex consumption set, `≿` is strictly convex iff any
utility representing it is strictly quasiconcave. -/
theorem prefStrictlyConvex_iff_strictlyQuasiconcaveOn {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) :
    PrefStrictlyConvex X r ↔ StrictlyQuasiconcaveOn X u := by
  constructor
  · intro h
    refine ⟨hX, fun x hx x' hx' hne α h0 h1 t ht ht' => ?_⟩
    have hmem := hX hx hx' h0.le (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)
    rcases le_total (u x) (u x') with hle | hle
    · have := h x hx x hx x' hx' ((hu x hx x hx).mpr le_rfl) ((hu x' hx' x hx).mpr hle) hne α
        h0 h1
      exact ht.trans_lt ((hu.strict_iff hmem hx).mp this)
    · have := h x' hx' x hx x' hx' ((hu x hx x' hx').mpr hle) ((hu x' hx' x' hx').mpr le_rfl)
        hne α h0 h1
      exact ht'.trans_lt ((hu.strict_iff hmem hx').mp this)
  · rintro ⟨-, h⟩ x hx y hy z hz hyx hzx hne α h0 h1
    exact (hu.strict_iff (hX hy hz h0.le (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)) hx).mpr
      (h y hy z hz hne α h0 h1 (u x) ((hu y hy x hx).mp hyx) ((hu z hz x hx).mp hzx))

/-- The utility `g(x) = min(x, 1) + max(x - 2, 0)`, flat on `[1, 2]`. -/
noncomputable def flatUtility (x : Fin 1 → ℝ) : ℝ := min (x 0) 1 + max (x 0 - 2) 0

/-- **Section 3.C** (MWG, p. 50). A convex preference relation may have no concave utility
representation at all: the preference on `ℝ¹_+` represented by `min(x, 1) + max(x - 2, 0)`
(indifferent on `[1, 2]`, increasing elsewhere) is convex, but no utility representing it is
concave on `ℝ¹_+`. -/
theorem convex_pref_no_concave_utility :
    PrefConvex (nonnegOrthant 1) (utilityPref flatUtility) ∧
      ¬ ∃ v : (Fin 1 → ℝ) → ℝ, RepresentsOn (nonnegOrthant 1) v (utilityPref flatUtility) ∧
        ConcaveOn ℝ (nonnegOrthant 1) v := by
  have hmono : Monotone flatUtility := by
    intro x y hxy
    unfold flatUtility
    have := hxy 0
    exact add_le_add (min_le_min_right _ this) (max_le_max_right _ (by linarith))
  constructor
  · rw [prefConvex_iff_quasiconcaveOn (convex_nonnegOrthant 1)
      (representsOn_utilityPref _ flatUtility)]
    rw [equation_M_C_7 (convex_nonnegOrthant 1)]
    intro x _ x' _ α h0 h1
    rcases le_total (x 0) (x' 0) with h | h
    · refine (min_le_left _ _).trans (hmono fun l => ?_)
      fin_cases l
      simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · refine (min_le_right _ _).trans (hmono fun l => ?_)
      fin_cases l
      simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  · rintro ⟨v, hv, hconc⟩
    have hp : ∀ c : ℝ, 0 ≤ c → (fun _ => c : Fin 1 → ℝ) ∈ nonnegOrthant 1 := fun c hc _ => hc
    have h12 : v (fun _ => 2) = v (fun _ => 1) :=
      (hv.indifferent_iff (hp 2 (by norm_num)) (hp 1 (by norm_num))).mp
        (by simp [Indifferent, utilityPref, flatUtility])
    have h23 : v (fun _ => 2) < v (fun _ => 3) :=
      (hv.strict_iff (hp 3 (by norm_num)) (hp 2 (by norm_num))).mp
        (by simp [Strict, utilityPref, flatUtility]; norm_num)
    have := hconc.2 (hp 1 (by norm_num)) (hp 3 (by norm_num))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hmid : ((1 / 2 : ℝ) • (fun _ => (1 : ℝ)) + (1 / 2 : ℝ) • fun _ => (3 : ℝ) :
        Fin 1 → ℝ) = fun _ => 2 := by
      funext _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
    rw [hmid, smul_eq_mul, smul_eq_mul] at this
    linarith

/-- **Exercise 3.C.4** (MWG, p. 96). A preference relation that is representable by a utility
function but not continuous: on `ℝ¹_+`, the one represented by `u(x) = [x > 0]`. -/
theorem exercise_3_C_4 :
    RepresentsOn (nonnegOrthant 1) (fun x => if 0 < x 0 then (1 : ℝ) else 0)
        (utilityPref fun x => if 0 < x 0 then (1 : ℝ) else 0) ∧
      ¬ PrefContinuous (nonnegOrthant 1)
        (utilityPref fun x => if 0 < x 0 then (1 : ℝ) else 0) := by
  refine ⟨representsOn_utilityPref _ _, fun hc => ?_⟩
  have hxs : ∀ n : ℕ, (fun _ => 1 / ((n : ℝ) + 1) : Fin 1 → ℝ) ∈ nonnegOrthant 1 :=
    fun n _ => by positivity
  have hy : (fun _ => 1 : Fin 1 → ℝ) ∈ nonnegOrthant 1 := fun _ => zero_le_one
  have hlim : Tendsto (fun n : ℕ => (fun _ => 1 / ((n : ℝ) + 1) : Fin 1 → ℝ)) atTop
      (𝓝 (0 : Fin 1 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro _
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have := hc _ (fun _ => fun _ => 1) 0 _ hxs (fun _ => hy) (fun _ => le_rfl) hy
    (fun n => by
      simp only [utilityPref, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity, ↓reduceIte,
        zero_lt_one, le_refl]) hlim tendsto_const_nhds
  simp only [utilityPref, Pi.zero_apply, lt_irrefl, ↓reduceIte, zero_lt_one] at this
  linarith

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/ConsumerProblem.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# The consumer's problem and its basic properties

Kreps I, Proposition 3.1 and Definition 3.2, pp. 52-54. Demand is the full set
of utility-maximizing budget-feasible bundles. Continuous utility guarantees
existence; quasi-concavity gives a convex solution set and strict quasi-concavity
gives uniqueness. Local insatiability implies exhaustion of the budget.
All results permit zero income; none assumes a maximizer as an existence premise.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerDemand

open scoped NNReal

/-- **Definition 3.2:** Marshallian demand is the full solution set of the consumer's problem. -/
def MarshallianDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) : Set (NonnegativeOrthant k) :=
  PrefChoice (UtilityPref u) (BudgetSet p y)

/-- Demand membership consists precisely of budget feasibility and utility optimality. -/
theorem mem_marshallianDemand_iff {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) (x : NonnegativeOrthant k) :
    x ∈ MarshallianDemand u p y ↔
      x ∈ BudgetSet p y ∧ ∀ z ∈ BudgetSet p y, u z ≤ u x := Iff.rfl

/-- The alternative Mathlib formulation identifies demand with feasible global maximizers. -/
theorem mem_marshallianDemand_iff_isMaxOn {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) (x : NonnegativeOrthant k) :
    x ∈ MarshallianDemand u p y ↔ x ∈ BudgetSet p y ∧ IsMaxOn u (BudgetSet p y) x := Iff.rfl

/-- **Proposition 3.1(a):** positive joint scaling of prices and income preserves all solutions. -/
theorem proposition_3_1a {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    MarshallianDemand u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = MarshallianDemand u p y := by
  simp only [MarshallianDemand, budgetSet_scale]

/-- **Proposition 3.1(b):** a continuous utility attains its maximum on every budget set. -/
theorem proposition_3_1b {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (p : PositivePrices k) (y : ℝ≥0) : (MarshallianDemand u p y).Nonempty := by
  obtain ⟨x, hx, hm⟩ := (budgetSet_isCompact p y).exists_isMaxOn
    (budgetSet_nonempty p y) hu.continuousOn
  exact ⟨x, hx, hm⟩

/-- At zero income, every utility has the unique feasible bundle as its unique demand. -/
theorem marshallianDemand_zero {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) : MarshallianDemand u p 0 = {ZeroBundle k} := by
  ext x
  simp only [MarshallianDemand, PrefChoice, UtilityPref, budgetSet_zero, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨And.left, fun h => ⟨h, by rw [h]⟩⟩

/-- **Proposition 3.1(c):** quasi-concavity makes the entire demand set convex. -/
theorem proposition_3_1c_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (MarshallianDemand u p y) := by
  intro x hx z hz a ha
  refine ⟨budgetSet_convex p y x hx.1 z hz.1 a ha, fun w hw => ?_⟩
  exact (le_min (hx.2 w hw) (hz.2 w hw)).trans (hu x z a ha)

/-- Strict quasi-concavity permits at most one budget-feasible maximizer. -/
theorem marshallianDemand_subsingleton {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) : (MarshallianDemand u p y).Subsingleton := by
  intro x hx z hz
  by_contra hne
  have hbetter := hu x z hne (hx.2 z hz.1) (1 / 2) (by constructor <;> norm_num)
  have hfeasible := budgetSet_convex p y x hx.1 z hz.1 (1 / 2)
    (by constructor <;> norm_num)
  exact not_lt_of_ge (hz.2 _ hfeasible) hbetter

/-- **Proposition 3.1(c):** continuous strictly quasi-concave utility has exactly one solution. -/
theorem proposition_3_1c_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : Continuous u)
    (hu : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) : ∃! x, x ∈ MarshallianDemand u p y := by
  obtain ⟨x, hx⟩ := proposition_3_1b hc p y
  exact ⟨x, hx, fun z hz => marshallianDemand_subsingleton hu p y hz hx⟩

/-- Local insatiability excludes a preference-best point with strictly slack expenditure. -/
theorem preferenceChoice_exhausts_budget {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : LocallyInsatiable r)
    (p : PositivePrices k) (y : ℝ≥0) {x : NonnegativeOrthant k}
    (hx : x ∈ PrefChoice r (BudgetSet p y)) : Expenditure p x = (y : ℝ) := by
  apply le_antisymm hx.1
  by_contra hnot
  have hslack : Expenditure p x < (y : ℝ) := lt_of_not_ge hnot
  have hopen : IsOpen {z : NonnegativeOrthant k | Expenditure p z < (y : ℝ)} :=
    isOpen_lt (expenditure_continuous p) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hslack
  obtain ⟨z, hzx, hbetter⟩ := hr x (ε / 2) (by positivity)
  have hzlt : Expenditure p z < (y : ℝ) :=
    hball (show z ∈ Metric.ball x ε from by change dist z x < ε; linarith)
  have hz : z ∈ BudgetSet p y := hzlt.le
  exact hbetter.2 (hx.2 z hz)

/-- **Proposition 3.1(d):** locally insatiable consumers spend their entire income at a solution. -/
theorem proposition_3_1d {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k) (y : ℝ≥0)
    {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p y) :
    Expenditure p x = (y : ℝ) := preferenceChoice_exhausts_budget hu p y hx

end Kreps.ProducerConsumerSurplus.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/CorrespondenceMaximum.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Correspondences and parametric maxima

Kreps I, Appendix 4, pp. 471-477. The book's upper semicontinuity is the
sequential closed-graph condition. It must not be confused with open-set upper
hemicontinuity in the absence of a local compact bound. These general lemmas
provide the existence and limit steps used in the maximum theorem.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerDemand

open Filter Set
open scoped Topology

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- Definition A4.2a: membership is preserved under simultaneous sequential limits. -/
def SequentialUpper (A : P → Set X) : Prop :=
  ∀ (p : ℕ → P) (x : ℕ → X) (p₀ : P) (x₀ : X),
    Tendsto p atTop (𝓝 p₀) → Tendsto x atTop (𝓝 x₀) →
    (∀ n, x n ∈ A (p n)) → x₀ ∈ A p₀

/-- Definition A4.2b: every feasible limit point has a feasible companion sequence. -/
def SequentialLower (A : P → Set X) : Prop :=
  ∀ (p : ℕ → P) (p₀ : P), Tendsto p atTop (𝓝 p₀) →
    ∀ x₀ ∈ A p₀, ∃ x : ℕ → X, (∀ᶠ n in atTop, x n ∈ A (p n)) ∧
      Tendsto x atTop (𝓝 x₀)

/-- The maximizing correspondence for an objective depending on the parameter. -/
def ParametricMaxima (A : P → Set X) (F : P → X → ℝ) (p : P) : Set X :=
  {x | x ∈ A p ∧ ∀ y ∈ A p, F p y ≤ F p x}

omit [TopologicalSpace P] in
/-- Compact, nonempty feasible sets give nonempty maximizing sets. -/
theorem parametricMaxima_nonempty {A : P → Set X} {F : P → X → ℝ} {p : P}
    (hA : IsCompact (A p)) (hne : (A p).Nonempty) (hF : Continuous (F p)) :
    (ParametricMaxima A F p).Nonempty := by
  obtain ⟨x, hx, hm⟩ := hA.exists_isMaxOn hne hF.continuousOn
  exact ⟨x, hx, hm⟩

/-- The closed-graph step of Berge's theorem, using the book's sequential conventions. -/
theorem parametricMaxima_sequentialUpper {A : P → Set X} {F : P → X → ℝ}
    (hA : SequentialUpper A) (hL : SequentialLower A)
    (hF : Continuous (fun q : P × X => F q.1 q.2)) :
    SequentialUpper (ParametricMaxima A F) := by
  intro p x p₀ x₀ hp hx hm
  refine ⟨hA p x p₀ x₀ hp hx (fun n => (hm n).1), ?_⟩
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hL p p₀ hp y hy
  exact le_of_tendsto_of_tendsto (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hzy))
    (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
    (hz.mono fun n hn => (hm n).2 (z n) hn)

/-- A compact local bound converts the book's upper condition to Mathlib hemicontinuity. -/
theorem sequentialUpper_upperHemicontinuousAt {A : P → Set X} {p₀ : P}
    [(𝓝 p₀).IsCountablyGenerated] (hA : SequentialUpper A)
    {K : Set X} (hK : IsSeqCompact K) (hb : ∀ᶠ p in 𝓝 p₀, A p ⊆ K) :
    UpperHemicontinuousAt A p₀ := by
  apply UpperHemicontinuousAt.of_sequences hK hb
  intro p hp x hx x₀ hlim
  exact hA p x p₀ x₀ hp hlim hx

/-- Continuous feasible selections through each point imply the book's lower condition. -/
theorem sequentialLower_of_continuous_selections {A : P → Set X}
    (h : ∀ p x, x ∈ A p → ∃ s : P → X,
      Continuous s ∧ s p = x ∧ ∀ q, s q ∈ A q) : SequentialLower A := by
  intro p p₀ hp x₀ hx₀
  obtain ⟨s, hs, hsp, hmem⟩ := h p₀ x₀ hx₀
  refine ⟨s ∘ p, Eventually.of_forall (fun n => hmem (p n)), ?_⟩
  simpa only [hsp] using hs.continuousAt.tendsto.comp hp

/-- A local compact container for all nearby feasible sets (Appendix 4). -/
def LocalCompactBound (A : P → Set X) : Prop :=
  ∀ p, ∃ K : Set X, IsCompact K ∧ ∀ᶠ q in 𝓝 p, A q ⊆ K

/-- The supremum value of a parameterized optimization problem. -/
noncomputable def ParametricValue (A : P → Set X) (F : P → X → ℝ) (p : P) : ℝ :=
  sSup (F p '' A p)

omit [TopologicalSpace P] [TopologicalSpace X] in
/-- An attained maximum evaluates the supremum without any choice of maximizer. -/
theorem parametricValue_eq_of_maximum {A : P → Set X} {F : P → X → ℝ} {p : P} {x : X}
    (hx : x ∈ ParametricMaxima A F p) : ParametricValue A F p = F p x := by
  apply csSup_eq_of_is_forall_le_of_forall_le_imp_ge
  · exact ⟨F p x, x, hx.1, rfl⟩
  · rintro v ⟨y, hy, rfl⟩
    exact hx.2 y hy
  · intro b hb
    exact hb _ ⟨x, hx.1, rfl⟩

/-- The maximum-value continuity step, with existence separated from the limit argument. -/
theorem parametricValue_continuous [SequentialSpace P] [FirstCountableTopology X]
    {A : P → Set X} {F : P → X → ℝ}
    (hupper : SequentialUpper (ParametricMaxima A F))
    (hne : ∀ p, (ParametricMaxima A F p).Nonempty)
    (hbound : LocalCompactBound (ParametricMaxima A F))
    (hF : Continuous (fun q : P × X => F q.1 q.2)) :
    Continuous (ParametricValue A F) := by
  classical
  choose s hs using hne
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hpn := hp.comp hns
  obtain ⟨K, hK, hb⟩ := hbound p₀
  have hev : ∀ᶠ n in atTop, s (p (ns n)) ∈ K := by
    filter_upwards [hpn hb] with n hn
    exact hn (hs _)
  obtain ⟨x, _, ms, hms, hlim⟩ := hK.tendsto_subseq' hev.frequently
  have hpm := hpn.comp hms.tendsto_atTop
  have hx : x ∈ ParametricMaxima A F p₀ :=
    hupper (fun n => p (ns (ms n))) (fun n => s (p (ns (ms n))))
      p₀ x hpm hlim (fun n => hs _)
  refine ⟨ms, ?_⟩
  have ht := hF.continuousAt.tendsto.comp (hpm.prodMk_nhds hlim)
  have heq : (fun n => ParametricValue A F (p (ns (ms n)))) =
      (fun n => F (p (ns (ms n))) (s (p (ns (ms n))))) := by
    funext n
    exact parametricValue_eq_of_maximum (hs _)
  change Tendsto (fun n => ParametricValue A F (p (ns (ms n)))) atTop
    (𝓝 (ParametricValue A F p₀))
  rw [heq, parametricValue_eq_of_maximum hx]
  exact ht

/-- Local compact containment passes to every pointwise smaller correspondence. -/
theorem LocalCompactBound.mono {A B : P → Set X} (h : LocalCompactBound B)
    (hab : ∀ p, A p ⊆ B p) : LocalCompactBound A := by
  intro p
  obtain ⟨K, hK, hb⟩ := h p
  exact ⟨K, hK, hb.mono (fun q hq => (hab q).trans hq)⟩

/-- Closed-graph fibers are closed in first-countable spaces. -/
theorem SequentialUpper.isClosed [FirstCountableTopology X] {A : P → Set X}
    (h : SequentialUpper A) (p : P) : IsClosed (A p) := by
  apply isSeqClosed_iff_isClosed.mp
  intro x x₀ hx ht
  exact h (fun _ => p) x p x₀ tendsto_const_nhds ht hx

/-- The book's closed-graph condition and a local compact bound imply compact values. -/
theorem SequentialUpper.isCompact [FirstCountableTopology X] {A : P → Set X}
    (h : SequentialUpper A) (hb : LocalCompactBound A) (p : P) : IsCompact (A p) := by
  obtain ⟨K, hK, hlocal⟩ := hb p
  exact hK.of_isClosed_subset (h.isClosed p) hlocal.self_of_nhds

/-- Corollary A4.8's singleton step, without needing a utility function. -/
theorem continuous_of_singleton_correspondence [FirstCountableTopology P]
    [FirstCountableTopology X] {s : P → X}
    (hu : SequentialUpper (fun p => {s p}))
    (hb : LocalCompactBound (fun p => {s p})) : Continuous s := by
  apply upperHemicontinuous_singleton_iff.mp
  intro p
  obtain ⟨K, hK, hk⟩ := hb p
  exact sequentialUpper_upperHemicontinuousAt hu hK.isSeqCompact hk

/-- Equality of objective suprema expressed by equality of all real upper bounds.
This avoids assigning a real value to the supremum of an unbounded set. -/
def SameObjectiveUpperBounds (A B : P → Set X) (F : P → X → ℝ) : Prop :=
  ∀ p r, (∀ x ∈ A p, F p x ≤ r) ↔ (∀ x ∈ B p, F p x ≤ r)

/-- Berge's auxiliary-correspondence form: the feasible set itself need not be compact.
The nonempty auxiliary fibers make the convention used in the source proof explicit. -/
theorem maximum_theorem_auxiliary [FirstCountableTopology P] [FirstCountableTopology X]
    {A B : P → Set X} {F : P → X → ℝ}
    (hF : Continuous (fun q : P × X => F q.1 q.2))
    (hl : SequentialLower A) (hu : SequentialUpper B) (hb : LocalCompactBound B)
    (hne : ∀ p, (B p).Nonempty) (hba : ∀ p, B p ⊆ A p)
    (hzb : ∀ p, ParametricMaxima A F p ⊆ B p)
    (hsup : SameObjectiveUpperBounds A B F) :
    (∀ p, (ParametricMaxima A F p).Nonempty) ∧
      SequentialUpper (ParametricMaxima A F) ∧
      LocalCompactBound (ParametricMaxima A F) ∧ Continuous (ParametricValue A F) := by
  have hn (p) : (ParametricMaxima A F p).Nonempty := by
    have hc : Continuous (F p) := hF.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x, hx, hmax⟩ := parametricMaxima_nonempty (hu.isCompact hb p) (hne p) hc
    exact ⟨x, hba p hx, (hsup p (F p x)).mpr hmax⟩
  have hz : SequentialUpper (ParametricMaxima A F) := by
    intro p x p₀ x₀ hp hx hm
    have hxB : x₀ ∈ B p₀ := hu p x p₀ x₀ hp hx (fun n => hzb _ (hm n))
    refine ⟨hba _ hxB, ?_⟩
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hl p p₀ hp y hy
    exact le_of_tendsto_of_tendsto (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hzy))
      (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
      (hz.mono fun n hn => (hm n).2 (z n) hn)
  have hbound := hb.mono hzb
  exact ⟨hn, hz, hbound, parametricValue_continuous hz hn hbound hF⟩

/-- The compact-feasible-set version used for consumer budgets, including zero income. -/
theorem maximum_theorem [FirstCountableTopology P] [FirstCountableTopology X]
    {A : P → Set X} {F : P → X → ℝ}
    (hF : Continuous (fun q : P × X => F q.1 q.2))
    (hl : SequentialLower A) (hu : SequentialUpper A) (hb : LocalCompactBound A)
    (hne : ∀ p, (A p).Nonempty) :
    (∀ p, (ParametricMaxima A F p).Nonempty) ∧
      SequentialUpper (ParametricMaxima A F) ∧
      LocalCompactBound (ParametricMaxima A F) ∧ Continuous (ParametricValue A F) :=
  maximum_theorem_auxiliary hF hl hu hb hne (fun _ => Subset.rfl)
    (fun _ _ hx => hx.1) (fun _ _ => Iff.rfl)

omit [TopologicalSpace P] [TopologicalSpace X] in
/-- For nonempty objectives with finite upper bounds, the auxiliary theorem's upper-bound
formulation is exactly equality of the printed real suprema. -/
theorem sameObjectiveUpperBounds_iff_value_eq {A B : P → Set X} {F : P → X → ℝ}
    (ha : ∀ p, (A p).Nonempty) (hb : ∀ p, (B p).Nonempty)
    (hba : ∀ p, BddAbove (F p '' A p)) (hbb : ∀ p, BddAbove (F p '' B p)) :
    SameObjectiveUpperBounds A B F ↔ ∀ p, ParametricValue A F p = ParametricValue B F p := by
  have hA (p : P) (r : ℝ) : ParametricValue A F p ≤ r ↔ ∀ x ∈ A p, F p x ≤ r := by
    rw [ParametricValue, csSup_le_iff (hba p) ((ha p).image (F p))]
    simp
  have hB (p : P) (r : ℝ) : ParametricValue B F p ≤ r ↔ ∀ x ∈ B p, F p x ≤ r := by
    rw [ParametricValue, csSup_le_iff (hbb p) ((hb p).image (F p))]
    simp
  constructor
  · intro h p
    apply le_antisymm
    · exact (hA p _).mpr ((h p _).mpr ((hB p _).mp le_rfl))
    · exact (hB p _).mpr ((h p _).mp ((hA p _).mp le_rfl))
  · intro h p r
    rw [← hA, ← hB, h p]

end Kreps.ProducerConsumerSurplus.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/BudgetContinuity.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Continuity and local boundedness of the budget correspondence

Kreps I, the proof of Proposition 3.3, pp. 55-56. The graph is closed and nearby
budgets lie in a common compact coordinate box. For lower semicontinuity we use
the printed recovery formula `(y'/y) * (p · x)/(p' · x) * x`, with the zero
bundle handled separately. The formula supplies a continuous feasible selection
through every feasible bundle, including the zero-income case.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerDemand

open scoped NNReal Topology

/-- The full parameter domain, including zero income but excluding zero prices. -/
abbrev PriceIncome (k : ℕ) := PositivePrices k × ℝ≥0

/-- Scale a nonnegative bundle by a nonnegative scalar. -/
def ScaleBundle {k : ℕ} (a : ℝ≥0) (x : NonnegativeOrthant k) : NonnegativeOrthant k :=
  ⟨fun j => (a : ℝ) * x.val j, fun j => mul_nonneg a.property (x.property j)⟩

/-- Scaling zero consumption leaves it unchanged. -/
theorem scaleBundle_zero {k : ℕ} (a : ℝ≥0) : ScaleBundle a (ZeroBundle k) = ZeroBundle k := by
  apply Subtype.ext
  funext j
  simp [ScaleBundle, ZeroBundle]

/-- Scaling by one leaves the whole bundle unchanged. -/
theorem scaleBundle_one {k : ℕ} (x : NonnegativeOrthant k) : ScaleBundle 1 x = x := by
  apply Subtype.ext
  funext j
  simp [ScaleBundle]

/-- Expenditure scales linearly in consumption. -/
theorem expenditure_scaleBundle {k : ℕ} (p : PositivePrices k) (a : ℝ≥0)
    (x : NonnegativeOrthant k) : Expenditure p (ScaleBundle a x) = a * Expenditure p x := by
  simp only [Expenditure, ScaleBundle, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every nonzero nonnegative bundle costs strictly more than zero at strictly positive prices. -/
theorem expenditure_pos {k : ℕ} (p : PositivePrices k) {x : NonnegativeOrthant k}
    (hx : x ≠ ZeroBundle k) : 0 < Expenditure p x := by
  have hn : Expenditure p x ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    funext j
    have h := commodity_expenditure_le p x j
    have hp := p.property j
    have hxj : 0 ≤ x.val j := x.property j
    change x.val j = 0
    rw [he] at h
    nlinarith
  exact lt_of_le_of_ne (expenditure_nonneg p x) hn.symm

/-- For a fixed bundle, expenditure varies continuously with the price vector. -/
theorem expenditure_price_continuous {k : ℕ} (x : NonnegativeOrthant k) :
    Continuous (fun p : PositivePrices k => Expenditure p x) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

/-- Joint continuity in prices and consumption gives closed budget graphs. -/
theorem expenditure_joint_continuous {k : ℕ} :
    Continuous (fun z : PositivePrices k × NonnegativeOrthant k => Expenditure z.1 z.2) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

/-- The exact nonnegative multiplier in the book's recovery sequence. -/
noncomputable def BudgetAdjustmentFactor {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (η : PriceIncome k) : ℝ≥0 :=
  ⟨(η.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure η.1 x),
    mul_nonneg (div_nonneg η.2.property θ.2.property)
      (div_nonneg (expenditure_nonneg θ.1 x) (expenditure_nonneg η.1 x))⟩

/-- Adjust the reference bundle to the new prices and income by the printed scaling formula. -/
noncomputable def BudgetAdjustment {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (η : PriceIncome k) : NonnegativeOrthant k :=
  ScaleBundle (BudgetAdjustmentFactor θ x η) x

/-- The recovery multiplier equals one at its positive-income, nonzero reference point. -/
theorem budgetAdjustment_self {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hy : 0 < (θ.2 : ℝ)) (hx : x ≠ ZeroBundle k) : BudgetAdjustment θ x θ = x := by
  have hf : BudgetAdjustmentFactor θ x θ = 1 := by
    apply NNReal.coe_injective
    change (θ.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure θ.1 x) = 1
    rw [div_self hy.ne', div_self (expenditure_pos θ.1 hx).ne', one_mul]
  rw [BudgetAdjustment, hf, scaleBundle_one]

/-- Every adjusted bundle remains feasible at its new prices and income. -/
theorem budgetAdjustment_feasible {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hy : 0 < (θ.2 : ℝ)) (hx : x ∈ BudgetSet θ.1 θ.2) (η : PriceIncome k) :
    BudgetAdjustment θ x η ∈ BudgetSet η.1 η.2 := by
  by_cases hx0 : x = ZeroBundle k
  · subst x
    change Expenditure η.1 (ScaleBundle _ (ZeroBundle k)) ≤ (η.2 : ℝ)
    rw [scaleBundle_zero, expenditure_zero]
    exact η.2.property
  change Expenditure η.1 (ScaleBundle _ x) ≤ (η.2 : ℝ)
  rw [expenditure_scaleBundle]
  change ((η.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure η.1 x)) *
    Expenditure η.1 x ≤ (η.2 : ℝ)
  rw [mul_assoc, div_mul_cancel₀ _ (expenditure_pos η.1 hx0).ne']
  calc
    _ ≤ ((η.2 : ℝ) / θ.2) * θ.2 :=
      mul_le_mul_of_nonneg_left hx (div_nonneg η.2.property θ.2.property)
    _ = _ := div_mul_cancel₀ _ hy.ne'

/-- The recovery bundle is continuous in the new parameters when the reference is nonzero. -/
theorem budgetAdjustment_continuous {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hx : x ≠ ZeroBundle k) : Continuous (BudgetAdjustment θ x) := by
  have hf : Continuous (fun η : PriceIncome k => (BudgetAdjustmentFactor θ x η : ℝ)) :=
    ((continuous_subtype_val.comp continuous_snd).div_const (θ.2 : ℝ)).mul
      (continuous_const.div ((expenditure_price_continuous x).comp continuous_fst)
        (fun η => (expenditure_pos η.1 hx).ne'))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact hf.mul continuous_const

/-- Every feasible reference bundle admits a global continuous feasible recovery selection. -/
theorem budgetSet_continuous_selection {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (hx : x ∈ BudgetSet θ.1 θ.2) :
    ∃ s : PriceIncome k → NonnegativeOrthant k, Continuous s ∧ s θ = x ∧
      ∀ η, s η ∈ BudgetSet η.1 η.2 := by
  by_cases hx0 : x = ZeroBundle k
  · subst x
    exact ⟨fun _ => ZeroBundle k, continuous_const, rfl,
      fun η => by change Expenditure η.1 (ZeroBundle k) ≤ (η.2 : ℝ)
                  rw [expenditure_zero]; exact η.2.property⟩
  have hy : 0 < (θ.2 : ℝ) := (expenditure_pos θ.1 hx0).trans_le hx
  exact ⟨BudgetAdjustment θ x, budgetAdjustment_continuous θ hx0,
    budgetAdjustment_self θ hy hx0, budgetAdjustment_feasible θ hy hx⟩

/-- The budget correspondence is lower semicontinuous, including at zero income. -/
theorem budgetSet_sequentialLower {k : ℕ} :
    SequentialLower (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) :=
  sequentialLower_of_continuous_selections budgetSet_continuous_selection

/-- Limits of feasible bundles are feasible at the limiting prices and income. -/
theorem budgetSet_sequentialUpper {k : ℕ} :
    SequentialUpper (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) := by
  intro θ x θ₀ x₀ hθ hx hm
  have he := expenditure_joint_continuous.continuousAt.tendsto.comp
    ((continuous_fst.continuousAt.tendsto.comp hθ).prodMk_nhds hx)
  have hy := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hθ
  exact le_of_tendsto_of_tendsto he hy (Filter.Eventually.of_forall hm)

/-- All nearby budgets fit in one compact coordinate box. -/
theorem budgetSet_localCompactBound {k : ℕ} :
    LocalCompactBound (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) := by
  intro θ
  let b : Fin k → ℝ := fun j => ((θ.2 : ℝ) + 1) / (θ.1.val j / 2)
  let K := (Subtype.val : NonnegativeOrthant k → Fin k → ℝ) ⁻¹' Set.Icc 0 b
  have hK : IsCompact K :=
    (isClosed_Ici (a := (0 : Fin k → ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      isCompact_Icc
  refine ⟨K, hK, ?_⟩
  have hyc : Continuous (fun η : PriceIncome k => (η.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hy : ∀ᶠ η : PriceIncome k in 𝓝 θ, (η.2 : ℝ) < (θ.2 : ℝ) + 1 :=
    (hyc.continuousAt (x := θ)).eventually
      (isOpen_Iio.mem_nhds (show (θ.2 : ℝ) < (θ.2 : ℝ) + 1 by linarith))
  have hp : ∀ᶠ η : PriceIncome k in 𝓝 θ, ∀ j, θ.1.val j / 2 < η.1.val j := by
    apply Filter.eventually_all.mpr
    intro j
    have hjc : Continuous (fun η : PriceIncome k => η.1.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    have hj : θ.1.val j / 2 < θ.1.val j := by have h := θ.1.property j; linarith
    exact hjc.continuousAt.eventually (isOpen_Ioi.mem_nhds hj)
  filter_upwards [hy, hp] with η hy hp
  intro x hx
  refine ⟨x.property, fun j => ?_⟩
  apply (le_div_iff₀ (by have h := θ.1.property j; positivity)).mpr
  have h₁ := commodity_expenditure_le η.1 x j
  have h₂ := mul_le_mul_of_nonneg_right (hp j).le (x.property j)
  change Expenditure η.1 x ≤ (η.2 : ℝ) at hx
  change x.val j * (θ.1.val j / 2) ≤ (θ.2 : ℝ) + 1
  nlinarith

end Kreps.ProducerConsumerSurplus.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/IndirectUtility.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Marshallian demand and indirect utility

Kreps I, Definition 3.2 and Proposition 3.3, pp. 54-56. The budget correspondence
satisfies all hypotheses of the maximum theorem, so demand is nonempty, locally
bounded and upper semicontinuous, and indirect utility is continuous. The domain
includes zero income. On every subset where demand is singleton-valued its
selection is relatively continuous, which includes the book's open subsets.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerDemand

open scoped NNReal Topology

/-- **Definition 3.2:** the value of the consumer's problem, attained for continuous utility. -/
noncomputable def IndirectUtility {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) : ℝ := sSup (u '' BudgetSet p y)

/-- Every demanded bundle gives exactly the indirect utility value. -/
theorem indirectUtility_eq_of_mem {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    {p : PositivePrices k} {y : ℝ≥0} {x : NonnegativeOrthant k}
    (hx : x ∈ MarshallianDemand u p y) : IndirectUtility u p y = u x :=
  parametricValue_eq_of_maximum (A := fun θ : PriceIncome k => BudgetSet θ.1 θ.2)
    (F := fun _ z => u z) (p := (p, y)) hx

/-- At zero income, indirect utility equals the utility of consuming nothing. -/
theorem indirectUtility_zero {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) : IndirectUtility u p 0 = u (ZeroBundle k) := by
  apply indirectUtility_eq_of_mem
  rw [marshallianDemand_zero]
  exact Set.mem_singleton _

/-- **Proposition 3.3(a):** demand and indirect utility are homogeneous of degree zero. -/
theorem proposition_3_3a {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    MarshallianDemand u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = MarshallianDemand u p y ∧
      IndirectUtility u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = IndirectUtility u p y := by
  refine ⟨proposition_3_1a u a ha p y, ?_⟩
  simp only [IndirectUtility, budgetSet_scale]

/-- Berge's theorem applies with every budget-continuity and compactness hypothesis discharged. -/
theorem consumer_maximum_theorem {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    (∀ θ : PriceIncome k, (MarshallianDemand u θ.1 θ.2).Nonempty) ∧
      SequentialUpper (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) ∧
      LocalCompactBound (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) ∧
      Continuous (fun θ : PriceIncome k => IndirectUtility u θ.1 θ.2) :=
  maximum_theorem (A := fun θ : PriceIncome k => BudgetSet θ.1 θ.2)
    (F := fun _ x => u x) (hu.comp continuous_snd) budgetSet_sequentialLower
    budgetSet_sequentialUpper budgetSet_localCompactBound (fun θ => budgetSet_nonempty θ.1 θ.2)

/-- **Proposition 3.3(b):** demand is upper semicontinuous in the book's closed-graph convention. -/
theorem proposition_3_3b {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u) :
    SequentialUpper (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.1

/-- The same demand correspondence has a common compact bound around each parameter. -/
theorem marshallianDemand_localCompactBound {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    LocalCompactBound (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.2.1

/-- Each complete set of demanded bundles is compact. -/
theorem marshallianDemand_isCompact {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) (y : ℝ≥0) :
    IsCompact (MarshallianDemand u p y) :=
  (proposition_3_3b hu).isCompact (marshallianDemand_localCompactBound hu) (p, y)

/-- Demand also satisfies Mathlib's open-set definition of upper hemicontinuity. -/
theorem marshallianDemand_upperHemicontinuous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    UpperHemicontinuous (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) := by
  intro θ
  obtain ⟨K, hK, hlocal⟩ := marshallianDemand_localCompactBound hu θ
  exact sequentialUpper_upperHemicontinuousAt (proposition_3_3b hu) hK.isSeqCompact hlocal

/-- **Proposition 3.3(c):** indirect utility is continuous even at zero income. -/
theorem proposition_3_3c {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u) :
    Continuous (fun θ : PriceIncome k => IndirectUtility u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.2.2

/-- **Proposition 3.3(b):** a unique demand selection is continuous on its parameter subset. -/
theorem proposition_3_3b_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (S : Set (PriceIncome k)) (s : S → NonnegativeOrthant k)
    (hs : ∀ θ : S, MarshallianDemand u θ.val.1 θ.val.2 = {s θ}) : Continuous s := by
  apply continuous_of_singleton_correspondence
  · intro θ x θ₀ x₀ hθ hx hm
    have hmem : x₀ ∈ MarshallianDemand u θ₀.val.1 θ₀.val.2 :=
      proposition_3_3b hu (fun n => (θ n).val) x θ₀.val x₀
        (continuous_subtype_val.continuousAt.tendsto.comp hθ) hx
        (fun n => by
          change x n ∈ MarshallianDemand u (θ n).val.1 (θ n).val.2
          rw [hs (θ n)]
          exact hm n)
    rwa [hs θ₀] at hmem
  · intro θ
    obtain ⟨K, hK, hlocal⟩ := marshallianDemand_localCompactBound hu θ.val
    refine ⟨K, hK, ?_⟩
    have hrestricted := (continuous_subtype_val.continuousAt (x := θ)).eventually hlocal
    filter_upwards [hrestricted] with η hη
    rwa [hs η] at hη

end Kreps.ProducerConsumerSurplus.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UMPBasic.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# The utility maximization problem

MWG, Section 3.D, pp. 50-57.

* Compactness of `B_{p,w}` for `p ≫ 0`, and Proposition 3.D.1: a continuous utility attains its
  maximum on the budget set (for every `w ≥ 0`).
* Proposition 3.D.2: (i) homogeneity of degree zero (no assumption on `u`), (ii) Walras' law
  from local nonsatiation (no sign condition on `p` is needed), (iii) convexity of `x(p, w)`
  for quasiconcave `u` (convex `≿`) and single-valuedness for strictly quasiconcave `u`
  (strictly convex `≿`). Bridges to Chapter 2's `HomogeneousZeroCorr` and `WalrasLawCorr`.
* The Kuhn-Tucker conditions (3.D.1)-(3.D.4) at every solution with `p ≫ 0` and `u`
  differentiable at the solution, proved directly from feasible directions (no constraint
  qualification is needed, as footnote 8 says); (3.D.5); footnote 10; the multiplier is the
  marginal utility of wealth (p. 54); sufficiency of the conditions under (M.K.9) or
  concavity (p. 55, small type).
* Proposition 3.D.3: the indirect utility function is (i) homogeneous of degree zero,
  (ii) strictly increasing in `w` and nonincreasing in `p`, (iii) quasiconvex in `(p, w)`,
  (iv) continuous on `(p, w) ≫ 0` (Berge's theorem, through Kreps's Proposition 3.3). The
  dependence `ṽ = f ∘ v` on the utility representation (p. 57).
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties
  Filter Topology

variable {L : ℕ}

/-- Each coordinate of a budget bundle satisfies `x_l ≤ w / p_l` (MWG, p. 51). -/
theorem budgetSet_coord_le {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ}
    {x : Fin L → ℝ} (hx : x ∈ budgetSet p w) (l : Fin L) : x l ≤ w / p l := by
  have h : p l * x l ≤ p ⬝ᵥ x :=
    Finset.single_le_sum (f := fun k => p k * x k)
      (fun k _ => mul_nonneg (hp k).le (hx.1 k)) (Finset.mem_univ l)
  rw [le_div_iff₀ (hp l)]
  linarith [hx.2]

/-- The Walrasian budget set is closed. -/
theorem isClosed_budgetSet (p : Fin L → ℝ) (w : ℝ) : IsClosed (budgetSet p w) := by
  have h1 : IsClosed (nonnegOrthant L) := by
    have : nonnegOrthant L = ⋂ l, {x : Fin L → ℝ | 0 ≤ x l} := by
      ext x
      simp [nonnegOrthant]
    rw [this]
    exact isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)
  have h2 : IsClosed {x : Fin L → ℝ | p ⬝ᵥ x ≤ w} := by
    apply isClosed_le _ continuous_const
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  exact h1.inter h2

/-- **Proposition 3.D.1, proof** (MWG, p. 51). For `p ≫ 0` the budget set is compact. -/
theorem isCompact_budgetSet {p : Fin L → ℝ} (hp : StrictlyPositive p) (w : ℝ) :
    IsCompact (budgetSet p w) :=
  (isCompact_Icc (a := (0 : Fin L → ℝ)) (b := fun l => w / p l)).of_isClosed_subset
    (isClosed_budgetSet p w) fun _ hx => ⟨fun l => hx.1 l, fun l => budgetSet_coord_le hp hx l⟩

/-- The zero bundle is affordable at nonnegative wealth. -/
theorem zero_mem_budgetSet (p : Fin L → ℝ) {w : ℝ} (hw : 0 ≤ w) : (0 : Fin L → ℝ) ∈ budgetSet p w :=
  ⟨fun _ => le_rfl, by simpa using hw⟩

/-- **Proposition 3.D.1** (MWG, p. 50). If `p ≫ 0` and `u` is continuous (on `ℝ^L_+`), the
utility maximization problem has a solution, for every wealth `w ≥ 0`. -/
theorem proposition_3_D_1 {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 ≤ w) :
    (walrasianDemand u p w).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_budgetSet hp w).exists_isMaxOn
    ⟨0, zero_mem_budgetSet p hw⟩ (hu.mono fun _ hx => hx.1)
  exact ⟨x, hx, fun y hy => hmax hy⟩

/-- A continuous utility is bounded above on a budget set with `p ≫ 0`. -/
theorem bddAbove_image_budgetSet {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) (w : ℝ) : BddAbove (u '' budgetSet p w) :=
  (isCompact_budgetSet hp w).bddAbove_image (hu.mono fun _ hx => hx.1)

/-- Every affordable bundle gives at most the indirect utility. -/
theorem le_indirectUtility {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ budgetSet p w) : u x ≤ indirectUtility u p w :=
  le_csSup (bddAbove_image_budgetSet hu hp w) ⟨x, hx, rfl⟩

/-- **Proposition 3.D.2(i)** (MWG, p. 52). Walrasian demand is homogeneous of degree zero:
`x(αp, αw) = x(p, w)` for `α > 0`; no assumption on `u` is needed. -/
theorem proposition_3_D_2_i (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (w : ℝ) {α : ℝ}
    (ha : 0 < α) : walrasianDemand u (α • p) (α * w) = walrasianDemand u p w := by
  simp only [walrasianDemand, walrasianDemandOn, budgetSetOn_nonnegOrthant, budgetSet_smul p w ha]

/-- **Proposition 3.D.2(i)** in Chapter 2's terms (Definition 2.E.1). -/
theorem homogeneousZeroCorr_walrasianDemand (u : (Fin L → ℝ) → ℝ) :
    HomogeneousZeroCorr (walrasianDemand u) :=
  fun p w _ _ ha => proposition_3_D_2_i u p w ha

/-- The spending change from `x` to `y` is at most `∑ |p_l|` times their Euclidean distance. -/
theorem dotProduct_sub_le_euclidDist (p x y : Fin L → ℝ) :
    p ⬝ᵥ y - p ⬝ᵥ x ≤ (∑ l, |p l|) * euclidDist y x := by
  rw [← dotProduct_sub, dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  calc p l * (y - x) l ≤ |p l * (y - x) l| := le_abs_self _
    _ = |p l| * |y l - x l| := by rw [abs_mul, Pi.sub_apply]
    _ ≤ |p l| * euclidDist y x := mul_le_mul_of_nonneg_left (abs_sub_le_euclidDist y x l)
        (abs_nonneg _)

/-- Below the budget line, local nonsatiation yields a strictly better bundle with spending
below any higher level `w' > p·x`. -/
theorem exists_better_affordable {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) (p : Fin L → ℝ) {x : Fin L → ℝ}
    (hx : x ∈ nonnegOrthant L) {w' : ℝ} (hlt : p ⬝ᵥ x < w') :
    ∃ y ∈ nonnegOrthant L, p ⬝ᵥ y < w' ∧ Strict r y x := by
  set c := ∑ l, |p l| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun l _ => abs_nonneg _
  set ε := (w' - p ⬝ᵥ x) / (c + 1) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  obtain ⟨y, hy, hd, hs⟩ := hlns x hx ε hε0
  refine ⟨y, hy, ?_, hs⟩
  have h1 := dotProduct_sub_le_euclidDist p x y
  have h2 : c * euclidDist y x ≤ c * ε := mul_le_mul_of_nonneg_left hd hc0
  have h3 : c * ε < w' - p ⬝ᵥ x := by
    rw [hε, mul_div_assoc']
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Proposition 3.D.2(ii)** (MWG, p. 52). If `u` represents a locally nonsatiated `≿` on
`ℝ^L_+`, every demanded bundle exhausts wealth: `p·x = w` (Walras' law). -/
theorem proposition_3_D_2_ii {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hu : RepresentsOn (nonnegOrthant L) u r) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p w) : p ⬝ᵥ x = w := by
  by_contra hne
  have hlt : p ⬝ᵥ x < w := lt_of_le_of_ne hx.1.2 hne
  obtain ⟨y, hy, hpy, hs⟩ := exists_better_affordable hlns p hx.1.1 hlt
  have := hx.2 y ⟨hy, hpy.le⟩
  exact absurd this (not_le.mpr ((hu.strict_iff hy hx.1.1).mp hs))

/-- **Proposition 3.D.2(ii)** in Chapter 2's terms (Definition 2.E.2). -/
theorem walrasLawCorr_walrasianDemand {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn (nonnegOrthant L) u r)
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) : WalrasLawCorr (walrasianDemand u) :=
  fun _ _ _ _ hx => proposition_3_D_2_ii hu hlns hx

/-- **Proposition 3.D.2(iii)** (MWG, p. 52). If `u` is quasiconcave on `ℝ^L_+`, then `x(p, w)`
is a convex set. -/
theorem proposition_3_D_2_iii_convex {u : (Fin L → ℝ) → ℝ}
    (hq : QuasiconcaveOn ℝ (nonnegOrthant L) u) (p : Fin L → ℝ) (w : ℝ) :
    Convex ℝ (walrasianDemand u p w) := by
  intro x hx x' hx' a b ha hb hab
  have hmem : a • x + b • x' ∈ budgetSet p w := convex_budgetSet p w hx.1 hx'.1 ha hb hab
  have heq : u x = u x' := le_antisymm (hx'.2 x hx.1) (hx.2 x' hx'.1)
  have hmin := ((quasiconcaveOn_iff_min_le.mp hq).2 hx.1.1 hx'.1.1 ha hb hab)
  rw [heq, min_self] at hmin
  refine ⟨hmem, fun y hy => ?_⟩
  exact (hx'.2 y hy).trans hmin

/-- **Proposition 3.D.2(iii)** (MWG, p. 52), uniqueness. If `u` is strictly quasiconcave on
`ℝ^L_+`, then `x(p, w)` has at most one element. -/
theorem proposition_3_D_2_iii_unique {u : (Fin L → ℝ) → ℝ}
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) (p : Fin L → ℝ) (w : ℝ) :
    (walrasianDemand u p w).Subsingleton := by
  intro x hx x' hx'
  by_contra hne
  have heq : u x = u x' := le_antisymm (hx'.2 x hx.1) (hx.2 x' hx'.1)
  have hmem : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • x' ∈ budgetSet p w :=
    convex_budgetSet p w hx.1 hx'.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := hq.2 x hx.1.1 x' hx'.1.1 hne (1 / 2) (by norm_num) (by norm_num) (u x) le_rfl
    heq.le
  exact absurd (hx.2 _ hmem) (not_le.mpr hlt)

/-- **Proposition 3.D.2(iii)** (MWG, p. 52) for preferences: if `≿` is convex, `x(p, w)` is
convex; if it is strictly convex, `x(p, w)` has at most one element. -/
theorem proposition_3_D_2_iii {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hu : RepresentsOn (nonnegOrthant L) u r) (p : Fin L → ℝ) (w : ℝ) :
    (PrefConvex (nonnegOrthant L) r → Convex ℝ (walrasianDemand u p w)) ∧
      (PrefStrictlyConvex (nonnegOrthant L) r → (walrasianDemand u p w).Subsingleton) :=
  ⟨fun h => proposition_3_D_2_iii_convex
      ((prefConvex_iff_quasiconcaveOn (convex_nonnegOrthant L) hu).mp h) p w,
    fun h => proposition_3_D_2_iii_unique
      ((prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hu).mp h) p w⟩

/-- At a maximizer of `u` over `S`, the derivative of `u` is nonpositive in every direction `z`
along which the points `x + tz`, `0 < t < δ`, remain in `S`. -/
theorem deriv_nonpos_of_feasible {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {x : Fin L → ℝ} (hu : HasFDerivAt u u' x) {S : Set (Fin L → ℝ)}
    (hmax : ∀ y ∈ S, u y ≤ u x) {z : Fin L → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hfeas : ∀ t : ℝ, 0 < t → t < δ → x + t • z ∈ S) : u' z ≤ 0 := by
  have hd := mc_line_hasDerivAt hu z
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rw [zero_add, smul_eq_mul, zero_smul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (hmax _ (hfeas t ht.1 ht.2)))

/-- The partial derivative `∂u/∂x_l` as the value of the derivative at `e_l`. -/
theorem gradientVec_apply (u' : (Fin L → ℝ) →L[ℝ] ℝ) (l : Fin L) :
    gradientVec u' l = u' (Pi.single l 1) := rfl

/-- **Conditions (3.D.1)** (MWG, p. 53). At any solution `x* ∈ x(p, w)` with `p ≫ 0` and `u`
differentiable at `x*`, there is a multiplier `λ ≥ 0` with `∂u(x*)/∂x_l ≤ λp_l` for all `l`,
with equality whenever `x*_l > 0`. -/
theorem ump_kuhn_tucker {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ walrasianDemand u p w) (hu : HasFDerivAt u u' x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ l, gradientVec u' l ≤ lam * p l ∧
      (0 < x l → gradientVec u' l = lam * p l) := by
  classical
  set g := gradientVec u' with hg
  have hmax : ∀ y ∈ budgetSet p w, u y ≤ u x := hx.2
  -- (A): substitution between goods `k` and `l` when `x_l > 0`
  have hA : ∀ k l, 0 < x l → g k / p k ≤ g l / p l := by
    intro k l hl
    set z : Fin L → ℝ := (1 / p k) • Pi.single k 1 - (1 / p l) • Pi.single l 1 with hz
    have hpz : p ⬝ᵥ z = 0 := by
      simp [hz, dotProduct_sub, dotProduct_smul, (hp k).ne', (hp l).ne']
    have hfeas : ∀ t : ℝ, 0 < t → t < x l * p l → x + t • z ∈ budgetSet p w := by
      intro t ht0 ht1
      refine ⟨fun m => ?_, ?_⟩
      · by_cases hml : m = l
        · subst hml
          have hxl : t / p m < x m := by rw [div_lt_iff₀ (hp m)]; linarith
          by_cases hkm : k = m
          · subst hkm
            simp [hz]
            linarith
          · have : t * (p m)⁻¹ ≤ x m := by rw [← div_eq_mul_inv]; linarith
            simpa [hz, Ne.symm hkm] using this
        · have hzm : 0 ≤ z m := by
            simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hml,
              ↓reduceIte, mul_zero, sub_zero]
            split_ifs
            · exact mul_nonneg (one_div_pos.mpr (hp k)).le zero_le_one
            · simp
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (hx.1.1 m) (mul_nonneg ht0.le hzm)
      · rw [dotProduct_add, dotProduct_smul, hpz, smul_zero, add_zero]
        exact hx.1.2
    have hle := deriv_nonpos_of_feasible hu hmax (mul_pos hl (hp l)) hfeas
    rw [hz, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_div, one_div,
      mul_comm (p k)⁻¹, mul_comm (p l)⁻¹] at hle
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e1 : g k = u' (Pi.single k 1) := rfl
    have e2 : g l = u' (Pi.single l 1) := rfl
    rw [e1, e2]
    linarith
  -- (B): reducing a good consumed in positive amount
  have hB : ∀ l, 0 < x l → 0 ≤ g l := by
    intro l hl
    have hfeas : ∀ t : ℝ, 0 < t → t < x l → x + t • (-(Pi.single l 1 : Fin L → ℝ)) ∈
        budgetSet p w := by
      intro t ht0 ht1
      refine ⟨fun m => ?_, ?_⟩
      · by_cases hml : m = l
        · subst hml
          simp
          linarith
        · simp [hml, hx.1.1 m]
      · rw [dotProduct_add, dotProduct_smul, dotProduct_neg]
        have : p ⬝ᵥ (Pi.single l 1 : Fin L → ℝ) = p l := by simp
        rw [this, smul_eq_mul]
        nlinarith [hx.1.2, hp l]
    have hle := deriv_nonpos_of_feasible hu hmax hl hfeas
    rw [map_neg] at hle
    have : g l = u' (Pi.single l 1) := rfl
    linarith
  by_cases hpos : ∃ l, 0 < x l
  · obtain ⟨l, hl⟩ := hpos
    refine ⟨g l / p l, div_nonneg (hB l hl) (hp l).le, fun k => ⟨?_, fun hk => ?_⟩⟩
    · have := hA k l hl
      rwa [div_le_iff₀ (hp k)] at this
    · have h1 := hA k l hl
      have h2 := hA l k hk
      have : g k / p k = g l / p l := le_antisymm h1 h2
      rw [← this, div_mul_cancel₀ _ (hp k).ne']
  · push Not at hpos
    refine ⟨∑ k, |g k| / p k, Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hp k).le,
      fun k => ⟨?_, fun hk => absurd hk (not_lt.mpr (hpos k))⟩⟩
    have h1 : |g k| / p k ≤ ∑ k, |g k| / p k :=
      Finset.single_le_sum (f := fun k => |g k| / p k)
        (fun k _ => div_nonneg (abs_nonneg _) (hp k).le) (Finset.mem_univ k)
    have h2 : g k ≤ |g k| / p k * p k := by
      rw [div_mul_cancel₀ _ (hp k).ne']
      exact le_abs_self _
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (hp k).le)

/-- **Conditions (3.D.2)-(3.D.3)** (MWG, p. 53), matrix form: `∇u(x*) ≤ λp` and
`x*·[∇u(x*) - λp] = 0`. -/
theorem equations_3_D_2_3 {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ walrasianDemand u p w) (hu : HasFDerivAt u u' x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ gradientVec u' ≤ lam • p ∧ x ⬝ᵥ (gradientVec u' - lam • p) = 0 := by
  obtain ⟨lam, hlam, h⟩ := ump_kuhn_tucker hp hx hu
  refine ⟨lam, hlam, fun l => by simpa using (h l).1, ?_⟩
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases (hx.1.1 l).lt_or_eq with hl | hl
  · simp [(h l).2 hl]
  · simp [← hl]

/-- **Condition (3.D.4)** (MWG, p. 53). At an interior optimum `x* ≫ 0`, `∇u(x*) = λp`. -/
theorem equation_3_D_4 {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ walrasianDemand u p w) (hu : HasFDerivAt u u' x) (hint : ∀ l, 0 < x l) :
    ∃ lam : ℝ, 0 ≤ lam ∧ gradientVec u' = lam • p := by
  obtain ⟨lam, hlam, h⟩ := ump_kuhn_tucker hp hx hu
  exact ⟨lam, hlam, funext fun l => by simpa using (h l).2 (hint l)⟩

/-- **Condition (3.D.5)** (MWG, p. 54). At an interior optimum with `∇u(x*) ≫ 0`, the marginal
rate of substitution equals the price ratio: `(∂u/∂x_l)/(∂u/∂x_k) = p_l/p_k`. -/
theorem equation_3_D_5 {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ walrasianDemand u p w) (hu : HasFDerivAt u u' x) (hint : ∀ l, 0 < x l)
    (hgrad : ∀ l, 0 < gradientVec u' l) (l k : Fin L) :
    gradientVec u' l / gradientVec u' k = p l / p k := by
  obtain ⟨lam, -, h⟩ := equation_3_D_4 hp hx hu hint
  have hk := hgrad k
  rw [h] at hk ⊢
  simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
  have hlam : lam ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk
    exact lt_irrefl _ hk
  rw [mul_div_mul_left _ _ hlam]

/-- **Footnote 10** (MWG, p. 55). If `∇u(x*) ≥ 0` and `∇u(x*) ≠ 0` at an interior optimum, the
multiplier in (3.D.4) is strictly positive. -/
theorem footnote_3_D_10 {u' : (Fin L → ℝ) →L[ℝ] ℝ} {p : Fin L → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hfoc : gradientVec u' = lam • p) (hne : gradientVec u' ≠ 0) : 0 < lam := by
  rcases hlam.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hne
    rw [hfoc, ← h, zero_smul]

/-- **Section 3.D** (MWG, p. 54). The multiplier is the marginal utility of wealth: if the
demand path `w ↦ x(p, w)` is differentiable at `w`, satisfies Walras' law near `w`, and
`∇u(x(p, w)) = λp`, then `d u(x(p, w))/dw = λ`. -/
theorem lagrange_multiplier_marginal_utility {u : (Fin L → ℝ) → ℝ}
    {u' : (Fin L → ℝ) →L[ℝ] ℝ} {p : Fin L → ℝ} {xw : ℝ → Fin L → ℝ} {x' : Fin L → ℝ}
    {w lam : ℝ} (hx : HasDerivAt xw x' w) (hu : HasFDerivAt u u' (xw w))
    (hfoc : gradientVec u' = lam • p) (hwal : ∀ᶠ w' in 𝓝 w, p ⬝ᵥ xw w' = w') :
    HasDerivAt (fun w' => u (xw w')) lam w := by
  have hchain : HasDerivAt (fun w' => u (xw w')) (u' x') w := hu.comp_hasDerivAt w hx
  have hdot : HasDerivAt (fun w' => p ⬝ᵥ xw w') (p ⬝ᵥ x') w := by
    have : HasDerivAt (fun w' => ∑ l, p l * xw w' l) (∑ l, p l * x' l) w :=
      HasDerivAt.fun_sum fun l _ => (hasDerivAt_pi.mp hx l).const_mul (p l)
    exact this
  have hid : HasDerivAt (fun w' => p ⬝ᵥ xw w') 1 w :=
    (hasDerivAt_id w).congr_of_eventuallyEq (hwal.mono fun w' h => h)
  have h1 : p ⬝ᵥ x' = 1 := hdot.unique hid
  have h2 : u' x' = lam := by
    rw [fderiv_apply_eq_gradient_dot, hfoc, smul_dotProduct, h1, smul_eq_mul, mul_one]
  rwa [h2] at hchain

/-- **Section 3.D, small type** (MWG, p. 55). Sufficiency of the Kuhn-Tucker conditions: if
`x*` exhausts the budget, satisfies (3.D.1) with some `λ ≥ 0`, and `u` satisfies condition
(M.K.9) at `x*` on `ℝ^L_+`, then `x*` solves the UMP. -/
theorem ump_kuhn_tucker_sufficient {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ budgetSet p w) (hbind : p ⬝ᵥ x = w)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hfoc : ∀ l, gradientVec u' l ≤ lam * p l ∧ (0 < x l → gradientVec u' l = lam * p l))
    (hMK9 : ∀ y ∈ nonnegOrthant L, u x < u y → 0 < u' (y - x)) :
    x ∈ walrasianDemand u p w := by
  refine ⟨hx, fun y hy => ?_⟩
  by_contra hlt
  push Not at hlt
  have hpos := hMK9 y hy.1 hlt
  rw [fderiv_apply_eq_gradient_dot, dotProduct_sub] at hpos
  have h1 : gradientVec u' ⬝ᵥ y ≤ lam * (p ⬝ᵥ y) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfoc l).1 (hy.1 l)
  have h2 : gradientVec u' ⬝ᵥ x = lam * (p ⬝ᵥ x) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases (hx.1 l).lt_or_eq with hl | hl
    · rw [(hfoc l).2 hl, mul_assoc]
    · rw [← hl]
      simp
  have h3 : lam * (p ⬝ᵥ y) ≤ lam * w := mul_le_mul_of_nonneg_left hy.2 hlam
  rw [hbind] at h2
  linarith

/-- **Section 3.D, small type** (MWG, p. 55). For a utility concave on `ℝ^L_+` and
differentiable there, the Kuhn-Tucker conditions with an exhausted budget are sufficient. -/
theorem ump_kuhn_tucker_sufficient_concave {u : (Fin L → ℝ) → ℝ}
    {u' : (Fin L → ℝ) → (Fin L → ℝ) →L[ℝ] ℝ} (hconc : ConcaveOn ℝ (nonnegOrthant L) u)
    (hdiff : ∀ y ∈ nonnegOrthant L, HasFDerivAt u (u' y) y)
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ budgetSet p w) (hbind : p ⬝ᵥ x = w)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hfoc : ∀ l, gradientVec (u' x) l ≤ lam * p l ∧
      (0 < x l → gradientVec (u' x) l = lam * p l)) :
    x ∈ walrasianDemand u p w := by
  refine ump_kuhn_tucker_sufficient hx hbind hlam hfoc fun y hy hlt => ?_
  have := theorem_M_C_1_necessity (z := y - x) hdiff hconc hx.1 (by rw [add_sub_cancel]; exact hy)
  simp only [add_sub_cancel] at this
  linarith

/-- **Proposition 3.D.3(i)** (MWG, p. 56). The indirect utility function is homogeneous of
degree zero. -/
theorem proposition_3_D_3_i (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (w : ℝ) {α : ℝ}
    (ha : 0 < α) : indirectUtility u (α • p) (α * w) = indirectUtility u p w := by
  simp only [indirectUtility, indirectUtilityOn, budgetSetOn_nonnegOrthant,
    budgetSet_smul p w ha]

/-- **Proposition 3.D.3(ii)** (MWG, p. 56), first half. For a continuous utility representing
a locally nonsatiated `≿` on `ℝ^L_+` and `p ≫ 0`, `v(p, w)` is strictly increasing in `w ≥ 0`. -/
theorem proposition_3_D_3_ii_wealth {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn (nonnegOrthant L) u r)
    (hcont : ContinuousOn u (nonnegOrthant L)) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w w' : ℝ} (hw : 0 ≤ w) (hww : w < w') :
    indirectUtility u p w < indirectUtility u p w' := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hcont hp hw
  rw [indirectUtility_eq_of_mem hx]
  obtain ⟨y, hy, hpy, hs⟩ := exists_better_affordable hlns p hx.1.1 (hx.1.2.trans_lt hww)
  exact ((hu.strict_iff hy hx.1.1).mp hs).trans_le (le_indirectUtility hcont hp ⟨hy, hpy.le⟩)

/-- **Proposition 3.D.3(ii)** (MWG, p. 56), second half. `v(p, w)` is nonincreasing in prices:
`p ≤ p'` (both `≫ 0`) implies `v(p', w) ≤ v(p, w)`, in particular in each `p_l`. -/
theorem proposition_3_D_3_ii_prices {u : (Fin L → ℝ) → ℝ}
    (hcont : ContinuousOn u (nonnegOrthant L)) {p p' : Fin L → ℝ} (hp : StrictlyPositive p)
    (hp' : StrictlyPositive p') (hpp : p ≤ p') {w : ℝ} (hw : 0 ≤ w) :
    indirectUtility u p' w ≤ indirectUtility u p w := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hcont hp' hw
  rw [indirectUtility_eq_of_mem hx]
  apply le_indirectUtility hcont hp
  refine ⟨hx.1.1, le_trans ?_ hx.1.2⟩
  exact dotProduct_le_dotProduct_of_nonneg_right hpp fun l => hx.1.1 l

/-- The price-wealth domain `{(p, w) : p ≫ 0, w > 0}`. -/
def pwDomainSet (L : ℕ) : Set ((Fin L → ℝ) × ℝ) := {q | PWDomain q.1 q.2}

/-- The price-wealth domain is convex. -/
theorem convex_pwDomainSet (L : ℕ) : Convex ℝ (pwDomainSet L) := by
  intro q hq q' hq' a b ha hb hab
  refine ⟨fun l => ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hq.1 l)) (mul_nonneg hb (hq'.1 l).le)
    · subst ha'
      simp only [zero_add] at hab
      subst hab
      simpa using hq'.1 l
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hq.2) (mul_nonneg hb hq'.2.le)
    · subst ha'
      simp only [zero_add] at hab
      subst hab
      simpa using hq'.2

/-- **Proposition 3.D.3(iii)** (MWG, pp. 56-57). For a continuous `u`, the indirect utility
function is quasiconvex in `(p, w)` on `(p, w) ≫ 0`: `{(p, w) : v(p, w) ≤ v̄}` is convex.
(Footnote 11: no quasiconcavity of `u` is needed.) -/
theorem proposition_3_D_3_iii {u : (Fin L → ℝ) → ℝ} (hcont : ContinuousOn u (nonnegOrthant L)) :
    QuasiconvexOn ℝ (pwDomainSet L) (fun q => indirectUtility u q.1 q.2) := by
  intro t q hq q' hq' a b ha hb hab
  refine ⟨convex_pwDomainSet L hq.1 hq'.1 ha hb hab, ?_⟩
  simp only
  refine csSup_le ⟨u 0, 0, zero_mem_budgetSet _ (by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hq.1.2.le) (mul_nonneg hb hq'.1.2.le)), rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hspend : a * (q.1 ⬝ᵥ x) + b * (q'.1 ⬝ᵥ x) ≤ a * q.2 + b * q'.2 := by
    have := hx.2
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, add_dotProduct,
      smul_dotProduct, smul_eq_mul] at this
    exact this
  by_cases h1 : q.1 ⬝ᵥ x ≤ q.2
  · exact (le_indirectUtility hcont hq.1.1 ⟨hx.1, h1⟩).trans hq.2
  · have h2 : q'.1 ⬝ᵥ x ≤ q'.2 := by
      by_contra h2
      push Not at h1 h2
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith
      · subst ha'
        simp only [zero_add] at hab
        subst hab
        linarith
    exact (le_indirectUtility hcont hq'.1.1 ⟨hx.1, h2⟩).trans hq'.2

/-- Our indirect utility is Kreps's `IndirectUtility` of the restricted utility. -/
theorem indirectUtility_eq_kreps (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ)
    (hp : StrictlyPositive p) (w : ℝ) (hw : 0 ≤ w) :
    indirectUtility u p w =
      Kreps.ProducerConsumerSurplus.ConsumerDemand.IndirectUtility (fun a :
        Kreps.ProducerConsumerSurplus.ConsumerDemand.NonnegativeOrthant L =>
        u a.1) ⟨p, hp⟩ (⟨w, hw⟩ : NNReal) := by
  unfold indirectUtility indirectUtilityOn
    Kreps.ProducerConsumerSurplus.ConsumerDemand.IndirectUtility
  congr 1
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, fun l => hx.1 l⟩, hx.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.1, ⟨fun l => a.2 l, ha⟩, rfl⟩

/-- **Proposition 3.D.3(iv)** (MWG, p. 56). For a continuous `u`, the indirect utility function
is continuous on `(p, w) ≫ 0`. The book omits the proof; this is Berge's theorem of the
maximum, applied through Kreps's Proposition 3.3. -/
theorem proposition_3_D_3_iv {u : (Fin L → ℝ) → ℝ} (hcont : ContinuousOn u (nonnegOrthant L)) :
    ContinuousOn (fun q : (Fin L → ℝ) × ℝ => indirectUtility u q.1 q.2) (pwDomainSet L) := by
  have hu' : Continuous (fun a : Kreps.ProducerConsumerSurplus.ConsumerDemand.NonnegativeOrthant L
    => u a.1) := by
    have := (continuousOn_iff_continuous_domRestrict.mp hcont)
    exact this.comp (continuous_subtype_val.subtype_mk
      fun (a : Kreps.ProducerConsumerSurplus.ConsumerDemand.NonnegativeOrthant L) => fun l => a.2 l)
  have hK := (Kreps.ProducerConsumerSurplus.ConsumerDemand.consumer_maximum_theorem hu').2.2.2
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : pwDomainSet L → Kreps.ProducerConsumerSurplus.ConsumerDemand.PriceIncome L :=
    fun q => (⟨q.1.1, q.2.1⟩, Real.toNNReal q.1.2)
  have hφ : Continuous φ :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_real_toNNReal.comp (continuous_snd.comp continuous_subtype_val))
  convert hK.comp hφ using 1
  funext q
  simp only [Set.domRestrict_apply, Function.comp_apply, φ]
  rw [indirectUtility_eq_kreps u q.1.1 q.2.1 q.1.2 q.2.2.le]
  congr
  exact (max_eq_left q.2.2.le).symm

/-- **Section 3.D** (MWG, p. 57). The indirect utility depends on the representation: for a
strictly increasing `f`, the indirect utility of `f ∘ u` is `f ∘ v` (whenever the UMP has a
solution). -/
theorem indirectUtility_comp {u : (Fin L → ℝ) → ℝ} {f : ℝ → ℝ} (hf : StrictMono f)
    {p : Fin L → ℝ} {w : ℝ} (hne : (walrasianDemand u p w).Nonempty) :
    indirectUtility (f ∘ u) p w = f (indirectUtility u p w) := by
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ walrasianDemand (f ∘ u) p w :=
    ⟨hx.1, fun y hy => hf.monotone (hx.2 y hy)⟩
  rw [indirectUtility_eq_of_mem hx', indirectUtility_eq_of_mem hx, Function.comp_apply]

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpBasic.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# The expenditure minimization problem

MWG, Section 3.E, pp. 57-63, and Exercises 3.E.1, 3.E.3, 3.E.4 (pp. 61, 98).

* The EMP `min p·x` subject to `x ∈ ℝ^L_+`, `u(x) ≥ ū`; its constraint set
  `empConstraintSet u ū`, the Hicksian demand correspondence `hicksianDemand u p ū` (the set of
  solutions) and the expenditure function `expenditure u p ū`. The expenditure function is by
  definition the support function of the constraint set (Section 3.F, p. 66).
* Existence (Exercise 3.E.3), Proposition 3.E.1 (UMP and EMP are dual), Proposition 3.E.2(i)-(iii)
  (homogeneity, monotonicity, concavity), the relations (3.E.1) and (3.E.4), Proposition 3.E.3
  (homogeneity, no excess utility, convexity/uniqueness = Exercise 3.E.4) and Proposition 3.E.4
  (the compensated law of demand, for arbitrary selections).
* Exercise 3.E.1: the first-order conditions (3.E.2)-(3.E.3) hold with multiplier `1/λ`, `λ` the
  UMP multiplier at wealth `p·x*`, whenever `λ > 0`; without a constraint qualification they can
  fail (`exercise_3_E_1_counterexample`, correction B2).
* Exercise 3.E.4 as printed ("if `u` is strictly convex") is false; the corrected statement
  (strictly convex `≿`) is proved (correction B3).
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties
  Filter Topology

variable {L : ℕ}

/-- **Section 3.E** (MWG, p. 58). The constraint set `{x ∈ ℝ^L_+ : u(x) ≥ ū}` of the EMP. -/
def empConstraintSet (u : (Fin L → ℝ) → ℝ) (ub : ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ nonnegOrthant L ∧ ub ≤ u x}

/-- **Section 3.E** (MWG, pp. 60-61). The Hicksian (compensated) demand correspondence
`h(p, ū)`: the solutions of the EMP `min p·x` s.t. `x ≥ 0`, `u(x) ≥ ū`. -/
def hicksianDemand (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) : Set (Fin L → ℝ) :=
  supportArgmin (empConstraintSet u ub) p

/-- **Section 3.E** (MWG, p. 59). The expenditure function `e(p, ū)`, the value of the EMP. It
is the support function of `{x ∈ ℝ^L_+ : u(x) ≥ ū}` (MWG, p. 66). -/
noncomputable def expenditure (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) : ℝ :=
  supportFn (empConstraintSet u ub) p

/-- **Section 3.F** (MWG, p. 66). The expenditure function is the support function of
`{x ∈ ℝ^L_+ : u(x) ≥ ū}`. -/
theorem expenditure_eq_supportFn (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) :
    expenditure u p ub = supportFn (empConstraintSet u ub) p := rfl

/-- Membership in `h(p, ū)`, unfolded. -/
theorem mem_hicksianDemand_iff (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ)
    (x : Fin L → ℝ) : x ∈ hicksianDemand u p ub ↔
      (x ∈ nonnegOrthant L ∧ ub ≤ u x) ∧
        ∀ y, y ∈ nonnegOrthant L → ub ≤ u y → p ⬝ᵥ x ≤ p ⬝ᵥ y :=
  ⟨fun h => ⟨h.1, fun y hy hu => h.2 y ⟨hy, hu⟩⟩, fun h => ⟨h.1, fun y hy => h.2 y hy.1 hy.2⟩⟩

/-- The nonnegative orthant is closed. -/
theorem exp_isClosed_nonnegOrthant (L : ℕ) : IsClosed (nonnegOrthant L) := by
  have : nonnegOrthant L = ⋂ l : Fin L, {x : Fin L → ℝ | 0 ≤ x l} := by
    ext x; simp [nonnegOrthant]
  rw [this]
  exact isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)

/-- The EMP constraint set of a utility continuous on `ℝ^L_+` is closed. -/
theorem isClosed_empConstraintSet {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) (ub : ℝ) : IsClosed (empConstraintSet u ub) :=
  hu.preimage_isClosed_of_isClosed (exp_isClosed_nonnegOrthant L) isClosed_Ici

/-- With `p ≥ 0`, expenditure on bundles of `ℝ^L_+` is bounded below by `0`. -/
theorem exp_bddBelow {u : (Fin L → ℝ) → ℝ} {p : Fin L → ℝ} (hp : StrictlyPositive p)
    (ub : ℝ) : BddBelow ((fun x => p ⬝ᵥ x) '' empConstraintSet u ub) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hp l).le (hx.1 l)

/-- `e(p, ū) ≥ 0` for `p ≫ 0`. -/
theorem expenditure_nonneg (u : (Fin L → ℝ) → ℝ) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    (ub : ℝ) : 0 ≤ expenditure u p ub := by
  rcases (empConstraintSet u ub).eq_empty_or_nonempty with h | h
  · simp [expenditure, supportFn, h]
  · exact le_supportFn h fun x hx => Finset.sum_nonneg fun l _ => mul_nonneg (hp l).le (hx.1 l)

/-- `p·x > 0` for `p ≫ 0` and a nonzero `x ≥ 0`. -/
theorem exp_dotProduct_pos {p x : Fin L → ℝ} (hp : StrictlyPositive p)
    (hx : x ∈ nonnegOrthant L) (hne : x ≠ 0) : 0 < p ⬝ᵥ x := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hp k).le (hx k))
    ⟨l, Finset.mem_univ l, mul_pos (hp l) (lt_of_le_of_ne (hx l) (Ne.symm hl))⟩

/-- The scaling step used in the proofs of Propositions 3.E.1(ii), 3.E.2(ii) and 3.E.3(ii)
(MWG, pp. 59, 61): if `u` is continuous on `ℝ^L_+` and `u(y) > t`, then `u(αy) > t` for some
`α ∈ (0, 1)`. -/
theorem exp_exists_scale_down {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {y : Fin L → ℝ} (hy : y ∈ nonnegOrthant L) {t : ℝ} (ht : t < u y) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ t < u (α • y) := by
  have hpath : Tendsto (fun α : ℝ => α • y) (𝓝[<] 1) (𝓝[nonnegOrthant L] y) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have : Tendsto (fun α : ℝ => α • y) (𝓝 1) (𝓝 ((1 : ℝ) • y)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα l
      exact mul_nonneg hα.1.le (hy l)
  have hlim := ((hu y hy).tendsto.comp hpath).eventually (lt_mem_nhds ht)
  have hI : ∀ᶠ α in 𝓝[<] (1 : ℝ), α ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨α, hα, hlt⟩ := (hI.and hlim).exists
  exact ⟨α, hα.1, hα.2, hlt⟩

/-- **Exercise 3.E.3** (MWG, pp. 59, 98). A solution to the EMP exists if `p ≫ 0`, `u` is
continuous and some `x ∈ ℝ^L_+` has `u(x) ≥ ū`. -/
theorem exercise_3_E_3 {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ}
    (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) : (hicksianDemand u p ub).Nonempty := by
  obtain ⟨x0, hx0, hux0⟩ := hne
  set S := budgetSet p (p ⬝ᵥ x0) ∩ empConstraintSet u ub
  have hS : IsCompact S := (isCompact_budgetSet hp _).inter_right (isClosed_empConstraintSet hu ub)
  have hSne : S.Nonempty := ⟨x0, ⟨hx0, le_rfl⟩, hx0, hux0⟩
  obtain ⟨x, hxS, hmin⟩ :=
    hS.exists_isMinOn hSne (by fun_prop : Continuous fun y => p ⬝ᵥ y).continuousOn
  refine ⟨x, hxS.2, fun y hy => ?_⟩
  by_cases hy0 : p ⬝ᵥ y ≤ p ⬝ᵥ x0
  · exact hmin ⟨⟨hy.1, hy0⟩, hy⟩
  · exact hxS.1.2.trans (not_le.mp hy0).le

/-- At `p ≫ 0` the expenditure function is attained: `e(p, ū) = p·x` for `x ∈ h(p, ū)`. -/
theorem expenditure_eq_of_mem {u : (Fin L → ℝ) → ℝ} {p : Fin L → ℝ} {ub : ℝ}
    {x : Fin L → ℝ} (hx : x ∈ hicksianDemand u p ub) : expenditure u p ub = p ⬝ᵥ x :=
  supportFn_eq_of_mem_argmin hx

/-- **Proposition 3.E.1(i)** (MWG, p. 58). If `x*` solves the UMP at `p ≫ 0` and wealth `w`,
then `x*` solves the EMP with required utility `u(x*)`, and the minimized expenditure is `w`.
(Uses local nonsatiation; `w > 0` is not needed.) -/
theorem proposition_3_E_1_i {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hu : RepresentsOn (nonnegOrthant L) u r) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p w) :
    x ∈ hicksianDemand u p (u x) ∧ expenditure u p (u x) = w := by
  have hxh : x ∈ hicksianDemand u p (u x) := by
    refine ⟨⟨hx.1.1, le_rfl⟩, fun y hy => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨z, hz, hpz, hs⟩ := exists_better_affordable hlns p hy.1 (hlt.trans_le hx.1.2)
    have h1 := hx.2 z ⟨hz, hpz.le⟩
    have h2 := (hu.strict_iff hz hy.1).mp hs
    linarith [hy.2]
  exact ⟨hxh, (expenditure_eq_of_mem hxh).trans (proposition_3_D_2_ii hu hlns hx)⟩

/-- **Proposition 3.E.3(ii)** (MWG, p. 61). No excess utility: if `u` is continuous on `ℝ^L_+`,
`p ≫ 0` and `ū ≥ u(0)`, every `x ∈ h(p, ū)` has `u(x) = ū`. (The book's standing assumption is
`ū > u(0)`; local nonsatiation is not used.) -/
theorem proposition_3_E_3_ii {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : u 0 ≤ ub) {x : Fin L → ℝ}
    (hx : x ∈ hicksianDemand u p ub) : u x = ub := by
  by_contra hne
  have hgt : ub < u x := lt_of_le_of_ne hx.1.2 (Ne.symm hne)
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith
  obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hx.1.1 hgt
  have hmem : α • x ∈ empConstraintSet u ub :=
    ⟨fun l => mul_nonneg hα0.le (hx.1.1 l), hα.le⟩
  have h1 := hx.2 _ hmem
  have hpos := exp_dotProduct_pos hp hx.1.1 hx0
  rw [dotProduct_smul, smul_eq_mul] at h1
  nlinarith

/-- **Proposition 3.E.1(ii)** (MWG, p. 58). If `x*` solves the EMP at `p ≫ 0` with required
utility `ū > u(0)`, then `x*` solves the UMP at wealth `p·x*`, and the maximized utility is
`ū`. -/
theorem proposition_3_E_1_ii {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : u 0 < ub) {x : Fin L → ℝ}
    (hx : x ∈ hicksianDemand u p ub) :
    x ∈ walrasianDemand u p (p ⬝ᵥ x) ∧ indirectUtility u p (p ⬝ᵥ x) = ub := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith [hx.1.2]
  have hpos := exp_dotProduct_pos hp hx.1.1 hx0
  have hxw : x ∈ walrasianDemand u p (p ⬝ᵥ x) := by
    refine ⟨⟨hx.1.1, le_rfl⟩, fun y hy => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hy.1 hlt
    have hmem : α • y ∈ empConstraintSet u ub :=
      ⟨fun l => mul_nonneg hα0.le (hy.1 l), hx.1.2.trans hα.le⟩
    have h1 := hx.2 _ hmem
    rw [dotProduct_smul, smul_eq_mul] at h1
    have h2 : α * p ⬝ᵥ y ≤ α * p ⬝ᵥ x := mul_le_mul_of_nonneg_left hy.2 hα0.le
    nlinarith
  exact ⟨hxw, (indirectUtility_eq_of_mem hxw).trans (proposition_3_E_3_ii hu hp hub.le hx)⟩

/-- **Proposition 3.E.3(i)** (MWG, p. 61). `h(αp, ū) = h(p, ū)` for `α > 0`. -/
theorem proposition_3_E_3_i (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) {α : ℝ}
    (hα : 0 < α) : hicksianDemand u (α • p) ub = hicksianDemand u p ub := by
  ext x
  simp only [hicksianDemand, supportArgmin, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy => le_of_mul_le_mul_left (h y hy) hα⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy => mul_le_mul_of_nonneg_left (h y hy) hα.le⟩

/-- **Proposition 3.E.3(iii)** and **Exercise 3.E.4**, first part (MWG, pp. 61, 98). If `u` is
quasiconcave on `ℝ^L_+` (i.e. `≿` is convex), `h(p, ū)` is convex. -/
theorem exercise_3_E_4_convex {u : (Fin L → ℝ) → ℝ} (hq : QuasiconcaveOn ℝ (nonnegOrthant L) u)
    (p : Fin L → ℝ) (ub : ℝ) : Convex ℝ (hicksianDemand u p ub) := by
  intro x hx y hy a b ha hb hab
  have hK : Convex ℝ (empConstraintSet u ub) := hq ub
  have hxy : p ⬝ᵥ x = p ⬝ᵥ y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  refine ⟨hK hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [← hxy, ← add_mul, hab, one_mul]
  exact hx.2 z hz

/-- **Proposition 3.E.3(iii)** and **Exercise 3.E.4**, second part (corrected; MWG, pp. 61,
98). If `u` is continuous and strictly quasiconcave on `ℝ^L_+` (i.e. `≿` is strictly convex)
and `p ≫ 0`, then `h(p, ū)` has at most one element. -/
theorem exercise_3_E_4_unique {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    (ub : ℝ) : (hicksianDemand u p ub).Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hxy : p ⬝ᵥ x = p ⬝ᵥ y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  set z : Fin L → ℝ := (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y with hz
  have hz0 : z ∈ nonnegOrthant L := convex_nonnegOrthant L hx.1.1 hy.1.1 (by norm_num)
    (by norm_num) (by norm_num)
  have hlt : ub < u z := hq.2 x hx.1.1 y hy.1.1 hne (1 / 2) (by norm_num) (by norm_num) ub
    hx.1.2 hy.1.2
  have hpz : p ⬝ᵥ z = p ⬝ᵥ x := by
    rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hxy]
    ring
  have hzne : z ≠ 0 := by
    intro h
    have hx0 : p ⬝ᵥ x = 0 := by rw [← hpz, h, dotProduct_zero]
    have : x = 0 := by
      by_contra hx0'
      exact (exp_dotProduct_pos hp hx.1.1 hx0').ne' hx0
    have : y = 0 := by
      by_contra hy0'
      exact (exp_dotProduct_pos hp hy.1.1 hy0').ne' (hxy ▸ hx0)
    exact hne (by simp_all)
  obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hz0 hlt
  have hmem : α • z ∈ empConstraintSet u ub := ⟨fun l => mul_nonneg hα0.le (hz0 l), hα.le⟩
  have h1 := hx.2 _ hmem
  have hpos := exp_dotProduct_pos hp hz0 hzne
  rw [dotProduct_smul, smul_eq_mul, hpz] at h1
  rw [hpz] at hpos
  nlinarith

/-- **Proposition 3.E.3(iii)** (MWG, p. 61), in the book's terms: for a continuous `u`
representing `≿` on `ℝ^L_+` and `p ≫ 0`, `h(p, ū)` is convex if `≿` is convex and has at most
one element if `≿` is strictly convex. -/
theorem proposition_3_E_3_iii {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) (ub : ℝ) :
    (PrefConvex (nonnegOrthant L) r → Convex ℝ (hicksianDemand u p ub)) ∧
      (PrefStrictlyConvex (nonnegOrthant L) r → (hicksianDemand u p ub).Subsingleton) :=
  ⟨fun h => exercise_3_E_4_convex
      ((prefConvex_iff_quasiconcaveOn (convex_nonnegOrthant L) hrep).mp h) p ub,
    fun h => exercise_3_E_4_unique hu
      ((prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp h) hp ub⟩

/-- The strictly convex utility `x₁² + x₂²` of correction B3. -/
def exercise_3_E_4_utility (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- **Exercise 3.E.4** (MWG, p. 98) as printed is false (correction B3): `u(x) = x₁² + x₂²` is
a strictly convex function, yet at `p = (1, 1)`, `ū = 1` the EMP has the two solutions `(1, 0)`
and `(0, 1)`. -/
theorem exercise_3_E_4_printed_counterexample :
    StrictConvexOn ℝ (nonnegOrthant 2) exercise_3_E_4_utility ∧
      ![1, 0] ∈ hicksianDemand exercise_3_E_4_utility ![1, 1] 1 ∧
      ![0, 1] ∈ hicksianDemand exercise_3_E_4_utility ![1, 1] 1 ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by
  have hval : ∀ y : Fin 2 → ℝ, (![1, 1] : Fin 2 → ℝ) ⬝ᵥ y = y 0 + y 1 := by
    intro y; simp [dotProduct, Fin.sum_univ_two]
  have hmin : ∀ y : Fin 2 → ℝ, y ∈ empConstraintSet exercise_3_E_4_utility 1 → 1 ≤ y 0 + y 1 := by
    rintro y ⟨hy0, hy⟩
    simp only [exercise_3_E_4_utility] at hy
    have h0 := hy0 0
    have h1 := hy0 1
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_nonnegOrthant 2, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hdl : x 0 - y 0 ≠ 0 ∨ x 1 - y 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hd
      funext i
      fin_cases i <;> simp [h.1, h.2]
    simp only [exercise_3_E_4_utility, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hab' : 0 < a * (1 - a) := mul_pos ha hb
    rcases hdl with h | h
    · have := mul_pos hab' (pow_pos (abs_pos.mpr h) 2)
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x 1 - y 1), mul_nonneg hab'.le (sq_nonneg (x 1 - y 1))]
    · have := mul_pos hab' (pow_pos (abs_pos.mpr h) 2)
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg hab'.le (sq_nonneg (x 0 - y 0))]
  · refine ⟨⟨fun i => by fin_cases i <;> simp, by simp [exercise_3_E_4_utility]⟩, fun y hy => ?_⟩
    rw [hval, hval]
    simpa using hmin y hy
  · refine ⟨⟨fun i => by fin_cases i <;> simp, by simp [exercise_3_E_4_utility]⟩, fun y hy => ?_⟩
    rw [hval, hval]
    simpa using hmin y hy
  · intro h
    have := congrFun h 0
    simp at this

/-- **Proposition 3.E.2(i)** (MWG, p. 59). `e(αp, ū) = α e(p, ū)` for `α > 0`. -/
theorem proposition_3_E_2_i (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) {α : ℝ}
    (hα : 0 < α) : expenditure u (α • p) ub = α * expenditure u p ub :=
  supportFn_smul _ p hα.le

/-- **Proposition 3.E.2(ii)** (MWG, p. 59), first half. For `u` continuous on `ℝ^L_+`,
`p ≫ 0` and `u(0) < ū < ū'` with `ū'` attainable, `e(p, ū) < e(p, ū')`. -/
theorem proposition_3_E_2_ii_utility {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub ub' : ℝ} (hub : u 0 < ub) (hlt : ub < ub') (hne : ∃ x ∈ nonnegOrthant L, ub' ≤ u x) :
    expenditure u p ub < expenditure u p ub' := by
  obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp hne
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith [hx.1.2]
  obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hx.1.1 (hlt.trans_le hx.1.2)
  have hmem : α • x ∈ empConstraintSet u ub := ⟨fun l => mul_nonneg hα0.le (hx.1.1 l), hα.le⟩
  have h1 := supportFn_le (exp_bddBelow hp ub) hmem
  rw [dotProduct_smul, smul_eq_mul] at h1
  have hpos := exp_dotProduct_pos hp hx.1.1 hx0
  rw [expenditure_eq_of_mem hx]
  change expenditure u p ub ≤ _ at h1
  nlinarith

/-- **Proposition 3.E.2(ii)** (MWG, p. 59), second half. `e(p, ū)` is nondecreasing in prices:
`p ≤ p'` (both `≫ 0`) implies `e(p, ū) ≤ e(p', ū)`. -/
theorem proposition_3_E_2_ii_prices (u : (Fin L → ℝ) → ℝ) {p p' : Fin L → ℝ}
    (hp : StrictlyPositive p) (hpp : p ≤ p') (ub : ℝ) :
    expenditure u p ub ≤ expenditure u p' ub := by
  rcases (empConstraintSet u ub).eq_empty_or_nonempty with h | h
  · simp [expenditure, supportFn, h]
  apply le_supportFn h
  intro x hx
  exact (supportFn_le (exp_bddBelow hp ub) hx).trans
    (dotProduct_le_dotProduct_of_nonneg_right hpp hx.1)

/-- The set of strictly positive price vectors is convex. -/
theorem exp_convex_strictlyPositive (L : ℕ) : Convex ℝ {p : Fin L → ℝ | StrictlyPositive p} := by
  intro p hp p' hp' a b ha hb hab l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp l)) (mul_nonneg hb (hp' l).le)
  · subst ha'
    simp only [zero_add] at hab
    subst hab
    simpa using hp' l

/-- **Proposition 3.E.2(iii)** (MWG, p. 60). `e(p, ū)` is concave in `p` on `{p ≫ 0}`. -/
theorem proposition_3_E_2_iii (u : (Fin L → ℝ) → ℝ) (ub : ℝ) :
    ConcaveOn ℝ {p : Fin L → ℝ | StrictlyPositive p} (fun p => expenditure u p ub) := by
  rcases (empConstraintSet u ub).eq_empty_or_nonempty with h | h
  · have : (fun p => expenditure u p ub) = fun _ => 0 := by
      funext p; simp [expenditure, supportFn, h]
    rw [this]
    exact concaveOn_const 0 (exp_convex_strictlyPositive L)
  · exact (supportFn_concaveOn h).subset (fun p hp => exp_bddBelow hp ub)
      (exp_convex_strictlyPositive L)

/-- **Section 3.E** (MWG, p. 60; Figure 3.E.2(a)). The graph of `e(·, ū)` lies below the linear
function `p ↦ p·x̄` and touches it at `p̄`, for `x̄ ∈ h(p̄, ū)`. -/
theorem expenditure_le_linear {u : (Fin L → ℝ) → ℝ} {p₀ p : Fin L → ℝ} {ub : ℝ}
    {x : Fin L → ℝ} (hx : x ∈ hicksianDemand u p₀ ub) (hp : StrictlyPositive p) :
    expenditure u p ub ≤ p ⬝ᵥ x ∧ expenditure u p₀ ub = p₀ ⬝ᵥ x :=
  ⟨supportFn_le (exp_bddBelow hp ub) hx.1, expenditure_eq_of_mem hx⟩

/-- **Equation (3.E.1)** (MWG, p. 60), first identity: `e(p, v(p, w)) = w` for `p ≫ 0`,
`w ≥ 0`. -/
theorem equation_3_E_1_left {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {w : ℝ} (hw : 0 ≤ w) : expenditure u p (indirectUtility u p w) = w := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hw
  rw [indirectUtility_eq_of_mem hx]
  exact (proposition_3_E_1_i hrep hlns hx).2

/-- **Equation (3.E.1)** (MWG, p. 60), second identity: `v(p, e(p, ū)) = ū` for `p ≫ 0`,
`ū > u(0)` attainable. -/
theorem equation_3_E_1_right {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : u 0 < ub)
    (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) : indirectUtility u p (expenditure u p ub) = ub := by
  obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp hne
  rw [expenditure_eq_of_mem hx]
  exact (proposition_3_E_1_ii hu hp hub hx).2

/-- `v(p, w) ≥ u(0)` for `w ≥ 0`. -/
theorem exp_indirectUtility_ge_zero {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ}
    (hw : 0 ≤ w) : u 0 ≤ indirectUtility u p w :=
  le_indirectUtility hu hp (zero_mem_budgetSet p hw)

/-- **Equation (3.E.4)** (MWG, p. 62), first identity: `h(p, ū) = x(p, e(p, ū))` for
`p ≫ 0`, `ū > u(0)` attainable. -/
theorem equation_3_E_4_left {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub : ℝ} (hub : u 0 < ub) (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) :
    hicksianDemand u p ub = walrasianDemand u p (expenditure u p ub) := by
  ext y
  constructor
  · intro hy
    rw [expenditure_eq_of_mem hy]
    exact (proposition_3_E_1_ii hu hp hub hy).1
  · intro hy
    have h1 := proposition_3_E_1_i hrep hlns hy
    have h2 : u y = ub := by
      rw [← indirectUtility_eq_of_mem hy]
      exact equation_3_E_1_right hu hp hub hne
    rw [← h2]
    exact h1.1

/-- **Equation (3.E.4)** (MWG, p. 62), second identity: `x(p, w) = h(p, v(p, w))` for
`p ≫ 0`, `w ≥ 0`. -/
theorem equation_3_E_4_right {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {w : ℝ} (hw : 0 ≤ w) :
    walrasianDemand u p w = hicksianDemand u p (indirectUtility u p w) := by
  ext y
  constructor
  · intro hy
    rw [indirectUtility_eq_of_mem hy]
    exact (proposition_3_E_1_i hrep hlns hy).1
  · intro hy
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hw
    have hv := indirectUtility_eq_of_mem hx
    have he : p ⬝ᵥ y = w := by
      rw [← expenditure_eq_of_mem hy]
      exact equation_3_E_1_left hrep hu hlns hp hw
    have hyx : y ∈ hicksianDemand u p (u x) := hv ▸ hy
    -- `y` is affordable at `w` and gives utility at least `u(x)`
    refine ⟨⟨hy.1.1, he.le⟩, fun z hz => ?_⟩
    have := hx.2 z hz
    rw [hv] at hy
    exact this.trans hyx.1.2

/-- **Proposition 3.E.4** (MWG, p. 62), the compensated law of demand (3.E.5): for any
`h' ∈ h(p', ū)` and `h'' ∈ h(p'', ū)`, `(p'' - p')·(h'' - h') ≤ 0`. (Single-valuedness, assumed
in the book, is not needed.) -/
theorem proposition_3_E_4 (u : (Fin L → ℝ) → ℝ) {p' p'' : Fin L → ℝ} {ub : ℝ}
    {h' h'' : Fin L → ℝ} (h1 : h' ∈ hicksianDemand u p' ub)
    (h2 : h'' ∈ hicksianDemand u p'' ub) : (p'' - p') ⬝ᵥ (h'' - h') ≤ 0 := by
  have a := h2.2 h' h1.1
  have b := h1.2 h'' h2.1
  simp only [sub_dotProduct, dotProduct_sub]
  linarith

/-- **Section 3.E** (MWG, p. 63). Compensated own-price effects are nonpositive: if only `p_l`
changes, `(p''_l - p'_l)(h_l(p'', ū) - h_l(p', ū)) ≤ 0`. -/
theorem compensated_own_price (u : (Fin L → ℝ) → ℝ) {p' p'' : Fin L → ℝ} {ub : ℝ} {l : Fin L}
    (hother : ∀ k, k ≠ l → p'' k = p' k) {h' h'' : Fin L → ℝ}
    (h1 : h' ∈ hicksianDemand u p' ub) (h2 : h'' ∈ hicksianDemand u p'' ub) :
    (p'' l - p' l) * (h'' l - h' l) ≤ 0 := by
  have := proposition_3_E_4 u h1 h2
  have hsum : (p'' - p') ⬝ᵥ (h'' - h') = (p'' l - p' l) * (h'' l - h' l) := by
    rw [dotProduct, Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [hother k hk]
    · simp
  linarith

/-- **Exercise 3.E.1** (MWG, p. 61). At a solution `x*` of the EMP with `ū > u(0)` and `p ≫ 0`,
if `u` is differentiable at `x*`, the UMP conditions (3.D.1) hold at wealth `p·x*` with some
`λ ≥ 0`; whenever `λ > 0` the EMP conditions (3.E.2)-(3.E.3) hold with multiplier `1/λ`:
`p ≥ (1/λ)∇u(x*)` and `x*·[p - (1/λ)∇u(x*)] = 0`. -/
theorem exercise_3_E_1 {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {u' : (Fin L → ℝ) →L[ℝ] ℝ} {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ}
    (hub : u 0 < ub) {x : Fin L → ℝ} (hx : x ∈ hicksianDemand u p ub)
    (hd : HasFDerivAt u u' x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (∀ l, gradientVec u' l ≤ lam * p l ∧
      (0 < x l → gradientVec u' l = lam * p l)) ∧
      (0 < lam → (∀ l, (1 / lam) * gradientVec u' l ≤ p l) ∧
        x ⬝ᵥ (p - (1 / lam) • gradientVec u') = 0) := by
  obtain ⟨lam, hlam, hkt⟩ := ump_kuhn_tucker hp (proposition_3_E_1_ii hu hp hub hx).1 hd
  refine ⟨lam, hlam, hkt, fun hpos => ⟨fun l => ?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos, mul_comm]
    exact (hkt l).1
  · simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases (hx.1.1 l).lt_or_eq with h | h
    · rw [(hkt l).2 h]
      field_simp
      ring
    · rw [← h]; ring

/-- **Exercise 3.E.1** (MWG, p. 61), the multiplier is positive when some consumed good has a
nonzero marginal utility. -/
theorem exercise_3_E_1_lam_pos {u' : (Fin L → ℝ) →L[ℝ] ℝ} {p x : Fin L → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hkt : ∀ l, 0 < x l → gradientVec u' l = lam * p l) {l : Fin L}
    (hl : 0 < x l) (hg : gradientVec u' l ≠ 0) : 0 < lam := by
  rcases hlam.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hg
    rw [hkt l hl, ← h, zero_mul]

/-- **Exercise 3.E.1** (MWG, p. 61): without a constraint qualification (3.E.2)-(3.E.3) can
fail (correction B2). For `L = 1`, `u(x) = (x - 1)³` (continuous, strictly increasing, hence
locally nonsatiated), `p = 1`, `ū = 0 > u(0) = -1`: `h(p, ū) = {1}` and `u'(1) = 0`, so
`x*·[p - λ u'(x*)] = 1 ≠ 0` for every `λ`. -/
theorem exercise_3_E_1_counterexample :
    let u : (Fin 1 → ℝ) → ℝ := fun x => (x 0 - 1) ^ 3
    u 0 < 0 ∧ (1 : Fin 1 → ℝ) ∈ hicksianDemand u 1 0 ∧
      HasFDerivAt u (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 1 ∧
      ∀ lam : ℝ, (1 : Fin 1 → ℝ) ⬝ᵥ (1 - lam • gradientVec (0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) ≠ 0 := by
  intro u
  refine ⟨by norm_num [u], ⟨⟨fun _ => zero_le_one, by norm_num [u]⟩, fun y hy => ?_⟩, ?_, ?_⟩
  · have h1 : 0 ≤ (y 0 - 1) ^ 3 := hy.2
    have h2 : 1 ≤ y 0 := by
      by_contra h
      push Not at h
      have : (y 0 - 1) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
      linarith
    simpa [dotProduct] using h2
  · have hd : HasFDerivAt (fun x : Fin 1 → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) 1 :=
      hasFDerivAt_apply 0 1
    have := ((hd.sub_const 1).pow 3)
    simp only [Pi.one_apply, sub_self] at this
    convert this using 1
    ext v
    simp
  · intro lam
    simp [dotProduct, gradientVec]

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpContinuity.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Continuity of the expenditure function

MWG, Proposition 3.E.2(iv), p. 59 (proof omitted in the book). The expenditure function
`e(p, ū)` of a continuous utility representing a locally nonsatiated `≿` on `ℝ^L_+` is jointly
continuous on `{(p, ū) : p ≫ 0, ū attainable}`.

The proof runs through the indirect utility function (Proposition 3.D.3(iv), proved in part A
with Berge's theorem): for `c ≥ 0`, `c < e(p, ū) ⟺ v(p, c) < ū`, and for `c > 0`,
`e(p, ū) < c ⟺ ū < v(p, c)` (`lt_expenditure_iff`, `expenditure_lt_iff`).
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties
  Filter Topology

variable {L : ℕ}

/-- The domain `{(p, ū) : p ≫ 0, ū ≤ u(x) for some x ∈ ℝ^L_+}` of the expenditure function. -/
def expDomain (u : (Fin L → ℝ) → ℝ) : Set ((Fin L → ℝ) × ℝ) :=
  {z | StrictlyPositive z.1 ∧ ∃ x ∈ nonnegOrthant L, z.2 ≤ u x}

/-- For `c ≥ 0`: `c < e(p, ū) ⟺ v(p, c) < ū`. -/
theorem lt_expenditure_iff {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub c : ℝ} (hc : 0 ≤ c)
    (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) :
    c < expenditure u p ub ↔ indirectUtility u p c < ub := by
  obtain ⟨y, hy⟩ := exercise_3_E_3 hu hp hne
  rw [expenditure_eq_of_mem hy]
  constructor
  · intro hlt
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hc
    rw [indirectUtility_eq_of_mem hx] at hge
    have := hy.2 x ⟨hx.1.1, hge⟩
    linarith [hx.1.2]
  · intro hlt
    by_contra hge
    rw [not_lt] at hge
    have := le_indirectUtility hu hp (⟨hy.1.1, hge⟩ : y ∈ budgetSet p c)
    linarith [hy.1.2]

/-- For `c > 0` and locally nonsatiated `≿`: `e(p, ū) < c ⟺ ū < v(p, c)`. -/
theorem expenditure_lt_iff {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub c : ℝ} (hc : 0 < c) (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) :
    expenditure u p ub < c ↔ ub < indirectUtility u p c := by
  obtain ⟨y, hy⟩ := exercise_3_E_3 hu hp hne
  rw [expenditure_eq_of_mem hy]
  constructor
  · intro hlt
    obtain ⟨z, hz, hpz, hs⟩ := exists_better_affordable hlns p hy.1.1 hlt
    have h1 := (hrep.strict_iff hz hy.1.1).mp hs
    have h2 := le_indirectUtility hu hp (⟨hz, hpz.le⟩ : z ∈ budgetSet p c)
    linarith [hy.1.2]
  · intro hlt
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hc.le
    rw [indirectUtility_eq_of_mem hx] at hlt
    obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hx.1.1 hlt
    have h1 := hy.2 (α • x) ⟨fun l => mul_nonneg hα0.le (hx.1.1 l), hα.le⟩
    rw [dotProduct_smul, smul_eq_mul] at h1
    have h2 := hx.1.2
    nlinarith

/-- `v(p, 0) = u(0)` for `p ≫ 0`: the only affordable bundle is `0`. -/
theorem exp_indirectUtility_zero_wealth (u : (Fin L → ℝ) → ℝ) {p : Fin L → ℝ}
    (hp : StrictlyPositive p) : indirectUtility u p 0 = u 0 := by
  have hb : ∀ x ∈ budgetSet p 0, x = 0 := by
    intro x hx
    by_contra hne
    have := exp_dotProduct_pos hp hx.1 hne
    linarith [hx.2]
  have hmem : (0 : Fin L → ℝ) ∈ walrasianDemand u p 0 :=
    ⟨zero_mem_budgetSet p le_rfl, fun y hy => by rw [hb y hy]⟩
  exact indirectUtility_eq_of_mem hmem

/-- `q ↦ v(q, c)` is continuous at `p ≫ 0` for every `c ≥ 0`. -/
theorem exp_continuousAt_indirectUtility_prices {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) {p : Fin L → ℝ} (hp : StrictlyPositive p) {c : ℝ}
    (hc : 0 ≤ c) : ContinuousAt (fun q => indirectUtility u q c) p := by
  rcases hc.lt_or_eq with hc' | hc'
  · have hopen : IsOpen (pwDomainSet L) := by
      have : pwDomainSet L = {q : (Fin L → ℝ) × ℝ | StrictlyPositive q.1} ∩ {q | 0 < q.2} := by
        ext q; rfl
      rw [this]
      refine IsOpen.inter ?_ (isOpen_lt continuous_const continuous_snd)
      have : {q : (Fin L → ℝ) × ℝ | StrictlyPositive q.1} =
          ⋂ l, {q : (Fin L → ℝ) × ℝ | 0 < q.1 l} := by
        ext q; simp [StrictlyPositive]
      rw [this]
      exact isOpen_iInter_of_finite fun l =>
        isOpen_lt continuous_const ((continuous_apply l).comp continuous_fst)
    have hca : ContinuousAt (fun q : (Fin L → ℝ) × ℝ => indirectUtility u q.1 q.2) (p, c) :=
      (proposition_3_D_3_iv hu).continuousAt (hopen.mem_nhds ⟨hp, hc'⟩)
    exact hca.comp (f := fun q => (q, c)) (continuous_id.prodMk continuous_const).continuousAt
  · subst hc'
    have hopen : IsOpen {q : Fin L → ℝ | StrictlyPositive q} := by
      have : {q : Fin L → ℝ | StrictlyPositive q} = ⋂ l, {q : Fin L → ℝ | 0 < q l} := by
        ext q; simp [StrictlyPositive]
      rw [this]
      exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_apply l)
    apply (continuousAt_const (y := u 0)).congr
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (exp_indirectUtility_zero_wealth u hq).symm

/-- **Proposition 3.E.2(iv)** (MWG, p. 59). For `u` continuous on `ℝ^L_+` representing a
locally nonsatiated `≿`, the expenditure function is jointly continuous in `(p, ū)` on
`{(p, ū) : p ≫ 0, ū attainable}`. (The book omits the proof.) -/
theorem proposition_3_E_2_iv {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) :
    ContinuousOn (fun z : (Fin L → ℝ) × ℝ => expenditure u z.1 z.2) (expDomain u) := by
  rintro ⟨p, ub⟩ ⟨hp, hne⟩
  have hfst : Tendsto (fun z : (Fin L → ℝ) × ℝ => z.1) (𝓝[expDomain u] (p, ub)) (𝓝 p) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun z : (Fin L → ℝ) × ℝ => z.2) (𝓝[expDomain u] (p, ub)) (𝓝 ub) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · simp only at ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ha0.trans_le (expenditure_nonneg u hz.1 z.2)
    have hv : indirectUtility u p a < ub := (lt_expenditure_iff hu hp ha0 hne).mp ha
    have hvt : Tendsto (fun z : (Fin L → ℝ) × ℝ => indirectUtility u z.1 a)
        (𝓝[expDomain u] (p, ub)) (𝓝 (indirectUtility u p a)) :=
      (exp_continuousAt_indirectUtility_prices hu hp ha0).tendsto.comp hfst
    filter_upwards [self_mem_nhdsWithin, hvt.eventually_lt hsnd hv] with z hz hlt
    exact (lt_expenditure_iff hu hz.1 ha0 hz.2).mpr hlt
  · simp only at hb
    have hb0 : 0 < b := (expenditure_nonneg u hp ub).trans_lt hb
    have hv : ub < indirectUtility u p b := (expenditure_lt_iff hrep hu hlns hp hb0 hne).mp hb
    have hvt : Tendsto (fun z : (Fin L → ℝ) × ℝ => indirectUtility u z.1 b)
        (𝓝[expDomain u] (p, ub)) (𝓝 (indirectUtility u p b)) :=
      (exp_continuousAt_indirectUtility_prices hu hp hb0.le).tendsto.comp hfst
    filter_upwards [self_mem_nhdsWithin, hsnd.eventually_lt hvt hv] with z hz hlt
    exact (expenditure_lt_iff hrep hu hlns hz.1 hb0 hz.2).mpr hlt

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandCalculus.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Calculus along price–wealth lines

Supporting lemmas for the differential results of MWG, Sections 2.E–2.F (pp. 27–35). The
book differentiates identities such as `x(αp, αw) - x(p, w) = 0` or `p·x(p, w) = w` "with
respect to" a parameter. Here this is made rigorous: if `(p, w) ↦ x(p, w)` has Fréchet
derivative `D` at `(p, w)`, then along the line `t ↦ (p + t v, w + t c)` the demand has
derivative `D(v, c)`; and an identity holding on the open domain `p ≫ 0, w > 0` holds for all
`t` near `0`, so its derivative vanishes.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

open Filter Topology

/-- Demand along a line `t ↦ (p + t v, w + t c)` has derivative `D(v, c)` at `t₀`, when `D`
is the derivative of `x` at the point `(p + t₀ v, w + t₀ c)`. -/
theorem hasDerivAt_line {L : ℕ} {x : DemandFunction L} {p v : Fin L → ℝ} {w c t₀ : ℝ}
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p + t₀ • v, w + t₀ * c)) :
    HasDerivAt (fun t : ℝ => x (p + t • v) (w + t * c)) (D (v, c)) t₀ := by
  have hγ : HasDerivAt (fun t : ℝ => ((p, w) : (Fin L → ℝ) × ℝ) + t • (v, c)) (v, c) t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const ((v, c) : (Fin L → ℝ) × ℝ)).const_add
      ((p, w) : (Fin L → ℝ) × ℝ)
  have hy : ((p + t₀ • v, w + t₀ * c) : (Fin L → ℝ) × ℝ) = (p, w) + t₀ • (v, c) := by
    simp [smul_eq_mul]
  have := hD.comp_hasDerivAt_of_eq t₀ hγ hy
  convert this using 1
  funext t
  simp [Function.uncurry, smul_eq_mul]


/-- The case `t₀ = 0`: the derivative of demand in direction `(v, c)` at `(p, w)`. -/
theorem hasDerivAt_path {L : ℕ} {x : DemandFunction L} {p : Fin L → ℝ} {w : ℝ}
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (v : Fin L → ℝ) (c : ℝ) :
    HasDerivAt (fun t : ℝ => x (p + t • v) (w + t * c)) (D (v, c)) 0 :=
  hasDerivAt_line (by simpa using hD)

/-- Componentwise form of `hasDerivAt_path`. -/
theorem hasDerivAt_path_apply {L : ℕ} {x : DemandFunction L} {p : Fin L → ℝ} {w : ℝ}
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (v : Fin L → ℝ) (c : ℝ) (l : Fin L) :
    HasDerivAt (fun t : ℝ => x (p + t • v) (w + t * c) l) (D (v, c) l) 0 :=
  hasDerivAt_pi.mp (hasDerivAt_path hD v c) l

/-- A line through a domain point stays in the domain for `t` near `0`. -/
theorem eventually_pwDomain {L : ℕ} {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    (v : Fin L → ℝ) (c : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), PWDomain (p + t • v) (w + t * c) := by
  have hcont : ∀ a b : ℝ, Tendsto (fun t : ℝ => a + t * b) (𝓝 0) (𝓝 a) := by
    intro a b
    have : Continuous (fun t : ℝ => a + t * b) := by fun_prop
    simpa using this.tendsto 0
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l, 0 < (p + t • v) l := by
    rw [Filter.eventually_all]
    intro l
    simpa [smul_eq_mul] using (hcont (p l) (v l)).eventually_const_lt (hd.1 l)
  have hw : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < w + t * c := (hcont w c).eventually_const_lt hd.2
  filter_upwards [hp, hw] with t h1 h2
  exact ⟨h1, h2⟩

/-- A function with a derivative at `a` that is eventually constant near `a` has zero
derivative. -/
theorem hasDerivAt_eq_zero_of_eventually_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {a : ℝ} (hf : HasDerivAt f f' a) (c : E)
    (h : ∀ᶠ t in 𝓝 a, f t = c) : f' = 0 :=
  hf.unique ((hasDerivAt_const a c).congr_of_eventuallyEq h)

/-- If `x` satisfies Walras' law and has derivative `D` at a domain point, then for every
direction `(v, c)`: `v·x(p, w) + p·D(v, c) = c`. This is the derivative of
`p·x(p, w) = w` along `(v, c)`. -/
theorem walras_deriv_identity {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (v : Fin L → ℝ) (c : ℝ) :
    v ⬝ᵥ x p w + p ⬝ᵥ D (v, c) = c := by
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      HasDerivAt (fun t : ℝ => (p l + t * v l) * x (p + t • v) (w + t * c) l)
        (v l * x p w l + p l * D (v, c) l) 0 := by
    intro l _
    have h1 : HasDerivAt (fun t : ℝ => p l + t * v l) (v l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v l)).const_add (p l)
    have h2 := hasDerivAt_path_apply hD v c l
    have := h1.fun_mul h2
    simpa using this
  have hsum := HasDerivAt.fun_sum hterm
  have hc : HasDerivAt (fun t : ℝ => w + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add w
  have hg := hsum.sub hc
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∑ l, (p l + t * v l) * x (p + t • v) (w + t * c) l) - (w + t * c) = 0 := by
    filter_upwards [eventually_pwDomain hd v c] with t ht
    have := hW _ _ ht
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, sub_self]
  have h0 := hasDerivAt_eq_zero_of_eventually_const hg 0 hev
  rw [Finset.sum_add_distrib, sub_eq_zero] at h0
  simpa [dotProduct] using h0

/-- If `x` is homogeneous of degree zero and has derivative `D` at a domain point `(p, w)`,
then `D(p, w) = 0`: the derivative of `α ↦ x(αp, αw)` at `α = 1`. -/
theorem homogeneous_deriv_identity {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) : D (p, w) = 0 := by
  have h := hasDerivAt_path hD p w
  apply hasDerivAt_eq_zero_of_eventually_const h (x p w)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t := by
    have : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => 1 + t) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    exact this.eventually_const_lt one_pos
  filter_upwards [hpos] with t ht
  have e1 : p + t • p = (1 + t) • p := by rw [add_smul, one_smul]
  have e2 : w + t * w = (1 + t) * w := by ring
  rw [e1, e2]
  exact hH p w _ hd ht

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Aggregation.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Implications of homogeneity and Walras' law for price and wealth effects

MWG, Section 2.E, pp. 27–28: Propositions 2.E.1–2.E.3 (equations (2.E.1)–(2.E.7)), the
elasticity forms, and Exercise 2.E.2 (p. 28). Demand is differentiable at the point in
question, in the Fréchet sense (`HasFDerivAt` of `(p, w) ↦ x(p, w)`), at an interior point
`p ≫ 0`, `w > 0`. Elasticities are taken where `x_ℓ(p, w) ≠ 0`, where they are defined.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

/-- **Section 2.E** (MWG, p. 27). The price elasticity `ε_ℓk = (∂x_ℓ/∂p_k)(p_k/x_ℓ)`. -/
noncomputable def priceElasticity {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ))
    (p xv : Fin L → ℝ) (l k : Fin L) : ℝ :=
  priceEffect D l k * (p k / xv l)

/-- **Section 2.E** (MWG, p. 27). The wealth elasticity `ε_ℓw = (∂x_ℓ/∂w)(w/x_ℓ)`. -/
noncomputable def wealthElasticity {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ))
    (w : ℝ) (xv : Fin L → ℝ) (l : Fin L) : ℝ :=
  wealthEffect D l * (w / xv l)

/-- **Exercise 2.E.2** (MWG, p. 28). The budget share `b_ℓ = p_ℓ x_ℓ / w`. -/
noncomputable def budgetShare {L : ℕ} (p xv : Fin L → ℝ) (w : ℝ) (l : Fin L) : ℝ :=
  p l * xv l / w

/-- **Proposition 2.E.1** (MWG, p. 27), equation (2.E.1). If `x` is homogeneous of degree zero
and differentiable at `(p, w)`, then `∑_k (∂x_ℓ/∂p_k) p_k + (∂x_ℓ/∂w) w = 0` for every `ℓ`. -/
theorem proposition_2_E_1 {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (l : Fin L) :
    ∑ k, priceEffect D l k * p k + wealthEffect D l * w = 0 := by
  rw [← deriv_apply_eq, homogeneous_deriv_identity hH hd hD]
  rfl

/-- **Proposition 2.E.1** (MWG, p. 27), matrix form (2.E.2): `D_p x(p, w) p + D_w x(p, w) w = 0`.
-/
theorem proposition_2_E_1_matrix {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    Matrix.mulVec (priceJacobian D) p + w • wealthJacobian D = 0 := by
  rw [← deriv_apply_eq_mulVec, homogeneous_deriv_identity hH hd hD]

/-- **Proposition 2.E.1** (MWG, p. 27), elasticity form (2.E.3):
`∑_k ε_ℓk(p, w) + ε_ℓw(p, w) = 0` (elasticities are meaningful where `x_ℓ(p, w) ≠ 0`; where
`x_ℓ(p, w) = 0` Lean's convention `a/0 = 0` makes both sides zero, so no hypothesis is needed).
-/
theorem proposition_2_E_1_elasticity {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (l : Fin L) :
    ∑ k, priceElasticity D p (x p w) l k + wealthElasticity D w (x p w) l = 0 := by
  have h := proposition_2_E_1 hH hd hD l
  simp only [priceElasticity, wealthElasticity, mul_div_assoc']
  rw [← Finset.sum_div, ← add_div, h, zero_div]

/-- **Proposition 2.E.2** (MWG, p. 28), equation (2.E.4) (Cournot aggregation). If `x`
satisfies Walras' law and is differentiable at `(p, w)`, then
`∑_ℓ p_ℓ (∂x_ℓ/∂p_k) + x_k(p, w) = 0` for every `k`. -/
theorem proposition_2_E_2 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (k : Fin L) :
    ∑ l, p l * priceEffect D l k + x p w k = 0 := by
  have h := walras_deriv_identity hW hd hD (Pi.single k 1) 0
  rw [single_dotProduct, one_mul] at h
  simpa [dotProduct, priceEffect, add_comm] using h

/-- **Proposition 2.E.2** (MWG, p. 28), matrix form (2.E.5): `p·D_p x(p, w) + x(p, w)ᵀ = 0ᵀ`.
-/
theorem proposition_2_E_2_matrix {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    Matrix.vecMul p (priceJacobian D) + x p w = 0 := by
  funext k
  simpa [Matrix.vecMul, dotProduct, priceJacobian] using proposition_2_E_2 hW hd hD k

/-- **Proposition 2.E.3** (MWG, p. 28), equation (2.E.6) (Engel aggregation). If `x` satisfies
Walras' law and is differentiable at `(p, w)`, then `∑_ℓ p_ℓ (∂x_ℓ/∂w) = 1`. -/
theorem proposition_2_E_3 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    ∑ l, p l * wealthEffect D l = 1 := by
  have h := walras_deriv_identity hW hd hD 0 1
  simpa [dotProduct, wealthEffect] using h

/-- **Proposition 2.E.3** (MWG, p. 28), matrix form (2.E.7): `p·D_w x(p, w) = 1`. -/
theorem proposition_2_E_3_matrix {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) : p ⬝ᵥ wealthJacobian D = 1 :=
  proposition_2_E_3 hW hd hD

/-- **Exercise 2.E.2** (MWG, p. 28), first formula. With Walras' law and every
`x_ℓ(p, w) ≠ 0`: `∑_ℓ b_ℓ ε_ℓk + b_k = 0`. -/
theorem exercise_2_E_2_price {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (hx : ∀ l, x p w l ≠ 0) (k : Fin L) :
    ∑ l, budgetShare p (x p w) w l * priceElasticity D p (x p w) l k +
      budgetShare p (x p w) w k = 0 := by
  have h := proposition_2_E_2 hW hd hD k
  have hw := hd.2.ne'
  have hterm : ∀ l, budgetShare p (x p w) w l * priceElasticity D p (x p w) l k =
      p k / w * (p l * priceEffect D l k) := by
    intro l
    simp only [budgetShare, priceElasticity]
    field_simp [hx l]
  rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.mul_sum]
  simp only [budgetShare]
  calc p k / w * ∑ l, p l * priceEffect D l k + p k * x p w k / w
      = p k / w * (∑ l, p l * priceEffect D l k + x p w k) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- **Exercise 2.E.2** (MWG, p. 28), second formula. With Walras' law and every
`x_ℓ(p, w) ≠ 0`: `∑_ℓ b_ℓ ε_ℓw = 1`. -/
theorem exercise_2_E_2_wealth {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (hx : ∀ l, x p w l ≠ 0) :
    ∑ l, budgetShare p (x p w) w l * wealthElasticity D w (x p w) l = 1 := by
  have h := proposition_2_E_3 hW hd hD
  have hw := hd.2.ne'
  have hterm : ∀ l, budgetShare p (x p w) w l * wealthElasticity D w (x p w) l =
      p l * wealthEffect D l := by
    intro l
    simp only [budgetShare, wealthElasticity]
    field_simp [hx l]
  simp only [hterm, h]

/-- **Exercise 2.E.3** (MWG, p. 36). With Walras' law, `p·D_p x(p, w) p = -w`: a proportional
rise in all prices at constant wealth lowers real expenditure capacity one-for-one. (Only
Walras' law, through Proposition 2.E.2, is used.) -/
theorem exercise_2_E_3 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    p ⬝ᵥ Matrix.mulVec (priceJacobian D) p = -w := by
  rw [Matrix.dotProduct_mulVec]
  have h := proposition_2_E_2_matrix hW hd hD
  rw [eq_neg_of_add_eq_zero_left h, neg_dotProduct, dotProduct_comm, hW p w hd]

/-- **Exercise 2.E.3** (MWG, p. 36), by the route the hint suggests: Proposition 2.E.1 gives
`D_p x p = -w D_w x`, and Proposition 2.E.3 gives `p·D_w x = 1`. -/
theorem exercise_2_E_3_via_homogeneity {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    p ⬝ᵥ Matrix.mulVec (priceJacobian D) p = -w := by
  have h := proposition_2_E_1_matrix hH hd hD
  rw [eq_neg_of_add_eq_zero_left h, dotProduct_neg, dotProduct_smul,
    proposition_2_E_3_matrix hW hd hD, smul_eq_mul, mul_one]

/-! ### Exercise 2.E.4 -/

/-- **Exercise 2.E.4** (MWG, p. 36). Demand is homogeneous of degree one in wealth:
`x(p, αw) = αx(p, w)` for `α > 0`. -/
def HomogeneousOneInWealth {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w α, PWDomain p w → 0 < α → x p (α * w) = α • x p w

/-- **Exercise 2.E.4** (MWG, p. 36). Under homogeneity of degree one in wealth,
`D_w x(p, w) = (1/w) x(p, w)`. -/
theorem exercise_2_E_4_wealthJacobian {L : ℕ} {x : DemandFunction L}
    (h1 : HomogeneousOneInWealth x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    wealthJacobian D = w⁻¹ • x p w := by
  have hpath := hasDerivAt_path hD 0 1
  have hw := hd.2
  have hlin : HasDerivAt (fun t : ℝ => (1 + t * w⁻¹) • x p w) (w⁻¹ • x p w) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w⁻¹).const_add 1).smul_const (x p w)
  have hev : (fun t : ℝ => x (p + t • 0) (w + t * 1)) =ᶠ[nhds 0]
      (fun t : ℝ => (1 + t * w⁻¹) • x p w) := by
    have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + t * w⁻¹ := by
      have hc : Continuous (fun t : ℝ => 1 + t * w⁻¹) := by fun_prop
      have := hc.tendsto (0 : ℝ)
      simp only [zero_mul, add_zero] at this
      exact this.eventually_const_lt one_pos
    filter_upwards [hpos] with t ht
    simp only [smul_zero, add_zero, mul_one]
    rw [← h1 p w _ hd ht]
    congr 1
    field_simp
  have := hpath.unique (hlin.congr_of_eventuallyEq hev)
  funext l
  have := congrFun this l
  simpa [wealthJacobian, wealthEffect] using this

/-- **Exercise 2.E.4** (MWG, p. 36). Under homogeneity of degree one in wealth,
`ε_ℓw(p, w) = 1` for every good with `x_ℓ(p, w) ≠ 0`. -/
theorem exercise_2_E_4 {L : ℕ} {x : DemandFunction L} (h1 : HomogeneousOneInWealth x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (l : Fin L) (hx : x p w l ≠ 0) :
    wealthElasticity D w (x p w) l = 1 := by
  have h := congrFun (exercise_2_E_4_wealthJacobian h1 hd hD) l
  simp only [wealthJacobian, Pi.smul_apply, smul_eq_mul] at h
  simp only [wealthElasticity, h]
  field_simp [hd.2.ne', hx]

/-- **Exercise 2.E.4** (MWG, p. 36). Under homogeneity of degree one in wealth the Engel
function is linear, `x(p, w) = w x(p, 1)`, so the wealth expansion path is the open ray
through `x(p, 1)`. -/
theorem exercise_2_E_4_engel {L : ℕ} {x : DemandFunction L} (h1 : HomogeneousOneInWealth x)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    (∀ w, 0 < w → engelFunction x p w = w • x p 1) ∧
      wealthExpansionPath x p = {y | ∃ t : ℝ, 0 < t ∧ y = t • x p 1} := by
  have he : ∀ w, 0 < w → engelFunction x p w = w • x p 1 := by
    intro w hw
    have := h1 p 1 w ⟨hp, one_pos⟩ hw
    rwa [mul_one] at this
  refine ⟨he, ?_⟩
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, he w hw⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (he t ht).symm⟩

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WeakAxiom.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# The weak axiom of revealed preference and the compensated law of demand

MWG, Section 2.F, pp. 28–33.

* Definition 2.F.1 (the weak axiom for Walrasian demand functions) and Slutsky compensated
  price changes (p. 30).
* The fact used in the proof of Proposition 2.F.1(ii) (small type, pp. 31–32): with Walras'
  law, the weak axiom holds if and only if it holds for all compensated price changes.
* Proposition 2.F.1 (p. 30–31): with Walras' law, the weak axiom is equivalent to the
  compensated law of demand (2.F.1). Direction (i) uses only Walras' law; direction (ii) also
  uses that demand lies in `ℝ^L_+` (the book's consumption set). Homogeneity of degree zero,
  assumed in the book, is not needed.
* The own-price consequence (p. 32): a compensated rise in `p_ℓ` gives `Δx_ℓ ≤ 0`, with
  `Δx_ℓ < 0` when demand changes. The book's unqualified `Δx_ℓ < 0` fails when demand does not
  move: Leontief demand is a counterexample.
* Figure 2.F.4 (compensated price fall) and Figure 2.F.5 (the weak axiom does not give the law
  of demand for uncompensated changes: a two-observation witness).
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

/-- **Definition 2.F.1** (MWG, p. 29). The weak axiom of revealed preference for a Walrasian
demand function: if `p·x(p', w') ≤ w` and `x(p', w') ≠ x(p, w)` then `p'·x(p, w) > w'`. -/
def WeakAxiom {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w p' w', PWDomain p w → PWDomain p' w' → p ⬝ᵥ x p' w' ≤ w → x p' w' ≠ x p w →
    w' < p' ⬝ᵥ x p w

/-- **Section 2.D–2.E** (MWG, pp. 21, 23). Demand takes values in the consumption set
`ℝ^L_+`. -/
def ValuesInOrthant {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w, PWDomain p w → x p w ∈ nonnegOrthant L

/-- **Section 2.F** (MWG, p. 30). Slutsky wealth compensation: the new wealth
`w' = p'·x(p, w)` that keeps the old bundle just affordable. -/
def compensatedWealth {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ)
    (p' : Fin L → ℝ) : ℝ :=
  p' ⬝ᵥ x p w

/-- **Proposition 2.F.1** (MWG, p. 31), property (2.F.1): the compensated law of demand. For
every compensated price change from `(p, w)` to `(p', p'·x(p, w))` in the domain,
`(p' - p)·[x(p', w') - x(p, w)] ≤ 0`, strictly when `x(p', w') ≠ x(p, w)`. -/
def CompensatedLawOfDemand {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w p', PWDomain p w → StrictlyPositive p' → 0 < compensatedWealth x p w p' →
    (p' - p) ⬝ᵥ (x p' (compensatedWealth x p w p') - x p w) ≤ 0 ∧
      (x p w ≠ x p' (compensatedWealth x p w p') →
        (p' - p) ⬝ᵥ (x p' (compensatedWealth x p w p') - x p w) < 0)

/-- With Walras' law and values in `ℝ^L_+`, compensated wealth is positive at any `p' ≫ 0`,
so every compensated price change stays in the domain. -/
theorem compensatedWealth_pos {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hX : ValuesInOrthant x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {p' : Fin L → ℝ}
    (hp' : StrictlyPositive p') : 0 < compensatedWealth x p w p' := by
  have hx := hX p w hd
  have hw := hW p w hd
  by_contra hneg
  push Not at hneg
  have hzero : ∀ l, x p w l = 0 := by
    have hsum : ∀ l ∈ Finset.univ, 0 ≤ p' l * x p w l :=
      fun l _ => mul_nonneg (hp' l).le (hx l)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hsum).mp
      (le_antisymm hneg (Finset.sum_nonneg hsum))
    intro l
    rcases mul_eq_zero.mp (h0 l (Finset.mem_univ l)) with h | h
    · exact absurd h (hp' l).ne'
    · exact h
  have : p ⬝ᵥ x p w = 0 := by simp [dotProduct, hzero]
  linarith [hd.2]

/-- **Section 2.F** (MWG, pp. 31–32, small type). With Walras' law (and demand in `ℝ^L_+`),
the weak axiom holds if and only if it holds for all compensated price changes: whenever
`p·x(p', w') = w` and `x(p', w') ≠ x(p, w)`, then `p'·x(p, w) > w'`. -/
theorem weakAxiom_iff_compensated {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hX : ValuesInOrthant x) :
    WeakAxiom x ↔ ∀ p w p' w', PWDomain p w → PWDomain p' w' → p ⬝ᵥ x p' w' = w →
      x p' w' ≠ x p w → w' < p' ⬝ᵥ x p w := by
  constructor
  · intro h p w p' w' hd hd' heq hne
    exact h p w p' w' hd hd' heq.le hne
  · intro h p w p' w' hd hd' hle hne
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (h p w p' w' hd hd' heq hne) (not_lt.mpr hcon)
    rcases eq_or_lt_of_le hcon with heq' | hlt'
    · have := h p' w' p w hd' hd heq' (Ne.symm hne)
      linarith
    -- both inequalities strict: interpolate the prices
    set xv := x p w
    set xv' := x p' w'
    have hWp : p ⬝ᵥ xv = w := hW p w hd
    have hWp' : p' ⬝ᵥ xv' = w' := hW p' w' hd'
    set a := p ⬝ᵥ (xv' - xv) with ha
    set b := p' ⬝ᵥ (xv' - xv) with hb
    have ha0 : a < 0 := by rw [ha, dotProduct_sub]; linarith
    have hb0 : 0 < b := by rw [hb, dotProduct_sub]; linarith
    set α := b / (b - a) with hα
    have hba : 0 < b - a := by linarith
    have hα0 : 0 < α := div_pos hb0 hba
    have hα1 : α < 1 := (div_lt_one hba).mpr (by linarith)
    set q := α • p + (1 - α) • p' with hq
    have hqpos : StrictlyPositive q := fun l => by
      simp only [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hd.1 l
      have := hd'.1 l
      nlinarith
    have hqeq : q ⬝ᵥ xv' = q ⬝ᵥ xv := by
      have : q ⬝ᵥ (xv' - xv) = 0 := by
        rw [hq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← ha, ← hb, hα]
        field_simp
        ring
      rw [dotProduct_sub, sub_eq_zero] at this
      exact this
    set wq := q ⬝ᵥ xv with hwq
    have hwq0 : 0 < wq := compensatedWealth_pos hW hX hd hqpos
    have hdq : PWDomain q wq := ⟨hqpos, hwq0⟩
    set xq := x q wq
    have hWq : q ⬝ᵥ xq = wq := hW q wq hdq
    have hsplit : α * (p ⬝ᵥ xq) + (1 - α) * (p' ⬝ᵥ xq) = wq := by
      rw [← hWq, hq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hlt2 : wq < α * w + (1 - α) * w' := by
      have e : wq = α * (p ⬝ᵥ xv') + (1 - α) * (p' ⬝ᵥ xv') := by
        rw [← hqeq, hq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
      rw [e]
      have h1 := mul_lt_mul_of_pos_left hlt hα0
      have h2 : (1 - α) * (p' ⬝ᵥ xv') = (1 - α) * w' := by rw [hWp']
      linarith
    by_cases hc : p ⬝ᵥ xq < w
    · -- compensated change from (q, wq) to (p, w), using x(p, w)
      have hne' : xq ≠ xv := by
        intro h'
        rw [h'] at hc
        linarith
      have := h q wq p w hdq hd hwq.symm (Ne.symm hne')
      linarith
    · push Not at hc
      have hc' : p' ⬝ᵥ xq < w' := by
        by_contra hc'
        push Not at hc'
        have := mul_le_mul_of_nonneg_left hc hα0.le
        have := mul_le_mul_of_nonneg_left hc' (by linarith : (0 : ℝ) ≤ 1 - α)
        linarith
      have hne' : xq ≠ xv' := by
        intro h'
        rw [h'] at hc'
        linarith
      have := h q wq p' w' hdq hd' (by rw [hqeq]) (Ne.symm hne')
      linarith

/-- **Proposition 2.F.1(i)** (MWG, p. 31). With Walras' law, the weak axiom implies the
compensated law of demand (2.F.1), strictly when demand changes. -/
theorem proposition_2_F_1_i {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) : CompensatedLawOfDemand x := by
  intro p w p' hd hp' hw'
  set w' := compensatedWealth x p w p' with hw'def
  have hd' : PWDomain p' w' := ⟨hp', hw'⟩
  have h1 : p' ⬝ᵥ (x p' w' - x p w) = 0 := by
    rw [dotProduct_sub, hW p' w' hd', hw'def, compensatedWealth, sub_self]
  have hsplit : (p' - p) ⬝ᵥ (x p' w' - x p w) = -(p ⬝ᵥ (x p' w' - x p w)) := by
    rw [sub_dotProduct, h1, zero_sub]
  by_cases hne : x p w = x p' w'
  · refine ⟨by rw [hne, sub_self, dotProduct_zero], fun h => absurd hne h⟩
  · have hgt : w < p ⬝ᵥ x p' w' := by
      by_contra hle
      push Not at hle
      have := hWA p w p' w' hd hd' hle (Ne.symm hne)
      rw [hw'def, compensatedWealth] at this
      exact lt_irrefl _ this
    have hpos : 0 < p ⬝ᵥ (x p' w' - x p w) := by
      rw [dotProduct_sub, hW p w hd]
      linarith
    have hneg : (p' - p) ⬝ᵥ (x p' w' - x p w) < 0 := by rw [hsplit]; linarith
    exact ⟨hneg.le, fun _ => hneg⟩

/-- **Proposition 2.F.1(ii)** (MWG, pp. 31–32). With Walras' law and demand in `ℝ^L_+`, the
compensated law of demand (with its strict part) implies the weak axiom. -/
theorem proposition_2_F_1_ii {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hX : ValuesInOrthant x) (hC : CompensatedLawOfDemand x) : WeakAxiom x := by
  rw [weakAxiom_iff_compensated hW hX]
  intro p w p' w' hd hd' heq hne
  by_contra hle
  push Not at hle
  -- compensated change from (p', w') to (p, p·x(p', w')) = (p, w)
  have hcw : compensatedWealth x p' w' p = w := heq
  have hpos : 0 < compensatedWealth x p' w' p := by rw [hcw]; exact hd.2
  obtain ⟨_, hstrict⟩ := hC p' w' p hd' hd.1 hpos
  rw [hcw] at hstrict
  have hlt := hstrict hne
  have e1 : p ⬝ᵥ (x p w - x p' w') = 0 := by rw [dotProduct_sub, hW p w hd, heq, sub_self]
  have e2 : 0 ≤ p' ⬝ᵥ (x p' w' - x p w) := by rw [dotProduct_sub, hW p' w' hd']; linarith
  have : (p - p') ⬝ᵥ (x p w - x p' w') = p' ⬝ᵥ (x p' w' - x p w) := by
    rw [sub_dotProduct, e1, zero_sub, ← neg_sub (x p' w') (x p w), dotProduct_neg, neg_neg]
  linarith

/-- **Proposition 2.F.1** (MWG, pp. 30–31). Suppose `x` satisfies Walras' law and takes values
in `ℝ^L_+`. Then `x` satisfies the weak axiom if and only if the compensated law of demand
(2.F.1) holds, strictly whenever demand changes. (The book also assumes homogeneity of degree
zero; it is not needed.) This is also summary conclusion (i) on p. 36. -/
theorem proposition_2_F_1 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hX : ValuesInOrthant x) : WeakAxiom x ↔ CompensatedLawOfDemand x :=
  ⟨proposition_2_F_1_i hW, proposition_2_F_1_ii hW hX⟩

/-- **Section 2.F** (MWG, p. 32), corrected. For a compensated change in the own price only,
`Δp = Δp_ℓ e_ℓ`, the weak axiom gives `Δp_ℓ Δx_ℓ ≤ 0`, strictly when demand changes. Hence
`Δp_ℓ > 0` implies `Δx_ℓ ≤ 0` (and `Δx_ℓ < 0` if `x(p', w') ≠ x(p, w)`). -/
theorem own_price_compensated_law {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) {δ : ℝ}
    (hp' : StrictlyPositive (p + Pi.single l δ))
    (hw' : 0 < compensatedWealth x p w (p + Pi.single l δ)) :
    δ * (x (p + Pi.single l δ) (compensatedWealth x p w (p + Pi.single l δ)) l - x p w l) ≤ 0 ∧
      (x p w ≠ x (p + Pi.single l δ) (compensatedWealth x p w (p + Pi.single l δ)) →
        δ * (x (p + Pi.single l δ) (compensatedWealth x p w (p + Pi.single l δ)) l -
          x p w l) < 0) := by
  obtain ⟨h1, h2⟩ := proposition_2_F_1_i hW hWA p w _ hd hp' hw'
  simp only [add_sub_cancel_left, single_dotProduct, Pi.sub_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- **Figure 2.F.4** (MWG, p. 33). A compensated fall in the price of good `ℓ` cannot lower the
demand for good `ℓ`. -/
theorem figure_2_F_4 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x) (hWA : WeakAxiom x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) {δ : ℝ} (hδ : δ < 0)
    (hp' : StrictlyPositive (p + Pi.single l δ))
    (hw' : 0 < compensatedWealth x p w (p + Pi.single l δ)) :
    x p w l ≤ x (p + Pi.single l δ) (compensatedWealth x p w (p + Pi.single l δ)) l := by
  have := (own_price_compensated_law hW hWA hd l hp' hw').1
  nlinarith

/-! ### The book's strict own-price claim fails without a change in demand -/

/-- Leontief demand for two goods, `x(p, w) = (w/(p₁+p₂), w/(p₁+p₂))`. -/
noncomputable def leontiefDemand : DemandFunction 2 := fun p w _ => w / (p 0 + p 1)

/-- Leontief demand satisfies Walras' law. -/
theorem leontiefDemand_walras : WalrasLaw leontiefDemand := by
  intro p w hd
  have : p 0 + p 1 ≠ 0 := by have := hd.1 0; have := hd.1 1; positivity
  simp only [leontiefDemand, dotProduct, Fin.sum_univ_two]
  field_simp

/-- Leontief demand is homogeneous of degree zero. -/
theorem leontiefDemand_homogeneous : HomogeneousZero leontiefDemand := by
  intro p w a hd ha
  have : p 0 + p 1 ≠ 0 := by have := hd.1 0; have := hd.1 1; positivity
  funext l
  simp only [leontiefDemand, Pi.smul_apply, smul_eq_mul]
  rw [← mul_add, mul_div_mul_left _ _ ha.ne']

/-- Leontief demand takes values in `ℝ²_+`. -/
theorem leontiefDemand_orthant : ValuesInOrthant leontiefDemand := by
  intro p w hd l
  have := hd.1 0
  have := hd.1 1
  exact div_nonneg hd.2.le (by positivity)

/-- Leontief demand satisfies the weak axiom. -/
theorem leontiefDemand_weakAxiom : WeakAxiom leontiefDemand := by
  intro p w p' w' hd hd' hle hne
  have hs : 0 < p 0 + p 1 := by have := hd.1 0; have := hd.1 1; positivity
  have hs' : 0 < p' 0 + p' 1 := by have := hd'.1 0; have := hd'.1 1; positivity
  simp only [leontiefDemand, dotProduct, Fin.sum_univ_two] at hle ⊢
  have hne' : w' / (p' 0 + p' 1) ≠ w / (p 0 + p 1) := by
    intro h
    apply hne
    funext l
    simp [leontiefDemand, h]
  have hle' : w' / (p' 0 + p' 1) ≤ w / (p 0 + p 1) := by
    rw [← add_mul, ← le_div_iff₀' hs] at hle
    exact hle
  have hlt := lt_of_le_of_ne hle' hne'
  rw [div_lt_div_iff₀ hs' hs] at hlt
  rw [← add_mul, mul_div_assoc', lt_div_iff₀ hs]
  linarith

/-- **Section 2.F** (MWG, p. 32), counterexample. The book states that a compensated rise in
the own price `p_ℓ` gives `Δx_ℓ < 0`. For Leontief demand (which satisfies the weak axiom,
Walras' law and homogeneity) at `p = (1, 1)`, `w = 2`, a compensated rise of `p₁` to 2 leaves
demand unchanged, so `Δx₁ = 0`. -/
theorem own_price_strict_counterexample :
    WeakAxiom leontiefDemand ∧ WalrasLaw leontiefDemand ∧ HomogeneousZero leontiefDemand ∧
      leontiefDemand (![1, 1] + Pi.single 0 1)
          (compensatedWealth leontiefDemand ![1, 1] 2 (![1, 1] + Pi.single 0 1)) 0 =
        leontiefDemand ![1, 1] 2 0 := by
  refine ⟨leontiefDemand_weakAxiom, leontiefDemand_walras, leontiefDemand_homogeneous, ?_⟩
  simp [leontiefDemand, compensatedWealth, dotProduct, Fin.sum_univ_two]
  norm_num

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/MatrixDefiniteness.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Negative and positive (semi)definite matrices

MWG, Mathematical Appendix, Definition M.D.1 (p. 935), and footnote 11 of Chapter 2 (p. 34):
definiteness does not presuppose symmetry. A real square matrix `M` is negative semidefinite
if `z·Mz ≤ 0` for all `z`, negative definite if `z·Mz < 0` for all `z ≠ 0`, and positive
(semi)definite with the inequalities reversed. `M` is positive (semi)definite iff `-M` is
negative (semi)definite (p. 935). For symmetric matrices the notions agree with Mathlib's
`Matrix.PosDef` and `Matrix.PosSemidef` (bridges below).
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

variable {n : Type*} [Fintype n]

/-- **Definition M.D.1** (MWG, p. 935). `M` is negative semidefinite: `z·Mz ≤ 0` for all `z`.
-/
def NegSemidef (M : Matrix n n ℝ) : Prop := ∀ z : n → ℝ, z ⬝ᵥ M.mulVec z ≤ 0

/-- **Definition M.D.1** (MWG, p. 935). `M` is negative definite: `z·Mz < 0` for all `z ≠ 0`.
-/
def NegDef (M : Matrix n n ℝ) : Prop := ∀ z : n → ℝ, z ≠ 0 → z ⬝ᵥ M.mulVec z < 0

/-- **Definition M.D.1** (MWG, p. 935). `M` is positive semidefinite: `z·Mz ≥ 0` for all `z`.
-/
def PosSemidefMWG (M : Matrix n n ℝ) : Prop := ∀ z : n → ℝ, 0 ≤ z ⬝ᵥ M.mulVec z

/-- **Definition M.D.1** (MWG, p. 935). `M` is positive definite: `z·Mz > 0` for all `z ≠ 0`.
-/
def PosDefMWG (M : Matrix n n ℝ) : Prop := ∀ z : n → ℝ, z ≠ 0 → 0 < z ⬝ᵥ M.mulVec z

/-- **Section M.D** (MWG, p. 935). `M` is positive semidefinite iff `-M` is negative
semidefinite. -/
theorem posSemidefMWG_iff_neg (M : Matrix n n ℝ) : PosSemidefMWG M ↔ NegSemidef (-M) := by
  simp only [PosSemidefMWG, NegSemidef, Matrix.neg_mulVec, dotProduct_neg, neg_nonpos]

/-- **Section M.D** (MWG, p. 935). `M` is positive definite iff `-M` is negative definite. -/
theorem posDefMWG_iff_neg (M : Matrix n n ℝ) : PosDefMWG M ↔ NegDef (-M) := by
  simp only [PosDefMWG, NegDef, Matrix.neg_mulVec, dotProduct_neg, neg_neg_iff_pos]

/-- Negative definite matrices are negative semidefinite. -/
theorem NegDef.negSemidef {M : Matrix n n ℝ} (h : NegDef M) : NegSemidef M := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  · exact (h z hz).le

/-- Bridge to Mathlib: a symmetric matrix is positive semidefinite in MWG's sense iff it is
`Matrix.PosSemidef`. -/
theorem posSemidefMWG_iff_posSemidef {M : Matrix n n ℝ} (hM : M.IsSymm) :
    PosSemidefMWG M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : M.IsHermitian := by simpa [Matrix.IsHermitian] using hM.eq
  simp only [PosSemidefMWG, star_trivial]
  exact ⟨fun h => ⟨hH, h⟩, fun h => h.2⟩

/-- Bridge to Mathlib: a symmetric matrix is positive definite in MWG's sense iff it is
`Matrix.PosDef`. -/
theorem posDefMWG_iff_posDef {M : Matrix n n ℝ} (hM : M.IsSymm) :
    PosDefMWG M ↔ M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hH : M.IsHermitian := by simpa [Matrix.IsHermitian] using hM.eq
  simp only [PosDefMWG, star_trivial]
  exact ⟨fun h => ⟨hH, h⟩, fun h => h.2⟩

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Slutsky.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# The Slutsky substitution matrix

MWG, Section 2.F, pp. 33–35, and Exercises 2.F.5, 2.F.7, 2.F.8, 2.F.9(b) and 2.F.11
(pp. 38–39).

* The Slutsky matrix `S(p, w)` with entries
  `s_ℓk = ∂x_ℓ/∂p_k + (∂x_ℓ/∂w) x_k` (2.F.10); `S v = D(v, v·x)` is the derivative of demand
  along a compensated price path (2.F.6)–(2.F.8).
* Proposition 2.F.2: under Walras' law and the weak axiom, `S(p, w)` is negative
  semidefinite. The book's differential argument ((2.F.5)–(2.F.9)) is made rigorous with the
  compensated path `t ↦ (p + t v, p·x(p,w) + t v·x(p, w))` and one-sided difference quotients.
  Homogeneity, assumed in the book, is not used. Consequences: `s_ℓℓ ≤ 0`, and a Giffen good
  is inferior (p. 34).
* Proposition 2.F.3 (= Exercise 2.F.7): `p·S(p, w) = 0` and `S(p, w) p = 0`; hence `S` is
  singular and not negative definite (p. 35).
* Exercise 2.F.11 and the remark on p. 34: for `L = 2` the Slutsky matrix is symmetric.
* Exercise 2.F.9(b): for `L = 2` and `S` of rank 1, negative semidefiniteness is equivalent to
  a negative diagonal entry.
* Exercise 2.F.5: homogeneity of degree one in wealth gives the law of demand for
  uncompensated price changes (both the finite and the infinitesimal versions).
* Exercise 2.F.8: substitution terms in elasticity form.
-/

namespace Kreps.ProducerConsumerSurplus.ConsumerChoice

open Filter Topology

/-- **Section 2.F** (MWG, p. 34), equation (2.F.10). The Slutsky (substitution) matrix
`s_ℓk = ∂x_ℓ/∂p_k + (∂x_ℓ/∂w) x_k`, from a derivative `D` and the bundle `x(p, w)`. -/
def slutskyMatrix {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (xv : Fin L → ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun l k => priceEffect D l k + wealthEffect D l * xv k

/-- Equation (2.F.8) (MWG, p. 33): `S = D_p x + D_w x xᵀ`. -/
theorem slutskyMatrix_eq {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (xv : Fin L → ℝ) :
    slutskyMatrix D xv = priceJacobian D + Matrix.vecMulVec (wealthJacobian D) xv := by
  ext l k
  simp [slutskyMatrix, priceJacobian, wealthJacobian, Matrix.vecMulVec]

/-- Equations (2.F.6)–(2.F.8) (MWG, p. 33): `S v = D(v, v·x)`, the derivative of demand in the
compensated direction `dp = v`, `dw = x·dp`. -/
theorem slutskyMatrix_mulVec {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ))
    (xv v : Fin L → ℝ) : Matrix.mulVec (slutskyMatrix D xv) v = D (v, v ⬝ᵥ xv) := by
  funext l
  rw [deriv_apply_eq]
  simp only [Matrix.mulVec, dotProduct, slutskyMatrix, Matrix.of_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A real function with derivative `g'` at `0` that does not exceed `g 0` immediately to the
right of `0` has `g' ≤ 0`. -/
theorem hasDerivAt_nonpos_of_right_le {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0) : g' ≤ 0 := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hg
  have hs' : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 g') :=
    hs.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  apply le_of_tendsto hs'
  filter_upwards [h, self_mem_nhdsWithin] with t ht htpos
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by simp only [sub_zero]; exact htpos.le)

/-- **Proposition 2.F.2** (MWG, p. 34). If a differentiable Walrasian demand function satisfies
Walras' law and the weak axiom, then at any `(p, w)` the Slutsky matrix is negative
semidefinite: `v·S(p, w) v ≤ 0` for all `v ∈ ℝ^L`. (The book also assumes homogeneity of
degree zero; it is not needed.) -/
theorem proposition_2_F_2 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (v : Fin L → ℝ) : v ⬝ᵥ Matrix.mulVec (slutskyMatrix D (x p w)) v ≤ 0 := by
  rw [slutskyMatrix_mulVec]
  set c := v ⬝ᵥ x p w with hc
  have hpath := hasDerivAt_path hD v c
  have hg : HasDerivAt (fun t : ℝ => v ⬝ᵥ x (p + t • v) (w + t * c)) (v ⬝ᵥ D (v, c)) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
      (hasDerivAt_pi.mp hpath l).const_mul (v l))
    simpa [dotProduct] using this
  apply hasDerivAt_nonpos_of_right_le hg
  have hdom := eventually_pwDomain hd v c
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hdom, self_mem_nhdsWithin]
    with t ht htpos
  have hpt : StrictlyPositive (p + t • v) := ht.1
  have hcw : compensatedWealth x p w (p + t • v) = w + t * c := by
    simp only [compensatedWealth, add_dotProduct, smul_dotProduct, smul_eq_mul, hW p w hd, hc]
  obtain ⟨hle, _⟩ := proposition_2_F_1_i hW hWA p w (p + t • v) hd hpt (by rw [hcw]; exact ht.2)
  rw [hcw, add_sub_cancel_left, smul_dotProduct, smul_eq_mul] at hle
  have hle' : v ⬝ᵥ (x (p + t • v) (w + t * c) - x p w) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos (show (0 : ℝ) < t from htpos) hcon
    linarith
  simp only [zero_smul, add_zero, zero_mul]
  rw [dotProduct_sub, sub_nonpos] at hle'
  exact hle'

/-- **Section 2.F** (MWG, p. 34). Under the hypotheses of Proposition 2.F.2, the substitution
effect of good `ℓ` with respect to its own price is nonpositive: `s_ℓℓ(p, w) ≤ 0`. -/
theorem slutsky_diag_nonpos {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (l : Fin L) : slutskyMatrix D (x p w) l l ≤ 0 := by
  have h := proposition_2_F_2 hW hWA hd hD (Pi.single l 1)
  simpa [Matrix.mulVec_single, single_dotProduct] using h

/-- **Section 2.F** (MWG, p. 34). A good can be a Giffen good at `(p, w)` only if it is
inferior there: if `∂x_ℓ/∂p_ℓ > 0` then `∂x_ℓ/∂w < 0` (demand in `ℝ^L_+`). -/
theorem giffen_imp_inferior {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) (hX : ValuesInOrthant x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (l : Fin L) (hG : 0 < priceEffect D l l) : wealthEffect D l < 0 := by
  have h := slutsky_diag_nonpos hW hWA hd hD l
  simp only [slutskyMatrix, Matrix.of_apply] at h
  have hx := hX p w hd l
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hcon hx]

/-- **Proposition 2.F.3** (MWG, p. 35). If a differentiable demand function is homogeneous of
degree zero and satisfies Walras' law, then `p·S(p, w) = 0` and `S(p, w) p = 0`. -/
theorem proposition_2_F_3 {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    Matrix.vecMul p (slutskyMatrix D (x p w)) = 0 ∧
      Matrix.mulVec (slutskyMatrix D (x p w)) p = 0 := by
  constructor
  · funext k
    have h2 := proposition_2_E_2 hW hd hD k
    have h3 := proposition_2_E_3 hW hd hD
    simp only [Matrix.vecMul, dotProduct, slutskyMatrix, Matrix.of_apply, Pi.zero_apply,
      mul_add, Finset.sum_add_distrib]
    have : ∑ l, p l * (wealthEffect D l * x p w k) =
        (∑ l, p l * wealthEffect D l) * x p w k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, h3, one_mul]
    linarith
  · rw [slutskyMatrix_mulVec, hW p w hd, homogeneous_deriv_identity hH hd hD]

/-- **Exercise 2.F.7** (MWG, p. 35): proof of Proposition 2.F.3 from Propositions 2.E.1–2.E.3.
-/
theorem exercise_2_F_7 {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    Matrix.vecMul p (slutskyMatrix D (x p w)) = 0 ∧
      Matrix.mulVec (slutskyMatrix D (x p w)) p = 0 :=
  proposition_2_F_3 hH hW hd hD

/-- **Section 2.F** (MWG, p. 35). Under the hypotheses of Proposition 2.F.3 (with at least one
good), `S(p, w)` is singular. -/
theorem slutsky_det_eq_zero {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (l : Fin L) : (slutskyMatrix D (x p w)).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨p, fun h => ?_, (proposition_2_F_3 hH hW hd hD).2⟩
  have := hd.1 l
  rw [h] at this
  exact lt_irrefl _ this

/-- **Section 2.F** (MWG, p. 35). Under the hypotheses of Proposition 2.F.3 (with at least one
good), `S(p, w)` is not negative definite: `p·S(p, w) p = 0` with `p ≠ 0`. -/
theorem slutsky_not_negDef {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (l : Fin L) : ¬ NegDef (slutskyMatrix D (x p w)) := by
  intro h
  have hp : p ≠ 0 := fun h0 => by have := hd.1 l; rw [h0] at this; exact lt_irrefl _ this
  have := h p hp
  rw [(proposition_2_F_3 hH hW hd hD).2, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- **Exercise 2.F.11** (MWG, p. 38), matrix form. A `2 × 2` matrix with `S p = 0` and
`p·S = 0` for some `p` with `p₂ ≠ 0` is symmetric. -/
theorem symmetric_of_two_by_two {S : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ} (hp : p 1 ≠ 0)
    (h1 : Matrix.vecMul p S = 0) (h2 : Matrix.mulVec S p = 0) : S.IsSymm := by
  have a := congrFun h1 0
  have b := congrFun h2 0
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at a b
  have h01 : S 0 1 = S 1 0 := by
    have : p 1 * (S 0 1 - S 1 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp
    · linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, h01]

/-- **Exercise 2.F.11** (MWG, p. 38) and the remark on p. 34. For `L = 2`, under the
hypotheses of Proposition 2.F.3, `S(p, w)` is symmetric. -/
theorem exercise_2_F_11 {x : DemandFunction 2} (hH : HomogeneousZero x) (hW : WalrasLaw x)
    {p : Fin 2 → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin 2 → ℝ) × ℝ) →L[ℝ] (Fin 2 → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) : (slutskyMatrix D (x p w)).IsSymm :=
  symmetric_of_two_by_two (hd.1 1).ne' (proposition_2_F_3 hH hW hd hD).1
    (proposition_2_F_3 hH hW hd hD).2

/-- **Exercise 2.F.9(b)** (MWG, p. 38). For `L = 2`, a matrix `S` with `S p = 0` and `p·S = 0`
for some `p ≫ 0` (as the Slutsky matrix, by Proposition 2.F.3) and of rank 1 is negative
semidefinite iff any diagonal entry is negative. -/
theorem exercise_2_F_9b {S : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) (h1 : Matrix.vecMul p S = 0) (h2 : Matrix.mulVec S p = 0)
    (hrank : S.rank = 1) :
    (NegSemidef S ↔ S 0 0 < 0) ∧ (NegSemidef S ↔ S 1 1 < 0) := by
  have hp0 := hp 0
  have hp1 := hp 1
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have b0 := congrFun h2 0
  have b1 := congrFun h2 1
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
    at a0 a1 b0 b1
  -- all entries are determined by `S 0 0`
  have e01 : S 0 1 = -(p 0 / p 1) * S 0 0 := by field_simp; linarith
  have e10 : S 1 0 = -(p 0 / p 1) * S 0 0 := by field_simp; linarith
  have e11 : S 1 1 = (p 0 / p 1) ^ 2 * S 0 0 := by
    field_simp
    have : p 1 * S 1 1 = -(p 0 * S 1 0) := by linarith
    rw [e10] at this
    field_simp at this
    nlinarith
  have hS0 : S 0 0 ≠ 0 := by
    intro h0
    have hz : S = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, e01, e10, e11]
    rw [hz, Matrix.rank_zero] at hrank
    exact zero_ne_one hrank
  have hq : ∀ z : Fin 2 → ℝ, z ⬝ᵥ S.mulVec z = S 0 0 * (z 0 - (p 0 / p 1) * z 1) ^ 2 := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, e01, e10, e11]
    ring
  have hns : NegSemidef S ↔ S 0 0 < 0 := by
    constructor
    · intro h
      have := h ![1, 0]
      have e : ((![1, 0] : Fin 2 → ℝ) 0 - p 0 / p 1 * (![1, 0] : Fin 2 → ℝ) 1) ^ 2 = 1 := by
        simp
      rw [hq, e, mul_one] at this
      exact lt_of_le_of_ne this hS0
    · intro h z
      rw [hq]
      exact mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)
  refine ⟨hns, hns.trans ?_⟩
  rw [e11]
  have : 0 < (p 0 / p 1) ^ 2 := by positivity
  constructor
  · intro h; nlinarith
  · intro h
    by_contra hc
    push Not at hc
    nlinarith

/-- **Exercise 2.F.8** (MWG, p. 38). Substitution terms in elasticity form:
`s̃_ℓk = (p_k/x_ℓ) s_ℓk = ε_ℓk + ε_ℓw b_k`. -/
theorem exercise_2_F_8 {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (p xv : Fin L → ℝ)
    {w : ℝ} (hw : w ≠ 0) (l k : Fin L) :
    p k / xv l * slutskyMatrix D xv l k =
      priceElasticity D p xv l k + wealthElasticity D w xv l * budgetShare p xv w k := by
  simp only [slutskyMatrix, Matrix.of_apply, priceElasticity, wealthElasticity, budgetShare]
  field_simp

/-- **Exercise 2.F.5** (MWG, p. 38). If a demand function satisfying the weak axiom, Walras'
law (with values in `ℝ^L_+`) is homogeneous of degree one in wealth, then the law of demand
holds for uncompensated price changes: `(p' - p)·[x(p', w) - x(p, w)] ≤ 0`. -/
theorem exercise_2_F_5 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x) (hWA : WeakAxiom x)
    (hX : ValuesInOrthant x) (h1 : HomogeneousOneInWealth x) {p p' : Fin L → ℝ} {w : ℝ}
    (hd : PWDomain p w) (hp' : StrictlyPositive p') :
    (p' - p) ⬝ᵥ (x p' w - x p w) ≤ 0 := by
  have hw := hd.2
  have hd' : PWDomain p' w := ⟨hp', hw⟩
  have hcw : 0 < compensatedWealth x p w p' := compensatedWealth_pos hW hX hd hp'
  set a := compensatedWealth x p w p' / w with ha
  have ha0 : 0 < a := div_pos hcw hw
  have hcwa : compensatedWealth x p w p' = a * w := by rw [ha]; field_simp
  obtain ⟨hc, _⟩ := proposition_2_F_1_i hW hWA p w p' hd hp' hcw
  rw [hcwa, h1 p' w a hd' ha0] at hc
  have hWp := hW p w hd
  have hWp' := hW p' w hd'
  set b := p ⬝ᵥ x p' w / w with hb
  have hpx' : p ⬝ᵥ x p' w = b * w := by rw [hb]; field_simp
  have hp'x : p' ⬝ᵥ x p w = a * w := hcwa
  -- the compensated law gives `1 ≤ a b`
  have hab : w * (1 - a * b) ≤ 0 := by
    have : (p' - p) ⬝ᵥ (a • x p' w - x p w) = w * (1 - a * b) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hWp', hp'x, hpx', hWp]
      ring
    linarith
  have hab' : 1 ≤ a * b := by nlinarith
  have hb0 : 0 < b := by
    by_contra hb0
    push Not at hb0
    nlinarith
  have hexp : (p' - p) ⬝ᵥ (x p' w - x p w) = w * (2 - a - b) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hWp', hp'x, hpx', hWp]
    ring
  rw [hexp]
  have : 2 ≤ a + b := by nlinarith [sq_nonneg (a - b)]
  nlinarith

/-- **Exercise 2.F.5** (MWG, p. 38), infinitesimal version: under the same hypotheses and
differentiability, `dp·D_p x(p, w) dp ≤ 0` for every `dp`. -/
theorem exercise_2_F_5_infinitesimal {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) (h1 : HomogeneousOneInWealth x) {p : Fin L → ℝ} {w : ℝ}
    (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (v : Fin L → ℝ) :
    v ⬝ᵥ Matrix.mulVec (priceJacobian D) v ≤ 0 := by
  have hS := proposition_2_F_2 hW hWA hd hD v
  have hDw := exercise_2_E_4_wealthJacobian h1 hd hD
  rw [slutskyMatrix_mulVec, deriv_apply_eq_mulVec, dotProduct_add, dotProduct_smul, hDw,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hS
  have hw := hd.2
  have : 0 ≤ (v ⬝ᵥ x p w) * (w⁻¹ * (v ⬝ᵥ x p w)) := by
    rw [mul_left_comm]
    exact mul_nonneg (inv_nonneg.mpr hw.le) (mul_self_nonneg _)
  linarith

end Kreps.ProducerConsumerSurplus.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/RelationsBasic.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Relationships between demand, indirect utility and expenditure functions

MWG, Section 3.G, pp. 67-75. Throughout, `u` is continuous on `ℝ^L_+` and represents a
strictly convex `≿` (so it is strictly quasiconcave and the Hicksian demand is single-valued).

* **Proposition 3.G.1** (Shephard's lemma): `h(p, ū) = ∇_p e(p, ū)`, proved through the duality
  theorem (the book's Proof 1). Local nonsatiation is not needed.
* **Proposition 3.G.2**: if a Hicksian demand function `h(·, ū)` is differentiable at `p̄`
  (the book asks for continuous differentiability), then `D_p h = D²_p e`, it is negative
  semidefinite (from the compensated law of demand), symmetric (Schwarz's theorem for `e`) and
  `D_p h(p̄, ū) p̄ = 0`; every good has a weak substitute.
* **Proposition 3.G.3** (the Slutsky equation): if a Walrasian demand function is differentiable
  at `(p̄, w̄)`, the Hicksian demand at `ū = v(p̄, w̄)` is differentiable at `p̄` with derivative
  matrix `S(p̄, w̄) = D_p x + D_w x xᵀ` (MWG Chapter 2's `slutskyMatrix`). Hence `S` is negative
  semidefinite, symmetric and `S p̄ = 0`.
* **Proposition 3.G.4** (Roy's identity): `∇_p v + (∂v/∂w) x = 0`; dividing requires
  `∂v/∂w ≠ 0`, which the book omits (correction B4, `proposition_3_G_4_printed_counterexample`).
* Exercise 3.G.1 (Shephard's lemma from Roy's identity), Hicksian versus Slutsky compensation
  (p. 72).
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties
  Filter Topology

variable {L : ℕ}

/-- The set of strictly positive price vectors is open. -/
theorem relations_isOpen_strictlyPositive (L : ℕ) :
    IsOpen {p : Fin L → ℝ | StrictlyPositive p} := by
  have : {p : Fin L → ℝ | StrictlyPositive p} = ⋂ l, {p : Fin L → ℝ | 0 < p l} := by
    ext p; simp [StrictlyPositive]
  rw [this]
  exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_apply l)

/-- Strictly positive prices remain strictly positive nearby. -/
theorem relations_eventually_strictlyPositive {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, StrictlyPositive q :=
  (relations_isOpen_strictlyPositive L).mem_nhds hp

/-- A strictly quasiconcave utility has convex upper level sets, so the EMP constraint set is
convex. -/
theorem convex_empConstraintSet {u : (Fin L → ℝ) → ℝ}
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) (ub : ℝ) :
    Convex ℝ (empConstraintSet u ub) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hq.1 hx.1 hy.1 ha hb hab, ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [← add_smul, hab, one_smul]
    exact hx.2
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · have hb1 : b = 1 - a := by linarith
      have := hq.2 x hx.1 y hy.1 hxy a ha' (by linarith) ub hx.2 hy.2
      rw [hb1]
      exact this.le
    · subst hb'
      have : a = 1 := by linarith
      subst this
      simpa using hx.2
  · subst ha'
    have : b = 1 := by linarith
    subst this
    simpa using hy.2

/-- Shephard's lemma in terms of the utility: for `u` continuous and strictly quasiconcave on
`ℝ^L_+`, `p ≫ 0` and `x ∈ h(p, ū)`, `e(·, ū)` has derivative `q ↦ x·q` at `p`. -/
theorem shephard_lemma {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub : ℝ} {x : Fin L → ℝ} (hx : x ∈ hicksianDemand u p ub) :
    HasFDerivAt (fun q => expenditure u q ub) (dualityDotCLM x) p :=
  (duality_differentiable_of_unique (isClosed_empConstraintSet hu ub)
    (convex_empConstraintSet hq ub) hx
    fun _ hy => exercise_3_E_4_unique hu hq hp ub hy hx).2

/-- **Proposition 3.G.1** (MWG, p. 68; Shephard's lemma). Let `u` be continuous on `ℝ^L_+`,
representing a strictly convex `≿`, `p ≫ 0`, and `ū` attainable. Then `h(p, ū) = {x}` for a
single `x`, and `x = ∇_p e(p, ū)`: `h_l(p, ū) = ∂e(p, ū)/∂p_l` for every `l`. (Local nonsatiation
is not needed.) -/
theorem proposition_3_G_1 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub : ℝ} (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) :
    ∃ x, hicksianDemand u p ub = {x} ∧
      HasFDerivAt (fun q => expenditure u q ub) (dualityDotCLM x) p ∧
      ∀ l, x l = gradientVec (fderiv ℝ (fun q => expenditure u q ub) p) l := by
  have hq := (prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp hsc
  obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp hne
  have hd := shephard_lemma hu hq hp hx
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun _ hy =>
    exercise_3_E_4_unique hu hq hp ub hy hx⟩, hd, fun l => ?_⟩
  rw [hd.fderiv, gradientVec_dualityDotCLM]

/-- The linear map `g ↦ (q ↦ g·q)`. -/
noncomputable def dualityDotLin : (Fin L → ℝ) →L[ℝ] ((Fin L → ℝ) →L[ℝ] ℝ) :=
  ∑ l, (ContinuousLinearMap.proj l).smulRight (ContinuousLinearMap.proj l)

/-- `dualityDotLin g = dualityDotCLM g`. -/
theorem dualityDotLin_apply (g : Fin L → ℝ) : dualityDotLin g = dualityDotCLM g := by
  ext q
  simp [dualityDotLin, dualityDotCLM]

/-- A Hicksian demand selection at `ū` (on `p ≫ 0`) is the gradient of `e(·, ū)` near any
`p̄ ≫ 0`. -/
theorem eventually_hasFDerivAt_expenditure {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u)
    {ub : ℝ} {hf : (Fin L → ℝ) → (Fin L → ℝ)}
    (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub) {p : Fin L → ℝ}
    (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, HasFDerivAt (fun q => expenditure u q ub) (dualityDotCLM (hf q)) q := by
  filter_upwards [relations_eventually_strictlyPositive hp] with q hq'
  exact shephard_lemma hu hq hq' (hhf q hq')

/-- **Proposition 3.G.2(i)** (MWG, p. 69). If a Hicksian demand function `h(·, ū)` (a selection
from `h(p, ū)` for all `p ≫ 0`) has derivative `D` at `p̄ ≫ 0`, then `D_p h(p̄, ū) = D²_p e(p̄, ū)`:
the Hessian of `e(·, ū)` at `p̄` is the derivative matrix of `h(·, ū)`. -/
theorem proposition_3_G_2_i {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {ub : ℝ}
    {hf : (Fin L → ℝ) → (Fin L → ℝ)} (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) :
    Kreps.ProducerConsumerSurplus.ConsumerChoice.hessianMatrix (fun q => expenditure u q ub) p =
      jacobian D := by
  have heq : (fun y => gradientVec (fderiv ℝ (fun q => expenditure u q ub) y)) =ᶠ[𝓝 p] hf := by
    filter_upwards [eventually_hasFDerivAt_expenditure hu hq hhf hp] with y hy
    rw [hy.fderiv, gradientVec_dualityDotCLM]
  rw [Kreps.ProducerConsumerSurplus.ConsumerChoice.hessianMatrix, (hD.congr_of_eventuallyEq
    heq).fderiv]

/-- **Proposition 3.G.2(ii)** (MWG, pp. 69-70). The derivative matrix `D_p h(p̄, ū)` of a
Hicksian demand function is negative semidefinite: the differential form of the compensated law
of demand (3.E.5). -/
theorem proposition_3_G_2_ii (u : (Fin L → ℝ) → ℝ) {ub : ℝ}
    {hf : (Fin L → ℝ) → (Fin L → ℝ)} (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) : NegSemidef (jacobian D) := by
  intro z
  rw [jacobian_mulVec]
  set γ : ℝ → Fin L → ℝ := fun t => p + t • z with hγ
  have hγd : HasDerivAt γ z 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => hf (γ t)) (D z) 0 := by
    rw [← hγ0] at hD
    exact hD.comp_hasDerivAt 0 hγd
  have hg : HasDerivAt (fun t => ∑ l, z l * hf (γ t) l) (∑ l, z l * D z l) 0 :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_pi.mp hcomp l).const_mul (z l)
  apply hasDerivAt_nonpos_of_right_le hg
  have hcont : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
    rw [← hγ0]
    exact hγd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually (relations_eventually_strictlyPositive hp), self_mem_nhdsWithin]
    with t ht htpos
  have hlaw := proposition_3_E_4 u (hhf p hp) (hhf (γ t) ht)
  have hsub : γ t - p = t • z := by simp [γ]
  rw [hsub, smul_dotProduct, smul_eq_mul, dotProduct_sub] at hlaw
  rw [hγ0]
  have : z ⬝ᵥ hf (γ t) - z ⬝ᵥ hf p ≤ 0 := by
    by_contra h
    rw [not_le] at h
    have := mul_pos (show (0 : ℝ) < t from htpos) h
    linarith
  simp only [dotProduct] at this
  linarith

/-- **Proposition 3.G.2(iii)** (MWG, pp. 69-70). The derivative matrix `D_p h(p̄, ū)` is
symmetric: it is the Hessian of `e(·, ū)`, whose cross-partials agree (Schwarz's theorem). -/
theorem proposition_3_G_2_iii {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {ub : ℝ}
    {hf : (Fin L → ℝ) → (Fin L → ℝ)} (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) : ∀ i j, jacobian D i j = jacobian D j i := by
  have h1 : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun q => expenditure u q ub)
      (dualityDotLin (hf q)) q := by
    filter_upwards [eventually_hasFDerivAt_expenditure hu hq hhf hp] with q hq'
    rwa [dualityDotLin_apply]
  have h2 : HasFDerivAt (fun q => dualityDotLin (hf q)) (dualityDotLin.comp D) p :=
    dualityDotLin.hasFDerivAt.comp p hD
  intro i j
  have := second_derivative_symmetric_of_eventually h1 h2 (Pi.single j 1) (Pi.single i 1)
  simp only [ContinuousLinearMap.comp_apply, dualityDotLin_apply, dualityDotCLM_apply,
    dotProduct_single, mul_one] at this
  simpa [jacobian] using this

/-- **Proposition 3.G.2(iv)** (MWG, pp. 69-70). `D_p h(p̄, ū) p̄ = 0`, from homogeneity of degree
zero of `h(·, ū)`. -/
theorem proposition_3_G_2_iv {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {ub : ℝ}
    {hf : (Fin L → ℝ) → (Fin L → ℝ)} (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) : D p = 0 := by
  set γ : ℝ → Fin L → ℝ := fun t => p + t • p with hγ
  have hγd : HasDerivAt γ p 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => hf (γ t)) (D p) 0 := by
    have hD' := hD
    rw [← hγ0] at hD'
    exact hD'.comp_hasDerivAt 0 hγd
  have hconst : (fun t => hf (γ t)) =ᶠ[𝓝 0] fun _ => hf p := by
    have : ∀ᶠ t : ℝ in 𝓝 0, -1 < t := lt_mem_nhds (by norm_num)
    filter_upwards [this] with t ht
    have hpos : 0 < 1 + t := by linarith
    have hγt : γ t = (1 + t) • p := by simp [γ, add_smul]
    have hmem := hhf (γ t) (by rw [hγt]; exact fun l => mul_pos hpos (hp l))
    rw [hγt, proposition_3_E_3_i u p ub hpos] at hmem
    rw [hγt]
    exact exercise_3_E_4_unique hu hq hp ub hmem (hhf p hp)
  have h0 : HasDerivAt (fun t => hf (γ t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (hf p)).congr_of_eventuallyEq hconst
  exact hcomp.unique h0

/-- **Section 3.G** (MWG, p. 70). Every good has at least one (weak) substitute: if
`D_p h(p̄, ū)` is negative semidefinite with `D_p h(p̄, ū) p̄ = 0`, `p̄ ≫ 0` and there is a good
`k₀ ≠ l`, then `∂h_l/∂p_k ≥ 0` for some `k ≠ l`. -/
theorem every_good_has_substitute {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} {p : Fin L → ℝ}
    (hp : StrictlyPositive p) (hnsd : NegSemidef (jacobian D)) (hDp : D p = 0) (l : Fin L)
    {k₀ : Fin L} (hk₀ : k₀ ≠ l) : ∃ k, k ≠ l ∧ 0 ≤ jacobian D l k := by
  by_contra h
  push Not at h
  have hdiag : jacobian D l l ≤ 0 := by
    have := hnsd (Pi.single l 1)
    simpa [jacobian_mulVec, jacobian] using this
  have hrow : ∑ k, jacobian D l k * p k = 0 := by
    have := congrFun (jacobian_mulVec D p) l
    rw [hDp] at this
    simpa [Matrix.mulVec, dotProduct] using this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hrow
  have hneg : ∑ k ∈ Finset.univ.erase l, jacobian D l k * p k < 0 :=
    Finset.sum_neg (fun k hk => mul_neg_of_neg_of_pos (h k (Finset.ne_of_mem_erase hk)) (hp k))
      ⟨k₀, Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ _⟩⟩
  have := mul_nonpos_of_nonpos_of_nonneg hdiag (hp l).le
  linarith

/-- The derivative of `q ↦ x(q, e(q, ū))` composed from `D_x` and Shephard's lemma has
derivative matrix equal to the Slutsky matrix `S = D_p x + D_w x xᵀ`. -/
theorem jacobian_slutsky_comp (Dx : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (x : Fin L → ℝ) :
    jacobian (Dx.comp ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod (dualityDotCLM x))) =
      slutskyMatrix Dx x := by
  ext l k
  simp only [jacobian, slutskyMatrix, Matrix.of_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, dualityDotCLM_apply,
    dotProduct_single, mul_one, priceEffect, wealthEffect]
  have : ((Pi.single k 1 : Fin L → ℝ), x k) = (Pi.single k 1, 0) + x k • ((0 : Fin L → ℝ), 1) := by
    ext <;> simp
  rw [this, map_add, map_smul]
  simp [mul_comm]

/-- `v(p, w) > u(0)` at `p ≫ 0`, `w > 0` under local nonsatiation. -/
theorem relations_indirectUtility_gt_zero {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hrep : RepresentsOn (nonnegOrthant L) u r)
    (hu : ContinuousOn u (nonnegOrthant L)) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 < w) :
    u 0 < indirectUtility u p w :=
  (exp_indirectUtility_ge_zero hu hp le_rfl).trans_lt
    (proposition_3_D_3_ii_wealth hrep hu hlns hp le_rfl hw)

/-- **Proposition 3.G.3** (MWG, p. 71; the Slutsky equation). Let `u` be continuous on `ℝ^L_+`,
representing a locally nonsatiated, strictly convex `≿`; let `x(·, ·)` be a Walrasian demand
function (a selection from `x(p, w)` on `p ≫ 0`, `w > 0`) with derivative `D_x` at `(p̄, w̄)`,
and `ū = v(p̄, w̄)`. Then any Hicksian demand function `h(·, ū)` is differentiable at `p̄` with
derivative `q ↦ D_x(q, x(p̄, w̄)·q)`, whose matrix is the Slutsky matrix:
`∂h_l/∂p_k = ∂x_l/∂p_k + (∂x_l/∂w) x_k` (3.G.3)-(3.G.4). -/
theorem proposition_3_G_3 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) (hsc : PrefStrictlyConvex (nonnegOrthant L) r)
    {xf : DemandFunction L} (hxf : ∀ p w, PWDomain p w → xf p w ∈ walrasianDemand u p w)
    {p₀ : Fin L → ℝ} {w₀ : ℝ} (hpw : PWDomain p₀ w₀)
    {Dx : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry xf) Dx (p₀, w₀))
    {hf : (Fin L → ℝ) → (Fin L → ℝ)}
    (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q (indirectUtility u p₀ w₀)) :
    HasFDerivAt hf
        (Dx.comp ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod (dualityDotCLM (xf p₀ w₀)))) p₀ ∧
      jacobian (Dx.comp ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod
        (dualityDotCLM (xf p₀ w₀)))) = slutskyMatrix Dx (xf p₀ w₀) := by
  have hq := (prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp hsc
  set ub := indirectUtility u p₀ w₀ with hub_def
  have hx₀ := hxf p₀ w₀ hpw
  have hub : u 0 < ub := relations_indirectUtility_gt_zero hrep hu hlns hpw.1 hpw.2
  have huxf : u (xf p₀ w₀) = ub := (indirectUtility_eq_of_mem hx₀).symm
  have hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x := ⟨xf p₀ w₀, hx₀.1.1, huxf.ge⟩
  have hepos : ∀ q, StrictlyPositive q → 0 < expenditure u q ub := by
    intro q hq'
    obtain ⟨y, hy⟩ := exercise_3_E_3 hu hq' hne
    have hy0 : y ≠ 0 := by
      rintro rfl
      linarith [hy.1.2]
    rw [expenditure_eq_of_mem hy]
    exact exp_dotProduct_pos hq' hy.1.1 hy0
  have hcomp : ∀ q, StrictlyPositive q → xf q (expenditure u q ub) ∈ hicksianDemand u q ub := by
    intro q hq'
    rw [equation_3_E_4_left hrep hu hlns hq' hub hne]
    exact hxf q _ ⟨hq', hepos q hq'⟩
  have he₀ : expenditure u p₀ ub = w₀ := by
    rw [hub_def]; exact equation_3_E_1_left hrep hu hlns hpw.1 hpw.2.le
  have hx₀h : xf p₀ w₀ ∈ hicksianDemand u p₀ ub := by
    have := hcomp p₀ hpw.1
    rwa [he₀] at this
  have hsh := shephard_lemma hu hq hpw.1 hx₀h
  have hφ : HasFDerivAt (fun q => (q, expenditure u q ub))
      ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod (dualityDotCLM (xf p₀ w₀))) p₀ :=
    (hasFDerivAt_id p₀).prodMk hsh
  have hD' : HasFDerivAt (Function.uncurry xf) Dx (p₀, expenditure u p₀ ub) := by
    rw [he₀]; exact hD
  have hchain := hD'.comp p₀ hφ
  refine ⟨?_, jacobian_slutsky_comp Dx _⟩
  apply hchain.congr_of_eventuallyEq
  filter_upwards [relations_eventually_strictlyPositive hpw.1] with q hq'
  exact exercise_3_E_4_unique hu hq hq' ub (hhf q hq') (hcomp q hq')

/-- **Section 3.G** (MWG, p. 72). When demand is generated by preference maximization, the
Slutsky matrix `S(p̄, w̄)` is negative semidefinite, symmetric and satisfies `S(p̄, w̄) p̄ = 0`. -/
theorem slutsky_matrix_properties {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) (hsc : PrefStrictlyConvex (nonnegOrthant L) r)
    {xf : DemandFunction L} (hxf : ∀ p w, PWDomain p w → xf p w ∈ walrasianDemand u p w)
    {p₀ : Fin L → ℝ} {w₀ : ℝ} (hpw : PWDomain p₀ w₀)
    {Dx : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry xf) Dx (p₀, w₀)) :
    NegSemidef (slutskyMatrix Dx (xf p₀ w₀)) ∧
      (∀ i j, slutskyMatrix Dx (xf p₀ w₀) i j = slutskyMatrix Dx (xf p₀ w₀) j i) ∧
      (slutskyMatrix Dx (xf p₀ w₀)).mulVec p₀ = 0 := by
  have hq := (prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp hsc
  set ub := indirectUtility u p₀ w₀
  have hx₀ := hxf p₀ w₀ hpw
  have hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x :=
    ⟨xf p₀ w₀, hx₀.1.1, (indirectUtility_eq_of_mem hx₀).le⟩
  have hsel : ∀ q, ∃ y, StrictlyPositive q → y ∈ hicksianDemand u q ub := by
    intro q
    by_cases hq' : StrictlyPositive q
    · obtain ⟨y, hy⟩ := exercise_3_E_3 hu hq' hne
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hq'⟩
  choose hf hhf using hsel
  obtain ⟨hdiff, hjac⟩ := proposition_3_G_3 hrep hu hlns hsc hxf hpw hD hhf
  rw [← hjac]
  refine ⟨proposition_3_G_2_ii u hhf hpw.1 hdiff, proposition_3_G_2_iii hu hq hhf hpw.1 hdiff, ?_⟩
  rw [jacobian_mulVec]
  exact proposition_3_G_2_iv hu hq hhf hpw.1 hdiff

/-- **Section 3.G** (MWG, p. 73). It is impossible to find (continuous, locally nonsatiated,
strictly convex) preferences that rationalize a differentiable demand function whose Slutsky
matrix is not symmetric at some `(p̄, w̄)`. -/
theorem no_rationalization_of_asymmetric_slutsky {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hrep : RepresentsOn (nonnegOrthant L) u r)
    (hu : ContinuousOn u (nonnegOrthant L)) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {xf : DemandFunction L}
    {p₀ : Fin L → ℝ} {w₀ : ℝ} (hpw : PWDomain p₀ w₀)
    {Dx : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry xf) Dx (p₀, w₀)) {i j : Fin L}
    (hasym : slutskyMatrix Dx (xf p₀ w₀) i j ≠ slutskyMatrix Dx (xf p₀ w₀) j i) :
    ¬ ∀ p w, PWDomain p w → xf p w ∈ walrasianDemand u p w :=
  fun hxf => hasym ((slutsky_matrix_properties hrep hu hlns hsc hxf hpw hD).2.1 i j)

/-- **Section 3.G** (MWG, p. 72; Figure 3.G.2). Hicksian versus Slutsky wealth compensation:
for `x̄ ∈ x(p̄, w̄)` and `ū = u(x̄)`, `Δw_Hicks = e(p', ū) - w̄ ≤ p'·x̄ - w̄ = Δw_Slutsky`. -/
theorem hicks_le_slutsky_compensation (u : (Fin L → ℝ) → ℝ) {p₀ p' : Fin L → ℝ} {w₀ : ℝ}
    (hp' : StrictlyPositive p') {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p₀ w₀) :
    expenditure u p' (u x) - w₀ ≤ p' ⬝ᵥ x - w₀ := by
  have := supportFn_le (exp_bddBelow hp' (u x)) (⟨hx.1.1, le_rfl⟩ : x ∈ empConstraintSet u (u x))
  change expenditure u p' (u x) ≤ _ at this
  linarith

/-- **Proposition 3.G.4** (MWG, p. 73; Roy's identity), in the form that holds without extra
assumptions: if `v` is differentiable at `(p̄, w̄) ≫ 0` with derivative `D_v`, then
`∂v/∂p_l + (∂v/∂w) x_l(p̄, w̄) = 0` for every `l`; if moreover `∂v/∂w ≠ 0`,
`x_l(p̄, w̄) = -(∂v/∂p_l)/(∂v/∂w)`. -/
theorem proposition_3_G_4 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) (hsc : PrefStrictlyConvex (nonnegOrthant L) r)
    {p₀ : Fin L → ℝ} {w₀ : ℝ} (hpw : PWDomain p₀ w₀)
    {Dv : ((Fin L → ℝ) × ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun q : (Fin L → ℝ) × ℝ => indirectUtility u q.1 q.2) Dv (p₀, w₀))
    {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p₀ w₀) :
    (∀ l, Dv (Pi.single l 1, 0) + Dv (0, 1) * x l = 0) ∧
      (Dv (0, 1) ≠ 0 → ∀ l, x l = -(Dv (Pi.single l 1, 0) / Dv (0, 1))) := by
  have hq := (prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp hsc
  set ub := indirectUtility u p₀ w₀ with hub_def
  have huxf : u x = ub := (indirectUtility_eq_of_mem hx).symm
  have hub : u 0 < ub := relations_indirectUtility_gt_zero hrep hu hlns hpw.1 hpw.2
  have hne : ∃ y ∈ nonnegOrthant L, ub ≤ u y := ⟨x, hx.1.1, huxf.ge⟩
  obtain ⟨hxh, he₀⟩ := proposition_3_E_1_i hrep hlns hx
  rw [huxf] at hxh he₀
  have hsh := shephard_lemma hu hq hpw.1 hxh
  have hφ : HasFDerivAt (fun q => (q, expenditure u q ub))
      ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod (dualityDotCLM x)) p₀ :=
    (hasFDerivAt_id p₀).prodMk hsh
  have hD' : HasFDerivAt (fun q : (Fin L → ℝ) × ℝ => indirectUtility u q.1 q.2) Dv
      (p₀, expenditure u p₀ ub) := by
    rw [he₀]; exact hD
  have hchain := hD'.comp p₀ hφ
  have hconst : (fun q => indirectUtility u q (expenditure u q ub)) =ᶠ[𝓝 p₀] fun _ => ub := by
    filter_upwards [relations_eventually_strictlyPositive hpw.1] with q hq'
    exact equation_3_E_1_right hu hq' hub hne
  have h0 : HasFDerivAt (fun q => indirectUtility u q (expenditure u q ub)) 0 p₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) ub p₀).congr_of_eventuallyEq hconst
  have heq := hchain.unique h0
  have key : ∀ l, Dv (Pi.single l 1, 0) + Dv (0, 1) * x l = 0 := by
    intro l
    have := congrArg (fun f : (Fin L → ℝ) →L[ℝ] ℝ => f (Pi.single l 1)) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, dualityDotCLM_apply, dotProduct_single, mul_one,
      zero_apply] at this
    have hsplit : ((Pi.single l 1 : Fin L → ℝ), x l) =
        (Pi.single l 1, 0) + x l • ((0 : Fin L → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at this
    linarith
  refine ⟨key, fun hw l => ?_⟩
  have := key l
  field_simp
  linarith

/-- The utility `(x₁ - 1)³` on `ℝ¹_+` of correction B4. -/
def royCounterexampleUtility (x : Fin 1 → ℝ) : ℝ := (x 0 - 1) ^ 3

/-- The cube is strictly increasing. -/
theorem relations_cube_strictMono : StrictMono fun t : ℝ => t ^ 3 :=
  Odd.strictMono_pow (by decide)

/-- For the utility `(x₁ - 1)³` on `ℝ¹_+`, `v(p, w) = (w/p - 1)³` and `x(p, w) = w/p`. -/
theorem royCounterexample_demand {p : Fin 1 → ℝ} (hp : 0 < p 0) {w : ℝ} (hw : 0 ≤ w) :
    (fun _ => w / p 0) ∈ walrasianDemand royCounterexampleUtility p w ∧
      indirectUtility royCounterexampleUtility p w = (w / p 0 - 1) ^ 3 := by
  have hdot : ∀ y : Fin 1 → ℝ, p ⬝ᵥ y = p 0 * y 0 := by intro y; simp [dotProduct]
  have hmem : (fun _ => w / p 0) ∈ walrasianDemand royCounterexampleUtility p w := by
    refine ⟨⟨fun _ => div_nonneg hw hp.le, ?_⟩, fun y hy => ?_⟩
    · rw [hdot, mul_div_cancel₀ _ hp.ne']
    · have h1 := hy.2
      rw [hdot] at h1
      have h2 : y 0 ≤ w / p 0 := by rw [le_div_iff₀ hp]; linarith
      exact relations_cube_strictMono.monotone (by linarith : y 0 - 1 ≤ w / p 0 - 1)
  exact ⟨hmem, (indirectUtility_eq_of_mem hmem).trans rfl⟩

/-- **Proposition 3.G.4** as printed (MWG, p. 73) is false when `∂v/∂w = 0` (correction B4).
For `L = 1` and `u(x) = (x - 1)³` (continuous, locally nonsatiated, strictly convex on `ℝ¹_+`),
`v(p, w) = (w/p - 1)³` is differentiable at `(1, 1)` with zero derivative, so
`-(∂v/∂p)/(∂v/∂w)` is `0/0` (in Lean, `0`), while `x(1, 1) = 1`. -/
theorem proposition_3_G_4_printed_counterexample :
    RepresentsOn (nonnegOrthant 1) royCounterexampleUtility (utilityPref royCounterexampleUtility) ∧
      ContinuousOn royCounterexampleUtility (nonnegOrthant 1) ∧
      LocallyNonsatiated (nonnegOrthant 1) (utilityPref royCounterexampleUtility) ∧
      PrefStrictlyConvex (nonnegOrthant 1) (utilityPref royCounterexampleUtility) ∧
      HasFDerivAt (fun q : (Fin 1 → ℝ) × ℝ => indirectUtility royCounterexampleUtility q.1 q.2)
        (0 : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ) (1, 1) ∧
      walrasianDemand royCounterexampleUtility 1 1 = {1} ∧
      (1 : Fin 1 → ℝ) 0 ≠ -((0 : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ) (Pi.single 0 1, 0) /
        (0 : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ) (0, 1)) := by
  have hmono : ∀ a b : Fin 1 → ℝ, a 0 < b 0 →
      royCounterexampleUtility a < royCounterexampleUtility b := by
    intro a b h
    exact relations_cube_strictMono (by linarith : a 0 - 1 < b 0 - 1)
  have hle : ∀ a b : Fin 1 → ℝ, royCounterexampleUtility a ≤ royCounterexampleUtility b →
      a 0 ≤ b 0 := by
    intro a b h
    by_contra h'
    exact absurd h (not_le.mpr (hmono b a (not_le.mp h')))
  refine ⟨representsOn_utilityPref _ _, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · exact (by unfold royCounterexampleUtility; fun_prop :
      Continuous royCounterexampleUtility).continuousOn
  · intro x hx ε hε
    refine ⟨x + fun _ => ε, fun l => add_nonneg (hx l) hε.le, ?_, ?_⟩
    · rw [euclidDist_add_const]
      simp [abs_of_pos hε]
    · exact ⟨(hmono _ _ (by simp [hε])).le, not_le.mpr (hmono _ _ (by simp [hε]))⟩
  · intro x _ y _ z _ hy hz hyz α hα0 hα1
    have hy' := hle x y hy
    have hz' := hle x z hz
    have hyz' : y 0 ≠ z 0 := by
      intro h
      apply hyz
      funext i
      fin_cases i
      exact h
    have hmix : x 0 < (α • y + (1 - α) • z) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne hyz' with h | h
      · nlinarith
      · nlinarith
    exact ⟨(hmono _ _ hmix).le, not_le.mpr (hmono _ _ hmix)⟩
  · have hev : (fun q : (Fin 1 → ℝ) × ℝ => indirectUtility royCounterexampleUtility q.1 q.2)
        =ᶠ[𝓝 (1, 1)]
        fun q => (q.2 / q.1 0 - 1) ^ 3 := by
      have h1 : ∀ᶠ q : (Fin 1 → ℝ) × ℝ in 𝓝 (1, 1), 0 < q.1 0 :=
        (continuous_apply 0 |>.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (by simp))
      have h2 : ∀ᶠ q : (Fin 1 → ℝ) × ℝ in 𝓝 (1, 1), 0 < q.2 :=
        continuous_snd.continuousAt.eventually (lt_mem_nhds (by simp))
      filter_upwards [h1, h2] with q hq1 hq2
      exact (royCounterexample_demand hq1 hq2.le).2
    apply HasFDerivAt.congr_of_eventuallyEq _ hev
    have hg : DifferentiableAt ℝ (fun q : (Fin 1 → ℝ) × ℝ => q.2 / q.1 0 - 1) (1, 1) := by
      fun_prop (disch := simp)
    have := hg.hasFDerivAt.pow 3
    convert this using 1
    simp
  · have hone : (fun _ : Fin 1 => (1 : ℝ) / (1 : Fin 1 → ℝ) 0) = 1 := by
      funext; simp
    have := (royCounterexample_demand (p := 1) (by simp) zero_le_one).1
    rw [hone] at this
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨this, fun y hy => ?_⟩
    have h1 := hy.2 1 this.1
    have h2 := hy.1.2
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Pi.one_apply, one_mul,
      Finset.sum_singleton] at h2
    have h3 := hle _ _ h1
    funext i
    rw [Subsingleton.elim i 0]
    simp only [Pi.one_apply] at h3 ⊢
    linarith

/-- **Exercise 3.G.1** (MWG, p. 99). Proposition 3.G.1 follows from Roy's identity: if `v` is
differentiable at `(p̄, e(p̄))` with `∂v/∂w ≠ 0`, `e` is differentiable at `p̄`, `v(p, e(p)) = ū`
near `p̄`, and Roy's identity holds for `x̄ = x(p̄, e(p̄)) = h(p̄, ū)`, then `∇e(p̄) = x̄`. -/
theorem exercise_3_G_1 {E : (Fin L → ℝ) → ℝ} {V : (Fin L → ℝ) × ℝ → ℝ} {p₀ x : Fin L → ℝ}
    {ub : ℝ} {E' : (Fin L → ℝ) →L[ℝ] ℝ} {Dv : ((Fin L → ℝ) × ℝ) →L[ℝ] ℝ}
    (hE : HasFDerivAt E E' p₀) (hV : HasFDerivAt V Dv (p₀, E p₀))
    (hid : ∀ᶠ q in 𝓝 p₀, V (q, E q) = ub) (hw : Dv (0, 1) ≠ 0)
    (hroy : ∀ l, x l = -(Dv (Pi.single l 1, 0) / Dv (0, 1))) : gradientVec E' = x := by
  have hφ : HasFDerivAt (fun q => (q, E q)) ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod E') p₀ :=
    (hasFDerivAt_id p₀).prodMk hE
  have hchain := hV.comp p₀ hφ
  have h0 : HasFDerivAt (fun q => V (q, E q)) 0 p₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) ub p₀).congr_of_eventuallyEq hid
  have heq := hchain.unique h0
  funext l
  have := congrArg (fun f : (Fin L → ℝ) →L[ℝ] ℝ => f (Pi.single l 1)) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] at this
  have hsplit : ((Pi.single l 1 : Fin L → ℝ), E' (Pi.single l 1)) =
      (Pi.single l 1, 0) + E' (Pi.single l 1) • ((0 : Fin L → ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at this
  rw [hroy l, gradientVec]
  field_simp
  linarith

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/IntegrabilityBasic.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Integrability: recovering preferences from the expenditure function

MWG, Section 3.H, pp. 75-78 ("Recovering Preferences from the Expenditure Function").

* `recoveredSet E` is the book's at-least-as-good set `V_u = {x ∈ ℝ^L_+ : p·x ≥ e(p, u) for all
  p ≫ 0}` for the function `E = e(·, u)`.
* Proposition 3.H.1: if `E` is concave, homogeneous of degree one and nondecreasing on `p ≫ 0`
  and differentiable at `p̄ ≫ 0`, then `∇E(p̄) ∈ V_u` and `E(p̄) = p̄·∇E(p̄) = min {p̄·x : x ∈ V_u}`
  (`proposition_3_H_1`). Strict monotonicity in `u` and continuity are not needed.
* The small-type remark on p. 78 (the proposition holds without differentiability) is proved for
  `E` continuous on `p ≫ 0` through a supergradient (`integ_exists_supergradient`,
  `proposition_3_H_1_general`), and `V_u` generates the expenditure function of any continuous
  utility (`recoveredSet_generates_expenditure`).
* The claims after the proposition (p. 77): `V_u` is closed, convex and bounded below, and
  `V_{u'} ⊊ V_u` for `u' > u`.

The recovered utility (Exercise 3.H.1) is in `IntegrabilityUtility`; the closed-convex-hull remark
of p. 78 and Exercise 3.H.2 are in `IntegrabilityExercises`.
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties
  Filter Topology

variable {L : ℕ}

/-- **Section 3.H** (MWG, p. 77). The at-least-as-good set recovered from `E = e(·, u)`:
`V_u = {x ∈ ℝ^L_+ : p·x ≥ e(p, u) for all p ≫ 0}`. -/
def recoveredSet (E : (Fin L → ℝ) → ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ nonnegOrthant L ∧ ∀ p, StrictlyPositive p → E p ≤ p ⬝ᵥ x}

/-- Homogeneity of degree one on `p ≫ 0`: `E(αp) = αE(p)` for `α > 0`. -/
def HD1OnPos (E : (Fin L → ℝ) → ℝ) : Prop :=
  ∀ p, StrictlyPositive p → ∀ α : ℝ, 0 < α → E (α • p) = α * E p

/-- `E` is nondecreasing on `p ≫ 0`: `p ≤ q` implies `E(p) ≤ E(q)`. -/
def MonotoneOnPos (E : (Fin L → ℝ) → ℝ) : Prop :=
  ∀ p q, StrictlyPositive p → p ≤ q → E p ≤ E q

/-- The set `{p : p ≫ 0}` of strictly positive price vectors. -/
def posPrices (L : ℕ) : Set (Fin L → ℝ) := {p | StrictlyPositive p}

/-- A vector `≥` a strictly positive one is strictly positive. -/
theorem integ_strictlyPositive_of_le {p q : Fin L → ℝ} (hp : StrictlyPositive p) (h : p ≤ q) :
    StrictlyPositive q := fun l => (hp l).trans_le (h l)

/-- A linear functional applied to a vector is the dot product with its gradient. -/
theorem integ_apply_eq_dot (f : (Fin L → ℝ) →L[ℝ] ℝ) (z : Fin L → ℝ) :
    f z = gradientVec f ⬝ᵥ z := by
  conv_lhs => rw [← dualityDotCLM_gradientVec f]
  rw [dualityDotCLM_apply]

/-- **Section M.C** (MWG, p. 931), the pointwise form of Theorem M.C.1 used in the proof of
Proposition 3.H.1: a concave `E` on a convex set `A`, differentiable at `p ∈ A`, satisfies
`E(p') ≤ E(p) + ∇E(p)·(p' - p)` for every `p' ∈ A`. -/
theorem integ_concave_le_tangent {A : Set (Fin L → ℝ)} {E : (Fin L → ℝ) → ℝ}
    {E' : (Fin L → ℝ) →L[ℝ] ℝ} (hc : ConcaveOn ℝ A E) {p p' : Fin L → ℝ} (hp : p ∈ A)
    (hp' : p' ∈ A) (hd : HasFDerivAt E E' p) : E p' ≤ E p + E' (p' - p) := by
  have hdl := mc_line_hasDerivAt hd (p' - p)
  have key : E p' - E p ≤ E' (p' - p) := by
    apply mc_le_deriv_of_slope hdl
    intro t ht0 ht1
    have hconc := hc.2 hp' hp ht0.le (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
    have heq : t • p' + (1 - t) • p = p + t • (p' - p) := by module
    rw [heq, smul_eq_mul, smul_eq_mul] at hconc
    simp only [zero_smul, add_zero]
    rw [le_div_iff₀ ht0]
    linarith
  linarith

/-- **Euler's formula** (MWG, p. 77, proof of Proposition 3.H.1). If `E` is homogeneous of
degree one on `p ≫ 0` and differentiable at `p ≫ 0`, then `∇E(p)·p = E(p)`. -/
theorem integ_euler {E : (Fin L → ℝ) → ℝ} {E' : (Fin L → ℝ) →L[ℝ] ℝ} (hh : HD1OnPos E)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) (hd : HasFDerivAt E E' p) : E' p = E p := by
  have h1 : HasDerivAt (fun t : ℝ => E (t • p)) (E' p) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
    have hd' : HasFDerivAt E E' ((1 : ℝ) • p) := by simpa using hd
    exact hd'.comp_hasDerivAt (1 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ => t * E p) (E p) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (E p)
  have heq : (fun t : ℝ => E (t • p)) =ᶠ[𝓝 1] fun t => t * E p := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hh p hp t ht
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2

/-- **Section 3.H** (MWG, p. 77). A nondecreasing `E`, differentiable at `p ≫ 0`, has a
nonnegative gradient there. -/
theorem integ_gradient_nonneg {E : (Fin L → ℝ) → ℝ} {E' : (Fin L → ℝ) →L[ℝ] ℝ}
    (hm : MonotoneOnPos E) {p : Fin L → ℝ} (hp : StrictlyPositive p) (hd : HasFDerivAt E E' p)
    (l : Fin L) : 0 ≤ gradientVec E' l := by
  have hdl := mc_line_hasDerivAt hd (Pi.single l 1)
  apply mc_le_deriv_of_slope hdl
  intro t ht0 _
  have hle : p ≤ p + t • (Pi.single l 1 : Fin L → ℝ) := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : 0 ≤ (Pi.single l (1 : ℝ) : Fin L → ℝ) k := by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    nlinarith
  have := hm p _ hp hle
  simp only [zero_smul, add_zero]
  exact div_nonneg (by linarith) ht0.le

/-- The supergradient step of the proof of Proposition 3.H.1 (MWG, p. 77). If `g` is a
supergradient of `E` at `p ≫ 0` (on `p ≫ 0`), and `E` is homogeneous of degree one and
nondecreasing, then `g ∈ V_u` and `p·g = E(p)`. -/
theorem integ_supergradient_mem {E : (Fin L → ℝ) → ℝ} (hh : HD1OnPos E) (hm : MonotoneOnPos E)
    {p g : Fin L → ℝ} (hp : StrictlyPositive p)
    (hg : ∀ q, StrictlyPositive q → E q ≤ E p + g ⬝ᵥ (q - p)) :
    g ∈ recoveredSet E ∧ p ⬝ᵥ g = E p := by
  have h2 := hg ((2 : ℝ) • p) (fun l => by
    simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hp l])
  have hh2 := hh p hp 2 (by norm_num)
  have hhalf := hg ((1 / 2 : ℝ) • p) (fun l => by
    simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hp l])
  have hhh := hh p hp (1 / 2) (by norm_num)
  rw [hh2, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
  rw [hhh, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hhalf
  have hpg : p ⬝ᵥ g = E p := by
    rw [dotProduct_comm]
    linarith
  refine ⟨⟨fun l => ?_, fun q hq => ?_⟩, hpg⟩
  · have hle : p ≤ p + Pi.single l 1 := by
      intro k
      simp only [Pi.add_apply]
      have : 0 ≤ (Pi.single l (1 : ℝ) : Fin L → ℝ) k := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      linarith
    have h1 := hm p _ hp hle
    have h3 := hg _ (integ_strictlyPositive_of_le hp hle)
    rw [add_sub_cancel_left] at h3
    have : g ⬝ᵥ Pi.single l 1 = g l := by simp
    linarith
  · have := hg q hq
    rw [dotProduct_sub] at this
    rw [dotProduct_comm] at hpg
    rw [dotProduct_comm]
    linarith

/-- **Proposition 3.H.1** (MWG, p. 77). Let `E = e(·, u)` be concave, homogeneous of degree one
and nondecreasing on `p ≫ 0`, and differentiable at `p ≫ 0`. Then `∇E(p) ∈ V_u` and
`E(p) = p·∇E(p) = min {p·x : x ∈ V_u}`. (Differentiability is used only at `p`; strict
monotonicity in `u` and continuity are not needed.) -/
theorem proposition_3_H_1 {E : (Fin L → ℝ) → ℝ} {E' : (Fin L → ℝ) →L[ℝ] ℝ}
    (hc : ConcaveOn ℝ (posPrices L) E) (hh : HD1OnPos E) (hm : MonotoneOnPos E)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) (hd : HasFDerivAt E E' p) :
    gradientVec E' ∈ supportArgmin (recoveredSet E) p ∧
      E p = p ⬝ᵥ gradientVec E' ∧ supportFn (recoveredSet E) p = E p := by
  have hg : ∀ q, StrictlyPositive q → E q ≤ E p + gradientVec E' ⬝ᵥ (q - p) := by
    intro q hq
    have := integ_concave_le_tangent hc hp hq hd
    rwa [integ_apply_eq_dot] at this
  obtain ⟨hmem, hpg⟩ := integ_supergradient_mem hh hm hp hg
  have hargmin : gradientVec E' ∈ supportArgmin (recoveredSet E) p :=
    ⟨hmem, fun y hy => hpg ▸ hy.2 p hp⟩
  exact ⟨hargmin, hpg.symm, (supportFn_eq_of_mem_argmin hargmin).trans hpg⟩

/-- A concave function that is continuous on `p ≫ 0` has a supergradient at every `p ≫ 0`
(via the Hahn-Banach separation of `(p, E(p))` from the open strict hypograph). -/
theorem integ_exists_supergradient {E : (Fin L → ℝ) → ℝ} (hc : ConcaveOn ℝ (posPrices L) E)
    (hcont : ContinuousOn E (posPrices L)) {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    ∃ g : Fin L → ℝ, ∀ q, StrictlyPositive q → E q ≤ E p + g ⬝ᵥ (q - p) := by
  set S : Set ((Fin L → ℝ) × ℝ) := {z | StrictlyPositive z.1 ∧ z.2 < E z.1} with hS
  have hSc : Convex ℝ S := by
    intro z hz z' hz' a b ha hb hab
    refine ⟨exp_convex_strictlyPositive L hz.1 hz'.1 ha hb hab, ?_⟩
    have hconc := hc.2 hz.1 hz'.1 ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconc ⊢
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [hz.2, hz'.2, mul_lt_mul_of_pos_left hz.2 ha',
        mul_le_mul_of_nonneg_left hz'.2.le hb]
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_mul, zero_add, one_mul] at hconc ⊢
      simp only [zero_smul, one_smul, zero_add] at hconc ⊢
      exact hz'.2
  have hPo : IsOpen {z : (Fin L → ℝ) × ℝ | StrictlyPositive z.1} :=
    (relations_isOpen_strictlyPositive L).preimage continuous_fst
  have hgc : ContinuousOn (fun z : (Fin L → ℝ) × ℝ => E z.1 - z.2)
      {z : (Fin L → ℝ) × ℝ | StrictlyPositive z.1} :=
    (hcont.comp continuousOn_fst fun z hz => hz).sub continuousOn_snd
  have hSo : IsOpen S := by
    have := hgc.isOpen_inter_preimage hPo (isOpen_Ioi (a := (0 : ℝ)))
    convert this using 1
    ext z
    simp [hS, sub_pos]
  have hpS : ((p, E p) : (Fin L → ℝ) × ℝ) ∉ S := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSc hSo hpS
  have hsplit : ∀ q : Fin L → ℝ, ∀ t : ℝ, f (q, t) = f (q, 0) + t * f (0, 1) := by
    intro q t
    have : ((q, t) : (Fin L → ℝ) × ℝ) = (q, 0) + t • ((0 : Fin L → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  set c := f (0, 1) with hcdef
  have hc0 : 0 < c := by
    have := hf (p, E p - 1) ⟨hp, by linarith⟩
    rw [hsplit, hsplit p (E p)] at this
    nlinarith
  set a : (Fin L → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (Fin L → ℝ) ℝ) with ha
  have haq : ∀ q, a q = f (q, 0) := fun q => rfl
  refine ⟨-(1 / c) • gradientVec a, fun q hq => ?_⟩
  have key : E q ≤ (f (p, 0) + E p * c - f (q, 0)) / c := by
    apply le_of_forall_lt
    intro t ht
    have := hf (q, t) ⟨hq, ht⟩
    rw [hsplit, hsplit p (E p)] at this
    rw [lt_div_iff₀ hc0]
    linarith
  have hdot : (-(1 / c) • gradientVec a) ⬝ᵥ (q - p) = (f (p, 0) - f (q, 0)) / c := by
    rw [smul_dotProduct, ← integ_apply_eq_dot, map_sub, haq, haq, smul_eq_mul]
    field_simp
    ring
  rw [hdot]
  have : (f (p, 0) + E p * c - f (q, 0)) / c = E p + (f (p, 0) - f (q, 0)) / c := by
    field_simp
    ring
  linarith

/-- **Proposition 3.H.1 without differentiability** (MWG, p. 78, small type). If `E = e(·, u)`
is continuous, concave, homogeneous of degree one and nondecreasing on `p ≫ 0`, then for every
`p ≫ 0` the minimum of `p·x` over `V_u` exists and equals `E(p)`. -/
theorem proposition_3_H_1_general {E : (Fin L → ℝ) → ℝ} (hc : ConcaveOn ℝ (posPrices L) E)
    (hcont : ContinuousOn E (posPrices L)) (hh : HD1OnPos E) (hm : MonotoneOnPos E)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    (supportArgmin (recoveredSet E) p).Nonempty ∧ supportFn (recoveredSet E) p = E p := by
  obtain ⟨g, hg⟩ := integ_exists_supergradient hc hcont hp
  obtain ⟨hmem, hpg⟩ := integ_supergradient_mem hh hm hp hg
  have hargmin : g ∈ supportArgmin (recoveredSet E) p := ⟨hmem, fun y hy => hpg ▸ hy.2 p hp⟩
  exact ⟨⟨g, hargmin⟩, (supportFn_eq_of_mem_argmin hargmin).trans hpg⟩

/-- **Section 3.H** (MWG, p. 77). `V_u` is closed. -/
theorem isClosed_recoveredSet (E : (Fin L → ℝ) → ℝ) : IsClosed (recoveredSet E) := by
  have : recoveredSet E = nonnegOrthant L ∩
      ⋂ p ∈ posPrices L, {x : Fin L → ℝ | E p ≤ p ⬝ᵥ x} := by
    ext x
    simp [recoveredSet, posPrices]
  rw [this]
  refine (exp_isClosed_nonnegOrthant L).inter (isClosed_biInter fun p _ => ?_)
  exact isClosed_le continuous_const (by fun_prop)

/-- **Section 3.H** (MWG, p. 77). `V_u` is convex. -/
theorem convex_recoveredSet (E : (Fin L → ℝ) → ℝ) : Convex ℝ (recoveredSet E) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_nonnegOrthant L hx.1 hy.1 ha hb hab, fun p hp => ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := hx.2 p hp
  have h2 := hy.2 p hp
  have h3 : a * E p + b * E p = E p := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **Section 3.H** (MWG, p. 77). `V_u` is bounded below (it lies in `ℝ^L_+`). -/
theorem recoveredSet_subset_orthant (E : (Fin L → ℝ) → ℝ) :
    recoveredSet E ⊆ nonnegOrthant L := fun _ hx => hx.1

/-- `V_u` is closed upward in `ℝ^L_+`: `x ∈ V_u` and `y ≥ x` give `y ∈ V_u`. -/
theorem recoveredSet_upward {E : (Fin L → ℝ) → ℝ} {x y : Fin L → ℝ} (hx : x ∈ recoveredSet E)
    (hxy : x ≤ y) : y ∈ recoveredSet E :=
  ⟨fun l => (hx.1 l).trans (hxy l), fun p hp =>
    (hx.2 p hp).trans (dotProduct_le_dotProduct_of_nonneg_left hxy fun l => (hp l).le)⟩

/-- **Section 3.H** (MWG, p. 77). If `e` is nondecreasing in `u`, then `u ≤ u'` gives
`V_{u'} ⊆ V_u`. -/
theorem recoveredSet_antitone {E : (Fin L → ℝ) → ℝ → ℝ} {u u' : ℝ}
    (hmono : ∀ p, StrictlyPositive p → E p u ≤ E p u') :
    recoveredSet (fun p => E p u') ⊆ recoveredSet (fun p => E p u) :=
  fun _ hx => ⟨hx.1, fun p hp => (hmono p hp).trans (hx.2 p hp)⟩

/-- **Section 3.H** (MWG, p. 77). If `e` is strictly increasing in `u` and `e(·, u)` has the
properties of Proposition 3.H.1 and is differentiable at some `p ≫ 0`, then `u < u'` gives
`V_{u'} ⊊ V_u`. -/
theorem recoveredSet_ssubset {E : (Fin L → ℝ) → ℝ → ℝ} {u u' : ℝ}
    (hmono : ∀ p, StrictlyPositive p → E p u < E p u')
    (hc : ConcaveOn ℝ (posPrices L) fun p => E p u) (hh : HD1OnPos fun p => E p u)
    (hm : MonotoneOnPos fun p => E p u) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {E' : (Fin L → ℝ) →L[ℝ] ℝ} (hd : HasFDerivAt (fun q => E q u) E' p) :
    recoveredSet (fun p => E p u') ⊂ recoveredSet (fun p => E p u) := by
  refine ⟨recoveredSet_antitone fun q hq => (hmono q hq).le, fun hsub => ?_⟩
  obtain ⟨hargmin, hval, -⟩ := proposition_3_H_1 hc hh hm hp hd
  have := (hsub hargmin.1).2 p hp
  have h2 := hmono p hp
  simp only at hval this
  linarith

/-- **Section 3.H** (MWG, pp. 77-78, Figure 3.H.1). If `x` lies in an expenditure-minimizing
set `K ⊆ ℝ^L_+` whose support function is `E`, then `x ∈ V_u`: the actual at-least-as-good set is
contained in `V_u`. -/
theorem subset_recoveredSet {K : Set (Fin L → ℝ)} (hK : K ⊆ nonnegOrthant L) :
    K ⊆ recoveredSet (supportFn K) := by
  intro x hx
  refine ⟨hK hx, fun p hp => supportFn_le ?_ hx⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hp l).le (hK hy l)

/-- **Section 3.H** (MWG, p. 78, small type). The expenditure function of any utility `u`
continuous on `ℝ^L_+` is generated by the convex set `V_u` as well: `V_u` contains the actual
at-least-as-good set `{x ≥ 0 : u(x) ≥ ū}`, and `min {p·x : x ∈ V_u} = e(p, ū)` for `p ≫ 0`
(for `ū` attainable, so that Proposition 3.E.2 applies). -/
theorem recoveredSet_generates_expenditure {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {ub : ℝ}
    (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    empConstraintSet u ub ⊆ recoveredSet (fun q => expenditure u q ub) ∧
      (supportArgmin (recoveredSet fun q => expenditure u q ub) p).Nonempty ∧
      supportFn (recoveredSet fun q => expenditure u q ub) p = expenditure u p ub := by
  refine ⟨subset_recoveredSet fun _ hx => hx.1, ?_⟩
  have hcont : ContinuousOn (fun q => expenditure u q ub) (posPrices L) := by
    intro q hq
    have h := proposition_3_E_2_iv hrep hu hlns (q, ub) ⟨hq, hne⟩
    have hmap : Set.MapsTo (fun q : Fin L → ℝ => (q, ub)) (posPrices L) (expDomain u) :=
      fun q' hq' => ⟨hq', hne⟩
    exact ContinuousWithinAt.comp (g := fun z : (Fin L → ℝ) × ℝ => expenditure u z.1 z.2)
      (f := fun q : Fin L → ℝ => (q, ub)) h
      (continuous_id.prodMk continuous_const).continuousWithinAt hmap
  exact proposition_3_H_1_general (proposition_3_E_2_iii u ub) hcont
    (fun q _ α hα => proposition_3_E_2_i u q ub hα)
    (fun q q' hq hqq => proposition_3_E_2_ii_prices u hq hqq ub) hp

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/WelfareBasic.lean
at commit 1d3b13b. Only namespace, import prefixes, attribution and layout are adapted.

# Welfare evaluation of economic changes: money metric, EV and CV

MWG, Section 3.I, pp. 80-88, and Exercises 3.I.6, 3.I.11, 3.I.12 (pp. 102-104).

The consumer has a utility `u`, continuous on `ℝ^L_+`, representing a locally nonsatiated `≿`;
`e` and `v` are the expenditure and indirect utility functions of parts A-B, wealth is `w > 0`.

* The money metric indirect utility `e(p̄, v(p, w))` (`moneyMetric`) is an indirect utility
  function for `≿` (`moneyMetric_le_iff`) that does not depend on the representation
  (footnote 21, `footnote_3_I_21`).
* The equivalent and compensating variations (3.I.1)-(3.I.2), their indirect-utility forms
  `v(p⁰, w + EV) = u¹`, `v(p¹, w - CV) = u⁰` (footnote 22), the correct welfare ranking (p. 82),
  the comparison of several price vectors with EV and CV (p. 86, footnote 24).
* Proposition 3.I.1 (the partial-information test), the nonpositive second-order remainder of
  (3.I.7), and Proposition 3.I.2 (the reverse test for small changes; correction D3).
* Exercise 3.I.6 (compensation of several consumers), 3.I.11 (the test at `p¹`) and 3.I.12
  (changes in prices and wealth).
-/

namespace Kreps.ProducerConsumerSurplus.ClassicalDemand

open Kreps.ProducerConsumerSurplus.ConsumerChoice Kreps.ProducerConsumerSurplus.PreferenceProperties
  Filter Topology

variable {L : ℕ}

/-- **Section 3.I** (MWG, p. 81). The money metric indirect utility function
`(p, w) ↦ e(p̄, v(p, w))` with base prices `p̄`. -/
noncomputable def moneyMetric (u : (Fin L → ℝ) → ℝ) (pb p : Fin L → ℝ) (w : ℝ) : ℝ :=
  expenditure u pb (indirectUtility u p w)

/-- **Equation (3.I.1)** (MWG, p. 82). The equivalent variation
`EV(p⁰, p¹, w) = e(p⁰, u¹) - e(p⁰, u⁰)`, `uⁱ = v(pⁱ, w)`. -/
noncomputable def equivalentVariation (u : (Fin L → ℝ) → ℝ) (p₀ p₁ : Fin L → ℝ) (w : ℝ) : ℝ :=
  expenditure u p₀ (indirectUtility u p₁ w) - expenditure u p₀ (indirectUtility u p₀ w)

/-- **Equation (3.I.2)** (MWG, p. 82). The compensating variation
`CV(p⁰, p¹, w) = e(p¹, u¹) - e(p¹, u⁰)`. -/
noncomputable def compensatingVariation (u : (Fin L → ℝ) → ℝ) (p₀ p₁ : Fin L → ℝ) (w : ℝ) :
    ℝ :=
  expenditure u p₁ (indirectUtility u p₁ w) - expenditure u p₁ (indirectUtility u p₀ w)

/-- The utility level `v(p, w)` is attained in `ℝ^L_+` (by the demanded bundle). -/
theorem welfare_v_attainable {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 ≤ w) :
    ∃ x ∈ nonnegOrthant L, indirectUtility u p w ≤ u x := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hw
  exact ⟨x, hx.1.1, (indirectUtility_eq_of_mem hx).le⟩

/-- For attainable utility levels above `u(0)`, `e(p̄, ·)` is strictly increasing:
`e(p̄, a) < e(p̄, b) ⟺ a < b` (Proposition 3.E.2(ii)). -/
theorem welfare_e_lt_iff {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {pb : Fin L → ℝ} (hpb : StrictlyPositive pb) {a b : ℝ} (ha : u 0 < a) (hb : u 0 < b)
    (hna : ∃ x ∈ nonnegOrthant L, a ≤ u x) (hnb : ∃ x ∈ nonnegOrthant L, b ≤ u x) :
    expenditure u pb a < expenditure u pb b ↔ a < b := by
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    rcases hle.lt_or_eq with hlt | heq
    · exact absurd h (not_lt.mpr (proposition_3_E_2_ii_utility hu hpb hb hlt hna).le)
    · rw [heq] at h
      exact lt_irrefl _ h
  · exact fun h => proposition_3_E_2_ii_utility hu hpb ha h hnb

/-- The weak form: `e(p̄, a) ≤ e(p̄, b) ⟺ a ≤ b`. -/
theorem welfare_e_le_iff {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {pb : Fin L → ℝ} (hpb : StrictlyPositive pb) {a b : ℝ} (ha : u 0 < a) (hb : u 0 < b)
    (hna : ∃ x ∈ nonnegOrthant L, a ≤ u x) (hnb : ∃ x ∈ nonnegOrthant L, b ≤ u x) :
    expenditure u pb a ≤ expenditure u pb b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, welfare_e_lt_iff hu hpb hb ha hnb hna]

/-- **Section 3.I** (MWG, p. 81, Figure 3.I.1). The money metric is an indirect utility function
for `≿`: for `p̄, p, p' ≫ 0` and `w, w' > 0`,
`e(p̄, v(p, w)) ≤ e(p̄, v(p', w')) ⟺ v(p, w) ≤ v(p', w')`. -/
theorem moneyMetric_le_iff {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {pb p p' : Fin L → ℝ}
    (hpb : StrictlyPositive pb) (hp : StrictlyPositive p) (hp' : StrictlyPositive p') {w w' : ℝ}
    (hw : 0 < w) (hw' : 0 < w') :
    moneyMetric u pb p w ≤ moneyMetric u pb p' w' ↔
      indirectUtility u p w ≤ indirectUtility u p' w' :=
  welfare_e_le_iff hu hpb (relations_indirectUtility_gt_zero hrep hu hlns hp hw)
    (relations_indirectUtility_gt_zero hrep hu hlns hp' hw') (welfare_v_attainable hu hp hw.le)
    (welfare_v_attainable hu hp' hw'.le)

/-- **Section 3.I** (MWG, p. 81). At its base prices the money metric is wealth:
`e(p, v(p, w)) = w`. -/
theorem moneyMetric_self {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {w : ℝ} (hw : 0 ≤ w) : moneyMetric u p p w = w :=
  equation_3_E_1_left hrep hu hlns hp hw

/-- The expenditure function does not depend on the representation: `e_{f∘u}(p, f(ū)) =
e_u(p, ū)` for strictly increasing `f`. -/
theorem expenditure_comp {u : (Fin L → ℝ) → ℝ} {f : ℝ → ℝ} (hf : StrictMono f)
    (p : Fin L → ℝ) (ub : ℝ) : expenditure (f ∘ u) p (f ub) = expenditure u p ub := by
  have : empConstraintSet (f ∘ u) (f ub) = empConstraintSet u ub := by
    ext x
    simp [empConstraintSet, hf.le_iff_le]
  rw [expenditure, expenditure, this]

/-- **Footnote 21** (MWG, p. 81). The money metric does not depend on the indirect utility
function (equivalently, the utility function) used to construct it: for strictly increasing `f`,
the money metric of `f ∘ u` equals that of `u`. -/
theorem footnote_3_I_21 {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {f : ℝ → ℝ} (hf : StrictMono f) {pb p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ}
    (hw : 0 ≤ w) : moneyMetric (f ∘ u) pb p w = moneyMetric u pb p w := by
  rw [moneyMetric, moneyMetric, indirectUtility_comp hf (proposition_3_D_1 hu hp hw),
    expenditure_comp hf]

/-- **Equation (3.I.1)** (MWG, p. 82). `EV(p⁰, p¹, w) = e(p⁰, u¹) - w`. -/
theorem equation_3_I_1 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) {w : ℝ} (hw : 0 ≤ w) :
    equivalentVariation u p₀ p₁ w = expenditure u p₀ (indirectUtility u p₁ w) - w := by
  rw [equivalentVariation, equation_3_E_1_left hrep hu hlns hp₀ hw]

/-- **Equation (3.I.2)** (MWG, p. 82). `CV(p⁰, p¹, w) = w - e(p¹, u⁰)`. -/
theorem equation_3_I_2 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ : Fin L → ℝ}
    (hp₁ : StrictlyPositive p₁) {w : ℝ} (hw : 0 ≤ w) :
    compensatingVariation u p₀ p₁ w = w - expenditure u p₁ (indirectUtility u p₀ w) := by
  rw [compensatingVariation, equation_3_E_1_left hrep hu hlns hp₁ hw]

/-- **Section 3.I and footnote 22** (MWG, p. 82). The equivalent variation in indirect-utility
form: `v(p⁰, w + EV) = u¹`; conversely if `u¹ = v(p⁰, w + EV')` with `w + EV' ≥ 0`, then
`e(p⁰, u¹) = w + EV'`, so `EV' = EV`. -/
theorem footnote_3_I_22 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {w : ℝ} (hw : 0 < w) :
    indirectUtility u p₀ (w + equivalentVariation u p₀ p₁ w) = indirectUtility u p₁ w ∧
      ∀ ev : ℝ, 0 ≤ w + ev → indirectUtility u p₁ w = indirectUtility u p₀ (w + ev) →
        ev = equivalentVariation u p₀ p₁ w := by
  rw [equation_3_I_1 hrep hu hlns hp₀ hw.le, add_sub_cancel]
  refine ⟨equation_3_E_1_right hu hp₀ (relations_indirectUtility_gt_zero hrep hu hlns hp₁ hw)
    (welfare_v_attainable hu hp₁ hw.le), fun ev hev h => ?_⟩
  rw [h, equation_3_E_1_left hrep hu hlns hp₀ hev]
  ring

/-- **Section 3.I** (MWG, p. 82). The compensating variation in indirect-utility form:
`v(p¹, w - CV) = u⁰`. -/
theorem cv_indirectUtility {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {w : ℝ} (hw : 0 < w) :
    indirectUtility u p₁ (w - compensatingVariation u p₀ p₁ w) = indirectUtility u p₀ w := by
  rw [equation_3_I_2 hrep hu hlns hp₁ hw.le, sub_sub_cancel]
  exact equation_3_E_1_right hu hp₁ (relations_indirectUtility_gt_zero hrep hu hlns hp₀ hw)
    (welfare_v_attainable hu hp₀ hw.le)

/-- **Section 3.I** (MWG, p. 82). EV and CV give the correct welfare ranking: the consumer is
better off under `p¹` than under `p⁰` iff `EV > 0` iff `CV > 0`. -/
theorem welfare_ranking {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {w : ℝ} (hw : 0 < w) :
    (indirectUtility u p₀ w < indirectUtility u p₁ w ↔ 0 < equivalentVariation u p₀ p₁ w) ∧
      (indirectUtility u p₀ w < indirectUtility u p₁ w ↔
        0 < compensatingVariation u p₀ p₁ w) := by
  have h0 := relations_indirectUtility_gt_zero hrep hu hlns hp₀ hw
  have h1 := relations_indirectUtility_gt_zero hrep hu hlns hp₁ hw
  have n0 := welfare_v_attainable hu hp₀ hw.le
  have n1 := welfare_v_attainable hu hp₁ hw.le
  constructor
  · rw [equivalentVariation, sub_pos, welfare_e_lt_iff hu hp₀ h0 h1 n0 n1]
  · rw [compensatingVariation, sub_pos, welfare_e_lt_iff hu hp₁ h0 h1 n0 n1]

/-- **Section 3.I** (MWG, p. 86). With `p⁰` fixed, `EV(p⁰, ·, w)` is an indirect utility
function (a money metric one): `EV(p⁰, p¹, w) - EV(p⁰, p², w) = e(p⁰, u¹) - e(p⁰, u²)`, and `p¹`
is better than `p²` iff `EV(p⁰, p¹, w) > EV(p⁰, p², w)`. -/
theorem ev_compare {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ p₂ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) (hp₂ : StrictlyPositive p₂)
    {w : ℝ} (hw : 0 < w) :
    equivalentVariation u p₀ p₁ w - equivalentVariation u p₀ p₂ w =
        expenditure u p₀ (indirectUtility u p₁ w) - expenditure u p₀ (indirectUtility u p₂ w) ∧
      (indirectUtility u p₂ w < indirectUtility u p₁ w ↔
        equivalentVariation u p₀ p₂ w < equivalentVariation u p₀ p₁ w) := by
  refine ⟨by rw [equivalentVariation, equivalentVariation]; ring, ?_⟩
  rw [equivalentVariation, equivalentVariation, sub_lt_sub_iff_right,
    welfare_e_lt_iff hu hp₀ (relations_indirectUtility_gt_zero hrep hu hlns hp₂ hw)
      (relations_indirectUtility_gt_zero hrep hu hlns hp₁ hw) (welfare_v_attainable hu hp₂ hw.le)
      (welfare_v_attainable hu hp₁ hw.le)]

/-- **Section 3.I** (MWG, p. 86). `CV(p⁰, p¹, w) - CV(p⁰, p², w) = e(p², u⁰) - e(p¹, u⁰)`: the
compensating variations use different base prices (see Exercise 3.I.4 for a misranking). -/
theorem cv_difference {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ p₂ : Fin L → ℝ}
    (hp₁ : StrictlyPositive p₁) (hp₂ : StrictlyPositive p₂) {w : ℝ} (hw : 0 ≤ w) :
    compensatingVariation u p₀ p₁ w - compensatingVariation u p₀ p₂ w =
      expenditure u p₂ (indirectUtility u p₀ w) - expenditure u p₁ (indirectUtility u p₀ w) := by
  rw [equation_3_I_2 hrep hu hlns hp₁ hw, equation_3_I_2 hrep hu hlns hp₂ hw]
  ring

/-- **Footnote 24** (MWG, p. 86). `p¹` and `p²` are ranked correctly by the sign of
`CV(p¹, p², w)`. -/
theorem footnote_3_I_24 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₁ p₂ : Fin L → ℝ}
    (hp₁ : StrictlyPositive p₁) (hp₂ : StrictlyPositive p₂) {w : ℝ} (hw : 0 < w) :
    indirectUtility u p₁ w < indirectUtility u p₂ w ↔ 0 < compensatingVariation u p₁ p₂ w :=
  (welfare_ranking hrep hu hlns hp₁ hp₂ hw).2

/-- **Proposition 3.I.1** (MWG, p. 87), for a preference. If `≿` is locally nonsatiated,
`x⁰ ∈ ℝ^L_+` with `p⁰·x⁰ = w` (Walras' law at `x⁰ = x(p⁰, w)`), and `(p¹ - p⁰)·x⁰ < 0`, then some
bundle affordable at `(p¹, w)` is strictly preferred to `x⁰`. -/
theorem proposition_3_I_1_pref {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ x₀ : Fin L → ℝ} {w : ℝ}
    (hx₀ : x₀ ∈ nonnegOrthant L) (hwal : p₀ ⬝ᵥ x₀ = w) (htest : (p₁ - p₀) ⬝ᵥ x₀ < 0) :
    ∃ z ∈ budgetSet p₁ w, Strict r z x₀ := by
  have : p₁ ⬝ᵥ x₀ < w := by rw [sub_dotProduct] at htest; linarith
  obtain ⟨z, hz, hpz, hs⟩ := exists_better_affordable hlns p₁ hx₀ this
  exact ⟨z, ⟨hz, hpz.le⟩, hs⟩

/-- **Proposition 3.I.1** (MWG, p. 87). For `u` continuous on `ℝ^L_+` representing a locally
nonsatiated `≿` and `x⁰ ∈ x(p⁰, w)`: if `(p¹ - p⁰)·x⁰ < 0`, the consumer is strictly better off
under `(p¹, w)` than under `(p⁰, w)`. -/
theorem proposition_3_I_1 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ x₀ : Fin L → ℝ}
    (hp₁ : StrictlyPositive p₁) {w : ℝ} (hx₀ : x₀ ∈ walrasianDemand u p₀ w)
    (htest : (p₁ - p₀) ⬝ᵥ x₀ < 0) : indirectUtility u p₀ w < indirectUtility u p₁ w := by
  obtain ⟨z, hz, hs⟩ := proposition_3_I_1_pref hlns hx₀.1.1
    (proposition_3_D_2_ii hrep hlns hx₀) htest
  rw [indirectUtility_eq_of_mem hx₀]
  exact ((hrep.strict_iff hz.1 hx₀.1.1).mp hs).trans_le (le_indirectUtility hu hp₁ hz)

/-- **Equation (3.I.7)** (MWG, p. 87). The second-order remainder of the expansion of `e(·, u⁰)`
at `p⁰` is nonpositive (concavity): `e(p¹, u⁰) ≤ e(p⁰, u⁰) + (p¹ - p⁰)·h(p⁰, u⁰)`, and with
`h(p⁰, u⁰) = x⁰`, `e(p⁰, u⁰) = w` this is `e(p¹, u⁰) ≤ w + (p¹ - p⁰)·x⁰`. -/
theorem equation_3_I_7 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p₀ p₁ x₀ : Fin L → ℝ} (hp₁ : StrictlyPositive p₁) {w : ℝ}
    (hx₀ : x₀ ∈ walrasianDemand u p₀ w) :
    expenditure u p₁ (u x₀) ≤ w + (p₁ - p₀) ⬝ᵥ x₀ := by
  obtain ⟨hh, he⟩ := proposition_3_E_1_i hrep hlns hx₀
  have h1 := (expenditure_le_linear hh hp₁).1
  have hw := proposition_3_D_2_ii hrep hlns hx₀
  rw [sub_dotProduct, hw]
  linarith

/-- **Proposition 3.I.2** (MWG, p. 88), with `0 < α < ᾱ` (correction D3). Let `x⁰ ∈ x(p⁰, w)`,
`u⁰ = u(x⁰)`, and suppose `e(·, u⁰)` is differentiable at `p⁰`. If `(p¹ - p⁰)·x⁰ > 0`, there is
`ᾱ ∈ (0, 1)` such that for all `α ∈ (0, ᾱ)`, `e((1 - α)p⁰ + αp¹, u⁰) > w`, so the consumer is
strictly better off under `(p⁰, w)` than under `((1 - α)p⁰ + αp¹, w)`. -/
theorem proposition_3_I_2 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ x₀ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {w : ℝ}
    (hx₀ : x₀ ∈ walrasianDemand u p₀ w) {E' : (Fin L → ℝ) →L[ℝ] ℝ}
    (hd : HasFDerivAt (fun q => expenditure u q (u x₀)) E' p₀)
    (htest : 0 < (p₁ - p₀) ⬝ᵥ x₀) :
    ∃ αb : ℝ, 0 < αb ∧ αb < 1 ∧ ∀ α : ℝ, 0 < α → α < αb →
      w < expenditure u ((1 - α) • p₀ + α • p₁) (u x₀) ∧
        indirectUtility u ((1 - α) • p₀ + α • p₁) w < indirectUtility u p₀ w := by
  obtain ⟨hh, he⟩ := proposition_3_E_1_i hrep hlns hx₀
  -- the gradient of `e(·, u⁰)` at `p⁰` is `x⁰`
  have hgrad : E' = dualityDotCLM x₀ := by
    have hmin : IsLocalMin (fun q => q ⬝ᵥ x₀ - expenditure u q (u x₀)) p₀ := by
      filter_upwards [relations_eventually_strictlyPositive hp₀] with q hq
      have h1 := (expenditure_le_linear hh hq).1
      have h2 := (expenditure_le_linear hh hq).2
      linarith
    have := hmin.hasFDerivAt_eq_zero ((duality_hasFDerivAt_dot_left x₀ p₀).sub hd)
    exact (sub_eq_zero.mp this).symm
  set z := p₁ - p₀ with hz
  have hpath : ∀ α : ℝ, (1 - α) • p₀ + α • p₁ = p₀ + α • z := fun α => by
    rw [hz]; module
  have hg := mc_line_hasDerivAt hd z
  rw [hgrad, dualityDotCLM_apply, dotProduct_comm] at hg
  -- the slope of `g(α) = e(p⁰ + αz, u⁰)` at `0` is positive, so `g(α) > g(0) = w` for small `α`
  have hslope := hg.tendsto_slope_zero_right
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < α⁻¹ • (expenditure u (p₀ + α • z) (u x₀) -
      expenditure u (p₀ + (0 : ℝ) • z) (u x₀)) := by
    have := hslope.eventually (lt_mem_nhds htest)
    simpa using this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun α hα0 hα => ?_⟩
  have hαε : α < ε := lt_of_lt_of_le hα ((min_le_left _ _).trans (by linarith))
  have hmem := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα0]; exact hαε,
    hα0⟩
  simp only [zero_smul, add_zero] at hmem
  have hpos : 0 < expenditure u (p₀ + α • z) (u x₀) - expenditure u p₀ (u x₀) := by
    have hmem' : 0 < α⁻¹ • (expenditure u (p₀ + α • z) (u x₀) - expenditure u p₀ (u x₀)) :=
      hmem
    exact (smul_pos_iff_of_pos_left (inv_pos.mpr hα0)).mp hmem'
  rw [he] at hpos
  have hlt : w < expenditure u ((1 - α) • p₀ + α • p₁) (u x₀) := by rw [hpath]; linarith
  refine ⟨hlt, ?_⟩
  have hpα : StrictlyPositive ((1 - α) • p₀ + α • p₁) :=
    exp_convex_strictlyPositive L hp₀ hp₁ (by linarith [hα.trans_le (min_le_right _ _)])
      hα0.le (by ring)
  have hw : 0 ≤ w := by
    rw [← proposition_3_D_2_ii hrep hlns hx₀]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hp₀ l).le (hx₀.1.1 l)
  rw [indirectUtility_eq_of_mem hx₀]
  exact (lt_expenditure_iff hu hpα hw ⟨x₀, hx₀.1.1, le_rfl⟩).mp hlt

/-- **Exercise 3.I.11** (MWG, p. 103). With `x¹ ∈ x(p¹, w)` known: if `(p¹ - p⁰)·x¹ > 0`, the
consumer is worse off at `(p¹, w)` than at `(p⁰, w)`; the test is equivalently
`p⁰·(x¹ - x⁰) < 0` for `x⁰ ∈ x(p⁰, w)`; and it is the first-order approximation of `e(·, u¹)` at
`p¹`: `e(p⁰, u¹) ≤ w - (p¹ - p⁰)·x¹`. -/
theorem exercise_3_I_11 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ x₀ x₁ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) {w : ℝ} (hx₀ : x₀ ∈ walrasianDemand u p₀ w)
    (hx₁ : x₁ ∈ walrasianDemand u p₁ w) :
    (0 < (p₁ - p₀) ⬝ᵥ x₁ → indirectUtility u p₁ w < indirectUtility u p₀ w) ∧
      ((p₁ - p₀) ⬝ᵥ x₁ = -(p₀ ⬝ᵥ (x₁ - x₀))) ∧
      expenditure u p₀ (u x₁) ≤ w - (p₁ - p₀) ⬝ᵥ x₁ := by
  have hw₀ := proposition_3_D_2_ii hrep hlns hx₀
  have hw₁ := proposition_3_D_2_ii hrep hlns hx₁
  refine ⟨fun htest => ?_, ?_, ?_⟩
  · have := proposition_3_I_1 hrep hu hlns hp₀ hx₁ (by
      rw [show p₀ - p₁ = -(p₁ - p₀) by abel, neg_dotProduct]; linarith)
    exact this
  · rw [sub_dotProduct, dotProduct_sub, hw₀, hw₁]
    ring
  · have := equation_3_I_7 hrep hlns hp₀ hx₁
    rw [show p₀ - p₁ = -(p₁ - p₀) by abel, neg_dotProduct] at this
    linarith

/-- **Exercise 3.I.12** (MWG, p. 104). The equivalent variation of a change from `(p⁰, w⁰)` to
`(p¹, w¹)`: `e(p⁰, u¹) - w⁰`, `uⁱ = v(pⁱ, wⁱ)`. -/
noncomputable def equivalentVariationPW (u : (Fin L → ℝ) → ℝ) (p₀ : Fin L → ℝ) (w₀ : ℝ)
    (p₁ : Fin L → ℝ) (w₁ : ℝ) : ℝ :=
  expenditure u p₀ (indirectUtility u p₁ w₁) - expenditure u p₀ (indirectUtility u p₀ w₀)

/-- **Exercise 3.I.12** (MWG, p. 104). The compensating variation of a change from `(p⁰, w⁰)`
to `(p¹, w¹)`: `w¹ - e(p¹, u⁰)`. -/
noncomputable def compensatingVariationPW (u : (Fin L → ℝ) → ℝ) (p₀ : Fin L → ℝ) (w₀ : ℝ)
    (p₁ : Fin L → ℝ) (w₁ : ℝ) : ℝ :=
  expenditure u p₁ (indirectUtility u p₁ w₁) - expenditure u p₁ (indirectUtility u p₀ w₀)

/-- **Exercise 3.I.12** (MWG, p. 104). The extended measures: `EV = e(p⁰, u¹) - w⁰`,
`CV = w¹ - e(p¹, u⁰)`; they reduce to (3.I.1)-(3.I.2) when `w⁰ = w¹`; they rank `(p⁰, w⁰)` and
`(p¹, w¹)` correctly; and the partial-information test extends: if `p¹·x⁰ < w¹` for
`x⁰ ∈ x(p⁰, w⁰)`, the consumer is better off at `(p¹, w¹)`. -/
theorem exercise_3_I_12 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p₀ p₁ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hw₁ : 0 < w₁) :
    equivalentVariationPW u p₀ w₀ p₁ w₁ = expenditure u p₀ (indirectUtility u p₁ w₁) - w₀ ∧
      compensatingVariationPW u p₀ w₀ p₁ w₁ = w₁ - expenditure u p₁ (indirectUtility u p₀ w₀) ∧
      equivalentVariationPW u p₀ w₀ p₁ w₀ = equivalentVariation u p₀ p₁ w₀ ∧
      compensatingVariationPW u p₀ w₀ p₁ w₀ = compensatingVariation u p₀ p₁ w₀ ∧
      (indirectUtility u p₀ w₀ < indirectUtility u p₁ w₁ ↔
        0 < equivalentVariationPW u p₀ w₀ p₁ w₁) ∧
      (indirectUtility u p₀ w₀ < indirectUtility u p₁ w₁ ↔
        0 < compensatingVariationPW u p₀ w₀ p₁ w₁) ∧
      ∀ x₀ ∈ walrasianDemand u p₀ w₀, p₁ ⬝ᵥ x₀ < w₁ →
        indirectUtility u p₀ w₀ < indirectUtility u p₁ w₁ := by
  have h0 := relations_indirectUtility_gt_zero hrep hu hlns hp₀ hw₀
  have h1 := relations_indirectUtility_gt_zero hrep hu hlns hp₁ hw₁
  have n0 := welfare_v_attainable hu hp₀ hw₀.le
  have n1 := welfare_v_attainable hu hp₁ hw₁.le
  refine ⟨by rw [equivalentVariationPW, equation_3_E_1_left hrep hu hlns hp₀ hw₀.le],
    by rw [compensatingVariationPW, equation_3_E_1_left hrep hu hlns hp₁ hw₁.le], rfl, rfl,
    by rw [equivalentVariationPW, sub_pos, welfare_e_lt_iff hu hp₀ h0 h1 n0 n1],
    by rw [compensatingVariationPW, sub_pos, welfare_e_lt_iff hu hp₁ h0 h1 n0 n1],
    fun x₀ hx₀ htest => ?_⟩
  obtain ⟨z, hz, hpz, hs⟩ := exists_better_affordable hlns p₁ hx₀.1.1 htest
  rw [indirectUtility_eq_of_mem hx₀]
  exact ((hrep.strict_iff hz hx₀.1.1).mp hs).trans_le (le_indirectUtility hu hp₁ ⟨hz, hpz.le⟩)

/-- **Exercise 3.I.6** (MWG, p. 102). With consumers `i = 1, ..., I` (utilities `uᵢ`, wealth
`wᵢ > 0`), if `∑ᵢ CVᵢ(p⁰, p¹, wᵢ) > 0`, the wealth levels `w'ᵢ = e_i(p¹, v_i(p⁰, wᵢ))` satisfy
`∑ᵢ w'ᵢ < ∑ᵢ wᵢ` and `vᵢ(p¹, w'ᵢ) = vᵢ(p⁰, wᵢ)`: everybody can be compensated. -/
theorem exercise_3_I_6 {I : ℕ} {u : Fin I → (Fin L → ℝ) → ℝ}
    {r : Fin I → (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : ∀ i, RepresentsOn (nonnegOrthant L) (u i) (r i))
    (hu : ∀ i, ContinuousOn (u i) (nonnegOrthant L))
    (hlns : ∀ i, LocallyNonsatiated (nonnegOrthant L) (r i)) {p₀ p₁ : Fin L → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {w : Fin I → ℝ}
    (hw : ∀ i, 0 < w i) (hsum : 0 < ∑ i, compensatingVariation (u i) p₀ p₁ (w i)) :
    ∃ w' : Fin I → ℝ, ∑ i, w' i < ∑ i, w i ∧
      ∀ i, indirectUtility (u i) p₁ (w' i) = indirectUtility (u i) p₀ (w i) := by
  refine ⟨fun i => w i - compensatingVariation (u i) p₀ p₁ (w i), ?_, fun i =>
    cv_indirectUtility (hrep i) (hu i) (hlns i) hp₀ hp₁ (hw i)⟩
  rw [Finset.sum_sub_distrib]
  linarith

end Kreps.ProducerConsumerSurplus.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supply when a single price varies

Kreps I, Proposition 12.2 and the discussion on pp. 290–292. Supply includes every
profit-maximizing netput vector. The monotonicity statement compares every selection
at the two prices and therefore applies to multivalued supply.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Profit-maximizing netput vectors at prices `p`, as in Chapter 9. -/
def ProfitSupply (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {z | z ∈ Y ∧ ∀ w ∈ Y, p ⬝ᵥ w ≤ p ⬝ᵥ z}

/-- Hold every price except that of good `i` fixed. -/
def PriceLine (p : Fin k → ℝ) (i : Fin k) (t : ℝ) : Fin k → ℝ := Function.update p i t

/-- The change in revenue along a price line depends only on the chosen good. -/
theorem priceLine_dot_sub (p : Fin k → ℝ) (i : Fin k) (s t : ℝ) (z : Fin k → ℝ) :
    PriceLine p i s ⬝ᵥ z - PriceLine p i t ⬝ᵥ z = (s - t) * z i := by
  have h : PriceLine p i s - PriceLine p i t = Pi.single i (s - t) := by
    ext j
    by_cases hj : j = i <;> simp [PriceLine, hj]
  rw [← sub_dotProduct, h, single_dotProduct]

/-- **Proposition 12.2, individual firm:** every higher-price supply is weakly larger. -/
theorem proposition_12_2_firm {Y : Set (Fin k → ℝ)} (p : Fin k → ℝ) (i : Fin k)
    {a b : ℝ} (hab : a < b) {z w : Fin k → ℝ}
    (hz : z ∈ ProfitSupply Y (PriceLine p i a))
    (hw : w ∈ ProfitSupply Y (PriceLine p i b)) : z i ≤ w i := by
  have h₁ := hz.2 w hw.1
  have h₂ := hw.2 z hz.1
  have hz' := priceLine_dot_sub p i b a z
  have hw' := priceLine_dot_sub p i b a w
  nlinarith

/-- **Proposition 12.2, industry:** summing all firms preserves the strong supply ordering. -/
theorem proposition_12_2_industry {F : Type*} [Fintype F]
    (Y : F → Set (Fin k → ℝ)) (p : Fin k → ℝ) (i : Fin k) {a b : ℝ} (hab : a < b)
    {z w : F → (Fin k → ℝ)} (hz : ∀ f, z f ∈ ProfitSupply (Y f) (PriceLine p i a))
    (hw : ∀ f, w f ∈ ProfitSupply (Y f) (PriceLine p i b)) :
    ∑ f, z f i ≤ ∑ f, w f i :=
  Finset.sum_le_sum fun f _ => proposition_12_2_firm p i hab (hz f) (hw f)

/-- If two endpoint prices share an output, every intermediate-price output equals it
(Kreps I, p. 292). -/
theorem intermediate_supply_eq {Y : Set (Fin k → ℝ)} (p : Fin k → ℝ) (i : Fin k)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {x y z : Fin k → ℝ}
    (hx : x ∈ ProfitSupply Y (PriceLine p i a))
    (hy : y ∈ ProfitSupply Y (PriceLine p i b))
    (hz : z ∈ ProfitSupply Y (PriceLine p i c)) (heq : x i = z i) : y i = x i := by
  have hxy := proposition_12_2_firm p i hab hx hy
  have hyz := proposition_12_2_firm p i hbc hy hz
  exact le_antisymm (heq ▸ hyz) hxy

/-- **Proposition 12.10(a):** every higher-price Hicksian demand is weakly smaller. -/
theorem proposition_12_10a (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (i : Fin k)
    (v : ℝ) {a b : ℝ} (hab : a < b) {x y : Fin k → ℝ}
    (hx : x ∈ hicksianDemand u (PriceLine p i a) v)
    (hy : y ∈ hicksianDemand u (PriceLine p i b) v) : y i ≤ x i := by
  have h₁ := hx.2 y hy.1
  have h₂ := hy.2 x hx.1
  have hx' := priceLine_dot_sub p i b a x
  have hy' := priceLine_dot_sub p i b a y
  nlinarith

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Countably many multivalued prices

Kreps I, p. 293 and Proposition 12.10(b), p. 298. Intervals between two selections
at distinct prices are disjoint. Separability of the real line makes the family
countable. No continuity or single-valuedness premise is imposed on the correspondence.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

/-- A real correspondence with separated values has only countably many nontrivial fibers. -/
theorem countable_nontrivial_fibers (S : ℝ → Set ℝ)
    (hsep : ∀ p q, p ≠ q → ∀ a ∈ S p, ∀ b ∈ S p, ∀ c ∈ S q, ∀ d ∈ S q,
      b ≤ c ∨ d ≤ a) : {p | ∃ a ∈ S p, ∃ b ∈ S p, a < b}.Countable := by
  classical
  let B := {p | ∃ a ∈ S p, ∃ b ∈ S p, a < b}
  choose a ha b hb hab using fun p : B => p.property
  have hd : Pairwise (fun p q : B => Disjoint (Set.Ioo (a p) (b p))
      (Set.Ioo (a q) (b q))) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have hpq' : (p : ℝ) ≠ q := fun h => hpq (Subtype.ext h)
    rcases hsep p q hpq' (a p) (ha p) (b p) (hb p) (a q) (ha q) (b q) (hb q) with h | h
    · linarith [ht.2, ht'.1]
    · linarith [ht'.2, ht.1]
  exact (hd.countable_of_isOpen_disjoint (fun _ => isOpen_Ioo)
    (fun p => Set.nonempty_Ioo.mpr (hab p))).to_set

/-- Increasing correspondences have countably many prices admitting distinct selections. -/
theorem countable_increasing_fibers (S : ℝ → Set ℝ)
    (hm : ∀ p q, p < q → ∀ x ∈ S p, ∀ y ∈ S q, x ≤ y) :
    {p | ∃ a ∈ S p, ∃ b ∈ S p, a < b}.Countable := by
  apply countable_nontrivial_fibers
  intro p q hpq a ha b hb c hc d hd
  rcases lt_or_gt_of_ne hpq with h | h
  · exact Or.inl (hm p q h b hb c hc)
  · exact Or.inr (hm q p h d hd a ha)

/-- Decreasing correspondences have countably many prices admitting distinct selections. -/
theorem countable_decreasing_fibers (S : ℝ → Set ℝ)
    (hm : ∀ p q, p < q → ∀ x ∈ S p, ∀ y ∈ S q, y ≤ x) :
    {p | ∃ a ∈ S p, ∃ b ∈ S p, a < b}.Countable := by
  apply countable_nontrivial_fibers
  intro p q hpq a ha b hb c hc d hd
  rcases lt_or_gt_of_ne hpq with h | h
  · exact Or.inr (hm p q h a ha d hd)
  · exact Or.inl (hm q p h c hc b hb)

/-- The output supply correspondence of a firm, projected onto the varying-price good. -/
def OutputSupply {k : ℕ} (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) (i : Fin k)
    (t : ℝ) : Set ℝ := (fun z => z i) '' ProfitSupply Y (PriceLine p i t)

/-- A firm's output supply is multivalued at at most countably many prices (p. 293). -/
theorem supply_countable_exceptions {k : ℕ} (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ)
    (i : Fin k) : {t | ∃ a ∈ OutputSupply Y p i t,
      ∃ b ∈ OutputSupply Y p i t, a < b}.Countable := by
  apply countable_increasing_fibers
  rintro a b hab _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact proposition_12_2_firm p i hab hx hy

/-- Hicksian demand for the varying-price good, with the target utility fixed. -/
def HicksianGood {k : ℕ} (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (i : Fin k)
    (v t : ℝ) : Set ℝ := (fun x => x i) '' hicksianDemand u (PriceLine p i t) v

/-- **Proposition 12.10(b):** at most countably many prices have multiple Hicksian quantities. -/
theorem proposition_12_10b {k : ℕ} (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ)
    (i : Fin k) (v : ℝ) :
    {t | ∃ a ∈ HicksianGood u p i v t, ∃ b ∈ HicksianGood u p i v t, a < b}.Countable := by
  apply countable_decreasing_fibers
  rintro a b hab _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact proposition_12_10a u p i v hab hx hy

/-- **Proposition 12.10(b), including attainment:** under the primitive consumer assumptions,
the projected Hicksian correspondence is a singleton outside a countable set of positive prices.
Only continuity is needed here; local insatiability is unnecessary for this conclusion. -/
theorem proposition_12_10b_singleton {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) (v : ℝ) (hv : ∃ x ∈ nonnegOrthant k, v ≤ u x) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t, 0 < t → t ∉ E →
      ∃ q, HicksianGood u p i v t = {q} := by
  refine ⟨{t | ∃ a ∈ HicksianGood u p i v t, ∃ b ∈ HicksianGood u p i v t, a < b},
    proposition_12_10b u p i v, ?_⟩
  intro t ht hE
  have hp' : StrictlyPositive (PriceLine p i t) := by
    intro j
    by_cases hj : j = i
    · simpa [PriceLine, hj] using ht
    · simpa [PriceLine, hj] using hp j
  obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp' hv
  have hx' : x i ∈ HicksianGood u p i v t := ⟨x, hx, rfl⟩
  refine ⟨x i, ?_⟩
  ext q
  constructor
  · intro hq
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hE ⟨q, hq, x i, hx', hlt⟩
    · exact hE ⟨x i, hx', q, hq, hgt⟩
  · rintro rfl
    exact hx'

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/Basic.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/05_Production/MWGProduction/Basic.lean`.

# Production sets (MWG Section 5.B)

MWG, Chapter 5, Section 5.B, pp. 128-135. Production vectors are elements of `ℝ^L`
(`Fin L → ℝ`), with outputs positive and inputs negative; the order on `ℝ^L` is the
coordinatewise one, so `0 ≤ y` is `y ∈ ℝ^L_+`.

* Properties (i)-(xii) of production sets (pp. 130-134): `NoFreeLunch`, `InactionPossible`,
  `FreeDisposal`, `Irreversible`, `NonincreasingReturns`, `NondecreasingReturns`,
  `ConstantReturns`, `Additive`, `IsConvexCone`, with the set forms of (iii) and (v), and the
  relations among them stated in the text.
* **Proposition 5.B.1** (`proposition_5_B_1`) and **Proposition 5.B.2** (`proposition_5_B_2`).
* The transformation function and the marginal rate of transformation (pp. 128-129), the
  single-output production set of a production function (p. 129), the MRTS (p. 130).
* **Example 5.B.1**, **Exercise 5.B.1**, **Exercise 5.B.2**, **Exercise 5.B.3**, and the additive
  but nonconvex technology of Figure 5.B.8.

Departure: "nonincreasing returns imply inaction is possible" (p. 132) needs `Y` nonempty,
property (i) (`inaction_of_nonincreasingReturns`, with the empty set as counterexample).
-/

namespace Kreps.ProducerConsumerSurplus.Production

variable {L : ℕ}

/-- **Property (iii), no free lunch** (MWG, p. 130): `y ∈ Y` and `y ≥ 0` imply `y = 0`. -/
def NoFreeLunch (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, 0 ≤ y → y = 0

/-- **Property (iv), possibility of inaction** (MWG, p. 130): `0 ∈ Y`. -/
def InactionPossible (Y : Set (Fin L → ℝ)) : Prop := (0 : Fin L → ℝ) ∈ Y

/-- **Property (v), free disposal** (MWG, p. 131): `y ∈ Y` and `y' ≤ y` imply `y' ∈ Y`. -/
def FreeDisposal (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, ∀ y', y' ≤ y → y' ∈ Y

/-- **Property (vi), irreversibility** (MWG, p. 132): `y ∈ Y` and `y ≠ 0` imply `-y ∉ Y`. -/
def Irreversible (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, y ≠ 0 → -y ∉ Y

/-- **Property (vii), nonincreasing returns to scale** (MWG, p. 132): `αy ∈ Y` for `y ∈ Y` and
`α ∈ [0, 1]`. -/
def NonincreasingReturns (Y : Set (Fin L → ℝ)) : Prop :=
  ∀ y ∈ Y, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → α • y ∈ Y

/-- **Property (viii), nondecreasing returns to scale** (MWG, p. 132): `αy ∈ Y` for `y ∈ Y`
and `α ≥ 1`. -/
def NondecreasingReturns (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, ∀ α : ℝ, 1 ≤ α → α • y ∈ Y

/-- **Property (ix), constant returns to scale** (MWG, p. 132): `αy ∈ Y` for `y ∈ Y` and
`α ≥ 0`; `Y` is a cone. -/
def ConstantReturns (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, ∀ α : ℝ, 0 ≤ α → α • y ∈ Y

/-- **Property (x), additivity or free entry** (MWG, p. 133): `Y + Y ⊆ Y`. -/
def Additive (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, ∀ y' ∈ Y, y + y' ∈ Y

/-- **Property (xii), convex cone** (MWG, p. 134): `αy + βy' ∈ Y` for `y, y' ∈ Y`,
`α, β ≥ 0`. (Property (xi) is Mathlib's `Convex ℝ Y`.) -/
def IsConvexCone (Y : Set (Fin L → ℝ)) : Prop :=
  ∀ y ∈ Y, ∀ y' ∈ Y, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • y + β • y' ∈ Y

/-- **Property (iii)** (MWG, p. 130), geometric form: no free lunch iff `Y ∩ ℝ^L_+ ⊆ {0}`. -/
theorem noFreeLunch_iff (Y : Set (Fin L → ℝ)) :
    NoFreeLunch Y ↔ Y ∩ {y | 0 ≤ y} ⊆ {0} :=
  ⟨fun h y hy => h y hy.1 hy.2, fun h _ hy h0 => h ⟨hy, h0⟩⟩

open scoped Pointwise in
/-- **Property (v)** (MWG, p. 131), set form: free disposal iff `Y - ℝ^L_+ ⊆ Y`. -/
theorem freeDisposal_iff (Y : Set (Fin L → ℝ)) :
    FreeDisposal Y ↔ Y - {v | 0 ≤ v} ⊆ Y := by
  constructor
  · rintro h _ ⟨y, hy, v, hv, rfl⟩
    exact h y hy _ (sub_le_self y hv)
  · intro h y hy y' hy'
    have : y - (y - y') = y' := sub_sub_cancel y y'
    rw [← this]
    exact h ⟨y, hy, y - y', sub_nonneg.mpr hy', rfl⟩

/-- **Property (vii)** (MWG, p. 132): nonincreasing returns imply that inaction is possible,
for a nonempty `Y` (property (i)). -/
theorem inaction_of_nonincreasingReturns {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty)
    (h : NonincreasingReturns Y) : InactionPossible Y := by
  obtain ⟨y, hy⟩ := hne
  have := h y hy 0 le_rfl zero_le_one
  rwa [zero_smul] at this

/-- The empty production set has nonincreasing returns but not inaction: the remark on p. 132
needs property (i). -/
theorem nonincreasingReturns_empty :
    NonincreasingReturns (∅ : Set (Fin L → ℝ)) ∧ ¬ InactionPossible (∅ : Set (Fin L → ℝ)) :=
  ⟨fun _ hy => absurd hy (Set.notMem_empty _), Set.notMem_empty _⟩

/-- **Property (ix)** (MWG, p. 132): constant returns is the conjunction of (vii) and (viii). -/
theorem constantReturns_iff (Y : Set (Fin L → ℝ)) :
    ConstantReturns Y ↔ NonincreasingReturns Y ∧ NondecreasingReturns Y := by
  constructor
  · intro h
    exact ⟨fun y hy α h0 _ => h y hy α h0, fun y hy α h1 => h y hy α (by linarith)⟩
  · rintro ⟨h1, h2⟩ y hy α h0
    rcases le_total α 1 with hα | hα
    · exact h1 y hy α h0 hα
    · exact h2 y hy α hα

/-- **Property (x)** (MWG, p. 133): additivity implies `ky ∈ Y` for every positive integer `k`. -/
theorem additive_nsmul {Y : Set (Fin L → ℝ)} (h : Additive Y) {y : Fin L → ℝ} (hy : y ∈ Y) :
    ∀ k : ℕ, 0 < k → (k : ℝ) • y ∈ Y := by
  intro k hk
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simpa using hy
    · have := h _ (ih h0) y hy
      rwa [Nat.cast_succ, add_smul, one_smul]

/-- **Property (xi)** (MWG, p. 134): if `0 ∈ Y`, convexity implies nonincreasing returns. -/
theorem nonincreasingReturns_of_convex {Y : Set (Fin L → ℝ)} (hc : Convex ℝ Y)
    (h0 : InactionPossible Y) : NonincreasingReturns Y := by
  intro y hy α hα0 hα1
  have := hc hy h0 hα0 (by linarith : (0 : ℝ) ≤ 1 - α) (by ring)
  rwa [smul_zero, add_zero] at this

/-- **Property (xii)** (MWG, p. 134): a convex cone is exactly a convex set with constant
returns to scale. -/
theorem isConvexCone_iff (Y : Set (Fin L → ℝ)) :
    IsConvexCone Y ↔ Convex ℝ Y ∧ ConstantReturns Y := by
  constructor
  · intro h
    refine ⟨fun y hy y' hy' α β hα hβ _ => h y hy y' hy' α β hα hβ, fun y hy α hα => ?_⟩
    have := h y hy y hy α 0 hα le_rfl
    rwa [zero_smul, add_zero] at this
  · rintro ⟨hc, hcr⟩ y hy y' hy' α β hα hβ
    rcases (add_nonneg hα hβ).lt_or_eq with hpos | hzero
    · have hm := hc hy hy' (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le)
        (by field_simp)
      have := hcr _ hm (α + β) hpos.le
      have heq : (α + β) • ((α / (α + β)) • y + (β / (α + β)) • y') = α • y + β • y' := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
          mul_div_cancel₀ _ hpos.ne']
      rwa [heq] at this
    · have ha : α = 0 := by linarith
      have hb : β = 0 := by linarith
      subst ha hb
      have := hcr y hy 0 le_rfl
      simpa using this

/-- **Proposition 5.B.1** (MWG, p. 134). `Y` is additive and has nonincreasing returns to scale
if and only if it is a convex cone. -/
theorem proposition_5_B_1 (Y : Set (Fin L → ℝ)) :
    Additive Y ∧ NonincreasingReturns Y ↔ IsConvexCone Y := by
  constructor
  · rintro ⟨hadd, hnir⟩
    have key : ∀ y ∈ Y, ∀ α : ℝ, 0 ≤ α → α • y ∈ Y := by
      intro y hy α hα
      obtain ⟨k, hk⟩ := exists_nat_gt α
      have hk0 : (0 : ℝ) < k := lt_of_le_of_lt hα hk
      have hkpos : 0 < k := by exact_mod_cast hk0
      have h1 := hnir _ (additive_nsmul hadd hy k hkpos) (α / k) (div_nonneg hα hk0.le)
        ((div_le_one hk0).mpr hk.le)
      rwa [smul_smul, div_mul_cancel₀ _ hk0.ne'] at h1
    intro y hy y' hy' α β hα hβ
    exact hadd _ (key y hy α hα) _ (key y' hy' β hβ)
  · intro h
    refine ⟨fun y hy y' hy' => ?_, fun y hy α hα _ => ?_⟩
    · have := h y hy y' hy' 1 1 zero_le_one zero_le_one
      simpa using this
    · have := h y hy y hy α 0 hα le_rfl
      rwa [zero_smul, add_zero] at this

/-- The vector `(y, t) ∈ ℝ^{L+1}`. -/
def extendVec (y : Fin L → ℝ) (t : ℝ) : Fin (L + 1) → ℝ := Fin.snoc y t

theorem extendVec_smul (a : ℝ) (y : Fin L → ℝ) (t : ℝ) :
    a • extendVec y t = extendVec (a • y) (a * t) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendVec]
  · simp [extendVec]

theorem extendVec_add (y y' : Fin L → ℝ) (t t' : ℝ) :
    extendVec y t + extendVec y' t' = extendVec (y + y') (t + t') := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendVec]
  · simp [extendVec]

theorem extendVec_inj {y y' : Fin L → ℝ} {t t' : ℝ} :
    extendVec y t = extendVec y' t' ↔ y = y' ∧ t = t' :=
  Fin.snoc_inj

/-- **Proposition 5.B.2** (MWG, p. 134), without the hypothesis `0 ∈ Y`, which the proof
(p. 135) does not use: for a convex `Y ⊆ ℝ^L` there is a constant returns, convex
`Y' ⊆ ℝ^{L+1}` with `Y = {y : (y, -1) ∈ Y'}`, namely `Y' = {α(y, -1) : y ∈ Y, α ≥ 0}`. -/
theorem proposition_5_B_2_general {Y : Set (Fin L → ℝ)} (hc : Convex ℝ Y) :
    ∃ Y' : Set (Fin (L + 1) → ℝ), ConstantReturns Y' ∧ Convex ℝ Y' ∧
      Y = {y | extendVec y (-1) ∈ Y'} := by
  refine ⟨{v | ∃ y ∈ Y, ∃ α : ℝ, 0 ≤ α ∧ v = α • extendVec y (-1)}, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, α, hα, rfl⟩ β hβ
    exact ⟨y, hy, β * α, mul_nonneg hβ hα, by rw [smul_smul]⟩
  · rintro _ ⟨y, hy, α, hα, rfl⟩ _ ⟨y', hy', α', hα', rfl⟩ a b ha hb hab
    rcases (add_nonneg (mul_nonneg ha hα) (mul_nonneg hb hα')).lt_or_eq with hpos | hzero
    · set s := a * α + b * α'
      have hm := hc hy hy' (div_nonneg (mul_nonneg ha hα) hpos.le)
        (div_nonneg (mul_nonneg hb hα') hpos.le) (by rw [← add_div]; exact div_self hpos.ne')
      refine ⟨_, hm, s, hpos.le, ?_⟩
      rw [smul_smul, smul_smul, extendVec_smul, extendVec_smul, extendVec_add,
        extendVec_smul, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne']
      congr 1
      ring
    · have h1 : a * α = 0 := by linarith [mul_nonneg ha hα, mul_nonneg hb hα']
      have h2 : b * α' = 0 := by linarith [mul_nonneg ha hα, mul_nonneg hb hα']
      refine ⟨y, hy, 0, le_rfl, ?_⟩
      rw [smul_smul, smul_smul, h1, h2]
      simp only [zero_smul, add_zero]
  · ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hy
      exact ⟨y, hy, 1, zero_le_one, by rw [one_smul]⟩
    · rintro ⟨y', hy', α, _, h⟩
      rw [extendVec_smul, extendVec_inj] at h
      have hα : α = 1 := by linarith [h.2]
      rw [h.1, hα, one_smul]
      exact hy'

/-- **Proposition 5.B.2** (MWG, p. 134), as printed, with `0 ∈ Y`. -/
theorem proposition_5_B_2 {Y : Set (Fin L → ℝ)} (hc : Convex ℝ Y) (_h0 : (0 : Fin L → ℝ) ∈ Y) :
    ∃ Y' : Set (Fin (L + 1) → ℝ), ConstantReturns Y' ∧ Convex ℝ Y' ∧
      Y = {y | extendVec y (-1) ∈ Y'} :=
  proposition_5_B_2_general hc

/-- **Example 5.B.1** (MWG, p. 128). For `L = 5` and `y = (-5, 2, -6, 3, 0)`, goods 2 and 4 are
outputs (2 and 3 units), goods 1 and 3 are inputs (5 and 6 units), and good 5 is neither. -/
theorem example_5_B_1 :
    let y : Fin 5 → ℝ := ![-5, 2, -6, 3, 0]
    (0 < y 1 ∧ y 1 = 2) ∧ (0 < y 3 ∧ y 3 = 3) ∧ (y 0 < 0 ∧ -y 0 = 5) ∧
      (y 2 < 0 ∧ -y 2 = 6) ∧ y 4 = 0 := by
  norm_num

/-! ### The transformation function -/

/-- **Section 5.B** (MWG, p. 128). `F` is a transformation function for `Y`:
`Y = {y : F(y) ≤ 0}` and `F(y) = 0` exactly on the boundary of `Y`. -/
def IsTransformationFunction (F : (Fin L → ℝ) → ℝ) (Y : Set (Fin L → ℝ)) : Prop :=
  Y = {y | F y ≤ 0} ∧ ∀ y, F y = 0 ↔ y ∈ frontier Y

/-- The partial derivative `∂F(ȳ)/∂y_l`, read off the Fréchet derivative. -/
noncomputable def partialAt (F : (Fin L → ℝ) → ℝ) (y : Fin L → ℝ) (l : Fin L) : ℝ :=
  fderiv ℝ F y (Pi.single l 1)

/-- **Section 5.B** (MWG, p. 129). The marginal rate of transformation of good `l` for good `k`
at `ȳ`, `MRT_{lk}(ȳ) = (∂F(ȳ)/∂y_l)/(∂F(ȳ)/∂y_k)` (computed when `∂F(ȳ)/∂y_k ≠ 0`,
footnote 1). -/
noncomputable def MRT (F : (Fin L → ℝ) → ℝ) (y : Fin L → ℝ) (l k : Fin L) : ℝ :=
  partialAt F y l / partialAt F y k

/-- **Section 5.B** (MWG, p. 129), `∂F/∂y_k dy_k + ∂F/∂y_l dy_l = 0`. If `γ` is a curve on the
transformation frontier `F = 0` through `ȳ` that moves only goods `l ≠ k`, then
`F_k γ_k'(0) + F_l γ_l'(0) = 0`; hence `γ_k'(0) = -MRT_{lk}(ȳ) γ_l'(0)` when `F_k ≠ 0`: the slope
of the frontier is `-MRT`. -/
theorem mrt_slope {F : (Fin L → ℝ) → ℝ} {y : Fin L → ℝ} (hF : DifferentiableAt ℝ F y)
    {γ : ℝ → Fin L → ℝ} {γ' : Fin L → ℝ} (hγ : HasDerivAt γ γ' 0) (h0 : γ 0 = y)
    (hfront : ∀ t, F (γ t) = 0) {l k : Fin L} (hlk : l ≠ k)
    (hother : ∀ i, i ≠ l → i ≠ k → γ' i = 0) :
    partialAt F y k * γ' k + partialAt F y l * γ' l = 0 ∧
      (partialAt F y k ≠ 0 → γ' k = -MRT F y l k * γ' l) := by
  have hcomp : HasDerivAt (fun t => F (γ t)) (fderiv ℝ F y γ') 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F y) (γ 0) := by rw [h0]; exact hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hγ
  have hconst : HasDerivAt (fun t => F (γ t)) 0 0 := by
    have : (fun t => F (γ t)) = fun _ => (0 : ℝ) := funext hfront
    rw [this]
    exact hasDerivAt_const 0 0
  have hzero : fderiv ℝ F y γ' = 0 := hcomp.unique hconst
  have hdecomp : γ' = γ' k • Pi.single k 1 + γ' l • Pi.single l 1 := by
    funext i
    by_cases hik : i = k
    · subst hik
      simp [Ne.symm hlk]
    · by_cases hil : i = l
      · subst hil
        simp [hik]
      · simp [hik, hil, hother i hil hik]
  have key : partialAt F y k * γ' k + partialAt F y l * γ' l = 0 := by
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
    unfold partialAt
    linarith
  refine ⟨key, fun hk => ?_⟩
  unfold MRT
  field_simp
  linarith

/-- A transformation function exists for the half-plane `{y : y₁ + y₂ ≤ 0}` of `ℝ²`:
`F(y) = y₁ + y₂` (Figure 5.B.1's setting), so `IsTransformationFunction` is satisfiable. -/
theorem isTransformationFunction_halfPlane :
    IsTransformationFunction (fun y : Fin 2 → ℝ => y 0 + y 1) {y | y 0 + y 1 ≤ 0} := by
  refine ⟨rfl, fun y => ?_⟩
  have hcont : Continuous fun y : Fin 2 → ℝ => y 0 + y 1 := by fun_prop
  have hcl : IsClosed {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} := isClosed_le hcont continuous_const
  rw [frontier, hcl.closure_eq]
  constructor
  · intro hy
    refine ⟨show y 0 + y 1 ≤ 0 from hy.le, fun hint => ?_⟩
    rw [mem_interior_iff_mem_nhds] at hint
    have hg : Continuous fun t : ℝ => y + t • (1 : Fin 2 → ℝ) := by fun_prop
    have hpre := hg.continuousAt (x := 0) (by simpa using hint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have := hball hmem
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] at this
    linarith
  · rintro ⟨hle, hnot⟩
    by_contra hne
    have hlt : y 0 + y 1 < 0 := lt_of_le_of_ne hle hne
    apply hnot
    have hopen : IsOpen {y : Fin 2 → ℝ | y 0 + y 1 < 0} := isOpen_lt hcont continuous_const
    exact interior_maximal (t := {y : Fin 2 → ℝ | y 0 + y 1 < 0})
      (fun z (hz : z 0 + z 1 < 0) => (le_of_lt hz : z 0 + z 1 ≤ 0)) hopen
      (show y 0 + y 1 < 0 from hlt)

/-! ### Single-output technologies -/

/-- The input vector `z = (-y₁, …, -y_{L-1})` of `y ∈ ℝ^{L}` with output in the last place. -/
def inputsOf {n : ℕ} (y : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => -y (Fin.castSucc i)

/-- **Section 5.B** (MWG, p. 129). The production set of a single-output technology with
production function `f` (output good `L`, free disposal of output):
`Y = {(-z, q) : q - f(z) ≤ 0, z ≥ 0}`. -/
def singleOutputSet {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | 0 ≤ inputsOf y ∧ y (Fin.last n) - f (inputsOf y) ≤ 0}

theorem inputsOf_extendVec {n : ℕ} (z : Fin n → ℝ) (q : ℝ) : inputsOf (extendVec (-z) q) = z := by
  funext i
  simp [inputsOf, extendVec]

theorem mem_singleOutputSet {n : ℕ} {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} {q : ℝ} :
    extendVec (-z) q ∈ singleOutputSet f ↔ 0 ≤ z ∧ q ≤ f z := by
  change 0 ≤ inputsOf (extendVec (-z) q) ∧
      extendVec (-z) q (Fin.last n) - f (inputsOf (extendVec (-z) q)) ≤ 0 ↔ _
  rw [inputsOf_extendVec, sub_nonpos]
  simp [extendVec]

theorem extendVec_inputsOf {n : ℕ} (y : Fin (n + 1) → ℝ) :
    extendVec (-inputsOf y) (y (Fin.last n)) = y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendVec]
  · simp [extendVec, inputsOf]

/-- The partial derivative `∂f(z̄)/∂z_l` of a production function. -/
noncomputable def partialF {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (l : Fin n) : ℝ :=
  fderiv ℝ f z (Pi.single l 1)

/-- **Section 5.B** (MWG, p. 130). The marginal rate of technical substitution of input `l` for
input `k` at `z̄`, `MRTS_{lk}(z̄) = (∂f(z̄)/∂z_l)/(∂f(z̄)/∂z_k)`. -/
noncomputable def MRTS {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (l k : Fin n) : ℝ :=
  partialF f z l / partialF f z k

/-- **Exercise 5.B.2** (MWG, p. 132). A single-output technology has constant returns to scale
if and only if its production function is homogeneous of degree one on `ℝ^{L-1}_+`. -/
theorem exercise_5_B_2 {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ConstantReturns (singleOutputSet f) ↔
      ∀ z : Fin n → ℝ, 0 ≤ z → ∀ α : ℝ, 0 < α → f (α • z) = α * f z := by
  constructor
  · intro h z hz α hα
    have key : ∀ z : Fin n → ℝ, 0 ≤ z → ∀ α : ℝ, 0 < α → α * f z ≤ f (α • z) := by
      intro z hz α hα
      have hm : extendVec (-z) (f z) ∈ singleOutputSet f := mem_singleOutputSet.mpr ⟨hz, le_rfl⟩
      have := h _ hm α hα.le
      rw [extendVec_smul, smul_neg] at this
      exact (mem_singleOutputSet.mp this).2
    apply le_antisymm
    · have hz' : 0 ≤ α • z := smul_nonneg hα.le hz
      have := key (α • z) hz' α⁻¹ (inv_pos.mpr hα)
      rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at this
      have h2 := mul_le_mul_of_nonneg_left this hα.le
      rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at h2
    · exact key z hz α hα
  · intro h y hy α hα
    have hy' := hy
    rw [← extendVec_inputsOf y] at hy' ⊢
    obtain ⟨hz, hq⟩ := mem_singleOutputSet.mp hy'
    rw [extendVec_smul, smul_neg, mem_singleOutputSet]
    refine ⟨smul_nonneg hα hz, ?_⟩
    rcases hα.lt_or_eq with hpos | hzero
    · rw [h _ hz α hpos]
      exact mul_le_mul_of_nonneg_left hq hpos.le
    · subst hzero
      have h0 := h 0 le_rfl 2 two_pos
      rw [smul_zero] at h0
      rw [zero_smul, zero_mul]
      linarith

/-- **Exercise 5.B.3** (MWG, p. 134). A single-output production set is convex if and only if
the production function is concave on `ℝ^{L-1}_+`. -/
theorem exercise_5_B_3 {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Convex ℝ (singleOutputSet f) ↔ ConcaveOn ℝ {z : Fin n → ℝ | 0 ≤ z} f := by
  have hconv : Convex ℝ {z : Fin n → ℝ | 0 ≤ z} := fun x hx y hy a b ha hb _ =>
    show 0 ≤ a • x + b • y from add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  constructor
  · intro h
    refine ⟨hconv, fun z hz z' hz' a b ha hb hab => ?_⟩
    have hm := h (mem_singleOutputSet.mpr ⟨hz, le_rfl⟩)
      (mem_singleOutputSet.mpr ⟨hz', le_rfl⟩) ha hb hab
    rw [extendVec_smul, extendVec_smul, extendVec_add, smul_neg, smul_neg, ← neg_add,
      mem_singleOutputSet] at hm
    simpa [smul_eq_mul] using hm.2
  · intro h y hy y' hy' a b ha hb hab
    rw [← extendVec_inputsOf y] at hy
    rw [← extendVec_inputsOf y'] at hy'
    obtain ⟨hz, hq⟩ := mem_singleOutputSet.mp hy
    obtain ⟨hz', hq'⟩ := mem_singleOutputSet.mp hy'
    rw [← extendVec_inputsOf y, ← extendVec_inputsOf y', extendVec_smul, extendVec_smul,
      extendVec_add, smul_neg, smul_neg, ← neg_add, mem_singleOutputSet]
    refine ⟨hconv hz hz' ha hb hab, ?_⟩
    calc a * y (Fin.last n) + b * y' (Fin.last n) ≤ a * f (inputsOf y) + b * f (inputsOf y') :=
          add_le_add (mul_le_mul_of_nonneg_left hq ha) (mul_le_mul_of_nonneg_left hq' hb)
      _ ≤ f (a • inputsOf y + b • inputsOf y') := by
          have := h.2 hz hz' ha hb hab
          simpa [smul_eq_mul] using this

/-- **Exercise 5.B.1** (MWG, p. 132), drawn as two sets in `ℝ²`. The half-plane
`{y : y₁ + y₂ ≤ 0}` violates irreversibility (it contains `(1, -1)` and `(-1, 1)`), and
`{y : y₁ ≤ 0, y₂ ≤ -y₁}` satisfies it. -/
theorem exercise_5_B_1 :
    ¬ Irreversible {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} ∧
      Irreversible {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ y 1 ≤ -y 0} := by
  constructor
  · intro h
    have hy : (![1, -1] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} := by
      simp
    have hne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp at this
    apply h _ hy hne
    simp
  · rintro y ⟨h0, h1⟩ hne ⟨h0', h1'⟩
    simp only [Pi.neg_apply, neg_neg] at h0' h1'
    apply hne
    funext i
    fin_cases i <;> simp <;> linarith

/-- **Figure 5.B.8** (MWG, p. 133). The staircase technology in `ℝ²` (output in integer
amounts, each unit costing one unit of input) is additive but not convex. -/
theorem figure_5_B_8 :
    Additive {y : Fin 2 → ℝ | ∃ k : ℕ, y 1 ≤ k ∧ y 0 ≤ -k} ∧
      ¬ Convex ℝ {y : Fin 2 → ℝ | ∃ k : ℕ, y 1 ≤ k ∧ y 0 ≤ -k} := by
  constructor
  · rintro y ⟨k, hk1, hk0⟩ y' ⟨k', hk1', hk0'⟩
    refine ⟨k + k', ?_, ?_⟩ <;> simp only [Pi.add_apply, Nat.cast_add] <;> linarith
  · intro h
    have ha : (![-1, 1] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | ∃ k : ℕ, y 1 ≤ k ∧ y 0 ≤ -k} :=
      ⟨1, by simp, by simp⟩
    have hb : (0 : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | ∃ k : ℕ, y 1 ≤ k ∧ y 0 ≤ -k} :=
      ⟨0, by simp, by simp⟩
    obtain ⟨k, hk1, hk0⟩ := h ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      add_zero] at hk1 hk0
    norm_num at hk1 hk0
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      norm_num at hk1
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith

end Kreps.ProducerConsumerSurplus.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/Profit.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/05_Production/MWGProduction/Profit.lean`.

# The profit maximization problem (MWG Section 5.C, pp. 135-139)

The profit function and supply correspondence of a production set `Y ⊆ ℝ^L`:

* `profitFn Y p = sup {p·y : y ∈ Y}` with values in `[-∞, +∞]` (footnote 5), its real version
  `profit Y p` (where `p·y` is bounded above on `Y`), and `supply Y p`, the set of
  profit-maximizing plans. The bridge `profit_eq_neg_supportFn` gives `π(p) = -μ_{-Y}(p)`
  (p. 137) in terms of Chapter 3's support function.
* The constant-returns example on p. 136, **Exercise 5.C.1**, the law of supply (5.C.3).
* **Proposition 5.C.1** (i)-(vii), with **Exercise 5.C.2** (= (ii)).

Departures (see `docs/corrections.md`): (iii) is false as printed with prices `p ≫ 0`
(`proposition_5_C_1_iii_counterexample`); it holds with all `p ≥ 0`
(`proposition_5_C_1_iii_nonneg`) and with `p ≫ 0` when profits are bounded at some `p₀ ≫ 0`
(`proposition_5_C_1_iii`). Hotelling's lemma (vi) needs convexity
(`proposition_5_C_1_vi_nonconvex_counterexample`); (vii) is proved for convex `Y`, with the
semidefiniteness and `Dy(p̄)p̄ = 0` parts for every `Y`.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open Kreps.ProducerConsumerSurplus.ClassicalDemand Kreps.ProducerConsumerSurplus.ConsumerChoice
  Filter Topology

variable {L : ℕ}

/-- **Section 5.C** (MWG, p. 136, footnote 5). The profit function
`π(p) = sup {p·y : y ∈ Y}`, with values in `[-∞, +∞]`. -/
noncomputable def profitFn (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) : EReal :=
  ⨆ y ∈ Y, ((p ⬝ᵥ y : ℝ) : EReal)

/-- The real profit function `sup {p·y : y ∈ Y}`, meaningful where `p·y` is bounded above on a
nonempty `Y` (there it equals `profitFn`, `profitFn_eq_coe`). -/
noncomputable def profit (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) : ℝ :=
  sSup ((fun y => p ⬝ᵥ y) '' Y)

/-- **Section 5.C** (MWG, p. 136). The supply correspondence `y(p) = {y ∈ Y : p·y = π(p)}`, the
set of profit-maximizing production plans. -/
def supply (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) : Set (Fin L → ℝ) :=
  {y | y ∈ Y ∧ ∀ y' ∈ Y, p ⬝ᵥ y' ≤ p ⬝ᵥ y}

/-- `p·y ≤ π(p)` for every `y ∈ Y`. -/
theorem le_profitFn {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ} (hy : y ∈ Y) :
    ((p ⬝ᵥ y : ℝ) : EReal) ≤ profitFn Y p :=
  le_iSup₂ (f := fun y (_ : y ∈ Y) => ((p ⬝ᵥ y : ℝ) : EReal)) y hy

/-- An upper bound for profits bounds the profit function. -/
theorem profitFn_le {Y : Set (Fin L → ℝ)} {p : Fin L → ℝ} {c : EReal}
    (h : ∀ y ∈ Y, ((p ⬝ᵥ y : ℝ) : EReal) ≤ c) : profitFn Y p ≤ c :=
  iSup₂_le h

/-- Where profits are bounded above on a nonempty `Y`, the two profit functions agree. -/
theorem profitFn_eq_coe {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty) {p : Fin L → ℝ}
    (hb : BddAbove ((fun y => p ⬝ᵥ y) '' Y)) : profitFn Y p = (profit Y p : EReal) := by
  apply le_antisymm
  · exact profitFn_le fun y hy => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨y, hy, rfl⟩)
  · by_contra h
    rw [not_le] at h
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have : profit Y p ≤ r := by
      apply csSup_le (hne.image _)
      rintro _ ⟨y, hy, rfl⟩
      exact (EReal.coe_le_coe_iff.mp ((le_profitFn hy).trans hr1.le))
    have := EReal.coe_lt_coe_iff.mp hr2
    linarith

/-- **Footnote 5** (MWG, p. 136). Where profits are unbounded, `π(p) = +∞`. -/
theorem profitFn_eq_top {Y : Set (Fin L → ℝ)} {p : Fin L → ℝ}
    (hb : ¬ BddAbove ((fun y => p ⬝ᵥ y) '' Y)) : profitFn Y p = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  rw [not_bddAbove_iff] at hb
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := hb r
  exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le (le_profitFn hy)

/-- `π(p) < +∞` exactly when profits are bounded above. -/
theorem profitFn_lt_top_iff {Y : Set (Fin L → ℝ)} {p : Fin L → ℝ} :
    profitFn Y p < ⊤ ↔ BddAbove ((fun y => p ⬝ᵥ y) '' Y) := by
  constructor
  · intro h
    by_contra hb
    rw [profitFn_eq_top hb] at h
    exact lt_irrefl _ h
  · rintro ⟨m, hm⟩
    exact (profitFn_le fun y hy => EReal.coe_le_coe_iff.mpr (hm ⟨y, hy, rfl⟩)).trans_lt
      (EReal.coe_lt_top m)

/-- A profit-maximizing plan gives the value of the profit function. -/
theorem profit_eq_of_mem_supply {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ} (hy : y ∈ supply Y p) :
    profit Y p = p ⬝ᵥ y :=
  IsGreatest.csSup_eq ⟨⟨y, hy.1, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hy.2 y' hy'⟩

/-- A profit-maximizing plan gives the value of the extended profit function. -/
theorem profitFn_eq_of_mem_supply {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ}
    (hy : y ∈ supply Y p) : profitFn Y p = ((p ⬝ᵥ y : ℝ) : EReal) :=
  le_antisymm (profitFn_le fun y' hy' => EReal.coe_le_coe_iff.mpr (hy.2 y' hy'))
    (le_profitFn hy.1)

/-- `y ∈ y(p)` iff `y ∈ Y` and `p·y = π(p)`, the book's definition (p. 136). -/
theorem mem_supply_iff {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ} :
    y ∈ supply Y p ↔ y ∈ Y ∧ ((p ⬝ᵥ y : ℝ) : EReal) = profitFn Y p := by
  constructor
  · intro hy
    exact ⟨hy.1, (profitFn_eq_of_mem_supply hy).symm⟩
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun y' hy' => ?_⟩
    have := le_profitFn (p := p) hy'
    rw [← h] at this
    exact EReal.coe_le_coe_iff.mp this

open scoped Pointwise in
/-- **Section 5.C** (MWG, p. 137). `π(p) = -μ_{-Y}(p)`, where `μ_{-Y}` is Chapter 3's support
function (Definition 3.F.1) of `-Y`. -/
theorem profit_eq_neg_supportFn (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    profit Y p = -supportFn (-Y) p := by
  unfold profit supportFn
  have : (fun x => p ⬝ᵥ x) '' (-Y) = -((fun y => p ⬝ᵥ y) '' Y) := by
    ext t
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hx, by simp [dotProduct_neg]⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨-y, by rwa [neg_neg], by rw [dotProduct_neg, h, neg_neg]⟩
  rw [this, Real.sInf_neg, neg_neg]

open scoped Pointwise in
/-- **Section 5.C** (MWG, p. 137). The supply correspondence is `-` the set of minimizers of
`p·x` on `-Y`. -/
theorem supply_eq_neg_supportArgmin (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    supply Y p = -supportArgmin (-Y) p := by
  ext y
  simp only [supply, supportArgmin, Set.mem_neg, Set.mem_ofPred_eq, neg_neg]
  constructor
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, fun x hx => ?_⟩
    have := hmax (-x) hx
    simp only [dotProduct_neg] at this ⊢
    linarith
  · rintro ⟨hy, hmin⟩
    refine ⟨hy, fun y' hy' => ?_⟩
    have := hmin (-y') (by rwa [neg_neg])
    simp only [dotProduct_neg] at this ⊢
    linarith

open scoped Pointwise in
/-- Boundedness of profits on `Y` is boundedness below of `p·x` on `-Y`. -/
theorem bddAbove_iff_bddBelow_neg (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    BddAbove ((fun y => p ⬝ᵥ y) '' Y) ↔ BddBelow ((fun x => p ⬝ᵥ x) '' (-Y)) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hm ⟨-x, hx, rfl⟩
    simp only [dotProduct_neg] at this
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := hm ⟨-y, by rwa [Set.mem_neg, neg_neg], rfl⟩
    simp only [dotProduct_neg] at this
    linarith

/-! ### The example on p. 136 and Exercise 5.C.1 -/

/-- The constant-returns technology of p. 136: one unit of good 2 per unit of good 1 used,
with free disposal: `{y ∈ ℝ² : y₁ ≤ 0, y₁ + y₂ ≤ 0}`. -/
def oneForOneTech : Set (Fin 2 → ℝ) := {y | y 0 ≤ 0 ∧ y 0 + y 1 ≤ 0}

/-- **Section 5.C** (MWG, p. 136). For the one-for-one constant-returns technology and `p ≫ 0`,
`π(p) = 0` if `p₂ ≤ p₁` and `π(p) = +∞` if `p₂ > p₁`. -/
theorem example_5_C_profit_oneForOne {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    (p 1 ≤ p 0 → profitFn oneForOneTech p = 0) ∧
      (p 0 < p 1 → profitFn oneForOneTech p = ⊤) := by
  constructor
  · intro h
    apply le_antisymm
    · apply profitFn_le
      rintro y ⟨h0, h1⟩
      rw [EReal.coe_nonpos]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [hp 0, hp 1]
    · have := le_profitFn (Y := oneForOneTech) (p := p) (y := 0)
        ⟨le_rfl, by simp⟩
      simpa using this
  · intro h
    apply profitFn_eq_top
    rw [not_bddAbove_iff]
    intro r
    set t := (|r| + 1) / (p 1 - p 0) with ht
    have hpos : 0 < p 1 - p 0 := by linarith
    refine ⟨_, ⟨![-t, t], ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, neg_nonpos]
      exact div_nonneg (by positivity) hpos.le
    · simp
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : p 0 * -t + p 1 * t = |r| + 1 := by
        rw [ht]
        field_simp
        ring
      rw [this]
      linarith [le_abs_self r]

/-- **Exercise 5.C.1** (MWG, p. 136). With nondecreasing returns to scale, either `π(p) ≤ 0` or
`π(p) = +∞`. -/
theorem exercise_5_C_1 {Y : Set (Fin L → ℝ)} (h : NondecreasingReturns Y) (p : Fin L → ℝ) :
    profitFn Y p ≤ 0 ∨ profitFn Y p = ⊤ := by
  by_cases hpos : ∃ y ∈ Y, 0 < p ⬝ᵥ y
  · right
    obtain ⟨y, hy, hpy⟩ := hpos
    apply profitFn_eq_top
    rw [not_bddAbove_iff]
    intro r
    set α := max 1 ((|r| + 1) / (p ⬝ᵥ y)) with hα
    refine ⟨_, ⟨α • y, h y hy α (le_max_left _ _), rfl⟩, ?_⟩
    change r < p ⬝ᵥ (α • y)
    rw [dotProduct_smul, smul_eq_mul]
    have h1 : (|r| + 1) / (p ⬝ᵥ y) ≤ α := le_max_right _ _
    have h2 : |r| + 1 ≤ α * (p ⬝ᵥ y) := by
      rwa [div_le_iff₀ hpy] at h1
    linarith [le_abs_self r]
  · left
    push Not at hpos
    exact profitFn_le fun y hy => EReal.coe_nonpos.mpr (hpos y hy)

/-! ### Proposition 5.C.1 -/

/-- **Proposition 5.C.1(i)** (MWG, p. 138). The profit function is homogeneous of degree one:
`π(αp) = απ(p)` for `α > 0`. -/
theorem proposition_5_C_1_i (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) {α : ℝ} (hα : 0 < α) :
    profitFn Y (α • p) = (α : EReal) * profitFn Y p := by
  have key : ∀ (β : ℝ), 0 < β → ∀ q : Fin L → ℝ,
      profitFn Y (β • q) ≤ (β : EReal) * profitFn Y q := by
    intro β hβ q
    apply profitFn_le
    intro y hy
    rw [smul_dotProduct, smul_eq_mul, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (le_profitFn hy) (EReal.coe_nonneg.mpr hβ.le)
  apply le_antisymm (key α hα p)
  have h2 := key α⁻¹ (inv_pos.mpr hα) (α • p)
  rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at h2
  calc (α : EReal) * profitFn Y p ≤ (α : EReal) * ((α⁻¹ : ℝ) * profitFn Y (α • p)) :=
        mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.mpr hα.le)
    _ = profitFn Y (α • p) := by
        rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hα.ne', EReal.coe_one, one_mul]

/-- **Proposition 5.C.1(ii)** and **Exercise 5.C.2** (MWG, p. 138). The profit function is
convex: `π(αp + (1-α)p') ≤ απ(p) + (1-α)π(p')` for `α ∈ [0, 1]`, in `[-∞, +∞]`. -/
theorem proposition_5_C_1_ii (Y : Set (Fin L → ℝ)) (p p' : Fin L → ℝ) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) :
    profitFn Y (α • p + (1 - α) • p') ≤
      (α : EReal) * profitFn Y p + ((1 - α : ℝ) : EReal) * profitFn Y p' := by
  apply profitFn_le
  intro y hy
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_profitFn hy) (EReal.coe_nonneg.mpr h0))
    (mul_le_mul_of_nonneg_left (le_profitFn hy) (EReal.coe_nonneg.mpr (by linarith)))

/-- **Exercise 5.C.2** (MWG, p. 138), the hint's argument for a maximizer `y ∈ y(αp + (1-α)p')`. -/
theorem exercise_5_C_2 (Y : Set (Fin L → ℝ)) (p p' : Fin L → ℝ) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) :
    profitFn Y (α • p + (1 - α) • p') ≤
      (α : EReal) * profitFn Y p + ((1 - α : ℝ) : EReal) * profitFn Y p' :=
  proposition_5_C_1_ii Y p p' h0 h1

/-- **Proposition 5.C.1(ii)** (MWG, p. 138), real form: `π` is convex on the convex set of
prices at which profits are bounded, from the concavity of Chapter 3's support function. -/
theorem proposition_5_C_1_ii_real {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty) :
    ConvexOn ℝ {p : Fin L → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)} (profit Y) := by
  have hne' : (-Y).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨-y, by rwa [Set.mem_neg, neg_neg]⟩
  have hc := supportFn_concaveOn hne'
  have hdom : {p : Fin L → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)} =
      {p : Fin L → ℝ | BddBelow ((fun x => p ⬝ᵥ x) '' (-Y))} := by
    ext p
    exact bddAbove_iff_bddBelow_neg Y p
  rw [hdom]
  have : profit Y = -supportFn (-Y) := funext fun p => profit_eq_neg_supportFn Y p
  rw [this]
  exact hc.neg

/-- A nonzero vector of `ℝ^L` with a negative coordinate is unbounded against free disposal:
if `Y` is nonempty with free disposal and `p·y ≤ c` on `Y`, then `p ≥ 0`. -/
theorem nonneg_of_bdd_freeDisposal {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty)
    (hfd : FreeDisposal Y) {p : Fin L → ℝ} {c : ℝ} (hc : ∀ y ∈ Y, p ⬝ᵥ y ≤ c) : 0 ≤ p := by
  intro l
  by_contra hl0
  have hl : p l < 0 := not_le.mp hl0
  have hpl : p l ≠ 0 := hl.ne
  obtain ⟨y, hy⟩ := hne
  set t := (|c| + |p ⬝ᵥ y| + 1) / (-p l) with ht
  have htpos : 0 ≤ t := div_nonneg (by positivity) (by linarith)
  have hmem : y - t • Pi.single l 1 ∈ Y := by
    apply hfd y hy
    exact sub_le_self y (smul_nonneg htpos (Pi.single_nonneg.mpr zero_le_one))
  have := hc _ hmem
  rw [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at this
  have h2 : t * p l = -(|c| + |p ⬝ᵥ y| + 1) := by
    rw [ht, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hpl, mul_one]
  rw [h2] at this
  linarith [le_abs_self c, neg_abs_le (p ⬝ᵥ y)]

/-- **Proposition 5.C.1(iii)**, corrected (MWG, p. 138). If `Y` is closed, convex and has free
disposal, then `Y = {y : p·y ≤ π(p) for all p ≥ 0}`. -/
theorem proposition_5_C_1_iii_nonneg {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y)
    (hc : Convex ℝ Y) (hfd : FreeDisposal Y) :
    Y = {y | ∀ p : Fin L → ℝ, 0 ≤ p → ((p ⬝ᵥ y : ℝ) : EReal) ≤ profitFn Y p} := by
  ext x
  constructor
  · intro hx p _
    exact le_profitFn hx
  · intro hx
    by_contra hxY
    rcases Y.eq_empty_or_nonempty with hY | hne
    · have := hx 0 le_rfl
      rw [hY] at this
      simp [profitFn] at this
    obtain ⟨q, c, hqx, hqY⟩ := separation_section_3_F hcl hc hxY
    have hb : ∀ y ∈ Y, (-q) ⬝ᵥ y ≤ -c := by
      intro y hy
      rw [neg_dotProduct]
      linarith [hqY y hy]
    have hp0 := nonneg_of_bdd_freeDisposal hne hfd hb
    have h1 := (hx (-q) hp0).trans (profitFn_le fun y hy => EReal.coe_le_coe_iff.mpr (hb y hy))
    have h2 := EReal.coe_le_coe_iff.mp h1
    rw [neg_dotProduct] at h2
    linarith

/-- **Proposition 5.C.1(iii)** (MWG, p. 138) with prices `p ≫ 0`, under the extra hypothesis
that profits are bounded at some `p₀ ≫ 0` (or `Y = ∅`): if `Y` is closed, convex and has free
disposal, then `Y = {y : p·y ≤ π(p) for all p ≫ 0}`. -/
theorem proposition_5_C_1_iii {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y) (hc : Convex ℝ Y)
    (hfd : FreeDisposal Y) {p₀ : Fin L → ℝ} (hp₀ : StrictlyPositive p₀)
    (hb₀ : BddAbove ((fun y => p₀ ⬝ᵥ y) '' Y)) :
    Y = {y | ∀ p : Fin L → ℝ, StrictlyPositive p → ((p ⬝ᵥ y : ℝ) : EReal) ≤ profitFn Y p} := by
  ext x
  constructor
  · intro hx p _
    exact le_profitFn hx
  · intro hx
    by_contra hxY
    rcases Y.eq_empty_or_nonempty with hY | hne
    · have := hx p₀ hp₀
      rw [hY] at this
      simp [profitFn] at this
    obtain ⟨m, hm⟩ := hb₀
    obtain ⟨q, c, hqx, hqY⟩ := separation_section_3_F hcl hc hxY
    have hb : ∀ y ∈ Y, (-q) ⬝ᵥ y ≤ -c := by
      intro y hy
      rw [neg_dotProduct]
      linarith [hqY y hy]
    have hp0 := nonneg_of_bdd_freeDisposal hne hfd hb
    set δ := (-q) ⬝ᵥ x + c with hδ
    have hδpos : 0 < δ := by rw [hδ, neg_dotProduct]; linarith
    set A := |m - p₀ ⬝ᵥ x| with hA
    set ε := δ / (2 * (δ + A)) with hε
    have hδA : 0 < δ + A := by positivity
    have hεpos : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [hε, div_lt_one (by positivity)]
      have : 0 ≤ A := abs_nonneg _
      linarith
    set p := (1 - ε) • (-q) + ε • p₀ with hp
    have hppos : StrictlyPositive p := by
      intro l
      simp only [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hp0 l
      have := hp₀ l
      have : 0 ≤ (1 - ε) * (-q) l := mul_nonneg (by linarith) (hp0 l)
      nlinarith
    have hbound : ∀ y ∈ Y, p ⬝ᵥ y ≤ (1 - ε) * (-c) + ε * m := by
      intro y hy
      simp only [hp, add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb y hy) (by linarith))
        (mul_le_mul_of_nonneg_left (hm ⟨y, hy, rfl⟩) hεpos.le)
    have h1 := (hx p hppos).trans
      (profitFn_le fun y hy => EReal.coe_le_coe_iff.mpr (hbound y hy))
    have h2 := EReal.coe_le_coe_iff.mp h1
    simp only [hp, add_dotProduct, smul_dotProduct, smul_eq_mul] at h2
    have hkey : ε * (δ + A) < δ := by
      have : ε * (δ + A) = δ / 2 := by
        rw [hε]
        field_simp
      linarith
    have hAge : m - p₀ ⬝ᵥ x ≤ A := le_abs_self _
    have : (1 - ε) * ((-q) ⬝ᵥ x) + ε * (p₀ ⬝ᵥ x) - ((1 - ε) * (-c) + ε * m) =
        (1 - ε) * δ - ε * (m - p₀ ⬝ᵥ x) := by
      rw [hδ]; ring
    nlinarith

/-- **Proposition 5.C.1(iii)** is false as printed (correction): `Y = {y ∈ ℝ² : y₂ ≤ 0}` is
nonempty, closed, convex and has free disposal, `π(p) = +∞` for every `p ≫ 0`, so
`{y : p·y ≤ π(p) for all p ≫ 0} = ℝ² ≠ Y`. -/
theorem proposition_5_C_1_iii_counterexample :
    let Y : Set (Fin 2 → ℝ) := {y | y 1 ≤ 0}
    Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ FreeDisposal Y ∧
      (∀ p : Fin 2 → ℝ, StrictlyPositive p → profitFn Y p = ⊤) ∧
      ![0, 1] ∉ Y ∧
      ∀ p : Fin 2 → ℝ, StrictlyPositive p →
        ((p ⬝ᵥ ![0, 1] : ℝ) : EReal) ≤ profitFn Y p := by
  intro Y
  have htop : ∀ p : Fin 2 → ℝ, StrictlyPositive p → profitFn Y p = ⊤ := by
    intro p hp
    apply profitFn_eq_top
    rw [not_bddAbove_iff]
    intro r
    refine ⟨_, ⟨![(|r| + 1) / p 0, 0], by simp [Y], rfl⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero]
    rw [mul_div_cancel₀ _ (hp 0).ne']
    linarith [le_abs_self r]
  refine ⟨⟨0, by simp [Y]⟩, isClosed_le (continuous_apply 1) continuous_const, ?_, ?_, htop,
    by simp [Y], fun p hp => by rw [htop p hp]; exact le_top⟩
  · intro y hy y' hy' a b ha hb _
    simp only [Y, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hy' ⊢
    nlinarith
  · intro y hy y' hy'
    exact (hy' 1).trans hy

/-- **Proposition 5.C.1(iv)** (MWG, p. 138). The supply correspondence is homogeneous of degree
zero: `y(αp) = y(p)` for `α > 0`. -/
theorem proposition_5_C_1_iv (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) {α : ℝ} (hα : 0 < α) :
    supply Y (α • p) = supply Y p := by
  ext y
  simp only [supply, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun y' hy' => le_of_mul_le_mul_left (h y' hy') hα⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun y' hy' => mul_le_mul_of_nonneg_left (h y' hy') hα.le⟩

/-- **Proposition 5.C.1(v)** (MWG, p. 138), first part. If `Y` is convex, `y(p)` is convex. -/
theorem proposition_5_C_1_v_convex {Y : Set (Fin L → ℝ)} (hc : Convex ℝ Y) (p : Fin L → ℝ) :
    Convex ℝ (supply Y p) := by
  rintro y ⟨hy, hmax⟩ y' ⟨hy', hmax'⟩ a b ha hb hab
  refine ⟨hc hy hy' ha hb hab, fun z hz => ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := hmax z hz
  have h2 := hmax' z hz
  calc p ⬝ᵥ z = a * p ⬝ᵥ z + b * p ⬝ᵥ z := by rw [← add_mul, hab, one_mul]
    _ ≤ a * p ⬝ᵥ y + b * p ⬝ᵥ y' :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- **Proposition 5.C.1(v)** (MWG, p. 138), second part. If `Y` is strictly convex, `y(p)` has
at most one element (for `p ≠ 0`). -/
theorem proposition_5_C_1_v_strict {Y : Set (Fin L → ℝ)} (hsc : StrictConvex ℝ Y)
    {p : Fin L → ℝ} (hp : p ≠ 0) : (supply Y p).Subsingleton := by
  intro y hy y' hy'
  by_contra hne
  have hint := hsc hy.1 hy'.1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  set m := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y'
  have hnhds : Y ∈ 𝓝 m := mem_interior_iff_mem_nhds.mp hint
  have hg : Continuous fun t : ℝ => m + t • p := by fun_prop
  have hpre := hg.continuousAt (x := 0) (by simpa using hnhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hin : m + (ε / 2) • p ∈ Y := hball hmem
  have hle := hy.2 _ hin
  have hle' := hy'.2 y hy.1
  have hle'' := hy.2 y' hy'.1
  have hpp : 0 < p ⬝ᵥ p := by
    have h0 : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
    exact lt_of_le_of_ne h0 (Ne.symm fun h => hp (dotProduct_self_eq_zero.mp h))
  simp only [m, dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
  nlinarith

/-- **Proposition 5.C.1(vi), Hotelling's lemma** (MWG, p. 138), for closed convex `Y`: if
`y(p̄) = {ȳ}`, then profits are finite near `p̄` and `π` is differentiable at `p̄` with
`∇π(p̄) = ȳ`. Proof: Proposition 3.F.1 (Chapter 3) applied to `-Y`. -/
theorem proposition_5_C_1_vi {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y) (hc : Convex ℝ Y)
    {p y : Fin L → ℝ} (hy : supply Y p = {y}) :
    (∀ᶠ q in 𝓝 p, BddAbove ((fun y => q ⬝ᵥ y) '' Y)) ∧
      HasFDerivAt (profit Y) (dualityDotCLM y) p := by
  have hmem : -y ∈ supportArgmin (-Y) p := by
    have : y ∈ supply Y p := by rw [hy]; rfl
    rw [supply_eq_neg_supportArgmin] at this
    exact this
  have huniq : ∀ x ∈ supportArgmin (-Y) p, x = -y := by
    intro x hx
    have : -x ∈ supply Y p := by
      rw [supply_eq_neg_supportArgmin, Set.mem_neg, neg_neg]
      exact hx
    rw [hy] at this
    rw [← neg_neg x, show -x = y from this]
  have hcl' : IsClosed (-Y) := hcl.neg
  have hc' : Convex ℝ (-Y) := hc.neg
  obtain ⟨hb, hd⟩ := duality_differentiable_of_unique hcl' hc' hmem huniq
  refine ⟨?_, ?_⟩
  · filter_upwards [hb] with q hq
    exact (bddAbove_iff_bddBelow_neg Y q).mpr hq
  · have : profit Y = fun q => -supportFn (-Y) q := funext fun q => profit_eq_neg_supportFn Y q
    rw [this]
    have h2 := hd.neg
    have heq : -dualityDotCLM (-y) = dualityDotCLM (L := L) y := by
      ext q
      simp [dualityDotCLM_apply]
    rwa [heq] at h2

/-- The nonconvex production set `ℝ²_- ∪ {y : y₁ + y₂ ≤ -1}` (closed, free disposal). -/
def hotellingCounterexampleSet : Set (Fin 2 → ℝ) :=
  {y | y ≤ 0} ∪ {y | y 0 + y 1 ≤ -1}

/-- **Proposition 5.C.1(vi)** needs convexity (correction): `Y = ℝ²_- ∪ {y : y₁ + y₂ ≤ -1}` is
nonempty, closed and has free disposal, `y(1, 1) = {0}`, but `π(1 + δ, 1) = +∞` for every
`δ > 0`, so `π` is not finite near `(1, 1)`, let alone differentiable. -/
theorem proposition_5_C_1_vi_nonconvex_counterexample :
    IsClosed hotellingCounterexampleSet ∧ FreeDisposal hotellingCounterexampleSet ∧
      supply hotellingCounterexampleSet ![1, 1] = {0} ∧
      ∀ δ : ℝ, 0 < δ → profitFn hotellingCounterexampleSet ![1 + δ, 1] = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isClosed_le continuous_id continuous_const).union
      (isClosed_le (by fun_prop) continuous_const)
  · rintro y (hy | hy) y' hy'
    · exact Or.inl (hy'.trans hy)
    · right
      simp only [Set.mem_ofPred_eq] at hy ⊢
      linarith [hy' 0, hy' 1]
  · ext y
    simp only [supply, hotellingCounterexampleSet, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
    constructor
    · rintro ⟨hy, hmax⟩
      have h0 := hmax 0 (Or.inl le_rfl)
      simp only [Pi.zero_apply, add_zero] at h0
      rcases hy with hy | hy
      · funext i
        fin_cases i
        · have h0' : y 0 ≤ 0 := hy 0
          have h1' : y 1 ≤ 0 := hy 1
          simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
          linarith
        · have h0' : y 0 ≤ 0 := hy 0
          have h1' : y 1 ≤ 0 := hy 1
          simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
          linarith
      · linarith
    · rintro rfl
      refine ⟨Or.inl le_rfl, fun y' hy' => ?_⟩
      simp only [Pi.zero_apply, add_zero]
      rcases hy' with hy' | hy'
      · have h0' : y' 0 ≤ 0 := hy' 0
        have h1' : y' 1 ≤ 0 := hy' 1
        linarith
      · linarith
  · intro δ hδ
    apply profitFn_eq_top
    rw [not_bddAbove_iff]
    intro r
    set t := (|r| + 2) / δ with ht
    refine ⟨_, ⟨![t, -1 - t], Or.inr (by simp), rfl⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : δ * t = |r| + 2 := by rw [ht]; field_simp
    nlinarith [le_abs_self r]

/-- **Section 5.C** (MWG, p. 138), the law of supply (5.C.3): `(p - p')·(y - y') ≥ 0` for
`y ∈ y(p)` and `y' ∈ y(p')`, by the revealed preference argument. -/
theorem law_of_supply {Y : Set (Fin L → ℝ)} {p p' y y' : Fin L → ℝ} (hy : y ∈ supply Y p)
    (hy' : y' ∈ supply Y p') : 0 ≤ (p - p') ⬝ᵥ (y - y') := by
  have h1 := hy.2 y' hy'.1
  have h2 := hy'.2 y hy.1
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  linarith

/-- **Proposition 5.C.1(vii)** (MWG, p. 138), semidefiniteness, for any `Y`: if `y(·)` is a
selection from the supply correspondence near `p̄` with derivative `Dy` at `p̄`, then
`Dy(p̄)` is positive semidefinite (the law of supply in differential form). -/
theorem proposition_5_C_1_vii_psd {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)}
    {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q)
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) :
    PosSemidefMWG (jacobian D) := by
  intro z
  rw [jacobian_mulVec]
  set γ : ℝ → Fin L → ℝ := fun t => p + t • z with hγ
  have hγd : HasDerivAt γ z 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => ys (γ t)) (D z) 0 := by
    rw [← hγ0] at hD
    exact hD.comp_hasDerivAt 0 hγd
  have hg : HasDerivAt (fun t => ∑ l, z l * ys (γ t) l) (∑ l, z l * D z l) 0 :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_pi.mp hcomp l).const_mul (z l)
  rw [← neg_nonpos]
  apply hasDerivAt_nonpos_of_right_le hg.neg
  have hcont : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
    rw [← hγ0]
    exact hγd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually hys, self_mem_nhdsWithin] with t ht htpos
  have hlaw := law_of_supply ht hys.self_of_nhds
  have hsub : γ t - p = t • z := by simp [γ]
  rw [hsub, smul_dotProduct, smul_eq_mul, dotProduct_sub] at hlaw
  have : 0 ≤ z ⬝ᵥ ys (γ t) - z ⬝ᵥ ys p := by
    by_contra h
    rw [not_le] at h
    have := mul_neg_of_pos_of_neg (show (0 : ℝ) < t from htpos) h
    linarith
  simp only [dotProduct] at this
  simp only [Pi.neg_apply, hγ0]
  linarith

/-- **Proposition 5.C.1(vii)** (MWG, p. 138), `Dy(p̄)p̄ = 0`, for any `Y`: if `y(q) = {ys q}` for
`q` near `p̄` and `ys` has derivative `Dy` at `p̄`, then `Dy(p̄)p̄ = 0` (from (iv)). -/
theorem proposition_5_C_1_vii_euler {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)}
    {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, supply Y q = {ys q})
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) : D p = 0 := by
  set γ : ℝ → Fin L → ℝ := fun t => p + t • p with hγ
  have hγd : HasDerivAt γ p 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => ys (γ t)) (D p) 0 := by
    have hD' := hD
    rw [← hγ0] at hD'
    exact hD'.comp_hasDerivAt 0 hγd
  have hcont : Tendsto γ (𝓝 0) (𝓝 p) := by
    rw [← hγ0]
    exact hγd.continuousAt.tendsto
  have hconst : (fun t => ys (γ t)) =ᶠ[𝓝 0] fun _ => ys p := by
    have : ∀ᶠ t : ℝ in 𝓝 0, -1 < t := lt_mem_nhds (by norm_num)
    filter_upwards [this, hcont.eventually hys] with t ht hst
    have hpos : 0 < 1 + t := by linarith
    have hγt : γ t = (1 + t) • p := by simp [γ, add_smul]
    have h1 := hys.self_of_nhds
    rw [hγt, proposition_5_C_1_iv Y p hpos, h1] at hst
    rw [hγt]
    have : ys ((1 + t) • p) ∈ ({ys p} : Set (Fin L → ℝ)) := by rw [hst]; rfl
    exact this
  have h0 : HasDerivAt (fun t => ys (γ t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (ys p)).congr_of_eventuallyEq hconst
  exact hcomp.unique h0

/-- **Proposition 5.C.1(vii)** (MWG, p. 138), `Dy(p̄) = D²π(p̄)` and symmetry, for closed convex
`Y`: if `y(q) = {ys q}` for `q` near `p̄` and `ys` has derivative `Dy` at `p̄`, then `∇π = ys`
near `p̄`, the Hessian of `π` at `p̄` is the Jacobian of `ys`, and it is symmetric. -/
theorem proposition_5_C_1_vii {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y) (hc : Convex ℝ Y)
    {ys : (Fin L → ℝ) → (Fin L → ℝ)} {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, supply Y q = {ys q})
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) :
    hessianMatrix (profit Y) p = jacobian D ∧
      (∀ i j, jacobian D i j = jacobian D j i) ∧ PosSemidefMWG (jacobian D) ∧ D p = 0 := by
  have hgrad : ∀ᶠ q in 𝓝 p, HasFDerivAt (profit Y) (dualityDotCLM (ys q)) q := by
    filter_upwards [hys] with q hq
    exact (proposition_5_C_1_vi hcl hc hq).2
  refine ⟨?_, ?_, ?_, proposition_5_C_1_vii_euler hys hD⟩
  · have heq : (fun q => gradientVec (fderiv ℝ (profit Y) q)) =ᶠ[𝓝 p] ys := by
      filter_upwards [hgrad] with q hq
      rw [hq.fderiv, gradientVec_dualityDotCLM]
    rw [hessianMatrix, (hD.congr_of_eventuallyEq heq).fderiv]
  · have h1 : ∀ᶠ q in 𝓝 p, HasFDerivAt (profit Y) (dualityDotLin (ys q)) q := by
      filter_upwards [hgrad] with q hq
      rwa [dualityDotLin_apply]
    have h2 : HasFDerivAt (fun q => dualityDotLin (ys q)) (dualityDotLin.comp D) p :=
      dualityDotLin.hasFDerivAt.comp p hD
    intro i j
    have := second_derivative_symmetric_of_eventually h1 h2 (Pi.single j 1) (Pi.single i 1)
    simp only [ContinuousLinearMap.comp_apply, dualityDotLin_apply, dualityDotCLM_apply,
      dotProduct_single, mul_one] at this
    simpa [jacobian] using this
  · exact proposition_5_C_1_vii_psd (hys.mono fun q hq => by rw [hq]; rfl) hD

end Kreps.ProducerConsumerSurplus.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/ProductionProperties.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# Production possibilities and profit maximization

Kreps, Chapter 9, pp. 198–204. The book permits zero-scale contractions and constant
returns. Strictly positive scaling is separately named as an auxiliary convention.
Profit and supply are the attributed local definitions in `Profit`.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Kreps p. 198: every enlargement of a feasible plan is feasible. -/
def IncreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 1 < a → a • z ∈ Z

/-- Auxiliary convention: every strictly positive contraction of a feasible plan is feasible. -/
def PositiveDecreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 < a → a < 1 → a • z ∈ Z

/-- Auxiliary convention: scaling by any strictly positive number preserves feasibility. -/
def PositiveConstantReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 < a → a • z ∈ Z

/-- Kreps p. 198: every contraction, including scale zero, of a feasible plan is feasible. -/
def DecreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 ≤ a → a < 1 → a • z ∈ Z

/-- The book's contraction convention agrees with the weak-endpoint MWG convention. -/
theorem decreasingReturns_iff (Z : Set (Fin k → ℝ)) :
    DecreasingReturns Z ↔ NonincreasingReturns Z := by
  constructor
  · intro h z hz a ha ha1
    rcases ha1.eq_or_lt with he | he
    · simpa only [he, one_smul] using hz
    · exact h z hz a ha he
  · intro h z hz a ha ha1
    exact h z hz a ha ha1.le

/-- The strict enlargement convention agrees with the weak enlargement convention. -/
theorem increasingReturns_iff (Z : Set (Fin k → ℝ)) :
    IncreasingReturns Z ↔ NondecreasingReturns Z := by
  constructor
  · intro h z hz a ha
    rcases ha.eq_or_lt with h1 | h1
    · simpa [← h1] using hz
    · exact h z hz a h1
  · intro h z hz a ha
    exact h z hz a ha.le

/-- Constant returns combine the two scale properties, including the scale-one case. -/
theorem positiveConstantReturns_iff (Z : Set (Fin k → ℝ)) :
    PositiveConstantReturns Z ↔ IncreasingReturns Z ∧ PositiveDecreasingReturns Z := by
  constructor
  · intro h
    exact ⟨fun z hz a ha => h z hz a (lt_trans zero_lt_one ha),
      fun z hz a ha _ => h z hz a ha⟩
  · rintro ⟨hi, hd⟩ z hz a ha
    rcases lt_trichotomy a 1 with h | h | h
    · exact hd z hz a ha h
    · simpa [h] using hz
    · exact hi z hz a h

/-- The book's zero-scale constant returns are equivalent to increasing and decreasing returns. -/
theorem constantReturns_iff_book (Z : Set (Fin k → ℝ)) :
    ConstantReturns Z ↔ IncreasingReturns Z ∧ DecreasingReturns Z := by
  rw [constantReturns_iff, increasingReturns_iff, decreasingReturns_iff]
  exact and_comm

/-- Zero-scale feasibility distinguishes constant returns from the positive-scale auxiliary. -/
theorem constantReturns_iff_positive_and_zero {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ConstantReturns Z ↔ PositiveConstantReturns Z ∧ (0 : Fin k → ℝ) ∈ Z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hne
    exact ⟨fun z hz a ha => h z hz a ha.le, by simpa using h z hz 0 le_rfl⟩
  · rintro ⟨h, hzero⟩ z hz a ha
    rcases ha.eq_or_lt with he | he
    · simp only [← he, zero_smul]
      exact hzero
    · exact h z hz a he

/-- Proposition 9.1: strictly positive profit under increasing returns is infinite. -/
theorem proposition_9_1 {Z : Set (Fin k → ℝ)} (hZ : IncreasingReturns Z)
    {p : Fin k → ℝ} (hprofit : 0 < profitFn Z p) : profitFn Z p = ⊤ := by
  rcases exercise_5_C_1 ((increasingReturns_iff Z).mp hZ) p with h | h
  · exact (not_le_of_gt hprofit h).elim
  · exact h

/-- Corollary 9.2: shutdown and increasing returns imply zero or infinite profit. -/
theorem corollary_9_2 {Z : Set (Fin k → ℝ)} (hZ : IncreasingReturns Z)
    (hzero : 0 ∈ Z) (p : Fin k → ℝ) : profitFn Z p = 0 ∨ profitFn Z p = ⊤ := by
  rcases exercise_5_C_1 ((increasingReturns_iff Z).mp hZ) p with h | h
  · left
    exact le_antisymm h (by simpa using le_profitFn (p := p) hzero)
  · exact Or.inr h

/-- Proposition 9.3, homogeneity at strictly positive scales, including infinite profit. -/
theorem proposition_9_3_homogeneity (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ)
    {a : ℝ} (ha : 0 < a) : profitFn Z (a • p) = (a : EReal) * profitFn Z p :=
  proposition_5_C_1_i Z p ha

/-- The zero-price value is zero for every nonempty production set. -/
theorem profitFn_zero {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    profitFn Z 0 = 0 := by
  apply le_antisymm
  · exact profitFn_le fun _ _ => by simp
  · obtain ⟨z, hz⟩ := hne
    simpa using le_profitFn (p := 0) hz

/-- Proposition 9.3, convexity with the extended-real conventions of p. 202. -/
theorem proposition_9_3_convex (Z : Set (Fin k → ℝ)) (p q : Fin k → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    profitFn Z (a • p + (1 - a) • q) ≤
      (a : EReal) * profitFn Z p + ((1 - a : ℝ) : EReal) * profitFn Z q :=
  proposition_5_C_1_ii Z p q ha ha1

/-- The linear supporting-functional formulation of a profit subgradient, p. 203. -/
def ProfitSubgradient (Z : Set (Fin k → ℝ)) (p z : Fin k → ℝ) : Prop :=
  ((p ⬝ᵥ z : ℝ) : EReal) = profitFn Z p ∧
    ∀ q : Fin k → ℝ, StrictlyPositive q → ((q ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Z q

/-- Proposition 9.3, subgradient characterization for a feasible candidate. -/
theorem proposition_9_3_subgradient {Z : Set (Fin k → ℝ)} {p z : Fin k → ℝ}
    (hz : z ∈ Z) : z ∈ supply Z p ↔ ProfitSubgradient Z p z := by
  rw [mem_supply_iff]
  exact ⟨fun h => ⟨h.2, fun _ _ => le_profitFn hz⟩, fun h => ⟨hz, h.1⟩⟩

/-- Proposition 9.4: a convex technology has a convex optimal-netput correspondence. -/
theorem proposition_9_4 {Z : Set (Fin k → ℝ)} (hZ : Convex ℝ Z)
    (p : Fin k → ℝ) : Convex ℝ (supply Z p) :=
  proposition_5_C_1_v_convex hZ p

/-- The precise one-improved-combination assumption of Proposition 9.5. -/
def ImprovedCombination (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → ∃ a : ℝ, ∃ d : Fin k → ℝ,
    0 < a ∧ a < 1 ∧ 0 ≤ d ∧ d ≠ 0 ∧ d + a • z + (1 - a) • w ∈ Z

/-- Strictly positive prices value every nonzero nonnegative vector strictly positively. -/
theorem dot_pos_of_nonneg_ne_zero {p d : Fin k → ℝ} (hp : StrictlyPositive p)
    (hd : 0 ≤ d) (hne : d ≠ 0) : 0 < p ⬝ᵥ d := by
  have hex : ∃ i, 0 < d i := by
    by_contra h
    push Not at h
    exact hne (funext fun i => le_antisymm (h i) (hd i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (hd j))
    ⟨i, Finset.mem_univ _, mul_pos (hp i) hi⟩

/-- Proposition 9.5: the book's weak strict-convexity condition implies uniqueness. -/
theorem proposition_9_5 {Z : Set (Fin k → ℝ)} (hZ : ImprovedCombination Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) : (supply Z p).Subsingleton := by
  intro z hz w hw
  by_contra hne
  obtain ⟨a, d, ha, ha1, hd, hd0, hmem⟩ := hZ z hz.1 w hw.1 hne
  have heq : p ⬝ᵥ z = p ⬝ᵥ w := le_antisymm (hw.2 z hz.1) (hz.2 w hw.1)
  have hmax := hz.2 _ hmem
  have hpos := dot_pos_of_nonneg_ne_zero hp hd hd0
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hmax
  rw [heq] at hmax
  nlinarith

/-- Proposition 9.6: optimal plans are homogeneous of degree zero in prices. -/
theorem proposition_9_6 (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ)
    {a : ℝ} (ha : 0 < a) : supply Z (a • p) = supply Z p :=
  proposition_5_C_1_iv Z p ha

/-- Lemma 9.12: the law of supply holds between any two optimal production plans. -/
theorem lemma_9_12 {Z : Set (Fin k → ℝ)} {p q z w : Fin k → ℝ}
    (hz : z ∈ supply Z p) (hw : w ∈ supply Z q) : 0 ≤ (p - q) ⬝ᵥ (z - w) :=
  law_of_supply hz hw

/-- Corollary 9.13: an increase in one price weakly increases that good's net output. -/
theorem corollary_9_13 {Z : Set (Fin k → ℝ)} {p q z w : Fin k → ℝ}
    (hz : z ∈ supply Z p) (hw : w ∈ supply Z q) (i : Fin k)
    (hother : ∀ j, j ≠ i → p j = q j) (hi : q i < p i) : w i ≤ z i := by
  have hsum : (p - q) ⬝ᵥ (z - w) = (p i - q i) * (z i - w i) := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      simp [hother j hji]
    · simp
  have h := lemma_9_12 hz hw
  rw [hsum] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hi)).mp h)

end Kreps.ProducerConsumerSurplus.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/SupplySymmetry.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/05_Production/MWGProduction/SupplySymmetry.lean`.

# Proposition 5.C.1(vii) without convexity (MWG, p. 138)

`Profit` proves Proposition 5.C.1(vii) for closed convex `Y` (via Hotelling's lemma, which
needs convexity, correction 4). Here the symmetry of `Dy(p̄)` is proved for an arbitrary
production set `Y`, under the book's hypothesis that `y(·)` is a function (indeed any selection
from the supply correspondence near `p̄`) differentiable at `p̄`.

The proof does not go through `π`. A selection `y(·)` from the supply correspondence is
*cyclically monotone*: around any closed cycle of prices `p⁰, …, p^N = p⁰`,
`Σ (p^{i+1} - p^i)·y(p^i) ≤ 0` (`supply_cyclic`). Rescaling a cycle around `p̄` and letting the
scale tend to zero, the derivative `D = Dy(p̄)` inherits cyclic monotonicity
(`deriv_cyclic`). Along a long thin rectangle (`n` steps along `a`, one step along `b`) this
gives `b·Da - a·Db ≤ a·Da/n + b·Db`, and rescaling `a`, `b` and letting `n → ∞` gives
`b·Da = a·Db` (`cyclic_symm`).

`Dy(p̄) = D²π(p̄)` also holds: Hotelling's lemma holds at every price where the selection is
continuous (`hotelling_of_continuousAt`, no convexity), so `∇π(p̄) = y(p̄)`; when `y(·)` is
continuous near `p̄` the Hessian of `π` at `p̄` is `Dy(p̄)` (`proposition_5_C_1_vii_general`).
-/

namespace Kreps.ProducerConsumerSurplus.Production

open Kreps.ProducerConsumerSurplus.ClassicalDemand Kreps.ProducerConsumerSurplus.ConsumerChoice
  Filter Topology

variable {L : ℕ}

/-- A selection from the supply correspondence is cyclically monotone: for prices
`P 0, …, P N` with `P N = P 0`, `Σ_{i<N} (P(i+1) - P i)·y(P i) ≤ 0`. -/
theorem supply_cyclic {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)} {N : ℕ}
    (P : ℕ → Fin L → ℝ) (hP : ∀ i ≤ N, ys (P i) ∈ supply Y (P i)) (hcyc : P N = P 0) :
    ∑ i ∈ Finset.range N, (P (i + 1) - P i) ⬝ᵥ ys (P i) ≤ 0 := by
  have key : ∀ i < N, (P (i + 1) - P i) ⬝ᵥ ys (P i) ≤
      P (i + 1) ⬝ᵥ ys (P (i + 1)) - P i ⬝ᵥ ys (P i) := by
    intro i hi
    have := (hP (i + 1) hi).2 _ (hP i hi.le).1
    rw [sub_dotProduct]
    linarith
  calc _ ≤ ∑ i ∈ Finset.range N, (P (i + 1) ⬝ᵥ ys (P (i + 1)) - P i ⬝ᵥ ys (P i)) :=
        Finset.sum_le_sum fun i hi => key i (Finset.mem_range.mp hi)
    _ = P N ⬝ᵥ ys (P N) - P 0 ⬝ᵥ ys (P 0) :=
        Finset.sum_range_sub (fun i => P i ⬝ᵥ ys (P i)) N
    _ = 0 := by rw [hcyc, sub_self]

/-- The derivative of a supply selection at `p̄` is cyclically monotone: for any cycle
`Q 0, …, Q N = Q 0`, `Σ_{i<N} (Q(i+1) - Q i)·D(Q i) ≤ 0`. -/
theorem deriv_cyclic {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)} {p : Fin L → ℝ}
    (hys : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt ys D p) (N : ℕ) (Q : ℕ → Fin L → ℝ) (hcyc : Q N = Q 0) :
    ∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ D (Q i) ≤ 0 := by
  have hline : ∀ v : Fin L → ℝ, HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    intro v
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    simp only [id, one_smul] at h
    exact h
  have hlim : ∀ i, Tendsto (fun t : ℝ => t⁻¹ • (ys (p + t • Q i) - ys p)) (𝓝[>] 0)
      (𝓝 (D (Q i))) := by
    intro i
    have hD' := hD
    rw [← show p + (0 : ℝ) • Q i = p by simp] at hD'
    have hc := (hD'.comp_hasDerivAt (0 : ℝ) (hline (Q i))).tendsto_slope_zero_right
    simpa only [zero_add, zero_smul, add_zero, Function.comp_def] using hc
  have hsum : Tendsto (fun t : ℝ => ∑ i ∈ Finset.range N,
      (Q (i + 1) - Q i) ⬝ᵥ (t⁻¹ • (ys (p + t • Q i) - ys p))) (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ D (Q i))) :=
    tendsto_finsetSum _ fun i _ =>
      ((continuous_const.dotProduct continuous_id).tendsto _).comp (hlim i)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (N + 1),
      ys (p + t • Q i) ∈ supply Y (p + t • Q i) := by
    rw [Finset.eventually_all]
    intro i _
    have hc : Tendsto (fun t : ℝ => p + t • Q i) (𝓝[>] 0) (𝓝 p) := by
      have := (hline (Q i)).continuousAt.tendsto
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.eventually hys
  refine le_of_tendsto hsum ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  have htpos' : (0 : ℝ) < t := htpos
  have hcyc' := supply_cyclic (Y := Y) (ys := ys) (N := N) (fun i => p + t • Q i)
    (fun i hi => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (by simp [hcyc])
  have hzero : ∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ ys p = 0 := by
    simp only [sub_dotProduct]
    rw [Finset.sum_range_sub (fun i => Q i ⬝ᵥ ys p) N, hcyc, sub_self]
  have hterm : ∀ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ (t⁻¹ • (ys (p + t • Q i) - ys p)) =
      t⁻¹ * t⁻¹ * ((p + t • Q (i + 1) - (p + t • Q i)) ⬝ᵥ ys (p + t • Q i)) -
        t⁻¹ * ((Q (i + 1) - Q i) ⬝ᵥ ys p) := by
    intro i _
    have e : p + t • Q (i + 1) - (p + t • Q i) = t • (Q (i + 1) - Q i) := by
      rw [smul_sub]; abel
    rw [e, dotProduct_smul, smul_dotProduct, dotProduct_sub, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hzero, mul_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcyc'

/-- `Σ_{i<n} i = n(n-1)/2` in `ℝ`. -/
theorem sum_range_cast_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The thin-rectangle cycle: `n` steps from `0` to `a`, one step to `a + b`, `n` steps back to
`b`, one step back to `0`. -/
noncomputable def thinCycle (n : ℕ) (a b : Fin L → ℝ) (i : ℕ) : Fin L → ℝ :=
  if i ≤ n then ((i : ℝ) / n) • a
  else if i ≤ 2 * n + 1 then (1 - ((i : ℝ) - n - 1) / n) • a + b else 0

/-- Along the thin rectangle, a cyclically monotone linear map satisfies
`b·Da - a·Db ≤ a·Da/n + b·Db`. -/
theorem thinCycle_bound (D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ))
    (hD : ∀ (N : ℕ) (Q : ℕ → Fin L → ℝ), Q N = Q 0 →
      ∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ D (Q i) ≤ 0)
    (a b : Fin L → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    b ⬝ᵥ D a - a ⬝ᵥ D b ≤ a ⬝ᵥ D a / n + b ⬝ᵥ D b := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set Q := thinCycle n a b with hQdef
  have hQ0 : Q 0 = 0 := by simp [hQdef, thinCycle]
  have hQN : Q (2 * n + 2) = 0 := by
    simp only [hQdef, thinCycle]
    simp only [show ¬ (2 * n + 2 ≤ n) by omega, show ¬ (2 * n + 2 ≤ 2 * n + 1) by omega,
      ↓reduceIte]
  have h := hD (2 * n + 2) Q (by rw [hQN, hQ0])
  set f := fun i => (Q (i + 1) - Q i) ⬝ᵥ D (Q i) with hf
  -- the four pieces of the cycle
  have h1 : ∀ i ∈ Finset.range n, f i = (i : ℝ) * (a ⬝ᵥ D a / (n * n)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [hf, hQdef, thinCycle]
    simp only [show i + 1 ≤ n by omega, show i ≤ n by omega, ↓reduceIte]
    rw [← sub_smul, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h2 : f n = b ⬝ᵥ D a := by
    simp only [hf, hQdef, thinCycle]
    simp only [le_refl, show ¬ (n + 1 ≤ n) by omega, show n + 1 ≤ 2 * n + 1 by omega,
      ↓reduceIte]
    rw [div_self hn0, one_smul]
    push_cast
    simp
  have h3 : ∀ j ∈ Finset.range n, f (n + 1 + j) =
      -(1 / n) * ((1 - (j : ℝ) / n) * (a ⬝ᵥ D a) + a ⬝ᵥ D b) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [hf, hQdef, thinCycle]
    simp only [show ¬ (n + 1 + j + 1 ≤ n) by omega, show n + 1 + j + 1 ≤ 2 * n + 1 by omega,
      show ¬ (n + 1 + j ≤ n) by omega, show n + 1 + j ≤ 2 * n + 1 by omega, ↓reduceIte]
    have e : (1 - ((↑(n + 1 + j + 1) : ℝ) - n - 1) / n) • a + b -
        ((1 - ((↑(n + 1 + j) : ℝ) - n - 1) / n) • a + b) = (-(1 / n) : ℝ) • a := by
      rw [add_sub_add_right_eq_sub, ← sub_smul]
      congr 1
      push_cast
      field_simp
      ring
    rw [e, map_add, map_smul, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    have e2 : (1 - ((↑(n + 1 + j) : ℝ) - n - 1) / n) = 1 - (j : ℝ) / n := by
      push_cast; ring
    rw [e2]
  have h4 : f (2 * n + 1) = -(b ⬝ᵥ D b) := by
    simp only [hf, hQdef, thinCycle]
    simp only [show ¬ (2 * n + 1 + 1 ≤ n) by omega, show ¬ (2 * n + 1 + 1 ≤ 2 * n + 1) by omega,
      show ¬ (2 * n + 1 ≤ n) by omega, le_refl, ↓reduceIte]
    have e2 : (1 - ((↑(2 * n + 1) : ℝ) - n - 1) / n) = 0 := by
      push_cast
      field_simp
      ring
    rw [e2, zero_smul, zero_add, zero_sub, neg_dotProduct]
  have hsplit : ∑ i ∈ Finset.range (2 * n + 2), f i =
      (∑ i ∈ Finset.range n, f i) + f n + (∑ j ∈ Finset.range n, f (n + 1 + j)) +
        f (2 * n + 1) := by
    rw [show 2 * n + 2 = (n + 1 + n) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_add, Finset.sum_range_succ]
    congr 2
    omega
  have hs1 : ∑ i ∈ Finset.range n, f i = (n * (n - 1) / 2) * (a ⬝ᵥ D a / (n * n)) := by
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_range_cast_id]
  have hs3 : ∑ j ∈ Finset.range n, f (n + 1 + j) =
      -(1 / n) * ((n - n * (n - 1) / (2 * n)) * (a ⬝ᵥ D a) + n * (a ⬝ᵥ D b)) := by
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.sum_div, sum_range_cast_id]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  have htot : ∑ i ∈ Finset.range (2 * n + 2), f i =
      -(a ⬝ᵥ D a) / n + b ⬝ᵥ D a - a ⬝ᵥ D b - b ⬝ᵥ D b := by
    rw [hsplit, hs1, h2, hs3, h4]
    field_simp
    ring
  have h' : ∑ i ∈ Finset.range (2 * n + 2), f i ≤ 0 := h
  rw [htot] at h'
  have : a ⬝ᵥ D a / n = (a ⬝ᵥ D a) / n := rfl
  rw [neg_div] at h'
  linarith

/-- A cyclically monotone linear map is symmetric: `b·Da = a·Db`. -/
theorem cyclic_symm (D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ))
    (hD : ∀ (N : ℕ) (Q : ℕ → Fin L → ℝ), Q N = Q 0 →
      ∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ D (Q i) ≤ 0)
    (a b : Fin L → ℝ) : b ⬝ᵥ D a = a ⬝ᵥ D b := by
  have half : ∀ a b : Fin L → ℝ, b ⬝ᵥ D a - a ⬝ᵥ D b ≤ 0 := by
    intro a b
    set X := b ⬝ᵥ D a - a ⬝ᵥ D b
    set A := a ⬝ᵥ D a
    set B := b ⬝ᵥ D b
    -- rescaled bound: `X ≤ s A / n + B / s` for `s > 0`, `n ≥ 1`
    have hres : ∀ s : ℝ, 0 < s → ∀ n : ℕ, 1 ≤ n → X ≤ s * A / n + B / s := by
      intro s hs n hn
      set μ := Real.sqrt s
      have hμ : 0 < μ := Real.sqrt_pos.mpr hs
      have hμ2 : μ * μ = s := Real.mul_self_sqrt hs.le
      have h := thinCycle_bound D hD (μ • a) (μ⁻¹ • b) hn
      simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
      have e1 : μ * (μ⁻¹ * (b ⬝ᵥ D a)) = b ⬝ᵥ D a := by field_simp
      have e2 : μ⁻¹ * (μ * (a ⬝ᵥ D b)) = a ⬝ᵥ D b := by field_simp
      have e3 : μ * (μ * A) = s * A := by rw [← hμ2]; ring
      have e4 : μ⁻¹ * (μ⁻¹ * B) = B / s := by rw [← hμ2]; field_simp
      rw [e1, e2, e3, e4] at h
      exact h
    by_contra hX
    push Not at hX
    set s := 2 * (|B| + 1) / X with hs
    have hs0 : 0 < s := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * s * |A| / X + 1)
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) < n := by
        have : 0 ≤ 2 * s * |A| / X := by positivity
        linarith
      exact_mod_cast this.le
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h := hres s hs0 n hn1
    have hB : B / s < X / 2 := by
      rw [div_lt_iff₀ hs0, hs]
      field_simp
      nlinarith [le_abs_self B, abs_nonneg B]
    have hA : s * A / n < X / 2 := by
      rw [div_lt_iff₀ hnpos]
      have h1 : s * A ≤ s * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) hs0.le
      have h2 : 2 * s * |A| < X * n := by
        have h3 : 2 * s * |A| / X < n := by linarith
        rw [div_lt_iff₀ hX] at h3; linarith
      nlinarith
    linarith
  have h1 := half a b
  have h2 := half b a
  linarith

/-- **Proposition 5.C.1(vii)** (MWG, p. 138), symmetry, for an arbitrary production set `Y`: if
`y(·)` is a selection from the supply correspondence near `p̄` (in particular if `y(·)` is a
function) and is differentiable at `p̄`, then `Dy(p̄)` is symmetric. No closedness, free
disposal or convexity is needed. -/
theorem proposition_5_C_1_vii_symm {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)}
    {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q)
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) :
    ∀ i j, jacobian D i j = jacobian D j i := by
  intro i j
  have h := cyclic_symm D (deriv_cyclic hys hD) (Pi.single j 1) (Pi.single i 1)
  simpa [jacobian] using h

/-- `|h·v| ≤ L‖h‖‖v‖` for the sup norm. -/
theorem abs_dotProduct_le_norm (h v : Fin L → ℝ) : |h ⬝ᵥ v| ≤ L * (‖h‖ * ‖v‖) := by
  calc |h ⬝ᵥ v| ≤ ∑ l, |h l * v l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin L, ‖h‖ * ‖v‖ := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm h l) (norm_le_pi_norm v l) (abs_nonneg _)
          (norm_nonneg _)
    _ = L * (‖h‖ * ‖v‖) := by simp

/-- **Hotelling's lemma** (Proposition 5.C.1(vi), MWG, p. 138) without convexity, at a price
where a supply selection is continuous: if `y(q) ∈ y(q)` for `q` near `p̄` and `y(·)` is
continuous at `p̄`, then `π` is differentiable at `p̄` with `∇π(p̄) = y(p̄)`. -/
theorem hotelling_of_continuousAt {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)}
    {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q) (hc : ContinuousAt ys p) :
    HasFDerivAt (profit Y) (dualityDotCLM (ys p)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc0
  have hp := hys.self_of_nhds
  have hshift : Tendsto (fun h : Fin L → ℝ => p + h) (𝓝 0) (𝓝 p) := by
    have := (tendsto_const_nhds (x := p)).add (tendsto_id (x := 𝓝 (0 : Fin L → ℝ)))
    simpa using this
  have hcl : ∀ᶠ h in 𝓝 (0 : Fin L → ℝ), ‖ys (p + h) - ys p‖ ≤ c / (L + 1) := by
    have := (hc.tendsto.comp hshift)
    have hball := Metric.tendsto_nhds.mp this (c / (L + 1)) (by positivity)
    filter_upwards [hball] with h hh
    rw [dist_eq_norm] at hh
    exact hh.le
  filter_upwards [hshift.eventually hys, hcl] with h hh hcl'
  rw [profit_eq_of_mem_supply hh, profit_eq_of_mem_supply hp, dualityDotCLM_apply]
  have hup := hh.2 _ hp.1
  have hlow := hp.2 _ hh.1
  have hb := abs_dotProduct_le_norm h (ys (p + h) - ys p)
  rw [Real.norm_eq_abs, abs_le]
  have hL : (L : ℝ) * (‖h‖ * ‖ys (p + h) - ys p‖) ≤ c * ‖h‖ := by
    have h1 : ‖h‖ * ‖ys (p + h) - ys p‖ ≤ ‖h‖ * (c / (L + 1)) :=
      mul_le_mul_of_nonneg_left hcl' (norm_nonneg h)
    have h2 : (L : ℝ) * (‖h‖ * (c / (L + 1))) ≤ c * ‖h‖ := by
      rw [show (L : ℝ) * (‖h‖ * (c / (L + 1))) = (L / (L + 1)) * (c * ‖h‖) by ring]
      have : (L : ℝ) / (L + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact mul_le_of_le_one_left (by positivity) this
    calc _ ≤ (L : ℝ) * (‖h‖ * (c / (L + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := h2
  rw [abs_le] at hb
  simp only [add_dotProduct, dotProduct_sub, dotProduct_comm (ys p) h] at hup hlow hb ⊢
  constructor <;> nlinarith [norm_nonneg h]

/-- If `Y` is closed and the supply correspondence is single-valued, `y(q) = {ys q}`, for `q`
near `p̄`, then `ys` is continuous near `p̄`. Proof: `π` is convex and finite near `p̄`, hence
locally Lipschitz (Mathlib), which bounds `ys` locally; a limit point of `ys(q_n)` along
`q_n → q` lies in `Y` (closed) and maximizes profit at `q`, so it is `ys q`. -/
theorem supply_continuousAt_of_single {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y)
    {ys : (Fin L → ℝ) → (Fin L → ℝ)} {p : Fin L → ℝ}
    (hys : ∀ᶠ q in 𝓝 p, supply Y q = {ys q}) : ∀ᶠ q in 𝓝 p, ContinuousAt ys q := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp hys
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo p hpU
  set C := Metric.ball p r with hC
  have hmem : ∀ q ∈ C, ys q ∈ supply Y q := fun q hq => by rw [hU q (hball hq)]; rfl
  have hprof : ∀ q ∈ C, profit Y q = q ⬝ᵥ ys q := fun q hq => profit_eq_of_mem_supply (hmem q hq)
  have hconv : ConvexOn ℝ C (profit Y) := by
    refine ⟨convex_ball p r, fun x hx y hy a b ha hb hab => ?_⟩
    have hz : a • x + b • y ∈ C := convex_ball p r hx hy ha hb hab
    rw [hprof _ hz, hprof x hx, hprof y hy, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 := (hmem x hx).2 _ (hmem _ hz).1
    have h2 := (hmem y hy).2 _ (hmem _ hz).1
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hlip := hconv.locallyLipschitzOn Metric.isOpen_ball
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with q hq
  -- local bound on `ys`
  obtain ⟨K, t, ht, hK⟩ := hlip hq
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hq)] at ht
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht
    (Metric.isOpen_ball.mem_nhds hq))
  have hbound : ∀ q' ∈ Metric.ball q (δ / 2), ‖ys q'‖ ≤ K := by
    intro q' hq'
    have hq'C : q' ∈ C := (hδt (Metric.ball_subset_ball (by linarith) hq')).2
    refine (pi_norm_le_iff_of_nonneg K.coe_nonneg).mpr fun i => ?_
    have hdir : ∀ c : ℝ, |c| ≤ δ / 4 → c * ys q' i ≤ K * |c| := by
      intro c hc
      set h : Fin L → ℝ := Pi.single i c with hh
      have hnh : ‖h‖ = |c| := by rw [hh, Pi.norm_single, Real.norm_eq_abs]
      have hin : q' + h ∈ Metric.ball q δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hq' ⊢
        calc ‖q' + h - q‖ ≤ ‖q' - q‖ + ‖h‖ := by
              rw [show q' + h - q = (q' - q) + h by abel]; exact norm_add_le _ _
          _ < δ := by rw [hnh]; linarith
      have hin' := hδt hin
      have hq'in := hδt (Metric.ball_subset_ball (by linarith) hq')
      have hle := (hmem _ hin'.2).2 _ (hmem q' hq'C).1
      have hl := hK.dist_le_mul _ hin'.1 _ hq'in.1
      rw [hprof _ hin'.2, hprof _ hq'C, Real.dist_eq, dist_eq_norm,
        show q' + h - q' = h by abel, hnh] at hl
      have : (q' + h) ⬝ᵥ ys q' = q' ⬝ᵥ ys q' + c * ys q' i := by
        rw [add_dotProduct, hh, single_dotProduct]
      rw [abs_le] at hl
      linarith [hl.2]
    have hpos := hdir (δ / 4) (by rw [abs_of_pos (by positivity)])
    have hneg := hdir (-(δ / 4)) (by rw [abs_neg, abs_of_pos (by positivity)])
    rw [abs_of_pos (by positivity)] at hpos
    rw [abs_neg, abs_of_pos (by positivity)] at hneg
    have hδ4 : 0 < δ / 4 := by positivity
    have u1 : ys q' i ≤ K := (mul_le_mul_iff_of_pos_left hδ4).mp (by linarith)
    have u2 : -ys q' i ≤ K := (mul_le_mul_iff_of_pos_left hδ4).mp (by linarith)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- sequential continuity
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro u hu
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  set v := u ∘ ns with hv
  have hvt : Tendsto v atTop (𝓝 q) := hu.comp hns
  have hevC : ∀ᶠ n in atTop, v n ∈ Metric.ball q (δ / 2) ∧ v n ∈ C :=
    hvt.eventually_mem (Filter.inter_mem (Metric.ball_mem_nhds q (by linarith : (0 : ℝ) < δ / 2))
      (Metric.isOpen_ball.mem_nhds hq))
  have hfreq : ∃ᶠ n in atTop, ys (v n) ∈ Metric.closedBall (0 : Fin L → ℝ) K :=
    (hevC.mono fun n hn => by
      rw [mem_closedBall_zero_iff]; exact hbound _ hn.1).frequently
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
    Metric.isBounded_closedBall hfreq
  have hvφ : Tendsto (v ∘ φ) atTop (𝓝 q) := hvt.comp hφ.tendsto_atTop
  have hevφ : ∀ᶠ n in atTop, v (φ n) ∈ C := (hφ.tendsto_atTop.eventually hevC).mono
    fun n hn => hn.2
  have haY : a ∈ Y := hcl.mem_of_tendsto hlim (hevφ.mono fun n hn => (hmem _ hn).1)
  have hdotlim : ∀ (x : ℕ → Fin L → ℝ) (y : ℕ → Fin L → ℝ) (x₀ y₀ : Fin L → ℝ),
      Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) →
      Tendsto (fun n => x n ⬝ᵥ y n) atTop (𝓝 (x₀ ⬝ᵥ y₀)) := by
    intro x y x₀ y₀ hx hy
    exact ((continuous_fst.dotProduct continuous_snd).tendsto (x₀, y₀)).comp (hx.prodMk_nhds hy)
  have hsup : a ∈ supply Y q := by
    refine ⟨haY, fun y hy => ?_⟩
    refine le_of_tendsto_of_tendsto (hdotlim _ _ _ _ hvφ tendsto_const_nhds)
      (hdotlim _ _ _ _ hvφ hlim) ?_
    filter_upwards [hevφ] with n hn
    exact (hmem _ hn).2 y hy
  have hqU : supply Y q = {ys q} := hU q (hball hq)
  rw [hqU, Set.mem_singleton_iff] at hsup
  rw [← hsup]
  exact ⟨φ, hlim⟩

/-- **Proposition 5.C.1(vii)** (MWG, p. 138) for a closed, not necessarily convex, production set
`Y`: if `y(·)` is a function near `p̄` (`y(q) = {ys q}`) differentiable at `p̄`, then `∇π = ys`
near `p̄` (`ys` is continuous there, `supply_continuousAt_of_single`, and Hotelling's lemma holds,
`hotelling_of_continuousAt`), `D²π(p̄) = Dy(p̄)`, and this matrix is symmetric and positive
semidefinite with `Dy(p̄)p̄ = 0`. Free disposal is not needed; symmetry and semidefiniteness need
neither closedness nor single-valuedness (`proposition_5_C_1_vii_symm`,
`proposition_5_C_1_vii_psd`). -/
theorem proposition_5_C_1_vii_general {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y)
    {ys : (Fin L → ℝ) → (Fin L → ℝ)} {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, supply Y q = {ys q})
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) :
    (∀ᶠ q in 𝓝 p, HasFDerivAt (profit Y) (dualityDotCLM (ys q)) q) ∧
      hessianMatrix (profit Y) p = jacobian D ∧
      (∀ i j, jacobian D i j = jacobian D j i) ∧ PosSemidefMWG (jacobian D) ∧ D p = 0 := by
  have hcont := supply_continuousAt_of_single hcl hys
  have hsel : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q := hys.mono fun q hq => by rw [hq]; rfl
  have hgrad : ∀ᶠ q in 𝓝 p, HasFDerivAt (profit Y) (dualityDotCLM (ys q)) q := by
    filter_upwards [hsel.eventually_nhds, hcont] with q hq hcq
    exact hotelling_of_continuousAt hq hcq
  refine ⟨hgrad, ?_, proposition_5_C_1_vii_symm hsel hD, proposition_5_C_1_vii_psd hsel hD,
    proposition_5_C_1_vii_euler hys hD⟩
  have heq : (fun q => gradientVec (fderiv ℝ (profit Y) q)) =ᶠ[𝓝 p] ys := by
    filter_upwards [hgrad] with q hq
    rw [hq.fderiv, gradientVec_dualityDotCLM]
  rw [hessianMatrix, (hD.congr_of_eventuallyEq heq).fderiv]

/-- A nonconvex production set: the decreasing-returns technology `{y₁ ≤ 0, y₂ ≤ √(-y₁)}`
together with the isolated plan `(-4, 5/2)`. -/
def ssY : Set (Fin 2 → ℝ) :=
  {y | y 0 ≤ 0 ∧ y 1 ≤ Real.sqrt (-y 0)} ∪ {![-4, 5 / 2]}

/-- The supply function `y(p) = (-(p₂/2p₁)², p₂/2p₁)` of `ssY` near `p̄ = (1, 1)`. -/
noncomputable def ssSupply (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(p 1 / (2 * p 0)) ^ 2, p 1 / (2 * p 0)]

/-- For `0 < q₂ < 2q₁`, `ssSupply q` maximizes profit on `ssY` at `q`. -/
theorem ssSupply_mem_supply {q : Fin 2 → ℝ} (h0 : 0 < q 0) (h1 : 0 < q 1) (h2 : q 1 < 2 * q 0) :
    ssSupply q ∈ supply ssY q := by
  have hdot : ∀ y : Fin 2 → ℝ, q ⬝ᵥ y = q 0 * y 0 + q 1 * y 1 := fun y => by
    simp [dotProduct, Fin.sum_univ_two]
  have hval : q ⬝ᵥ ssSupply q = q 1 ^ 2 / (4 * q 0) := by
    rw [hdot]
    simp only [ssSupply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  refine ⟨Or.inl ⟨?_, ?_⟩, fun y hy => ?_⟩
  · simp only [ssSupply, Matrix.cons_val_zero]
    nlinarith [sq_nonneg (q 1 / (2 * q 0))]
  · simp only [ssSupply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
    rw [Real.sqrt_sq (by positivity)]
  · rw [hval, hdot]
    rcases hy with ⟨hy0, hy1⟩ | hy
    · set x := Real.sqrt (-y 0) with hx
      have hx2 : x ^ 2 = -y 0 := Real.sq_sqrt (by linarith)
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      rw [le_div_iff₀ (by positivity)]
      have h3 : q 1 * y 1 ≤ q 1 * x := mul_le_mul_of_nonneg_left hy1 h1.le
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * q 0)
      have hy0' : y 0 = -x ^ 2 := by linarith
      rw [hy0']
      nlinarith [sq_nonneg (2 * q 0 * x - q 1)]
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * q 0 - q 1)
        (by linarith : (0 : ℝ) < 8 * q 0 - q 1)]

/-- **Proposition 5.C.1(vii)** (MWG, p. 138): the hypotheses of `proposition_5_C_1_vii_symm`
hold for the nonconvex production set `ssY`: `ssY` is not convex, `y(p) = ssSupply p` is
profit maximizing for `p` near `(1, 1)` and is differentiable at `(1, 1)`; so `Dy(1, 1)` is
symmetric. -/
theorem proposition_5_C_1_vii_symm_instance :
    ¬ Convex ℝ ssY ∧ (∀ᶠ q in 𝓝 (![1, 1] : Fin 2 → ℝ), ssSupply q ∈ supply ssY q) ∧
      DifferentiableAt ℝ ssSupply ![1, 1] ∧
      ∀ i j, jacobian (fderiv ℝ ssSupply ![1, 1]) i j =
        jacobian (fderiv ℝ ssSupply ![1, 1]) j i := by
  have hsel : ∀ᶠ q in 𝓝 (![1, 1] : Fin 2 → ℝ), ssSupply q ∈ supply ssY q := by
    have hopen : IsOpen {q : Fin 2 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ q 1 < 2 * q 0} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) (continuous_const.mul (continuous_apply 0))))
    filter_upwards [hopen.mem_nhds (by simp)] with q hq
    exact ssSupply_mem_supply hq.1 hq.2.1 hq.2.2
  have hdiff : DifferentiableAt ℝ ssSupply ![1, 1] := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun p : Fin 2 → ℝ => -(p 1 / (2 * p 0)) ^ 2) _
      fun_prop (disch := simp)
    · change DifferentiableAt ℝ (fun p : Fin 2 → ℝ => p 1 / (2 * p 0)) _
      fun_prop (disch := simp)
  refine ⟨fun hc => ?_, hsel, hdiff,
    proposition_5_C_1_vii_symm hsel hdiff.hasFDerivAt⟩
  have ha : (![-4, 5 / 2] : Fin 2 → ℝ) ∈ ssY := Or.inr rfl
  have hb : (![-25 / 4, 5 / 2] : Fin 2 → ℝ) ∈ ssY := by
    refine Or.inl ⟨by simp; norm_num, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -(-25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmid := hc ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rcases hmid with ⟨_, h⟩ | h
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    have hlt : Real.sqrt (-(1 / 2 * -4 + 1 / 2 * (-25 / 4))) < 5 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have := congrFun (Set.mem_singleton_iff.mp h) 0
    simp at this
    norm_num at this

/-- For `0 < q₂ < 2q₁` the supply of `ssY` is single-valued: `y(q) = {ssSupply q}`. -/
theorem ss_supply_eq {q : Fin 2 → ℝ} (h0 : 0 < q 0) (h1 : 0 < q 1) (h2 : q 1 < 2 * q 0) :
    supply ssY q = {ssSupply q} := by
  have hm := ssSupply_mem_supply h0 h1 h2
  ext y
  refine ⟨fun hy => ?_, fun hy => by rw [Set.mem_singleton_iff.mp hy]; exact hm⟩
  have hge := hy.2 _ hm.1
  have hdot : ∀ y : Fin 2 → ℝ, q ⬝ᵥ y = q 0 * y 0 + q 1 * y 1 := fun y => by
    simp [dotProduct, Fin.sum_univ_two]
  have hval : q ⬝ᵥ ssSupply q = q 1 ^ 2 / (4 * q 0) := by
    rw [hdot]
    simp only [ssSupply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  rw [hval, hdot, div_le_iff₀ (by positivity)] at hge
  rw [Set.mem_singleton_iff]
  rcases hy.1 with ⟨hy0, hy1⟩ | hpt
  · set x := Real.sqrt (-y 0) with hx
    have hx2 : x ^ 2 = -y 0 := Real.sq_sqrt (by linarith)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have h3 : q 1 * y 1 ≤ q 1 * x := mul_le_mul_of_nonneg_left hy1 h1.le
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * q 0)
    have hy0' : y 0 = -x ^ 2 := by linarith
    rw [hy0'] at hge
    have hA : (2 * q 0 * x - q 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * q 0 * x - q 1)]
    have hxr : x = q 1 / (2 * q 0) := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hA
      field_simp
      linarith
    have hB : 4 * q 0 * (q 1 * y 1) = 4 * q 0 * (q 1 * x) := by
      nlinarith [sq_nonneg (2 * q 0 * x - q 1)]
    have hy1x : y 1 = x := by
      have h40 : (4 * q 0 * q 1) ≠ 0 := by positivity
      have : 4 * q 0 * q 1 * y 1 = 4 * q 0 * q 1 * x := by linarith
      exact mul_left_cancel₀ h40 this
    funext i
    fin_cases i
    · simp only [ssSupply, Fin.zero_eta, Matrix.cons_val_zero]
      rw [hy0', hxr]
    · simp only [ssSupply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hy1x, hxr]
  · rw [Set.mem_singleton_iff] at hpt
    subst hpt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hge
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * q 0 - q 1)
      (by linarith : (0 : ℝ) < 8 * q 0 - q 1)]

/-- **Proposition 5.C.1(vii)** (MWG, p. 138): the hypotheses of `proposition_5_C_1_vii_general`
hold for the closed nonconvex production set `ssY` at `p̄ = (1, 1)`, so `D²π(1, 1) = Dy(1, 1)`,
symmetric. -/
theorem proposition_5_C_1_vii_general_instance :
    IsClosed ssY ∧ (∀ᶠ q in 𝓝 (![1, 1] : Fin 2 → ℝ), supply ssY q = {ssSupply q}) ∧
      hessianMatrix (profit ssY) ![1, 1] = jacobian (fderiv ℝ ssSupply ![1, 1]) ∧
      ∀ i j, jacobian (fderiv ℝ ssSupply ![1, 1]) i j =
        jacobian (fderiv ℝ ssSupply ![1, 1]) j i := by
  have hcl : IsClosed ssY := by
    refine IsClosed.union ?_ isClosed_singleton
    exact (isClosed_le (continuous_apply 0) continuous_const).inter
      (isClosed_le (continuous_apply 1) (Real.continuous_sqrt.comp (continuous_apply 0).neg))
  have hopen : IsOpen {q : Fin 2 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ q 1 < 2 * q 0} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) (continuous_const.mul (continuous_apply 0))))
  have hys : ∀ᶠ q in 𝓝 (![1, 1] : Fin 2 → ℝ), supply ssY q = {ssSupply q} := by
    filter_upwards [hopen.mem_nhds (by simp)] with q hq
    exact ss_supply_eq hq.1 hq.2.1 hq.2.2
  have hdiff := proposition_5_C_1_vii_symm_instance.2.2.1
  have h := proposition_5_C_1_vii_general hcl hys hdiff.hasFDerivAt
  exact ⟨hcl, hys, h.2.1, h.2.2.1⟩

end Kreps.ProducerConsumerSurplus.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/Recession.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# The recession condition and finite profits

Kreps, pp. 199 and 204–207. Normalized limits of divergent feasible sequences lie in
the nonpositive orthant exactly when profit is finite at every strictly positive price.
The definition quantifies over convergent normalized sequences; subsequences give the
book's equivalent accumulation-point formulation.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- The normalized production plan used in the recession-cone condition. -/
noncomputable def normalizedPlan (z : Fin k → ℝ) : Fin k → ℝ := ‖z‖⁻¹ • z

/-- Kreps's recession-cone condition, expressed using all convergent subsequences. -/
def RecessionProperty (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ (z : ℕ → Fin k → ℝ) (v : Fin k → ℝ), (∀ n, z n ∈ Z) →
    Tendsto (fun n => ‖z n‖) atTop atTop →
    Tendsto (fun n => normalizedPlan (z n)) atTop (𝓝 v) → v ≤ 0

/-- Finiteness of profit at every strictly positive price. -/
def FinitePositiveProfit (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ p : Fin k → ℝ, StrictlyPositive p → BddAbove ((fun z => p ⬝ᵥ z) '' Z)

/-- Positive linear tests characterize the nonpositive orthant. -/
theorem nonpos_of_positive_tests {v : Fin k → ℝ}
    (h : ∀ p : Fin k → ℝ, StrictlyPositive p → p ⬝ᵥ v ≤ 0) : v ≤ 0 := by
  intro i
  by_contra hv
  have hi : 0 < v i := lt_of_not_ge hv
  let t : ℝ := (|((1 : Fin k → ℝ) ⬝ᵥ v)| + 1) / v i
  have ht : 0 < t := div_pos (by positivity) hi
  have hp : StrictlyPositive ((1 : Fin k → ℝ) + t • Pi.single i 1) := by
    intro j
    have hj : 0 ≤ (Pi.single i (1 : ℝ) : Fin k → ℝ) j := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hb := h _ hp
  rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hb
  have htval : t * v i = |((1 : Fin k → ℝ) ⬝ᵥ v)| + 1 := by
    exact div_mul_cancel₀ _ hi.ne'
  rw [htval] at hb
  linarith [neg_abs_le ((1 : Fin k → ℝ) ⬝ᵥ v)]

/-- Finite profits imply the recession condition, without requiring closedness. -/
theorem recession_of_finitePositiveProfit {Z : Set (Fin k → ℝ)}
    (hfin : FinitePositiveProfit Z) : RecessionProperty Z := by
  intro z v hz hn hv
  apply nonpos_of_positive_tests
  intro p hp
  obtain ⟨M, hM⟩ := hfin p hp
  have hinv : Tendsto (fun n => ‖z n‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hn
  have hdot : Tendsto (fun n => p ⬝ᵥ normalizedPlan (z n)) atTop (𝓝 (p ⬝ᵥ v)) :=
    (by fun_prop : Continuous fun x => p ⬝ᵥ x).continuousAt.tendsto.comp hv
  have hbound : ∀ n, p ⬝ᵥ normalizedPlan (z n) ≤ ‖z n‖⁻¹ * M := by
    intro n
    rw [normalizedPlan, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨z n, hz n, rfl⟩) (inv_nonneg.mpr (norm_nonneg _))
  have := le_of_tendsto_of_tendsto hdot (hinv.mul_const M) (Eventually.of_forall hbound)
  simpa using this

/-- Every nonzero production plan normalizes to the unit sphere. -/
theorem norm_normalizedPlan {z : Fin k → ℝ} (hz : z ≠ 0) : ‖normalizedPlan z‖ = 1 := by
  rw [normalizedPlan, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

/-- The recession condition rules out unbounded profit at every positive price. -/
theorem finitePositiveProfit_of_recession {Z : Set (Fin k → ℝ)}
    (hrec : RecessionProperty Z) : FinitePositiveProfit Z := by
  intro p hp
  by_contra hb
  rw [not_bddAbove_iff] at hb
  have hex : ∀ n : ℕ, ∃ z ∈ Z, 0 < p ⬝ᵥ z ∧ (n : ℝ) + 1 < ‖z‖ := by
    intro n
    obtain ⟨_, ⟨z, hz, rfl⟩, hbig⟩ := hb (((n : ℝ) + 1) * (k * ‖p‖ + 1))
    have hbnd := duality_abs_dotProduct_le p z
    have hcoef : 0 ≤ (k : ℝ) * ‖p‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    have hprofit : 0 < p ⬝ᵥ z := by nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    refine ⟨z, hz, hprofit, ?_⟩
    rw [abs_of_pos hprofit] at hbnd
    nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  choose z hz hprof hnorm using hex
  have hz0 : ∀ n, z n ≠ 0 := by
    intro n h
    have := hnorm n
    simp only [h, norm_zero] at this
    linarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hball : ∀ n, normalizedPlan (z n) ∈ Metric.closedBall (0 : Fin k → ℝ) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, norm_normalizedPlan (hz0 n)]
  obtain ⟨v, _, s, hs, hv⟩ := (isCompact_closedBall (0 : Fin k → ℝ) 1).tendsto_subseq hball
  have hn : Tendsto (fun n => ‖z n‖) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact le_of_lt (by linarith [hnorm n])
  have hv0 : v ≤ 0 := hrec (fun n => z (s n)) v (fun n => hz (s n))
    (hn.comp hs.tendsto_atTop) hv
  have hnormv : ‖v‖ = 1 := by
    have heq : (fun n => ‖normalizedPlan (z (s n))‖) = fun _ => (1 : ℝ) :=
      funext fun n => norm_normalizedPlan (hz0 (s n))
    have ht := hv.norm
    change Tendsto (fun n => ‖normalizedPlan (z (s n))‖) atTop (𝓝 ‖v‖) at ht
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hvne : v ≠ 0 := by intro h; simp [h] at hnormv
  have hneg : p ⬝ᵥ v < 0 := by
    have h := dot_pos_of_nonneg_ne_zero hp (neg_nonneg.mpr hv0) (neg_ne_zero.mpr hvne)
    rw [dotProduct_neg] at h
    linarith
  have hdot := (by fun_prop : Continuous fun x : Fin k → ℝ => p ⬝ᵥ x).continuousAt.tendsto.comp hv
  have hnonneg : 0 ≤ p ⬝ᵥ v := le_of_tendsto_of_tendsto tendsto_const_nhds hdot
    (Eventually.of_forall fun n => by
    change 0 ≤ p ⬝ᵥ normalizedPlan (z (s n))
    rw [normalizedPlan, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hprof _).le)
  exact (not_lt_of_ge hnonneg) hneg

/-- The recession property is equivalent to finiteness of every positive-price profit. -/
theorem recession_iff_finitePositiveProfit (Z : Set (Fin k → ℝ)) :
    RecessionProperty Z ↔ FinitePositiveProfit Z :=
  ⟨finitePositiveProfit_of_recession, recession_of_finitePositiveProfit⟩

end Kreps.ProducerConsumerSurplus.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/FiniteProductionData.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# Observed production choices

Kreps, Propositions 9.10–9.11, pp. 207–210, and Problem 9.6, pp. 230–231.
The rationalization criterion works for any index type, and finite data admit a closed
convex free-disposal rationalizer.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice
open scoped Pointwise

variable {k : ℕ} {I : Type*}

/-- The observed plans maximize profits at their respective observed prices. -/
def RationalizesProduction (Z : Set (Fin k → ℝ)) (p z : I → Fin k → ℝ) : Prop :=
  ∀ i, z i ∈ supply Z (p i)

/-- The inequalities (9.1), preserving ties in observed production choices. -/
def ProductionInequalities (p z : I → Fin k → ℝ) : Prop :=
  ∀ i j, p i ⬝ᵥ z j ≤ p i ⬝ᵥ z i

/-- The upper identified technology in (9.2). -/
def ProductionUpperSet (p z : I → Fin k → ℝ) : Set (Fin k → ℝ) :=
  {w | ∀ i, p i ⬝ᵥ w ≤ p i ⬝ᵥ z i}

/-- Proposition 9.10: exact lower and upper set bounds on every rationalizing technology. -/
theorem proposition_9_10_bounds (Z : Set (Fin k → ℝ)) (p z : I → Fin k → ℝ) :
    RationalizesProduction Z p z ↔ Set.range z ⊆ Z ∧ Z ⊆ ProductionUpperSet p z := by
  constructor
  · intro h
    exact ⟨by rintro _ ⟨i, rfl⟩; exact (h i).1,
      fun w hw i => (h i).2 w hw⟩
  · rintro ⟨hl, hu⟩ i
    exact ⟨hl ⟨i, rfl⟩, fun w hw => hu hw i⟩

/-- Proposition 9.10: the observed profit inequalities characterize rationalizability. -/
theorem proposition_9_10 (p z : I → Fin k → ℝ) :
    (∃ Z, RationalizesProduction Z p z) ↔ ProductionInequalities p z := by
  constructor
  · rintro ⟨Z, hZ⟩ i j
    exact (hZ i).2 (z j) (hZ j).1
  · intro h
    refine ⟨Set.range z, fun i => ⟨⟨i, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, rfl⟩
    exact h i j

/-- Definition 9.15: the free-disposal convex hull. -/
def FreeDisposalHull (Z : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {z | ∃ w ∈ convexHull ℝ Z, z ≤ w}

/-- The original production set is contained in its free-disposal convex hull. -/
theorem subset_freeDisposalHull (Z : Set (Fin k → ℝ)) : Z ⊆ FreeDisposalHull Z :=
  fun z hz => ⟨z, subset_convexHull ℝ Z hz, le_rfl⟩

/-- A free-disposal convex hull satisfies free disposal. -/
theorem freeDisposal_freeDisposalHull (Z : Set (Fin k → ℝ)) :
    FreeDisposal (FreeDisposalHull Z) := by
  rintro z ⟨w, hw, hzw⟩ z' hz'
  exact ⟨w, hw, hz'.trans hzw⟩

/-- A free-disposal convex hull is convex. -/
theorem convex_freeDisposalHull (Z : Set (Fin k → ℝ)) :
    Convex ℝ (FreeDisposalHull Z) := by
  rintro z ⟨w, hw, hzw⟩ z' ⟨w', hw', hz'w'⟩ a b ha hb hab
  refine ⟨a • w + b • w', convex_convexHull ℝ Z hw hw' ha hb hab, ?_⟩
  intro j
  exact add_le_add (mul_le_mul_of_nonneg_left (hzw j) ha)
    (mul_le_mul_of_nonneg_left (hz'w' j) hb)

/-- The hull is the smallest convex free-disposal set containing its argument. -/
theorem freeDisposalHull_min {Z W : Set (Fin k → ℝ)} (hsub : Z ⊆ W)
    (hc : Convex ℝ W) (hfd : FreeDisposal W) : FreeDisposalHull Z ⊆ W := by
  rintro z ⟨w, hw, hzw⟩
  exact hfd w (convexHull_min hsub hc hw) z hzw

/-- The hull is the sum of the ordinary convex hull and the negative orthant. -/
theorem freeDisposalHull_eq_add (Z : Set (Fin k → ℝ)) :
    FreeDisposalHull Z = convexHull ℝ Z + Set.Iic 0 := by
  ext z
  constructor
  · rintro ⟨w, hw, hzw⟩
    exact ⟨w, hw, z - w, sub_nonpos.mpr hzw, by abel⟩
  · rintro ⟨w, hw, d, hd, rfl⟩
    exact ⟨w, hw, add_le_of_nonpos_right hd⟩

/-- A finite data set has a closed free-disposal convex hull. -/
theorem isClosed_freeDisposalHull {Z : Set (Fin k → ℝ)} (hZ : Z.Finite) :
    IsClosed (FreeDisposalHull Z) := by
  rw [freeDisposalHull_eq_add]
  exact isClosed_Iic.add_left_of_isCompact (hZ.isCompact_convexHull ℝ)

/-- Nonnegative prices preserve upper profit bounds when taking the hull. -/
theorem profit_bound_freeDisposalHull {Z : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hp : 0 ≤ p) {c : ℝ} (hc : ∀ z ∈ Z, p ⬝ᵥ z ≤ c) :
    ∀ z ∈ FreeDisposalHull Z, p ⬝ᵥ z ≤ c := by
  have hconv : Convex ℝ {z : Fin k → ℝ | p ⬝ᵥ z ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
    calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hbound := convexHull_min (show Z ⊆ {z | p ⬝ᵥ z ≤ c} from hc) hconv
  rintro z ⟨w, hw, hzw⟩
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzw i) (hp i)).trans
    (hbound hw)

/-- Proposition 9.11: the explicitly constructed hull rationalizes consistent data. -/
theorem proposition_9_11_rationalizes (p z : I → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hdata : ProductionInequalities p z) :
    RationalizesProduction (FreeDisposalHull (Set.range z)) p z := by
  intro i
  refine ⟨subset_freeDisposalHull _ ⟨i, rfl⟩, ?_⟩
  apply profit_bound_freeDisposalHull (hp i)
  rintro _ ⟨j, rfl⟩
  exact hdata i j

/-- Proposition 9.11: finite consistent data have a closed convex free-disposal rationalizer. -/
theorem proposition_9_11 [Finite I] (p z : I → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hdata : ProductionInequalities p z) :
    RationalizesProduction (FreeDisposalHull (Set.range z)) p z ∧
      IsClosed (FreeDisposalHull (Set.range z)) ∧
      Convex ℝ (FreeDisposalHull (Set.range z)) ∧
      FreeDisposal (FreeDisposalHull (Set.range z)) :=
  ⟨proposition_9_11_rationalizes p z hp hdata,
    isClosed_freeDisposalHull (Set.finite_range z), convex_freeDisposalHull _,
    freeDisposal_freeDisposalHull _⟩

/-- Proposition 9.11: the constructed hull is contained in every convex disposal rationalizer. -/
theorem proposition_9_11_minimal {Z : Set (Fin k → ℝ)} {p z : I → Fin k → ℝ}
    (hr : RationalizesProduction Z p z) (hc : Convex ℝ Z) (hfd : FreeDisposal Z) :
    FreeDisposalHull (Set.range z) ⊆ Z :=
  freeDisposalHull_min ((proposition_9_10_bounds Z p z).mp hr).1 hc hfd

/-- Problem 9.6: expanding technologies are characterized by comparisons with earlier plans. -/
theorem problem_9_6 {T : Type*} [Preorder T] (p z : T → Fin k → ℝ) :
    (∃ Z : T → Set (Fin k → ℝ), Monotone Z ∧ ∀ t, z t ∈ supply (Z t) (p t)) ↔
      ∀ t s, s ≤ t → p t ⬝ᵥ z s ≤ p t ⬝ᵥ z t := by
  constructor
  · rintro ⟨Z, hmono, hopt⟩ t s hst
    exact (hopt t).2 (z s) (hmono hst (hopt s).1)
  · intro h
    refine ⟨fun t => z '' Set.Iic t, ?_, ?_⟩
    · intro t u htu
      exact Set.image_mono (Set.Iic_subset_Iic.mpr htu)
    · intro t
      refine ⟨⟨t, le_rfl, rfl⟩, ?_⟩
      rintro _ ⟨s, hst, rfl⟩
      exact h t s hst

end Kreps.ProducerConsumerSurplus.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/ProfitExistence.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# Existence of optimal production plans

Kreps, Proposition 9.7 and the compact-generator construction of pp. 206–209.
Local finiteness of profits supplies compact upper sections even for unbounded technologies.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice Filter Topology
open scoped Pointwise

variable {k : ℕ}

/-- Local finiteness of profit bounds every upper profit section coordinatewise. -/
theorem bounded_profit_upper_section {Z : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) (L : ℝ) :
    ∃ R : ℝ, ∀ z ∈ Z, L ≤ p ⬝ᵥ z → ∀ i, |z i| ≤ R := by
  have hn : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' (-Z)) :=
    hb.mono fun q hq => (bddAbove_iff_bddBelow_neg Z q).mp hq
  obtain ⟨R, hR⟩ := supportFn_bounded_sublevel hn (-L)
  refine ⟨R, fun z hz hL i => ?_⟩
  have hz' : -z ∈ -Z := by simpa only [Set.mem_neg, neg_neg] using hz
  have hL' : p ⬝ᵥ (-z) ≤ -L := by rw [dotProduct_neg]; exact neg_le_neg hL
  simpa only [Pi.neg_apply, abs_neg] using hR (-z) hz' hL' i

/-- Upper profit sections of a closed technology are compact wherever profit is locally finite. -/
theorem compact_profit_upper_section {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    {p : Fin k → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) (L : ℝ) :
    IsCompact (Z ∩ {z | L ≤ p ⬝ᵥ z}) := by
  obtain ⟨R, hR⟩ := bounded_profit_upper_section hb L
  apply (isCompact_closedBall (0 : Fin k → ℝ) (max R 0)).of_isClosed_subset
  · exact hcl.inter (isClosed_le continuous_const (by fun_prop))
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro i
    rw [Real.norm_eq_abs]
    exact (hR z hz.1 hz.2 i).trans (le_max_left R 0)

/-- A nonempty closed technology attains profit whenever profit is finite in a neighborhood. -/
theorem supply_nonempty_of_locally_finite {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) : (supply Z p).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hK := compact_profit_upper_section hcl hb (p ⬝ᵥ z₀)
  have hn : (Z ∩ {z | p ⬝ᵥ z₀ ≤ p ⬝ᵥ z}).Nonempty :=
    ⟨z₀, hz₀, by change p ⬝ᵥ z₀ ≤ p ⬝ᵥ z₀; exact le_rfl⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hn
    (by fun_prop : Continuous fun z => p ⬝ᵥ z).continuousOn
  refine ⟨z, hz.1, fun y hy => ?_⟩
  by_cases h : p ⬝ᵥ z₀ ≤ p ⬝ᵥ y
  · exact hmax ⟨hy, h⟩
  · exact (not_le.mp h).le.trans hz.2

/-- Positive-price finiteness holds locally inside the open positive orthant. -/
theorem finitePositiveProfit_eventually {Z : Set (Fin k → ℝ)} (hfin : FinitePositiveProfit Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) := by
  filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
  exact hfin q hq

/-- Proposition 9.7: for a nonempty closed technology, the exact recession condition is
necessary and sufficient for existence at every strictly positive price. -/
theorem proposition_9_7 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty) :
    (∀ p : Fin k → ℝ, StrictlyPositive p → (supply Z p).Nonempty) ↔ RecessionProperty Z := by
  constructor
  · intro h
    apply recession_of_finitePositiveProfit
    intro p hp
    obtain ⟨z, hz⟩ := h p hp
    exact ⟨p ⬝ᵥ z, by rintro _ ⟨y, hy, rfl⟩; exact hz.2 y hy⟩
  · intro h p hp
    exact supply_nonempty_of_locally_finite hcl hne
      (finitePositiveProfit_eventually (finitePositiveProfit_of_recession h) hp)

/-- The compact-generator condition of pp. 206–207 implies the recession condition. -/
theorem recession_of_compact_generator {Z K : Set (Fin k → ℝ)} (hK : IsCompact K)
    (hdom : ∀ z ∈ Z, ∃ w ∈ K, z ≤ w) : RecessionProperty Z := by
  apply recession_of_finitePositiveProfit
  intro p hp
  obtain ⟨M, hM⟩ := (hK.image (by fun_prop : Continuous fun w => p ⬝ᵥ w)).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, hzw⟩ := hdom z hz
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzw i) (hp i).le).trans
    (hM ⟨w, hw, rfl⟩)

/-- Proposition 9.11, remaining recession conclusion for the finite-data hull. -/
theorem proposition_9_11_recession {I : Type*} [Finite I] (z : I → Fin k → ℝ) :
    RecessionProperty (FreeDisposalHull (Set.range z)) :=
  recession_of_compact_generator ((Set.finite_range z).isCompact_convexHull ℝ)
    (fun _ hz => hz)

end Kreps.ProducerConsumerSurplus.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/ProfitContinuity.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# Continuity and local bounds of production choices

Kreps, Lemma 9.8 and Proposition 9.9, pp. 206–207. Convexity of the profit function
first yields continuity from finite profits. Price perturbations then bound every
plan that improves on a fixed feasible plan, uniformly over nearby prices.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice _root_.Kreps.ProducerConsumerSurplus.ConsumerDemand
open Filter Topology

variable {k : ℕ}

/-- Finite profit functions are continuous on the open positive orthant. -/
theorem profit_continuousOn_of_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hfin : FinitePositiveProfit Z) : ContinuousOn (profit Z) (posPrices k) := by
  have hc : ConvexOn ℝ (posPrices k) (profit Z) :=
    (proposition_5_C_1_ii_real hne).subset (fun p hp => hfin p hp)
      (exp_convex_strictlyPositive k)
  exact hc.continuousOn (relations_isOpen_strictlyPositive k)

/-- A profit function finite in a neighborhood is continuous at its center. -/
theorem profit_continuousAt_of_locally_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    {p : Fin k → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ContinuousAt (profit Z) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
  have hc : ConvexOn ℝ (Metric.ball p ε) (profit Z) :=
    (proposition_5_C_1_ii_real hne).subset (fun _ hq => hball hq) (convex_ball p ε)
  exact (hc.continuousOn Metric.isOpen_ball).continuousAt (Metric.ball_mem_nhds p hε)

/-- An upper section contains the feasible plans that weakly improve on a baseline plan. -/
def ProfitUpperSection (Z : Set (Fin k → ℝ)) (z₀ p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Z ∩ {z | p ⬝ᵥ z₀ ≤ p ⬝ᵥ z}

/-- A fixed feasible baseline makes nearby profit upper sections uniformly bounded. -/
theorem locally_bounded_profit_upper_sections_of_locally_finite {Z : Set (Fin k → ℝ)}
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z ∈ ProfitUpperSection Z z₀ q, ‖z‖ ≤ R := by
  have hcont : ContinuousAt (profit Z) p :=
    profit_continuousAt_of_locally_finite ⟨z₀, hz₀⟩ hfin
  have hevent : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) ∧
      profit Z q < profit Z p + 1 ∧
      p ⬝ᵥ z₀ - 1 < q ⬝ᵥ z₀ := by
    have hd : ContinuousAt (fun q : Fin k → ℝ => q ⬝ᵥ z₀) p := by fun_prop
    filter_upwards [hfin,
      hcont.eventually (eventually_lt_nhds (show profit Z p < profit Z p + 1 by linarith)),
      hd.eventually (eventually_gt_nhds (show p ⬝ᵥ z₀ - 1 < p ⬝ᵥ z₀ by linarith))]
      with q hq hval hbase
    exact ⟨hq, hval, hbase⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let d : ℝ := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  let R : ℝ := (profit Z p + 1 - (p ⬝ᵥ z₀ - 1)) / d
  refine ⟨max R 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p (show 0 < ε / 2 by positivity)] with q hq
  intro z hz
  have hqball : dist q p < ε := lt_trans hq (by linarith)
  have hlow : p ⬝ᵥ z₀ - 1 < q ⬝ᵥ z := (hball hqball).2.2.trans_le hz.2
  have hshift : ∀ i : Fin k, ∀ a : ℝ, |a| = d →
      dist (q + a • Pi.single i 1) p < ε := by
    intro i a ha
    rw [dist_eq_norm]
    calc ‖q + a • Pi.single i 1 - p‖ ≤ ‖q - p‖ + ‖a • Pi.single i 1‖ := by
          rw [show q + a • Pi.single i 1 - p = (q - p) + a • Pi.single i 1 by abel]
          exact norm_add_le _ _
      _ < ε := by
          rw [norm_smul, Real.norm_eq_abs, ha, Pi.norm_single, Real.norm_eq_abs, abs_one, mul_one]
          rw [Metric.mem_ball, dist_eq_norm] at hq
          dsimp [d]
          linarith
  apply (pi_norm_le_iff_of_nonneg (le_max_right R 0)).mpr
  intro i
  have hcoord : ∀ a : ℝ, |a| = d → a * z i < profit Z p + 1 - (p ⬝ᵥ z₀ - 1) := by
    intro a ha
    have hprice := hball (hshift i a ha)
    have hub : (q + a • Pi.single i 1) ⬝ᵥ z ≤ profit Z (q + a • Pi.single i 1) :=
      le_csSup hprice.1 ⟨z, hz.1, rfl⟩
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hub
    linarith [hprice.2.1]
  have hplus := hcoord d (abs_of_pos hd)
  have hminus := hcoord (-d) (by rw [abs_neg, abs_of_pos hd])
  have hzbound : |z i| ≤ R := by
    rw [abs_le]
    dsimp [R]
    constructor
    · apply neg_le.mp
      apply (le_div_iff₀ hd).mpr
      nlinarith
    · apply (le_div_iff₀ hd).mpr
      nlinarith
  exact (by simpa only [Real.norm_eq_abs] using hzbound.trans (le_max_left R 0))

/-- Positive-price finiteness supplies the same local bound. -/
theorem locally_bounded_profit_upper_sections {Z : Set (Fin k → ℝ)}
    (hfin : FinitePositiveProfit Z) {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z ∈ ProfitUpperSection Z z₀ q, ‖z‖ ≤ R :=
  locally_bounded_profit_upper_sections_of_locally_finite hz₀
    (finitePositiveProfit_eventually hfin hp)

/-- Lemma 9.8, the sequential upper condition for profit upper sections. -/
theorem profit_upper_sections_sequentialUpper {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (z₀ : Fin k → ℝ) :
    SequentialUpper (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) := by
  intro p z p₀ zlim hp hz hm
  have hpv := continuous_subtype_val.continuousAt.tendsto.comp hp
  refine ⟨hcl.mem_of_tendsto hz (Eventually.of_forall fun n => (hm n).1), ?_⟩
  have hc : Continuous (fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
  exact le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds tendsto_const_nhds))
    (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds hz))
    (Eventually.of_forall fun n => (hm n).2)

/-- Lemma 9.8, the locally compact bound obtained from the primitive recession condition. -/
theorem lemma_9_8 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hrec : RecessionProperty Z)
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z) :
    SequentialUpper (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) ∧
      LocalCompactBound (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) := by
  refine ⟨profit_upper_sections_sequentialUpper hcl z₀, fun p => ?_⟩
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections
    (finitePositiveProfit_of_recession hrec) hz₀ p.property
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  have ht := continuous_subtype_val.continuousAt.tendsto (x := p)
  filter_upwards [ht.eventually hR] with q hq
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hq z hz

/-- Proposition 9.9: primitive production assumptions imply the complete maximum theorem. -/
theorem proposition_9_9 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) :
    (∀ p : posPrices k, (supply Z p.val).Nonempty) ∧
      SequentialUpper (fun p : posPrices k => supply Z p.val) ∧
      LocalCompactBound (fun p : posPrices k => supply Z p.val) ∧
      Continuous (fun p : posPrices k => profit Z p.val) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hfin := finitePositiveProfit_of_recession hrec
  have hupper : SequentialUpper (fun p : posPrices k => supply Z p.val) := by
    apply parametricMaxima_sequentialUpper (A := fun _ : posPrices k => Z)
      (F := fun p z => p.val ⬝ᵥ z)
    · intro p z p₀ zlim _ hz hm
      exact hcl.mem_of_tendsto hz (Eventually.of_forall hm)
    · intro p p₀ _ z hz
      exact ⟨fun _ => z, Eventually.of_forall fun _ => hz, tendsto_const_nhds⟩
    · fun_prop
  refine ⟨fun p => (proposition_9_7 hcl ⟨z₀, hz₀⟩).mpr hrec p.val p.property, hupper, ?_, ?_⟩
  · apply (lemma_9_8 hcl hrec hz₀).2.mono
    intro p z hz
    exact ⟨hz.1, hz.2 z₀ hz₀⟩
  · exact (profit_continuousOn_of_finite ⟨z₀, hz₀⟩ hfin).domRestrict

end Kreps.ProducerConsumerSurplus.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equivalent and compensating variations

Kreps I, Definition 12.8 and Proposition 12.9, pp. 296–298. The signs make a welfare
gain positive. These results allow zero income and preserve the chapter's continuous
locally insatiable utility assumptions. Price comparisons also allow several prices
to move together in the same direction.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Definition 12.8:** income added at old prices to achieve the new-price utility. -/
noncomputable def EquivalentVariation (u : (Fin k → ℝ) → ℝ)
    (p₀ p₁ : Fin k → ℝ) (y : ℝ) : ℝ :=
  expenditure u p₀ (indirectUtility u p₁ y) - y

/-- **Definition 12.8:** income subtracted at new prices to retain old-price utility. -/
noncomputable def CompensatingVariation (u : (Fin k → ℝ) → ℝ)
    (p₀ p₁ : Fin k → ℝ) (y : ℝ) : ℝ :=
  y - expenditure u p₁ (indirectUtility u p₀ y)

/-- The expenditure required for the utility of the zero bundle is zero. -/
theorem expenditure_zero_bundle (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : expenditure u p (u 0) = 0 := by
  have hx : (0 : Fin k → ℝ) ∈ hicksianDemand u p (u 0) := by
    refine ⟨⟨fun _ => le_rfl, le_rfl⟩, fun x hx => ?_⟩
    rw [dotProduct_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx.1 i)
  simpa using expenditure_eq_of_mem hx

/-- Both variations vanish at zero income, since zero is the only affordable bundle. -/
theorem variations_zero (u : (Fin k → ℝ) → ℝ) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) :
    EquivalentVariation u p₀ p₁ 0 = 0 ∧ CompensatingVariation u p₀ p₁ 0 = 0 := by
  simp [EquivalentVariation, CompensatingVariation, exp_indirectUtility_zero_wealth u hp₀,
    exp_indirectUtility_zero_wealth u hp₁, expenditure_zero_bundle u hp₀,
    expenditure_zero_bundle u hp₁]

/-- **Proposition 12.9:** both variations are differences of expenditure at a fixed utility. -/
theorem proposition_12_9 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {y : ℝ} (hy : 0 ≤ y) :
    EquivalentVariation u p₀ p₁ y =
        expenditure u p₀ (indirectUtility u p₁ y) - expenditure u p₁ (indirectUtility u p₁ y) ∧
      CompensatingVariation u p₀ p₁ y =
        expenditure u p₀ (indirectUtility u p₀ y) - expenditure u p₁ (indirectUtility u p₀ y) := by
  rw [equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp₀ hy,
    equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp₁ hy]
  exact ⟨rfl, rfl⟩

/-- The equivalent variation satisfies the indifference equation in Definition 12.8. -/
theorem equivalentVariation_indifference {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility u p₀ (y + EquivalentVariation u p₀ p₁ y) = indirectUtility u p₁ y := by
  rcases hy.eq_or_lt with heq | hpos
  · rw [← heq, (variations_zero u hp₀ hp₁).1, zero_add,
      exp_indirectUtility_zero_wealth u hp₀, exp_indirectUtility_zero_wealth u hp₁]
  · have h := (footnote_3_I_22 (representsOn_utilityPref _ u) hu hl hp₀ hp₁ hpos).1
    rwa [equation_3_I_1 (representsOn_utilityPref _ u) hu hl hp₀ hy] at h

/-- The compensating variation satisfies the indifference equation in Definition 12.8. -/
theorem compensatingVariation_indifference {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility u p₁ (y - CompensatingVariation u p₀ p₁ y) = indirectUtility u p₀ y := by
  rcases hy.eq_or_lt with heq | hpos
  · rw [← heq, (variations_zero u hp₀ hp₁).2, sub_zero,
      exp_indirectUtility_zero_wealth u hp₀, exp_indirectUtility_zero_wealth u hp₁]
  · have h := cv_indirectUtility (representsOn_utilityPref _ u) hu hl hp₀ hp₁ hpos
    rwa [equation_3_I_2 (representsOn_utilityPref _ u) hu hl hp₁ hy] at h

/-- Definition 12.8 determines the equivalent variation uniquely on feasible incomes. -/
theorem equivalentVariation_unique {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) {y z : ℝ} (hz : 0 ≤ y + z)
    (heq : indirectUtility u p₀ (y + z) = indirectUtility u p₁ y) :
    z = EquivalentVariation u p₀ p₁ y := by
  unfold EquivalentVariation
  rw [← heq, equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp₀ hz]
  ring

/-- Definition 12.8 determines the compensating variation uniquely on feasible incomes. -/
theorem compensatingVariation_unique {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₁ : StrictlyPositive p₁) {y z : ℝ} (hz : 0 ≤ y - z)
    (heq : indirectUtility u p₁ (y - z) = indirectUtility u p₀ y) :
    z = CompensatingVariation u p₀ p₁ y := by
  unfold CompensatingVariation
  rw [← heq, equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp₁ hz]
  ring

/-- Both measures are nonnegative when prices fall (Kreps I, p. 297). -/
theorem variations_nonneg_of_price_fall {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) (hprices : p₁ ≤ p₀)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ EquivalentVariation u p₀ p₁ y ∧ 0 ≤ CompensatingVariation u p₀ p₁ y := by
  obtain ⟨he, hc⟩ := proposition_12_9 hu hl hp₀ hp₁ hy
  rw [he, hc]
  exact ⟨sub_nonneg.mpr (proposition_3_E_2_ii_prices u hp₁ hprices _),
    sub_nonneg.mpr (proposition_3_E_2_ii_prices u hp₁ hprices _)⟩

/-- Both measures are nonpositive when prices rise (Kreps I, p. 297). -/
theorem variations_nonpos_of_price_rise {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) (hprices : p₀ ≤ p₁)
    {y : ℝ} (hy : 0 ≤ y) :
    EquivalentVariation u p₀ p₁ y ≤ 0 ∧ CompensatingVariation u p₀ p₁ y ≤ 0 := by
  obtain ⟨he, hc⟩ := proposition_12_9 hu hl hp₀ hp₁ hy
  rw [he, hc]
  exact ⟨sub_nonpos.mpr (proposition_3_E_2_ii_prices u hp₀ hprices _),
    sub_nonpos.mpr (proposition_3_E_2_ii_prices u hp₀ hprices _)⟩

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Regional normal and inferior demand

Kreps I, Assumption 12.12, Definition 12.13 and Lemma 12.14, pp. 301–302.
The utility region corresponding to an income region is its image under indirect
utility, separately at each price. Thus the theorem includes income zero and never
requires utility targets below the zero-income utility to have an inverse income.

The definitions compare all projected quantities at strictly ordered parameters.
Under Assumption 12.12 these are exactly the book's function definitions. The main
equivalence also holds for this explicit extension to multivalued correspondences.
Only the selected good, not the entire bundle, must be unique in the singleton bridge.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Marshallian demand projected onto a single good. -/
def MarshallianGood (u : (Fin k → ℝ) → ℝ) (i : Fin k) (p : Fin k → ℝ)
    (y : ℝ) : Set ℝ := (fun x => x i) '' walrasianDemand u p y

/-- Hicksian demand projected onto a single good, with the full price vector explicit. -/
def HicksianQuantity (u : (Fin k → ℝ) → ℝ) (i : Fin k) (p : Fin k → ℝ)
    (v : ℝ) : Set ℝ := (fun x => x i) '' hicksianDemand u p v

/-- **Assumption 12.12:** only the relevant projected quantities must be singleton-valued. -/
def SingleQuantityOn {Price : Type*} (D : Price → ℝ → Set ℝ)
    (P : Set Price) (W : Price → Set ℝ) : Prop :=
  ∀ p ∈ P, ∀ y ∈ W p, ∃ q, D p y = {q}

/-- Compare all quantities at two strictly ordered income or utility arguments in a region. -/
def QuantityOrderedOn {Price : Type*} (R : ℝ → ℝ → Prop) (D : Price → ℝ → Set ℝ)
    (P : Set Price) (W : Price → Set ℝ) : Prop :=
  ∀ p ∈ P, ∀ y ∈ W p, ∀ y' ∈ W p, y < y' →
    ∀ x ∈ D p y, ∀ x' ∈ D p y', R x x'

/-- **Definition 12.13:** regional normal demand, with an explicit correspondence extension. -/
def NormalGoodOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (W : (Fin k → ℝ) → Set ℝ) : Prop :=
  QuantityOrderedOn (· ≤ ·) (MarshallianGood u i) P W

/-- **Definition 12.13:** regional inferior demand. -/
def InferiorGoodOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (W : (Fin k → ℝ) → Set ℝ) : Prop :=
  QuantityOrderedOn (fun x x' => x' ≤ x) (MarshallianGood u i) P W

/-- **Definition 12.13:** regional Hicks-normal demand. -/
def HicksNormalGoodOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (V : (Fin k → ℝ) → Set ℝ) : Prop :=
  QuantityOrderedOn (· ≤ ·) (HicksianQuantity u i) P V

/-- **Definition 12.13:** regional Hicks-inferior demand. -/
def HicksInferiorGoodOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (V : (Fin k → ℝ) → Set ℝ) : Prop :=
  QuantityOrderedOn (fun x x' => x' ≤ x) (HicksianQuantity u i) P V

/-- The precise corresponding utility region in Lemma 12.14, allowing a different income
region at each price. In particular, every included utility is achievable at nonnegative income. -/
def CorrespondingUtilities (u : (Fin k → ℝ) → ℝ)
    (W : (Fin k → ℝ) → Set ℝ) (p : Fin k → ℝ) : Set ℝ :=
  indirectUtility u p '' W p

/-- At matched income and utility, the full projected demand sets agree, including income zero. -/
theorem marshallianGood_eq_hicksianQuantity {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    MarshallianGood u i p y = HicksianQuantity u i p (indirectUtility u p y) := by
  unfold MarshallianGood HicksianQuantity
  rw [equation_3_E_4_right (representsOn_utilityPref _ u) hu hl hp hy]

/-- Projected uniqueness transfers exactly between corresponding income and utility regions. -/
theorem singleQuantityOn_corresponding_iff {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    (P : Set (Fin k → ℝ)) (W : (Fin k → ℝ) → Set ℝ)
    (hp : ∀ p ∈ P, StrictlyPositive p) (hw : ∀ p ∈ P, W p ⊆ Set.Ici 0) :
    SingleQuantityOn (MarshallianGood u i) P W ↔
      SingleQuantityOn (HicksianQuantity u i) P (CorrespondingUtilities u W) := by
  constructor
  · intro hs p hpP v hv
    obtain ⟨y, hy, rfl⟩ := hv
    rw [← marshallianGood_eq_hicksianQuantity hu hl i (hp p hpP) (hw p hpP hy)]
    exact hs p hpP y hy
  · intro hs p hpP y hy
    rw [marshallianGood_eq_hicksianQuantity hu hl i (hp p hpP) (hw p hpP hy)]
    exact hs p hpP _ ⟨y, hy, rfl⟩

/-- A strictly increasing reparameterization transports any pairwise quantity comparison. -/
theorem quantityOrderedOn_image_iff {Price : Type*} (R : ℝ → ℝ → Prop)
    (D H : Price → ℝ → Set ℝ) (P : Set Price) (W : Price → Set ℝ)
    (f : Price → ℝ → ℝ) (hf : ∀ p ∈ P, StrictMonoOn (f p) (W p))
    (hmatch : ∀ p ∈ P, ∀ y ∈ W p, D p y = H p (f p y)) :
    QuantityOrderedOn R D P W ↔ QuantityOrderedOn R H P (fun p => f p '' W p) := by
  constructor
  · intro hd p hp v hv v' hv' hvv x hx x' hx'
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨y', hy', rfl⟩ := hv'
    have hyy : y < y' := (hf p hp).lt_iff_lt hy hy' |>.mp hvv
    rw [← hmatch p hp y hy] at hx
    rw [← hmatch p hp y' hy'] at hx'
    exact hd p hp y hy y' hy' hyy x hx x' hx'
  · intro hh p hp y hy y' hy' hyy x hx x' hx'
    rw [hmatch p hp y hy] at hx
    rw [hmatch p hp y' hy'] at hx'
    exact hh p hp _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ (hf p hp hy hy' hyy) x hx x' hx'

/-- **Lemma 12.14:** both normality and inferiority transfer to the corresponding utility
region under continuous, locally insatiable preferences. Income zero is included. -/
theorem lemma_12_14 {u : (Fin k → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    (P : Set (Fin k → ℝ)) (W : (Fin k → ℝ) → Set ℝ)
    (hp : ∀ p ∈ P, StrictlyPositive p) (hw : ∀ p ∈ P, W p ⊆ Set.Ici 0) :
    (NormalGoodOn u i P W ↔ HicksNormalGoodOn u i P (CorrespondingUtilities u W)) ∧
      (InferiorGoodOn u i P W ↔ HicksInferiorGoodOn u i P (CorrespondingUtilities u W)) := by
  have hf : ∀ p ∈ P, StrictMonoOn (indirectUtility u p) (W p) := by
    intro p hpP y hy y' _ hyy
    exact proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl
      (hp p hpP) (hw p hpP hy) hyy
  have hm : ∀ p ∈ P, ∀ y ∈ W p,
      MarshallianGood u i p y = HicksianQuantity u i p (indirectUtility u p y) := by
    intro p hpP y hy
    exact marshallianGood_eq_hicksianQuantity hu hl i (hp p hpP) (hw p hpP hy)
  exact ⟨quantityOrderedOn_image_iff _ _ _ P W _ hf hm,
    quantityOrderedOn_image_iff _ _ _ P W _ hf hm⟩

/-- Under singleton demand, the correspondence definition is precisely ordinary monotonicity
of the demand function on each income or utility region. -/
theorem quantityOrderedOn_singleton_iff_monotoneOn {Price : Type*}
    (D : Price → ℝ → Set ℝ) (d : Price → ℝ → ℝ) (P : Set Price) (W : Price → Set ℝ)
    (hs : ∀ p ∈ P, ∀ y ∈ W p, D p y = {d p y}) :
    QuantityOrderedOn (· ≤ ·) D P W ↔ ∀ p ∈ P, MonotoneOn (d p) (W p) := by
  constructor
  · intro ho p hp y hy y' hy' hyy
    rcases hyy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ho p hp y hy y' hy' hlt _ (by rw [hs p hp y hy]; rfl)
        _ (by rw [hs p hp y' hy']; rfl)
  · intro hm p hp y hy y' hy' hyy x hx x' hx'
    rw [hs p hp y hy] at hx
    rw [hs p hp y' hy'] at hx'
    rcases hx with rfl
    rcases hx' with rfl
    exact hm p hp hy hy' hyy.le

/-- Under singleton demand, regional inferiority is ordinary antitonicity. -/
theorem quantityOrderedOn_singleton_iff_antitoneOn {Price : Type*}
    (D : Price → ℝ → Set ℝ) (d : Price → ℝ → ℝ) (P : Set Price) (W : Price → Set ℝ)
    (hs : ∀ p ∈ P, ∀ y ∈ W p, D p y = {d p y}) :
    QuantityOrderedOn (fun x x' => x' ≤ x) D P W ↔ ∀ p ∈ P, AntitoneOn (d p) (W p) := by
  constructor
  · intro ho p hp y hy y' hy' hyy
    rcases hyy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ho p hp y hy y' hy' hlt _ (by rw [hs p hp y hy]; rfl)
        _ (by rw [hs p hp y' hy']; rfl)
  · intro hm p hp y hy y' hy' hyy x hx x' hx'
    rw [hs p hp y hy] at hx
    rw [hs p hp y' hy'] at hx'
    rcases hx with rfl
    rcases hx' with rfl
    exact hm p hp hy hy' hyy.le

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signed surplus changes and aggregation

Kreps I, Definition 12.5, equation (12.2), and the aggregation discussions on pp. 295
and 304. Producer surplus integrates from old to new price; consumer surplus reverses
the limits. Countably many multivalued prices do not affect either integral.

The final theorem isolates the countable-exception form of the fundamental theorem of
calculus needed for Corollary 12.4 and Proposition 12.10(d). Its analytic hypotheses
are explicit; `HicksianIntegrals` and `ProducerEnvelope` supply the economic applications.
-/

namespace Kreps.ProducerConsumerSurplus

open MeasureTheory
open scoped Interval

/-- **Definition 12.5:** producer surplus change, with old and new prices in that order. -/
noncomputable def ProducerSurplusChange (supply : ℝ → ℝ) (oldPrice newPrice : ℝ) : ℝ :=
  ∫ t in oldPrice..newPrice, supply t

/-- **Equation (12.2):** consumer surplus change at fixed income. -/
noncomputable def ConsumerSurplusChange (demand : ℝ → ℝ) (oldPrice newPrice : ℝ) : ℝ :=
  ∫ t in newPrice..oldPrice, demand t

/-- Reversing a price change reverses producer surplus. -/
theorem producerSurplusChange_reverse (s : ℝ → ℝ) (a b : ℝ) :
    ProducerSurplusChange s b a = -ProducerSurplusChange s a b :=
  intervalIntegral.integral_symm a b

/-- Reversing a price change reverses consumer surplus. -/
theorem consumerSurplusChange_reverse (d : ℝ → ℝ) (a b : ℝ) :
    ConsumerSurplusChange d b a = -ConsumerSurplusChange d a b :=
  intervalIntegral.integral_symm b a

/-- Producer surplus aggregates over any finite set of firms (p. 295). -/
theorem producerSurplusChange_sum {F : Type*} [Fintype F] (s : F → ℝ → ℝ) (a b : ℝ)
    (hi : ∀ f, IntervalIntegrable (s f) volume a b) :
    ProducerSurplusChange (fun t => ∑ f, s f t) a b =
      ∑ f, ProducerSurplusChange (s f) a b := by
  exact intervalIntegral.integral_finsetSum (fun f _ => hi f)

/-- Consumer surplus aggregates over any finite set of consumers (p. 304). -/
theorem consumerSurplusChange_sum {H : Type*} [Fintype H] (d : H → ℝ → ℝ) (a b : ℝ)
    (hi : ∀ h, IntervalIntegrable (d h) volume b a) :
    ConsumerSurplusChange (fun t => ∑ h, d h t) a b =
      ∑ h, ConsumerSurplusChange (d h) a b := by
  exact intervalIntegral.integral_finsetSum (fun h _ => hi h)

/-- Values at countably many exceptional prices may be arbitrary, even outside the
correspondence, without changing the integral (Kreps I, pp. 294–295 and 298). -/
theorem integral_congr_off_countable {E : Set ℝ} (hc : E.Countable)
    (f g : ℝ → ℝ) (a b : ℝ)
    (heq : ∀ t ∈ Set.uIoc a b, t ∉ E → f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hc.ae_notMem volume] with t ht
  exact fun hi => heq t hi ht

/-- Choices at countably many multivalued prices cannot change the integral. -/
theorem integral_selections_eq (S : ℝ → Set ℝ)
    (hc : {t | ∃ x ∈ S t, ∃ y ∈ S t, x < y}.Countable)
    (f g : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ t ∈ Set.uIoc a b, f t ∈ S t)
    (hg : ∀ t ∈ Set.uIoc a b, g t ∈ S t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hc.ae_notMem volume] with t ht
  intro ht'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ht ⟨f t, hf t ht', g t, hg t ht', hlt⟩
  · exact ht ⟨g t, hg t ht', f t, hf t ht', hgt⟩

/-- Every selection of firm supply gives the same producer surplus. -/
theorem producerSurplusChange_selection_independent {k : ℕ}
    (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) (i : Fin k) (s r : ℝ → ℝ) (a b : ℝ)
    (hs : ∀ t ∈ Set.uIoc a b, s t ∈ OutputSupply Y p i t)
    (hr : ∀ t ∈ Set.uIoc a b, r t ∈ OutputSupply Y p i t) :
    ProducerSurplusChange s a b = ProducerSurplusChange r a b :=
  integral_selections_eq _ (supply_countable_exceptions Y p i) s r a b hs hr

/-- Every selection of Hicksian quantities gives the same compensated-demand integral. -/
theorem hicksian_integral_selection_independent {k : ℕ}
    (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (i : Fin k) (v : ℝ)
    (h g : ℝ → ℝ) (a b : ℝ)
    (hh : ∀ t ∈ Set.uIoc a b, h t ∈ HicksianGood u p i v t)
    (hg : ∀ t ∈ Set.uIoc a b, g t ∈ HicksianGood u p i v t) :
    (∫ t in a..b, h t) = ∫ t in a..b, g t :=
  integral_selections_eq _ (proposition_12_10b u p i v) h g a b hh hg

/-- The analytic FTC step permits countably many exceptional prices, as in pp. 293 and 298.
This is a supporting lemma, not a primitive-assumption proof of either economic result. -/
theorem surplus_integral_of_countable_exceptions (value quantity : ℝ → ℝ) (a b : ℝ)
    {E : Set ℝ} (hc : E.Countable) (hv : ContinuousOn value (Set.uIcc a b))
    (hd : ∀ t ∈ Set.Ioo (min a b) (max a b) \ E, HasDerivAt value (quantity t) t)
    (hi : IntervalIntegrable quantity volume a b) :
    (∫ t in a..b, quantity t) = value b - value a :=
  integral_eq_of_hasDerivAt_off_countable value quantity hc hv hd hi

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hicksian integrals under primitive consumer assumptions

Kreps I, Proposition 12.10(d) and Corollary 12.11, pp. 298–299. A Hicksian selection
is antitone in its own price, so it is continuous except at countably many prices.
At every continuity point, the two expenditure-minimization inequalities give the
derivative by a sandwich argument. This proves the integral identity without
requiring uniqueness of the whole demand bundle or differentiability everywhere.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory Filter Topology

variable {k : ℕ}

/-- Varying one coordinate through positive prices preserves strict positivity. -/
theorem priceLine_positive {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k)
    {t : ℝ} (ht : 0 < t) : StrictlyPositive (PriceLine p i t) := by
  intro j
  by_cases hj : j = i
  · simpa [PriceLine, hj] using ht
  · simpa [PriceLine, hj] using hp j

/-- The expenditure function is continuous along a positive own-price line. -/
theorem expenditure_priceLine_continuousOn (u : (Fin k → ℝ) → ℝ)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) (v : ℝ) :
    ContinuousOn (fun t => expenditure u (PriceLine p i t) v) (Set.Ioi 0) := by
  apply (ConcaveOn.continuousOn (relations_isOpen_strictlyPositive k)
    (proposition_3_E_2_iii u v)).comp
  · unfold PriceLine
    fun_prop
  · intro t ht
    exact priceLine_positive hp i ht

/-- Continuous supporting slopes differentiate a scalar value function. Only local
supporting inequalities are required; no differentiability premise is imposed on the value. -/
theorem hasDerivAt_of_continuous_support {E q : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hS : S ∈ 𝓝 x) (hq : ContinuousAt q x)
    (hs : ∀ s ∈ S, ∀ t ∈ S, E t ≤ E s + (t - s) * q s) : HasDerivAt E (q x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hx : x ∈ S := mem_of_mem_nhds hS
  have hshift : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 x) := by
    simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hq' := Metric.tendsto_nhds.mp (hq.tendsto.comp hshift) c hc
  filter_upwards [hshift.eventually hS, hq'] with h hh hqh
  rw [Real.dist_eq] at hqh
  change |q (x + h) - q x| < c at hqh
  have hu := hs x hx (x + h) hh
  have hl := hs (x + h) hh x hx
  have hab := neg_abs_le (h * (q (x + h) - q x))
  rw [abs_mul] at hab
  have hm := mul_le_mul_of_nonneg_left hqh.le (abs_nonneg h)
  simp only [Real.norm_eq_abs, smul_eq_mul]
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg h]

/-- An arbitrary Hicksian quantity provides the supporting slope of expenditure. -/
theorem hicksian_quantity_support (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) (v : ℝ) {s t q : ℝ} (ht : 0 < t)
    (hq : q ∈ HicksianGood u p i v s) :
    expenditure u (PriceLine p i t) v ≤
      expenditure u (PriceLine p i s) v + (t - s) * q := by
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨hle, heq⟩ := expenditure_le_linear hx (priceLine_positive hp i ht)
  have hd := priceLine_dot_sub p i t s x
  linarith

/-- Every Hicksian quantity selection is antitone on positive own-prices. -/
theorem hicksian_selection_antitone (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ)
    (i : Fin k) (v : ℝ) (h : ℝ → ℝ)
    (hh : ∀ t, 0 < t → h t ∈ HicksianGood u p i v t) :
    AntitoneOn h (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨x, hx, hxeq⟩ := hh a ha
    obtain ⟨y, hy, hyeq⟩ := hh b hb
    rw [← hxeq, ← hyeq]
    exact proposition_12_10a u p i v hlt hx hy

/-- Supporting slopes on a compact real interval integrate to the change in a continuous
value function. The supporting inequalities imply antitonicity and hence integrability. -/
theorem integral_of_support_on_interval (E q : ℝ → ℝ) (a b : ℝ)
    (hc : ContinuousOn E (Set.uIcc a b))
    (hs : ∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b, E t ≤ E s + (t - s) * q s) :
    IntervalIntegrable q volume a b ∧ (∫ t in a..b, q t) = E b - E a := by
  have hm : AntitoneOn q (Set.uIcc a b) := by
    intro s hsa t hta hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h₁ := hs s hsa t hta
      have h₂ := hs t hta s hsa
      nlinarith
  have hi : IntervalIntegrable q volume a b := hm.intervalIntegrable
  refine ⟨hi, surplus_integral_of_countable_exceptions _ q a b
    hm.countable_not_continuousWithinAt hc ?_ hi⟩
  intro t ht
  have hn : Set.uIcc a b ∈ 𝓝 t := Icc_mem_nhds ht.1.1 ht.1.2
  have hq : ContinuousWithinAt q (Set.uIcc a b) t := by
    by_contra hq
    exact ht.2 ⟨⟨ht.1.1.le, ht.1.2.le⟩, hq⟩
  exact hasDerivAt_of_continuous_support hn (hq.continuousAt hn) hs

/-- **Proposition 12.10(d), interval form:** selections are needed only on the price interval.
No existence, smoothness or integrability conclusion is assumed. -/
theorem hicksian_integral_on_interval (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) (v : ℝ) (h : ℝ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ t ∈ Set.uIcc a b, h t ∈ HicksianGood u p i v t) :
    IntervalIntegrable h volume a b ∧
      (∫ t in a..b, h t) = expenditure u (PriceLine p i b) v -
        expenditure u (PriceLine p i a) v := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact (lt_min ha hb).trans_le ht.1
  apply integral_of_support_on_interval _ h a b
    ((expenditure_priceLine_continuousOn u hp i v).mono hsub)
  intro s hs t ht
  exact hicksian_quantity_support u hp i v (hsub ht) (hh s hs)

/-- **Proposition 12.10(d):** every Hicksian selection integrates to the expenditure change.
Existence is provided separately from primitive consumer assumptions below. -/
theorem proposition_12_10d_selection (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) (v : ℝ) (h : ℝ → ℝ)
    (hh : ∀ t, 0 < t → h t ∈ HicksianGood u p i v t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable h volume a b ∧
      (∫ t in a..b, h t) = expenditure u (PriceLine p i b) v -
        expenditure u (PriceLine p i a) v := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact (lt_min ha hb).trans_le ht.1
  have hm := hicksian_selection_antitone u p i v h hh
  have hi : IntervalIntegrable h volume a b := (hm.mono hsub).intervalIntegrable
  refine ⟨hi, surplus_integral_of_countable_exceptions _ h a b
    hm.countable_not_continuousWithinAt
    ((expenditure_priceLine_continuousOn u hp i v).mono hsub) ?_ hi⟩
  intro t ht
  have ht0 : 0 < t := (lt_min ha hb).trans ht.1.1
  have hc : ContinuousWithinAt h (Set.Ioi 0) t := by
    by_contra hn
    exact ht.2 ⟨ht0, hn⟩
  apply hasDerivAt_of_continuous_support (Ioi_mem_nhds ht0)
    (hc.continuousAt (Ioi_mem_nhds ht0))
  intro s hs r hr
  exact hicksian_quantity_support u hp i v hr (hh s hs)

/-- **Proposition 12.10(d), primitive-assumption existence:** continuous utility and an
attainable target yield a selection and the expenditure integral at any positive endpoints. -/
theorem proposition_12_10d {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) (v : ℝ) (hv : ∃ x ∈ nonnegOrthant k, v ≤ u x) :
    ∃ h : ℝ → ℝ, (∀ t, 0 < t → h t ∈ HicksianGood u p i v t) ∧
      ∀ a b, 0 < a → 0 < b → IntervalIntegrable h volume a b ∧
        (∫ t in a..b, h t) = expenditure u (PriceLine p i b) v -
          expenditure u (PriceLine p i a) v := by
  classical
  have he : ∀ t : ℝ, 0 < t → ∃ q, q ∈ HicksianGood u p i v t := by
    intro t ht
    obtain ⟨x, hx⟩ := exercise_3_E_3 hu (priceLine_positive hp i ht) hv
    exact ⟨x i, x, hx, rfl⟩
  let h : ℝ → ℝ := fun t => if ht : 0 < t then (he t ht).choose else 0
  have hh : ∀ t, 0 < t → h t ∈ HicksianGood u p i v t := by
    intro t ht
    simpa [h, ht] using (he t ht).choose_spec
  exact ⟨h, hh, fun _ _ ha hb => proposition_12_10d_selection u hp i v h hh ha hb⟩

/-- **Corollary 12.11 / equations (12.1a,b):** EV integrates Hicksian demand at new
utility, whereas CV uses old utility; both integrals run from new to old price. -/
theorem corollary_12_11 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y) (hnew hold : ℝ → ℝ)
    (hn : ∀ t ∈ Set.uIcc b a,
      hnew t ∈ HicksianGood u p i (indirectUtility u (PriceLine p i b) y) t)
    (ho : ∀ t ∈ Set.uIcc b a,
      hold t ∈ HicksianGood u p i (indirectUtility u (PriceLine p i a) y) t) :
    EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y = ∫ t in b..a, hnew t ∧
      CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y = ∫ t in b..a, hold t := by
  obtain ⟨he, hc⟩ := proposition_12_9 hu hl
    (priceLine_positive hp i ha) (priceLine_positive hp i hb) hy
  rw [he, hc, (hicksian_integral_on_interval u hp i _ hnew hb ha hn).2,
    (hicksian_integral_on_interval u hp i _ hold hb ha ho).2]
  exact ⟨rfl, rfl⟩

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# No income effects and equality of the three welfare measures

Kreps I, pp. 301–302 and Problem 12.5, p. 305. No income effects means that the
projected Hicksian quantity correspondence is constant in the utility target over
the relevant region. Under the book's singleton convention this is precisely
constancy of Hicksian demand for the good. The proof also covers the explicitly
stated correspondence version, arbitrary price-change direction and zero income.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory

variable {k : ℕ}

/-- **Problem 12.5:** projected Hicksian demand is independent of utility on the region. -/
def NoIncomeEffectsOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (V : (Fin k → ℝ) → Set ℝ) : Prop :=
  ∀ p ∈ P, ∀ v ∈ V p, ∀ v' ∈ V p,
    HicksianQuantity u i p v = HicksianQuantity u i p v'

/-- Under no income effects, Marshallian demand equals Hicksian demand at every target
in the region containing the achieved utility. This includes income zero. -/
theorem noIncomeEffects_marshallian_eq {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    {P : Set (Fin k → ℝ)} {V : (Fin k → ℝ) → Set ℝ} (hn : NoIncomeEffectsOn u i P V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (hpP : p ∈ P) {y v : ℝ} (hy : 0 ≤ y)
    (hv : v ∈ V p) (hyV : indirectUtility u p y ∈ V p) :
    MarshallianGood u i p y = HicksianQuantity u i p v :=
  (marshallianGood_eq_hicksianQuantity hu hl i hp hy).trans (hn p hpP _ hyV v hv)

/-- Increasing the own-price coordinate increases the full vector in product order. -/
theorem priceLine_mono (p : Fin k → ℝ) (i : Fin k) : Monotone (PriceLine p i) := by
  intro a b hab j
  by_cases hj : j = i
  · simpa [PriceLine, hj] using hab
  · simp [PriceLine, hj]

/-- At fixed nonnegative income, indirect utility is antitone in a positive own-price. -/
theorem indirectUtility_priceLine_antitone {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {y : ℝ} (hy : 0 ≤ y) :
    AntitoneOn (fun t => indirectUtility u (PriceLine p i t) y) (Set.Ioi 0) := by
  intro a ha b hb hab
  exact proposition_3_D_3_ii_prices hu (priceLine_positive hp i ha)
    (priceLine_positive hp i hb) (priceLine_mono p i hab) hy

/-- Intermediate own-prices give utility between the old and new levels, regardless
of the direction of the price change. -/
theorem indirectUtility_between_endpoint_utilities {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {y a b t : ℝ} (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.uIcc a b) :
    indirectUtility u (PriceLine p i t) y ∈
      Set.uIcc (indirectUtility u (PriceLine p i a) y)
        (indirectUtility u (PriceLine p i b) y) := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) :=
    fun _ h => (lt_min ha hb).trans_le h.1
  exact ((indirectUtility_priceLine_antitone hu hp i hy).mono hsub).mapsTo_uIcc ht

/-- **Problem 12.5:** on precisely the traversed price and utility region, no income
effects imply `ΔCS = EV = CV`. Integrability is derived, not assumed. The demand
selection may be arbitrary; single-valued demand is a special case. -/
theorem problem_12_5 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y)
    (hn : NoIncomeEffectsOn u i (PriceLine p i '' Set.uIcc a b)
      (fun _ => Set.uIcc (indirectUtility u (PriceLine p i a) y)
        (indirectUtility u (PriceLine p i b) y)))
    (d : ℝ → ℝ) (hd : ∀ t ∈ Set.uIcc a b, d t ∈ MarshallianGood u i (PriceLine p i t) y) :
    IntervalIntegrable d volume b a ∧
      ConsumerSurplusChange d a b =
        EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y ∧
      EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y =
        CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y := by
  have hmatch : ∀ v ∈ Set.uIcc (indirectUtility u (PriceLine p i a) y)
      (indirectUtility u (PriceLine p i b) y), ∀ t ∈ Set.uIcc b a,
      d t ∈ HicksianGood u p i v t := by
    intro v hv t ht
    have ht' : t ∈ Set.uIcc a b := by rwa [Set.uIcc_comm]
    have ht0 : 0 < t := (lt_min ha hb).trans_le ht'.1
    have he := noIncomeEffects_marshallian_eq hu hl i hn
      (priceLine_positive hp i ht0) ⟨t, ht', rfl⟩ hy hv
      (indirectUtility_between_endpoint_utilities hu hp i hy ha hb ht')
    change d t ∈ HicksianQuantity u i (PriceLine p i t) v
    rw [← he]
    exact hd t ht'
  have hn' := hmatch _ Set.right_mem_uIcc
  have ho' := hmatch _ Set.left_mem_uIcc
  obtain ⟨he, hc⟩ := corollary_12_11 hu hl hp i ha hb hy d d hn' ho'
  exact ⟨(hicksian_integral_on_interval u hp i _ d hb ha ho').1, he.symm, he.trans hc.symm⟩

/-- Continuous utility supplies an actual Marshallian quantity selection at every positive
own-price, including income zero; no singleton hypothesis is required for existence. -/
theorem exists_marshallianGood_selection {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {y : ℝ} (hy : 0 ≤ y) :
    ∃ d : ℝ → ℝ, ∀ t, 0 < t → d t ∈ MarshallianGood u i (PriceLine p i t) y := by
  classical
  have he : ∀ t : ℝ, 0 < t → ∃ q, q ∈ MarshallianGood u i (PriceLine p i t) y := by
    intro t ht
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu (priceLine_positive hp i ht) hy
    exact ⟨x i, x, hx, rfl⟩
  let d : ℝ → ℝ := fun t => if ht : 0 < t then (he t ht).choose else 0
  refine ⟨d, ?_⟩
  intro t ht
  simpa [d, ht] using (he t ht).choose_spec

/-- **Problem 12.5, primitive-assumption existence:** a demand selection and all three
coincident welfare measures exist under the regional no-income-effect condition. -/
theorem problem_12_5_exists {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y)
    (hn : NoIncomeEffectsOn u i (PriceLine p i '' Set.uIcc a b)
      (fun _ => Set.uIcc (indirectUtility u (PriceLine p i a) y)
        (indirectUtility u (PriceLine p i b) y))) :
    ∃ d : ℝ → ℝ, (∀ t, 0 < t → d t ∈ MarshallianGood u i (PriceLine p i t) y) ∧
      IntervalIntegrable d volume b a ∧
      ConsumerSurplusChange d a b =
        EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y ∧
      EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y =
        CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y := by
  obtain ⟨d, hd⟩ := exists_marshallianGood_selection hu hp i hy
  exact ⟨d, hd, problem_12_5 hu hl hp i ha hb hy hn d
    (fun t ht => hd t ((lt_min ha hb).trans_le ht.1))⟩

/-- A singleton quantity function is constant exactly when it is both monotone and
antitone on the region, as described immediately after Definition 12.13. -/
theorem normal_and_inferior_iff_constant (d : ℝ → ℝ) (W : Set ℝ) :
    MonotoneOn d W ∧ AntitoneOn d W ↔ ∀ x ∈ W, ∀ y ∈ W, d x = d y := by
  constructor
  · rintro ⟨hm, ha⟩ x hx y hy
    rcases le_total x y with h | h
    · exact le_antisymm (hm hx hy h) (ha hx hy h)
    · exact le_antisymm (ha hy hx h) (hm hy hx h)
  · intro hc
    constructor
    · intro x hx y hy _
      exact (hc x hx y hy).le
    · intro x hx y hy _
      exact (hc y hy x hx).le

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuity of a uniquely determined quantity

Kreps I, Proposition 12.10(c), p. 298. Only the quantity of the varying-price good
must be unique. Other coordinates may have many optimizers. Compact local bounds
and closed graphs supply upper hemicontinuity, and a continuous coordinate map
then gives continuity of any selected quantity at the reference price.

The compact-bound and closed-graph arguments follow the existing Chapter 10
`DemandContinuity` development at commit `1ebcd70`, specialized here to an arbitrary
weakly attainable fixed target. No extra chapter package is required.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory Filter Topology

variable {k : ℕ}

/-- Upper hemicontinuity and a unique projected value imply continuity of every local
projected selection. The complete optimizer need not be unique. -/
theorem projected_selection_continuousAt {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] {A : P → Set X} {p : P} (hA : UpperHemicontinuousAt A p)
    (g : X → ℝ) (hg : Continuous g) (q : P → ℝ)
    (hs : g '' A p = {q p}) (hq : ∀ᶠ t in 𝓝 p, q t ∈ g '' A t) :
    ContinuousAt q p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ho : IsOpen (g ⁻¹' Metric.ball (q p) ε) := Metric.isOpen_ball.preimage hg
  have hb : A p ⊆ g ⁻¹' Metric.ball (q p) ε := by
    intro x hx
    have he : g x = q p := Set.mem_singleton_iff.mp (hs ▸ ⟨x, hx, rfl⟩)
    simpa [he] using hε
  filter_upwards [hA.forall_isOpen _ ho hb, hq] with t ht hqt
  obtain ⟨x, hx, heq⟩ := hqt
  rw [← heq]
  exact ht hx

/-- The fixed-target Hicksian correspondence has a closed graph along an own-price line. -/
theorem hicksian_priceLine_sequentialUpper {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (p : Fin k → ℝ) (i : Fin k) (v : ℝ) :
    ConsumerDemand.SequentialUpper (fun t => hicksianDemand u (PriceLine p i t) v) := by
  intro t x t₀ x₀ ht hx hm
  have hclosed := isClosed_empConstraintSet hu v
  have hx₀ : x₀ ∈ empConstraintSet u v :=
    hclosed.mem_of_tendsto hx (Eventually.of_forall fun n => (hm n).1)
  refine ⟨hx₀, ?_⟩
  intro z hz
  have hc : Continuous (fun q : ℝ × (Fin k → ℝ) => PriceLine p i q.1 ⬝ᵥ q.2) := by
    unfold PriceLine dotProduct
    fun_prop
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp (ht.prodMk_nhds hx))
    (hc.continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds))
    (Eventually.of_forall fun n => (hm n).2 z hz)

/-- Positive prices and a feasible target give a compact container for all nearby Hicksian
minimizers, without convex preferences or uniqueness of any coordinate. -/
theorem hicksian_priceLine_local_bound (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) (v : ℝ)
    (hv : ∃ z ∈ nonnegOrthant k, v ≤ u z) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : Set (Fin k → ℝ), IsCompact K ∧
      ∀ᶠ t in 𝓝 t₀, hicksianDemand u (PriceLine p i t) v ⊆ K := by
  obtain ⟨z, hz, hvz⟩ := hv
  let r := PriceLine p i t₀
  have hr := priceLine_positive hp i ht₀
  refine ⟨budgetSet r (4 * (r ⬝ᵥ z)), isCompact_budgetSet hr _, ?_⟩
  have hprices : ∀ᶠ t in 𝓝 t₀, ∀ j,
      r j / 2 ≤ PriceLine p i t j ∧ PriceLine p i t j ≤ 2 * r j := by
    rw [eventually_all]
    intro j
    have hc : Continuous (fun t => PriceLine p i t j) := by unfold PriceLine; fun_prop
    have hlo := hc.continuousAt.eventually
      (eventually_gt_nhds (show r j / 2 < PriceLine p i t₀ j by dsimp [r]; linarith [hr j]))
    have hhi := hc.continuousAt.eventually
      (eventually_lt_nhds (show PriceLine p i t₀ j < 2 * r j by dsimp [r]; linarith [hr j]))
    filter_upwards [hlo, hhi] with t htlo hthi
    exact ⟨htlo.le, hthi.le⟩
  filter_upwards [hprices] with t ht
  intro x hx
  have hmin := hx.2 z ⟨hz, hvz⟩
  have hlo : r ⬝ᵥ x ≤ 2 * (PriceLine p i t ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [(ht j).1, hx.1.1 j]
  have hhi : PriceLine p i t ⬝ᵥ z ≤ 2 * (r ⬝ᵥ z) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [(ht j).2, hz j]
  exact ⟨hx.1.1, by linarith⟩

/-- The primitive fixed-target consumer problem is upper hemicontinuous in own-price. -/
theorem hicksian_priceLine_upperHemicontinuousAt {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) (v : ℝ) (hv : ∃ z ∈ nonnegOrthant k, v ≤ u z)
    {t : ℝ} (ht : 0 < t) :
    UpperHemicontinuousAt (fun s => hicksianDemand u (PriceLine p i s) v) t := by
  obtain ⟨K, hK, hb⟩ := hicksian_priceLine_local_bound u hp i v hv ht
  exact ConsumerDemand.sequentialUpper_upperHemicontinuousAt
    (hicksian_priceLine_sequentialUpper hu p i v) hK.isSeqCompact hb

/-- **Proposition 12.10(c):** a singleton quantity of one good differentiates expenditure
in that good's price, even when the remaining coordinates are not uniquely determined. -/
theorem proposition_12_10c {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) (v : ℝ) {t q : ℝ} (ht : 0 < t)
    (hs : HicksianGood u p i v t = {q}) :
    HasDerivAt (fun s => expenditure u (PriceLine p i s) v) q t := by
  have hq : q ∈ HicksianGood u p i v t := by rw [hs]; rfl
  obtain ⟨x, hx, _⟩ := hq
  have hv : ∃ z ∈ nonnegOrthant k, v ≤ u z := ⟨x, hx.1⟩
  obtain ⟨h, hh, _⟩ := proposition_12_10d hu hp i v hv
  have he : h t = q := Set.mem_singleton_iff.mp (hs ▸ hh t ht)
  have hc : ContinuousAt h t := by
    apply projected_selection_continuousAt
      (hicksian_priceLine_upperHemicontinuousAt hu hp i v hv ht) (fun x => x i)
      (continuous_apply i) h
    · change HicksianGood u p i v t = {h t}
      rw [he, hs]
    · filter_upwards [Ioi_mem_nhds ht] with s hst
      exact hh s hst
  rw [← he]
  apply hasDerivAt_of_continuous_support (Ioi_mem_nhds ht) hc
  intro s hs' r hr
  exact hicksian_quantity_support u hp i v hr (hh s hs')

/-- The ambient-vector and nonnegative-subtype consumer problems have identical maximizers. -/
theorem walrasian_subtype_mem_iff (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y)
    (x : ConsumerDemand.NonnegativeOrthant k) :
    x ∈ ConsumerDemand.MarshallianDemand (fun z => u z.val) ⟨p, hp⟩ ⟨y, hy⟩ ↔
      x.val ∈ walrasianDemand u p y := by
  constructor
  · intro hx
    refine ⟨⟨x.property, hx.1⟩, ?_⟩
    intro z hz
    exact hx.2 ⟨z, hz.1⟩ hz.2
  · intro hx
    refine ⟨hx.1.2, ?_⟩
    intro z hz
    exact hx.2 z.val ⟨z.property, hz⟩

/-- Projected quantities are unchanged by the ambient/subtype bridge. -/
theorem marshallianGood_eq_subtype_image (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    MarshallianGood u i p y = (fun x : ConsumerDemand.NonnegativeOrthant k => x.val i) ''
      ConsumerDemand.MarshallianDemand (fun z => u z.val) ⟨p, hp⟩ ⟨y, hy⟩ := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1.1⟩, (walrasian_subtype_mem_iff u hp hy _).mpr hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, (walrasian_subtype_mem_iff u hp hy x).mp hx, rfl⟩

/-- Singleton demand for the relevant good is continuous on the price interval, including
zero income. No uniqueness of the other consumption coordinates is needed. -/
theorem marshallian_quantity_continuousOn {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y)
    (d : ℝ → ℝ) (hs : ∀ t ∈ Set.uIcc a b,
      MarshallianGood u i (PriceLine p i t) y = {d t}) : ContinuousOn d (Set.uIcc a b) := by
  have hu' : Continuous (fun x : ConsumerDemand.NonnegativeOrthant k => u x.val) := by
    exact (continuousOn_iff_continuous_domRestrict.mp hu).comp
      (continuous_subtype_val.subtype_mk fun x => x.property)
  let θ : Set.uIcc a b → ConsumerDemand.PriceIncome k := fun t =>
    (⟨PriceLine p i t.val, priceLine_positive hp i ((lt_min ha hb).trans_le t.property.1)⟩,
      ⟨y, hy⟩)
  have hθ : Continuous θ := by
    unfold θ PriceLine
    fun_prop
  let A := fun t : Set.uIcc a b =>
    ConsumerDemand.MarshallianDemand (fun x => u x.val) (θ t).1 (θ t).2
  have hA : ∀ t, UpperHemicontinuousAt A t := fun t =>
    (ConsumerDemand.marshallianDemand_upperHemicontinuous hu' (θ t)).comp hθ.continuousAt
  have hsingle : ∀ t : Set.uIcc a b,
      (fun x : ConsumerDemand.NonnegativeOrthant k => x.val i) '' A t = {d t.val} := by
    intro t
    rw [← marshallianGood_eq_subtype_image u i (θ t).1.property hy]
    exact hs t.val t.property
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro t
  apply projected_selection_continuousAt (hA t)
    (fun x : ConsumerDemand.NonnegativeOrthant k => x.val i)
    ((continuous_apply i).comp continuous_subtype_val)
    (fun s : Set.uIcc a b => d s.val) (hsingle t)
  exact Eventually.of_forall fun s => by rw [hsingle s]; rfl

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Producer envelopes and profit changes

Kreps I, Assumption 12.1, Proposition 12.3, Corollaries 12.4 and 12.6, and Problem
12.1, pp. 290–295 and 304. The production set may be unbounded and nonconvex.
Closedness, nonemptiness and the exact Chapter 9 recession condition supply
attainment, local compact bounds and continuous profit. Only the projected output
quantity is required to be unique in the envelope theorem.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory Filter Topology

variable {k : ℕ}

/-- **Assumption 12.1:** closed nonempty production with Kreps's recession property. -/
def ProductionAssumptions (Y : Set (Fin k → ℝ)) : Prop :=
  IsClosed Y ∧ Y.Nonempty ∧ Production.RecessionProperty Y

/-- The Chapter 12 maximizer correspondence is exactly the reused Chapter 9 definition. -/
theorem profitSupply_eq_supply (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    ProfitSupply Y p = Production.supply Y p := rfl

/-- Under Assumption 12.1 there is an actual output selection at every positive own-price. -/
theorem exists_outputSupply_selection {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) :
    ∃ s : ℝ → ℝ, ∀ t, 0 < t → s t ∈ OutputSupply Y p i t := by
  classical
  have he : ∀ t : ℝ, 0 < t → ∃ q, q ∈ OutputSupply Y p i t := by
    intro t ht
    obtain ⟨z, hz⟩ := (Production.proposition_9_7 hY.1 hY.2.1).mpr hY.2.2
      (PriceLine p i t) (priceLine_positive hp i ht)
    exact ⟨z i, z, hz, rfl⟩
  let s : ℝ → ℝ := fun t => if ht : 0 < t then (he t ht).choose else 0
  exact ⟨s, fun t ht => by simpa [s, ht] using (he t ht).choose_spec⟩

/-- **Countability observation, p. 293:** actual singleton output supply exists away
from a countable exceptional set; nonemptiness follows from Assumption 12.1. -/
theorem supply_singleton_off_countable {Y : Set (Fin k → ℝ)}
    (hY : ProductionAssumptions Y) {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t, 0 < t → t ∉ E → ∃ q, OutputSupply Y p i t = {q} := by
  obtain ⟨s, hs⟩ := exists_outputSupply_selection hY hp i
  refine ⟨{t | ∃ a ∈ OutputSupply Y p i t, ∃ b ∈ OutputSupply Y p i t, a < b},
    supply_countable_exceptions Y p i, ?_⟩
  intro t ht hE
  refine ⟨s t, ?_⟩
  ext q
  constructor
  · intro hq
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hE ⟨q, hq, s t, hs t ht, hlt⟩
    · exact hE ⟨s t, hs t ht, q, hq, hgt⟩
  · rintro rfl
    exact hs t ht

/-- The primitive production assumptions imply continuous profit along positive own-prices. -/
theorem profit_priceLine_continuousOn {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) :
    ContinuousOn (fun t => Production.profit Y (PriceLine p i t)) (Set.Ioi 0) := by
  apply (Production.profit_continuousOn_of_finite hY.2.1
    (Production.finitePositiveProfit_of_recession hY.2.2)).comp
  · unfold PriceLine
    fun_prop
  · intro t ht
    exact priceLine_positive hp i ht

/-- Output quantities are subgradients of the one-price profit function. -/
theorem profit_priceLine_subgradient {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {s t q : ℝ} (ht : 0 < t)
    (hq : q ∈ OutputSupply Y p i s) :
    Production.profit Y (PriceLine p i s) + (t - s) * q ≤
      Production.profit Y (PriceLine p i t) := by
  obtain ⟨z, hz, rfl⟩ := hq
  have he := Production.profit_eq_of_mem_supply hz
  have ht' := Production.finitePositiveProfit_of_recession hY.2.2
    (PriceLine p i t) (priceLine_positive hp i ht)
  have hle : PriceLine p i t ⬝ᵥ z ≤ Production.profit Y (PriceLine p i t) :=
    le_csSup ht' ⟨z, hz.1, rfl⟩
  have hd := priceLine_dot_sub p i t s z
  linarith

/-- Closed production has a closed graph of optimal plans along an own-price line. -/
theorem supply_priceLine_sequentialUpper {Y : Set (Fin k → ℝ)} (hY : IsClosed Y)
    (p : Fin k → ℝ) (i : Fin k) :
    ConsumerDemand.SequentialUpper (fun t => ProfitSupply Y (PriceLine p i t)) := by
  intro t z t₀ z₀ ht hz hm
  refine ⟨hY.mem_of_tendsto hz (Eventually.of_forall fun n => (hm n).1), ?_⟩
  intro w hw
  have hc : Continuous (fun q : ℝ × (Fin k → ℝ) => PriceLine p i q.1 ⬝ᵥ q.2) := by
    unfold PriceLine dotProduct
    fun_prop
  exact le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds))
    (hc.continuousAt.tendsto.comp (ht.prodMk_nhds hz))
    (Eventually.of_forall fun n => (hm n).2 w hw)

/-- Recession supplies the local compact bound needed for upper hemicontinuity of supply. -/
theorem supply_priceLine_upperHemicontinuousAt {Y : Set (Fin k → ℝ)}
    (hY : ProductionAssumptions Y) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {t : ℝ} (ht : 0 < t) :
    UpperHemicontinuousAt (fun s => ProfitSupply Y (PriceLine p i s)) t := by
  obtain ⟨z₀, hz₀⟩ := hY.2.1
  obtain ⟨R, hR⟩ := Production.locally_bounded_profit_upper_sections
    (Production.finitePositiveProfit_of_recession hY.2.2) hz₀ (priceLine_positive hp i ht)
  have hc : Continuous (PriceLine p i) := by unfold PriceLine; fun_prop
  have hb : ∀ᶠ s in 𝓝 t, ProfitSupply Y (PriceLine p i s) ⊆ Metric.closedBall 0 R := by
    filter_upwards [hc.continuousAt.tendsto.eventually hR] with s hs
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs z ⟨hz.1, hz.2 z₀ hz₀⟩
  exact ConsumerDemand.sequentialUpper_upperHemicontinuousAt
    (supply_priceLine_sequentialUpper hY.1 p i) (isCompact_closedBall _ _).isSeqCompact hb

/-- **Proposition 12.3:** a unique output quantity gives its one-price profit derivative. -/
theorem proposition_12_3 {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {t q : ℝ} (ht : 0 < t)
    (hs : OutputSupply Y p i t = {q}) :
    HasDerivAt (fun s => Production.profit Y (PriceLine p i s)) q t := by
  obtain ⟨s, hsel⟩ := exists_outputSupply_selection hY hp i
  have he : s t = q := Set.mem_singleton_iff.mp (hs ▸ hsel t ht)
  have hc : ContinuousAt s t := by
    apply projected_selection_continuousAt
      (supply_priceLine_upperHemicontinuousAt hY hp i ht) (fun z => z i)
      (continuous_apply i) s
    · change OutputSupply Y p i t = {s t}
      rw [he, hs]
    · filter_upwards [Ioi_mem_nhds ht] with r hr
      exact hsel r hr
  have hd : HasDerivAt (fun r => -Production.profit Y (PriceLine p i r)) (-s t) t := by
    apply hasDerivAt_of_continuous_support (Ioi_mem_nhds ht) hc.neg
    intro r hr w hw
    have h := profit_priceLine_subgradient hY hp i hw (hsel r hr)
    simp only [Pi.neg_apply]
    linarith
  simpa only [Pi.neg_def, neg_neg, he] using hd.neg

/-- **Corollary 12.4:** every output selection integrates to the exact profit change;
integrability follows from the supporting inequalities, not a smoothness assumption. -/
theorem corollary_12_4 {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (s : ℝ → ℝ)
    (hs : ∀ t ∈ Set.uIcc a b, s t ∈ OutputSupply Y p i t) :
    IntervalIntegrable s volume a b ∧
      ProducerSurplusChange s a b =
        Production.profit Y (PriceLine p i b) - Production.profit Y (PriceLine p i a) := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) :=
    fun _ ht => (lt_min ha hb).trans_le ht.1
  have hc := ((profit_priceLine_continuousOn hY hp i).mono hsub).neg
  have hsupport : ∀ r ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b,
      -Production.profit Y (PriceLine p i t) ≤
        -Production.profit Y (PriceLine p i r) + (t - r) * (-s r) := by
    intro r hr t ht
    have h := profit_priceLine_subgradient hY hp i (hsub ht) (hs r hr)
    linarith
  obtain ⟨hi, he⟩ := integral_of_support_on_interval _ (fun t => -s t) a b hc hsupport
  refine ⟨by simpa only [Pi.neg_def, neg_neg] using hi.neg, ?_⟩
  rw [intervalIntegral.integral_neg] at he
  simp only [Pi.neg_apply] at he
  change (∫ t in a..b, s t) = _
  linarith

/-- **Corollary 12.6:** aggregate producer surplus equals the sum of firms' profit changes. -/
theorem corollary_12_6 {F : Type*} [Fintype F] (Y : F → Set (Fin k → ℝ))
    (hY : ∀ f, ProductionAssumptions (Y f)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : F → ℝ → ℝ)
    (hs : ∀ f, ∀ t ∈ Set.uIcc a b, s f t ∈ OutputSupply (Y f) p i t) :
    ProducerSurplusChange (fun t => ∑ f, s f t) a b =
      ∑ f, (Production.profit (Y f) (PriceLine p i b) -
        Production.profit (Y f) (PriceLine p i a)) := by
  have hi := fun f => corollary_12_4 (hY f) hp i ha hb (s f) (hs f)
  rw [producerSurplusChange_sum s a b (fun f => (hi f).1)]
  exact Finset.sum_congr rfl fun f _ => (hi f).2

/-- Every optimal quantity equals a one-price profit derivative whenever that derivative exists. -/
theorem outputSupply_eq_derivative {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {t d q : ℝ} (ht : 0 < t)
    (hd : HasDerivAt (fun s => Production.profit Y (PriceLine p i s)) d t)
    (hq : q ∈ OutputSupply Y p i t) : q = d := by
  let π := fun s => Production.profit Y (PriceLine p i s)
  have hm : IsLocalMin (fun s => π s - (π t + (s - t) * q)) t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have h := profit_priceLine_subgradient hY hp i hs hq
    dsimp [π]
    linarith
  have hder := hd.sub ((hasDerivAt_const t (π t)).add
    (((hasDerivAt_id t).sub_const t).mul_const q))
  have hz := hm.hasDerivAt_eq_zero hder
  linarith

/-- **Problem 12.1:** differentiable one-price profit has exactly one optimal quantity,
and that quantity is its derivative. Existence follows from Assumption 12.1. -/
theorem problem_12_1 {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {t d : ℝ} (ht : 0 < t)
    (hd : HasDerivAt (fun s => Production.profit Y (PriceLine p i s)) d t) :
    OutputSupply Y p i t = {d} := by
  obtain ⟨s, hs⟩ := exists_outputSupply_selection hY hp i
  have he := outputSupply_eq_derivative hY hp i ht hd (hs t ht)
  ext q
  constructor
  · intro hq
    exact outputSupply_eq_derivative hY hp i ht hd hq
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    rw [hq, ← he]
    exact hs t ht

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The four geometries of Figure 12.2

Kreps I, pp. 291–292. Explicit two-good technologies realize the figure's smooth
rising supply, filled-in flat face, constant output at a kink, and discrete supply
across a nonconvex gap. These are concrete realizations of the schematic figure;
the source supplies no numerical formulas. Each technology satisfies Assumption 12.1.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- A production graph with output `q` and input requirement `C q`, restricted to `Q`. -/
def CostTechnology (C : ℝ → ℝ) (Q : Set ℝ) : Set (Fin 2 → ℝ) :=
  {z | z 0 ∈ Q ∧ z 1 = -C (z 0)}

/-- The netput plan associated with output `q`. -/
def CostPlan (C : ℝ → ℝ) (q : ℝ) : Fin 2 → ℝ := ![q, -C q]

/-- The two-good price line holds the input price at one. -/
theorem priceLine_two_goods (p : ℝ) : PriceLine ![1, 1] 0 p = ![p, 1] := by
  ext i
  fin_cases i <;> simp [PriceLine]

/-- Profit on a cost graph is the usual scalar revenue-minus-cost expression. -/
theorem costTechnology_profit {C : ℝ → ℝ} {Q : Set ℝ} {z : Fin 2 → ℝ}
    (hz : z ∈ CostTechnology C Q) (p : ℝ) :
    PriceLine ![1, 1] 0 p ⬝ᵥ z = p * z 0 - C (z 0) := by
  rw [priceLine_two_goods]
  simp [dotProduct, Fin.sum_univ_two, hz.2, sub_eq_add_neg]

/-- Output supply is precisely the set of scalar profit maximizers on the output domain. -/
theorem cost_output_mem_iff (C : ℝ → ℝ) (Q : Set ℝ) (p q : ℝ) :
    q ∈ OutputSupply (CostTechnology C Q) ![1, 1] 0 p ↔
      q ∈ Q ∧ ∀ r ∈ Q, p * r - C r ≤ p * q - C q := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨hz.1.1, ?_⟩
    intro r hr
    have hmem : CostPlan C r ∈ CostTechnology C Q := by
      exact ⟨hr, rfl⟩
    have h := hz.2 (CostPlan C r) hmem
    rwa [costTechnology_profit hmem p, costTechnology_profit hz.1 p] at h
  · rintro ⟨hq, hmax⟩
    refine ⟨CostPlan C q, ⟨⟨hq, rfl⟩, ?_⟩, rfl⟩
    intro z hz
    rw [costTechnology_profit hz p, costTechnology_profit (show
      CostPlan C q ∈ CostTechnology C Q from ⟨hq, rfl⟩) p]
    exact hmax (z 0) hz.1

/-- A closed output domain and continuous cost give a closed technology. -/
theorem costTechnology_isClosed {C : ℝ → ℝ} (hC : Continuous C) {Q : Set ℝ}
    (hQ : IsClosed Q) : IsClosed (CostTechnology C Q) :=
  (hQ.preimage (continuous_apply 0)).inter
    (isClosed_eq (continuous_apply 1) ((hC.comp (continuous_apply 0)).neg))

/-- The cost graph is the image of its output parameterization. -/
theorem costTechnology_eq_image (C : ℝ → ℝ) (Q : Set ℝ) :
    CostTechnology C Q = CostPlan C '' Q := by
  ext z
  constructor
  · intro hz
    refine ⟨z 0, hz.1, ?_⟩
    ext i
    fin_cases i <;> simp [CostPlan, hz.2]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, rfl⟩

/-- Every continuous cost graph on a nonempty compact output domain meets Assumption 12.1. -/
theorem compact_costTechnology_assumptions {C : ℝ → ℝ} (hC : Continuous C)
    {Q : Set ℝ} (hQ : IsCompact Q) (hne : Q.Nonempty) :
    ProductionAssumptions (CostTechnology C Q) := by
  have hc : Continuous (CostPlan C) := by unfold CostPlan; fun_prop
  have hK : IsCompact (CostTechnology C Q) := by
    rw [costTechnology_eq_image]
    exact hQ.image hc
  have hne' : (CostTechnology C Q).Nonempty := by
    rw [costTechnology_eq_image]
    exact hne.image _
  exact ⟨hK.isClosed, hne', Production.recession_of_compact_generator hK
    (fun z hz => ⟨z, hz, le_rfl⟩)⟩

/-- The smooth quadratic-cost technology used for region 1 of Figure 12.2. -/
def SmoothTechnology : Set (Fin 2 → ℝ) := CostTechnology (fun q => q ^ 2 / 2) (Set.Ici 0)

/-- The unbounded smooth technology still satisfies the source recession condition. -/
theorem smoothTechnology_assumptions : ProductionAssumptions SmoothTechnology := by
  refine ⟨costTechnology_isClosed (by fun_prop) isClosed_Ici,
    ⟨CostPlan (fun q => q ^ 2 / 2) 0, by
    exact ⟨by simp [CostPlan], rfl⟩⟩, Production.recession_of_finitePositiveProfit ?_⟩
  intro p hp
  let c := p 0 / p 1
  have hc : p 1 * c = p 0 := mul_div_cancel₀ _ (hp 1).ne'
  refine ⟨p 1 * c ^ 2 / 2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : z 1 = -(z 0 ^ 2 / 2) := hz.2
  simp only [dotProduct, Fin.sum_univ_two, hz1]
  rw [← hc]
  nlinarith [mul_nonneg (hp 1).le (sq_nonneg (z 0 - c))]

/-- **Figure 12.2, region 1:** smooth strictly convex cost gives the rising supply `q = p`. -/
theorem figure_12_2_smooth {p : ℝ} (hp : 0 < p) :
    OutputSupply SmoothTechnology ![1, 1] 0 p = {p} := by
  ext q
  rw [Set.mem_singleton_iff, SmoothTechnology, cost_output_mem_iff]
  constructor
  · intro h
    have hm := h.2 p hp.le
    nlinarith [sq_nonneg (q - p)]
  · intro he
    subst q
    refine ⟨hp.le, fun r _ => ?_⟩
    nlinarith [sq_nonneg (r - p)]

/-- The flat-faced technology used for region 2 of Figure 12.2. -/
def FlatTechnology : Set (Fin 2 → ℝ) := CostTechnology id (Set.Icc 0 1)

/-- The flat face satisfies all production assumptions. -/
theorem flatTechnology_assumptions : ProductionAssumptions FlatTechnology :=
  compact_costTechnology_assumptions continuous_id isCompact_Icc ⟨0, by norm_num⟩

/-- **Figure 12.2, region 2:** all intermediate outputs fill the flat supply segment. -/
theorem figure_12_2_flat : OutputSupply FlatTechnology ![1, 1] 0 1 = Set.Icc 0 1 := by
  ext q
  rw [FlatTechnology, cost_output_mem_iff]
  simp

/-- A bounded technology with a genuine kink at output one. -/
def KinkTechnology : Set (Fin 2 → ℝ) :=
  CostTechnology (fun q => max q (2 * q - 1)) (Set.Icc 0 2)

/-- The kink technology satisfies all production assumptions. -/
theorem kinkTechnology_assumptions : ProductionAssumptions KinkTechnology :=
  compact_costTechnology_assumptions (by fun_prop) isCompact_Icc ⟨0, by norm_num⟩

/-- **Figure 12.2, region 3:** a range of prices has exactly the same output at the kink. -/
theorem figure_12_2_kink {p : ℝ} (hp : p ∈ Set.Ioo 1 2) :
    OutputSupply KinkTechnology ![1, 1] 0 p = {1} := by
  ext q
  rw [Set.mem_singleton_iff, KinkTechnology, cost_output_mem_iff]
  have hm : max (1 : ℝ) (2 * 1 - 1) = 1 := by norm_num
  constructor
  · intro h
    have ho := h.2 1 (by norm_num)
    rw [hm] at ho
    rcases le_total q 1 with hq | hq
    · rw [max_eq_left (by linarith)] at ho
      nlinarith [hp.1]
    · rw [max_eq_right (by linarith)] at ho
      nlinarith [hp.2]
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    intro r _
    rw [hm]
    rcases le_total r 1 with hr | hr
    · rw [max_eq_left (by linarith)]
      nlinarith [hp.1]
    · rw [max_eq_right (by linarith)]
      nlinarith [hp.2]

/-- A two-plan nonconvex technology realizing the gap between regions 3 and 4. -/
def GapTechnology : Set (Fin 2 → ℝ) := CostTechnology id {0, 2}

/-- The discrete technology is compact and meets all production assumptions. -/
theorem gapTechnology_assumptions : ProductionAssumptions GapTechnology :=
  compact_costTechnology_assumptions continuous_id (Set.toFinite _).isCompact ⟨0, by simp⟩

/-- **Figure 12.2, gap 3–4:** only the two endpoints, not the intervening quantities,
are supplied. -/
theorem figure_12_2_gap : OutputSupply GapTechnology ![1, 1] 0 1 = {0, 2} := by
  ext q
  rw [GapTechnology, cost_output_mem_iff]
  simp

/-- The middle of the nonconvex gap is genuinely missing from supply. -/
theorem figure_12_2_gap_missing : (1 : ℝ) ∉ OutputSupply GapTechnology ![1, 1] 0 1 := by
  rw [figure_12_2_gap]
  norm_num

/-- **Figure 12.2(c):** crossed supply quantities at strictly ordered prices are impossible. -/
theorem figure_12_2_crossing_impossible {Y : Set (Fin k → ℝ)} (p : Fin k → ℝ) (i : Fin k)
    {a b x y : ℝ} (hab : a < b) (hx : x ∈ OutputSupply Y p i a)
    (hy : y ∈ OutputSupply Y p i b) : ¬ y < x := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact not_lt.mpr (proposition_12_2_firm p i hab hz hw)

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fixed versus changing factor prices

Kreps I, the warning on pp. 295–296. Output `q` requires `q` units of one factor
and `q²/2` units of a numeraire input. Conditional profit is `(p-r)q-q²/2`.
At fixed factor price `r=1`, notional supply is `p-1`. With an upstream factor
market clearing at `r=q`, empirical supply is `p/2`. Their areas differ, and
the joint-price profit change is a third quantity. This makes the warning's
"all other prices fixed" proviso explicit instead of equating different experiments.

The final theorem gives elementary signed-area values for the schematic Figure 12.1;
its numerical linear curves are illustrative, not numbers printed in the figure.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory

/-- One output, a variable-price factor, and a quadratic numeraire input requirement. -/
def FactorTechnology : Set (Fin 3 → ℝ) :=
  {z | 0 ≤ z 0 ∧ z 1 = -z 0 ∧ z 2 = -(z 0 ^ 2 / 2)}

/-- The production plan for output `q`. -/
noncomputable def FactorPlan (q : ℝ) : Fin 3 → ℝ := ![q, -q, -(q ^ 2 / 2)]

/-- The literal factor-market technology satisfies the source production assumptions. -/
theorem factorTechnology_assumptions : ProductionAssumptions FactorTechnology := by
  refine ⟨?_, ⟨FactorPlan 0, by norm_num [FactorPlan, FactorTechnology]⟩,
    Production.recession_of_finitePositiveProfit ?_⟩
  · exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_eq (continuous_apply 1) (by fun_prop)).inter
        (isClosed_eq (continuous_apply 2) (by fun_prop)))
  · intro p hp
    let c := (p 0 - p 1) / p 2
    have hc : p 2 * c = p 0 - p 1 := mul_div_cancel₀ _ (hp 2).ne'
    refine ⟨p 2 * c ^ 2 / 2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have heq : p ⬝ᵥ z = (p 0 - p 1) * z 0 - p 2 * z 0 ^ 2 / 2 := by
      simp [dotProduct, Fin.sum_univ_succ, hz.2.1, hz.2.2]
      ring
    change p ⬝ᵥ z ≤ _
    rw [heq, ← hc]
    nlinarith [mul_nonneg (hp 2).le (sq_nonneg (z 0 - c))]

/-- Profit at output `q`, with output/factor prices `p,r` and numeraire price one. -/
theorem factor_plan_profit (p r q : ℝ) :
    (![p, r, 1] : Fin 3 → ℝ) ⬝ᵥ FactorPlan q = (p - r) * q - q ^ 2 / 2 := by
  simp [dotProduct, Fin.sum_univ_succ, FactorPlan]
  ring

/-- Every feasible netput has its scalar output's revenue-minus-cost value. -/
theorem factor_technology_profit {z : Fin 3 → ℝ} (hz : z ∈ FactorTechnology) (p r : ℝ) :
    (![p, r, 1] : Fin 3 → ℝ) ⬝ᵥ z = (p - r) * z 0 - z 0 ^ 2 / 2 := by
  simp [dotProduct, Fin.sum_univ_succ, hz.2.1, hz.2.2]
  ring

/-- Conditional profit maximization gives `q=p-r` on the nonnegative-output branch. -/
theorem factor_plan_optimal {p r : ℝ} (hpr : r ≤ p) :
    FactorPlan (p - r) ∈ ProfitSupply FactorTechnology ![p, r, 1] := by
  refine ⟨⟨sub_nonneg.mpr hpr, rfl, rfl⟩, ?_⟩
  intro z hz
  rw [factor_technology_profit hz, factor_plan_profit]
  nlinarith [sq_nonneg (z 0 - (p - r))]

/-- The actual optimized conditional profit, derived from feasible maximization. -/
theorem factor_profit_formula {p r : ℝ} (hpr : r ≤ p) :
    Production.profit FactorTechnology ![p, r, 1] = (p - r) ^ 2 / 2 := by
  rw [Production.profit_eq_of_mem_supply (factor_plan_optimal hpr), factor_plan_profit]
  ring

/-- Conditional optimal output and upstream market clearing imply the empirical supply curve. -/
theorem empirical_factor_market (p r q : ℝ) :
    q = p - r ∧ r = q ↔ q = p / 2 ∧ r = p / 2 := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Every point on the positive empirical curve is a feasible profit-maximizing plan. -/
theorem empirical_factor_market_optimal {p : ℝ} (hp : 0 < p) :
    FactorPlan (p / 2) ∈ ProfitSupply FactorTechnology ![p, p / 2, 1] := by
  have h := factor_plan_optimal (show p / 2 ≤ p by linarith)
  convert h using 1
  congr 1
  ring

/-- The fixed-factor-price supply path is conditional profit-maximizing. -/
theorem notional_factor_market_optimal {p : ℝ} (hp : 1 ≤ p) :
    FactorPlan (p - 1) ∈ ProfitSupply FactorTechnology ![p, 1, 1] :=
  factor_plan_optimal hp

/-- The area under empirical supply from output price two to four. -/
theorem empirical_supply_area : ProducerSurplusChange (fun p => p / 2) 2 4 = 3 := by
  change (∫ p in (2 : ℝ)..4, p / 2) = 3
  rw [intervalIntegral.integral_div, integral_id]
  norm_num

/-- The area under notional supply with the factor price fixed at one. -/
theorem notional_supply_area : ProducerSurplusChange (fun p => p - 1) 2 4 = 4 := by
  change (∫ p in (2 : ℝ)..4, id p - 1) = 4
  rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _)
    intervalIntegrable_const]
  simp only [id_eq, integral_id, intervalIntegral.integral_const]
  norm_num

/-- **Warning, pp. 295–296:** the three experiments are distinct. Notional area equals
fixed-factor-price profit change; empirical area does not equal joint-price profit change. -/
theorem factor_price_warning :
    ProducerSurplusChange (fun p => p - 1) 2 4 =
        Production.profit FactorTechnology ![4, 1, 1] -
          Production.profit FactorTechnology ![2, 1, 1] ∧
      ProducerSurplusChange (fun p => p / 2) 2 4 = 3 ∧
      Production.profit FactorTechnology ![4, 2, 1] -
        Production.profit FactorTechnology ![2, 1, 1] = 3 / 2 ∧
      ProducerSurplusChange (fun p => p / 2) 2 4 ≠
        Production.profit FactorTechnology ![4, 2, 1] -
          Production.profit FactorTechnology ![2, 1, 1] := by
  rw [notional_supply_area, empirical_supply_area,
    factor_profit_formula (by norm_num : (1 : ℝ) ≤ 4),
    factor_profit_formula (by norm_num : (1 : ℝ) ≤ 2),
    factor_profit_formula (by norm_num : (2 : ℝ) ≤ 4)]
  norm_num

/-- **Figure 12.1:** illustrative linear curves give the two level areas at market price two.
The producer area starts at zero price; demand's reservation price is four. These are geometric
areas, not an assertion that an unnormalized utility level has a dollar value. -/
theorem figure_12_1_level_areas :
    (∫ p in (0 : ℝ)..2, p) = 2 ∧ (∫ p in (2 : ℝ)..4, 4 - id p) = 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _)]
  simp only [id_eq, integral_id, intervalIntegral.integral_const]
  norm_num

/-- **Figure 12.1:** for illustrative linear curves, an increase in price gives positive
producer area and negative consumer area, with the book's signed integration convention. -/
theorem figure_12_1_signed_areas :
    ProducerSurplusChange (fun p => p) 1 2 = 3 / 2 ∧
      ConsumerSurplusChange (fun p => 4 - p) 1 2 = -(5 / 2) := by
  change (∫ p in (1 : ℝ)..2, p) = 3 / 2 ∧
    (∫ p in (2 : ℝ)..1, 4 - id p) = -(5 / 2)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _)]
  simp only [id_eq, integral_id, intervalIntegral.integral_const]
  norm_num

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A whole price interval with multivalued Marshallian demand

Kreps I, Problem 12.4, p. 305. With income four, second-good price one and first-good
price `p ∈ [1,2]`, the first-good demand set is exactly `[1,4/p]`. The utility below
is continuous and strictly increasing in the second coordinate, hence locally
insatiable. The flat demand segments therefore occur under the chapter's primitive
consumer assumptions.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

/-- **Problem 12.4:** a continuous utility with a fan of flat budget-line segments. -/
noncomputable def multivaluedUtility (x : Fin 2 → ℝ) : ℝ :=
  (x 1 - 4 - 3 * max (1 - x 0) 0) / max 1 (x 0)

/-- The denominator of the counterexample utility is uniformly positive. -/
theorem multivalued_denominator_pos (x : Fin 2 → ℝ) : 0 < max 1 (x 0) :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- **Problem 12.4:** the example utility is continuous on the whole ambient space. -/
theorem multivaluedUtility_continuous : Continuous multivaluedUtility := by
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact (multivalued_denominator_pos x).ne'

/-- **Problem 12.4:** strictly increasing the second good raises utility locally. -/
theorem multivaluedUtility_local_insatiability :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref multivaluedUtility) := by
  intro x hx ε hε
  let y : Fin 2 → ℝ := ![x 0, x 1 + ε]
  have hy : y ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact hx 0
    · exact add_nonneg (hx 1) hε.le
  refine ⟨y, hy, ?_, ?_⟩
  · have hd : euclidDist y x = ε := by
      simp [euclidDist, y, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos hε]
    exact hd.le
  · apply (representsOn_utilityPref _ multivaluedUtility).strict_iff hy hx |>.mpr
    change (x 1 - 4 - 3 * max (1 - x 0) 0) / max 1 (x 0) <
      (x 1 + ε - 4 - 3 * max (1 - x 0) 0) / max 1 (x 0)
    exact (div_lt_div_iff_of_pos_right (multivalued_denominator_pos x)).mpr (by linarith)

/-- The two-good budget inequality written in coordinates. -/
theorem multivalued_budget_iff (p : ℝ) (x : Fin 2 → ℝ) :
    x ∈ budgetSet ![p, 1] 4 ↔ x ∈ nonnegOrthant 2 ∧ p * x 0 + x 1 ≤ 4 := by
  simp [budgetSet, dotProduct, Fin.sum_univ_two]

/-- Every affordable bundle has utility at most `-p`. -/
theorem multivalued_utility_bound {p : ℝ} (hp : p < 3) {x : Fin 2 → ℝ}
    (hx : x ∈ budgetSet ![p, 1] 4) : multivaluedUtility x ≤ -p := by
  have hb := (multivalued_budget_iff p x).mp hx
  by_cases hx1 : x 0 ≤ 1
  · simp only [multivaluedUtility, max_eq_left hx1, max_eq_left (sub_nonneg.mpr hx1),
      div_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hx1)]
  · have hx1' : 1 ≤ x 0 := (lt_of_not_ge hx1).le
    simp only [multivaluedUtility, max_eq_right hx1', max_eq_right (sub_nonpos.mpr hx1'),
      mul_zero, sub_zero]
    apply (div_le_iff₀ (zero_lt_one.trans_le hx1')).mpr
    linarith [hb.2]

/-- Equality in the utility bound means that the flat segment is reached and income is spent. -/
theorem multivalued_utility_eq_iff {p : ℝ} (hp : p < 3) {x : Fin 2 → ℝ}
    (hx : x ∈ budgetSet ![p, 1] 4) :
    multivaluedUtility x = -p ↔ 1 ≤ x 0 ∧ p * x 0 + x 1 = 4 := by
  have hb := (multivalued_budget_iff p x).mp hx
  have hformula (h : 1 ≤ x 0) : multivaluedUtility x = (x 1 - 4) / x 0 := by
    simp [multivaluedUtility, max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  constructor
  · intro heq
    have hge : 1 ≤ x 0 := by
      by_contra hn
      have hlt : x 0 < 1 := lt_of_not_ge hn
      simp only [multivaluedUtility, max_eq_left hlt.le,
        max_eq_left (sub_nonneg.mpr hlt.le), div_one] at heq
      nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hlt)]
    refine ⟨hge, ?_⟩
    rw [hformula hge, div_eq_iff (zero_lt_one.trans_le hge).ne'] at heq
    linarith
  · rintro ⟨hge, heq⟩
    rw [hformula hge, div_eq_iff (zero_lt_one.trans_le hge).ne']
    linarith

/-- An affordable point on every flat optimal segment. -/
theorem multivalued_reference_optimal {p : ℝ} (hp : p ∈ Set.Icc 1 2) :
    (![1, 4 - p] : Fin 2 → ℝ) ∈ walrasianDemand multivaluedUtility ![p, 1] 4 := by
  have hx : (![1, 4 - p] : Fin 2 → ℝ) ∈ budgetSet ![p, 1] 4 := by
    apply (multivalued_budget_iff _ _).mpr
    constructor
    · intro i
      fin_cases i
      · exact zero_le_one
      · change 0 ≤ 4 - p
        linarith [hp.2]
    · simp
  have hu : multivaluedUtility (![1, 4 - p] : Fin 2 → ℝ) = -p := by
    simp [multivaluedUtility]
  refine ⟨hx, fun y hy => ?_⟩
  rw [hu]
  exact multivalued_utility_bound (by linarith [hp.2]) hy

/-- Exact demand bundles in the counterexample. -/
theorem multivalued_demand_iff {p : ℝ} (hp : p ∈ Set.Icc 1 2) (x : Fin 2 → ℝ) :
    x ∈ walrasianDemand multivaluedUtility ![p, 1] 4 ↔
      x ∈ nonnegOrthant 2 ∧ 1 ≤ x 0 ∧ p * x 0 + x 1 = 4 := by
  have hp3 : p < 3 := by linarith [hp.2]
  constructor
  · intro hx
    have hlow := hx.2 _ (multivalued_reference_optimal hp).1
    have hval : multivaluedUtility x = -p := by
      have href : multivaluedUtility (![1, 4 - p] : Fin 2 → ℝ) = -p := by
        simp [multivaluedUtility]
      rw [href] at hlow
      exact le_antisymm (multivalued_utility_bound hp3 hx.1) hlow
    exact ⟨hx.1.1, (multivalued_utility_eq_iff hp3 hx.1).mp hval⟩
  · rintro ⟨hx, hx1, hbudget⟩
    have hb := (multivalued_budget_iff p x).mpr ⟨hx, hbudget.le⟩
    refine ⟨hb, fun y hy => ?_⟩
    rw [(multivalued_utility_eq_iff hp3 hb).mpr ⟨hx1, hbudget⟩]
    exact multivalued_utility_bound hp3 hy

/-- **Problem 12.4:** demand for good one is a nontrivial interval for every `p ∈ [1,2]`. -/
theorem problem_12_4 {p : ℝ} (hp : p ∈ Set.Icc 1 2) :
    (fun x : Fin 2 → ℝ => x 0) '' walrasianDemand multivaluedUtility ![p, 1] 4 =
      Set.Icc 1 (4 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx0, hx1, heq⟩ := (multivalued_demand_iff hp x).mp hx
    refine ⟨hx1, (le_div_iff₀ hp0).mpr ?_⟩
    nlinarith [hx0 1]
  · rintro ⟨ht1, ht2⟩
    have hpt : p * t ≤ 4 := by nlinarith [(le_div_iff₀ hp0).mp ht2]
    refine ⟨![t, 4 - p * t], (multivalued_demand_iff hp _).mpr ?_, by simp⟩
    refine ⟨?_, by simpa using ht1, by simp⟩
    intro i
    fin_cases i
    · change 0 ≤ t
      linarith
    · change 0 ≤ 4 - p * t
      linarith

/-- The interval in Problem 12.4 has distinct endpoints throughout the chosen price interval. -/
theorem problem_12_4_nontrivial {p : ℝ} (hp : p ∈ Set.Icc 1 2) : 1 < 4 / p := by
  rw [lt_div_iff₀ (zero_lt_one.trans_le hp.1)]
  linarith [hp.2]

/-- **Problem 12.4:** the example has rational, continuous, locally insatiable preferences. -/
theorem problem_12_4_preferences :
    RationalOn (nonnegOrthant 2) (utilityPref multivaluedUtility) ∧
      PrefContinuous (nonnegOrthant 2) (utilityPref multivaluedUtility) ∧
      LocallyNonsatiated (nonnegOrthant 2) (utilityPref multivaluedUtility) :=
  ⟨(representsOn_utilityPref _ multivaluedUtility).rationalOn,
    exercise_3_C_2 (representsOn_utilityPref _ multivaluedUtility)
      multivaluedUtility_continuous.continuousOn,
    multivaluedUtility_local_insatiability⟩

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The scalar Slutsky comparison and global inferiority

Kreps I, pp. 301–303. Only the selected good's Hicksian quantity is locally unique.
The Marshallian quantity is a differentiable local selection. The chain argument is
adapted from Chapter 11, `LocalDemand.slutsky_equation_local`, at commit `1ebcd70`;
the scalar envelope here removes its unnecessary full-bundle uniqueness assumptions.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- At zero income the only demanded quantity of any good is zero. -/
theorem marshallianGood_zero (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) : MarshallianGood u i p 0 = {0} := by
  have hz : (0 : Fin k → ℝ) ∈ walrasianDemand u p 0 := by
    refine ⟨zero_mem_budgetSet p le_rfl, ?_⟩
    intro x hx
    have hx0 : x = 0 := by
      exact Set.mem_singleton_iff.mp ((budgetSet_zero_wealth hp) ▸ hx)
    simp [hx0]
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by
      exact Set.mem_singleton_iff.mp ((budgetSet_zero_wealth hp) ▸ hx.1)
    simp [hx0]
  · intro hq
    exact ⟨0, hz, by simpa using hq.symm⟩

/-- The matching Hicksian quantity at the zero bundle's utility is also zero. -/
theorem hicksianQuantity_zero {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) : HicksianQuantity u i p (u 0) = {0} := by
  have h := marshallianGood_eq_hicksianQuantity hu hl i hp (y := 0) le_rfl
  rw [exp_indirectUtility_zero_wealth u hp] at h
  rw [← h, marshallianGood_zero u i hp]

/-- **Observation, p. 301:** globally inferior demand can only be zero demand.
This correspondence version does not need differentiability or bundle uniqueness. -/
theorem globally_inferior_zero {u : (Fin k → ℝ) → ℝ} (i : Fin k)
    {P : Set (Fin k → ℝ)} (hI : InferiorGoodOn u i P (fun _ => Set.Ici 0))
    {p : Fin k → ℝ} (hpP : p ∈ P) (hp : StrictlyPositive p)
    {y q : ℝ} (hy : 0 ≤ y) (hq : q ∈ MarshallianGood u i p y) : q = 0 := by
  have hn : 0 ≤ q := by obtain ⟨x, hx, rfl⟩ := hq; exact hx.1.1 i
  rcases hy.eq_or_lt with rfl | hy
  · simpa [marshallianGood_zero u i hp] using hq
  · have hz : (0 : ℝ) ∈ MarshallianGood u i p 0 := by
      rw [marshallianGood_zero u i hp]; rfl
    exact le_antisymm (hI p hpP 0 (by simp)
      y (by simpa using hy.le) hy 0 hz q hq) hn

/-- The selected quantity is nonnegative, because it comes from an actual feasible bundle. -/
theorem marshallianGood_nonneg {u : (Fin k → ℝ) → ℝ} {i : Fin k}
    {p : Fin k → ℝ} {y q : ℝ} (hq : q ∈ MarshallianGood u i p y) : 0 ≤ q := by
  obtain ⟨x, hx, rfl⟩ := hq
  exact hx.1.1 i

/-- **Slutsky equation, pp. 302–303:** the derivative of compensated demand is the
own-price derivative plus demanded quantity times the income derivative. All uniqueness
assumptions concern this good alone; no convexity of preferences is required. -/
theorem projected_slutsky {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k)
    {t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hd : ∀ᶠ z in 𝓝 (t, y), d z ∈ MarshallianGood u i (PriceLine p i z.1) z.2)
    (hh : ∀ᶠ s in 𝓝 t,
      HicksianGood u p i (indirectUtility u (PriceLine p i t) y) s = {h s})
    {D : (ℝ × ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt d D (t, y)) :
    HasDerivAt h (D (1, 0) + d (t, y) * D (0, 1)) t := by
  have hr := representsOn_utilityPref (nonnegOrthant k) u
  have hp0 := priceLine_positive hp i ht
  set v := indirectUtility u (PriceLine p i t) y with hv
  have hd0 := hd.self_of_nhds
  have hmatch : d (t, y) = h t := by
    have hm := marshallianGood_eq_hicksianQuantity hu hl i hp0 hy.le
    change MarshallianGood u i (PriceLine p i t) y = HicksianGood u p i v t at hm
    rw [hm, hh.self_of_nhds] at hd0
    exact hd0
  have hv0 : u 0 < v := relations_indirectUtility_gt_zero hr hu hl hp0 hy
  obtain ⟨x, hx, _⟩ := hd0
  have hne : ∃ z ∈ nonnegOrthant k, v ≤ u z :=
    ⟨x, hx.1.1, (indirectUtility_eq_of_mem hx).le⟩
  have he := proposition_12_10c hu hp i v ht hh.self_of_nhds
  have heq : expenditure u (PriceLine p i t) v = y :=
    equation_3_E_1_left hr hu hl hp0 hy.le
  have hpair := (hasDerivAt_id t).prodMk he
  have hd' : HasFDerivAt d D (t, expenditure u (PriceLine p i t) v) := by
    rw [heq]; exact hD
  have hc := hd'.comp_hasDerivAt t hpair
  have hnear : (fun s => d (s, expenditure u (PriceLine p i s) v)) =ᶠ[𝓝 t] h := by
    have htend : Tendsto (fun s => (s, expenditure u (PriceLine p i s) v))
        (𝓝 t) (𝓝 (t, y)) := by rw [← heq]; exact hpair.continuousAt.tendsto
    filter_upwards [htend.eventually hd, hh, Ioi_mem_nhds ht] with s hds hhs hs
    have hm := equation_3_E_4_left hr hu hl (priceLine_positive hp i hs) hv0 hne
    change d (s, expenditure u (PriceLine p i s) v) ∈
      (fun z => z i) '' walrasianDemand u (PriceLine p i s)
        (expenditure u (PriceLine p i s) v) at hds
    rw [← hm] at hds
    change d (s, expenditure u (PriceLine p i s) v) ∈ HicksianGood u p i v s at hds
    rw [hhs] at hds
    exact hds
  have hsplit : ((1 : ℝ), h t) = (1, 0) + d (t, y) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [hmatch]
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hc
  exact hc.congr_of_eventuallyEq hnear.symm

/-- A local monotone income slice gives a nonnegative income partial derivative. -/
theorem income_partial_nonneg {d : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    {t y : ℝ} (hD : HasFDerivAt d D (t, y))
    {S : Set ℝ} (hS : S ∈ 𝓝 y) (hmono : MonotoneOn (fun w => d (t, w)) S) :
    0 ≤ D (0, 1) := by
  have hp := (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  have hd := hD.comp_hasDerivAt y hp
  have hn := hmono.derivWithin_nonneg (x := y)
  rw [derivWithin_of_mem_nhds hS] at hn
  have he : deriv (fun w => d (t, w)) y = D (0, 1) := hd.deriv
  rwa [he] at hn

/-- Locally unique Hicksian quantity has a nonpositive own-price derivative whenever
that derivative exists; differentiability is not assumed to establish antitonicity. -/
theorem hicksian_quantity_deriv_nonpos (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ)
    (i : Fin k) (v : ℝ) {t : ℝ} {h : ℝ → ℝ}
    (hh : ∀ᶠ s in 𝓝 t, HicksianGood u p i v s = {h s}) : deriv h t ≤ 0 := by
  let S := {s | HicksianGood u p i v s = {h s}}
  have hS : S ∈ 𝓝 t := hh
  have ha : AntitoneOn h S := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · have hma : h a ∈ HicksianGood u p i v a := by rw [ha]; rfl
      have hmb : h b ∈ HicksianGood u p i v b := by rw [hb]; rfl
      obtain ⟨x, hx, hxa⟩ := hma
      obtain ⟨z, hz, hzb⟩ := hmb
      rw [← hxa, ← hzb]
      exact proposition_12_10a u p i v hab hx hz
  have hd := ha.derivWithin_nonpos (x := t)
  rwa [derivWithin_of_mem_nhds hS] at hd

/-- **Slope comparison, pp. 302–303:** for a normal good the Marshallian own-price
slope is at most the Hicksian own-price slope. The normality assumption is local in income. -/
theorem normal_good_slope_comparison {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k)
    {t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hd : ∀ᶠ z in 𝓝 (t, y), d z ∈ MarshallianGood u i (PriceLine p i z.1) z.2)
    (hh : ∀ᶠ s in 𝓝 t,
      HicksianGood u p i (indirectUtility u (PriceLine p i t) y) s = {h s})
    {D : (ℝ × ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt d D (t, y))
    {S : Set ℝ} (hS : S ∈ 𝓝 y) (hn : MonotoneOn (fun w => d (t, w)) S) :
    D (1, 0) ≤ deriv h t ∧ deriv h t ≤ 0 := by
  refine ⟨?_, hicksian_quantity_deriv_nonpos u p i _ hh⟩
  rw [(projected_slutsky hu hl hp i ht hy hd hh hD).deriv]
  exact le_add_of_nonneg_right
    (mul_nonneg (marshallianGood_nonneg hd.self_of_nhds) (income_partial_nonneg hD hS hn))

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consumers as sellers and firms as buyers

Kreps I, Problem 12.3, p. 304. A firm's input purchases are the negative of its
netput supply, so buyer surplus is again exactly a profit change. A consumer's
endowment makes income price-dependent. Seller surplus integrates net sales,
whereas exact money compensation integrates endowment minus compensated demand.
Thus consumer sellers retain the EV/CV distinction; reclassifying them as sellers
does not turn their ordinary uncompensated surplus into a profit identity.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory

variable {k : ℕ}

/-- **Problem 12.3:** cash income plus the market value of a nonnegative endowment. -/
def EndowmentIncome (cash : ℝ) (e p : Fin k → ℝ) : ℝ := cash + p ⬝ᵥ e

/-- Positive prices and a nonnegative endowment give nonnegative consumer income. -/
theorem endowmentIncome_nonneg {cash : ℝ} (hc : 0 ≤ cash) {e p : Fin k → ℝ}
    (he : e ∈ nonnegOrthant k) (hp : StrictlyPositive p) : 0 ≤ EndowmentIncome cash e p :=
  add_nonneg hc (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (he i))

/-- The varying-price good's endowment is exactly the income exposure to its price. -/
theorem endowmentIncome_price_change (cash : ℝ) (e p : Fin k → ℝ) (i : Fin k) (a b : ℝ) :
    EndowmentIncome cash e (PriceLine p i b) - EndowmentIncome cash e (PriceLine p i a) =
      (b - a) * e i := by
  have h := priceLine_dot_sub p i b a e
  dsimp [EndowmentIncome]
  linarith

/-- Equivalent variation for an endowed consumer, accounting for both prices and income. -/
noncomputable def EndowedEquivalentVariation (u : (Fin k → ℝ) → ℝ)
    (cash : ℝ) (e p₀ p₁ : Fin k → ℝ) : ℝ :=
  EquivalentVariation u p₀ p₁ (EndowmentIncome cash e p₁) +
    EndowmentIncome cash e p₁ - EndowmentIncome cash e p₀

/-- Compensating variation for an endowed consumer, accounting for the endowment income change. -/
noncomputable def EndowedCompensatingVariation (u : (Fin k → ℝ) → ℝ)
    (cash : ℝ) (e p₀ p₁ : Fin k → ℝ) : ℝ :=
  CompensatingVariation u p₀ p₁ (EndowmentIncome cash e p₀) +
    EndowmentIncome cash e p₁ - EndowmentIncome cash e p₀

/-- Endowed EV is money added at old prices to attain the new allocation's utility. -/
theorem endowedEquivalentVariation_indifference {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {cash : ℝ} (hc : 0 ≤ cash) {e p₀ p₁ : Fin k → ℝ}
    (he : e ∈ nonnegOrthant k) (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) :
    indirectUtility u p₀ (EndowmentIncome cash e p₀ +
      EndowedEquivalentVariation u cash e p₀ p₁) =
        indirectUtility u p₁ (EndowmentIncome cash e p₁) := by
  have h := equivalentVariation_indifference hu hl hp₀ hp₁
    (endowmentIncome_nonneg hc he hp₁)
  convert h using 1
  congr 1
  unfold EndowedEquivalentVariation
  ring

/-- Endowed CV is money subtracted at new prices to retain old utility. -/
theorem endowedCompensatingVariation_indifference {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {cash : ℝ} (hc : 0 ≤ cash) {e p₀ p₁ : Fin k → ℝ}
    (he : e ∈ nonnegOrthant k) (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) :
    indirectUtility u p₁ (EndowmentIncome cash e p₁ -
      EndowedCompensatingVariation u cash e p₀ p₁) =
        indirectUtility u p₀ (EndowmentIncome cash e p₀) := by
  have h := compensatingVariation_indifference hu hl hp₀ hp₁
    (endowmentIncome_nonneg hc he hp₀)
  convert h using 1
  congr 1
  unfold EndowedCompensatingVariation
  ring

/-- Integrating consumer net sales adds endowment revaluation to the signed demand integral. -/
theorem seller_surplus_net_quantity (e : ℝ) (d : ℝ → ℝ) (a b : ℝ)
    (hi : IntervalIntegrable d volume a b) :
    ProducerSurplusChange (fun t => e - d t) a b =
      (b - a) * e + ConsumerSurplusChange d a b := by
  unfold ProducerSurplusChange ConsumerSurplusChange
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_symm a b]
  simp only [smul_eq_mul]
  ring

/-- **Problem 12.3, consumer sellers:** exact EV and CV integrate compensated net sales,
at new and old utility respectively. Ordinary seller surplus uses uncompensated net sales. -/
theorem problem_12_3_consumer {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {cash : ℝ} (hc : 0 ≤ cash) {e p : Fin k → ℝ}
    (he : e ∈ nonnegOrthant k) (hp : StrictlyPositive p) (i : Fin k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hnew hold : ℝ → ℝ)
    (hn : ∀ t ∈ Set.uIcc a b, hnew t ∈ HicksianGood u p i
      (indirectUtility u (PriceLine p i b) (EndowmentIncome cash e (PriceLine p i b))) t)
    (ho : ∀ t ∈ Set.uIcc a b, hold t ∈ HicksianGood u p i
      (indirectUtility u (PriceLine p i a) (EndowmentIncome cash e (PriceLine p i a))) t) :
    EndowedEquivalentVariation u cash e (PriceLine p i a) (PriceLine p i b) =
      ProducerSurplusChange (fun t => e i - hnew t) a b ∧
    EndowedCompensatingVariation u cash e (PriceLine p i a) (PriceLine p i b) =
      ProducerSurplusChange (fun t => e i - hold t) a b := by
  have hpa := priceLine_positive hp i ha
  have hpb := priceLine_positive hp i hb
  have hya := endowmentIncome_nonneg hc he hpa
  have hyb := endowmentIncome_nonneg hc he hpb
  have hev := (proposition_12_9 hu hl hpa hpb hyb).1
  have hcv := (proposition_12_9 hu hl hpa hpb hya).2
  have hrev := endowmentIncome_price_change cash e p i a b
  obtain ⟨hin, hnv⟩ := hicksian_integral_on_interval u hp i _ hnew ha hb hn
  obtain ⟨hio, hov⟩ := hicksian_integral_on_interval u hp i _ hold ha hb ho
  rw [seller_surplus_net_quantity _ _ _ _ hin, seller_surplus_net_quantity _ _ _ _ hio]
  unfold EndowedEquivalentVariation EndowedCompensatingVariation ConsumerSurplusChange
  rw [hev, hcv, intervalIntegral.integral_symm a b (f := hnew),
    intervalIntegral.integral_symm a b (f := hold), hnv, hov]
  constructor <;> linarith

/-- Input demand is the negative of the firm's netput supply, reversing integration limits. -/
theorem buyer_surplus_neg_supply (s : ℝ → ℝ) (a b : ℝ) :
    ConsumerSurplusChange (fun t => -s t) a b = ProducerSurplusChange s a b := by
  unfold ConsumerSurplusChange ProducerSurplusChange
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm a b]
  simp

/-- **Problem 12.3, firm buyers:** buyer surplus from input demand is an exact profit change. -/
theorem problem_12_3_firm {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (s : ℝ → ℝ)
    (hs : ∀ t ∈ Set.uIcc a b, s t ∈ OutputSupply Y p i t) :
    ConsumerSurplusChange (fun t => -s t) a b =
      Production.profit Y (PriceLine p i b) - Production.profit Y (PriceLine p i a) := by
  rw [buyer_surplus_neg_supply]
  exact (corollary_12_4 hY hp i ha hb s hs).2

end Kreps.ProducerConsumerSurplus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Regional normal and inferior consumer-surplus bounds

Kreps I, Proposition 12.15 and Figure 12.3, pp. 302–303. Singleton quantities are
required only for the good under discussion and only on the relevant price/income/
utility region. The proof derives Marshallian integrability from projected demand
continuity. It handles a price rise, price fall, equal prices and income zero.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory

variable {k : ℕ}

/-- Antitone utility and normal target dependence bracket the signed Marshallian integral
between the two endpoint-utility integrals, for either direction of the price change. -/
theorem integral_target_comparison (V : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (d : ℝ → ℝ)
    (a b : ℝ) (hV : AntitoneOn V (Set.uIcc a b))
    (hH : ∀ t ∈ Set.uIcc a b, MonotoneOn (H t) (Set.uIcc (V a) (V b)))
    (hd : ∀ t ∈ Set.uIcc a b, d t = H t (V t))
    (hid : IntervalIntegrable d volume b a)
    (hio : IntervalIntegrable (fun t => H t (V a)) volume b a)
    (hin : IntervalIntegrable (fun t => H t (V b)) volume b a) :
    (∫ t in b..a, d t) ≤ (∫ t in b..a, H t (V b)) ∧
      (∫ t in b..a, H t (V a)) ≤ (∫ t in b..a, d t) := by
  rcases le_total b a with hba | hab
  · have hs : Set.Icc b a = Set.uIcc a b := (Set.uIcc_of_ge hba).symm
    constructor
    · apply intervalIntegral.integral_mono_on hba hid hin
      intro t ht
      have ht' := hs ▸ ht
      rw [hd t ht']
      exact hH t ht' (hV.mapsTo_uIcc ht') Set.right_mem_uIcc
        (hV Set.right_mem_uIcc ht' ht.1)
    · apply intervalIntegral.integral_mono_on hba hio hid
      intro t ht
      have ht' := hs ▸ ht
      rw [hd t ht']
      exact hH t ht' Set.left_mem_uIcc (hV.mapsTo_uIcc ht')
        (hV ht' Set.left_mem_uIcc ht.2)
  · have hs : Set.Icc a b = Set.uIcc a b := (Set.uIcc_of_le hab).symm
    have hnd : (∫ t in a..b, H t (V b)) ≤ ∫ t in a..b, d t := by
      apply intervalIntegral.integral_mono_on hab hin.symm hid.symm
      intro t ht
      have ht' := hs ▸ ht
      rw [hd t ht']
      exact hH t ht' Set.right_mem_uIcc (hV.mapsTo_uIcc ht')
        (hV ht' Set.right_mem_uIcc ht.2)
    have hdo : (∫ t in a..b, d t) ≤ ∫ t in a..b, H t (V a) := by
      apply intervalIntegral.integral_mono_on hab hid.symm hio.symm
      intro t ht
      have ht' := hs ▸ ht
      rw [hd t ht']
      exact hH t ht' (hV.mapsTo_uIcc ht') Set.left_mem_uIcc
        (hV Set.left_mem_uIcc ht' ht.1)
    rw [intervalIntegral.integral_symm a b (f := d),
      intervalIntegral.integral_symm a b (f := fun t => H t (V b)),
      intervalIntegral.integral_symm a b (f := fun t => H t (V a))]
    exact ⟨neg_le_neg hnd, neg_le_neg hdo⟩

/-- Inferior target dependence reverses both signed integral inequalities. -/
theorem integral_target_comparison_inferior (V : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (d : ℝ → ℝ)
    (a b : ℝ) (hV : AntitoneOn V (Set.uIcc a b))
    (hH : ∀ t ∈ Set.uIcc a b, AntitoneOn (H t) (Set.uIcc (V a) (V b)))
    (hd : ∀ t ∈ Set.uIcc a b, d t = H t (V t))
    (hid : IntervalIntegrable d volume b a)
    (hio : IntervalIntegrable (fun t => H t (V a)) volume b a)
    (hin : IntervalIntegrable (fun t => H t (V b)) volume b a) :
    (∫ t in b..a, H t (V b)) ≤ (∫ t in b..a, d t) ∧
      (∫ t in b..a, d t) ≤ (∫ t in b..a, H t (V a)) := by
  have hm : ∀ t ∈ Set.uIcc a b, MonotoneOn (fun v => -H t v) (Set.uIcc (V a) (V b)) :=
    fun t ht _ hv _ hw hvw => neg_le_neg (hH t ht hv hw hvw)
  have he := integral_target_comparison V (fun t v => -H t v) (fun t => -d t) a b hV hm
    (fun t ht => congrArg Neg.neg (hd t ht)) hid.neg hio.neg hin.neg
  simpa only [intervalIntegral.integral_neg, neg_le_neg_iff] using he

/-- **Figure 12.3:** when price rises, normal demand lies between compensated demand
at new and old utility. The same regional singleton convention as Proposition 12.15 applies. -/
theorem figure_12_3_integrand_order {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k)
    {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : 0 ≤ y)
    (d : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, MarshallianGood u i (PriceLine p i t) y = {d t})
    (hh : ∀ t ∈ Set.Icc a b, ∀ v ∈
      Set.uIcc (indirectUtility u (PriceLine p i a) y) (indirectUtility u (PriceLine p i b) y),
      HicksianGood u p i v t = {H t v})
    (hm : ∀ t ∈ Set.Icc a b, MonotoneOn (H t)
      (Set.uIcc (indirectUtility u (PriceLine p i a) y)
        (indirectUtility u (PriceLine p i b) y))) :
    ∀ t ∈ Set.Icc a b,
      H t (indirectUtility u (PriceLine p i b) y) ≤ d t ∧
        d t ≤ H t (indirectUtility u (PriceLine p i a) y) := by
  let V := fun t => indirectUtility u (PriceLine p i t) y
  have hV := indirectUtility_priceLine_antitone hu hp i hy
  intro t ht
  have hta : 0 < t := ha.trans_le ht.1
  have hb : 0 < b := ha.trans_le hab
  have hba : V b ≤ V a := hV ha hb hab
  have hbt : V b ≤ V t := hV hta hb ht.2
  have hta' : V t ≤ V a := hV ha hta ht.1
  have hvt : V t ∈ Set.uIcc (V a) (V b) := by
    rw [Set.uIcc_of_ge hba]
    exact ⟨hbt, hta'⟩
  have he : d t = H t (V t) := by
    have hmem : d t ∈ MarshallianGood u i (PriceLine p i t) y := by rw [hd t ht]; rfl
    rw [marshallianGood_eq_hicksianQuantity hu hl i (priceLine_positive hp i hta) hy] at hmem
    change d t ∈ HicksianGood u p i (V t) t at hmem
    rw [hh t ht _ hvt] at hmem
    exact hmem
  rw [he]
  exact ⟨hm t ht Set.right_mem_uIcc hvt hbt, hm t ht hvt Set.left_mem_uIcc hta'⟩

/-- **Proposition 12.15:** regional normality gives `EV ≥ ΔCS ≥ CV`; regional inferiority
gives `EV ≤ ΔCS ≤ CV`. All integrability is derived from primitive consumer hypotheses and
the book's projected-singleton convention; no full-bundle uniqueness is required. -/
theorem proposition_12_15 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y) (d : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (hds : ∀ t ∈ Set.uIcc a b, MarshallianGood u i (PriceLine p i t) y = {d t})
    (hhs : ∀ t ∈ Set.uIcc a b, ∀ v ∈
      Set.uIcc (indirectUtility u (PriceLine p i a) y) (indirectUtility u (PriceLine p i b) y),
      HicksianGood u p i v t = {H t v}) :
    (HicksNormalGoodOn u i (PriceLine p i '' Set.uIcc a b)
        (fun _ => Set.uIcc (indirectUtility u (PriceLine p i a) y)
          (indirectUtility u (PriceLine p i b) y)) →
      ConsumerSurplusChange d a b ≤
          EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y ∧
        CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y ≤
          ConsumerSurplusChange d a b) ∧
    (HicksInferiorGoodOn u i (PriceLine p i '' Set.uIcc a b)
        (fun _ => Set.uIcc (indirectUtility u (PriceLine p i a) y)
          (indirectUtility u (PriceLine p i b) y)) →
      EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y ≤
          ConsumerSurplusChange d a b ∧
        ConsumerSurplusChange d a b ≤
          CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y) := by
  let V := fun t => indirectUtility u (PriceLine p i t) y
  have htpos : ∀ t ∈ Set.uIcc a b, 0 < t := fun _ ht => (lt_min ha hb).trans_le ht.1
  have hV : AntitoneOn V (Set.uIcc a b) :=
    (indirectUtility_priceLine_antitone hu hp i hy).mono (fun t ht => htpos t ht)
  have hHmem : ∀ t ∈ Set.uIcc a b, ∀ v ∈ Set.uIcc (V a) (V b),
      H t v ∈ HicksianGood u p i v t := by
    intro t ht v hv
    rw [hhs t ht v hv]
    rfl
  have hd : ∀ t ∈ Set.uIcc a b, d t = H t (V t) := by
    intro t ht
    have hdmem : d t ∈ MarshallianGood u i (PriceLine p i t) y := by rw [hds t ht]; rfl
    rw [marshallianGood_eq_hicksianQuantity hu hl i (priceLine_positive hp i (htpos t ht)) hy]
      at hdmem
    change d t ∈ HicksianGood u p i (V t) t at hdmem
    rw [hhs t ht _ (hV.mapsTo_uIcc ht)] at hdmem
    exact hdmem
  have hn : ∀ t ∈ Set.uIcc b a, H t (V b) ∈ HicksianGood u p i (V b) t := by
    intro t ht
    exact hHmem t (by rwa [Set.uIcc_comm]) _ Set.right_mem_uIcc
  have ho : ∀ t ∈ Set.uIcc b a, H t (V a) ∈ HicksianGood u p i (V a) t := by
    intro t ht
    exact hHmem t (by rwa [Set.uIcc_comm]) _ Set.left_mem_uIcc
  have hid : IntervalIntegrable d volume b a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_comm]
    exact marshallian_quantity_continuousOn hu hp i ha hb hy d hds
  have hio := (hicksian_integral_on_interval u hp i _ _ hb ha ho).1
  have hin := (hicksian_integral_on_interval u hp i _ _ hb ha hn).1
  obtain ⟨he, hc⟩ := corollary_12_11 hu hl hp i ha hb hy _ _ hn ho
  rw [he, hc]
  constructor
  · intro hm
    have hm' : ∀ t ∈ Set.uIcc a b, MonotoneOn (H t) (Set.uIcc (V a) (V b)) := by
      intro t ht v hv w hw hvw
      rcases hvw.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact hm _ ⟨t, ht, rfl⟩ v hv w hw hlt _ (hHmem t ht v hv) _ (hHmem t ht w hw)
    exact integral_target_comparison V H d a b hV hm' hd hid hio hin
  · intro hm
    have hm' : ∀ t ∈ Set.uIcc a b, AntitoneOn (H t) (Set.uIcc (V a) (V b)) := by
      intro t ht v hv w hw hvw
      rcases hvw.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact hm _ ⟨t, ht, rfl⟩ v hv w hw hlt _ (hHmem t ht v hv) _ (hHmem t ht w hw)
    exact integral_target_comparison_inferior V H d a b hV hm' hd hid hio hin

end Kreps.ProducerConsumerSurplus

set_option linter.style.longLine false
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.mc_line_hasDerivAt
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.mc_line_hasDerivAt_at
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.mc_le_deriv_of_slope
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.definition_M_C_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.definition_M_C_1_strict
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_M_C_2
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.concaveOn_iff_neg_convexOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_1_necessity
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_1_sufficiency
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_1_strict
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_1_convex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.definition_M_C_3
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.StrictlyQuasiconcaveOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.StrictlyQuasiconvexOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.strictlyQuasiconcaveOn_iff_min
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.quasiconcaveOn_iff_neg_quasiconvexOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.strictlyQuasiconcaveOn_iff_neg
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_M_C_7
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.quasiconcaveOn_of_concaveOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.quasiconcave_not_concave_cube
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.quasiconcaveOn_monotone_comp
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.concave_not_preserved
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.neg_pow_four_strictConcave
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.mc_segment_point
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_3_necessity
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_3_sufficiency
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_3_strict_sufficiency
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_3
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_3_strict_necessity
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.theorem_M_C_3_cube
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.Complete
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.TransitivePref
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.Rational
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.PrefChoice
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.UtilityPref
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.Represents
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.Strict
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.Indifferent
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.utilityPref_rational
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.NonnegativeOrthant
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.LocallyInsatiable
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.Mix
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.ConvexMenu
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.ConvexPreference
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.StrictlyConvexPreference
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.ConcaveUtility
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.QuasiConcaveUtility
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.StrictlyQuasiConcaveUtility
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.PositivePrices
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.ZeroBundle
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.Expenditure
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.BudgetSet
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_zero
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_nonneg
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_nonempty
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.commodity_expenditure_le
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_coordinate_bound
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_zero
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_continuous
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_isClosed
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_isCompact
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_mix
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_convex
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.ScalePrices
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_scalePrices
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_scale
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.nonnegOrthant
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.mem_nonnegOrthant_iff
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.range_val_nonnegativeOrthant
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.convexCombination_apply
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.convex_nonnegOrthant
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_C_1_set
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_C_2_set
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_C_3_set
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_C_4_set
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_C_5_set
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_C_6_set
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.convex_figure_2_C_1
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.convex_figure_2_C_4
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.convex_figure_2_C_5
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.convex_figure_2_C_6
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.not_convex_figure_2_C_2
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.not_convex_figure_2_C_3
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.StrictlyPositive
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSet
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.definition_2_D_1
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetHyperplane
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.image_val_krepsBudgetSet
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSet_zero_wealth
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetHyperplane_orthogonal
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetLine_two_goods
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSet_subset_of_price_fall
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSet_ssubset_of_price_fall
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetLine_steeper
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.convex_budgetSet
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSetOn
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSetOn_nonnegOrthant
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_D_3b
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_D_3a
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_D_4_income
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_D_4_consumption
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_D_4_set
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_D_4
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_D_1
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_D_2
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.PWDomain
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.DemandCorrespondence
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.DemandFunction
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.HomogeneousZeroCorr
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.WalrasLawCorr
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.HomogeneousZero
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.WalrasLaw
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.toCorrespondence
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.homogeneousZero_iff_corr
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.walrasLaw_iff_corr
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.pwDomain_smul
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSet_smul
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.vertex_mem_budgetSet
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSet_eq_imp_proportional
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.demand_depends_only_on_budget
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.walrasianBudgetFamily
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetSet_infinite
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.finite_not_mem_walrasianBudgetFamily
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.normalize_price
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.normalize_wealth
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.priceEffect
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.wealthEffect
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.priceJacobian
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.wealthJacobian
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.prod_eq_sum_single
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.deriv_apply_eq
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.deriv_apply_eq_mulVec
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.engelFunction
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.wealthExpansionPath
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.NormalAt
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.InferiorAt
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.NormalDemand
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.GiffenAt
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.inferiorAt_iff_not_normalAt
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.priceEffect_fderiv
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.demand_2_E_1
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_1_homogeneous
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.demand_2_E_1_expenditure
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_1_walras_iff
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_7
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.FullMenus
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.ChoiceRule
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.FeasibleOn
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Feasible
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.FiniteNonempty
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.CoherentOn
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Coherent
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Complete
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.TransitivePref
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Rational
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.PrefChoice
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.UtilityPref
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.UtilityChoice
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Represents
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Revealed
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Strict
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Indifferent
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.NoBetterThan
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.complete_refl
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.prefChoice_feasible
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.feasible_empty
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.represents_choice
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.coherent_iff_on_full
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.euclidDist
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.euclidDist_nonneg
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.euclidDist_comm
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.abs_sub_le_euclidDist
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dist_le_euclidDist
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.euclidDist_le_sqrt_mul_dist
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.euclidDist_add_const
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exists_pos_le_of_pos
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.RationalOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.restrictPref
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.RepresentsOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.utilityPref
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.PrefMonotone
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.PrefStronglyMonotone
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.LocallyNonsatiated
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.upperContour
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.lowerContour
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.indifferenceSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.PrefConvex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.PrefStrictlyConvex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.Homothetic
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.quasilinearDomain
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.unitVec
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.QuasilinearWrt
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.PrefContinuous
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.walrasianDemandOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.walrasianDemand
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.walrasianDemandPref
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.indirectUtilityOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.indirectUtility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.mem_walrasianDemand_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.walrasianDemand_eq_pref
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.walrasianDemand_eq_pref_of_represents
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.indirectUtilityOn_eq_of_mem
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.indirectUtility_eq_of_mem
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.rationalOn_iff_rational
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.representsOn_iff_represents
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.RepresentsOn.rationalOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.RepresentsOn.strict_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.RepresentsOn.indifferent_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.representsOn_utilityPref
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.dotProduct_eq_transpose_mul
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.vecMul_eq_transpose_mul
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.jacobian
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.jacobian_mulVec
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.gradientVec
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.gradient_eq_transpose_jacobian
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.fderiv_apply_eq_gradient_dot
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.partialJacobianFst
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.partialJacobianFst_apply
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.hessianMatrix
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.equation_M_A_1
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.equation_M_A_2
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.equation_M_A_3
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.equation_M_A_5
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.rank_vecMulVec_le_one
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.equation_M_A_4
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.halfSpace
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.hyperplane
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.hyperplane_normal
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_halfSpace
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_hyperplane
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.isClosed_halfSpace
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_inter_section_3_F
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dualityDotCLM
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dualityDotCLM_apply
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.gradientVec_dualityDotCLM
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dualityDotCLM_gradientVec
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dualityDotCLM_injective
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.duality_hasFDerivAt_dot_left
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.duality_abs_dotProduct_le
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.duality_exists_dot_of_clm
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.separation_section_3_F
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFnE
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportArgmin
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFnE_eq_coe
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFnE_eq_bot
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.eq_supportFnE_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFn_eq_of_mem_argmin
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFn_le
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.le_supportFn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFn_smul
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_supportDomain
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFn_concaveOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.subset_supportHalfSpace
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.halfspace_inter_eq_closure
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_F_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_F_1_halfspaces
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_F_2
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_F_2_example
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.SupportDifferentiableAt
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.footnote_3_F_14
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.supportFn_bounded_sublevel
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.duality_unique_of_differentiable
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.duality_key_estimate
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.duality_differentiable_of_unique
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_F_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dualityCounterexampleSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_F_1_nonconvex_counterexample
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.prefs_strict_of_weak_strict
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_B_1a
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_B_1b
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.nonnegOrthant_upward
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_B_1b_orthant
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_B_1_needs_commodity
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.locallyNonsatiated_no_thick_indifference
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.locallyNonsatiated_not_all_bads
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.definition_3_B_4
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.prefConvex_iff_of_convex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_of_prefConvex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.half_mixture_of_prefConvex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.PrefStrictlyConvex.prefConvex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_B_2
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_B_3_utility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_B_3
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.figure_3_B_4_utility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.figure_3_B_4
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.AsymmetricPref
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.NegativelyTransitive
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.WeakFromStrict
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.IndifferenceFromStrict
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_9a
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_9b
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.strict_weak_trans
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.weak_strict_trans
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_9c
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_9d
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_9e
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_9f
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_9g
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_9h
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_10
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.problem_1_9
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.OrderSeparating
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.exists_positive_summable
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.WeightedUtility
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.weightedTerm_le
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.weightedUtility_mono
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.weightedUtility_strict
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.weightedUtility_represents
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.represents_of_countable_separating
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_11
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.strict_iff_utility_lt
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.countable_separating_of_represents
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_12
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.NoWorseThan
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.StrictlyBetterThan
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.StrictlyWorseThan
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.ContinuousPreference
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.MetricContinuousPreference
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.continuousPreference_iff_metric
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.continuousPreference_of_continuous_utility
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.ClosedContours
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.OpenStrictContours
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.continuousPreference_openStrictContours
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.closedContours_iff_openStrictContours
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.openStrictContours_continuousPreference
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_14c
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_14d
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.SequenceWeakContinuity
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.SequenceStrictContinuity
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_14a
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_14b
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.problem_1_11
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.exists_strict_between
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.dense_orderSeparating
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.represents_of_continuous_connected
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.NonnegativeOrthant
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_15
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_1_15_metric
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.MonotonePreference
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.StrictlyMonotonePreference
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.StrictAllIncreasePreference
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.GloballyInsatiable
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.LocallyInsatiable
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_2_2_monotone
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_2_2_strict
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.monotone_all_representations
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.monotone_of_some_representation
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.strict_all_representations
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.strict_of_some_representation
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.strictlyMonotone_monotone
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.strictlyMonotone_strictAllIncrease
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.locallyInsatiable_iff_open
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.locallyInsatiable_global
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.globallyInsatiable_iff_utility
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.locallyInsatiable_iff_utility
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.RaisedBundle
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.raisedBundle_dist_le
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.strictAllIncrease_locallyInsatiable
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.monotone_locallyInsatiable_strictAllIncrease
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.continuous_strictAllIncrease_monotone
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.problem_2_6
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.UnitSegment
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.LexicographicPreference
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.lexicographic_rational
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.lexicographic_not_representable
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.problem_1_10
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_2_9_forward
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.compact_choice_of_continuous_utility
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.indifference_on_connected_image
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.lemma_2_10
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.monotone_path_crossing
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.StrictRankSeparator
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.dense_strictRankSeparator
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.InteriorRankSet
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.interiorRank_witness
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.interiorRank_between
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.interiorRankSet_countable
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.RationalUnit
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.interiorRanks_orderIso
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.RationalRankValue
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rationalRankValue_bounds
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rationalRankValue_strictMono
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.RankCutSet
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutSet_nonempty
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutSet_bddAbove
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.RankCutUtility
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_nonneg
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_le_one
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_mono
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_upper
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_lower
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_at_rank
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_strict
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_represents
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_attains_rationals
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.continuous_of_dense_rational_range
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.rankCutUtility_continuous
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.continuous_represents_of_continuous_connected
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_2_9
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_2_9_metric
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.Diagonal
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonal_continuous
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.MinCoordinate
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.MaxCoordinate
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.minCoordinate_nonneg
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.minCoordinate_le
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.le_maxCoordinate
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.maxCoordinate_nonneg
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonal_indifference_exists
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonal_weak_iff
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonal_indifferent_iff
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonal_indifference_unique
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonal_indifference_existsUnique
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.DiagonalCoordinate
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonalCoordinate_spec
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.DiagonalUtility
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonalUtility_nonneg
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonalUtility_represents
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonalUtility_diagonal
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.continuous_of_full_nonnegative_range
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.diagonalUtility_continuous
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.proposition_2_9_monotone
#print axioms Kreps.ProducerConsumerSurplus.PreferenceProperties.continuous_representation_strictAllIncrease
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.RationalOn.refl
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.RationalOn.strict_of_not
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.prefContinuous_iff_continuousPreference
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.PrefContinuous.isClosed_contours
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_C_3
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_C_3_relation
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_C_3_needs_rationality
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_C_2
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.lexPref
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_C_1_rational
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_C_1_stronglyMonotone
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_C_1_strictlyConvex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.example_3_C_1_not_representable
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.example_3_C_1_not_continuous
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.extendOrthant
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.extendOrthant_apply
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.extendOrthant_continuous
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.representsOn_extendOrthant
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_C_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_C_1_convex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_C_1_monotone
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.representsOn_comp_strictMono
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.jumpTransform
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.discontinuous_representation
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.utility_strict_of_monotone
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.prefConvex_iff_quasiconcaveOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.prefStrictlyConvex_iff_strictlyQuasiconcaveOn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.flatUtility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_pref_no_concave_utility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_C_4
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.MarshallianDemand
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.mem_marshallianDemand_iff
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.mem_marshallianDemand_iff_isMaxOn
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_1a
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_1b
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.marshallianDemand_zero
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_1c_convex
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.marshallianDemand_subsingleton
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_1c_unique
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.preferenceChoice_exhausts_budget
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_1d
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.SequentialUpper
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.SequentialLower
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.ParametricMaxima
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.parametricMaxima_nonempty
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.parametricMaxima_sequentialUpper
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.sequentialUpper_upperHemicontinuousAt
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.sequentialLower_of_continuous_selections
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.LocalCompactBound
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.ParametricValue
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.parametricValue_eq_of_maximum
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.parametricValue_continuous
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.LocalCompactBound.mono
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.SequentialUpper.isClosed
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.SequentialUpper.isCompact
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.continuous_of_singleton_correspondence
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.SameObjectiveUpperBounds
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.maximum_theorem_auxiliary
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.maximum_theorem
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.sameObjectiveUpperBounds_iff_value_eq
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.PriceIncome
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.ScaleBundle
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.scaleBundle_zero
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.scaleBundle_one
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_scaleBundle
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_pos
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_price_continuous
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.expenditure_joint_continuous
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.BudgetAdjustmentFactor
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.BudgetAdjustment
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetAdjustment_self
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetAdjustment_feasible
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetAdjustment_continuous
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_continuous_selection
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_sequentialLower
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_sequentialUpper
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.budgetSet_localCompactBound
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.IndirectUtility
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.indirectUtility_eq_of_mem
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.indirectUtility_zero
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_3a
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.consumer_maximum_theorem
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_3b
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.marshallianDemand_localCompactBound
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.marshallianDemand_isCompact
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.marshallianDemand_upperHemicontinuous
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_3c
#print axioms Kreps.ProducerConsumerSurplus.ConsumerDemand.proposition_3_3b_unique
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.budgetSet_coord_le
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.isClosed_budgetSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.isCompact_budgetSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.zero_mem_budgetSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.bddAbove_image_budgetSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.le_indirectUtility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_2_i
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.homogeneousZeroCorr_walrasianDemand
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dotProduct_sub_le_euclidDist
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exists_better_affordable
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_2_ii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.walrasLawCorr_walrasianDemand
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_2_iii_convex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_2_iii_unique
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_2_iii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.deriv_nonpos_of_feasible
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.gradientVec_apply
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.ump_kuhn_tucker
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equations_3_D_2_3
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_D_4
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_D_5
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.footnote_3_D_10
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.lagrange_multiplier_marginal_utility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.ump_kuhn_tucker_sufficient
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.ump_kuhn_tucker_sufficient_concave
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_3_i
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_3_ii_wealth
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_3_ii_prices
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.pwDomainSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_pwDomainSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_3_iii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.indirectUtility_eq_kreps
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_D_3_iv
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.indirectUtility_comp
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.empConstraintSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.hicksianDemand
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.expenditure
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.expenditure_eq_supportFn
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.mem_hicksianDemand_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exp_isClosed_nonnegOrthant
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.isClosed_empConstraintSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exp_bddBelow
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.expenditure_nonneg
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exp_dotProduct_pos
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exp_exists_scale_down
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_E_3
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.expenditure_eq_of_mem
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_1_i
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_3_ii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_1_ii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_3_i
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_E_4_convex
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_E_4_unique
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_3_iii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_E_4_utility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_E_4_printed_counterexample
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_2_i
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_2_ii_utility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_2_ii_prices
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exp_convex_strictlyPositive
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_2_iii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.expenditure_le_linear
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_E_1_left
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_E_1_right
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exp_indirectUtility_ge_zero
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_E_4_left
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_E_4_right
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_4
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.compensated_own_price
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_E_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_E_1_lam_pos
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_E_1_counterexample
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.expDomain
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.lt_expenditure_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.expenditure_lt_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exp_indirectUtility_zero_wealth
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exp_continuousAt_indirectUtility_prices
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_E_2_iv
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.hasDerivAt_line
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.hasDerivAt_path
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.hasDerivAt_path_apply
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.eventually_pwDomain
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.hasDerivAt_eq_zero_of_eventually_const
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.walras_deriv_identity
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.homogeneous_deriv_identity
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.priceElasticity
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.wealthElasticity
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.budgetShare
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_E_1
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_E_1_matrix
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_E_1_elasticity
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_E_2
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_E_2_matrix
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_E_3
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_E_3_matrix
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_2_price
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_2_wealth
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_3
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_3_via_homogeneity
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.HomogeneousOneInWealth
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_4_wealthJacobian
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_4
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_E_4_engel
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.WeakAxiom
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.ValuesInOrthant
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.compensatedWealth
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.CompensatedLawOfDemand
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.compensatedWealth_pos
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.weakAxiom_iff_compensated
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_F_1_i
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_F_1_ii
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_F_1
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.own_price_compensated_law
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.figure_2_F_4
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.leontiefDemand
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.leontiefDemand_walras
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.leontiefDemand_homogeneous
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.leontiefDemand_orthant
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.leontiefDemand_weakAxiom
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.own_price_strict_counterexample
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.NegSemidef
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.NegDef
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.PosSemidefMWG
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.PosDefMWG
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.posSemidefMWG_iff_neg
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.posDefMWG_iff_neg
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.NegDef.negSemidef
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.posSemidefMWG_iff_posSemidef
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.posDefMWG_iff_posDef
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.slutskyMatrix
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.slutskyMatrix_eq
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.slutskyMatrix_mulVec
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.hasDerivAt_nonpos_of_right_le
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_F_2
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.slutsky_diag_nonpos
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.giffen_imp_inferior
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.proposition_2_F_3
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_F_7
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.slutsky_det_eq_zero
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.slutsky_not_negDef
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.symmetric_of_two_by_two
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_F_11
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_F_9b
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_F_8
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_F_5
#print axioms Kreps.ProducerConsumerSurplus.ConsumerChoice.exercise_2_F_5_infinitesimal
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.relations_isOpen_strictlyPositive
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.relations_eventually_strictlyPositive
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_empConstraintSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.shephard_lemma
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_G_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dualityDotLin
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.dualityDotLin_apply
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.eventually_hasFDerivAt_expenditure
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_G_2_i
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_G_2_ii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_G_2_iii
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_G_2_iv
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.every_good_has_substitute
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.jacobian_slutsky_comp
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.relations_indirectUtility_gt_zero
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_G_3
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.slutsky_matrix_properties
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.no_rationalization_of_asymmetric_slutsky
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.hicks_le_slutsky_compensation
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_G_4
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.royCounterexampleUtility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.relations_cube_strictMono
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.royCounterexample_demand
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_G_4_printed_counterexample
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_G_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.recoveredSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.HD1OnPos
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.MonotoneOnPos
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.posPrices
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.integ_strictlyPositive_of_le
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.integ_apply_eq_dot
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.integ_concave_le_tangent
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.integ_euler
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.integ_gradient_nonneg
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.integ_supergradient_mem
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_H_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.integ_exists_supergradient
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_H_1_general
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.isClosed_recoveredSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.convex_recoveredSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.recoveredSet_subset_orthant
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.recoveredSet_upward
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.recoveredSet_antitone
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.recoveredSet_ssubset
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.subset_recoveredSet
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.recoveredSet_generates_expenditure
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.moneyMetric
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equivalentVariation
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.compensatingVariation
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.welfare_v_attainable
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.welfare_e_lt_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.welfare_e_le_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.moneyMetric_le_iff
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.moneyMetric_self
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.expenditure_comp
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.footnote_3_I_21
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_I_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_I_2
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.footnote_3_I_22
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.cv_indirectUtility
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.welfare_ranking
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.ev_compare
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.cv_difference
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.footnote_3_I_24
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_I_1_pref
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_I_1
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equation_3_I_7
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.proposition_3_I_2
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_I_11
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.equivalentVariationPW
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.compensatingVariationPW
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_I_12
#print axioms Kreps.ProducerConsumerSurplus.ClassicalDemand.exercise_3_I_6
#print axioms Kreps.ProducerConsumerSurplus.ProfitSupply
#print axioms Kreps.ProducerConsumerSurplus.PriceLine
#print axioms Kreps.ProducerConsumerSurplus.priceLine_dot_sub
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_2_firm
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_2_industry
#print axioms Kreps.ProducerConsumerSurplus.intermediate_supply_eq
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_10a
#print axioms Kreps.ProducerConsumerSurplus.countable_nontrivial_fibers
#print axioms Kreps.ProducerConsumerSurplus.countable_increasing_fibers
#print axioms Kreps.ProducerConsumerSurplus.countable_decreasing_fibers
#print axioms Kreps.ProducerConsumerSurplus.OutputSupply
#print axioms Kreps.ProducerConsumerSurplus.supply_countable_exceptions
#print axioms Kreps.ProducerConsumerSurplus.HicksianGood
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_10b
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_10b_singleton
#print axioms Kreps.ProducerConsumerSurplus.Production.NoFreeLunch
#print axioms Kreps.ProducerConsumerSurplus.Production.InactionPossible
#print axioms Kreps.ProducerConsumerSurplus.Production.FreeDisposal
#print axioms Kreps.ProducerConsumerSurplus.Production.Irreversible
#print axioms Kreps.ProducerConsumerSurplus.Production.NonincreasingReturns
#print axioms Kreps.ProducerConsumerSurplus.Production.NondecreasingReturns
#print axioms Kreps.ProducerConsumerSurplus.Production.ConstantReturns
#print axioms Kreps.ProducerConsumerSurplus.Production.Additive
#print axioms Kreps.ProducerConsumerSurplus.Production.IsConvexCone
#print axioms Kreps.ProducerConsumerSurplus.Production.noFreeLunch_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.freeDisposal_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.inaction_of_nonincreasingReturns
#print axioms Kreps.ProducerConsumerSurplus.Production.nonincreasingReturns_empty
#print axioms Kreps.ProducerConsumerSurplus.Production.constantReturns_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.additive_nsmul
#print axioms Kreps.ProducerConsumerSurplus.Production.nonincreasingReturns_of_convex
#print axioms Kreps.ProducerConsumerSurplus.Production.isConvexCone_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_B_1
#print axioms Kreps.ProducerConsumerSurplus.Production.extendVec
#print axioms Kreps.ProducerConsumerSurplus.Production.extendVec_smul
#print axioms Kreps.ProducerConsumerSurplus.Production.extendVec_add
#print axioms Kreps.ProducerConsumerSurplus.Production.extendVec_inj
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_B_2_general
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_B_2
#print axioms Kreps.ProducerConsumerSurplus.Production.example_5_B_1
#print axioms Kreps.ProducerConsumerSurplus.Production.IsTransformationFunction
#print axioms Kreps.ProducerConsumerSurplus.Production.partialAt
#print axioms Kreps.ProducerConsumerSurplus.Production.MRT
#print axioms Kreps.ProducerConsumerSurplus.Production.mrt_slope
#print axioms Kreps.ProducerConsumerSurplus.Production.isTransformationFunction_halfPlane
#print axioms Kreps.ProducerConsumerSurplus.Production.inputsOf
#print axioms Kreps.ProducerConsumerSurplus.Production.singleOutputSet
#print axioms Kreps.ProducerConsumerSurplus.Production.inputsOf_extendVec
#print axioms Kreps.ProducerConsumerSurplus.Production.mem_singleOutputSet
#print axioms Kreps.ProducerConsumerSurplus.Production.extendVec_inputsOf
#print axioms Kreps.ProducerConsumerSurplus.Production.partialF
#print axioms Kreps.ProducerConsumerSurplus.Production.MRTS
#print axioms Kreps.ProducerConsumerSurplus.Production.exercise_5_B_2
#print axioms Kreps.ProducerConsumerSurplus.Production.exercise_5_B_3
#print axioms Kreps.ProducerConsumerSurplus.Production.exercise_5_B_1
#print axioms Kreps.ProducerConsumerSurplus.Production.figure_5_B_8
#print axioms Kreps.ProducerConsumerSurplus.Production.profitFn
#print axioms Kreps.ProducerConsumerSurplus.Production.profit
#print axioms Kreps.ProducerConsumerSurplus.Production.supply
#print axioms Kreps.ProducerConsumerSurplus.Production.le_profitFn
#print axioms Kreps.ProducerConsumerSurplus.Production.profitFn_le
#print axioms Kreps.ProducerConsumerSurplus.Production.profitFn_eq_coe
#print axioms Kreps.ProducerConsumerSurplus.Production.profitFn_eq_top
#print axioms Kreps.ProducerConsumerSurplus.Production.profitFn_lt_top_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.profit_eq_of_mem_supply
#print axioms Kreps.ProducerConsumerSurplus.Production.profitFn_eq_of_mem_supply
#print axioms Kreps.ProducerConsumerSurplus.Production.mem_supply_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.profit_eq_neg_supportFn
#print axioms Kreps.ProducerConsumerSurplus.Production.supply_eq_neg_supportArgmin
#print axioms Kreps.ProducerConsumerSurplus.Production.bddAbove_iff_bddBelow_neg
#print axioms Kreps.ProducerConsumerSurplus.Production.oneForOneTech
#print axioms Kreps.ProducerConsumerSurplus.Production.example_5_C_profit_oneForOne
#print axioms Kreps.ProducerConsumerSurplus.Production.exercise_5_C_1
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_i
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_ii
#print axioms Kreps.ProducerConsumerSurplus.Production.exercise_5_C_2
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_ii_real
#print axioms Kreps.ProducerConsumerSurplus.Production.nonneg_of_bdd_freeDisposal
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_iii_nonneg
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_iii
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_iii_counterexample
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_iv
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_v_convex
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_v_strict
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vi
#print axioms Kreps.ProducerConsumerSurplus.Production.hotellingCounterexampleSet
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vi_nonconvex_counterexample
#print axioms Kreps.ProducerConsumerSurplus.Production.law_of_supply
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vii_psd
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vii_euler
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vii
#print axioms Kreps.ProducerConsumerSurplus.Production.IncreasingReturns
#print axioms Kreps.ProducerConsumerSurplus.Production.PositiveDecreasingReturns
#print axioms Kreps.ProducerConsumerSurplus.Production.PositiveConstantReturns
#print axioms Kreps.ProducerConsumerSurplus.Production.DecreasingReturns
#print axioms Kreps.ProducerConsumerSurplus.Production.decreasingReturns_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.increasingReturns_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.positiveConstantReturns_iff
#print axioms Kreps.ProducerConsumerSurplus.Production.constantReturns_iff_book
#print axioms Kreps.ProducerConsumerSurplus.Production.constantReturns_iff_positive_and_zero
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_1
#print axioms Kreps.ProducerConsumerSurplus.Production.corollary_9_2
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_3_homogeneity
#print axioms Kreps.ProducerConsumerSurplus.Production.profitFn_zero
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_3_convex
#print axioms Kreps.ProducerConsumerSurplus.Production.ProfitSubgradient
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_3_subgradient
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_4
#print axioms Kreps.ProducerConsumerSurplus.Production.ImprovedCombination
#print axioms Kreps.ProducerConsumerSurplus.Production.dot_pos_of_nonneg_ne_zero
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_5
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_6
#print axioms Kreps.ProducerConsumerSurplus.Production.lemma_9_12
#print axioms Kreps.ProducerConsumerSurplus.Production.corollary_9_13
#print axioms Kreps.ProducerConsumerSurplus.Production.supply_cyclic
#print axioms Kreps.ProducerConsumerSurplus.Production.deriv_cyclic
#print axioms Kreps.ProducerConsumerSurplus.Production.sum_range_cast_id
#print axioms Kreps.ProducerConsumerSurplus.Production.thinCycle
#print axioms Kreps.ProducerConsumerSurplus.Production.thinCycle_bound
#print axioms Kreps.ProducerConsumerSurplus.Production.cyclic_symm
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vii_symm
#print axioms Kreps.ProducerConsumerSurplus.Production.abs_dotProduct_le_norm
#print axioms Kreps.ProducerConsumerSurplus.Production.hotelling_of_continuousAt
#print axioms Kreps.ProducerConsumerSurplus.Production.supply_continuousAt_of_single
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vii_general
#print axioms Kreps.ProducerConsumerSurplus.Production.ssY
#print axioms Kreps.ProducerConsumerSurplus.Production.ssSupply
#print axioms Kreps.ProducerConsumerSurplus.Production.ssSupply_mem_supply
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vii_symm_instance
#print axioms Kreps.ProducerConsumerSurplus.Production.ss_supply_eq
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_5_C_1_vii_general_instance
#print axioms Kreps.ProducerConsumerSurplus.Production.normalizedPlan
#print axioms Kreps.ProducerConsumerSurplus.Production.RecessionProperty
#print axioms Kreps.ProducerConsumerSurplus.Production.FinitePositiveProfit
#print axioms Kreps.ProducerConsumerSurplus.Production.nonpos_of_positive_tests
#print axioms Kreps.ProducerConsumerSurplus.Production.recession_of_finitePositiveProfit
#print axioms Kreps.ProducerConsumerSurplus.Production.norm_normalizedPlan
#print axioms Kreps.ProducerConsumerSurplus.Production.finitePositiveProfit_of_recession
#print axioms Kreps.ProducerConsumerSurplus.Production.recession_iff_finitePositiveProfit
#print axioms Kreps.ProducerConsumerSurplus.Production.RationalizesProduction
#print axioms Kreps.ProducerConsumerSurplus.Production.ProductionInequalities
#print axioms Kreps.ProducerConsumerSurplus.Production.ProductionUpperSet
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_10_bounds
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_10
#print axioms Kreps.ProducerConsumerSurplus.Production.FreeDisposalHull
#print axioms Kreps.ProducerConsumerSurplus.Production.subset_freeDisposalHull
#print axioms Kreps.ProducerConsumerSurplus.Production.freeDisposal_freeDisposalHull
#print axioms Kreps.ProducerConsumerSurplus.Production.convex_freeDisposalHull
#print axioms Kreps.ProducerConsumerSurplus.Production.freeDisposalHull_min
#print axioms Kreps.ProducerConsumerSurplus.Production.freeDisposalHull_eq_add
#print axioms Kreps.ProducerConsumerSurplus.Production.isClosed_freeDisposalHull
#print axioms Kreps.ProducerConsumerSurplus.Production.profit_bound_freeDisposalHull
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_11_rationalizes
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_11
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_11_minimal
#print axioms Kreps.ProducerConsumerSurplus.Production.problem_9_6
#print axioms Kreps.ProducerConsumerSurplus.Production.bounded_profit_upper_section
#print axioms Kreps.ProducerConsumerSurplus.Production.compact_profit_upper_section
#print axioms Kreps.ProducerConsumerSurplus.Production.supply_nonempty_of_locally_finite
#print axioms Kreps.ProducerConsumerSurplus.Production.finitePositiveProfit_eventually
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_7
#print axioms Kreps.ProducerConsumerSurplus.Production.recession_of_compact_generator
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_11_recession
#print axioms Kreps.ProducerConsumerSurplus.Production.profit_continuousOn_of_finite
#print axioms Kreps.ProducerConsumerSurplus.Production.profit_continuousAt_of_locally_finite
#print axioms Kreps.ProducerConsumerSurplus.Production.ProfitUpperSection
#print axioms Kreps.ProducerConsumerSurplus.Production.locally_bounded_profit_upper_sections_of_locally_finite
#print axioms Kreps.ProducerConsumerSurplus.Production.locally_bounded_profit_upper_sections
#print axioms Kreps.ProducerConsumerSurplus.Production.profit_upper_sections_sequentialUpper
#print axioms Kreps.ProducerConsumerSurplus.Production.lemma_9_8
#print axioms Kreps.ProducerConsumerSurplus.Production.proposition_9_9
#print axioms Kreps.ProducerConsumerSurplus.EquivalentVariation
#print axioms Kreps.ProducerConsumerSurplus.CompensatingVariation
#print axioms Kreps.ProducerConsumerSurplus.expenditure_zero_bundle
#print axioms Kreps.ProducerConsumerSurplus.variations_zero
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_9
#print axioms Kreps.ProducerConsumerSurplus.equivalentVariation_indifference
#print axioms Kreps.ProducerConsumerSurplus.compensatingVariation_indifference
#print axioms Kreps.ProducerConsumerSurplus.equivalentVariation_unique
#print axioms Kreps.ProducerConsumerSurplus.compensatingVariation_unique
#print axioms Kreps.ProducerConsumerSurplus.variations_nonneg_of_price_fall
#print axioms Kreps.ProducerConsumerSurplus.variations_nonpos_of_price_rise
#print axioms Kreps.ProducerConsumerSurplus.MarshallianGood
#print axioms Kreps.ProducerConsumerSurplus.HicksianQuantity
#print axioms Kreps.ProducerConsumerSurplus.SingleQuantityOn
#print axioms Kreps.ProducerConsumerSurplus.QuantityOrderedOn
#print axioms Kreps.ProducerConsumerSurplus.NormalGoodOn
#print axioms Kreps.ProducerConsumerSurplus.InferiorGoodOn
#print axioms Kreps.ProducerConsumerSurplus.HicksNormalGoodOn
#print axioms Kreps.ProducerConsumerSurplus.HicksInferiorGoodOn
#print axioms Kreps.ProducerConsumerSurplus.CorrespondingUtilities
#print axioms Kreps.ProducerConsumerSurplus.marshallianGood_eq_hicksianQuantity
#print axioms Kreps.ProducerConsumerSurplus.singleQuantityOn_corresponding_iff
#print axioms Kreps.ProducerConsumerSurplus.quantityOrderedOn_image_iff
#print axioms Kreps.ProducerConsumerSurplus.lemma_12_14
#print axioms Kreps.ProducerConsumerSurplus.quantityOrderedOn_singleton_iff_monotoneOn
#print axioms Kreps.ProducerConsumerSurplus.quantityOrderedOn_singleton_iff_antitoneOn
#print axioms Kreps.ProducerConsumerSurplus.ProducerSurplusChange
#print axioms Kreps.ProducerConsumerSurplus.ConsumerSurplusChange
#print axioms Kreps.ProducerConsumerSurplus.producerSurplusChange_reverse
#print axioms Kreps.ProducerConsumerSurplus.consumerSurplusChange_reverse
#print axioms Kreps.ProducerConsumerSurplus.producerSurplusChange_sum
#print axioms Kreps.ProducerConsumerSurplus.consumerSurplusChange_sum
#print axioms Kreps.ProducerConsumerSurplus.integral_congr_off_countable
#print axioms Kreps.ProducerConsumerSurplus.integral_selections_eq
#print axioms Kreps.ProducerConsumerSurplus.producerSurplusChange_selection_independent
#print axioms Kreps.ProducerConsumerSurplus.hicksian_integral_selection_independent
#print axioms Kreps.ProducerConsumerSurplus.surplus_integral_of_countable_exceptions
#print axioms Kreps.ProducerConsumerSurplus.priceLine_positive
#print axioms Kreps.ProducerConsumerSurplus.expenditure_priceLine_continuousOn
#print axioms Kreps.ProducerConsumerSurplus.hasDerivAt_of_continuous_support
#print axioms Kreps.ProducerConsumerSurplus.hicksian_quantity_support
#print axioms Kreps.ProducerConsumerSurplus.hicksian_selection_antitone
#print axioms Kreps.ProducerConsumerSurplus.integral_of_support_on_interval
#print axioms Kreps.ProducerConsumerSurplus.hicksian_integral_on_interval
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_10d_selection
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_10d
#print axioms Kreps.ProducerConsumerSurplus.corollary_12_11
#print axioms Kreps.ProducerConsumerSurplus.NoIncomeEffectsOn
#print axioms Kreps.ProducerConsumerSurplus.noIncomeEffects_marshallian_eq
#print axioms Kreps.ProducerConsumerSurplus.priceLine_mono
#print axioms Kreps.ProducerConsumerSurplus.indirectUtility_priceLine_antitone
#print axioms Kreps.ProducerConsumerSurplus.indirectUtility_between_endpoint_utilities
#print axioms Kreps.ProducerConsumerSurplus.problem_12_5
#print axioms Kreps.ProducerConsumerSurplus.exists_marshallianGood_selection
#print axioms Kreps.ProducerConsumerSurplus.problem_12_5_exists
#print axioms Kreps.ProducerConsumerSurplus.normal_and_inferior_iff_constant
#print axioms Kreps.ProducerConsumerSurplus.projected_selection_continuousAt
#print axioms Kreps.ProducerConsumerSurplus.hicksian_priceLine_sequentialUpper
#print axioms Kreps.ProducerConsumerSurplus.hicksian_priceLine_local_bound
#print axioms Kreps.ProducerConsumerSurplus.hicksian_priceLine_upperHemicontinuousAt
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_10c
#print axioms Kreps.ProducerConsumerSurplus.walrasian_subtype_mem_iff
#print axioms Kreps.ProducerConsumerSurplus.marshallianGood_eq_subtype_image
#print axioms Kreps.ProducerConsumerSurplus.marshallian_quantity_continuousOn
#print axioms Kreps.ProducerConsumerSurplus.ProductionAssumptions
#print axioms Kreps.ProducerConsumerSurplus.profitSupply_eq_supply
#print axioms Kreps.ProducerConsumerSurplus.exists_outputSupply_selection
#print axioms Kreps.ProducerConsumerSurplus.supply_singleton_off_countable
#print axioms Kreps.ProducerConsumerSurplus.profit_priceLine_continuousOn
#print axioms Kreps.ProducerConsumerSurplus.profit_priceLine_subgradient
#print axioms Kreps.ProducerConsumerSurplus.supply_priceLine_sequentialUpper
#print axioms Kreps.ProducerConsumerSurplus.supply_priceLine_upperHemicontinuousAt
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_3
#print axioms Kreps.ProducerConsumerSurplus.corollary_12_4
#print axioms Kreps.ProducerConsumerSurplus.corollary_12_6
#print axioms Kreps.ProducerConsumerSurplus.outputSupply_eq_derivative
#print axioms Kreps.ProducerConsumerSurplus.problem_12_1
#print axioms Kreps.ProducerConsumerSurplus.CostTechnology
#print axioms Kreps.ProducerConsumerSurplus.CostPlan
#print axioms Kreps.ProducerConsumerSurplus.priceLine_two_goods
#print axioms Kreps.ProducerConsumerSurplus.costTechnology_profit
#print axioms Kreps.ProducerConsumerSurplus.cost_output_mem_iff
#print axioms Kreps.ProducerConsumerSurplus.costTechnology_isClosed
#print axioms Kreps.ProducerConsumerSurplus.costTechnology_eq_image
#print axioms Kreps.ProducerConsumerSurplus.compact_costTechnology_assumptions
#print axioms Kreps.ProducerConsumerSurplus.SmoothTechnology
#print axioms Kreps.ProducerConsumerSurplus.smoothTechnology_assumptions
#print axioms Kreps.ProducerConsumerSurplus.figure_12_2_smooth
#print axioms Kreps.ProducerConsumerSurplus.FlatTechnology
#print axioms Kreps.ProducerConsumerSurplus.flatTechnology_assumptions
#print axioms Kreps.ProducerConsumerSurplus.figure_12_2_flat
#print axioms Kreps.ProducerConsumerSurplus.KinkTechnology
#print axioms Kreps.ProducerConsumerSurplus.kinkTechnology_assumptions
#print axioms Kreps.ProducerConsumerSurplus.figure_12_2_kink
#print axioms Kreps.ProducerConsumerSurplus.GapTechnology
#print axioms Kreps.ProducerConsumerSurplus.gapTechnology_assumptions
#print axioms Kreps.ProducerConsumerSurplus.figure_12_2_gap
#print axioms Kreps.ProducerConsumerSurplus.figure_12_2_gap_missing
#print axioms Kreps.ProducerConsumerSurplus.figure_12_2_crossing_impossible
#print axioms Kreps.ProducerConsumerSurplus.FactorTechnology
#print axioms Kreps.ProducerConsumerSurplus.FactorPlan
#print axioms Kreps.ProducerConsumerSurplus.factorTechnology_assumptions
#print axioms Kreps.ProducerConsumerSurplus.factor_plan_profit
#print axioms Kreps.ProducerConsumerSurplus.factor_technology_profit
#print axioms Kreps.ProducerConsumerSurplus.factor_plan_optimal
#print axioms Kreps.ProducerConsumerSurplus.factor_profit_formula
#print axioms Kreps.ProducerConsumerSurplus.empirical_factor_market
#print axioms Kreps.ProducerConsumerSurplus.empirical_factor_market_optimal
#print axioms Kreps.ProducerConsumerSurplus.notional_factor_market_optimal
#print axioms Kreps.ProducerConsumerSurplus.empirical_supply_area
#print axioms Kreps.ProducerConsumerSurplus.notional_supply_area
#print axioms Kreps.ProducerConsumerSurplus.factor_price_warning
#print axioms Kreps.ProducerConsumerSurplus.figure_12_1_level_areas
#print axioms Kreps.ProducerConsumerSurplus.figure_12_1_signed_areas
#print axioms Kreps.ProducerConsumerSurplus.multivaluedUtility
#print axioms Kreps.ProducerConsumerSurplus.multivalued_denominator_pos
#print axioms Kreps.ProducerConsumerSurplus.multivaluedUtility_continuous
#print axioms Kreps.ProducerConsumerSurplus.multivaluedUtility_local_insatiability
#print axioms Kreps.ProducerConsumerSurplus.multivalued_budget_iff
#print axioms Kreps.ProducerConsumerSurplus.multivalued_utility_bound
#print axioms Kreps.ProducerConsumerSurplus.multivalued_utility_eq_iff
#print axioms Kreps.ProducerConsumerSurplus.multivalued_reference_optimal
#print axioms Kreps.ProducerConsumerSurplus.multivalued_demand_iff
#print axioms Kreps.ProducerConsumerSurplus.problem_12_4
#print axioms Kreps.ProducerConsumerSurplus.problem_12_4_nontrivial
#print axioms Kreps.ProducerConsumerSurplus.problem_12_4_preferences
#print axioms Kreps.ProducerConsumerSurplus.marshallianGood_zero
#print axioms Kreps.ProducerConsumerSurplus.hicksianQuantity_zero
#print axioms Kreps.ProducerConsumerSurplus.globally_inferior_zero
#print axioms Kreps.ProducerConsumerSurplus.marshallianGood_nonneg
#print axioms Kreps.ProducerConsumerSurplus.projected_slutsky
#print axioms Kreps.ProducerConsumerSurplus.income_partial_nonneg
#print axioms Kreps.ProducerConsumerSurplus.hicksian_quantity_deriv_nonpos
#print axioms Kreps.ProducerConsumerSurplus.normal_good_slope_comparison
#print axioms Kreps.ProducerConsumerSurplus.EndowmentIncome
#print axioms Kreps.ProducerConsumerSurplus.endowmentIncome_nonneg
#print axioms Kreps.ProducerConsumerSurplus.endowmentIncome_price_change
#print axioms Kreps.ProducerConsumerSurplus.EndowedEquivalentVariation
#print axioms Kreps.ProducerConsumerSurplus.EndowedCompensatingVariation
#print axioms Kreps.ProducerConsumerSurplus.endowedEquivalentVariation_indifference
#print axioms Kreps.ProducerConsumerSurplus.endowedCompensatingVariation_indifference
#print axioms Kreps.ProducerConsumerSurplus.seller_surplus_net_quantity
#print axioms Kreps.ProducerConsumerSurplus.problem_12_3_consumer
#print axioms Kreps.ProducerConsumerSurplus.buyer_surplus_neg_supply
#print axioms Kreps.ProducerConsumerSurplus.problem_12_3_firm
#print axioms Kreps.ProducerConsumerSurplus.integral_target_comparison
#print axioms Kreps.ProducerConsumerSurplus.integral_target_comparison_inferior
#print axioms Kreps.ProducerConsumerSurplus.figure_12_3_integrand_order
#print axioms Kreps.ProducerConsumerSurplus.proposition_12_15
