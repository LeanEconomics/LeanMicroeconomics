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
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.EReal.Inv
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixMC.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ClassicalDemand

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

end Kreps.Aggregation.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/Prerequisites.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Preference and consumption-domain prerequisites

Selected definitions and elementary results copied or adapted from Chapter 2,
commit `7d496c5`: `Basic`, `OrthantRepresentation`, `Monotonicity`,
`ConvexPreference`, and `ConcaveUtility`. Their economic conventions are unchanged.
Only the ingredients used by consumer demand are included in this independent
chapter package. The mathematical source is Kreps I, Chapters 1-2, pp. 1-44.
-/

namespace Kreps.Aggregation.Consumer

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

end Kreps.Aggregation.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetSets.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Budget sets at positive prices

Kreps I, Section 3.1 and the budget-set arguments in Proposition 3.1, pp. 50-54.
Income is nonnegative and every commodity price is strictly positive. Feasibility
uses weak inequalities, so zero consumption and spending exactly the available
income are included. Nonemptiness, coordinate bounds, closedness and convexity
are established before optimizing any utility.
-/

namespace Kreps.Aggregation.Consumer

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

end Kreps.Aggregation.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Commodities.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Commodities and consumption sets

MWG, Sections 2.B and 2.C, pp. 17–20. A commodity vector is a point of `ℝ^L`, encoded as
`Fin L → ℝ`. The standard consumption set is the nonnegative orthant `ℝ^L_+`; it is convex
(p. 19). The six consumption sets drawn in Figures 2.C.1–2.C.6 are defined for `L = 2`
(good `0` is the horizontal axis, good `1` the vertical axis), and the text's claims on
p. 20 are proved: the sets of Figures 2.C.1, 2.C.4, 2.C.5 and 2.C.6 are convex, and those of
Figures 2.C.2 and 2.C.3 are not.

The orthant is bridged to Kreps' `NonnegativeOrthant` subtype (Kreps I, Chapter 3).
-/

namespace Kreps.Aggregation.ConsumerChoice

/-- **Section 2.C** (MWG, p. 19). The consumption set `ℝ^L_+ = {x ∈ ℝ^L : x_ℓ ≥ 0}`. -/
def nonnegOrthant (L : ℕ) : Set (Fin L → ℝ) := {x | ∀ l, 0 ≤ x l}

/-- Membership in `ℝ^L_+` is the pointwise order `0 ≤ x`. -/
theorem mem_nonnegOrthant_iff {L : ℕ} (x : Fin L → ℝ) : x ∈ nonnegOrthant L ↔ 0 ≤ x :=
  Iff.rfl

/-- Bridge: MWG's `ℝ^L_+` is exactly the carrier of Kreps' `NonnegativeOrthant L`. -/
theorem range_val_nonnegativeOrthant (L : ℕ) :
    Set.range (Subtype.val : Kreps.Aggregation.Consumer.NonnegativeOrthant L → Fin L → ℝ) =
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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WalrasianBudget.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ConsumerChoice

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
theorem image_val_krepsBudgetSet {L : ℕ} (p : Kreps.Aggregation.Consumer.PositivePrices L)
    (y : NNReal) :
    Subtype.val '' Kreps.Aggregation.Consumer.BudgetSet p y = budgetSet p.val (y : ℝ) := by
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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandBasics.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ConsumerChoice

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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/Basic.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Choice, preference, and utility

Kreps I, §1.1, pp. 1-4: feasible choice, finite nonemptiness, choice coherence,
complete and transitive preferences, and equations (1.1)-(1.3).

Choice is extended to the empty menu by the empty set. Nonemptiness is a separate
hypothesis, imposed only on finite nonempty menus in `FiniteNonempty`.
`FeasibleOn` and `CoherentOn` retain restricted menu domains for Problems 1.15-1.16.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/Basic.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ClassicalDemand

open Kreps.Aggregation.ConsumerChoice Kreps.Aggregation.Preference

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

end Kreps.Aggregation.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/AppendixMA.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ConsumerChoice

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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/DualitySupport.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ClassicalDemand

open Kreps.Aggregation.ConsumerChoice Filter Topology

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

end Kreps.Aggregation.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/PrefProperties.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ClassicalDemand

open Kreps.Aggregation.ConsumerChoice Kreps.Aggregation.Preference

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

end Kreps.Aggregation.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/StrictPreference.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Strict preference and indifference

Kreps I, §1.4, Propositions 1.9-1.10, pp. 9-10, and Problem 1.9, p. 26.
The two presentations of rational preference are equivalent: complete, transitive
weak preference, or asymmetric, negatively transitive strict preference.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/CountableUtility.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Countable utility representation

Kreps I, §1.5, Propositions 1.11-1.12, pp. 10-12. Positive summable weights on a
countable separating subset give a utility representation. Conversely, rational
interval witnesses, together with attained minima above rational cutoffs, provide a
countable separating subset of any represented preference. This is the book's
countability argument with the gap case expressed without infimum notation.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousPreference.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Continuous preferences

Kreps I, Definition 1.13 and Proposition 1.14, pp. 13-14; Problem 1.11.
Continuity is expressed by openness of the strict graph. The metric characterization
uses exactly the common-radius condition in the definition. The contour results hold
on any topological space; the sequence equivalences require a sequential space.
-/

open Filter Topology

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/OrthantRepresentation.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Utility representation on the nonnegative orthant

Kreps I, Proposition 1.15, pp. 14-15. Connectedness supplies an intermediate
strict preference, and a countable dense subset supplies the separator required
by Proposition 1.12. This uses the alternative topological argument invited on p. 15.
The conclusion asserts a utility representation, without claiming its continuity.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/Monotonicity.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Monotonicity and insatiability

Kreps I, Section 2.1, pp. 31-32: Definitions 2.1 and 2.3, Proposition 2.2,
and the positive implications in Problem 2.6. Coordinatewise strict increases
are kept distinct from a weak increase with at least one strict coordinate.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/Lexicographic.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Lexicographic preferences have no real utility representation

Kreps I, Problem 1.10, p. 26. On the unit square these preferences are complete
and transitive. A putative representation would put disjoint nonempty utility
intervals above each first coordinate; selecting a rational inside each interval
would inject the uncountable unit interval into the rationals.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousUtility.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Continuous utility and intermediate indifference

Kreps I, the forward direction of Proposition 2.9, the compact-choice consequence
on p. 35, and Lemma 2.10, pp. 36, 38. The connected-image lemma proves the path
crossing result without assuming a continuous numerical representation. It is an
ingredient of that representation construction, not a use of the desired conclusion.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/DensePreferenceRanks.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Countable dense ranks for the general continuous-representation theorem

Kreps I, Proposition 2.9, pp. 35-38. The general proof here uses Cantor's
isomorphism theorem on the interior ranks of a countable dense subset. It handles
attained and unattained extrema without assuming monotonicity. Problem 2.14's
particular recursive assignment is a separate source-map obligation.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/RankCutUtility.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# A bounded utility from dense rational ranks

The construction supporting the general Proposition 2.9 assigns each bundle
the supremum of its lower rational ranks. Adding zero makes every cut nonempty;
the rational scale lies in (0,1), so all cuts are bounded, even at extreme ranks.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from Kreps Chapter 2, `PreferenceProperties/GeneralContinuousRepresentation.lean`,
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# The general continuous-representation theorem

Kreps I, Proposition 2.9, pp. 35-38. Countable dense ranks and their rational
completion give a continuous utility without any monotonicity assumption.
Open strict contours prove continuity at every bundle, including extreme ranks.
The proof works on any separable connected space and is specialized below to
every finite-dimensional nonnegative orthant, including dimension zero.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalBounds.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Every indifference class meets the diagonal

Kreps I, the diagonal construction in Steps 2-3, pp. 37-38. The book brackets
a bundle between the diagonal bundles formed from its minimum and maximum
coordinates. Lemma 2.10 supplies an indifferent diagonal bundle. Positive dimension
is explicit because those coordinate extrema require a nonempty set of goods.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalRepresentation.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# The diagonal continuous representation

Kreps I, Steps 3-5 of the construction on pp. 37-38. Each bundle has a unique
indifferent diagonal coordinate. That coordinate represents the preference and
is continuous. The continuity proof uses open strict contours and the exact
nonnegative range, including its zero endpoint. The extra monotonicity assumptions
remain explicit; this module does not claim the general converse of Proposition 2.9.
-/

namespace Kreps.Aggregation.Preference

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

end Kreps.Aggregation.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from MWG Chapter 3, `MWGClassicalDemand/UtilityRepresentation.lean`,
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ClassicalDemand

open Kreps.Aggregation.ConsumerChoice Kreps.Aggregation.Preference Filter Topology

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
noncomputable def extendOrthant (v : Kreps.Aggregation.Preference.NonnegativeOrthant L → ℝ)
    (x : Fin L → ℝ) : ℝ := v ⟨x ⊔ 0, le_sup_right⟩

/-- On `ℝ^L_+` the extension agrees with the subtype utility. -/
theorem extendOrthant_apply (v : Kreps.Aggregation.Preference.NonnegativeOrthant L → ℝ)
    {x : Fin L → ℝ} (hx : x ∈ nonnegOrthant L) : extendOrthant v x = v ⟨x, hx⟩ := by
  unfold extendOrthant
  congr
  exact sup_eq_left.mpr hx

/-- The extension of a continuous subtype utility is continuous on all of `ℝ^L`. -/
theorem extendOrthant_continuous {v : Kreps.Aggregation.Preference.NonnegativeOrthant L → ℝ}
    (hv : Continuous v) : Continuous (extendOrthant v) :=
  hv.comp ((continuous_pi fun l => (continuous_apply l).max continuous_const).subtype_mk _)

/-- A representation on Kreps's orthant subtype extends to a representation on `ℝ^L_+`. -/
theorem representsOn_extendOrthant {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    {v : Kreps.Aggregation.Preference.NonnegativeOrthant L → ℝ}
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

end Kreps.Aggregation.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/ConsumerProblem.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# The consumer's problem and its basic properties

Kreps I, Proposition 3.1 and Definition 3.2, pp. 52-54. Demand is the full set
of utility-maximizing budget-feasible bundles. Continuous utility guarantees
existence; quasi-concavity gives a convex solution set and strict quasi-concavity
gives uniqueness. Local insatiability implies exhaustion of the budget.
All results permit zero income; none assumes a maximizer as an existence premise.
-/

namespace Kreps.Aggregation.Consumer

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

end Kreps.Aggregation.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/CorrespondenceMaximum.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Correspondences and parametric maxima

Kreps I, Appendix 4, pp. 471-477. The book's upper semicontinuity is the
sequential closed-graph condition. It must not be confused with open-set upper
hemicontinuity in the absence of a local compact bound. These general lemmas
provide the existence and limit steps used in the maximum theorem.
-/

namespace Kreps.Aggregation.Consumer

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

end Kreps.Aggregation.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetContinuity.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Continuity and local boundedness of the budget correspondence

Kreps I, the proof of Proposition 3.3, pp. 55-56. The graph is closed and nearby
budgets lie in a common compact coordinate box. For lower semicontinuity we use
the printed recovery formula `(y'/y) * (p · x)/(p' · x) * x`, with the zero
bundle handled separately. The formula supplies a continuous feasible selection
through every feasible bundle, including the zero-income case.
-/

namespace Kreps.Aggregation.Consumer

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

end Kreps.Aggregation.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/IndirectUtility.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Marshallian demand and indirect utility

Kreps I, Definition 3.2 and Proposition 3.3, pp. 54-56. The budget correspondence
satisfies all hypotheses of the maximum theorem, so demand is nonempty, locally
bounded and upper semicontinuous, and indirect utility is continuous. The domain
includes zero income. On every subset where demand is singleton-valued its
selection is relatively continuous, which includes the book's open subsets.
-/

namespace Kreps.Aggregation.Consumer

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

end Kreps.Aggregation.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UMPBasic.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ClassicalDemand

open Kreps.Aggregation.ConsumerChoice Kreps.Aggregation.Preference Filter Topology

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
      Kreps.Aggregation.Consumer.IndirectUtility
        (fun a : Kreps.Aggregation.Consumer.NonnegativeOrthant L =>
        u a.1) ⟨p, hp⟩ (⟨w, hw⟩ : NNReal) := by
  unfold indirectUtility indirectUtilityOn Kreps.Aggregation.Consumer.IndirectUtility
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
  have hu' : Continuous (fun a : Kreps.Aggregation.Consumer.NonnegativeOrthant L => u a.1) := by
    have := (continuousOn_iff_continuous_domRestrict.mp hcont)
    exact this.comp (continuous_subtype_val.subtype_mk
      fun (a : Kreps.Aggregation.Consumer.NonnegativeOrthant L) => fun l => a.2 l)
  have hK := (Kreps.Aggregation.Consumer.consumer_maximum_theorem hu').2.2.2
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : pwDomainSet L → Kreps.Aggregation.Consumer.PriceIncome L :=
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

end Kreps.Aggregation.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpBasic.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ClassicalDemand

open Kreps.Aggregation.ConsumerChoice Kreps.Aggregation.Preference Filter Topology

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

end Kreps.Aggregation.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandCalculus.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Calculus along price–wealth lines

Supporting lemmas for the differential results of MWG, Sections 2.E–2.F (pp. 27–35). The
book differentiates identities such as `x(αp, αw) - x(p, w) = 0` or `p·x(p, w) = w` "with
respect to" a parameter. Here this is made rigorous: if `(p, w) ↦ x(p, w)` has Fréchet
derivative `D` at `(p, w)`, then along the line `t ↦ (p + t v, w + t c)` the demand has
derivative `D(v, c)`; and an identity holding on the open domain `p ≫ 0, w > 0` holds for all
`t` near `0`, so its derivative vanishes.
-/

namespace Kreps.Aggregation.ConsumerChoice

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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Aggregation.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Implications of homogeneity and Walras' law for price and wealth effects

MWG, Section 2.E, pp. 27–28: Propositions 2.E.1–2.E.3 (equations (2.E.1)–(2.E.7)), the
elasticity forms, and Exercise 2.E.2 (p. 28). Demand is differentiable at the point in
question, in the Fréchet sense (`HasFDerivAt` of `(p, w) ↦ x(p, w)`), at an interior point
`p ≫ 0`, `w > 0`. Elasticities are taken where `x_ℓ(p, w) ≠ 0`, where they are defined.
-/

namespace Kreps.Aggregation.ConsumerChoice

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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WeakAxiom.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ConsumerChoice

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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/MatrixDefiniteness.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Negative and positive (semi)definite matrices

MWG, Mathematical Appendix, Definition M.D.1 (p. 935), and footnote 11 of Chapter 2 (p. 34):
definiteness does not presuppose symmetry. A real square matrix `M` is negative semidefinite
if `z·Mz ≤ 0` for all `z`, negative definite if `z·Mz < 0` for all `z ≠ 0`, and positive
(semi)definite with the inequalities reversed. `M` is positive (semi)definite iff `-M` is
negative (semi)definite (p. 935). For symmetric matrices the notions agree with Mathlib's
`Matrix.PosDef` and `Matrix.PosSemidef` (bridges below).
-/

namespace Kreps.Aggregation.ConsumerChoice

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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Slutsky.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ConsumerChoice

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

end Kreps.Aggregation.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/RelationsBasic.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.ClassicalDemand

open Kreps.Aggregation.ConsumerChoice Kreps.Aggregation.Preference Filter Topology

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
    Kreps.Aggregation.ConsumerChoice.hessianMatrix
      (fun q => expenditure u q ub) p = jacobian D := by
  have heq :
      (fun y => gradientVec (fderiv ℝ (fun q => expenditure u q ub) y)) =ᶠ[𝓝 p] hf := by
    filter_upwards [eventually_hasFDerivAt_expenditure hu hq hhf hp] with y hy
    rw [hy.fderiv, gradientVec_dualityDotCLM]
  rw [Kreps.Aggregation.ConsumerChoice.hessianMatrix, (hD.congr_of_eventuallyEq heq).fderiv]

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

end Kreps.Aggregation.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from MWG Chapter 17 `ShapleyFolkman.lean` at commit `1d3b13b`.
The unused economics import is replaced by Mathlib tactics.

# The Shapley-Folkman theorem and the convexifying effect of replication
(MWG Section 17.I, pp. 627-629)

Section 17.I asserts (p. 628) that "for any `p ≫ 0` and whatever the number of commodities, as
`r → ∞` the per-replica excess demand `z_{ir}(p)` of type `i` converges as a set to the convex
hull of `zᵢ(p)`", where `z_{ir}(p) = (1/r)(zᵢ(p) + ⋯ + zᵢ(p))` (`r` terms). The book gives the
argument only for two demand points (the integers `a_r` with `|a_r/r - α| ≤ 1/r`). The general
statement is a consequence of the **Shapley-Folkman theorem** (Starr 1969, cited in footnote
72), proved here from Carathéodory's theorem (Mathlib's `eq_pos_convex_span_of_mem_convexHull`):

* `shapley_folkman`: in a real vector space of dimension `N`, if `xₖ ∈ conv Sₖ` for finitely many
  sets `Sₖ`, there are `yₖ ∈ conv Sₖ` with `∑ₖ yₖ = ∑ₖ xₖ` and `yₖ ∈ Sₖ` for all but at most
  `N` indices `k`. The proof lifts `Sₖ` to `Sₖ × {eₖ} ⊆ E × ℝ^K`, applies Carathéodory there, and
  counts with the affine dimension of the hyperplane `∑ₖ cₖ = 1` (`dim E + K - 1`).
* `perReplicaSet Z r = (1/r)(Z + ⋯ + Z)`; `perReplicaSet_subset_convexHull`;
  `convexHull_near_perReplica` (every point of `conv Z` is within `N·diam Z / r` of
  `perReplicaSet Z r`) and `tendsto_hausdorffDist_perReplica` (Hausdorff convergence to `conv Z`
  for bounded `Z`).
* The book's two-point argument (p. 628): `exists_nat_near` (`a_r`), `twoPoint_mem_perReplica`,
  `twoPoint_near`.
-/

namespace Kreps.Aggregation.Convexification

open Module Filter Topology

/-! ### The Shapley-Folkman theorem -/

open Classical in
/-- **The Shapley-Folkman theorem** (Starr 1969, MWG footnote 72, p. 628; the general fact
behind "this convexifying property is completely general", p. 628). Let `E` be a real vector
space of finite dimension `N` and `Sₖ ⊆ E` finitely many sets. If `xₖ ∈ conv Sₖ` for every `k`,
then there are `yₖ ∈ conv Sₖ` with `∑ₖ yₖ = ∑ₖ xₖ` such that `yₖ ∈ Sₖ` for all but at most `N`
indices. -/
theorem shapley_folkman {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {κ : Type*} [Fintype κ] (S : κ → Set E) (x : κ → E)
    (hx : ∀ k, x k ∈ convexHull ℝ (S k)) :
    ∃ y : κ → E, (∀ k, y k ∈ convexHull ℝ (S k)) ∧ ∑ k, y k = ∑ k, x k ∧
      (Finset.univ.filter fun k => y k ∉ S k).card ≤ finrank ℝ E := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨x, hx, rfl, by simp⟩
  set n : ℕ := Fintype.card κ with hn_def
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  set e : κ → κ → ℝ := fun k => Pi.single k 1 with he
  set T : Set (E × (κ → ℝ)) := ⋃ k, S k ×ˢ {e k} with hT
  have hlift : ∀ k, (x k, e k) ∈ convexHull ℝ T := by
    intro k
    have h1 : (x k, e k) ∈ convexHull ℝ (S k ×ˢ {e k}) := by
      rw [convexHull_prod, convexHull_singleton]
      exact ⟨hx k, Set.mem_singleton _⟩
    exact convexHull_mono (Set.subset_iUnion (fun k => S k ×ˢ {e k}) k) h1
  have hP : (∑ k, (n : ℝ)⁻¹ • (x k, e k)) ∈ convexHull ℝ T := by
    refine (convex_convexHull ℝ T).sum_mem (fun _ _ => inv_nonneg.2 hn.le) ?_ fun k _ => hlift k
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
    exact mul_inv_cancel₀ hn.ne'
  obtain ⟨ι, _, z, w, hzT, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hP
  have hmem : ∀ j, ∃ k, (z j).1 ∈ S k ∧ (z j).2 = e k := by
    intro j
    have h := hzT ⟨j, rfl⟩
    rw [hT, Set.mem_iUnion] at h
    obtain ⟨k, hk1, hk2⟩ := h
    exact ⟨k, hk1, hk2⟩
  choose kk hkS hke using hmem
  -- second components: the weights of the points lifted from `Sₖ` add up to `1/n`
  have hsnd : ∑ j, w j • (z j).2 = ∑ k, (n : ℝ)⁻¹ • e k := by
    have := congrArg Prod.snd hwz
    simpa only [Prod.snd_sum, Prod.smul_snd] using this
  have hfib : ∀ k, ∑ j ∈ Finset.univ.filter (fun j => kk j = k), w j = (n : ℝ)⁻¹ := by
    intro k
    have h := congrFun hsnd k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    rw [← h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hke j]
    by_cases hj : kk j = k
    · simp [hj, he]
    · simp [hj, Ne.symm hj, he]
  have hfst : ∑ j, w j • (z j).1 = (n : ℝ)⁻¹ • ∑ k, x k := by
    have := congrArg Prod.fst hwz
    simp only [Prod.fst_sum, Prod.smul_fst] at this
    rw [this, Finset.smul_sum]
  set J : κ → Finset ι := fun k => Finset.univ.filter (fun j => kk j = k) with hJ
  set y : κ → E := fun k => ∑ j ∈ J k, ((n : ℝ) * w j) • (z j).1 with hy
  -- each `J k` is nonempty, and `y k ∉ S k` forces `|J k| ≥ 2`
  have hJne : ∀ k, (J k).Nonempty := by
    intro k
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h : ∑ j ∈ J k, w j = (n : ℝ)⁻¹ := hfib k
    simp only [h0, Finset.sum_empty] at h
    exact (inv_pos.2 hn).ne h
  have hbad : ∀ k, y k ∉ S k → 2 ≤ (J k).card := by
    intro k hk
    by_contra hlt
    push Not at hlt
    have h1 : (J k).card = 1 := by
      have := Finset.card_pos.2 (hJne k)
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
    have hjk : kk j = k := by
      have : j ∈ J k := by rw [hj]; exact Finset.mem_singleton_self j
      exact (Finset.mem_filter.1 this).2
    have hwj : w j = (n : ℝ)⁻¹ := by
      have h : ∑ j ∈ J k, w j = (n : ℝ)⁻¹ := hfib k
      simpa [hj] using h
    apply hk
    simp only [hy, hj, Finset.sum_singleton, hwj, mul_inv_cancel₀ hn.ne', one_smul]
    exact hjk ▸ hkS j
  -- the dimension count: `|ι| ≤ dim E + n`
  have hcard : Fintype.card ι ≤ finrank ℝ E + n := by
    let φ : (E × (κ → ℝ)) →ₗ[ℝ] ℝ :=
      (∑ k : κ, (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ)).comp (LinearMap.snd ℝ E (κ → ℝ))
    have hφz : ∀ j, φ (z j) = 1 := by
      intro j
      simp [φ, hke j, he, Pi.single_apply]
    have hspan : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker φ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
      simp [vsub_eq_sub, hφz]
    have hι : 0 < Fintype.card ι := by
      rcases isEmpty_or_nonempty ι with h | h
      · simp at hw1
      · exact Fintype.card_pos
    obtain ⟨j₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 hι
    have hv := hai.finrank_vectorSpan (n := Fintype.card ι - 1) (by omega)
    have hmono := Submodule.finrank_mono hspan
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : 1 ≤ finrank ℝ (LinearMap.range φ) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [Submodule.finrank_eq_zero] at h0
      have h := LinearMap.mem_range_self φ (z j₀)
      rw [h0, Submodule.mem_bot, hφz] at h
      exact one_ne_zero h
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hrk
    omega
  refine ⟨y, fun k => ?_, ?_, ?_⟩
  · refine (convex_convexHull ℝ (S k)).sum_mem (fun j _ => mul_nonneg hn.le (hw0 j).le) ?_ ?_
    · rw [← Finset.mul_sum, hfib k, mul_inv_cancel₀ hn.ne']
    · intro j hj
      have : kk j = k := (Finset.mem_filter.1 hj).2
      exact subset_convexHull ℝ _ (this ▸ hkS j)
  · calc ∑ k, y k = ∑ j, ((n : ℝ) * w j) • (z j).1 :=
          Finset.sum_fiberwise Finset.univ kk fun j => ((n : ℝ) * w j) • (z j).1
      _ = (n : ℝ) • ∑ j, w j • (z j).1 := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
      _ = ∑ k, x k := by rw [hfst, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · have hge : ∀ k ∈ Finset.univ, 1 + (if y k ∉ S k then 1 else 0) ≤ (J k).card := by
      intro k _
      by_cases h : y k ∉ S k
      · simp only [h, not_false_eq_true, ↓reduceIte]
        exact hbad k h
      · simp only [h, ↓reduceIte, add_zero]
        exact Finset.card_pos.2 (hJne k)
    have hsum := Finset.sum_le_sum hge
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hsum
    have hfibcard : Fintype.card ι = ∑ k, (J k).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun j _ => Finset.mem_univ (kk j)
    omega

/-! ### Per-replica sets -/

/-- **Section 17.I** (MWG, p. 628). The per-replica average of `r` copies of a set:
`(1/r)(Z + ⋯ + Z) = {(1/r)(z₁ + ⋯ + z_r) : zₖ ∈ Z}` (the sum has `r` terms). -/
def perReplicaSet {E : Type*} [AddCommGroup E] [Module ℝ E] (Z : Set E) (r : ℕ) : Set E :=
  {y | ∃ z : Fin r → E, (∀ k, z k ∈ Z) ∧ y = (r : ℝ)⁻¹ • ∑ k, z k}

/-- **Section 17.I** (MWG, p. 628). For `r ≥ 1`, `(1/r)(Z + ⋯ + Z) ⊆ conv Z`. -/
theorem perReplicaSet_subset_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (Z : Set E)
    {r : ℕ} (hr : 0 < r) : perReplicaSet Z r ⊆ convexHull ℝ Z := by
  rintro _ ⟨z, hz, rfl⟩
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [Finset.smul_sum]
  refine (convex_convexHull ℝ Z).sum_mem (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) ?_
    fun k _ => subset_convexHull ℝ Z (hz k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hr'

/-- **Section 17.I** (MWG, p. 628), via the Shapley-Folkman theorem. In a finite-dimensional
normed space, every point of the convex hull of a bounded set `Z` lies within
`(dim E)·diam Z / r` of the per-replica set `(1/r)(Z + ⋯ + Z)`. -/
theorem convexHull_near_perReplica {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Z : Set E} (hZ : Bornology.IsBounded Z) {r : ℕ} (hr : 0 < r)
    {y : E} (hy : y ∈ convexHull ℝ Z) :
    ∃ y' ∈ perReplicaSet Z r, ‖y - y'‖ ≤ finrank ℝ E * Metric.diam Z / r := by
  classical
  obtain ⟨v, hv, hsum, hcard⟩ := shapley_folkman (fun _ : Fin r => Z) (fun _ => y) fun _ => hy
  have hZne : Z.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, convexHull_empty] at hy
    exact hy
  obtain ⟨z0, hz0⟩ := hZne
  set z : Fin r → E := fun k => if v k ∈ Z then v k else z0 with hzdef
  have hz : ∀ k, z k ∈ Z := fun k => by
    by_cases h : v k ∈ Z
    · simp only [hzdef, h, ↓reduceIte]
    · simp only [hzdef, h, ↓reduceIte, hz0]
  refine ⟨(r : ℝ)⁻¹ • ∑ k, z k, ⟨z, hz, rfl⟩, ?_⟩
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hy_eq : y = (r : ℝ)⁻¹ • ∑ k, v k := by
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hr', one_smul]
  have hbd : Bornology.IsBounded (convexHull ℝ Z) := isBounded_convexHull.2 hZ
  have hterm : ∀ k, ‖v k - z k‖ ≤ if v k ∉ Z then Metric.diam Z else 0 := by
    intro k
    by_cases h : v k ∈ Z
    · simp [hzdef, h]
    · simp only [hzdef, h, ↓reduceIte, not_false_eq_true]
      rw [← dist_eq_norm, ← convexHull_diam]
      exact Metric.dist_le_diam_of_mem hbd (hv k) (subset_convexHull ℝ Z hz0)
  have hdiam : 0 ≤ Metric.diam Z := Metric.diam_nonneg
  have hcard' : ((Finset.univ.filter fun k => v k ∉ Z).card : ℝ) ≤ finrank ℝ E := by
    exact_mod_cast hcard
  calc ‖y - (r : ℝ)⁻¹ • ∑ k, z k‖ = (r : ℝ)⁻¹ * ‖∑ k, (v k - z k)‖ := by
        rw [hy_eq, ← smul_sub, norm_smul, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_inv,
          Nat.abs_cast]
    _ ≤ (r : ℝ)⁻¹ * ∑ k, (if v k ∉ Z then Metric.diam Z else 0) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hterm k)
    _ = (r : ℝ)⁻¹ * ((Finset.univ.filter fun k => v k ∉ Z).card * Metric.diam Z) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ)⁻¹ * (finrank ℝ E * Metric.diam Z) := by gcongr
    _ = finrank ℝ E * Metric.diam Z / r := by ring

/-- **Section 17.I** (MWG, p. 628). As `r → ∞`, the per-replica set `(1/r)(Z + ⋯ + Z)` of a
bounded set `Z` in a finite-dimensional normed space converges to `conv Z` in the Hausdorff
distance ("converges as a set to the convex hull"). -/
theorem tendsto_hausdorffDist_perReplica {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Z : Set E} (hZ : Bornology.IsBounded Z) :
    Tendsto (fun r : ℕ => Metric.hausdorffDist (perReplicaSet Z r) (convexHull ℝ Z)) atTop
      (𝓝 0) := by
  set C : ℝ := finrank ℝ E * Metric.diam Z with hC
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) Metric.diam_nonneg
  have hle : ∀ᶠ r : ℕ in atTop,
      Metric.hausdorffDist (perReplicaSet Z r) (convexHull ℝ Z) ≤ C / r := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    refine Metric.hausdorffDist_le_of_mem_dist (div_nonneg hC0 (Nat.cast_nonneg _)) ?_ ?_
    · intro y hy
      refine ⟨y, perReplicaSet_subset_convexHull Z hr hy, ?_⟩
      rw [dist_self]
      exact div_nonneg hC0 (Nat.cast_nonneg _)
    · intro y hy
      obtain ⟨y', hy', hd⟩ := convexHull_near_perReplica hZ hr hy
      exact ⟨y', hy', by rw [dist_eq_norm]; exact hd⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => Metric.hausdorffDist_nonneg) hle
    (tendsto_const_div_atTop_nhds_zero_nat C)

/-! ### The book's two-point argument (p. 628) -/

/-- A sum over `Fin r` of a two-valued expression: `∑ₖ (if k < a then u else v) =
a • u + (r - a) • v` for `a ≤ r`. -/
theorem sum_fin_ite_lt {M : Type*} [AddCommMonoid M] {r a : ℕ} (har : a ≤ r) (u v : M) :
    ∑ k : Fin r, (if (k : ℕ) < a then u else v) = a • u + (r - a) • v := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < a then u else v) r,
    ← Finset.sum_range_add_sum_Ico _ har]
  have h1 : ∑ k ∈ Finset.range a, (if k < a then u else v) = a • u := by
    rw [Finset.sum_congr rfl (g := fun _ => u) fun k hk => by
      simp [Finset.mem_range.1 hk], Finset.sum_const,
      Finset.card_range]
  have h2 : ∑ k ∈ Finset.Ico a r, (if k < a then u else v) = (r - a) • v := by
    rw [Finset.sum_congr rfl (g := fun _ => v) fun k hk => by
      simp [not_lt.2 (Finset.mem_Ico.1 hk).1],
      Finset.sum_const, Nat.card_Ico]
  rw [h1, h2]

/-- **Section 17.I** (MWG, p. 628). For any `α ∈ [0, 1]` and integer `r ≥ 1` there is an integer
`a_r ∈ [0, r]` with `|a_r/r - α| ≤ 1/r`. -/
theorem exists_nat_near {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {r : ℕ} (hr : 0 < r) :
    ∃ a : ℕ, a ≤ r ∧ |(a : ℝ) / r - α| ≤ 1 / r := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hαr : 0 ≤ α * r := mul_nonneg hα0 hrpos.le
  refine ⟨⌊α * r⌋₊, ?_, ?_⟩
  · have h1 : (⌊α * r⌋₊ : ℝ) ≤ r :=
      (Nat.floor_le hαr).trans (by nlinarith)
    exact_mod_cast h1
  · have h1 := Nat.floor_le hαr
    have h2 := Nat.lt_floor_add_one (α * r)
    have heq : (⌊α * r⌋₊ : ℝ) / r - α = (⌊α * r⌋₊ - α * r) / r := by field_simp
    rw [heq, abs_div, abs_of_pos hrpos]
    gcongr
    rw [abs_le]
    constructor <;> linarith

/-- **Section 17.I** (MWG, p. 628). Putting `a_r` consumers at `x₁` and `r - a_r` at `x'₁`
gives the per-replica consumption `(a_r/r)x₁ + (1 - a_r/r)x'₁ ∈ (1/r)({x₁, x'₁} + ⋯)`. -/
theorem twoPoint_mem_perReplica {E : Type*} [AddCommGroup E] [Module ℝ E] (x₁ x₁' : E) {r a : ℕ}
    (hr : 0 < r) (har : a ≤ r) :
    ((a : ℝ) / r) • x₁ + (1 - (a : ℝ) / r) • x₁' ∈ perReplicaSet {x₁, x₁'} r := by
  classical
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  refine ⟨fun k => if (k : ℕ) < a then x₁ else x₁', fun k => ?_, ?_⟩
  · by_cases h : (k : ℕ) < a
    · simp [h]
    · simp [h]
  · rw [sum_fin_ite_lt har, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_sub har, smul_add, smul_smul, smul_smul]
    congr 2
    · field_simp
    · field_simp

/-- **Section 17.I** (MWG, p. 628). The per-replica consumption of `twoPoint_mem_perReplica`
is within `‖x₁ - x'₁‖/r` of `αx₁ + (1 - α)x'₁`: "by taking `r` large enough, comes as close to
`αx₁ + (1 - α)x'₁` as we wish". -/
theorem twoPoint_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x₁ x₁' : E)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {r : ℕ} (hr : 0 < r) :
    ∃ y ∈ perReplicaSet {x₁, x₁'} r,
      ‖y - (α • x₁ + (1 - α) • x₁')‖ ≤ ‖x₁ - x₁'‖ / r := by
  obtain ⟨a, har, hnear⟩ := exists_nat_near hα0 hα1 hr
  refine ⟨_, twoPoint_mem_perReplica x₁ x₁' hr har, ?_⟩
  have heq : ((a : ℝ) / r) • x₁ + (1 - (a : ℝ) / r) • x₁' - (α • x₁ + (1 - α) • x₁') =
      ((a : ℝ) / r - α) • (x₁ - x₁') := by module
  rw [heq, norm_smul, Real.norm_eq_abs]
  calc |(a : ℝ) / r - α| * ‖x₁ - x₁'‖ ≤ 1 / r * ‖x₁ - x₁'‖ :=
        mul_le_mul_of_nonneg_right hnear (norm_nonneg _)
    _ = ‖x₁ - x₁'‖ / r := by ring

end Kreps.Aggregation.Convexification

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Minkowski aggregation and convexification

Kreps, Proposition 13.10(a,b), pp. 320–324. The finite-dimensional Shapley–Folkman
proof is copied from the repository's MWG Chapter 17 and applied to Minkowski sums.
The statements also cover empty component sets and an empty index type.
-/

namespace Kreps.Aggregation

open scoped Pointwise

/-- **Proposition 13.10(a)** (Kreps, p. 320): convex hull commutes with finite
Minkowski summation. -/
theorem proposition_13_10_a {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (X : ι → Set E) :
    convexHull ℝ (∑ i, X i) = ∑ i, convexHull ℝ (X i) :=
  convexHull_sum Finset.univ X

open Classical in
/-- **Proposition 13.10(b)** (Kreps, p. 320): at most the ambient dimension many
summands of a convexified aggregate need to be drawn outside their original sets. -/
theorem proposition_13_10_b {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) {x : E}
    (hx : x ∈ convexHull ℝ (∑ i, X i)) :
    ∃ y : ι → E, (∀ i, y i ∈ convexHull ℝ (X i)) ∧ ∑ i, y i = x ∧
      (Finset.univ.filter fun i => y i ∉ X i).card ≤ Module.finrank ℝ E := by
  rw [proposition_13_10_a] at hx
  obtain ⟨z, hz, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hx
  exact Convexification.shapley_folkman X z (fun i => hz (Finset.mem_univ i))

/-- A radius certificate in **Definition 13.9** (Kreps, p. 320). Every point of the
convex hull is a convex combination of original points within radius `r`. Keeping
certificates explicit avoids presupposing that an infimum radius is attained. -/
def InnerRadiusBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (r : ℝ) : Prop :=
  ∀ x ∈ convexHull ℝ X, x ∈ convexHull ℝ (X ∩ Metric.closedBall x r)

/-- Convex sets have inner-radius certificate zero (Kreps, p. 320). -/
theorem innerRadiusBound_zero_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : Convex ℝ X) : InnerRadiusBound X 0 := by
  intro x hx
  apply subset_convexHull ℝ
  exact ⟨(hX.convexHull_eq ▸ hx), by simp⟩

/-- **Proposition 13.10(c)** (Kreps, p. 320), in radius-certificate form. Any bound
for sums of at most `dim E` individual radii bounds the aggregate radius. Taking the
sum of the largest such radii gives the book's order-statistic formulation. -/
theorem proposition_13_10_c {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) (r : ι → ℝ) (R : ℝ)
    (hr : ∀ i, InnerRadiusBound (X i) (r i))
    (hR : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → ∑ i ∈ t, r i ≤ R) :
    InnerRadiusBound (∑ i, X i) R := by
  classical
  intro x hx
  obtain ⟨y, hy, hsum, hcard⟩ := proposition_13_10_b X hx
  let T : ι → Set E := fun i => if y i ∈ X i then {y i} else X i ∩ Metric.closedBall (y i) (r i)
  have hyT : ∀ i, y i ∈ convexHull ℝ (T i) := by
    intro i
    by_cases hi : y i ∈ X i
    · simp [T, hi]
    · simpa [T, hi] using hr i (y i) (hy i)
  have hsumT : x ∈ convexHull ℝ (∑ i, T i) := by
    rw [proposition_13_10_a]
    exact (Set.mem_finsetSum _ _ _).mpr ⟨y, fun _ => hyT _, hsum⟩
  apply convexHull_mono (s := ∑ i, T i) (t := (∑ i, X i) ∩ Metric.closedBall x R) ?_ hsumT
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hz
  have hwT : ∀ i, w i ∈ T i := fun i => hw (Finset.mem_univ i)
  have hwX : ∀ i, w i ∈ X i := by
    intro i
    by_cases hi : y i ∈ X i
    · have hwi : w i = y i := by simpa [T, hi] using hwT i
      rwa [hwi]
    · exact (show w i ∈ X i ∩ Metric.closedBall (y i) (r i) by
        simpa [T, hi] using hwT i).1
  refine ⟨(Set.mem_finsetSum _ _ _).mpr ⟨w, fun _ => hwX _, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← hsum, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i, (w i - y i)‖ ≤ ∑ i, ‖w i - y i‖ := norm_sum_le _ _
    _ ≤ ∑ i, if y i ∉ X i then r i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : y i ∈ X i
      · have hwi : w i = y i := by simpa [T, hi] using hwT i
        simp [hwi, hi]
      · have hwi := (show w i ∈ X i ∩ Metric.closedBall (y i) (r i) by
          simpa [T, hi] using hwT i).2
        simpa [hi, Metric.mem_closedBall, dist_eq_norm] using hwi
    _ = ∑ i ∈ Finset.univ.filter (fun i => y i ∉ X i), r i := by rw [Finset.sum_filter]
    _ ≤ R := hR _ hcard

/-- **Corollary 13.11**, unscaled part (Kreps, p. 320). A common radius bound `B`
gives the dimension-times-`B` bound for every finite heterogeneous aggregate. -/
theorem corollary_13_11_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ i, InnerRadiusBound (X i) B) :
    InnerRadiusBound (∑ i, X i) (Module.finrank ℝ E * B) := by
  apply proposition_13_10_c X (fun _ => B) _ hX
  intro t ht
  simpa using mul_le_mul_of_nonneg_right (show (t.card : ℝ) ≤ Module.finrank ℝ E by
    exact_mod_cast ht) hB

/-- Scaling a radius certificate scales its bound by the nonnegative scalar
(Kreps, the justification following Corollary 13.11, p. 320). -/
theorem innerRadiusBound_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r c : ℝ} (hc : 0 ≤ c) (hX : InnerRadiusBound X r) :
    InnerRadiusBound (c • X) (c * r) := by
  intro x hx
  rw [convexHull_smul] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hcy : c • y ∈ convexHull ℝ (c • (X ∩ Metric.closedBall y r)) := by
    rw [convexHull_smul]
    exact ⟨y, hX y hy, rfl⟩
  apply convexHull_mono (s := c • (X ∩ Metric.closedBall y r)) ?_ hcy
  rintro z ⟨w, hw, rfl⟩
  refine ⟨⟨w, hw.1, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2) hc

/-- **Corollary 13.11**, per-capita part (Kreps, p. 320). Finite heterogeneous sums
with uniform radius bound `B` have averaged radius at most `dim E * B / n`. -/
theorem corollary_13_11_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (X : Fin n → Set E) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ i, InnerRadiusBound (X i) B) :
    InnerRadiusBound ((n : ℝ)⁻¹ • ∑ i, X i) (Module.finrank ℝ E * B / n) := by
  simpa [div_eq_mul_inv, mul_comm] using
    innerRadiusBound_smul (inv_nonneg.mpr (Nat.cast_nonneg n)) (corollary_13_11_sum X hB hX)

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/05_Production/MWGProduction/Basic.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.Production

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

end Kreps.Aggregation.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/05_Production/MWGProduction/Profit.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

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

namespace Kreps.Aggregation.Production

open Kreps.Aggregation.ClassicalDemand Kreps.Aggregation.ConsumerChoice Filter Topology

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

end Kreps.Aggregation.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `MicroeconomicTheory/05_Production/MWGProduction/Aggregation.lean`
at commit `1d3b13b`; imports and namespaces adapted for Chapter 13.

# Aggregation (MWG Section 5.E, pp. 147-149)

For production sets `Y₁, …, Y_J ⊆ ℝ^L`: the aggregate production set `Y = Y₁ + ⋯ + Y_J` and the
aggregate supply correspondence `Σ_j y_j(p)`.

* **Proposition 5.E.1** (i) `π*(p) = Σ_j π_j(p)` (`proposition_5_E_1_i`, in `[-∞, +∞]` for
  nonempty `Y_j`; real form `proposition_5_E_1_i_real`) and (ii) `y*(p) = Σ_j y_j(p)`
  (`proposition_5_E_1_ii`), for every price vector and without convexity (**Exercise 5.E.2**).
* The aggregate law of supply and the symmetry and semidefiniteness of `Σ_j Dy_j(p)` (p. 147).
* **Exercise 5.E.1** (the differentiable proof of (ii)) and **Exercise 5.E.3**, which as printed
  (prices `p ≫ 0`) fails like Proposition 5.C.1(iii); corrected forms are proved.
-/

namespace Kreps.Aggregation.Production

open Kreps.Aggregation.ClassicalDemand Kreps.Aggregation.ConsumerChoice Filter Topology

variable {L J : ℕ}

/-- **Section 5.E** (MWG, p. 147). The aggregate production set `Y₁ + ⋯ + Y_J`. -/
def aggSet (Ys : Fin J → Set (Fin L → ℝ)) : Set (Fin L → ℝ) :=
  {y | ∃ ys : Fin J → Fin L → ℝ, (∀ j, ys j ∈ Ys j) ∧ y = ∑ j, ys j}

/-- **Section 5.E** (MWG, p. 147). The aggregate supply correspondence `Σ_j y_j(p)`. -/
def aggSupply (Ys : Fin J → Set (Fin L → ℝ)) (p : Fin L → ℝ) : Set (Fin L → ℝ) :=
  {y | ∃ ys : Fin J → Fin L → ℝ, (∀ j, ys j ∈ supply (Ys j) p) ∧ y = ∑ j, ys j}

theorem dotProduct_finset_sum (p : Fin L → ℝ) (ys : Fin J → Fin L → ℝ) :
    p ⬝ᵥ ∑ j, ys j = ∑ j, p ⬝ᵥ ys j := by
  simp only [dotProduct, Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _

/-- **Proposition 5.E.1(ii)** (MWG, p. 148) and **Exercise 5.E.2**. For every `p`, the supply
correspondence of the aggregate production set is the sum of the individual supply
correspondences: `y*(p) = Σ_j y_j(p)`. No convexity is used. -/
theorem proposition_5_E_1_ii (Ys : Fin J → Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    supply (aggSet Ys) p = aggSupply Ys p := by
  classical
  ext y
  constructor
  · rintro ⟨⟨ys, hys, rfl⟩, hmax⟩
    refine ⟨ys, fun k => ⟨hys k, fun y' hy' => ?_⟩, rfl⟩
    set ys' := Function.update ys k y' with hys'
    have hmem : ∑ j, ys' j ∈ aggSet Ys := ⟨ys', fun j => by
      by_cases hj : j = k
      · subst hj; simp [hys', hy']
      · simp [hys', hj, hys j], rfl⟩
    have h1 := hmax _ hmem
    rw [dotProduct_finset_sum, dotProduct_finset_sum] at h1
    have h2 : ∑ j, p ⬝ᵥ ys' j = ∑ j, p ⬝ᵥ ys j - p ⬝ᵥ ys k + p ⬝ᵥ y' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have : ∑ j ∈ Finset.univ.erase k, p ⬝ᵥ ys' j = ∑ j ∈ Finset.univ.erase k, p ⬝ᵥ ys j :=
        Finset.sum_congr rfl fun j hj => by
          rw [hys', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this, hys', Function.update_self]
      ring
    linarith
  · rintro ⟨ys, hys, rfl⟩
    refine ⟨⟨ys, fun j => (hys j).1, rfl⟩, ?_⟩
    rintro _ ⟨ys', hys', rfl⟩
    rw [dotProduct_finset_sum, dotProduct_finset_sum]
    exact Finset.sum_le_sum fun j _ => (hys j).2 _ (hys' j)

/-- **Proposition 5.E.1(i)** (MWG, p. 148), real form: if every `Y_j` is nonempty and profits are
bounded on each at `p`, the aggregate profits are bounded and `π*(p) = Σ_j π_j(p)`. -/
theorem proposition_5_E_1_i_real {Ys : Fin J → Set (Fin L → ℝ)} (hne : ∀ j, (Ys j).Nonempty)
    {p : Fin L → ℝ} (hb : ∀ j, BddAbove ((fun y => p ⬝ᵥ y) '' Ys j)) :
    BddAbove ((fun y => p ⬝ᵥ y) '' aggSet Ys) ∧ profit (aggSet Ys) p = ∑ j, profit (Ys j) p := by
  have hup : ∀ y ∈ aggSet Ys, p ⬝ᵥ y ≤ ∑ j, profit (Ys j) p := by
    rintro _ ⟨ys, hys, rfl⟩
    rw [dotProduct_finset_sum]
    exact Finset.sum_le_sum fun j _ => le_csSup (hb j) ⟨ys j, hys j, rfl⟩
  have hbdd : BddAbove ((fun y => p ⬝ᵥ y) '' aggSet Ys) :=
    ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hup y hy⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · obtain ⟨ys0, hys0⟩ : ∃ ys : Fin J → Fin L → ℝ, ∀ j, ys j ∈ Ys j :=
      ⟨fun j => (hne j).some, fun j => (hne j).some_mem⟩
    exact csSup_le ⟨_, ⟨_, ⟨ys0, hys0, rfl⟩, rfl⟩⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hup y hy)
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hεJ : 0 < ε / (J + 1) := by positivity
    have hex : ∀ j, ∃ y ∈ Ys j, profit (Ys j) p - ε / (J + 1) < p ⬝ᵥ y := by
      intro j
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ((hne j).image _)
        (show profit (Ys j) p - ε / (J + 1) < profit (Ys j) p by linarith)
      exact ⟨y, hy, hlt⟩
    choose ys hys hlt using hex
    have hmem : ∑ j, ys j ∈ aggSet Ys := ⟨ys, hys, rfl⟩
    have h1 : p ⬝ᵥ ∑ j, ys j ≤ profit (aggSet Ys) p := le_csSup hbdd ⟨_, hmem, rfl⟩
    rw [dotProduct_finset_sum] at h1
    have h2 : ∑ j, (profit (Ys j) p - ε / (J + 1)) ≤ ∑ j, p ⬝ᵥ ys j :=
      Finset.sum_le_sum fun j _ => (hlt j).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    have h3 : (J : ℝ) * (ε / (J + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem ereal_coe_sum (a : Fin J → ℝ) : ((∑ j, a j : ℝ) : EReal) = ∑ j, (a j : EReal) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, EReal.coe_add, ih]

theorem ereal_sum_ne_bot {x : Fin J → EReal} (h : ∀ j, x j ≠ ⊥) : ∑ j, x j ≠ ⊥ := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.sum_univ_succ]
    exact EReal.add_ne_bot_iff.mpr ⟨h 0, ih fun j => h j.succ⟩

theorem ereal_sum_eq_top {x : Fin J → EReal} (h : ∀ j, x j ≠ ⊥) {k : Fin J} (hk : x k = ⊤) :
    ∑ j, x j = ⊤ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk]
  apply EReal.top_add_of_ne_bot
  induction (Finset.univ.erase k) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨h a, ih⟩

theorem profitFn_ne_bot {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty) (p : Fin L → ℝ) :
    profitFn Y p ≠ ⊥ := by
  obtain ⟨y, hy⟩ := hne
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_profitFn (p := p) hy)

/-- **Proposition 5.E.1(i)** (MWG, p. 148). For nonempty `Y_j` and every `p`, the aggregate
profit function is the sum of the individual ones: `π*(p) = Σ_j π_j(p)` in `(-∞, +∞]`. -/
theorem proposition_5_E_1_i {Ys : Fin J → Set (Fin L → ℝ)} (hne : ∀ j, (Ys j).Nonempty)
    (p : Fin L → ℝ) : profitFn (aggSet Ys) p = ∑ j, profitFn (Ys j) p := by
  have hneagg : (aggSet Ys).Nonempty :=
    ⟨_, ⟨fun j => (hne j).some, fun j => (hne j).some_mem, rfl⟩⟩
  by_cases hb : ∀ j, BddAbove ((fun y => p ⬝ᵥ y) '' Ys j)
  · obtain ⟨hbagg, heq⟩ := proposition_5_E_1_i_real hne hb
    rw [profitFn_eq_coe hneagg hbagg, heq, ereal_coe_sum]
    exact Finset.sum_congr rfl fun j _ => (profitFn_eq_coe (hne j) (hb j)).symm
  · push Not at hb
    obtain ⟨k, hk⟩ := hb
    have htop : profitFn (Ys k) p = ⊤ := profitFn_eq_top hk
    rw [ereal_sum_eq_top (fun j => profitFn_ne_bot (hne j) p) htop]
    apply profitFn_eq_top
    intro ⟨m, hm⟩
    apply hk
    refine ⟨m - ∑ j ∈ Finset.univ.erase k, p ⬝ᵥ (hne j).some, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    classical
    set ys := Function.update (fun j => (hne j).some) k y with hys
    have hmem : ∑ j, ys j ∈ aggSet Ys := ⟨ys, fun j => by
      by_cases hj : j = k
      · subst hj; simp [hys, hy]
      · simp [hys, hj, (hne j).some_mem], rfl⟩
    have h1 := hm ⟨_, hmem, rfl⟩
    simp only at h1
    rw [dotProduct_finset_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h1
    have : ∑ j ∈ Finset.univ.erase k, p ⬝ᵥ ys j =
        ∑ j ∈ Finset.univ.erase k, p ⬝ᵥ (hne j).some :=
      Finset.sum_congr rfl fun j hj => by
        rw [hys, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this, hys, Function.update_self] at h1
    simp only
    linarith

/-- **Section 5.E** (MWG, p. 147), the aggregate law of supply:
`(p - p')·[y(p) - y(p')] ≥ 0` for `y ∈ Σ_j y_j(p)` and `y' ∈ Σ_j y_j(p')`. -/
theorem aggregate_law_of_supply {Ys : Fin J → Set (Fin L → ℝ)} {p p' y y' : Fin L → ℝ}
    (hy : y ∈ aggSupply Ys p) (hy' : y' ∈ aggSupply Ys p') : 0 ≤ (p - p') ⬝ᵥ (y - y') := by
  rw [← proposition_5_E_1_ii] at hy hy'
  exact law_of_supply hy hy'

/-- **Section 5.E** (MWG, p. 147). Symmetry and positive semidefiniteness are preserved by
sums: if each `Dy_j(p)` is symmetric and positive semidefinite, so is `Σ_j Dy_j(p)`. -/
theorem sum_symm_psd (Ds : Fin J → Matrix (Fin L) (Fin L) ℝ)
    (hsym : ∀ j, ∀ a b, Ds j a b = Ds j b a) (hpsd : ∀ j, PosSemidefMWG (Ds j)) :
    (∀ a b, (∑ j, Ds j) a b = (∑ j, Ds j) b a) ∧ PosSemidefMWG (∑ j, Ds j) := by
  refine ⟨fun a b => ?_, fun z => ?_⟩
  · simp only [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hsym j a b
  · rw [Matrix.sum_mulVec, dotProduct_finset_sum]
    exact Finset.sum_nonneg fun j _ => hpsd j z

/-- If profits are finite near `p̄` and `π` has derivative `D` at `p̄`, every
profit-maximizing plan `ȳ` at `p̄` is the gradient: `D = (q ↦ ȳ·q)`. -/
theorem profit_fderiv_eq_of_mem_supply {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun y => q ⬝ᵥ y) '' Y))
    {D : (Fin L → ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt (profit Y) D p) (hy : y ∈ supply Y p) :
    D = dualityDotCLM y := by
  have hmax : IsLocalMin (fun q => profit Y q - q ⬝ᵥ y) p := by
    filter_upwards [hb] with q hq
    rw [profit_eq_of_mem_supply hy, sub_self]
    exact sub_nonneg.mpr (le_csSup hq ⟨y, hy.1, rfl⟩)
  have hd := hD.sub (duality_hasFDerivAt_dot_left y p)
  have := hmax.hasFDerivAt_eq_zero hd
  have h2 : D = dualityDotCLM y := sub_eq_zero.mp this
  exact h2

/-- **Exercise 5.E.1** (MWG, p. 163). Assume each `π_j` is differentiable at `p̄` (finite nearby)
with gradient `g_j`, and `π* = Σ_j π_j` near `p̄`. Then every aggregate profit maximizer at `p̄`
is `Σ_j g_j`; with Hotelling's lemma `g_j = y_j(p̄)` this gives `y*(p̄) = Σ_j y_j(p̄)`. -/
theorem exercise_5_E_1 {Ys : Fin J → Set (Fin L → ℝ)} {p : Fin L → ℝ}
    {g : Fin J → Fin L → ℝ}
    (hd : ∀ j, HasFDerivAt (profit (Ys j)) (dualityDotCLM (g j)) p)
    (hsum : ∀ᶠ q in 𝓝 p, profit (aggSet Ys) q = ∑ j, profit (Ys j) q)
    (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun y => q ⬝ᵥ y) '' aggSet Ys))
    {y : Fin L → ℝ} (hy : y ∈ supply (aggSet Ys) p) : y = ∑ j, g j := by
  have hD : HasFDerivAt (profit (aggSet Ys)) (∑ j, dualityDotCLM (g j)) p := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
    exact this.congr_of_eventuallyEq hsum
  have h1 := profit_fderiv_eq_of_mem_supply hb hD hy
  have h2 : (∑ j, dualityDotCLM (g j)) = dualityDotCLM (L := L) (∑ j, g j) := by
    ext q
    simp only [FunLike.coe_sum, Finset.sum_apply, dualityDotCLM_apply]
    rw [dotProduct_comm, dotProduct_finset_sum]
    exact Finset.sum_congr rfl fun j _ => dotProduct_comm _ _
  rw [h2] at h1
  exact (dualityDotCLM_injective h1).symm

/-- Free disposal and convexity pass to the aggregate production set. -/
theorem aggSet_convex_freeDisposal {Ys : Fin J → Set (Fin L → ℝ)} (hc : ∀ j, Convex ℝ (Ys j))
    (hfd : ∀ j, FreeDisposal (Ys j)) (hJ : 0 < J) :
    Convex ℝ (aggSet Ys) ∧ FreeDisposal (aggSet Ys) := by
  classical
  constructor
  · rintro _ ⟨ys, hys, rfl⟩ _ ⟨ys', hys', rfl⟩ a b ha hb hab
    refine ⟨fun j => a • ys j + b • ys' j, fun j => hc j (hys j) (hys' j) ha hb hab, ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  · rintro _ ⟨ys, hys, rfl⟩ y' hy'
    set k : Fin J := ⟨0, hJ⟩
    refine ⟨Function.update ys k (ys k - (∑ j, ys j - y')), fun j => ?_, ?_⟩
    · by_cases hj : j = k
      · subst hj
        simp only [Function.update_self]
        exact hfd _ _ (hys _) _ (sub_le_self _ (sub_nonneg.mpr hy'))
      · simp only [Function.update_of_ne hj]
        exact hys j
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      have : ∑ j ∈ Finset.univ.erase k, Function.update ys k (ys k - (∑ j, ys j - y')) j =
          ∑ j ∈ Finset.univ.erase k, ys j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      abel

/-- **Exercise 5.E.3** (MWG, p. 163), corrected: if the `Y_j` are nonempty, convex, with free
disposal, and `Σ_j Y_j` is closed, then `Σ_j Y_j = {y : p·y ≤ Σ_j π_j(p) for all p ≥ 0}`. -/
theorem exercise_5_E_3 {Ys : Fin J → Set (Fin L → ℝ)} (hne : ∀ j, (Ys j).Nonempty)
    (hc : ∀ j, Convex ℝ (Ys j)) (hfd : ∀ j, FreeDisposal (Ys j)) (hJ : 0 < J)
    (hcl : IsClosed (aggSet Ys)) :
    aggSet Ys = {y | ∀ p : Fin L → ℝ, 0 ≤ p →
      ((p ⬝ᵥ y : ℝ) : EReal) ≤ ∑ j, profitFn (Ys j) p} := by
  obtain ⟨hcagg, hfdagg⟩ := aggSet_convex_freeDisposal hc hfd hJ
  rw [proposition_5_C_1_iii_nonneg hcl hcagg hfdagg]
  ext y
  simp only [Set.mem_ofPred_eq, proposition_5_E_1_i hne]

/-- **Exercise 5.E.3** (MWG, p. 163) with prices `p ≫ 0` as printed, under the extra hypothesis
that aggregate profits are bounded at some `p₀ ≫ 0`. -/
theorem exercise_5_E_3_pos {Ys : Fin J → Set (Fin L → ℝ)} (hne : ∀ j, (Ys j).Nonempty)
    (hc : ∀ j, Convex ℝ (Ys j)) (hfd : ∀ j, FreeDisposal (Ys j)) (hJ : 0 < J)
    (hcl : IsClosed (aggSet Ys)) {p₀ : Fin L → ℝ} (hp₀ : StrictlyPositive p₀)
    (hb₀ : BddAbove ((fun y => p₀ ⬝ᵥ y) '' aggSet Ys)) :
    aggSet Ys = {y | ∀ p : Fin L → ℝ, StrictlyPositive p →
      ((p ⬝ᵥ y : ℝ) : EReal) ≤ ∑ j, profitFn (Ys j) p} := by
  obtain ⟨hcagg, hfdagg⟩ := aggSet_convex_freeDisposal hc hfd hJ
  rw [proposition_5_C_1_iii hcl hcagg hfdagg hp₀ hb₀]
  ext y
  simp only [Set.mem_ofPred_eq, proposition_5_E_1_i hne]

/-- **Exercise 5.E.3** is false as printed (correction): for `J = 1` and `Y₁ = {y ∈ ℝ² : y₂ ≤ 0}`
(nonempty, convex, closed, free disposal), `(0, 1) ∉ Y₁` but `p·(0, 1) ≤ π₁(p) = +∞` for every
`p ≫ 0`. -/
theorem exercise_5_E_3_counterexample :
    let Ys : Fin 1 → Set (Fin 2 → ℝ) := fun _ => {y | y 1 ≤ 0}
    ![0, 1] ∉ aggSet Ys ∧ ∀ p : Fin 2 → ℝ, StrictlyPositive p →
      ((p ⬝ᵥ ![0, 1] : ℝ) : EReal) ≤ ∑ j, profitFn (Ys j) p := by
  intro Ys
  obtain ⟨-, -, -, -, htop, hnot, -⟩ := proposition_5_C_1_iii_counterexample
  refine ⟨?_, fun p hp => ?_⟩
  · rintro ⟨ys, hys, hsum⟩
    apply hnot
    rw [hsum, Fin.sum_univ_one]
    exact hys 0
  · rw [Fin.sum_univ_one]
    have := htop p hp
    simp only [Ys] at this ⊢
    rw [this]
    exact le_top

end Kreps.Aggregation.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Aggregation of firms

Kreps, Chapter 13, Proposition 13.1, pp. 308–309. The local MWG production foundation
proves the unrestricted finite aggregation identity, including infinite supremal profits.
-/

namespace Kreps.Aggregation

open Production

/-- **Proposition 13.1(a)** (Kreps, pp. 308–309). Supremal profits add, with `+∞` allowed.
Nonempty production sets exclude undefined combinations of infinite profits. -/
theorem proposition_13_1_a {L J : ℕ} {Y : Fin J → Set (Fin L → ℝ)}
    (hne : ∀ j, (Y j).Nonempty) (p : Fin L → ℝ) :
    profitFn (aggSet Y) p = ∑ j, profitFn (Y j) p :=
  proposition_5_E_1_i hne p

/-- **Proposition 13.1(b)** (Kreps, pp. 308–309). Aggregate maximizers are precisely
sums of individual maximizers. Neither convexity nor attainment is assumed. -/
theorem proposition_13_1_b {L J : ℕ} (Y : Fin J → Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    supply (aggSet Y) p = aggSupply Y p :=
  proposition_5_E_1_ii Y p

/-- The attainment assertion in **Proposition 13.1** (Kreps, p. 309): aggregate profit
is attained if and only if every individual firm's profit is attained. -/
theorem proposition_13_1_attainment {L J : ℕ} (Y : Fin J → Set (Fin L → ℝ))
    (p : Fin L → ℝ) :
    (supply (aggSet Y) p).Nonempty ↔ ∀ j, (supply (Y j) p).Nonempty := by
  rw [proposition_13_1_b]
  constructor
  · rintro ⟨_, ys, hys, _⟩ j
    exact ⟨ys j, hys j⟩
  · intro h
    classical
    exact ⟨∑ j, (h j).some, fun j => (h j).some, fun j => (h j).some_mem, rfl⟩

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fixed income shares need not yield a representative consumer

Kreps, p. 313 and Problem 13.3, p. 327. Both consumers have income 20 at both prices;
the aggregate income is 40. Two explicit continuous, concave, locally nonsatiated
utilities rationalize the four individual observations. The two aggregate observations
cannot maximize any locally nonsatiated utility.
-/

namespace Kreps.Aggregation.FixedShareExample

open ClassicalDemand ConsumerChoice Preference

/-- The first price vector in the example on p. 313. -/
def priceA : Fin 2 → ℝ := ![1, 2]

/-- The second price vector in the example on p. 313. -/
def priceB : Fin 2 → ℝ := ![2, 1]

/-- Consumer 1's first observed bundle. -/
noncomputable def firstA : Fin 2 → ℝ := ![7, 13 / 2]

/-- Consumer 1's second observed bundle. -/
def firstB : Fin 2 → ℝ := ![7, 6]

/-- Consumer 2's first observed bundle. -/
def secondA : Fin 2 → ℝ := ![6, 7]

/-- Consumer 2's second observed bundle. -/
noncomputable def secondB : Fin 2 → ℝ := ![13 / 2, 7]

/-- The first aggregate bundle. -/
noncomputable def aggregateA : Fin 2 → ℝ := firstA + secondA

/-- The second aggregate bundle. -/
noncomputable def aggregateB : Fin 2 → ℝ := firstB + secondB

/-- A piecewise affine utility rationalizing consumer 1's observations. -/
def firstUtility (x : Fin 2 → ℝ) : ℝ := min (x 0 + 2 * x 1 - 19) (4 * x 0 + 2 * x 1 - 40)

/-- The coordinate-swapped utility rationalizes consumer 2's observations. -/
def secondUtility (x : Fin 2 → ℝ) : ℝ := min (x 1 + 2 * x 0 - 19) (4 * x 1 + 2 * x 0 - 40)

/-- The literal observations all exhaust individual income 20 (Kreps, p. 313). -/
theorem individual_spending :
    priceA ⬝ᵥ firstA = 20 ∧ priceB ⬝ᵥ firstB = 20 ∧
      priceA ⬝ᵥ secondA = 20 ∧ priceB ⬝ᵥ secondB = 20 := by
  norm_num [priceA, priceB, firstA, firstB, secondA, secondB, dotProduct, Fin.sum_univ_two]

/-- Both aggregate observations cost 40, while each costs 39.5 at the other price. -/
theorem aggregate_spending :
    priceA ⬝ᵥ aggregateA = 40 ∧ priceB ⬝ᵥ aggregateB = 40 ∧
      priceA ⬝ᵥ aggregateB = 79 / 2 ∧ priceB ⬝ᵥ aggregateA = 79 / 2 := by
  norm_num [priceA, priceB, aggregateA, aggregateB, firstA, firstB, secondA, secondB,
    dotProduct, Fin.sum_univ_two]

/-- The utility representing consumer 1 is continuous. -/
theorem firstUtility_continuous : Continuous firstUtility := by
  unfold firstUtility
  fun_prop

/-- The utility representing consumer 2 is continuous. -/
theorem secondUtility_continuous : Continuous secondUtility := by
  unfold secondUtility
  fun_prop

/-- Every affine utility on two goods is concave. -/
theorem affineTwo_concave (a b c : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : Fin 2 → ℝ => a * x 0 + b * x 1 + c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t _ _ hst
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [congrArg (fun z : ℝ => c * z) hst]

/-- The first piecewise affine utility is concave, hence has convex upper contours. -/
theorem firstUtility_concave : ConcaveOn ℝ Set.univ firstUtility := by
  convert (affineTwo_concave 1 2 (-19)).inf (affineTwo_concave 4 2 (-40)) using 1
  ext x
  simp [firstUtility, sub_eq_add_neg]

/-- The second piecewise affine utility is concave, hence has convex upper contours. -/
theorem secondUtility_concave : ConcaveOn ℝ Set.univ secondUtility := by
  convert (affineTwo_concave 2 1 (-19)).inf (affineTwo_concave 2 4 (-40)) using 1
  ext x
  simp [secondUtility, sub_eq_add_neg, add_comm]

/-- Both affine pieces have positive marginal coefficients, giving local nonsatiation. -/
theorem firstUtility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref firstUtility) := by
  apply exercise_3_B_1b_orthant (by norm_num)
  intro x _ y _ hxy
  have h0 := hxy 0
  have h1 := hxy 1
  have hlt : firstUtility x < firstUtility y := by
    unfold firstUtility
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  exact ⟨hlt.le, not_le.mpr hlt⟩

/-- Consumer 2's coordinate-swapped utility is also locally nonsatiated. -/
theorem secondUtility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref secondUtility) := by
  apply exercise_3_B_1b_orthant (by norm_num)
  intro x _ y _ hxy
  have h0 := hxy 0
  have h1 := hxy 1
  have hlt : secondUtility x < secondUtility y := by
    unfold secondUtility
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  exact ⟨hlt.le, not_le.mpr hlt⟩

/-- **Problem 13.3** (Kreps, p. 327): consumer 1's two choices are utility maximizing. -/
theorem firstUtility_rationalizes :
    firstA ∈ walrasianDemand firstUtility priceA 20 ∧
      firstB ∈ walrasianDemand firstUtility priceB 20 := by
  constructor
  · refine ⟨⟨?_, individual_spending.1.le⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [firstA]
    · intro x hx
      have h := hx.2
      simp [priceA, dotProduct, Fin.sum_univ_two] at h
      rw [show firstUtility firstA = 1 by norm_num [firstUtility, firstA]]
      exact (min_le_left _ _).trans (by linarith)
  · refine ⟨⟨?_, individual_spending.2.1.le⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [firstB]
    · intro x hx
      have h := hx.2
      simp [priceB, dotProduct, Fin.sum_univ_two] at h
      rw [show firstUtility firstB = 0 by norm_num [firstUtility, firstB]]
      exact (min_le_right _ _).trans (by linarith)

/-- **Problem 13.3** (Kreps, p. 327): consumer 2's two choices are utility maximizing. -/
theorem secondUtility_rationalizes :
    secondA ∈ walrasianDemand secondUtility priceA 20 ∧
      secondB ∈ walrasianDemand secondUtility priceB 20 := by
  constructor
  · refine ⟨⟨?_, individual_spending.2.2.1.le⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [secondA]
    · intro x hx
      have h := hx.2
      simp [priceA, dotProduct, Fin.sum_univ_two] at h
      rw [show secondUtility secondA = 0 by norm_num [secondUtility, secondA]]
      exact (min_le_right _ _).trans (by linarith)
  · refine ⟨⟨?_, individual_spending.2.2.2.le⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [secondB]
    · intro x hx
      have h := hx.2
      simp [priceB, dotProduct, Fin.sum_univ_two] at h
      rw [show secondUtility secondB = 1 by norm_num [secondUtility, secondB]]
      exact (min_le_left _ _).trans (by linarith)

/-- The aggregate choices on p. 313 have no locally nonsatiated representative utility.
Continuity is unnecessary for this impossibility. -/
theorem no_representative_utility {u : (Fin 2 → ℝ) → ℝ}
    (hlns : LocallyNonsatiated (nonnegOrthant 2) (utilityPref u)) :
    ¬ (aggregateA ∈ walrasianDemand u priceA 40 ∧
      aggregateB ∈ walrasianDemand u priceB 40) := by
  rintro ⟨hA, hB⟩
  have hAB : priceA ⬝ᵥ aggregateB < 40 := by rw [aggregate_spending.2.2.1]; norm_num
  have hBA : priceB ⬝ᵥ aggregateA < 40 := by rw [aggregate_spending.2.2.2]; norm_num
  obtain ⟨x, hx, hpx, hux⟩ := exists_better_affordable hlns priceA hB.1.1 hAB
  obtain ⟨y, hy, hpy, huy⟩ := exists_better_affordable hlns priceB hA.1.1 hBA
  have hxA := hA.2 x ⟨hx, hpx.le⟩
  have hyB := hB.2 y ⟨hy, hpy.le⟩
  have hBx : u aggregateB < u x := not_le.mp hux.2
  have hAy : u aggregateA < u y := not_le.mp huy.2
  linarith

end Kreps.Aggregation.FixedShareExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Identical homothetic preferences without convexity

Problem 13.1, p. 326. Two consumers maximize the same continuous locally nonsatiated
degree-one homogeneous utility `max x₁ x₂`. At prices `(1,1)` and individual income one,
they may choose opposite endpoints. Their aggregate `(1,1)` does not maximize that
utility at total income two, so the equality in Proposition 13.2 fails without convexity.
-/

namespace Kreps.Aggregation.HomotheticCounterexample

open ClassicalDemand ConsumerChoice Preference
open scoped Pointwise

/-- The common utility in the counterexample to dropping convexity in Proposition 13.2. -/
def utility (x : Fin 2 → ℝ) : ℝ := max (x 0) (x 1)

/-- The common utility is continuous. -/
theorem utility_continuous : Continuous utility := by
  unfold utility
  fun_prop

/-- The common utility is homogeneous of degree one, including scaling by zero. -/
theorem utility_homogeneous (x : Fin 2 → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    utility (a • x) = a * utility x := by
  simpa [utility] using (mul_max_of_nonneg (x 0) (x 1) ha).symm

/-- The represented preferences are homothetic in the chapter's preference vocabulary. -/
theorem preference_homothetic : Homothetic (nonnegOrthant 2) (utilityPref utility) := by
  intro x _ y _ hxy a ha
  constructor
  · change utility (a • y) ≤ utility (a • x)
    rw [utility_homogeneous _ ha, utility_homogeneous _ ha]
    exact mul_le_mul_of_nonneg_left hxy.1 ha
  · change utility (a • x) ≤ utility (a • y)
    rw [utility_homogeneous _ ha, utility_homogeneous _ ha]
    exact mul_le_mul_of_nonneg_left hxy.2 ha

/-- Strict increases of both goods give local nonsatiation, as required in Section 13.2. -/
theorem utility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref utility) := by
  apply exercise_3_B_1b_orthant (by norm_num)
  intro x _ y _ hxy
  have h : utility x < utility y := max_lt_max (hxy 0) (hxy 1)
  exact ⟨h.le, not_le.mpr h⟩

/-- Both endpoint choices maximize the common utility at the same prices and income. -/
theorem endpoint_choices :
    ![1, 0] ∈ walrasianDemand utility ![1, 1] 1 ∧
      ![0, 1] ∈ walrasianDemand utility ![1, 1] 1 := by
  have hopt : ∀ x ∈ budgetSetOn (nonnegOrthant 2) ![1, 1] 1, utility x ≤ 1 := by
    intro x hx
    have hsum : x 0 + x 1 ≤ 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hx.2
    exact max_le (by linarith [hx.1 1]) (by linarith [hx.1 0])
  constructor
  · refine ⟨⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro x hx
      simpa [utility] using hopt x hx
  · refine ⟨⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro x hx
      simpa [utility] using hopt x hx

/-- Aggregate consumption `(1,1)` is not optimal for the common preferences at income two. -/
theorem aggregate_not_optimal : ![1, 1] ∉ walrasianDemand utility ![1, 1] 2 := by
  intro h
  have h20 : ![(2 : ℝ), 0] ∈ budgetSetOn (nonnegOrthant 2) ![1, 1] 2 := by
    refine ⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩
    intro i
    fin_cases i <;> norm_num
  have hh := h.2 _ h20
  norm_num [utility] at hh

/-- **Problem 13.1** (Kreps, p. 326): the identity in Proposition 13.2 fails for
identical continuous locally nonsatiated homothetic preferences without convexity. -/
theorem exercise_13_1 :
    walrasianDemand utility ![1, 1] 1 + walrasianDemand utility ![1, 1] 1 ≠
      walrasianDemand utility ![1, 1] 2 := by
  intro heq
  have hmem : ![(1 : ℝ), 1] ∈
      walrasianDemand utility ![1, 1] 1 + walrasianDemand utility ![1, 1] 1 := by
    refine ⟨![1, 0], endpoint_choices.1, ![0, 1], endpoint_choices.2, ?_⟩
    ext i
    fin_cases i <;> norm_num
  rw [heq] at hmem
  exact aggregate_not_optimal hmem

end Kreps.Aggregation.HomotheticCounterexample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Scalar inner radius

Kreps, Definition 13.9 and Proposition 13.10(c), p. 320. The scalar is the infimum
of nonnegative radius certificates, in the extended nonnegative reals. An empty set
of finite certificates has infimum infinity. No attainment is built into this definition.
-/

namespace Kreps.Aggregation

open scoped Pointwise NNReal ENNReal

/-- **Definition 13.9** (Kreps, p. 320), with an infimum convention that is meaningful
for arbitrary sets. Finite certificates retain exactly the book's convex-combination
condition; a set without any finite certificate has infinite inner radius. -/
noncomputable def innerRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) : ℝ≥0∞ := ⨅ r : ℝ≥0, ⨅ (_ : InnerRadiusBound X r), (r : ℝ≥0∞)

/-- Increasing the allowed radius preserves a radius certificate. -/
theorem InnerRadiusBound.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r s : ℝ} (h : InnerRadiusBound X r) (hrs : r ≤ s) :
    InnerRadiusBound X s := by
  intro x hx
  exact convexHull_mono (Set.inter_subset_inter_right _
    (Metric.closedBall_subset_closedBall hrs)) (h x hx)

/-- Every nonnegative certificate bounds the scalar inner radius. -/
theorem innerRadius_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r : ℝ} (hr : 0 ≤ r) (h : InnerRadiusBound X r) :
    innerRadius X ≤ ENNReal.ofReal r := by
  unfold innerRadius
  refine iInf_le_of_le (⟨r, hr⟩ : ℝ≥0) (iInf_le_of_le h ?_)
  exact le_of_eq (ENNReal.ofReal_eq_coe_nnreal hr).symm

/-- Every finite radius strictly above the scalar inner radius is a certificate.
This assertion does not assume the infimum is attained. -/
theorem innerRadiusBound_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r : ℝ≥0} (hr : innerRadius X < r) : InnerRadiusBound X r := by
  simp only [innerRadius, iInf_lt_iff] at hr
  obtain ⟨s, hs, hsr⟩ := hr
  exact hs.mono (by exact_mod_cast hsr.le)

/-- A positive enlargement of a finite scalar inner radius is a radius certificate. -/
theorem innerRadiusBound_toReal_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : innerRadius X ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    InnerRadiusBound X ((innerRadius X).toReal + ε) := by
  let r : ℝ≥0 := ⟨(innerRadius X).toReal + ε, add_nonneg ENNReal.toReal_nonneg hε.le⟩
  have hr : innerRadius X < (r : ℝ≥0∞) := by
    apply (ENNReal.toReal_lt_toReal hX ENNReal.coe_ne_top).mp
    change (innerRadius X).toReal < (innerRadius X).toReal + ε
    linarith
  exact innerRadiusBound_of_lt hr

/-- Convex sets have scalar inner radius zero, as stated after Definition 13.9. -/
theorem innerRadius_eq_zero_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : Convex ℝ X) : innerRadius X = 0 := by
  apply le_antisymm _ bot_le
  simpa using innerRadius_le_of_bound (le_refl 0) (innerRadiusBound_zero_of_convex hX)

/-- A bounded set has its diameter as a finite radius certificate. -/
theorem innerRadiusBound_diam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : Bornology.IsBounded X) : InnerRadiusBound X (Metric.diam X) := by
  intro x hx
  apply convexHull_mono (s := X) ?_ hx
  intro y hy
  refine ⟨hy, ?_⟩
  obtain ⟨z, hz, hdist⟩ := convexHull_exists_dist_ge hx y
  exact (Metric.mem_closedBall).mpr (by
    rw [dist_comm]
    exact hdist.trans (Metric.dist_le_diam_of_mem hX hz hy))

/-- Bounded sets have finite inner radius (Kreps, p. 320). -/
theorem innerRadius_lt_top_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : Bornology.IsBounded X) : innerRadius X < ∞ :=
  lt_of_le_of_lt (innerRadius_le_of_bound Metric.diam_nonneg (innerRadiusBound_diam hX))
    ENNReal.ofReal_lt_top

/-- For a finite set the infimum is attained: every nonnegative scalar upper bound
for its inner radius is already a radius certificate. -/
theorem innerRadiusBound_iff_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : X.Finite) {r : ℝ} (hr : 0 ≤ r) :
    InnerRadiusBound X r ↔ innerRadius X ≤ ENNReal.ofReal r := by
  refine ⟨innerRadius_le_of_bound hr, ?_⟩
  intro h x hx
  have hfinite : innerRadius X ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hreal : (innerRadius X).toReal ≤ r := by
    simpa [ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  let S : Set E := {y | y ∈ X ∧ r < dist y x}
  by_cases hS : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image S (fun y => dist y x)
      (hX.subset fun _ hy => hy.1) hS
    let ε : ℝ := (dist z x - r) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [hz.2]
    have hcert : InnerRadiusBound X (r + ε) :=
      (innerRadiusBound_toReal_add hfinite hε).mono (by linarith)
    apply convexHull_mono (s := X ∩ Metric.closedBall x (r + ε)) ?_ (hcert x hx)
    rintro y ⟨hy, hyr⟩
    refine ⟨hy, ?_⟩
    rw [Metric.mem_closedBall] at hyr ⊢
    by_contra hybad
    have hzy := hmin y ⟨hy, lt_of_not_ge hybad⟩
    dsimp [ε] at hyr
    linarith [hz.2]
  · apply convexHull_mono (s := X) ?_ hx
    intro y hy
    refine ⟨hy, ?_⟩
    rw [Metric.mem_closedBall]
    by_contra hbad
    exact hS ⟨y, hy, lt_of_not_ge hbad⟩

/-- Finite sets attain their scalar inner radius in Definition 13.9's original sense. -/
theorem innerRadius_attained_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : X.Finite) :
    InnerRadiusBound X (innerRadius X).toReal := by
  apply (innerRadiusBound_iff_of_finite hX ENNReal.toReal_nonneg).mpr
  rw [ENNReal.ofReal_toReal (innerRadius_lt_top_of_isBounded hX.isBounded).ne]

/-- The sum of the `k` largest entries of a finite nonnegative family, with all entries
taken if fewer than `k` exist. The finite maximum formulation handles ties and infinity. -/
noncomputable def largestRadiusSum {ι : Type*} [Fintype ι] (k : ℕ) (r : ι → ℝ≥0∞) :
    ℝ≥0∞ := (Finset.univ.powerset.filter fun t => t.card ≤ k).sup fun t => ∑ i ∈ t, r i

/-- Every subfamily of size at most `k` has sum at most the sum of the `k` largest entries. -/
theorem sum_le_largestRadiusSum {ι : Type*} [Fintype ι] (k : ℕ) (r : ι → ℝ≥0∞)
    (t : Finset ι) (ht : t.card ≤ k) : ∑ i ∈ t, r i ≤ largestRadiusSum k r := by
  classical
  exact Finset.le_sup (f := fun t : Finset ι => ∑ i ∈ t, r i)
    (by simp [ht])

/-- The finite maximum defining the largest-radii sum is attained by a subfamily. -/
theorem largestRadiusSum_attained {ι : Type*} [Fintype ι] (k : ℕ) (r : ι → ℝ≥0∞) :
    ∃ t : Finset ι, t.card ≤ k ∧ largestRadiusSum k r = ∑ i ∈ t, r i := by
  classical
  have hne : (Finset.univ.powerset.filter fun t : Finset ι => t.card ≤ k).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup _ hne (fun t : Finset ι => ∑ i ∈ t, r i)
  exact ⟨t, (Finset.mem_filter.mp ht).2, he⟩

/-- Scalar Shapley–Folkman bound: bounding the sums of individual inner radii over
all subfamilies of size at most dimension bounds the aggregate inner radius. No
individual radius is assumed attained, finite, or to bound the diameter. -/
theorem innerRadius_minkowski_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) (R : ℝ≥0∞)
    (hR : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → ∑ i ∈ t, innerRadius (X i) ≤ R) :
    innerRadius (∑ i, X i) ≤ R := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have hconv : Convex ℝ (∑ i, X i) := by
      intro x hx y _ a b _ _ _
      simpa only [Subsingleton.elim (a • x + b • y) x] using hx
    rw [innerRadius_eq_zero_of_convex hconv]
    exact bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hRfin => ?_
  have hfinite : ∀ i, innerRadius (X i) ≠ ∞ := by
    intro i
    have hi : innerRadius (X i) ≤ R := by
      simpa using hR {i} (by simp; omega)
    exact ne_top_of_le_ne_top hRfin.ne hi
  let N := Fintype.card ι
  let δ : ℝ := (ε : ℝ) / (N + 1)
  have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : (N : ℝ) * δ ≤ ε := by
    have heq : δ * (N + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hcert : InnerRadiusBound (∑ i, X i) (R.toReal + N * δ) := by
    apply proposition_13_10_c X (fun i => (innerRadius (X i)).toReal + δ)
    · exact fun i => innerRadiusBound_toReal_add (hfinite i) hδ
    · intro t ht
      have hsum : ∑ i ∈ t, (innerRadius (X i)).toReal ≤ R.toReal := by
        rw [← ENNReal.toReal_sum (fun i _ => hfinite i)]
        exact ENNReal.toReal_mono hRfin.ne (hR t ht)
      have hcard : (t.card : ℝ) ≤ N := by exact_mod_cast t.card_le_univ
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add hsum (mul_le_mul_of_nonneg_right hcard hδ.le)
  calc
    innerRadius (∑ i, X i) ≤ ENNReal.ofReal (R.toReal + N * δ) :=
      innerRadius_le_of_bound (by positivity) hcert
    _ ≤ ENNReal.ofReal (R.toReal + ε) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = R + ε := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg,
        ENNReal.ofReal_toReal hRfin.ne, ENNReal.ofReal_coe_nnreal]

/-- **Proposition 13.10(c)** (Kreps, p. 320), for the scalar inner radius with the
infimum convention. The right side is the sum of the dimension-many largest radii,
including infinite radii and the case of fewer sets than dimensions. -/
theorem proposition_13_10_c_scalar {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E) :
    innerRadius (∑ i, X i) ≤
      largestRadiusSum (Module.finrank ℝ E) (fun i => innerRadius (X i)) :=
  innerRadius_minkowski_le X _ (sum_le_largestRadiusSum _ _)

/-- Positive scaling gives the corresponding scalar inner-radius upper bound,
including sets with infinite inner radius. -/
theorem innerRadius_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) {c : ℝ} (hc : 0 < c) :
    innerRadius (c • X) ≤ ENNReal.ofReal c * innerRadius X := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  change innerRadius (c • X) ≤
    ENNReal.ofReal c * ⨅ r : ℝ≥0, ⨅ (_ : InnerRadiusBound X r), (r : ℝ≥0∞)
  simp_rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun r => le_iInf fun hr => ?_
  have h := innerRadius_le_of_bound (mul_nonneg hc.le r.coe_nonneg)
    (innerRadiusBound_smul hc.le hr)
  simpa [ENNReal.ofReal_mul hc.le] using h

/-- Positive scaling multiplies the scalar inner radius exactly (Kreps, p. 320).
The result includes nonattained and infinite radii. -/
theorem innerRadius_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) {c : ℝ} (hc : 0 < c) :
    innerRadius (c • X) = ENNReal.ofReal c * innerRadius X := by
  apply le_antisymm (innerRadius_smul_le X hc)
  have h := innerRadius_smul_le (c • X) (inv_pos.mpr hc)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  have hm : ENNReal.ofReal c * innerRadius X ≤
      ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * innerRadius (c • X)) := by gcongr
  simpa [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne'] using hm

/-- **Corollary 13.11**, scalar finite-sum form (Kreps, p. 320). A common scalar
inner-radius bound gives a bound independent of the number of heterogeneous summands. -/
theorem corollary_13_11_sum_scalar {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (X : ι → Set E)
    (B : ℝ≥0∞) (hX : ∀ i, innerRadius (X i) ≤ B) :
    innerRadius (∑ i, X i) ≤ Module.finrank ℝ E * B := by
  apply innerRadius_minkowski_le
  intro t ht
  calc
    ∑ i ∈ t, innerRadius (X i) ≤ ∑ _i ∈ t, B := Finset.sum_le_sum fun i _ => hX i
    _ = t.card * B := by simp
    _ ≤ Module.finrank ℝ E * B := by gcongr

/-- **Corollary 13.11**, scalar per-capita form (Kreps, p. 320). -/
theorem corollary_13_11_average_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : 0 < n) (X : Fin n → Set E)
    (B : ℝ≥0∞) (hX : ∀ i, innerRadius (X i) ≤ B) :
    innerRadius ((n : ℝ)⁻¹ • ∑ i, X i) ≤ (Module.finrank ℝ E * B) / n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [innerRadius_smul _ (inv_pos.mpr hnR)]
  calc
    ENNReal.ofReal (n : ℝ)⁻¹ * innerRadius (∑ i, X i) ≤
        ENNReal.ofReal (n : ℝ)⁻¹ * (Module.finrank ℝ E * B) := by
      gcongr
      exact corollary_13_11_sum_scalar X B hX
    _ = (Module.finrank ℝ E * B) / n := by
      rw [ENNReal.ofReal_inv_of_pos hnR]
      simp [div_eq_mul_inv, mul_comm]

/-- **Corollary 13.11** for a sequence and every positive partial-sum length, exactly
the quantification used in Kreps, p. 320. No radius certificate is assumed at `B`. -/
theorem corollary_13_11 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ℕ → Set E) (B : ℝ≥0∞)
    (hX : ∀ i, innerRadius (X i) ≤ B) (n : ℕ) (hn : 0 < n) :
    innerRadius (∑ i : Fin n, X i) ≤ Module.finrank ℝ E * B ∧
      innerRadius ((n : ℝ)⁻¹ • ∑ i : Fin n, X i) ≤ (Module.finrank ℝ E * B) / n :=
  ⟨corollary_13_11_sum_scalar (fun i : Fin n => X i) B (fun i => hX i),
    corollary_13_11_average_scalar hn (fun i : Fin n => X i) B (fun i => hX i)⟩

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The largest-radii interface

The finite-maximum formulation of Proposition 13.10(c) equals the sum of the first
`k` entries of any descending ordering of the individual radii. Ties and infinity
are allowed. This connects the scalar bound to the book's order-statistic wording.
-/

namespace Kreps.Aggregation

open scoped Pointwise ENNReal

/-- An increasing enumeration of a subset of `Fin n` places its `j`th element at
an index no smaller than `j`. -/
theorem orderEmbOfFin_index_le {n : ℕ} (s : Finset (Fin n)) (j : Fin s.card) :
    (j : ℕ) ≤ (s.orderEmbOfFin rfl j : ℕ) := by
  have h : ∀ m : ℕ, ∀ j : Fin s.card, (j : ℕ) = m →
      (j : ℕ) ≤ (s.orderEmbOfFin rfl j : ℕ) := by
    intro m
    induction m with
    | zero => intro j hj; simp [hj]
    | succ m ih =>
      intro j hj
      have hm : m < s.card := by omega
      have hprev := ih ⟨m, hm⟩ rfl
      change m ≤ (s.orderEmbOfFin rfl ⟨m, hm⟩).val at hprev
      have hlt := (s.orderEmbOfFin rfl).strictMono (show (⟨m, hm⟩ : Fin s.card) < j by
        change m < j.val; omega)
      change (s.orderEmbOfFin rfl ⟨m, hm⟩).val < (s.orderEmbOfFin rfl j).val at hlt
      omega
  exact h j.val j rfl

/-- A subfamily of a descending nonnegative list has sum no greater than the equally
long initial segment, and hence no greater than any longer initial segment. -/
theorem sum_antitone_le_initial {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ≥0∞)
    (hr : Antitone r) (s : Finset (Fin n)) (hs : s.card ≤ k) :
    ∑ i ∈ s, r i ≤ ∑ j : Fin k, r (j.castLE hk) := by
  classical
  let e := s.orderEmbOfFin rfl
  have heq : ∑ j : Fin s.card, r (e j) = ∑ i ∈ s, r i := by
    calc
      ∑ j : Fin s.card, r (e j) = ∑ i ∈ Finset.univ.image e, r i :=
        (Finset.sum_image (fun _ _ _ _ h => e.injective h)).symm
      _ = ∑ i ∈ s, r i := by rw [Finset.image_orderEmbOfFin_univ]
  rw [← heq]
  apply Finset.sum_le_sum_of_injOn (Fin.castLE hs)
  · intro i _ j _ hij
    exact Fin.castLE_injective hs hij
  · exact Finset.subset_univ _
  · intro j _
    apply hr
    exact orderEmbOfFin_index_le s j
  · intro _ _ _
    exact bot_le

/-- For a descending list, `largestRadiusSum` is literally the sum of its first `k`
entries. Thus the finite maximum used in Proposition 13.10(c) is an order statistic. -/
theorem largestRadiusSum_eq_initial {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℝ≥0∞)
    (hr : Antitone r) :
    largestRadiusSum k r = ∑ j : Fin k, r (j.castLE hk) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    exact sum_antitone_le_initial hk r hr s (Finset.mem_filter.mp hs).2
  · let t : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
    have ht : t.card ≤ k := by
      simp [t, Finset.card_image_of_injective _ (Fin.castLE_injective hk)]
    have h := sum_le_largestRadiusSum k r t ht
    simpa [t, Finset.sum_image, Fin.castLE_injective] using h

/-- Proposition 13.10(c) for sets indexed in descending order of inner radius. -/
theorem proposition_13_10_c_sorted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (X : Fin n → Set E)
    (hX : Antitone fun i => innerRadius (X i)) (hdim : Module.finrank ℝ E ≤ n) :
    innerRadius (∑ i, X i) ≤
      ∑ j : Fin (Module.finrank ℝ E), innerRadius (X (j.castLE hdim)) := by
  simpa only [largestRadiusSum_eq_initial hdim _ hX] using proposition_13_10_c_scalar X

/-- **Proposition 13.10(c)** in exactly `k` Euclidean dimensions. -/
theorem proposition_13_10_c_euclidean {k n : ℕ}
    (X : Fin n → Set (EuclideanSpace ℝ (Fin k))) :
    innerRadius (∑ i, X i) ≤ largestRadiusSum k (fun i => innerRadius (X i)) := by
  simpa using proposition_13_10_c_scalar X

/-- **Corollary 13.11** with a scalar bound and the book's Euclidean metric.
The estimates hold for every positive partial-sum length of the heterogeneous sequence. -/
theorem corollary_13_11_euclidean {k : ℕ} (X : ℕ → Set (EuclideanSpace ℝ (Fin k)))
    (B : ℝ≥0∞) (hX : ∀ i, innerRadius (X i) ≤ B) (n : ℕ) (hn : 0 < n) :
    innerRadius (∑ i : Fin n, X i) ≤ k * B ∧
      innerRadius ((n : ℝ)⁻¹ • ∑ i : Fin n, X i) ≤ (k * B) / n := by
  simpa using corollary_13_11 X B hX n hn

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why the scalar inner radius needs an infimum convention

Definition 13.9, p. 320, calls the radius a smallest scalar for arbitrary subsets.
In the Euclidean plane, the strict exterior of the unit disk has radius one, but
one is not a radius certificate. The complex plane here carries its usual Euclidean norm.
-/

namespace Kreps.Aggregation

open scoped RealInnerProductSpace NNReal ENNReal

/-- The strict exterior of the Euclidean unit disk, used to test attainment in
Definition 13.9. This example is not an additional hypothesis on the book's sets. -/
def unitDiskExterior : Set ℂ := {z | 1 < ‖z‖}

/-- Every planar vector has a perpendicular vector of any prescribed nonnegative length. -/
theorem exists_perpendicular_norm (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v : ℂ, inner ℝ x v = 0 ∧ ‖v‖ = r := by
  by_cases hx : x = 0
  · subst x
    exact ⟨(r : ℂ), by simp, by simp [abs_of_nonneg hr]⟩
  refine ⟨(r / ‖x‖) • (Complex.I * x), ?_, ?_⟩
  · rw [real_inner_smul_right, Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr (norm_nonneg x)),
      norm_mul, Complex.norm_I, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- Every planar point is a midpoint of two points outside the unit disk at distance
exactly `r`, for every `r > 1`. -/
theorem mem_convexHull_exterior_closedBall (x : ℂ) {r : ℝ} (hr : 1 < r) :
    x ∈ convexHull ℝ (unitDiskExterior ∩ Metric.closedBall x r) := by
  obtain ⟨v, hinner, hv⟩ := exists_perpendicular_norm x (by linarith : 0 ≤ r)
  have hp : x + v ∈ unitDiskExterior := by
    have h := norm_add_sq_real x v
    rw [hinner, hv] at h
    change 1 < ‖x + v‖
    nlinarith [sq_nonneg ‖x‖, norm_nonneg (x + v)]
  have hm : x - v ∈ unitDiskExterior := by
    have h := norm_sub_sq_real x v
    rw [hinner, hv] at h
    change 1 < ‖x - v‖
    nlinarith [sq_nonneg ‖x‖, norm_nonneg (x - v)]
  have hpc : x + v ∈ Metric.closedBall x r := by
    simp [Metric.mem_closedBall, dist_eq_norm, hv]
  have hmc : x - v ∈ Metric.closedBall x r := by
    simp [Metric.mem_closedBall, hv]
  have heq : (1 / 2 : ℝ) • (x + v) + (1 / 2 : ℝ) • (x - v) = x := by module
  have hpp : x + v ∈ convexHull ℝ (unitDiskExterior ∩ Metric.closedBall x r) :=
    subset_convexHull ℝ _ ⟨hp, hpc⟩
  have hmm : x - v ∈ convexHull ℝ (unitDiskExterior ∩ Metric.closedBall x r) :=
    subset_convexHull ℝ _ ⟨hm, hmc⟩
  have hmid := (convex_convexHull ℝ (unitDiskExterior ∩ Metric.closedBall x r))
    hpp hmm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa only [heq] using hmid

/-- The convex hull of the strict exterior of the unit disk is the whole plane. -/
theorem convexHull_unitDiskExterior : convexHull ℝ unitDiskExterior = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact convexHull_mono Set.inter_subset_left
    (mem_convexHull_exterior_closedBall x (by norm_num : (1 : ℝ) < 2))

/-- Exactly the radii strictly greater than one certify the strict disk exterior.
Consequently the word "smallest" in Definition 13.9 needs qualification. -/
theorem innerRadiusBound_unitDiskExterior_iff (r : ℝ) :
    InnerRadiusBound unitDiskExterior r ↔ 1 < r := by
  constructor
  · intro h
    by_contra hr
    have hr' : r ≤ 1 := le_of_not_gt hr
    have hempty : unitDiskExterior ∩ Metric.closedBall (0 : ℂ) r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxr⟩
      have hnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hxr
      exact (not_lt_of_ge (hnorm.trans hr')) hx
    have hz := h 0 (by rw [convexHull_unitDiskExterior]; trivial)
    simp [hempty] at hz
  · intro hr x _
    exact mem_convexHull_exterior_closedBall x hr

/-- The strict disk exterior has scalar inner radius one, although that radius is
not attained by any convex-combination certificate. -/
theorem innerRadius_unitDiskExterior : innerRadius unitDiskExterior = 1 := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
    have h := innerRadius_le_of_bound (by positivity : 0 ≤ (1 : ℝ) + ε)
      ((innerRadiusBound_unitDiskExterior_iff _).mpr (by linarith : 1 < (1 : ℝ) + ε))
    simpa [ENNReal.ofReal_add, ε.coe_nonneg] using h
  · unfold innerRadius
    refine le_iInf fun r => le_iInf fun hr => ?_
    have h := ((innerRadiusBound_unitDiskExterior_iff r).mp hr).le
    exact_mod_cast h

/-- A concrete Euclidean counterexample to unconditional attainment in Definition 13.9. -/
theorem innerRadius_not_always_attained :
    innerRadius unitDiskExterior = 1 ∧ ¬ InnerRadiusBound unitDiskExterior 1 :=
  ⟨innerRadius_unitDiskExterior, by rw [innerRadiusBound_unitDiskExterior_iff]; exact lt_irrefl 1⟩

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The 100-consumer example

Kreps, pp. 318–319. Repeating the two-point demand set of Figure 13.1 a hundred
times gives exactly 101 aggregate bundles. The per-capita set is the hundredth-step
grid between the two distinct individual bundles, and is still nonconvex.
-/

namespace Kreps.Aggregation

open scoped Pointwise

/-- Total consumption when `a` of the `n` consumers select `x` and the others select
`y`; real coefficients also describe the intervening segment. -/
def twoPointTotal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (x y : E) (a : ℝ) : E := a • x + ((n : ℝ) - a) • y

/-- Distinct endpoint bundles give an injective aggregate coefficient parameter. -/
theorem twoPointTotal_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) {x y : E} (hxy : x ≠ y) : Function.Injective (twoPointTotal n x y) := by
  intro a b hab
  have hid : (a - b) • (x - y) = twoPointTotal n x y a - twoPointTotal n x y b := by
    unfold twoPointTotal
    module
  rw [hab, sub_self] at hid
  exact sub_eq_zero.mp ((smul_eq_zero.mp hid).resolve_right (sub_ne_zero.mpr hxy))

/-- A finite sum of identical two-point sets is exactly the integer coefficient grid. -/
theorem twoPoint_minkowski_eq_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (x y : E) :
    (∑ _i : Fin n, ({x, y} : Set E)) =
      Set.range (fun a : Fin (n + 1) => twoPointTotal n x y a) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hz
    let s : Finset (Fin n) := Finset.univ.filter fun i => w i = x
    have hs : s.card ≤ n := by simpa using s.card_le_univ
    refine ⟨⟨s.card, by omega⟩, ?_⟩
    have hrep : ∀ i, w i = if w i = x then x else y := by
      intro i
      have hwi : w i = x ∨ w i = y := by simpa using hw (Finset.mem_univ i)
      rcases hwi with h | h <;> simp [h]
    have hcard : (Finset.univ.filter fun i : Fin n => ¬ w i = x).card = n - s.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n => w i = x)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      dsimp [s]
      omega
    rw [Finset.sum_congr rfl (fun i _ => hrep i), Finset.sum_ite,
      Finset.sum_const, Finset.sum_const, hcard]
    change twoPointTotal n x y (s.card : ℝ) = s.card • x + (n - s.card) • y
    rw [twoPointTotal, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_sub hs]
  · rintro ⟨a, rfl⟩
    have ha : a.val ≤ n := by omega
    apply (Set.mem_finsetSum _ _ _).mpr
    refine ⟨fun i : Fin n => if i.val < a.val then x else y, ?_, ?_⟩
    · intro i _
      dsimp
      split <;> simp
    · rw [Convexification.sum_fin_ite_lt ha, ← Nat.cast_smul_eq_nsmul ℝ,
        ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub ha]
      rfl

/-- Distinct endpoint bundles give exactly `n + 1` aggregate bundles. -/
theorem twoPoint_minkowski_ncard {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) {x y : E} (hxy : x ≠ y) :
    (∑ _i : Fin n, ({x, y} : Set E)).ncard = n + 1 := by
  rw [twoPoint_minkowski_eq_range]
  have hinj : Function.Injective (fun a : Fin (n + 1) => twoPointTotal n x y (a : ℝ)) := by
    intro a b hab
    apply Fin.ext
    exact_mod_cast twoPointTotal_injective n hxy hab
  simpa using Set.ncard_range_of_injective hinj

/-- The literal count on p. 319: one hundred two-point demand sets yield 101 points. -/
theorem example_100_consumers_101_points {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y : E} (hxy : x ≠ y) :
    (∑ _i : Fin 100, ({x, y} : Set E)).ncard = 101 :=
  twoPoint_minkowski_ncard 100 hxy

/-- The literal per-capita demand grid on p. 319, including both endpoint bundles. -/
theorem example_100_consumers_perCapita {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) :
    (100 : ℝ)⁻¹ • (∑ _i : Fin 100, ({x, y} : Set E)) =
      Set.range (fun a : Fin 101 => ((a : ℝ) / 100) • x + (1 - (a : ℝ) / 100) • y) := by
  rw [twoPoint_minkowski_eq_range]
  ext z
  constructor
  · rintro ⟨w, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    unfold twoPointTotal
    norm_num
    module
  · rintro ⟨a, rfl⟩
    refine ⟨twoPointTotal 100 x y a, ⟨a, rfl⟩, ?_⟩
    unfold twoPointTotal
    norm_num
    module

/-- The integer coefficient gap persists in every finite nontrivial replication. -/
theorem twoPoint_minkowski_not_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) {x y : E} (hxy : x ≠ y) :
    ¬ Convex ℝ (∑ _i : Fin n, ({x, y} : Set E)) := by
  rw [twoPoint_minkowski_eq_range]
  intro hconv
  have h0 : twoPointTotal n x y 0 ∈
      Set.range (fun a : Fin (n + 1) => twoPointTotal n x y a) :=
    ⟨⟨0, by omega⟩, by simp⟩
  have h1 : twoPointTotal n x y 1 ∈
      Set.range (fun a : Fin (n + 1) => twoPointTotal n x y a) :=
    ⟨⟨1, by omega⟩, by simp⟩
  have hh := hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • twoPointTotal n x y 0 +
      (1 / 2 : ℝ) • twoPointTotal n x y 1 = twoPointTotal n x y (1 / 2) := by
    unfold twoPointTotal
    module
  rw [heq] at hh
  obtain ⟨a, ha⟩ := hh
  have ha' : (a : ℝ) = 1 / 2 := twoPointTotal_injective n hxy ha
  have hcase : a.val = 0 ∨ 1 ≤ a.val := by omega
  rcases hcase with h | h
  · simp [h] at ha'
  · have hh : (1 : ℝ) ≤ a.val := by exact_mod_cast h
    linarith

/-- The per-capita set in the literal hundred-consumer example is still nonconvex. -/
theorem example_100_consumers_perCapita_not_convex {E : Type*} [AddCommGroup E]
    [Module ℝ E] {x y : E} (hxy : x ≠ y) :
    ¬ Convex ℝ ((100 : ℝ)⁻¹ • (∑ _i : Fin 100, ({x, y} : Set E))) := by
  intro h
  have hscaled := h.smul (100 : ℝ)
  rw [smul_smul, show (100 : ℝ) * (100 : ℝ)⁻¹ = 1 by norm_num, one_smul] at hscaled
  exact twoPoint_minkowski_not_convex (n := 100) (by norm_num) hxy hscaled

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from Chapter 3 `ConsumerDemand/HomotheticDemand.lean`,
at commit `1ebcd70`; imports and namespace adapted for Chapter 13.

# Homothetic preference and income scaling of all demand

Kreps I, Problem 3.10(b), p. 65. Positive income scaling transports every
maximizer, and transports the full choice set bijectively. Zero target income is
handled separately; the origin at zero source income does not identify choices
at positive income. Neither continuity nor uniqueness is assumed.

The homotheticity definition and elementary scaling identities are selected
local copies from Chapter 2's `Homotheticity`, originating at commit `7d496c5`.
-/

namespace Kreps.Aggregation.Consumer

open scoped NNReal

variable {k : ℕ}

/-- Every common nonnegative scaling preserves weak preference. -/
def HomotheticPreference (r : NonnegativeOrthant k → NonnegativeOrthant k → Prop) : Prop :=
  ∀ x z t, r x z → r (ScaleBundle t x) (ScaleBundle t z)

/-- A zero scalar gives the zero commodity bundle. -/
theorem scaleBundle_zero_scalar (x : NonnegativeOrthant k) :
    ScaleBundle 0 x = ZeroBundle k := by
  apply Subtype.ext
  ext j
  simp [ScaleBundle, ZeroBundle]

/-- Successive scalings multiply their factors. -/
theorem scaleBundle_mul (a b : ℝ≥0) (x : NonnegativeOrthant k) :
    ScaleBundle (a * b) x = ScaleBundle a (ScaleBundle b x) := by
  apply Subtype.ext
  ext j
  simp [ScaleBundle, mul_assoc]

/-- Every positive scalar can be undone inside the consumption domain. -/
theorem scaleBundle_inv {a : ℝ≥0} (ha : a ≠ 0) (x : NonnegativeOrthant k) :
    ScaleBundle a⁻¹ (ScaleBundle a x) = x := by
  rw [← scaleBundle_mul, inv_mul_cancel₀ ha, scaleBundle_one]

/-- Positive scaling preserves and reflects weak preference. -/
theorem homothetic_scale_iff {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hh : HomotheticPreference r) {a : ℝ≥0} (ha : 0 < a) (x z : NonnegativeOrthant k) :
    r (ScaleBundle a x) (ScaleBundle a z) ↔ r x z := by
  refine ⟨fun h => ?_, hh x z a⟩
  simpa only [scaleBundle_inv ha.ne'] using hh _ _ a⁻¹ h

/-- Positive scaling exactly transports budget feasibility at fixed prices. -/
theorem mem_budgetSet_scale_bundle_iff (p : PositivePrices k) (y : ℝ≥0)
    {a : ℝ≥0} (ha : 0 < a) (x : NonnegativeOrthant k) :
    ScaleBundle a x ∈ BudgetSet p (a * y) ↔ x ∈ BudgetSet p y := by
  change Expenditure p (ScaleBundle a x) ≤ ((a * y : ℝ≥0) : ℝ) ↔ _
  rw [expenditure_scaleBundle, NNReal.coe_mul]
  exact mul_le_mul_iff_right₀ ha

/-- A chosen bundle stays chosen under a positive common scaling of consumption and income. -/
theorem homothetic_choice_scale_pos
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hh : HomotheticPreference r)
    (p : PositivePrices k) (y : ℝ≥0) {a : ℝ≥0} (ha : 0 < a)
    {x : NonnegativeOrthant k} (hx : x ∈ PrefChoice r (BudgetSet p y)) :
    ScaleBundle a x ∈ PrefChoice r (BudgetSet p (a * y)) := by
  refine ⟨(mem_budgetSet_scale_bundle_iff p y ha x).mpr hx.1, ?_⟩
  intro z hz
  have hz' : ScaleBundle a⁻¹ z ∈ BudgetSet p y := by
    have h := (mem_budgetSet_scale_bundle_iff p (a * y) (inv_pos.mpr ha) z).mpr hz
    simpa [← mul_assoc, inv_mul_cancel₀ ha.ne'] using h
  have hr := hh x (ScaleBundle a⁻¹ z) a (hx.2 _ hz')
  rwa [← scaleBundle_mul, mul_inv_cancel₀ ha.ne', scaleBundle_one] at hr

/-- The scaled choice is optimal exactly when the original choice is optimal. -/
theorem homothetic_choice_scale_iff
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hh : HomotheticPreference r)
    (p : PositivePrices k) (y : ℝ≥0) {a : ℝ≥0} (ha : 0 < a) (x : NonnegativeOrthant k) :
    ScaleBundle a x ∈ PrefChoice r (BudgetSet p (a * y)) ↔
      x ∈ PrefChoice r (BudgetSet p y) := by
  constructor
  · intro h
    have h' := homothetic_choice_scale_pos hh p (a * y) (inv_pos.mpr ha) h
    simpa [scaleBundle_inv ha.ne', ← mul_assoc, inv_mul_cancel₀ ha.ne'] using h'
  · exact homothetic_choice_scale_pos hh p y ha

/-- At positive incomes, the entire demand correspondence scales, including multiple maxima. -/
theorem homothetic_choice_set_scale
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hh : HomotheticPreference r)
    (p : PositivePrices k) (y : ℝ≥0) {a : ℝ≥0} (ha : 0 < a) :
    PrefChoice r (BudgetSet p (a * y)) = ScaleBundle a '' PrefChoice r (BudgetSet p y) := by
  ext z
  constructor
  · intro hz
    refine ⟨ScaleBundle a⁻¹ z, ?_, ?_⟩
    · have h := homothetic_choice_scale_pos hh p (a * y) (inv_pos.mpr ha) hz
      simpa [← mul_assoc, inv_mul_cancel₀ ha.ne'] using h
    · rw [← scaleBundle_mul, mul_inv_cancel₀ ha.ne', scaleBundle_one]
  · rintro ⟨x, hx, rfl⟩
    exact homothetic_choice_scale_pos hh p y ha hx

/-- **Problem 3.10(b):** from positive income, every chosen bundle scales by the income ratio. -/
theorem problem_3_10b
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hh : HomotheticPreference r)
    (p : PositivePrices k) (y y' : ℝ≥0) (hy : 0 < y)
    {x : NonnegativeOrthant k} (hx : x ∈ PrefChoice r (BudgetSet p y)) :
    ScaleBundle (y' / y) x ∈ PrefChoice r (BudgetSet p y') := by
  by_cases hy' : y' = 0
  · subst y'
    simp only [zero_div, scaleBundle_zero_scalar, budgetSet_zero]
    refine ⟨rfl, ?_⟩
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    simpa only [scaleBundle_zero_scalar] using hh x x 0 (hx.2 x hx.1)
  · have h := homothetic_choice_scale_pos hh p y (div_pos (pos_iff_ne_zero.mpr hy') hy) hx
    simpa only [div_mul_cancel₀ _ hy.ne'] using h

/-- Degree-one homogeneous utility represents homothetic preference, including at zero scale. -/
theorem homothetic_of_homogeneous {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x) : HomotheticPreference (UtilityPref u) := by
  intro x z a hxz
  change u (ScaleBundle a z) ≤ u (ScaleBundle a x)
  rw [hu, hu]
  exact mul_le_mul_of_nonneg_left hxz a.property

end Kreps.Aggregation.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Antonelli aggregation

Proposition 13.2, Kreps pp. 311–312. Identical convex homothetic preferences yield
equality of the entire aggregate demand correspondence and demand at total income.
Individual incomes may be zero, all incomes may be zero, and demand need not be unique.
-/

namespace Kreps.Aggregation

open Consumer
open scoped NNReal Pointwise

/-- Marshallian demand in the ambient commodity vector space, for Minkowski addition. -/
def ambientDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) : Set (Fin k → ℝ) :=
  Subtype.val '' MarshallianDemand u p y

/-- Internal menu convexity is exactly the usual ambient convexity of its image. -/
theorem convexMenu_image {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {A : Set S} (hA : ConvexMenu hS A) :
    Convex ℝ (Subtype.val '' A) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  refine ⟨Mix hS x z a ha', hA x hx z hz a ha', ?_⟩
  change a • x.val + (1 - a) • z.val = a • x.val + b • z.val
  congr 1
  congr 1
  linarith

/-- Convex preferences make the entire maximizing menu convex. -/
theorem marshallian_convex_of_preference {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (y : ℝ≥0) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (MarshallianDemand u p y) := by
  intro x hx z hz a ha
  refine ⟨budgetSet_convex p y x hx.1 z hz.1 a ha, ?_⟩
  intro w hw
  exact (hz.2 w hw).trans (hc x z (hx.2 z hz.1) a ha)

/-- The demand image is convex under the source's preference hypothesis. -/
theorem ambientDemand_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (y : ℝ≥0) : Convex ℝ (ambientDemand u p y) :=
  convexMenu_image _ (marshallian_convex_of_preference hc p y)

/-- Zero income has exactly the zero bundle as demand. -/
theorem ambientDemand_zero {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) : ambientDemand u p 0 = {0} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z = ZeroBundle k := by simpa only [budgetSet_zero, Set.mem_singleton_iff] using hz.1
    simp [hz0, ZeroBundle]
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨ZeroBundle k, ⟨?_, ?_⟩, rfl⟩
    · rw [budgetSet_zero]; exact Set.mem_singleton _
    · intro z hz
      rw [budgetSet_zero, Set.mem_singleton_iff] at hz
      subst z
      exact le_rfl

/-- Every nonnegative income scales the full unit-income demand set. -/
theorem ambientDemand_income_scale {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (hh : HomotheticPreference (UtilityPref u))
    (p : PositivePrices k) (y : ℝ≥0) :
    ambientDemand u p y = (y : ℝ) • ambientDemand u p 1 := by
  by_cases hy : y = 0
  · subst y
    have hne : (ambientDemand u p 1).Nonempty := (proposition_3_1b hu p 1).image _
    rw [ambientDemand_zero, NNReal.coe_zero, Set.zero_smul_set hne]
    rfl
  · have hs := homothetic_choice_set_scale hh p 1 (pos_iff_ne_zero.mpr hy)
    simp only [mul_one] at hs
    change Subtype.val '' PrefChoice (UtilityPref u) (BudgetSet p y) = _
    rw [hs]
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨ScaleBundle y x, ⟨x, hx, rfl⟩, rfl⟩

/-- Minkowski sums of nonnegative multiples of a nonempty convex set add their scalars. -/
theorem sum_smul_convex {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hc : Convex ℝ C) (hne : C.Nonempty) (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i • C = (∑ i ∈ s, w i) • C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Set.zero_smul_set hne]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))]
    exact (hc.add_smul (hw i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg fun j hj => hw j (Finset.mem_insert_of_mem hj))).symm

/-- **Proposition 13.2 (Antonelli)**: identical convex homothetic preferences aggregate
exactly, as correspondences, at every nonnegative income distribution. -/
theorem proposition_13_2 {k : ℕ} {ι : Type*} [Fintype ι]
    {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (hc : ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (hh : HomotheticPreference (UtilityPref u)) (p : PositivePrices k) (w : ι → ℝ≥0) :
    ∑ i, ambientDemand u p (w i) = ambientDemand u p (∑ i, w i) := by
  calc
    ∑ i, ambientDemand u p (w i) = ∑ i, (w i : ℝ) • ambientDemand u p 1 :=
      Finset.sum_congr rfl fun i _ => ambientDemand_income_scale hu hh p (w i)
    _ = (∑ i, (w i : ℝ)) • ambientDemand u p 1 :=
      sum_smul_convex (ambientDemand_convex hc p 1)
        ((proposition_3_1b hu p 1).image _) Finset.univ (fun i => (w i : ℝ))
        (fun i _ => (w i).property)
    _ = ambientDemand u p (∑ i, w i) := by
      rw [ambientDemand_income_scale hu hh p (∑ i, w i), NNReal.coe_sum]

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consumer demand with endowment income

Kreps, Proposition 13.4, p. 315. The parameter space consists of strictly positive
prices and arbitrary nonnegative endowments, including the zero endowment. The
continuous map from these parameters to the ordinary price-income problem discharges
all existence and continuity hypotheses using the already proved Chapter 3 results.
-/

namespace Kreps.Aggregation

open Consumer Filter
open scoped NNReal Topology

/-- Positive prices and a nonnegative endowment, the parameter domain of the CP-E. -/
abbrev EndowmentParameters (k : ℕ) := PositivePrices k × NonnegativeOrthant k

/-- The value of the endowment at current prices, as nonnegative money income. -/
def endowmentWealth {k : ℕ} (p : PositivePrices k) (e : NonnegativeOrthant k) : ℝ≥0 :=
  ⟨Expenditure p e, expenditure_nonneg p e⟩

/-- The CP-E is the ordinary consumer problem at endowment-valued income. -/
def EndowmentDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : Set (NonnegativeOrthant k) :=
  MarshallianDemand u p (endowmentWealth p e)

/-- The value of the CP-E objective. -/
noncomputable def EndowmentValue {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : ℝ :=
  IndirectUtility u p (endowmentWealth p e)

/-- The endowment-to-income parameter map is continuous, also at zero endowment. -/
theorem continuous_endowmentParameters {k : ℕ} :
    Continuous (fun θ : EndowmentParameters k => (θ.1, endowmentWealth θ.1 θ.2)) := by
  apply continuous_fst.prodMk
  exact expenditure_joint_continuous.subtype_mk _

/-- Continuous changes of parameters preserve the sequential closed-graph property. -/
theorem sequentialUpper_comp {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace X] {A : P → Set X} (hA : SequentialUpper A)
    {f : Q → P} (hf : Continuous f) : SequentialUpper (fun q => A (f q)) := by
  intro q x q₀ x₀ hq hx hm
  exact hA (fun n => f (q n)) x (f q₀) x₀ (hf.continuousAt.tendsto.comp hq) hx hm

/-- A continuous parameter map pulls back local compact bounds. -/
theorem localCompactBound_comp {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace X] {A : P → Set X} (hA : LocalCompactBound A)
    {f : Q → P} (hf : Continuous f) : LocalCompactBound (fun q => A (f q)) := by
  intro q
  obtain ⟨K, hK, hlocal⟩ := hA (f q)
  exact ⟨K, hK, hf.continuousAt.eventually hlocal⟩

/-- **Proposition 13.4(a)** (Kreps, p. 315). The CP-E has a solution for every
strictly positive price vector and nonnegative endowment. -/
theorem proposition_13_4_a {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : (EndowmentDemand u p e).Nonempty :=
  proposition_3_1b hu p (endowmentWealth p e)

/-- **Proposition 13.4(a)**: the supremum is attained and is a finite real utility value. -/
theorem proposition_13_4_a_value {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ∃ x ∈ EndowmentDemand u p e, EndowmentValue u p e = u x := by
  obtain ⟨x, hx⟩ := proposition_13_4_a hu p e
  exact ⟨x, hx, indirectUtility_eq_of_mem hx⟩

/-- **Proposition 13.4(b)**: quasi-concavity makes the entire endowment-demand set convex. -/
theorem proposition_13_4_b_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (EndowmentDemand u p e) :=
  proposition_3_1c_convex hu p (endowmentWealth p e)

/-- **Proposition 13.4(b)**: strict quasi-concavity and continuity give exactly one solution. -/
theorem proposition_13_4_b_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : Continuous u)
    (hu : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : ∃! x, x ∈ EndowmentDemand u p e :=
  proposition_3_1c_unique hc hu p (endowmentWealth p e)

/-- **Proposition 13.4(c)**: endowment demand is upper semicontinuous in the book's
sequential convention and locally bounded, and indirect utility is continuous. -/
theorem proposition_13_4_c {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u) :
    SequentialUpper (fun θ : EndowmentParameters k => EndowmentDemand u θ.1 θ.2) ∧
      LocalCompactBound (fun θ : EndowmentParameters k => EndowmentDemand u θ.1 θ.2) ∧
      Continuous (fun θ : EndowmentParameters k => EndowmentValue u θ.1 θ.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ x θ₀ x₀ hθ hx hm
    exact proposition_3_3b hu (fun n => ((θ n).1, endowmentWealth (θ n).1 (θ n).2))
      x (θ₀.1, endowmentWealth θ₀.1 θ₀.2) x₀
      (continuous_endowmentParameters.continuousAt.tendsto.comp hθ) hx hm
  · intro θ
    obtain ⟨K, hK, hlocal⟩ := marshallianDemand_localCompactBound hu
      (θ.1, endowmentWealth θ.1 θ.2)
    refine ⟨K, hK, ?_⟩
    exact continuous_endowmentParameters.continuousAt.eventually hlocal
  · change Continuous ((fun θ : PriceIncome k => IndirectUtility u θ.1 θ.2) ∘
      (fun θ : EndowmentParameters k => (θ.1, endowmentWealth θ.1 θ.2)))
    exact (proposition_3_3c hu).comp continuous_endowmentParameters

/-- Endowment wealth changes by the same positive factor as all prices. -/
theorem endowmentWealth_scale {k : ℕ} (p : PositivePrices k) (e : NonnegativeOrthant k)
    {a : ℝ} (ha : 0 < a) :
    (endowmentWealth (ScalePrices a ha p) e : ℝ) = a * endowmentWealth p e :=
  expenditure_scalePrices a ha p e

/-- **Proposition 13.4(d)**: demand and value are homogeneous of degree zero in prices
when the endowment is held fixed. -/
theorem proposition_13_4_d {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) {a : ℝ} (ha : 0 < a) :
    EndowmentDemand u (ScalePrices a ha p) e = EndowmentDemand u p e ∧
      EndowmentValue u (ScalePrices a ha p) e = EndowmentValue u p e := by
  have hb : BudgetSet (ScalePrices a ha p) (endowmentWealth (ScalePrices a ha p) e) =
      BudgetSet p (endowmentWealth p e) := by
    ext x
    change Expenditure (ScalePrices a ha p) x ≤ Expenditure (ScalePrices a ha p) e ↔
      Expenditure p x ≤ Expenditure p e
    rw [expenditure_scalePrices, expenditure_scalePrices, mul_le_mul_iff_right₀ ha]
  exact ⟨by simp only [EndowmentDemand, MarshallianDemand, hb],
    by simp only [EndowmentValue, IndirectUtility, hb]⟩

/-- **Proposition 13.4(e)**: a locally insatiable consumer spends exactly the value
of her endowment at every solution. -/
theorem proposition_13_4_e {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k)
    (e : NonnegativeOrthant k) {x : NonnegativeOrthant k} (hx : x ∈ EndowmentDemand u p e) :
    Expenditure p x = Expenditure p e := proposition_3_1d hu p (endowmentWealth p e) hx

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite aggregation of correspondences

The topology needed for Proposition 13.6 and Problem 13.5. Finite products preserve
the sequential closed-graph property and local compact bounds. A continuous image
preserves the former property when the preimage correspondence has a local compact bound;
this compactness hypothesis is essential and is not inferred from a closed graph alone.
-/

namespace Kreps.Aggregation

open Consumer Filter
open scoped Topology

/-- Finite products preserve sequential upper semicontinuity. -/
theorem sequentialUpper_pi {P ι X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (A : ι → P → Set X) (hA : ∀ i, SequentialUpper (A i)) :
    SequentialUpper (fun p => {x : ι → X | ∀ i, x i ∈ A i p}) := by
  intro p x p₀ x₀ hp hx hm i
  exact hA i p (fun n => x n i) p₀ (x₀ i) hp ((tendsto_pi_nhds.mp hx) i)
    (fun n => hm n i)

/-- A finite family of locally compact-bounded correspondences has a product bound. -/
theorem localCompactBound_pi {P ι X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [Finite ι] (A : ι → P → Set X) (hA : ∀ i, LocalCompactBound (A i)) :
    LocalCompactBound (fun p => {x : ι → X | ∀ i, x i ∈ A i p}) := by
  intro p
  choose K hK hlocal using fun i => hA i p
  refine ⟨{x : ι → X | ∀ i, x i ∈ K i}, isCompact_pi_infinite hK, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hlocal] with q hq x hx i
  exact hq i (hx i)

/-- Continuous images preserve local compact bounds. -/
theorem localCompactBound_image {P X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [TopologicalSpace Y] {A : P → Set X}
    (hA : LocalCompactBound A) {f : X → Y} (hf : Continuous f) :
    LocalCompactBound (fun p => f '' A p) := by
  intro p
  obtain ⟨K, hK, hlocal⟩ := hA p
  refine ⟨f '' K, hK.image hf, ?_⟩
  filter_upwards [hlocal] with q hq
  exact Set.image_mono hq

/-- The compact-preimage argument for upper semicontinuity of an aggregate. -/
theorem sequentialUpper_image {P X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    {A : P → Set X} (hA : SequentialUpper A) (hB : LocalCompactBound A)
    {f : X → Y} (hf : Continuous f) : SequentialUpper (fun p => f '' A p) := by
  intro p y p₀ y₀ hp hy hm
  choose x hx hxy using hm
  obtain ⟨K, hK, hlocal⟩ := hB p₀
  have hev : ∀ᶠ n in atTop, x n ∈ K := by
    filter_upwards [hp hlocal] with n hn
    exact hn (hx n)
  obtain ⟨x₀, _, ns, hns, hlim⟩ := hK.tendsto_subseq' hev.frequently
  have hx₀ : x₀ ∈ A p₀ := hA (fun n => p (ns n)) (fun n => x (ns n)) p₀ x₀
    (hp.comp hns.tendsto_atTop) hlim (fun n => hx (ns n))
  refine ⟨x₀, hx₀, ?_⟩
  have hfx := hf.continuousAt.tendsto.comp hlim
  have hfy : Tendsto (fun n => f (x (ns n))) atTop (𝓝 y₀) := by
    simpa only [Function.comp_def, hxy] using hy.comp hns.tendsto_atTop
  exact tendsto_nhds_unique hfx hfy

/-- Adding the current parameter to a correspondence preserves its closed graph. -/
theorem sequentialUpper_parameterGraph {P X : Type*} [TopologicalSpace P] [T2Space P]
    [TopologicalSpace X] {A : P → Set X} (hA : SequentialUpper A) :
    SequentialUpper (fun p => {q : P × X | q.1 = p ∧ q.2 ∈ A p}) := by
  intro p q p₀ q₀ hp hq hm
  have hfirst : q₀.1 = p₀ := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.comp hq)
    (by simpa only [Function.comp_def, show (fun n => (q n).1) = p from
      funext fun n => (hm n).1] using hp)
  exact ⟨hfirst, hA p (fun n => (q n).2) p₀ q₀.2 hp
    (continuous_snd.continuousAt.tendsto.comp hq) (fun n => (hm n).2)⟩

/-- A compact neighborhood of the parameter and a local compact bound give a compact
bound for the parameterized graph. -/
theorem localCompactBound_parameterGraph {P X : Type*} [TopologicalSpace P]
    [WeaklyLocallyCompactSpace P] [TopologicalSpace X] {A : P → Set X}
    (hA : LocalCompactBound A) :
    LocalCompactBound (fun p => {q : P × X | q.1 = p ∧ q.2 ∈ A p}) := by
  intro p
  obtain ⟨C, hC, hCp⟩ := exists_compact_mem_nhds p
  obtain ⟨K, hK, hlocal⟩ := hA p
  refine ⟨C ×ˢ K, hC.prod hK, ?_⟩
  filter_upwards [hCp, hlocal] with q hq hlocal z hz
  exact ⟨hz.1.symm ▸ hq, hlocal hz.2⟩

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Individual and aggregate excess demand

Kreps Definition 13.5, Proposition 13.6 and Problem 13.5, pp. 315–316 and 328.
Consumption remains nonnegative; net trades are unrestricted real commodity vectors.
All results include zero endowments and correspondence-valued consumer demand.
-/

namespace Kreps.Aggregation

open Consumer Filter
open scoped NNReal Pointwise Topology

/-- **Definition 13.5(a)**: net trades obtained by subtracting the endowment from demand. -/
def ExcessDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : Set (Fin k → ℝ) :=
  (fun x : NonnegativeOrthant k => x.val - e.val) '' EndowmentDemand u p e

/-- The source's translated-membership formulation of excess demand. -/
theorem mem_excessDemand_iff {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) (z : Fin k → ℝ) :
    z ∈ ExcessDemand u p e ↔ ∃ h : 0 ≤ z + e.val,
      (⟨z + e.val, h⟩ : NonnegativeOrthant k) ∈ EndowmentDemand u p e := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [sub_add_cancel] using ⟨x.property, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨z + e.val, h⟩, hx, add_sub_cancel_right z e.val⟩

/-- Every feasible net trade is bounded below by the negative endowment. -/
theorem excessDemand_lower_bound {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) {z : Fin k → ℝ}
    (hz : z ∈ ExcessDemand u p e) : -e.val ≤ z := by
  rcases hz with ⟨x, _, rfl⟩
  intro j
  have hx := x.property j
  change (0 : ℝ) ≤ x.val j at hx
  dsimp
  linarith

/-- **Problem 13.5(a)**: the individual excess-demand set is nonempty. -/
theorem excessDemand_nonempty {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    (ExcessDemand u p e).Nonempty := (proposition_13_4_a hu p e).image _

/-- **Problem 13.5(a,c,d)**: translating optimizers preserves the attained indirect
utility value; its continuity and price homogeneity are Proposition 13.4(c,d). -/
theorem excessDemand_attains_value {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ∃ z ∈ ExcessDemand u p e, ∃ h : 0 ≤ z + e.val,
      EndowmentValue u p e = u ⟨z + e.val, h⟩ := by
  obtain ⟨x, hx, hv⟩ := proposition_13_4_a_value hu p e
  refine ⟨x.val - e.val, ⟨x, hx, rfl⟩, ?_⟩
  simpa only [sub_add_cancel] using ⟨x.property, hv⟩

/-- Quasi-concavity implies the source's ordinal convexity condition. -/
theorem convexPreference_of_quasiConcave {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u) :
    ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u) := by
  intro x y hxy a ha
  have h := hc x y a ha
  rwa [min_eq_right hxy] at h

/-- **Problem 13.5(b)**: convex preferences give convex excess-demand sets. -/
theorem excessDemand_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) : Convex ℝ (ExcessDemand u p e) := by
  have heq : ExcessDemand u p e = (fun x : Fin k → ℝ => x - e.val) ''
      ambientDemand u p (endowmentWealth p e) := by
    simp only [ExcessDemand, ambientDemand, EndowmentDemand, Set.image_image]
  rw [heq]
  simpa only [sub_eq_add_neg, add_comm] using
    (ambientDemand_convex hc p (endowmentWealth p e)).translate (-e.val)

/-- **Problem 13.5(b)** in Proposition 13.4's utility formulation. -/
theorem excessDemand_convex_of_quasiConcave {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : Convex ℝ (ExcessDemand u p e) :=
  excessDemand_convex (convexPreference_of_quasiConcave hc) p e

/-- **Problem 13.5(c)**: individual excess demand has a sequentially closed graph. -/
theorem excessDemand_sequentialUpper {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    SequentialUpper (fun θ : EndowmentParameters k => ExcessDemand u θ.1 θ.2) := by
  intro θ z θ₀ z₀ hθ hz hm
  choose x hx hxz using hm
  have hxval : Tendsto (fun n => (x n).val) atTop (𝓝 (z₀ + θ₀.2.val)) := by
    have he := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hθ
    have heq : (fun n => (x n).val) = (fun n => z n + (θ n).2.val) := by
      funext n
      rw [← hxz n, sub_add_cancel]
    rw [heq]
    exact hz.add he
  have hnonneg : 0 ≤ z₀ + θ₀.2.val :=
    isClosed_Ici.mem_of_tendsto hxval (Eventually.of_forall fun n => (x n).property)
  have hxlim : Tendsto x atTop (𝓝 (⟨z₀ + θ₀.2.val, hnonneg⟩ : NonnegativeOrthant k)) :=
    tendsto_subtype_rng.mpr hxval
  refine ⟨⟨z₀ + θ₀.2.val, hnonneg⟩,
    (proposition_13_4_c hu).1 θ x θ₀ _ hθ hxlim hx, ?_⟩
  exact add_sub_cancel_right z₀ θ₀.2.val

/-- **Problem 13.5(c)**: varying both prices and endowments preserves local boundedness. -/
theorem excessDemand_localCompactBound {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    LocalCompactBound (fun θ : EndowmentParameters k => ExcessDemand u θ.1 θ.2) := by
  intro θ
  obtain ⟨K, hK, hlocal⟩ := (proposition_13_4_c hu).2.1 θ
  let F : (Fin k → ℝ) × (Fin k → ℝ) → Fin k → ℝ := fun q => q.1 - q.2
  have hF : Continuous F := continuous_fst.sub continuous_snd
  refine ⟨F '' ((Subtype.val '' K) ×ˢ Metric.closedBall θ.2.val 1),
    ((hK.image continuous_subtype_val).prod (isCompact_closedBall _ _)).image hF, ?_⟩
  have he : ∀ᶠ η : EndowmentParameters k in 𝓝 θ,
      η.2.val ∈ Metric.closedBall θ.2.val 1 :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
      (Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [hlocal, he] with η hη heη z hz
  rcases hz with ⟨x, hx, rfl⟩
  exact ⟨(x.val, η.2.val), ⟨⟨x, hη hx, rfl⟩, heη⟩, rfl⟩

/-- **Problem 13.5(d)**: net trades are unchanged by a common positive price scaling. -/
theorem excessDemand_homogeneous {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) {a : ℝ} (ha : 0 < a) :
    ExcessDemand u (ScalePrices a ha p) e = ExcessDemand u p e := by
  simp only [ExcessDemand, (proposition_13_4_d u p e ha).1]

/-- **Problem 13.5(e)**: a demanded net trade has zero value at current prices. -/
theorem excessDemand_walras {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k)
    (e : NonnegativeOrthant k) {z : Fin k → ℝ} (hz : z ∈ ExcessDemand u p e) :
    ∑ j, p.val j * z j = 0 := by
  rcases hz with ⟨x, hx, rfl⟩
  have h := proposition_13_4_e hu p e hx
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

/-- **Revealed-preference restriction, p. 317**: two individually demanded net trades
cannot both be strictly affordable at the other observation's price. -/
theorem excessDemand_no_mutual_strict_affordability {k : ℕ}
    {u : NonnegativeOrthant k → ℝ} (hu : LocallyInsatiable (UtilityPref u))
    (p q : PositivePrices k) (e : NonnegativeOrthant k) {z z' : Fin k → ℝ}
    (hz : z ∈ ExcessDemand u p e) (hz' : z' ∈ ExcessDemand u q e) :
    ¬ ((∑ j, p.val j * z' j) < 0 ∧ (∑ j, q.val j * z j) < 0) := by
  rcases hz with ⟨x, hx, rfl⟩
  rcases hz' with ⟨y, hy, rfl⟩
  rintro ⟨hp, hq⟩
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hp hq
  have hpy : Expenditure p y < Expenditure p e := sub_neg.mp hp
  have hqx : Expenditure q x < Expenditure q e := sub_neg.mp hq
  have hxy : u x ≤ u y := hy.2 x hqx.le
  have hyp : y ∈ EndowmentDemand u p e :=
    ⟨hpy.le, fun w hw => (hx.2 w hw).trans hxy⟩
  exact hpy.ne (proposition_13_4_e hu p e hyp)

/-- **Definition 13.5(b)**: aggregate excess demand is the finite Minkowski sum. -/
def AggregateExcessDemand {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (e : ι → NonnegativeOrthant k)
    (p : PositivePrices k) : Set (Fin k → ℝ) := ∑ i, ExcessDemand (u i) p (e i)

/-- The Minkowski sum is the continuous summation image of the product correspondence. -/
theorem aggregateExcessDemand_image {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (e : ι → NonnegativeOrthant k)
    (p : PositivePrices k) :
    AggregateExcessDemand u e p = (fun z : ι → Fin k → ℝ => ∑ i, z i) ''
      {z | ∀ i, z i ∈ ExcessDemand (u i) p (e i)} := by
  ext z
  simp only [AggregateExcessDemand, Set.mem_finsetSum, Finset.mem_univ, forall_const,
    Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, hz⟩
    exact ⟨g, fun i => hg, hz⟩
  · rintro ⟨g, hg, hz⟩
    exact ⟨g, fun {i} => hg i, hz⟩

/-- **Proposition 13.6**: aggregate excess demand has a sequentially closed graph
and a local compact bound, proved from the primitive continuity of individual utilities. -/
theorem proposition_13_6_continuity {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (e : ι → NonnegativeOrthant k) :
    SequentialUpper (AggregateExcessDemand u e) ∧
      LocalCompactBound (AggregateExcessDemand u e) := by
  let A := fun i (p : PositivePrices k) => ExcessDemand (u i) p (e i)
  have hA : ∀ i, SequentialUpper (A i) := fun i =>
    sequentialUpper_comp (f := fun p : PositivePrices k => (p, e i))
      (excessDemand_sequentialUpper (hu i)) (continuous_id.prodMk continuous_const)
  have hB : ∀ i, LocalCompactBound (A i) := fun i =>
    localCompactBound_comp (f := fun p : PositivePrices k => (p, e i))
      (excessDemand_localCompactBound (hu i))
      (continuous_id.prodMk continuous_const)
  have hf : Continuous (fun z : ι → Fin k → ℝ => ∑ i, z i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  have heq : AggregateExcessDemand u e = (fun p =>
      (fun z : ι → Fin k → ℝ => ∑ i, z i) '' {z | ∀ i, z i ∈ A i p}) :=
    funext (aggregateExcessDemand_image u e)
  rw [heq]
  exact ⟨sequentialUpper_image (sequentialUpper_pi A hA) (localCompactBound_pi A hB) hf,
    localCompactBound_image (localCompactBound_pi A hB) hf⟩

/-- **Proposition 13.6**: aggregate excess demand is homogeneous of degree zero. -/
theorem proposition_13_6_homogeneous {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (e : ι → NonnegativeOrthant k)
    (p : PositivePrices k) {a : ℝ} (ha : 0 < a) :
    AggregateExcessDemand u e (ScalePrices a ha p) = AggregateExcessDemand u e p := by
  exact Finset.sum_congr rfl fun i _ => excessDemand_homogeneous (u i) p (e i) ha

/-- **Proposition 13.6**: each aggregate excess demand obeys Walras' law. -/
theorem proposition_13_6_walras {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, LocallyInsatiable (UtilityPref (u i)))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) {z : Fin k → ℝ}
    (hz : z ∈ AggregateExcessDemand u e p) : ∑ j, p.val j * z j = 0 := by
  rw [aggregateExcessDemand_image] at hz
  rcases hz with ⟨d, hd, rfl⟩
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => excessDemand_walras (hu i) p (e i) (hd i)

/-- **Proposition 13.6**: convex individual preferences give convex aggregate excess demand. -/
theorem proposition_13_6_convex {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ}
    (hc : ∀ i, ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref (u i)))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) :
    Convex ℝ (AggregateExcessDemand u e p) :=
  convex_sum _ (fun i _ => excessDemand_convex (hc i) p (e i))

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuous excess-demand functions

Corollary 13.7 and the uniqueness part of Problem 13.5. Strict convexity of preferences
is a primitive hypothesis; neither singleton demand nor continuity of a selection is assumed.
-/

namespace Kreps.Aggregation

open Consumer Filter
open scoped NNReal Pointwise Topology

/-- Strict convexity of utility-induced preference is the strict quasi-concavity condition. -/
theorem strictlyQuasiConcave_of_preference {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u)) :
    StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u := by
  intro x y hxy h a ha
  exact lt_of_not_ge (hc x y hxy h a ha).2

/-- Strict quasi-concavity gives strictly convex represented preferences. -/
theorem strictlyConvexPreference_of_quasiConcave {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u) :
    StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u) := by
  intro x y hxy h a ha
  exact ⟨(hc x y hxy h a ha).le, not_le.mpr (hc x y hxy h a ha)⟩

/-- Choose an actual optimizer, whose existence follows from continuity of utility. -/
noncomputable def endowmentSelection {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    NonnegativeOrthant k := Classical.choose (proposition_13_4_a hu p e)

/-- The selected consumption bundle solves the endowment consumer problem. -/
theorem endowmentSelection_mem {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    endowmentSelection u hu p e ∈ EndowmentDemand u p e :=
  Classical.choose_spec (proposition_13_4_a hu p e)

/-- Strictly convex preferences make the entire consumption correspondence a singleton. -/
theorem endowmentDemand_singleton {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    EndowmentDemand u p e = {endowmentSelection u hu p e} := by
  obtain ⟨x, _, huniq⟩ := proposition_13_4_b_unique hu
    (strictlyQuasiConcave_of_preference hc) p e
  ext z
  constructor
  · intro hz
    exact (huniq z hz).trans (huniq _ (endowmentSelection_mem u hu p e)).symm
  · intro hz
    rw [Set.mem_singleton_iff.mp hz]
    exact endowmentSelection_mem u hu p e

/-- The endowment demand selection is jointly continuous under strict convexity. -/
theorem endowmentSelection_continuous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u)) :
    Continuous (fun θ : EndowmentParameters k => endowmentSelection u hu θ.1 θ.2) := by
  apply continuous_of_singleton_correspondence
  · intro θ x θ₀ x₀ hθ hx hm
    have hmem : x₀ ∈ EndowmentDemand u θ₀.1 θ₀.2 :=
      (proposition_13_4_c hu).1 θ x θ₀ x₀ hθ hx (fun n => by
        change x n ∈ EndowmentDemand u (θ n).1 (θ n).2
        rw [endowmentDemand_singleton hu hc]
        exact hm n)
    rwa [endowmentDemand_singleton hu hc] at hmem
  · intro θ
    obtain ⟨K, hK, hlocal⟩ := (proposition_13_4_c hu).2.1 θ
    refine ⟨K, hK, ?_⟩
    filter_upwards [hlocal] with η hη
    rwa [endowmentDemand_singleton hu hc] at hη

/-- **Definition 13.5(a)**: the selected individual net-trade function. -/
noncomputable def excessFunction {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) : Fin k → ℝ :=
  (endowmentSelection u hu p e).val - e.val

/-- Selected excess demand belongs to the actual optimizing net-trade correspondence. -/
theorem excessFunction_mem {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    excessFunction u hu p e ∈ ExcessDemand u p e :=
  ⟨_, endowmentSelection_mem u hu p e, rfl⟩

/-- **Problem 13.5(b)**: strict convexity makes individual excess demand a singleton. -/
theorem excessDemand_singleton {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ExcessDemand u p e = {excessFunction u hu p e} := by
  simp only [ExcessDemand, endowmentDemand_singleton hu hc, Set.image_singleton,
    excessFunction]

/-- **Problem 13.5(b)**: strict quasi-concavity gives precisely one excess-demand vector. -/
theorem excessDemand_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : ∃! z, z ∈ ExcessDemand u p e := by
  rw [excessDemand_singleton hu (strictlyConvexPreference_of_quasiConcave hc)]
  exact ⟨_, rfl, fun _ h => h⟩

/-- **Corollary 13.7**: individual excess demand is jointly continuous in prices and endowment. -/
theorem corollary_13_7_individual_continuous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u)) :
    Continuous (fun θ : EndowmentParameters k => excessFunction u hu θ.1 θ.2) :=
  (continuous_subtype_val.comp (endowmentSelection_continuous hu hc)).sub
    (continuous_subtype_val.comp continuous_snd)

/-- **Corollary 13.7**: the individual function is homogeneous of degree zero in prices. -/
theorem corollary_13_7_individual_homogeneous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) {a : ℝ} (ha : 0 < a) :
    excessFunction u hu (ScalePrices a ha p) e = excessFunction u hu p e := by
  have h := excessFunction_mem u hu (ScalePrices a ha p) e
  rwa [excessDemand_homogeneous u p e ha, excessDemand_singleton hu hc,
    Set.mem_singleton_iff] at h

/-- **Corollary 13.7**: the individual function satisfies Walras' law. -/
theorem corollary_13_7_individual_walras {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (hn : LocallyInsatiable (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ∑ j, p.val j * excessFunction u hu p e j = 0 :=
  excessDemand_walras hn p e (excessFunction_mem u hu p e)

/-- **Definition 13.5(b)**: the aggregate excess-demand function. -/
noncomputable def aggregateExcessFunction {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (hu : ∀ i, Continuous (u i))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) : Fin k → ℝ :=
  ∑ i, excessFunction (u i) (hu i) p (e i)

/-- The aggregate selected function is a member of the Minkowski aggregate correspondence. -/
theorem aggregateExcessFunction_mem {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (hu : ∀ i, Continuous (u i))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) :
    aggregateExcessFunction u hu e p ∈ AggregateExcessDemand u e p := by
  rw [aggregateExcessDemand_image]
  exact ⟨_, fun i => excessFunction_mem (u i) (hu i) p (e i), rfl⟩

/-- The aggregate correspondence is precisely the singleton containing the aggregate function. -/
theorem aggregateExcessDemand_singleton {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (hc : ∀ i, StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ))
      (UtilityPref (u i))) (e : ι → NonnegativeOrthant k) (p : PositivePrices k) :
    AggregateExcessDemand u e p = {aggregateExcessFunction u hu e p} := by
  ext z
  constructor
  · intro hz
    rw [aggregateExcessDemand_image] at hz
    rcases hz with ⟨d, hd, rfl⟩
    apply Finset.sum_congr rfl
    intro i _
    have h := hd i
    rwa [excessDemand_singleton (hu i) (hc i), Set.mem_singleton_iff] at h
  · intro hz
    rw [Set.mem_singleton_iff.mp hz]
    exact aggregateExcessFunction_mem u hu e p

/-- **Corollary 13.7**: the aggregate excess-demand function is continuous. -/
theorem corollary_13_7_aggregate_continuous {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (hc : ∀ i, StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ))
      (UtilityPref (u i))) (e : ι → NonnegativeOrthant k) :
    Continuous (aggregateExcessFunction u hu e) := by
  change Continuous (fun p : PositivePrices k => ∑ i, excessFunction (u i) (hu i) p (e i))
  refine continuous_finsetSum Finset.univ (fun i _ => ?_)
  exact Continuous.comp
    (g := fun θ : EndowmentParameters k => excessFunction (u i) (hu i) θ.1 θ.2)
    (f := fun p : PositivePrices k => (p, e i))
    (corollary_13_7_individual_continuous (hu i) (hc i))
    (show Continuous (fun p : PositivePrices k => (p, e i)) from
      continuous_id.prodMk continuous_const)

/-- **Corollary 13.7**: the aggregate function is homogeneous of degree zero. -/
theorem corollary_13_7_aggregate_homogeneous {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (hc : ∀ i, StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ))
      (UtilityPref (u i))) (e : ι → NonnegativeOrthant k) (p : PositivePrices k)
    {a : ℝ} (ha : 0 < a) :
    aggregateExcessFunction u hu e (ScalePrices a ha p) = aggregateExcessFunction u hu e p :=
  Finset.sum_congr rfl fun i _ => corollary_13_7_individual_homogeneous (hu i) (hc i) p (e i) ha

/-- **Corollary 13.7**: the aggregate function satisfies Walras' law. -/
theorem corollary_13_7_aggregate_walras {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (hn : ∀ i, LocallyInsatiable (UtilityPref (u i)))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) :
    ∑ j, p.val j * aggregateExcessFunction u hu e p j = 0 :=
  proposition_13_6_walras hn e p (aggregateExcessFunction_mem u hu e p)

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Endowment income and price monotonicity

The paragraph following Proposition 13.4 (Kreps p. 315) says that endowment-based
indirect utility is nonincreasing in prices. The statement is false at fixed endowment:
with utility `u(x)=x₁` and endowment `(0,1)`, raising prices from `(1,1)` to `(1,2)`
increases indirect utility from 1 to 2. The utility is continuous and locally insatiable.
This does not contradict the fixed-money-income result in Chapter 3.
-/

namespace Kreps.Aggregation.EndowmentPriceCounterexample

open Consumer

/-- Only the first commodity enters utility. -/
def utility (x : NonnegativeOrthant 2) : ℝ := x.val 0

/-- Initial prices. -/
def firstPrices : PositivePrices 2 := ⟨![1, 1], by intro i; fin_cases i <;> norm_num⟩

/-- The price of the endowed good rises. -/
def secondPrices : PositivePrices 2 := ⟨![1, 2], by intro i; fin_cases i <;> norm_num⟩

/-- One unit of the second good and none of the first. -/
def endowment : NonnegativeOrthant 2 := ⟨![0, 1], by intro i; fin_cases i <;> norm_num⟩

/-- A nonnegative amount of the first good, with no second good. -/
def firstGood (a : ℝ) (ha : 0 ≤ a) : NonnegativeOrthant 2 :=
  ⟨![a, 0], by
    intro i
    fin_cases i
    · exact ha
    · exact le_rfl⟩

/-- The utility satisfies the continuity hypothesis of the CP-E. -/
theorem utility_continuous : Continuous utility :=
  (continuous_apply 0).comp continuous_subtype_val

/-- Increasing all coordinates by an arbitrarily small amount proves local insatiability. -/
theorem utility_locallyInsatiable : LocallyInsatiable (UtilityPref utility) := by
  intro x ε hε
  let y : NonnegativeOrthant 2 := ⟨fun i => x.val i + ε / 2,
    fun i => add_nonneg (x.property i) (by positivity)⟩
  refine ⟨y, ?_, ?_⟩
  · change dist y.val x.val ≤ ε
    apply (dist_pi_le_iff hε.le).mpr
    intro i
    change dist (x.val i + ε / 2) (x.val i) ≤ ε
    rw [Real.dist_eq]
    have h : x.val i + ε / 2 - x.val i = ε / 2 := by ring
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  · change x.val 0 ≤ x.val 0 + ε / 2 ∧ ¬ x.val 0 + ε / 2 ≤ x.val 0
    constructor <;> linarith

/-- At the initial prices, selling the entire endowment buys one unit of the useful good. -/
theorem first_optimal :
    firstGood 1 (by norm_num) ∈ EndowmentDemand utility firstPrices endowment := by
  refine ⟨?_, ?_⟩
  · change Expenditure firstPrices (firstGood 1 _) ≤ Expenditure firstPrices endowment
    norm_num [Expenditure, firstPrices, endowment,
      firstGood, Fin.sum_univ_two]
  · intro x hx
    change Expenditure firstPrices x ≤ Expenditure firstPrices endowment at hx
    have hb : x.val 0 + x.val 1 ≤ 1 := by
      simpa [Expenditure, firstPrices, endowment,
        Fin.sum_univ_two] using hx
    have hn : 0 ≤ x.val 1 := x.property 1
    change x.val 0 ≤ 1
    linarith

/-- At the higher endowment price, the same endowment buys two units of the useful good. -/
theorem second_optimal :
    firstGood 2 (by norm_num) ∈ EndowmentDemand utility secondPrices endowment := by
  refine ⟨?_, ?_⟩
  · change Expenditure secondPrices (firstGood 2 _) ≤ Expenditure secondPrices endowment
    norm_num [Expenditure, secondPrices, endowment,
      firstGood, Fin.sum_univ_two]
  · intro x hx
    change Expenditure secondPrices x ≤ Expenditure secondPrices endowment at hx
    have hb : x.val 0 + 2 * x.val 1 ≤ 2 := by
      simpa [Expenditure, secondPrices, endowment,
        Fin.sum_univ_two] using hx
    have hn : 0 ≤ x.val 1 := x.property 1
    change x.val 0 ≤ 2
    linarith

/-- **Correction to the p. 315 paragraph**: componentwise higher prices can strictly
increase endowment-based indirect utility, even for continuous locally insatiable utility. -/
theorem price_increase_raises_value :
    firstPrices.val ≤ secondPrices.val ∧
      EndowmentValue utility firstPrices endowment = 1 ∧
      EndowmentValue utility secondPrices endowment = 2 := by
  refine ⟨?_, indirectUtility_eq_of_mem first_optimal, indirectUtility_eq_of_mem second_optimal⟩
  intro i
  fin_cases i <;> norm_num [firstPrices, secondPrices]

/-- There is no general antitonicity theorem in prices at fixed endowment. -/
theorem endowmentValue_not_antitone :
    ¬ Antitone (fun p : PositivePrices 2 => EndowmentValue utility p endowment) := by
  intro h
  have hv := h price_increase_raises_value.1
  change EndowmentValue utility secondPrices endowment ≤
    EndowmentValue utility firstPrices endowment at hv
  rw [price_increase_raises_value.2.1, price_increase_raises_value.2.2] at hv
  norm_num at hv

end Kreps.Aggregation.EndowmentPriceCounterexample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Debreu's preliminary decomposition

Kreps I, Problem 13.6, p. 328. The normalized price region has Euclidean norm one
and coordinates at least a positive epsilon. Compactness gives a constant positive
shift of every excess-demand coordinate. The prescribed components sum to the
original excess demand, satisfy Walras' law, and satisfy strict two-price revealed
preference for distinct normalized prices. The diagonal case disproves the literal
unqualified strict conclusion in part (c). This preliminary construction does not
establish the strict-convex-preference realization in Theorem 13.8.
-/

namespace Kreps.Aggregation
open Filter Topology
open scoped BigOperators

/-- Problem 13.6: the closed, Euclidean-normalized positive-price region. -/
def DebreuPriceRegion (k : ℕ) (ε : ℝ) : Set (Fin k → ℝ) :=
  {p | p ⬝ᵥ p = 1 ∧ ∀ i, ε ≤ p i}

/-- The dot-product normalization is exactly Euclidean unit norm, not the function supremum
norm. -/
theorem debreu_normalization_euclidean {k : ℕ} (p : Fin k → ℝ) :
    p ⬝ᵥ p = 1 ↔ ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  have he := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 p)
  simp only [pow_two] at he
  change ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin k))‖ *
    ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin k))‖ = p ⬝ᵥ p at he
  constructor
  · intro hp; nlinarith [norm_nonneg (WithLp.toLp 2 p)]
  · intro hp; rw [hp] at he; norm_num at he; exact he.symm

/-- A positive coordinate floor makes the normalized price region compact. -/
theorem debreuPriceRegion_compact {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsCompact (DebreuPriceRegion k ε) := by
  have hc : IsClosed (DebreuPriceRegion k ε) := by
    have he : IsClosed {p : Fin k → ℝ | p ⬝ᵥ p = 1} :=
      isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
    have hi : IsClosed {p : Fin k → ℝ | ∀ i, ε ≤ p i} := by
      have h := isClosed_iInter fun i : Fin k => isClosed_le
        (continuous_const : Continuous (fun _ : Fin k → ℝ => ε)) (continuous_apply i)
      convert h using 1
      ext p
      simp
    exact he.inter hi
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : Fin k → ℝ) 1)) hc
  intro p hp
  refine ⟨fun i => (hε.le.trans (hp.2 i)), fun i => ?_⟩
  have hi : p i * p i ≤ p ⬝ᵥ p :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (p j)) (Finset.mem_univ i)
  rw [hp.1] at hi
  change p i ≤ 1
  nlinarith

/-- Continuity on the compact price region supplies a constant shift making all coefficients
positive. -/
theorem debreu_positive_coefficients {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : (Fin k → ℝ) → Fin k → ℝ} (hz : ContinuousOn z (DebreuPriceRegion k ε)) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ DebreuPriceRegion k ε, ∀ i, 0 < z p i + a * p i := by
  obtain ⟨C, hC⟩ := (debreuPriceRegion_compact hε).exists_bound_of_continuousOn hz
  let R := max C 0
  have hR : 0 ≤ R := le_max_right _ _
  refine ⟨(R + 1) / ε, div_pos (by linarith) hε, ?_⟩
  intro p hp i
  have hb : |z p i| ≤ R := (norm_le_pi_norm (z p) i).trans ((hC p hp).trans (le_max_left _ _))
  have hm := mul_le_mul_of_nonneg_left (hp.2 i) (div_pos (by linarith : 0 < R + 1) hε).le
  rw [div_mul_cancel₀ _ hε.ne'] at hm
  linarith [(abs_le.mp hb).1]

/-- Problem 13.6: the prescribed coordinate component of excess demand. -/
noncomputable def debreuComponent {k : ℕ} (z p : Fin k → ℝ) (a : ℝ) (h : Fin k) :
    Fin k → ℝ := (z h + a * p h) • (Pi.single h 1 - p h • p)

/-- Continuous excess demand and shift give continuous coordinate components. -/
theorem debreu_component_continuous {k : ℕ} {S : Set (Fin k → ℝ)}
    {z : (Fin k → ℝ) → Fin k → ℝ} {a : (Fin k → ℝ) → ℝ}
    (hz : ContinuousOn z S) (ha : ContinuousOn a S) (h : Fin k) :
    ContinuousOn (fun p => debreuComponent (z p) p (a p) h) S := by
  unfold debreuComponent
  exact ((continuous_apply h).comp_continuousOn hz |>.add
    (ha.mul ((continuous_apply h).continuousOn))).smul
      (continuousOn_const.sub (((continuous_apply h).continuousOn).smul continuousOn_id))

/-- Problem 13.6(a): the coordinate components sum to the original Walras-law vector. -/
theorem problem_13_6a {k : ℕ} {p z : Fin k → ℝ} {a : ℝ}
    (hn : p ⬝ᵥ p = 1) (hw : p ⬝ᵥ z = 0) :
    ∑ h, debreuComponent z p a h = z := by
  ext i
  simp only [debreuComponent, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hsum : ∑ h, (z h + a * p h) * p h = a := by
    calc
      _ = p ⬝ᵥ z + a * (p ⬝ᵥ p) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = a := by rw [hn, hw]; ring
  calc
    (∑ h, (z h + a * p h) * ((Pi.single h 1 : Fin k → ℝ) i - p h * p i)) =
        (∑ h, (z h + a * p h) * (Pi.single h 1 : Fin k → ℝ) i) -
          (∑ h, (z h + a * p h) * p h) * p i := by
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = z i := by simp [Pi.single_apply, mul_ite, hsum]

/-- Problem 13.6(b): each coordinate component separately satisfies Walras' law. -/
theorem problem_13_6b {k : ℕ} {p : Fin k → ℝ} (hn : p ⬝ᵥ p = 1)
    (z : Fin k → ℝ) (a : ℝ) (h : Fin k) : p ⬝ᵥ debreuComponent z p a h = 0 := by
  simp [debreuComponent, dotProduct_smul, dotProduct_sub, hn]

/-- Distinct Euclidean unit vectors have dot product strictly below one. -/
theorem unit_price_dot_lt_one {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hne : p ≠ q) : p ⬝ᵥ q < 1 := by
  have hs : 0 < ∑ i, (p i - q i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have he : (∑ i, (p i - q i) ^ 2) = p ⬝ᵥ p + q ⬝ᵥ q - 2 * (p ⬝ᵥ q) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, hp, hq] at hs
  linarith

/-- Problem 13.6(c), corrected: distinct normalized prices satisfy strict revealed preference. -/
theorem problem_13_6c {k : ℕ} {p q z w : Fin k → ℝ} {a b : ℝ} (h : Fin k)
    (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hne : p ≠ q)
    (hpp : 0 < p h) (hqp : 0 < q h)
    (hz : 0 < z h + a * p h) (hw : 0 < w h + b * q h)
    (haff : q ⬝ᵥ debreuComponent z p a h ≤ 0) :
    0 < p ⬝ᵥ debreuComponent w q b h := by
  have hd := unit_price_dot_lt_one hp hq hne
  have he : q h ≤ p h * (p ⬝ᵥ q) := by
    simp only [debreuComponent, dotProduct_smul, dotProduct_sub, dotProduct_single,
      mul_one, smul_eq_mul] at haff
    rw [dotProduct_comm q p] at haff
    nlinarith
  have hqplt : q h < p h := he.trans_lt (mul_lt_of_lt_one_right hpp hd)
  have hs : 0 < p h - q h * (p ⬝ᵥ q) := by
    have hlt := mul_lt_of_lt_one_right hqp hd
    linarith
  simpa only [debreuComponent, dotProduct_smul, dotProduct_sub, dotProduct_single,
    mul_one, smul_eq_mul] using mul_pos hw hs

/-- At identical prices Walras' law contradicts the printed strict conclusion of Problem
13.6(c). -/
theorem problem_13_6c_needs_distinct_prices {k : ℕ} {p : Fin k → ℝ}
    (hp : p ⬝ᵥ p = 1) (z : Fin k → ℝ) (a : ℝ) (h : Fin k) :
    p ⬝ᵥ debreuComponent z p a h ≤ 0 ∧ ¬ 0 < p ⬝ᵥ debreuComponent z p a h := by
  rw [problem_13_6b hp]
  exact ⟨le_rfl, lt_irrefl _⟩

/-- The prescribed component sells every other good at strictly positive prices. -/
theorem debreu_component_other_negative {k : ℕ} {p z : Fin k → ℝ} {a : ℝ}
    {h j : Fin k} (hj : j ≠ h) (hhp : 0 < p h) (hjp : 0 < p j)
    (hc : 0 < z h + a * p h) : debreuComponent z p a h j < 0 := by
  simp only [debreuComponent, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Pi.single_eq_of_ne hj, zero_sub]
  exact mul_neg_of_pos_of_neg hc (neg_neg_of_pos (mul_pos hhp hjp))

/-- The component buys its own good when another price coordinate is nonzero. -/
theorem debreu_component_own_positive {k : ℕ} {p z : Fin k → ℝ} {a : ℝ}
    (hn : p ⬝ᵥ p = 1) (h : Fin k) (hc : 0 < z h + a * p h)
    (hother : ∃ j, j ≠ h ∧ p j ≠ 0) : 0 < debreuComponent z p a h h := by
  classical
  obtain ⟨j, hj, hjp⟩ := hother
  have hs : 0 < ∑ i ∈ Finset.univ.erase h, p i * p i :=
    Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, mul_self_pos.mpr hjp⟩
  have he := Finset.add_sum_erase Finset.univ (fun i => p i * p i) (Finset.mem_univ h)
  change p h * p h + (∑ i ∈ Finset.univ.erase h, p i * p i) = p ⬝ᵥ p at he
  rw [hn] at he
  simp only [debreuComponent, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same]
  exact mul_pos hc (by linarith)

/-- Problem 13.6, assembled: primitive continuity and Walras' law yield the prescribed
decomposition and corrected revealed preference. -/
theorem problem_13_6 {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : (Fin k → ℝ) → Fin k → ℝ} (hz : ContinuousOn z (DebreuPriceRegion k ε))
    (hW : ∀ p ∈ DebreuPriceRegion k ε, p ⬝ᵥ z p = 0) :
    ∃ a : ℝ, 0 < a ∧
      (∀ p ∈ DebreuPriceRegion k ε, ∀ h, 0 < z p h + a * p h) ∧
      (∀ h, ContinuousOn (fun p => debreuComponent (z p) p a h) (DebreuPriceRegion k ε)) ∧
      (∀ p ∈ DebreuPriceRegion k ε, ∑ h, debreuComponent (z p) p a h = z p) ∧
      (∀ p ∈ DebreuPriceRegion k ε, ∀ h, p ⬝ᵥ debreuComponent (z p) p a h = 0) ∧
      (∀ p ∈ DebreuPriceRegion k ε, ∀ q ∈ DebreuPriceRegion k ε, p ≠ q → ∀ h,
        q ⬝ᵥ debreuComponent (z p) p a h ≤ 0 →
          0 < p ⬝ᵥ debreuComponent (z q) q a h) := by
  obtain ⟨a, ha, hc⟩ := debreu_positive_coefficients hε hz
  refine ⟨a, ha, hc, fun h => debreu_component_continuous hz continuousOn_const h,
    fun p hp => problem_13_6a hp.1 (hW p hp),
    fun p hp h => problem_13_6b hp.1 (z p) a h, ?_⟩
  intro p hp q hq hne h hAff
  exact problem_13_6c h hp.1 hq.1 hne (hε.trans_le (hp.2 h))
    (hε.trans_le (hq.2 h)) (hc p hp h) (hc q hq h) hAff

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exact inner radii of the four-point grids

Kreps I, Problem 13.7, p. 328. The real grid has inner radius one. Its Cartesian
square has inner radius `sqrt 5 / 2` in the Euclidean metric. The complex plane
is used as the real Euclidean plane; the distance identity and an explicit bridge
to `EuclideanSpace ℝ (Fin 2)` are proved. The upper bound expresses each point as
a convex combination of a nearest grid corner and its two neighbors. Points just
above an edge midpoint prove that every smaller radius fails. Both finite sets
attain their scalar radii, so the infimum convention introduces no discrepancy.
-/

namespace Kreps.Aggregation
open scoped ENNReal NNReal

/-- The literal one-dimensional set in Problem 13.7. -/
def fourPointGrid : Set ℝ := {1, 2, 3, 4}

/-- The convex hull of the four-point grid lies between its endpoints. -/
theorem fourPointGrid_hull_bounds {x : ℝ} (hx : x ∈ convexHull ℝ fourPointGrid) :
    1 ≤ x ∧ x ≤ 4 := by
  apply convexHull_min (t := Set.Icc (1 : ℝ) 4) ?_ (convex_Icc _ _) hx
  intro y hy
  simp only [fourPointGrid, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> norm_num

/-- Every point between one and four lies between adjacent grid points. -/
theorem fourPointGrid_bracket {x : ℝ} (hx : 1 ≤ x ∧ x ≤ 4) :
    ∃ a : ℝ, a ∈ fourPointGrid ∧ a + 1 ∈ fourPointGrid ∧ a ≤ x ∧ x ≤ a + 1 := by
  by_cases h2 : x ≤ 2
  · exact ⟨1, by simp [fourPointGrid], by norm_num [fourPointGrid], hx.1, by linarith⟩
  by_cases h3 : x ≤ 3
  · exact ⟨2, by simp [fourPointGrid], by norm_num [fourPointGrid], by linarith, by linarith⟩
  exact ⟨3, by simp [fourPointGrid], by norm_num [fourPointGrid], by linarith, by linarith [hx.2]⟩

/-- Adjacent grid points give a radius-one certificate for the line grid. -/
theorem fourPointGrid_radius_bound : InnerRadiusBound fourPointGrid 1 := by
  intro x hx
  obtain ⟨a, ha, hb, hax, hxb⟩ := fourPointGrid_bracket (fourPointGrid_hull_bounds hx)
  have ha' : a ∈ fourPointGrid ∩ Metric.closedBall x 1 :=
    ⟨ha, by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith⟩
  have hb' : a + 1 ∈ fourPointGrid ∩ Metric.closedBall x 1 :=
    ⟨hb, by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith⟩
  have hh := (convex_convexHull ℝ (fourPointGrid ∩ Metric.closedBall x 1))
    (subset_convexHull ℝ _ ha') (subset_convexHull ℝ _ hb')
    (show 0 ≤ a + 1 - x by linarith) (show 0 ≤ x - a by linarith)
    (show a + 1 - x + (x - a) = 1 by ring)
  convert hh using 1
  simp only [smul_eq_mul]
  ring

/-- Points immediately to the right of one rule out every radius below one. -/
theorem fourPointGrid_radius_lower {r : ℝ} (hr : 0 ≤ r)
    (h : InnerRadiusBound fourPointGrid r) : 1 ≤ r := by
  by_contra hn
  have hr1 : r < 1 := lt_of_not_ge hn
  let x : ℝ := 1 + (1 - r) / 2
  have hx1 : 1 < x := by dsimp [x]; linarith
  have hx2 : x < 2 := by dsimp [x]; linarith
  have hx : x ∈ convexHull ℝ fourPointGrid := by
    have hh := (convex_convexHull ℝ fourPointGrid)
      (subset_convexHull ℝ _ (by simp [fourPointGrid] : (1 : ℝ) ∈ fourPointGrid))
      (subset_convexHull ℝ _ (by simp [fourPointGrid] : (2 : ℝ) ∈ fourPointGrid))
      (show 0 ≤ 2 - x by linarith) (show 0 ≤ x - 1 by linarith)
      (show 2 - x + (x - 1) = 1 by ring)
    convert hh using 1
    simp
    ring
  have hs : fourPointGrid ∩ Metric.closedBall x r ⊆ Set.Iic (1 : ℝ) := by
    rintro y ⟨hy, hyr⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hyr
    simp only [fourPointGrid, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    dsimp [x] at hyr
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [Set.mem_Iic] <;> linarith
  have := convexHull_min hs (convex_Iic (1 : ℝ)) (h x hx)
  exact (not_le_of_gt hx1) this

/-- Problem 13.7, first part: the exact inner radius of the real four-point grid is one. -/
theorem problem_13_7_line : innerRadius fourPointGrid = 1 := by
  apply le_antisymm
  · simpa using innerRadius_le_of_bound (by norm_num : (0 : ℝ) ≤ 1) fourPointGrid_radius_bound
  · have hf : fourPointGrid.Finite := by simp [fourPointGrid]
    have h := fourPointGrid_radius_lower ENNReal.toReal_nonneg (innerRadius_attained_of_finite hf)
    have hn := (innerRadius_lt_top_of_isBounded hf.isBounded).ne
    exact_mod_cast (ENNReal.toReal_le_toReal (by norm_num) hn).mp (by simpa using h)

/-- The literal Cartesian square of the four-point grid, in the Euclidean complex plane. -/
def fourPointSquare : Set ℂ := {z | z.re ∈ fourPointGrid ∧ z.im ∈ fourPointGrid}

/-- Choose a nearest grid point and a neighboring point toward the given coordinate. -/
theorem fourPointGrid_nearest {x : ℝ} (hx : 1 ≤ x ∧ x ≤ 4) :
    ∃ a u t : ℝ, a ∈ fourPointGrid ∧ a + u ∈ fourPointGrid ∧
      u ^ 2 = 1 ∧ 0 ≤ t ∧ t ≤ 1 / 2 ∧ x = a + t * u := by
  obtain ⟨b, hb, hb1, hbx, hxb⟩ := fourPointGrid_bracket hx
  by_cases ht : x - b ≤ 1 / 2
  · refine ⟨b, 1, x - b, hb, hb1, by norm_num, by linarith, ht, ?_⟩
    ring
  · refine ⟨b + 1, -1, b + 1 - x, hb1, ?_, by norm_num, by linarith,
      by linarith, ?_⟩
    · simpa using hb
    · ring

/-- The complex plane uses the ordinary sum of squared coordinate differences. -/
theorem complex_dist_sq (x y : ℂ) :
    dist x y ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, pow_two]

/-- The real/imaginary coordinate map preserves Euclidean distance exactly. -/
theorem complex_dist_euclidean (z w : ℂ) :
    dist z w = dist (WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![w.re, w.im]) := by
  have he := EuclideanSpace.real_norm_sq_eq
    ((WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![w.re, w.im])
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero] at he
  change ‖(WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2)) -
    WithLp.toLp 2 ![w.re, w.im]‖ ^ 2 =
      (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 at he
  rw [← dist_eq_norm] at he
  nlinarith [complex_dist_sq z w, dist_nonneg (x := z) (y := w),
    dist_nonneg (x := (WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2)))
      (y := WithLp.toLp 2 ![w.re, w.im])]

/-- A nonnegative three-point combination with total weight one belongs to the convex hull. -/
theorem triangle_mem_convexHull {S : Set ℂ} {a b c : ℂ} {s t : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    (1 - s - t) • a + s • b + t • c ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).sum_mem (t := Finset.univ)
    (w := ![1 - s - t, s, t]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_succ])
    (by
      intro i _
      fin_cases i
      · exact subset_convexHull ℝ S ha
      · exact subset_convexHull ℝ S hb
      · exact subset_convexHull ℝ S hc)
  simpa [Fin.sum_univ_succ, add_assoc] using h

/-- A point in a quarter of a unit cell is a convex combination of three grid points at distance
at most sqrt(5)/2. -/
theorem square_corner_radius {a b u v s t : ℝ}
    (ha : a ∈ fourPointGrid) (hau : a + u ∈ fourPointGrid)
    (hb : b ∈ fourPointGrid) (hbv : b + v ∈ fourPointGrid)
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (⟨a + s * u, b + t * v⟩ : ℂ) ∈
      convexHull ℝ (fourPointSquare ∩
        Metric.closedBall (⟨a + s * u, b + t * v⟩ : ℂ) (Real.sqrt 5 / 2)) := by
  let x : ℂ := ⟨a + s * u, b + t * v⟩
  let A : ℂ := ⟨a, b⟩
  let B : ℂ := ⟨a + u, b⟩
  let C : ℂ := ⟨a, b + v⟩
  have hr : 0 ≤ Real.sqrt 5 / 2 := by positivity
  have hr2 : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hss : s ^ 2 ≤ 1 / 4 := by nlinarith
  have htt : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hs1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
  have ht1 : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have hA : A ∈ fourPointSquare ∩ Metric.closedBall x (Real.sqrt 5 / 2) := by
    refine ⟨⟨ha, hb⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have he : dist A x ^ 2 = s ^ 2 + t ^ 2 := by
      rw [complex_dist_sq]
      change (a - (a + s * u)) ^ 2 + (b - (b + t * v)) ^ 2 = _
      calc
        _ = s ^ 2 * u ^ 2 + t ^ 2 * v ^ 2 := by ring
        _ = _ := by rw [hu, hv]; ring
    nlinarith [dist_nonneg (x := A) (y := x)]
  have hB : B ∈ fourPointSquare ∩ Metric.closedBall x (Real.sqrt 5 / 2) := by
    refine ⟨⟨hau, hb⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have he : dist B x ^ 2 = (1 - s) ^ 2 + t ^ 2 := by
      rw [complex_dist_sq]
      change (a + u - (a + s * u)) ^ 2 + (b - (b + t * v)) ^ 2 = _
      calc
        _ = (1 - s) ^ 2 * u ^ 2 + t ^ 2 * v ^ 2 := by ring
        _ = _ := by rw [hu, hv]; ring
    nlinarith [dist_nonneg (x := B) (y := x)]
  have hC : C ∈ fourPointSquare ∩ Metric.closedBall x (Real.sqrt 5 / 2) := by
    refine ⟨⟨ha, hbv⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have he : dist C x ^ 2 = s ^ 2 + (1 - t) ^ 2 := by
      rw [complex_dist_sq]
      change (a - (a + s * u)) ^ 2 + (b + v - (b + t * v)) ^ 2 = _
      calc
        _ = s ^ 2 * u ^ 2 + (1 - t) ^ 2 * v ^ 2 := by ring
        _ = _ := by rw [hu, hv]; ring
    nlinarith [dist_nonneg (x := C) (y := x)]
  have h := triangle_mem_convexHull hA hB hC hs ht (by linarith)
  convert h using 1
  apply Complex.ext <;> simp [A, B, C, Complex.add_re, Complex.add_im] <;> ring

/-- The planar grid hull lies in the coordinate square from one to four. -/
theorem fourPointSquare_hull_bounds {x : ℂ} (hx : x ∈ convexHull ℝ fourPointSquare) :
    (1 ≤ x.re ∧ x.re ≤ 4) ∧ (1 ≤ x.im ∧ x.im ≤ 4) := by
  have hc : Convex ℝ {z : ℂ | (1 ≤ z.re ∧ z.re ≤ 4) ∧ (1 ≤ z.im ∧ z.im ≤ 4)} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] at *
    constructor <;> constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.mpr ha.1.1),
      mul_nonneg ht (sub_nonneg.mpr hb.1.1), mul_nonneg hs (sub_nonneg.mpr ha.1.2),
      mul_nonneg ht (sub_nonneg.mpr hb.1.2), mul_nonneg hs (sub_nonneg.mpr ha.2.1),
      mul_nonneg ht (sub_nonneg.mpr hb.2.1), mul_nonneg hs (sub_nonneg.mpr ha.2.2),
      mul_nonneg ht (sub_nonneg.mpr hb.2.2)]
  apply convexHull_min ?_ hc hx
  intro z hz
  exact ⟨fourPointGrid_hull_bounds (subset_convexHull ℝ _ hz.1),
    fourPointGrid_hull_bounds (subset_convexHull ℝ _ hz.2)⟩

/-- Nearest-corner triangles supply the planar radius certificate sqrt(5)/2. -/
theorem fourPointSquare_radius_bound :
    InnerRadiusBound fourPointSquare (Real.sqrt 5 / 2) := by
  intro x hx
  obtain ⟨hxr, hxi⟩ := fourPointSquare_hull_bounds hx
  obtain ⟨a, u, s, ha, hau, hu, hs, hs', hxe⟩ := fourPointGrid_nearest hxr
  obtain ⟨b, v, t, hb, hbv, hv, ht, ht', hye⟩ := fourPointGrid_nearest hxi
  have he : x = (⟨a + s * u, b + t * v⟩ : ℂ) := Complex.ext hxe hye
  rw [he]
  exact square_corner_radius ha hau hb hbv hu hv hs hs' ht ht'

/-- Points just above a lower-edge midpoint rule out every smaller Euclidean radius. -/
theorem fourPointSquare_radius_lower {r : ℝ} (hr : 0 ≤ r)
    (h : InnerRadiusBound fourPointSquare r) : Real.sqrt 5 / 2 ≤ r := by
  by_contra hn
  have hrlt : r < Real.sqrt 5 / 2 := lt_of_not_ge hn
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hr2 : r ^ 2 < 5 / 4 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  let δ : ℝ := (5 / 4 - r ^ 2) / 4
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1 / 2 := by dsimp [δ]; nlinarith [sq_nonneg r]
  let x : ℂ := ⟨3 / 2, 1 + δ⟩
  have hx : x ∈ convexHull ℝ fourPointSquare := by
    have ht := square_corner_radius (a := 1) (b := 1) (u := 1) (v := 1)
      (s := 1 / 2) (t := δ) (by simp [fourPointGrid]) (by norm_num [fourPointGrid])
      (by simp [fourPointGrid]) (by norm_num [fourPointGrid]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hd.le hd'
    norm_num at ht
    exact convexHull_mono Set.inter_subset_left ht
  have hc : Convex ℝ {z : ℂ | z.im ≤ 1} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.smul_im, smul_eq_mul] at *
    nlinarith [mul_nonneg hs (sub_nonneg.mpr ha), mul_nonneg ht (sub_nonneg.mpr hb)]
  have hsub : fourPointSquare ∩ Metric.closedBall x r ⊆ {z : ℂ | z.im ≤ 1} := by
    rintro z ⟨hz, hzr⟩
    have hreal : 1 / 4 ≤ (z.re - 3 / 2) ^ 2 := by
      rcases hz.1 with he | he | he | he
      all_goals rw [he]; norm_num
    have hdist : dist z x ^ 2 ≤ r ^ 2 := by
      rw [Metric.mem_closedBall] at hzr
      nlinarith [dist_nonneg (x := z) (y := x)]
    rw [complex_dist_sq] at hdist
    change (z.re - 3 / 2) ^ 2 + (z.im - (1 + δ)) ^ 2 ≤ r ^ 2 at hdist
    have hde : 4 * δ = 5 / 4 - r ^ 2 := by dsimp [δ]; ring
    rcases hz.2 with he | he | he | he
    · change z.im ≤ 1
      rw [he]
    all_goals rw [he] at hdist; exfalso; nlinarith [sq_nonneg δ]
  have hh := convexHull_min hsub hc (h x hx)
  change 1 + δ ≤ 1 at hh
  linarith

/-- The Cartesian square of the four-point grid is finite. -/
theorem fourPointSquare_finite : fourPointSquare.Finite := by
  have hf : fourPointGrid.Finite := by simp [fourPointGrid]
  apply ((hf.prod hf).image (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))).subset
  intro z hz
  exact ⟨(z.re, z.im), hz, rfl⟩

/-- Problem 13.7, second part: the exact Euclidean inner radius is sqrt(5)/2. -/
theorem problem_13_7_plane : innerRadius fourPointSquare = ENNReal.ofReal (Real.sqrt 5 / 2) := by
  apply le_antisymm (innerRadius_le_of_bound (by positivity) fourPointSquare_radius_bound)
  have h := fourPointSquare_radius_lower ENNReal.toReal_nonneg
    (innerRadius_attained_of_finite fourPointSquare_finite)
  have hn := (innerRadius_lt_top_of_isBounded fourPointSquare_finite.isBounded).ne
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hn).mp
  simpa [ENNReal.toReal_ofReal (show 0 ≤ Real.sqrt 5 / 2 by positivity)] using h

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal fixed-share income allocation

Kreps I, Problem 13.4(a), p. 327. Weighted AM–GM and its equality criterion
prove the prescribed unique maximizer. The proof includes zero weights and zero
total income, both explicitly allowed on the rendered source page. A zero exponent
contributes one; no positive-share restriction is imposed.
-/

namespace Kreps.Aggregation
open scoped BigOperators

/-- Problem 13.4(a): the weighted product of individual utility values at assigned incomes. -/
noncomputable def weightedIncomeProduct {ι : Type*} [Fintype ι]
    (α β y : ι → ℝ) : ℝ := ∏ i, (β i * y i) ^ α i

/-- Normalize income allocations by their fixed-share candidate; zero weights contribute one. -/
theorem incomeProduct_factor {ι : Type*} [Fintype ι]
    {α β y : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 < β i)
    (hy : ∀ i, 0 ≤ y i) (hY : 0 < Y) :
    weightedIncomeProduct α β y = weightedIncomeProduct α β (fun i => α i * Y) *
      ∏ i, (y i / (α i * Y)) ^ α i := by
  unfold weightedIncomeProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : α i = 0
  · simp [hi]
  · rw [← Real.mul_rpow (mul_nonneg (hβ i).le (mul_nonneg (hα i) hY.le))
      (div_nonneg (hy i) (mul_nonneg (hα i) hY.le))]
    congr 1
    field_simp

/-- At positive total income the fixed-share product is positive, including zero-share
consumers. -/
theorem incomeProduct_optimum_positive {ι : Type*} [Fintype ι]
    {α β : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 < β i)
    (hY : 0 < Y) : 0 < weightedIncomeProduct α β (fun i => α i * Y) := by
  apply Finset.prod_pos
  intro i _
  by_cases hi : α i = 0
  · simp [hi]
  · exact Real.rpow_pos_of_pos (mul_pos (hβ i)
      (mul_pos (lt_of_le_of_ne (hα i) (Ne.symm hi)) hY)) _

/-- The weighted sum of normalized incomes is at most one; zero shares cannot increase it. -/
theorem incomeShare_ratio_sum_le {ι : Type*} [Fintype ι]
    {α y : ι → ℝ} {Y : ℝ} (hy : ∀ i, 0 ≤ y i)
    (hY : 0 < Y) (hs : ∑ i, y i ≤ Y) :
    ∑ i, α i * (y i / (α i * Y)) ≤ 1 := by
  calc
    _ ≤ ∑ i, y i / Y := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : α i = 0
      · simp only [hi, zero_mul, div_zero]
        exact div_nonneg (hy i) hY.le
      · have he : α i * (y i / (α i * Y)) = y i / Y := by field_simp
        exact he.le
    _ = (∑ i, y i) / Y := (Finset.sum_div _ _ _).symm
    _ ≤ 1 := (div_le_one hY).mpr hs

/-- Weighted AM–GM bounds every feasible allocation by the fixed-share income allocation. -/
theorem incomeProduct_max {ι : Type*} [Fintype ι]
    {α β y : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1)
    (hβ : ∀ i, 0 < β i) (hy : ∀ i, 0 ≤ y i) (hY : 0 < Y) (hs : ∑ i, y i ≤ Y) :
    weightedIncomeProduct α β y ≤ weightedIncomeProduct α β (fun i => α i * Y) := by
  have hg := Real.geom_mean_le_arith_mean_weighted Finset.univ α
    (fun i => y i / (α i * Y)) (fun i _ => hα i) hsα
    (fun i _ => div_nonneg (hy i) (mul_nonneg (hα i) hY.le))
  have hle := hg.trans (incomeShare_ratio_sum_le hy hY hs)
  rw [incomeProduct_factor hα hβ hy hY]
  exact mul_le_of_le_one_right (incomeProduct_optimum_positive hα hβ hY).le hle

/-- Equality in the income-product bound forces every income to equal its share, including zero
shares. -/
theorem incomeProduct_unique {ι : Type*} [Fintype ι]
    {α β y : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1)
    (hβ : ∀ i, 0 < β i) (hy : ∀ i, 0 ≤ y i) (hY : 0 < Y) (hs : ∑ i, y i ≤ Y)
    (he : weightedIncomeProduct α β y = weightedIncomeProduct α β (fun i => α i * Y)) :
    y = fun i => α i * Y := by
  have hp := incomeProduct_optimum_positive hα hβ hY
  rw [incomeProduct_factor hα hβ hy hY] at he
  have hp1 : ∏ i, (y i / (α i * Y)) ^ α i = 1 := by nlinarith
  have hg := Real.geom_mean_le_arith_mean_weighted Finset.univ α
    (fun i => y i / (α i * Y)) (fun i _ => hα i) hsα
    (fun i _ => div_nonneg (hy i) (mul_nonneg (hα i) hY.le))
  have hs1 : ∑ i, α i * (y i / (α i * Y)) = 1 :=
    le_antisymm (incomeShare_ratio_sum_le hy hY hs) (hp1 ▸ hg)
  have hsame := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ α
    (fun i => y i / (α i * Y)) (fun i _ => hα i) hsα
    (fun i _ => div_nonneg (hy i) (mul_nonneg (hα i) hY.le))).mp (hp1.trans hs1.symm)
  have hpos : ∀ i, α i ≠ 0 → y i = α i * Y := by
    intro i hi
    have hh := hsame i (Finset.mem_univ _) hi
    rw [hs1] at hh
    exact (div_eq_one_iff_eq (mul_ne_zero hi hY.ne')).mp hh
  have hle : ∀ i, α i * Y ≤ y i := by
    intro i
    by_cases hi : α i = 0
    · simpa [hi] using hy i
    · exact (hpos i hi).ge
  have hsum : ∑ i, α i * Y = ∑ i, y i := by
    apply le_antisymm (Finset.sum_le_sum (fun i _ => hle i))
    simpa [← Finset.sum_mul, hsα] using hs
  funext i
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ _)).symm

/-- Nonnegative individual incomes with total expenditure at most the available income. -/
def IncomeAllocations {ι : Type*} [Fintype ι] (Y : ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ Y}

/-- Nonnegative shares summing to one give a feasible income allocation. -/
theorem incomeShares_feasible {ι : Type*} [Fintype ι]
    {α : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hY : 0 ≤ Y) :
    (fun i => α i * Y) ∈ IncomeAllocations Y := by
  refine ⟨fun i => mul_nonneg (hα i) hY, ?_⟩
  rw [← Finset.sum_mul, hsα, one_mul]

/-- At zero total income the only feasible income allocation is zero. -/
theorem zero_income_allocation {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : y ∈ IncomeAllocations 0) : y = 0 := by
  funext i
  have h := Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
  exact le_antisymm (h.trans hy.2) (hy.1 i)

/-- Problem 13.4(a), p. 327: the unique maximizer is the fixed-share allocation, even at zero
income. -/
theorem problem_13_4a {ι : Type*} [Fintype ι]
    {α β y : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1)
    (hβ : ∀ i, 0 < β i) (hY : 0 ≤ Y) :
    (y ∈ IncomeAllocations Y ∧
      ∀ z ∈ IncomeAllocations Y, weightedIncomeProduct α β z ≤ weightedIncomeProduct α β y) ↔
      y = fun i => α i * Y := by
  have hf := incomeShares_feasible hα hsα hY
  by_cases hY0 : Y = 0
  · subst Y
    simp only [mul_zero]
    constructor
    · exact fun h => zero_income_allocation h.1
    · intro he
      subst y
      refine ⟨by simpa only [mul_zero] using hf, fun z hz => ?_⟩
      rw [zero_income_allocation hz]
      exact le_rfl
  have hYp : 0 < Y := lt_of_le_of_ne hY (Ne.symm hY0)
  constructor
  · rintro ⟨hy, hm⟩
    exact incomeProduct_unique hα hsα hβ hy.1 hYp hy.2
      (le_antisymm (incomeProduct_max hα hsα hβ hy.1 hYp hy.2) (hm _ hf))
  · rintro rfl
    exact ⟨hf, fun z hz => incomeProduct_max hα hsα hβ hz.1 hYp hz.2⟩

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Eisenberg–Chipman–Moore aggregation

Kreps I, Proposition 13.3, p. 314, and Problem 13.4(b–e), pp. 327–328.
Representative utility is the book's maximum of weighted products over feasible
allocations. Compactness and continuity prove attainment. Unit-income demand,
homogeneous utility and the optimal income shares give the representative demand
conclusion. All nonnegative incomes and shares, boundary bundles and nonunique
individual demands are included. The final wrapper uses the original preference
assumptions and the specified continuous degree-one utility representations.
Homotheticity of the constructed representative preferences is also proved.

The definitions of consumption, scaling, budget sets, preferences and Marshallian
demand are the existing attributed foundations imported through `Antonelli`.
-/

namespace Kreps.Aggregation
open Consumer
open scoped NNReal Pointwise

/-- Proposition 13.3: nonnegative individual bundles whose sum is bounded by the aggregate
bundle. -/
def allocationBundles {ι : Type*} [Fintype ι] {k : ℕ} (x : NonnegativeOrthant k) :
    Set (ι → NonnegativeOrthant k) := {a | ∑ i, (a i).val ≤ x.val}

/-- The coordinatewise sum of a finite family of nonnegative consumption bundles. -/
def aggregateBundle {ι : Type*} [Fintype ι] {k : ℕ} (a : ι → NonnegativeOrthant k) :
    NonnegativeOrthant k := ⟨∑ i, (a i).val, Finset.sum_nonneg (fun i _ => (a i).property)⟩

/-- The book's weighted product of individual utilities at a feasible allocation. -/
noncomputable def allocationProduct {ι : Type*} [Fintype ι] {k : ℕ}
    (α : ι → ℝ) (u : ι → NonnegativeOrthant k → ℝ) (a : ι → NonnegativeOrthant k) : ℝ :=
  ∏ i, (u i (a i)) ^ α i

/-- Proposition 13.3, p. 314: the supremum of weighted utility products over feasible
allocations. Attainment is proved below. -/
noncomputable def representativeUtility {ι : Type*} [Fintype ι] {k : ℕ}
    (α : ι → ℝ) (u : ι → NonnegativeOrthant k → ℝ) (x : NonnegativeOrthant k) : ℝ :=
  sSup (allocationProduct α u '' allocationBundles x)

/-- Aggregate expenditure equals the sum of expenditures on individual bundles. -/
theorem allocation_expenditure_sum {ι : Type*} [Fintype ι] {k : ℕ}
    (p : PositivePrices k) (a : ι → NonnegativeOrthant k) :
    Expenditure p (aggregateBundle a) = ∑ i, Expenditure p (a i) := by
  simp only [Expenditure, aggregateBundle, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- A feasible allocation spends no more than the resource bundle at positive prices. -/
theorem allocation_expenditure_le {ι : Type*} [Fintype ι] {k : ℕ}
    (p : PositivePrices k) {x : NonnegativeOrthant k} {a : ι → NonnegativeOrthant k}
    (ha : a ∈ allocationBundles x) : ∑ i, Expenditure p (a i) ≤ Expenditure p x := by
  rw [← allocation_expenditure_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (ha j) (p.property j).le

/-- Giving every consumer zero is a feasible allocation of every nonnegative resource bundle. -/
theorem allocationBundles_nonempty {ι : Type*} [Fintype ι] {k : ℕ}
    (x : NonnegativeOrthant k) : (allocationBundles (ι := ι) x).Nonempty := by
  refine ⟨fun _ => ZeroBundle k, ?_⟩
  simpa only [allocationBundles, Set.mem_ofPred_eq, ZeroBundle, Finset.sum_const_zero]
    using x.property

/-- The allocation set is closed and lies in a finite product of compact individual budget sets. -/
theorem allocationBundles_compact {ι : Type*} [Fintype ι] {k : ℕ}
    (p : PositivePrices k) (x : NonnegativeOrthant k) :
    IsCompact (allocationBundles (ι := ι) x) := by
  have hc : IsClosed (allocationBundles (ι := ι) x) := by
    change IsClosed {a : ι → NonnegativeOrthant k | ∀ j, (∑ i, (a i).val) j ≤ x.val j}
    simp only [Finset.sum_apply]
    have h := isClosed_iInter (fun j : Fin k => isClosed_le
      (show Continuous (fun a : ι → NonnegativeOrthant k => ∑ i, (a i).val j) by
        apply continuous_finsetSum
        intro i _
        exact (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i)))
      (continuous_const : Continuous (fun _ : ι → NonnegativeOrthant k => x.val j)))
    convert h using 1
    ext a
    simp
  let e : ℝ≥0 := ⟨Expenditure p x, expenditure_nonneg p x⟩
  apply (isCompact_pi_infinite (fun _ : ι => budgetSet_isCompact p e)).of_isClosed_subset hc
  intro a ha i
  exact (Finset.single_le_sum (fun j _ => expenditure_nonneg p (a j))
    (Finset.mem_univ i)).trans (allocation_expenditure_le p ha)

/-- Continuous individual utility and nonnegative weights make the allocation objective
continuous, also at zero utility. -/
theorem allocationProduct_continuous {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hu : ∀ i, Continuous (u i)) : Continuous (allocationProduct α u) := by
  apply continuous_finsetProd
  intro i _
  exact ((hu i).comp (continuous_apply i)).rpow_const (fun _ => Or.inr (hα i))

/-- The representative utility is an actual attained maximum, derived from compactness and
continuity. -/
theorem representativeUtility_attained {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hu : ∀ i, Continuous (u i)) (p : PositivePrices k) (x : NonnegativeOrthant k) :
    ∃ a ∈ allocationBundles x, representativeUtility α u x = allocationProduct α u a ∧
      ∀ b ∈ allocationBundles x, allocationProduct α u b ≤ allocationProduct α u a := by
  obtain ⟨a, ha, hm⟩ := (allocationBundles_compact p x).exists_isMaxOn
    (allocationBundles_nonempty x) (allocationProduct_continuous hα hu).continuousOn
  refine ⟨a, ha, ?_, hm⟩
  apply IsGreatest.csSup_eq
  exact ⟨⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hm hb⟩

/-- Every feasible allocation supplies a lower bound for representative utility. -/
theorem allocationProduct_le_representative {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hu : ∀ i, Continuous (u i)) (p : PositivePrices k) {x : NonnegativeOrthant k}
    {a : ι → NonnegativeOrthant k} (ha : a ∈ allocationBundles x) :
    allocationProduct α u a ≤ representativeUtility α u x := by
  obtain ⟨b, hb, he, hm⟩ := representativeUtility_attained hα hu p x
  rw [he]
  exact hm a ha

/-- Problem 13.4(b): scaling a unit-income demand gives demand and its linear utility value at
every nonnegative income. -/
theorem problem_13_4b {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    {p : PositivePrices k} {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p 1)
    (Y : ℝ≥0) : ScaleBundle Y x ∈ MarshallianDemand u p Y ∧
      u (ScaleBundle Y x) = (Y : ℝ) * u x := by
  refine ⟨?_, hu Y x⟩
  simpa only [div_one, MarshallianDemand] using problem_3_10b (homothetic_of_homogeneous hu) p 1 Y
    (by norm_num) hx

/-- Unit-income demand bounds utility at any bundle by its expenditure times unit-income value. -/
theorem homogeneous_utility_bound {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    {p : PositivePrices k} {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p 1)
    (z : NonnegativeOrthant k) : u z ≤ u x * Expenditure p z := by
  let e : ℝ≥0 := ⟨Expenditure p z, expenditure_nonneg p z⟩
  have hm := (problem_13_4b hu hx e).1.2 z (by
    change Expenditure p z ≤ Expenditure p z
    exact le_rfl)
  change u z ≤ u (ScaleBundle e x) at hm
  rw [hu] at hm
  change u z ≤ Expenditure p z * u x at hm
  linarith

/-- A strictly preferred nonzero-utility bundle forces every unit-income demand to have positive
utility. -/
theorem unit_demand_utility_positive {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    (hn : ∃ z, 0 < u z) {p : PositivePrices k} {x : NonnegativeOrthant k}
    (hx : x ∈ MarshallianDemand u p 1) : 0 < u x := by
  obtain ⟨z, hz⟩ := hn
  have h := homogeneous_utility_bound hu hx z
  by_contra hb
  have hb' : u x ≤ 0 := le_of_not_gt hb
  have := mul_nonpos_of_nonpos_of_nonneg hb' (expenditure_nonneg p z)
  linarith

/-- Every demand at a given income has the same linearly scaled unit-income value, without
unique demand. -/
theorem homogeneous_demand_value {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    {p : PositivePrices k} {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p 1)
    {Y : ℝ≥0} {z : NonnegativeOrthant k} (hz : z ∈ MarshallianDemand u p Y) :
    u z = u x * (Y : ℝ) := by
  have hs := (problem_13_4b hu hx Y).1
  have he : u z = u (ScaleBundle Y x) := le_antisymm (hs.2 z hz.1) (hz.2 _ hs.1)
  rw [he, hu, mul_comm]

/-- Replacing each allocation by its individual expenditure-optimal value weakly increases its
utility product. -/
theorem allocationProduct_bound {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    {p : PositivePrices k} {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ MarshallianDemand (u i) p 1)
    (a : ι → NonnegativeOrthant k) :
    allocationProduct α u a ≤ weightedIncomeProduct α (fun i => u i (xhat i))
      (fun i => Expenditure p (a i)) := by
  apply Finset.prod_le_prod₀
  · intro i _
    exact Real.rpow_nonneg (hn i (a i)) _
  · intro i _
    exact Real.rpow_le_rpow (hn i (a i))
      (homogeneous_utility_bound (hh i) (hxhat i) (a i)) (hα i)

/-- Every aggregate budget-feasible bundle has representative utility bounded by the optimal
fixed-share product. -/
theorem representativeUtility_bound {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x) (hpos : ∀ i, ∃ z, 0 < u i z)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    {p : PositivePrices k} {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ MarshallianDemand (u i) p 1)
    {Y : ℝ≥0} {x : NonnegativeOrthant k} (hx : x ∈ BudgetSet p Y) :
    representativeUtility α u x ≤
      weightedIncomeProduct α (fun i => u i (xhat i)) (fun i => α i * (Y : ℝ)) := by
  obtain ⟨a, ha, he, _⟩ := representativeUtility_attained hα hu p x
  rw [he]
  apply (allocationProduct_bound hα hn hh hxhat a).trans
  have hβ : ∀ i, 0 < u i (xhat i) :=
    fun i => unit_demand_utility_positive (hh i) (hpos i) (hxhat i)
  have hm := ((problem_13_4a hα hsα hβ Y.property).mpr rfl).2
  exact hm _ ⟨fun i => expenditure_nonneg p (a i),
    (allocation_expenditure_le p ha).trans hx⟩

/-- Problem 13.4(c): an attained allocation is weakly improved by unit-income demands scaled to
its individual expenditures. -/
theorem problem_13_4c {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hu : ∀ i, Continuous (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    {p : PositivePrices k} {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ MarshallianDemand (u i) p 1)
    (x : NonnegativeOrthant k) : ∃ a ∈ allocationBundles x,
      representativeUtility α u x = allocationProduct α u a ∧
      representativeUtility α u x ≤
        allocationProduct α u (fun i => ScaleBundle
          (⟨Expenditure p (a i), expenditure_nonneg p (a i)⟩ : ℝ≥0) (xhat i)) := by
  obtain ⟨a, ha, he, _⟩ := representativeUtility_attained hα hu p x
  refine ⟨a, ha, he, ?_⟩
  rw [he]
  apply (allocationProduct_bound hα hn hh hxhat a).trans_eq
  change weightedIncomeProduct α (fun i => u i (xhat i)) (fun i => Expenditure p (a i)) =
    ∏ i, (u i (ScaleBundle (⟨Expenditure p (a i), expenditure_nonneg p (a i)⟩ : ℝ≥0)
      (xhat i))) ^ α i
  unfold weightedIncomeProduct
  apply Finset.prod_congr rfl
  intro i _
  change (u i (xhat i) * Expenditure p (a i)) ^ α i =
    (u i (ScaleBundle (⟨Expenditure p (a i), expenditure_nonneg p (a i)⟩ : ℝ≥0)
      (xhat i))) ^ α i
  apply congrArg (fun r : ℝ => r ^ α i)
  calc
    u i (xhat i) * Expenditure p (a i) = Expenditure p (a i) * u i (xhat i) := mul_comm _ _
    _ = _ := (hh i (⟨Expenditure p (a i), expenditure_nonneg p (a i)⟩ : ℝ≥0) (xhat i)).symm

/-- The prescribed scaled unit-income allocation gives a lower bound for the utility of its
aggregate. -/
theorem scaledAllocation_le_representative {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hu : ∀ i, Continuous (u i)) (p : PositivePrices k)
    (Y : ℝ≥0) (xhat : ι → NonnegativeOrthant k) :
    allocationProduct α u (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)) ≤
      representativeUtility α u
        (aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i))) := by
  apply allocationProduct_le_representative hα hu p
  change (∑ i, (ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)).val) ≤
    ∑ i, (ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)).val
  exact le_rfl

/-- Proposition 13.3, p. 314: fixed-share demands aggregate to demand for the constructed
representative utility, from primitive utility assumptions. -/
theorem proposition_13_3 {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x) (hpos : ∀ i, ∃ z, 0 < u i z)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (p : PositivePrices k) (Y : ℝ≥0) {d : ι → NonnegativeOrthant k}
    (hd : ∀ i, d i ∈ MarshallianDemand (u i) p (⟨α i, hα i⟩ * Y)) :
    aggregateBundle d ∈ MarshallianDemand (representativeUtility α u) p Y := by
  choose xhat hxhat using fun i => proposition_3_1b (hu i) p 1
  have hfeas : aggregateBundle d ∈ BudgetSet p Y := by
    change Expenditure p (aggregateBundle d) ≤ (Y : ℝ)
    rw [allocation_expenditure_sum]
    calc
      _ ≤ ∑ i, α i * (Y : ℝ) := Finset.sum_le_sum (fun i _ => (hd i).1)
      _ = (Y : ℝ) := by rw [← Finset.sum_mul, hsα, one_mul]
  refine ⟨hfeas, fun x hx => ?_⟩
  apply (representativeUtility_bound hα hsα hu hn hpos hh hxhat hx).trans
  have he : weightedIncomeProduct α (fun i => u i (xhat i)) (fun i => α i * (Y : ℝ)) =
      allocationProduct α u d := by
    apply Finset.prod_congr rfl
    intro i _
    rw [homogeneous_demand_value (hh i) (hxhat i) (hd i)]
    rfl
  rw [he]
  exact allocationProduct_le_representative hα hu p (show d ∈ allocationBundles
    (aggregateBundle d) from (by change (∑ i, (d i).val) ≤ ∑ i, (d i).val; exact le_rfl))

/-- Problem 13.4(b): the entire ambient demand correspondence scales from unit income, including
the zero-income endpoint. -/
theorem problem_13_4b_correspondence {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : Continuous u) (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    (p : PositivePrices k) (Y : ℝ≥0) :
    ambientDemand u p Y = (Y : ℝ) • ambientDemand u p 1 :=
  ambientDemand_income_scale hc (homothetic_of_homogeneous hu) p Y

/-- The aggregate of share-scaled unit-income budget-feasible bundles fits the aggregate budget. -/
theorem scaledAggregate_feasible {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1)
    {p : PositivePrices k} (Y : ℝ≥0) {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ BudgetSet p 1) :
    aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)) ∈ BudgetSet p Y := by
  change Expenditure p _ ≤ (Y : ℝ)
  rw [allocation_expenditure_sum]
  calc
    _ ≤ ∑ i, α i * (Y : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [expenditure_scaleBundle]
      exact mul_le_of_le_one_right (mul_nonneg (hα i) Y.property) (hxhat i)
    _ = _ := by rw [← Finset.sum_mul, hsα, one_mul]

/-- Problem 13.4(d): compare the prescribed product, the utility of its aggregate, and the
utility of any representative maximizer. -/
theorem problem_13_4d {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    {p : PositivePrices k} {Y : ℝ≥0} {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ BudgetSet p 1) {x0 : NonnegativeOrthant k}
    (hx0 : x0 ∈ MarshallianDemand (representativeUtility α u) p Y) :
    representativeUtility α u
        (aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i))) ≤
      representativeUtility α u x0 ∧
    allocationProduct α u (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)) ≤
      representativeUtility α u
        (aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i))) :=
  ⟨hx0.2 _ (scaledAggregate_feasible hα hsα Y hxhat),
    scaledAllocation_le_representative hα hu p Y xhat⟩

/-- Problem 13.4(e): the prescribed aggregate reaches the same representative utility as any
maximizing bundle. -/
theorem problem_13_4e {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x) (hpos : ∀ i, ∃ z, 0 < u i z)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    {p : PositivePrices k} (Y : ℝ≥0) {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ MarshallianDemand (u i) p 1) {x0 : NonnegativeOrthant k}
    (hx0 : x0 ∈ MarshallianDemand (representativeUtility α u) p Y) :
    representativeUtility α u x0 = representativeUtility α u
      (aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i))) := by
  have hd := proposition_13_3 hα hsα hu hn hpos hh p Y
    (fun i => (problem_13_4b (hh i) (hxhat i) (⟨α i, hα i⟩ * Y)).1)
  exact le_antisymm (hd.2 x0 hx0.1) (hx0.2 _ hd.1)

/-- Degree-one individual utilities and weights summing to one make the allocation product
degree-one homogeneous. -/
theorem allocationProduct_scale {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (c : ℝ≥0) (a : ι → NonnegativeOrthant k) :
    allocationProduct α u (fun i => ScaleBundle c (a i)) = (c : ℝ) * allocationProduct α u a := by
  unfold allocationProduct
  have hterm : ∀ i, (u i (ScaleBundle c (a i))) ^ α i =
      (c : ℝ) ^ α i * (u i (a i)) ^ α i := by
    intro i
    rw [hh]
    exact Real.mul_rpow (x := (c : ℝ)) c.property (hn i (a i))
  simp only [hterm]
  rw [Finset.prod_mul_distrib]
  have hp : ∏ i, (c : ℝ) ^ α i = (c : ℝ) := by
    calc
      _ = (c : ℝ) ^ (∑ i, α i) :=
        (Real.rpow_sum_of_nonneg (a := (c : ℝ)) c.property (fun i _ => hα i)).symm
      _ = _ := by rw [hsα, Real.rpow_one]
  exact congrArg (fun r : ℝ => r * ∏ i, (u i (a i)) ^ α i) hp

/-- Scaling all individual bundles and aggregate resources by the same nonnegative scalar
preserves feasibility. -/
theorem allocation_scale_feasible {ι : Type*} [Fintype ι] {k : ℕ}
    {x : NonnegativeOrthant k} {a : ι → NonnegativeOrthant k}
    (ha : a ∈ allocationBundles x) (c : ℝ≥0) :
    (fun i => ScaleBundle c (a i)) ∈ allocationBundles (ScaleBundle c x) := by
  intro j
  change (∑ i, (ScaleBundle c (a i)).val) j ≤ (c : ℝ) * x.val j
  simp only [Finset.sum_apply, ScaleBundle, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa only [Finset.sum_apply] using ha j) c.property

/-- The constructed representative utility is degree-one homogeneous at every positive scale. -/
theorem representativeUtility_scale_pos {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (p : PositivePrices k) (x : NonnegativeOrthant k) {c : ℝ≥0} (hc : 0 < c) :
    representativeUtility α u (ScaleBundle c x) = (c : ℝ) * representativeUtility α u x := by
  obtain ⟨a, ha, he, _⟩ := representativeUtility_attained hα hu p x
  obtain ⟨b, hb, hf, _⟩ := representativeUtility_attained hα hu p (ScaleBundle c x)
  apply le_antisymm
  · have hbinv := allocation_scale_feasible hb c⁻¹
    rw [scaleBundle_inv hc.ne'] at hbinv
    have hle := allocationProduct_le_representative hα hu p hbinv
    have hscaled := mul_le_mul_of_nonneg_left hle c.property
    have hscale := allocationProduct_scale hα hsα hn hh c (fun i => ScaleBundle c⁻¹ (b i))
    have hid : (fun i => ScaleBundle c (ScaleBundle c⁻¹ (b i))) = b := by
      funext i
      rw [← scaleBundle_mul, mul_inv_cancel₀ hc.ne', scaleBundle_one]
    rw [hid] at hscale
    exact hf.trans_le (hscale.trans_le hscaled)
  · rw [he, ← allocationProduct_scale hα hsα hn hh]
    exact allocationProduct_le_representative hα hu p (allocation_scale_feasible ha c)

/-- The unnumbered consequence on p. 314: the constructed representative preferences are
homothetic, including zero scaling. -/
theorem representativeUtility_homothetic {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (p : PositivePrices k) : HomotheticPreference (UtilityPref (representativeUtility α u)) := by
  intro x z c hxz
  change representativeUtility α u (ScaleBundle c z) ≤ representativeUtility α u (ScaleBundle c x)
  by_cases hc : c = 0
  · subst c
    simp only [scaleBundle_zero_scalar, le_refl]
  · rw [representativeUtility_scale_pos hα hsα hu hn hh p z (pos_iff_ne_zero.mpr hc),
      representativeUtility_scale_pos hα hsα hu hn hh p x (pos_iff_ne_zero.mpr hc)]
    exact mul_le_mul_of_nonneg_left hxz c.property

/-- A degree-one homogeneous utility is zero at the origin. -/
theorem homogeneous_utility_zero {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hh : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x) : u (ZeroBundle k) = 0 := by
  have h := hh 0 (ZeroBundle k)
  simpa only [scaleBundle_zero_scalar, NNReal.coe_zero, zero_mul] using h

/-- Proposition 13.3 with the book's original preference assumptions: every bundle is weakly
above zero and some bundle is strictly above zero. -/
theorem proposition_13_3_preferences {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    {r : ι → NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hr : ∀ i, Represents (u i) (r i)) (hzero : ∀ i x, r i x (ZeroBundle k))
    (hstrict : ∀ i, ∃ z, Strict (r i) z (ZeroBundle k))
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (p : PositivePrices k) (Y : ℝ≥0) {d : ι → NonnegativeOrthant k}
    (hd : ∀ i, d i ∈ PrefChoice (r i) (BudgetSet p (⟨α i, hα i⟩ * Y))) :
    aggregateBundle d ∈ MarshallianDemand (representativeUtility α u) p Y := by
  have hz : ∀ i, u i (ZeroBundle k) = 0 := fun i => homogeneous_utility_zero (hh i)
  have hn : ∀ i x, 0 ≤ u i x := by
    intro i x
    have h := (hr i x (ZeroBundle k)).mp (hzero i x)
    rwa [hz i] at h
  have hp : ∀ i, ∃ z, 0 < u i z := by
    intro i
    obtain ⟨z, hweak, hnot⟩ := hstrict i
    refine ⟨z, ?_⟩
    have h := not_le.mp (fun h => hnot ((hr i (ZeroBundle k) z).mpr h))
    rwa [hz i] at h
  apply proposition_13_3 hα hsα hu hn hp hh p Y
  intro i
  exact ⟨(hd i).1, fun z hz => (hr i (d i) z).mp ((hd i).2 z hz)⟩

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Comparative statics with endowment income

Kreps I, the paragraph after Proposition 13.4, p. 315. At a fixed endowment,
indirect utility is quasiconvex in positive prices. At fixed prices it is
nondecreasing in endowment, and strictly increasing under local insatiability.
The separate `EndowmentPriceCounterexample` disproves the paragraph's claimed
price antitonicity. These proofs use the actual CP-E value and demand definitions.
-/

namespace Kreps.Aggregation
open Consumer

/-- Increasing the value of the endowment expands the budget and weakly increases indirect
utility. -/
theorem endowmentValue_mono_wealth {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) {e f : NonnegativeOrthant k}
    (hef : Expenditure p e ≤ Expenditure p f) : EndowmentValue u p e ≤ EndowmentValue u p f := by
  obtain ⟨x, hx⟩ := proposition_13_4_a hu p e
  obtain ⟨z, hz⟩ := proposition_13_4_a hu p f
  change IndirectUtility u p _ ≤ IndirectUtility u p _
  rw [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hz]
  exact hz.2 x (hx.1.trans hef)

/-- The p. 315 claim: indirect utility is nondecreasing in the endowment at fixed positive
prices. -/
theorem endowmentValue_monotone {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) : Monotone (EndowmentValue u p) := by
  intro e f hef
  apply endowmentValue_mono_wealth hu p
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hef j) (p.property j).le)

/-- With continuous locally insatiable utility, a strict increase in endowment wealth strictly
raises value. -/
theorem endowmentValue_strict_wealth {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (hl : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k)
    {e f : NonnegativeOrthant k} (hef : Expenditure p e < Expenditure p f) :
    EndowmentValue u p e < EndowmentValue u p f := by
  obtain ⟨x, hx⟩ := proposition_13_4_a hu p e
  obtain ⟨z, hz⟩ := proposition_13_4_a hu p f
  change IndirectUtility u p _ < IndirectUtility u p _
  rw [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hz]
  by_contra hb
  have hbad : u z ≤ u x := le_of_not_gt hb
  have hxnew : x ∈ MarshallianDemand u p (endowmentWealth p f) :=
    ⟨hx.1.trans hef.le, fun y hy => (hz.2 y hy).trans hbad⟩
  have hspent := preferenceChoice_exhausts_budget hl p (endowmentWealth p f) hxnew
  change Expenditure p x = Expenditure p f at hspent
  have hslack : Expenditure p x < Expenditure p f := hx.1.trans_lt hef
  linarith

/-- The p. 315 strict version: a componentwise larger, distinct endowment strictly raises value
under local insatiability. -/
theorem endowmentValue_strictMono {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (hl : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k) :
    StrictMono (EndowmentValue u p) := by
  intro e f hef
  apply endowmentValue_strict_wealth hu hl p
  apply Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hef.le j) (p.property j).le)
  have hne : e.val ≠ f.val := fun h => hef.ne (Subtype.ext h)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left
    (lt_of_le_of_ne (hef.le j) hj) (p.property j)⟩

/-- A convex combination of strictly positive prices remains a strictly positive price vector. -/
def mixPositivePrices {k : ℕ} (p q : PositivePrices k) (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    PositivePrices k := ⟨a • p.val + (1 - a) • q.val, by
  intro j
  change 0 < a * p.val j + (1 - a) * q.val j
  by_cases h0 : a = 0
  · simpa [h0] using q.property j
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha.1 (Ne.symm h0)) (p.property j))
      (mul_nonneg (sub_nonneg.mpr ha.2) (q.property j).le)⟩

/-- Expenditure is linear in a convex combination of prices. -/
theorem expenditure_mix_prices {k : ℕ} (p q : PositivePrices k)
    (a : ℝ) (ha : a ∈ Set.Icc 0 1) (x : NonnegativeOrthant k) :
    Expenditure (mixPositivePrices p q a ha) x =
      a * Expenditure p x + (1 - a) * Expenditure q x := by
  simp only [Expenditure, mixPositivePrices, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every bundle affordable at mixed prices is affordable at at least one original price vector,
with the same endowment. -/
theorem mixed_endowment_budget_subset_union {k : ℕ} (p q : PositivePrices k)
    (a : ℝ) (ha : a ∈ Set.Icc 0 1) (e : NonnegativeOrthant k) :
    BudgetSet (mixPositivePrices p q a ha) (endowmentWealth (mixPositivePrices p q a ha) e) ⊆
      BudgetSet p (endowmentWealth p e) ∪ BudgetSet q (endowmentWealth q e) := by
  intro x hx
  change Expenditure (mixPositivePrices p q a ha) x ≤
    Expenditure (mixPositivePrices p q a ha) e at hx
  rw [expenditure_mix_prices, expenditure_mix_prices] at hx
  by_cases hp : Expenditure p x ≤ Expenditure p e
  · exact Or.inl hp
  · apply Or.inr
    change Expenditure q x ≤ Expenditure q e
    by_contra hq
    have hp' : 0 < Expenditure p x - Expenditure p e := sub_pos.mpr (lt_of_not_ge hp)
    have hq' : 0 < Expenditure q x - Expenditure q e := sub_pos.mpr (lt_of_not_ge hq)
    by_cases h0 : a = 0
    · subst a
      simp only [zero_mul, sub_zero, one_mul] at hx
      linarith
    · have hpos := mul_pos (lt_of_le_of_ne ha.1 (Ne.symm h0)) hp'
      have hnon := mul_nonneg (sub_nonneg.mpr ha.2) hq'.le
      nlinarith

/-- The p. 315 quasiconvexity claim: value at mixed prices is bounded by the maximum of the two
original values. -/
theorem endowmentValue_quasiconvex_prices {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p q : PositivePrices k) (a : ℝ) (ha : a ∈ Set.Icc 0 1)
    (e : NonnegativeOrthant k) :
    EndowmentValue u (mixPositivePrices p q a ha) e ≤
      max (EndowmentValue u p e) (EndowmentValue u q e) := by
  obtain ⟨x, hx⟩ := proposition_13_4_a hu (mixPositivePrices p q a ha) e
  obtain ⟨y, hy⟩ := proposition_13_4_a hu p e
  obtain ⟨z, hz⟩ := proposition_13_4_a hu q e
  change IndirectUtility u _ _ ≤ max (IndirectUtility u _ _) (IndirectUtility u _ _)
  rw [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hy, indirectUtility_eq_of_mem hz]
  rcases mixed_endowment_budget_subset_union p q a ha e hx.1 with h | h
  · exact (hy.2 x h).trans (le_max_left _ _)
  · exact (hz.2 x h).trans (le_max_right _ _)

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Distribution independence and affine Engel curves

Kreps I, equation (13.1) and the argument on pp. 312–313. On a product of open
convex income ranges, distribution-independent aggregate demand forces all
individual Engel curves to be affine with a common slope. At least two consumers
are needed. The derivative equality is derived from feasible income transfers;
neither equal derivatives nor affinity is assumed. The converse, vector-valued
form, Walras normalization and zero-income-limit intercept are also proved.

Prices are held fixed in this local argument, so the resulting coefficients may
depend on prices. The product/convex-domain hypotheses make explicit the local
connected region on which the argument applies; no global assertion across
disconnected domains is made. Problem 13.2's integrability and Gorman indirect
utility characterization are separate obligations.
-/

namespace Kreps.Aggregation
open Filter Topology

/-- A transfer preserving total income and aggregate demand equates the two marginal demands. -/
theorem transfer_invariance_derivatives {f g : ℝ → ℝ} {A B : Set ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hf : DifferentiableOn ℝ f A)
    (hg : DifferentiableOn ℝ g B)
    (hinv : ∀ x ∈ A, ∀ y ∈ B, ∀ t, x + t ∈ A → y - t ∈ B →
      f (x + t) + g (y - t) = f x + g y)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B) : deriv f x = deriv g y := by
  have hdf := (hf x hx).differentiableAt (hA.mem_nhds hx) |>.hasDerivAt
  have hdg := (hg y hy).differentiableAt (hB.mem_nhds hy) |>.hasDerivAt
  have hxmap : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hymap : HasDerivAt (fun t : ℝ => y - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub y
  have hpath : HasDerivAt (fun t => f (x + t) + g (y - t))
      (deriv f x - deriv g y) 0 := by
    have hdg' : HasDerivAt g (deriv g y) (y - 0) := by simpa using hdg
    have hdf' : HasDerivAt f (deriv f x) (x + 0) := by simpa using hdf
    convert (hdf'.comp 0 hxmap).add (hdg'.comp 0 hymap) using 1
    · rfl
    · ring
  have heq : (fun t => f (x + t) + g (y - t)) =ᶠ[𝓝 0] fun _ => f x + g y := by
    have hxa : ∀ᶠ t : ℝ in 𝓝 0, x + t ∈ A :=
      hxmap.continuousAt.eventually (by simpa using hA.mem_nhds hx)
    have hyb : ∀ᶠ t : ℝ in 𝓝 0, y - t ∈ B :=
      hymap.continuousAt.eventually (by simpa using hB.mem_nhds hy)
    filter_upwards [hxa, hyb] with t ht ht'
    exact hinv x hx y hy t ht ht'
  have hc : HasDerivAt (fun t => f (x + t) + g (y - t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (f x + g y)).congr_of_eventuallyEq heq
  have h := hpath.unique hc
  linarith

/-- A constant derivative on an open convex income range integrates to the affine formula. -/
theorem affine_of_constant_derivative {f : ℝ → ℝ} {A : Set ℝ} {b : ℝ}
    (hA : IsOpen A) (hAc : Convex ℝ A) (hf : DifferentiableOn ℝ f A)
    (hb : ∀ x ∈ A, deriv f x = b) {x0 : ℝ} (hx0 : x0 ∈ A) :
    ∀ x ∈ A, f x = (f x0 - b * x0) + b * x := by
  have hd : DifferentiableOn ℝ (fun x => f x - b * x) A :=
    hf.sub (differentiable_id.const_mul b).differentiableOn
  have hz : ∀ x ∈ A, deriv (fun x => f x - b * x) x = 0 := by
    intro x hx
    have hh := ((hf x hx).differentiableAt (hA.mem_nhds hx)).hasDerivAt
    have h := hh.sub ((hasDerivAt_id x).const_mul b)
    change deriv (f - fun x => b * x) x = 0
    simpa [hb x hx] using h.deriv
  intro x hx
  have h := hA.is_const_of_deriv_eq_zero hAc.isPreconnected hd hz hx hx0
  linarith

/-- Two consumers with transfer-invariant aggregate demand have affine Engel curves with a
common slope. -/
theorem two_consumer_affine {f g : ℝ → ℝ} {A B : Set ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hcA : Convex ℝ A) (hcB : Convex ℝ B)
    (hf : DifferentiableOn ℝ f A) (hg : DifferentiableOn ℝ g B)
    (hinv : ∀ x ∈ A, ∀ y ∈ B, ∀ t, x + t ∈ A → y - t ∈ B →
      f (x + t) + g (y - t) = f x + g y)
    {x0 y0 : ℝ} (hx0 : x0 ∈ A) (hy0 : y0 ∈ B) :
    ∃ a c b : ℝ, (∀ x ∈ A, f x = a + b * x) ∧ (∀ y ∈ B, g y = c + b * y) := by
  let b := deriv g y0
  have hfb : ∀ x ∈ A, deriv f x = b :=
    fun x hx => transfer_invariance_derivatives hA hB hf hg hinv hx hy0
  have hgb : ∀ y ∈ B, deriv g y = b := by
    intro y hy
    exact (transfer_invariance_derivatives hA hB hf hg hinv hx0 hy).symm.trans (hfb x0 hx0)
  exact ⟨f x0 - b * x0, g y0 - b * y0, b,
    affine_of_constant_derivative hA hcA hf hfb hx0,
    affine_of_constant_derivative hB hcB hg hgb hy0⟩

/-- At fixed prices, aggregate scalar demand depends only on total income within the specified
income ranges. -/
def DistributionIndependent {ι : Type*} [Fintype ι] (d : ι → ℝ → ℝ) (A : ι → Set ℝ) :
    Prop := ∀ y z : ι → ℝ, (∀ i, y i ∈ A i) → (∀ i, z i ∈ A i) →
      (∑ i, y i) = (∑ i, z i) → (∑ i, d i (y i)) = ∑ i, d i (z i)

/-- Changing one consumer's income changes aggregate demand by exactly that consumer's demand
difference. -/
theorem sum_demand_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ → ℝ) (y : ι → ℝ)
    (i : ι) (t : ℝ) :
    (∑ j, d j (Function.update y i t j)) = (∑ j, d j (y j)) - d i (y i) + d i t := by
  classical
  have he : (fun j => d j (Function.update y i t j)) =
      Function.update (fun j => d j (y j)) i (d i t) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ _)]
  rw [Finset.sdiff_singleton_eq_erase]
  have h := Finset.sum_erase_add Finset.univ (fun j => d j (y j)) (Finset.mem_univ i)
  linarith

/-- Changing two incomes changes only their two contributions to aggregate demand. -/
theorem sum_demand_two_updates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ → ℝ) (θ : ι → ℝ)
    {i j : ι} (hij : i ≠ j) (x y : ℝ) :
    (∑ h, d h (Function.update (Function.update θ i x) j y h)) =
      (∑ h, d h (θ h)) - d i (θ i) - d j (θ j) + d i x + d j y := by
  classical
  rw [sum_demand_update, sum_demand_update, Function.update_of_ne hij.symm]
  ring

/-- Full distribution independence implies the pairwise income-transfer equation inside the
product domain. -/
theorem distribution_pair_transfer {ι : Type*} [Fintype ι]
    {d : ι → ℝ → ℝ} {A : ι → Set ℝ} (hd : DistributionIndependent d A)
    {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ A i) {i j : ι} (hij : i ≠ j)
    {x y t : ℝ} (hx : x ∈ A i) (hy : y ∈ A j)
    (hxt : x + t ∈ A i) (hyt : y - t ∈ A j) :
    d i (x + t) + d j (y - t) = d i x + d j y := by
  classical
  let v := Function.update (Function.update θ i x) j y
  let w := Function.update (Function.update θ i (x + t)) j (y - t)
  have hv : ∀ h, v h ∈ A h := by
    intro h
    by_cases hj : h = j
    · subst h
      simpa [v] using hy
    by_cases hi : h = i
    · subst h
      simpa [v, hij] using hx
    · simpa [v, Function.update_of_ne hj, Function.update_of_ne hi] using hθ h
  have hw : ∀ h, w h ∈ A h := by
    intro h
    by_cases hj : h = j
    · subst h
      simpa [w] using hyt
    by_cases hi : h = i
    · subst h
      simpa [w, hij] using hxt
    · simpa [w, Function.update_of_ne hj, Function.update_of_ne hi] using hθ h
  have he : (∑ h, v h) = ∑ h, w h := by
    have h1 := sum_demand_two_updates (fun _ z => z) θ hij x y
    have h2 := sum_demand_two_updates (fun _ z => z) θ hij (x + t) (y - t)
    dsimp [v, w]
    linarith
  have h := hd v w hv hw he
  have h1 := sum_demand_two_updates d θ hij x y
  have h2 := sum_demand_two_updates d θ hij (x + t) (y - t)
  dsimp [v, w] at h
  linarith

/-- Equation (13.1), p. 312: for at least two consumers, primitive distribution independence
forces affine Engel curves with a common slope on the open convex ranges. -/
theorem distribution_independent_affine {ι : Type*} [Fintype ι] [Nontrivial ι]
    {d : ι → ℝ → ℝ} {A : ι → Set ℝ} (hA : ∀ i, IsOpen (A i))
    (hc : ∀ i, Convex ℝ (A i)) (hd : ∀ i, DifferentiableOn ℝ (d i) (A i))
    (hinv : DistributionIndependent d A) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ A i) :
    ∃ a : ι → ℝ, ∃ b : ℝ, ∀ i x, x ∈ A i → d i x = a i + b * x := by
  obtain ⟨i0, j0, hij⟩ := exists_pair_ne ι
  have hp : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, deriv (d i) x = deriv (d j) y := by
    intro i j hne x hx y hy
    apply transfer_invariance_derivatives (hA i) (hA j) (hd i) (hd j) ?_ hx hy
    intro s hs t ht z hz hz'
    exact distribution_pair_transfer hinv hθ hne hs ht hz hz'
  let b := deriv (d j0) (θ j0)
  have he : ∀ i x, x ∈ A i → deriv (d i) x = b := by
    intro i x hx
    by_cases hi : i = j0
    · subst i
      exact (hp i0 j0 hij (θ i0) (hθ i0) x hx).symm.trans
        (hp i0 j0 hij (θ i0) (hθ i0) (θ j0) (hθ j0))
    · exact hp i j0 hi x hx (θ j0) (hθ j0)
  exact ⟨fun i => d i (θ i) - b * θ i, b, fun i =>
    affine_of_constant_derivative (hA i) (hc i) (hd i) (he i) (hθ i)⟩

/-- The converse on p. 312: common affine slopes make aggregate demand independent of income
distribution. -/
theorem affine_distribution_independent {ι : Type*} [Fintype ι]
    {d : ι → ℝ → ℝ} {A : ι → Set ℝ} {a : ι → ℝ} {b : ℝ}
    (hd : ∀ i x, x ∈ A i → d i x = a i + b * x) : DistributionIndependent d A := by
  intro y z hy hz hsum
  simp only [hd _ _ (hy _), hd _ _ (hz _), Finset.sum_add_distrib, ← Finset.mul_sum, hsum]

/-- The commodity-vector form of equation (13.1), with consumer-specific intercepts and a common
slope vector. -/
theorem distribution_independent_vector_affine {ι : Type*} [Fintype ι] [Nontrivial ι]
    {k : ℕ} {d : ι → ℝ → Fin k → ℝ} {A : ι → Set ℝ}
    (hA : ∀ i, IsOpen (A i)) (hc : ∀ i, Convex ℝ (A i))
    (hd : ∀ i j, DifferentiableOn ℝ (fun y => d i y j) (A i))
    (hinv : ∀ y z : ι → ℝ, (∀ i, y i ∈ A i) → (∀ i, z i ∈ A i) →
      (∑ i, y i) = (∑ i, z i) → (∑ i, d i (y i)) = ∑ i, d i (z i))
    {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ A i) :
    ∃ a : ι → Fin k → ℝ, ∃ b : Fin k → ℝ, ∀ i y, y ∈ A i → d i y = a i + y • b := by
  have he : ∀ j : Fin k, ∃ a : ι → ℝ, ∃ b : ℝ,
      ∀ i y, y ∈ A i → d i y j = a i + b * y := by
    intro j
    apply distribution_independent_affine hA hc (fun i => hd i j) ?_ hθ
    intro y z hy hz hsum
    simpa only [Finset.sum_apply] using congrFun (hinv y z hy hz hsum) j
  choose a b hab using he
  refine ⟨fun i j => a j i, b, fun i y hy => ?_⟩
  funext j
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hab j i y hy

/-- Walras' law forces the common slope to cost one and each affine intercept to cost zero. -/
theorem affine_walras_slope {k : ℕ} {d : ℝ → Fin k → ℝ} {A : Set ℝ}
    {p a b : Fin k → ℝ} (hA : IsOpen A) {x0 : ℝ} (hx0 : x0 ∈ A)
    (hd : ∀ y ∈ A, d y = a + y • b) (hW : ∀ y ∈ A, p ⬝ᵥ d y = y) :
    p ⬝ᵥ b = 1 ∧ p ⬝ᵥ a = 0 := by
  have he : (fun y : ℝ => p ⬝ᵥ a + y * (p ⬝ᵥ b)) =ᶠ[𝓝 x0] fun y => y := by
    filter_upwards [hA.mem_nhds hx0] with y hy
    have h := hW y hy
    rw [hd y hy, dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    exact h
  have hd1 := ((hasDerivAt_id x0).mul_const (p ⬝ᵥ b)).const_add (p ⬝ᵥ a)
  have hd2 := (hasDerivAt_id x0).congr_of_eventuallyEq he
  have hb : p ⬝ᵥ b = 1 := by simpa using hd1.unique hd2
  refine ⟨hb, ?_⟩
  have h := hW x0 hx0
  rw [hd x0 hx0, dotProduct_add, dotProduct_smul, smul_eq_mul, hb, mul_one] at h
  linarith

/-- If the affine formula holds for all positive incomes and demand tends to zero at zero
income, its intercept vanishes. -/
theorem affine_zero_limit_intercept {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, 0 < y → f y = a + b * y)
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 0)) : a = 0 := by
  have ha : Tendsto (fun y : ℝ => a + b * y) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun y : ℝ => a + b * y) := by fun_prop
    simpa using hc.continuousWithinAt.tendsto (s := Set.Ioi (0 : ℝ)) (x := 0)
  have he : f =ᶠ[𝓝[>] 0] fun y => a + b * y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hf y hy
  exact tendsto_nhds_unique ha (hzero.congr' he)

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Quasilinear aggregation with a finite target

Kreps I, p. 313. For arbitrary nonseparable nonmoney utility, finite attainment
of its surplus problem gives a high-income demand formula. Strict concavity
makes the surplus target and demand unique. The common affine Engel slope and
distribution independence of actual aggregate demand follow. Finite attainment
is explicit; the accompanying counterexample shows why it cannot be omitted.

Three definitions and three elementary bundle proofs are selected adapted copies
from Chapter 3 at revision `0c49aa8d029bcc844b4f59c8f0318b147742aaca`:
`NonmoneyPrices`, `NonmoneyBundle`, `expenditure_nonmoney_split`,
`NumeraireResidualBundle`, `nonmoney_residualBundle`, `residualBundle_expenditure`.
See THIRD_PARTY_NOTICES.md for the source modules. Their existing definitions and
proofs are retained in the receiving Consumer namespace. The surplus arguments,
arbitrary nonseparable utility, affine formula and aggregate theorem are new.
-/

namespace Kreps.Aggregation.Consumer
open scoped NNReal
variable {k : ℕ}

/-- The first prices, excluding the linear numeraire price. -/
def NonmoneyPrices (p : PositivePrices (k + 1)) : PositivePrices k :=
  ⟨fun j => p.val j.castSucc, fun j => p.property j.castSucc⟩

/-- Nonmoney quantities of a complete consumption bundle. -/
def NonmoneyBundle (x : NonnegativeOrthant (k + 1)) : NonnegativeOrthant k :=
  ⟨fun j => x.val j.castSucc, fun j => x.property j.castSucc⟩

/-- Expenditure separates into nonmoney expenditure and the final commodity's cost. -/
theorem expenditure_nonmoney_split (p : PositivePrices (k + 1))
    (x : NonnegativeOrthant (k + 1)) :
    Expenditure p x = Expenditure (NonmoneyPrices p) (NonmoneyBundle x) +
      p.val (Fin.last k) * x.val (Fin.last k) := by
  simp [Expenditure, NonmoneyPrices, NonmoneyBundle, Fin.sum_univ_castSucc]

/-- Buy fixed nonmoney quantities and allocate all remaining income to the last good. -/
noncomputable def NumeraireResidualBundle (p : PositivePrices (k + 1))
    (q : NonnegativeOrthant k) (y : ℝ≥0)
    (hy : Expenditure (NonmoneyPrices p) q ≤ (y : ℝ)) : NonnegativeOrthant (k + 1) :=
  ⟨Fin.lastCases (((y : ℝ) - Expenditure (NonmoneyPrices p) q) / p.val (Fin.last k)) q.val, by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last, Pi.zero_apply] using
        div_nonneg (sub_nonneg.mpr hy) (p.property (Fin.last k)).le
    · simpa only [Fin.lastCases_castSucc, Pi.zero_apply] using q.property j⟩

/-- The residual construction preserves every nonmoney quantity. -/
theorem nonmoney_residualBundle (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (y : ℝ≥0) (hy : Expenditure (NonmoneyPrices p) q ≤ (y : ℝ)) :
    NonmoneyBundle (NumeraireResidualBundle p q y hy) = q := by
  apply Subtype.ext
  ext j
  simp [NonmoneyBundle, NumeraireResidualBundle]

/-- The residual construction exhausts the stated income exactly. -/
theorem residualBundle_expenditure (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (y : ℝ≥0) (hy : Expenditure (NonmoneyPrices p) q ≤ (y : ℝ)) :
    Expenditure p (NumeraireResidualBundle p q y hy) = (y : ℝ) := by
  rw [expenditure_nonmoney_split, nonmoney_residualBundle]
  simp only [NumeraireResidualBundle, Fin.lastCases_last]
  rw [mul_div_cancel₀ _ (p.property _).ne']
  ring

end Kreps.Aggregation.Consumer

namespace Kreps.Aggregation
open Consumer
open scoped NNReal

/-- The p. 313 utility: an arbitrary nonmoney utility plus the final numeraire quantity. -/
def quasilinearUtility {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (x : NonnegativeOrthant (k + 1)) : ℝ := v (NonmoneyBundle x) + x.val (Fin.last k)

/-- The income-independent nonmoney objective after eliminating the numeraire budget constraint. -/
noncomputable def nonmoneySurplus {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k) : ℝ :=
  v q - Expenditure (NonmoneyPrices p) q / p.val (Fin.last k)

/-- Every feasible bundle has utility bounded by its nonmoney surplus plus income in numeraire
units. -/
theorem quasilinear_budget_bound {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) {Y : ℝ≥0} {z : NonnegativeOrthant (k + 1)}
    (hz : z ∈ BudgetSet p Y) :
    quasilinearUtility v z ≤
      nonmoneySurplus v p (NonmoneyBundle z) + (Y : ℝ) / p.val (Fin.last k) := by
  have h := hz
  change Expenditure p z ≤ (Y : ℝ) at h
  rw [expenditure_nonmoney_split] at h
  have hn : z.val (Fin.last k) ≤
      ((Y : ℝ) - Expenditure (NonmoneyPrices p) (NonmoneyBundle z)) / p.val (Fin.last k) := by
    apply (le_div_iff₀ (p.property _)).mpr
    nlinarith
  unfold quasilinearUtility nonmoneySurplus
  simp only [sub_div] at hn
  linarith

/-- The residual-income bundle realizes exactly the nonmoney surplus plus numeraire-valued
income. -/
theorem residual_quasilinear_value {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k) (Y : ℝ≥0)
    (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ)) :
    quasilinearUtility v (NumeraireResidualBundle p q Y hY) =
      nonmoneySurplus v p q + (Y : ℝ) / p.val (Fin.last k) := by
  unfold quasilinearUtility
  rw [nonmoney_residualBundle]
  simp only [NumeraireResidualBundle, Fin.lastCases_last, nonmoneySurplus]
  ring

/-- A finite surplus maximizer gives optimal residual-numeraire demand at and above its purchase
cost. -/
theorem finite_surplus_target_optimal {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus v p z ≤ nonmoneySurplus v p q)
    (Y : ℝ≥0) (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ)) :
    NumeraireResidualBundle p q Y hY ∈ MarshallianDemand (quasilinearUtility v) p Y := by
  refine ⟨?_, fun z hz => ?_⟩
  · change Expenditure p _ ≤ (Y : ℝ)
    rw [residualBundle_expenditure]
  · change quasilinearUtility v z ≤ quasilinearUtility v (NumeraireResidualBundle p q Y hY)
    rw [residual_quasilinear_value]
    have h := quasilinear_budget_bound v p hz
    linarith [hq (NonmoneyBundle z)]

/-- A unique finite surplus maximizer makes the residual formula the only demand above its cost. -/
theorem finite_unique_surplus_target_demand {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus v p z ≤ nonmoneySurplus v p q)
    (hunique : ∀ z, nonmoneySurplus v p z = nonmoneySurplus v p q → z = q)
    {Y : ℝ≥0} (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ))
    {x : NonnegativeOrthant (k + 1)} (hx : x ∈ MarshallianDemand (quasilinearUtility v) p Y) :
    x = NumeraireResidualBundle p q Y hY := by
  have hopt := finite_surplus_target_optimal v p q hq Y hY
  have hval : quasilinearUtility v x = quasilinearUtility v (NumeraireResidualBundle p q Y hY) :=
    le_antisymm (hopt.2 x hx.1) (hx.2 _ hopt.1)
  have hbound := quasilinear_budget_bound v p hx.1
  rw [hval, residual_quasilinear_value] at hbound
  have he : nonmoneySurplus v p (NonmoneyBundle x) = nonmoneySurplus v p q :=
    le_antisymm (hq _) (by linarith)
  have hnon := hunique (NonmoneyBundle x) he
  have hnum : x.val (Fin.last k) =
      ((Y : ℝ) - Expenditure (NonmoneyPrices p) q) / p.val (Fin.last k) := by
    unfold quasilinearUtility at hval
    rw [hnon, nonmoney_residualBundle] at hval
    simp only [NumeraireResidualBundle, Fin.lastCases_last] at hval
    linarith
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [NumeraireResidualBundle, Fin.lastCases_last] using hnum
  · have hcoord := congrArg (fun z : NonnegativeOrthant k => z.val j) hnon
    simpa only [NonmoneyBundle, NumeraireResidualBundle, Fin.lastCases_castSucc] using hcoord

/-- Strict concavity of the nonmoney utility makes an attained surplus maximum unique. -/
theorem surplus_unique_of_strictConcave {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hs : StrictConcaveOn ℝ (Set.Ici (0 : Fin k → ℝ)) f)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus (fun x => f x.val) p z ≤
      nonmoneySurplus (fun x => f x.val) p q)
    {z : NonnegativeOrthant k}
    (he : nonmoneySurplus (fun x => f x.val) p z =
      nonmoneySurplus (fun x => f x.val) p q) : z = q := by
  by_contra hne
  let m := Mix (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) z q (1 / 2) (by norm_num)
  have hv : z.val ≠ q.val := fun h => hne (Subtype.ext h)
  have hstrict := hs.2 z.property q.property hv (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hm : (1 / 2 : ℝ) * f z.val + (1 / 2 : ℝ) * f q.val < f m.val := by
    convert hstrict using 1
    norm_num [m, Mix]
  have hc := expenditure_mix (NonmoneyPrices p) z q (1 / 2) (by norm_num)
  change Expenditure (NonmoneyPrices p) m = _ at hc
  norm_num at hc
  have hdiv : Expenditure (NonmoneyPrices p) m / p.val (Fin.last k) =
      (1 / 2 : ℝ) * (Expenditure (NonmoneyPrices p) z / p.val (Fin.last k)) +
      (1 / 2 : ℝ) * (Expenditure (NonmoneyPrices p) q / p.val (Fin.last k)) := by
    rw [hc]
    ring
  have hb := hq m
  unfold nonmoneySurplus at he hb
  linarith

/-- Corrected p. 313 statement: strict concavity and finite surplus attainment give the full
high-income demand formula. -/
theorem strictly_concave_finite_target_demand {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hs : StrictConcaveOn ℝ (Set.Ici (0 : Fin k → ℝ)) f)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus (fun x => f x.val) p z ≤
      nonmoneySurplus (fun x => f x.val) p q)
    (Y : ℝ≥0) (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ)) :
    MarshallianDemand (quasilinearUtility (fun x => f x.val)) p Y =
      {NumeraireResidualBundle p q Y hY} := by
  ext x
  constructor
  · intro hx
    exact Set.mem_singleton_iff.mpr (finite_unique_surplus_target_demand
      (fun x => f x.val) p q hq (fun z hz => surplus_unique_of_strictConcave hs p q hq hz) hY hx)
  · rintro rfl
    exact finite_surplus_target_optimal (fun x => f x.val) p q hq Y hY

/-- The common Engel slope in equation (13.1): zero on nonmoney goods and reciprocal numeraire
price on the final good. -/
noncomputable def numeraireIncomeSlope {k : ℕ} (p : PositivePrices (k + 1)) :
    Fin (k + 1) → ℝ := Fin.lastCases (1 / p.val (Fin.last k)) (fun _ => 0)

/-- The nonmoney target and its negative numeraire purchase cost form the consumer-specific
affine intercept. -/
noncomputable def numeraireIntercept {k : ℕ} (p : PositivePrices (k + 1))
    (q : NonnegativeOrthant k) : Fin (k + 1) → ℝ :=
  Fin.lastCases (-Expenditure (NonmoneyPrices p) q / p.val (Fin.last k)) q.val

/-- The residual construction has exactly the affine Engel form printed on p. 313. -/
theorem residualBundle_affine {k : ℕ} (p : PositivePrices (k + 1))
    (q : NonnegativeOrthant k) (Y : ℝ≥0) (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ)) :
    (NumeraireResidualBundle p q Y hY).val =
      numeraireIntercept p q + (Y : ℝ) • numeraireIncomeSlope p := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [NumeraireResidualBundle, numeraireIntercept, numeraireIncomeSlope,
      Fin.lastCases_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [NumeraireResidualBundle, numeraireIntercept, numeraireIncomeSlope]

/-- The common numeraire income slope has price-weighted value one. -/
theorem numeraireIncomeSlope_walras {k : ℕ} (p : PositivePrices (k + 1)) :
    p.val ⬝ᵥ numeraireIncomeSlope p = 1 := by
  simp [dotProduct, numeraireIncomeSlope, Fin.sum_univ_castSucc, (p.property _).ne']

/-- Every actual high-income demand has the common affine slope when the strictly concave
surplus problem attains its maximum. -/
theorem quasilinear_demand_affine {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hs : StrictConcaveOn ℝ (Set.Ici (0 : Fin k → ℝ)) f)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus (fun x => f x.val) p z ≤
      nonmoneySurplus (fun x => f x.val) p q)
    {Y : ℝ≥0} (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ))
    {x : NonnegativeOrthant (k + 1)}
    (hx : x ∈ MarshallianDemand (quasilinearUtility (fun x => f x.val)) p Y) :
    x.val = numeraireIntercept p q + (Y : ℝ) • numeraireIncomeSlope p := by
  rw [strictly_concave_finite_target_demand hs p q hq Y hY, Set.mem_singleton_iff] at hx
  rw [hx]
  exact residualBundle_affine p q Y hY

/-- Above the individual finite thresholds, the actual aggregate demands agree at any two income
distributions with the same total. -/
theorem quasilinear_aggregate_distribution_independent {ι : Type*} [Fintype ι] {k : ℕ}
    {f : ι → (Fin k → ℝ) → ℝ}
    (hs : ∀ i, StrictConcaveOn ℝ (Set.Ici (0 : Fin k → ℝ)) (f i))
    (p : PositivePrices (k + 1)) (q : ι → NonnegativeOrthant k)
    (hq : ∀ i z, nonmoneySurplus (fun x => f i x.val) p z ≤
      nonmoneySurplus (fun x => f i x.val) p (q i))
    {Y Z : ι → ℝ≥0} (hY : ∀ i, Expenditure (NonmoneyPrices p) (q i) ≤ (Y i : ℝ))
    (hZ : ∀ i, Expenditure (NonmoneyPrices p) (q i) ≤ (Z i : ℝ))
    (hYZ : (∑ i, (Y i : ℝ)) = ∑ i, (Z i : ℝ))
    {x z : ι → NonnegativeOrthant (k + 1)}
    (hx : ∀ i, x i ∈ MarshallianDemand (quasilinearUtility (fun a => f i a.val)) p (Y i))
    (hz : ∀ i, z i ∈ MarshallianDemand (quasilinearUtility (fun a => f i a.val)) p (Z i)) :
    (∑ i, (x i).val) = ∑ i, (z i).val := by
  have hxe := fun i => quasilinear_demand_affine (hs i) p (q i) (hq i) (hY i) (hx i)
  have hze := fun i => quasilinear_demand_affine (hs i) p (q i) (hq i) (hZ i) (hz i)
  simp only [hxe, hze, Finset.sum_add_distrib, ← Finset.sum_smul, hYZ]

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why strict concavity does not ensure a finite wealth threshold

Kreps I, p. 313. The rendered page asserts eventual income independence of
nonmoney demand for strictly concave quasilinear utility and bounded relative
prices. With nonlinear utility `x + 1 - exp(-x)` and prices `(1,2)`, unique demand
is `(income,0)` at every income. Strict concavity, continuity, local insatiability,
bounded relative prices, exact optimality and the failure of every finite
threshold are proved. This matches the qualification already recorded for
Chapter 3, Problem 3.9. `QuasilinearBundles` proves the corrected finite-surplus-
attainment version for arbitrary nonseparable nonmoney utility.
-/

namespace Kreps.Aggregation.QuasilinearThreshold
open Consumer
open scoped NNReal

/-- A strictly concave nonlinear component with marginal utility bounded below by one. -/
noncomputable def nonlinearUtility (x : ℝ) : ℝ := x + 1 - Real.exp (-x)

/-- The nonlinear component has marginal utility one plus exp(-x). -/
theorem nonlinearUtility_hasDeriv (x : ℝ) :
    HasDerivAt nonlinearUtility (1 + Real.exp (-x)) x := by
  convert ((hasDerivAt_id x).add_const 1).sub ((hasDerivAt_id x).neg.exp) using 1
  · funext t
    simp only [nonlinearUtility, Pi.sub_apply, id_eq, Pi.neg_apply]
  · simp

/-- The nonlinear component is strictly concave even on the whole real line. -/
theorem nonlinearUtility_strictConcave : StrictConcaveOn ℝ Set.univ nonlinearUtility := by
  apply strictConcaveOn_of_deriv2_neg' convex_univ
    (show Continuous nonlinearUtility by unfold nonlinearUtility; fun_prop).continuousOn
  intro x _
  have he : deriv nonlinearUtility = fun x => 1 + Real.exp (-x) :=
    funext fun x => (nonlinearUtility_hasDeriv x).deriv
  change deriv (deriv nonlinearUtility) x < 0
  rw [he]
  have h := ((hasDerivAt_id x).neg.exp).const_add 1
  have h' : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    convert h using 1 <;> simp
  rw [h'.deriv]
  nlinarith [Real.exp_pos (-x)]

/-- The nonlinear component is strictly increasing. -/
theorem nonlinearUtility_strictMono : StrictMono nonlinearUtility := by
  intro x y hxy
  have he := Real.exp_le_exp.mpr (neg_le_neg hxy.le)
  unfold nonlinearUtility
  linarith

/-- A continuous two-good quasilinear utility witnessing the missing threshold hypothesis. -/
noncomputable def utility (x : NonnegativeOrthant 2) : ℝ := nonlinearUtility (x.val 0) + x.val 1

/-- The fixed positive price vector (1,2). -/
def prices : PositivePrices 2 := ⟨![1, 2], by intro i; fin_cases i <;> norm_num⟩

/-- Spend all income on the first good and consume zero numeraire. -/
def demand (Y : ℝ≥0) : NonnegativeOrthant 2 :=
  ⟨![(Y : ℝ), 0], by
    intro i
    fin_cases i
    · exact Y.property
    · exact le_rfl⟩

/-- The quasilinear counterexample satisfies continuous utility on the full nonnegative orthant. -/
theorem utility_continuous : Continuous utility := by
  have hc : Continuous nonlinearUtility :=
    continuous_iff_continuousAt.mpr (fun x => (nonlinearUtility_hasDeriv x).continuousAt)
  exact (hc.comp ((continuous_apply 0).comp continuous_subtype_val)).add
    ((continuous_apply 1).comp continuous_subtype_val)

/-- Increasing both goods by an arbitrarily small amount strictly increases utility. -/
theorem utility_locallyInsatiable : LocallyInsatiable (UtilityPref utility) := by
  intro x ε hε
  let y : NonnegativeOrthant 2 := ⟨fun i => x.val i + ε / 2,
    fun i => add_nonneg (x.property i) (by positivity)⟩
  refine ⟨y, ?_, ?_⟩
  · change dist y.val x.val ≤ ε
    apply (dist_pi_le_iff hε.le).mpr
    intro i
    change dist (x.val i + ε / 2) (x.val i) ≤ ε
    rw [Real.dist_eq]
    have he : x.val i + ε / 2 - x.val i = ε / 2 := by ring
    rw [he, abs_of_nonneg (by positivity)]
    linarith
  · have hm := nonlinearUtility_strictMono (show x.val 0 < x.val 0 + ε / 2 by linarith)
    change nonlinearUtility (x.val 0) + x.val 1 ≤
      nonlinearUtility (x.val 0 + ε / 2) + (x.val 1 + ε / 2) ∧
      ¬ nonlinearUtility (x.val 0 + ε / 2) + (x.val 1 + ε / 2) ≤
        nonlinearUtility (x.val 0) + x.val 1
    constructor <;> linarith

/-- All relative prices in the counterexample are bounded by two. -/
theorem price_ratios_bounded : ∀ i j : Fin 2, prices.val i / prices.val j ≤ 2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [prices]

/-- At every nonnegative income the explicit zero-numeraire bundle maximizes utility. -/
theorem demand_optimal (Y : ℝ≥0) : demand Y ∈ MarshallianDemand utility prices Y := by
  refine ⟨?_, fun z hz => ?_⟩
  · change Expenditure prices (demand Y) ≤ (Y : ℝ)
    simp [Expenditure, prices, demand, Fin.sum_univ_two]
  · have hb : z.val 0 + 2 * z.val 1 ≤ (Y : ℝ) := by
      simpa [BudgetSet, Expenditure, prices, Fin.sum_univ_two] using hz
    have h0 : 0 ≤ z.val 0 := z.property 0
    have h1 : 0 ≤ z.val 1 := z.property 1
    have hle : z.val 0 ≤ (Y : ℝ) := by linarith
    have he := Real.exp_le_exp.mpr (neg_le_neg hle)
    change nonlinearUtility (z.val 0) + z.val 1 ≤ nonlinearUtility (Y : ℝ) + 0
    unfold nonlinearUtility
    linarith

/-- The explicit zero-numeraire bundle is the unique optimum at every income. -/
theorem demand_unique (Y : ℝ≥0) {z : NonnegativeOrthant 2}
    (hz : z ∈ MarshallianDemand utility prices Y) : z = demand Y := by
  have hb : z.val 0 + 2 * z.val 1 ≤ (Y : ℝ) := by
    simpa [BudgetSet, Expenditure, prices, Fin.sum_univ_two] using hz.1
  have h0 : 0 ≤ z.val 0 := z.property 0
  have h1 : 0 ≤ z.val 1 := z.property 1
  have hle : z.val 0 ≤ (Y : ℝ) := by linarith
  have he := Real.exp_le_exp.mpr (neg_le_neg hle)
  have hu := hz.2 (demand Y) (demand_optimal Y).1
  change nonlinearUtility (Y : ℝ) + 0 ≤ nonlinearUtility (z.val 0) + z.val 1 at hu
  unfold nonlinearUtility at hu
  have hz0 : z.val 0 = (Y : ℝ) := by linarith
  have hz1 : z.val 1 = 0 := by linarith
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hz0
  · exact hz1

/-- Counterexample to p. 313: nonmoney demand never becomes constant above any finite income
threshold. -/
theorem no_finite_income_threshold : ¬∃ T : ℝ≥0, ∃ q : ℝ,
    ∀ Y : ℝ≥0, T ≤ Y → ∀ z ∈ MarshallianDemand utility prices Y, z.val 0 = q := by
  rintro ⟨T, q, h⟩
  have h1 := h T le_rfl (demand T) (demand_optimal T)
  have h2 := h (T + 1) (by simp) (demand (T + 1)) (demand_optimal (T + 1))
  change (T : ℝ) = q at h1
  change ((T + 1 : ℝ≥0) : ℝ) = q at h2
  simp only [NNReal.coe_add, NNReal.coe_one] at h2
  linarith

end Kreps.Aggregation.QuasilinearThreshold

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Preservation of integrability conditions under aggregation

Kreps I, Problem 13.2(a), pp. 326–327. The actual derivative of fixed-share
aggregate demand is derived by the chain rule. Local common affine income slopes
make its Slutsky matrix the sum of the individual matrices. Symmetry and negative
semidefiniteness follow. Walras law, nonnegativity, homogeneity at compared points,
and continuous differentiability are preserved separately. The local-domain
wrapper does not require the demand formula outside that domain. A global
positive-income corollary is provided separately. The affine identity connects
fixed-share evaluation to every income allocation in the common-affine region.

These are the integrability conditions discussed in Chapter 11, p. 281. This
module proves their preservation, as requested by the exercise; it does not
claim to construct a utility representation from arbitrary differential data.
-/

namespace Kreps.Aggregation
open ConsumerChoice

/-- The continuous linear map that allocates a fixed share of aggregate income. -/
noncomputable def wealthScaleMap {k : ℕ} (a : ℝ) :
    ((Fin k → ℝ) × ℝ) →L[ℝ] ((Fin k → ℝ) × ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).prod
    (a • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)

/-- The fixed-share map leaves prices unchanged and scales only income. -/
theorem wealthScaleMap_apply {k : ℕ} (a : ℝ) (p : Fin k → ℝ) (w : ℝ) :
    wealthScaleMap a (p, w) = (p, a * w) := rfl

/-- Aggregate demand along a fixed income-share allocation. -/
def shareAggregate {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) (d : ι → DemandFunction k) : DemandFunction k :=
  fun p w => ∑ i, d i p (a i * w)

/-- The sum of individual derivatives composed with their income-share maps. -/
noncomputable def shareAggregateDerivative {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) (D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)) :
    ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ) := ∑ i, (D i).comp (wealthScaleMap (a i))

/-- The aggregate derivative is derived from actual individual derivatives. -/
theorem shareAggregate_hasFDerivAt {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} {d : ι → DemandFunction k} {p : Fin k → ℝ} {w : ℝ}
    {D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : ∀ i, HasFDerivAt (Function.uncurry (d i)) (D i) (p, a i * w)) :
    HasFDerivAt (Function.uncurry (shareAggregate a d)) (shareAggregateDerivative a D) (p, w) := by
  apply HasFDerivAt.fun_sum
  intro i _
  exact (hD i).comp (p, w) (wealthScaleMap (a i)).hasFDerivAt

/-- Aggregate price effects are the sums of individual price effects. -/
theorem shareAggregate_priceEffect {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) (D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)) (l j : Fin k) :
    priceEffect (shareAggregateDerivative a D) l j = ∑ i, priceEffect (D i) l j := by
  simp [priceEffect, shareAggregateDerivative, wealthScaleMap_apply]

/-- Aggregate wealth effects are share-weighted individual wealth effects. -/
theorem shareAggregate_wealthEffect {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) (D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)) (l : Fin k) :
    wealthEffect (shareAggregateDerivative a D) l = ∑ i, a i * wealthEffect (D i) l := by
  simp only [wealthEffect, shareAggregateDerivative, sum_apply,
    ContinuousLinearMap.comp_apply, wealthScaleMap_apply, mul_one, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : ((0, a i) : (Fin k → ℝ) × ℝ) = a i • (0, 1) := by simp
  rw [he, map_smul]
  rfl

/-- Common income slopes make the aggregate Slutsky matrix the sum of individual matrices. -/
theorem common_income_slutsky_sum {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1)
    (D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)) (x : ι → Fin k → ℝ)
    {b : Fin k → ℝ} (hb : ∀ i l, wealthEffect (D i) l = b l) :
    slutskyMatrix (shareAggregateDerivative a D) (∑ i, x i) = ∑ i, slutskyMatrix (D i) (x i) := by
  ext l j
  simp only [slutskyMatrix, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply]
  rw [shareAggregate_priceEffect, shareAggregate_wealthEffect]
  simp only [hb, ← Finset.sum_mul, ha, one_mul, Finset.mul_sum, Finset.sum_add_distrib]

/-- A finite sum of negative semidefinite substitution matrices is negative semidefinite. -/
theorem matrix_sum_negSemidef {ι : Type*} [Fintype ι] {k : ℕ}
    {S : ι → Matrix (Fin k) (Fin k) ℝ} (hS : ∀ i, NegSemidef (S i)) :
    NegSemidef (∑ i, S i) := by
  intro z
  have he : z ⬝ᵥ (∑ i, S i).mulVec z = ∑ i, z ⬝ᵥ (S i).mulVec z := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [he]
  exact Finset.sum_nonpos (fun i _ => hS i z)

/-- Individual budget exhaustion and shares summing to one imply aggregate budget exhaustion. -/
theorem shareAggregate_walras_at {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) {d : ι → DemandFunction k}
    {p : Fin k → ℝ} {w : ℝ} (hW : ∀ i, p ⬝ᵥ d i p (a i * w) = a i * w) :
    p ⬝ᵥ shareAggregate a d p w = w := by
  simp only [shareAggregate, dotProduct_sum, hW, ← Finset.sum_mul, ha, one_mul]

/-- Individual homogeneity at the compared observations implies aggregate homogeneity. -/
theorem shareAggregate_homogeneous_at {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) {d : ι → DemandFunction k} {p : Fin k → ℝ} {w t : ℝ}
    (hH : ∀ i, d i (t • p) (t * (a i * w)) = d i p (a i * w)) :
    shareAggregate a d (t • p) (t * w) = shareAggregate a d p w := by
  apply Finset.sum_congr rfl
  intro i _
  have he : a i * (t * w) = t * (a i * w) := by ring
  rw [he, hH]

/-- Nonnegative individual bundles sum to a nonnegative aggregate bundle. -/
theorem shareAggregate_nonnegative_at {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) {d : ι → DemandFunction k} {p : Fin k → ℝ} {w : ℝ}
    (hn : ∀ i, 0 ≤ d i p (a i * w)) : 0 ≤ shareAggregate a d p w :=
  Finset.sum_nonneg (fun i _ => hn i)

/-- A locally affine income formula determines the wealth component of an actual derivative. -/
theorem affine_wealth_derivative {k : ℕ} {d : DemandFunction k}
    {p a b : Fin k → ℝ} {w : ℝ} {D : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : HasFDerivAt (Function.uncurry d) D (p, w))
    (haff : (fun y => d p y) =ᶠ[nhds w] fun y => a + y • b) :
    ∀ l, wealthEffect D l = b l := by
  have hpath := hasDerivAt_path hD 0 1
  have hlin : HasDerivAt (fun t : ℝ => a + (w + t) • b) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add w).smul_const b).const_add a
  have he : (fun t : ℝ => d (p + t • 0) (w + t * 1)) =ᶠ[nhds 0]
      fun t => a + (w + t) • b := by
    have hc : Filter.Tendsto (fun t : ℝ => w + t) (nhds 0) (nhds w) := by
      have hcont : Continuous (fun t : ℝ => w + t) := by fun_prop
      simpa only [add_zero] using hcont.tendsto (0 : ℝ)
    filter_upwards [hc.eventually haff] with t ht
    simpa using ht
  have hd := hpath.unique (hlin.congr_of_eventuallyEq he)
  intro l
  exact congrFun hd l

/-- A finite sum of symmetric substitution matrices is symmetric. -/
theorem matrix_sum_symmetric {ι : Type*} [Fintype ι] {k : ℕ}
    {S : ι → Matrix (Fin k) (Fin k) ℝ} (hS : ∀ i, (S i).IsSymm) : (∑ i, S i).IsSymm := by
  change (∑ i, S i).transpose = ∑ i, S i
  ext l j
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M l j) (hS i).eq

/-- Problem 13.2(a): the actual aggregate Slutsky matrix equals the sum of individual matrices
and inherits symmetry and negative semidefiniteness, under local common affinity. -/
theorem problem_13_2a_substitution {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) {d : ι → DemandFunction k}
    {p : Fin k → ℝ} {w : ℝ}
    {D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : ∀ i, HasFDerivAt (Function.uncurry (d i)) (D i) (p, a i * w))
    {intercept : ι → Fin k → ℝ} {b : Fin k → ℝ}
    (haff : ∀ i, (fun y => d i p y) =ᶠ[nhds (a i * w)] fun y => intercept i + y • b)
    (hS : ∀ i, (slutskyMatrix (D i) (d i p (a i * w))).IsSymm)
    (hN : ∀ i, NegSemidef (slutskyMatrix (D i) (d i p (a i * w)))) :
    let M := slutskyMatrix (fderiv ℝ (Function.uncurry (shareAggregate a d)) (p, w))
      (shareAggregate a d p w)
    M = ∑ i, slutskyMatrix (D i) (d i p (a i * w)) ∧ M.IsSymm ∧ NegSemidef M := by
  dsimp only
  rw [(shareAggregate_hasFDerivAt hD).fderiv]
  have he := common_income_slutsky_sum ha D (fun i => d i p (a i * w))
    (fun i => affine_wealth_derivative (hD i) (haff i))
  unfold shareAggregate
  rw [he]
  exact ⟨rfl, matrix_sum_symmetric hS, matrix_sum_negSemidef hN⟩

/-- Any specified order of continuous differentiability is preserved on the mapped domains. -/
theorem shareAggregate_contDiffOn {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) {d : ι → DemandFunction k} {S : Set ((Fin k → ℝ) × ℝ)}
    {U : ι → Set ((Fin k → ℝ) × ℝ)} {n : WithTop ℕ∞}
    (hd : ∀ i, ContDiffOn ℝ n (Function.uncurry (d i)) (U i))
    (hm : ∀ i, Set.MapsTo (wealthScaleMap (a i)) S (U i)) :
    ContDiffOn ℝ n (Function.uncurry (shareAggregate a d)) S := by
  apply ContDiffOn.sum
  intro i _
  exact (hd i).comp (wealthScaleMap (a i)).contDiff.contDiffOn (hm i)

/-- The Slutsky matrix formed from the actual Frechet derivative of demand. -/
noncomputable def demandSlutsky {k : ℕ} (d : DemandFunction k) (p : Fin k → ℝ) (w : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  slutskyMatrix (fderiv ℝ (Function.uncurry d) (p, w)) (d p w)

/-- Problem 13.2(a), global positive-income corollary: fixed-share aggregation preserves
nonnegativity, Walras law, homogeneity, differentiability, symmetry and negative
semidefiniteness. -/
theorem problem_13_2a {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) (hap : ∀ i, 0 < a i)
    {d : ι → DemandFunction k} (hW : ∀ i, WalrasLaw (d i))
    (hH : ∀ i, HomogeneousZero (d i))
    (hNonneg : ∀ i p w, PWDomain p w → 0 ≤ d i p w)
    (hd : ∀ i p w, PWDomain p w → DifferentiableAt ℝ (Function.uncurry (d i)) (p, w))
    (haff : ∀ p w, PWDomain p w → ∃ intercept : ι → Fin k → ℝ, ∃ b : Fin k → ℝ,
      ∀ i, (fun y => d i p y) =ᶠ[nhds (a i * w)] fun y => intercept i + y • b)
    (hS : ∀ i p w, PWDomain p w → (demandSlutsky (d i) p w).IsSymm)
    (hN : ∀ i p w, PWDomain p w → NegSemidef (demandSlutsky (d i) p w)) :
    WalrasLaw (shareAggregate a d) ∧ HomogeneousZero (shareAggregate a d) ∧
      ∀ p w, PWDomain p w → 0 ≤ shareAggregate a d p w ∧
        DifferentiableAt ℝ (Function.uncurry (shareAggregate a d)) (p, w) ∧
        (demandSlutsky (shareAggregate a d) p w).IsSymm ∧
        NegSemidef (demandSlutsky (shareAggregate a d) p w) := by
  have hdom : ∀ (p : Fin k → ℝ) w, PWDomain p w → ∀ i, PWDomain p (a i * w) :=
    fun p w hp i => ⟨hp.1, mul_pos (hap i) hp.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p w hp
    exact shareAggregate_walras_at ha (fun i => hW i p _ (hdom p w hp i))
  · intro p w t hp ht
    exact shareAggregate_homogeneous_at a (fun i => hH i p _ t (hdom p w hp i) ht)
  · intro p w hp
    have hD := fun i => (hd i p _ (hdom p w hp i)).hasFDerivAt
    obtain ⟨intercept, b, hb⟩ := haff p w hp
    have hmat := problem_13_2a_substitution ha hD hb
      (fun i => hS i p _ (hdom p w hp i)) (fun i => hN i p _ (hdom p w hp i))
    exact ⟨shareAggregate_nonnegative_at a (fun i => hNonneg i p _ (hdom p w hp i)),
      (shareAggregate_hasFDerivAt hD).differentiableAt, hmat.2⟩

/-- With common affine income slopes, the fixed-share formula is aggregate intercept plus total
income times the slope. -/
theorem shareAggregate_affine {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) {d : ι → DemandFunction k}
    {p : Fin k → ℝ} {w : ℝ} {c : ι → Fin k → ℝ} {b : Fin k → ℝ}
    (hd : ∀ i, d i p (a i * w) = c i + (a i * w) • b) :
    shareAggregate a d p w = (∑ i, c i) + w • b := by
  simp only [shareAggregate, hd, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_mul, ha, one_mul]

/-- Any two income allocations in the common-affine region with equal totals give the same
aggregate demand. -/
theorem affine_aggregate_same_total {ι : Type*} [Fintype ι] {k : ℕ}
    {d : ι → DemandFunction k} {p : Fin k → ℝ} {y z : ι → ℝ}
    {c : ι → Fin k → ℝ} {b : Fin k → ℝ}
    (hy : ∀ i, d i p (y i) = c i + y i • b)
    (hz : ∀ i, d i p (z i) = c i + z i • b) (hs : ∑ i, y i = ∑ i, z i) :
    (∑ i, d i p (y i)) = ∑ i, d i p (z i) := by
  simp only [hy, hz, Finset.sum_add_distrib, ← Finset.sum_smul, hs]

/-- Problem 13.2(a) on the stated local domains: continuous differentiability, Walras law,
nonnegativity and both Slutsky conditions are preserved. -/
theorem problem_13_2a_local {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) {d : ι → DemandFunction k}
    {S : Set ((Fin k → ℝ) × ℝ)} {U : ι → Set ((Fin k → ℝ) × ℝ)}
    (hU : ∀ i, IsOpen (U i))
    (hd : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (d i)) (U i))
    (hm : ∀ i, Set.MapsTo (wealthScaleMap (a i)) S (U i))
    (hW : ∀ i q, q ∈ U i → q.1 ⬝ᵥ d i q.1 q.2 = q.2)
    (hn : ∀ i q, q ∈ U i → 0 ≤ d i q.1 q.2)
    (hS : ∀ i q, q ∈ U i → (demandSlutsky (d i) q.1 q.2).IsSymm)
    (hN : ∀ i q, q ∈ U i → NegSemidef (demandSlutsky (d i) q.1 q.2))
    (haff : ∀ q ∈ S, ∃ c : ι → Fin k → ℝ, ∃ b : Fin k → ℝ,
      ∀ i, (fun y => d i q.1 y) =ᶠ[nhds (a i * q.2)] fun y => c i + y • b) :
    ContDiffOn ℝ 1 (Function.uncurry (shareAggregate a d)) S ∧
      ∀ q ∈ S, q.1 ⬝ᵥ shareAggregate a d q.1 q.2 = q.2 ∧
        0 ≤ shareAggregate a d q.1 q.2 ∧
        (demandSlutsky (shareAggregate a d) q.1 q.2).IsSymm ∧
        NegSemidef (demandSlutsky (shareAggregate a d) q.1 q.2) := by
  refine ⟨shareAggregate_contDiffOn a hd hm, ?_⟩
  intro q hq
  have hi : ∀ i, (q.1, a i * q.2) ∈ U i := fun i => hm i hq
  have hD : ∀ i, DifferentiableAt ℝ (Function.uncurry (d i)) (q.1, a i * q.2) := by
    intro i
    exact ((hd i).differentiableOn (by norm_num)).differentiableAt
      ((hU i).mem_nhds (hi i))
  obtain ⟨c, b, hb⟩ := haff q hq
  have hmat := problem_13_2a_substitution ha (fun i => (hD i).hasFDerivAt) hb
    (fun i => hS i (q.1, a i * q.2) (hi i))
    (fun i => hN i (q.1, a i * q.2) (hi i))
  exact ⟨shareAggregate_walras_at ha (fun i => hW i _ (hi i)),
    shareAggregate_nonnegative_at a (fun i => hn i _ (hi i)), hmat.2⟩

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Gorman indirect utility implies common affine demand

Kreps I, Problem 13.2(b), p. 327. The hypothesis is a local equality for the
actual indirect utility defined by the consumer problem. Roy identity is proved
from local optimality along the cost of an observed optimal bundle, using the
existing consumer-choice definitions and budget-exhaustion theorem. It does not
assume strict convexity or smooth demand. Differentiable Gorman coefficients
then give the demand formula. Local nonsatiation and continuity imply that the
common income coefficient is strictly positive, so division is justified rather
than imposed as an extra assumption. Existence yields equality of the full
demand correspondence with the singleton affine bundle. The neighborhood
hypothesis preserves the source's open price-income-domain qualification.
-/

namespace Kreps.Aggregation
open ConsumerChoice ClassicalDemand Preference

/-- Roy identity follows from a local minimum along the cost of the observed optimal bundle.
Neither strict convexity nor differentiability of demand is assumed. -/
theorem roy_from_actual_indirect {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {w : ℝ} (hp : StrictlyPositive p)
    {x : Fin k → ℝ} (hx : x ∈ walrasianDemand u p w)
    {D : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) D (p, w)) :
    ∀ l, D (Pi.single l 1, 0) + D (0, 1) * x l = 0 := by
  have hb : p ⬝ᵥ x = w := proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hx
  have hdot : HasFDerivAt (fun q : Fin k → ℝ => q ⬝ᵥ x) (dualityDotCLM x) p := by
    convert (dualityDotCLM x).hasFDerivAt using 1
    funext q
    exact (dualityDotCLM_apply x q).trans (dotProduct_comm x q) |>.symm
  have hdpath := (hasFDerivAt_id p).prodMk hdot
  have hd := hD
  rw [← hb] at hd
  have hc := hd.comp p hdpath
  have hm : IsLocalMin (fun q : Fin k → ℝ => indirectUtility u q (q ⬝ᵥ x)) p := by
    filter_upwards [relations_eventually_strictlyPositive hp] with q hq
    rw [hb, indirectUtility_eq_of_mem hx]
    exact le_indirectUtility hu hq ⟨hx.1.1, le_rfl⟩
  have hz := hm.hasFDerivAt_eq_zero hc
  intro l
  have hv := congrArg (fun f : (Fin k → ℝ) →L[ℝ] ℝ => f (Pi.single l 1)) hz
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, dualityDotCLM_apply, dotProduct_single, mul_one,
    zero_apply] at hv
  have he : ((Pi.single l 1 : Fin k → ℝ), x l) =
      (Pi.single l 1, 0) + x l • ((0 : Fin k → ℝ), (1 : ℝ)) := by ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul] at hv
  linarith

/-- The joint price-income derivative dictated by the Gorman indirect-utility formula. -/
noncomputable def gormanValueDerivative {k : ℕ} (p : Fin k → ℝ) (w : ℝ)
    (B : (Fin k → ℝ) → ℝ) (DA DB : (Fin k → ℝ) →L[ℝ] ℝ) :
    ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ :=
  DA.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ) +
    w • DB.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ) +
    B p • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ

/-- Differentiating the Gorman formula gives its actual joint Frechet derivative. -/
theorem gormanValue_hasFDerivAt {k : ℕ} {A B : (Fin k → ℝ) → ℝ}
    {p : Fin k → ℝ} (w : ℝ) {DA DB : (Fin k → ℝ) →L[ℝ] ℝ}
    (hA : HasFDerivAt A DA p) (hB : HasFDerivAt B DB p) :
    HasFDerivAt (fun q : (Fin k → ℝ) × ℝ => A q.1 + B q.1 * q.2)
      (gormanValueDerivative p w B DA DB) (p, w) := by
  have ha := hA.comp (p, w) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, w)))
  have hb := hB.comp (p, w) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, w)))
  simpa only [gormanValueDerivative, add_assoc, add_comm, add_left_comm,
    Function.comp_apply] using
    ha.fun_add (hb.fun_mul (hasFDerivAt_snd (𝕜 := ℝ) (p := (p, w))))

/-- Roy identity turns a locally Gorman actual indirect value into the common-affine demand
formula. -/
theorem gorman_demand_affine {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {w : ℝ} (hp : StrictlyPositive p)
    {x : Fin k → ℝ} (hx : x ∈ walrasianDemand u p w)
    {A B : (Fin k → ℝ) → ℝ} {DA DB : (Fin k → ℝ) →L[ℝ] ℝ}
    (hA : HasFDerivAt A DA p) (hB : HasFDerivAt B DB p) (hb : B p ≠ 0)
    (hform : (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) =ᶠ[nhds (p, w)]
      fun q => A q.1 + B q.1 * q.2) :
    ∀ l, x l = -(DA (Pi.single l 1) / B p) + w * -(DB (Pi.single l 1) / B p) := by
  have hd := (gormanValue_hasFDerivAt w hA hB).congr_of_eventuallyEq hform
  have hr := roy_from_actual_indirect hu hl hp hx hd
  intro l
  have he := hr l
  simp [gormanValueDerivative] at he
  field_simp
  nlinarith

/-- Actual indirect utility is strictly increasing in nonnegative income, so a locally Gorman
income coefficient is positive. -/
theorem gorman_income_coefficient_pos {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {w : ℝ} (hp : StrictlyPositive p) (hw : 0 ≤ w)
    {A B : (Fin k → ℝ) → ℝ}
    (hform : (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) =ᶠ[nhds (p, w)]
      fun q => A q.1 + B q.1 * q.2) : 0 < B p := by
  have hc : Continuous (fun y : ℝ => (p, y)) := by fun_prop
  have he := (hc.tendsto w).eventually hform
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp he
  have ht : dist (w + ε / 2) w < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  have hv := proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl hp hw
    (show w < w + ε / 2 by linarith)
  have he0 := he.self_of_nhds
  have he1 := hnear ht
  dsimp only at he0 he1
  rw [he1, he0] at hv
  nlinarith

/-- Problem 13.2(b): locally Gorman actual indirect utilities imply singleton demand
correspondences with consumer-specific intercepts and a common slope. -/
theorem problem_13_2b {ι : Type*} {k : ℕ}
    {u : ι → (Fin k → ℝ) → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (nonnegOrthant k))
    (hl : ∀ i, LocallyNonsatiated (nonnegOrthant k) (utilityPref (u i)))
    {A : ι → (Fin k → ℝ) → ℝ} {B : (Fin k → ℝ) → ℝ}
    {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {DA : ι → (Fin k → ℝ) →L[ℝ] ℝ} {DB : (Fin k → ℝ) →L[ℝ] ℝ}
    (hA : ∀ i, HasFDerivAt (A i) (DA i) p) (hB : HasFDerivAt B DB p)
    {U : ι → Set ℝ}
    (hform : ∀ i y, y ∈ U i →
      (fun q : (Fin k → ℝ) × ℝ => indirectUtility (u i) q.1 q.2) =ᶠ[nhds (p, y)]
        fun q => A i q.1 + B q.1 * q.2) :
    ∃ a : ι → Fin k → ℝ, ∃ b : Fin k → ℝ, ∀ i y, y ∈ U i → 0 ≤ y →
      walrasianDemand (u i) p y = {a i + y • b} := by
  refine ⟨fun i l => -(DA i (Pi.single l 1) / B p),
    fun l => -(DB (Pi.single l 1) / B p), ?_⟩
  intro i y hy hpos
  have hb := gorman_income_coefficient_pos (hu i) (hl i) hp hpos (hform i y hy)
  have hf : ∀ x ∈ walrasianDemand (u i) p y,
      x = (fun l => -(DA i (Pi.single l 1) / B p)) +
        y • (fun l => -(DB (Pi.single l 1) / B p)) := by
    intro x hx
    funext l
    exact gorman_demand_affine (hu i) (hl i) hp hx (hA i) hB hb.ne' (hform i y hy) l
  obtain ⟨x, hx⟩ := proposition_3_D_1 (hu i) hp hpos
  rw [Set.eq_singleton_iff_unique_mem]
  exact ⟨by rw [← hf x hx]; exact hx, hf⟩

end Kreps.Aggregation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consumer and production geometry for Figure 13.1

Kreps I, pp. 318–319. The book gives qualitative curves, not equations. This
explicit polynomial construction realizes the nonconvexity and two interior
tangencies at equal prices. Utility is continuous, monotone and locally
nonsatiated. The production set is closed, permits inaction and free disposal,
and has no free output. Both complete optimizer sets have exactly two points.
The original endowment/excess-demand API and the existing 100-agent replication
theorems are applied to these derived optimizer sets.
-/

namespace Kreps.Aggregation.FigureGeometry
open ClassicalDemand ConsumerChoice Production

/-- The local frontier has two equal-profit tangencies at input quantities one and three. -/
noncomputable def polynomial (t : ℝ) : ℝ := t + (9 - ((t - 1) * (t - 3)) ^ 2) / 32
/-- Cap the polynomial input at four to obtain a continuous nondecreasing production frontier. -/
noncomputable def frontier (t : ℝ) : ℝ := polynomial (min t 4)

/-- The polynomial frontier has the displayed exact derivative. -/
theorem polynomial_derivative (t : ℝ) :
    HasDerivAt polynomial (1 - (t - 1) * (t - 2) * (t - 3) / 8) t := by
  have h := (hasDerivAt_id t).add
    (((hasDerivAt_const t (9 : ℝ)).sub
      ((((hasDerivAt_id t).sub_const 1).mul ((hasDerivAt_id t).sub_const 3)).pow 2)).div_const 32)
  convert h using 1
  · funext s
    rfl
  · dsimp
    ring

/-- The frontier polynomial is increasing throughout the interval containing both tangencies. -/
theorem polynomial_monotone : MonotoneOn polynomial (Set.Icc 0 4) := by
  apply (strictMonoOn_of_deriv_pos (convex_Icc 0 4) (by unfold polynomial; fun_prop) ?_).monotoneOn
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 4 := interior_subset ht
  rw [(polynomial_derivative t).deriv]
  have hb : (t - 1) * (t - 2) * (t - 3) ≤ 6 := by
    by_cases h1 : t ≤ 1
    · have h23 : 0 ≤ (t - 2) * (t - 3) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hn := mul_nonpos_of_nonpos_of_nonneg (by linarith : t - 1 ≤ 0) h23
      nlinarith
    · by_cases h2 : t ≤ 2
      · have hb : (t - 1) * (2 - t) * (3 - t) ≤ 1 * 1 * 2 := by
          gcongr <;> linarith
        nlinarith
      · by_cases h3 : t ≤ 3
        · have hn := mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ t - 2))
            (by linarith : t - 3 ≤ 0)
          linarith
        · have hb : (t - 1) * (t - 2) * (t - 3) ≤ 3 * 2 * 1 := by
            gcongr <;> linarith [ht'.2]
          norm_num at hb ⊢
          exact hb
  linarith

/-- The extended frontier is continuous. -/
theorem frontier_continuous : Continuous frontier := by unfold frontier polynomial; fun_prop

/-- Larger nonnegative inputs weakly expand attainable output. -/
theorem frontier_monotone : MonotoneOn frontier (Set.Ici 0) := by
  intro s hs t ht hst
  apply polynomial_monotone
  · exact ⟨le_min hs (by norm_num), min_le_right _ _⟩
  · exact ⟨le_min ht (by norm_num), min_le_right _ _⟩
  · exact min_le_min hst le_rfl

/-- Exact frontier values at the origin, the two tangencies, their midpoint and the cap. -/
theorem frontier_values : frontier 0 = 0 ∧ frontier 1 = 1 + 9 / 32 ∧
    frontier 3 = 3 + 9 / 32 ∧ frontier 2 = 2 + 8 / 32 ∧ frontier 4 = 4 := by
  norm_num [frontier, polynomial]

/-- At equal input/output prices, profit is bounded by 9/32 globally. -/
theorem frontier_profit_bound (t : ℝ) : frontier t - t ≤ 9 / 32 := by
  have hm := min_le_left t (4 : ℝ)
  have hs := sq_nonneg ((min t 4 - 1) * (min t 4 - 3))
  dsimp [frontier, polynomial]
  nlinarith

/-- Only input quantities one and three attain the upper profit bound. -/
theorem frontier_profit_equality (t : ℝ) (he : frontier t - t = 9 / 32) : t = 1 ∨ t = 3 := by
  have hm := min_le_left t (4 : ℝ)
  have hs := sq_nonneg ((min t 4 - 1) * (min t 4 - 3))
  have hm' : min t 4 = t := by dsimp [frontier, polynomial] at he; nlinarith
  have hz : ((t - 1) * (t - 3)) ^ 2 = 0 := by
    dsimp [frontier, polynomial] at he
    rw [hm'] at he
    nlinarith
  rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hz) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Continuous monotone utility with the nonconvex indifference-curve geometry of Figure
13.1(a). -/
noncomputable def utility (x : Fin 2 → ℝ) : ℝ := frontier (x 0) + x 1

/-- The consumer utility is continuous on the full commodity space. -/
theorem utility_continuous : Continuous utility :=
  (frontier_continuous.comp (continuous_apply 0)).add (continuous_apply 1)

/-- The consumer utility is nondecreasing on the nonnegative orthant. -/
theorem utility_monotone : MonotoneOn utility (nonnegOrthant 2) := by
  intro x hx y hy hxy
  exact add_le_add (frontier_monotone (hx 0) (hy 0) (hxy 0)) (hxy 1)

/-- The consumer satisfies the existing local-nonsatiation definition. -/
theorem utility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref utility) := by
  apply exercise_3_B_1b_orthant (by norm_num)
  intro x hx y hy hxy
  have h : utility x < utility y := add_lt_add_of_le_of_lt
    (frontier_monotone (hx 0) (hy 0) (hxy 0).le) (hxy 1)
  exact ⟨h.le, not_le.mpr h⟩

/-- At prices (1,1) and income four, utility cannot exceed 4+9/32. -/
theorem utility_budget_bound {x : Fin 2 → ℝ} (hx : x ∈ budgetSet ![1, 1] 4) :
    utility x ≤ 4 + 9 / 32 := by
  have hb : x 0 + x 1 ≤ 4 := by simpa [dotProduct, Fin.sum_univ_two] using hx.2
  dsimp [utility]
  linarith [frontier_profit_bound (x 0)]

/-- The two interior bundles (1,3) and (3,1) both maximize utility. -/
theorem consumer_endpoints : ![1, 3] ∈ walrasianDemand utility ![1, 1] 4 ∧
    ![3, 1] ∈ walrasianDemand utility ![1, 1] 4 := by
  have hu : utility ![1, 3] = 4 + 9 / 32 ∧ utility ![3, 1] = 4 + 9 / 32 := by
    norm_num [utility, frontier, polynomial]
  constructor
  · refine ⟨⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro y hy
      rw [hu.1]
      exact utility_budget_bound hy
  · refine ⟨⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro y hy
      rw [hu.2]
      exact utility_budget_bound hy



/-- The complete Marshallian demand correspondence consists of exactly the two interior bundles,
not merely a set containing them. -/
theorem consumer_demand : walrasianDemand utility ![1, 1] 4 = {![1, 3], ![3, 1]} := by
  ext x
  constructor
  · intro hx
    have hb : x 0 + x 1 ≤ 4 := by simpa [dotProduct, Fin.sum_univ_two] using hx.1.2
    have hu : 4 + 9 / 32 ≤ utility x := by
      have h := hx.2 _ consumer_endpoints.1.1
      norm_num [utility, frontier, polynomial] at h ⊢
      exact h
    have he : frontier (x 0) - x 0 = 9 / 32 := by
      have h := frontier_profit_bound (x 0)
      dsimp [utility] at hu
      linarith
    rcases frontier_profit_equality (x 0) he with h0 | h0
    · have h1 : x 1 = 3 := by
        dsimp [utility] at hu
        rw [h0, frontier_values.2.1] at hu
        linarith
      have hx' : x = ![1, 3] := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hx']
    · have h1 : x 1 = 1 := by
        dsimp [utility] at hu
        rw [h0, frontier_values.2.2.1] at hu
        linarith
      have hx' : x = ![3, 1] := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hx']
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact consumer_endpoints.1
    · exact consumer_endpoints.2

/-- Demand is nonconvex at equal prices. -/
theorem consumer_demand_not_convex : ¬ Convex ℝ (walrasianDemand utility ![1, 1] 4) := by
  intro h
  have hm := h consumer_endpoints.1 consumer_endpoints.2
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • (![1, 3] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![3, 1] = ![2, 2] := by
    ext i; fin_cases i <;> norm_num
  rw [he, consumer_demand] at hm
  norm_num [Matrix.vecCons_inj] at hm

/-- Feasible netputs lie southwest of the frontier: the first coordinate is a nonpositive input
and the second is output. -/
def technology : Set (Fin 2 → ℝ) := {z | z 0 ≤ 0 ∧ z 1 ≤ frontier (-z 0)}

/-- The production set is closed. -/
theorem technology_closed : IsClosed technology :=
  (isClosed_le (continuous_apply 0) continuous_const).inter
    (isClosed_le (continuous_apply 1) (frontier_continuous.comp (continuous_apply 0).neg))

/-- The firm can choose inactivity. -/
theorem technology_inaction : InactionPossible technology := by
  change (0 : ℝ) ≤ 0 ∧ 0 ≤ frontier (-0)
  norm_num [frontier, polynomial]

/-- The production set satisfies the existing free-disposal definition. -/
theorem technology_freeDisposal : FreeDisposal technology := by
  intro z hz w hw
  refine ⟨(hw 0).trans hz.1, (hw 1).trans (hz.2.trans ?_)⟩
  exact frontier_monotone (show 0 ≤ -z 0 by linarith [hz.1])
    (show 0 ≤ -w 0 by linarith [hw 0, hz.1])
    (neg_le_neg (hw 0))

/-- Nonnegative feasible netput vectors must be zero; positive output requires input. -/
theorem technology_noFreeLunch : NoFreeLunch technology := by
  intro z hz hnonneg
  have h0 : z 0 = 0 := le_antisymm hz.1 (hnonneg 0)
  have h1 : z 1 = 0 := by
    have h := hz.2
    rw [h0, neg_zero, frontier_values.1] at h
    exact le_antisymm h (hnonneg 1)
  ext i; fin_cases i <;> simp [h0, h1]

/-- Every feasible netput plan earns at most 9/32 at equal prices. -/
theorem production_profit_bound {z : Fin 2 → ℝ} (hz : z ∈ technology) :
    ![1, 1] ⬝ᵥ z ≤ 9 / 32 := by
  have h := frontier_profit_bound (-z 0)
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  linarith [hz.2]

/-- Two second-quadrant netput plans attain maximal profit at equal prices. -/
theorem producer_endpoints :
    ![-1, 1 + 9 / 32] ∈ supply technology ![1, 1] ∧
      ![-3, 3 + 9 / 32] ∈ supply technology ![1, 1] := by
  constructor
  · refine ⟨?_, fun z hz => ?_⟩
    · norm_num [technology, frontier, polynomial]
    · have h := production_profit_bound hz
      norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
      exact h
  · refine ⟨?_, fun z hz => ?_⟩
    · norm_num [technology, frontier, polynomial]
    · have h := production_profit_bound hz
      norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
      exact h

/-- The full supply correspondence is exactly the two specified input/output plans. -/
theorem producer_supply : supply technology ![1, 1] =
    {![-1, 1 + 9 / 32], ![-3, 3 + 9 / 32]} := by
  ext z
  constructor
  · intro hz
    have hprofit : (9 : ℝ) / 32 ≤ z 0 + z 1 := by
      have h := hz.2 _ producer_endpoints.1.1
      norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
      exact h
    have he : frontier (-z 0) - (-z 0) = 9 / 32 := by
      have h := frontier_profit_bound (-z 0)
      linarith [hz.1.2]
    have hp : z 0 + z 1 = 9 / 32 := by
      have h := production_profit_bound hz.1
      norm_num [dotProduct, Fin.sum_univ_two] at h
      linarith
    rcases frontier_profit_equality (-z 0) he with h0 | h0
    · have heq : z = ![-1, 1 + 9 / 32] := by
        ext i
        fin_cases i <;> norm_num at * <;> linarith
      simp [heq]
    · have heq : z = ![-3, 3 + 9 / 32] := by
        ext i
        fin_cases i <;> norm_num at * <;> linarith
      simp [heq]
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact producer_endpoints.1
    · exact producer_endpoints.2

/-- The producer's optimal netput correspondence is nonconvex. -/
theorem producer_supply_not_convex : ¬ Convex ℝ (supply technology ![1, 1]) := by
  intro h
  have hm := h producer_endpoints.1 producer_endpoints.2
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • (![-1, 1 + 9 / 32] : Fin 2 → ℝ) +
      (1 / 2 : ℝ) • ![-3, 3 + 9 / 32] = ![-2, 2 + 9 / 32] := by
    ext i; fin_cases i <;> norm_num
  rw [he, producer_supply] at hm
  norm_num [Matrix.vecCons_inj] at hm

/-- The midpoint of the two efficient plans is infeasible, proving technological nonconvexity. -/
theorem technology_not_convex : ¬ Convex ℝ technology := by
  intro h
  have hm := h producer_endpoints.1.1 producer_endpoints.2.1
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hh := hm.2
  norm_num [frontier, polynomial] at hh



/-- The consumer's upper contour is nonconvex, so preferences are not convex. -/
theorem utility_not_quasiconcave : ¬ QuasiconcaveOn ℝ (nonnegOrthant 2) utility := by
  intro h
  have ha : ![1, 3] ∈ {x ∈ nonnegOrthant 2 | 4 + 9 / 32 ≤ utility x} :=
    ⟨consumer_endpoints.1.1.1, by norm_num [utility, frontier, polynomial]⟩
  have hb : ![3, 1] ∈ {x ∈ nonnegOrthant 2 | 4 + 9 / 32 ≤ utility x} :=
    ⟨consumer_endpoints.2.1.1, by norm_num [utility, frontier, polynomial]⟩
  have hm := h _ ha hb (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hh := hm.2
  norm_num [utility, frontier, polynomial] at hh

/-- Below the cap, the extended frontier retains the polynomial derivative. -/
theorem frontier_derivative {t : ℝ} (ht : t < 4) :
    HasDerivAt frontier (1 - (t - 1) * (t - 2) * (t - 3) / 8) t := by
  apply (polynomial_derivative t).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds ht] with x hx
  simp only [frontier, min_eq_left hx.le]

/-- Both optima have marginal output per input equal to the unit price ratio. -/
theorem common_tangencies : HasDerivAt frontier 1 1 ∧ HasDerivAt frontier 1 3 := by
  constructor
  · convert frontier_derivative (by norm_num : (1 : ℝ) < 4) using 1; norm_num
  · convert frontier_derivative (by norm_num : (3 : ℝ) < 4) using 1; norm_num

/-- The displayed curve lies in the nonnegative orthant and is exactly an indifference curve at
the maximizing utility level. -/
theorem indifference_curve {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    ![t, 4 + 9 / 32 - polynomial t] ∈ nonnegOrthant 2 ∧
      utility ![t, 4 + 9 / 32 - polynomial t] = 4 + 9 / 32 := by
  constructor
  · intro i
    fin_cases i
    · exact ht
    · change 0 ≤ 4 + 9 / 32 - polynomial t
      dsimp [polynomial]
      nlinarith [sq_nonneg ((t - 1) * (t - 3))]
  · simp only [utility, Matrix.cons_val_zero, Matrix.cons_val_one, frontier, min_eq_left ht4]
    ring

open scoped Pointwise in
/-- One hundred consumers with the actual derived demand set have exactly 101 aggregate choices. -/
theorem actual_hundred_consumer_count :
    (∑ _i : Fin 100, walrasianDemand utility ![1, 1] 4).ncard = 101 := by
  simp only [consumer_demand]
  apply example_100_consumers_101_points
  norm_num [Matrix.vecCons_inj]

open scoped Pointwise in
/-- One hundred firms with the actual derived supply set have exactly 101 aggregate netput
choices. -/
theorem actual_hundred_firm_count :
    (∑ _i : Fin 100, supply technology ![1, 1]).ncard = 101 := by
  simp only [producer_supply]
  apply example_100_consumers_101_points
  norm_num [Matrix.vecCons_inj]

open scoped Pointwise in
/-- The actual consumer per-capita aggregate is exactly the source's hundredth-step grid. -/
theorem actual_hundred_consumer_grid :
    (100 : ℝ)⁻¹ • (∑ _i : Fin 100, walrasianDemand utility ![1, 1] 4) =
      Set.range (fun a : Fin 101 => ((a : ℝ) / 100) • (![1, 3] : Fin 2 → ℝ) +
        (1 - (a : ℝ) / 100) • ![3, 1]) := by
  simp only [consumer_demand]
  exact example_100_consumers_perCapita _ _



/-- The unit positive-price vector in the existing endowment-economy API. -/
def equalPrices : Consumer.PositivePrices 2 := ⟨![1, 1], by intro i; fin_cases i <;> norm_num⟩

/-- Endowment (2,2), whose value at unit prices is income four. -/
def endowment : Consumer.NonnegativeOrthant 2 := ⟨![2, 2], by intro i; fin_cases i <;> norm_num⟩

/-- The original endowment-demand model agrees exactly with the full consumer optimization
problem used above. -/
theorem endowment_demand_iff (x : Consumer.NonnegativeOrthant 2) :
    x ∈ EndowmentDemand (fun v => utility v.val) equalPrices endowment ↔
      x.val ∈ walrasianDemand utility ![1, 1] 4 := by
  have hb (v : Consumer.NonnegativeOrthant 2) :
      v ∈ Consumer.BudgetSet equalPrices (endowmentWealth equalPrices endowment) ↔
        ![1, 1] ⬝ᵥ v.val ≤ 4 := by
    norm_num [Consumer.BudgetSet, Consumer.Expenditure, endowmentWealth,
      equalPrices, endowment, dotProduct, Fin.sum_univ_two]
    rfl
  change x ∈ Consumer.MarshallianDemand _ _ _ ↔ _
  rw [Consumer.mem_marshallianDemand_iff]
  constructor
  · rintro ⟨hbudget, hopt⟩
    refine ⟨⟨x.property, (hb x).mp hbudget⟩, ?_⟩
    intro z hz
    exact hopt ⟨z, hz.1⟩ ((hb ⟨z, hz.1⟩).mpr hz.2)
  · rintro ⟨hbudget, hopt⟩
    refine ⟨(hb x).mpr hbudget.2, ?_⟩
    intro z hz
    exact hopt z.val ⟨z.property, (hb z).mp hz⟩

/-- Subtracting the actual endowment gives exactly net trades (-1,1) and (1,-1). -/
theorem consumer_excess_demand :
    ExcessDemand (fun v => utility v.val) equalPrices endowment = {![-1, 1], ![1, -1]} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have he := (endowment_demand_iff x).mp hx
    rw [consumer_demand] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he
    · left
      change x.val - endowment.val = ![-1, 1]
      rw [he]
      ext i; fin_cases i <;> norm_num [endowment]
    · right
      change x.val - endowment.val = ![1, -1]
      rw [he]
      ext i; fin_cases i <;> norm_num [endowment]
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · refine ⟨⟨![1, 3], consumer_endpoints.1.1.1⟩,
        (endowment_demand_iff _).mpr consumer_endpoints.1, ?_⟩
      ext i; fin_cases i <;> norm_num [endowment]
    · refine ⟨⟨![3, 1], consumer_endpoints.2.1.1⟩,
        (endowment_demand_iff _).mpr consumer_endpoints.2, ?_⟩
      ext i; fin_cases i <;> norm_num [endowment]

/-- The original excess-demand correspondence is nonconvex at the specified endowment and
prices. -/
theorem consumer_excess_demand_not_convex :
    ¬ Convex ℝ (ExcessDemand (fun v => utility v.val) equalPrices endowment) := by
  rw [consumer_excess_demand]
  intro h
  have ha : (![-1, 1] : Fin 2 → ℝ) ∈ ({![-1, 1], ![1, -1]} : Set (Fin 2 → ℝ)) :=
    Or.inl rfl
  have hb : (![1, -1] : Fin 2 → ℝ) ∈ ({![-1, 1], ![1, -1]} : Set (Fin 2 → ℝ)) :=
    Or.inr rfl
  have hm := h ha hb
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.vecCons_inj] at hm

end Kreps.Aggregation.FigureGeometry

set_option linter.style.longLine false
#print axioms Kreps.Aggregation.ClassicalDemand.mc_line_hasDerivAt
#print axioms Kreps.Aggregation.ClassicalDemand.mc_line_hasDerivAt_at
#print axioms Kreps.Aggregation.ClassicalDemand.mc_le_deriv_of_slope
#print axioms Kreps.Aggregation.ClassicalDemand.definition_M_C_1
#print axioms Kreps.Aggregation.ClassicalDemand.definition_M_C_1_strict
#print axioms Kreps.Aggregation.ClassicalDemand.equation_M_C_2
#print axioms Kreps.Aggregation.ClassicalDemand.concaveOn_iff_neg_convexOn
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_1_necessity
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_1_sufficiency
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_1_strict
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_1
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_1_convex
#print axioms Kreps.Aggregation.ClassicalDemand.definition_M_C_3
#print axioms Kreps.Aggregation.ClassicalDemand.StrictlyQuasiconcaveOn
#print axioms Kreps.Aggregation.ClassicalDemand.StrictlyQuasiconvexOn
#print axioms Kreps.Aggregation.ClassicalDemand.strictlyQuasiconcaveOn_iff_min
#print axioms Kreps.Aggregation.ClassicalDemand.quasiconcaveOn_iff_neg_quasiconvexOn
#print axioms Kreps.Aggregation.ClassicalDemand.strictlyQuasiconcaveOn_iff_neg
#print axioms Kreps.Aggregation.ClassicalDemand.equation_M_C_7
#print axioms Kreps.Aggregation.ClassicalDemand.quasiconcaveOn_of_concaveOn
#print axioms Kreps.Aggregation.ClassicalDemand.quasiconcave_not_concave_cube
#print axioms Kreps.Aggregation.ClassicalDemand.quasiconcaveOn_monotone_comp
#print axioms Kreps.Aggregation.ClassicalDemand.concave_not_preserved
#print axioms Kreps.Aggregation.ClassicalDemand.neg_pow_four_strictConcave
#print axioms Kreps.Aggregation.ClassicalDemand.mc_segment_point
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_3_necessity
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_3_sufficiency
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_3_strict_sufficiency
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_3
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_3_strict_necessity
#print axioms Kreps.Aggregation.ClassicalDemand.theorem_M_C_3_cube
#print axioms Kreps.Aggregation.Consumer.Complete
#print axioms Kreps.Aggregation.Consumer.TransitivePref
#print axioms Kreps.Aggregation.Consumer.Rational
#print axioms Kreps.Aggregation.Consumer.PrefChoice
#print axioms Kreps.Aggregation.Consumer.UtilityPref
#print axioms Kreps.Aggregation.Consumer.Represents
#print axioms Kreps.Aggregation.Consumer.Strict
#print axioms Kreps.Aggregation.Consumer.Indifferent
#print axioms Kreps.Aggregation.Consumer.utilityPref_rational
#print axioms Kreps.Aggregation.Consumer.NonnegativeOrthant
#print axioms Kreps.Aggregation.Consumer.LocallyInsatiable
#print axioms Kreps.Aggregation.Consumer.Mix
#print axioms Kreps.Aggregation.Consumer.ConvexMenu
#print axioms Kreps.Aggregation.Consumer.ConvexPreference
#print axioms Kreps.Aggregation.Consumer.StrictlyConvexPreference
#print axioms Kreps.Aggregation.Consumer.ConcaveUtility
#print axioms Kreps.Aggregation.Consumer.QuasiConcaveUtility
#print axioms Kreps.Aggregation.Consumer.StrictlyQuasiConcaveUtility
#print axioms Kreps.Aggregation.Consumer.PositivePrices
#print axioms Kreps.Aggregation.Consumer.ZeroBundle
#print axioms Kreps.Aggregation.Consumer.Expenditure
#print axioms Kreps.Aggregation.Consumer.BudgetSet
#print axioms Kreps.Aggregation.Consumer.expenditure_zero
#print axioms Kreps.Aggregation.Consumer.expenditure_nonneg
#print axioms Kreps.Aggregation.Consumer.budgetSet_nonempty
#print axioms Kreps.Aggregation.Consumer.commodity_expenditure_le
#print axioms Kreps.Aggregation.Consumer.budgetSet_coordinate_bound
#print axioms Kreps.Aggregation.Consumer.budgetSet_zero
#print axioms Kreps.Aggregation.Consumer.expenditure_continuous
#print axioms Kreps.Aggregation.Consumer.budgetSet_isClosed
#print axioms Kreps.Aggregation.Consumer.budgetSet_isCompact
#print axioms Kreps.Aggregation.Consumer.expenditure_mix
#print axioms Kreps.Aggregation.Consumer.budgetSet_convex
#print axioms Kreps.Aggregation.Consumer.ScalePrices
#print axioms Kreps.Aggregation.Consumer.expenditure_scalePrices
#print axioms Kreps.Aggregation.Consumer.budgetSet_scale
#print axioms Kreps.Aggregation.ConsumerChoice.nonnegOrthant
#print axioms Kreps.Aggregation.ConsumerChoice.mem_nonnegOrthant_iff
#print axioms Kreps.Aggregation.ConsumerChoice.range_val_nonnegativeOrthant
#print axioms Kreps.Aggregation.ConsumerChoice.convexCombination_apply
#print axioms Kreps.Aggregation.ConsumerChoice.convex_nonnegOrthant
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_C_1_set
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_C_2_set
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_C_3_set
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_C_4_set
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_C_5_set
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_C_6_set
#print axioms Kreps.Aggregation.ConsumerChoice.convex_figure_2_C_1
#print axioms Kreps.Aggregation.ConsumerChoice.convex_figure_2_C_4
#print axioms Kreps.Aggregation.ConsumerChoice.convex_figure_2_C_5
#print axioms Kreps.Aggregation.ConsumerChoice.convex_figure_2_C_6
#print axioms Kreps.Aggregation.ConsumerChoice.not_convex_figure_2_C_2
#print axioms Kreps.Aggregation.ConsumerChoice.not_convex_figure_2_C_3
#print axioms Kreps.Aggregation.ConsumerChoice.StrictlyPositive
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSet
#print axioms Kreps.Aggregation.ConsumerChoice.definition_2_D_1
#print axioms Kreps.Aggregation.ConsumerChoice.budgetHyperplane
#print axioms Kreps.Aggregation.ConsumerChoice.image_val_krepsBudgetSet
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSet_zero_wealth
#print axioms Kreps.Aggregation.ConsumerChoice.budgetHyperplane_orthogonal
#print axioms Kreps.Aggregation.ConsumerChoice.budgetLine_two_goods
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSet_subset_of_price_fall
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSet_ssubset_of_price_fall
#print axioms Kreps.Aggregation.ConsumerChoice.budgetLine_steeper
#print axioms Kreps.Aggregation.ConsumerChoice.convex_budgetSet
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSetOn
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSetOn_nonnegOrthant
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_D_3b
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_D_3a
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_D_4_income
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_D_4_consumption
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_D_4_set
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_D_4
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_D_1
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_D_2
#print axioms Kreps.Aggregation.ConsumerChoice.PWDomain
#print axioms Kreps.Aggregation.ConsumerChoice.DemandCorrespondence
#print axioms Kreps.Aggregation.ConsumerChoice.DemandFunction
#print axioms Kreps.Aggregation.ConsumerChoice.HomogeneousZeroCorr
#print axioms Kreps.Aggregation.ConsumerChoice.WalrasLawCorr
#print axioms Kreps.Aggregation.ConsumerChoice.HomogeneousZero
#print axioms Kreps.Aggregation.ConsumerChoice.WalrasLaw
#print axioms Kreps.Aggregation.ConsumerChoice.toCorrespondence
#print axioms Kreps.Aggregation.ConsumerChoice.homogeneousZero_iff_corr
#print axioms Kreps.Aggregation.ConsumerChoice.walrasLaw_iff_corr
#print axioms Kreps.Aggregation.ConsumerChoice.pwDomain_smul
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSet_smul
#print axioms Kreps.Aggregation.ConsumerChoice.vertex_mem_budgetSet
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSet_eq_imp_proportional
#print axioms Kreps.Aggregation.ConsumerChoice.demand_depends_only_on_budget
#print axioms Kreps.Aggregation.ConsumerChoice.walrasianBudgetFamily
#print axioms Kreps.Aggregation.ConsumerChoice.budgetSet_infinite
#print axioms Kreps.Aggregation.ConsumerChoice.finite_not_mem_walrasianBudgetFamily
#print axioms Kreps.Aggregation.ConsumerChoice.normalize_price
#print axioms Kreps.Aggregation.ConsumerChoice.normalize_wealth
#print axioms Kreps.Aggregation.ConsumerChoice.priceEffect
#print axioms Kreps.Aggregation.ConsumerChoice.wealthEffect
#print axioms Kreps.Aggregation.ConsumerChoice.priceJacobian
#print axioms Kreps.Aggregation.ConsumerChoice.wealthJacobian
#print axioms Kreps.Aggregation.ConsumerChoice.prod_eq_sum_single
#print axioms Kreps.Aggregation.ConsumerChoice.deriv_apply_eq
#print axioms Kreps.Aggregation.ConsumerChoice.deriv_apply_eq_mulVec
#print axioms Kreps.Aggregation.ConsumerChoice.engelFunction
#print axioms Kreps.Aggregation.ConsumerChoice.wealthExpansionPath
#print axioms Kreps.Aggregation.ConsumerChoice.NormalAt
#print axioms Kreps.Aggregation.ConsumerChoice.InferiorAt
#print axioms Kreps.Aggregation.ConsumerChoice.NormalDemand
#print axioms Kreps.Aggregation.ConsumerChoice.GiffenAt
#print axioms Kreps.Aggregation.ConsumerChoice.inferiorAt_iff_not_normalAt
#print axioms Kreps.Aggregation.ConsumerChoice.priceEffect_fderiv
#print axioms Kreps.Aggregation.ConsumerChoice.demand_2_E_1
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_1_homogeneous
#print axioms Kreps.Aggregation.ConsumerChoice.demand_2_E_1_expenditure
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_1_walras_iff
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_7
#print axioms Kreps.Aggregation.Preference.FullMenus
#print axioms Kreps.Aggregation.Preference.ChoiceRule
#print axioms Kreps.Aggregation.Preference.FeasibleOn
#print axioms Kreps.Aggregation.Preference.Feasible
#print axioms Kreps.Aggregation.Preference.FiniteNonempty
#print axioms Kreps.Aggregation.Preference.CoherentOn
#print axioms Kreps.Aggregation.Preference.Coherent
#print axioms Kreps.Aggregation.Preference.Complete
#print axioms Kreps.Aggregation.Preference.TransitivePref
#print axioms Kreps.Aggregation.Preference.Rational
#print axioms Kreps.Aggregation.Preference.PrefChoice
#print axioms Kreps.Aggregation.Preference.UtilityPref
#print axioms Kreps.Aggregation.Preference.UtilityChoice
#print axioms Kreps.Aggregation.Preference.Represents
#print axioms Kreps.Aggregation.Preference.Revealed
#print axioms Kreps.Aggregation.Preference.Strict
#print axioms Kreps.Aggregation.Preference.Indifferent
#print axioms Kreps.Aggregation.Preference.NoBetterThan
#print axioms Kreps.Aggregation.Preference.complete_refl
#print axioms Kreps.Aggregation.Preference.prefChoice_feasible
#print axioms Kreps.Aggregation.Preference.feasible_empty
#print axioms Kreps.Aggregation.Preference.represents_choice
#print axioms Kreps.Aggregation.Preference.coherent_iff_on_full
#print axioms Kreps.Aggregation.ClassicalDemand.euclidDist
#print axioms Kreps.Aggregation.ClassicalDemand.euclidDist_nonneg
#print axioms Kreps.Aggregation.ClassicalDemand.euclidDist_comm
#print axioms Kreps.Aggregation.ClassicalDemand.abs_sub_le_euclidDist
#print axioms Kreps.Aggregation.ClassicalDemand.dist_le_euclidDist
#print axioms Kreps.Aggregation.ClassicalDemand.euclidDist_le_sqrt_mul_dist
#print axioms Kreps.Aggregation.ClassicalDemand.euclidDist_add_const
#print axioms Kreps.Aggregation.ClassicalDemand.exists_pos_le_of_pos
#print axioms Kreps.Aggregation.ClassicalDemand.RationalOn
#print axioms Kreps.Aggregation.ClassicalDemand.restrictPref
#print axioms Kreps.Aggregation.ClassicalDemand.RepresentsOn
#print axioms Kreps.Aggregation.ClassicalDemand.utilityPref
#print axioms Kreps.Aggregation.ClassicalDemand.PrefMonotone
#print axioms Kreps.Aggregation.ClassicalDemand.PrefStronglyMonotone
#print axioms Kreps.Aggregation.ClassicalDemand.LocallyNonsatiated
#print axioms Kreps.Aggregation.ClassicalDemand.upperContour
#print axioms Kreps.Aggregation.ClassicalDemand.lowerContour
#print axioms Kreps.Aggregation.ClassicalDemand.indifferenceSet
#print axioms Kreps.Aggregation.ClassicalDemand.PrefConvex
#print axioms Kreps.Aggregation.ClassicalDemand.PrefStrictlyConvex
#print axioms Kreps.Aggregation.ClassicalDemand.Homothetic
#print axioms Kreps.Aggregation.ClassicalDemand.quasilinearDomain
#print axioms Kreps.Aggregation.ClassicalDemand.unitVec
#print axioms Kreps.Aggregation.ClassicalDemand.QuasilinearWrt
#print axioms Kreps.Aggregation.ClassicalDemand.PrefContinuous
#print axioms Kreps.Aggregation.ClassicalDemand.walrasianDemandOn
#print axioms Kreps.Aggregation.ClassicalDemand.walrasianDemand
#print axioms Kreps.Aggregation.ClassicalDemand.walrasianDemandPref
#print axioms Kreps.Aggregation.ClassicalDemand.indirectUtilityOn
#print axioms Kreps.Aggregation.ClassicalDemand.indirectUtility
#print axioms Kreps.Aggregation.ClassicalDemand.mem_walrasianDemand_iff
#print axioms Kreps.Aggregation.ClassicalDemand.walrasianDemand_eq_pref
#print axioms Kreps.Aggregation.ClassicalDemand.walrasianDemand_eq_pref_of_represents
#print axioms Kreps.Aggregation.ClassicalDemand.indirectUtilityOn_eq_of_mem
#print axioms Kreps.Aggregation.ClassicalDemand.indirectUtility_eq_of_mem
#print axioms Kreps.Aggregation.ClassicalDemand.rationalOn_iff_rational
#print axioms Kreps.Aggregation.ClassicalDemand.representsOn_iff_represents
#print axioms Kreps.Aggregation.ClassicalDemand.RepresentsOn.rationalOn
#print axioms Kreps.Aggregation.ClassicalDemand.RepresentsOn.strict_iff
#print axioms Kreps.Aggregation.ClassicalDemand.RepresentsOn.indifferent_iff
#print axioms Kreps.Aggregation.ClassicalDemand.representsOn_utilityPref
#print axioms Kreps.Aggregation.ConsumerChoice.dotProduct_eq_transpose_mul
#print axioms Kreps.Aggregation.ConsumerChoice.vecMul_eq_transpose_mul
#print axioms Kreps.Aggregation.ConsumerChoice.jacobian
#print axioms Kreps.Aggregation.ConsumerChoice.jacobian_mulVec
#print axioms Kreps.Aggregation.ConsumerChoice.gradientVec
#print axioms Kreps.Aggregation.ConsumerChoice.gradient_eq_transpose_jacobian
#print axioms Kreps.Aggregation.ConsumerChoice.fderiv_apply_eq_gradient_dot
#print axioms Kreps.Aggregation.ConsumerChoice.partialJacobianFst
#print axioms Kreps.Aggregation.ConsumerChoice.partialJacobianFst_apply
#print axioms Kreps.Aggregation.ConsumerChoice.hessianMatrix
#print axioms Kreps.Aggregation.ConsumerChoice.equation_M_A_1
#print axioms Kreps.Aggregation.ConsumerChoice.equation_M_A_2
#print axioms Kreps.Aggregation.ConsumerChoice.equation_M_A_3
#print axioms Kreps.Aggregation.ConsumerChoice.equation_M_A_5
#print axioms Kreps.Aggregation.ConsumerChoice.rank_vecMulVec_le_one
#print axioms Kreps.Aggregation.ConsumerChoice.equation_M_A_4
#print axioms Kreps.Aggregation.ClassicalDemand.halfSpace
#print axioms Kreps.Aggregation.ClassicalDemand.hyperplane
#print axioms Kreps.Aggregation.ClassicalDemand.hyperplane_normal
#print axioms Kreps.Aggregation.ClassicalDemand.convex_halfSpace
#print axioms Kreps.Aggregation.ClassicalDemand.convex_hyperplane
#print axioms Kreps.Aggregation.ClassicalDemand.isClosed_halfSpace
#print axioms Kreps.Aggregation.ClassicalDemand.convex_inter_section_3_F
#print axioms Kreps.Aggregation.ClassicalDemand.dualityDotCLM
#print axioms Kreps.Aggregation.ClassicalDemand.dualityDotCLM_apply
#print axioms Kreps.Aggregation.ClassicalDemand.gradientVec_dualityDotCLM
#print axioms Kreps.Aggregation.ClassicalDemand.dualityDotCLM_gradientVec
#print axioms Kreps.Aggregation.ClassicalDemand.dualityDotCLM_injective
#print axioms Kreps.Aggregation.ClassicalDemand.duality_hasFDerivAt_dot_left
#print axioms Kreps.Aggregation.ClassicalDemand.duality_abs_dotProduct_le
#print axioms Kreps.Aggregation.ClassicalDemand.duality_exists_dot_of_clm
#print axioms Kreps.Aggregation.ClassicalDemand.separation_section_3_F
#print axioms Kreps.Aggregation.ClassicalDemand.supportFn
#print axioms Kreps.Aggregation.ClassicalDemand.supportFnE
#print axioms Kreps.Aggregation.ClassicalDemand.supportArgmin
#print axioms Kreps.Aggregation.ClassicalDemand.supportFnE_eq_coe
#print axioms Kreps.Aggregation.ClassicalDemand.supportFnE_eq_bot
#print axioms Kreps.Aggregation.ClassicalDemand.eq_supportFnE_iff
#print axioms Kreps.Aggregation.ClassicalDemand.supportFn_eq_of_mem_argmin
#print axioms Kreps.Aggregation.ClassicalDemand.supportFn_le
#print axioms Kreps.Aggregation.ClassicalDemand.le_supportFn
#print axioms Kreps.Aggregation.ClassicalDemand.supportFn_smul
#print axioms Kreps.Aggregation.ClassicalDemand.convex_supportDomain
#print axioms Kreps.Aggregation.ClassicalDemand.supportFn_concaveOn
#print axioms Kreps.Aggregation.ClassicalDemand.subset_supportHalfSpace
#print axioms Kreps.Aggregation.ClassicalDemand.halfspace_inter_eq_closure
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_F_1
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_F_1_halfspaces
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_F_2
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_F_2_example
#print axioms Kreps.Aggregation.ClassicalDemand.SupportDifferentiableAt
#print axioms Kreps.Aggregation.ClassicalDemand.footnote_3_F_14
#print axioms Kreps.Aggregation.ClassicalDemand.supportFn_bounded_sublevel
#print axioms Kreps.Aggregation.ClassicalDemand.duality_unique_of_differentiable
#print axioms Kreps.Aggregation.ClassicalDemand.duality_key_estimate
#print axioms Kreps.Aggregation.ClassicalDemand.duality_differentiable_of_unique
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_F_1
#print axioms Kreps.Aggregation.ClassicalDemand.dualityCounterexampleSet
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_F_1_nonconvex_counterexample
#print axioms Kreps.Aggregation.ClassicalDemand.prefs_strict_of_weak_strict
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_B_1a
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_B_1b
#print axioms Kreps.Aggregation.ClassicalDemand.nonnegOrthant_upward
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_B_1b_orthant
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_B_1_needs_commodity
#print axioms Kreps.Aggregation.ClassicalDemand.locallyNonsatiated_no_thick_indifference
#print axioms Kreps.Aggregation.ClassicalDemand.locallyNonsatiated_not_all_bads
#print axioms Kreps.Aggregation.ClassicalDemand.definition_3_B_4
#print axioms Kreps.Aggregation.ClassicalDemand.prefConvex_iff_of_convex
#print axioms Kreps.Aggregation.ClassicalDemand.convex_of_prefConvex
#print axioms Kreps.Aggregation.ClassicalDemand.half_mixture_of_prefConvex
#print axioms Kreps.Aggregation.ClassicalDemand.PrefStrictlyConvex.prefConvex
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_B_2
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_B_3_utility
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_B_3
#print axioms Kreps.Aggregation.ClassicalDemand.figure_3_B_4_utility
#print axioms Kreps.Aggregation.ClassicalDemand.figure_3_B_4
#print axioms Kreps.Aggregation.Preference.AsymmetricPref
#print axioms Kreps.Aggregation.Preference.NegativelyTransitive
#print axioms Kreps.Aggregation.Preference.WeakFromStrict
#print axioms Kreps.Aggregation.Preference.IndifferenceFromStrict
#print axioms Kreps.Aggregation.Preference.proposition_1_9a
#print axioms Kreps.Aggregation.Preference.proposition_1_9b
#print axioms Kreps.Aggregation.Preference.strict_weak_trans
#print axioms Kreps.Aggregation.Preference.weak_strict_trans
#print axioms Kreps.Aggregation.Preference.proposition_1_9c
#print axioms Kreps.Aggregation.Preference.proposition_1_9d
#print axioms Kreps.Aggregation.Preference.proposition_1_9e
#print axioms Kreps.Aggregation.Preference.proposition_1_9f
#print axioms Kreps.Aggregation.Preference.proposition_1_9g
#print axioms Kreps.Aggregation.Preference.proposition_1_9h
#print axioms Kreps.Aggregation.Preference.proposition_1_10
#print axioms Kreps.Aggregation.Preference.problem_1_9
#print axioms Kreps.Aggregation.Preference.OrderSeparating
#print axioms Kreps.Aggregation.Preference.exists_positive_summable
#print axioms Kreps.Aggregation.Preference.WeightedUtility
#print axioms Kreps.Aggregation.Preference.weightedTerm_le
#print axioms Kreps.Aggregation.Preference.weightedUtility_mono
#print axioms Kreps.Aggregation.Preference.weightedUtility_strict
#print axioms Kreps.Aggregation.Preference.weightedUtility_represents
#print axioms Kreps.Aggregation.Preference.represents_of_countable_separating
#print axioms Kreps.Aggregation.Preference.proposition_1_11
#print axioms Kreps.Aggregation.Preference.strict_iff_utility_lt
#print axioms Kreps.Aggregation.Preference.countable_separating_of_represents
#print axioms Kreps.Aggregation.Preference.proposition_1_12
#print axioms Kreps.Aggregation.Preference.NoWorseThan
#print axioms Kreps.Aggregation.Preference.StrictlyBetterThan
#print axioms Kreps.Aggregation.Preference.StrictlyWorseThan
#print axioms Kreps.Aggregation.Preference.ContinuousPreference
#print axioms Kreps.Aggregation.Preference.MetricContinuousPreference
#print axioms Kreps.Aggregation.Preference.continuousPreference_iff_metric
#print axioms Kreps.Aggregation.Preference.continuousPreference_of_continuous_utility
#print axioms Kreps.Aggregation.Preference.ClosedContours
#print axioms Kreps.Aggregation.Preference.OpenStrictContours
#print axioms Kreps.Aggregation.Preference.continuousPreference_openStrictContours
#print axioms Kreps.Aggregation.Preference.closedContours_iff_openStrictContours
#print axioms Kreps.Aggregation.Preference.openStrictContours_continuousPreference
#print axioms Kreps.Aggregation.Preference.proposition_1_14c
#print axioms Kreps.Aggregation.Preference.proposition_1_14d
#print axioms Kreps.Aggregation.Preference.SequenceWeakContinuity
#print axioms Kreps.Aggregation.Preference.SequenceStrictContinuity
#print axioms Kreps.Aggregation.Preference.proposition_1_14a
#print axioms Kreps.Aggregation.Preference.proposition_1_14b
#print axioms Kreps.Aggregation.Preference.problem_1_11
#print axioms Kreps.Aggregation.Preference.exists_strict_between
#print axioms Kreps.Aggregation.Preference.dense_orderSeparating
#print axioms Kreps.Aggregation.Preference.represents_of_continuous_connected
#print axioms Kreps.Aggregation.Preference.NonnegativeOrthant
#print axioms Kreps.Aggregation.Preference.proposition_1_15
#print axioms Kreps.Aggregation.Preference.proposition_1_15_metric
#print axioms Kreps.Aggregation.Preference.MonotonePreference
#print axioms Kreps.Aggregation.Preference.StrictlyMonotonePreference
#print axioms Kreps.Aggregation.Preference.StrictAllIncreasePreference
#print axioms Kreps.Aggregation.Preference.GloballyInsatiable
#print axioms Kreps.Aggregation.Preference.LocallyInsatiable
#print axioms Kreps.Aggregation.Preference.proposition_2_2_monotone
#print axioms Kreps.Aggregation.Preference.proposition_2_2_strict
#print axioms Kreps.Aggregation.Preference.monotone_all_representations
#print axioms Kreps.Aggregation.Preference.monotone_of_some_representation
#print axioms Kreps.Aggregation.Preference.strict_all_representations
#print axioms Kreps.Aggregation.Preference.strict_of_some_representation
#print axioms Kreps.Aggregation.Preference.strictlyMonotone_monotone
#print axioms Kreps.Aggregation.Preference.strictlyMonotone_strictAllIncrease
#print axioms Kreps.Aggregation.Preference.locallyInsatiable_iff_open
#print axioms Kreps.Aggregation.Preference.locallyInsatiable_global
#print axioms Kreps.Aggregation.Preference.globallyInsatiable_iff_utility
#print axioms Kreps.Aggregation.Preference.locallyInsatiable_iff_utility
#print axioms Kreps.Aggregation.Preference.RaisedBundle
#print axioms Kreps.Aggregation.Preference.raisedBundle_dist_le
#print axioms Kreps.Aggregation.Preference.strictAllIncrease_locallyInsatiable
#print axioms Kreps.Aggregation.Preference.monotone_locallyInsatiable_strictAllIncrease
#print axioms Kreps.Aggregation.Preference.continuous_strictAllIncrease_monotone
#print axioms Kreps.Aggregation.Preference.problem_2_6
#print axioms Kreps.Aggregation.Preference.UnitSegment
#print axioms Kreps.Aggregation.Preference.LexicographicPreference
#print axioms Kreps.Aggregation.Preference.lexicographic_rational
#print axioms Kreps.Aggregation.Preference.lexicographic_not_representable
#print axioms Kreps.Aggregation.Preference.problem_1_10
#print axioms Kreps.Aggregation.Preference.proposition_2_9_forward
#print axioms Kreps.Aggregation.Preference.compact_choice_of_continuous_utility
#print axioms Kreps.Aggregation.Preference.indifference_on_connected_image
#print axioms Kreps.Aggregation.Preference.lemma_2_10
#print axioms Kreps.Aggregation.Preference.monotone_path_crossing
#print axioms Kreps.Aggregation.Preference.StrictRankSeparator
#print axioms Kreps.Aggregation.Preference.dense_strictRankSeparator
#print axioms Kreps.Aggregation.Preference.InteriorRankSet
#print axioms Kreps.Aggregation.Preference.interiorRank_witness
#print axioms Kreps.Aggregation.Preference.interiorRank_between
#print axioms Kreps.Aggregation.Preference.interiorRankSet_countable
#print axioms Kreps.Aggregation.Preference.RationalUnit
#print axioms Kreps.Aggregation.Preference.interiorRanks_orderIso
#print axioms Kreps.Aggregation.Preference.RationalRankValue
#print axioms Kreps.Aggregation.Preference.rationalRankValue_bounds
#print axioms Kreps.Aggregation.Preference.rationalRankValue_strictMono
#print axioms Kreps.Aggregation.Preference.RankCutSet
#print axioms Kreps.Aggregation.Preference.rankCutSet_nonempty
#print axioms Kreps.Aggregation.Preference.rankCutSet_bddAbove
#print axioms Kreps.Aggregation.Preference.RankCutUtility
#print axioms Kreps.Aggregation.Preference.rankCutUtility_nonneg
#print axioms Kreps.Aggregation.Preference.rankCutUtility_le_one
#print axioms Kreps.Aggregation.Preference.rankCutUtility_mono
#print axioms Kreps.Aggregation.Preference.rankCutUtility_upper
#print axioms Kreps.Aggregation.Preference.rankCutUtility_lower
#print axioms Kreps.Aggregation.Preference.rankCutUtility_at_rank
#print axioms Kreps.Aggregation.Preference.rankCutUtility_strict
#print axioms Kreps.Aggregation.Preference.rankCutUtility_represents
#print axioms Kreps.Aggregation.Preference.rankCutUtility_attains_rationals
#print axioms Kreps.Aggregation.Preference.continuous_of_dense_rational_range
#print axioms Kreps.Aggregation.Preference.rankCutUtility_continuous
#print axioms Kreps.Aggregation.Preference.continuous_represents_of_continuous_connected
#print axioms Kreps.Aggregation.Preference.proposition_2_9
#print axioms Kreps.Aggregation.Preference.proposition_2_9_metric
#print axioms Kreps.Aggregation.Preference.Diagonal
#print axioms Kreps.Aggregation.Preference.diagonal_continuous
#print axioms Kreps.Aggregation.Preference.MinCoordinate
#print axioms Kreps.Aggregation.Preference.MaxCoordinate
#print axioms Kreps.Aggregation.Preference.minCoordinate_nonneg
#print axioms Kreps.Aggregation.Preference.minCoordinate_le
#print axioms Kreps.Aggregation.Preference.le_maxCoordinate
#print axioms Kreps.Aggregation.Preference.maxCoordinate_nonneg
#print axioms Kreps.Aggregation.Preference.diagonal_indifference_exists
#print axioms Kreps.Aggregation.Preference.diagonal_weak_iff
#print axioms Kreps.Aggregation.Preference.diagonal_indifferent_iff
#print axioms Kreps.Aggregation.Preference.diagonal_indifference_unique
#print axioms Kreps.Aggregation.Preference.diagonal_indifference_existsUnique
#print axioms Kreps.Aggregation.Preference.DiagonalCoordinate
#print axioms Kreps.Aggregation.Preference.diagonalCoordinate_spec
#print axioms Kreps.Aggregation.Preference.DiagonalUtility
#print axioms Kreps.Aggregation.Preference.diagonalUtility_nonneg
#print axioms Kreps.Aggregation.Preference.diagonalUtility_represents
#print axioms Kreps.Aggregation.Preference.diagonalUtility_diagonal
#print axioms Kreps.Aggregation.Preference.continuous_of_full_nonnegative_range
#print axioms Kreps.Aggregation.Preference.diagonalUtility_continuous
#print axioms Kreps.Aggregation.Preference.proposition_2_9_monotone
#print axioms Kreps.Aggregation.Preference.continuous_representation_strictAllIncrease
#print axioms Kreps.Aggregation.ClassicalDemand.RationalOn.refl
#print axioms Kreps.Aggregation.ClassicalDemand.RationalOn.strict_of_not
#print axioms Kreps.Aggregation.ClassicalDemand.prefContinuous_iff_continuousPreference
#print axioms Kreps.Aggregation.ClassicalDemand.PrefContinuous.isClosed_contours
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_C_3
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_C_3_relation
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_C_3_needs_rationality
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_C_2
#print axioms Kreps.Aggregation.ClassicalDemand.lexPref
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_C_1_rational
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_C_1_stronglyMonotone
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_C_1_strictlyConvex
#print axioms Kreps.Aggregation.ClassicalDemand.example_3_C_1_not_representable
#print axioms Kreps.Aggregation.ClassicalDemand.example_3_C_1_not_continuous
#print axioms Kreps.Aggregation.ClassicalDemand.extendOrthant
#print axioms Kreps.Aggregation.ClassicalDemand.extendOrthant_apply
#print axioms Kreps.Aggregation.ClassicalDemand.extendOrthant_continuous
#print axioms Kreps.Aggregation.ClassicalDemand.representsOn_extendOrthant
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_C_1
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_C_1_convex
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_C_1_monotone
#print axioms Kreps.Aggregation.ClassicalDemand.representsOn_comp_strictMono
#print axioms Kreps.Aggregation.ClassicalDemand.jumpTransform
#print axioms Kreps.Aggregation.ClassicalDemand.discontinuous_representation
#print axioms Kreps.Aggregation.ClassicalDemand.utility_strict_of_monotone
#print axioms Kreps.Aggregation.ClassicalDemand.prefConvex_iff_quasiconcaveOn
#print axioms Kreps.Aggregation.ClassicalDemand.prefStrictlyConvex_iff_strictlyQuasiconcaveOn
#print axioms Kreps.Aggregation.ClassicalDemand.flatUtility
#print axioms Kreps.Aggregation.ClassicalDemand.convex_pref_no_concave_utility
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_C_4
#print axioms Kreps.Aggregation.Consumer.MarshallianDemand
#print axioms Kreps.Aggregation.Consumer.mem_marshallianDemand_iff
#print axioms Kreps.Aggregation.Consumer.mem_marshallianDemand_iff_isMaxOn
#print axioms Kreps.Aggregation.Consumer.proposition_3_1a
#print axioms Kreps.Aggregation.Consumer.proposition_3_1b
#print axioms Kreps.Aggregation.Consumer.marshallianDemand_zero
#print axioms Kreps.Aggregation.Consumer.proposition_3_1c_convex
#print axioms Kreps.Aggregation.Consumer.marshallianDemand_subsingleton
#print axioms Kreps.Aggregation.Consumer.proposition_3_1c_unique
#print axioms Kreps.Aggregation.Consumer.preferenceChoice_exhausts_budget
#print axioms Kreps.Aggregation.Consumer.proposition_3_1d
#print axioms Kreps.Aggregation.Consumer.SequentialUpper
#print axioms Kreps.Aggregation.Consumer.SequentialLower
#print axioms Kreps.Aggregation.Consumer.ParametricMaxima
#print axioms Kreps.Aggregation.Consumer.parametricMaxima_nonempty
#print axioms Kreps.Aggregation.Consumer.parametricMaxima_sequentialUpper
#print axioms Kreps.Aggregation.Consumer.sequentialUpper_upperHemicontinuousAt
#print axioms Kreps.Aggregation.Consumer.sequentialLower_of_continuous_selections
#print axioms Kreps.Aggregation.Consumer.LocalCompactBound
#print axioms Kreps.Aggregation.Consumer.ParametricValue
#print axioms Kreps.Aggregation.Consumer.parametricValue_eq_of_maximum
#print axioms Kreps.Aggregation.Consumer.parametricValue_continuous
#print axioms Kreps.Aggregation.Consumer.LocalCompactBound.mono
#print axioms Kreps.Aggregation.Consumer.SequentialUpper.isClosed
#print axioms Kreps.Aggregation.Consumer.SequentialUpper.isCompact
#print axioms Kreps.Aggregation.Consumer.continuous_of_singleton_correspondence
#print axioms Kreps.Aggregation.Consumer.SameObjectiveUpperBounds
#print axioms Kreps.Aggregation.Consumer.maximum_theorem_auxiliary
#print axioms Kreps.Aggregation.Consumer.maximum_theorem
#print axioms Kreps.Aggregation.Consumer.sameObjectiveUpperBounds_iff_value_eq
#print axioms Kreps.Aggregation.Consumer.PriceIncome
#print axioms Kreps.Aggregation.Consumer.ScaleBundle
#print axioms Kreps.Aggregation.Consumer.scaleBundle_zero
#print axioms Kreps.Aggregation.Consumer.scaleBundle_one
#print axioms Kreps.Aggregation.Consumer.expenditure_scaleBundle
#print axioms Kreps.Aggregation.Consumer.expenditure_pos
#print axioms Kreps.Aggregation.Consumer.expenditure_price_continuous
#print axioms Kreps.Aggregation.Consumer.expenditure_joint_continuous
#print axioms Kreps.Aggregation.Consumer.BudgetAdjustmentFactor
#print axioms Kreps.Aggregation.Consumer.BudgetAdjustment
#print axioms Kreps.Aggregation.Consumer.budgetAdjustment_self
#print axioms Kreps.Aggregation.Consumer.budgetAdjustment_feasible
#print axioms Kreps.Aggregation.Consumer.budgetAdjustment_continuous
#print axioms Kreps.Aggregation.Consumer.budgetSet_continuous_selection
#print axioms Kreps.Aggregation.Consumer.budgetSet_sequentialLower
#print axioms Kreps.Aggregation.Consumer.budgetSet_sequentialUpper
#print axioms Kreps.Aggregation.Consumer.budgetSet_localCompactBound
#print axioms Kreps.Aggregation.Consumer.IndirectUtility
#print axioms Kreps.Aggregation.Consumer.indirectUtility_eq_of_mem
#print axioms Kreps.Aggregation.Consumer.indirectUtility_zero
#print axioms Kreps.Aggregation.Consumer.proposition_3_3a
#print axioms Kreps.Aggregation.Consumer.consumer_maximum_theorem
#print axioms Kreps.Aggregation.Consumer.proposition_3_3b
#print axioms Kreps.Aggregation.Consumer.marshallianDemand_localCompactBound
#print axioms Kreps.Aggregation.Consumer.marshallianDemand_isCompact
#print axioms Kreps.Aggregation.Consumer.marshallianDemand_upperHemicontinuous
#print axioms Kreps.Aggregation.Consumer.proposition_3_3c
#print axioms Kreps.Aggregation.Consumer.proposition_3_3b_unique
#print axioms Kreps.Aggregation.ClassicalDemand.budgetSet_coord_le
#print axioms Kreps.Aggregation.ClassicalDemand.isClosed_budgetSet
#print axioms Kreps.Aggregation.ClassicalDemand.isCompact_budgetSet
#print axioms Kreps.Aggregation.ClassicalDemand.zero_mem_budgetSet
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_1
#print axioms Kreps.Aggregation.ClassicalDemand.bddAbove_image_budgetSet
#print axioms Kreps.Aggregation.ClassicalDemand.le_indirectUtility
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_2_i
#print axioms Kreps.Aggregation.ClassicalDemand.homogeneousZeroCorr_walrasianDemand
#print axioms Kreps.Aggregation.ClassicalDemand.dotProduct_sub_le_euclidDist
#print axioms Kreps.Aggregation.ClassicalDemand.exists_better_affordable
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_2_ii
#print axioms Kreps.Aggregation.ClassicalDemand.walrasLawCorr_walrasianDemand
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_2_iii_convex
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_2_iii_unique
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_2_iii
#print axioms Kreps.Aggregation.ClassicalDemand.deriv_nonpos_of_feasible
#print axioms Kreps.Aggregation.ClassicalDemand.gradientVec_apply
#print axioms Kreps.Aggregation.ClassicalDemand.ump_kuhn_tucker
#print axioms Kreps.Aggregation.ClassicalDemand.equations_3_D_2_3
#print axioms Kreps.Aggregation.ClassicalDemand.equation_3_D_4
#print axioms Kreps.Aggregation.ClassicalDemand.equation_3_D_5
#print axioms Kreps.Aggregation.ClassicalDemand.footnote_3_D_10
#print axioms Kreps.Aggregation.ClassicalDemand.lagrange_multiplier_marginal_utility
#print axioms Kreps.Aggregation.ClassicalDemand.ump_kuhn_tucker_sufficient
#print axioms Kreps.Aggregation.ClassicalDemand.ump_kuhn_tucker_sufficient_concave
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_3_i
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_3_ii_wealth
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_3_ii_prices
#print axioms Kreps.Aggregation.ClassicalDemand.pwDomainSet
#print axioms Kreps.Aggregation.ClassicalDemand.convex_pwDomainSet
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_3_iii
#print axioms Kreps.Aggregation.ClassicalDemand.indirectUtility_eq_kreps
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_D_3_iv
#print axioms Kreps.Aggregation.ClassicalDemand.indirectUtility_comp
#print axioms Kreps.Aggregation.ClassicalDemand.empConstraintSet
#print axioms Kreps.Aggregation.ClassicalDemand.hicksianDemand
#print axioms Kreps.Aggregation.ClassicalDemand.expenditure
#print axioms Kreps.Aggregation.ClassicalDemand.expenditure_eq_supportFn
#print axioms Kreps.Aggregation.ClassicalDemand.mem_hicksianDemand_iff
#print axioms Kreps.Aggregation.ClassicalDemand.exp_isClosed_nonnegOrthant
#print axioms Kreps.Aggregation.ClassicalDemand.isClosed_empConstraintSet
#print axioms Kreps.Aggregation.ClassicalDemand.exp_bddBelow
#print axioms Kreps.Aggregation.ClassicalDemand.expenditure_nonneg
#print axioms Kreps.Aggregation.ClassicalDemand.exp_dotProduct_pos
#print axioms Kreps.Aggregation.ClassicalDemand.exp_exists_scale_down
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_E_3
#print axioms Kreps.Aggregation.ClassicalDemand.expenditure_eq_of_mem
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_1_i
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_3_ii
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_1_ii
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_3_i
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_E_4_convex
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_E_4_unique
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_3_iii
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_E_4_utility
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_E_4_printed_counterexample
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_2_i
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_2_ii_utility
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_2_ii_prices
#print axioms Kreps.Aggregation.ClassicalDemand.exp_convex_strictlyPositive
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_2_iii
#print axioms Kreps.Aggregation.ClassicalDemand.expenditure_le_linear
#print axioms Kreps.Aggregation.ClassicalDemand.equation_3_E_1_left
#print axioms Kreps.Aggregation.ClassicalDemand.equation_3_E_1_right
#print axioms Kreps.Aggregation.ClassicalDemand.exp_indirectUtility_ge_zero
#print axioms Kreps.Aggregation.ClassicalDemand.equation_3_E_4_left
#print axioms Kreps.Aggregation.ClassicalDemand.equation_3_E_4_right
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_E_4
#print axioms Kreps.Aggregation.ClassicalDemand.compensated_own_price
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_E_1
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_E_1_lam_pos
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_E_1_counterexample
#print axioms Kreps.Aggregation.ConsumerChoice.hasDerivAt_line
#print axioms Kreps.Aggregation.ConsumerChoice.hasDerivAt_path
#print axioms Kreps.Aggregation.ConsumerChoice.hasDerivAt_path_apply
#print axioms Kreps.Aggregation.ConsumerChoice.eventually_pwDomain
#print axioms Kreps.Aggregation.ConsumerChoice.hasDerivAt_eq_zero_of_eventually_const
#print axioms Kreps.Aggregation.ConsumerChoice.walras_deriv_identity
#print axioms Kreps.Aggregation.ConsumerChoice.homogeneous_deriv_identity
#print axioms Kreps.Aggregation.ConsumerChoice.priceElasticity
#print axioms Kreps.Aggregation.ConsumerChoice.wealthElasticity
#print axioms Kreps.Aggregation.ConsumerChoice.budgetShare
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_E_1
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_E_1_matrix
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_E_1_elasticity
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_E_2
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_E_2_matrix
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_E_3
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_E_3_matrix
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_2_price
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_2_wealth
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_3
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_3_via_homogeneity
#print axioms Kreps.Aggregation.ConsumerChoice.HomogeneousOneInWealth
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_4_wealthJacobian
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_4
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_E_4_engel
#print axioms Kreps.Aggregation.ConsumerChoice.WeakAxiom
#print axioms Kreps.Aggregation.ConsumerChoice.ValuesInOrthant
#print axioms Kreps.Aggregation.ConsumerChoice.compensatedWealth
#print axioms Kreps.Aggregation.ConsumerChoice.CompensatedLawOfDemand
#print axioms Kreps.Aggregation.ConsumerChoice.compensatedWealth_pos
#print axioms Kreps.Aggregation.ConsumerChoice.weakAxiom_iff_compensated
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_F_1_i
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_F_1_ii
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_F_1
#print axioms Kreps.Aggregation.ConsumerChoice.own_price_compensated_law
#print axioms Kreps.Aggregation.ConsumerChoice.figure_2_F_4
#print axioms Kreps.Aggregation.ConsumerChoice.leontiefDemand
#print axioms Kreps.Aggregation.ConsumerChoice.leontiefDemand_walras
#print axioms Kreps.Aggregation.ConsumerChoice.leontiefDemand_homogeneous
#print axioms Kreps.Aggregation.ConsumerChoice.leontiefDemand_orthant
#print axioms Kreps.Aggregation.ConsumerChoice.leontiefDemand_weakAxiom
#print axioms Kreps.Aggregation.ConsumerChoice.own_price_strict_counterexample
#print axioms Kreps.Aggregation.ConsumerChoice.NegSemidef
#print axioms Kreps.Aggregation.ConsumerChoice.NegDef
#print axioms Kreps.Aggregation.ConsumerChoice.PosSemidefMWG
#print axioms Kreps.Aggregation.ConsumerChoice.PosDefMWG
#print axioms Kreps.Aggregation.ConsumerChoice.posSemidefMWG_iff_neg
#print axioms Kreps.Aggregation.ConsumerChoice.posDefMWG_iff_neg
#print axioms Kreps.Aggregation.ConsumerChoice.NegDef.negSemidef
#print axioms Kreps.Aggregation.ConsumerChoice.posSemidefMWG_iff_posSemidef
#print axioms Kreps.Aggregation.ConsumerChoice.posDefMWG_iff_posDef
#print axioms Kreps.Aggregation.ConsumerChoice.slutskyMatrix
#print axioms Kreps.Aggregation.ConsumerChoice.slutskyMatrix_eq
#print axioms Kreps.Aggregation.ConsumerChoice.slutskyMatrix_mulVec
#print axioms Kreps.Aggregation.ConsumerChoice.hasDerivAt_nonpos_of_right_le
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_F_2
#print axioms Kreps.Aggregation.ConsumerChoice.slutsky_diag_nonpos
#print axioms Kreps.Aggregation.ConsumerChoice.giffen_imp_inferior
#print axioms Kreps.Aggregation.ConsumerChoice.proposition_2_F_3
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_F_7
#print axioms Kreps.Aggregation.ConsumerChoice.slutsky_det_eq_zero
#print axioms Kreps.Aggregation.ConsumerChoice.slutsky_not_negDef
#print axioms Kreps.Aggregation.ConsumerChoice.symmetric_of_two_by_two
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_F_11
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_F_9b
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_F_8
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_F_5
#print axioms Kreps.Aggregation.ConsumerChoice.exercise_2_F_5_infinitesimal
#print axioms Kreps.Aggregation.ClassicalDemand.relations_isOpen_strictlyPositive
#print axioms Kreps.Aggregation.ClassicalDemand.relations_eventually_strictlyPositive
#print axioms Kreps.Aggregation.ClassicalDemand.convex_empConstraintSet
#print axioms Kreps.Aggregation.ClassicalDemand.shephard_lemma
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_G_1
#print axioms Kreps.Aggregation.ClassicalDemand.dualityDotLin
#print axioms Kreps.Aggregation.ClassicalDemand.dualityDotLin_apply
#print axioms Kreps.Aggregation.ClassicalDemand.eventually_hasFDerivAt_expenditure
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_G_2_i
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_G_2_ii
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_G_2_iii
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_G_2_iv
#print axioms Kreps.Aggregation.ClassicalDemand.every_good_has_substitute
#print axioms Kreps.Aggregation.ClassicalDemand.jacobian_slutsky_comp
#print axioms Kreps.Aggregation.ClassicalDemand.relations_indirectUtility_gt_zero
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_G_3
#print axioms Kreps.Aggregation.ClassicalDemand.slutsky_matrix_properties
#print axioms Kreps.Aggregation.ClassicalDemand.no_rationalization_of_asymmetric_slutsky
#print axioms Kreps.Aggregation.ClassicalDemand.hicks_le_slutsky_compensation
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_G_4
#print axioms Kreps.Aggregation.ClassicalDemand.royCounterexampleUtility
#print axioms Kreps.Aggregation.ClassicalDemand.relations_cube_strictMono
#print axioms Kreps.Aggregation.ClassicalDemand.royCounterexample_demand
#print axioms Kreps.Aggregation.ClassicalDemand.proposition_3_G_4_printed_counterexample
#print axioms Kreps.Aggregation.ClassicalDemand.exercise_3_G_1
#print axioms Kreps.Aggregation.Convexification.shapley_folkman
#print axioms Kreps.Aggregation.Convexification.perReplicaSet
#print axioms Kreps.Aggregation.Convexification.perReplicaSet_subset_convexHull
#print axioms Kreps.Aggregation.Convexification.convexHull_near_perReplica
#print axioms Kreps.Aggregation.Convexification.tendsto_hausdorffDist_perReplica
#print axioms Kreps.Aggregation.Convexification.sum_fin_ite_lt
#print axioms Kreps.Aggregation.Convexification.exists_nat_near
#print axioms Kreps.Aggregation.Convexification.twoPoint_mem_perReplica
#print axioms Kreps.Aggregation.Convexification.twoPoint_near
#print axioms Kreps.Aggregation.proposition_13_10_a
#print axioms Kreps.Aggregation.proposition_13_10_b
#print axioms Kreps.Aggregation.InnerRadiusBound
#print axioms Kreps.Aggregation.innerRadiusBound_zero_of_convex
#print axioms Kreps.Aggregation.proposition_13_10_c
#print axioms Kreps.Aggregation.corollary_13_11_sum
#print axioms Kreps.Aggregation.innerRadiusBound_smul
#print axioms Kreps.Aggregation.corollary_13_11_average
#print axioms Kreps.Aggregation.Production.NoFreeLunch
#print axioms Kreps.Aggregation.Production.InactionPossible
#print axioms Kreps.Aggregation.Production.FreeDisposal
#print axioms Kreps.Aggregation.Production.Irreversible
#print axioms Kreps.Aggregation.Production.NonincreasingReturns
#print axioms Kreps.Aggregation.Production.NondecreasingReturns
#print axioms Kreps.Aggregation.Production.ConstantReturns
#print axioms Kreps.Aggregation.Production.Additive
#print axioms Kreps.Aggregation.Production.IsConvexCone
#print axioms Kreps.Aggregation.Production.noFreeLunch_iff
#print axioms Kreps.Aggregation.Production.freeDisposal_iff
#print axioms Kreps.Aggregation.Production.inaction_of_nonincreasingReturns
#print axioms Kreps.Aggregation.Production.nonincreasingReturns_empty
#print axioms Kreps.Aggregation.Production.constantReturns_iff
#print axioms Kreps.Aggregation.Production.additive_nsmul
#print axioms Kreps.Aggregation.Production.nonincreasingReturns_of_convex
#print axioms Kreps.Aggregation.Production.isConvexCone_iff
#print axioms Kreps.Aggregation.Production.proposition_5_B_1
#print axioms Kreps.Aggregation.Production.extendVec
#print axioms Kreps.Aggregation.Production.extendVec_smul
#print axioms Kreps.Aggregation.Production.extendVec_add
#print axioms Kreps.Aggregation.Production.extendVec_inj
#print axioms Kreps.Aggregation.Production.proposition_5_B_2_general
#print axioms Kreps.Aggregation.Production.proposition_5_B_2
#print axioms Kreps.Aggregation.Production.example_5_B_1
#print axioms Kreps.Aggregation.Production.IsTransformationFunction
#print axioms Kreps.Aggregation.Production.partialAt
#print axioms Kreps.Aggregation.Production.MRT
#print axioms Kreps.Aggregation.Production.mrt_slope
#print axioms Kreps.Aggregation.Production.isTransformationFunction_halfPlane
#print axioms Kreps.Aggregation.Production.inputsOf
#print axioms Kreps.Aggregation.Production.singleOutputSet
#print axioms Kreps.Aggregation.Production.inputsOf_extendVec
#print axioms Kreps.Aggregation.Production.mem_singleOutputSet
#print axioms Kreps.Aggregation.Production.extendVec_inputsOf
#print axioms Kreps.Aggregation.Production.partialF
#print axioms Kreps.Aggregation.Production.MRTS
#print axioms Kreps.Aggregation.Production.exercise_5_B_2
#print axioms Kreps.Aggregation.Production.exercise_5_B_3
#print axioms Kreps.Aggregation.Production.exercise_5_B_1
#print axioms Kreps.Aggregation.Production.figure_5_B_8
#print axioms Kreps.Aggregation.Production.profitFn
#print axioms Kreps.Aggregation.Production.profit
#print axioms Kreps.Aggregation.Production.supply
#print axioms Kreps.Aggregation.Production.le_profitFn
#print axioms Kreps.Aggregation.Production.profitFn_le
#print axioms Kreps.Aggregation.Production.profitFn_eq_coe
#print axioms Kreps.Aggregation.Production.profitFn_eq_top
#print axioms Kreps.Aggregation.Production.profitFn_lt_top_iff
#print axioms Kreps.Aggregation.Production.profit_eq_of_mem_supply
#print axioms Kreps.Aggregation.Production.profitFn_eq_of_mem_supply
#print axioms Kreps.Aggregation.Production.mem_supply_iff
#print axioms Kreps.Aggregation.Production.profit_eq_neg_supportFn
#print axioms Kreps.Aggregation.Production.supply_eq_neg_supportArgmin
#print axioms Kreps.Aggregation.Production.bddAbove_iff_bddBelow_neg
#print axioms Kreps.Aggregation.Production.oneForOneTech
#print axioms Kreps.Aggregation.Production.example_5_C_profit_oneForOne
#print axioms Kreps.Aggregation.Production.exercise_5_C_1
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_i
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_ii
#print axioms Kreps.Aggregation.Production.exercise_5_C_2
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_ii_real
#print axioms Kreps.Aggregation.Production.nonneg_of_bdd_freeDisposal
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_iii_nonneg
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_iii
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_iii_counterexample
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_iv
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_v_convex
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_v_strict
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_vi
#print axioms Kreps.Aggregation.Production.hotellingCounterexampleSet
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_vi_nonconvex_counterexample
#print axioms Kreps.Aggregation.Production.law_of_supply
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_vii_psd
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_vii_euler
#print axioms Kreps.Aggregation.Production.proposition_5_C_1_vii
#print axioms Kreps.Aggregation.Production.aggSet
#print axioms Kreps.Aggregation.Production.aggSupply
#print axioms Kreps.Aggregation.Production.dotProduct_finset_sum
#print axioms Kreps.Aggregation.Production.proposition_5_E_1_ii
#print axioms Kreps.Aggregation.Production.proposition_5_E_1_i_real
#print axioms Kreps.Aggregation.Production.ereal_coe_sum
#print axioms Kreps.Aggregation.Production.ereal_sum_ne_bot
#print axioms Kreps.Aggregation.Production.ereal_sum_eq_top
#print axioms Kreps.Aggregation.Production.profitFn_ne_bot
#print axioms Kreps.Aggregation.Production.proposition_5_E_1_i
#print axioms Kreps.Aggregation.Production.aggregate_law_of_supply
#print axioms Kreps.Aggregation.Production.sum_symm_psd
#print axioms Kreps.Aggregation.Production.profit_fderiv_eq_of_mem_supply
#print axioms Kreps.Aggregation.Production.exercise_5_E_1
#print axioms Kreps.Aggregation.Production.aggSet_convex_freeDisposal
#print axioms Kreps.Aggregation.Production.exercise_5_E_3
#print axioms Kreps.Aggregation.Production.exercise_5_E_3_pos
#print axioms Kreps.Aggregation.Production.exercise_5_E_3_counterexample
#print axioms Kreps.Aggregation.proposition_13_1_a
#print axioms Kreps.Aggregation.proposition_13_1_b
#print axioms Kreps.Aggregation.proposition_13_1_attainment
#print axioms Kreps.Aggregation.FixedShareExample.priceA
#print axioms Kreps.Aggregation.FixedShareExample.priceB
#print axioms Kreps.Aggregation.FixedShareExample.firstA
#print axioms Kreps.Aggregation.FixedShareExample.firstB
#print axioms Kreps.Aggregation.FixedShareExample.secondA
#print axioms Kreps.Aggregation.FixedShareExample.secondB
#print axioms Kreps.Aggregation.FixedShareExample.aggregateA
#print axioms Kreps.Aggregation.FixedShareExample.aggregateB
#print axioms Kreps.Aggregation.FixedShareExample.firstUtility
#print axioms Kreps.Aggregation.FixedShareExample.secondUtility
#print axioms Kreps.Aggregation.FixedShareExample.individual_spending
#print axioms Kreps.Aggregation.FixedShareExample.aggregate_spending
#print axioms Kreps.Aggregation.FixedShareExample.firstUtility_continuous
#print axioms Kreps.Aggregation.FixedShareExample.secondUtility_continuous
#print axioms Kreps.Aggregation.FixedShareExample.affineTwo_concave
#print axioms Kreps.Aggregation.FixedShareExample.firstUtility_concave
#print axioms Kreps.Aggregation.FixedShareExample.secondUtility_concave
#print axioms Kreps.Aggregation.FixedShareExample.firstUtility_locallyNonsatiated
#print axioms Kreps.Aggregation.FixedShareExample.secondUtility_locallyNonsatiated
#print axioms Kreps.Aggregation.FixedShareExample.firstUtility_rationalizes
#print axioms Kreps.Aggregation.FixedShareExample.secondUtility_rationalizes
#print axioms Kreps.Aggregation.FixedShareExample.no_representative_utility
#print axioms Kreps.Aggregation.HomotheticCounterexample.utility
#print axioms Kreps.Aggregation.HomotheticCounterexample.utility_continuous
#print axioms Kreps.Aggregation.HomotheticCounterexample.utility_homogeneous
#print axioms Kreps.Aggregation.HomotheticCounterexample.preference_homothetic
#print axioms Kreps.Aggregation.HomotheticCounterexample.utility_locallyNonsatiated
#print axioms Kreps.Aggregation.HomotheticCounterexample.endpoint_choices
#print axioms Kreps.Aggregation.HomotheticCounterexample.aggregate_not_optimal
#print axioms Kreps.Aggregation.HomotheticCounterexample.exercise_13_1
#print axioms Kreps.Aggregation.innerRadius
#print axioms Kreps.Aggregation.InnerRadiusBound.mono
#print axioms Kreps.Aggregation.innerRadius_le_of_bound
#print axioms Kreps.Aggregation.innerRadiusBound_of_lt
#print axioms Kreps.Aggregation.innerRadiusBound_toReal_add
#print axioms Kreps.Aggregation.innerRadius_eq_zero_of_convex
#print axioms Kreps.Aggregation.innerRadiusBound_diam
#print axioms Kreps.Aggregation.innerRadius_lt_top_of_isBounded
#print axioms Kreps.Aggregation.innerRadiusBound_iff_of_finite
#print axioms Kreps.Aggregation.innerRadius_attained_of_finite
#print axioms Kreps.Aggregation.largestRadiusSum
#print axioms Kreps.Aggregation.sum_le_largestRadiusSum
#print axioms Kreps.Aggregation.largestRadiusSum_attained
#print axioms Kreps.Aggregation.innerRadius_minkowski_le
#print axioms Kreps.Aggregation.proposition_13_10_c_scalar
#print axioms Kreps.Aggregation.innerRadius_smul_le
#print axioms Kreps.Aggregation.innerRadius_smul
#print axioms Kreps.Aggregation.corollary_13_11_sum_scalar
#print axioms Kreps.Aggregation.corollary_13_11_average_scalar
#print axioms Kreps.Aggregation.corollary_13_11
#print axioms Kreps.Aggregation.orderEmbOfFin_index_le
#print axioms Kreps.Aggregation.sum_antitone_le_initial
#print axioms Kreps.Aggregation.largestRadiusSum_eq_initial
#print axioms Kreps.Aggregation.proposition_13_10_c_sorted
#print axioms Kreps.Aggregation.proposition_13_10_c_euclidean
#print axioms Kreps.Aggregation.corollary_13_11_euclidean
#print axioms Kreps.Aggregation.unitDiskExterior
#print axioms Kreps.Aggregation.exists_perpendicular_norm
#print axioms Kreps.Aggregation.mem_convexHull_exterior_closedBall
#print axioms Kreps.Aggregation.convexHull_unitDiskExterior
#print axioms Kreps.Aggregation.innerRadiusBound_unitDiskExterior_iff
#print axioms Kreps.Aggregation.innerRadius_unitDiskExterior
#print axioms Kreps.Aggregation.innerRadius_not_always_attained
#print axioms Kreps.Aggregation.twoPointTotal
#print axioms Kreps.Aggregation.twoPointTotal_injective
#print axioms Kreps.Aggregation.twoPoint_minkowski_eq_range
#print axioms Kreps.Aggregation.twoPoint_minkowski_ncard
#print axioms Kreps.Aggregation.example_100_consumers_101_points
#print axioms Kreps.Aggregation.example_100_consumers_perCapita
#print axioms Kreps.Aggregation.twoPoint_minkowski_not_convex
#print axioms Kreps.Aggregation.example_100_consumers_perCapita_not_convex
#print axioms Kreps.Aggregation.Consumer.HomotheticPreference
#print axioms Kreps.Aggregation.Consumer.scaleBundle_zero_scalar
#print axioms Kreps.Aggregation.Consumer.scaleBundle_mul
#print axioms Kreps.Aggregation.Consumer.scaleBundle_inv
#print axioms Kreps.Aggregation.Consumer.homothetic_scale_iff
#print axioms Kreps.Aggregation.Consumer.mem_budgetSet_scale_bundle_iff
#print axioms Kreps.Aggregation.Consumer.homothetic_choice_scale_pos
#print axioms Kreps.Aggregation.Consumer.homothetic_choice_scale_iff
#print axioms Kreps.Aggregation.Consumer.homothetic_choice_set_scale
#print axioms Kreps.Aggregation.Consumer.problem_3_10b
#print axioms Kreps.Aggregation.Consumer.homothetic_of_homogeneous
#print axioms Kreps.Aggregation.ambientDemand
#print axioms Kreps.Aggregation.convexMenu_image
#print axioms Kreps.Aggregation.marshallian_convex_of_preference
#print axioms Kreps.Aggregation.ambientDemand_convex
#print axioms Kreps.Aggregation.ambientDemand_zero
#print axioms Kreps.Aggregation.ambientDemand_income_scale
#print axioms Kreps.Aggregation.sum_smul_convex
#print axioms Kreps.Aggregation.proposition_13_2
#print axioms Kreps.Aggregation.EndowmentParameters
#print axioms Kreps.Aggregation.endowmentWealth
#print axioms Kreps.Aggregation.EndowmentDemand
#print axioms Kreps.Aggregation.EndowmentValue
#print axioms Kreps.Aggregation.continuous_endowmentParameters
#print axioms Kreps.Aggregation.sequentialUpper_comp
#print axioms Kreps.Aggregation.localCompactBound_comp
#print axioms Kreps.Aggregation.proposition_13_4_a
#print axioms Kreps.Aggregation.proposition_13_4_a_value
#print axioms Kreps.Aggregation.proposition_13_4_b_convex
#print axioms Kreps.Aggregation.proposition_13_4_b_unique
#print axioms Kreps.Aggregation.proposition_13_4_c
#print axioms Kreps.Aggregation.endowmentWealth_scale
#print axioms Kreps.Aggregation.proposition_13_4_d
#print axioms Kreps.Aggregation.proposition_13_4_e
#print axioms Kreps.Aggregation.sequentialUpper_pi
#print axioms Kreps.Aggregation.localCompactBound_pi
#print axioms Kreps.Aggregation.localCompactBound_image
#print axioms Kreps.Aggregation.sequentialUpper_image
#print axioms Kreps.Aggregation.sequentialUpper_parameterGraph
#print axioms Kreps.Aggregation.localCompactBound_parameterGraph
#print axioms Kreps.Aggregation.ExcessDemand
#print axioms Kreps.Aggregation.mem_excessDemand_iff
#print axioms Kreps.Aggregation.excessDemand_lower_bound
#print axioms Kreps.Aggregation.excessDemand_nonempty
#print axioms Kreps.Aggregation.excessDemand_attains_value
#print axioms Kreps.Aggregation.convexPreference_of_quasiConcave
#print axioms Kreps.Aggregation.excessDemand_convex
#print axioms Kreps.Aggregation.excessDemand_convex_of_quasiConcave
#print axioms Kreps.Aggregation.excessDemand_sequentialUpper
#print axioms Kreps.Aggregation.excessDemand_localCompactBound
#print axioms Kreps.Aggregation.excessDemand_homogeneous
#print axioms Kreps.Aggregation.excessDemand_walras
#print axioms Kreps.Aggregation.excessDemand_no_mutual_strict_affordability
#print axioms Kreps.Aggregation.AggregateExcessDemand
#print axioms Kreps.Aggregation.aggregateExcessDemand_image
#print axioms Kreps.Aggregation.proposition_13_6_continuity
#print axioms Kreps.Aggregation.proposition_13_6_homogeneous
#print axioms Kreps.Aggregation.proposition_13_6_walras
#print axioms Kreps.Aggregation.proposition_13_6_convex
#print axioms Kreps.Aggregation.strictlyQuasiConcave_of_preference
#print axioms Kreps.Aggregation.strictlyConvexPreference_of_quasiConcave
#print axioms Kreps.Aggregation.endowmentSelection
#print axioms Kreps.Aggregation.endowmentSelection_mem
#print axioms Kreps.Aggregation.endowmentDemand_singleton
#print axioms Kreps.Aggregation.endowmentSelection_continuous
#print axioms Kreps.Aggregation.excessFunction
#print axioms Kreps.Aggregation.excessFunction_mem
#print axioms Kreps.Aggregation.excessDemand_singleton
#print axioms Kreps.Aggregation.excessDemand_unique
#print axioms Kreps.Aggregation.corollary_13_7_individual_continuous
#print axioms Kreps.Aggregation.corollary_13_7_individual_homogeneous
#print axioms Kreps.Aggregation.corollary_13_7_individual_walras
#print axioms Kreps.Aggregation.aggregateExcessFunction
#print axioms Kreps.Aggregation.aggregateExcessFunction_mem
#print axioms Kreps.Aggregation.aggregateExcessDemand_singleton
#print axioms Kreps.Aggregation.corollary_13_7_aggregate_continuous
#print axioms Kreps.Aggregation.corollary_13_7_aggregate_homogeneous
#print axioms Kreps.Aggregation.corollary_13_7_aggregate_walras
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.utility
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.firstPrices
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.secondPrices
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.endowment
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.firstGood
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.utility_continuous
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.utility_locallyInsatiable
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.first_optimal
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.second_optimal
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.price_increase_raises_value
#print axioms Kreps.Aggregation.EndowmentPriceCounterexample.endowmentValue_not_antitone
#print axioms Kreps.Aggregation.DebreuPriceRegion
#print axioms Kreps.Aggregation.debreu_normalization_euclidean
#print axioms Kreps.Aggregation.debreuPriceRegion_compact
#print axioms Kreps.Aggregation.debreu_positive_coefficients
#print axioms Kreps.Aggregation.debreuComponent
#print axioms Kreps.Aggregation.debreu_component_continuous
#print axioms Kreps.Aggregation.problem_13_6a
#print axioms Kreps.Aggregation.problem_13_6b
#print axioms Kreps.Aggregation.unit_price_dot_lt_one
#print axioms Kreps.Aggregation.problem_13_6c
#print axioms Kreps.Aggregation.problem_13_6c_needs_distinct_prices
#print axioms Kreps.Aggregation.debreu_component_other_negative
#print axioms Kreps.Aggregation.debreu_component_own_positive
#print axioms Kreps.Aggregation.problem_13_6
#print axioms Kreps.Aggregation.fourPointGrid
#print axioms Kreps.Aggregation.fourPointGrid_hull_bounds
#print axioms Kreps.Aggregation.fourPointGrid_bracket
#print axioms Kreps.Aggregation.fourPointGrid_radius_bound
#print axioms Kreps.Aggregation.fourPointGrid_radius_lower
#print axioms Kreps.Aggregation.problem_13_7_line
#print axioms Kreps.Aggregation.fourPointSquare
#print axioms Kreps.Aggregation.fourPointGrid_nearest
#print axioms Kreps.Aggregation.complex_dist_sq
#print axioms Kreps.Aggregation.complex_dist_euclidean
#print axioms Kreps.Aggregation.triangle_mem_convexHull
#print axioms Kreps.Aggregation.square_corner_radius
#print axioms Kreps.Aggregation.fourPointSquare_hull_bounds
#print axioms Kreps.Aggregation.fourPointSquare_radius_bound
#print axioms Kreps.Aggregation.fourPointSquare_radius_lower
#print axioms Kreps.Aggregation.fourPointSquare_finite
#print axioms Kreps.Aggregation.problem_13_7_plane
#print axioms Kreps.Aggregation.weightedIncomeProduct
#print axioms Kreps.Aggregation.incomeProduct_factor
#print axioms Kreps.Aggregation.incomeProduct_optimum_positive
#print axioms Kreps.Aggregation.incomeShare_ratio_sum_le
#print axioms Kreps.Aggregation.incomeProduct_max
#print axioms Kreps.Aggregation.incomeProduct_unique
#print axioms Kreps.Aggregation.IncomeAllocations
#print axioms Kreps.Aggregation.incomeShares_feasible
#print axioms Kreps.Aggregation.zero_income_allocation
#print axioms Kreps.Aggregation.problem_13_4a
#print axioms Kreps.Aggregation.allocationBundles
#print axioms Kreps.Aggregation.aggregateBundle
#print axioms Kreps.Aggregation.allocationProduct
#print axioms Kreps.Aggregation.representativeUtility
#print axioms Kreps.Aggregation.allocation_expenditure_sum
#print axioms Kreps.Aggregation.allocation_expenditure_le
#print axioms Kreps.Aggregation.allocationBundles_nonempty
#print axioms Kreps.Aggregation.allocationBundles_compact
#print axioms Kreps.Aggregation.allocationProduct_continuous
#print axioms Kreps.Aggregation.representativeUtility_attained
#print axioms Kreps.Aggregation.allocationProduct_le_representative
#print axioms Kreps.Aggregation.problem_13_4b
#print axioms Kreps.Aggregation.homogeneous_utility_bound
#print axioms Kreps.Aggregation.unit_demand_utility_positive
#print axioms Kreps.Aggregation.homogeneous_demand_value
#print axioms Kreps.Aggregation.allocationProduct_bound
#print axioms Kreps.Aggregation.representativeUtility_bound
#print axioms Kreps.Aggregation.problem_13_4c
#print axioms Kreps.Aggregation.scaledAllocation_le_representative
#print axioms Kreps.Aggregation.proposition_13_3
#print axioms Kreps.Aggregation.problem_13_4b_correspondence
#print axioms Kreps.Aggregation.scaledAggregate_feasible
#print axioms Kreps.Aggregation.problem_13_4d
#print axioms Kreps.Aggregation.problem_13_4e
#print axioms Kreps.Aggregation.allocationProduct_scale
#print axioms Kreps.Aggregation.allocation_scale_feasible
#print axioms Kreps.Aggregation.representativeUtility_scale_pos
#print axioms Kreps.Aggregation.representativeUtility_homothetic
#print axioms Kreps.Aggregation.homogeneous_utility_zero
#print axioms Kreps.Aggregation.proposition_13_3_preferences
#print axioms Kreps.Aggregation.endowmentValue_mono_wealth
#print axioms Kreps.Aggregation.endowmentValue_monotone
#print axioms Kreps.Aggregation.endowmentValue_strict_wealth
#print axioms Kreps.Aggregation.endowmentValue_strictMono
#print axioms Kreps.Aggregation.mixPositivePrices
#print axioms Kreps.Aggregation.expenditure_mix_prices
#print axioms Kreps.Aggregation.mixed_endowment_budget_subset_union
#print axioms Kreps.Aggregation.endowmentValue_quasiconvex_prices
#print axioms Kreps.Aggregation.transfer_invariance_derivatives
#print axioms Kreps.Aggregation.affine_of_constant_derivative
#print axioms Kreps.Aggregation.two_consumer_affine
#print axioms Kreps.Aggregation.DistributionIndependent
#print axioms Kreps.Aggregation.sum_demand_update
#print axioms Kreps.Aggregation.sum_demand_two_updates
#print axioms Kreps.Aggregation.distribution_pair_transfer
#print axioms Kreps.Aggregation.distribution_independent_affine
#print axioms Kreps.Aggregation.affine_distribution_independent
#print axioms Kreps.Aggregation.distribution_independent_vector_affine
#print axioms Kreps.Aggregation.affine_walras_slope
#print axioms Kreps.Aggregation.affine_zero_limit_intercept
#print axioms Kreps.Aggregation.Consumer.NonmoneyPrices
#print axioms Kreps.Aggregation.Consumer.NonmoneyBundle
#print axioms Kreps.Aggregation.Consumer.expenditure_nonmoney_split
#print axioms Kreps.Aggregation.Consumer.NumeraireResidualBundle
#print axioms Kreps.Aggregation.Consumer.nonmoney_residualBundle
#print axioms Kreps.Aggregation.Consumer.residualBundle_expenditure
#print axioms Kreps.Aggregation.quasilinearUtility
#print axioms Kreps.Aggregation.nonmoneySurplus
#print axioms Kreps.Aggregation.quasilinear_budget_bound
#print axioms Kreps.Aggregation.residual_quasilinear_value
#print axioms Kreps.Aggregation.finite_surplus_target_optimal
#print axioms Kreps.Aggregation.finite_unique_surplus_target_demand
#print axioms Kreps.Aggregation.surplus_unique_of_strictConcave
#print axioms Kreps.Aggregation.strictly_concave_finite_target_demand
#print axioms Kreps.Aggregation.numeraireIncomeSlope
#print axioms Kreps.Aggregation.numeraireIntercept
#print axioms Kreps.Aggregation.residualBundle_affine
#print axioms Kreps.Aggregation.numeraireIncomeSlope_walras
#print axioms Kreps.Aggregation.quasilinear_demand_affine
#print axioms Kreps.Aggregation.quasilinear_aggregate_distribution_independent
#print axioms Kreps.Aggregation.QuasilinearThreshold.nonlinearUtility
#print axioms Kreps.Aggregation.QuasilinearThreshold.nonlinearUtility_hasDeriv
#print axioms Kreps.Aggregation.QuasilinearThreshold.nonlinearUtility_strictConcave
#print axioms Kreps.Aggregation.QuasilinearThreshold.nonlinearUtility_strictMono
#print axioms Kreps.Aggregation.QuasilinearThreshold.utility
#print axioms Kreps.Aggregation.QuasilinearThreshold.prices
#print axioms Kreps.Aggregation.QuasilinearThreshold.demand
#print axioms Kreps.Aggregation.QuasilinearThreshold.utility_continuous
#print axioms Kreps.Aggregation.QuasilinearThreshold.utility_locallyInsatiable
#print axioms Kreps.Aggregation.QuasilinearThreshold.price_ratios_bounded
#print axioms Kreps.Aggregation.QuasilinearThreshold.demand_optimal
#print axioms Kreps.Aggregation.QuasilinearThreshold.demand_unique
#print axioms Kreps.Aggregation.QuasilinearThreshold.no_finite_income_threshold
#print axioms Kreps.Aggregation.wealthScaleMap
#print axioms Kreps.Aggregation.wealthScaleMap_apply
#print axioms Kreps.Aggregation.shareAggregate
#print axioms Kreps.Aggregation.shareAggregateDerivative
#print axioms Kreps.Aggregation.shareAggregate_hasFDerivAt
#print axioms Kreps.Aggregation.shareAggregate_priceEffect
#print axioms Kreps.Aggregation.shareAggregate_wealthEffect
#print axioms Kreps.Aggregation.common_income_slutsky_sum
#print axioms Kreps.Aggregation.matrix_sum_negSemidef
#print axioms Kreps.Aggregation.shareAggregate_walras_at
#print axioms Kreps.Aggregation.shareAggregate_homogeneous_at
#print axioms Kreps.Aggregation.shareAggregate_nonnegative_at
#print axioms Kreps.Aggregation.affine_wealth_derivative
#print axioms Kreps.Aggregation.matrix_sum_symmetric
#print axioms Kreps.Aggregation.problem_13_2a_substitution
#print axioms Kreps.Aggregation.shareAggregate_contDiffOn
#print axioms Kreps.Aggregation.demandSlutsky
#print axioms Kreps.Aggregation.problem_13_2a
#print axioms Kreps.Aggregation.shareAggregate_affine
#print axioms Kreps.Aggregation.affine_aggregate_same_total
#print axioms Kreps.Aggregation.problem_13_2a_local
#print axioms Kreps.Aggregation.roy_from_actual_indirect
#print axioms Kreps.Aggregation.gormanValueDerivative
#print axioms Kreps.Aggregation.gormanValue_hasFDerivAt
#print axioms Kreps.Aggregation.gorman_demand_affine
#print axioms Kreps.Aggregation.gorman_income_coefficient_pos
#print axioms Kreps.Aggregation.problem_13_2b
#print axioms Kreps.Aggregation.FigureGeometry.polynomial
#print axioms Kreps.Aggregation.FigureGeometry.frontier
#print axioms Kreps.Aggregation.FigureGeometry.polynomial_derivative
#print axioms Kreps.Aggregation.FigureGeometry.polynomial_monotone
#print axioms Kreps.Aggregation.FigureGeometry.frontier_continuous
#print axioms Kreps.Aggregation.FigureGeometry.frontier_monotone
#print axioms Kreps.Aggregation.FigureGeometry.frontier_values
#print axioms Kreps.Aggregation.FigureGeometry.frontier_profit_bound
#print axioms Kreps.Aggregation.FigureGeometry.frontier_profit_equality
#print axioms Kreps.Aggregation.FigureGeometry.utility
#print axioms Kreps.Aggregation.FigureGeometry.utility_continuous
#print axioms Kreps.Aggregation.FigureGeometry.utility_monotone
#print axioms Kreps.Aggregation.FigureGeometry.utility_locallyNonsatiated
#print axioms Kreps.Aggregation.FigureGeometry.utility_budget_bound
#print axioms Kreps.Aggregation.FigureGeometry.consumer_endpoints
#print axioms Kreps.Aggregation.FigureGeometry.consumer_demand
#print axioms Kreps.Aggregation.FigureGeometry.consumer_demand_not_convex
#print axioms Kreps.Aggregation.FigureGeometry.technology
#print axioms Kreps.Aggregation.FigureGeometry.technology_closed
#print axioms Kreps.Aggregation.FigureGeometry.technology_inaction
#print axioms Kreps.Aggregation.FigureGeometry.technology_freeDisposal
#print axioms Kreps.Aggregation.FigureGeometry.technology_noFreeLunch
#print axioms Kreps.Aggregation.FigureGeometry.production_profit_bound
#print axioms Kreps.Aggregation.FigureGeometry.producer_endpoints
#print axioms Kreps.Aggregation.FigureGeometry.producer_supply
#print axioms Kreps.Aggregation.FigureGeometry.producer_supply_not_convex
#print axioms Kreps.Aggregation.FigureGeometry.technology_not_convex
#print axioms Kreps.Aggregation.FigureGeometry.utility_not_quasiconcave
#print axioms Kreps.Aggregation.FigureGeometry.frontier_derivative
#print axioms Kreps.Aggregation.FigureGeometry.common_tangencies
#print axioms Kreps.Aggregation.FigureGeometry.indifference_curve
#print axioms Kreps.Aggregation.FigureGeometry.actual_hundred_consumer_count
#print axioms Kreps.Aggregation.FigureGeometry.actual_hundred_firm_count
#print axioms Kreps.Aggregation.FigureGeometry.actual_hundred_consumer_grid
#print axioms Kreps.Aggregation.FigureGeometry.equalPrices
#print axioms Kreps.Aggregation.FigureGeometry.endowment
#print axioms Kreps.Aggregation.FigureGeometry.endowment_demand_iff
#print axioms Kreps.Aggregation.FigureGeometry.consumer_excess_demand
#print axioms Kreps.Aggregation.FigureGeometry.consumer_excess_demand_not_convex
