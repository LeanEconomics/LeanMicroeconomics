import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import MWGPrincipalAgent.Screen
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import MWGMechanismDesign.LinearBIC
import Mathlib.Analysis.Calculus.Monotone
import MWGMechanismDesign.TypeDensity
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Output choice: maximising a strictly concave surplus over nonnegative outputs

Laffont and Martimort, Section 2.2.1 (p. 40) and the first-order conditions (2.4), (2.5), (2.26),
(2.28) of Chapter 2. This module is the reusable calculus of the book: every output of the book is a
maximiser over `q ≥ 0` of a function `W` with a strictly decreasing derivative.

* `ConcaveFn W W'`: `W` is continuous on `[0, ∞)`, has derivative `W'` at every `q > 0`, and `W'` is
  strictly decreasing on `(0, ∞)`. Nothing is required of the derivative at `0`, so the Inada
  condition `W'(0) = +∞` is allowed.
* `OutputMax W q`: `q ≥ 0` maximises `W` over `[0, ∞)`.
* `ConcaveFn.exists_max`: a maximiser exists as soon as `W'` is negative somewhere;
  `ConcaveFn.max_unique`: it is unique; `ConcaveFn.max_iff_foc`: a positive output is the maximiser
  iff `W' q = 0`; `ConcaveFn.max_pos_iff`: the maximiser is positive iff `W' a > 0` for some
  `a > 0`; `ConcaveFn.max_lt_max`: comparison of two problems.
* `SurplusFn S S'`: the book's surplus function, `S(0) = 0`, `S' > 0`, `S'' < 0`
  (weakened to `S'` strictly decreasing).
* `SurplusFn.output_*`: the same facts for `S(q) - c q`, that is, for the condition `S'(q) = c`:
  existence, uniqueness, corner solutions, monotonicity and continuity in `c`.
* `Inada S'`: `S'(q) → +∞` as `q ↓ 0`; `InadaTop S'`: `S'(q) → 0` as `q → ∞`.
* Instances: `sqrtSurplus` (`S = 2√q`, Inada) and `satSurplus` (`S = 100 q / (1 + q)`,
  `S'(0) = 100`).
-/

namespace Incentives.RentExtraction

/-- `W` is continuous on `[0, ∞)` and differentiable on `(0, ∞)` with a strictly decreasing
derivative `W'`. -/
structure ConcaveFn (W W' : ℝ → ℝ) : Prop where
  cont : ContinuousOn W (Set.Ici 0)
  deriv : ∀ q, 0 < q → HasDerivAt W (W' q) q
  anti : StrictAntiOn W' (Set.Ioi 0)

/-- `q` maximises `W` over nonnegative outputs. -/
def OutputMax (W : ℝ → ℝ) (q : ℝ) : Prop := 0 ≤ q ∧ ∀ x, 0 ≤ x → W x ≤ W q

namespace ConcaveFn

variable {W W' V V' : ℝ → ℝ}

/-- A function with a strictly decreasing derivative is strictly concave. -/
theorem strictConcaveOn (h : ConcaveFn W W') : StrictConcaveOn ℝ (Set.Ici 0) W := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) h.cont ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(h.deriv x hx).deriv, (h.deriv y hy).deriv]
  exact h.anti hx hy hxy

/-- `W` lies strictly below its tangent at `q > 0`. -/
theorem lt_tangent (h : ConcaveFn W W') {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hne : x ≠ q) :
    W x < W q + W' q * (x - q) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope W W' hlt
      (h.cont.mono fun y hy => hx.trans hy.1) (fun y hy => h.deriv y (lt_of_le_of_lt hx hy.1))
    have hc0 : 0 < c := lt_of_le_of_lt hx hc.1
    have := h.anti hc0 hq hc.2
    rw [hce, lt_div_iff₀ (by linarith)] at this
    linarith
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope W W' hgt
      (h.cont.mono fun y hy => hq.le.trans hy.1) (fun y hy => h.deriv y (hq.trans hy.1))
    have := h.anti hq (hq.trans hc.1) hc.1
    rw [hce, div_lt_iff₀ (by linarith)] at this
    linarith

/-- `W` lies weakly below its tangent at `q > 0`. -/
theorem le_tangent (h : ConcaveFn W W') {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    W x ≤ W q + W' q * (x - q) := by
  rcases eq_or_ne x q with rfl | hne
  · simp
  · exact (h.lt_tangent hq hx hne).le

/-- The maximiser over `q ≥ 0` is unique. -/
theorem max_unique (h : ConcaveFn W W') {x y : ℝ} (hx : OutputMax W x) (hy : OutputMax W y) :
    x = y := by
  by_contra hne
  have hmid := h.strictConcaveOn.2 (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hy.1) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have h1 := hx.2 (1 / 2 * x + 1 / 2 * y) (by linarith [hx.1, hy.1])
  have h2 := hy.2 x hx.1
  linarith

/-- Any other output does strictly worse than the maximiser. -/
theorem max_strict (h : ConcaveFn W W') {q x : ℝ} (hq : OutputMax W q) (hx : 0 ≤ x)
    (hne : x ≠ q) : W x < W q := by
  refine lt_of_le_of_ne (hq.2 x hx) fun heq => hne ?_
  exact h.max_unique ⟨hx, fun y hy => (hq.2 y hy).trans heq.ge⟩ hq

/-- The first-order condition is sufficient. -/
theorem max_of_foc (h : ConcaveFn W W') {q : ℝ} (hq : 0 < q) (hd : W' q = 0) : OutputMax W q :=
  ⟨hq.le, fun x hx => by simpa [hd] using h.le_tangent hq hx⟩

/-- The first-order condition is necessary at a positive maximiser. -/
theorem foc_of_max (h : ConcaveFn W W') {q : ℝ} (hq : 0 < q) (hm : OutputMax W q) : W' q = 0 :=
  IsLocalMax.hasDerivAt_eq_zero
    (Filter.mem_of_superset (Ici_mem_nhds hq) fun y hy => hm.2 y hy) (h.deriv q hq)

/-- A positive output maximises `W` iff it satisfies the first-order condition `W'(q) = 0`. -/
theorem max_iff_foc (h : ConcaveFn W W') {q : ℝ} (hq : 0 < q) : OutputMax W q ↔ W' q = 0 :=
  ⟨h.foc_of_max hq, h.max_of_foc hq⟩

/-- `W' < 0` to the right of the maximiser. -/
theorem deriv_neg_of_gt (h : ConcaveFn W W') {q x : ℝ} (hm : OutputMax W q) (hx : q < x) :
    W' x < 0 := by
  have hx0 : 0 < x := lt_of_le_of_lt hm.1 hx
  have h1 := h.lt_tangent hx0 hm.1 hx.ne
  have h2 := hm.2 x hx0.le
  by_contra hc
  rw [not_lt] at hc
  nlinarith

/-- `W' > 0` to the left of the maximiser. -/
theorem deriv_pos_of_lt (h : ConcaveFn W W') {q x : ℝ} (hm : OutputMax W q) (h0 : 0 < x)
    (hx : x < q) : 0 < W' x := by
  have h1 := h.lt_tangent h0 hm.1 hx.ne'
  have h2 := hm.2 x h0.le
  by_contra hc
  rw [not_lt] at hc
  nlinarith

/-- An output with `W' > 0` lies strictly to the left of the maximiser. -/
theorem lt_max_of_deriv_pos (h : ConcaveFn W W') {q x : ℝ} (hm : OutputMax W q) (h0 : 0 < x)
    (hd : 0 < W' x) : x < q := by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with hlt | rfl
  · exact lt_asymm hd (h.deriv_neg_of_gt hm hlt)
  · exact hd.ne' (h.foc_of_max h0 hm)

/-- An output with `W' < 0` lies strictly to the right of the maximiser. -/
theorem max_lt_of_deriv_neg (h : ConcaveFn W W') {q x : ℝ} (hm : OutputMax W q) (h0 : 0 < x)
    (hd : W' x < 0) : q < x := by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with hlt | rfl
  · exact lt_asymm hd (h.deriv_pos_of_lt hm h0 hlt)
  · exact hd.ne (h.foc_of_max h0 hm)

/-- `W` is strictly decreasing to the right of its maximiser. -/
theorem lt_of_max_lt (h : ConcaveFn W W') {q x y : ℝ} (hm : OutputMax W q) (hx : q ≤ x)
    (hxy : x < y) : W y < W x := by
  rcases hx.lt_or_eq with hlt | rfl
  · have hx0 : 0 < x := lt_of_le_of_lt hm.1 hlt
    have := h.lt_tangent hx0 (hx0.trans hxy).le hxy.ne'
    nlinarith [h.deriv_neg_of_gt hm hlt]
  · exact h.max_strict hm (hm.1.trans hxy.le) hxy.ne'

/-- `W` is strictly increasing to the left of its maximiser. -/
theorem lt_of_lt_max (h : ConcaveFn W W') {q x y : ℝ} (hm : OutputMax W q) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ q) : W x < W y := by
  rcases hy.lt_or_eq with hlt | rfl
  · have hy0 : 0 < y := lt_of_le_of_lt hx hxy
    have := h.lt_tangent hy0 hx hxy.ne
    nlinarith [h.deriv_pos_of_lt hm hy0 hlt]
  · exact h.max_strict hm hx hxy.ne

/-- **Existence**: if the derivative is negative somewhere, a maximiser over `q ≥ 0` exists. No
Inada condition is needed: the maximiser may be `0`. -/
theorem exists_max (h : ConcaveFn W W') (hb : ∃ b, 0 < b ∧ W' b < 0) : ∃ q, OutputMax W q := by
  obtain ⟨b, hb0, hbd⟩ := hb
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hb0.le)
    (h.cont.mono fun y hy => hy.1)
  refine ⟨q, hq.1, fun x hx => ?_⟩
  rcases le_or_gt x b with hxb | hxb
  · exact hmax ⟨hx, hxb⟩
  · have h1 := h.lt_tangent hb0 hx hxb.ne'
    have h2 : W b ≤ W q := hmax ⟨hb0.le, le_rfl⟩
    nlinarith

/-- Existence and uniqueness of the maximiser. -/
theorem existsUnique_max (h : ConcaveFn W W') (hb : ∃ b, 0 < b ∧ W' b < 0) :
    ∃! q, OutputMax W q := by
  obtain ⟨q, hq⟩ := h.exists_max hb
  exact ⟨q, hq, fun y hy => h.max_unique hy hq⟩

/-- The maximiser is positive iff the derivative is positive somewhere. -/
theorem max_pos_iff (h : ConcaveFn W W') {q : ℝ} (hm : OutputMax W q) :
    0 < q ↔ ∃ a, 0 < a ∧ 0 < W' a := by
  constructor
  · intro hq
    exact ⟨q / 2, by linarith, h.deriv_pos_of_lt hm (by linarith) (by linarith)⟩
  · rintro ⟨a, ha, hd⟩
    exact ha.trans (h.lt_max_of_deriv_pos hm ha hd)

/-- The maximiser is `0` iff the derivative is nowhere positive. -/
theorem max_zero_iff (h : ConcaveFn W W') {q : ℝ} (hm : OutputMax W q) :
    q = 0 ↔ ∀ a, 0 < a → W' a ≤ 0 := by
  constructor
  · intro hq a ha
    by_contra hc
    exact absurd ((h.max_pos_iff hm).2 ⟨a, ha, not_le.1 hc⟩) (by rw [hq]; exact lt_irrefl 0)
  · intro hd
    by_contra hne
    obtain ⟨a, ha, hda⟩ := (h.max_pos_iff hm).1 (lt_of_le_of_ne hm.1 (Ne.symm hne))
    exact absurd (hd a ha) (not_le.2 hda)

/-- A solution of the first-order condition exists when the derivative changes sign. -/
theorem exists_foc (h : ConcaveFn W W') (ha : ∃ a, 0 < a ∧ 0 < W' a)
    (hb : ∃ b, 0 < b ∧ W' b < 0) : ∃ q, 0 < q ∧ W' q = 0 := by
  obtain ⟨q, hq⟩ := h.exists_max hb
  have hq0 := (h.max_pos_iff hq).2 ha
  exact ⟨q, hq0, h.foc_of_max hq0 hq⟩

/-- **Comparison of two problems**: if `V' < W'` at the positive maximiser of `V`, then the
maximiser of `W` is strictly larger. -/
theorem max_lt_max (h : ConcaveFn W W') {q x : ℝ} (hq : OutputMax W q)
    (hx0 : 0 < x) (hd : 0 < W' x) : x < q :=
  h.lt_max_of_deriv_pos hq hx0 hd

/-- Adding a function with a weakly decreasing derivative preserves the class. -/
theorem add_anti (h : ConcaveFn W W') (hc : ContinuousOn V (Set.Ici 0))
    (hd : ∀ q, 0 < q → HasDerivAt V (V' q) q) (ha : AntitoneOn V' (Set.Ioi 0)) :
    ConcaveFn (fun q => W q + V q) (fun q => W' q + V' q) :=
  ⟨h.cont.add hc, fun q hq => (h.deriv q hq).add (hd q hq),
    fun _ hx _ hy hxy => add_lt_add_of_lt_of_le (h.anti hx hy hxy) (ha hx hy hxy.le)⟩

/-- Subtracting a function with a weakly increasing derivative (a convex cost) preserves the
class. -/
theorem sub_mono (h : ConcaveFn W W') (hc : ContinuousOn V (Set.Ici 0))
    (hd : ∀ q, 0 < q → HasDerivAt V (V' q) q) (ha : MonotoneOn V' (Set.Ioi 0)) :
    ConcaveFn (fun q => W q - V q) (fun q => W' q - V' q) :=
  ⟨h.cont.sub hc, fun q hq => (h.deriv q hq).sub (hd q hq),
    fun x hx y hy hxy => by
      have h1 := h.anti hx hy hxy
      have h2 := ha hx hy hxy.le
      linarith⟩

/-- Subtracting a linear cost preserves the class. -/
theorem sub_linear (h : ConcaveFn W W') (c : ℝ) :
    ConcaveFn (fun q => W q - c * q) (fun q => W' q - c) :=
  h.sub_mono (V := fun q => c * q) (V' := fun _ => c) (by fun_prop)
    (fun q _ => by simpa using (hasDerivAt_id q).const_mul c) (fun _ _ _ _ _ => le_rfl)

/-- Scaling by a positive number preserves the class. -/
theorem const_mul (h : ConcaveFn W W') {k : ℝ} (hk : 0 < k) :
    ConcaveFn (fun q => k * W q) (fun q => k * W' q) :=
  ⟨h.cont.const_smul k, fun q hq => (h.deriv q hq).const_mul k,
    fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (h.anti hx hy hxy) hk⟩

end ConcaveFn

/-- Scaling the objective by a positive number does not change the maximisers. -/
theorem outputMax_const_mul_iff {W : ℝ → ℝ} {k q : ℝ} (hk : 0 < k) :
    OutputMax (fun x => k * W x) q ↔ OutputMax W q :=
  and_congr_right fun _ => forall₂_congr fun _ _ => mul_le_mul_iff_right₀ hk

/-- **Section 2.2.1** (Laffont-Martimort, p. 40). The principal's surplus function: `S(0) = 0`,
`S' > 0`, and `S'` strictly decreasing (implied by the book's `S'' < 0`). `S` is only required to be
differentiable at positive outputs, so that `S'(0) = +∞` is allowed. -/
structure SurplusFn (S S' : ℝ → ℝ) : Prop where
  zero : S 0 = 0
  cont : ContinuousOn S (Set.Ici 0)
  deriv : ∀ q, 0 < q → HasDerivAt S (S' q) q
  pos : ∀ q, 0 < q → 0 < S' q
  anti : StrictAntiOn S' (Set.Ioi 0)

/-- The Inada condition `S'(0) = +∞` (Laffont-Martimort, p. 54). -/
def Inada (S' : ℝ → ℝ) : Prop := Filter.Tendsto S' (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop

/-- The Inada condition at infinity, `S'(q) → 0`. It makes every positive marginal cost
attainable; the book does not state any condition of this kind. -/
def InadaTop (S' : ℝ → ℝ) : Prop := Filter.Tendsto S' Filter.atTop (nhds 0)

/-- Under the Inada condition `S'` exceeds every number somewhere on `(0, ∞)`. -/
theorem Inada.exists_gt {S' : ℝ → ℝ} (h : Inada S') (c : ℝ) : ∃ a, 0 < a ∧ c < S' a := by
  obtain ⟨a, ha, ha0⟩ := ((h.eventually (Filter.eventually_gt_atTop c)).and
    self_mem_nhdsWithin).exists
  exact ⟨a, ha0, ha⟩

/-- Under the Inada condition at infinity `S'` falls below every positive number. -/
theorem InadaTop.exists_lt {S' : ℝ → ℝ} (h : InadaTop S') {c : ℝ} (hc : 0 < c) :
    ∃ b, 0 < b ∧ S' b < c := by
  obtain ⟨b, hb, hb0⟩ := ((h.eventually (gt_mem_nhds hc)).and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨b, hb0, hb⟩

namespace SurplusFn

variable {S S' : ℝ → ℝ}

/-- The surplus function belongs to the class `ConcaveFn`. -/
theorem concaveFn (h : SurplusFn S S') : ConcaveFn S S' := ⟨h.cont, h.deriv, h.anti⟩

/-- The social value `S(q) - c q` belongs to the class `ConcaveFn`. -/
theorem net (h : SurplusFn S S') (c : ℝ) :
    ConcaveFn (fun q => S q - c * q) (fun q => S' q - c) := h.concaveFn.sub_linear c

/-- `S` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn (h : SurplusFn S S') : StrictMonoOn S (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.cont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(h.deriv x hx).deriv]; exact h.pos x hx

/-- `S(q) > 0` for `q > 0`. -/
theorem value_pos (h : SurplusFn S S') {q : ℝ} (hq : 0 < q) : 0 < S q := by
  have := h.strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq
  rwa [h.zero] at this

/-- **p. 54** (Laffont-Martimort). `S(q) - S'(q) q > 0` for every `q > 0`. -/
theorem sub_deriv_mul_pos (h : SurplusFn S S') {q : ℝ} (hq : 0 < q) : 0 < S q - S' q * q := by
  have := h.concaveFn.lt_tangent hq le_rfl hq.ne
  rw [h.zero] at this
  linarith

/-- **p. 54** (Laffont-Martimort). `S(q) - S'(q) q` is strictly increasing in `q > 0`. -/
theorem sub_deriv_mul_strictMonoOn (h : SurplusFn S S') :
    StrictMonoOn (fun q => S q - S' q * q) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have h1 := h.concaveFn.lt_tangent hy hx0.le hxy.ne
  have h2 := h.anti hx hy hxy
  simp only
  nlinarith

/-- A positive output maximises `S(q) - c q` iff `S'(q) = c`. -/
theorem output_iff_foc (h : SurplusFn S S') {c q : ℝ} (hq : 0 < q) :
    OutputMax (fun x => S x - c * x) q ↔ S' q = c := by
  rw [(h.net c).max_iff_foc hq, sub_eq_zero]

/-- Existence and uniqueness of the output for marginal cost `c`, provided `S'` falls below `c`
somewhere. The output may be `0`. -/
theorem output_existsUnique (h : SurplusFn S S') {c : ℝ} (hb : ∃ b, 0 < b ∧ S' b < c) :
    ∃! q, OutputMax (fun x => S x - c * x) q :=
  (h.net c).existsUnique_max (hb.imp fun _ hx => ⟨hx.1, sub_neg.2 hx.2⟩)

/-- The output for marginal cost `c` is positive iff `S'` exceeds `c` somewhere. -/
theorem output_pos_iff (h : SurplusFn S S') {c q : ℝ} (hq : OutputMax (fun x => S x - c * x) q) :
    0 < q ↔ ∃ a, 0 < a ∧ c < S' a := by
  rw [(h.net c).max_pos_iff hq]
  simp only [sub_pos]

/-- The equation `S'(q) = c` has a solution when `S'` takes values on both sides of `c`. -/
theorem exists_foc (h : SurplusFn S S') {c : ℝ} (ha : ∃ a, 0 < a ∧ c < S' a)
    (hb : ∃ b, 0 < b ∧ S' b < c) : ∃ q, 0 < q ∧ S' q = c := by
  obtain ⟨q, hq, hd⟩ := (h.net c).exists_foc (ha.imp fun _ hx => ⟨hx.1, sub_pos.2 hx.2⟩)
    (hb.imp fun _ hx => ⟨hx.1, sub_neg.2 hx.2⟩)
  exact ⟨q, hq, sub_eq_zero.1 hd⟩

/-- Outputs weakly decrease with the marginal cost. -/
theorem output_anti (h : SurplusFn S S') {c d q x : ℝ} (hcd : c ≤ d)
    (hq : OutputMax (fun x => S x - c * x) q) (hx : OutputMax (fun x => S x - d * x) x) :
    x ≤ q := by
  rcases hcd.lt_or_eq with hlt | rfl
  · have h1 := hq.2 x hx.1
    have h2 := hx.2 q hq.1
    simp only at h1 h2
    by_contra hc
    nlinarith [not_le.1 hc]
  · exact ((h.net c).max_unique hx hq).le

/-- A positive output strictly decreases with the marginal cost. -/
theorem output_strictAnti (h : SurplusFn S S') {c d q x : ℝ} (hcd : c < d)
    (hq : OutputMax (fun x => S x - c * x) q) (hx : OutputMax (fun x => S x - d * x) x)
    (hq0 : 0 < q) : x < q := by
  refine lt_of_le_of_ne (h.output_anti hcd.le hq hx) ?_
  rintro rfl
  have h1 := (h.output_iff_foc hq0).1 hq
  have h2 := (h.output_iff_foc hq0).1 hx
  linarith

/-- Solutions of `S'(q) = c` strictly decrease with `c`. -/
theorem foc_strictAnti (h : SurplusFn S S') {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hlt : S' q < S' x) : x < q := by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h1 | h1
  · exact lt_asymm hlt (h.anti hq hx h1)
  · exact hlt.ne (by rw [h1])

/-- **Continuity of the output in the marginal cost**, corner solutions included. -/
theorem output_tendsto (h : SurplusFn S S') {ι : Type*} {l : Filter ι} {c : ι → ℝ} {c0 q0 : ℝ}
    {q : ι → ℝ} (hc : Filter.Tendsto c l (nhds c0))
    (hq : ∀ᶠ i in l, OutputMax (fun x => S x - c i * x) (q i))
    (hq0 : OutputMax (fun x => S x - c0 * x) q0) : Filter.Tendsto q l (nhds q0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [hq] with i hi using lt_of_lt_of_le ha0 hi.1
    · have hm0 : 0 < (a + q0) / 2 := by linarith
      have hd := (h.net c0).deriv_pos_of_lt hq0 hm0 (by linarith)
      filter_upwards [hq, hc.eventually (gt_mem_nhds (sub_pos.1 hd))] with i hi hci
      have := (h.net (c i)).lt_max_of_deriv_pos hi hm0 (sub_pos.2 hci)
      linarith
  · intro a ha
    have hm0 : 0 < (a + q0) / 2 := by linarith [hq0.1]
    have hd := (h.net c0).deriv_neg_of_gt hq0 (x := (a + q0) / 2) (by linarith)
    filter_upwards [hq, hc.eventually (lt_mem_nhds (sub_neg.1 hd))] with i hi hci
    have := (h.net (c i)).max_lt_of_deriv_neg hi hm0 (sub_neg.2 hci)
    linarith

/-- As the marginal cost goes to infinity, output goes to zero. -/
theorem output_tendsto_zero (h : SurplusFn S S') {ι : Type*} {l : Filter ι} {c q : ι → ℝ}
    (hc : Filter.Tendsto c l Filter.atTop)
    (hq : ∀ᶠ i in l, OutputMax (fun x => S x - c i * x) (q i)) :
    Filter.Tendsto q l (nhds 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [hq] with i hi using lt_of_lt_of_le ha hi.1
  · intro a ha
    filter_upwards [hq, hc.eventually (Filter.eventually_gt_atTop (S' a))] with i hi hci
    exact (h.net (c i)).max_lt_of_deriv_neg hi ha (sub_neg.2 hci)

end SurplusFn

open Classical in
/-- The output for marginal cost `c`: the maximiser of `S(q) - c q` over `q ≥ 0` (and `0` if there
is none). When positive it is the solution of `S'(q) = c`. -/
noncomputable def output (S : ℝ → ℝ) (c : ℝ) : ℝ :=
  if h : ∃ q, OutputMax (fun x => S x - c * x) q then h.choose else 0

namespace SurplusFn

variable {S S' : ℝ → ℝ}

/-- `output S c` maximises `S(q) - c q` when `S'` falls below `c`. -/
theorem output_spec (h : SurplusFn S S') {c : ℝ} (hb : ∃ b, 0 < b ∧ S' b < c) :
    OutputMax (fun x => S x - c * x) (output S c) := by
  have hex := (h.output_existsUnique hb).exists
  rw [output, dite_eq_left hex]
  exact hex.choose_spec

/-- A maximiser of `S(q) - c q` equals `output S c`. -/
theorem output_eq (h : SurplusFn S S') {c q : ℝ} (hq : OutputMax (fun x => S x - c * x) q) :
    output S c = q := by
  have hex : ∃ q, OutputMax (fun x => S x - c * x) q := ⟨q, hq⟩
  refine (h.net c).max_unique ?_ hq
  rw [output, dite_eq_left hex]
  exact hex.choose_spec

/-- A positive solution of `S'(q) = c` equals `output S c`. -/
theorem output_eq_of_foc (h : SurplusFn S S') {c q : ℝ} (hq : 0 < q) (hd : S' q = c) :
    output S c = q := h.output_eq ((h.output_iff_foc hq).2 hd)

end SurplusFn

/-- The surplus `S(q) = 2√q` with `S'(q) = 1/√q` satisfies all standing assumptions, the Inada
condition at `0` and the one at infinity. -/
theorem sqrtSurplus : SurplusFn (fun q => 2 * √q) (fun q => 1 / √q) ∧
    Inada (fun q => 1 / √q) ∧ InadaTop (fun q => 1 / √q) := by
  refine ⟨⟨by simp, by fun_prop, fun q hq => ?_, fun q hq => ?_, fun x hx y hy hxy => ?_⟩, ?_, ?_⟩
  · have := (Real.hasDerivAt_sqrt hq.ne').const_mul 2
    convert this using 1
    have := (Real.sqrt_pos.2 hq).ne'
    field_simp
  · exact one_div_pos.2 (Real.sqrt_pos.2 hq)
  · exact one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hx) (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)
  · simp only [one_div]
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Filter.Tendsto Real.sqrt (nhds 0) (nhds (√0)) := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using Real.sqrt_pos.2 hx
  · simp only [one_div]
    exact Real.tendsto_sqrt_atTop.inv_tendsto_atTop

/-- For `S(q) = 2√q` the output solving `S'(q) = c` is `1/c²`. -/
theorem sqrtSurplus_output {c : ℝ} (hc : 0 < c) :
    0 < 1 / c ^ 2 ∧ (fun q => 1 / √q) (1 / c ^ 2) = c := by
  refine ⟨by positivity, ?_⟩
  simp only [one_div, Real.sqrt_inv, Real.sqrt_sq hc.le, inv_inv]

/-- The surplus `S(q) = 100 q/(1 + q)` with `S'(q) = 100/(1 + q)²` satisfies the standing
assumptions; `S'(0) = 100` is finite, so the Inada condition fails. -/
theorem satSurplus : SurplusFn (fun q => 100 * q / (1 + q)) (fun q => 100 / (1 + q) ^ 2) := by
  refine ⟨by simp, ?_, fun q hq => ?_, fun q hq => by positivity, fun x hx y hy hxy => ?_⟩
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have : (0 : ℝ) ≤ x := hx
    positivity
  · have h1 : HasDerivAt (fun q : ℝ => 100 * q) 100 q := by
      simpa using (hasDerivAt_id q).const_mul (100 : ℝ)
    have h2 : HasDerivAt (fun q : ℝ => 1 + q) 1 q := by
      simpa using (hasDerivAt_id q).const_add (1 : ℝ)
    convert h1.div h2 (by positivity) using 1
    ring
  · have hx0 : (0 : ℝ) < x := hx
    have : (1 + x) ^ 2 < (1 + y) ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) this

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two-type incentive program in rents and outputs

Laffont and Martimort, Sections 2.4-2.7 (pp. 44-54), in a form that every two-type screening
problem of the book reuses. There are two types: `e` (efficient, probability `ν`) and `i`
(inefficient, probability `1 - ν`). In the procurement model these are the book's `θ̲` and `θ̄`
(written `θL < θH` in this project); in the pricing applications of Section 2.16 the efficient type
is the high-valuation buyer.

A program is given by the set `X` of possible outputs (any type `Q`: numbers, vectors, lotteries),
the social surplus functions `We`, `Wi` of the two types, and `Φ(q)`, the extra utility that type
`e` gets over type `i` from any contract with output `q` (`Φ(q) = Δθ q` in the basic model). A
contract is written in rents and outputs, `(Ue, qe, Ui, qi)`.

* `Program.IC`, `Program.Feasible`: the incentive constraints (2.20), (2.21), and incentive
  feasibility for an arbitrary participation condition `A` on the two rents; `exPost`, `exAnte` are
  the conditions of the book.
* `IsBest F J K`: `K` satisfies `F` and maximises `J` among everything that satisfies `F`.
  `Program.IsOptimal A K` is optimality among **all** incentive-feasible contracts.
* `Program.implementable_iff`: outputs are implementable iff `Φ(qi) ≤ Φ(qe)` ((2.15), (2.59)).
* `Program.optimal_outside_iff`: with reservation utilities `ue`, `ui` that may depend on the
  type, the optimal contracts are exactly those with the minimal rents `max ue (ui + Φ(qi))`,
  `max ui (ue - Φ(qe))` whose outputs maximise the resulting reduced objective over implementable
  pairs. No assumption on the functions is used.
* `Program.optimal_common_iff`: if the inefficient type's participation constraint is the relevant
  one, the rents are `Ui = ui`, `Ue = ui + Φ(qi)` ((2.24), (2.25)).
* `Program.pair_max_iff`, `Program.optimal_iff`: under private values (`We = Wi + k Φ`), the pair
  constraint is automatically satisfied: the optimal contracts are exactly those in which `qe`
  maximises `We`, `qi` maximises the virtual surplus `(1 - ν) Wi - ν Φ`, `Ui = ui` and
  `Ue = ui + Φ(qi)`. This is the general form of Propositions 2.1 and 2.3, for any output space and
  without a single-crossing or concavity assumption.
* `Program.optimal_exAnte_iff`: the same with the ex ante participation constraint (2.60).
* `Menu`: contracts in transfers, and the change of variables `Menu.toRent`.
-/

namespace Incentives.RentExtraction

/-- `K` satisfies the constraint `F` and maximises `J` among all elements that satisfy `F`. -/
def IsBest {α : Type*} (F : α → Prop) (J : α → ℝ) (K : α) : Prop := F K ∧ ∀ K', F K' → J K' ≤ J K

/-- The data of a two-type screening program over outputs of type `Q`: possible outputs `X`, the
social surplus `We`, `Wi` with the efficient and the inefficient type, the utility difference `Φ`
between the types, and the probability `ν` of the efficient type. -/
structure Program (Q : Type*) where
  X : Set Q
  We : Q → ℝ
  Wi : Q → ℝ
  Φ : Q → ℝ
  ν : ℝ

/-- A menu of contracts in information rents and outputs, `{(Ue, qe), (Ui, qi)}`. -/
structure RentContract (Q : Type*) where
  Ue : ℝ
  qe : Q
  Ui : ℝ
  qi : Q

/-- A menu of contracts in transfers and outputs, `{(te, qe), (ti, qi)}`. -/
structure Menu (Q : Type*) where
  te : ℝ
  qe : Q
  ti : ℝ
  qi : Q

/-- The ex post (interim) participation constraints with reservation utilities `ue`, `ui`. -/
def exPost (ue ui : ℝ) : ℝ → ℝ → Prop := fun Ue Ui => ue ≤ Ue ∧ ui ≤ Ui

/-- The ex ante participation constraint of a risk-neutral agent, (2.60). -/
def exAnte (ν u0 : ℝ) : ℝ → ℝ → Prop := fun Ue Ui => u0 ≤ ν * Ue + (1 - ν) * Ui

namespace Program

variable {Q : Type*} (P : Program Q)

/-- The principal's expected payoff (2.19): expected social surplus minus the expected rent. -/
def payoff (K : RentContract Q) : ℝ :=
  P.ν * (P.We K.qe - K.Ue) + (1 - P.ν) * (P.Wi K.qi - K.Ui)

/-- The incentive constraints (2.20) and (2.21) in rents and outputs. -/
def IC (K : RentContract Q) : Prop := K.Ui + P.Φ K.qi ≤ K.Ue ∧ K.Ue - P.Φ K.qe ≤ K.Ui

/-- Incentive feasibility for a participation condition `A` on the pair of rents. -/
def Feasible (A : ℝ → ℝ → Prop) (K : RentContract Q) : Prop :=
  (K.qe ∈ P.X ∧ K.qi ∈ P.X) ∧ P.IC K ∧ A K.Ue K.Ui

/-- An optimal contract: it maximises the principal's payoff among all incentive-feasible
contracts. -/
def IsOptimal (A : ℝ → ℝ → Prop) (K : RentContract Q) : Prop := IsBest (P.Feasible A) P.payoff K

/-- The virtual surplus of the inefficient type's output, `(1 - ν) Wi(q) - w Φ(q)`, when a unit of
the efficient type's rent has weight `w` (`w = ν` in the book). -/
def virtualWith (w : ℝ) (q : Q) : ℝ := (1 - P.ν) * P.Wi q - w * P.Φ q

/-- The virtual surplus `(1 - ν) Wi(q) - ν Φ(q)` of the reduced program (P'), p. 50. -/
def virtual (q : Q) : ℝ := P.virtualWith P.ν q

/-- `q ∈ X` maximises `J` over the possible outputs. -/
def ArgMax (J : Q → ℝ) (q : Q) : Prop := q ∈ P.X ∧ ∀ x ∈ P.X, J x ≤ J q

/-- The output pair `(x, y)` maximises `J` over the implementable pairs `Φ(y) ≤ Φ(x)`. -/
def PairMax (J : Q → Q → ℝ) (x y : Q) : Prop :=
  (x ∈ P.X ∧ y ∈ P.X ∧ P.Φ y ≤ P.Φ x) ∧
    ∀ x' ∈ P.X, ∀ y' ∈ P.X, P.Φ y' ≤ P.Φ x' → J x' y' ≤ J x y

/-- Private values: the surplus with the efficient type is the surplus with the inefficient type
plus `k Φ` for a constant `k ≥ 0`. In the book `k = 1`: the gross surplus does not depend on the
type, and `Φ` is the cost difference. (`k ≠ 1` occurs when rents have a weight, Section 2.16.1.) -/
def PrivateValues (k : ℝ) : Prop := 0 ≤ k ∧ ∀ q ∈ P.X, P.We q = P.Wi q + k * P.Φ q

variable {P}

/-- Adding the incentive constraints: `Φ(qi) ≤ Φ(qe)`, the general form of (2.15) and (2.59). -/
theorem IC.monotone {K : RentContract Q} (h : P.IC K) : P.Φ K.qi ≤ P.Φ K.qe := by
  obtain ⟨h1, h2⟩ := h; linarith

/-- Outputs are implementable, that is, part of some incentive-compatible contract, iff
`Φ(qi) ≤ Φ(qe)`. -/
theorem implementable_iff {x y : Q} : (∃ Ue Ui, P.IC ⟨Ue, x, Ui, y⟩) ↔ P.Φ y ≤ P.Φ x := by
  constructor
  · rintro ⟨Ue, Ui, h⟩; exact h.monotone
  · intro h; exact ⟨P.Φ y, 0, by simp, by simpa using h⟩

/-- The smallest rents that satisfy incentive compatibility and reservation utilities `ue`, `ui`,
given implementable outputs. -/
theorem minRent {ue ui : ℝ} {K : RentContract Q} (h : P.Feasible (exPost ue ui) K) :
    max ue (ui + P.Φ K.qi) ≤ K.Ue ∧ max ui (ue - P.Φ K.qe) ≤ K.Ui := by
  obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨max_le h3 (by linarith), max_le h4 (by linarith)⟩

/-- The smallest rents of `minRent` are themselves incentive feasible. -/
theorem minRent_feasible {ue ui : ℝ} {x y : Q} (hx : x ∈ P.X) (hy : y ∈ P.X)
    (hxy : P.Φ y ≤ P.Φ x) :
    P.Feasible (exPost ue ui) ⟨max ue (ui + P.Φ y), x, max ui (ue - P.Φ x), y⟩ := by
  refine ⟨⟨hx, hy⟩, ⟨?_, ?_⟩, le_max_left _ _, le_max_left _ _⟩
  · simp only
    rcases le_total ui (ue - P.Φ x) with h | h
    · rw [max_eq_right h]; exact le_trans (by linarith) (le_max_left _ _)
    · rw [max_eq_left h]; exact le_max_right _ _
  · simp only
    rcases le_total ue (ui + P.Φ y) with h | h
    · rw [max_eq_right h]; exact le_trans (by linarith) (le_max_left _ _)
    · rw [max_eq_left h]; exact le_max_right _ _

/-- The reduced objective over outputs when reservation utilities `ue`, `ui` may depend on the
type. -/
def reduced (P : Program Q) (ue ui : ℝ) (x y : Q) : ℝ :=
  P.ν * (P.We x - max ue (ui + P.Φ y)) + (1 - P.ν) * (P.Wi y - max ui (ue - P.Φ x))

/-- **The two-type program with type-dependent reservation utilities.** A contract is optimal among
all incentive-feasible contracts iff its rents are the minimal ones and its outputs maximise the
reduced objective over the implementable pairs. No regularity of the functions is needed. -/
theorem optimal_outside_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {ue ui : ℝ} {K : RentContract Q} :
    P.IsOptimal (exPost ue ui) K ↔ P.PairMax (P.reduced ue ui) K.qe K.qi ∧
      K.Ue = max ue (ui + P.Φ K.qi) ∧ K.Ui = max ui (ue - P.Φ K.qe) := by
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨m1, m2⟩ := minRent hf
    have hown := hmax _ (minRent_feasible (ue := ue) (ui := ui) hf.1.1 hf.1.2 hf.2.1.monotone)
    simp only [payoff] at hown
    have hUe : K.Ue = max ue (ui + P.Φ K.qi) := by
      refine le_antisymm ?_ m1
      by_contra hc
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) h0,
        mul_le_mul_of_nonneg_left m2 (sub_pos.2 h1).le]
    have hUi : K.Ui = max ui (ue - P.Φ K.qe) := by
      refine le_antisymm ?_ m2
      by_contra hc
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) (sub_pos.2 h1),
        mul_le_mul_of_nonneg_left m1 h0.le]
    refine ⟨⟨⟨hf.1.1, hf.1.2, hf.2.1.monotone⟩, fun x hx y hy hxy => ?_⟩, hUe, hUi⟩
    have := hmax _ (minRent_feasible (ue := ue) (ui := ui) hx hy hxy)
    simp only [payoff] at this
    rw [hUe, hUi] at this
    exact this
  · rintro ⟨⟨⟨hx, hy, hxy⟩, hmax⟩, hUe, hUi⟩
    obtain ⟨Ue, x, Ui, y⟩ := K
    simp only at hx hy hxy hUe hUi hmax
    subst hUe; subst hUi
    refine ⟨minRent_feasible hx hy hxy, fun K' hK' => ?_⟩
    obtain ⟨m1, m2⟩ := minRent hK'
    have h3 := hmax _ hK'.1.1 _ hK'.1.2 hK'.2.1.monotone
    simp only [reduced, payoff] at h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_left m2 (sub_pos.2 h1).le, mul_le_mul_of_nonneg_left m1 h0.le]

/-- **The relevant constraints** ((2.24), (2.25); p. 50). If the efficient type's reservation
utility never exceeds what he gets by mimicking (`ue ≤ ui + Φ(q)` on `X`; with equal reservation
utilities this is `Φ ≥ 0`), a contract is optimal iff `Ui = ui`, `Ue = ui + Φ(qi)`, and the outputs
maximise `ν We(qe) + [(1 - ν) Wi(qi) - ν Φ(qi)]` over the implementable pairs. Private values are
not assumed. -/
theorem optimal_common_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {ue ui : ℝ}
    (hdom : ∀ q ∈ P.X, ue ≤ ui + P.Φ q) {K : RentContract Q} :
    P.IsOptimal (exPost ue ui) K ↔
      P.PairMax (fun x y => P.ν * P.We x + P.virtual y) K.qe K.qi ∧
        K.Ue = ui + P.Φ K.qi ∧ K.Ui = ui := by
  have hred : ∀ x ∈ P.X, ∀ y ∈ P.X, P.reduced ue ui x y = P.ν * P.We x + P.virtual y - ui := by
    intro x hx y hy
    unfold reduced virtual virtualWith
    rw [max_eq_right (hdom y hy), max_eq_left (by linarith [hdom x hx])]
    ring
  rw [optimal_outside_iff h0 h1]
  constructor
  · rintro ⟨⟨⟨hx, hy, hxy⟩, hmax⟩, hUe, hUi⟩
    rw [max_eq_right (hdom _ hy)] at hUe
    rw [max_eq_left (by linarith [hdom _ hx])] at hUi
    refine ⟨⟨⟨hx, hy, hxy⟩, fun x' hx' y' hy' h => ?_⟩, hUe, hUi⟩
    have := hmax x' hx' y' hy' h
    rw [hred _ hx' _ hy', hred _ hx _ hy] at this
    linarith
  · rintro ⟨⟨⟨hx, hy, hxy⟩, hmax⟩, hUe, hUi⟩
    rw [max_eq_right (hdom _ hy), max_eq_left (by linarith [hdom _ hx])]
    refine ⟨⟨⟨hx, hy, hxy⟩, fun x' hx' y' hy' h => ?_⟩, hUe, hUi⟩
    rw [hred _ hx' _ hy', hred _ hx _ hy]
    linarith [hmax x' hx' y' hy' h]

/-- **The neglected incentive constraint is automatic under private values** (pp. 51, 60, 64). If
`x` maximises the surplus with the efficient type and `y` the virtual surplus of the inefficient
type's output, then `Φ(y) ≤ Φ(x)`. This is a revealed-preference argument: it needs neither
single crossing nor concavity, and holds for any output space. -/
theorem argMax_implementable (h1 : P.ν < 1) {k w : ℝ} (hpv : P.PrivateValues k) (hw : 0 ≤ w)
    (hkw : 0 < k + w) {x y : Q} (hx : P.ArgMax P.We x) (hy : P.ArgMax (P.virtualWith w) y) :
    P.Φ y ≤ P.Φ x := by
  have a1 := hx.2 y hy.1
  have a2 := hy.2 x hx.1
  rw [hpv.2 y hy.1, hpv.2 x hx.1] at a1
  unfold virtualWith at a2
  by_contra hc
  have hν : 0 < 1 - P.ν := sub_pos.2 h1
  have hc' : 0 < P.Φ y - P.Φ x := sub_pos.2 (not_le.1 hc)
  have b1 := mul_le_mul_of_nonneg_left a1 hν.le
  have b2 : 0 < (k * (1 - P.ν) + w) * (P.Φ y - P.Φ x) := by
    refine mul_pos ?_ hc'
    rcases hpv.1.lt_or_eq with hk | hk
    · have := mul_pos hk hν; linarith
    · rw [← hk] at hkw ⊢; linarith
  nlinarith

/-- **Separation of the reduced program under private values.** A pair maximises
`ν We(x) + [(1 - ν) Wi(y) - w Φ(y)]` over the implementable pairs iff `x` maximises `We` and `y`
maximises `(1 - ν) Wi - w Φ`, each over all of `X`. -/
theorem pair_max_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {k w : ℝ} (hpv : P.PrivateValues k)
    (hw : 0 ≤ w) (hkw : 0 < k + w) {a b : Q} :
    P.PairMax (fun x y => P.ν * P.We x + P.virtualWith w y) a b ↔
      P.ArgMax P.We a ∧ P.ArgMax (P.virtualWith w) b := by
  have hν : 0 < 1 - P.ν := sub_pos.2 h1
  constructor
  · rintro ⟨⟨ha, hb, hab⟩, hmax⟩
    have hA : P.ArgMax P.We a := by
      refine ⟨ha, fun x hx => ?_⟩
      by_contra hc
      rw [not_le] at hc
      rcases le_or_gt (P.Φ b) (P.Φ x) with hle | hlt
      · have := hmax x hx b hb hle
        nlinarith [mul_lt_mul_of_pos_left hc h0]
      · have h2 := hmax b hb b hb le_rfl
        have h3 : P.We b ≤ P.We a := by
          by_contra h4
          nlinarith [mul_lt_mul_of_pos_left (not_le.1 h4) h0]
        have h5 := hmax a ha x hx (hlt.le.trans hab)
        have h6 : P.We b < P.We x := h3.trans_lt hc
        rw [hpv.2 b hb, hpv.2 x hx] at h6
        unfold virtualWith at h5
        have h7 : P.Wi b < P.Wi x := by nlinarith [mul_nonneg hpv.1 (sub_pos.2 hlt).le]
        nlinarith [mul_lt_mul_of_pos_left h7 hν, mul_nonneg hw (sub_pos.2 hlt).le]
    refine ⟨hA, hb, fun y hy => ?_⟩
    by_contra hc
    rw [not_le] at hc
    rcases le_or_gt (P.Φ y) (P.Φ a) with hle | hlt
    · have := hmax a ha y hy hle
      simp only at this; linarith
    · have h2 := hmax a ha a ha le_rfl
      have h3 := hA.2 y hy
      rw [hpv.2 y hy, hpv.2 a ha] at h3
      have h4 : P.Wi y ≤ P.Wi a := by nlinarith [mul_nonneg hpv.1 (sub_pos.2 hlt).le]
      unfold virtualWith at hc h2
      nlinarith [mul_le_mul_of_nonneg_left h4 hν.le, mul_nonneg hw (sub_pos.2 hlt).le]
  · rintro ⟨hA, hB⟩
    refine ⟨⟨hA.1, hB.1, argMax_implementable h1 hpv hw hkw hA hB⟩, fun x hx y hy _ => ?_⟩
    have := mul_le_mul_of_nonneg_left (hA.2 x hx) h0.le
    have := hB.2 y hy
    simp only; linarith

/-- **The optimal two-type contract** (general form of Propositions 2.1 and 2.3). Under private
values, and when the inefficient type's participation constraint is the relevant one, a contract is
optimal among all incentive-feasible contracts iff

* the efficient type's output maximises his surplus (no distortion),
* the inefficient type's output maximises the virtual surplus `(1 - ν) Wi - ν Φ`,
* the inefficient type gets his reservation utility and the efficient type the rent `Φ(qi)` on
  top of it.

Existence and uniqueness reduce to those of the two unconstrained maximisers. -/
theorem optimal_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {k ue ui : ℝ} (hpv : P.PrivateValues k)
    (hdom : ∀ q ∈ P.X, ue ≤ ui + P.Φ q) {K : RentContract Q} :
    P.IsOptimal (exPost ue ui) K ↔ P.ArgMax P.We K.qe ∧ P.ArgMax P.virtual K.qi ∧
      K.Ue = ui + P.Φ K.qi ∧ K.Ui = ui := by
  rw [optimal_common_iff h0 h1 hdom]
  have := pair_max_iff (P := P) h0 h1 hpv h0.le (by linarith [hpv.1]) (a := K.qe) (b := K.qi)
  unfold virtual
  rw [this, and_assoc]

/-- With an ex ante participation constraint and a risk-neutral agent, a contract is optimal iff it
is incentive compatible, leaves the agent exactly his ex ante reservation utility, and its outputs
maximise the expected surplus over the implementable pairs. Private values are not assumed. -/
theorem optimal_exAnte_pair_iff {u0 : ℝ} {K : RentContract Q} :
    P.IsOptimal (exAnte P.ν u0) K ↔
      P.PairMax (fun x y => P.ν * P.We x + (1 - P.ν) * P.Wi y) K.qe K.qi ∧ P.IC K ∧
        P.ν * K.Ue + (1 - P.ν) * K.Ui = u0 := by
  have hcand : ∀ x ∈ P.X, ∀ y ∈ P.X, P.Φ y ≤ P.Φ x → P.Feasible (exAnte P.ν u0)
      ⟨u0 + (1 - P.ν) * P.Φ y, x, u0 - P.ν * P.Φ y, y⟩ := by
    intro x hx y hy hxy
    refine ⟨⟨hx, hy⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · simp only [exAnte]; linarith
  constructor
  · rintro ⟨hf, hmax⟩
    have hprice : P.ν * K.Ue + (1 - P.ν) * K.Ui = u0 := by
      have h := hmax _ (hcand _ hf.1.1 _ hf.1.2 hf.2.1.monotone)
      have h2 := hf.2.2
      simp only [payoff, exAnte] at h h2
      linarith
    refine ⟨⟨⟨hf.1.1, hf.1.2, hf.2.1.monotone⟩, fun x hx y hy hxy => ?_⟩, hf.2.1, hprice⟩
    have h := hmax _ (hcand x hx y hy hxy)
    simp only [payoff] at h ⊢
    linarith
  · rintro ⟨⟨⟨hx, hy, hxy⟩, hmax⟩, hic, hprice⟩
    refine ⟨⟨⟨hx, hy⟩, hic, hprice.ge⟩, fun K' hK' => ?_⟩
    have h := hmax _ hK'.1.1 _ hK'.1.2 hK'.2.1.monotone
    have h2 := hK'.2.2
    simp only [payoff, exAnte] at h h2 ⊢
    linarith

/-- **Ex ante contracting with a risk-neutral agent** (Section 2.12.1), general form. Under private
values the optimal contracts are exactly the incentive-compatible ones with first-best outputs that
leave the agent his ex ante reservation utility. -/
theorem optimal_exAnte_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {k u0 : ℝ} (hpv : P.PrivateValues k)
    (hk : 0 < k) {K : RentContract Q} :
    P.IsOptimal (exAnte P.ν u0) K ↔ P.ArgMax P.We K.qe ∧ P.ArgMax P.Wi K.qi ∧ P.IC K ∧
      P.ν * K.Ue + (1 - P.ν) * K.Ui = u0 := by
  have hv : ∀ q, P.ArgMax (P.virtualWith 0) q ↔ P.ArgMax P.Wi q := by
    intro q
    refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
    simp only [virtualWith, zero_mul, sub_zero]
    exact mul_le_mul_iff_right₀ (sub_pos.2 h1)
  have h := pair_max_iff (P := P) h0 h1 hpv le_rfl (by linarith) (a := K.qe) (b := K.qi)
  rw [hv] at h
  simp only [virtualWith, zero_mul, sub_zero] at h
  rw [optimal_exAnte_pair_iff, h, and_assoc]

/-- The principal's value of an optimal contract under private values and reservation utility
`ui`. -/
theorem payoff_of_optimal (h0 : 0 < P.ν) (h1 : P.ν < 1) {k ue ui : ℝ} (hpv : P.PrivateValues k)
    (hdom : ∀ q ∈ P.X, ue ≤ ui + P.Φ q) {K : RentContract Q} (hK : P.IsOptimal (exPost ue ui) K) :
    P.payoff K = P.ν * P.We K.qe + P.virtual K.qi - ui := by
  obtain ⟨-, -, hUe, hUi⟩ := (optimal_iff h0 h1 hpv hdom).1 hK
  unfold payoff virtual virtualWith
  rw [hUe, hUi]; ring

end Program

namespace Menu

variable {Q : Type*}

/-- **Change of variables** (p. 48): the menu in rents and outputs, for cost functions `Ce`, `Ci`
of the two types: `Ue = te - Ce(qe)`, `Ui = ti - Ci(qi)`. -/
def toRent (Ce Ci : Q → ℝ) (M : Menu Q) : RentContract Q :=
  ⟨M.te - Ce M.qe, M.qe, M.ti - Ci M.qi, M.qi⟩

/-- The inverse change of variables. -/
def ofRent (Ce Ci : Q → ℝ) (K : RentContract Q) : Menu Q :=
  ⟨K.Ue + Ce K.qe, K.qe, K.Ui + Ci K.qi, K.qi⟩

@[simp] theorem toRent_ofRent (Ce Ci : Q → ℝ) (K : RentContract Q) :
    (ofRent Ce Ci K).toRent Ce Ci = K := by
  obtain ⟨a, b, c, d⟩ := K; simp [toRent, ofRent]

@[simp] theorem ofRent_toRent (Ce Ci : Q → ℝ) (M : Menu Q) :
    ofRent Ce Ci (M.toRent Ce Ci) = M := by
  obtain ⟨a, b, c, d⟩ := M; simp [toRent, ofRent]

/-- Incentive compatibility in transfers: each type weakly prefers his own contract. -/
def IncentiveCompatible (Ce Ci : Q → ℝ) (M : Menu Q) : Prop :=
  M.ti - Ce M.qi ≤ M.te - Ce M.qe ∧ M.te - Ci M.qe ≤ M.ti - Ci M.qi

/-- The principal's expected payoff `ν (Se(qe) - te) + (1 - ν)(Si(qi) - ti)`. -/
def payoff (Se Si : Q → ℝ) (ν : ℝ) (M : Menu Q) : ℝ :=
  ν * (Se M.qe - M.te) + (1 - ν) * (Si M.qi - M.ti)

/-- The program in rents and outputs of a model with gross surplus `Se`, `Si` and costs `Ce`,
`Ci`. -/
def program (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) : Program Q :=
  ⟨X, fun q => Se q - Ce q, fun q => Si q - Ci q, fun q => Ci q - Ce q, ν⟩

/-- The incentive constraints in transfers are (2.20), (2.21) in rents. -/
theorem incentiveCompatible_iff (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (M : Menu Q) :
    M.IncentiveCompatible Ce Ci ↔ (program X Se Si Ce Ci ν).IC (M.toRent Ce Ci) := by
  unfold IncentiveCompatible Program.IC toRent program
  simp only
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The payoff in transfers is the payoff (2.19) in rents. -/
theorem payoff_eq (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (M : Menu Q) :
    M.payoff Se Si ν = (program X Se Si Ce Ci ν).payoff (M.toRent Ce Ci) := by
  unfold payoff Program.payoff toRent program
  simp only
  ring

/-- Incentive feasibility of a menu in transfers, for a participation condition `A` on the two
utility levels. -/
def Feasible (X : Set Q) (Ce Ci : Q → ℝ) (A : ℝ → ℝ → Prop) (M : Menu Q) : Prop :=
  (M.qe ∈ X ∧ M.qi ∈ X) ∧ M.IncentiveCompatible Ce Ci ∧ A (M.te - Ce M.qe) (M.ti - Ci M.qi)

/-- Optimality of a menu among all incentive-feasible menus. -/
def IsOptimal (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (A : ℝ → ℝ → Prop) (M : Menu Q) : Prop :=
  IsBest (Feasible X Ce Ci A) (payoff Se Si ν) M

/-- The change of variables preserves incentive feasibility. -/
theorem feasible_iff (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (A : ℝ → ℝ → Prop) (M : Menu Q) :
    M.Feasible X Ce Ci A ↔ (program X Se Si Ce Ci ν).Feasible A (M.toRent Ce Ci) := by
  unfold Feasible Program.Feasible
  rw [incentiveCompatible_iff X Se Si Ce Ci ν]
  rfl

/-- **The change of variables is without loss** (p. 48): a menu in transfers is optimal iff the
corresponding contract in rents and outputs is. -/
theorem isOptimal_iff (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (A : ℝ → ℝ → Prop) (M : Menu Q) :
    M.IsOptimal X Se Si Ce Ci ν A ↔
      (program X Se Si Ce Ci ν).IsOptimal A (M.toRent Ce Ci) := by
  unfold IsOptimal Program.IsOptimal IsBest
  rw [← feasible_iff]
  refine and_congr_right fun _ => ⟨fun h K hK => ?_, fun h M' hM' => ?_⟩
  · have hf : (ofRent Ce Ci K).Feasible X Ce Ci A := by
      rw [feasible_iff X Se Si Ce Ci ν, toRent_ofRent]; exact hK
    have := h _ hf
    rwa [payoff_eq X Se Si Ce Ci, payoff_eq X Se Si Ce Ci, toRent_ofRent] at this
  · rw [payoff_eq X Se Si Ce Ci, payoff_eq X Se Si Ce Ci]
    exact h _ ((feasible_iff X Se Si Ce Ci ν A M').1 hM')

end Menu

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The basic model: first best, incentive feasibility, information rents

Laffont and Martimort, Sections 2.2-2.6 (pp. 40-49).

Notation of the whole project: the efficient type's marginal cost (the book's underlined `θ`) is
`θL`, the inefficient type's (the book's `θ` with a bar) is `θH`, `θL < θH`, and `ν` is the
probability of `θL`. In menus the efficient type's variables carry the suffix `e` and the
inefficient type's the suffix `i` (`TwoTypeProgram`).

* `BasicModel`: the data and assumptions of Section 2.2, with the implicit assumption that the
  efficient first-best output exists (`S'` falls below `θL` somewhere) made explicit. Corner
  solutions at `0` are allowed everywhere. Instances: `sqrtModel`, `satModel`.
* `BasicModel.qL`, `qH`, `qSB`: the outputs maximising `S(q) - c q` for `c = θL`, `θH` and the
  virtual cost `cV = θH + ν/(1 - ν) Δθ`.
* First best: `equation_2_4`, `equation_2_5`, `claim_2_firstBest_order`, `claim_2_W_order`,
  `claim_2_transfer_order` (the remark on p. 44).
* Incentive feasibility: `definition_2_1`, `definition_2_2`, pooling and shut-down contracts
  (`claim_2_pooling`, `equation_2_13_14`), monotonicity (`equation_2_15`).
* Rents: `equation_2_16_17`, `equation_2_18`, `equation_2_19`, `equation_2_20_23`.
-/

namespace Incentives.RentExtraction

/-- **Section 2.2** (Laffont-Martimort, pp. 40-42). The basic model: surplus function `S`
(`S(0) = 0`, `S' > 0`, `S'` strictly decreasing), marginal costs `0 < θL < θH`, and probability
`ν ∈ (0, 1)` of the efficient type. `attain` is the assumption, implicit in (2.4), that the
efficient type's marginal cost is attained by `S'`: `S'` falls below `θL` somewhere. -/
structure BasicModel where
  S : ℝ → ℝ
  S' : ℝ → ℝ
  θL : ℝ
  θH : ℝ
  ν : ℝ
  surplus : SurplusFn S S'
  θL_pos : 0 < θL
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attain : ∃ b, 0 < b ∧ S' b < θL

namespace BasicModel

variable (M : BasicModel)

/-- The spread `Δθ = θH - θL` of marginal costs. -/
def Δθ : ℝ := M.θH - M.θL

/-- The virtual marginal cost `θH + ν/(1 - ν) Δθ` of the inefficient type ((2.28), (2.33)). -/
noncomputable def cV : ℝ := M.θH + M.ν / (1 - M.ν) * M.Δθ

/-- The efficient type's first-best output. -/
noncomputable def qL : ℝ := output M.S M.θL

/-- The inefficient type's first-best output. -/
noncomputable def qH : ℝ := output M.S M.θH

/-- The inefficient type's second-best output, for the virtual cost `cV`. -/
noncomputable def qSB : ℝ := output M.S M.cV

/-- The model as a program in rents and outputs: outputs in `[0, ∞)`, surpluses `S(q) - θ q` and
`Φ(q) = (θH - θL) q`. -/
def prog : Program ℝ :=
  Menu.program (Set.Ici 0) M.S M.S (fun q => M.θL * q) (fun q => M.θH * q) M.ν

/-- Incentive feasible menus of the basic model, (2.9)-(2.12), with outputs `q ≥ 0` (2.3). -/
def IncentiveFeasible (m : Menu ℝ) : Prop :=
  m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exPost 0 0)

/-- The principal's expected payoff `ν (S(qe) - te) + (1 - ν)(S(qi) - ti)`. -/
def payoff (m : Menu ℝ) : ℝ := m.payoff M.S M.S M.ν

/-- An optimal menu of the principal's problem (P), p. 48: it is best among **all** incentive
feasible menus. -/
def Optimal (m : Menu ℝ) : Prop := IsBest M.IncentiveFeasible M.payoff m

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt

theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

theorem θH_pos : 0 < M.θH := M.θL_pos.trans M.θ_lt

theorem odds_pos : 0 < M.ν / (1 - M.ν) := div_pos M.ν_pos M.one_sub_ν_pos

theorem θH_lt_cV : M.θH < M.cV := by
  unfold cV; linarith [mul_pos M.odds_pos M.Δθ_pos]

theorem attain_of_le {c : ℝ} (hc : M.θL ≤ c) : ∃ b, 0 < b ∧ M.S' b < c :=
  M.attain.imp fun _ h => ⟨h.1, h.2.trans_le hc⟩

theorem qL_spec : OutputMax (fun x => M.S x - M.θL * x) M.qL :=
  M.surplus.output_spec M.attain

theorem qH_spec : OutputMax (fun x => M.S x - M.θH * x) M.qH :=
  M.surplus.output_spec (M.attain_of_le M.θ_lt.le)

theorem qSB_spec : OutputMax (fun x => M.S x - M.cV * x) M.qSB :=
  M.surplus.output_spec (M.attain_of_le (M.θ_lt.trans M.θH_lt_cV).le)

theorem qL_nonneg : 0 ≤ M.qL := M.qL_spec.1
theorem qH_nonneg : 0 ≤ M.qH := M.qH_spec.1
theorem qSB_nonneg : 0 ≤ M.qSB := M.qSB_spec.1

variable {M}

/-- **(2.4)** (Laffont-Martimort, p. 42). An output `q > 0` is the efficient type's first-best
output iff `S'(q) = θL`. -/
theorem equation_2_4 {q : ℝ} (hq : 0 < q) : q = M.qL ↔ M.S' q = M.θL := by
  constructor
  · rintro rfl; exact (M.surplus.output_iff_foc hq).1 M.qL_spec
  · intro h; exact (M.surplus.output_eq_of_foc hq h).symm

/-- **(2.5)** (Laffont-Martimort, p. 42). An output `q > 0` is the inefficient type's first-best
output iff `S'(q) = θH`. -/
theorem equation_2_5 {q : ℝ} (hq : 0 < q) : q = M.qH ↔ M.S' q = M.θH := by
  constructor
  · rintro rfl; exact (M.surplus.output_iff_foc hq).1 M.qH_spec
  · intro h; exact (M.surplus.output_eq_of_foc hq h).symm

/-- **p. 42** (Laffont-Martimort). The efficient type's first-best output is larger than the
inefficient type's; strictly so when the latter is positive (or the former is). -/
theorem claim_2_firstBest_order : M.qH ≤ M.qL ∧ (0 < M.qL → M.qH < M.qL) :=
  ⟨M.surplus.output_anti M.θ_lt.le M.qL_spec M.qH_spec,
    fun h => M.surplus.output_strictAnti M.θ_lt M.qL_spec M.qH_spec h⟩

theorem qH_lt_qL (h : 0 < M.qH) : M.qH < M.qL :=
  claim_2_firstBest_order.2 (h.trans_le claim_2_firstBest_order.1)

/-- **p. 42** (Laffont-Martimort). With a fixed cost `F`, the first-best social value of the
efficient type, `W* = S(q*) - θL q* - F`, is at least that of the inefficient type, and strictly
larger when the inefficient first-best output is positive. Hence condition (2.6), that the
inefficient type's value is nonnegative, implies that both values are. -/
theorem claim_2_W_order (F : ℝ) :
    M.S M.qH - M.θH * M.qH - F ≤ M.S M.qL - M.θL * M.qL - F ∧
      (0 < M.qH → M.S M.qH - M.θH * M.qH - F < M.S M.qL - M.θL * M.qL - F) ∧
      (0 ≤ M.S M.qH - M.θH * M.qH - F → 0 ≤ M.S M.qL - M.θL * M.qL - F) := by
  have h1 := M.qL_spec.2 M.qH M.qH_nonneg
  have h2 := mul_nonneg (sub_pos.2 M.θ_lt).le M.qH_nonneg
  simp only at h1
  refine ⟨by linarith, fun hpos => ?_, fun h => by linarith⟩
  have := mul_pos (sub_pos.2 M.θ_lt) hpos
  linarith

/-- **(2.6)** (Laffont-Martimort, p. 42). With `F = 0` the social value of the inefficient type is
always nonnegative, and strictly positive when his first-best output is. -/
theorem equation_2_6 : 0 ≤ M.S M.qH - M.θH * M.qH ∧
    (0 < M.qH → 0 < M.S M.qH - M.θH * M.qH) := by
  constructor
  · have := M.qH_spec.2 0 le_rfl
    simpa [M.surplus.zero] using this
  · intro h
    have := M.surplus.sub_deriv_mul_pos h
    rwa [(equation_2_5 h).1 rfl] at this

/-- **Section 2.3.2** (Laffont-Martimort, pp. 42-43). Under complete information, for a type with
marginal cost `θ`, the best contract satisfying participation `t - θ q ≥ 0` (2.7), (2.8) has the
first-best output and pays `t = θ q`; the principal obtains the whole social value, as if he
produced himself. -/
theorem claim_2_completeInformation {θ q t : ℝ} (hθ : M.θL ≤ θ)
    (hf : 0 ≤ q ∧ 0 ≤ t - θ * q) :
    M.S q - t ≤ M.S (output M.S θ) - θ * output M.S θ ∧
      (M.S q - t = M.S (output M.S θ) - θ * output M.S θ ↔
        q = output M.S θ ∧ t = θ * output M.S θ) := by
  have hm := M.surplus.output_spec (M.attain_of_le hθ)
  have h1 := hm.2 q hf.1
  simp only at h1
  refine ⟨by linarith [hf.2], fun h => ?_, ?_⟩
  · have hq : q = output M.S θ := by
      by_contra hne
      have := (M.surplus.net θ).max_strict hm hf.1 hne
      linarith [hf.2]
    subst hq
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The basic model with `S(q) = 2√q`, costs 1 and 2: the Inada conditions hold. -/
noncomputable def sqrtModel (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) : BasicModel :=
  ⟨fun q => 2 * √q, fun q => 1 / √q, 1, 2, ν, sqrtSurplus.1, one_pos, by norm_num, h0, h1,
    sqrtSurplus.2.2.exists_lt one_pos⟩

/-- The basic model with `S(q) = 100 q/(1 + q)` and general costs below 100. -/
noncomputable def satModel (θL θH ν : ℝ) (hθ : 0 < θL) (hlt : θL < θH) (h0 : 0 < ν)
    (h1 : ν < 1) : BasicModel :=
  ⟨fun q => 100 * q / (1 + q), fun q => 100 / (1 + q) ^ 2, θL, θH, ν, satSurplus, hθ, hlt, h0, h1,
    by
      refine ⟨100 / θL, by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h2 : θL * (100 / θL) = 100 := by field_simp
      nlinarith [mul_pos hθ (by positivity : 0 < 100 / θL),
        mul_pos hθ (sq_pos_of_pos (by positivity : 0 < 100 / θL))]⟩

/-- **Remark, p. 44** (Laffont-Martimort). The first-best payment to the efficient type,
`θL qL`, can be smaller or larger than the payment `θH qH` to the inefficient type: with
`S(q) = 100 q/(1 + q)`, costs 1 and 4 give payments 9 and 16, and costs 36 and 64 give 24 and
16. -/
theorem claim_2_transfer_order :
    (∃ M : BasicModel, 0 < M.qH ∧ M.θL * M.qL < M.θH * M.qH) ∧
      ∃ M : BasicModel, 0 < M.qH ∧ M.θH * M.qH < M.θL * M.qL := by
  constructor
  · let M := satModel 1 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (9 : ℝ) = M.qL := (equation_2_4 (by norm_num)).2 (by norm_num [M, satModel])
    have h2 : (4 : ℝ) = M.qH := (equation_2_5 (by norm_num)).2 (by norm_num [M, satModel])
    refine ⟨M, ?_, ?_⟩
    · rw [← h2]; norm_num
    · rw [← h1, ← h2]; norm_num [M, satModel]
  · let M := satModel 36 64 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (2 / 3 : ℝ) = M.qL := (equation_2_4 (by norm_num)).2 (by norm_num [M, satModel])
    have h2 : (1 / 4 : ℝ) = M.qH := (equation_2_5 (by norm_num)).2 (by norm_num [M, satModel])
    refine ⟨M, ?_, ?_⟩
    · rw [← h2]; norm_num
    · rw [← h1, ← h2]; norm_num [M, satModel]

variable (M) in
/-- The complete information optimal menu `(A*, B*)`: first-best outputs, no rents (p. 43). -/
noncomputable def firstBestMenu : Menu ℝ := ⟨M.θL * M.qL, M.qL, M.θH * M.qH, M.qH⟩

/-- **pp. 44-45** (Laffont-Martimort). Offered as a menu, the complete information contracts are
not incentive compatible: the efficient type strictly prefers the inefficient type's contract `B*`,
which gives him `Δθ qH > 0`. The inefficient type weakly prefers `B*` too, strictly if the
efficient first-best output is positive. (Here the inefficient first-best output is positive.) -/
theorem claim_2_firstBest_not_IC (h : 0 < M.qH) :
    ¬ M.IncentiveFeasible M.firstBestMenu ∧
      M.firstBestMenu.te - M.θL * M.firstBestMenu.qe <
        M.firstBestMenu.ti - M.θL * M.firstBestMenu.qi ∧
      M.firstBestMenu.ti - M.θL * M.firstBestMenu.qi = M.Δθ * M.qH ∧
      M.firstBestMenu.te - M.θH * M.firstBestMenu.qe <
        M.firstBestMenu.ti - M.θH * M.firstBestMenu.qi := by
  have h1 := mul_pos M.Δθ_pos h
  have h2 := mul_pos M.Δθ_pos (h.trans (qH_lt_qL h))
  unfold Δθ at h1 h2 ⊢
  unfold firstBestMenu
  simp only
  refine ⟨fun hf => ?_, by linarith, by ring, by linarith⟩
  have := hf.2.1.1
  simp only at this
  linarith

/-- **Definition 2.1** (Laffont-Martimort, p. 45). A menu `{(te, qe), (ti, qi)}` is incentive
compatible when each type weakly prefers his own contract, which is (2.9) and (2.10). -/
theorem definition_2_1 {θL θH : ℝ} {m : Menu ℝ} :
    m.IncentiveCompatible (fun q => θL * q) (fun q => θH * q) ↔
      m.te - θL * m.qe ≥ m.ti - θL * m.qi ∧ m.ti - θH * m.qi ≥ m.te - θH * m.qe := Iff.rfl

/-- **Definition 2.2** (Laffont-Martimort, p. 45). A menu with nonnegative outputs is incentive
feasible when it satisfies the incentive constraints (2.9), (2.10) and the participation constraints
(2.11), (2.12). -/
theorem definition_2_2 {m : Menu ℝ} : M.IncentiveFeasible m ↔
    (0 ≤ m.qe ∧ 0 ≤ m.qi) ∧
      (m.te - M.θL * m.qe ≥ m.ti - M.θL * m.qi ∧ m.ti - M.θH * m.qi ≥ m.te - M.θH * m.qe) ∧
      m.te - M.θL * m.qe ≥ 0 ∧ m.ti - M.θH * m.qi ≥ 0 := Iff.rfl

/-- **Section 2.4.2, bunching** (Laffont-Martimort, p. 46). A pooling menu `(t, q)`, `q ≥ 0`, is
always incentive compatible, and it is incentive feasible iff the inefficient type participates. -/
theorem claim_2_pooling {t q : ℝ} (hq : 0 ≤ q) :
    Menu.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q) ⟨t, q, t, q⟩ ∧
      (M.IncentiveFeasible ⟨t, q, t, q⟩ ↔ 0 ≤ t - M.θH * q) := by
  have h := mul_nonneg M.Δθ_pos.le hq
  unfold Δθ at h
  refine ⟨⟨le_rfl, le_rfl⟩, fun hf => hf.2.2.2, fun hf => ?_⟩
  refine definition_2_2.2 ⟨⟨hq, hq⟩, ⟨le_rfl, le_rfl⟩, ?_, hf⟩
  simp only; linarith

/-- **(2.13), (2.14)** (Laffont-Martimort, p. 46). A menu with shut-down, `(t, q)` for the efficient
type and the null contract `(0, 0)` for the inefficient one, is incentive feasible iff
`t - θL q ≥ 0 ≥ t - θH q`. -/
theorem equation_2_13_14 {t q : ℝ} (hq : 0 ≤ q) :
    M.IncentiveFeasible ⟨t, q, 0, 0⟩ ↔ t - M.θL * q ≥ 0 ∧ 0 ≥ t - M.θH * q := by
  rw [definition_2_2]
  simp only [mul_zero, sub_zero]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨hq, le_rfl⟩, ⟨h1, h2⟩, h1, le_rfl⟩

/-- **(2.15)** (Laffont-Martimort, p. 47). A pair of outputs is implementable, that is, part of an
incentive compatible menu, iff `qe ≥ qi`. Necessity comes from adding (2.9) and (2.10). -/
theorem equation_2_15 {θL θH : ℝ} (hθ : θL < θH) {qe qi : ℝ} :
    (∃ te ti, Menu.IncentiveCompatible (fun q => θL * q) (fun q => θH * q) ⟨te, qe, ti, qi⟩) ↔
      qe ≥ qi := by
  constructor
  · rintro ⟨te, ti, h1, h2⟩
    simp only at h1 h2
    by_contra hc
    nlinarith [not_le.1 hc]
  · intro h
    refine ⟨θL * qe + (θH - θL) * qi, θH * qi, ?_, ?_⟩
    · simp only; linarith
    · simp only; nlinarith

/-- **(2.16), (2.17)** (Laffont-Martimort, p. 47). At the complete information optimum both types
get zero utility. -/
theorem equation_2_16_17 :
    (M.firstBestMenu.toRent (fun q => M.θL * q) (fun q => M.θH * q)).Ue = 0 ∧
      (M.firstBestMenu.toRent (fun q => M.θL * q) (fun q => M.θH * q)).Ui = 0 := by
  simp [firstBestMenu, Menu.toRent]

/-- **(2.18)** (Laffont-Martimort, p. 47). By mimicking the inefficient type, the efficient one gets
`ti - θL qi = Ui + Δθ qi`; so in every incentive feasible menu his rent is at least `Δθ qi`, and
it is strictly positive when the inefficient type produces. -/
theorem equation_2_18 {m : Menu ℝ} :
    m.ti - M.θL * m.qi = (m.ti - M.θH * m.qi) + M.Δθ * m.qi ∧
      (M.IncentiveFeasible m → M.Δθ * m.qi ≤ m.te - M.θL * m.qe ∧
        (0 < m.qi → 0 < m.te - M.θL * m.qe)) := by
  refine ⟨by unfold Δθ; ring, fun hf => ?_⟩
  obtain ⟨-, ⟨h1, -⟩, -, h2⟩ := definition_2_2.1 hf
  have h3 : M.Δθ * m.qi ≤ m.te - M.θL * m.qe := by unfold Δθ; linarith
  exact ⟨h3, fun h => (mul_pos M.Δθ_pos h).trans_le h3⟩

/-- **(2.19)** (Laffont-Martimort, p. 48). The principal's payoff is the expected social value of
trade minus the expected information rent. -/
theorem equation_2_19 (m : Menu ℝ) :
    M.payoff m = (M.ν * (M.S m.qe - M.θL * m.qe) + (1 - M.ν) * (M.S m.qi - M.θH * m.qi)) -
      (M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi)) := by
  unfold payoff Menu.payoff; ring

/-- **(2.20)-(2.23)** (Laffont-Martimort, p. 49). In terms of the rents `Ue = te - θL qe` and
`Ui = ti - θH qi`, incentive feasibility of a menu with nonnegative outputs is
`Ue ≥ Ui + Δθ qi`, `Ui ≥ Ue - Δθ qe`, `Ue ≥ 0`, `Ui ≥ 0`. -/
theorem equation_2_20_23 {Ue qe Ui qi : ℝ} (he : 0 ≤ qe) (hi : 0 ≤ qi) :
    M.IncentiveFeasible ⟨Ue + M.θL * qe, qe, Ui + M.θH * qi, qi⟩ ↔
      Ue ≥ Ui + M.Δθ * qi ∧ Ui ≥ Ue - M.Δθ * qe ∧ Ue ≥ 0 ∧ Ui ≥ 0 := by
  rw [definition_2_2]
  unfold Δθ
  simp only
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨he, hi⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Optimality of a menu is optimality of the corresponding contract in rents and outputs. -/
theorem optimal_iff_rent (m : Menu ℝ) : M.Optimal m ↔
    M.prog.IsOptimal (exPost 0 0) (m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) :=
  Menu.isOptimal_iff _ _ _ _ _ _ _ m

end BasicModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 2.1: the asymmetric information optimal contract

Laffont and Martimort, Sections 2.7.1, 2.7.2, 2.8, 2.9 and 2.13 (pp. 49-56, 70-71).

* `proposition_2_1_optimal_iff`: a menu is optimal among all incentive feasible menus iff it is
  `BasicModel.sbMenu`: first-best output for the efficient type, output `qSB` maximising
  `S(q) - (θH + ν/(1 - ν) Δθ) q` for the inefficient type, rents `Δθ qSB` and `0`. Existence and
  uniqueness follow, and corners (`qSB = 0`, shut-down) are included.
* `proposition_2_1`: the printed statement, when (2.28) has a positive solution;
  `proposition_2_1_foc`: from given solutions of the first-order conditions;
  `claim_2_downward`: the distortion is strict also at a corner.
* `equation_2_24_25`, `equation_2_26`, `equation_2_27`, `claim_2_reducedProgram`,
  `claim_2_binding`: the relevant and the neglected constraints.
* `claim_2_implement_firstBest`, `claim_2_marginal_tradeoff`: Section 2.7.2.
* `claim_2_incentive_pareto`, `claim_2_not_profit_max`: Section 2.8; `equation_2_33`: Section 2.9.
* `claim_2_renegotiation`, `claim_2_reneging`: Section 2.13.
* `optimal_iff_mwg`: the program is the screening program of MWG, Section 14.C.
-/

namespace Incentives.RentExtraction

namespace BasicModel

variable (M : BasicModel)

/-- The second-best menu of Proposition 2.1: `te = θL qL + Δθ qSB`, `ti = θH qSB`. -/
noncomputable def sbMenu : Menu ℝ := ⟨M.θL * M.qL + M.Δθ * M.qSB, M.qL, M.θH * M.qSB, M.qSB⟩

theorem prog_argMax_iff (J : ℝ → ℝ) (q : ℝ) : M.prog.ArgMax J q ↔ OutputMax J q := Iff.rfl

theorem prog_privateValues : M.prog.PrivateValues 1 :=
  ⟨zero_le_one, fun q _ => by simp only [prog, Menu.program]; ring⟩

theorem prog_dom {u : ℝ} : ∀ q ∈ M.prog.X, u ≤ u + M.prog.Φ q := by
  intro q hq
  have := mul_nonneg M.Δθ_pos.le (Set.mem_Ici.1 hq)
  simp only [prog, Menu.program, Δθ] at this ⊢
  linarith

/-- The virtual surplus of the program is `(1 - ν)(S(q) - cV q)`. -/
theorem prog_virtual (q : ℝ) : M.prog.virtual q = (1 - M.ν) * (M.S q - M.cV * q) := by
  have := M.one_sub_ν_pos.ne'
  simp only [Program.virtual, Program.virtualWith, prog, Menu.program, cV, Δθ]
  field_simp
  ring

theorem prog_virtual_max_iff {q : ℝ} : M.prog.ArgMax M.prog.virtual q ↔ q = M.qSB := by
  rw [prog_argMax_iff, funext M.prog_virtual, outputMax_const_mul_iff M.one_sub_ν_pos]
  exact ⟨fun h => (M.surplus.output_eq h).symm, fun h => h ▸ M.qSB_spec⟩

theorem prog_We_max_iff {q : ℝ} : M.prog.ArgMax M.prog.We q ↔ q = M.qL :=
  ⟨fun h => (M.surplus.output_eq h).symm, fun h => h ▸ M.qL_spec⟩

theorem prog_Wi_max_iff {q : ℝ} : M.prog.ArgMax M.prog.Wi q ↔ q = M.qH :=
  ⟨fun h => (M.surplus.output_eq h).symm, fun h => h ▸ M.qH_spec⟩

variable {M}

/-- **Proposition 2.1** (Laffont-Martimort, p. 51), complete form. A menu is optimal among all
incentive feasible menus iff it is `sbMenu`. This contains existence and uniqueness of the
optimum, all constraints (2.9)-(2.12), and the corner case `qSB = 0`. -/
theorem proposition_2_1_optimal_iff {m : Menu ℝ} : M.Optimal m ↔ m = M.sbMenu := by
  have h := Program.optimal_iff (P := M.prog) M.ν_pos M.ν_lt M.prog_privateValues M.prog_dom
    (K := m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) (ue := 0) (ui := 0)
  rw [optimal_iff_rent, h, prog_virtual_max_iff, prog_We_max_iff]
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only [Menu.toRent, sbMenu, prog, Menu.program, Menu.mk.injEq, Δθ]
  constructor
  · rintro ⟨rfl, rfl, h1, h2⟩
    exact ⟨by linarith, rfl, by linarith, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, by ring, by ring⟩

/-- An optimal menu exists and is unique. -/
theorem proposition_2_1_existsUnique : ∃! m, M.Optimal m :=
  ⟨M.sbMenu, proposition_2_1_optimal_iff.2 rfl, fun _ h => proposition_2_1_optimal_iff.1 h⟩

/-- The second-best menu is optimal. -/
theorem sbMenu_optimal : M.Optimal M.sbMenu := proposition_2_1_optimal_iff.2 rfl

/-- **Downward distortion** (Laffont-Martimort, p. 51). `qSB ≤ qH`, and `qSB < qH` whenever the
first-best output `qH` is positive, also when the second best is a corner. -/
theorem claim_2_downward : M.qSB ≤ M.qH ∧ (0 < M.qH → M.qSB < M.qH) :=
  ⟨M.surplus.output_anti M.θH_lt_cV.le M.qH_spec M.qSB_spec,
    fun h => M.surplus.output_strictAnti M.θH_lt_cV M.qH_spec M.qSB_spec h⟩

/-- `qSB ≤ qL`, strictly when `qL > 0`. -/
theorem qSB_lt_qL : M.qSB ≤ M.qL ∧ (0 < M.qL → M.qSB < M.qL) :=
  ⟨claim_2_downward.1.trans claim_2_firstBest_order.1,
    fun h => claim_2_downward.1.trans_lt (claim_2_firstBest_order.2 h)⟩

/-- The second-best output of the inefficient type is positive iff `S'` exceeds the virtual cost
somewhere, that is, iff (2.28) has a positive solution. -/
theorem qSB_pos_iff : (0 < M.qSB ↔ ∃ a, 0 < a ∧ M.cV < M.S' a) ∧
    (0 < M.qSB ↔ ∃ q, 0 < q ∧ M.S' q = M.cV) := by
  refine ⟨M.surplus.output_pos_iff M.qSB_spec, fun h => ⟨_, h, ?_⟩, ?_⟩
  · exact (M.surplus.output_iff_foc h).1 M.qSB_spec
  · rintro ⟨q, hq, hd⟩
    rw [show M.qSB = q from M.surplus.output_eq_of_foc hq hd]; exact hq

/-- **(2.28)** (Laffont-Martimort, p. 51), at a positive second-best output. -/
theorem equation_2_28 (h : 0 < M.qSB) :
    M.S' M.qSB = M.θH + M.ν / (1 - M.ν) * M.Δθ :=
  (M.surplus.output_iff_foc h).1 M.qSB_spec

/-- **(2.27)** (Laffont-Martimort, p. 50): the expected marginal efficiency cost equals the expected
marginal cost of the rent. -/
theorem equation_2_27 (h : 0 < M.qSB) :
    (1 - M.ν) * (M.S' M.qSB - M.θH) = M.ν * M.Δθ := by
  have := M.one_sub_ν_pos.ne'
  rw [equation_2_28 h]; field_simp; ring

/-- **Proposition 2.1** (Laffont-Martimort, p. 51), as printed. If (2.28) has a positive solution,
then an optimal menu `m` has: the first-best output for the efficient type; an output `qi < qH` with
(2.28) for the inefficient type; the rent `Δθ qi > 0` for the efficient type and no rent for the
inefficient one; and transfers `te = θL qL + Δθ qi`, `ti = θH qi`. The outputs satisfy
`0 < qi < qH < qe`. -/
theorem proposition_2_1 (hint : ∃ q, 0 < q ∧ M.S' q = M.θH + M.ν / (1 - M.ν) * M.Δθ)
    {m : Menu ℝ} (hm : M.Optimal m) :
    (m.qe = M.qL ∧ M.S' m.qe = M.θL) ∧
      (0 < m.qi ∧ m.qi < M.qH ∧ M.qH < m.qe ∧
        M.S' m.qi = M.θH + M.ν / (1 - M.ν) * M.Δθ) ∧
      (m.te - M.θL * m.qe = M.Δθ * m.qi ∧ 0 < M.Δθ * m.qi ∧ m.ti - M.θH * m.qi = 0) ∧
      m.te = M.θL * M.qL + M.Δθ * m.qi ∧ m.ti = M.θH * m.qi := by
  have h0 : 0 < M.qSB := qSB_pos_iff.2.2 hint
  have hH : 0 < M.qH := h0.trans_le claim_2_downward.1
  have hL : 0 < M.qL := hH.trans (qH_lt_qL hH)
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  refine ⟨⟨rfl, (equation_2_4 hL).1 rfl⟩, ⟨h0, claim_2_downward.2 hH, qH_lt_qL hH,
    equation_2_28 h0⟩, ⟨?_, mul_pos M.Δθ_pos h0, ?_⟩, rfl, rfl⟩
  · simp only [sbMenu]; ring
  · simp only [sbMenu]; ring

/-- **Proposition 2.1** (Laffont-Martimort, p. 51), sufficiency of the first-order conditions: if
`q > 0`, `qb > 0` satisfy (2.26) and (2.28), then the menu with the printed transfers is the unique
optimal menu. -/
theorem proposition_2_1_foc {q qb : ℝ} (hq : 0 < q) (hqb : 0 < qb) (h1 : M.S' q = M.θL)
    (h2 : M.S' qb = M.θH + M.ν / (1 - M.ν) * M.Δθ) {m : Menu ℝ} :
    M.Optimal m ↔ m = ⟨M.θL * q + M.Δθ * qb, q, M.θH * qb, qb⟩ := by
  rw [proposition_2_1_optimal_iff, sbMenu, show M.qL = q from M.surplus.output_eq_of_foc hq h1,
    show M.qSB = qb from M.surplus.output_eq_of_foc hqb h2]

/-- **(2.24), (2.25)** (Laffont-Martimort, p. 50). At an optimal menu the efficient type's incentive
constraint and the inefficient type's participation constraint bind: `Ue = Δθ qi`, `Ui = 0`. -/
theorem equation_2_24_25 {m : Menu ℝ} (hm : M.Optimal m) :
    m.te - M.θL * m.qe = M.Δθ * m.qi ∧ m.ti - M.θH * m.qi = 0 := by
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  constructor <;> simp only [sbMenu] <;> ring

/-- **(2.26)** (Laffont-Martimort, p. 50). No distortion for the efficient type. -/
theorem equation_2_26 {m : Menu ℝ} (hm : M.Optimal m) :
    m.qe = M.qL ∧ (0 < m.qe → M.S' m.qe = M.θL) := by
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  exact ⟨rfl, fun h => (equation_2_4 h).1 rfl⟩

/-- **The neglected constraints** (Laffont-Martimort, pp. 49-51). At an optimal menu with positive
efficient output, the inefficient type's incentive constraint (2.10) is strictly slack; the
efficient type's participation constraint (2.11) is strictly slack iff the inefficient type
produces. -/
theorem claim_2_binding {m : Menu ℝ} (hm : M.Optimal m) :
    (0 < m.qe → m.te - M.θH * m.qe < m.ti - M.θH * m.qi) ∧
      (0 < m.te - M.θL * m.qe ↔ 0 < m.qi) := by
  obtain ⟨h1, h2⟩ := equation_2_24_25 hm
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  rw [h1, h2]
  refine ⟨fun h => ?_, mul_pos_iff_of_pos_left M.Δθ_pos⟩
  have := mul_lt_mul_of_pos_left (qSB_lt_qL.2 h) M.Δθ_pos
  simp only [sbMenu, Δθ] at this ⊢
  linarith

/-- **p. 49** (Laffont-Martimort). (2.22) is implied by (2.20) and (2.23): an incentive constraint
of the efficient type and participation of the inefficient type imply participation of the
efficient type, strictly when the inefficient type produces. -/
theorem claim_2_participation_implied {Ue Ui qi : ℝ} (hq : 0 ≤ qi) (h1 : Ue ≥ Ui + M.Δθ * qi)
    (h2 : Ui ≥ 0) : Ue ≥ 0 ∧ (0 < qi → 0 < Ue) := by
  have := mul_nonneg M.Δθ_pos.le hq
  exact ⟨by linarith, fun h => by linarith [mul_pos M.Δθ_pos h]⟩

/-- **The reduced program (P')** (Laffont-Martimort, p. 50). Every incentive feasible menu earns at
most `ν (S(qe) - θL qe) + (1 - ν)(S(qi) - θH qi) - ν Δθ qi`, with equality iff (2.20) and (2.23)
bind. -/
theorem claim_2_reducedProgram {m : Menu ℝ} (hf : M.IncentiveFeasible m) :
    M.payoff m ≤ M.ν * (M.S m.qe - M.θL * m.qe) + (1 - M.ν) * (M.S m.qi - M.θH * m.qi) -
        M.ν * M.Δθ * m.qi ∧
      (M.payoff m = M.ν * (M.S m.qe - M.θL * m.qe) + (1 - M.ν) * (M.S m.qi - M.θH * m.qi) -
        M.ν * M.Δθ * m.qi ↔
          m.te - M.θL * m.qe = M.Δθ * m.qi ∧ m.ti - M.θH * m.qi = 0) := by
  have h1 := (equation_2_18.2 hf).1
  have h2 := (definition_2_2.1 hf).2.2.2
  have a := mul_nonneg M.ν_pos.le (sub_nonneg.2 h1)
  have b := mul_nonneg M.one_sub_ν_pos.le h2
  rw [equation_2_19]
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have ha : M.ν * ((m.te - M.θL * m.qe) - M.Δθ * m.qi) = 0 := by linarith
    have hb : (1 - M.ν) * (m.ti - M.θH * m.qi) = 0 := by linarith
    have ha' := (mul_eq_zero.1 ha).resolve_left M.ν_pos.ne'
    have hb' := (mul_eq_zero.1 hb).resolve_left M.one_sub_ν_pos.ne'
    exact ⟨by linarith, hb'⟩
  · rintro ⟨h3, h4⟩; rw [h3, h4]; ring

/-- **Section 2.7.2** (Laffont-Martimort, pp. 51-52). Among the incentive feasible menus with the
first-best outputs, the efficient type gets at least the rent `Δθ qH`; the menu `(B*, C)` attains
it. -/
theorem claim_2_implement_firstBest :
    M.IncentiveFeasible ⟨M.θL * M.qL + M.Δθ * M.qH, M.qL, M.θH * M.qH, M.qH⟩ ∧
      ∀ te ti, M.IncentiveFeasible ⟨te, M.qL, ti, M.qH⟩ →
        M.Δθ * M.qH ≤ te - M.θL * M.qL ∧
          M.payoff ⟨te, M.qL, ti, M.qH⟩ ≤
            M.payoff ⟨M.θL * M.qL + M.Δθ * M.qH, M.qL, M.θH * M.qH, M.qH⟩ := by
  have hord := claim_2_firstBest_order (M := M)
  have hmul := mul_le_mul_of_nonneg_left hord.1 M.Δθ_pos.le
  have hnn := mul_nonneg M.Δθ_pos.le M.qH_nonneg
  have hf : M.IncentiveFeasible ⟨M.θL * M.qL + M.Δθ * M.qH, M.qL, M.θH * M.qH, M.qH⟩ := by
    refine definition_2_2.2 ⟨⟨M.qL_nonneg, M.qH_nonneg⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [Δθ] at hmul hnn ⊢ <;> linarith
  refine ⟨hf, fun te ti h => ⟨(equation_2_18.2 h).1, ?_⟩⟩
  refine (claim_2_reducedProgram h).1.trans_eq ?_
  refine ((claim_2_reducedProgram hf).2.2 ⟨?_, ?_⟩).symm <;> simp only <;> ring

/-- **p. 52** (Laffont-Martimort). Starting from the first-best output `qH > 0` of the inefficient
type, a small reduction of his output has a zero first-order effect on allocative efficiency, while
the expected rent falls at rate `ν Δθ`: the derivative of the reduced objective at `qH` is
`-ν Δθ < 0`. -/
theorem claim_2_marginal_tradeoff (h : 0 < M.qH) :
    HasDerivAt (fun q => (1 - M.ν) * (M.S q - M.θH * q)) 0 M.qH ∧
      HasDerivAt (fun q => (1 - M.ν) * (M.S q - M.θH * q) - M.ν * M.Δθ * q)
        (-(M.ν * M.Δθ)) M.qH ∧ -(M.ν * M.Δθ) < 0 := by
  have h1 := ((M.surplus.net M.θH).deriv _ h).const_mul (1 - M.ν)
  rw [(equation_2_5 h).1 rfl, sub_self, mul_zero] at h1
  refine ⟨h1, ?_, neg_neg_of_pos (mul_pos M.ν_pos M.Δθ_pos)⟩
  have h2 := h1.sub ((hasDerivAt_id M.qH).const_mul (M.ν * M.Δθ))
  rw [mul_one, zero_sub] at h2
  exact h2

/-- **Section 2.8** (Laffont-Martimort, p. 55). The optimal allocation is incentive Pareto optimal:
no incentive feasible menu gives the principal and both types of agent at least as much, except the
optimal menu itself. -/
theorem claim_2_incentive_pareto {m m' : Menu ℝ} (hm : M.Optimal m) (hf : M.IncentiveFeasible m')
    (hP : M.payoff m ≤ M.payoff m') : m' = m := by
  have : M.Optimal m' := ⟨hf, fun x hx => (hm.2 x hx).trans hP⟩
  rw [proposition_2_1_optimal_iff.1 hm, proposition_2_1_optimal_iff.1 this]

/-- **Section 2.8** (Laffont-Martimort, p. 54). The optimal contract does not maximise the expected
social value of trade when the inefficient first-best output is positive. -/
theorem claim_2_not_profit_max {m : Menu ℝ} (hm : M.Optimal m) (h : 0 < M.qH) :
    M.ν * (M.S m.qe - M.θL * m.qe) + (1 - M.ν) * (M.S m.qi - M.θH * m.qi) <
      M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qH - M.θH * M.qH) := by
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  have := (M.surplus.net M.θH).max_strict M.qH_spec M.qSB_nonneg (claim_2_downward.2 h).ne
  have := mul_lt_mul_of_pos_left this M.one_sub_ν_pos
  simp only [sbMenu] at this ⊢
  linarith

/-- **(2.33)** (Laffont-Martimort, p. 56). If consumers equate marginal utility to price,
`p = S'(q)`, then price equals marginal cost for the efficient firm, and for the inefficient firm it
is the virtual marginal cost `θH + ν/(1 - ν) Δθ`, strictly above marginal cost. -/
theorem equation_2_33 {m : Menu ℝ} (hm : M.Optimal m) (h : 0 < m.qi) :
    M.S' m.qe = M.θL ∧ M.S' m.qi = M.θH + M.ν / (1 - M.ν) * M.Δθ ∧ M.θH < M.S' m.qi := by
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  have h0 : 0 < M.qSB := h
  have h1 : M.S' M.qSB = M.cV := equation_2_28 h0
  refine ⟨(equation_2_4 (h0.trans_le qSB_lt_qL.1)).1 rfl, h1, ?_⟩
  simp only [sbMenu]
  rw [h1]; exact M.θH_lt_cV

/-- **Section 2.13.1, renegotiation** (Laffont-Martimort, p. 70). Once the inefficient type has
revealed himself, replacing his contract by the efficient one `(θH qH, qH)` strictly benefits the
principal and leaves that type at zero utility. But if this is anticipated, the efficient type
strictly prefers to announce `θH`: truthful revelation breaks down. -/
theorem claim_2_renegotiation (h : 0 < M.qH) :
    M.S M.sbMenu.qi - M.sbMenu.ti < M.S M.qH - M.θH * M.qH ∧
      M.θH * M.qH - M.θH * M.qH = M.sbMenu.ti - M.θH * M.sbMenu.qi ∧
      M.sbMenu.te - M.θL * M.sbMenu.qe < M.θH * M.qH - M.θL * M.qH := by
  have h1 := (M.surplus.net M.θH).max_strict M.qH_spec M.qSB_nonneg (claim_2_downward.2 h).ne
  have h2 := mul_lt_mul_of_pos_left (claim_2_downward.2 h) M.Δθ_pos
  simp only [sbMenu, Δθ] at h1 h2 ⊢
  exact ⟨h1, by ring, by linarith⟩

/-- **Section 2.13.2, reneging** (Laffont-Martimort, p. 71). If the principal, having learned the
type, replaces the contract by the complete information one of the announced type, he gains
whichever type is announced (weakly for the efficient type), but the efficient type anticipating
this strictly prefers to announce `θH`. -/
theorem claim_2_reneging (h : 0 < M.qH) :
    M.S M.sbMenu.qe - M.sbMenu.te ≤ M.S M.qL - M.θL * M.qL ∧
      M.S M.sbMenu.qi - M.sbMenu.ti < M.S M.qH - M.θH * M.qH ∧
      M.θL * M.qL - M.θL * M.qL < M.θH * M.qH - M.θL * M.qH := by
  refine ⟨?_, (claim_2_renegotiation h).1, ?_⟩
  · have := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
    simp only [sbMenu]; linarith
  · have := mul_pos M.Δθ_pos h
    unfold Δθ at this; linarith

/-- **Bridge to MWG, Section 14.C.** The basic model is the two-type screening program of MWG
(problem (14.C.10)) in which MWG's high-productivity state is the efficient type: the two notions of
optimal contract coincide. -/
theorem optimal_iff_mwg {m : Menu ℝ} : M.Optimal m ↔
    MWG.PrincipalAgent.Screen.IsOpt ⟨M.S, M.S, fun q θ => θ * q, M.θH, M.θL, M.ν, 0⟩
      ⟨m.te, m.qe, m.ti, m.qi⟩ := by
  have hfe : ∀ m : Menu ℝ, M.IncentiveFeasible m ↔
      MWG.PrincipalAgent.Screen.Feas ⟨M.S, M.S, fun q θ => θ * q, M.θH, M.θL, M.ν, 0⟩
        ⟨m.te, m.qe, m.ti, m.qi⟩ := fun m =>
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ => ⟨h1, h2, h6, h5, h3, h4⟩,
      fun ⟨h1, h2, h6, h5, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨(hfe m).1 h1, fun K hK => h2 ⟨K.wH, K.eH, K.wL, K.eL⟩ ((hfe _).2 hK)⟩,
    fun ⟨h1, h2⟩ => ⟨(hfe m).2 h1, fun m' hm' => h2 ⟨m'.te, m'.qe, m'.ti, m'.qi⟩ ((hfe m').1 hm')⟩⟩

end BasicModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Shut-down of the inefficient type

Laffont and Martimort, Section 2.7.3 (pp. 53-54), (2.30)-(2.32) and footnote 11.

* `claim_2_shutdown`: in the basic model the inefficient type is shut down iff (2.28) has no
  positive solution, and the optimal menu is then `(θL qL, qL)`, `(0, 0)`, without rents.
* `equation_2_30_31`: (2.30) is equivalent to (2.31). `claim_2_31_never`: in the basic model (no
  fixed cost, zero reservation utility) (2.31) fails whenever `qSB > 0`; the Inada condition is not
  needed for this. `claim_2_inada`: the Inada condition gives `qSB > 0`.
* Reservation utility `U0` and fixed cost `F`: menus in which each type may be left without a
  contract (`ExMenu`). `equation_2_32`: exclusion of the inefficient type is optimal among all
  such menus iff (2.32) holds; `footnote_2_11`: for `ν` close to one it is, even under the Inada
  condition.
-/

namespace Incentives.RentExtraction

namespace BasicModel

variable {M : BasicModel}

/-- **Section 2.7.3** (Laffont-Martimort, p. 53). If (2.28) has no positive solution, equivalently
`S' ≤ θH + ν/(1 - ν) Δθ` everywhere, then `qSB = 0`: the optimal menu consists of the complete
information contract `(θL qL, qL)` for the efficient type and the null contract, and no rent is
paid. -/
theorem claim_2_shutdown :
    (M.qSB = 0 ↔ ¬ ∃ q, 0 < q ∧ M.S' q = M.θH + M.ν / (1 - M.ν) * M.Δθ) ∧
      (M.qSB = 0 ↔ ∀ q, 0 < q → M.S' q ≤ M.θH + M.ν / (1 - M.ν) * M.Δθ) ∧
      (M.qSB = 0 → ∀ m, M.Optimal m ↔ m = ⟨M.θL * M.qL, M.qL, 0, 0⟩) := by
  refine ⟨?_, ?_, fun h m => ?_⟩
  · have h := (qSB_pos_iff (M := M)).2
    have h2 : M.qSB = 0 ↔ ¬ 0 < M.qSB := ⟨fun h => h ▸ lt_irrefl _,
      fun h => le_antisymm (not_lt.1 h) M.qSB_nonneg⟩
    rw [h2, h]; rfl
  · have h := (M.surplus.net M.cV).max_zero_iff M.qSB_spec
    simp only [sub_nonpos] at h
    exact h
  · rw [proposition_2_1_optimal_iff, sbMenu, h]; simp

/-- **(2.30), (2.31)** (Laffont-Martimort, p. 53). For any output `qi` of the inefficient type, the
shut-down menu does at least as well as the menu with outputs `qL`, `qi` iff the expected rent
exceeds the expected surplus from the inefficient type. -/
theorem equation_2_30_31 (qi : ℝ) :
    M.ν * (M.S M.qL - M.θL * M.qL) ≥
        M.ν * (M.S M.qL - M.θL * M.qL - M.Δθ * qi) + (1 - M.ν) * (M.S qi - M.θH * qi) ↔
      M.ν * M.Δθ * qi ≥ (1 - M.ν) * (M.S qi - M.θH * qi) := by
  constructor <;> intro h <;> linarith

/-- **Remark, p. 54** (Laffont-Martimort). At a positive second-best output the virtual surplus is
`S(q) - S'(q) q > 0`, so (2.31) fails and shut-down is not optimal. Only `S(0) = 0` and strict
concavity are used, not the Inada condition: with zero reservation utility and no fixed cost,
(2.31) holds only when `qSB = 0`. -/
theorem claim_2_31_never (h : 0 < M.qSB) :
    0 < M.S M.qSB - (M.θH + M.ν / (1 - M.ν) * M.Δθ) * M.qSB ∧
      ¬ M.ν * M.Δθ * M.qSB ≥ (1 - M.ν) * (M.S M.qSB - M.θH * M.qSB) := by
  have h1 := M.surplus.sub_deriv_mul_pos h
  rw [equation_2_28 h] at h1
  refine ⟨h1, fun h2 => ?_⟩
  have h3 := mul_pos M.one_sub_ν_pos h1
  have h4 : (1 - M.ν) * (M.S M.qSB - (M.θH + M.ν / (1 - M.ν) * M.Δθ) * M.qSB) =
      (1 - M.ν) * (M.S M.qSB - M.θH * M.qSB) - M.ν * M.Δθ * M.qSB := by
    have := M.one_sub_ν_pos.ne'
    field_simp; ring
  linarith

/-- **Remark, p. 54** (Laffont-Martimort). Under the Inada condition `S'(0) = +∞` the inefficient
type always produces a positive amount. -/
theorem claim_2_inada (h : Inada M.S') : 0 < M.qSB := qSB_pos_iff.1.2 (h.exists_gt _)

/-- A menu in which each type may be left without a contract (`none`); otherwise a type is offered
a pair `(t, q)`. -/
structure ExMenu where
  ce : Option (ℝ × ℝ)
  ci : Option (ℝ × ℝ)

/-- Utility of a type with marginal cost `θ`: `t - θ q - F` from a contract, `U0` without one. -/
def exUtility (U0 F θ : ℝ) : Option (ℝ × ℝ) → ℝ
  | none => U0
  | some c => c.1 - θ * c.2 - F

/-- The principal's gain from one type: `S(q) - t` with a contract, `0` without one. -/
def exGain (S : ℝ → ℝ) : Option (ℝ × ℝ) → ℝ
  | none => 0
  | some c => S c.2 - c.1

variable (M) in
/-- Incentive feasibility with possible exclusion: nonnegative outputs, each type weakly prefers his
own allocation to the other one and to his reservation utility `U0`. -/
def ExFeasible (U0 F : ℝ) (m : ExMenu) : Prop :=
  ((∀ c, m.ce = some c → 0 ≤ c.2) ∧ ∀ c, m.ci = some c → 0 ≤ c.2) ∧
    (exUtility U0 F M.θL m.ci ≤ exUtility U0 F M.θL m.ce ∧
      exUtility U0 F M.θH m.ce ≤ exUtility U0 F M.θH m.ci) ∧
    U0 ≤ exUtility U0 F M.θL m.ce ∧ U0 ≤ exUtility U0 F M.θH m.ci

variable (M) in
/-- The principal's expected payoff with possible exclusion. -/
def exPayoff (m : ExMenu) : ℝ := M.ν * exGain M.S m.ce + (1 - M.ν) * exGain M.S m.ci

variable (M) in
/-- The menu that excludes the inefficient type and pays the efficient one `θL qL + U0 + F`. -/
noncomputable def exShut (U0 F : ℝ) : ExMenu := ⟨some (M.θL * M.qL + U0 + F, M.qL), none⟩

variable (M) in
/-- The second-best menu with both types active, for reservation utility `U0` and fixed cost
`F`. -/
noncomputable def exBoth (U0 F : ℝ) : ExMenu :=
  ⟨some (M.θL * M.qL + M.Δθ * M.qSB + U0 + F, M.qL), some (M.θH * M.qSB + U0 + F, M.qSB)⟩

theorem exShut_feasible (U0 F : ℝ) : M.ExFeasible U0 F (M.exShut U0 F) := by
  have := mul_nonneg M.Δθ_pos.le M.qL_nonneg
  unfold Δθ at this
  refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [exShut, Option.some.injEq] at hc; subst hc; exact M.qL_nonneg
  · simp [exShut] at hc
  all_goals simp only [exShut, exUtility]; linarith

theorem exBoth_feasible (U0 F : ℝ) : M.ExFeasible U0 F (M.exBoth U0 F) := by
  have h1 := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
  have h2 := mul_le_mul_of_nonneg_left (qSB_lt_qL (M := M)).1 M.Δθ_pos.le
  unfold Δθ at h1 h2
  refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [exBoth, Option.some.injEq] at hc; subst hc; exact M.qL_nonneg
  · simp only [exBoth, Option.some.injEq] at hc; subst hc; exact M.qSB_nonneg
  all_goals simp only [exBoth, exUtility, Δθ]; linarith

theorem exShut_payoff (U0 F : ℝ) :
    M.exPayoff (M.exShut U0 F) = M.ν * (M.S M.qL - M.θL * M.qL - (U0 + F)) := by
  simp only [exPayoff, exShut, exGain]; ring

theorem exBoth_payoff (U0 F : ℝ) :
    M.exPayoff (M.exBoth U0 F) = M.ν * (M.S M.qL - M.θL * M.qL - (U0 + F)) +
      (1 - M.ν) * (M.S M.qSB - M.cV * M.qSB - (U0 + F)) := by
  have := M.one_sub_ν_pos.ne'
  simp only [exPayoff, exBoth, exGain, cV]
  field_simp; ring

/-- Every menu with possible exclusion earns at most the better of the two candidates, when trade
with the efficient type is worth its cost `U0 + F ≥ 0`. -/
theorem exPayoff_le {U0 F : ℝ} (hK : 0 ≤ U0 + F)
    (hW : 0 ≤ M.S M.qL - M.θL * M.qL - (U0 + F)) {m : ExMenu} (hf : M.ExFeasible U0 F m) :
    M.exPayoff m ≤ max (M.exPayoff (M.exShut U0 F)) (M.exPayoff (M.exBoth U0 F)) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hf
  obtain ⟨ce, ci⟩ := m
  have hν := M.ν_pos.le
  have hν' := M.one_sub_ν_pos.le
  rw [exShut_payoff, exBoth_payoff]
  have hnn := mul_nonneg hν hW
  rcases ce with _ | ⟨te, qe⟩ <;> rcases ci with _ | ⟨ti, qi⟩
  · refine le_trans ?_ (le_max_left _ _)
    simp only [exPayoff, exGain, mul_zero, add_zero]; exact hnn
  · refine le_trans ?_ (le_max_left _ _)
    have hq := h2 _ rfl
    simp only [exUtility] at h3 h4 h5 h6
    simp only at hq
    have hq0 : qi = 0 := by
      refine le_antisymm ?_ hq
      by_contra hc
      have := mul_pos M.Δθ_pos (not_le.1 hc)
      unfold Δθ at this; linarith
    subst hq0
    simp only [exPayoff, exGain, mul_zero, zero_add, M.surplus.zero]
    have : (1 - M.ν) * (0 - ti) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν' (by linarith)
    linarith
  · refine le_trans ?_ (le_max_left _ _)
    have hq := h1 _ rfl
    simp only [exUtility] at h3 h4 h5 h6
    have h7 := M.qL_spec.2 qe hq
    simp only [exPayoff, exGain, mul_zero, add_zero] at h7 ⊢
    exact mul_le_mul_of_nonneg_left (by linarith) hν
  · refine le_trans ?_ (le_max_right _ _)
    have hq := h1 _ rfl
    have hq' := h2 _ rfl
    simp only [exUtility] at h3 h4 h5 h6
    simp only at hq hq'
    have h7 := mul_le_mul_of_nonneg_left (M.qL_spec.2 qe hq) hν
    have h8 := mul_le_mul_of_nonneg_left (M.qSB_spec.2 qi hq') hν'
    have h9 := mul_le_mul_of_nonneg_left (show M.Δθ * qi + (U0 + F) ≤ te - M.θL * qe by
      unfold Δθ; linarith) hν
    have h10 := mul_le_mul_of_nonneg_left (show U0 + F ≤ ti - M.θH * qi by linarith) hν'
    have h11 : (1 - M.ν) * (M.S qi - M.cV * qi) =
        (1 - M.ν) * (M.S qi - M.θH * qi) - M.ν * M.Δθ * qi := by
      have := M.one_sub_ν_pos.ne'
      unfold cV; field_simp; ring
    simp only [exPayoff, exGain] at h7 h8 ⊢
    linarith

/-- **(2.32)** (Laffont-Martimort, p. 54). Let both types have reservation utility `U0` and let a
producing agent bear a fixed cost `F`, with `U0 + F ≥ 0`, and suppose trade with the efficient type
is worthwhile. Among all menus that may exclude types, shutting down the inefficient type is optimal
iff `ν/(1 - ν) Δθ qSB + (U0 + F) ≥ S(qSB) - θH qSB`, and keeping both types active is optimal iff
the reverse inequality holds. With `F = 0` this is (2.32); with `U0 = 0` it is the fixed cost
variant. -/
theorem equation_2_32 {U0 F : ℝ} (hK : 0 ≤ U0 + F)
    (hW : 0 ≤ M.S M.qL - M.θL * M.qL - (U0 + F)) :
    (IsBest (M.ExFeasible U0 F) M.exPayoff (M.exShut U0 F) ↔
        M.ν / (1 - M.ν) * M.Δθ * M.qSB + (U0 + F) ≥ M.S M.qSB - M.θH * M.qSB) ∧
      (IsBest (M.ExFeasible U0 F) M.exPayoff (M.exBoth U0 F) ↔
        M.ν / (1 - M.ν) * M.Δθ * M.qSB + (U0 + F) ≤ M.S M.qSB - M.θH * M.qSB) := by
  have hc : M.cV * M.qSB = M.θH * M.qSB + M.ν / (1 - M.ν) * M.Δθ * M.qSB := by
    unfold cV; ring
  have hs := M.exShut_payoff U0 F
  have hb := M.exBoth_payoff U0 F
  have hpos := M.one_sub_ν_pos
  constructor
  · constructor
    · intro h
      have h1 := h.2 _ (exBoth_feasible U0 F)
      rw [hs, hb] at h1
      have h2 : (1 - M.ν) * (M.S M.qSB - M.cV * M.qSB - (U0 + F)) ≤ (1 - M.ν) * 0 := by linarith
      have := (mul_le_mul_iff_right₀ hpos).1 h2
      linarith
    · intro h
      refine ⟨exShut_feasible U0 F, fun m hm => (exPayoff_le hK hW hm).trans (max_le le_rfl ?_)⟩
      rw [hs, hb]
      have := mul_nonpos_of_nonneg_of_nonpos hpos.le
        (show M.S M.qSB - M.cV * M.qSB - (U0 + F) ≤ 0 by linarith)
      linarith
  · constructor
    · intro h
      have h1 := h.2 _ (exShut_feasible U0 F)
      rw [hs, hb] at h1
      have h2 : (1 - M.ν) * 0 ≤ (1 - M.ν) * (M.S M.qSB - M.cV * M.qSB - (U0 + F)) := by linarith
      have := (mul_le_mul_iff_right₀ hpos).1 h2
      linarith
    · intro h
      refine ⟨exBoth_feasible U0 F, fun m hm => (exPayoff_le hK hW hm).trans (max_le ?_ le_rfl)⟩
      rw [hs, hb]
      have := mul_nonneg hpos.le
        (show 0 ≤ M.S M.qSB - M.cV * M.qSB - (U0 + F) by linarith)
      linarith

variable (M) in
/-- The model `M` with another probability `ν` of the efficient type. -/
def withν (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) : BasicModel :=
  { M with ν := ν, ν_pos := h0, ν_lt := h1 }

/-- The odds `ν/(1 - ν)` go to infinity as `ν` goes to one. -/
theorem odds_tendsto : Filter.Tendsto (fun ν : ℝ => ν / (1 - ν))
    (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have h1 : Filter.Tendsto (fun ν : ℝ => 1 - ν) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Filter.Tendsto (fun ν : ℝ => 1 - ν) (nhds 1) (nhds (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.2 (Set.mem_Iio.1 hx)
  have h2 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp h1
  have h3 : Filter.Tendsto (fun ν : ℝ => ν) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  simp only [div_eq_mul_inv]
  exact h3.pos_mul_atTop one_pos h2

/-- **Footnote 11** (Laffont-Martimort, p. 54), limits. As `ν → 1` the second-best output goes to
zero, and so do the surplus `S(q) - θH q` and the rent term `ν/(1 - ν) Δθ q`. -/
theorem footnote_2_11_limits {q : ℝ → ℝ}
    (hq : ∀ ν, 0 < ν → ν < 1 → q ν = output M.S (M.θH + ν / (1 - ν) * M.Δθ)) :
    Filter.Tendsto q (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
      Filter.Tendsto (fun ν => M.S (q ν) - M.θH * q ν) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
      Filter.Tendsto (fun ν => ν / (1 - ν) * M.Δθ * q ν)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hev : ∀ᶠ ν : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < ν ∧ ν < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℝ))] with ν h1 h2 using ⟨h2, h1⟩
  have hspec : ∀ᶠ ν : ℝ in nhdsWithin 1 (Set.Iio 1),
      OutputMax (fun x => M.S x - (M.θH + ν / (1 - ν) * M.Δθ) * x) (q ν) := by
    filter_upwards [hev] with ν hν
    rw [hq ν hν.1 hν.2]; exact (M.withν ν hν.1 hν.2).qSB_spec
  have hc : Filter.Tendsto (fun ν : ℝ => M.θH + ν / (1 - ν) * M.Δθ) (nhdsWithin 1 (Set.Iio 1))
      Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ (odds_tendsto.atTop_mul_const M.Δθ_pos)
  have h1 := M.surplus.output_tendsto_zero hc hspec
  have hS : Filter.Tendsto (fun ν => M.S (q ν)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h2 := M.surplus.cont 0 (Set.mem_Ici.2 le_rfl)
    rw [ContinuousWithinAt, M.surplus.zero] at h2
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [hspec] with ν hν using hν.1
  have h2 : Filter.Tendsto (fun ν => M.S (q ν) - M.θH * q ν) (nhdsWithin 1 (Set.Iio 1))
      (nhds 0) := by simpa using hS.sub (h1.const_mul M.θH)
  refine ⟨h1, h2, squeeze_zero' ?_ ?_ h2⟩
  · filter_upwards [hev, hspec] with ν hν hs
    exact mul_nonneg (mul_nonneg (div_nonneg hν.1.le (by linarith [hν.2])) M.Δθ_pos.le) hs.1
  · filter_upwards [hspec] with ν hs
    have := hs.2 0 le_rfl
    simp only [M.surplus.zero, mul_zero, sub_zero] at this
    linarith

/-- **p. 54 and footnote 11** (Laffont-Martimort). If `U0 + F > 0` and trade with the efficient type
is worthwhile, then for all `ν` close enough to one (2.32) holds strictly and shut-down of the
inefficient type is optimal, whether or not the Inada condition holds. -/
theorem footnote_2_11 {U0 F : ℝ} (hK : 0 < U0 + F)
    (hW : 0 ≤ M.S M.qL - M.θL * M.qL - (U0 + F)) :
    ∃ ν0 < 1, ∀ ν (h0 : 0 < ν) (h1 : ν < 1), ν0 < ν →
      M.S (M.withν ν h0 h1).qSB - M.θH * (M.withν ν h0 h1).qSB <
          ν / (1 - ν) * M.Δθ * (M.withν ν h0 h1).qSB + (U0 + F) ∧
        IsBest ((M.withν ν h0 h1).ExFeasible U0 F) (M.withν ν h0 h1).exPayoff
          ((M.withν ν h0 h1).exShut U0 F) := by
  have hl := footnote_2_11_limits (M := M)
    (q := fun ν => output M.S (M.θH + ν / (1 - ν) * M.Δθ)) (fun _ _ _ => rfl)
  have h3 := hl.2.1.eventually (gt_mem_nhds hK)
  obtain ⟨ν0, hν0, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).1 h3
  refine ⟨ν0, hν0, fun ν h0 h1 hν => ?_⟩
  have h4 : M.S (M.withν ν h0 h1).qSB - M.θH * (M.withν ν h0 h1).qSB < U0 + F := hsub ⟨hν, h1⟩
  have h5 : 0 ≤ ν / (1 - ν) * M.Δθ * (M.withν ν h0 h1).qSB :=
    mul_nonneg (mul_nonneg (div_nonneg h0.le (by linarith)) M.Δθ_pos.le)
      (M.withν ν h0 h1).qSB_nonneg
  have h6 : M.S (M.withν ν h0 h1).qSB - M.θH * (M.withν ν h0 h1).qSB <
      ν / (1 - ν) * M.Δθ * (M.withν ν h0 h1).qSB + (U0 + F) := by linarith
  exact ⟨h6, ((M.withν ν h0 h1).equation_2_32 hK.le hW).1.2 h6.le⟩

end BasicModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The revelation principle with one agent

Laffont and Martimort, Section 2.10 (pp. 56-58): Definitions 2.3-2.5, Proposition 2.2,
(2.34)-(2.38), and footnote 14.

The type set `Θ` and the message space `M` are arbitrary. An allocation is a pair `(q, t)`; an agent
of type `θ` gets `t - θ q` from it (`allocUtility`). The principle itself is proved for an arbitrary
utility function `u θ a` over an arbitrary set of allocations (`revelation_principle`), which later
chapters can reuse; `proposition_2_2` is the book's case.

* `BestResponse`: `mstar θ` is a best message of type `θ`, (2.36). If best messages are not unique,
  `mstar` is any selection (footnote 14).
* `claim_2_mechanisms_no_gain`: in the basic model no mechanism, whatever its message space, gives
  the principal more than the optimal menu of Proposition 2.1.
-/

namespace Incentives.RentExtraction

/-- Utility `t - θ q` of type `θ` from the allocation `(q, t)`. -/
def allocUtility (θ : ℝ) (a : ℝ × ℝ) : ℝ := a.2 - θ * a.1

/-- **Definition 2.3** (Laffont-Martimort, p. 56). A direct revelation mechanism maps each
announced type `θ ∈ Θ` to an allocation `g(θ) = (q(θ), t(θ))`; here for a general type set and a
general set of allocations. -/
abbrev DirectMechanism (Θ A : Type*) := Θ → A

/-- **Definition 2.4** (Laffont-Martimort, p. 56). A direct mechanism is truthful if announcing the
true type is optimal for every type. -/
def Truthful {Θ A : Type*} (u : Θ → A → ℝ) (g : DirectMechanism Θ A) : Prop :=
  ∀ θ θ', u θ (g θ') ≤ u θ (g θ)

/-- **Definition 2.5** (Laffont-Martimort, p. 57). A mechanism with message space `Msg` is a map
from messages to allocations. -/
abbrev Mechanism (Msg A : Type*) := Msg → A

/-- **(2.36)** (Laffont-Martimort, p. 57). `mstar θ` is a best message for every type `θ`. -/
def BestResponse {Θ Msg A : Type*} (u : Θ → A → ℝ) (g : Mechanism Msg A) (mstar : Θ → Msg) :
    Prop := ∀ θ m, u θ (g m) ≤ u θ (g (mstar θ))

/-- **The revelation principle**, for any types, messages, allocations and utilities: the allocation
rule `g ∘ mstar` that a mechanism induces is itself a truthful direct mechanism, and truth telling
yields the same allocation for every type. -/
theorem revelation_principle {Θ Msg A : Type*} {u : Θ → A → ℝ} {g : Mechanism Msg A}
    {mstar : Θ → Msg} (h : BestResponse u g mstar) :
    Truthful u (g ∘ mstar) ∧ ∀ θ, (g ∘ mstar) θ = g (mstar θ) :=
  ⟨fun θ θ' => h θ (mstar θ'), fun _ => rfl⟩

/-- Conversely, a truthful direct mechanism is a mechanism with messages `Θ` in which truth telling
is a best response. -/
theorem truthful_iff_bestResponse {Θ A : Type*} {u : Θ → A → ℝ} {g : DirectMechanism Θ A} :
    Truthful u g ↔ BestResponse u g id := Iff.rfl

/-- **Proposition 2.2** (Laffont-Martimort, p. 57). Let a mechanism `(Msg, (q̃, t̃))` be given and
let type `θ` send a best message `mstar θ`. The allocation rule `a(θ) = (q̃(mstar θ), t̃(mstar θ))`
is implemented by a direct mechanism `(q, t)` that satisfies the truthfulness constraints (2.38)
`t(θ) - θ q(θ) ≥ t(θ') - θ q(θ')` for all pairs of types. -/
theorem proposition_2_2 {Θ : Set ℝ} {Msg : Type*} {qt tt : Msg → ℝ} {mstar : Θ → Msg}
    (h : ∀ (θ : Θ) (m : Msg), tt (mstar θ) - θ * qt (mstar θ) ≥ tt m - θ * qt m) :
    ∃ q t : Θ → ℝ, (∀ θ, q θ = qt (mstar θ) ∧ t θ = tt (mstar θ)) ∧
      ∀ θ θ' : Θ, t θ - θ * q θ ≥ t θ' - θ * q θ' := by
  have hr := revelation_principle (u := fun (θ : Θ) a => allocUtility θ a)
    (g := fun m => (qt m, tt m)) (mstar := mstar) fun θ m => h θ m
  exact ⟨fun θ => qt (mstar θ), fun θ => tt (mstar θ), fun _ => ⟨rfl, rfl⟩, fun θ θ' => hr.1 θ θ'⟩

/-- **(2.34), (2.35)** (Laffont-Martimort, pp. 56-57). With two types a truthful direct mechanism is
an incentive compatible menu, (2.9) and (2.10). Types are indexed by `Bool`: `true` is `θL`. -/
theorem equation_2_34_35 {θL θH : ℝ} {g : Bool → ℝ × ℝ} :
    Truthful (fun b => allocUtility (bif b then θL else θH)) g ↔
      Menu.IncentiveCompatible (fun q => θL * q) (fun q => θH * q)
        ⟨(g true).2, (g true).1, (g false).2, (g false).1⟩ := by
  constructor
  · intro h; exact ⟨h true false, h false true⟩
  · rintro ⟨h1, h2⟩ θ θ'
    cases θ <;> cases θ' <;> first | exact le_rfl | exact h1 | exact h2

/-- **Section 2.10** (Laffont-Martimort, p. 56). In the basic model the principal cannot gain from
more complex contracts: for any message space, any mechanism with nonnegative outputs, and any best
responses that give each type at least his reservation utility, his expected payoff is at most that
of the optimal menu. -/
theorem claim_2_mechanisms_no_gain {M : BasicModel} {Msg : Type*} {qt tt : Msg → ℝ}
    (hq : ∀ m, 0 ≤ qt m) {me mi : Msg}
    (he : ∀ m, tt m - M.θL * qt m ≤ tt me - M.θL * qt me)
    (hi : ∀ m, tt m - M.θH * qt m ≤ tt mi - M.θH * qt mi)
    (hpe : 0 ≤ tt me - M.θL * qt me) (hpi : 0 ≤ tt mi - M.θH * qt mi) :
    M.ν * (M.S (qt me) - tt me) + (1 - M.ν) * (M.S (qt mi) - tt mi) ≤ M.payoff M.sbMenu :=
  BasicModel.sbMenu_optimal.2 ⟨tt me, qt me, tt mi, qt mi⟩
    ⟨⟨hq me, hq mi⟩, ⟨he mi, hi me⟩, hpe, hpi⟩

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 2.3: general cost functions and the Spence-Mirrlees condition

Laffont and Martimort, Sections 2.11 and 2.11.1 (pp. 58-61), (2.39)-(2.50), Proposition 2.3 and the
remark on p. 61.

* `CostModel`: surplus `S`, cost `C(q, θ)` convex in `q` with partial derivative `Cq`, and
  `C(q, θL) ≤ C(q, θH)` (the book's `C_θ > 0`). `Φ(q) = C(q, θH) - C(q, θL)`.
* `proposition_2_3_optimal_iff`: a menu is optimal among all incentive feasible menus iff `qe`
  maximises `S - C(·, θL)`, `qi` maximises the virtual surplus `(1 - ν)(S - C(·, θH)) - ν Φ`,
  `ti = C(qi, θH)` and `te = C(qe, θL) + Φ(qi)`. No Spence-Mirrlees condition and no condition on
  `C_qqθ` is needed: the neglected constraint (2.40) holds by revealed preference
  (`Program.argMax_implementable`).
* `proposition_2_3`: with `Cq(q, θL) < Cq(q, θH)` (`C_qθ > 0`) every optimal menu has the printed
  properties. The downward distortion does not need `C_qqθ > 0` either.
* `proposition_2_3_existsUnique`, `proposition_2_3_foc`: with `Φ'` nondecreasing (`C_qqθ ≥ 0`) the
  virtual surplus is strictly concave, so the optimum exists, is unique, and the first-order
  conditions (2.46), (2.48) are sufficient.
* `remark_2_3_reverse`: `C_qθ < 0`, upward distortion.
* `spenceMirrlees_of_partial`, `convexRent_of_partial`: the conditions in terms of `C_qθ`, `C_qqθ`.
* Instances: `quadraticCostModel` and `reverseCostModel`.
-/

namespace Incentives.RentExtraction

/-- **Section 2.11** (Laffont-Martimort, p. 58). The two-type model with a general cost function
`C(q, θ)`: continuous on `q ≥ 0`, differentiable at `q > 0` with derivative `Cq`, convex in `q`
(`Cq` nondecreasing), and increasing in the type. `attain` says that the efficient type's first-best
output is finite. -/
structure CostModel where
  S : ℝ → ℝ
  S' : ℝ → ℝ
  C : ℝ → ℝ → ℝ
  Cq : ℝ → ℝ → ℝ
  θL : ℝ
  θH : ℝ
  ν : ℝ
  surplus : SurplusFn S S'
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  C_cont : ∀ θ ∈ Set.Icc θL θH, ContinuousOn (fun q => C q θ) (Set.Ici 0)
  C_deriv : ∀ θ ∈ Set.Icc θL θH, ∀ q, 0 < q → HasDerivAt (fun x => C x θ) (Cq q θ) q
  C_conv : ∀ θ ∈ Set.Icc θL θH, MonotoneOn (fun q => Cq q θ) (Set.Ioi 0)
  C_le : ∀ q, 0 ≤ q → C q θL ≤ C q θH
  attain : ∃ b, 0 < b ∧ S' b < Cq b θL

namespace CostModel

variable (M : CostModel)

/-- `Φ(q) = C(q, θH) - C(q, θL)`, the efficient type's rent from mimicking (p. 59). -/
def Φ (q : ℝ) : ℝ := M.C q M.θH - M.C q M.θL

/-- `Φ'(q) = Cq(q, θH) - Cq(q, θL)`. -/
def Φ' (q : ℝ) : ℝ := M.Cq q M.θH - M.Cq q M.θL

/-- The virtual surplus `(1 - ν)(S(q) - C(q, θH)) - ν Φ(q)`, (2.80). -/
def virt (q : ℝ) : ℝ := (1 - M.ν) * (M.S q - M.C q M.θH) - M.ν * M.Φ q

/-- The derivative of the virtual surplus. -/
def virt' (q : ℝ) : ℝ := (1 - M.ν) * (M.S' q - M.Cq q M.θH) - M.ν * M.Φ' q

/-- Incentive feasible menus: outputs `q ≥ 0` and (2.39)-(2.42). -/
def IncentiveFeasible (m : Menu ℝ) : Prop :=
  m.Feasible (Set.Ici 0) (fun q => M.C q M.θL) (fun q => M.C q M.θH) (exPost 0 0)

/-- Optimality among all incentive feasible menus. -/
def Optimal (m : Menu ℝ) : Prop :=
  IsBest M.IncentiveFeasible (fun m => m.payoff M.S M.S M.ν) m

/-- The Spence-Mirrlees condition `C_qθ > 0`, in the form used: `Cq(q, θL) < Cq(q, θH)`. -/
def SpenceMirrlees : Prop := ∀ q, 0 < q → M.Cq q M.θL < M.Cq q M.θH

/-- `Φ` is convex: `Φ'` is nondecreasing (`C_qqθ ≥ 0`). -/
def ConvexRent : Prop := MonotoneOn M.Φ' (Set.Ioi 0)

theorem θL_mem : M.θL ∈ Set.Icc M.θL M.θH := ⟨le_rfl, M.θ_lt.le⟩
theorem θH_mem : M.θH ∈ Set.Icc M.θL M.θH := ⟨M.θ_lt.le, le_rfl⟩
theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

theorem Φ_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ M.Φ q := sub_nonneg.2 (M.C_le q hq)

theorem Φ_cont : ContinuousOn M.Φ (Set.Ici 0) := (M.C_cont _ M.θH_mem).sub (M.C_cont _ M.θL_mem)

theorem Φ_deriv {q : ℝ} (hq : 0 < q) : HasDerivAt M.Φ (M.Φ' q) q :=
  (M.C_deriv _ M.θH_mem q hq).sub (M.C_deriv _ M.θL_mem q hq)

/-- The surplus with a type `θ ∈ [θL, θH]` has a strictly decreasing derivative. -/
theorem net {θ : ℝ} (hθ : θ ∈ Set.Icc M.θL M.θH) :
    ConcaveFn (fun q => M.S q - M.C q θ) (fun q => M.S' q - M.Cq q θ) :=
  M.surplus.concaveFn.sub_mono (M.C_cont θ hθ) (M.C_deriv θ hθ) (M.C_conv θ hθ)

theorem virt_deriv {q : ℝ} (hq : 0 < q) : HasDerivAt M.virt (M.virt' q) q :=
  (((M.net M.θH_mem).deriv q hq).const_mul _).sub ((M.Φ_deriv hq).const_mul _)

/-- With `Φ` convex the virtual surplus has a strictly decreasing derivative: "the principal's
objective function is strictly concave" (p. 59). -/
theorem virt_concaveFn (hc : M.ConvexRent) : ConcaveFn M.virt M.virt' :=
  ((M.net M.θH_mem).const_mul M.one_sub_ν_pos).sub_mono (V := fun q => M.ν * M.Φ q)
    (V' := fun q => M.ν * M.Φ' q) (M.Φ_cont.const_smul M.ν)
    (fun _ hq => (M.Φ_deriv hq).const_mul _)
    (fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (hc hx hy hxy) M.ν_pos.le)

variable {M}

/-- `Φ` is strictly increasing under the Spence-Mirrlees condition (p. 59), and positive at
positive outputs. -/
theorem Φ_strictMonoOn (hs : M.SpenceMirrlees) : StrictMonoOn M.Φ (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) M.Φ_cont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(M.Φ_deriv hx).deriv]; exact sub_pos.2 (hs x hx)

theorem Φ_pos (hs : M.SpenceMirrlees) {q : ℝ} (hq : 0 < q) : 0 < M.Φ q :=
  (M.Φ_nonneg le_rfl).trans_lt (Φ_strictMonoOn hs (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq)

/-- **(2.39)-(2.42)** (Laffont-Martimort, p. 59). Incentive feasibility of a menu. -/
theorem equation_2_39_42 {m : Menu ℝ} : M.IncentiveFeasible m ↔ (0 ≤ m.qe ∧ 0 ≤ m.qi) ∧
    (m.te - M.C m.qe M.θL ≥ m.ti - M.C m.qi M.θL ∧
      m.ti - M.C m.qi M.θH ≥ m.te - M.C m.qe M.θH) ∧
    m.te - M.C m.qe M.θL ≥ 0 ∧ m.ti - M.C m.qi M.θH ≥ 0 := Iff.rfl

/-- **(2.43)** (Laffont-Martimort, p. 59). In rents, the efficient type's incentive constraint is
`Ue ≥ Ui + Φ(qi)`. -/
theorem equation_2_43 {m : Menu ℝ} :
    m.te - M.C m.qe M.θL ≥ m.ti - M.C m.qi M.θL ↔
      m.te - M.C m.qe M.θL ≥ (m.ti - M.C m.qi M.θH) + M.Φ m.qi := by
  unfold Φ; constructor <;> intro h <;> linarith

/-- **Proposition 2.3** (Laffont-Martimort, p. 60), complete form. A menu is optimal among all
incentive feasible menus iff `qe` maximises `S - C(·, θL)`, `qi` maximises the virtual surplus,
`te = C(qe, θL) + Φ(qi)` and `ti = C(qi, θH)`. -/
theorem proposition_2_3_optimal_iff {m : Menu ℝ} : M.Optimal m ↔
    OutputMax (fun q => M.S q - M.C q M.θL) m.qe ∧ OutputMax M.virt m.qi ∧
      m.te = M.C m.qe M.θL + M.Φ m.qi ∧ m.ti = M.C m.qi M.θH := by
  have h := Program.optimal_iff
    (P := Menu.program (Set.Ici 0) M.S M.S (fun q => M.C q M.θL) (fun q => M.C q M.θH) M.ν)
    (k := 1) (ue := 0) (ui := 0) M.ν_pos M.ν_lt
    ⟨zero_le_one, fun q _ => by simp only [Menu.program]; ring⟩
    (fun q hq => by rw [zero_add]; exact M.Φ_nonneg hq)
    (K := m.toRent (fun q => M.C q M.θL) (fun q => M.C q M.θH))
  have h2 : M.Optimal m ↔ _ := Menu.isOptimal_iff (Set.Ici 0) M.S M.S (fun q => M.C q M.θL)
    (fun q => M.C q M.θH) M.ν (exPost 0 0) m
  rw [h2, h]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [Menu.toRent, Menu.program, Φ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- **The neglected incentive constraint (2.40), (2.49), (2.50)** (Laffont-Martimort, p. 60). At an
optimal menu `Φ(qi) ≤ Φ(qe)`, so the inefficient type's incentive constraint holds. This uses no
Spence-Mirrlees condition. -/
theorem equation_2_50 {m : Menu ℝ} (hm : M.Optimal m) :
    0 ≥ M.Φ m.qi - M.Φ m.qe ∧ m.ti - M.C m.qi M.θH ≥ m.te - M.C m.qe M.θH := by
  have h := (equation_2_39_42.1 hm.1).2.1
  exact ⟨by unfold Φ; linarith, h.2⟩

/-- The first-order condition at a positive maximiser of the virtual surplus. -/
theorem virt_foc {q : ℝ} (hq : 0 < q) (hm : OutputMax M.virt q) :
    M.S' q = M.Cq q M.θH + M.ν / (1 - M.ν) * M.Φ' q := by
  have h : M.virt' q = 0 := IsLocalMax.hasDerivAt_eq_zero
    (Filter.mem_of_superset (Ici_mem_nhds hq) fun y hy => hm.2 y hy) (M.virt_deriv hq)
  have := M.one_sub_ν_pos.ne'
  unfold virt' at h
  field_simp
  linarith

/-- **Proposition 2.3** (Laffont-Martimort, p. 60), as printed. Let the Spence-Mirrlees condition
hold, let `qs`, `qbs` be the first-best outputs, and let `m` be an optimal menu with `qi > 0`. Then
`qe = qs` with (2.46); `qi < qbs < qe` with (2.47) and (2.48); the efficient type's rent is
`Φ(qi) > 0` and the inefficient type's is zero; and the transfers are as printed. Convexity of `Φ`
is not needed. -/
theorem proposition_2_3 (hs : M.SpenceMirrlees) {qs qbs : ℝ}
    (hqs : OutputMax (fun q => M.S q - M.C q M.θL) qs)
    (hqbs : OutputMax (fun q => M.S q - M.C q M.θH) qbs) {m : Menu ℝ} (hm : M.Optimal m)
    (hpos : 0 < m.qi) :
    (m.qe = qs ∧ M.S' qs = M.Cq qs M.θL) ∧
      (m.qi < qbs ∧ qbs < qs ∧ M.S' qbs = M.Cq qbs M.θH ∧
        M.S' m.qi = M.Cq m.qi M.θH + M.ν / (1 - M.ν) * M.Φ' m.qi) ∧
      (m.te - M.C m.qe M.θL = M.Φ m.qi ∧ 0 < M.Φ m.qi ∧ m.ti - M.C m.qi M.θH = 0) ∧
      m.te = M.C qs M.θL + M.Φ m.qi ∧ m.ti = M.C m.qi M.θH := by
  obtain ⟨h1, h2, h3, h4⟩ := proposition_2_3_optimal_iff.1 hm
  have hqe : m.qe = qs := (M.net M.θL_mem).max_unique h1 hqs
  have hfoc := virt_foc hpos h2
  have hΦ : 0 < M.Φ' m.qi := sub_pos.2 (hs _ hpos)
  have hlt : m.qi < qbs := by
    refine (M.net M.θH_mem).lt_max_of_deriv_pos hqbs hpos ?_
    have := mul_pos (div_pos M.ν_pos M.one_sub_ν_pos) hΦ
    linarith
  have hbs0 : 0 < qbs := hpos.trans hlt
  have hbf := sub_eq_zero.1 ((M.net M.θH_mem).foc_of_max hbs0 hqbs)
  have hlt2 : qbs < qs := by
    refine (M.net M.θL_mem).lt_max_of_deriv_pos hqs hbs0 ?_
    have := hs _ hbs0
    linarith
  refine ⟨⟨hqe, sub_eq_zero.1 ((M.net M.θL_mem).foc_of_max (hbs0.trans hlt2) hqs)⟩,
    ⟨hlt, hlt2, hbf, hfoc⟩, ⟨by linarith, Φ_pos hs hpos, by linarith⟩, by rw [h3, hqe], h4⟩

/-- **Existence and uniqueness in Proposition 2.3**: with the Spence-Mirrlees condition and `Φ`
convex (`C_qqθ ≥ 0`), there is exactly one optimal menu. Its output for the inefficient type may be
zero. -/
theorem proposition_2_3_existsUnique (hs : M.SpenceMirrlees) (hc : M.ConvexRent) :
    ∃! m, M.Optimal m := by
  obtain ⟨b, hb0, hb⟩ := M.attain
  have hbΦ : 0 < M.Φ' b := sub_pos.2 (hs b hb0)
  obtain ⟨x, hx⟩ := (M.net M.θL_mem).exists_max ⟨b, hb0, sub_neg.2 hb⟩
  obtain ⟨y, hy⟩ := (M.virt_concaveFn hc).exists_max ⟨b, hb0, by
    unfold virt'
    have h1 := mul_pos M.ν_pos hbΦ
    have h2 := mul_neg_of_pos_of_neg M.one_sub_ν_pos
      (show M.S' b - M.Cq b M.θH < 0 by linarith [hs b hb0])
    linarith⟩
  refine ⟨⟨M.C x M.θL + M.Φ y, x, M.C y M.θH, y⟩,
    proposition_2_3_optimal_iff.2 ⟨hx, hy, rfl, rfl⟩, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := proposition_2_3_optimal_iff.1 hm
  have e1 := (M.net M.θL_mem).max_unique h1 hx
  have e2 := (M.virt_concaveFn hc).max_unique h2 hy
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only at e1 e2 h3 h4
  subst e1; subst e2; subst h3; subst h4; rfl

/-- **Proposition 2.3** (Laffont-Martimort, p. 60), sufficiency: with `Φ` convex, positive outputs
that satisfy (2.46) and (2.48) are the outputs of the unique optimal menu. No sign of `C_qθ` is
used. -/
theorem proposition_2_3_foc (hc : M.ConvexRent) {q qb : ℝ} (hq : 0 < q) (hqb : 0 < qb)
    (h1 : M.S' q = M.Cq q M.θL)
    (h2 : M.S' qb = M.Cq qb M.θH + M.ν / (1 - M.ν) * M.Φ' qb) {m : Menu ℝ} :
    M.Optimal m ↔ m = ⟨M.C q M.θL + M.Φ qb, q, M.C qb M.θH, qb⟩ := by
  have hx := (M.net M.θL_mem).max_of_foc hq (sub_eq_zero.2 h1)
  have hy : OutputMax M.virt qb := (M.virt_concaveFn hc).max_of_foc hqb (by
    have := M.one_sub_ν_pos.ne'
    unfold virt'; rw [h2]; field_simp; ring)
  rw [proposition_2_3_optimal_iff]
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    have e1 := (M.net M.θL_mem).max_unique a1 hx
    have e2 := (M.virt_concaveFn hc).max_unique a2 hy
    obtain ⟨te, qe, ti, qi⟩ := m
    simp only at e1 e2 a3 a4
    subst e1; subst e2; subst a3; subst a4; rfl
  · rintro rfl; exact ⟨hx, hy, rfl, rfl⟩

/-- **Remark, p. 61** (Laffont-Martimort): `C_qθ < 0`. If `Cq(q, θH) < Cq(q, θL)`, an optimal menu
with positive outputs has no distortion for the efficient type, and the inefficient type's output is
distorted upwards: `qi > qbs > qs`; the efficient type's rent is still `Φ(qi)`. -/
theorem remark_2_3_reverse (hs : ∀ q, 0 < q → M.Cq q M.θH < M.Cq q M.θL) {qs qbs : ℝ}
    (hqs : OutputMax (fun q => M.S q - M.C q M.θL) qs)
    (hqbs : OutputMax (fun q => M.S q - M.C q M.θH) qbs) {m : Menu ℝ} (hm : M.Optimal m)
    (hpos : 0 < qs) :
    m.qe = qs ∧ qs < qbs ∧ (0 < m.qi → qbs < m.qi ∧
      M.S' m.qi = M.Cq m.qi M.θH + M.ν / (1 - M.ν) * M.Φ' m.qi) ∧
      m.te - M.C m.qe M.θL = M.Φ m.qi ∧ m.ti - M.C m.qi M.θH = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := proposition_2_3_optimal_iff.1 hm
  have hf := sub_eq_zero.1 ((M.net M.θL_mem).foc_of_max hpos hqs)
  refine ⟨(M.net M.θL_mem).max_unique h1 hqs, ?_, fun hi => ?_, by linarith, by linarith⟩
  · refine (M.net M.θH_mem).lt_max_of_deriv_pos hqbs hpos ?_
    linarith [hs _ hpos]
  · have hfoc := virt_foc hi h2
    refine ⟨(M.net M.θH_mem).max_lt_of_deriv_neg hqbs hi ?_, hfoc⟩
    have hΦ : M.Φ' m.qi < 0 := sub_neg.2 (hs _ hi)
    have := mul_neg_of_pos_of_neg (div_pos M.ν_pos M.one_sub_ν_pos) hΦ
    linarith

/-- The Spence-Mirrlees condition from the cross partial derivative: if `θ ↦ Cq(q, θ)` has a
positive derivative on `[θL, θH]` for each `q > 0`, then `Cq(q, θL) < Cq(q, θH)`. -/
theorem spenceMirrlees_of_partial {Cqθ : ℝ → ℝ → ℝ}
    (hd : ∀ q, 0 < q → ∀ θ ∈ Set.Icc M.θL M.θH, HasDerivAt (fun t => M.Cq q t) (Cqθ q θ) θ)
    (hp : ∀ q, 0 < q → ∀ θ ∈ Set.Icc M.θL M.θH, 0 < Cqθ q θ) : M.SpenceMirrlees := by
  intro q hq
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun t => M.Cq q t) (Cqθ q) M.θ_lt
    (fun θ hθ => (hd q hq θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ => hd q hq θ ⟨hθ.1.le, hθ.2.le⟩)
  have := hp q hq c ⟨hc.1.le, hc.2.le⟩
  rw [hce] at this
  exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 M.θ_lt)).1 this)

/-- Convexity of `Φ` from the third derivative: if `Cq(·, θ)` has derivative `Cqq` in `q` and
`θ ↦ Cqq(q, θ)` has a nonnegative derivative `Cqqθ` on `[θL, θH]`, then `Φ'` is nondecreasing. -/
theorem convexRent_of_partial {Cqq Cqqθ : ℝ → ℝ → ℝ}
    (hd : ∀ θ ∈ Set.Icc M.θL M.θH, ∀ q, 0 < q → HasDerivAt (fun x => M.Cq x θ) (Cqq q θ) q)
    (hd2 : ∀ q, 0 < q → ∀ θ ∈ Set.Icc M.θL M.θH,
      HasDerivAt (fun t => Cqq q t) (Cqqθ q θ) θ)
    (hp : ∀ q, 0 < q → ∀ θ ∈ Set.Icc M.θL M.θH, 0 ≤ Cqqθ q θ) : M.ConvexRent := by
  have hder : ∀ q, 0 < q → HasDerivAt M.Φ' (Cqq q M.θH - Cqq q M.θL) q := fun q hq =>
    (hd _ M.θH_mem q hq).sub (hd _ M.θL_mem q hq)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt) ?_ fun x hx => ?_
  · rw [interior_Ioi]
    exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hx
    rw [(hder x hx).deriv]
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun t => Cqq x t) (Cqqθ x) M.θ_lt
      (fun θ hθ => (hd2 x hx θ hθ).continuousAt.continuousWithinAt)
      (fun θ hθ => hd2 x hx θ ⟨hθ.1.le, hθ.2.le⟩)
    have := hp x hx c ⟨hc.1.le, hc.2.le⟩
    rw [hce] at this
    by_contra hneg
    exact absurd this (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hneg) (sub_pos.2 M.θ_lt)))

/-- Instance: `S(q) = 2√q`, `C(q, θ) = θ q²/2`, costs 1 and 2. -/
noncomputable def quadraticCostModel (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) : CostModel where
  S := fun q => 2 * √q
  S' := fun q => 1 / √q
  C := fun q θ => θ * q ^ 2 / 2
  Cq := fun q θ => θ * q
  θL := 1
  θH := 2
  ν := ν
  surplus := sqrtSurplus.1
  θ_lt := by norm_num
  ν_pos := h0
  ν_lt := h1
  C_cont := fun θ _ => by fun_prop
  C_deriv := fun θ _ q _ => by
    have := ((hasDerivAt_pow 2 q).const_mul θ).div_const 2
    convert this using 1; push_cast; ring
  C_conv := fun θ hθ x _ y _ hxy => mul_le_mul_of_nonneg_left hxy (by linarith [hθ.1])
  C_le := fun q _ => by nlinarith [sq_nonneg q]
  attain := ⟨4, by norm_num, by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num⟩

/-- The instance satisfies the Spence-Mirrlees condition and has a convex rent function, so
`proposition_2_3` and `proposition_2_3_existsUnique` are not vacuous. -/
theorem quadraticCostModel_spec {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    (quadraticCostModel ν h0 h1).SpenceMirrlees ∧ (quadraticCostModel ν h0 h1).ConvexRent := by
  constructor
  · intro q hq
    simp only [quadraticCostModel]; linarith
  · intro x _ y _ hxy
    simp only [Φ', quadraticCostModel]; linarith

/-- Instance with `C_qθ < 0`: `S(q) = 2√q`, `C(q, θ) = 3 q + θ/(1 + q)`, costs 1 and 2. -/
noncomputable def reverseCostModel : CostModel where
  S := fun q => 2 * √q
  S' := fun q => 1 / √q
  C := fun q θ => 3 * q + θ / (1 + q)
  Cq := fun q θ => 3 - θ / (1 + q) ^ 2
  θL := 1
  θH := 2
  ν := 1 / 2
  surplus := sqrtSurplus.1
  θ_lt := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  C_cont := fun θ _ => by
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro x hx
    have : (0 : ℝ) ≤ x := hx
    positivity
  C_deriv := fun θ _ q hq => by
    have h1 : HasDerivAt (fun q : ℝ => 1 + q) 1 q := by
      simpa using (hasDerivAt_id q).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun q : ℝ => 3 * q) 3 q := by
      simpa using (hasDerivAt_id q).const_mul (3 : ℝ)
    convert h2.add ((hasDerivAt_const q θ).div h1 (by positivity)) using 1
    ring
  C_conv := fun θ hθ x hx y hy hxy => by
    have hx0 : (0 : ℝ) < x := hx
    have : θ / (1 + y) ^ 2 ≤ θ / (1 + x) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith [hθ.1]) (by positivity) (by nlinarith)
    simp only; linarith
  C_le := fun q hq => by
    have : 1 / (1 + q) ≤ 2 / (1 + q) := div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  attain := ⟨1, one_pos, by norm_num⟩

/-- The reverse instance satisfies the hypotheses of `remark_2_3_reverse`: `C_qθ < 0`, `Φ` convex,
and it has an optimal menu. -/
theorem reverseCostModel_spec :
    (∀ q, 0 < q → reverseCostModel.Cq q reverseCostModel.θH <
      reverseCostModel.Cq q reverseCostModel.θL) ∧ reverseCostModel.ConvexRent ∧
      ∃ m, reverseCostModel.Optimal m ∧ 0 < m.qe := by
  have hc : reverseCostModel.ConvexRent := by
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) < x := hx
    have : 1 / (1 + y) ^ 2 ≤ 1 / (1 + x) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have e : ∀ z : ℝ, reverseCostModel.Φ' z = -(1 / (1 + z) ^ 2) := fun z => by
      simp only [Φ', reverseCostModel]; ring
    rw [e, e]; linarith
  refine ⟨fun q hq => ?_, hc, ?_⟩
  · have : 1 / (1 + q) ^ 2 < 2 / (1 + q) ^ 2 :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    simp only [reverseCostModel]; linarith
  · obtain ⟨x, hx⟩ := (reverseCostModel.net reverseCostModel.θL_mem).exists_max
      ⟨1, one_pos, by norm_num [reverseCostModel]⟩
    obtain ⟨y, hy⟩ := (reverseCostModel.virt_concaveFn hc).exists_max
      ⟨1, one_pos, by norm_num [reverseCostModel, virt', Φ']⟩
    refine ⟨⟨reverseCostModel.C x reverseCostModel.θL + reverseCostModel.Φ y, x,
      reverseCostModel.C y reverseCostModel.θH, y⟩,
      proposition_2_3_optimal_iff.2 ⟨hx, hy, rfl, rfl⟩, ?_⟩
    refine ((reverseCostModel.net reverseCostModel.θL_mem).max_pos_iff hx).2
      ⟨1 / 16, by norm_num, ?_⟩
    simp only [reverseCostModel]
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

end CostModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Common values and non-responsiveness

Laffont and Martimort, Section 2.11.2 (pp. 61-63), (2.51)-(2.55), Figure 2.7, and the remark on
ex ante contracting on p. 65.

The principal's surplus `S(q, θ)` depends on the type, costs are linear, and `S_qθ > 1`, used in
the form `Sq(q, θH) - Sq(q, θL) > θH - θL` (`CommonModel.Steep`; `steep_of_partial` derives it from
the partial derivative).

* `claim_2_firstBest_reversed`: the first-best outputs satisfy `qs < qbs` and are not
  implementable.
* `pooled_pair_max`: if two strictly concave functions `A`, `B` have maximisers `a < b`, then
  `A(x) + B(y)` subject to `y ≤ x` is maximised on the diagonal, at the maximiser of `A + B`.
* `claim_2_nonresponsive_optimal`: complete solution among all incentive feasible menus. With `q2`
  the solution of (2.51): if `qs < q2` the unique optimum is the pooling contract
  `(θH qp, qp)`, where `qp` maximises `ν S(·, θL) + (1 - ν) S(·, θH) - θH q`; if `q2 ≤ qs` it is the
  separating menu.
* `claim_2_small_ν`: the first case occurs iff `ν/(1 - ν) Δθ < Sq(qs, θH) - θH`, in particular for
  all small `ν`. For large `ν` screening is optimal even under non-responsiveness.
* `equation_2_54`, `equation_2_54_lt`, `claim_2_pool_position`: when pooling is optimal,
  `qs < qp < q2` and `qp < qbs`; the point `E` of Figure 2.7 lies to the right of `D`.
* `claim_2_exAnte_nonresponsive`: with ex ante contracting and risk neutrality the first best is
  still not attained.
-/

namespace Incentives.RentExtraction

/-- **Section 2.11.2** (Laffont-Martimort, p. 61). Linear costs and a surplus `S(q, θ)` that depends
on the type, with positive and strictly decreasing marginal value `Sq(·, θ)` for both types. -/
structure CommonModel where
  S : ℝ → ℝ → ℝ
  Sq : ℝ → ℝ → ℝ
  θL : ℝ
  θH : ℝ
  ν : ℝ
  surplusL : SurplusFn (fun q => S q θL) (fun q => Sq q θL)
  surplusH : SurplusFn (fun q => S q θH) (fun q => Sq q θH)
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1

/-- **Pooling lemma.** Let `A`, `B` have strictly decreasing derivatives and maximisers `a < b` over
`q ≥ 0`. For `0 ≤ y ≤ x` there is a common output `z` with `A(x) + B(y) ≤ A(z) + B(z)`, strictly if
`y < x`. -/
theorem pooled_improve {A A' B B' : ℝ → ℝ} (hA : ConcaveFn A A') (hB : ConcaveFn B B') {a b x y : ℝ}
    (ha : OutputMax A a) (hb : OutputMax B b) (hab : a < b) (hy : 0 ≤ y) (hyx : y ≤ x) :
    ∃ z, 0 ≤ z ∧ A x + B y ≤ A z + B z ∧ (y < x → A x + B y < A z + B z) := by
  rcases hyx.eq_or_lt with rfl | hlt
  · exact ⟨y, hy, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  rcases le_or_gt x a with hxa | hxa
  · have := hB.lt_of_lt_max hb hy hlt (hxa.trans hab.le)
    exact ⟨x, hy.trans hyx, by linarith, fun _ => by linarith⟩
  · rcases le_or_gt a y with hay | hay
    · have := hA.lt_of_max_lt ha hay hlt
      exact ⟨y, hy, by linarith, fun _ => by linarith⟩
    · have h1 := hB.lt_of_lt_max hb hy hay hab.le
      have h2 := ha.2 x (hy.trans hyx)
      exact ⟨a, ha.1, by linarith, fun _ => by linarith⟩

/-- **Pooling lemma.** With maximisers `a < b` of `A` and `B`, the pairs that maximise `A(x) + B(y)`
subject to `0 ≤ y ≤ x` are exactly the diagonal pairs `(p, p)` with `p` the maximiser of
`A + B`. -/
theorem pooled_pair_max {A A' B B' : ℝ → ℝ} (hA : ConcaveFn A A') (hB : ConcaveFn B B')
    {a b p : ℝ} (ha : OutputMax A a) (hb : OutputMax B b) (hab : a < b)
    (hp : OutputMax (fun q => A q + B q) p) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    A x + B y ≤ A p + B p ∧ (A x + B y = A p + B p ↔ x = p ∧ y = p) := by
  obtain ⟨z, hz, hle, hlt⟩ := pooled_improve hA hB ha hb hab hy hyx
  have hzp := hp.2 z hz
  simp only at hzp
  refine ⟨hle.trans hzp, fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hxy : y = x := by
    by_contra hne
    linarith [hlt (lt_of_le_of_ne hyx hne)]
  subst hxy
  have := (hA.add_anti hB.cont hB.deriv hB.anti.antitoneOn).max_unique
    (x := y) (y := p) ⟨hy, fun q hq => (hp.2 q hq).trans h.ge⟩ hp
  exact ⟨this, this⟩

namespace CommonModel

variable (M : CommonModel)

/-- `Δθ = θH - θL`. -/
def Δθ : ℝ := M.θH - M.θL

/-- `S_qθ > 1` in the form used: the marginal value rises by more than the marginal cost. -/
def Steep : Prop := ∀ q, 0 < q → M.θH - M.θL < M.Sq q M.θH - M.Sq q M.θL

/-- The social surplus with the efficient type. -/
def WL (q : ℝ) : ℝ := M.S q M.θL - M.θL * q

/-- The social surplus with the inefficient type. -/
def WH (q : ℝ) : ℝ := M.S q M.θH - M.θH * q

/-- The virtual surplus `S(q, θH) - (θH + ν/(1 - ν) Δθ) q`, whose first-order condition is
(2.51). -/
noncomputable def WV (q : ℝ) : ℝ := M.S q M.θH - (M.θH + M.ν / (1 - M.ν) * M.Δθ) * q

/-- The objective of the best pooling contract, `ν S(q, θL) + (1 - ν) S(q, θH) - θH q`. -/
def WP (q : ℝ) : ℝ := M.ν * M.S q M.θL + (1 - M.ν) * M.S q M.θH - M.θH * q

/-- Incentive feasible menus with outputs `q ≥ 0`. -/
def IncentiveFeasible (m : Menu ℝ) : Prop :=
  m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exPost 0 0)

/-- The principal's expected payoff `ν (S(qe, θL) - te) + (1 - ν)(S(qi, θH) - ti)`. -/
def payoff (m : Menu ℝ) : ℝ := m.payoff (fun q => M.S q M.θL) (fun q => M.S q M.θH) M.ν

/-- Optimality among all incentive feasible menus. -/
def Optimal (m : Menu ℝ) : Prop := IsBest M.IncentiveFeasible M.payoff m

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt
theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

theorem WL_concaveFn : ConcaveFn M.WL (fun q => M.Sq q M.θL - M.θL) := M.surplusL.net _

theorem WH_concaveFn : ConcaveFn M.WH (fun q => M.Sq q M.θH - M.θH) := M.surplusH.net _

theorem WV_concaveFn :
    ConcaveFn M.WV (fun q => M.Sq q M.θH - (M.θH + M.ν / (1 - M.ν) * M.Δθ)) := M.surplusH.net _

/-- The pooling objective is `ν WL + (1 - ν) WV`. -/
theorem WP_eq (q : ℝ) : M.WP q = M.ν * M.WL q + (1 - M.ν) * M.WV q := by
  have := M.one_sub_ν_pos.ne'
  unfold WP WL WV Δθ
  field_simp; ring

theorem WP_concaveFn :
    ConcaveFn M.WP (fun q => M.ν * M.Sq q M.θL + (1 - M.ν) * M.Sq q M.θH - M.θH) := by
  have h := ((M.surplusL.concaveFn.const_mul M.ν_pos).add_anti
    (M.surplusH.concaveFn.const_mul M.one_sub_ν_pos).cont
    (M.surplusH.concaveFn.const_mul M.one_sub_ν_pos).deriv
    (M.surplusH.concaveFn.const_mul M.one_sub_ν_pos).anti.antitoneOn).sub_linear M.θH
  exact h

variable {M}

/-- `S_qθ > 1` implies `Steep`, by the mean value theorem in `θ`. -/
theorem steep_of_partial {Sqθ : ℝ → ℝ → ℝ}
    (hd : ∀ q, 0 < q → ∀ θ ∈ Set.Icc M.θL M.θH, HasDerivAt (fun t => M.Sq q t) (Sqθ q θ) θ)
    (h1 : ∀ q, 0 < q → ∀ θ ∈ Set.Icc M.θL M.θH, 1 < Sqθ q θ) : M.Steep := by
  intro q hq
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun t => M.Sq q t) (Sqθ q) M.θ_lt
    (fun θ hθ => (hd q hq θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ => hd q hq θ ⟨hθ.1.le, hθ.2.le⟩)
  have := h1 q hq c ⟨hc.1.le, hc.2.le⟩
  rw [hce, lt_div_iff₀ (sub_pos.2 M.θ_lt)] at this
  linarith

/-- **p. 61** (Laffont-Martimort). Under `S_qθ > 1` the first-best outputs satisfy `qs < qbs`, so
they violate the monotonicity condition (2.15): no incentive compatible menu has these outputs. -/
theorem claim_2_firstBest_reversed (hs : M.Steep) {qs qbs : ℝ} (h1 : OutputMax M.WL qs)
    (h2 : OutputMax M.WH qbs) (h0 : 0 < qs) :
    qs < qbs ∧ ¬ ∃ te ti,
      Menu.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q) ⟨te, qs, ti, qbs⟩ := by
  have hf := M.WL_concaveFn.foc_of_max h0 h1
  have hlt : qs < qbs := M.WH_concaveFn.lt_max_of_deriv_pos h2 h0 (by linarith [hs qs h0])
  refine ⟨hlt, ?_⟩
  rintro ⟨te, ti, a1, a2⟩
  simp only at a1 a2
  nlinarith [M.θ_lt]

/-- **p. 62** (Laffont-Martimort). The contract `C` with output `qs` that makes the efficient type
indifferent with the inefficient first-best contract `A* = (θH qbs, qbs)` is strictly preferred to
`A*` by the inefficient type, when `qs < qbs`. -/
theorem claim_2_contract_C {qs qbs tC : ℝ} (hlt : qs < qbs)
    (hC : tC - M.θL * qs = M.θH * qbs - M.θL * qbs) :
    M.θH * qbs - M.θH * qbs < tC - M.θH * qs := by nlinarith [M.θ_lt]

/-- **p. 62** (Laffont-Martimort). Distorting the inefficient type's output down to `qs`, the
pooling allocation `D = (θH qs, qs)` is incentive feasible. -/
theorem claim_2_contract_D {qs : ℝ} (hq : 0 ≤ qs) :
    M.IncentiveFeasible ⟨M.θH * qs, qs, M.θH * qs, qs⟩ := by
  have := mul_nonneg M.Δθ_pos.le hq
  refine ⟨⟨hq, hq⟩, ⟨le_rfl, le_rfl⟩, ?_, ?_⟩ <;> simp only [Δθ] at this ⊢ <;> linarith

/-- **(2.52)-(2.55)** (Laffont-Martimort, pp. 62-63). The best pooling contract: among pairs
`(t, q)` with `q ≥ 0` accepted by both types, the payoff `ν S(q, θL) + (1 - ν) S(q, θH) - t` is
maximal exactly at `(θH qp, qp)` with `qp` the maximiser of the pooling objective. -/
theorem equation_2_55 {qp : ℝ} (hp : OutputMax M.WP qp) {t q : ℝ} :
    IsBest (fun c : ℝ × ℝ => 0 ≤ c.2 ∧ 0 ≤ c.1 - M.θL * c.2 ∧ 0 ≤ c.1 - M.θH * c.2)
      (fun c => M.ν * M.S c.2 M.θL + (1 - M.ν) * M.S c.2 M.θH - c.1) (t, q) ↔
        t = M.θH * qp ∧ q = qp := by
  have hfe : ∀ q, 0 ≤ q → 0 ≤ M.θH * q - M.θL * q := fun q hq => by
    have := mul_nonneg M.Δθ_pos.le hq
    unfold Δθ at this; linarith
  have hub : ∀ t q, 0 ≤ q → 0 ≤ t - M.θH * q →
      M.ν * M.S q M.θL + (1 - M.ν) * M.S q M.θH - t ≤ M.WP q := fun t q _ h => by
    unfold WP; linarith
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, hmax⟩
    have h1 := hmax (M.θH * qp, qp) ⟨hp.1, hfe _ hp.1, by simp⟩
    have h2 := hp.2 q a1
    simp only [WP] at a1 a2 a3 h1 h2
    have hq : q = qp := M.WP_concaveFn.max_unique
      ⟨a1, fun x hx => (hp.2 x hx).trans (by simp only [WP]; linarith)⟩ hp
    subst hq
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨hp.1, hfe _ hp.1, by simp⟩, fun c hc => ?_⟩
    have h1 := hub c.1 c.2 hc.1 hc.2.2
    have h2 := hp.2 c.2 hc.1
    simp only [WP] at h1 h2 ⊢
    linarith

/-- **Section 2.11.2** (Laffont-Martimort, pp. 61-63), complete solution. Let `qs` be the efficient
first-best output, `q2` the maximiser of the virtual surplus (the solution of (2.51) when positive),
and `qp` the best pooling output. If `qs < q2`, the unique optimal menu is the pooling contract
`(θH qp, qp)`: the principal makes no use of the agent's information. If `q2 ≤ qs`, the unique
optimal menu is the separating one with outputs `qs`, `q2`. -/
theorem claim_2_nonresponsive_optimal {qs q2 qp : ℝ} (h1 : OutputMax M.WL qs)
    (h2 : OutputMax M.WV q2) (hp : OutputMax M.WP qp) :
    (qs < q2 → ∀ m, M.Optimal m ↔ m = ⟨M.θH * qp, qp, M.θH * qp, qp⟩) ∧
      (q2 ≤ qs → ∀ m, M.Optimal m ↔ m = ⟨M.θL * qs + M.Δθ * q2, qs, M.θH * q2, q2⟩) := by
  set P := Menu.program (Set.Ici 0) (fun q => M.S q M.θL) (fun q => M.S q M.θH)
    (fun q => M.θL * q) (fun q => M.θH * q) M.ν with hP
  have hΦ : ∀ q, P.Φ q = M.Δθ * q := fun q => by simp only [hP, Menu.program, Δθ]; ring
  have hv : ∀ q, P.virtual q = (1 - M.ν) * M.WV q := fun q => by
    have := M.one_sub_ν_pos.ne'
    simp only [Program.virtual, Program.virtualWith, hP, Menu.program, WV, Δθ]
    field_simp; ring
  have hmono : ∀ x y, M.Δθ * y ≤ M.Δθ * x ↔ y ≤ x := fun _ _ =>
    mul_le_mul_iff_right₀ M.Δθ_pos
  have key : ∀ m, M.Optimal m ↔ (0 ≤ m.qe ∧ 0 ≤ m.qi ∧ m.qi ≤ m.qe ∧
      ∀ x y, 0 ≤ x → 0 ≤ y → y ≤ x → M.ν * M.WL x + (1 - M.ν) * M.WV y ≤
        M.ν * M.WL m.qe + (1 - M.ν) * M.WV m.qi) ∧
      m.te = M.θL * m.qe + M.Δθ * m.qi ∧ m.ti = M.θH * m.qi := by
    intro m
    have h := Program.optimal_common_iff (P := P) (ue := 0) (ui := 0) M.ν_pos M.ν_lt
      (fun q hq => by rw [hΦ, zero_add]; exact mul_nonneg M.Δθ_pos.le hq)
      (K := m.toRent (fun q => M.θL * q) (fun q => M.θH * q))
    have h' : M.Optimal m ↔ _ := Menu.isOptimal_iff (Set.Ici 0) (fun q => M.S q M.θL)
      (fun q => M.S q M.θH) (fun q => M.θL * q) (fun q => M.θH * q) M.ν (exPost 0 0) m
    rw [h', h]
    simp only [Program.PairMax, hv, hΦ, hmono, Menu.toRent]
    constructor
    · rintro ⟨⟨⟨a1, a2, a3⟩, a4⟩, a5, a6⟩
      exact ⟨⟨a1, a2, a3, fun x y hx hy hxy => a4 x hx y hy hxy⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩
      exact ⟨⟨⟨a1, a2, a3⟩, fun x hx y hy hxy => a4 x y hx hy hxy⟩, by linarith, by linarith⟩
  have hA := M.WL_concaveFn.const_mul M.ν_pos
  have hB := M.WV_concaveFn.const_mul M.one_sub_ν_pos
  have ha := (outputMax_const_mul_iff M.ν_pos).2 h1
  have hb := (outputMax_const_mul_iff M.one_sub_ν_pos).2 h2
  constructor
  · intro hlt m
    have hp' : OutputMax (fun q => M.ν * M.WL q + (1 - M.ν) * M.WV q) qp := by
      rwa [← funext M.WP_eq]
    rw [key]
    constructor
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩
      obtain ⟨b1, b2⟩ := pooled_pair_max hA hB ha hb hlt hp' a2 a3
      obtain ⟨e1, e2⟩ := b2.1 (le_antisymm b1 (a4 qp qp hp.1 hp.1 le_rfl))
      obtain ⟨te, qe, ti, qi⟩ := m
      simp only at e1 e2 a5 a6
      subst e1; subst e2
      rw [a5, a6]; unfold Δθ
      congr 1; ring
    · rintro rfl
      refine ⟨⟨hp.1, hp.1, le_rfl, fun x y _ hy hxy =>
        (pooled_pair_max hA hB ha hb hlt hp' hy hxy).1⟩, ?_, rfl⟩
      simp only [Δθ]; ring
  · intro hle m
    rw [key]
    constructor
    · rintro ⟨⟨a1, a2, -, a4⟩, a5, a6⟩
      have b := a4 qs q2 h1.1 h2.1 hle
      have b1 := ha.2 m.qe a1
      have b2 := hb.2 m.qi a2
      have e1 := hA.max_unique ⟨a1, fun x hx => (ha.2 x hx).trans (by linarith)⟩ ha
      have e2 := hB.max_unique ⟨a2, fun x hx => (hb.2 x hx).trans (by linarith)⟩ hb
      obtain ⟨te, qe, ti, qi⟩ := m
      simp only at e1 e2 a5 a6
      subst e1; subst e2; rw [a5, a6]
    · rintro rfl
      exact ⟨⟨h1.1, h2.1, hle, fun x y hx hy _ => add_le_add (ha.2 x hx) (hb.2 y hy)⟩, rfl, rfl⟩

/-- **(2.51)** (Laffont-Martimort, p. 61): the first-order condition for `q2`. -/
theorem equation_2_51 {q2 : ℝ} (h2 : OutputMax M.WV q2) (h0 : 0 < q2) :
    M.Sq q2 M.θH = M.θH + M.ν / (1 - M.ν) * M.Δθ :=
  sub_eq_zero.1 (M.WV_concaveFn.foc_of_max h0 h2)

/-- **p. 61** (Laffont-Martimort): when pooling is forced. `qs < q2`, so that screening is not
optimal, iff `ν/(1 - ν) Δθ < Sq(qs, θH) - θH`. The right-hand side is positive under
`S_qθ > 1`, so this holds for all small `ν`; it fails for `ν` close to one. -/
theorem claim_2_small_ν (hs : M.Steep) {qs q2 : ℝ} (h1 : OutputMax M.WL qs) (h0 : 0 < qs)
    (h2 : OutputMax M.WV q2) :
    (qs < q2 ↔ M.ν / (1 - M.ν) * M.Δθ < M.Sq qs M.θH - M.θH) ∧ 0 < M.Sq qs M.θH - M.θH ∧
      ∃ ν0, 0 < ν0 ∧ ν0 < 1 ∧
        ∀ ν, 0 < ν → (ν < ν0 ↔ ν < 1 ∧ ν / (1 - ν) * M.Δθ < M.Sq qs M.θH - M.θH) := by
  have hf := M.WL_concaveFn.foc_of_max h0 h1
  have hr : 0 < M.Sq qs M.θH - M.θH := by linarith [hs qs h0]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hr, ?_⟩
  · have := M.WV_concaveFn.deriv_pos_of_lt h2 h0 h
    linarith
  · exact M.WV_concaveFn.lt_max_of_deriv_pos h2 h0 (by linarith)
  · set r := M.Sq qs M.θH - M.θH
    have hD := M.Δθ_pos
    refine ⟨r / (M.Δθ + r), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      fun ν hν => ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    constructor
    · intro h
      have h1' : ν < 1 := by
        by_contra hc
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) hr.le, mul_pos hν hD]
      refine ⟨h1', ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.2 h1')]
      nlinarith
    · rintro ⟨h1', h⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.2 h1')] at h
      nlinarith

/-- **(2.54)** (Laffont-Martimort, p. 63). At a positive best pooling output the average marginal
value equals the inefficient type's marginal cost. -/
theorem equation_2_54 {qp : ℝ} (hp : OutputMax M.WP qp) (h0 : 0 < qp) :
    M.ν * M.Sq qp M.θL + (1 - M.ν) * M.Sq qp M.θH = M.θH :=
  sub_eq_zero.1 (M.WP_concaveFn.foc_of_max h0 hp)

/-- **p. 63** (Laffont-Martimort). `qp < qbs`; it is enough that the marginal value increases with
the type (`S_qθ > 0`). -/
theorem equation_2_54_lt (hs : ∀ q, 0 < q → M.Sq q M.θL < M.Sq q M.θH) {qp qbs : ℝ}
    (hp : OutputMax M.WP qp) (h2 : OutputMax M.WH qbs) (h0 : 0 < qbs) : qp < qbs := by
  have hf := M.WH_concaveFn.foc_of_max h0 h2
  refine M.WP_concaveFn.max_lt_of_deriv_neg hp h0 ?_
  have := mul_lt_mul_of_pos_left (hs qbs h0) M.ν_pos
  nlinarith

/-- **p. 63, Figure 2.7** (Laffont-Martimort): position of the pooling point `E` (output `qp`)
relative to `D` (output `qs`). When pooling is optimal (`qs < q2`), `E` lies strictly to the right
of `D`, and `qs < qp < q2`. `E` lies to the left of `D` only when `q2 < qs`, that is, when the
separating menu is optimal. -/
theorem claim_2_pool_position {qs q2 qp : ℝ} (h1 : OutputMax M.WL qs)
    (h2 : OutputMax M.WV q2) (hp : OutputMax M.WP qp) (h0 : 0 < qs) :
    (qs < q2 → qs < qp ∧ qp < q2) ∧ (0 < q2 → q2 < qs → q2 < qp ∧ qp < qs) := by
  have hd : ∀ q, M.ν * M.Sq q M.θL + (1 - M.ν) * M.Sq q M.θH - M.θH =
      M.ν * (M.Sq q M.θL - M.θL) +
        (1 - M.ν) * (M.Sq q M.θH - (M.θH + M.ν / (1 - M.ν) * M.Δθ)) := fun q => by
    have := M.one_sub_ν_pos.ne'
    unfold Δθ; field_simp; ring
  have f1 := M.WL_concaveFn.foc_of_max h0 h1
  constructor
  · intro h
    have h20 := h0.trans h
    have f2 := M.WV_concaveFn.foc_of_max h20 h2
    constructor
    · refine M.WP_concaveFn.lt_max_of_deriv_pos hp h0 ?_
      rw [hd, f1, mul_zero, zero_add]
      exact mul_pos M.one_sub_ν_pos (M.WV_concaveFn.deriv_pos_of_lt h2 h0 h)
    · refine M.WP_concaveFn.max_lt_of_deriv_neg hp h20 ?_
      rw [hd, f2, mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg M.ν_pos (M.WL_concaveFn.deriv_neg_of_gt h1 h)
  · intro h20 h
    have f2 := M.WV_concaveFn.foc_of_max h20 h2
    constructor
    · refine M.WP_concaveFn.lt_max_of_deriv_pos hp h20 ?_
      rw [hd, f2, mul_zero, add_zero]
      exact mul_pos M.ν_pos (M.WL_concaveFn.deriv_pos_of_lt h1 h20 h)
    · refine M.WP_concaveFn.max_lt_of_deriv_neg hp h0 ?_
      rw [hd, f1, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg M.one_sub_ν_pos (M.WV_concaveFn.deriv_neg_of_gt h2 h)

/-- **p. 65 and footnote 18** (Laffont-Martimort). Non-responsiveness creates an inefficiency even
with ex ante contracting and a risk-neutral agent: every incentive compatible contract that
satisfies the ex ante participation constraint (2.60) gives the principal strictly less than the
first-best expected surplus. -/
theorem claim_2_exAnte_nonresponsive (hs : M.Steep) {qs qbs : ℝ} (h1 : OutputMax M.WL qs)
    (h2 : OutputMax M.WH qbs) (h0 : 0 < qs) {m : Menu ℝ}
    (hm : m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exAnte M.ν 0)) :
    M.payoff m < M.ν * M.WL qs + (1 - M.ν) * M.WH qbs := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hm
  have hlt := (claim_2_firstBest_reversed hs h1 h2 h0).1
  have hmon : m.qi ≤ m.qe := by
    simp only at a3 a4
    by_contra hc
    nlinarith [M.θ_lt, not_le.1 hc]
  have hle : M.payoff m ≤ M.ν * M.WL m.qe + (1 - M.ν) * M.WH m.qi := by
    simp only [exAnte] at a5
    simp only [payoff, Menu.payoff, WL, WH]
    linarith
  have b1 := mul_le_mul_of_nonneg_left (h1.2 _ a1) M.ν_pos.le
  have b2 := mul_le_mul_of_nonneg_left (h2.2 _ a2) M.one_sub_ν_pos.le
  rcases eq_or_ne m.qe qs with he | he
  · have hne : m.qi ≠ qbs := by rw [← he] at hlt; exact (hmon.trans_lt hlt).ne
    have := mul_lt_mul_of_pos_left (M.WH_concaveFn.max_strict h2 a2 hne) M.one_sub_ν_pos
    linarith
  · have := mul_lt_mul_of_pos_left (M.WL_concaveFn.max_strict h1 a1 he) M.ν_pos
    linarith

end CommonModel

/-- Instance: `S(q, θ) = 2√q + (2θ - 7/2) q` with costs 2 and 3, so `S_qθ = 2 > 1`. -/
noncomputable def commonExample (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) : CommonModel := by
  have hS : ∀ k : ℝ, 0 ≤ k → SurplusFn (fun q => 2 * √q + k * q) (fun q => 1 / √q + k) := by
    intro k hk
    have hb := sqrtSurplus.1.concaveFn.add_anti (V := fun q => k * q) (V' := fun _ => k)
      (by fun_prop) (fun q _ => by simpa using (hasDerivAt_id q).const_mul k)
      (fun _ _ _ _ _ => le_rfl)
    exact ⟨by simp, hb.cont, hb.deriv,
      fun q hq => add_pos_of_pos_of_nonneg (sqrtSurplus.1.pos q hq) hk, hb.anti⟩
  exact ⟨fun q θ => 2 * √q + (2 * θ - 7 / 2) * q, fun q θ => 1 / √q + (2 * θ - 7 / 2), 2, 3, ν,
    hS _ (by norm_num), hS _ (by norm_num), by norm_num, h0, h1⟩

/-- The instance satisfies `S_qθ > 1`; its first-best outputs are `4/9 < 4`; so the hypotheses of
this module are met. For `ν < 1/2` pooling is optimal. -/
theorem commonExample_spec {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    (commonExample ν h0 h1).Steep ∧ OutputMax (commonExample ν h0 h1).WL (4 / 9) ∧
      OutputMax (commonExample ν h0 h1).WH 4 ∧
      (∃ q2, OutputMax (commonExample ν h0 h1).WV q2) ∧
      ∃ qp, OutputMax (commonExample ν h0 h1).WP qp := by
  have s1 : √(4 / 9 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s2 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s3 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun q _ => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [commonExample]; norm_num
  · refine (CommonModel.WL_concaveFn _).max_of_foc (by norm_num) ?_
    simp only [commonExample]; rw [s1]; norm_num
  · refine (CommonModel.WH_concaveFn _).max_of_foc (by norm_num) ?_
    simp only [commonExample]; rw [s2]; norm_num
  · refine (CommonModel.WV_concaveFn _).exists_max ⟨16, by norm_num, ?_⟩
    have := div_pos h0 (sub_pos.2 h1)
    simp only [commonExample, CommonModel.Δθ]; rw [s3]; norm_num; linarith
  · refine (CommonModel.WP_concaveFn _).exists_max ⟨16, by norm_num, ?_⟩
    simp only [commonExample]; rw [s3]; nlinarith

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# More than two goods

Laffont and Martimort, Section 2.11.3 (pp. 63-64), (2.56)-(2.59). The agent produces a vector
`q : ι → ℝ` with nonnegative components, at cost `CL(q)` or `CH(q)`; `Φ = CH - CL ≥ 0`.

* `claim_2_multi_optimal_iff`: the optimal menus are exactly those with `qe` maximising `S - CL`,
  `qi` maximising `(1 - ν)(S - CH) - ν Φ`, and rents `Φ(qi)`, `0`. In particular the neglected
  incentive constraint always holds, whether or not the outputs are ordered component by component.
* `claim_2_multi_exists`, `claim_2_multi_unique`: existence under a coercivity condition, uniqueness
  under strict concavity.
* `equation_2_56`, `equation_2_57`, `equation_2_58`: the first-order conditions, component by
  component, for positive components.
* `equation_2_59`, `claim_2_multi_monotone`: implementability.
* `claim_2_multi_example`: two goods for which one component of the second-best output is distorted
  upwards, and exceeds the efficient type's, although the contract is optimal.
-/

namespace Incentives.RentExtraction

variable {ι : Type*}

/-- Output vectors with nonnegative components. -/
def orthant (ι : Type*) : Set (ι → ℝ) := {q | ∀ i, 0 ≤ q i}

/-- Optimality among all incentive feasible menus with nonnegative output vectors, for a surplus `S`
and cost functions `CL`, `CH`. -/
def MultiOptimal (S CL CH : (ι → ℝ) → ℝ) (ν : ℝ) (m : Menu (ι → ℝ)) : Prop :=
  m.IsOptimal (orthant ι) S S CL CH ν (exPost 0 0)

/-- The reduced objective of the inefficient type's output, `(1 - ν)(S - CH) - ν (CH - CL)`. -/
def multiVirt (S CL CH : (ι → ℝ) → ℝ) (ν : ℝ) (q : ι → ℝ) : ℝ :=
  (1 - ν) * (S q - CH q) - ν * (CH q - CL q)

/-- **Section 2.11.3** (Laffont-Martimort, p. 63), complete form. With several outputs, a menu is
optimal among all incentive feasible menus iff the efficient type's output vector maximises
`S - CL`, the inefficient type's maximises `(1 - ν)(S - CH) - ν Φ`, `te = CL(qe) + Φ(qi)` and
`ti = CH(qi)`. -/
theorem claim_2_multi_optimal_iff {S CL CH : (ι → ℝ) → ℝ} {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hC : ∀ q ∈ orthant ι, CL q ≤ CH q) {m : Menu (ι → ℝ)} : MultiOptimal S CL CH ν m ↔
      (m.qe ∈ orthant ι ∧ ∀ q ∈ orthant ι, S q - CL q ≤ S m.qe - CL m.qe) ∧
      (m.qi ∈ orthant ι ∧ ∀ q ∈ orthant ι, multiVirt S CL CH ν q ≤ multiVirt S CL CH ν m.qi) ∧
      m.te = CL m.qe + (CH m.qi - CL m.qi) ∧ m.ti = CH m.qi := by
  have h := Program.optimal_iff (P := Menu.program (orthant ι) S S CL CH ν) (k := 1) (ue := 0)
    (ui := 0) h0 h1 ⟨zero_le_one, fun q _ => by simp only [Menu.program]; ring⟩
    (fun q hq => by rw [zero_add]; exact sub_nonneg.2 (hC q hq)) (K := m.toRent CL CH)
  rw [MultiOptimal, Menu.isOptimal_iff, h]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [Menu.toRent, Menu.program]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- Existence of a maximiser over nonnegative output vectors: `J` continuous, and no better than at
`0` outside some ball. -/
theorem claim_2_multi_exists [Fintype ι] {J : (ι → ℝ) → ℝ} (hJ : ContinuousOn J (orthant ι)) {R : ℝ}
    (hR : ∀ q ∈ orthant ι, R < ‖q‖ → J q ≤ J 0) :
    ∃ q ∈ orthant ι, ∀ x ∈ orthant ι, J x ≤ J q := by
  have hcl : IsClosed (orthant ι) := by
    rw [show orthant ι = ⋂ i, {q | 0 ≤ q i} by ext; simp [orthant]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h0 : (0 : ι → ℝ) ∈ orthant ι := fun _ => le_rfl
  obtain ⟨q, ⟨hq, -⟩, hmax⟩ := ((isCompact_closedBall (0 : ι → ℝ) |R|).inter_left
    hcl).exists_isMaxOn ⟨0, h0, by simp⟩ (hJ.mono Set.inter_subset_left)
  refine ⟨q, hq, fun x hx => ?_⟩
  by_cases hxR : ‖x‖ ≤ |R|
  · exact hmax ⟨hx, by simpa using hxR⟩
  · exact (hR x hx ((le_abs_self R).trans_lt (not_le.1 hxR))).trans (hmax ⟨h0, by simp⟩)

/-- Uniqueness of a maximiser under strict concavity. -/
theorem claim_2_multi_unique {J : (ι → ℝ) → ℝ} (hJ : StrictConcaveOn ℝ (orthant ι) J)
    {x y : ι → ℝ} (hx : x ∈ orthant ι ∧ ∀ q ∈ orthant ι, J q ≤ J x)
    (hy : y ∈ orthant ι ∧ ∀ q ∈ orthant ι, J q ≤ J y) : x = y := by
  by_contra hne
  have hm := hJ.2 hx.1 hy.1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have h1 := hx.2 _ (hJ.1 hx.1 hy.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h2 := hy.2 x hx.1
  simp only [smul_eq_mul] at hm
  linarith

/-- The first-order condition in component `i`: at a maximiser over the orthant with `q i > 0`, the
partial derivative in direction `i` vanishes. -/
theorem multi_foc [DecidableEq ι] {J : (ι → ℝ) → ℝ} {q : ι → ℝ} (hq : q ∈ orthant ι)
    (hmax : ∀ x ∈ orthant ι, J x ≤ J q) {i : ι} (hi : 0 < q i) {d : ℝ}
    (hd : HasDerivAt (fun t => J (Function.update q i t)) d (q i)) : d = 0 := by
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset (Ici_mem_nhds hi) fun t ht => ?_) hd
  change J (Function.update q i t) ≤ J (Function.update q i (q i))
  rw [Function.update_eq_self]
  refine hmax _ fun j => ?_
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self]; exact ht
  · rw [Function.update_of_ne hne]; exact hq j

/-- **(2.56)** (Laffont-Martimort, p. 63). At an optimal menu, for each component with `qe i > 0`,
marginal value equals marginal cost of the efficient type. The partial derivatives are `Si`,
`Ci`. -/
theorem equation_2_56 [DecidableEq ι] {S CL CH : (ι → ℝ) → ℝ} {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hC : ∀ q ∈ orthant ι, CL q ≤ CH q) {m : Menu (ι → ℝ)} (hm : MultiOptimal S CL CH ν m)
    {i : ι} (hi : 0 < m.qe i) {Si Ci : ℝ}
    (hS : HasDerivAt (fun t => S (Function.update m.qe i t)) Si (m.qe i))
    (hCL : HasDerivAt (fun t => CL (Function.update m.qe i t)) Ci (m.qe i)) : Si = Ci := by
  obtain ⟨⟨a, b⟩, -⟩ := (claim_2_multi_optimal_iff h0 h1 hC).1 hm
  exact sub_eq_zero.1 (multi_foc (J := fun q => S q - CL q) a b hi (hS.sub hCL))

/-- **(2.57)** (Laffont-Martimort, p. 63). At an optimal menu, for each component with `qi i > 0`,
marginal value equals the inefficient type's marginal cost plus `ν/(1 - ν)` times the marginal rent
`Φ_i = CHi - CLi`. -/
theorem equation_2_57 [DecidableEq ι] {S CL CH : (ι → ℝ) → ℝ} {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hC : ∀ q ∈ orthant ι, CL q ≤ CH q) {m : Menu (ι → ℝ)} (hm : MultiOptimal S CL CH ν m)
    {i : ι} (hi : 0 < m.qi i) {Si CLi CHi : ℝ}
    (hS : HasDerivAt (fun t => S (Function.update m.qi i t)) Si (m.qi i))
    (hCL : HasDerivAt (fun t => CL (Function.update m.qi i t)) CLi (m.qi i))
    (hCH : HasDerivAt (fun t => CH (Function.update m.qi i t)) CHi (m.qi i)) :
    Si = CHi + ν / (1 - ν) * (CHi - CLi) := by
  obtain ⟨-, ⟨a, b⟩, -⟩ := (claim_2_multi_optimal_iff h0 h1 hC).1 hm
  have h := multi_foc (J := multiVirt S CL CH ν) a b hi
    (((hS.sub hCH).const_mul (1 - ν)).sub ((hCH.sub hCL).const_mul ν))
  have := (sub_pos.2 h1).ne'
  field_simp; linarith

/-- **(2.58)** (Laffont-Martimort, p. 63). The first-best output vector of a type with cost `C`: for
each positive component, marginal value equals marginal cost. -/
theorem equation_2_58 [DecidableEq ι] {S C : (ι → ℝ) → ℝ} {q : ι → ℝ} (hq : q ∈ orthant ι)
    (hmax : ∀ x ∈ orthant ι, S x - C x ≤ S q - C q) {i : ι} (hi : 0 < q i) {Si Ci : ℝ}
    (hS : HasDerivAt (fun t => S (Function.update q i t)) Si (q i))
    (hC : HasDerivAt (fun t => C (Function.update q i t)) Ci (q i)) : Si = Ci :=
  sub_eq_zero.1 (multi_foc (J := fun q => S q - C q) hq hmax hi (hS.sub hC))

/-- **(2.59)** (Laffont-Martimort, p. 64). A pair of output vectors is part of an incentive
compatible menu iff `CH(qe) - CH(qi) ≥ CL(qe) - CL(qi)`. -/
theorem equation_2_59 {CL CH : (ι → ℝ) → ℝ} {qe qi : ι → ℝ} :
    (∃ te ti, Menu.IncentiveCompatible CL CH ⟨te, qe, ti, qi⟩) ↔
      CH qe - CH qi ≥ CL qe - CL qi := by
  constructor
  · rintro ⟨te, ti, h1, h2⟩
    simp only at h1 h2; linarith
  · intro h
    exact ⟨CL qe + (CH qi - CL qi), CH qi, by simp only; linarith, by simp only; linarith⟩

/-- **p. 64** (Laffont-Martimort). If all partial derivatives of `Φ = CH - CL` are nonnegative
(which follows from `C_{q_i θ} > 0` for all `i`), then (2.59) holds for all output vectors with
`qi ≤ qe` component by component. -/
theorem claim_2_multi_monotone [Finite ι] [DecidableEq ι] {CL CH : (ι → ℝ) → ℝ}
    {D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ q ∈ orthant ι, HasFDerivAt (fun q => CH q - CL q) (D q) q)
    (hp : ∀ q ∈ orthant ι, ∀ i, 0 ≤ D q (Pi.single i 1)) {qe qi : ι → ℝ} (h0 : qi ∈ orthant ι)
    (hle : ∀ i, qi i ≤ qe i) : CH qe - CH qi ≥ CL qe - CL qi := by
  have := Fintype.ofFinite ι
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, qi + t • (qe - qi) ∈ orthant ι := fun t ht i => by
    have := mul_nonneg ht.1 (sub_nonneg.2 (hle i))
    simpa using add_nonneg (h0 i) this
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => CH (qi + t • (qe - qi)) - CL (qi + t • (qe - qi)))
      (D (qi + t • (qe - qi)) (qe - qi)) t := fun t ht => by
    have hline : HasDerivAt (fun t : ℝ => qi + t • (qe - qi)) (qe - qi) t := by
      simpa using ((hasDerivAt_id t).smul_const (qe - qi)).const_add qi
    exact (hd _ (hmem t ht)).comp_hasDerivAt t hline
  have hnn : ∀ q ∈ orthant ι, 0 ≤ D q (qe - qi) := fun q hq => by
    have e : qe - qi = ∑ i, (qe i - qi i) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (sub_nonneg.2 (hle i)) (hp q hq i)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hg t (interior_subset ht)).deriv]; exact hnn _ (hmem t (interior_subset ht)))
  have := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at this
  linarith

/-- Surplus of the two-good example: `13 (q₀ + q₁) - (q₀² + q₀ q₁ + q₁²)/2`. -/
noncomputable def twoGoodS (q : Fin 2 → ℝ) : ℝ :=
  13 * (q 0 + q 1) - (q 0 ^ 2 + q 0 * q 1 + q 1 ^ 2) / 2

/-- Cost of the efficient type in the two-good example. -/
noncomputable def twoGoodCL (q : Fin 2 → ℝ) : ℝ :=
  q 0 + q 1 + (q 0 ^ 2 + q 0 * q 1 + q 1 ^ 2) / 2

/-- Cost of the inefficient type in the two-good example: `Φ(q) = 3 q₀ + q₁`. -/
noncomputable def twoGoodCH (q : Fin 2 → ℝ) : ℝ := twoGoodCL q + 3 * q 0 + q 1

/-- **p. 64** (Laffont-Martimort). An example with two goods, substitutes in the surplus and in the
strictly convex costs, with `ν = 1/2` and marginal costs increasing in the type for both goods. The
first-best outputs are `qs = (4, 4)` and `qbs = (7/3, 13/3)`; the optimal menu has outputs `(4, 4)`
and `(2/3, 14/3)`. The second good is distorted **upwards** (`14/3 > 13/3`), and the inefficient
type produces more of it than the efficient type (`14/3 > 4`), while (2.59) holds. -/
theorem claim_2_multi_example :
    (∀ q ∈ orthant (Fin 2), twoGoodS q - twoGoodCL q ≤
      twoGoodS ![4, 4] - twoGoodCL ![4, 4]) ∧
    (∀ q ∈ orthant (Fin 2), twoGoodS q - twoGoodCH q ≤
      twoGoodS ![7 / 3, 13 / 3] - twoGoodCH ![7 / 3, 13 / 3]) ∧
    MultiOptimal twoGoodS twoGoodCL twoGoodCH (1 / 2)
      ⟨twoGoodCL ![4, 4] + (twoGoodCH ![2 / 3, 14 / 3] - twoGoodCL ![2 / 3, 14 / 3]), ![4, 4],
        twoGoodCH ![2 / 3, 14 / 3], ![2 / 3, 14 / 3]⟩ ∧
    (![2 / 3, 14 / 3] : Fin 2 → ℝ) 1 > (![7 / 3, 13 / 3] : Fin 2 → ℝ) 1 ∧
    (![2 / 3, 14 / 3] : Fin 2 → ℝ) 1 > (![4, 4] : Fin 2 → ℝ) 1 ∧
    twoGoodCH ![4, 4] - twoGoodCH ![2 / 3, 14 / 3] ≥
      twoGoodCL ![4, 4] - twoGoodCL ![2 / 3, 14 / 3] := by
  have hq : ∀ a b : ℝ, 0 ≤ a ^ 2 + a * b + b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have hL : ∀ q ∈ orthant (Fin 2), twoGoodS q - twoGoodCL q ≤
      twoGoodS ![4, 4] - twoGoodCL ![4, 4] := fun q _ => by
    have := hq (q 0 - 4) (q 1 - 4)
    simp only [twoGoodS, twoGoodCL, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  refine ⟨hL, fun q _ => ?_, ?_, ?_, ?_, ?_⟩
  · have := hq (q 0 - 7 / 3) (q 1 - 13 / 3)
    simp only [twoGoodS, twoGoodCH, twoGoodCL, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · refine (claim_2_multi_optimal_iff (by norm_num) (by norm_num) fun q hq' => ?_).2
      ⟨⟨fun i => ?_, hL⟩, ⟨fun i => ?_, fun q _ => ?_⟩, rfl, rfl⟩
    · have h0 := hq' 0
      have h1 := hq' 1
      unfold twoGoodCH; linarith
    · fin_cases i <;> simp
    · fin_cases i <;> simp <;> norm_num
    · have := hq (q 0 - 2 / 3) (q 1 - 14 / 3)
      simp only [multiVirt, twoGoodS, twoGoodCH, twoGoodCL, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith
  · simp; norm_num
  · simp; norm_num
  · simp only [twoGoodCH, twoGoodCL, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex ante contracting: risk neutrality, and a risk-averse principal

Laffont and Martimort, Section 2.12.1 (pp. 64-66) and the ex ante part of "A Risk Averse
Principal" (pp. 68-69): (2.60)-(2.63), (2.69)-(2.74), Proposition 2.5.

* `UtilityFn v v'`: `v` differentiable with `v' > 0`, `v'` strictly decreasing, `v(0) = 0`; it is
  strictly increasing and strictly concave, and lies below its tangents. Instance: `caraUtility`.
* `claim_2_exAnte_optimal_iff`: with a risk-neutral agent the optimal menus are exactly the
  incentive compatible ones with first-best outputs and zero expected rent; `equation_2_61`,
  `equation_2_62_63` give two of them.
* `Program.optimal_riskAverse_iff`, `proposition_2_5`: with a risk-averse principal the first best
  is still attained, and the rents (2.71), (2.72) are then the only optimal ones.
-/

namespace Incentives.RentExtraction

/-- A von Neumann-Morgenstern utility function of the book: `v(0) = 0`, `v' > 0`, and `v'` strictly
decreasing (implied by `v'' < 0`). -/
structure UtilityFn (v v' : ℝ → ℝ) : Prop where
  zero : v 0 = 0
  deriv : ∀ x, HasDerivAt v (v' x) x
  pos : ∀ x, 0 < v' x
  anti : StrictAnti v'

namespace UtilityFn

variable {v v' : ℝ → ℝ}

theorem strictMono (h : UtilityFn v v') : StrictMono v := strictMono_of_hasDerivAt_pos h.deriv h.pos

theorem continuous (h : UtilityFn v v') : Continuous v :=
  continuous_iff_continuousAt.2 fun x => (h.deriv x).continuousAt

theorem strictConcaveOn (h : UtilityFn v v') : StrictConcaveOn ℝ Set.univ v := by
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ h.continuous.continuousOn ?_
  intro x _ y _ hxy
  rw [(h.deriv x).deriv, (h.deriv y).deriv]
  exact h.anti hxy

/-- `v` lies strictly below its tangents. -/
theorem lt_tangent (h : UtilityFn v v') {q x : ℝ} (hne : x ≠ q) : v x < v q + v' q * (x - q) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope v v' hlt h.continuous.continuousOn
      fun y _ => h.deriv y
    have := h.anti hc.2
    rw [hce, lt_div_iff₀ (by linarith)] at this
    linarith
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope v v' hgt h.continuous.continuousOn
      fun y _ => h.deriv y
    have := h.anti hc.1
    rw [hce, div_lt_iff₀ (by linarith)] at this
    linarith

theorem le_tangent (h : UtilityFn v v') (q x : ℝ) : v x ≤ v q + v' q * (x - q) := by
  rcases eq_or_ne x q with rfl | hne
  · simp
  · exact (h.lt_tangent hne).le

/-- Jensen's inequality for two outcomes. -/
theorem jensen (h : UtilityFn v v') {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (x y : ℝ) :
    ν * v x + (1 - ν) * v y ≤ v (ν * x + (1 - ν) * y) ∧
      (x ≠ y → ν * v x + (1 - ν) * v y < v (ν * x + (1 - ν) * y)) := by
  have hs : x ≠ y → ν * v x + (1 - ν) * v y < v (ν * x + (1 - ν) * y) := fun hne => by
    have := h.strictConcaveOn.2 (Set.mem_univ x) (Set.mem_univ y) hne h0 (sub_pos.2 h1)
      (by ring)
    simpa only [smul_eq_mul] using this
  refine ⟨?_, hs⟩
  rcases eq_or_ne x y with rfl | hne
  · exact le_of_eq (by rw [show ν * x + (1 - ν) * x = x by ring]; ring)
  · exact (hs hne).le

end UtilityFn

/-- The constant absolute risk aversion utility `u(x) = (1 - exp(-r x))/r`, `r > 0` (p. 67). -/
theorem caraUtility {r : ℝ} (hr : 0 < r) :
    UtilityFn (fun x => (1 - Real.exp (-r * x)) / r) (fun x => Real.exp (-r * x)) := by
  refine ⟨by simp, fun x => ?_, fun x => Real.exp_pos _, fun x y hxy => ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => -r * x) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    convert (h1.exp.const_sub 1).div_const r using 1
    field_simp
  · exact Real.exp_lt_exp.2 (by nlinarith)

namespace Program

variable {Q : Type*} {P : Program Q}

/-- The expected utility of a principal with utility function `v` over the gains `S(q) - t`. -/
def payoffV (P : Program Q) (v : ℝ → ℝ) (K : RentContract Q) : ℝ :=
  P.ν * v (P.We K.qe - K.Ue) + (1 - P.ν) * v (P.Wi K.qi - K.Ui)

/-- **Risk-averse principal, ex ante contracting**, general form of Proposition 2.5. Let `Φ` be the
surplus difference between the types (private values, `k = 1`) and let `a`, `b` be first-best
outputs. Then a contract maximises the principal's expected utility among all incentive feasible
contracts satisfying (2.60) iff both outputs are first-best and the rents are
`Ue = (1 - ν)(We(a) - Wi(b))`, `Ui = -ν (We(a) - Wi(b))`. -/
theorem optimal_riskAverse_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) (hpv : P.PrivateValues 1)
    {v v' : ℝ → ℝ} (hv : UtilityFn v v') {a b : Q} (ha : P.ArgMax P.We a) (hb : P.ArgMax P.Wi b)
    {K : RentContract Q} :
    IsBest (P.Feasible (exAnte P.ν 0)) (P.payoffV v) K ↔
      P.ArgMax P.We K.qe ∧ P.ArgMax P.Wi K.qi ∧ K.Ue = (1 - P.ν) * (P.We a - P.Wi b) ∧
        K.Ui = -P.ν * (P.We a - P.Wi b) := by
  have hν := sub_pos.2 h1
  set FB := P.ν * P.We a + (1 - P.ν) * P.Wi b with hFB
  have hfeas : ∀ x y, P.ArgMax P.We x → P.ArgMax P.Wi y → P.Feasible (exAnte P.ν 0)
      ⟨(1 - P.ν) * (P.We a - P.Wi b), x, -P.ν * (P.We a - P.Wi b), y⟩ := by
    intro x y hx hy
    have e1 : P.We x = P.We a := le_antisymm (ha.2 x hx.1) (hx.2 a ha.1)
    have e2 : P.Wi y = P.Wi b := le_antisymm (hb.2 y hy.1) (hy.2 b hb.1)
    have a1 := hx.2 y hy.1
    have a2 := hy.2 x hx.1
    rw [hpv.2 y hy.1, one_mul] at a1
    have a3 := hpv.2 x hx.1
    refine ⟨⟨hx.1, hy.1⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · simp only [exAnte]; linarith
  have hval : ∀ x y, P.ArgMax P.We x → P.ArgMax P.Wi y →
      P.payoffV v ⟨(1 - P.ν) * (P.We a - P.Wi b), x, -P.ν * (P.We a - P.Wi b), y⟩ = v FB := by
    intro x y hx hy
    have e1 : P.We x = P.We a := le_antisymm (ha.2 x hx.1) (hx.2 a ha.1)
    have e2 : P.Wi y = P.Wi b := le_antisymm (hb.2 y hy.1) (hy.2 b hb.1)
    simp only [payoffV]
    rw [e1, e2, show P.We a - (1 - P.ν) * (P.We a - P.Wi b) = FB by rw [hFB]; ring,
      show P.Wi b - -P.ν * (P.We a - P.Wi b) = FB by rw [hFB]; ring]
    ring
  have hmean : ∀ K', P.Feasible (exAnte P.ν 0) K' →
      P.ν * (P.We K'.qe - K'.Ue) + (1 - P.ν) * (P.Wi K'.qi - K'.Ui) ≤ FB := by
    intro K' hK'
    have b1 := mul_le_mul_of_nonneg_left (ha.2 _ hK'.1.1) h0.le
    have b2 := mul_le_mul_of_nonneg_left (hb.2 _ hK'.1.2) hν.le
    have b3 := hK'.2.2
    simp only [exAnte] at b3
    rw [hFB]; linarith
  constructor
  · rintro ⟨hf, hmax⟩
    have h2 := hmax _ (hfeas a b ha hb)
    rw [hval a b ha hb] at h2
    obtain ⟨j1, j2⟩ := hv.jensen h0 h1 (P.We K.qe - K.Ue) (P.Wi K.qi - K.Ui)
    have h3 := hmean K hf
    have h4 := hv.strictMono.monotone h3
    have heq : P.We K.qe - K.Ue = P.Wi K.qi - K.Ui := by
      by_contra hne
      have := j2 hne
      unfold payoffV at h2; linarith
    have hFB' : P.ν * (P.We K.qe - K.Ue) + (1 - P.ν) * (P.Wi K.qi - K.Ui) = FB := by
      refine le_antisymm h3 ?_
      by_contra hc
      have := hv.strictMono (not_le.1 hc)
      unfold payoffV at h2; linarith
    have b1 := mul_nonneg h0.le (sub_nonneg.2 (ha.2 _ hf.1.1))
    have b2 := mul_nonneg hν.le (sub_nonneg.2 (hb.2 _ hf.1.2))
    have b3 := hf.2.2
    simp only [exAnte] at b3
    have c1 : P.ν * (P.We a - P.We K.qe) = 0 := by linarith
    have c2 : (1 - P.ν) * (P.Wi b - P.Wi K.qi) = 0 := by linarith
    have d1 := (mul_eq_zero.1 c1).resolve_left h0.ne'
    have d2 := (mul_eq_zero.1 c2).resolve_left hν.ne'
    have d3 : P.ν * K.Ue + (1 - P.ν) * K.Ui = 0 := by linarith
    refine ⟨⟨hf.1.1, fun x hx => (ha.2 x hx).trans (by linarith)⟩,
      ⟨hf.1.2, fun x hx => (hb.2 x hx).trans (by linarith)⟩, ?_, ?_⟩
    · have d4 : K.Ue - K.Ui = P.We a - P.Wi b := by linarith
      rw [← d4]; linear_combination d3
    · have d4 : K.Ue - K.Ui = P.We a - P.Wi b := by linarith
      rw [← d4]; linear_combination d3
  · rintro ⟨h2, h3, h4, h5⟩
    obtain ⟨Ue, x, Ui, y⟩ := K
    simp only at h2 h3 h4 h5
    subst h4; subst h5
    refine ⟨hfeas x y h2 h3, fun K' hK' => ?_⟩
    rw [hval x y h2 h3]
    exact ((hv.jensen h0 h1 _ _).1).trans (hv.strictMono.monotone (hmean K' hK'))

end Program

namespace BasicModel

variable (M : BasicModel)

/-- Menus that are incentive compatible and satisfy an ex ante participation condition `A` on the
two rents. -/
def ExAnteFeasible (A : ℝ → ℝ → Prop) (m : Menu ℝ) : Prop :=
  m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) A

/-- The first-best expected surplus. -/
noncomputable def firstBestValue : ℝ :=
  M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qH - M.θH * M.qH)

variable {M}

/-- **Section 2.12.1** (Laffont-Martimort, pp. 64-65), complete form. If the contract is signed ex
ante and the agent is risk neutral, the optimal menus are exactly the incentive compatible menus
with the first-best outputs `(qL, qH)` and zero expected rent; they give the principal the
first-best expected surplus. -/
theorem claim_2_exAnte_optimal_iff {m : Menu ℝ} :
    (IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ↔ m.qe = M.qL ∧ m.qi = M.qH ∧
      m.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q) ∧
        M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) = 0) ∧
      (IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m → M.payoff m = M.firstBestValue) := by
  have h := Program.optimal_exAnte_iff (P := M.prog) M.ν_pos M.ν_lt M.prog_privateValues one_pos
    (u0 := 0) (K := m.toRent (fun q => M.θL * q) (fun q => M.θH * q))
  have h' : IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ↔ _ :=
    Menu.isOptimal_iff (Set.Ici 0) M.S M.S (fun q => M.θL * q) (fun q => M.θH * q) M.ν
      (exAnte M.ν 0) m
  have key : IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ↔ m.qe = M.qL ∧ m.qi = M.qH ∧
      m.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q) ∧
        M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) = 0 := by
    rw [h']
    refine h.trans ?_
    rw [prog_We_max_iff, prog_Wi_max_iff,
      Menu.incentiveCompatible_iff (Set.Ici 0) M.S M.S (fun q => M.θL * q) (fun q => M.θH * q) M.ν]
    rfl
  refine ⟨key, fun hm => ?_⟩
  obtain ⟨e1, e2, -, e3⟩ := key.1 hm
  rw [equation_2_19, e3, e1, e2, sub_zero]; rfl

/-- **(2.61)** (Laffont-Martimort, p. 65). The rents `(1 - ν) Δθ qH` and `-ν Δθ qH` with the
first-best outputs form an optimal ex ante contract; when `qH > 0` the agent gains if efficient
and loses if inefficient. -/
theorem equation_2_61 :
    IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff
      ⟨(1 - M.ν) * (M.Δθ * M.qH) + M.θL * M.qL, M.qL,
        -(M.ν * (M.Δθ * M.qH)) + M.θH * M.qH, M.qH⟩ ∧
      (0 < M.qH → 0 < (1 - M.ν) * (M.Δθ * M.qH) ∧ -(M.ν * (M.Δθ * M.qH)) < 0) := by
  have hmul := mul_le_mul_of_nonneg_left (claim_2_firstBest_order (M := M)).1 M.Δθ_pos.le
  refine ⟨claim_2_exAnte_optimal_iff.1.2 ⟨rfl, rfl, ⟨?_, ?_⟩, by ring⟩, fun h => ?_⟩
  · simp only [Δθ]; linarith
  · simp only [Δθ] at hmul ⊢; linarith
  · have := mul_pos M.Δθ_pos h
    exact ⟨mul_pos M.one_sub_ν_pos this, neg_neg_of_pos (mul_pos M.ν_pos this)⟩

/-- **(2.62), (2.63) and p. 65** (Laffont-Martimort). Selling the firm: with transfers
`te = S(qL) - T`, `ti = S(qH) - T` both incentive constraints are strict (when `qH > 0`), and with
`T` equal to the first-best expected surplus the ex ante participation constraint binds and the menu
is optimal. -/
theorem equation_2_62_63 (h : 0 < M.qH) (T : ℝ) :
    ((M.S M.qL - T) - M.θL * M.qL > (M.S M.qH - T) - M.θL * M.qH ∧
      (M.S M.qH - T) - M.θH * M.qH > (M.S M.qL - T) - M.θH * M.qL) ∧
      (T = M.firstBestValue → IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff
        ⟨M.S M.qL - T, M.qL, M.S M.qH - T, M.qH⟩) := by
  have hne := qH_lt_qL h
  have h1 := (M.surplus.net M.θL).max_strict M.qL_spec M.qH_nonneg hne.ne
  have h2 := (M.surplus.net M.θH).max_strict M.qH_spec M.qL_nonneg hne.ne'
  refine ⟨⟨by linarith, by linarith⟩, fun hT => ?_⟩
  refine claim_2_exAnte_optimal_iff.1.2 ⟨rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · simp only; linarith
  · simp only; linarith
  · simp only; rw [hT, firstBestValue]; ring

/-- **(2.69)-(2.72)** (Laffont-Martimort, p. 68). The system "the principal is fully insured and the
expected rent is zero" has exactly one solution in the rents. -/
theorem equation_2_71_72 {Ue Ui : ℝ} :
    (M.S M.qL - M.θL * M.qL - Ue = M.S M.qH - M.θH * M.qH - Ui ∧
      M.ν * Ue + (1 - M.ν) * Ui = 0) ↔
    Ue = (1 - M.ν) * (M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)) ∧
      Ui = -M.ν * (M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination h2 - (1 - M.ν) * h1
    · linear_combination h2 + M.ν * h1
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- **(2.73), (2.74)** (Laffont-Martimort, p. 68). The first-best rents satisfy both incentive
constraints, strictly when `qH > 0`: `Δθ qH < Ue - Ui < Δθ qL`. -/
theorem equation_2_73_74 (h : 0 < M.qH) :
    let D := M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)
    (1 - M.ν) * D - -M.ν * D = D ∧ D > M.Δθ * M.qH ∧ -M.ν * D - (1 - M.ν) * D > -(M.Δθ * M.qL) := by
  intro D
  have hne := qH_lt_qL h
  have h1 := (M.surplus.net M.θL).max_strict M.qL_spec M.qH_nonneg hne.ne
  have h2 := (M.surplus.net M.θH).max_strict M.qH_spec M.qL_nonneg hne.ne'
  refine ⟨by ring, ?_, ?_⟩
  · simp only [D, Δθ]; linarith
  · rw [show -M.ν * D - (1 - M.ν) * D = -D by ring]
    simp only [D, Δθ]; linarith

/-- **Proposition 2.5** (Laffont-Martimort, p. 69). If the principal is risk averse, with utility
`v(S(q) - t)`, and contracts ex ante with a risk-neutral agent, then there is exactly one optimal
incentive feasible menu. It has the first-best outputs, the rents (2.71), (2.72), and gives the
principal the sure payoff equal to the first-best expected surplus; its transfers are those of the
sale of the firm, `te = S(qL) - T`, `ti = S(qH) - T`, `T = firstBestValue`. -/
theorem proposition_2_5 {v v' : ℝ → ℝ} (hv : UtilityFn v v') {m : Menu ℝ} :
    IsBest (M.ExAnteFeasible (exAnte M.ν 0))
      (fun m => M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti)) m ↔
      m = ⟨M.S M.qL - M.firstBestValue, M.qL, M.S M.qH - M.firstBestValue, M.qH⟩ := by
  have h := Program.optimal_riskAverse_iff (P := M.prog) M.ν_pos M.ν_lt M.prog_privateValues hv
    (M.prog_We_max_iff.2 rfl) (M.prog_Wi_max_iff.2 rfl)
    (K := m.toRent (fun q => M.θL * q) (fun q => M.θH * q))
  have hpay : ∀ m : Menu ℝ, M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti) =
      M.prog.payoffV v (m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) := fun m => by
    simp only [Program.payoffV, prog, Menu.program, Menu.toRent]
    congr 3 <;> ring
  have hiff : IsBest (M.ExAnteFeasible (exAnte M.ν 0))
      (fun m => M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti)) m ↔
      IsBest (M.prog.Feasible (exAnte M.ν 0)) (M.prog.payoffV v)
        (m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) := by
    have hfe : ∀ m, M.ExAnteFeasible (exAnte M.ν 0) m ↔ M.prog.Feasible (exAnte M.ν 0)
        (m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) := fun m =>
      Menu.feasible_iff (Set.Ici 0) M.S M.S (fun q => M.θL * q) (fun q => M.θH * q) M.ν _ m
    refine and_congr (hfe m) ⟨fun h K hK => ?_, fun h m' hm' => ?_⟩
    · have := h (Menu.ofRent (fun q => M.θL * q) (fun q => M.θH * q) K)
        ((hfe _).2 (by rw [Menu.toRent_ofRent]; exact hK))
      simp only [hpay, Menu.toRent_ofRent] at this
      exact this
    · simp only [hpay]
      exact h _ ((hfe m').1 hm')
  refine hiff.trans (h.trans ?_)
  rw [prog_We_max_iff, prog_Wi_max_iff]
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only [Menu.toRent, prog, Menu.program, Menu.mk.injEq, firstBestValue]
  constructor
  · rintro ⟨rfl, rfl, h1, h2⟩
    exact ⟨by linear_combination h1, rfl, by linear_combination h2, rfl⟩
  · rintro ⟨h1, rfl, h2, rfl⟩
    exact ⟨rfl, rfl, by linear_combination h1, by linear_combination h2⟩

/-- **p. 69** (Laffont-Martimort). The rents (2.71), (2.72) are those obtained by selling the firm
at the price `T` equal to the first-best expected surplus, and the principal is then fully insured.
-/
theorem claim_2_residual_claimant_rents :
    let D := M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)
    (M.S M.qL - M.firstBestValue) - M.θL * M.qL = (1 - M.ν) * D ∧
      (M.S M.qH - M.firstBestValue) - M.θH * M.qH = -M.ν * D ∧
      M.S M.qL - (M.S M.qL - M.firstBestValue) = M.S M.qH - (M.S M.qH - M.firstBestValue) := by
  intro D
  simp only [D, firstBestValue]
  exact ⟨by ring, by ring, by ring⟩

end BasicModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A risk-averse principal with ex post participation constraints

Laffont and Martimort, Section 2.12.2, p. 69, (2.75).

The principal has utility `v(S(q) - t)`; the agent learns his type before contracting, so the
constraints are (2.20)-(2.23).

* `raObjective`: the reduced objective `ν v(S(qL) - θL qL - Δθ q) + (1 - ν) v(S(q) - θH q)`.
* `claim_2_interim_riskAverse_iff`: a menu is optimal among all incentive feasible menus iff the
  efficient type produces `qL`, the inefficient type's output maximises `raObjective`, and the rents
  are `Δθ qi` and `0`; `claim_2_interim_riskAverse_existsUnique`.
* `equation_2_75`: the first-order condition, `qi < qH`, the comparison of the payoffs in the two
  states, and the distortion smaller than under risk neutrality;
  `claim_2_interim_output_larger`: the output exceeds the risk-neutral `qSB`.
-/

namespace Incentives.RentExtraction

namespace BasicModel

variable (M : BasicModel)

/-- The principal's expected utility from a menu. -/
def raPayoff (v : ℝ → ℝ) (m : Menu ℝ) : ℝ :=
  M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti)

/-- The reduced objective in the inefficient type's output. -/
noncomputable def raObjective (v : ℝ → ℝ) (q : ℝ) : ℝ :=
  M.ν * v (M.S M.qL - M.θL * M.qL - M.Δθ * q) + (1 - M.ν) * v (M.S q - M.θH * q)

variable {M}

theorem raObjective_continuousOn {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    ContinuousOn (M.raObjective v) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun q => M.S q - M.θH * q) (Set.Ici 0) := (M.surplus.net M.θH).cont
  exact ((hv.continuous.comp (by fun_prop)).continuousOn.const_smul M.ν).add
    ((hv.continuous.comp_continuousOn h1).const_smul (1 - M.ν))

/-- The reduced objective is strictly concave. -/
theorem raObjective_strictConcaveOn {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    StrictConcaveOn ℝ (Set.Ici 0) (M.raObjective v) := by
  refine ⟨convex_Ici 0, fun x hx y hy hne a b ha hb hab => ?_⟩
  have h1 := (M.surplus.net M.θH).strictConcaveOn.2 hx hy hne ha hb hab
  have h2 := hv.strictConcaveOn.concaveOn.2 (Set.mem_univ (M.S x - M.θH * x))
    (Set.mem_univ (M.S y - M.θH * y)) ha.le hb.le hab
  have h3 := hv.strictConcaveOn.concaveOn.2
    (Set.mem_univ (M.S M.qL - M.θL * M.qL - M.Δθ * x))
    (Set.mem_univ (M.S M.qL - M.θL * M.qL - M.Δθ * y)) ha.le hb.le hab
  simp only [smul_eq_mul] at h1 h2 h3 ⊢
  have h4 := h2.trans_lt (hv.strictMono h1)
  have e : a * (M.S M.qL - M.θL * M.qL - M.Δθ * x) + b * (M.S M.qL - M.θL * M.qL - M.Δθ * y) =
      M.S M.qL - M.θL * M.qL - M.Δθ * (a * x + b * y) := by
    linear_combination (M.S M.qL - M.θL * M.qL) * hab
  rw [e] at h3
  unfold raObjective
  have h5 := mul_le_mul_of_nonneg_left h3 M.ν_pos.le
  have h6 := mul_lt_mul_of_pos_left h4 M.one_sub_ν_pos
  nlinarith

theorem raObjective_deriv {v v' : ℝ → ℝ} (hv : UtilityFn v v') {q : ℝ} (hq : 0 < q) :
    HasDerivAt (M.raObjective v)
      (M.ν * (v' (M.S M.qL - M.θL * M.qL - M.Δθ * q) * -M.Δθ) +
        (1 - M.ν) * (v' (M.S q - M.θH * q) * (M.S' q - M.θH))) q := by
  have h1 : HasDerivAt (fun q => M.S M.qL - M.θL * M.qL - M.Δθ * q) (-M.Δθ) q := by
    simpa using ((hasDerivAt_id q).const_mul M.Δθ).const_sub (M.S M.qL - M.θL * M.qL)
  exact (((hv.deriv _).comp q h1).const_mul M.ν).add
    (((hv.deriv _).comp q ((M.surplus.net M.θH).deriv q hq)).const_mul (1 - M.ν))

/-- The reduced objective strictly decreases beyond the first-best output `qH`. -/
theorem raObjective_lt_of_gt {v v' : ℝ → ℝ} (hv : UtilityFn v v') {q : ℝ} (hq : M.qH < q) :
    M.raObjective v q < M.raObjective v M.qH := by
  have h1 := hv.strictMono ((M.surplus.net M.θH).max_strict M.qH_spec
    (M.qH_nonneg.trans hq.le) hq.ne')
  have h2 : v (M.S M.qL - M.θL * M.qL - M.Δθ * q) <
      v (M.S M.qL - M.θL * M.qL - M.Δθ * M.qH) :=
    hv.strictMono (by linarith [mul_lt_mul_of_pos_left hq M.Δθ_pos])
  have h3 := mul_lt_mul_of_pos_left h1 M.one_sub_ν_pos
  have h4 := mul_lt_mul_of_pos_left h2 M.ν_pos
  unfold raObjective; linarith

theorem raObjective_max_le {v v' : ℝ → ℝ} (hv : UtilityFn v v') {q : ℝ}
    (hm : OutputMax (M.raObjective v) q) : q ≤ M.qH := by
  by_contra hc
  exact absurd (hm.2 _ M.qH_nonneg) (not_le.2 (raObjective_lt_of_gt hv (not_le.1 hc)))

theorem raObjective_exists_max {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    ∃ q, OutputMax (M.raObjective v) q := by
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 M.qH_nonneg)
    ((raObjective_continuousOn (M := M) hv).mono fun y hy => hy.1)
  refine ⟨q, hq.1, fun x hx => ?_⟩
  rcases le_or_gt x M.qH with h | h
  · exact hmax ⟨hx, h⟩
  · exact (raObjective_lt_of_gt hv h).le.trans (hmax ⟨M.qH_nonneg, le_rfl⟩)

theorem raObjective_max_unique {v v' : ℝ → ℝ} (hv : UtilityFn v v') {x y : ℝ}
    (hx : OutputMax (M.raObjective v) x) (hy : OutputMax (M.raObjective v) y) : x = y := by
  by_contra hne
  have hm := (raObjective_strictConcaveOn (M := M) hv).2 (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hy.1)
    hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  have h1 := hx.2 (1 / 2 * x + 1 / 2 * y) (by linarith [hx.1, hy.1])
  have h2 := hy.2 x hx.1
  linarith

/-- **p. 69** (Laffont-Martimort), complete form. With a risk-averse principal and ex post
participation constraints, a menu is optimal among all incentive feasible menus iff `qe = qL`, `qi`
maximises the reduced objective, and (2.20), (2.23) bind: `te = θL qL + Δθ qi`, `ti = θH qi`. -/
theorem claim_2_interim_riskAverse_iff {v v' : ℝ → ℝ} (hv : UtilityFn v v') {m : Menu ℝ} :
    IsBest M.IncentiveFeasible (M.raPayoff v) m ↔ OutputMax (M.raObjective v) m.qi ∧
      m.qe = M.qL ∧ m.te = M.θL * M.qL + M.Δθ * m.qi ∧ m.ti = M.θH * m.qi := by
  have hub : ∀ m, M.IncentiveFeasible m → m.te - M.θL * m.qe ≥ M.Δθ * m.qi ∧
      m.ti - M.θH * m.qi ≥ 0 := fun m hf =>
    ⟨(equation_2_18.2 hf).1, (definition_2_2.1 hf).2.2.2⟩
  have hle : ∀ m, M.IncentiveFeasible m → M.raPayoff v m ≤ M.raObjective v m.qi := by
    intro m hf
    obtain ⟨h1, h2⟩ := hub m hf
    have h3 := M.qL_spec.2 m.qe hf.1.1
    simp only at h3
    have a := mul_le_mul_of_nonneg_left (hv.strictMono.monotone (show M.S m.qe - m.te ≤
      M.S M.qL - M.θL * M.qL - M.Δθ * m.qi by linarith)) M.ν_pos.le
    have b := mul_le_mul_of_nonneg_left (hv.strictMono.monotone (show M.S m.qi - m.ti ≤
      M.S m.qi - M.θH * m.qi by linarith)) M.one_sub_ν_pos.le
    unfold raPayoff raObjective; linarith
  have hcand : ∀ q, 0 ≤ q → q ≤ M.qH →
      M.IncentiveFeasible ⟨M.θL * M.qL + M.Δθ * q, M.qL, M.θH * q, q⟩ ∧
      M.raPayoff v ⟨M.θL * M.qL + M.Δθ * q, M.qL, M.θH * q, q⟩ = M.raObjective v q := by
    intro q h0 h1
    have a := mul_nonneg M.Δθ_pos.le h0
    have b := mul_le_mul_of_nonneg_left (h1.trans claim_2_firstBest_order.1) M.Δθ_pos.le
    refine ⟨definition_2_2.2 ⟨⟨M.qL_nonneg, h0⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only [Δθ]; linarith
    · simp only [Δθ] at b ⊢; linarith
    · simp only; linarith
    · simp only; linarith
    · simp only [raPayoff, raObjective]
      rw [show M.S M.qL - (M.θL * M.qL + M.Δθ * q) = M.S M.qL - M.θL * M.qL - M.Δθ * q by ring]
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨p, hp⟩ := raObjective_exists_max (M := M) hv
    obtain ⟨c1, c2⟩ := hcand p hp.1 (raObjective_max_le hv hp)
    have d1 := hmax _ c1
    rw [c2] at d1
    have d2 := hle m hf
    have hqi : OutputMax (M.raObjective v) m.qi :=
      ⟨hf.1.2, fun x hx => (hp.2 x hx).trans (d1.trans d2)⟩
    have heq : M.raPayoff v m = M.raObjective v m.qi := le_antisymm d2 ((hp.2 _ hf.1.2).trans d1)
    obtain ⟨h1, h2⟩ := hub m hf
    have h3 := M.qL_spec.2 m.qe hf.1.1
    simp only at h3
    have a : M.S m.qe - m.te ≤ M.S M.qL - M.θL * M.qL - M.Δθ * m.qi := by linarith
    have b : M.S m.qi - m.ti ≤ M.S m.qi - M.θH * m.qi := by linarith
    have a' := mul_le_mul_of_nonneg_left (hv.strictMono.monotone a) M.ν_pos.le
    have b' := mul_le_mul_of_nonneg_left (hv.strictMono.monotone b) M.one_sub_ν_pos.le
    unfold raPayoff raObjective at heq
    have a2 : M.S m.qe - m.te = M.S M.qL - M.θL * M.qL - M.Δθ * m.qi := by
      refine le_antisymm a (not_lt.1 fun hc => ?_)
      linarith [mul_lt_mul_of_pos_left (hv.strictMono hc) M.ν_pos]
    have b2 : M.S m.qi - m.ti = M.S m.qi - M.θH * m.qi := by
      refine le_antisymm b (not_lt.1 fun hc => ?_)
      linarith [mul_lt_mul_of_pos_left (hv.strictMono hc) M.one_sub_ν_pos]
    have hqe : m.qe = M.qL := by
      by_contra hne
      have := (M.surplus.net M.θL).max_strict M.qL_spec hf.1.1 hne
      linarith
    exact ⟨hqi, hqe, by rw [hqe] at a2; linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨c1, c2⟩ := hcand m.qi h1.1 (raObjective_max_le hv h1)
    obtain ⟨te, qe, ti, qi⟩ := m
    simp only at h1 h2 h3 h4 c1 c2
    subst h2; subst h3; subst h4
    exact ⟨c1, fun m' hm' => by rw [c2]; exact (hle m' hm').trans (h1.2 _ hm'.1.2)⟩

/-- Existence and uniqueness of the optimal menu of a risk-averse principal. -/
theorem claim_2_interim_riskAverse_existsUnique {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    ∃! m, IsBest M.IncentiveFeasible (M.raPayoff v) m := by
  obtain ⟨p, hp⟩ := raObjective_exists_max (M := M) hv
  refine ⟨⟨M.θL * M.qL + M.Δθ * p, M.qL, M.θH * p, p⟩,
    (claim_2_interim_riskAverse_iff hv).2 ⟨hp, rfl, rfl, rfl⟩, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := (claim_2_interim_riskAverse_iff hv).1 hm
  have := raObjective_max_unique hv h1 hp
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only at this h2 h3 h4
  subst this; subst h2; subst h3; subst h4; rfl

/-- **p. 69** (Laffont-Martimort): for `0 ≤ q < qL` the principal's payoff `S(q) - θH q` in the bad
state is smaller than his payoff `S(qL) - θL qL - Δθ q` in the good state. -/
theorem claim_2_payoff_states {q : ℝ} (h0 : 0 ≤ q) (h : q ≠ M.qL) :
    M.S q - M.θH * q < M.S M.qL - M.θL * M.qL - M.Δθ * q := by
  have := (M.surplus.net M.θL).max_strict M.qL_spec h0 h
  simp only [Δθ] at this ⊢; linarith

/-- **(2.75)** (Laffont-Martimort, p. 69). At an optimal menu of a risk-averse principal with
`qi > 0`: no distortion for the efficient type, `qi < qH`, and
`S'(qi) = θH + ν v'(Ve)/((1 - ν) v'(Vi)) Δθ`, where `Ve > Vi` are the payoffs in the good and the
bad state. The distortion on the right is strictly between zero and its risk-neutral value
`ν/(1 - ν) Δθ`. -/
theorem equation_2_75 {v v' : ℝ → ℝ} (hv : UtilityFn v v') {m : Menu ℝ}
    (hm : IsBest M.IncentiveFeasible (M.raPayoff v) m) (hpos : 0 < m.qi) :
    let Ve := M.S M.qL - M.θL * M.qL - M.Δθ * m.qi
    let Vi := M.S m.qi - M.θH * m.qi
    m.qe = M.qL ∧ m.qi < M.qH ∧ Vi < Ve ∧
      M.S' m.qi = M.θH + M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ ∧
      0 < M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ ∧
      M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ < M.ν / (1 - M.ν) * M.Δθ := by
  intro Ve Vi
  obtain ⟨h1, h2, -, -⟩ := (claim_2_interim_riskAverse_iff hv).1 hm
  have hν := M.one_sub_ν_pos
  have hvi := hv.pos Vi
  have hve := hv.pos Ve
  have hle := raObjective_max_le hv h1
  have hH : 0 < M.qH := hpos.trans_le hle
  have hfoc := IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset (Ici_mem_nhds hpos)
    fun y hy => h1.2 y hy) (raObjective_deriv hv hpos)
  change M.ν * (v' Ve * -M.Δθ) + (1 - M.ν) * (v' Vi * (M.S' m.qi - M.θH)) = 0 at hfoc
  have hS : M.S' m.qi = M.θH + M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ := by
    field_simp; linarith
  have hpos2 : 0 < M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ :=
    mul_pos (div_pos (mul_pos M.ν_pos hve) (mul_pos hν hvi)) M.Δθ_pos
  have hlt : m.qi < M.qH := (M.surplus.net M.θH).lt_max_of_deriv_pos M.qH_spec hpos (by linarith)
  have hV : Vi < Ve := claim_2_payoff_states hpos.le (hlt.trans (qH_lt_qL hH)).ne
  refine ⟨h2, hlt, hV, hS, hpos2, mul_lt_mul_of_pos_right ?_ M.Δθ_pos⟩
  rw [div_lt_div_iff₀ (mul_pos hν hvi) hν]
  have := mul_lt_mul_of_pos_left (hv.anti hV) (mul_pos M.ν_pos hν)
  linarith

/-- **p. 69** (Laffont-Martimort). A risk-averse principal asks for strictly more output from the
inefficient type than a risk-neutral one: `qSB < qi`, whenever `qSB > 0`. In particular
`qi > 0`. -/
theorem claim_2_interim_output_larger {v v' : ℝ → ℝ} (hv : UtilityFn v v') {m : Menu ℝ}
    (hm : IsBest M.IncentiveFeasible (M.raPayoff v) m) (h : 0 < M.qSB) : M.qSB < m.qi := by
  obtain ⟨h1, -, -, -⟩ := (claim_2_interim_riskAverse_iff hv).1 hm
  have hL : M.qSB < M.qL := qSB_lt_qL.2 (h.trans_le qSB_lt_qL.1)
  -- the derivative of the reduced objective is positive on `(0, qSB]`
  have hder : ∀ q, 0 < q → q ≤ M.qSB → 0 < M.ν * (v' (M.S M.qL - M.θL * M.qL - M.Δθ * q) * -M.Δθ) +
      (1 - M.ν) * (v' (M.S q - M.θH * q) * (M.S' q - M.θH)) := by
    intro q h0 hq
    have hS : M.ν / (1 - M.ν) * M.Δθ ≤ M.S' q - M.θH := by
      have e := equation_2_28 h
      rcases hq.lt_or_eq with hlt | rfl
      · linarith [M.surplus.anti h0 h hlt]
      · linarith
    have hv1 := hv.anti (claim_2_payoff_states h0.le (hq.trans_lt hL).ne)
    have hS' : M.ν * M.Δθ ≤ (1 - M.ν) * (M.S' q - M.θH) := by
      have := mul_le_mul_of_nonneg_left hS M.one_sub_ν_pos.le
      have e : (1 - M.ν) * (M.ν / (1 - M.ν) * M.Δθ) = M.ν * M.Δθ := by
        have := M.one_sub_ν_pos.ne'
        field_simp
      linarith
    have a := mul_le_mul_of_nonneg_left hS' (hv.pos (M.S q - M.θH * q)).le
    have b := mul_lt_mul_of_pos_right hv1 (mul_pos M.ν_pos M.Δθ_pos)
    nlinarith
  have hmono : StrictMonoOn (M.raObjective v) (Set.Icc 0 M.qSB) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((raObjective_continuousOn hv).mono fun y hy => hy.1) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(raObjective_deriv hv hx.1).deriv]
    exact hder x hx.1 hx.2.le
  rcases lt_trichotomy m.qi M.qSB with hc | hc | hc
  · exact absurd (h1.2 _ h.le) (not_le.2 (hmono ⟨h1.1, hc.le⟩ ⟨h.le, le_rfl⟩ hc))
  · have h1' := h1
    rw [hc] at h1'
    have hfoc := IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset (Ici_mem_nhds h)
      fun y hy => h1'.2 y hy) (raObjective_deriv hv h)
    exact absurd hfoc (hder _ h le_rfl).ne'
  · exact hc

end BasicModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A risk-averse agent and ex ante contracting

Laffont and Martimort, Section 2.12.2 (pp. 66-67) and Appendix 2.2 (p. 90): (2.64), (2.65),
Proposition 2.4, (2.152)-(2.158).

The agent evaluates the ex post rents by `u`, and accepts if `ν u(Ue) + (1 - ν) u(Ui) ≥ 0`.

* `expRent ν u d`: the least expected rent `ν Ue + (1 - ν) Ui` at which the agent accepts a spread
  `Ue - Ui = d`: the risk premium. It is nonnegative, convex, differentiable, with derivative
  `rentSlope ν u d`, `0 < rentSlope < ν` for `d > 0`, and zero derivative at `d = 0`.
* `proposition_2_4_optimal_iff`: the optimal menus are exactly those with `qe = qL`, `qi`
  maximising `(1 - ν)(S(q) - θH q) - expRent(Δθ q)`, and both (2.20) and (2.64) binding.
* `proposition_2_4_existsUnique`, `proposition_2_4`: existence, uniqueness and all the properties
  claimed. The inefficient type is never shut down, without any Inada condition, as long as
  `qH > 0`.
* `equation_2_153_156`, `equation_2_152`: the multipliers of Appendix 2.2, and optimality for the
  Lagrangian over all contracts.
-/

namespace Incentives.RentExtraction

/-- The derivative of a utility function is continuous. -/
theorem UtilityFn.deriv_continuous {u u' : ℝ → ℝ} (h : UtilityFn u u') : Continuous u' := by
  have key : ∀ x a, a < u' x → ∀ᶠ y in nhds x, a < u' y := by
    intro x a ha
    have h1 : Filter.Tendsto (fun h => h⁻¹ • (u (x + h) - u x)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (u' x)) :=
      ((hasDerivAt_iff_tendsto_slope_zero.1 (h.deriv x)).mono_left
        (nhdsWithin_mono _ fun y hy => (Set.mem_Ioi.1 hy).ne'))
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have ht0' : 0 < t := ht0
    have hcu := h.continuous
    have hc : Continuous fun y => t⁻¹ • (u (y + t) - u y) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with y hy
    refine hy.trans ?_
    have := h.lt_tangent (q := y) (x := y + t) (by linarith)
    rw [smul_eq_mul, inv_mul_lt_iff₀ ht0']
    linarith
  refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => key x a ha, ?_⟩
  intro a ha
  -- use the left difference quotient
  have h1 : Filter.Tendsto (fun h => h⁻¹ • (u (x + h) - u x)) (nhdsWithin 0 (Set.Iio 0))
      (nhds (u' x)) :=
    ((hasDerivAt_iff_tendsto_slope_zero.1 (h.deriv x)).mono_left
      (nhdsWithin_mono _ fun y hy => (Set.mem_Iio.1 hy).ne))
  obtain ⟨t, ht, ht0⟩ := ((h1.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
  have ht0' : t < 0 := ht0
  have hcu := h.continuous
  have hc : Continuous fun y => t⁻¹ • (u (y + t) - u y) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with y hy
  refine lt_trans ?_ hy
  have := h.lt_tangent (q := y) (x := y + t) (by linarith)
  rw [smul_eq_mul, inv_mul_eq_div, lt_div_iff_of_neg ht0']
  linarith

/-- The agent's expected utility when the expected rent is `m` and the spread `Ue - Ui` is `d`. -/
def spreadUtility (ν : ℝ) (u : ℝ → ℝ) (d m : ℝ) : ℝ :=
  ν * u (m + (1 - ν) * d) + (1 - ν) * u (m - ν * d)

/-- The least expected rent at which the agent accepts the spread `d`: the solution `m` of
`ν u(m + (1 - ν) d) + (1 - ν) u(m - ν d) = 0`. It is the risk premium of the lottery over the two
rents. -/
noncomputable def expRent (ν : ℝ) (u : ℝ → ℝ) (d : ℝ) : ℝ :=
  Classical.epsilon fun m => spreadUtility ν u d m = 0

/-- The derivative of `expRent`:
`ν (1 - ν)(u'(Ui) - u'(Ue)) / (ν u'(Ue) + (1 - ν) u'(Ui))`. -/
noncomputable def rentSlope (ν : ℝ) (u u' : ℝ → ℝ) (d : ℝ) : ℝ :=
  ν * (1 - ν) * (u' (expRent ν u d - ν * d) - u' (expRent ν u d + (1 - ν) * d)) /
    (ν * u' (expRent ν u d + (1 - ν) * d) + (1 - ν) * u' (expRent ν u d - ν * d))

namespace UtilityFn

variable {u u' : ℝ → ℝ} {ν : ℝ}

theorem spreadUtility_strictMono (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    StrictMono (spreadUtility ν u d) := fun x y hxy => by
  have a := mul_lt_mul_of_pos_left (h.strictMono (show x + (1 - ν) * d < y + (1 - ν) * d by
    linarith)) h0
  have b := mul_lt_mul_of_pos_left (h.strictMono (show x - ν * d < y - ν * d by linarith))
    (sub_pos.2 h1)
  unfold spreadUtility; linarith

theorem expRent_spec (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    spreadUtility ν u d (expRent ν u d) = 0 := by
  refine Classical.epsilon_spec (p := fun m => spreadUtility ν u d m = 0) ?_
  have hν := sub_pos.2 h1
  have hc : Continuous (spreadUtility ν u d) :=
    ((h.continuous.comp (by fun_prop)).const_smul ν).add
      ((h.continuous.comp (by fun_prop)).const_smul (1 - ν))
  have ha : spreadUtility ν u d 0 ≤ 0 := by
    have := (h.jensen h0 h1 (0 + (1 - ν) * d) (0 - ν * d)).1
    rwa [show ν * (0 + (1 - ν) * d) + (1 - ν) * (0 - ν * d) = 0 by ring, h.zero] at this
  have hb : 0 ≤ spreadUtility ν u d |d| := by
    have hd := abs_nonneg d
    have e1 : 0 ≤ |d| + (1 - ν) * d := by
      nlinarith [neg_abs_le d, mul_le_mul_of_nonneg_left (neg_abs_le d) hν.le]
    have e2 : 0 ≤ |d| - ν * d := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self d) h0.le]
    have f1 := h.strictMono.monotone e1
    have f2 := h.strictMono.monotone e2
    rw [h.zero] at f1 f2
    exact add_nonneg (mul_nonneg h0.le f1) (mul_nonneg hν.le f2)
  obtain ⟨m, -, hm⟩ := intermediate_value_Icc (abs_nonneg d) hc.continuousOn ⟨ha, hb⟩
  exact ⟨m, hm⟩

/-- `expRent ν u d ≤ m` iff the agent accepts the spread `d` with expected rent `m`. -/
theorem expRent_le_iff (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d m : ℝ} :
    expRent ν u d ≤ m ↔ 0 ≤ spreadUtility ν u d m := by
  rw [← h.expRent_spec h0 h1 d, (h.spreadUtility_strictMono h0 h1 d).le_iff_le]

theorem expRent_eq_iff (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d m : ℝ} :
    expRent ν u d = m ↔ spreadUtility ν u d m = 0 := by
  rw [← h.expRent_spec h0 h1 d, (h.spreadUtility_strictMono h0 h1 d).injective.eq_iff, eq_comm]

theorem expRent_zero (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) : expRent ν u 0 = 0 :=
  (h.expRent_eq_iff h0 h1).2 (by simp [spreadUtility, h.zero])

/-- The risk premium is positive for a nonzero spread. -/
theorem expRent_pos (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d : ℝ} (hd : d ≠ 0) :
    0 < expRent ν u d := by
  rw [← not_le, h.expRent_le_iff h0 h1, not_le]
  have := (h.jensen h0 h1 (0 + (1 - ν) * d) (0 - ν * d)).2 (fun e => hd (by linarith))
  rwa [show ν * (0 + (1 - ν) * d) + (1 - ν) * (0 - ν * d) = 0 by ring, h.zero] at this

/-- For a positive spread the premium is below `ν d`, so the inefficient type's rent is negative. -/
theorem expRent_lt (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d : ℝ} (hd : 0 < d) :
    expRent ν u d < ν * d := by
  rw [← (h.spreadUtility_strictMono h0 h1 d).lt_iff_lt, h.expRent_spec h0 h1, spreadUtility,
    show ν * d + (1 - ν) * d = d by ring, sub_self, h.zero, mul_zero, add_zero]
  have := h.strictMono hd
  rw [h.zero] at this
  exact mul_pos h0 this

/-- A change of the spread changes the premium by at most as much. -/
theorem expRent_lipschitz (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    LipschitzWith 1 (expRent ν u) := by
  have hν := sub_pos.2 h1
  have key : ∀ d e, d ≤ e → expRent ν u e ≤ expRent ν u d + ν * (e - d) ∧
      expRent ν u d ≤ expRent ν u e + (1 - ν) * (e - d) := by
    intro d e hde
    have a := mul_nonneg h0.le (sub_nonneg.2 hde)
    have b := mul_nonneg hν.le (sub_nonneg.2 hde)
    constructor
    · rw [h.expRent_le_iff h0 h1, ← h.expRent_spec h0 h1 d]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.strictMono.monotone (by linarith)) h0.le)
        (mul_le_mul_of_nonneg_left (h.strictMono.monotone (by linarith)) hν.le)
    · rw [h.expRent_le_iff h0 h1, ← h.expRent_spec h0 h1 e]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.strictMono.monotone (by linarith)) h0.le)
        (mul_le_mul_of_nonneg_left (h.strictMono.monotone (by linarith)) hν.le)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  rcases le_total x y with hxy | hxy
  · obtain ⟨k1, k2⟩ := key x y hxy
    have a := mul_nonneg h0.le (sub_nonneg.2 hxy)
    have b := mul_nonneg hν.le (sub_nonneg.2 hxy)
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · obtain ⟨k1, k2⟩ := key y x hxy
    have a := mul_nonneg h0.le (sub_nonneg.2 hxy)
    have b := mul_nonneg hν.le (sub_nonneg.2 hxy)
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith

theorem slope_denom_pos (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (x y : ℝ) :
    0 < ν * u' x + (1 - ν) * u' y :=
  add_pos (mul_pos h0 (h.pos _)) (mul_pos (sub_pos.2 h1) (h.pos _))

/-- `rentSlope` is a subgradient of the premium: the premium is convex in the spread. -/
theorem expRent_subgradient (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d e : ℝ) :
    expRent ν u d + rentSlope ν u u' d * (e - d) ≤ expRent ν u e := by
  have hν := sub_pos.2 h1
  set x := expRent ν u d + (1 - ν) * d with hx
  set y := expRent ν u d - ν * d with hy
  have hD := h.slope_denom_pos h0 h1 x y
  have a := mul_le_mul_of_nonneg_left (h.le_tangent x (expRent ν u e + (1 - ν) * e)) h0.le
  have b := mul_le_mul_of_nonneg_left (h.le_tangent y (expRent ν u e - ν * e)) hν.le
  have s1 := h.expRent_spec h0 h1 d
  have s2 := h.expRent_spec h0 h1 e
  unfold spreadUtility at s1 s2
  rw [← hx, ← hy] at s1
  have key : ν * (1 - ν) * (u' y - u' x) * (e - d) ≤
      (expRent ν u e - expRent ν u d) * (ν * u' x + (1 - ν) * u' y) := by
    rw [hx] at a; rw [hy] at b
    rw [← hx] at a; rw [← hy] at b
    have e1 : expRent ν u e + (1 - ν) * e - x =
        (expRent ν u e - expRent ν u d) + (1 - ν) * (e - d) := by rw [hx]; ring
    have e2 : expRent ν u e - ν * e - y = (expRent ν u e - expRent ν u d) - ν * (e - d) := by
      rw [hy]; ring
    rw [e1] at a; rw [e2] at b
    linarith
  have : rentSlope ν u u' d * (e - d) ≤ expRent ν u e - expRent ν u d := by
    rw [rentSlope, ← hx, ← hy, div_mul_eq_mul_div, div_le_iff₀ hD]
    exact key
  linarith

theorem rentSlope_continuous (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    Continuous (rentSlope ν u u') := by
  have hR := (h.expRent_lipschitz h0 h1).continuous
  have hu := h.deriv_continuous
  have c1 : Continuous fun d => u' (expRent ν u d + (1 - ν) * d) := hu.comp (by fun_prop)
  have c2 : Continuous fun d => u' (expRent ν u d - ν * d) := hu.comp (by fun_prop)
  exact ((c2.sub c1).const_smul (ν * (1 - ν))).div ((c1.const_smul ν).add (c2.const_smul (1 - ν)))
    fun d => (h.slope_denom_pos h0 h1 _ _).ne'

theorem rentSlope_monotone (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    Monotone (rentSlope ν u u') := by
  intro d e hde
  rcases hde.eq_or_lt with rfl | hlt
  · rfl
  have a := h.expRent_subgradient h0 h1 d e
  have b := h.expRent_subgradient h0 h1 e d
  by_contra hc
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 (not_le.1 hc))]

/-- The premium is differentiable in the spread. -/
theorem expRent_hasDerivAt (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    HasDerivAt (expRent ν u) (rentSlope ν u u' d) d := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont := (h.rentSlope_continuous h0 h1).continuousAt (x := d)
  filter_upwards [Metric.tendsto_nhds.1 hcont c hc] with e he
  rw [Real.dist_eq] at he
  have a := h.expRent_subgradient h0 h1 d e
  have b := h.expRent_subgradient h0 h1 e d
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (by linarith)]
  calc expRent ν u e - expRent ν u d - (e - d) * rentSlope ν u u' d
      ≤ (rentSlope ν u u' e - rentSlope ν u u' d) * (e - d) := by linarith
    _ ≤ |rentSlope ν u u' e - rentSlope ν u u' d| * |e - d| := by
      rw [← abs_mul]; exact le_abs_self _
    _ ≤ c * |e - d| := mul_le_mul_of_nonneg_right he.le (abs_nonneg _)

theorem rentSlope_zero (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    rentSlope ν u u' 0 = 0 := by
  simp [rentSlope, h.expRent_zero h0 h1]

theorem rentSlope_lt (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    rentSlope ν u u' d < ν := by
  rw [rentSlope, div_lt_iff₀ (h.slope_denom_pos h0 h1 _ _)]
  nlinarith [mul_pos h0 (h.pos (expRent ν u d + (1 - ν) * d))]

theorem rentSlope_pos (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d : ℝ} (hd : 0 < d) :
    0 < rentSlope ν u u' d := by
  have a := h.expRent_subgradient h0 h1 d 0
  have b := h.expRent_pos h0 h1 hd.ne'
  rw [h.expRent_zero h0 h1] at a
  by_contra hc
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) hd.le]

/-- The premium is strictly increasing in the spread, on `d ≥ 0`. -/
theorem expRent_strictMonoOn (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    StrictMonoOn (expRent ν u) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (h.expRent_lipschitz h0 h1).continuous.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(h.expRent_hasDerivAt h0 h1 x).deriv]
  exact h.rentSlope_pos h0 h1 hx

end UtilityFn

namespace BasicModel

variable (M : BasicModel)

/-- The ex ante participation condition (2.64) of a risk-averse agent, on the two rents. -/
def exAnteU (ν : ℝ) (u : ℝ → ℝ) (Ue Ui : ℝ) : Prop := 0 ≤ ν * u Ue + (1 - ν) * u Ui

/-- The reduced objective in the inefficient type's output with a risk-averse agent. -/
noncomputable def premObjective (u : ℝ → ℝ) (q : ℝ) : ℝ :=
  (1 - M.ν) * (M.S q - M.θH * q) - expRent M.ν u (M.Δθ * q)

variable {M}

theorem premObjective_concaveFn {u u' : ℝ → ℝ} (h : UtilityFn u u') :
    ConcaveFn (M.premObjective u)
      (fun q => (1 - M.ν) * (M.S' q - M.θH) - rentSlope M.ν u u' (M.Δθ * q) * M.Δθ) := by
  have hR := (h.expRent_lipschitz M.ν_pos M.ν_lt).continuous
  refine ((M.surplus.net M.θH).const_mul M.one_sub_ν_pos).sub_mono
    (V := fun q => expRent M.ν u (M.Δθ * q)) (V' := fun q => rentSlope M.ν u u' (M.Δθ * q) * M.Δθ)
    (hR.comp (by fun_prop)).continuousOn (fun q _ => ?_) fun x _ y _ hxy => ?_
  · have h1 : HasDerivAt (fun q => M.Δθ * q) M.Δθ q := by
      simpa using (hasDerivAt_id q).const_mul M.Δθ
    exact (h.expRent_hasDerivAt M.ν_pos M.ν_lt _).comp q h1
  · exact mul_le_mul_of_nonneg_right (h.rentSlope_monotone M.ν_pos M.ν_lt
      (mul_le_mul_of_nonneg_left hxy M.Δθ_pos.le)) M.Δθ_pos.le

theorem premObjective_existsUnique {u u' : ℝ → ℝ} (h : UtilityFn u u') :
    ∃! q, OutputMax (M.premObjective u) q := by
  obtain ⟨b, hb, hd⟩ := M.attain
  refine (premObjective_concaveFn h).existsUnique_max ⟨b, hb, ?_⟩
  have h1 := h.rentSlope_pos M.ν_pos M.ν_lt (mul_pos M.Δθ_pos hb)
  have h2 := mul_pos h1 M.Δθ_pos
  have h3 := mul_neg_of_pos_of_neg M.one_sub_ν_pos (show M.S' b - M.θH < 0 by
    linarith [M.θ_lt])
  linarith

/-- The maximiser of the reduced objective lies strictly between `0` and `qH`, if `qH > 0`; it is
`0` otherwise. -/
theorem premObjective_max_bounds {u u' : ℝ → ℝ} (h : UtilityFn u u') {q : ℝ}
    (hq : OutputMax (M.premObjective u) q) : q ≤ M.qH ∧ (0 < M.qH → 0 < q ∧ q < M.qH) := by
  have hc := premObjective_concaveFn (M := M) h
  have hpos : 0 < M.qH → 0 < q := fun hH => by
    rw [hc.max_pos_iff hq]
    have hhalf : 0 < M.qH / 2 := by linarith
    have hd := (M.surplus.net M.θH).deriv_pos_of_lt M.qH_spec hhalf (by linarith)
    have hlim : Filter.Tendsto (fun x => rentSlope M.ν u u' (M.Δθ * x) * M.Δθ) (nhds 0)
        (nhds 0) := by
      have : Continuous fun x => rentSlope M.ν u u' (M.Δθ * x) * M.Δθ :=
        ((h.rentSlope_continuous M.ν_pos M.ν_lt).comp (by fun_prop)).mul continuous_const
      simpa [h.rentSlope_zero M.ν_pos M.ν_lt] using this.tendsto 0
    have hev := hlim.eventually (gt_mem_nhds (mul_pos M.one_sub_ν_pos hd))
    obtain ⟨a, ⟨ha, hah⟩, ha0⟩ := (((hev.and (gt_mem_nhds hhalf)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    refine ⟨a, ha0, ?_⟩
    have h1 := M.surplus.anti ha0 hhalf hah
    have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_right h1 M.θH) M.one_sub_ν_pos
    linarith
  have hlt : 0 < q → q < M.qH := fun h0 => by
    have h1 := hc.foc_of_max h0 hq
    have h2 := mul_pos (h.rentSlope_pos M.ν_pos M.ν_lt (mul_pos M.Δθ_pos h0)) M.Δθ_pos
    refine (M.surplus.net M.θH).lt_max_of_deriv_pos M.qH_spec h0 ?_
    by_contra hc'
    have := mul_nonneg M.one_sub_ν_pos.le (neg_nonneg.2 (not_lt.1 hc'))
    linarith
  refine ⟨?_, fun hH => ⟨hpos hH, hlt (hpos hH)⟩⟩
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [← h0]; exact M.qH_nonneg
  · exact (hlt h0).le

/-- **Proposition 2.4** (Laffont-Martimort, pp. 66-67), characterisation of the optimum. With a
risk-averse agent and ex ante contracting, a menu is optimal among all menus satisfying (2.20),
(2.21), (2.64) iff `qe = qL`, `qi` maximises the reduced objective, and both (2.20) and (2.64) hold
with equality. -/
theorem proposition_2_4_optimal_iff {u u' : ℝ → ℝ} (h : UtilityFn u u') {m : Menu ℝ} :
    IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m ↔
      m.qe = M.qL ∧ OutputMax (M.premObjective u) m.qi ∧
        (m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi) = M.Δθ * m.qi ∧
        M.ν * u (m.te - M.θL * m.qe) + (1 - M.ν) * u (m.ti - M.θH * m.qi) = 0 := by
  have hν := M.one_sub_ν_pos
  -- expected rent in terms of the spread
  have hsp : ∀ Ue Ui : ℝ, spreadUtility M.ν u (Ue - Ui) (M.ν * Ue + (1 - M.ν) * Ui) =
      M.ν * u Ue + (1 - M.ν) * u Ui := fun Ue Ui => by
    unfold spreadUtility
    rw [show M.ν * Ue + (1 - M.ν) * Ui + (1 - M.ν) * (Ue - Ui) = Ue by ring,
      show M.ν * Ue + (1 - M.ν) * Ui - M.ν * (Ue - Ui) = Ui by ring]
  have hpay : ∀ m : Menu ℝ, M.payoff m = M.ν * (M.S m.qe - M.θL * m.qe) +
      (1 - M.ν) * (M.S m.qi - M.θH * m.qi) -
        (M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi)) := fun m => equation_2_19 _
  -- lower bound for the expected rent of a feasible menu
  have hrent : ∀ m : Menu ℝ, M.ExAnteFeasible (exAnteU M.ν u) m → 0 ≤ M.Δθ * m.qi ∧
      M.Δθ * m.qi ≤ (m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi) ∧
      expRent M.ν u ((m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi)) ≤
        M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := fun m hf => by
    refine ⟨mul_nonneg M.Δθ_pos.le hf.1.2, ?_, ?_⟩
    · have := hf.2.1.1
      simp only [Δθ] at this ⊢; linarith
    · rw [h.expRent_le_iff M.ν_pos M.ν_lt, hsp]; exact hf.2.2
  have hle : ∀ m : Menu ℝ, M.ExAnteFeasible (exAnteU M.ν u) m →
      M.payoff m ≤ M.ν * (M.S M.qL - M.θL * M.qL) + M.premObjective u m.qi := fun m hf => by
    obtain ⟨a, b, c⟩ := hrent m hf
    have d := (h.expRent_strictMonoOn M.ν_pos M.ν_lt).monotoneOn a (a.trans b) b
    have e := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hf.1.1) M.ν_pos.le
    simp only at e
    rw [hpay, premObjective]; linarith
  have hfeas : ∀ m : Menu ℝ, m.qe = M.qL → 0 ≤ m.qi → m.qi ≤ M.qH →
      (m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi) = M.Δθ * m.qi →
      M.ν * u (m.te - M.θL * m.qe) + (1 - M.ν) * u (m.ti - M.θH * m.qi) = 0 →
      M.ExAnteFeasible (exAnteU M.ν u) m ∧
        M.payoff m = M.ν * (M.S M.qL - M.θL * M.qL) + M.premObjective u m.qi := by
    intro m e1 e0 e2 e3 e4
    have a := mul_le_mul_of_nonneg_left (e2.trans claim_2_firstBest_order.1) M.Δθ_pos.le
    refine ⟨⟨⟨by rw [e1]; exact M.qL_nonneg, e0⟩, ⟨?_, ?_⟩, e4.ge⟩, ?_⟩
    · simp only [Δθ] at e3 ⊢; linarith
    · rw [← e1] at a; simp only [Δθ] at e3 a ⊢; linarith
    · have hR : expRent M.ν u (M.Δθ * m.qi) =
          M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := by
        rw [h.expRent_eq_iff M.ν_pos M.ν_lt, ← e3, hsp]; exact e4
      rw [hpay, premObjective, hR, e1]; ring
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨p, hp, -⟩ := premObjective_existsUnique (M := M) h
    set R := expRent M.ν u (M.Δθ * p) with hR
    have hsR := h.expRent_spec M.ν_pos M.ν_lt (M.Δθ * p)
    rw [← hR, spreadUtility] at hsR
    obtain ⟨c1, c2⟩ := hfeas ⟨R + (1 - M.ν) * (M.Δθ * p) + M.θL * M.qL, M.qL,
      R - M.ν * (M.Δθ * p) + M.θH * p, p⟩ rfl hp.1 (premObjective_max_bounds h hp).1
      (by simp only; ring) (by simpa only [add_sub_cancel_right] using hsR)
    have d1 := hmax _ c1
    rw [c2] at d1
    simp only at d1
    obtain ⟨a, b, c⟩ := hrent m hf
    have hmon := h.expRent_strictMonoOn M.ν_pos M.ν_lt
    have d := hmon.monotoneOn a (a.trans b) b
    have e := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hf.1.1) M.ν_pos.le
    simp only at e
    have f := hp.2 _ hf.1.2
    have g := hpay m
    have k : M.premObjective u m.qi = (1 - M.ν) * (M.S m.qi - M.θH * m.qi) -
      expRent M.ν u (M.Δθ * m.qi) := rfl
    have hqe : m.qe = M.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left ((M.surplus.net M.θL).max_strict M.qL_spec hf.1.1 hne) M.ν_pos
      linarith
    have hd : (m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi) = M.Δθ * m.qi := by
      refine le_antisymm (not_lt.1 fun hc => ?_) b
      have := hmon a (a.trans b) hc
      linarith
    refine ⟨hqe, ⟨hf.1.2, fun x hx => (hp.2 x hx).trans (by linarith)⟩, hd, ?_⟩
    have : expRent M.ν u ((m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi)) =
        M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := by
      refine le_antisymm c ?_
      linarith
    rwa [h.expRent_eq_iff M.ν_pos M.ν_lt, hsp] at this
  · rintro ⟨e1, e2, e3, e4⟩
    obtain ⟨c1, c2⟩ := hfeas m e1 e2.1 (premObjective_max_bounds h e2).1 e3 e4
    refine ⟨c1, fun m' hm' => ?_⟩
    rw [c2]
    have := e2.2 _ hm'.1.2
    linarith [hle m' hm']

/-- Existence and uniqueness of the optimal menu of Proposition 2.4. -/
theorem proposition_2_4_existsUnique {u u' : ℝ → ℝ} (h : UtilityFn u u') :
    ∃! m, IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m := by
  obtain ⟨p, hp, hu⟩ := premObjective_existsUnique (M := M) h
  have hsR := h.expRent_spec M.ν_pos M.ν_lt (M.Δθ * p)
  rw [spreadUtility] at hsR
  refine ⟨⟨expRent M.ν u (M.Δθ * p) + (1 - M.ν) * (M.Δθ * p) + M.θL * M.qL, M.qL,
      expRent M.ν u (M.Δθ * p) - M.ν * (M.Δθ * p) + M.θH * p, p⟩,
    (proposition_2_4_optimal_iff h).2 ⟨rfl, hp, by simp only; ring,
      by simpa only [add_sub_cancel_right] using hsR⟩, fun m hm => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := (proposition_2_4_optimal_iff h).1 hm
  have e5 := hu _ e2
  have hR : expRent M.ν u (M.Δθ * m.qi) =
      M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := by
    rw [h.expRent_eq_iff M.ν_pos M.ν_lt, ← e3, spreadUtility, ← e4]
    congr 3 <;> ring
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only at e1 e3 e5 hR
  subst e1; subst e5
  rw [hR, ← e3]
  simp only [Menu.mk.injEq, true_and, and_true]
  constructor <;> ring

/-- **Proposition 2.4 and (2.65)** (Laffont-Martimort, pp. 66-67). Suppose `qH > 0`. The optimal
menu for a risk-averse agent who contracts ex ante has: no distortion for the efficient type; a
strictly positive output for the inefficient type, strictly below `qH`, and characterised by (2.65);
(2.20) and (2.64) bind and (2.21) is slack; the efficient type's ex post rent is strictly
positive and the inefficient type's strictly negative. -/
theorem proposition_2_4 {u u' : ℝ → ℝ} (h : UtilityFn u u') {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m) (hH : 0 < M.qH) :
    let Ue := m.te - M.θL * m.qe
    let Ui := m.ti - M.θH * m.qi
    m.qe = M.qL ∧ 0 < m.qi ∧ m.qi < M.qH ∧
      M.S' m.qi = M.θH + M.ν * (u' Ui - u' Ue) / (M.ν * u' Ue + (1 - M.ν) * u' Ui) * M.Δθ ∧
      Ue = Ui + M.Δθ * m.qi ∧ M.ν * u Ue + (1 - M.ν) * u Ui = 0 ∧ Ui > Ue - M.Δθ * m.qe ∧
      0 < Ue ∧ Ui < 0 := by
  intro Ue Ui
  obtain ⟨e1, e2, e3, e4⟩ := (proposition_2_4_optimal_iff h).1 hm
  obtain ⟨p0, p1⟩ := (premObjective_max_bounds h e2).2 hH
  have hd := mul_pos M.Δθ_pos p0
  have hR : expRent M.ν u (M.Δθ * m.qi) = M.ν * Ue + (1 - M.ν) * Ui := by
    rw [h.expRent_eq_iff M.ν_pos M.ν_lt, ← e3, spreadUtility, ← e4]
    congr 3 <;> ring
  have hUe : expRent M.ν u (M.Δθ * m.qi) + (1 - M.ν) * (M.Δθ * m.qi) = Ue := by
    rw [hR, ← e3]; ring
  have hUi : expRent M.ν u (M.Δθ * m.qi) - M.ν * (M.Δθ * m.qi) = Ui := by
    rw [hR, ← e3]; ring
  have a := h.expRent_pos M.ν_pos M.ν_lt hd.ne'
  have b := h.expRent_lt M.ν_pos M.ν_lt hd
  have c := mul_pos M.one_sub_ν_pos hd
  refine ⟨e1, p0, p1, ?_, by change _ - _ = _ at e3; linarith, e4, ?_, by linarith, by linarith⟩
  · have f := (premObjective_concaveFn h).foc_of_max p0 e2
    simp only [rentSlope] at f
    rw [hUe, hUi] at f
    have hD := (h.slope_denom_pos M.ν_pos M.ν_lt Ue Ui).ne'
    have hν := M.one_sub_ν_pos.ne'
    have f' : (1 - M.ν) * (M.S' m.qi - M.θH -
        M.ν * (u' Ui - u' Ue) / (M.ν * u' Ue + (1 - M.ν) * u' Ui) * M.Δθ) = 0 := by
      rw [← f]; ring
    linarith [(mul_eq_zero.1 f').resolve_left hν]
  · have := mul_lt_mul_of_pos_left (p1.trans (qH_lt_qL hH)) M.Δθ_pos
    rw [e1]; change _ - _ = _ at e3; linarith

/-- **p. 67** (Laffont-Martimort), Section 2.12 compared with Proposition 2.1: a risk-averse agent
who contracts ex ante produces strictly more than under ex post participation, `qSB < qi`. -/
theorem claim_2_riskAverse_above_qSB {u u' : ℝ → ℝ} (h : UtilityFn u u') {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m) (hH : 0 < M.qH) :
    M.qSB < m.qi := by
  obtain ⟨-, e2, -, -⟩ := (proposition_2_4_optimal_iff h).1 hm
  rcases M.qSB_nonneg.eq_or_lt with h0 | h0
  · rw [← h0]; exact ((premObjective_max_bounds h e2).2 hH).1
  · refine (premObjective_concaveFn h).lt_max_of_deriv_pos e2 h0 ?_
    have f := equation_2_28 h0
    have g := mul_lt_mul_of_pos_right (h.rentSlope_lt M.ν_pos M.ν_lt (M.Δθ * M.qSB)) M.Δθ_pos
    have hν := M.one_sub_ν_pos.ne'
    have e : (1 - M.ν) * (M.S' M.qSB - M.θH) = M.ν * M.Δθ := by rw [f]; field_simp; ring
    linarith

/-- **Footnote 21** (Laffont-Martimort, p. 66). If the contract is signed after the agent has
learned his type, his risk aversion is irrelevant: the incentive and participation constraints in
terms of utilities are equivalent to those in terms of rents. -/
theorem footnote_2_21 {u u' : ℝ → ℝ} (h : UtilityFn u u') {m : Menu ℝ} :
    (0 ≤ m.qe ∧ 0 ≤ m.qi ∧ u (m.te - M.θL * m.qe) ≥ u (m.ti - M.θL * m.qi) ∧
      u (m.ti - M.θH * m.qi) ≥ u (m.te - M.θH * m.qe) ∧ 0 ≤ u (m.te - M.θL * m.qe) ∧
        0 ≤ u (m.ti - M.θH * m.qi)) ↔ M.IncentiveFeasible m := by
  have h0 : ∀ x, 0 ≤ u x ↔ 0 ≤ x := fun x => by
    rw [← h.zero, h.strictMono.le_iff_le, h.zero]
  rw [ge_iff_le, ge_iff_le, h.strictMono.le_iff_le, h.strictMono.le_iff_le, h0, h0]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩
    exact definition_2_2.2 ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
  · intro hf
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := definition_2_2.1 hf
    exact ⟨a1, a2, a3, a4, a5, a6⟩

/-- **(2.152)** (Laffont-Martimort, p. 90): the Lagrangian of the principal's problem. -/
def lagrangian (M : BasicModel) (u : ℝ → ℝ) (qe qi Ue Ui l μ : ℝ) : ℝ :=
  M.ν * (M.S qe - M.θL * qe - Ue) + (1 - M.ν) * (M.S qi - M.θH * qi - Ui) +
    l * (Ue - Ui - M.Δθ * qi) + μ * (M.ν * u Ue + (1 - M.ν) * u Ui)

/-- **(2.153)-(2.156)** (Laffont-Martimort, p. 90). The stationarity conditions in `Ue`, `Ui`
have exactly one solution `(l, μ)`; `μ > 0`, and `l ≥ 0` when `Ue ≥ Ui`. -/
theorem equation_2_153_156 {u u' : ℝ → ℝ} (h : UtilityFn u u') {Ue Ui l μ : ℝ} :
    let D := M.ν * u' Ue + (1 - M.ν) * u' Ui
    ((-M.ν + l + μ * M.ν * u' Ue = 0 ∧ -(1 - M.ν) - l + μ * (1 - M.ν) * u' Ui = 0) ↔
      μ * D = 1 ∧ l = M.ν * (1 - M.ν) * (u' Ui - u' Ue) / D) ∧
      (μ * D = 1 → 0 < μ) ∧ (Ui ≤ Ue → 0 ≤ M.ν * (1 - M.ν) * (u' Ui - u' Ue) / D) := by
  intro D
  have hD : 0 < D := h.slope_denom_pos M.ν_pos M.ν_lt Ue Ui
  refine ⟨⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩, fun a => ?_, fun a => ?_⟩
  · have c : μ * D = 1 := by simp only [D]; linear_combination a + b
    refine ⟨c, (eq_div_iff hD.ne').2 ?_⟩
    simp only [D] at c ⊢
    linear_combination (M.ν * u' Ue + (1 - M.ν) * u' Ui) * a - M.ν * u' Ue * c
  · rw [eq_div_iff hD.ne'] at b
    have hx : (-M.ν + l + μ * M.ν * u' Ue) * D = 0 := by
      simp only [D] at a b ⊢
      linear_combination b + M.ν * u' Ue * a
    have hx' := (mul_eq_zero.1 hx).resolve_right hD.ne'
    refine ⟨hx', ?_⟩
    simp only [D] at a
    linear_combination a - hx'
  · by_contra hc
    linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) hD.le]
  · exact div_nonneg (mul_nonneg (mul_pos M.ν_pos M.one_sub_ν_pos).le
      (sub_nonneg.2 (h.anti.antitone a))) hD.le

/-- **(2.152)-(2.158)** (Laffont-Martimort, p. 90): the Lagrangian proof is valid. Let `qi > 0` and
`(qL, qi, Ue, Ui)` satisfy the two binding constraints and the first-order conditions, with the
multipliers `l`, `μ`. Then it maximises the Lagrangian over **all** outputs `≥ 0` and all rents;
hence it is optimal. -/
theorem equation_2_152 {u u' : ℝ → ℝ} (h : UtilityFn u u') {qi Ue Ui l μ : ℝ} (hq : 0 < qi)
    (hμ : 0 ≤ μ) (h1 : -M.ν + l + μ * M.ν * u' Ue = 0)
    (h2 : -(1 - M.ν) - l + μ * (1 - M.ν) * u' Ui = 0)
    (h3 : M.S' qi = M.θH + l / (1 - M.ν) * M.Δθ) {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M.lagrangian u x y a b l μ ≤ M.lagrangian u M.qL qi Ue Ui l μ := by
  have hν := M.one_sub_ν_pos
  have c1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 x hx) M.ν_pos.le
  have c2 := mul_le_mul_of_nonneg_left (M.surplus.concaveFn.le_tangent hq hy) hν.le
  have c3 := mul_le_mul_of_nonneg_left (h.le_tangent Ue a) (mul_nonneg hμ M.ν_pos.le)
  have c4 := mul_le_mul_of_nonneg_left (h.le_tangent Ui b) (mul_nonneg hμ hν.le)
  simp only at c1
  rw [h3] at c2
  have e : (1 - M.ν) * (M.S qi + (M.θH + l / (1 - M.ν) * M.Δθ) * (y - qi)) =
      (1 - M.ν) * M.S qi + ((1 - M.ν) * M.θH + l * M.Δθ) * (y - qi) := by field_simp
  rw [e] at c2
  have f1 : μ * M.ν * u' Ue * (a - Ue) = (M.ν - l) * (a - Ue) := by
    linear_combination (a - Ue) * h1
  have f2 : μ * (1 - M.ν) * u' Ui * (b - Ui) = ((1 - M.ν) + l) * (b - Ui) := by
    linear_combination (b - Ui) * h2
  unfold lagrangian
  nlinarith

/-- **(2.158)** (Laffont-Martimort, p. 90), corrected. The first-order condition of (2.152) in the
inefficient type's output is `S'(qi) = θH + l/(1 - ν) Δθ`; the printed condition has an additional
factor `1/μ`. With the multiplier (2.156) the corrected condition is exactly (2.65). -/
theorem equation_2_158 {u u' : ℝ → ℝ} (h : UtilityFn u u') {qi Ue Ui l μ : ℝ} (hq : 0 < qi)
    (hl : l = M.ν * (1 - M.ν) * (u' Ui - u' Ue) / (M.ν * u' Ue + (1 - M.ν) * u' Ui)) :
    (OutputMax (fun q => M.lagrangian u M.qL q Ue Ui l μ) qi ↔
      M.S' qi = M.θH + l / (1 - M.ν) * M.Δθ) ∧
      M.θH + l / (1 - M.ν) * M.Δθ =
        M.θH + M.ν * (u' Ui - u' Ue) / (M.ν * u' Ue + (1 - M.ν) * u' Ui) * M.Δθ := by
  have hν := M.one_sub_ν_pos
  have hc := (M.surplus.net (M.θH + l / (1 - M.ν) * M.Δθ))
  constructor
  · rw [← sub_eq_zero, ← hc.max_iff_foc hq]
    have e : ∀ q, M.lagrangian u M.qL q Ue Ui l μ =
        (1 - M.ν) * (M.S q - (M.θH + l / (1 - M.ν) * M.Δθ) * q) + M.lagrangian u M.qL 0 Ue Ui l μ :=
      fun q => by
        unfold lagrangian; rw [M.surplus.zero]; field_simp; ring
    refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
    simp only [e x, e qi, add_le_add_iff_right]
    exact mul_le_mul_iff_right₀ hν
  · rw [hl]
    have := (h.slope_denom_pos M.ν_pos M.ν_lt Ue Ui).ne'
    field_simp

end BasicModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Constant absolute risk aversion: closed form and limits

Laffont and Martimort, p. 67, (2.66)-(2.68) and the discussion of the limits `r → 0`, `r → ∞`.

With `u(x) = (1 - exp(-r x))/r` the risk premium is
`ν d + ln(1 - ν + ν exp(-r d))/r` (`expRent_cara`).

* `equation_2_66` (corrected sign), `equation_2_66_printed_false`, `equation_2_67_68`.
* `equation_2_158_printed_false`: the printed first-order condition of Appendix 2.2 is not
  invariant to the scale of `u`.
* `claim_2_cara_decreasing`: outputs strictly decrease with `r`.
* `claim_2_cara_limit_zero`, `claim_2_cara_limit_top`: limits of output and rents as `r → 0` and
  `r → ∞`; `claim_2_infinite_riskAversion`.
-/

namespace Incentives.RentExtraction

/-- The utility function `u(x) = (1 - exp(-r x))/r` with constant absolute risk aversion `r`. -/
noncomputable def cara (r x : ℝ) : ℝ := (1 - Real.exp (-r * x)) / r

/-- The marginal utility `exp(-r x)`. -/
noncomputable def cara' (r x : ℝ) : ℝ := Real.exp (-r * x)

theorem cara_utilityFn {r : ℝ} (hr : 0 < r) : UtilityFn (cara r) (cara' r) := caraUtility hr

/-- `1 - ν + ν exp(-r d) > 0`. -/
theorem cara_mix_pos {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (x : ℝ) :
    0 < 1 - ν + ν * Real.exp x := by
  have := mul_pos h0 (Real.exp_pos x)
  linarith

/-- The risk premium under constant absolute risk aversion. -/
theorem expRent_cara {ν r : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hr : 0 < r) (d : ℝ) :
    expRent ν (cara r) d = ν * d + Real.log (1 - ν + ν * Real.exp (-r * d)) / r := by
  rw [(cara_utilityFn hr).expRent_eq_iff h0 h1]
  set E := 1 - ν + ν * Real.exp (-r * d) with hE
  have hEp : 0 < E := cara_mix_pos h0 h1 _
  have e1 : Real.exp (-r * (ν * d + Real.log E / r + (1 - ν) * d)) = Real.exp (-r * d) / E := by
    rw [show -r * (ν * d + Real.log E / r + (1 - ν) * d) = -r * d - Real.log E by field_simp; ring,
      Real.exp_sub, Real.exp_log hEp]
  have e2 : Real.exp (-r * (ν * d + Real.log E / r - ν * d)) = 1 / E := by
    rw [show -r * (ν * d + Real.log E / r - ν * d) = 0 - Real.log E by field_simp; ring,
      Real.exp_sub, Real.exp_log hEp, Real.exp_zero]
  simp only [spreadUtility, cara]
  rw [e1, e2]
  field_simp
  rw [hE]; ring_nf

/-- The derivative of the risk premium under constant absolute risk aversion. -/
theorem rentSlope_cara {ν r : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hr : 0 < r) (d : ℝ) :
    rentSlope ν (cara r) (cara' r) d =
      ν * (1 - ν) * (1 - Real.exp (-r * d)) / (1 - ν + ν * Real.exp (-r * d)) := by
  rw [rentSlope, expRent_cara h0 h1 hr]
  set E := 1 - ν + ν * Real.exp (-r * d) with hE
  have hEp : 0 < E := cara_mix_pos h0 h1 _
  have e1 : cara' r (ν * d + Real.log E / r + (1 - ν) * d) = Real.exp (-r * d) / E := by
    rw [cara', show -r * (ν * d + Real.log E / r + (1 - ν) * d) = -r * d - Real.log E by
      field_simp; ring, Real.exp_sub, Real.exp_log hEp]
  have e2 : cara' r (ν * d + Real.log E / r - ν * d) = 1 / E := by
    rw [cara', show -r * (ν * d + Real.log E / r - ν * d) = 0 - Real.log E by field_simp; ring,
      Real.exp_sub, Real.exp_log hEp, Real.exp_zero]
  rw [e1, e2]
  have e3 : ν * (Real.exp (-r * d) / E) + (1 - ν) * (1 / E) = 1 := by
    field_simp; rw [hE]; ring_nf
  rw [e3]; field_simp

/-- The marginal risk premium strictly increases with risk aversion. -/
theorem rentSlope_cara_strictMono {ν r s d : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hr : 0 < r)
    (hrs : r < s) (hd : 0 < d) :
    rentSlope ν (cara r) (cara' r) d < rentSlope ν (cara s) (cara' s) d := by
  have hν := sub_pos.2 h1
  rw [rentSlope_cara h0 h1 hr, rentSlope_cara h0 h1 (hr.trans hrs),
    div_lt_div_iff₀ (cara_mix_pos h0 h1 _) (cara_mix_pos h0 h1 _)]
  have hE : Real.exp (-s * d) < Real.exp (-r * d) := Real.exp_lt_exp.2 (by nlinarith)
  have := mul_pos (mul_pos h0 hν) (sub_pos.2 hE)
  nlinarith

/-- As `r → 0` the marginal risk premium vanishes. -/
theorem rentSlope_cara_tendsto_zero {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    Filter.Tendsto (fun r => rentSlope ν (cara r) (cara' r) d) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hc : Continuous fun r : ℝ =>
      ν * (1 - ν) * (1 - Real.exp (-r * d)) / (1 - ν + ν * Real.exp (-r * d)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => (cara_mix_pos h0 h1 _).ne'
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, zero_div] at this
  exact this.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr =>
    (rentSlope_cara h0 h1 hr d).symm)

/-- As `r → ∞` the marginal risk premium at a positive spread tends to `ν`. -/
theorem rentSlope_cara_tendsto_top {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) {d : ℝ} (hd : 0 < d) :
    Filter.Tendsto (fun r => rentSlope ν (cara r) (cara' r) d) Filter.atTop (nhds ν) := by
  have hE : Filter.Tendsto (fun r : ℝ => Real.exp (-r * d)) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.Tendsto.atBot_mul_const hd Filter.tendsto_neg_atTop_atBot
  have hν := (sub_pos.2 h1).ne'
  have h2 := ((hE.const_sub 1).const_mul (ν * (1 - ν))).div ((hE.const_mul ν).const_add (1 - ν))
    (by simpa using hν)
  have e : ν * (1 - ν) * (1 - 0) / (1 - ν + ν * 0) = ν := by
    rw [sub_zero, mul_one, mul_zero, add_zero, mul_div_assoc, div_self hν, mul_one]
  rw [e] at h2
  exact h2.congr' (Filter.eventually_atTop.2 ⟨1, fun r hr =>
    (rentSlope_cara h0 h1 (one_pos.trans_le hr) d).symm⟩)

namespace BasicModel

variable {M : BasicModel}

/-- **(2.66)** (Laffont-Martimort, p. 67), with the sign of the exponent corrected: under constant
absolute risk aversion `r`, the inefficient type's optimal output satisfies
`S'(q) = θH + ν/(1 - ν) Δθ (1 - 1/(ν + (1 - ν) exp(+r Δθ q)))`. -/
theorem equation_2_66 {r : ℝ} (hr : 0 < r) {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff m) (hH : 0 < M.qH) :
    M.S' m.qi = M.θH + M.ν / (1 - M.ν) * M.Δθ *
      (1 - 1 / (M.ν + (1 - M.ν) * Real.exp (r * (M.Δθ * m.qi)))) := by
  have h := cara_utilityFn hr
  obtain ⟨-, e2, -, -⟩ := (proposition_2_4_optimal_iff h).1 hm
  have f := (premObjective_concaveFn h).foc_of_max ((premObjective_max_bounds h e2).2 hH).1 e2
  rw [rentSlope_cara M.ν_pos M.ν_lt hr] at f
  have hE := Real.exp_pos (r * (M.Δθ * m.qi))
  rw [show -r * (M.Δθ * m.qi) = -(r * (M.Δθ * m.qi)) by ring, Real.exp_neg] at f
  set E := Real.exp (r * (M.Δθ * m.qi))
  have hν := M.one_sub_ν_pos
  have hD : 0 < M.ν + (1 - M.ν) * E := add_pos M.ν_pos (mul_pos hν hE)
  have e : 1 - M.ν + M.ν * E⁻¹ = (M.ν + (1 - M.ν) * E) / E := by field_simp; ring
  rw [e] at f
  have hνn := hν.ne'
  have hDn := hD.ne'
  have f' : (1 - M.ν) * (M.S' m.qi - M.θH) =
      M.ν * (1 - M.ν) * (E - 1) / (M.ν + (1 - M.ν) * E) * M.Δθ := by
    rw [sub_eq_zero.1 f]; field_simp
  have g : (1 - M.ν) * (M.ν / (1 - M.ν) * M.Δθ * (1 - 1 / (M.ν + (1 - M.ν) * E))) =
      M.ν * (1 - M.ν) * (E - 1) / (M.ν + (1 - M.ν) * E) * M.Δθ := by
    field_simp; ring
  have := mul_left_cancel₀ hνn (f'.trans g.symm)
  linarith

/-- **(2.66) as printed** (Laffont-Martimort, p. 67) is false for every `r > 0`: with
`exp(-r Δθ q)` in the denominator the bracket is negative and the formula would give an upward
distortion. -/
theorem equation_2_66_printed_false {r : ℝ} (hr : 0 < r) {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff m) (hH : 0 < M.qH) :
    M.S' m.qi ≠ M.θH + M.ν / (1 - M.ν) * M.Δθ *
      (1 - 1 / (M.ν + (1 - M.ν) * Real.exp (-r * (M.Δθ * m.qi)))) := by
  have h := cara_utilityFn hr
  obtain ⟨-, p0, p1, -⟩ := proposition_2_4 h hm hH
  have h1 := (M.surplus.net M.θH).deriv_pos_of_lt M.qH_spec p0 p1
  have hν := M.one_sub_ν_pos
  have hE1 : Real.exp (-r * (M.Δθ * m.qi)) < 1 := Real.exp_lt_one_iff.2 (by
    have := mul_pos hr (mul_pos M.Δθ_pos p0); linarith)
  have hE0 := Real.exp_pos (-r * (M.Δθ * m.qi))
  set E := Real.exp (-r * (M.Δθ * m.qi))
  have hD : 0 < M.ν + (1 - M.ν) * E := add_pos M.ν_pos (mul_pos hν hE0)
  have hD1 : 1 < 1 / (M.ν + (1 - M.ν) * E) := by
    rw [lt_div_iff₀ hD]; nlinarith [mul_pos hν (sub_pos.2 hE1)]
  have := mul_pos (mul_pos (div_pos M.ν_pos hν) M.Δθ_pos) (sub_pos.2 hD1)
  intro hc
  linarith

/-- **(2.67), (2.68)** (Laffont-Martimort, p. 67). The ex post rents under constant absolute risk
aversion. -/
theorem equation_2_67_68 {r : ℝ} (hr : 0 < r) {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff m) :
    m.te - M.θL * m.qe = M.Δθ * m.qi +
        1 / r * Real.log (1 - M.ν + M.ν * Real.exp (-r * (M.Δθ * m.qi))) ∧
      m.ti - M.θH * m.qi =
        1 / r * Real.log (1 - M.ν + M.ν * Real.exp (-r * (M.Δθ * m.qi))) := by
  have h := cara_utilityFn hr
  obtain ⟨-, -, e3, e4⟩ := (proposition_2_4_optimal_iff h).1 hm
  have hR : expRent M.ν (cara r) (M.Δθ * m.qi) =
      M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := by
    rw [h.expRent_eq_iff M.ν_pos M.ν_lt, ← e3, spreadUtility, ← e4]
    congr 3 <;> ring
  rw [expRent_cara M.ν_pos M.ν_lt hr] at hR
  constructor
  · linear_combination (1 - M.ν) * e3 - hR
  · linear_combination -M.ν * e3 - hR

/-- **(2.158) as printed** (Laffont-Martimort, p. 90) is false. For the utility function
`2 (1 - exp(-x))` and every model with `qH > 0`, the optimal menu and its multipliers violate
`S'(qi) = θH + l/(μ (1 - ν)) Δθ`. -/
theorem equation_2_158_printed_false (hH : 0 < M.qH) :
    ∃ u u' : ℝ → ℝ, UtilityFn u u' ∧
      ∀ m, IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m → ∀ l μ,
        -M.ν + l + μ * M.ν * u' (m.te - M.θL * m.qe) = 0 →
        -(1 - M.ν) - l + μ * (1 - M.ν) * u' (m.ti - M.θH * m.qi) = 0 →
          M.S' m.qi ≠ M.θH + l / (μ * (1 - M.ν)) * M.Δθ := by
  have h1 := cara_utilityFn one_pos
  have h : UtilityFn (fun x => 2 * cara 1 x) (fun x => 2 * cara' 1 x) :=
    ⟨by simp [h1.zero], fun x => (h1.deriv x).const_mul 2, fun x => mul_pos two_pos (h1.pos x),
      fun x y hxy => mul_lt_mul_of_pos_left (h1.anti hxy) two_pos⟩
  refine ⟨_, _, h, fun m hm l μ a b => ?_⟩
  obtain ⟨-, p0, p1, p2, -, p3, -, p4, p5⟩ := proposition_2_4 h hm hH
  obtain ⟨c1, c2⟩ := (equation_2_153_156 (M := M) h).1.1 ⟨a, b⟩
  have hν := M.one_sub_ν_pos
  simp only [cara, cara', div_one] at p2 p3 c1 c2
  set A := Real.exp (-1 * (m.te - M.θL * m.qe))
  set B := Real.exp (-1 * (m.ti - M.θH * m.qi))
  have hAB : M.ν * A + (1 - M.ν) * B = 1 := by linarith
  have hμ : μ = 1 / 2 := by
    have : μ * (2 * (M.ν * A + (1 - M.ν) * B)) = 1 := by
      linear_combination c1
    rw [hAB] at this; linarith
  have hD : M.ν * (2 * A) + (1 - M.ν) * (2 * B) = 2 := by linarith
  rw [hD] at p2 c2
  have hl : l = M.ν * (1 - M.ν) * (B - A) := by rw [c2]; ring
  have hBA : 0 < B - A := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  rw [p2, hμ, hl]
  have e : M.ν * (1 - M.ν) * (B - A) / (1 / 2 * (1 - M.ν)) = 2 * (M.ν * (B - A)) := by
    have := hν.ne'
    field_simp
  rw [e]
  have := mul_pos (mul_pos M.ν_pos hBA) M.Δθ_pos
  intro hc
  nlinarith

/-- **p. 67** (Laffont-Martimort). The inefficient type's output strictly decreases with absolute
risk aversion. -/
theorem claim_2_cara_decreasing {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hH : 0 < M.qH)
    {m n : Menu ℝ} (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff m)
    (hn : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara s))) M.payoff n) : n.qi < m.qi := by
  have h1 := cara_utilityFn hr
  have h2 := cara_utilityFn (hr.trans hrs)
  obtain ⟨-, e2, -, -⟩ := (proposition_2_4_optimal_iff h1).1 hm
  obtain ⟨-, d2, -, -⟩ := (proposition_2_4_optimal_iff h2).1 hn
  have hn0 := ((premObjective_max_bounds h2 d2).2 hH).1
  refine (premObjective_concaveFn h1).lt_max_of_deriv_pos e2 hn0 ?_
  have f := (premObjective_concaveFn h2).foc_of_max hn0 d2
  have g := mul_lt_mul_of_pos_right (rentSlope_cara_strictMono M.ν_pos M.ν_lt hr hrs
    (mul_pos M.Δθ_pos hn0)) M.Δθ_pos
  linarith

/-- **p. 67** (Laffont-Martimort). As risk aversion goes to zero, the inefficient type's output
converges to its first-best value and the ex post rents converge to those of (2.61). -/
theorem claim_2_cara_limit_zero {m : ℝ → Menu ℝ}
    (hm : ∀ r, 0 < r → IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff (m r)) :
    Filter.Tendsto (fun r => (m r).qi) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.qH) ∧
    Filter.Tendsto (fun r => (m r).te - M.θL * (m r).qe) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - M.ν) * (M.Δθ * M.qH))) ∧
    Filter.Tendsto (fun r => (m r).ti - M.θH * (m r).qi) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(M.ν * (M.Δθ * M.qH)))) := by
  have hq : Filter.Tendsto (fun r => (m r).qi) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.qH) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      rcases lt_or_ge a 0 with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact h0.trans_le ((proposition_2_4_optimal_iff (cara_utilityFn hr)).1 (hm r hr)).2.1.1
      · obtain ⟨x, hax, hx⟩ := exists_between ha
        have hx0 := h0.trans_lt hax
        have hd := mul_pos M.one_sub_ν_pos
          ((M.surplus.net M.θH).deriv_pos_of_lt M.qH_spec hx0 hx)
        have hl := (rentSlope_cara_tendsto_zero M.ν_pos M.ν_lt (M.Δθ * x)).mul_const M.Δθ
        rw [zero_mul] at hl
        filter_upwards [hl.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with r h1 hr
        have h := cara_utilityFn hr
        refine hax.trans ((premObjective_concaveFn h).lt_max_of_deriv_pos
          ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1 hx0 (sub_pos.2 h1))
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h := cara_utilityFn hr
      exact (premObjective_max_bounds h
        ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1).1.trans_lt ha
  -- the risk premium vanishes
  have hP : Filter.Tendsto (fun r => expRent M.ν (cara r) (M.Δθ * (m r).qi))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hl := (rentSlope_cara_tendsto_zero M.ν_pos M.ν_lt (M.Δθ * M.qH)).mul_const (M.Δθ * M.qH)
    rw [zero_mul] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have h := cara_utilityFn hr
      rcases eq_or_ne (M.Δθ * (m r).qi) 0 with h0 | h0
      · rw [h0, h.expRent_zero M.ν_pos M.ν_lt]
      · exact (h.expRent_pos M.ν_pos M.ν_lt h0).le
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have h := cara_utilityFn hr
      have e2 := ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1
      have a1 := mul_nonneg M.Δθ_pos.le e2.1
      have a2 := mul_le_mul_of_nonneg_left (premObjective_max_bounds h e2).1 M.Δθ_pos.le
      have a3 := (h.expRent_strictMonoOn M.ν_pos M.ν_lt).monotoneOn a1 (a1.trans a2) a2
      have a4 := h.expRent_subgradient M.ν_pos M.ν_lt (M.Δθ * M.qH) 0
      rw [h.expRent_zero M.ν_pos M.ν_lt] at a4
      linarith
  have hr : ∀ r, 0 < r → (m r).te - M.θL * (m r).qe =
      expRent M.ν (cara r) (M.Δθ * (m r).qi) + (1 - M.ν) * (M.Δθ * (m r).qi) ∧
      (m r).ti - M.θH * (m r).qi =
        expRent M.ν (cara r) (M.Δθ * (m r).qi) - M.ν * (M.Δθ * (m r).qi) := fun r hr => by
    obtain ⟨e1, e2⟩ := equation_2_67_68 hr (hm r hr)
    rw [expRent_cara M.ν_pos M.ν_lt hr, e1, e2]
    constructor <;> ring
  refine ⟨hq, ?_, ?_⟩
  · have := hP.add ((hq.const_mul M.Δθ).const_mul (1 - M.ν))
    rw [zero_add] at this
    exact this.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r h => (hr r h).1.symm)
  · have := hP.sub ((hq.const_mul M.Δθ).const_mul M.ν)
    rw [zero_sub] at this
    exact this.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r h => (hr r h).2.symm)

/-- **p. 67** (Laffont-Martimort). As risk aversion goes to infinity, the inefficient type's output
converges to `qSB` of Proposition 2.1 (which may be a corner `0`), and the ex post rents converge
to `Δθ qSB` and `0`. -/
theorem claim_2_cara_limit_top {m : ℝ → Menu ℝ}
    (hm : ∀ r, 0 < r → IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff (m r)) :
    Filter.Tendsto (fun r => (m r).qi) Filter.atTop (nhds M.qSB) ∧
    Filter.Tendsto (fun r => (m r).te - M.θL * (m r).qe) Filter.atTop (nhds (M.Δθ * M.qSB)) ∧
    Filter.Tendsto (fun r => (m r).ti - M.θH * (m r).qi) Filter.atTop (nhds 0) := by
  have hν := M.one_sub_ν_pos
  have hq : Filter.Tendsto (fun r => (m r).qi) Filter.atTop (nhds M.qSB) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [Filter.eventually_gt_atTop 0] with r hr
      have h := cara_utilityFn hr
      have e2 := ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1
      rcases M.qSB_nonneg.eq_or_lt with h0 | h0
      · rw [← h0] at ha; exact ha.trans_le e2.1
      · exact ha.trans (claim_2_riskAverse_above_qSB h (hm r hr)
          (h0.trans_le claim_2_downward.1))
    · intro a ha
      have ha0 := M.qSB_nonneg.trans_lt ha
      have hd := (M.surplus.net M.cV).deriv_neg_of_gt M.qSB_spec ha
      have hd' : (1 - M.ν) * (M.S' a - M.θH) < M.ν * M.Δθ := by
        have := mul_neg_of_pos_of_neg hν hd
        have e : (1 - M.ν) * (M.S' a - M.cV) =
            (1 - M.ν) * (M.S' a - M.θH) - M.ν * M.Δθ := by
          unfold cV; field_simp; ring
        linarith
      have hl := (rentSlope_cara_tendsto_top M.ν_pos M.ν_lt (mul_pos M.Δθ_pos ha0)).mul_const M.Δθ
      filter_upwards [hl.eventually (lt_mem_nhds hd'), Filter.eventually_gt_atTop 0] with r h1 hr
      have h := cara_utilityFn hr
      exact (premObjective_concaveFn h).max_lt_of_deriv_neg
        ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1 ha0 (sub_neg.2 h1)
  -- the logarithmic term vanishes
  have hL : Filter.Tendsto (fun r => 1 / r *
      Real.log (1 - M.ν + M.ν * Real.exp (-r * (M.Δθ * (m r).qi)))) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun r : ℝ => 1 / r * Real.log (1 - M.ν)) Filter.atTop
        (nhds 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (Real.log (1 - M.ν))
      simpa [one_div] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with r hr
      refine mul_le_mul_of_nonneg_left (Real.log_le_log hν ?_) (by positivity)
      linarith [mul_pos M.ν_pos (Real.exp_pos (-r * (M.Δθ * (m r).qi)))]
    · filter_upwards [Filter.eventually_gt_atTop 0] with r hr
      have e2 := ((proposition_2_4_optimal_iff (cara_utilityFn hr)).1 (hm r hr)).2.1
      have hx : Real.exp (-r * (M.Δθ * (m r).qi)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_nonneg hr.le (mul_nonneg M.Δθ_pos.le e2.1); linarith)
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (cara_mix_pos M.ν_pos M.ν_lt _).le ?_)
      nlinarith [mul_le_mul_of_nonneg_left hx M.ν_pos.le]
  refine ⟨hq, ?_, ?_⟩
  · have := (hq.const_mul M.Δθ).add hL
    rw [add_zero] at this
    exact this.congr' ((Filter.eventually_gt_atTop 0).mono fun r hr =>
      (equation_2_67_68 hr (hm r hr)).1.symm)
  · exact hL.congr' ((Filter.eventually_gt_atTop 0).mono fun r hr =>
      (equation_2_67_68 hr (hm r hr)).2.symm)

/-- **p. 67** (Laffont-Martimort). An agent with infinite risk aversion at the zero utility level,
who evaluates a menu by the smaller of the two rents, accepts ex ante exactly the menus that satisfy
the ex post participation constraints. The ex ante problem is then the problem of
Proposition 2.1. -/
theorem claim_2_infinite_riskAversion {m : Menu ℝ} :
    (M.ExAnteFeasible (fun Ue Ui => 0 ≤ min Ue Ui) m ↔ M.IncentiveFeasible m) ∧
      (IsBest (M.ExAnteFeasible fun Ue Ui => 0 ≤ min Ue Ui) M.payoff m ↔ M.Optimal m) := by
  have h : M.ExAnteFeasible (fun Ue Ui => 0 ≤ min Ue Ui) = M.IncentiveFeasible := by
    funext m
    exact propext (and_congr Iff.rfl (and_congr Iff.rfl le_min_iff))
  rw [h]
  exact ⟨Iff.rfl, Iff.rfl⟩

end BasicModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stochastic mechanisms

Laffont and Martimort, Section 2.14 (pp. 71-74), (2.76)-(2.82), Figures 2.8 and 2.9.

A random direct mechanism assigns to each report a probability measure over pairs
`(output, transfer)`. Preferences are linear in the transfer.

* `claim_2_random_le`: in the model of Section 2.11 (gross surplus `S(q)` independent of the type,
  costs `CL ≤ CH`, no further assumption), **no** random mechanism gives the principal more than the
  best deterministic menu, whatever the shape of `Φ`; `claim_2_random_optimal`: the deterministic
  optimum is optimal among all random mechanisms; `claim_2_random_support`: an optimal random
  mechanism only randomises over maximisers of (2.80). Convexity of `Φ` is not needed.
* `claim_2_expost_randomization_printed_false`: the claim of pp. 73-74, that with a non-convex `Φ`
  the principal gains by randomising, is false; the example has two distinct optimal menus, as in
  Figure 2.8, and a non-convex `Φ`.
* `claim_2_jensen`: the book's argument by Jensen's inequality for convex `Φ`.
* `equation_2_81`: the set (2.81) is convex iff `Φ` is.

The reduction works because the neglected constraint (2.77) is implied at the optimum. Where (2.77)
matters, as under the common values of Section 2.11.2, randomisation can help:
`claim_2_random_commonValues`.
-/

namespace Incentives.RentExtraction

open MeasureTheory

/-- A lottery over pairs `(q, t)` with nonnegative outputs, for which the expected transfer, surplus
and costs exist. -/
structure IsLottery (S CL CH : ℝ → ℝ) (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ x.1
  int_t : Integrable (fun x : ℝ × ℝ => x.2) μ
  int_S : Integrable (fun x : ℝ × ℝ => S x.1) μ
  int_L : Integrable (fun x : ℝ × ℝ => CL x.1) μ
  int_H : Integrable (fun x : ℝ × ℝ => CH x.1) μ

/-- The expected utility `E[t - C(q)]` from a lottery. -/
noncomputable def lotteryU (C : ℝ → ℝ) (μ : Measure (ℝ × ℝ)) : ℝ := ∫ x, (x.2 - C x.1) ∂μ

/-- Incentive feasible random direct mechanisms `(μe, μi)`: each type weakly prefers his own
lottery, and accepts it before the draw. -/
def RandomFeasible (S CL CH : ℝ → ℝ) (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : Prop :=
  (IsLottery S CL CH p.1 ∧ IsLottery S CL CH p.2) ∧
    (lotteryU CL p.2 ≤ lotteryU CL p.1 ∧ lotteryU CH p.1 ≤ lotteryU CH p.2) ∧
      0 ≤ lotteryU CL p.1 ∧ 0 ≤ lotteryU CH p.2

/-- The principal's expected payoff `ν E[S(q) - t] + (1 - ν) E[S(q) - t]` from the two
lotteries. -/
noncomputable def randomPayoff (S : ℝ → ℝ) (ν : ℝ) (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  ν * ∫ x, (S x.1 - x.2) ∂p.1 + (1 - ν) * ∫ x, (S x.1 - x.2) ∂p.2

/-- The random mechanism that puts probability one on the contracts of a menu. -/
noncomputable def Menu.toRandom (m : Menu ℝ) : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) :=
  (Measure.dirac (m.qe, m.te), Measure.dirac (m.qi, m.ti))

/-- The virtual surplus (2.80) for costs `CL`, `CH`. -/
def virtOf (S CL CH : ℝ → ℝ) (ν q : ℝ) : ℝ := (1 - ν) * (S q - CH q) - ν * (CH q - CL q)

variable {S CL CH : ℝ → ℝ} {ν : ℝ}

/-- **p. 72** (Laffont-Martimort): randomness of transfers is useless. Expected utilities and
payoffs depend on the transfer lottery only through its mean. -/
theorem claim_2_random_transfers {μ : Measure (ℝ × ℝ)} (h : IsLottery S CL CH μ) :
    lotteryU CL μ = ∫ x, x.2 ∂μ - ∫ x, CL x.1 ∂μ ∧ lotteryU CH μ = ∫ x, x.2 ∂μ - ∫ x, CH x.1 ∂μ ∧
      ∫ x, (S x.1 - x.2) ∂μ = ∫ x, S x.1 ∂μ - ∫ x, x.2 ∂μ :=
  ⟨integral_sub h.int_t h.int_L, integral_sub h.int_t h.int_H, integral_sub h.int_S h.int_t⟩

/-- Deterministic menus are random mechanisms, with the same constraints and the same payoff. -/
theorem Menu.toRandom_spec (m : Menu ℝ) :
    (RandomFeasible S CL CH m.toRandom ↔ m.Feasible (Set.Ici 0) CL CH (exPost 0 0)) ∧
      randomPayoff S ν m.toRandom = m.payoff S S ν := by
  have hl : ∀ q t : ℝ, 0 ≤ q → IsLottery S CL CH (Measure.dirac (q, t)) := fun q t hq =>
    ⟨inferInstance, by rw [ae_dirac_eq]; exact hq, integrable_dirac (by simp),
      integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp)⟩
  constructor
  · simp only [RandomFeasible, toRandom, lotteryU, integral_dirac]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have a1 := h1.nonneg
      have a2 := h2.nonneg
      rw [ae_dirac_eq] at a1 a2
      exact ⟨⟨a1, a2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨hl _ _ h1, hl _ _ h2⟩, h3⟩
  · simp only [randomPayoff, toRandom, integral_dirac, payoff]

/-- Upper bound of the payoff of a random mechanism by expected social values. -/
theorem random_payoff_le (h0 : 0 < ν) {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)}
    (hp : RandomFeasible S CL CH p) : randomPayoff S ν p ≤
      ν * ∫ x, (S x.1 - CL x.1) ∂p.1 + ∫ x, virtOf S CL CH ν x.1 ∂p.2 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, -⟩, h5, h6⟩ := hp
  obtain ⟨a1, -, a3⟩ := claim_2_random_transfers h1
  obtain ⟨b1, b2, b3⟩ := claim_2_random_transfers h2
  have c1 : ∫ x, (S x.1 - CL x.1) ∂p.1 = ∫ x, S x.1 ∂p.1 - ∫ x, CL x.1 ∂p.1 :=
    integral_sub h1.int_S h1.int_L
  have c2 : ∫ x, virtOf S CL CH ν x.1 ∂p.2 =
      (1 - ν) * (∫ x, S x.1 ∂p.2 - ∫ x, CH x.1 ∂p.2) -
        ν * (∫ x, CH x.1 ∂p.2 - ∫ x, CL x.1 ∂p.2) := by
    have i1 : Integrable (fun x : ℝ × ℝ => (1 - ν) * (S x.1 - CH x.1)) p.2 :=
      (h2.int_S.sub h2.int_H).const_mul _
    have i2 : Integrable (fun x : ℝ × ℝ => ν * (CH x.1 - CL x.1)) p.2 :=
      (h2.int_H.sub h2.int_L).const_mul _
    unfold virtOf
    rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_sub h2.int_S h2.int_H,
      integral_sub h2.int_H h2.int_L]
  rw [a1] at h3 h5; rw [b1] at h3; rw [b2] at h6
  rw [randomPayoff, a3, b3, c1, c2]
  have := mul_le_mul_of_nonneg_left h3 h0.le
  linarith

/-- The mean of a function of the output under a lottery is at most its maximum over `q ≥ 0`, with
equality iff the output is a maximiser almost surely. -/
theorem lottery_mean_le {μ : Measure (ℝ × ℝ)} (h : IsLottery S CL CH μ) {W : ℝ → ℝ} {a : ℝ}
    (hW : Integrable (fun x : ℝ × ℝ => W x.1) μ) (ha : OutputMax W a) :
    ∫ x, W x.1 ∂μ ≤ W a ∧ (∫ x, W x.1 ∂μ = W a → ∀ᵐ x ∂μ, OutputMax W x.1) := by
  have := h.prob
  have hle : ∀ᵐ x ∂μ, W x.1 ≤ W a := h.nonneg.mono fun x hx => ha.2 _ hx
  have hi : Integrable (fun x : ℝ × ℝ => W a - W x.1) μ := (integrable_const _).sub hW
  have he : ∫ x, (W a - W x.1) ∂μ = W a - ∫ x, W x.1 ∂μ := by
    rw [integral_sub (integrable_const _) hW]; simp
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ × ℝ => W a - W x.1 := hle.mono fun x hx => sub_nonneg.2 hx
  refine ⟨by have := integral_nonneg_of_ae hnn; linarith, fun heq => ?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 (by rw [he, heq, sub_self])
  filter_upwards [hz, h.nonneg] with x hx hx0
  exact ⟨hx0, fun y hy => (ha.2 y hy).trans (sub_eq_zero.1 hx).le⟩

/-- **Section 2.14** (Laffont-Martimort, pp. 71-74), corrected. Let `CL ≤ CH` on `q ≥ 0`. If `m` is
an optimal deterministic menu, then no incentive feasible random mechanism gives the principal a
higher payoff. Nothing is assumed on the curvature of `S`, `CL`, `CH` or `Φ`. -/
theorem claim_2_random_le (h0 : 0 < ν) (h1 : ν < 1) (hC : ∀ q, 0 ≤ q → CL q ≤ CH q) {m : Menu ℝ}
    (hm : m.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0))
    {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)} (hp : RandomFeasible S CL CH p) :
    randomPayoff S ν p ≤ m.payoff S S ν ∧
      (randomPayoff S ν p = m.payoff S S ν →
        (∀ᵐ x ∂p.1, OutputMax (fun q => S q - CL q) x.1) ∧
          ∀ᵐ x ∂p.2, OutputMax (virtOf S CL CH ν) x.1) := by
  have hopt := (Program.optimal_iff (P := Menu.program (Set.Ici 0) S S CL CH ν) (k := 1) (ue := 0)
    (ui := 0) h0 h1 ⟨zero_le_one, fun q _ => by simp only [Menu.program]; ring⟩
    (fun q hq => by rw [zero_add]; exact sub_nonneg.2 (hC q hq)) (K := m.toRent CL CH)).1
    ((Menu.isOptimal_iff _ S S CL CH ν _ m).1 hm)
  obtain ⟨e1, e2, e3, e4⟩ := hopt
  have hqe : OutputMax (fun q => S q - CL q) m.qe := e1
  have hqi : OutputMax (virtOf S CL CH ν) m.qi := e2
  have hval : m.payoff S S ν = ν * (S m.qe - CL m.qe) + virtOf S CL CH ν m.qi := by
    simp only [Menu.toRent, Menu.program] at e3 e4
    unfold Menu.payoff virtOf
    linear_combination -ν * e3 - (1 - ν) * e4
  have hub := random_payoff_le h0 hp
  obtain ⟨a1, a2⟩ := lottery_mean_le (W := fun q => S q - CL q) hp.1.1
    (hp.1.1.int_S.sub hp.1.1.int_L) hqe
  obtain ⟨b1, b2⟩ := lottery_mean_le (W := virtOf S CL CH ν) hp.1.2
    (((hp.1.2.int_S.sub hp.1.2.int_H).const_mul _).sub
      ((hp.1.2.int_H.sub hp.1.2.int_L).const_mul _)) hqi
  have a3 := mul_le_mul_of_nonneg_left a1 h0.le
  refine ⟨by rw [hval]; linarith, fun heq => ⟨a2 ?_, b2 ?_⟩⟩
  · refine le_antisymm a1 (le_of_mul_le_mul_left ?_ h0)
    linarith
  · linarith

/-- **Section 2.14** (Laffont-Martimort), corrected: an optimal deterministic menu is optimal among
all random mechanisms. -/
theorem claim_2_random_optimal (h0 : 0 < ν) (h1 : ν < 1) (hC : ∀ q, 0 ≤ q → CL q ≤ CH q)
    {m : Menu ℝ} (hm : m.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0)) :
    IsBest (RandomFeasible S CL CH) (randomPayoff S ν) m.toRandom :=
  ⟨(m.toRandom_spec (ν := ν)).1.2 hm.1, fun _ hp => by
    rw [(m.toRandom_spec (CL := CL) (CH := CH)).2]; exact (claim_2_random_le h0 h1 hC hm hp).1⟩

/-- **p. 72** (Laffont-Martimort): "the optimal mechanism cannot be stochastic". If (2.80) and
`S - CL` have unique maximisers, in particular if `S` is strictly concave and `Φ` convex, then the
outputs of an optimal random mechanism are deterministic. -/
theorem claim_2_random_support (h0 : 0 < ν) (h1 : ν < 1) (hC : ∀ q, 0 ≤ q → CL q ≤ CH q)
    {m : Menu ℝ} (hm : m.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0))
    (hu1 : ∀ x y, OutputMax (fun q => S q - CL q) x → OutputMax (fun q => S q - CL q) y → x = y)
    (hu2 : ∀ x y, OutputMax (virtOf S CL CH ν) x → OutputMax (virtOf S CL CH ν) y → x = y)
    {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)}
    (hp : IsBest (RandomFeasible S CL CH) (randomPayoff S ν) p) :
    ∃ qe qi, (∀ᵐ x ∂p.1, x.1 = qe) ∧ ∀ᵐ x ∂p.2, x.1 = qi := by
  have hopt := claim_2_random_optimal h0 h1 hC hm
  have heq : randomPayoff S ν p = m.payoff S S ν := by
    rw [← m.toRandom_spec (S := S) (CL := CL) (CH := CH) (ν := ν) |>.2]
    exact le_antisymm (hopt.2 _ hp.1) (hp.2 _ hopt.1)
  obtain ⟨a, b⟩ := (claim_2_random_le h0 h1 hC hm hp.1).2 heq
  have := hp.1.1.1.prob
  have := hp.1.1.2.prob
  obtain ⟨x, hx⟩ := a.exists
  obtain ⟨y, hy⟩ := b.exists
  exact ⟨x.1, y.1, a.mono fun z hz => hu1 _ _ hz hx, b.mono fun z hz => hu2 _ _ hz hy⟩

/-- **p. 72** (Laffont-Martimort), for the cost model of Section 2.11 with `Φ` convex: an optimal
random mechanism has deterministic outputs. -/
theorem claim_2_convexRent_deterministic {M : CostModel} (hc : M.ConvexRent) {m : Menu ℝ}
    (hm : M.Optimal m) {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)}
    (hp : IsBest (RandomFeasible M.S (fun q => M.C q M.θL) (fun q => M.C q M.θH))
      (randomPayoff M.S M.ν) p) :
    ∃ qe qi, (∀ᵐ x ∂p.1, x.1 = qe) ∧ ∀ᵐ x ∂p.2, x.1 = qi :=
  claim_2_random_support M.ν_pos M.ν_lt M.C_le hm
    (fun _ _ h1 h2 => (M.net M.θL_mem).max_unique h1 h2)
    (fun _ _ h1 h2 => (M.virt_concaveFn hc).max_unique h1 h2) hp

/-- **p. 73** (Laffont-Martimort), ex ante randomisation. A lottery, observed by the agent before he
reports, over incentive feasible menus gives at most the payoff of an optimal menu; the mixture of
two optimal menus gives exactly the same. -/
theorem claim_2_exante_randomization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : Menu ℝ}
    (hm : m.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0)) {f : Ω → Menu ℝ}
    (hf : ∀ᵐ ω ∂P, (f ω).Feasible (Set.Ici 0) CL CH (exPost 0 0))
    (hi : Integrable (fun ω => (f ω).payoff S S ν) P) :
    ∫ ω, (f ω).payoff S S ν ∂P ≤ m.payoff S S ν ∧
      ∀ n : Menu ℝ, n.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0) → ∀ a : ℝ,
        a * m.payoff S S ν + (1 - a) * n.payoff S S ν = m.payoff S S ν := by
  constructor
  · have := integral_mono_ae hi (integrable_const (m.payoff S S ν))
      (hf.mono fun ω hω => hm.2 _ hω)
    simpa using this
  · intro n hn a
    rw [le_antisymm (hm.2 _ hn.1) (hn.2 _ hm.1)]; ring

/-- **p. 72** (Laffont-Martimort): Jensen's argument. Let `S - CH` and `S - CL` be concave and `Φ`
convex on `q ≥ 0`. Replace an incentive feasible random mechanism by its expected outputs and
expected rents. Then (2.76), (2.78), (2.79) still hold and the principal's payoff does not fall. The
constraint (2.77), which the book neglects, need not be preserved. -/
theorem claim_2_jensen (h0 : 0 < ν) (h1 : ν < 1)
    (hL : ConcaveOn ℝ (Set.Ici 0) fun q => S q - CL q)
    (hH : ConcaveOn ℝ (Set.Ici 0) fun q => S q - CH q)
    (hcL : ContinuousOn (fun q => S q - CL q) (Set.Ici 0))
    (hcH : ContinuousOn (fun q => S q - CH q) (Set.Ici 0))
    (hΦ : ConvexOn ℝ (Set.Ici 0) fun q => CH q - CL q)
    {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)} (hp : RandomFeasible S CL CH p)
    (hq1 : Integrable (fun x : ℝ × ℝ => x.1) p.1) (hq2 : Integrable (fun x : ℝ × ℝ => x.1) p.2) :
    let Ue := lotteryU CL p.1
    let Ui := lotteryU CH p.2
    let qe := ∫ x, x.1 ∂p.1
    let qi := ∫ x, x.1 ∂p.2
    Ue ≥ Ui + (CH qi - CL qi) ∧ 0 ≤ Ue ∧ 0 ≤ Ui ∧
      randomPayoff S ν p ≤ ν * (S qe - CL qe - Ue) + (1 - ν) * (S qi - CH qi - Ui) := by
  intro Ue Ui qe qi
  obtain ⟨⟨l1, l2⟩, ⟨h3, -⟩, h5, h6⟩ := hp
  have := l1.prob
  have := l2.prob
  have hcΦ : ContinuousOn (fun q => CH q - CL q) (Set.Ici 0) := by
    refine (hcL.sub hcH).congr fun x _ => ?_
    change _ = S x - CL x - (S x - CH x)
    ring
  have j1 := hΦ.map_integral_le hcΦ isClosed_Ici l2.nonneg hq2 (l2.int_H.sub l2.int_L)
  have j2 := hL.le_map_integral hcL isClosed_Ici l1.nonneg hq1 (l1.int_S.sub l1.int_L)
  have j3 := hH.le_map_integral hcH isClosed_Ici l2.nonneg hq2 (l2.int_S.sub l2.int_H)
  obtain ⟨a1, -, a3⟩ := claim_2_random_transfers l1
  obtain ⟨b1, b2, b3⟩ := claim_2_random_transfers l2
  rw [integral_sub l2.int_H l2.int_L] at j1
  rw [integral_sub l1.int_S l1.int_L] at j2
  rw [integral_sub l2.int_S l2.int_H] at j3
  have k1 := mul_le_mul_of_nonneg_left j2 h0.le
  have k2 := mul_le_mul_of_nonneg_left j3 (sub_pos.2 h1).le
  refine ⟨?_, h5, h6, ?_⟩
  · simp only [Ue, Ui, qi]
    rw [b2]; rw [b1] at h3; linarith
  · simp only [Ue, Ui, qe, qi]
    rw [randomPayoff, a3, b3, a1, b2]; linarith

/-- **(2.81)** (Laffont-Martimort, p. 73). The set of pairs `(q, Ue)` with `Ue ≥ Φ(q)`, `q ≥ 0`, is
convex iff `Φ` is convex. -/
theorem equation_2_81 {Φ : ℝ → ℝ} :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ici (0 : ℝ) ∧ Φ p.1 ≤ p.2} ↔ ConvexOn ℝ (Set.Ici 0) Φ :=
  convexOn_iff_convex_epigraph.symm

/-- **p. 72** (Laffont-Martimort): `C_qqθ ≥ 0`, in the form `ConvexRent`, makes `Φ` convex. -/
theorem claim_2_convexRent {M : CostModel} (hc : M.ConvexRent) :
    ConvexOn ℝ (Set.Ici 0) M.Φ := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) M.Φ_cont ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => (M.Φ_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(M.Φ_deriv hx).deriv, (M.Φ_deriv hy).deriv]
    exact hc hx hy hxy

/-- The surplus `12 √q` of the example with two maximisers. -/
noncomputable def twoPeakS (q : ℝ) : ℝ := 12 * √q

/-- The inefficient type's cost `7 q - 3 q √q + q²/2` of the example with two maximisers. The
efficient type's cost is `q`. -/
noncomputable def twoPeakCH (q : ℝ) : ℝ := 7 * q - 3 * (q * √q) + q ^ 2 / 2

/-- The example of Figure 2.8: surplus `12 √q`, costs `q` and `7 q - 3 q √q + q²/2`, `ν = 1/2`. Then
`Φ` is nonnegative but not convex, and (2.80) is maximal exactly at `q = 1` and `q = 4`. -/
theorem twoPeak_spec : (∀ q : ℝ, 0 ≤ q → q ≤ twoPeakCH q) ∧
    ¬ ConvexOn ℝ (Set.Ici 0) (fun q => twoPeakCH q - q) ∧
    OutputMax (fun q => twoPeakS q - q) 36 ∧
    ∀ q, OutputMax (virtOf twoPeakS id twoPeakCH (1 / 2)) q ↔ q = 1 ∨ q = 4 := by
  have s4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s94 : √(9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s36 : √(36 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv : ∀ q, 0 ≤ q → virtOf twoPeakS id twoPeakCH (1 / 2) q =
      2 - ((√q - 1) * (√q - 2)) ^ 2 / 2 := fun q hq => by
    have := Real.sq_sqrt hq
    simp only [virtOf, twoPeakS, twoPeakCH, id]
    set x := √q
    rw [← this]; ring
  refine ⟨fun q hq => ?_, fun hc => ?_, ⟨by norm_num, fun q hq => ?_⟩, fun q => ?_⟩
  · have h1 := Real.sq_sqrt hq
    have h2 := Real.sqrt_nonneg q
    unfold twoPeakCH
    set x := √q
    rw [← h1]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x - 3))]
  · have := hc.2 (Set.mem_Ici.2 (zero_le_one (α := ℝ))) (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 4))
      (by norm_num : (0 : ℝ) ≤ 7 / 12) (by norm_num : (0 : ℝ) ≤ 5 / 12) (by norm_num)
    norm_num [twoPeakCH, s4, s94] at this
  · have h1 := Real.sq_sqrt hq
    simp only [twoPeakS]
    rw [s36]
    nlinarith [sq_nonneg (√q - 6)]
  · constructor
    · rintro ⟨h0, hmax⟩
      have h1 := hmax 1 zero_le_one
      rw [hv q h0, hv 1 zero_le_one, Real.sqrt_one] at h1
      have h2 : (√q - 1) * (√q - 2) = 0 := by
        have : ((√q - 1) * (√q - 2)) ^ 2 = 0 :=
          le_antisymm (by linarith) (sq_nonneg _)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have h3 := Real.sq_sqrt h0
      rcases mul_eq_zero.1 h2 with h | h
      · left; rw [← h3, sub_eq_zero.1 h]; norm_num
      · right; rw [← h3, sub_eq_zero.1 h]; norm_num
    · have hz : ∀ q, 0 ≤ q → (√q - 1) * (√q - 2) = 0 →
          OutputMax (virtOf twoPeakS id twoPeakCH (1 / 2)) q := fun q h0 h => by
        refine ⟨h0, fun x hx => ?_⟩
        rw [hv q h0, hv x hx, h]
        linarith [sq_nonneg ((√x - 1) * (√x - 2))]
      rintro (rfl | rfl)
      · exact hz 1 zero_le_one (by simp)
      · exact hz 4 (by norm_num) (by rw [s4]; norm_num)

/-- **pp. 73-74, Figures 2.8 and 2.9** (Laffont-Martimort), as printed, are false: "the principal
can achieve a payoff which is strictly greater than what he obtains with deterministic mechanisms".
In the example `twoPeak_spec`, with `Φ` not convex and two distinct optimal deterministic menus `A`
and `B` (outputs 1 and 4), the principal's payoff from every random mechanism is at most that of
`A`, which equals that of `B`. The point
`D` of Figure 2.9 evaluates (2.82) at the mean output of the lottery, but the principal receives
the mean of (2.82), which is smaller because `S - CH` is concave. -/
theorem claim_2_expost_randomization_printed_false :
    ∃ A B : Menu ℝ, A.qi ≠ B.qi ∧
      A.IsOptimal (Set.Ici 0) twoPeakS twoPeakS id twoPeakCH (1 / 2) (exPost 0 0) ∧
      B.IsOptimal (Set.Ici 0) twoPeakS twoPeakS id twoPeakCH (1 / 2) (exPost 0 0) ∧
      ¬ ∃ p, RandomFeasible twoPeakS id twoPeakCH p ∧
        A.payoff twoPeakS twoPeakS (1 / 2) < randomPayoff twoPeakS (1 / 2) p := by
  obtain ⟨h1, -, h3, h4⟩ := twoPeak_spec
  have hopt : ∀ q, (q = 1 ∨ q = 4) →
      (⟨36 + (twoPeakCH q - q), 36, twoPeakCH q, q⟩ : Menu ℝ).IsOptimal (Set.Ici 0) twoPeakS
        twoPeakS id twoPeakCH (1 / 2) (exPost 0 0) := fun q hq => by
    rw [Menu.isOptimal_iff, Program.optimal_iff (k := 1) (by norm_num [Menu.program])
      (by norm_num [Menu.program]) ⟨zero_le_one, fun q _ => by simp only [Menu.program]; ring⟩
      (fun q hq => by rw [zero_add]; exact sub_nonneg.2 (h1 q hq))]
    refine ⟨h3, (h4 q).2 hq, ?_, ?_⟩
    · simp only [Menu.toRent, Menu.program, id]; ring
    · simp only [Menu.toRent]; ring
  refine ⟨_, _, ?_, hopt 1 (Or.inl rfl), hopt 4 (Or.inr rfl), ?_⟩
  · norm_num
  · rintro ⟨p, hp, hlt⟩
    exact absurd (claim_2_random_le (by norm_num) (by norm_num) h1 (hopt 1 (Or.inl rfl)) hp).1
      (not_le.2 hlt)

/-- **Random mechanisms can help under common values**, where the constraint (2.77) binds. Let
`ν = 1/2`, costs `q + q²` and `q + q² + q³` (so that `Φ(q) = q³` is even convex), and surpluses `q`
with the efficient and `9 q` with the inefficient type. Let the efficient type produce `2` with
probability `1/8` and `0` otherwise, for the transfer `7/4`, and the inefficient type produce `1`
for the transfer `3`. All incentive and participation constraints hold in expectation, and the
principal gets `9/4`, strictly more than from any incentive feasible deterministic menu. -/
theorem claim_2_random_commonValues :
    let CL : ℝ → ℝ := fun q => q + q ^ 2
    let CH : ℝ → ℝ := fun q => q + q ^ 2 + q ^ 3
    ((7 / 4 - (1 / 8 * CL 2 + 7 / 8 * CL 0) ≥ 3 - CL 1 ∧
        3 - CH 1 ≥ 7 / 4 - (1 / 8 * CH 2 + 7 / 8 * CH 0)) ∧
      0 ≤ 7 / 4 - (1 / 8 * CL 2 + 7 / 8 * CL 0) ∧ 0 ≤ 3 - CH 1) ∧
    (1 / 2 * ((1 / 8 * 2 + 7 / 8 * 0) - 7 / 4) + 1 / 2 * (9 * 1 - 3) = (9 / 4 : ℝ)) ∧
    ∀ m : Menu ℝ, m.Feasible (Set.Ici 0) CL CH (exPost 0 0) →
      m.payoff (fun q => q) (fun q => 9 * q) (1 / 2) < 9 / 4 := by
  intro CL CH
  refine ⟨by simp only [CL, CH]; norm_num, by norm_num, ?_⟩
  rintro ⟨te, x, ti, y⟩ ⟨⟨hx, hy⟩, ⟨h1, h2⟩, h3, h4⟩
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  simp only [CL, CH] at h1 h2 h3 h4
  have h5 : y ^ 3 ≤ x ^ 3 := by linarith
  have h6 : y ≤ x := le_of_pow_le_pow_left₀ three_ne_zero hx' h5
  have h7 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy' h6 2
  simp only [Menu.payoff]
  nlinarith [mul_nonneg hy' (sq_nonneg (y - 7 / 8)), sq_nonneg (y - 7 / 8)]

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An ex post verifiable signal

Laffont and Martimort, Section 2.15.1 (pp. 75-76), (2.83)-(2.87), footnote 25.

A binary signal realises after the report; the efficient type gets `σ1` with probability `m1`, the
inefficient type gets `σ2` with probability `m2`. Rents and outputs depend on the report and the
signal.

* `claim_2_signal_determinant`: the determinant of the system (2.83)-(2.86) is
  `-(m1 + m2 - 1)²`.
* `equation_2_87`: if `m1 + m2 ≠ 1`, any outputs can be implemented with both participation
  constraints binding and both incentive constraints slack by any prescribed amount `s ≥ 0`
  (binding for `s = 0`; footnote 25 for `s > 0`).
* `claim_2_signal_firstBest`: then the first best is the optimum among all contracts.
* `claim_2_signal_uninformative`: if `m1 + m2 = 1`, the principal gets exactly the payoff of
  Proposition 2.1.
-/

namespace Incentives.RentExtraction

/-- Rents `u` and outputs `q` contingent on the report (first index, `1` the efficient type) and on
the signal (second index). -/
structure SignalContract where
  u11 : ℝ
  u12 : ℝ
  u21 : ℝ
  u22 : ℝ
  q11 : ℝ
  q12 : ℝ
  q21 : ℝ
  q22 : ℝ

/-- **(2.83)-(2.86)** (Laffont-Martimort, p. 75) as a linear system in `(u11, u12, u21, u22)`, and
its determinant: it is nonzero iff `1 - m1 - m2 ≠ 0`, condition (2.87). -/
theorem claim_2_signal_determinant (m1 m2 : ℝ) :
    Matrix.det !![m1, 1 - m1, -m1, -(1 - m1); -(1 - m2), -m2, 1 - m2, m2;
      m1, 1 - m1, 0, 0; 0, 0, 1 - m2, m2] = -(m1 + m2 - 1) ^ 2 ∧
    (Matrix.det !![m1, 1 - m1, -m1, -(1 - m1); -(1 - m2), -m2, 1 - m2, m2;
      m1, 1 - m1, 0, 0; 0, 0, 1 - m2, m2] ≠ 0 ↔ 1 - m1 - m2 ≠ 0) := by
  have h : Matrix.det !![m1, 1 - m1, -m1, -(1 - m1); -(1 - m2), -m2, 1 - m2, m2;
      m1, 1 - m1, 0, 0; 0, 0, 1 - m2, m2] = -(m1 + m2 - 1) ^ 2 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  refine ⟨h, ?_⟩
  rw [h, neg_ne_zero, pow_ne_zero_iff two_ne_zero, ← neg_ne_zero]
  rw [show -(m1 + m2 - 1) = 1 - m1 - m2 by ring]

/-- Two lotteries over the signal with different likelihoods span all pairs of expected values. -/
theorem signal_span {m1 m2 : ℝ} (h : m1 + m2 ≠ 1) (a b : ℝ) :
    ∃ x y : ℝ, m1 * x + (1 - m1) * y = a ∧ (1 - m2) * x + m2 * y = b := by
  have hk : m1 + m2 - 1 ≠ 0 := sub_ne_zero.2 h
  refine ⟨(m2 * a - (1 - m1) * b) / (m1 + m2 - 1), (m1 * b - (1 - m2) * a) / (m1 + m2 - 1), ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

namespace BasicModel

variable (M : BasicModel)

/-- Incentive feasibility with a verifiable signal: nonnegative outputs and (2.83)-(2.86). -/
def SignalFeasible (m1 m2 : ℝ) (c : SignalContract) : Prop :=
  (0 ≤ c.q11 ∧ 0 ≤ c.q12 ∧ 0 ≤ c.q21 ∧ 0 ≤ c.q22) ∧
    (m1 * c.u11 + (1 - m1) * c.u12 ≥
        m1 * (c.u21 + M.Δθ * c.q21) + (1 - m1) * (c.u22 + M.Δθ * c.q22) ∧
      (1 - m2) * c.u21 + m2 * c.u22 ≥
        (1 - m2) * (c.u11 - M.Δθ * c.q11) + m2 * (c.u12 - M.Δθ * c.q12)) ∧
    m1 * c.u11 + (1 - m1) * c.u12 ≥ 0 ∧ (1 - m2) * c.u21 + m2 * c.u22 ≥ 0

/-- The principal's expected payoff with a verifiable signal. -/
def signalPayoff (m1 m2 : ℝ) (c : SignalContract) : ℝ :=
  M.ν * (m1 * (M.S c.q11 - M.θL * c.q11 - c.u11) + (1 - m1) * (M.S c.q12 - M.θL * c.q12 - c.u12)) +
    (1 - M.ν) * ((1 - m2) * (M.S c.q21 - M.θH * c.q21 - c.u21) +
      m2 * (M.S c.q22 - M.θH * c.q22 - c.u22))

variable {M}

/-- **(2.87) and footnote 25** (Laffont-Martimort, p. 76). If the signal is informative,
`m1 + m2 ≠ 1`, then for all outputs and every `s` there are rents such that both participation
constraints bind and both incentive constraints are slack by exactly `s`. With `s = 0` all four
constraints bind; with `s > 0` the incentive constraints are strict. -/
theorem equation_2_87 {m1 m2 : ℝ} (h : m1 + m2 ≠ 1) (q11 q12 q21 q22 s : ℝ) :
    ∃ u11 u12 u21 u22 : ℝ,
      m1 * u11 + (1 - m1) * u12 =
        m1 * (u21 + M.Δθ * q21) + (1 - m1) * (u22 + M.Δθ * q22) + s ∧
      (1 - m2) * u21 + m2 * u22 =
        (1 - m2) * (u11 - M.Δθ * q11) + m2 * (u12 - M.Δθ * q12) + s ∧
      m1 * u11 + (1 - m1) * u12 = 0 ∧ (1 - m2) * u21 + m2 * u22 = 0 := by
  obtain ⟨u11, u12, a1, a2⟩ := signal_span h 0 (M.Δθ * ((1 - m2) * q11 + m2 * q12) - s)
  obtain ⟨u21, u22, b1, b2⟩ := signal_span h (-(M.Δθ * (m1 * q21 + (1 - m1) * q22)) - s) 0
  refine ⟨u11, u12, u21, u22, ?_, ?_, a1, b2⟩
  · linear_combination a1 - b1
  · linear_combination b2 - a2

/-- The payoff of every incentive feasible contract is at most the first-best expected surplus. -/
theorem signalPayoff_le {m1 m2 : ℝ} (h1 : 0 ≤ m1) (h1' : m1 ≤ 1) (h2 : 0 ≤ m2) (h2' : m2 ≤ 1)
    {c : SignalContract} (hc : M.SignalFeasible m1 m2 c) :
    M.signalPayoff m1 m2 c ≤ M.firstBestValue := by
  obtain ⟨⟨q1, q2, q3, q4⟩, -, r1, r2⟩ := hc
  have a1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q1) h1
  have a2 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q2) (sub_nonneg.2 h1')
  have a3 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ q3) (sub_nonneg.2 h2')
  have a4 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ q4) h2
  simp only at a1 a2 a3 a4
  have b1 := mul_le_mul_of_nonneg_left (show m1 * (M.S c.q11 - M.θL * c.q11 - c.u11) +
    (1 - m1) * (M.S c.q12 - M.θL * c.q12 - c.u12) ≤ M.S M.qL - M.θL * M.qL by linarith) M.ν_pos.le
  have b2 := mul_le_mul_of_nonneg_left (show (1 - m2) * (M.S c.q21 - M.θH * c.q21 - c.u21) +
    m2 * (M.S c.q22 - M.θH * c.q22 - c.u22) ≤ M.S M.qH - M.θH * M.qH by linarith)
    M.one_sub_ν_pos.le
  unfold signalPayoff firstBestValue; linarith

/-- **p. 76** (Laffont-Martimort). With an informative verifiable signal the first best is
attained: there is a contract with outputs `qL`, `qH` for every signal, no expected rent for either
type, and (2.83)-(2.86) binding, which is optimal among all incentive feasible contracts and
gives the first-best expected surplus. -/
theorem claim_2_signal_firstBest {m1 m2 : ℝ} (h1 : 0 ≤ m1) (h1' : m1 ≤ 1) (h2 : 0 ≤ m2)
    (h2' : m2 ≤ 1) (h : m1 + m2 ≠ 1) :
    ∃ u11 u12 u21 u22 : ℝ,
      IsBest (M.SignalFeasible m1 m2) (M.signalPayoff m1 m2)
        ⟨u11, u12, u21, u22, M.qL, M.qL, M.qH, M.qH⟩ ∧
      M.signalPayoff m1 m2 ⟨u11, u12, u21, u22, M.qL, M.qL, M.qH, M.qH⟩ = M.firstBestValue ∧
      m1 * u11 + (1 - m1) * u12 = 0 ∧ (1 - m2) * u21 + m2 * u22 = 0 := by
  obtain ⟨u11, u12, u21, u22, a, b, c, d⟩ := equation_2_87 (M := M) h M.qL M.qL M.qH M.qH 0
  rw [add_zero] at a b
  have hv : M.signalPayoff m1 m2 ⟨u11, u12, u21, u22, M.qL, M.qL, M.qH, M.qH⟩ =
      M.firstBestValue := by
    unfold signalPayoff firstBestValue
    linear_combination -M.ν * c - (1 - M.ν) * d
  refine ⟨u11, u12, u21, u22, ⟨⟨⟨M.qL_nonneg, M.qL_nonneg, M.qH_nonneg, M.qH_nonneg⟩,
    ⟨a.ge, b.ge⟩, c.ge, d.ge⟩, fun c' hc' => ?_⟩, hv, c, d⟩
  rw [hv]; exact signalPayoff_le h1 h1' h2 h2' hc'

/-- **p. 76** (Laffont-Martimort): the uninformative case `m1 + m2 = 1`, in which both types face
the same distribution of the signal. No contract does better than the contract of Proposition 2.1
without signal, and that contract is still feasible. -/
theorem claim_2_signal_uninformative {m1 m2 : ℝ} (h1 : 0 ≤ m1) (h1' : m1 ≤ 1) (h : m1 + m2 = 1) :
    IsBest (M.SignalFeasible m1 m2) (M.signalPayoff m1 m2)
        ⟨M.Δθ * M.qSB, M.Δθ * M.qSB, 0, 0, M.qL, M.qL, M.qSB, M.qSB⟩ ∧
      M.signalPayoff m1 m2 ⟨M.Δθ * M.qSB, M.Δθ * M.qSB, 0, 0, M.qL, M.qL, M.qSB, M.qSB⟩ =
        M.payoff M.sbMenu := by
  obtain rfl : m2 = 1 - m1 := by linarith
  have hnn := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
  have hle := mul_le_mul_of_nonneg_left (qSB_lt_qL (M := M)).1 M.Δθ_pos.le
  have hv : M.signalPayoff m1 (1 - m1)
      ⟨M.Δθ * M.qSB, M.Δθ * M.qSB, 0, 0, M.qL, M.qL, M.qSB, M.qSB⟩ = M.payoff M.sbMenu := by
    simp only [signalPayoff, payoff, Menu.payoff, sbMenu]; ring
  refine ⟨⟨⟨⟨M.qL_nonneg, M.qL_nonneg, M.qSB_nonneg, M.qSB_nonneg⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    fun c hc => ?_⟩, hv⟩
  · simp only; linarith
  · simp only; linarith
  · simp only; linarith
  · simp only; linarith
  · rw [hv]
    obtain ⟨⟨q1, q2, q3, q4⟩, ⟨i1, -⟩, -, r2⟩ := hc
    have g1 := sub_nonneg.2 h1'
    have a1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q1) h1
    have a2 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q2) g1
    have a3 := mul_le_mul_of_nonneg_left (M.qSB_spec.2 _ q3) h1
    have a4 := mul_le_mul_of_nonneg_left (M.qSB_spec.2 _ q4) g1
    simp only at a1 a2 a3 a4
    have b1 := mul_le_mul_of_nonneg_left (show m1 * (M.S c.q11 - M.θL * c.q11) +
      (1 - m1) * (M.S c.q12 - M.θL * c.q12) ≤ M.S M.qL - M.θL * M.qL by linarith) M.ν_pos.le
    have b2 := mul_le_mul_of_nonneg_left (show m1 * (M.S c.q21 - M.cV * c.q21) +
      (1 - m1) * (M.S c.q22 - M.cV * c.q22) ≤ M.S M.qSB - M.cV * M.qSB by linarith)
      M.one_sub_ν_pos.le
    have b3 := mul_le_mul_of_nonneg_left i1.le M.ν_pos.le
    have hcV : ∀ q, (1 - M.ν) * (M.cV * q) = (1 - M.ν) * (M.θH * q) + M.ν * (M.Δθ * q) :=
      fun q => by
        have := M.one_sub_ν_pos.ne'
        unfold cV; field_simp
    have e1 := hcV c.q21
    have e2 := hcV c.q22
    have e3 := hcV M.qSB
    have b2' : m1 * ((1 - M.ν) * M.S c.q21 - (1 - M.ν) * (M.cV * c.q21)) +
        (1 - m1) * ((1 - M.ν) * M.S c.q22 - (1 - M.ν) * (M.cV * c.q22)) ≤
        (1 - M.ν) * M.S M.qSB - (1 - M.ν) * (M.cV * M.qSB) := by linarith
    rw [e1, e2, e3] at b2'
    have p : M.payoff M.sbMenu = M.ν * (M.S M.qL - M.θL * M.qL - M.Δθ * M.qSB) +
        (1 - M.ν) * (M.S M.qSB - M.θH * M.qSB) := by
      simp only [payoff, Menu.payoff, sbMenu]; ring
    rw [p]
    have r2' : 0 ≤ m1 * c.u21 + (1 - m1) * c.u22 := by linarith
    unfold signalPayoff
    linarith

/-- With an informative signal the principal gains strictly, whenever `qH > 0`. -/
theorem claim_2_signal_gain (hH : 0 < M.qH) : M.payoff M.sbMenu < M.firstBestValue := by
  have h1 := (M.surplus.net M.θH).max_strict M.qH_spec M.qSB_nonneg (claim_2_downward.2 hH).ne
  have h2 := mul_lt_mul_of_pos_left h1 M.one_sub_ν_pos
  have h3 := mul_nonneg M.ν_pos.le (mul_nonneg M.Δθ_pos.le M.qSB_nonneg)
  simp only [payoff, Menu.payoff, sbMenu, firstBestValue] at h2 ⊢
  linarith

end BasicModel

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex ante signals and the distribution of types

Laffont and Martimort, Sections 2.15.2 and 2.15.3 (pp. 76-78), (2.88)-(2.95).

* `equation_2_88_89`, `equation_2_90_91`: posterior beliefs after a nonverifiable ex ante signal and
  the resulting outputs; `claim_2_signal_distortion`, `claim_2_signal_shutdown`,
  `claim_2_signal_no_shutdown`, `claim_2_signal_valuable`.
* `valueS`: the value `V(ν)` of (2.92); `equation_2_93`: its derivative, by the envelope argument,
  without differentiating the output; `claim_2_value_strictMono`.
* `equation_2_94_95`: derivative of the ex ante rent; `claim_2_rent_small`: it is positive for small
  `Δθ`; `claim_2_rent_large_printed_false`: the claim that it is negative for large `Δθ` is false in
  general; `claim_2_rent_sqrt` gives the exact condition for `S(q) = 2√q`.
-/

namespace Incentives.RentExtraction

/-- A function with a subgradient that is continuous at a point is differentiable there. -/
theorem hasDerivAt_of_subgradient {f g : ℝ → ℝ} {X : Set ℝ} {x : ℝ} (hX : X ∈ nhds x)
    (h : ∀ y ∈ X, ∀ z ∈ X, f y + g y * (z - y) ≤ f z) (hg : ContinuousAt g x) :
    HasDerivAt f (g x) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.tendsto_nhds.1 hg c hc, hX] with e he heX
  rw [Real.dist_eq] at he
  have a := h x (mem_of_mem_nhds hX) e heX
  have b := h e heX x (mem_of_mem_nhds hX)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (by linarith)]
  calc f e - f x - (e - x) * g x ≤ (g e - g x) * (e - x) := by linarith
    _ ≤ |g e - g x| * |e - x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ c * |e - x| := mul_le_mul_of_nonneg_right he.le (abs_nonneg _)

/-- The output as a function of the marginal cost has the derivative `1/S''(q)`. -/
theorem SurplusFn.output_hasDerivAt {S S' : ℝ → ℝ} (h : SurplusFn S S') {c s2 : ℝ}
    (hb : ∃ b, 0 < b ∧ S' b < c) (hq : 0 < output S c) (hs : HasDerivAt S' s2 (output S c))
    (hne : s2 ≠ 0) : HasDerivAt (output S) s2⁻¹ c := by
  obtain ⟨b, hb0, hbc⟩ := hb
  have hspec : ∀ᶠ y in nhds c, OutputMax (fun x => S x - y * x) (output S y) :=
    (lt_mem_nhds hbc).mono fun y hy => h.output_spec ⟨b, hb0, hy⟩
  have hcont : Filter.Tendsto (output S) (nhds c) (nhds (output S c)) :=
    h.output_tendsto (c := fun y => y) Filter.tendsto_id hspec (h.output_spec ⟨b, hb0, hbc⟩)
  refine HasDerivAt.of_local_left_inverse hcont hs hne ?_
  filter_upwards [hspec, hcont.eventually (lt_mem_nhds hq)] with y hy hy0
  exact (h.output_iff_foc hy0).1 hy

/-- The posterior probability of the efficient type after the signal `σ1`, (2.88). -/
noncomputable def posterior1 (ν m1 m2 : ℝ) : ℝ := ν * m1 / (ν * m1 + (1 - ν) * (1 - m2))

/-- The posterior probability of the efficient type after the signal `σ2`, (2.89). -/
noncomputable def posterior2 (ν m1 m2 : ℝ) : ℝ := ν * (1 - m1) / (ν * (1 - m1) + (1 - ν) * m2)

/-- **(2.88), (2.89)** (Laffont-Martimort, p. 76). With `Pr(σ1 | θL) = m1` and
`Pr(σ2 | θH) = m2`: the posteriors satisfy Bayes' rule `Pr(θL | σ) Pr(σ) = Pr(θL, σ)`, lie in
`(0, 1)`, average to the prior, and their odds are the prior odds times the likelihood ratios. -/
theorem equation_2_88_89 {ν m1 m2 : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (a0 : 0 < m1) (a1 : m1 < 1)
    (b0 : 0 < m2) (b1 : m2 < 1) :
    (posterior1 ν m1 m2 * (ν * m1 + (1 - ν) * (1 - m2)) = ν * m1 ∧
      posterior2 ν m1 m2 * (ν * (1 - m1) + (1 - ν) * m2) = ν * (1 - m1)) ∧
    ((0 < posterior1 ν m1 m2 ∧ posterior1 ν m1 m2 < 1) ∧
      0 < posterior2 ν m1 m2 ∧ posterior2 ν m1 m2 < 1) ∧
    posterior1 ν m1 m2 / (1 - posterior1 ν m1 m2) = ν * m1 / ((1 - ν) * (1 - m2)) ∧
    posterior2 ν m1 m2 / (1 - posterior2 ν m1 m2) = ν * (1 - m1) / ((1 - ν) * m2) := by
  have hν := sub_pos.2 h1
  have ha := sub_pos.2 a1
  have hb := sub_pos.2 b1
  have p1 := mul_pos h0 a0
  have p2 := mul_pos hν hb
  have p3 := mul_pos h0 ha
  have p4 := mul_pos hν b0
  have d1 := add_pos p1 p2
  have d2 := add_pos p3 p4
  have e1 : 1 - posterior1 ν m1 m2 = (1 - ν) * (1 - m2) / (ν * m1 + (1 - ν) * (1 - m2)) := by
    unfold posterior1; field_simp; ring
  have e2 : 1 - posterior2 ν m1 m2 = (1 - ν) * m2 / (ν * (1 - m1) + (1 - ν) * m2) := by
    unfold posterior2; field_simp; ring
  refine ⟨⟨div_mul_cancel₀ _ d1.ne', div_mul_cancel₀ _ d2.ne'⟩,
    ⟨⟨div_pos p1 d1, ?_⟩, div_pos p3 d2, ?_⟩, ?_, ?_⟩
  · exact (div_lt_one d1).2 (by linarith)
  · exact (div_lt_one d2).2 (by linarith)
  · rw [e1, posterior1, div_div_div_cancel_right₀ d1.ne']
  · rw [e2, posterior2, div_div_div_cancel_right₀ d2.ne']

namespace BasicModel

variable (M : BasicModel)

/-- The second-best output `q̄SB(ν)` as a function of the probability of the efficient type. -/
noncomputable def qS (ν : ℝ) : ℝ := output M.S (M.θH + ν / (1 - ν) * M.Δθ)

/-- **(2.92)** (Laffont-Martimort, p. 77): the principal's optimal expected payoff `V(ν)`. -/
noncomputable def valueS (ν : ℝ) : ℝ :=
  ν * (M.S M.qL - M.θL * M.qL - M.Δθ * M.qS ν) + (1 - ν) * (M.S (M.qS ν) - M.θH * M.qS ν)

theorem qS_eq {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : (M.withν ν h0 h1).qSB = M.qS ν := rfl

theorem qS_self : M.qS M.ν = M.qSB := rfl

/-- `valueS ν` is the payoff of the optimal menu of the model with probability `ν`. -/
theorem valueS_eq {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    (M.withν ν h0 h1).payoff (M.withν ν h0 h1).sbMenu = M.valueS ν := by
  change ν * (M.S M.qL - (M.θL * M.qL + M.Δθ * M.qS ν)) +
    (1 - ν) * (M.S (M.qS ν) - M.θH * M.qS ν) = _
  unfold valueS; ring

theorem qS_cost_le {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : M.θL ≤ M.θH + ν / (1 - ν) * M.Δθ := by
  have := mul_nonneg (div_nonneg h0.le (sub_pos.2 h1).le) M.Δθ_pos.le
  linarith [M.θ_lt]

theorem qS_spec {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    OutputMax (fun x => M.S x - (M.θH + ν / (1 - ν) * M.Δθ) * x) (M.qS ν) :=
  M.surplus.output_spec (M.attain_of_le (M.qS_cost_le h0 h1))

variable {M}

theorem odds_lt {ν n : ℝ} (hn : ν < n) (h1 : n < 1) :
    M.θH + ν / (1 - ν) * M.Δθ < M.θH + n / (1 - n) * M.Δθ := by
  have : ν / (1 - ν) < n / (1 - n) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  linarith [mul_lt_mul_of_pos_right this M.Δθ_pos]

/-- **p. 77** (Laffont-Martimort). The inefficient type's output, and with it the efficient type's
rent `Δθ qS(ν)`, decreases with `ν`, strictly while positive. -/
theorem claim_2_qS_anti {ν n : ℝ} (h0 : 0 < ν) (hn : ν < n) (h1 : n < 1) :
    M.qS n ≤ M.qS ν ∧ (0 < M.qS ν → M.qS n < M.qS ν ∧ M.Δθ * M.qS n < M.Δθ * M.qS ν) := by
  have a := M.qS_spec h0 (hn.trans h1)
  have b := M.qS_spec (h0.trans hn) h1
  refine ⟨M.surplus.output_anti (odds_lt hn h1).le a b, fun h => ?_⟩
  have := M.surplus.output_strictAnti (odds_lt hn h1) a b h
  exact ⟨this, mul_lt_mul_of_pos_left this M.Δθ_pos⟩

/-- The value `V(ν)` is the maximum over `q ≥ 0` of a function affine in `ν`. -/
theorem valueS_ge {ν q : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hq : 0 ≤ q) :
    ν * (M.S M.qL - M.θL * M.qL - M.Δθ * q) + (1 - ν) * (M.S q - M.θH * q) ≤ M.valueS ν ∧
      (q ≠ M.qS ν → ν * (M.S M.qL - M.θL * M.qL - M.Δθ * q) + (1 - ν) * (M.S q - M.θH * q) <
        M.valueS ν) := by
  have hν := sub_pos.2 h1
  have e : ∀ x, ν * (M.S M.qL - M.θL * M.qL - M.Δθ * x) + (1 - ν) * (M.S x - M.θH * x) =
      ν * (M.S M.qL - M.θL * M.qL) + (1 - ν) * (M.S x - (M.θH + ν / (1 - ν) * M.Δθ) * x) :=
    fun x => by field_simp; ring
  unfold valueS
  rw [e, e]
  refine ⟨?_, fun hne => ?_⟩
  · have := mul_le_mul_of_nonneg_left ((M.qS_spec h0 h1).2 q hq) hν.le
    simp only at this; linarith
  · have := mul_lt_mul_of_pos_left ((M.surplus.net _).max_strict (M.qS_spec h0 h1) hq hne) hν
    linarith

/-- **(2.90), (2.91)** (Laffont-Martimort, p. 76). The outputs of the inefficient type after each
signal, when positive. -/
theorem equation_2_90_91 {m1 m2 : ℝ} (a0 : 0 < m1) (a1 : m1 < 1) (b0 : 0 < m2) (b1 : m2 < 1) :
    (0 < M.qS (posterior1 M.ν m1 m2) → M.S' (M.qS (posterior1 M.ν m1 m2)) =
      M.θH + M.ν * m1 / ((1 - M.ν) * (1 - m2)) * M.Δθ) ∧
    (0 < M.qS (posterior2 M.ν m1 m2) → M.S' (M.qS (posterior2 M.ν m1 m2)) =
      M.θH + M.ν * (1 - m1) / ((1 - M.ν) * m2) * M.Δθ) := by
  obtain ⟨-, ⟨⟨p1, p2⟩, p3, p4⟩, o1, o2⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(M.surplus.output_iff_foc h).1 (M.qS_spec p1 p2), o1]
  · rw [(M.surplus.output_iff_foc h).1 (M.qS_spec p3 p4), o2]

/-- **p. 77** (Laffont-Martimort). If the signal is informative with `σ1` good news (`m1 + m2 > 1`),
the inefficient type's output falls after `σ1` and rises after `σ2`, compared with the case without
signal; strictly when the output without signal is positive. -/
theorem claim_2_signal_distortion {m1 m2 : ℝ} (a1 : m1 < 1) (b1 : m2 < 1) (h : 1 < m1 + m2) :
    posterior2 M.ν m1 m2 < M.ν ∧ M.ν < posterior1 M.ν m1 m2 ∧
      M.qS (posterior1 M.ν m1 m2) ≤ M.qSB ∧ M.qSB ≤ M.qS (posterior2 M.ν m1 m2) ∧
      (0 < M.qSB → M.qS (posterior1 M.ν m1 m2) < M.qSB ∧
        M.qSB < M.qS (posterior2 M.ν m1 m2)) := by
  have a0 : 0 < m1 := by linarith
  have b0 : 0 < m2 := by linarith
  obtain ⟨-, ⟨⟨p1, p2⟩, p3, p4⟩, -, -⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  have hν := M.one_sub_ν_pos
  have hk := mul_pos (mul_pos M.ν_pos hν) (sub_pos.2 h)
  have q2 : posterior2 M.ν m1 m2 < M.ν := by
    rw [posterior2, div_lt_iff₀ (add_pos (mul_pos M.ν_pos (sub_pos.2 a1)) (mul_pos hν b0))]
    linarith
  have q1 : M.ν < posterior1 M.ν m1 m2 := by
    rw [posterior1, lt_div_iff₀ (add_pos (mul_pos M.ν_pos a0) (mul_pos hν (sub_pos.2 b1)))]
    linarith
  obtain ⟨c1, c2⟩ := claim_2_qS_anti (M := M) M.ν_pos q1 p2
  obtain ⟨d1, d2⟩ := claim_2_qS_anti (M := M) p3 q2 M.ν_lt
  refine ⟨q2, q1, c1, d1, fun h0 => ⟨(c2 h0).1, (d2 (lt_of_lt_of_le h0 d1)).1⟩⟩

/-- **p. 77** (Laffont-Martimort): "if `μ2` is large enough, the principal shuts down the
inefficient firm after having observed `σ1`". This holds when the marginal surplus is bounded, `S' ≤
K`. -/
theorem claim_2_signal_shutdown {K : ℝ} (hK : ∀ q, 0 < q → M.S' q ≤ K) {m1 : ℝ} (a0 : 0 < m1)
    (a1 : m1 < 1) : ∃ m0 < 1, ∀ m2, 0 < m2 → m0 < m2 → m2 < 1 →
      M.qS (posterior1 M.ν m1 m2) = 0 := by
  have hν := M.one_sub_ν_pos
  have hc : 0 < M.ν * m1 * M.Δθ := mul_pos (mul_pos M.ν_pos a0) M.Δθ_pos
  set L := |K - M.θH| + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨1 - M.ν * m1 * M.Δθ / ((1 - M.ν) * L), ?_, fun m2 b0 hm b1 => ?_⟩
  · have := div_pos hc (mul_pos hν hL0); linarith
  obtain ⟨-, ⟨⟨p1, p2⟩, -⟩, o1, -⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  refine ((M.surplus.net _).max_zero_iff (M.qS_spec p1 p2)).2 fun a ha => ?_
  rw [o1]
  have hb := sub_pos.2 b1
  have h1 : (1 - m2) * ((1 - M.ν) * L) < M.ν * m1 * M.Δθ := by
    rw [← lt_div_iff₀ (mul_pos hν hL0)]; linarith
  have h2 : L ≤ M.ν * m1 / ((1 - M.ν) * (1 - m2)) * M.Δθ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hν hb)]; linarith
  linarith [hK a ha, le_abs_self (K - M.θH)]

/-- **p. 77** (Laffont-Martimort), qualification: under the Inada condition, which the book assumes
elsewhere, the inefficient type is never shut down after `σ1`, however large `μ2 < 1` is. -/
theorem claim_2_signal_no_shutdown (hI : Inada M.S') {m1 m2 : ℝ} (a0 : 0 < m1) (a1 : m1 < 1)
    (b0 : 0 < m2) (b1 : m2 < 1) : 0 < M.qS (posterior1 M.ν m1 m2) := by
  obtain ⟨-, ⟨⟨p1, p2⟩, -⟩, -, -⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  exact (M.surplus.output_pos_iff (M.qS_spec p1 p2)).2 (hI.exists_gt _)

/-- **p. 77** (Laffont-Martimort): "the principal benefits from improvements in the information
structure". The expected value with an ex ante signal is at least the value without it, and strictly
larger if the signal is informative and `qSB > 0`. -/
theorem claim_2_signal_valuable {m1 m2 : ℝ} (a0 : 0 < m1) (a1 : m1 < 1) (b0 : 0 < m2)
    (b1 : m2 < 1) :
    M.valueS M.ν ≤ (M.ν * m1 + (1 - M.ν) * (1 - m2)) * M.valueS (posterior1 M.ν m1 m2) +
        (M.ν * (1 - m1) + (1 - M.ν) * m2) * M.valueS (posterior2 M.ν m1 m2) ∧
      (1 < m1 + m2 → 0 < M.qSB → M.valueS M.ν <
        (M.ν * m1 + (1 - M.ν) * (1 - m2)) * M.valueS (posterior1 M.ν m1 m2) +
        (M.ν * (1 - m1) + (1 - M.ν) * m2) * M.valueS (posterior2 M.ν m1 m2)) := by
  obtain ⟨⟨e1, e2⟩, ⟨⟨p1, p2⟩, p3, p4⟩, -, -⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  have hν := M.one_sub_ν_pos
  have w1 : 0 < M.ν * m1 + (1 - M.ν) * (1 - m2) :=
    add_pos (mul_pos M.ν_pos a0) (mul_pos hν (sub_pos.2 b1))
  have w2 : 0 < M.ν * (1 - m1) + (1 - M.ν) * m2 :=
    add_pos (mul_pos M.ν_pos (sub_pos.2 a1)) (mul_pos hν b0)
  obtain ⟨c1, c2⟩ := valueS_ge (M := M) p1 p2 M.qSB_nonneg
  obtain ⟨d1, -⟩ := valueS_ge (M := M) p3 p4 M.qSB_nonneg
  set n1 := posterior1 M.ν m1 m2
  set n2 := posterior2 M.ν m1 m2
  set w := M.ν * m1 + (1 - M.ν) * (1 - m2) with hw
  set z := M.ν * (1 - m1) + (1 - M.ν) * m2 with hz
  have hV : M.valueS M.ν = w * (n1 * (M.S M.qL - M.θL * M.qL - M.Δθ * M.qSB) +
      (1 - n1) * (M.S M.qSB - M.θH * M.qSB)) + z * (n2 * (M.S M.qL - M.θL * M.qL -
        M.Δθ * M.qSB) + (1 - n2) * (M.S M.qSB - M.θH * M.qSB)) := by
    rw [valueS, qS_self]
    have hwz : w + z = 1 := by rw [hw, hz]; ring
    set X := M.S M.qL - M.θL * M.qL - M.Δθ * M.qSB
    set Y := M.S M.qSB - M.θH * M.qSB
    have h3 : n1 * w + n2 * z = M.ν := by rw [e1, e2]; ring
    linear_combination (Y - X) * h3 - Y * hwz
  have f1 := mul_le_mul_of_nonneg_left c1 w1.le
  have f2 := mul_le_mul_of_nonneg_left d1 w2.le
  refine ⟨by linarith, fun h h0 => ?_⟩
  have g := (claim_2_signal_distortion (M := M) a1 b1 h).2.2.2.2 h0
  have := mul_lt_mul_of_pos_left (c2 g.1.ne') w1
  linarith

theorem qS_continuousAt {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : ContinuousAt M.qS ν := by
  have hc : ContinuousAt (fun n : ℝ => M.θH + n / (1 - n) * M.Δθ) ν := by
    have : ContinuousAt (fun n : ℝ => n / (1 - n)) ν :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne'
    exact continuousAt_const.add (this.mul continuousAt_const)
  refine M.surplus.output_tendsto hc ?_ (M.qS_spec h0 h1)
  filter_upwards [Ioo_mem_nhds h0 h1] with n hn using M.qS_spec hn.1 hn.2

/-- **(2.93)** (Laffont-Martimort, p. 77): the envelope theorem for `V(ν)`, for all `ν ∈ (0, 1)`,
including corners and without differentiability of the output. The two printed expressions agree,
and the derivative is strictly positive when `qL > 0`. -/
theorem equation_2_93 {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    HasDerivAt M.valueS ((M.S M.qL - M.θL * M.qL - M.Δθ * M.qS ν) -
        (M.S (M.qS ν) - M.θH * M.qS ν)) ν ∧
      (M.S M.qL - M.θL * M.qL - M.Δθ * M.qS ν) - (M.S (M.qS ν) - M.θH * M.qS ν) =
        (M.S M.qL - M.θL * M.qL) - (M.S (M.qS ν) - M.θL * M.qS ν) ∧
      (0 < M.qL → 0 < (M.S M.qL - M.θL * M.qL) - (M.S (M.qS ν) - M.θL * M.qS ν)) := by
  refine ⟨?_, by unfold Δθ; ring, fun hL => ?_⟩
  · refine hasDerivAt_of_subgradient (g := fun n => (M.S M.qL - M.θL * M.qL - M.Δθ * M.qS n) -
      (M.S (M.qS n) - M.θH * M.qS n)) (Ioo_mem_nhds h0 h1) (fun y hy z hz => ?_) ?_
    · have := (valueS_ge (M := M) hz.1 hz.2 (M.qS_spec hy.1 hy.2).1).1
      simp only [valueS] at this ⊢
      linarith
    · have hq := qS_continuousAt (M := M) h0 h1
      have hS : ContinuousAt (fun n => M.S (M.qS n)) ν := by
        have h2 := M.surplus.cont (M.qS ν) (M.qS_spec h0 h1).1
        refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq, ?_⟩)
        filter_upwards [Ioo_mem_nhds h0 h1] with n hn using (M.qS_spec hn.1 hn.2).1
      exact (continuousAt_const.sub (hq.const_mul _)).sub (hS.sub (hq.const_mul _))
  · have hlt : M.qS ν < M.qL := M.surplus.output_strictAnti (by
      have := mul_nonneg (div_nonneg h0.le (sub_pos.2 h1).le) M.Δθ_pos.le
      linarith [M.θ_lt]) M.qL_spec (M.qS_spec h0 h1) hL
    exact sub_pos.2 ((M.surplus.net M.θL).max_strict M.qL_spec (M.qS_spec h0 h1).1 hlt.ne)

/-- **p. 77** (Laffont-Martimort). The principal's expected payoff is strictly higher with a more
favourable distribution. -/
theorem claim_2_value_strictMono (hL : 0 < M.qL) : StrictMonoOn M.valueS (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (equation_2_93 hx.1 hx.2).1.continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  obtain ⟨a, b, c⟩ := equation_2_93 (M := M) hx.1 hx.2
  rw [a.deriv, b]; exact c hL

/-- **(2.94), (2.95)** (Laffont-Martimort, pp. 77-78). If `S'` has the derivative `s < 0` at the
positive output `qS(ν)`, then the ex ante rent `U(ν) = ν Δθ qS(ν)` has the derivative
`Δθ qS(ν) + ν Δθ²/((1 - ν)² s)`; the second term is negative. -/
theorem equation_2_94_95 {ν s : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hq : 0 < M.qS ν)
    (hs : HasDerivAt M.S' s (M.qS ν)) (hs0 : s < 0) :
    HasDerivAt M.qS (M.Δθ / ((1 - ν) ^ 2 * s)) ν ∧
      HasDerivAt (fun n => n * (M.Δθ * M.qS n))
        (M.Δθ * M.qS ν + ν * M.Δθ ^ 2 / ((1 - ν) ^ 2 * s)) ν ∧
      0 < M.Δθ * M.qS ν ∧ ν * M.Δθ ^ 2 / ((1 - ν) ^ 2 * s) < 0 := by
  have hν := (sub_pos.2 h1).ne'
  have hc : HasDerivAt (fun n : ℝ => M.θH + n / (1 - n) * M.Δθ) (M.Δθ / (1 - ν) ^ 2) ν := by
    have a : HasDerivAt (fun n : ℝ => n / (1 - n)) ((1 * (1 - ν) - ν * -1) / (1 - ν) ^ 2) ν :=
      (hasDerivAt_id ν).div ((hasDerivAt_id ν).const_sub 1) hν
    convert (a.mul_const M.Δθ).const_add M.θH using 1
    ring
  have ho := M.surplus.output_hasDerivAt (M.attain_of_le (M.qS_cost_le h0 h1)) hq hs hs0.ne
  have hd : HasDerivAt M.qS (M.Δθ / ((1 - ν) ^ 2 * s)) ν := by
    have e : s⁻¹ * (M.Δθ / (1 - ν) ^ 2) = M.Δθ / ((1 - ν) ^ 2 * s) := by field_simp
    rw [← e]; exact ho.comp ν hc
  refine ⟨hd, ?_, mul_pos M.Δθ_pos hq, ?_⟩
  · have e : 1 * (M.Δθ * M.qS ν) + ν * (M.Δθ * (M.Δθ / ((1 - ν) ^ 2 * s))) =
        M.Δθ * M.qS ν + ν * M.Δθ ^ 2 / ((1 - ν) ^ 2 * s) := by ring
    rw [← e]; exact (hasDerivAt_id ν).mul (hd.const_mul M.Δθ)
  · exact div_neg_of_pos_of_neg (mul_pos h0 (pow_pos M.Δθ_pos 2))
      (mul_neg_of_pos_of_neg (pow_pos (sub_pos.2 h1) 2) hs0)

/-- **p. 78** (Laffont-Martimort). For `Δθ` small enough the ex ante rent increases with `ν`: the
right-hand side of (2.95) is positive for all `θH` close enough to `θL`. `S2` is the second
derivative of the surplus. -/
theorem claim_2_rent_small {S2 : ℝ → ℝ} (hL : 0 < M.qL) (hc : ContinuousAt S2 M.qL)
    (hs : S2 M.qL < 0) {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    ∃ δ > 0, ∀ θ, M.θL < θ → θ - M.θL < δ →
      0 < (θ - M.θL) * output M.S (θ + ν / (1 - ν) * (θ - M.θL)) +
        ν * (θ - M.θL) ^ 2 /
          ((1 - ν) ^ 2 * S2 (output M.S (θ + ν / (1 - ν) * (θ - M.θL)))) := by
  have hν := sub_pos.2 h1
  have hodds := div_nonneg h0.le hν.le
  set c : ℝ → ℝ := fun D => M.θL + D + ν / (1 - ν) * D with hcdef
  have hcc : Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds M.θL) := by
    have : Continuous c := by fun_prop
    have h2 := this.tendsto 0
    simp only [hcdef, add_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hq : Filter.Tendsto (fun D => output M.S (c D)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds M.qL) := by
    refine M.surplus.output_tendsto hcc ?_ M.qL_spec
    filter_upwards [self_mem_nhdsWithin] with D hD
    refine M.surplus.output_spec (M.attain_of_le ?_)
    have hD' : 0 < D := hD
    have := mul_nonneg hodds hD'.le
    simp only [hcdef]; linarith
  have hlim : Filter.Tendsto (fun D => output M.S (c D) +
      ν * D / ((1 - ν) ^ 2 * S2 (output M.S (c D)))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.qL + ν * 0 / ((1 - ν) ^ 2 * S2 M.qL))) := by
    refine hq.add (Filter.Tendsto.div ?_ ((hc.tendsto.comp hq).const_mul _) ?_)
    · exact ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    · exact mul_ne_zero (pow_ne_zero 2 hν.ne') hs.ne
  rw [mul_zero, zero_div, add_zero] at hlim
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).1
    (hlim.eventually (lt_mem_nhds hL))
  refine ⟨δ, hδ, fun θ h2 h3 => ?_⟩
  have h4 := hsub ⟨sub_pos.2 h2, h3⟩
  simp only [hcdef, Set.mem_ofPred_eq, add_sub_cancel] at h4
  have := mul_pos (sub_pos.2 h2) h4
  convert this using 1
  ring

/-- **p. 78** (Laffont-Martimort): if a more favourable distribution leads to shut-down, the ex ante
rent falls (to zero). -/
theorem claim_2_rent_shutdown {ν n : ℝ} (h0 : 0 < ν) (hq : 0 < M.qS ν) (hn : M.qS n = 0) :
    n * (M.Δθ * M.qS n) < ν * (M.Δθ * M.qS ν) := by
  rw [hn, mul_zero, mul_zero]; exact mul_pos h0 (mul_pos M.Δθ_pos hq)

end BasicModel

/-- **pp. 77-78** (Laffont-Martimort): the ex ante rent for `S(q) = 2√q`. With efficient cost `θL`
and spread `D`, its derivative in `ν` is negative iff `θL (1 - ν)² < (3 ν - 1) D`. -/
theorem claim_2_rent_sqrt {θL D ν : ℝ} (hθ : 0 < θL) (hD : 0 < D) (h0 : 0 < ν) (h1 : ν < 1) :
    HasDerivAt (fun n => n * (D * output (fun q => 2 * √q) (θL + D + n / (1 - n) * D)))
        (D * (1 - ν) * (θL * (1 - ν) ^ 2 + (1 - 3 * ν) * D) / (θL * (1 - ν) + D) ^ 3) ν ∧
      (D * (1 - ν) * (θL * (1 - ν) ^ 2 + (1 - 3 * ν) * D) / (θL * (1 - ν) + D) ^ 3 < 0 ↔
        θL * (1 - ν) ^ 2 < (3 * ν - 1) * D) := by
  have hν := sub_pos.2 h1
  have hE : 0 < θL * (1 - ν) + D := add_pos (mul_pos hθ hν) hD
  constructor
  · have hev : (fun n => n * (D * output (fun q => 2 * √q) (θL + D + n / (1 - n) * D))) =ᶠ[nhds ν]
        fun n => D * (n * (1 - n) ^ 2) / (θL * (1 - n) + D) ^ 2 := by
      filter_upwards [Ioo_mem_nhds h0 h1] with n hn
      have hn1 := sub_pos.2 hn.2
      have hE' : 0 < θL * (1 - n) + D := add_pos (mul_pos hθ hn1) hD
      have hc : θL + D + n / (1 - n) * D = (θL * (1 - n) + D) / (1 - n) := by field_simp; ring
      rw [hc, sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output (div_pos hE' hn1)).1
        (sqrtSurplus_output (div_pos hE' hn1)).2]
      field_simp
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have d1 : HasDerivAt (fun n : ℝ => 1 - n) (-1) ν := by
      simpa using (hasDerivAt_id ν).const_sub 1
    have d2 : HasDerivAt (fun n : ℝ => D * (n * (1 - n) ^ 2))
        (D * (1 * (1 - ν) ^ 2 + ν * (2 * (1 - ν) * -1))) ν := by
      have := (hasDerivAt_id ν).mul (d1.pow 2)
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
      exact this.const_mul D
    have d3 : HasDerivAt (fun n : ℝ => (θL * (1 - n) + D) ^ 2)
        (2 * (θL * (1 - ν) + D) * (θL * -1)) ν := by
      have := ((d1.const_mul θL).add_const D).pow 2
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
      exact this
    convert d2.div d3 (pow_pos hE 2).ne' using 1
    field_simp; ring
  · rw [div_lt_iff₀ (pow_pos hE 3), zero_mul]
    have hp := mul_pos hD hν
    constructor
    · intro h
      by_contra hc
      have := mul_nonneg hp.le (show 0 ≤ θL * (1 - ν) ^ 2 + (1 - 3 * ν) * D by linarith)
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hp (by linarith)

/-- **p. 78** (Laffont-Martimort), "it decreases when `Δθ` is rather large", as printed, is false in
general: for `S(q) = 2√q` and every `ν ≤ 1/3`, the ex ante rent increases with `ν` at every
`Δθ > 0`. For `ν = 1/2` the claim holds: the rent decreases iff `Δθ > θL/2`. -/
theorem claim_2_rent_large_printed_false {θL ν : ℝ} (hθ : 0 < θL) (h0 : 0 < ν) (h1 : ν ≤ 1 / 3) :
    (∀ D, 0 < D → 0 < deriv (fun n => n * (D * output (fun q => 2 * √q)
      (θL + D + n / (1 - n) * D))) ν) ∧
    ∀ D, 0 < D → (deriv (fun n => n * (D * output (fun q => 2 * √q)
      (θL + D + n / (1 - n) * D))) (1 / 2) < 0 ↔ θL / 2 < D) := by
  constructor
  · intro D hD
    have hν : 0 < 1 - ν := by linarith
    rw [(claim_2_rent_sqrt hθ hD h0 (by linarith)).1.deriv]
    have h2 : 0 ≤ (1 - 3 * ν) * D := mul_nonneg (by linarith) hD.le
    positivity
  · intro D hD
    obtain ⟨a, b⟩ := claim_2_rent_sqrt hθ hD (ν := 1 / 2) (by norm_num) (by norm_num)
    rw [a.deriv, b]
    constructor <;> intro h <;> linarith

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Contract theory at work: regulation, pricing, quality, financial contracts, insured labour

Laffont and Martimort, Sections 2.16.1-2.16.4 and the first part of 2.16.5 (pp. 78-82),
(2.96)-(2.112).

* `equation_2_96`: optimal regulation when the rent has the weight `α < 1` in social welfare.
* `ValueModel`: the mirror image of the basic model. The agent has the utility `θ g(q) - t`, the
  principal gets `t - K(q)`; the type with the **high** `θ` has probability `ν`. It covers nonlinear
  pricing (`g = u`, `K = c q`), quality (`g = q`, `K = C`) and loans (`g = f`, `K = R k`).
* `claim_2_sale_optimal_iff`, `claim_2_sale_existsUnique`, `claim_2_sale_distortion`,
  `claim_2_sale_shutdown`: the complete solution for this model, among all incentive feasible menus.
* `equation_2_101_102`, `equation_2_107`, `claim_2_quality_spectrum`, `equation_2_112`: the three
  applications.
* `claim_2_labor_insured`: labour contracts with the utility `v(t - ψ(l))`, an instance of
  Proposition 2.5.
-/

namespace Incentives.RentExtraction

namespace BasicModel

variable {M : BasicModel}

/-- **(2.96)** (Laffont-Martimort, p. 78). A regulator whose objective is
`S(q) - t + α U = S(q) - θ q - (1 - α) U`, `α < 1`. A contract, in rents and outputs, is optimal
among all incentive feasible contracts iff `qe = qL`, `qi` solves
`S'(q) = θH + ν/(1 - ν) (1 - α) Δθ` (as a maximiser, corners included), `Ue = Δθ qi` and `Ui = 0`.
-/
theorem equation_2_96 {α : ℝ} (hα : α < 1) {K : RentContract ℝ} :
    IsBest (M.prog.Feasible (exPost 0 0)) (fun K =>
      M.ν * (M.S K.qe - M.θL * K.qe - (1 - α) * K.Ue) +
        (1 - M.ν) * (M.S K.qi - M.θH * K.qi - (1 - α) * K.Ui)) K ↔
      K.qe = M.qL ∧ K.qi = output M.S (M.θH + M.ν / (1 - M.ν) * (1 - α) * M.Δθ) ∧
        K.Ue = M.Δθ * K.qi ∧ K.Ui = 0 := by
  have hα' := sub_pos.2 hα
  have hν := M.one_sub_ν_pos
  -- the same program with rents measured in units of welfare
  set P : Program ℝ := ⟨Set.Ici 0, fun q => M.S q - M.θL * q, fun q => M.S q - M.θH * q,
    fun q => (1 - α) * (M.Δθ * q), M.ν⟩ with hP
  have hfe : ∀ K : RentContract ℝ, M.prog.Feasible (exPost 0 0) K ↔
      P.Feasible (exPost 0 0) ⟨(1 - α) * K.Ue, K.qe, (1 - α) * K.Ui, K.qi⟩ := fun K => by
    have e : ∀ q, M.θH * q - M.θL * q = M.Δθ * q := fun q => by unfold Δθ; ring
    simp only [Program.Feasible, Program.IC, prog, Menu.program, hP, exPost, e]
    rw [← mul_add, ← mul_sub, mul_le_mul_iff_right₀ hα', mul_le_mul_iff_right₀ hα',
      mul_nonneg_iff_of_pos_left hα', mul_nonneg_iff_of_pos_left hα']
  have hbest : IsBest (M.prog.Feasible (exPost 0 0)) (fun K =>
      M.ν * (M.S K.qe - M.θL * K.qe - (1 - α) * K.Ue) +
        (1 - M.ν) * (M.S K.qi - M.θH * K.qi - (1 - α) * K.Ui)) K ↔
      P.IsOptimal (exPost 0 0) ⟨(1 - α) * K.Ue, K.qe, (1 - α) * K.Ui, K.qi⟩ := by
    refine and_congr (hfe K) ⟨fun h K' hK' => ?_, fun h K' hK' => h _ ((hfe K').1 hK')⟩
    have e : (⟨(1 - α) * (K'.Ue / (1 - α)), K'.qe, (1 - α) * (K'.Ui / (1 - α)), K'.qi⟩ :
        RentContract ℝ) = K' := by
      rw [mul_div_cancel₀ _ hα'.ne', mul_div_cancel₀ _ hα'.ne']
    have := h ⟨K'.Ue / (1 - α), K'.qe, K'.Ui / (1 - α), K'.qi⟩ ((hfe _).2 (by rw [e]; exact hK'))
    simp only [mul_div_cancel₀ _ hα'.ne'] at this
    exact this
  have hpv : P.PrivateValues (1 / (1 - α)) := by
    refine ⟨by positivity, fun q _ => ?_⟩
    simp only [hP, Δθ]; field_simp; ring
  have hcost : M.θL ≤ M.θH + M.ν / (1 - M.ν) * (1 - α) * M.Δθ := by
    have := mul_nonneg (mul_nonneg (div_pos M.ν_pos hν).le hα'.le) M.Δθ_pos.le
    linarith [M.θ_lt]
  have hv : ∀ q, P.virtual q =
      (1 - M.ν) * (M.S q - (M.θH + M.ν / (1 - M.ν) * (1 - α) * M.Δθ) * q) := fun q => by
    simp only [Program.virtual, Program.virtualWith, hP]; field_simp; ring
  have hvm : P.ArgMax P.virtual K.qi ↔
      K.qi = output M.S (M.θH + M.ν / (1 - M.ν) * (1 - α) * M.Δθ) := by
    change OutputMax P.virtual K.qi ↔ _
    rw [funext hv, outputMax_const_mul_iff hν]
    exact ⟨fun h => (M.surplus.output_eq h).symm,
      fun h => h ▸ M.surplus.output_spec (M.attain_of_le hcost)⟩
  have hLm : P.ArgMax P.We K.qe ↔ K.qe = M.qL := M.prog_We_max_iff
  rw [hbest, Program.optimal_iff M.ν_pos M.ν_lt hpv (fun q hq => by
    rw [zero_add]; exact mul_nonneg hα'.le (mul_nonneg M.Δθ_pos.le hq)), hLm, hvm]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [hP, zero_add]
  rw [mul_right_inj' hα'.ne', mul_eq_zero, or_iff_right hα'.ne']

/-- **p. 78** (Laffont-Martimort). A higher weight `α` reduces the distortion: the inefficient
type's output increases with `α`, strictly while positive, and stays below the first best. -/
theorem claim_2_regulation_weight {α β : ℝ} (hαβ : α < β) (hβ : β < 1) :
    let q := fun a => output M.S (M.θH + M.ν / (1 - M.ν) * (1 - a) * M.Δθ)
    q α ≤ q β ∧ (0 < q β → q α < q β) ∧ q β ≤ M.qH ∧ (0 < M.qH → q β < M.qH) := by
  intro q
  have hd : ∀ a b : ℝ, a < b → M.θH + M.ν / (1 - M.ν) * (1 - b) * M.Δθ <
      M.θH + M.ν / (1 - M.ν) * (1 - a) * M.Δθ := fun a b hab => by
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1)
      (div_pos M.ν_pos M.one_sub_ν_pos)) M.Δθ_pos
    linarith
  have h1 : M.θH < M.θH + M.ν / (1 - M.ν) * (1 - β) * M.Δθ := by
    have := hd β 1 hβ
    rwa [sub_self, mul_zero, zero_mul, add_zero] at this
  have hs : ∀ a, M.θH ≤ M.θH + M.ν / (1 - M.ν) * (1 - a) * M.Δθ →
      OutputMax (fun x => M.S x - (M.θH + M.ν / (1 - M.ν) * (1 - a) * M.Δθ) * x) (q a) :=
    fun a ha => M.surplus.output_spec (M.attain_of_le (M.θ_lt.le.trans ha))
  have hsβ := hs β h1.le
  have hsα := hs α (h1.trans (hd α β hαβ)).le
  exact ⟨M.surplus.output_anti (hd α β hαβ).le hsβ hsα,
    fun h => M.surplus.output_strictAnti (hd α β hαβ) hsβ hsα h,
    M.surplus.output_anti h1.le M.qH_spec hsβ,
    fun h => M.surplus.output_strictAnti h1 M.qH_spec hsβ h⟩

end BasicModel

/-- The model of Sections 2.16.2-2.16.4: gross utility `θ g(q)` of the agent, cost `K(q)` of the
principal, taste parameters `0 < θL < θH`, and probability `ν` of the **high** type `θH`. `g` is
increasing and concave, `K` increasing and convex, one of them strictly. -/
structure ValueModel where
  g : ℝ → ℝ
  g' : ℝ → ℝ
  K : ℝ → ℝ
  K' : ℝ → ℝ
  θL : ℝ
  θH : ℝ
  ν : ℝ
  g_zero : g 0 = 0
  g_cont : ContinuousOn g (Set.Ici 0)
  K_cont : ContinuousOn K (Set.Ici 0)
  g_deriv : ∀ q, 0 < q → HasDerivAt g (g' q) q
  K_deriv : ∀ q, 0 < q → HasDerivAt K (K' q) q
  g_pos : ∀ q, 0 < q → 0 < g' q
  K_pos : ∀ q, 0 < q → 0 < K' q
  g_anti : AntitoneOn g' (Set.Ioi 0)
  K_mono : MonotoneOn K' (Set.Ioi 0)
  strict : StrictAntiOn g' (Set.Ioi 0) ∨ StrictMonoOn K' (Set.Ioi 0)
  θL_pos : 0 < θL
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attain : ∃ b, 0 < b ∧ θH * g' b < K' b

/-- A menu `{(tH, qH), (tL, qL)}`: payments of the agent to the principal and quantities, for the
high and the low type. -/
structure SaleMenu where
  tH : ℝ
  qH : ℝ
  tL : ℝ
  qL : ℝ

namespace ValueModel

variable (M : ValueModel)

/-- `Δθ = θH - θL`. -/
def Δθ : ℝ := M.θH - M.θL

/-- The low type's virtual valuation `θL - ν/(1 - ν) Δθ`. -/
noncomputable def θV : ℝ := M.θL - M.ν / (1 - M.ν) * M.Δθ

/-- Incentive feasible menus: nonnegative quantities, (2.98), (2.97), (2.100), (2.99) in
payments. -/
def Feasible (m : SaleMenu) : Prop :=
  (0 ≤ m.qH ∧ 0 ≤ m.qL) ∧
    (M.θH * M.g m.qH - m.tH ≥ M.θH * M.g m.qL - m.tL ∧
      M.θL * M.g m.qL - m.tL ≥ M.θL * M.g m.qH - m.tH) ∧
    M.θH * M.g m.qH - m.tH ≥ 0 ∧ M.θL * M.g m.qL - m.tL ≥ 0

/-- The principal's expected profit `ν (tH - K(qH)) + (1 - ν)(tL - K(qL))`. -/
def profit (m : SaleMenu) : ℝ := M.ν * (m.tH - M.K m.qH) + (1 - M.ν) * (m.tL - M.K m.qL)

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt
theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

theorem θV_lt : M.θV < M.θL := by
  have := mul_pos (div_pos M.ν_pos M.one_sub_ν_pos) M.Δθ_pos
  unfold θV; linarith

theorem g_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ M.g q := by
  have h : MonotoneOn M.g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) M.g_cont ?_ ?_
    · rw [interior_Ici]
      exact fun x hx => (M.g_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx; rw [(M.g_deriv x hx).deriv]; exact (M.g_pos x hx).le
  rw [← M.g_zero]; exact h (Set.mem_Ici.2 le_rfl) hq hq

/-- The social value `a g(q) - K(q)` for a positive valuation `a`. -/
theorem net {a : ℝ} (ha : 0 < a) :
    ConcaveFn (fun q => a * M.g q - M.K q) (fun q => a * M.g' q - M.K' q) := by
  refine ⟨(M.g_cont.const_smul a).sub M.K_cont,
    fun q hq => ((M.g_deriv q hq).const_mul a).sub (M.K_deriv q hq), fun x hx y hy hxy => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (M.g_anti hx hy hxy.le) ha.le
  have h2 := M.K_mono hx hy hxy.le
  rcases M.strict with h | h
  · have := mul_lt_mul_of_pos_left (h hx hy hxy) ha
    linarith
  · have := h hx hy hxy
    linarith

/-- For every valuation `a ≤ θH` the social value has exactly one maximiser; it is `0` if
`a ≤ 0`. -/
theorem existsUnique_max {a : ℝ} (ha : a ≤ M.θH) :
    (∃! q, OutputMax (fun q => a * M.g q - M.K q) q) ∧
      (a ≤ 0 → ∀ q, OutputMax (fun q => a * M.g q - M.K q) q ↔ q = 0) := by
  have h0 : a ≤ 0 → ∀ q, OutputMax (fun q => a * M.g q - M.K q) q ↔ q = 0 := by
    intro ha0
    have hanti : StrictAntiOn (fun q => a * M.g q - M.K q) (Set.Ici 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 0)
        ((M.g_cont.const_smul a).sub M.K_cont) fun x hx => ?_
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun q => a * M.g q - M.K q) (a * M.g' x - M.K' x) x :=
        ((M.g_deriv x hx).const_mul a).sub (M.K_deriv x hx)
      rw [hd.deriv]
      have := mul_nonneg (neg_nonneg.2 ha0) (M.g_pos x hx).le
      linarith [M.K_pos x hx]
    intro q
    constructor
    · rintro ⟨hq, hmax⟩
      by_contra hne
      exact absurd (hmax 0 le_rfl) (not_le.2 (hanti (Set.mem_Ici.2 le_rfl) hq
        (lt_of_le_of_ne hq (Ne.symm hne))))
    · rintro rfl
      exact ⟨le_rfl, fun x hx => hanti.antitoneOn (Set.mem_Ici.2 le_rfl) hx hx⟩
  refine ⟨?_, h0⟩
  rcases le_or_gt a 0 with h | h
  · exact ⟨0, (h0 h 0).2 rfl, fun y hy => (h0 h y).1 hy⟩
  · obtain ⟨b, hb, hd⟩ := M.attain
    refine (M.net h).existsUnique_max ⟨b, hb, ?_⟩
    have := mul_le_mul_of_nonneg_right ha (M.g_pos b hb).le
    linarith

/-- A model as a program in rents and quantities; the high type is the efficient one. -/
def prog : Program ℝ :=
  ⟨Set.Ici 0, fun q => M.θH * M.g q - M.K q, fun q => M.θL * M.g q - M.K q,
    fun q => M.Δθ * M.g q, M.ν⟩

theorem prog_privateValues : M.prog.PrivateValues 1 :=
  ⟨zero_le_one, fun q _ => by simp only [prog, Δθ]; ring⟩

variable {M}

/-- **Sections 2.16.2-2.16.4** (Laffont-Martimort, pp. 79-82), complete solution. A menu is optimal
among all incentive feasible menus iff the high type's quantity maximises `θH g - K`, the low
type's maximises `(θL - ν/(1 - ν) Δθ) g - K`, the low type gets no rent and the high type gets the
rent `Δθ g(qL)`. -/
theorem claim_2_sale_optimal_iff {m : SaleMenu} : IsBest M.Feasible M.profit m ↔
    OutputMax (fun q => M.θH * M.g q - M.K q) m.qH ∧
      OutputMax (fun q => M.θV * M.g q - M.K q) m.qL ∧
        M.θH * M.g m.qH - m.tH = M.Δθ * M.g m.qL ∧ M.θL * M.g m.qL - m.tL = 0 := by
  have hν := M.one_sub_ν_pos
  set R : SaleMenu → RentContract ℝ := fun m =>
    ⟨M.θH * M.g m.qH - m.tH, m.qH, M.θL * M.g m.qL - m.tL, m.qL⟩ with hR
  have hfe : ∀ m, M.Feasible m ↔ M.prog.Feasible (exPost 0 0) (R m) := fun m => by
    simp only [Feasible, Program.Feasible, Program.IC, prog, exPost, hR, Δθ, Set.mem_Ici]
    refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have hpay : ∀ m, M.profit m = M.prog.payoff (R m) := fun m => by
    simp only [profit, Program.payoff, prog, hR]; ring
  have hbest : IsBest M.Feasible M.profit m ↔ M.prog.IsOptimal (exPost 0 0) (R m) := by
    refine and_congr (hfe m) ⟨fun h K hK => ?_, fun h m' hm' => ?_⟩
    · have e : R ⟨M.θH * M.g K.qe - K.Ue, K.qe, M.θL * M.g K.qi - K.Ui, K.qi⟩ = K := by
        simp [hR]
      have := h ⟨M.θH * M.g K.qe - K.Ue, K.qe, M.θL * M.g K.qi - K.Ui, K.qi⟩
        ((hfe _).2 (by rw [e]; exact hK))
      rwa [hpay, hpay, e] at this
    · rw [hpay, hpay]; exact h _ ((hfe m').1 hm')
  have hv : ∀ q, M.prog.virtual q = (1 - M.ν) * (M.θV * M.g q - M.K q) := fun q => by
    simp only [Program.virtual, Program.virtualWith, prog, θV]; field_simp; ring
  have hvm : M.prog.ArgMax M.prog.virtual m.qL ↔
      OutputMax (fun q => M.θV * M.g q - M.K q) m.qL := by
    change OutputMax M.prog.virtual m.qL ↔ _
    rw [funext hv, outputMax_const_mul_iff hν]
  rw [hbest, Program.optimal_iff M.ν_pos M.ν_lt M.prog_privateValues fun q hq => by
    rw [zero_add]; exact mul_nonneg M.Δθ_pos.le (M.g_nonneg hq)]
  refine and_congr Iff.rfl (and_congr hvm ?_)
  simp only [hR, prog, zero_add]

/-- Existence and uniqueness of the optimal menu. -/
theorem claim_2_sale_existsUnique : ∃! m, IsBest M.Feasible M.profit m := by
  obtain ⟨a, ha, ha'⟩ := (M.existsUnique_max le_rfl).1
  obtain ⟨b, hb, hb'⟩ := (M.existsUnique_max (M.θV_lt.trans M.θ_lt).le).1
  refine ⟨⟨M.θH * M.g a - M.Δθ * M.g b, a, M.θL * M.g b, b⟩,
    claim_2_sale_optimal_iff.2 ⟨ha, hb, by simp, by simp⟩, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := claim_2_sale_optimal_iff.1 hm
  have e1 := ha' _ h1
  have e2 := hb' _ h2
  obtain ⟨tH, qH, tL, qL⟩ := m
  simp only at e1 e2 h3 h4
  subst e1; subst e2
  rw [SaleMenu.mk.injEq]
  exact ⟨by linarith, rfl, by linarith, rfl⟩

/-- **No distortion for the high type, downward distortion for the low type.** Let `fH`, `fL` be the
first-best quantities. At an optimal menu `qH = fH`; `qL ≤ fL`, strictly if `fL > 0`; `fL < fH` if
`fL > 0`. Positive quantities satisfy the first-order conditions `θH g'(qH) = K'(qH)`,
`(θL - ν/(1 - ν) Δθ) g'(qL) = K'(qL)`, `θL g'(fL) = K'(fL)`. -/
theorem claim_2_sale_distortion {m : SaleMenu} (hm : IsBest M.Feasible M.profit m) {fH fL : ℝ}
    (hH : OutputMax (fun q => M.θH * M.g q - M.K q) fH)
    (hL : OutputMax (fun q => M.θL * M.g q - M.K q) fL) :
    (m.qH = fH ∧ m.qL ≤ fL ∧ (0 < fL → m.qL < fL ∧ fL < fH)) ∧
      (0 < m.qH → M.θH * M.g' m.qH = M.K' m.qH) ∧
      (0 < m.qL → M.θV * M.g' m.qL = M.K' m.qL) ∧ (0 < fL → M.θL * M.g' fL = M.K' fL) := by
  obtain ⟨h1, h2, -, -⟩ := claim_2_sale_optimal_iff.1 hm
  have hθH := M.θL_pos.trans M.θ_lt
  have cL := M.net M.θL_pos
  have fL0 : 0 < fL → M.θL * M.g' fL = M.K' fL := fun h =>
    sub_eq_zero.1 (cL.foc_of_max h hL)
  have qL0 : 0 < m.qL → 0 < M.θV := fun h => by
    by_contra hc
    exact h.ne' (((M.existsUnique_max (M.θV_lt.trans M.θ_lt).le).2 (not_lt.1 hc) _).1 h2)
  have fq : 0 < m.qL → M.θV * M.g' m.qL = M.K' m.qL := fun h =>
    sub_eq_zero.1 ((M.net (qL0 h)).foc_of_max h h2)
  have hlt : 0 < fL → m.qL < fL := fun h => by
    rcases h2.1.eq_or_lt with h0 | h0
    · rw [← h0]; exact h
    · refine cL.lt_max_of_deriv_pos hL h0 ?_
      have := mul_lt_mul_of_pos_right M.θV_lt (M.g_pos _ h0)
      rw [fq h0] at this; linarith
  refine ⟨⟨(M.net hθH).max_unique h1 hH, ?_, fun h => ⟨hlt h, ?_⟩⟩,
    fun h => sub_eq_zero.1 ((M.net hθH).foc_of_max h h1), fq, fL0⟩
  · rcases hL.1.eq_or_lt with h0 | h0
    · by_contra hc
      have hq := hL.1.trans_lt (not_le.1 hc)
      have h3 := cL.deriv_neg_of_gt hL (not_le.1 hc)
      have h4 := mul_lt_mul_of_pos_right M.θV_lt (M.g_pos _ hq)
      rw [fq hq] at h4; linarith
    · exact (hlt h0).le
  · refine (M.net hθH).lt_max_of_deriv_pos hH h ?_
    have := mul_lt_mul_of_pos_right M.θ_lt (M.g_pos _ h)
    rw [fL0 h] at this; linarith

/-- Qualification of (2.102), (2.107), (2.112): if `θL ≤ ν/(1 - ν) Δθ`, the low type is not served,
even under the Inada condition; otherwise he is served iff `(θL - ν/(1 - ν) Δθ) g' > K'` at some
quantity. -/
theorem claim_2_sale_shutdown {m : SaleMenu} (hm : IsBest M.Feasible M.profit m) :
    (M.θL ≤ M.ν / (1 - M.ν) * M.Δθ → m.qL = 0 ∧ M.θH * M.g m.qH - m.tH = 0) ∧
      (M.ν / (1 - M.ν) * M.Δθ < M.θL →
        (0 < m.qL ↔ ∃ a, 0 < a ∧ M.K' a < M.θV * M.g' a)) := by
  obtain ⟨-, h2, h3, -⟩ := claim_2_sale_optimal_iff.1 hm
  constructor
  · intro h
    have h0 := ((M.existsUnique_max (M.θV_lt.trans M.θ_lt).le).2
      (by unfold θV; linarith) _).1 h2
    exact ⟨h0, by rw [h3, h0, M.g_zero, mul_zero]⟩
  · intro h
    rw [(M.net (by unfold θV; linarith)).max_pos_iff h2]
    simp only [sub_pos]

/-- **The binding constraints** (Laffont-Martimort, pp. 79-81): at an optimal menu (2.98) and (2.99)
bind, and the neglected constraints (2.97), (2.100) hold; the high type has a positive rent iff
the low type is served. -/
theorem claim_2_sale_binding {m : SaleMenu} (hm : IsBest M.Feasible M.profit m) :
    M.θH * M.g m.qH - m.tH = (M.θL * M.g m.qL - m.tL) + M.Δθ * M.g m.qL ∧
      M.θL * M.g m.qL - m.tL = 0 ∧
      M.θL * M.g m.qL - m.tL ≥ (M.θH * M.g m.qH - m.tH) - M.Δθ * M.g m.qH ∧
      (0 < M.g m.qL → 0 < M.θH * M.g m.qH - m.tH) := by
  obtain ⟨-, -, h3, h4⟩ := claim_2_sale_optimal_iff.1 hm
  have h5 := hm.1.2.1.2
  refine ⟨by rw [h4, zero_add, h3], h4, by unfold Δθ; linarith, fun h => ?_⟩
  rw [h3]; exact mul_pos M.Δθ_pos h

/-- **Labour contracts, the case `V = v(t - ψ(l))`** (Laffont-Martimort, p. 82). The firm (risk
neutral, profit `θ f(l) - t`, ex ante participation) is the agent, and the union (risk averse) the
principal; `g = f`, `K = ψ`. A contract in rents and employment is optimal iff employment is at the
first-best levels, defined by `θ f'(l) = ψ'(l)`, and the rents are those of (2.71), (2.72); then the
workers' net income `t - ψ(l)` is the same in both states. -/
theorem claim_2_labor_insured {v v' : ℝ → ℝ} (hv : UtilityFn v v') {fH fL : ℝ}
    (hH : OutputMax (fun q => M.θH * M.g q - M.K q) fH)
    (hL : OutputMax (fun q => M.θL * M.g q - M.K q) fL) {C : RentContract ℝ} :
    let D := M.θH * M.g fH - M.K fH - (M.θL * M.g fL - M.K fL)
    (IsBest (M.prog.Feasible (exAnte M.ν 0)) (fun C =>
      M.ν * v ((M.θH * M.g C.qe - C.Ue) - M.K C.qe) +
        (1 - M.ν) * v ((M.θL * M.g C.qi - C.Ui) - M.K C.qi)) C ↔
      C = ⟨(1 - M.ν) * D, fH, -M.ν * D, fL⟩) ∧
    (M.θH * M.g fH - (1 - M.ν) * D) - M.K fH = (M.θL * M.g fL - -M.ν * D) - M.K fL ∧
      (0 < fH → M.θH * M.g' fH = M.K' fH) ∧ (0 < fL → M.θL * M.g' fL = M.K' fL) := by
  intro D
  have hθH := M.θL_pos.trans M.θ_lt
  have h := Program.optimal_riskAverse_iff (P := M.prog) M.ν_pos M.ν_lt M.prog_privateValues hv
    (a := fH) (b := fL) hH hL (K := C)
  have hpay : (fun C : RentContract ℝ => M.ν * v ((M.θH * M.g C.qe - C.Ue) - M.K C.qe) +
      (1 - M.ν) * v ((M.θL * M.g C.qi - C.Ui) - M.K C.qi)) = M.prog.payoffV v := by
    funext C
    simp only [Program.payoffV, prog]
    congr 3 <;> ring
  refine ⟨?_, by simp only [D]; ring, fun h0 => sub_eq_zero.1 ((M.net hθH).foc_of_max h0 hH),
    fun h0 => sub_eq_zero.1 ((M.net M.θL_pos).foc_of_max h0 hL)⟩
  rw [hpay]
  refine h.trans ?_
  obtain ⟨Ue, x, Ui, y⟩ := C
  simp only [RentContract.mk.injEq]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨c, (M.net hθH).max_unique a hH, d, (M.net M.θL_pos).max_unique b hL⟩
  · rintro ⟨c, rfl, d, rfl⟩
    exact ⟨hH, hL, c, d⟩

end ValueModel

/-- **Nonlinear pricing** (Section 2.16.2): utility `θ u(q)`, cost `c q`, `c > 0`. -/
def pricingModel {u u' : ℝ → ℝ} (hu : SurplusFn u u') {c θL θH ν : ℝ} (hc : 0 < c) (hL : 0 < θL)
    (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH * u' b < c) : ValueModel :=
  ⟨u, u', fun q => c * q, fun _ => c, θL, θH, ν, hu.zero, hu.cont, by fun_prop, hu.deriv,
    fun q _ => by simpa using (hasDerivAt_id q).const_mul c, hu.pos, fun _ _ => hc,
    hu.anti.antitoneOn, fun _ _ _ _ _ => le_rfl, Or.inl hu.anti, hL, hθ, h0, h1, hb⟩

/-- **Quality** (Section 2.16.3): utility `θ q`, cost `C(q)` with `C' > 0` strictly increasing. -/
def qualityModel {C C' : ℝ → ℝ} (hc : ContinuousOn C (Set.Ici 0))
    (hd : ∀ q, 0 < q → HasDerivAt C (C' q) q) (hp : ∀ q, 0 < q → 0 < C' q)
    (hm : StrictMonoOn C' (Set.Ioi 0)) {θL θH ν : ℝ} (hL : 0 < θL) (hθ : θL < θH) (h0 : 0 < ν)
    (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH < C' b) : ValueModel :=
  ⟨fun q => q, fun _ => 1, C, C', θL, θH, ν, rfl, continuousOn_id, hc, fun q _ => hasDerivAt_id q,
    hd, fun _ _ => one_pos, hp, fun _ _ _ _ _ => le_rfl, hm.monotoneOn, Or.inr hm, hL, hθ, h0, h1,
    by simpa only [mul_one] using hb⟩

/-- **(2.101), (2.102)** (Laffont-Martimort, p. 79). Nonlinear pricing: at the optimal menu
`θH u'(qH) = c`, no distortion; `(θL - ν/(1 - ν) Δθ) u'(qL) = c` for a served low type, and `qL` is
below the first best, which satisfies `θL u'(fL) = c`. -/
theorem equation_2_101_102 {u u' : ℝ → ℝ} (hu : SurplusFn u u') {c θL θH ν : ℝ} (hc : 0 < c)
    (hL : 0 < θL) (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH * u' b < c)
    {m : SaleMenu} (hm : IsBest (pricingModel hu hc hL hθ h0 h1 hb).Feasible
      (pricingModel hu hc hL hθ h0 h1 hb).profit m) (hq : 0 < m.qL) {fL : ℝ}
    (hf : OutputMax (fun q => θL * u q - c * q) fL) :
    θH * u' m.qH = c ∧ (θL - ν / (1 - ν) * (θH - θL)) * u' m.qL = c ∧ θL * u' fL = c ∧
      m.qL < fL ∧ fL < m.qH := by
  obtain ⟨h2, -⟩ := ValueModel.claim_2_sale_optimal_iff.1 hm
  obtain ⟨⟨-, a, b⟩, c1, d, e⟩ := ValueModel.claim_2_sale_distortion hm h2 hf
  have hf0 := hq.trans_le a
  exact ⟨c1 ((hf0.trans (b hf0).2)), d hq, e hf0, (b hf0).1, (b hf0).2⟩

/-- **(2.107)** (Laffont-Martimort, p. 80). Quality: `C'(qH) = θH`, no distortion;
`θL = C'(qL) + ν/(1 - ν) Δθ` for a served low type, below the first best `C'(fL) = θL`. -/
theorem equation_2_107 {C C' : ℝ → ℝ} (hc : ContinuousOn C (Set.Ici 0))
    (hd : ∀ q, 0 < q → HasDerivAt C (C' q) q) (hp : ∀ q, 0 < q → 0 < C' q)
    (hmo : StrictMonoOn C' (Set.Ioi 0)) {θL θH ν : ℝ} (hL : 0 < θL) (hθ : θL < θH) (h0 : 0 < ν)
    (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH < C' b) {m : SaleMenu}
    (hm : IsBest (qualityModel hc hd hp hmo hL hθ h0 h1 hb).Feasible
      (qualityModel hc hd hp hmo hL hθ h0 h1 hb).profit m) (hq : 0 < m.qL) {fL : ℝ}
    (hf : OutputMax (fun q => θL * q - C q) fL) :
    C' m.qH = θH ∧ θL = C' m.qL + ν / (1 - ν) * (θH - θL) ∧ C' fL = θL ∧ m.qL < fL ∧
      fL < m.qH := by
  obtain ⟨h2, -⟩ := ValueModel.claim_2_sale_optimal_iff.1 hm
  obtain ⟨⟨-, a, b⟩, c1, d, e⟩ := ValueModel.claim_2_sale_distortion hm h2 hf
  have hf0 := hq.trans_le a
  have c2 := c1 (hf0.trans (b hf0).2)
  have d2 := d hq
  have e2 := e hf0
  simp only [qualityModel, ValueModel.θV, ValueModel.Δθ, mul_one] at c2 d2 e2
  exact ⟨c2.symm, by linarith, e2.symm, (b hf0).1, (b hf0).2⟩

/-- **p. 81** (Laffont-Martimort). The spectrum of qualities (quantities, loans) is wider under
asymmetric than under complete information, if the low type is served in the first best. -/
theorem claim_2_quality_spectrum {M : ValueModel} {m : SaleMenu}
    (hm : IsBest M.Feasible M.profit m) {fH fL : ℝ}
    (hH : OutputMax (fun q => M.θH * M.g q - M.K q) fH)
    (hL : OutputMax (fun q => M.θL * M.g q - M.K q) fL) (h0 : 0 < fL) :
    fH - fL < m.qH - m.qL := by
  obtain ⟨⟨a, -, b⟩, -⟩ := ValueModel.claim_2_sale_distortion hm hH hL
  rw [a]; linarith [(b h0).1]

/-- **(2.112)** (Laffont-Martimort, pp. 81-82). Financial contracts: return `θ f(k)`, cost of funds
`R k`; the high-productivity borrower has the first-best loan `θH f'(kH) = R`, and the other type's
loan satisfies `(θL - ν/(1 - ν) Δθ) f'(kL) = R` and is below the first best `θL f'(k) = R`. The
model is `pricingModel` with `u = f`, `c = R`; (2.109) and (2.110) are the binding constraints. -/
theorem equation_2_112 {f f' : ℝ → ℝ} (hf : SurplusFn f f') {R θL θH ν : ℝ} (hR : 0 < R)
    (hL : 0 < θL) (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH * f' b < R)
    {m : SaleMenu} (hm : IsBest (pricingModel hf hR hL hθ h0 h1 hb).Feasible
      (pricingModel hf hR hL hθ h0 h1 hb).profit m) (hq : 0 < m.qL) {kL : ℝ}
    (hk : OutputMax (fun k => θL * f k - R * k) kL) :
    θH * f' m.qH = R ∧ (θL - ν / (1 - ν) * (θH - θL)) * f' m.qL = R ∧ θL * f' kL = R ∧
      m.qL < kL ∧ θL * f m.qL - m.tL = 0 ∧ θH * f m.qH - m.tH = (θH - θL) * f m.qL := by
  obtain ⟨a, b, c, d, -⟩ := equation_2_101_102 hf hR hL hθ h0 h1 hb hm hq hk
  obtain ⟨-, -, e1, e2⟩ := ValueModel.claim_2_sale_optimal_iff.1 hm
  exact ⟨a, b, c, d, e2, e1⟩

/-- Instances. Pricing with `u(q) = 2√q`, `c = 1`, `θ ∈ {3, 4}`, `ν = 1/2`: the optimal quantities
are `16` and `4`, with first best `16` and `9`. -/
theorem pricingExample : ∃ hb, IsBest
    (pricingModel sqrtSurplus.1 (c := 1) (θL := 3) (θH := 4) (ν := 1 / 2) one_pos (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hb).Feasible
    (pricingModel sqrtSurplus.1 (c := 1) (θL := 3) (θH := 4) (ν := 1 / 2) one_pos (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hb).profit ⟨28, 16, 12, 4⟩ := by
  have s4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s25 : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨25, by norm_num, by rw [s25]; norm_num⟩,
    ValueModel.claim_2_sale_optimal_iff.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · refine (ValueModel.net _ (by norm_num [pricingModel])).max_of_foc (by norm_num) ?_
    simp only [pricingModel]; rw [s16]; norm_num
  · refine (ValueModel.net _ (by norm_num [pricingModel, ValueModel.θV,
      ValueModel.Δθ])).max_of_foc (by norm_num) ?_
    simp only [pricingModel, ValueModel.θV, ValueModel.Δθ]; rw [s4]; norm_num
  · simp only [pricingModel, ValueModel.Δθ]; rw [s4, s16]; norm_num
  · simp only [pricingModel]; rw [s4]; norm_num

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Labour contracts with income effects

Laffont and Martimort, second part of Section 2.16.5 (pp. 82-84), (2.113)-(2.122).

The union has the utility `v(t) - ψ(l)`, the firm the profit `θ f(l) - t`, and the contract is
signed ex ante. A contract is a `RentContract`: the firm's profits `Ue`, `Ui` and employment
`qe`, `qi` in the good state `θH` and the bad state `θL`.

* `claim_2_labor_firstBest`, `claim_2_labor_firstBest_exists`: the first best, (2.113)-(2.116);
  `claim_2_labor_firstBest_not_IC`: it violates (2.118) and satisfies (2.117).
* `claim_2_labor_secondBest`, `claim_2_labor_secondBest_exists`: the optimum among all contracts
  satisfying (2.117)-(2.119): both (2.118) and (2.119) bind, and (2.120), (2.121) hold;
  `claim_2_labor_order` proves `lSB < l̄SB`, which the book leaves as a condition.
* `equation_2_122`: the virtual shock exceeds `θH`; employment is above the level that is efficient
  at the workers' actual income.
* `claim_2_overemployment_printed_false`: employment in the good state need not exceed its
  first-best level.
-/

namespace Incentives.RentExtraction

/-- The labour contract model: production `f`, disutility of labour `ψ`, utility of income `v`.
`attain` bounds the relevant employment levels. -/
structure LaborModel where
  f : ℝ → ℝ
  f' : ℝ → ℝ
  ψ : ℝ → ℝ
  ψ' : ℝ → ℝ
  v : ℝ → ℝ
  v' : ℝ → ℝ
  θL : ℝ
  θH : ℝ
  ν : ℝ
  prod : SurplusFn f f'
  ψ_cont : ContinuousOn ψ (Set.Ici 0)
  ψ_deriv : ∀ l, 0 < l → HasDerivAt ψ (ψ' l) l
  ψ_pos : ∀ l, 0 < l → 0 < ψ' l
  ψ_mono : StrictMonoOn ψ' (Set.Ioi 0)
  util : UtilityFn v v'
  θL_pos : 0 < θL
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attain : ∃ b, 0 < b ∧ θH * v' 0 * f' b < ψ' b

/-- A continuous function on the quadrant which does not increase beyond `b` in either argument has
a maximiser. -/
theorem quadrant_max {G : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (h1 : ∀ x y, b < x → 0 ≤ y → G x y ≤ G b y) (h2 : ∀ x y, 0 ≤ x → b < y → G x y ≤ G x b) :
    ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ ∀ x' y', 0 ≤ x' → 0 ≤ y' → G x' y' ≤ G x y := by
  obtain ⟨p, hp, hmax⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := b))).exists_isMaxOn ⟨(0, 0), ⟨le_rfl, hb.le⟩, le_rfl, hb.le⟩
    (hG.mono (Set.prod_mono (fun _ h => h.1) (fun _ h => h.1)))
  have hbox : ∀ x y, 0 ≤ x → x ≤ b → 0 ≤ y → y ≤ b → G x y ≤ G p.1 p.2 :=
    fun x y a1 a2 a3 a4 => hmax (a := (x, y)) ⟨⟨a1, a2⟩, a3, a4⟩
  have hy : ∀ x y, 0 ≤ x → x ≤ b → 0 ≤ y → G x y ≤ G p.1 p.2 := fun x y a1 a2 a3 => by
    rcases le_or_gt y b with h | h
    · exact hbox x y a1 a2 a3 h
    · exact (h2 x y a1 h).trans (hbox x b a1 a2 hb.le le_rfl)
  refine ⟨p.1, p.2, hp.1.1, hp.2.1, fun x y a1 a3 => ?_⟩
  rcases le_or_gt x b with h | h
  · exact hy x y a1 h a3
  · exact (h1 x y h a3).trans (hy b y hb.le le_rfl a3)

namespace LaborModel

variable (M : LaborModel)

/-- `Δθ = θH - θL`. -/
def Δθ : ℝ := M.θH - M.θL

/-- The union's expected utility `E[v(θ f(l) - U) - ψ(l)]`. -/
def payoff (C : RentContract ℝ) : ℝ :=
  M.ν * (M.v (M.θH * M.f C.qe - C.Ue) - M.ψ C.qe) +
    (1 - M.ν) * (M.v (M.θL * M.f C.qi - C.Ui) - M.ψ C.qi)

/-- Nonnegative employment and the firm's ex ante participation constraint (2.119). -/
def Accepted (C : RentContract ℝ) : Prop :=
  (0 ≤ C.qe ∧ 0 ≤ C.qi) ∧ 0 ≤ M.ν * C.Ue + (1 - M.ν) * C.Ui

/-- Incentive feasibility: (2.119) and the firm's incentive constraints (2.117), (2.118). -/
def IncentiveFeasible (C : RentContract ℝ) : Prop :=
  M.Accepted C ∧ C.Ue - C.Ui ≥ M.Δθ * M.f C.qi ∧ C.Ui - C.Ue ≥ -(M.Δθ * M.f C.qe)

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt
theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
theorem θH_pos : 0 < M.θH := M.θL_pos.trans M.θ_lt

/-- `-ψ` has a strictly decreasing derivative. -/
theorem neg_ψ : ConcaveFn (fun l => -M.ψ l) (fun l => -M.ψ' l) :=
  ⟨M.ψ_cont.neg, fun q hq => (M.ψ_deriv q hq).neg,
    fun _ hx _ hy hxy => neg_lt_neg (M.ψ_mono hx hy hxy)⟩

theorem f_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : M.f x ≤ M.f y :=
  M.prod.strictMonoOn.monotoneOn hx (hx.trans hxy) hxy

theorem f_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.f x := by
  have := M.f_mono le_rfl hx
  rwa [M.prod.zero] at this

/-- One-dimensional slices: `k v(a f(x) + c) + m v(d f(x) + e) - ψ(x)`. -/
theorem slice {k m a c d e : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    ConcaveFn (fun x => k * M.v (a * M.f x + c) + m * M.v (d * M.f x + e) - M.ψ x)
      (fun x => k * (M.v' (a * M.f x + c) * (a * M.f' x)) +
        m * (M.v' (d * M.f x + e) * (d * M.f' x)) - M.ψ' x) := by
  have hc : ∀ a c : ℝ, ContinuousOn (fun x => M.v (a * M.f x + c)) (Set.Ici 0) := fun a c =>
    M.util.continuous.comp_continuousOn ((M.prod.cont.const_smul a).add continuousOn_const)
  have hder : ∀ a c x : ℝ, 0 < x →
      HasDerivAt (fun x => M.v (a * M.f x + c)) (M.v' (a * M.f x + c) * (a * M.f' x)) x :=
    fun a c x hx => (M.util.deriv _).comp x (((M.prod.deriv x hx).const_mul a).add_const c)
  have hanti : ∀ a c : ℝ, 0 ≤ a →
      AntitoneOn (fun x => M.v' (a * M.f x + c) * (a * M.f' x)) (Set.Ioi 0) := by
    intro a c ha x hx y hy hxy
    have hx' : 0 < x := hx
    have h1 : M.v' (a * M.f y + c) ≤ M.v' (a * M.f x + c) := M.util.anti.antitone (by
      have := mul_le_mul_of_nonneg_left (M.f_mono hx'.le hxy) ha
      linarith)
    have h2 : a * M.f' y ≤ a * M.f' x :=
      mul_le_mul_of_nonneg_left (M.prod.anti.antitoneOn hx hy hxy) ha
    exact mul_le_mul h1 h2 (mul_nonneg ha (M.prod.pos y hy).le) (M.util.pos _).le
  refine ⟨(((hc a c).const_smul k).add ((hc d e).const_smul m)).sub M.ψ_cont,
    fun x hx => (((hder a c x hx).const_mul k).add ((hder d e x hx).const_mul m)).sub
      (M.ψ_deriv x hx), fun x hx y hy hxy => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hanti a c ha hx hy hxy.le) hk
  have h2 := mul_le_mul_of_nonneg_left (hanti d e hd hx hy hxy.le) hm
  have h3 := M.ψ_mono hx hy hxy
  simp only at h1 h2 ⊢
  linarith

/-- Beyond the bound of `attain`, additional employment does not pay even at the highest marginal
utility of income `v'(0)`. -/
theorem beyond {b : ℝ} (hb0 : 0 < b) (hb : M.θH * M.v' 0 * M.f' b < M.ψ' b) {a x : ℝ}
    (ha : a ≤ M.θH) (hx : b < x) :
    a * M.v' 0 * (M.f x - M.f b) ≤ M.ψ x - M.ψ b := by
  have hv := M.util.pos 0
  have hf := sub_nonneg.2 (M.f_mono hb0.le hx.le)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hv.le) hf
  have h2 := M.prod.concaveFn.le_tangent hb0 (hb0.trans hx).le
  have h3 := M.neg_ψ.le_tangent hb0 (hb0.trans hx).le
  have h4 := mul_le_mul_of_nonneg_left (show M.f x - M.f b ≤ M.f' b * (x - b) by linarith)
    (mul_pos M.θH_pos hv).le
  have h5 := mul_lt_mul_of_pos_right hb (sub_pos.2 hx)
  linarith

/-- `v` rises by at most `v'(0)` per unit of income, at nonnegative incomes. -/
theorem v_incr {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : M.v t - M.v s ≤ M.v' 0 * (t - s) := by
  have h1 := M.util.le_tangent s t
  have h2 := mul_le_mul_of_nonneg_right (M.util.anti.antitone hs) (sub_nonneg.2 hst)
  linarith

variable {M}

/-- **(2.113)-(2.116)** (Laffont-Martimort, p. 83). Let `x`, `y > 0` satisfy the first-order
conditions (2.115), (2.116) with the wage `T = E[θ f(l)]`. Then the contract that pays `T` in both
states is the only optimal contract among all contracts satisfying the participation constraint
(2.119), which binds; and `y < x`. -/
theorem claim_2_labor_firstBest {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : M.θH * M.f' x * M.v' (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) = M.ψ' x)
    (h2 : M.θL * M.f' y * M.v' (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) = M.ψ' y) :
    let T := M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)
    (∀ C, IsBest M.Accepted M.payoff C ↔ C = ⟨M.θH * M.f x - T, x, M.θL * M.f y - T, y⟩) ∧
      M.ν * (M.θH * M.f x - T) + (1 - M.ν) * (M.θL * M.f y - T) = 0 ∧ y < x := by
  intro T
  have hν := M.one_sub_ν_pos
  have h0 := M.ν_pos
  have hT := M.util.pos T
  set S : RentContract ℝ := ⟨M.θH * M.f x - T, x, M.θL * M.f y - T, y⟩ with hS
  have hSA : M.Accepted S := ⟨⟨hx.le, hy.le⟩, by simp only [hS, T]; linarith⟩
  have key : ∀ C, M.Accepted C → M.payoff C ≤ M.payoff S ∧ (M.payoff C = M.payoff S → C = S) := by
    rintro ⟨Ue, a, Ui, b⟩ ⟨⟨ha, hb⟩, hm⟩
    simp only at ha hb hm
    have gH := sub_nonneg.2 (M.util.le_tangent T (M.θH * M.f a - Ue))
    have gL := sub_nonneg.2 (M.util.le_tangent T (M.θL * M.f b - Ui))
    have pH := sub_nonneg.2 (M.neg_ψ.le_tangent hx ha)
    have pL := sub_nonneg.2 (M.neg_ψ.le_tangent hy hb)
    have kH := sub_nonneg.2 (M.prod.concaveFn.le_tangent hx ha)
    have kL := sub_nonneg.2 (M.prod.concaveFn.le_tangent hy hb)
    have e : M.payoff S - M.payoff ⟨Ue, a, Ui, b⟩ =
        M.ν * (M.v T + M.v' T * (M.θH * M.f a - Ue - T) - M.v (M.θH * M.f a - Ue)) +
        (1 - M.ν) * (M.v T + M.v' T * (M.θL * M.f b - Ui - T) - M.v (M.θL * M.f b - Ui)) +
        M.ν * (-M.ψ x + -M.ψ' x * (a - x) - -M.ψ a) +
        (1 - M.ν) * (-M.ψ y + -M.ψ' y * (b - y) - -M.ψ b) +
        M.ν * M.θH * M.v' T * (M.f x + M.f' x * (a - x) - M.f a) +
        (1 - M.ν) * M.θL * M.v' T * (M.f y + M.f' y * (b - y) - M.f b) +
        M.v' T * (M.ν * Ue + (1 - M.ν) * Ui) := by
      change M.θH * M.f' x * M.v' T = M.ψ' x at h1
      change M.θL * M.f' y * M.v' T = M.ψ' y at h2
      have hTe : T = M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y) := rfl
      simp only [payoff, hS]
      rw [show M.θH * M.f x - (M.θH * M.f x - T) = T by ring,
        show M.θL * M.f y - (M.θL * M.f y - T) = T by ring]
      linear_combination -M.ν * (a - x) * h1 - (1 - M.ν) * (b - y) * h2 + M.v' T * hTe
    have t1 := mul_nonneg h0.le gH
    have t2 := mul_nonneg hν.le gL
    have t3 := mul_nonneg h0.le pH
    have t4 := mul_nonneg hν.le pL
    have t5 := mul_nonneg (mul_pos (mul_pos h0 M.θH_pos) hT).le kH
    have t6 := mul_nonneg (mul_pos (mul_pos hν M.θL_pos) hT).le kL
    have t7 := mul_nonneg hT.le hm
    refine ⟨by linarith, fun heq => ?_⟩
    rw [heq, sub_self] at e
    have hax : a = x := by
      by_contra hne
      have := mul_pos h0 (sub_pos.2 (M.neg_ψ.lt_tangent hx ha hne))
      linarith
    have hby : b = y := by
      by_contra hne
      have := mul_pos hν (sub_pos.2 (M.neg_ψ.lt_tangent hy hb hne))
      linarith
    have hUe : M.θH * M.f a - Ue = T := by
      by_contra hne
      have := mul_pos h0 (sub_pos.2 (M.util.lt_tangent hne))
      linarith
    have hUi : M.θL * M.f b - Ui = T := by
      by_contra hne
      have := mul_pos hν (sub_pos.2 (M.util.lt_tangent hne))
      linarith
    subst hax; subst hby
    rw [hS, RentContract.mk.injEq]
    exact ⟨by linarith, rfl, by linarith, rfl⟩
  refine ⟨fun C => ⟨fun h => (key C h.1).2 (le_antisymm (key C h.1).1 (h.2 S hSA)), ?_⟩,
    by simp only [T]; ring, ?_⟩
  · rintro rfl; exact ⟨hSA, fun C hC => (key C hC).1⟩
  · by_contra hc
    have hxy := not_lt.1 hc
    have a1 := M.prod.anti.antitoneOn hx hy hxy
    have a2 := M.ψ_mono.monotoneOn hx hy hxy
    rw [← h1, ← h2] at a2
    have a3 := le_of_mul_le_mul_right a2 hT
    have a4 := mul_le_mul_of_nonneg_left a1 M.θL_pos.le
    have a5 := mul_lt_mul_of_pos_right M.θ_lt (M.prod.pos x hx)
    linarith

/-- Under the Inada condition a slice with a positive weight on output has a positive maximiser. -/
theorem slice_pos (hI : Inada M.f') {k m a c d e z : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (ha : 0 < a)
    (hd : 0 ≤ d)
    (hz : OutputMax (fun x => k * M.v (a * M.f x + c) + m * M.v (d * M.f x + e) - M.ψ x) z) :
    0 < z := by
  rw [(M.slice hk.le hm ha.le hd).max_pos_iff hz]
  have hw := mul_pos (mul_pos hk (M.util.pos (a * M.f 1 + c))) ha
  obtain ⟨t, ⟨ht, ht1⟩, ht0⟩ := ((((hI.eventually (Filter.eventually_gt_atTop
    (M.ψ' 1 / (k * M.v' (a * M.f 1 + c) * a)))).and
      ((gt_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds))).and
        self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  rw [div_lt_iff₀ hw] at ht
  have a1 := M.ψ_mono ht0' (Set.mem_Ioi.2 one_pos) ht1
  have a2 : M.v' (a * M.f 1 + c) ≤ M.v' (a * M.f t + c) := M.util.anti.antitone (by
    have := mul_le_mul_of_nonneg_left (M.f_mono ht0'.le ht1.le) ha.le
    linarith)
  have hf := M.prod.pos t ht0'
  have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a2 (mul_pos ha hf).le) hk.le
  have a4 := mul_nonneg hm (mul_nonneg (M.util.pos (d * M.f t + e)).le (mul_nonneg hd hf.le))
  refine ⟨t, ht0', ?_⟩
  linarith

/-- Existence of the first best with positive employment in both states, under the Inada condition
`f'(0) = +∞`. -/
theorem claim_2_labor_firstBest_exists (hI : Inada M.f') : ∃ x y, 0 < x ∧ 0 < y ∧
    M.θH * M.f' x * M.v' (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) = M.ψ' x ∧
    M.θL * M.f' y * M.v' (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) = M.ψ' y := by
  have hν := M.one_sub_ν_pos
  have h0 := M.ν_pos
  obtain ⟨b, hb0, hb⟩ := M.attain
  have hH : ∀ x, 0 ≤ x → 0 ≤ M.ν * (M.θH * M.f x) := fun x hx =>
    mul_nonneg h0.le (mul_nonneg M.θH_pos.le (M.f_nonneg hx))
  have hL : ∀ y, 0 ≤ y → 0 ≤ (1 - M.ν) * (M.θL * M.f y) := fun y hy =>
    mul_nonneg hν.le (mul_nonneg M.θL_pos.le (M.f_nonneg hy))
  have hfc1 : ContinuousOn (fun p : ℝ × ℝ => M.f p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.prod.cont.comp continuousOn_fst fun _ h => h.1
  have hfc2 : ContinuousOn (fun p : ℝ × ℝ => M.f p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.prod.cont.comp continuousOn_snd fun _ h => h.2
  have hpc1 : ContinuousOn (fun p : ℝ × ℝ => M.ψ p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.ψ_cont.comp continuousOn_fst fun _ h => h.1
  have hpc2 : ContinuousOn (fun p : ℝ × ℝ => M.ψ p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.ψ_cont.comp continuousOn_snd fun _ h => h.2
  obtain ⟨x, y, hx, hy, hmax⟩ := quadrant_max (b := b)
    (G := fun x y => M.v (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) -
      M.ν * M.ψ x - (1 - M.ν) * M.ψ y) hb0
    (((M.util.continuous.comp_continuousOn (((hfc1.const_smul M.θH).const_smul M.ν).add
      ((hfc2.const_smul M.θL).const_smul (1 - M.ν)))).sub (hpc1.const_smul M.ν)).sub
      (hpc2.const_smul (1 - M.ν)))
    (fun x y hx hy => by
      have a1 := M.f_mono hb0.le hx.le
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 M.θH_pos.le) h0.le
      have a3 := M.v_incr (add_nonneg (hH b hb0.le) (hL y hy))
        (show M.ν * (M.θH * M.f b) + (1 - M.ν) * (M.θL * M.f y) ≤
          M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y) by linarith)
      have a4 := mul_le_mul_of_nonneg_left (M.beyond hb0 hb le_rfl hx) h0.le
      linarith)
    (fun x y hx hy => by
      have a1 := M.f_mono hb0.le hy.le
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 M.θL_pos.le) hν.le
      have a3 := M.v_incr (add_nonneg (hH x hx) (hL b hb0.le))
        (show M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f b) ≤
          M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y) by linarith)
      have a4 := mul_le_mul_of_nonneg_left (M.beyond hb0 hb M.θ_lt.le hy) hν.le
      linarith)
  have ha := mul_pos h0 M.θH_pos
  have ha' := mul_pos hν M.θL_pos
  have sx : OutputMax (fun z => 1 / M.ν * M.v (M.ν * M.θH * M.f z + (1 - M.ν) * (M.θL * M.f y)) +
      0 * M.v (0 * M.f z + 0) - M.ψ z) x := ⟨hx, fun z hz => by
    have h := hmax z y hz hy
    beta_reduce
    simp only [zero_mul, add_zero, mul_assoc]
    refine le_of_mul_le_mul_left ?_ h0
    have e : ∀ A B : ℝ, M.ν * (1 / M.ν * A - B) = A - M.ν * B := fun A B => by field_simp
    rw [e, e]; linarith⟩
  have sy : OutputMax (fun z => 1 / (1 - M.ν) *
      M.v ((1 - M.ν) * M.θL * M.f z + M.ν * (M.θH * M.f x)) +
      0 * M.v (0 * M.f z + 0) - M.ψ z) y := ⟨hy, fun z hz => by
    have h := hmax x z hx hz
    beta_reduce
    simp only [zero_mul, add_zero, mul_assoc]
    refine le_of_mul_le_mul_left ?_ hν
    have e : ∀ A B : ℝ, (1 - M.ν) * (1 / (1 - M.ν) * A - B) = A - (1 - M.ν) * B := fun A B => by
      field_simp
    rw [e, e, add_comm ((1 - M.ν) * (M.θL * M.f z)), add_comm ((1 - M.ν) * (M.θL * M.f y))]
    linarith⟩
  have hx0 := slice_pos hI (one_div_pos.2 h0) le_rfl ha le_rfl sx
  have hy0 := slice_pos hI (one_div_pos.2 hν) le_rfl ha' le_rfl sy
  refine ⟨x, y, hx0, hy0, ?_, ?_⟩
  · have := (M.slice (one_div_pos.2 h0).le le_rfl ha.le le_rfl).foc_of_max hx0 sx
    rw [zero_mul, add_zero, sub_eq_zero] at this
    rw [← this, mul_assoc M.ν]; field_simp
  · have := (M.slice (one_div_pos.2 hν).le le_rfl ha'.le le_rfl).foc_of_max hy0 sy
    rw [zero_mul, add_zero, sub_eq_zero] at this
    rw [← this, add_comm, mul_assoc (1 - M.ν)]; field_simp

/-- **p. 83** (Laffont-Martimort). The first-best contract satisfies (2.117) but violates (2.118),
whenever employment is higher in the good state. -/
theorem claim_2_labor_firstBest_not_IC {x y T : ℝ} (hy : 0 ≤ y) (hxy : y < x) :
    (M.θH * M.f x - T) - (M.θL * M.f y - T) ≥ M.Δθ * M.f y ∧
      ¬ (M.θL * M.f y - T) - (M.θH * M.f x - T) ≥ -(M.Δθ * M.f x) := by
  have h := M.prod.strictMonoOn (Set.mem_Ici.2 hy) (Set.mem_Ici.2 (hy.trans hxy.le)) hxy
  have h1 := mul_lt_mul_of_pos_left h M.θH_pos
  have h2 := mul_lt_mul_of_pos_left h M.θL_pos
  unfold Δθ
  exact ⟨by linarith, by rw [not_le]; linarith⟩

/-- **p. 84** (Laffont-Martimort): the implementability condition `l̄SB > lSB`, which the book
leaves as a condition, follows from the first-order conditions (2.120), (2.121). -/
theorem claim_2_labor_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)) +
      (1 - M.ν) * M.Δθ * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))) = M.ψ' x)
    (h2 : M.θL * M.f' y * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) = M.ψ' y) :
    y < x ∧ M.θL * M.f y + M.ν * (M.Δθ * M.f x) < M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) := by
  have hν := M.one_sub_ν_pos
  have hD := M.Δθ_pos
  have hμ : 0 < M.θH - (1 - M.ν) * M.Δθ := by
    have : M.θH - (1 - M.ν) * M.Δθ = M.θL + M.ν * M.Δθ := by unfold Δθ; ring
    rw [this]; exact add_pos M.θL_pos (mul_pos M.ν_pos hD)
  have hV : M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) - (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) =
      M.θL * (M.f x - M.f y) := by unfold Δθ; ring
  have hlt : y < x := by
    by_contra hc
    have hxy := not_lt.1 hc
    have a1 := M.prod.anti.antitoneOn hx hy hxy
    have a2 := M.ψ_mono.monotoneOn hx hy hxy
    have a3 := mul_nonneg M.θL_pos.le (sub_nonneg.2 (M.f_mono hx.le hxy))
    set A := M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x))
    set B := M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))
    have hB : 0 < B := M.util.pos _
    have hAB : B ≤ A := M.util.anti.antitone (by linarith)
    have hfx := M.prod.pos x hx
    rw [← h1, ← h2] at a2
    have b1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB hμ.le) hfx.le
    have b2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 M.θL_pos.le) hB.le
    have b3 := mul_pos (mul_pos hfx hB) (sub_pos.2 M.θ_lt)
    linarith
  refine ⟨hlt, ?_⟩
  have h := M.prod.strictMonoOn (Set.mem_Ici.2 hy.le) (Set.mem_Ici.2 hx.le) hlt
  linarith [mul_pos M.θL_pos (sub_pos.2 h)]

/-- **(2.118)-(2.121)** (Laffont-Martimort, pp. 83-84), complete form. Let `x`, `y > 0` satisfy the
first-order conditions (2.120), (2.121). Then the contract with employment `(x, y)` and rents
`((1 - ν) Δθ f(x), -ν Δθ f(x))` is the only optimal contract among **all** contracts satisfying
(2.117), (2.118), (2.119). Constraints (2.118) and (2.119) bind there, and (2.117) is slack. -/
theorem claim_2_labor_secondBest {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)) +
      (1 - M.ν) * M.Δθ * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))) = M.ψ' x)
    (h2 : M.θL * M.f' y * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) = M.ψ' y) :
    (∀ C, IsBest M.IncentiveFeasible M.payoff C ↔
      C = ⟨(1 - M.ν) * (M.Δθ * M.f x), x, -(M.ν * (M.Δθ * M.f x)), y⟩) ∧
      (1 - M.ν) * (M.Δθ * M.f x) - -(M.ν * (M.Δθ * M.f x)) > M.Δθ * M.f y := by
  have hν := M.one_sub_ν_pos
  have h0 := M.ν_pos
  have hD := M.Δθ_pos
  obtain ⟨hyx, hVV⟩ := claim_2_labor_order hx hy h1 h2
  have hf := M.prod.strictMonoOn (Set.mem_Ici.2 hy.le) (Set.mem_Ici.2 hx.le) hyx
  have hDf := mul_lt_mul_of_pos_left hf hD
  have hμ : 0 < M.θH - (1 - M.ν) * M.Δθ := by
    have : M.θH - (1 - M.ν) * M.Δθ = M.θL + M.ν * M.Δθ := by unfold Δθ; ring
    rw [this]; exact add_pos M.θL_pos (mul_pos h0 hD)
  set VH := M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) with hVH
  set VL := M.θL * M.f y + M.ν * (M.Δθ * M.f x) with hVL
  have hA := M.util.pos VH
  have hB := M.util.pos VL
  have hAB := M.util.anti hVV
  set S : RentContract ℝ := ⟨(1 - M.ν) * (M.Δθ * M.f x), x, -(M.ν * (M.Δθ * M.f x)), y⟩ with hS
  have hSA : M.IncentiveFeasible S := by
    refine ⟨⟨⟨hx.le, hy.le⟩, ?_⟩, ?_, ?_⟩ <;> simp only [hS] <;> linarith
  have key : ∀ C, M.IncentiveFeasible C →
      M.payoff C ≤ M.payoff S ∧ (M.payoff C = M.payoff S → C = S) := by
    rintro ⟨Ue, a, Ui, b⟩ ⟨⟨⟨ha, hb⟩, hm⟩, -, hi⟩
    simp only at ha hb hm hi
    have gH := sub_nonneg.2 (M.util.le_tangent VH (M.θH * M.f a - Ue))
    have gL := sub_nonneg.2 (M.util.le_tangent VL (M.θL * M.f b - Ui))
    have pH := sub_nonneg.2 (M.neg_ψ.le_tangent hx ha)
    have pL := sub_nonneg.2 (M.neg_ψ.le_tangent hy hb)
    have kH := sub_nonneg.2 (M.prod.concaveFn.le_tangent hx ha)
    have kL := sub_nonneg.2 (M.prod.concaveFn.le_tangent hy hb)
    have hd : 0 ≤ M.Δθ * M.f a - (Ue - Ui) := by linarith
    have e : M.payoff S - M.payoff ⟨Ue, a, Ui, b⟩ =
        M.ν * (M.v VH + M.v' VH * (M.θH * M.f a - Ue - VH) - M.v (M.θH * M.f a - Ue)) +
        (1 - M.ν) * (M.v VL + M.v' VL * (M.θL * M.f b - Ui - VL) - M.v (M.θL * M.f b - Ui)) +
        M.ν * (-M.ψ x + -M.ψ' x * (a - x) - -M.ψ a) +
        (1 - M.ν) * (-M.ψ y + -M.ψ' y * (b - y) - -M.ψ b) +
        M.ν * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' VH + (1 - M.ν) * M.Δθ * M.v' VL) *
          (M.f x + M.f' x * (a - x) - M.f a) +
        (1 - M.ν) * M.θL * M.v' VL * (M.f y + M.f' y * (b - y) - M.f b) +
        (M.ν * M.v' VH + (1 - M.ν) * M.v' VL) * (M.ν * Ue + (1 - M.ν) * Ui) +
        M.ν * (1 - M.ν) * (M.v' VL - M.v' VH) * (M.Δθ * M.f a - (Ue - Ui)) := by
      simp only [payoff, hS]
      rw [show M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) = VH from rfl,
        show M.θL * M.f y - -(M.ν * (M.Δθ * M.f x)) = VL by rw [hVL]; ring]
      linear_combination -M.ν * (a - x) * h1 - (1 - M.ν) * (b - y) * h2 +
        M.ν * M.v' VH * hVH + (1 - M.ν) * M.v' VL * hVL
    have t1 := mul_nonneg h0.le gH
    have t2 := mul_nonneg hν.le gL
    have t3 := mul_nonneg h0.le pH
    have t4 := mul_nonneg hν.le pL
    have t5 := mul_nonneg (mul_pos h0 (add_pos (mul_pos hμ hA)
      (mul_pos (mul_pos hν hD) hB))).le kH
    have t6 := mul_nonneg (mul_pos (mul_pos hν M.θL_pos) hB).le kL
    have t7 := mul_nonneg (add_pos (mul_pos h0 hA) (mul_pos hν hB)).le hm
    have t8 := mul_nonneg (mul_pos (mul_pos h0 hν) (sub_pos.2 hAB)).le hd
    refine ⟨by linarith, fun heq => ?_⟩
    rw [heq, sub_self] at e
    have hax : a = x := by
      by_contra hne
      have := mul_pos h0 (sub_pos.2 (M.neg_ψ.lt_tangent hx ha hne))
      linarith
    have hby : b = y := by
      by_contra hne
      have := mul_pos hν (sub_pos.2 (M.neg_ψ.lt_tangent hy hb hne))
      linarith
    have hUe : M.θH * M.f a - Ue = VH := by
      by_contra hne
      have := mul_pos h0 (sub_pos.2 (M.util.lt_tangent hne))
      linarith
    have hUi : M.θL * M.f b - Ui = VL := by
      by_contra hne
      have := mul_pos hν (sub_pos.2 (M.util.lt_tangent hne))
      linarith
    subst hax; subst hby
    rw [hS, RentContract.mk.injEq]
    exact ⟨by linarith, rfl, by linarith, rfl⟩
  refine ⟨fun C => ⟨fun h => (key C h.1).2 (le_antisymm (key C h.1).1 (h.2 S hSA)), ?_⟩,
    by linarith⟩
  rintro rfl; exact ⟨hSA, fun C hC => (key C hC).1⟩

/-- Existence of a solution of (2.120), (2.121) with positive employment, under the Inada condition;
with `claim_2_labor_secondBest`, existence and uniqueness of the optimal contract. -/
theorem claim_2_labor_secondBest_exists (hI : Inada M.f') : ∃ x y, 0 < x ∧ 0 < y ∧
    M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)) +
      (1 - M.ν) * M.Δθ * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))) = M.ψ' x ∧
    M.θL * M.f' y * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) = M.ψ' y := by
  have hν := M.one_sub_ν_pos
  have h0 := M.ν_pos
  have hD := M.Δθ_pos
  have hv0 := M.util.pos 0
  obtain ⟨b, hb0, hb⟩ := M.attain
  set μ := M.θH - (1 - M.ν) * M.Δθ with hμdef
  have hμe : μ = M.θL + M.ν * M.Δθ := by rw [hμdef]; unfold Δθ; ring
  have hμ : 0 < μ := by rw [hμe]; exact add_pos M.θL_pos (mul_pos h0 hD)
  have hnD := mul_pos h0 hD
  have hH : ∀ x, 0 ≤ x → 0 ≤ μ * M.f x := fun x hx => mul_nonneg hμ.le (M.f_nonneg hx)
  have hL : ∀ y, 0 ≤ y → 0 ≤ M.θL * M.f y := fun y hy =>
    mul_nonneg M.θL_pos.le (M.f_nonneg hy)
  have hX : ∀ x, 0 ≤ x → 0 ≤ M.ν * M.Δθ * M.f x := fun x hx =>
    mul_nonneg hnD.le (M.f_nonneg hx)
  have hfc1 : ContinuousOn (fun p : ℝ × ℝ => M.f p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.prod.cont.comp continuousOn_fst fun _ h => h.1
  have hfc2 : ContinuousOn (fun p : ℝ × ℝ => M.f p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.prod.cont.comp continuousOn_snd fun _ h => h.2
  have hpc1 : ContinuousOn (fun p : ℝ × ℝ => M.ψ p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.ψ_cont.comp continuousOn_fst fun _ h => h.1
  have hpc2 : ContinuousOn (fun p : ℝ × ℝ => M.ψ p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.ψ_cont.comp continuousOn_snd fun _ h => h.2
  obtain ⟨x, y, hx, hy, hmax⟩ := quadrant_max (b := b)
    (G := fun x y => M.ν * M.v (μ * M.f x) + (1 - M.ν) * M.v (M.θL * M.f y + M.ν * M.Δθ * M.f x) -
      M.ν * M.ψ x - (1 - M.ν) * M.ψ y) hb0
    ((((((M.util.continuous.comp_continuousOn (hfc1.const_smul μ)).const_smul M.ν).add
      ((M.util.continuous.comp_continuousOn ((hfc2.const_smul M.θL).add
        (hfc1.const_smul (M.ν * M.Δθ)))).const_smul (1 - M.ν))).sub (hpc1.const_smul M.ν))).sub
      (hpc2.const_smul (1 - M.ν)))
    (fun x y hx hy => by
      have a1 := M.f_mono hb0.le hx.le
      have a3 := mul_le_mul_of_nonneg_left (M.v_incr (hH b hb0.le)
        (mul_le_mul_of_nonneg_left a1 hμ.le)) h0.le
      have a5 := mul_le_mul_of_nonneg_left (M.v_incr (add_nonneg (hL y hy) (hX b hb0.le))
        (add_le_add_right (mul_le_mul_of_nonneg_left a1 hnD.le) (M.θL * M.f y))) hν.le
      have a4 := mul_le_mul_of_nonneg_left (M.beyond hb0 hb le_rfl hx) h0.le
      have e : M.ν * (M.v' 0 * (μ * M.f x - μ * M.f b)) + (1 - M.ν) * (M.v' 0 *
          (M.θL * M.f y + M.ν * M.Δθ * M.f x - (M.θL * M.f y + M.ν * M.Δθ * M.f b))) =
          M.ν * (M.θH * M.v' 0 * (M.f x - M.f b)) := by rw [hμdef]; ring
      linarith)
    (fun x y hx hy => by
      have a1 := M.f_mono hb0.le hy.le
      have a5 := mul_le_mul_of_nonneg_left (M.v_incr (add_nonneg (hL b hb0.le) (hX x hx))
        (add_le_add_left (mul_le_mul_of_nonneg_left a1 M.θL_pos.le) (M.ν * M.Δθ * M.f x))) hν.le
      have a4 := mul_le_mul_of_nonneg_left (M.beyond hb0 hb M.θ_lt.le hy) hν.le
      linarith)
  have hk := div_pos hν h0
  have sx : OutputMax (fun z => 1 * M.v (μ * M.f z + 0) + (1 - M.ν) / M.ν *
      M.v (M.ν * M.Δθ * M.f z + M.θL * M.f y) - M.ψ z) x := ⟨hx, fun z hz => by
    have h := hmax z y hz hy
    refine le_of_mul_le_mul_left ?_ h0
    have e : ∀ A B C : ℝ, M.ν * (1 * A + (1 - M.ν) / M.ν * B - C) =
        M.ν * A + (1 - M.ν) * B - M.ν * C := fun A B C => by field_simp
    rw [e, e, add_zero, add_zero, add_comm (M.ν * M.Δθ * M.f z),
      add_comm (M.ν * M.Δθ * M.f x)]
    linarith⟩
  have sy : OutputMax (fun z => 1 * M.v (M.θL * M.f z + M.ν * M.Δθ * M.f x) +
      0 * M.v (0 * M.f z + 0) - M.ψ z) y := ⟨hy, fun z hz => by
    have h := hmax x z hx hz
    refine le_of_mul_le_mul_left ?_ hν
    linarith⟩
  have hx0 := slice_pos hI one_pos hk.le hμ hnD.le sx
  have hy0 := slice_pos hI one_pos le_rfl M.θL_pos le_rfl sy
  refine ⟨x, y, hx0, hy0, ?_, ?_⟩
  · have := (M.slice zero_le_one hk.le hμ.le hnD.le).foc_of_max hx0 sx
    rw [sub_eq_zero] at this
    rw [← this, show M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) = μ * M.f x + 0 by
      rw [hμdef]; ring, show M.θL * M.f y + M.ν * (M.Δθ * M.f x) =
        M.ν * M.Δθ * M.f x + M.θL * M.f y by ring]
    field_simp
  · have := (M.slice zero_le_one le_rfl M.θL_pos.le le_rfl).foc_of_max hy0 sy
    rw [zero_mul, add_zero, one_mul, sub_eq_zero] at this
    rw [← this, ← mul_assoc M.ν]; ring

/-- **(2.121), (2.122)** (Laffont-Martimort, p. 84). The first-order condition for the good state in
the printed form, with the virtual shock `θ̃ = θH - (1 - ν) Δθ (v'(VH) - v'(VL))/v'(VH)`; the
virtual shock exceeds `θH`. Hence employment `x` in the good state is above the level that would be
efficient at the workers' marginal utility of income: `θH f'(x) < ψ'(x)/v'(VH)`. -/
theorem equation_2_122 {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)) +
      (1 - M.ν) * M.Δθ * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))) = M.ψ' x)
    (h2 : M.θL * M.f' y * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) = M.ψ' y) :
    let VH := M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)
    let VL := M.θL * M.f y + M.ν * (M.Δθ * M.f x)
    (M.θH - (1 - M.ν) * M.Δθ * (M.v' VH - M.v' VL) / M.v' VH) * M.f' x = M.ψ' x / M.v' VH ∧
      M.θH < M.θH - (1 - M.ν) * M.Δθ * (M.v' VH - M.v' VL) / M.v' VH ∧
      M.θH * M.f' x < M.ψ' x / M.v' VH := by
  intro VH VL
  have hA : 0 < M.v' VH := M.util.pos _
  have hAB : M.v' VH < M.v' VL := M.util.anti (claim_2_labor_order hx hy h1 h2).2
  have e : (M.θH - (1 - M.ν) * M.Δθ * (M.v' VH - M.v' VL) / M.v' VH) * M.f' x =
      M.ψ' x / M.v' VH := by
    rw [← h1]
    change _ = M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' VH + (1 - M.ν) * M.Δθ * M.v' VL) / _
    field_simp; ring
  have h3 : (1 - M.ν) * M.Δθ * (M.v' VH - M.v' VL) / M.v' VH < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos M.one_sub_ν_pos M.Δθ_pos)
      (sub_neg.2 hAB)) hA
  refine ⟨e, by linarith, ?_⟩
  rw [← e]
  exact mul_lt_mul_of_pos_right (by linarith) (M.prod.pos x hx)

end LaborModel

/-- The labour model of the counterexample: `f(l) = 2√l`, `v(x) = 1 - exp(-x)`,
`ψ(l) = exp(-4)(11 l + 2 l²)/15`, `θ ∈ {1, 2}`, `ν = 1/2`. -/
noncomputable def laborExample : LaborModel where
  f := fun l => 2 * √l
  f' := fun l => 1 / √l
  ψ := fun l => Real.exp (-4) * ((11 * l + 2 * l ^ 2) / 15)
  ψ' := fun l => Real.exp (-4) * ((11 + 4 * l) / 15)
  v := fun x => (1 - Real.exp (-1 * x)) / 1
  v' := fun x => Real.exp (-1 * x)
  θL := 1
  θH := 2
  ν := 1 / 2
  prod := sqrtSurplus.1
  ψ_cont := by fun_prop
  ψ_deriv := fun l _ => by
    have h1 : HasDerivAt (fun l : ℝ => (11 * l + 2 * l ^ 2) / 15) ((11 + 4 * l) / 15) l := by
      have h2 : HasDerivAt (fun l : ℝ => l ^ 2) (2 * l) l := by simpa using hasDerivAt_pow 2 l
      have h3 := (((hasDerivAt_id l).const_mul 11).add (h2.const_mul 2)).div_const 15
      have e : (11 * 1 + 2 * (2 * l)) / 15 = (11 + 4 * l) / 15 := by ring
      rw [← e]; exact h3
    exact h1.const_mul _
  ψ_pos := fun l hl => mul_pos (Real.exp_pos _) (by linarith)
  ψ_mono := fun x _ y _ hxy => mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
  util := caraUtility one_pos
  θL_pos := one_pos
  θ_lt := one_lt_two
  ν_pos := by norm_num
  ν_lt := by norm_num
  attain := by
    have he := Real.exp_pos 4
    refine ⟨(15 * Real.exp 4 + 1) ^ 2, by positivity, ?_⟩
    have h1 : √((15 * Real.exp 4 + 1) ^ 2) = 15 * Real.exp 4 + 1 := Real.sqrt_sq (by positivity)
    rw [h1, mul_zero, Real.exp_zero, Real.exp_neg]
    rw [mul_one, mul_one_div, div_lt_iff₀ (by positivity)]
    have h2 : (Real.exp 4)⁻¹ * ((11 + 4 * (15 * Real.exp 4 + 1) ^ 2) / 15) *
        (15 * Real.exp 4 + 1) = (11 + 4 * (15 * Real.exp 4 + 1) ^ 2) *
          (15 * Real.exp 4 + 1) / (15 * Real.exp 4) := by field_simp
    rw [h2, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos he he, mul_pos (mul_pos he he) he]

/-- **p. 84** (Laffont-Martimort): "asymmetric information creates an incentive for the union to
expand output over the first-best level `l̄*`", as printed, is false in general. In `laborExample`
the first-best employment levels are `9/4` in the good state and `1` in the bad state, whereas in
the unique second-best contract the employment in the good state is strictly **below** `9/4`. The
reason is the income effect: at the first-best employment levels the binding constraint (2.118)
gives the workers a higher income in the good state than the first-best wage. -/
theorem claim_2_overemployment_printed_false :
    (∀ C, IsBest laborExample.Accepted laborExample.payoff C ↔ C = ⟨2, 9 / 4, -2, 1⟩) ∧
      ∃ C, IsBest laborExample.IncentiveFeasible laborExample.payoff C ∧ C.qe < 9 / 4 ∧
        ∀ C', IsBest laborExample.IncentiveFeasible laborExample.payoff C' → C' = C := by
  have s94 : √(9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · have h := (LaborModel.claim_2_labor_firstBest (M := laborExample) (x := 9 / 4) (y := 1)
      (by norm_num) one_pos ?_ ?_).1
    · intro C
      rw [h C]
      simp only [laborExample]
      rw [s94, Real.sqrt_one]
      norm_num
    · simp only [laborExample]; rw [s94, Real.sqrt_one]; norm_num; ring
    · simp only [laborExample]; rw [s94, Real.sqrt_one]; norm_num
  · obtain ⟨x, y, hx, hy, h1, h2⟩ :=
      LaborModel.claim_2_labor_secondBest_exists (M := laborExample) sqrtSurplus.2.1
    obtain ⟨h3, -⟩ := LaborModel.claim_2_labor_secondBest hx hy h1 h2
    refine ⟨_, (h3 _).2 rfl, ?_, fun C' hC' => (h3 C').1 hC'⟩
    simp only [laborExample, LaborModel.Δθ] at h1 h2 ⊢
    by_contra hc
    have hxc := not_lt.1 hc
    have hsx0 := Real.sqrt_pos.2 hx
    have hsy0 := Real.sqrt_pos.2 hy
    have hsx : 3 / 2 ≤ √x := by rw [← s94]; exact Real.sqrt_le_sqrt hxc
    set s := √x
    set r := √y
    rw [show (-1 : ℝ) * (2 * (2 * s) - (1 - 1 / 2) * ((2 - 1) * (2 * s))) = -(3 * s) by ring] at h1
    rw [show (-1 : ℝ) * (1 * (2 * r) + 1 / 2 * ((2 - 1) * (2 * s))) = -(2 * r + s) by ring] at h1 h2
    -- the marginal utilities relative to `exp(-4)`
    have e4 := Real.exp_pos (-4 : ℝ)
    set A := Real.exp (-(3 * s)) with hA
    set B := Real.exp (-(2 * r + s)) with hB
    set k := Real.exp (-4 : ℝ) with hk
    have hh := Real.exp_pos (1 / 2 : ℝ)
    set w := Real.exp (1 / 2 : ℝ) with hw
    have hw1 : 1 < w := Real.one_lt_exp_iff.2 (by norm_num)
    have hw3 : w < 3 := by
      have h5 : w * w = Real.exp 1 := by rw [hw, ← Real.exp_add]; norm_num
      have h6 := Real.exp_one_lt_d9
      nlinarith
    have hA' : A * w ≤ k := by
      rw [hA, hk, hw, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    -- lower bound for the income in the bad state
    have hB' : B ≤ k * w := by
      rcases le_or_gt 1 r with hr | hr
      · rw [hB, hk, hw, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      · have hy1 : y < 1 := by
          have := Real.sq_sqrt hy.le
          nlinarith
        have h5 : B < k := by
          have h6 : 1 * (1 / r) * B < k * 1 := by
            rw [h2]; exact mul_lt_mul_of_pos_left (by linarith) e4
          have h7 : 1 < 1 / r := by rw [lt_div_iff₀ hsy0]; linarith
          have h8 : 0 < B := Real.exp_pos _
          nlinarith
        nlinarith
    have hP : k * ((11 + 4 * (9 / 4)) / 15) ≤ k * ((11 + 4 * x) / 15) :=
      mul_le_mul_of_nonneg_left (by linarith) e4.le
    rw [← h1] at hP
    have hinv : 1 / s ≤ 2 / 3 := by rw [div_le_div_iff₀ hsx0 (by norm_num)]; linarith
    have hAB : 0 < (2 - (1 - 1 / 2) * (2 - 1)) * A + (1 - 1 / 2) * (2 - 1) * B := by
      have := Real.exp_pos (-(3 * s)); have := Real.exp_pos (-(2 * r + s)); positivity
    have h9 := mul_le_mul_of_nonneg_right hinv hAB.le
    have h10 : k * 2 ≤ 3 / 2 * A + 1 / 2 * B := by linarith
    have h11 := mul_le_mul_of_nonneg_right h10 hh.le
    have h12 := mul_le_mul_of_nonneg_right hB' hh.le
    have h13 : 0 < k * ((w - 1) * (3 - w)) :=
      mul_pos e4 (mul_pos (sub_pos.2 hw1) (sub_pos.2 hw3))
    nlinarith

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Incentive compatibility with a continuum of types

Laffont and Martimort, Appendix 2.1, first part (pp. 85-86), (2.123)-(2.135). The agent of type
`θ ∈ [lo, hi]` has the utility `t - θ q`. A direct mechanism is a pair of functions `q`, `t`.

* `TypeIC q t lo hi`: (2.123) = (2.132), all incentive constraints.
* `typeIC_iff`: a mechanism is incentive compatible iff `q` is nonincreasing and
  `U(θ) = U(hi) + ∫_θ^hi q`. No differentiability is assumed; this is the envelope theorem of
  `MWGMechanismDesign` (Proposition 23.D.2 there) with the benefit `-q`.
* `equation_2_126`, `claim_2_ae_differentiable`, `claim_2_same_points`: monotonicity, a.e.
  differentiability, and `t` is differentiable where `q` is.
* `equation_2_128_131`: for differentiable mechanisms the local constraints (2.128), (2.131) are
  equivalent to all incentive constraints; `equation_2_130`: the second-order condition.
* `equation_2_134`, `equation_2_135`: the integral form, and `U' = -q` where `q` is continuous.
-/

namespace Incentives.RentExtraction

/-- **(2.123), (2.132)** (Laffont-Martimort, pp. 85-86). Truth telling is optimal for every type:
`t(θ) - θ q(θ) ≥ t(θ') - θ q(θ')` for all `θ`, `θ'` in `[lo, hi]`. -/
def TypeIC (q t : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc lo hi, ∀ θ' ∈ Set.Icc lo hi, t θ' - θ * q θ' ≤ t θ - θ * q θ

/-- `TypeIC` is the linear incentive constraint of `MWGMechanismDesign` with the benefit `-q`. -/
theorem typeIC_iff_linearIC {q t : ℝ → ℝ} {lo hi : ℝ} :
    TypeIC q t lo hi ↔ MWG.MechanismDesign.LinearIC (fun θ => -q θ) t lo hi := by
  refine forall₂_congr fun θ _ => forall₂_congr fun θ' _ => ?_
  constructor <;> intro h <;> linarith

/-- **(2.126)** (Laffont-Martimort, p. 85). Adding (2.124) and (2.125): incentive compatibility
requires `(θ - θ')(q(θ') - q(θ)) ≥ 0`, so output is nonincreasing in the type. -/
theorem equation_2_126 {q t : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi) :
    (∀ θ ∈ Set.Icc lo hi, ∀ θ' ∈ Set.Icc lo hi, 0 ≤ (θ - θ') * (q θ' - q θ)) ∧
      AntitoneOn q (Set.Icc lo hi) := by
  have h1 : ∀ θ ∈ Set.Icc lo hi, ∀ θ' ∈ Set.Icc lo hi, 0 ≤ (θ - θ') * (q θ' - q θ) :=
    fun θ hθ θ' hθ' => by linarith [h θ hθ θ' hθ', h θ' hθ' θ hθ]
  refine ⟨h1, fun x hx y hy hxy => ?_⟩
  rcases hxy.lt_or_eq with hlt | rfl
  · by_contra hc
    nlinarith [h1 y hy x hx, mul_pos (sub_pos.2 hlt) (sub_pos.2 (not_le.1 hc))]
  · exact le_rfl

/-- **(2.139)-(2.140)** (Laffont-Martimort, p. 87) together with (2.126): the complete
characterisation of incentive compatible mechanisms, without any differentiability. A mechanism is
incentive compatible iff `q` is nonincreasing and `U(θ) = U(hi) + ∫_θ^hi q(τ) dτ`, where
`U(θ) = t(θ) - θ q(θ)`. -/
theorem typeIC_iff {q t : ℝ → ℝ} {lo hi : ℝ} : TypeIC q t lo hi ↔
    AntitoneOn q (Set.Icc lo hi) ∧
      ∀ θ ∈ Set.Icc lo hi, t θ - θ * q θ = t hi - hi * q hi + ∫ s in θ..hi, q s := by
  rw [typeIC_iff_linearIC, MWG.MechanismDesign.linearIC_iff]
  have hmono : MonotoneOn (fun θ => -q θ) (Set.Icc lo hi) ↔ AntitoneOn q (Set.Icc lo hi) :=
    ⟨fun h x hx y hy hxy => neg_le_neg_iff.1 (h hx hy hxy),
      fun h x hx y hy hxy => neg_le_neg_iff.2 (h hx hy hxy)⟩
  rw [hmono]
  refine and_congr_right fun ha => ?_
  have hint : ∀ θ ∈ Set.Icc lo hi, IntervalIntegrable q MeasureTheory.volume lo θ ∧
      IntervalIntegrable q MeasureTheory.volume θ hi := fun θ hθ => by
    constructor <;> apply AntitoneOn.intervalIntegrable
    · rw [Set.uIcc_of_le hθ.1]; exact ha.mono (Set.Icc_subset_Icc le_rfl hθ.2)
    · rw [Set.uIcc_of_le hθ.2]; exact ha.mono (Set.Icc_subset_Icc hθ.1 le_rfl)
  constructor
  · intro h θ hθ
    have hle := hθ.1.trans hθ.2
    have h1 := h θ hθ
    have h2 := h hi ⟨hle, le_rfl⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hint θ hθ).1 (hint θ hθ).2
    rw [intervalIntegral.integral_neg] at h1 h2
    linarith
  · intro h θ hθ
    have hle := hθ.1.trans hθ.2
    have h1 := h θ hθ
    have h2 := h lo ⟨le_rfl, hle⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hint θ hθ).1 (hint θ hθ).2
    rw [intervalIntegral.integral_neg]
    linarith

/-- The transfer that implements a nonincreasing output schedule `q` and leaves the rent `U0` to the
least efficient type. -/
noncomputable def rentTransfer (q : ℝ → ℝ) (hi U0 θ : ℝ) : ℝ := θ * q θ + (U0 + ∫ s in θ..hi, q s)

/-- Every nonincreasing output schedule is implementable, and `rentTransfer` implements it. -/
theorem rentTransfer_IC {q : ℝ → ℝ} {lo hi : ℝ} (hq : AntitoneOn q (Set.Icc lo hi)) (U0 : ℝ) :
    TypeIC q (rentTransfer q hi U0) lo hi := by
  refine typeIC_iff.2 ⟨hq, fun θ _ => ?_⟩
  simp only [rentTransfer, intervalIntegral.integral_same]
  ring

/-- **(2.133)-(2.134)** (Laffont-Martimort, p. 86). In an incentive compatible mechanism
`t(θ) - θ q(θ) = t(θ') - θ q(θ') + ((θ - θ') q(θ') - ∫_θ'^θ q)`, and the last term is nonnegative
because `q` is nonincreasing. -/
theorem equation_2_134 {q t : ℝ → ℝ} {lo hi θ θ' : ℝ} (h : TypeIC q t lo hi)
    (hθ : θ ∈ Set.Icc lo hi) (hθ' : θ' ∈ Set.Icc lo hi) :
    t θ - θ * q θ = t θ' - θ * q θ' + ((θ - θ') * q θ' - ∫ s in θ'..θ, q s) ∧
      0 ≤ (θ - θ') * q θ' - ∫ s in θ'..θ, q s := by
  obtain ⟨ha, hU⟩ := typeIC_iff.1 h
  have hint : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi,
      IntervalIntegrable q MeasureTheory.volume a b := fun a ha' b hb' =>
    (ha.mono (Set.uIcc_subset_Icc ha' hb')).intervalIntegrable
  have hhi : hi ∈ Set.Icc lo hi := ⟨hθ.1.trans hθ.2, le_rfl⟩
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hint θ' hθ' θ hθ) (hint θ hθ hi hhi)
  have e : t θ - θ * q θ = t θ' - θ * q θ' + ((θ - θ') * q θ' - ∫ s in θ'..θ, q s) := by
    linarith [hU θ hθ, hU θ' hθ']
  exact ⟨e, by linarith [h θ hθ θ' hθ']⟩

/-- **p. 85** (Laffont-Martimort): since `q` is monotone, `q` is differentiable almost
everywhere. -/
theorem claim_2_ae_differentiable {q t : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi) :
    ∀ᵐ θ, θ ∈ Set.Icc lo hi → DifferentiableWithinAt ℝ q (Set.Icc lo hi) θ := by
  have hm : MonotoneOn (fun θ => -q θ) (Set.Icc lo hi) :=
    fun x hx y hy hxy => neg_le_neg_iff.2 ((equation_2_126 h).2 hx hy hxy)
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with θ hθ hmem
  have := (hθ hmem).neg
  simpa using this

/-- **(2.135), footnote 29** (Laffont-Martimort, p. 86). The rent satisfies `U'(θ) = -q(θ)` at every
type where `q` is continuous (within `[lo, hi]`). -/
theorem equation_2_135 {q t : ℝ → ℝ} {lo hi θ : ℝ} (h : TypeIC q t lo hi)
    (hθ : θ ∈ Set.Icc lo hi) (hc : ContinuousWithinAt q (Set.Icc lo hi) θ) :
    HasDerivWithinAt (fun x => t x - x * q x) (-q θ) (Set.Icc lo hi) θ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  have h1 := Metric.continuousWithinAt_iff.1 hc c hc0
  obtain ⟨δ, hδ, h1⟩ := h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ hδ)]
    with x hx hxb
  have h2 := h1 hx hxb
  rw [Real.dist_eq] at h2
  have a1 := h θ hθ x hx
  have a2 := h x hx θ hθ
  have e1 : 0 ≤ t x - x * q x - (t θ - θ * q θ) - (x - θ) • -q θ := by
    rw [smul_eq_mul]; linarith
  have e2 : t x - x * q x - (t θ - θ * q θ) - (x - θ) • -q θ ≤ (x - θ) * (q θ - q x) := by
    rw [smul_eq_mul]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg e1]
  calc _ ≤ |(x - θ) * (q θ - q x)| := e2.trans (le_abs_self _)
    _ = |q x - q θ| * |x - θ| := by rw [abs_mul, abs_sub_comm (q θ), mul_comm]
    _ ≤ c * |x - θ| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)

/-- **p. 85** (Laffont-Martimort): "`t` is also differentiable with the same points of
non-differentiability". At every type `θ ≠ 0` (types are positive in the book) the transfer is
differentiable iff the output is. -/
theorem claim_2_same_points {q t : ℝ → ℝ} {lo hi θ : ℝ} (h : TypeIC q t lo hi)
    (hθ : θ ∈ Set.Icc lo hi) (h0 : θ ≠ 0) :
    DifferentiableWithinAt ℝ t (Set.Icc lo hi) θ ↔
      DifferentiableWithinAt ℝ q (Set.Icc lo hi) θ := by
  constructor
  · intro ht
    -- continuity of `t` forces continuity of `q`
    have hcq : ContinuousWithinAt q (Set.Icc lo hi) θ := by
      have hlim : Filter.Tendsto
          (fun x => (|t x - t θ| + |x - θ| * (|q lo| + |q hi| + |q θ|)) / |θ|)
          (nhdsWithin θ (Set.Icc lo hi)) (nhds 0) := by
        have c1 : ContinuousWithinAt
            (fun x => (|t x - t θ| + |x - θ| * (|q lo| + |q hi| + |q θ|)) / |θ|)
            (Set.Icc lo hi) θ :=
          (((ht.continuousWithinAt.sub continuousWithinAt_const).abs).add
            (((continuousWithinAt_id.sub continuousWithinAt_const).abs).mul
              continuousWithinAt_const)).div_const _
        have := c1.tendsto
        simpa using this
      rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with x hx
      have a1 := h θ hθ x hx
      have a2 := h x hx θ hθ
      have hle := hθ.1.trans hθ.2
      have ha := (equation_2_126 h).2
      have b1 := ha ⟨le_rfl, hle⟩ hx hx.1
      have b2 := ha hx ⟨hle, le_rfl⟩ hx.2
      have b3 : |q x - q θ| ≤ |q lo| + |q hi| + |q θ| := by
        refine (abs_sub _ _).trans (add_le_add_left (abs_le.2 ⟨?_, ?_⟩) _)
        · linarith [neg_abs_le (q hi), abs_nonneg (q lo)]
        · linarith [le_abs_self (q lo), abs_nonneg (q hi)]
      rw [Real.dist_eq, le_div_iff₀ (abs_pos.2 h0), ← abs_mul]
      have b4 := mul_le_mul_of_nonneg_left b3 (abs_nonneg (x - θ))
      rw [← abs_mul] at b4
      have b5 := abs_le.1 b4
      have b6 := neg_abs_le (t x - t θ)
      have b7 := le_abs_self (t x - t θ)
      refine abs_le.2 ⟨by linarith, by linarith⟩
    have hU := (equation_2_135 h hθ hcq).differentiableWithinAt
    have h3 : DifferentiableWithinAt ℝ (fun x => (t x - (t x - x * q x)) / x) (Set.Icc lo hi) θ :=
      (ht.sub hU).div differentiableWithinAt_id h0
    refine h3.congr_of_eventuallyEq ?_ (by field_simp; ring)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with x hx
    have hx0 : x ≠ 0 := hx
    field_simp; ring
  · intro hq
    have hU := (equation_2_135 h hθ hq.continuousWithinAt).differentiableWithinAt
    exact (hU.add (differentiableWithinAt_id.mul hq)).congr (fun x _ => by simp)
      (by simp)

/-- **(2.127)-(2.134)** (Laffont-Martimort, pp. 85-86). For schedules differentiable on `[lo, hi]`
the global incentive constraints (2.132) hold iff the two local constraints hold: the first-order
condition (2.128) `t'(θ) = θ q'(θ)` and the monotonicity condition (2.131) `q'(θ) ≤ 0`. -/
theorem equation_2_128_131 {q t q' t' : ℝ → ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (hq : ∀ θ ∈ Set.Icc lo hi, HasDerivWithinAt q (q' θ) (Set.Icc lo hi) θ)
    (ht : ∀ θ ∈ Set.Icc lo hi, HasDerivWithinAt t (t' θ) (Set.Icc lo hi) θ) :
    TypeIC q t lo hi ↔ ∀ θ ∈ Set.Icc lo hi, t' θ - θ * q' θ = 0 ∧ -q' θ ≥ 0 := by
  constructor
  · intro h θ hθ
    have hu := uniqueDiffOn_Icc hlt θ hθ
    have h1 := equation_2_135 h hθ (hq θ hθ).continuousWithinAt
    have h2 := (ht θ hθ).sub ((hasDerivWithinAt_id θ _).mul (hq θ hθ))
    have h3 := hu.eq_deriv _ h2 h1
    simp only [id] at h3
    have h4 := (hq θ hθ).derivWithin hu
    have h5 := (equation_2_126 h).2.derivWithin_nonpos (x := θ)
    rw [h4] at h5
    exact ⟨by linarith, by linarith⟩
  · intro h θ hθ θ' hθ'
    have hd : ∀ x ∈ Set.Icc lo hi, HasDerivWithinAt (fun x => t x - θ * q x) ((x - θ) * q' x)
        (Set.Icc lo hi) x := fun x hx => by
      have e : t' x - θ * q' x = (x - θ) * q' x := by linarith [(h x hx).1]
      rw [← e]; exact (ht x hx).sub ((hq x hx).const_mul θ)
    have key : ∀ a b, a ∈ Set.Icc lo hi → b ∈ Set.Icc lo hi →
        ContinuousOn (fun x => t x - θ * q x) (Set.Icc a b) ∧ ∀ x ∈ interior (Set.Icc a b),
          HasDerivWithinAt (fun x => t x - θ * q x) ((x - θ) * q' x) (interior (Set.Icc a b)) x :=
      fun a b ha hb => by
        have hs : Set.Icc a b ⊆ Set.Icc lo hi := Set.Icc_subset_Icc ha.1 hb.2
        exact ⟨fun x hx => ((hd x (hs hx)).continuousWithinAt).mono hs,
          fun x hx => (hd x (hs (interior_subset hx))).mono (interior_subset.trans hs)⟩
    rcases le_total θ' θ with hle | hle
    · obtain ⟨c1, c2⟩ := key θ' θ hθ' hθ
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ' θ) c1 c2 (fun x hx => ?_)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hx' := interior_subset hx
      have := (h x ⟨hθ'.1.trans hx'.1, hx'.2.trans hθ.2⟩).2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx'.2]) (by linarith)
    · obtain ⟨c1, c2⟩ := key θ θ' hθ hθ'
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc θ θ') c1 c2 (fun x hx => ?_)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hx' := interior_subset hx
      have := (h x ⟨hθ.1.trans hx'.1, hx'.2.trans hθ'.2⟩).2
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx'.1]) (by linarith)

/-- **(2.129)-(2.131)** (Laffont-Martimort, p. 86). Where (2.128) holds and `q`, `t` are twice
differentiable, `t''(θ) - θ q''(θ) = q'(θ)`; so the local second-order condition (2.130) is
`-q'(θ) ≥ 0`. -/
theorem equation_2_130 {q' t' : ℝ → ℝ} {q'' t'' lo hi θ : ℝ} (hlt : lo < hi)
    (hθ : θ ∈ Set.Icc lo hi) (hfoc : ∀ x ∈ Set.Icc lo hi, t' x - x * q' x = 0)
    (hq : HasDerivWithinAt q' q'' (Set.Icc lo hi) θ)
    (ht : HasDerivWithinAt t' t'' (Set.Icc lo hi) θ) :
    t'' - θ * q'' = q' θ ∧ (t'' - θ * q'' ≤ 0 ↔ -q' θ ≥ 0) := by
  have h1 := (hasDerivWithinAt_id θ (Set.Icc lo hi)).mul hq
  have h2 : HasDerivWithinAt t' (1 * q' θ + id θ * q'') (Set.Icc lo hi) θ :=
    h1.congr (fun x hx => by simp only [Pi.mul_apply, id]; linarith [hfoc x hx])
      (by simp only [Pi.mul_apply, id]; linarith [hfoc θ hθ])
  have h3 := (uniqueDiffOn_Icc hlt θ hθ).eq_deriv _ ht h2
  simp only [id] at h3
  have e : t'' - θ * q'' = q' θ := by rw [h3]; ring
  exact ⟨e, by rw [e]; constructor <;> intro h <;> linarith⟩

/-- When output is strictly decreasing, every incentive constraint is strict. -/
theorem typeIC_strict {q t : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi)
    (hq : StrictAntiOn q (Set.Icc lo hi)) {θ θ' : ℝ} (hθ : θ ∈ Set.Icc lo hi)
    (hθ' : θ' ∈ Set.Icc lo hi) (hne : θ' ≠ θ) : t θ' - θ * q θ' < t θ - θ * q θ := by
  have hm : (θ + θ') / 2 ∈ Set.Icc lo hi :=
    ⟨by linarith [hθ.1, hθ'.1], by linarith [hθ.2, hθ'.2]⟩
  have h1 := h θ hθ _ hm
  have h2 := h _ hm θ' hθ'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h3 := hq hθ' hm (by linarith)
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h3)]
  · have h3 := hq hm hθ' (by linarith)
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h3)]

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The optimal contract with a continuum of types

Laffont and Martimort, Appendix 2.1, second part (pp. 87-89), (2.136)-(2.149). The type has a
density `f > 0` on `[θ̲, θ̄]` (`TypeDensity`, from `MWGMechanismDesign`), `F` is its distribution
function.

* `ScreenFeasible`, `screenPayoff`: the principal's problem over **all** mechanisms with
  nonnegative outputs, incentive constraints and participation constraints. Nothing about
  differentiability, continuity or integrability is assumed: all integrals exist automatically.
* `equation_2_142`: the payoff of any incentive compatible mechanism as expected virtual surplus.
* `virtualCost`: `θ + F(θ)/f(θ)`; `MonotoneHazard`: `F/f` is nondecreasing.
* `claim_2_continuum_optimal_iff`: the solution of (2.143) with the rents (2.144) is optimal, and a
  feasible mechanism is optimal iff its output agrees with it almost everywhere and the rent of the
  least efficient type is zero. `claim_2_continuum_unique`: then the rents agree at every type, and
  the outputs at every interior continuity point.
* `equation_2_143`, `claim_2_continuum_distortion`, `equation_2_144`, `claim_2_cutoff`,
  `claim_2_cutoff_inada`, `equation_2_145_149`.
* `uniform_continuum`: types uniform on `[1, 2]` and `S(q) = 2√q` give `qSB(θ) = 1/(2θ - 1)²`.
-/

namespace Incentives.RentExtraction

open MeasureTheory

/-- The virtual marginal cost `θ + F(θ)/f(θ)` of (2.143). -/
noncomputable def virtualCost (D : MWG.MechanismDesign.TypeDensity) (θ : ℝ) : ℝ :=
  θ + D.cdf θ / D.dens θ

/-- The monotone hazard rate property (Laffont-Martimort, p. 87): `F/f` is nondecreasing on the type
set. -/
def MonotoneHazard (D : MWG.MechanismDesign.TypeDensity) : Prop :=
  MonotoneOn (fun θ => D.cdf θ / D.dens θ) (Set.Icc D.lo D.hi)

/-- **(2.136)-(2.138)** (Laffont-Martimort, p. 87) in primitive form: nonnegative outputs, all
incentive constraints (2.123), all participation constraints. A mechanism is a pair `(q, t)`. -/
def ScreenFeasible (D : MWG.MechanismDesign.TypeDensity) (m : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ m.1 θ) ∧ TypeIC m.1 m.2 D.lo D.hi ∧
    ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ m.2 θ - θ * m.1 θ

/-- The principal's expected payoff `∫ (S(q(θ)) - t(θ)) f(θ) dθ`. -/
noncomputable def screenPayoff (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity)
    (m : (ℝ → ℝ) × (ℝ → ℝ)) : ℝ := ∫ θ in D.lo..D.hi, (S (m.1 θ) - m.2 θ) * D.dens θ

/-- The second-best output `qSB(θ)`: the maximiser of the virtual surplus
`S(q) - (θ + F(θ)/f(θ)) q` over `q ≥ 0`. -/
noncomputable def sbOutput (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) (θ : ℝ) : ℝ :=
  output S (virtualCost D θ)

/-- The second-best mechanism: `qSB` with the transfers (2.150) that leave no rent to `θ̄`. -/
noncomputable def sbMechanism (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) :
    (ℝ → ℝ) × (ℝ → ℝ) := (sbOutput S D, rentTransfer (sbOutput S D) D.hi 0)

/-- The distribution function is continuous on the type set. -/
theorem cdf_continuousOn (D : MWG.MechanismDesign.TypeDensity) :
    ContinuousOn D.cdf (Set.Icc D.lo D.hi) := by
  have h := intervalIntegral.continuousOn_primitive_interval' D.intervalIntegrable_dens
    Set.left_mem_uIcc
  rwa [Set.uIcc_of_le D.lo_lt_hi.le] at h

/-- `F(θ) > 0` for every type above the most efficient one. -/
theorem cdf_pos (D : MWG.MechanismDesign.TypeDensity) {θ : ℝ} (hlt : D.lo < θ) (hθ : θ ≤ D.hi) :
    0 < D.cdf θ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on D.integrable_dens.intervalIntegrable
    (fun x hx => D.dens_pos x ⟨hx.1.le, hx.2.le.trans hθ⟩) hlt

/-- `F(θ̲) = 0` and `F(θ̄) = 1`. -/
theorem cdf_ends (D : MWG.MechanismDesign.TypeDensity) : D.cdf D.lo = 0 ∧ D.cdf D.hi = 1 :=
  ⟨intervalIntegral.integral_same, D.integral_dens⟩

/-- The virtual cost is at least the cost; it is equal at `θ̲` and strictly larger elsewhere. -/
theorem virtualCost_facts (D : MWG.MechanismDesign.TypeDensity) : virtualCost D D.lo = D.lo ∧
    (∀ θ ∈ Set.Icc D.lo D.hi, θ ≤ virtualCost D θ) ∧
      ∀ θ, D.lo < θ → θ ≤ D.hi → θ < virtualCost D θ := by
  have h : ∀ θ, D.lo < θ → θ ≤ D.hi → θ < virtualCost D θ := fun θ h1 h2 => by
    have := div_pos (cdf_pos D h1 h2) (D.dens_pos θ ⟨h1.le, h2⟩)
    unfold virtualCost; linarith
  have h0 : virtualCost D D.lo = D.lo := by simp [virtualCost, (cdf_ends D).1]
  refine ⟨h0, fun θ hθ => ?_, h⟩
  rcases hθ.1.lt_or_eq with hlt | heq
  · exact (h θ hlt hθ.2).le
  · rw [← heq, h0]

/-- Under the monotone hazard rate property the virtual cost is strictly increasing. -/
theorem MonotoneHazard.virtualCost_strictMono {D : MWG.MechanismDesign.TypeDensity}
    (h : MonotoneHazard D) : StrictMonoOn (virtualCost D) (Set.Icc D.lo D.hi) :=
  fun _ hx _ hy hxy => add_lt_add_of_lt_of_le hxy (h hx hy hxy.le)

/-- A nonincreasing function times the density is integrable. -/
theorem antitone_mul_dens (D : MWG.MechanismDesign.TypeDensity) {g : ℝ → ℝ}
    (hg : AntitoneOn g (Set.Icc D.lo D.hi)) :
    IntervalIntegrable (fun θ => g θ * D.dens θ) volume D.lo D.hi := by
  have hle := D.lo_lt_hi.le
  have hgi : IntervalIntegrable g volume D.lo D.hi := by
    apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hle]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hgi ⊢
  refine Integrable.bdd_mul (c := |g D.lo| + |g D.hi|) D.integrable_dens.integrableOn
    hgi.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun x hx => ?_))
  have hx' := Set.Ioc_subset_Icc_self hx
  have h1 := hg ⟨le_rfl, hle⟩ hx' hx'.1
  have h2 := hg hx' ⟨hle, le_rfl⟩ hx'.2
  rw [Real.norm_eq_abs]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (g D.hi), abs_nonneg (g D.lo)]
  · linarith [le_abs_self (g D.lo), abs_nonneg (g D.hi)]

/-- The integration by parts of p. 87 in Fubini form:
`∫ (∫_θ^θ̄ q) f(θ) dθ = ∫ q(θ) F(θ) dθ`. No continuity is needed. -/
theorem integral_rent_eq (D : MWG.MechanismDesign.TypeDensity) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume D.lo D.hi) :
    ∫ θ in D.lo..D.hi, (∫ s in θ..D.hi, q s) * D.dens θ = ∫ θ in D.lo..D.hi, q θ * D.cdf θ := by
  have hle := D.lo_lt_hi.le
  have hcF : IntervalIntegrable (fun θ => q θ * D.cdf θ) volume D.lo D.hi := by
    have := hq.continuousOn_mul (g := D.cdf) (by rw [Set.uIcc_of_le hle]; exact cdf_continuousOn D)
    simpa only [mul_comm] using this
  have hprim : IntervalIntegrable (fun θ => (∫ s in D.lo..θ, q s) * D.dens θ) volume D.lo D.hi :=
    D.intervalIntegrable_dens.continuousOn_mul
      (intervalIntegral.continuousOn_primitive_interval' hq Set.left_mem_uIcc)
  have h1 := D.integral_integral_eq hq
  have e1 : ∫ θ in D.lo..D.hi, (∫ s in θ..D.hi, q s) * D.dens θ =
      ∫ θ in D.lo..D.hi, ((∫ s in D.lo..D.hi, q s) * D.dens θ -
        (∫ s in D.lo..θ, q s) * D.dens θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hq.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hθ))
      (hq.mono_set (Set.uIcc_subset_uIcc hθ Set.right_mem_uIcc))
    rw [← h2]; ring
  have e2 : ∫ θ in D.lo..D.hi, q θ * (1 - D.cdf θ) =
      ∫ θ in D.lo..D.hi, (q θ - q θ * D.cdf θ) :=
    intervalIntegral.integral_congr fun θ _ => by ring
  rw [e1, intervalIntegral.integral_sub (D.intervalIntegrable_dens.const_mul _) hprim,
    intervalIntegral.integral_const_mul, D.integral_dens, h1, e2,
    intervalIntegral.integral_sub hq hcF]
  ring

/-- The virtual surplus of a nonincreasing nonnegative output schedule is integrable against the
density. -/
theorem virtual_integrable {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    (D : MWG.MechanismDesign.TypeDensity) {q : ℝ → ℝ} (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (h0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ q θ) :
    IntervalIntegrable (fun θ => (S (q θ) - θ * q θ) * D.dens θ) volume D.lo D.hi ∧
      IntervalIntegrable (fun θ => q θ * D.cdf θ) volume D.lo D.hi ∧
      (∀ θ ∈ Set.Icc D.lo D.hi, (S (q θ) - virtualCost D θ * q θ) * D.dens θ =
        (S (q θ) - θ * q θ) * D.dens θ - q θ * D.cdf θ) ∧
      IntervalIntegrable (fun θ => (S (q θ) - virtualCost D θ * q θ) * D.dens θ) volume
        D.lo D.hi := by
  have hle := D.lo_lt_hi.le
  have hSq : AntitoneOn (fun θ => S (q θ)) (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    hS.strictMonoOn.monotoneOn (h0 y hy) (h0 x hx) (hq hx hy hxy)
  have i1 : IntervalIntegrable (fun θ => (S (q θ) - θ * q θ) * D.dens θ) volume D.lo D.hi := by
    refine ((antitone_mul_dens D hSq).sub ((antitone_mul_dens D hq).continuousOn_mul
      (g := fun θ => θ) continuousOn_id)).congr fun θ _ => ?_
    ring
  have i2 : IntervalIntegrable (fun θ => q θ * D.cdf θ) volume D.lo D.hi := by
    have hqi : IntervalIntegrable q volume D.lo D.hi := by
      apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hle]
    have := hqi.continuousOn_mul (g := D.cdf) (by rw [Set.uIcc_of_le hle]; exact cdf_continuousOn D)
    simpa only [mul_comm] using this
  have e : ∀ θ ∈ Set.Icc D.lo D.hi, (S (q θ) - virtualCost D θ * q θ) * D.dens θ =
      (S (q θ) - θ * q θ) * D.dens θ - q θ * D.cdf θ := fun θ hθ => by
    have := (D.dens_pos θ hθ).ne'
    unfold virtualCost; field_simp; ring
  refine ⟨i1, i2, e, (i1.sub i2).congr fun θ hθ => (e θ ?_).symm⟩
  rw [Set.uIoc_of_le hle] at hθ
  exact Set.Ioc_subset_Icc_self hθ

/-- **(2.141), (2.142)** (Laffont-Martimort, p. 87). For every incentive compatible mechanism with
nonnegative outputs the principal's payoff is
`∫ (S(q(θ)) - (θ + F(θ)/f(θ)) q(θ)) f(θ) dθ - U(θ̄)`. -/
theorem equation_2_142 {S S' : ℝ → ℝ} (hS : SurplusFn S S') (D : MWG.MechanismDesign.TypeDensity)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (h0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ m.1 θ)
    (hIC : TypeIC m.1 m.2 D.lo D.hi) :
    screenPayoff S D m = (∫ θ in D.lo..D.hi, (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) -
      (m.2 D.hi - D.hi * m.1 D.hi) := by
  have hle := D.lo_lt_hi.le
  obtain ⟨hq, hU⟩ := typeIC_iff.1 hIC
  obtain ⟨i1, i2, e, -⟩ := virtual_integrable hS D hq h0
  have hqi : IntervalIntegrable m.1 volume D.lo D.hi := by
    apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hle]
  set U0 := m.2 D.hi - D.hi * m.1 D.hi with hU0
  have i3 : IntervalIntegrable (fun θ => (∫ s in θ..D.hi, m.1 s) * D.dens θ) volume D.lo D.hi := by
    refine D.intervalIntegrable_dens.continuousOn_mul ?_
    have := intervalIntegral.continuousOn_primitive_interval' hqi Set.right_mem_uIcc
    refine this.neg.congr fun θ _ => ?_
    exact intervalIntegral.integral_symm _ _
  have e1 : screenPayoff S D m = ∫ θ in D.lo..D.hi, ((S (m.1 θ) - θ * m.1 θ) * D.dens θ -
      (U0 * D.dens θ + (∫ s in θ..D.hi, m.1 s) * D.dens θ)) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hle] at hθ
    have h1 := hU θ hθ
    have h2 : m.2 θ = θ * m.1 θ + (U0 + ∫ s in θ..D.hi, m.1 s) := by linarith
    simp only [h2]; ring
  have e2 : ∫ θ in D.lo..D.hi, (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ =
      ∫ θ in D.lo..D.hi, ((S (m.1 θ) - θ * m.1 θ) * D.dens θ - m.1 θ * D.cdf θ) :=
    intervalIntegral.integral_congr fun θ hθ => e θ (by rwa [Set.uIcc_of_le hle] at hθ)
  rw [e1, e2, intervalIntegral.integral_sub i1 ((D.intervalIntegrable_dens.const_mul U0).add i3),
    intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_add (D.intervalIntegrable_dens.const_mul U0) i3,
    intervalIntegral.integral_const_mul, D.integral_dens, integral_rent_eq D hqi]
  ring

/-- **p. 87** (Laffont-Martimort): under incentive compatibility and nonnegative outputs, all
participation constraints (2.138) reduce to the one of the least efficient type, `U(θ̄) ≥ 0`. -/
theorem equation_2_138 {q t : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi)
    (h0 : ∀ θ ∈ Set.Icc lo hi, 0 ≤ q θ) (hIC : TypeIC q t lo hi) :
    (∀ θ ∈ Set.Icc lo hi, 0 ≤ t θ - θ * q θ) ↔ 0 ≤ t hi - hi * q hi := by
  refine ⟨fun h => h hi ⟨hle, le_rfl⟩, fun h θ hθ => ?_⟩
  rw [(typeIC_iff.1 hIC).2 θ hθ]
  exact add_nonneg h (intervalIntegral.integral_nonneg hθ.2
    fun s hs => h0 s ⟨hθ.1.trans hs.1, hs.2⟩)

/-- `qSB(θ)` maximises the virtual surplus at every type. -/
theorem sbOutput_spec {S S' : ℝ → ℝ} (hS : SurplusFn S S') {D : MWG.MechanismDesign.TypeDensity}
    (hb : ∃ b, 0 < b ∧ S' b < D.lo) {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    OutputMax (fun x => S x - virtualCost D θ * x) (sbOutput S D θ) :=
  hS.output_spec (hb.imp fun _ h =>
    ⟨h.1, h.2.trans_le (hθ.1.trans ((virtualCost_facts D).2.1 θ hθ))⟩)

/-- **p. 87** (Laffont-Martimort). Under the monotone hazard rate property `qSB` is nonincreasing,
and strictly decreasing wherever it is positive: there is no bunching, except on the shut-down
region `qSB = 0`. -/
theorem claim_2_no_bunching {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    AntitoneOn (sbOutput S D) (Set.Icc D.lo D.hi) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi, ∀ θ' ∈ Set.Icc D.lo D.hi, θ < θ' → 0 < sbOutput S D θ →
        sbOutput S D θ' < sbOutput S D θ :=
  ⟨fun _ hx _ hy hxy => hS.output_anti (hM.virtualCost_strictMono.monotoneOn hx hy hxy)
      (sbOutput_spec hS hb hx) (sbOutput_spec hS hb hy),
    fun _ hx _ hy hxy h0 => hS.output_strictAnti (hM.virtualCost_strictMono hx hy hxy)
      (sbOutput_spec hS hb hx) (sbOutput_spec hS hb hy) h0⟩

/-- **Footnote 31** (Laffont-Martimort, p. 87). If the pointwise solution `qSB` is not
nonincreasing, then no transfer schedule makes it incentive compatible, so it is not the solution.
-/
theorem footnote_2_31 {S : ℝ → ℝ} {D : MWG.MechanismDesign.TypeDensity}
    (hM : ¬ AntitoneOn (sbOutput S D) (Set.Icc D.lo D.hi)) (t : ℝ → ℝ) :
    ¬ ScreenFeasible D (sbOutput S D, t) := fun h => hM (equation_2_126 h.2.1).2

/-- The second-best mechanism is feasible under the monotone hazard rate property, and leaves no
rent to the least efficient type. -/
theorem sbMechanism_feasible {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    ScreenFeasible D (sbMechanism S D) ∧
      (sbMechanism S D).2 D.hi - D.hi * (sbMechanism S D).1 D.hi = 0 := by
  have h0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ (sbMechanism S D).1 θ := fun θ hθ =>
    (sbOutput_spec hS hb hθ).1
  have hIC : TypeIC (sbMechanism S D).1 (sbMechanism S D).2 D.lo D.hi :=
    rentTransfer_IC (claim_2_no_bunching hS hb hM).1 0
  have hU : (sbMechanism S D).2 D.hi - D.hi * (sbMechanism S D).1 D.hi = 0 := by
    simp [sbMechanism, rentTransfer]
  exact ⟨⟨h0, hIC, (equation_2_138 D.lo_lt_hi.le h0 hIC).2 hU.ge⟩, hU⟩

/-- **(2.136)-(2.144)** (Laffont-Martimort, pp. 87-88), complete form. Under the monotone hazard
rate property, a mechanism is optimal among **all** mechanisms with nonnegative outputs satisfying
all incentive and participation constraints iff it is one of them, its output equals `qSB(θ)` for
almost every type, and the least efficient type gets no rent. In particular `sbMechanism` is
optimal. -/
theorem claim_2_continuum_optimal_iff {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    IsBest (ScreenFeasible D) (screenPayoff S D) (sbMechanism S D) ∧
    ∀ m, IsBest (ScreenFeasible D) (screenPayoff S D) m ↔ ScreenFeasible D m ∧
      (∀ᵐ θ, θ ∈ Set.Icc D.lo D.hi → m.1 θ = sbOutput S D θ) ∧ m.2 D.hi - D.hi * m.1 D.hi = 0 := by
  have hle := D.lo_lt_hi.le
  obtain ⟨hsF, hsU⟩ := sbMechanism_feasible hS hb hM
  have hanti := (claim_2_no_bunching hS hb hM).1
  have is := (virtual_integrable hS D hanti fun θ hθ => (sbOutput_spec hS hb hθ).1).2.2.2
  have hsV := equation_2_142 hS D hsF.1 hsF.2.1
  rw [hsU, sub_zero] at hsV
  -- the loss from another mechanism
  have key : ∀ m, ScreenFeasible D m → screenPayoff S D (sbMechanism S D) - screenPayoff S D m =
      (∫ θ in D.lo..D.hi, ((S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ -
        (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ)) + (m.2 D.hi - D.hi * m.1 D.hi) ∧
      IntervalIntegrable (fun θ => (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) *
        D.dens θ - (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) volume D.lo D.hi := by
    intro m hm
    have im := (virtual_integrable hS D (equation_2_126 hm.2.1).2 hm.1).2.2.2
    refine ⟨?_, is.sub im⟩
    rw [hsV, equation_2_142 hS D hm.1 hm.2.1, intervalIntegral.integral_sub is im]
    simp only [sbMechanism]; ring
  have hpt : ∀ m, ScreenFeasible D m → ∀ θ ∈ Set.Icc D.lo D.hi,
      0 ≤ (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ -
        (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ := fun m hm θ hθ => by
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 ((sbOutput_spec hS hb hθ).2 _ (hm.1 θ hθ))) (D.dens_nonneg θ)
  have hhi : D.hi ∈ Set.Icc D.lo D.hi := ⟨hle, le_rfl⟩
  have hopt : IsBest (ScreenFeasible D) (screenPayoff S D) (sbMechanism S D) := by
    refine ⟨hsF, fun m hm => ?_⟩
    have h1 := (key m hm).1
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hle (hpt m hm)
    have h3 := hm.2.2 D.hi hhi
    linarith
  refine ⟨hopt, fun m => ⟨fun h => ?_, fun ⟨hm, hae, hU⟩ => ?_⟩⟩
  · have hm := h.1
    obtain ⟨h1, him⟩ := key m hm
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hle (hpt m hm)
    have h3 := hm.2.2 D.hi hhi
    have h4 := h.2 _ hsF
    have h5 : ∫ θ in D.lo..D.hi, ((S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) *
        D.dens θ - (S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) = 0 := by linarith
    refine ⟨hm, ?_, by linarith⟩
    rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle ((ae_restrict_iff'
      measurableSet_Ioc).2 (Filter.Eventually.of_forall fun θ hθ =>
        hpt m hm θ (Set.Ioc_subset_Icc_self hθ))) him, Filter.EventuallyEq,
      ae_restrict_iff' measurableSet_Ioc] at h5
    have hne : ∀ᵐ θ : ℝ, θ ≠ D.lo := by
      rw [ae_iff]; simp
    filter_upwards [h5, hne] with θ h6 h7 hθ
    have h8 := h6 ⟨lt_of_le_of_ne hθ.1 (Ne.symm h7), hθ.2⟩
    rw [← sub_mul] at h8
    have h9 := (mul_eq_zero.1 h8).resolve_right (D.dens_pos θ hθ).ne'
    by_contra hc
    exact (sub_pos.2 ((hS.net _).max_strict (sbOutput_spec hS hb hθ) (hm.1 θ hθ) hc)).ne' h9
  · have h1 := (key m hm).1
    rw [hU, add_zero, intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_] at h1
    · rw [intervalIntegral.integral_zero] at h1
      exact ⟨hm, fun m' hm' => (hopt.2 m' hm').trans (sub_eq_zero.1 h1).le⟩
    · filter_upwards [hae] with θ hθ hmem
      rw [Set.uIoc_of_le hle] at hmem
      rw [hθ (Set.Ioc_subset_Icc_self hmem), sub_self]

/-- Uniqueness at every type: in any optimal mechanism every type gets the rent (2.144), and at
every interior type where `qSB` is continuous the output is `qSB(θ)`. -/
theorem claim_2_continuum_unique {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) :
    (∀ θ ∈ Set.Icc D.lo D.hi, m.2 θ - θ * m.1 θ = ∫ s in θ..D.hi, sbOutput S D s) ∧
      ∀ θ ∈ Set.Ioo D.lo D.hi, ContinuousAt (sbOutput S D) θ → m.1 θ = sbOutput S D θ := by
  obtain ⟨hF, hae, hU⟩ := ((claim_2_continuum_optimal_iff hS hb hM).2 m).1 hm
  obtain ⟨hq, hR⟩ := typeIC_iff.1 hF.2.1
  constructor
  · intro θ hθ
    rw [hR θ hθ, hU, zero_add]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with x hx hmem
    rw [Set.uIoc_of_le hθ.2] at hmem
    exact hx ⟨hθ.1.trans hmem.1.le, hmem.2⟩
  · intro θ hθ hc
    have hd : Dense {x | x ∈ Set.Icc D.lo D.hi → m.1 x = sbOutput S D x} :=
      Measure.dense_of_ae hae
    have hθ' := Set.Ioo_subset_Icc_self hθ
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hc ε hε
      obtain ⟨x, hx, hx1, hx2⟩ := hd.exists_between
        (show max D.lo (θ - δ) < θ from max_lt hθ.1 (by linarith))
      have hxI : x ∈ Set.Icc D.lo D.hi := ⟨(le_max_left _ _).trans hx1.le, hx2.le.trans hθ.2.le⟩
      have h2 := h1 (x := x) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [(le_max_right D.lo (θ - δ)).trans_lt hx1])
      rw [Real.dist_eq] at h2
      have h3 := hq hxI hθ' hx2.le
      rw [hx hxI] at h3
      linarith [(abs_lt.1 h2).2]
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hc ε hε
      obtain ⟨x, hx, hx1, hx2⟩ := hd.exists_between
        (show θ < min D.hi (θ + δ) from lt_min hθ.2 (by linarith))
      have hxI : x ∈ Set.Icc D.lo D.hi := ⟨hθ.1.le.trans hx1.le, hx2.le.trans (min_le_left _ _)⟩
      have h2 := h1 (x := x) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx2.trans_le (min_le_right D.hi (θ + δ))])
      rw [Real.dist_eq] at h2
      have h3 := hq hθ' hxI hx1.le
      rw [hx hxI] at h3
      linarith [(abs_lt.1 h2).1]

/-- If the density is continuous on the type set, `qSB` is continuous there. -/
theorem sbOutput_continuousOn {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    (hc : ContinuousOn D.dens (Set.Icc D.lo D.hi)) :
    ContinuousOn (sbOutput S D) (Set.Icc D.lo D.hi) := fun θ hθ => by
  have h1 : ContinuousOn (virtualCost D) (Set.Icc D.lo D.hi) :=
    continuousOn_id.add ((cdf_continuousOn D).div hc fun x hx => (D.dens_pos x hx).ne')
  refine hS.output_tendsto (h1 θ hθ) ?_ (sbOutput_spec hS hb hθ)
  filter_upwards [self_mem_nhdsWithin] with x hx using sbOutput_spec hS hb hx

/-- **(2.143)** (Laffont-Martimort, p. 87). A positive output is the second-best output of type `θ`
iff `S'(q) = θ + F(θ)/f(θ)`; under the Inada condition all second-best outputs are positive. -/
theorem equation_2_143 {S S' : ℝ → ℝ} (hS : SurplusFn S S') {D : MWG.MechanismDesign.TypeDensity}
    (hb : ∃ b, 0 < b ∧ S' b < D.lo) {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    (∀ q, 0 < q → (q = sbOutput S D θ ↔ S' q = θ + D.cdf θ / D.dens θ)) ∧
      (Inada S' → 0 < sbOutput S D θ) := by
  have h := sbOutput_spec hS hb hθ
  refine ⟨fun q hq => ⟨?_, fun hd => (hS.output_eq_of_foc hq hd).symm⟩,
    fun hI => (hS.output_pos_iff h).2 (hI.exists_gt _)⟩
  rintro rfl
  exact (hS.output_iff_foc hq).1 h

/-- **p. 88** (Laffont-Martimort). No distortion for the most efficient type, and a strict downward
distortion for every other type whose first-best output is positive. -/
theorem claim_2_continuum_distortion {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) :
    sbOutput S D D.lo = output S D.lo ∧ ∀ θ, D.lo < θ → θ ≤ D.hi → 0 < output S θ →
      sbOutput S D θ < output S θ := by
  refine ⟨by rw [sbOutput, (virtualCost_facts D).1], fun θ h1 h2 h0 => ?_⟩
  exact hS.output_strictAnti ((virtualCost_facts D).2.2 θ h1 h2)
    (hS.output_spec (hb.imp fun _ h => ⟨h.1, h.2.trans h1⟩)) (sbOutput_spec hS hb ⟨h1.le, h2⟩) h0

/-- **(2.144)** (Laffont-Martimort, p. 88). The rent of type `θ` in the optimal mechanism is
`∫_θ^θ̄ qSB`. It is positive iff some less efficient type produces a positive amount; under the
Inada condition it is positive for every type except `θ̄`. -/
theorem equation_2_144 {S S' : ℝ → ℝ} (hS : SurplusFn S S') {D : MWG.MechanismDesign.TypeDensity}
    (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) {θ : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) :
    (sbMechanism S D).2 θ - θ * (sbMechanism S D).1 θ = ∫ s in θ..D.hi, sbOutput S D s ∧
      (0 < ∫ s in θ..D.hi, sbOutput S D s ↔ ∃ x, θ < x ∧ x ≤ D.hi ∧ 0 < sbOutput S D x) ∧
      (Inada S' → (0 < ∫ s in θ..D.hi, sbOutput S D s ↔ θ < D.hi)) := by
  have hanti := (claim_2_no_bunching hS hb hM).1
  have h2 : 0 < ∫ s in θ..D.hi, sbOutput S D s ↔ ∃ x, θ < x ∧ x ≤ D.hi ∧ 0 < sbOutput S D x := by
    constructor
    · intro h
      by_contra hc
      push Not at hc
      refine h.ne' ?_
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Filter.Eventually.of_forall fun x hx => ?_), intervalIntegral.integral_zero]
      rw [Set.uIoc_of_le hθ.2] at hx
      exact le_antisymm (hc x hx.1 hx.2) (sbOutput_spec hS hb ⟨hθ.1.trans hx.1.le, hx.2⟩).1
    · rintro ⟨x, hx1, hx2, hx⟩
      have hxI : x ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hx1.le, hx2⟩
      have hhi : D.hi ∈ Set.Icc D.lo D.hi := ⟨D.lo_lt_hi.le, le_rfl⟩
      have i1 : IntervalIntegrable (sbOutput S D) volume θ x :=
        (hanti.mono (Set.uIcc_subset_Icc hθ hxI)).intervalIntegrable
      have i2 : IntervalIntegrable (sbOutput S D) volume x D.hi :=
        (hanti.mono (Set.uIcc_subset_Icc hxI hhi)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      refine add_pos_of_pos_of_nonneg (intervalIntegral.intervalIntegral_pos_of_pos_on i1
        (fun y hy => ?_) hx1) (intervalIntegral.integral_nonneg hx2 fun y hy =>
          (sbOutput_spec hS hb ⟨hxI.1.trans hy.1, hy.2⟩).1)
      exact hx.trans_le (hanti ⟨hθ.1.trans hy.1.le, hy.2.le.trans hx2⟩ hxI hy.2.le)
  refine ⟨by simp only [sbMechanism, rentTransfer]; ring, h2, fun hI => ?_⟩
  rw [h2]
  exact ⟨fun ⟨x, h1, h3, _⟩ => h1.trans_le h3, fun h =>
    ⟨D.hi, h, le_rfl, (equation_2_143 hS hb ⟨D.lo_lt_hi.le, le_rfl⟩).2 hI⟩⟩

/-- The virtual surplus `S(qSB) - (θ + F/f) qSB` of type `θ` at the second best is nonnegative, and
it is zero iff `qSB(θ) = 0`. -/
theorem virtual_surplus_zero_iff {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) {θ : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) :
    0 ≤ S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ ∧
      (S (sbOutput S D θ) = (θ + D.cdf θ / D.dens θ) * sbOutput S D θ ↔ sbOutput S D θ = 0) := by
  have h := sbOutput_spec hS hb hθ
  have h0 := h.2 0 le_rfl
  beta_reduce at h0
  rw [hS.zero, mul_zero, sub_zero] at h0
  refine ⟨h0, fun he => ?_, fun he => by rw [he, hS.zero, mul_zero]⟩
  by_contra hne
  have h1 := (hS.net (virtualCost D θ)).max_strict h le_rfl (Ne.symm hne)
  beta_reduce at h1
  rw [hS.zero, mul_zero, sub_zero, he] at h1
  unfold virtualCost at h1
  linarith

/-- The objective of p. 88 for the cut-off type: expected virtual surplus when only the types in
`[θ̲, x]` are served. -/
noncomputable def cutoffValue (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) (x : ℝ) : ℝ :=
  ∫ θ in D.lo..x, (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ

/-- **p. 88** (Laffont-Martimort), shut-down of types, corrected. (i) The types with `qSB = 0` form
an interval `[θ*, θ̄]`. (ii) A cut-off `x` maximises the expected virtual surplus iff `qSB = 0` for
all types above `x`; so serving everybody, `x = θ̄`, is always optimal. (iii) At a type with
`qSB > 0` the virtual surplus is strictly positive, so the "interior" condition
`S(qSB(θ*)) = (θ* + F(θ*)/f(θ*)) qSB(θ*)` holds only where `qSB(θ*) = 0`
(`virtual_surplus_zero_iff`). -/
theorem claim_2_cutoff {S S' : ℝ → ℝ} (hS : SurplusFn S S') {D : MWG.MechanismDesign.TypeDensity}
    (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    (∀ θ ∈ Set.Icc D.lo D.hi, ∀ θ' ∈ Set.Icc D.lo D.hi, θ ≤ θ' → sbOutput S D θ = 0 →
      sbOutput S D θ' = 0) ∧
    ∀ x ∈ Set.Icc D.lo D.hi, (∀ y ∈ Set.Icc D.lo D.hi, cutoffValue S D y ≤ cutoffValue S D x) ↔
      ∀ θ ∈ Set.Icc D.lo D.hi, x < θ → sbOutput S D θ = 0 := by
  have hanti := (claim_2_no_bunching hS hb hM).1
  have hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ sbOutput S D θ := fun θ hθ => (sbOutput_spec hS hb hθ).1
  have hint := (virtual_integrable hS D hanti hq0).2.2.2
  have hsub : ∀ a ∈ Set.Icc D.lo D.hi, ∀ b ∈ Set.Icc D.lo D.hi, IntervalIntegrable
      (fun θ => (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ) volume a b :=
    fun a ha b hb' => hint.mono_set (by
      rw [Set.uIcc_of_le D.lo_lt_hi.le]; exact Set.uIcc_subset_Icc ha hb')
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  have hnn : ∀ θ ∈ Set.Icc D.lo D.hi,
      0 ≤ (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ := fun θ hθ =>
    mul_nonneg (virtual_surplus_zero_iff hS hb hθ).1 (D.dens_nonneg θ)
  have hdiff : ∀ a ∈ Set.Icc D.lo D.hi, ∀ b ∈ Set.Icc D.lo D.hi,
      cutoffValue S D b = cutoffValue S D a + ∫ θ in a..b,
        (S (sbOutput S D θ) - virtualCost D θ * sbOutput S D θ) * D.dens θ := fun a ha b hb' =>
    (intervalIntegral.integral_add_adjacent_intervals (hsub _ hlo a ha) (hsub a ha b hb')).symm
  refine ⟨fun θ hθ θ' hθ' hle h0 => le_antisymm (h0 ▸ hanti hθ hθ' hle) (hq0 θ' hθ'),
    fun x hx => ⟨fun h θ hθ hlt => ?_, fun h y hy => ?_⟩⟩
  · by_contra hne
    have hpos := lt_of_le_of_ne (hq0 θ hθ) (Ne.symm hne)
    have h1 := h θ hθ
    rw [hdiff x hx θ hθ] at h1
    have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on (hsub x hx θ hθ) (fun y hy => by
      have hyI : y ∈ Set.Icc D.lo D.hi := ⟨hx.1.trans hy.1.le, hy.2.le.trans hθ.2⟩
      obtain ⟨a1, a2⟩ := virtual_surplus_zero_iff hS hb hyI
      refine mul_pos (lt_of_le_of_ne a1 fun he => ?_) (D.dens_pos y hyI)
      have a3 := a2.1 (sub_eq_zero.1 he.symm)
      have a4 := hanti hyI hθ hy.2.le
      linarith) hlt
    linarith
  · rcases le_total y x with hle | hle
    · rw [hdiff y hy x hx]
      have := intervalIntegral.integral_nonneg (μ := volume) hle
        fun θ hθ => hnn θ ⟨hy.1.trans hθ.1, hθ.2.trans hx.2⟩
      linarith
    · rw [hdiff x hx y hy, intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Filter.Eventually.of_forall fun θ hθ => ?_), intervalIntegral.integral_zero, add_zero]
      rw [Set.uIoc_of_le hle] at hθ
      rw [h θ ⟨hx.1.trans hθ.1.le, hθ.2.trans hy.2⟩ hθ.1, hS.zero, mul_zero, sub_zero, zero_mul]

/-- **p. 88** (Laffont-Martimort): the Inada condition ensures `θ* = θ̄`. The only optimal cut-off
is `θ̄` as soon as `S'` exceeds the virtual cost `θ̄ + 1/f(θ̄)` of the least efficient type
somewhere, which the Inada condition implies. -/
theorem claim_2_cutoff_inada {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D) :
    (Inada S' → ∃ a, 0 < a ∧ D.hi + 1 / D.dens D.hi < S' a) ∧
    ((∃ a, 0 < a ∧ D.hi + 1 / D.dens D.hi < S' a) → ∀ x ∈ Set.Icc D.lo D.hi,
      (∀ y ∈ Set.Icc D.lo D.hi, cutoffValue S D y ≤ cutoffValue S D x) ↔ x = D.hi) := by
  have hhi : D.hi ∈ Set.Icc D.lo D.hi := ⟨D.lo_lt_hi.le, le_rfl⟩
  refine ⟨fun hI => hI.exists_gt _, fun ha x hx => ?_⟩
  have hv : virtualCost D D.hi = D.hi + 1 / D.dens D.hi := by rw [virtualCost, (cdf_ends D).2]
  rw [← hv] at ha
  have hpos := (hS.output_pos_iff (sbOutput_spec hS hb hhi)).2 ha
  rw [(claim_2_cutoff hS hb hM).2 x hx]
  constructor
  · intro h
    by_contra hne
    exact hpos.ne' (h D.hi hhi (lt_of_le_of_ne hx.2 hne))
  · rintro rfl θ hθ hlt
    exact absurd hθ.2 (not_le.2 hlt)

/-- **(2.145)-(2.149)** (Laffont-Martimort, pp. 88-89), the derivation by the Pontryagin principle.
The Hamiltonian is `H(q, U, θ) = (S(q) - θ q - U) f(θ) - μ q`. A co-state variable with
`μ' = -∂H/∂U = f` and the transversality condition `μ(θ̲) = 0` is `F`; and an output maximises the
Hamiltonian iff it maximises the virtual surplus, which gives (2.143) again. -/
theorem equation_2_145_149 {S : ℝ → ℝ} {D : MWG.MechanismDesign.TypeDensity} {μ : ℝ → ℝ}
    (hc : ContinuousOn μ (Set.Icc D.lo D.hi))
    (hμ : ∀ θ ∈ Set.Ioo D.lo D.hi, HasDerivAt μ (D.dens θ) θ) (h0 : μ D.lo = 0) :
    ∀ θ ∈ Set.Icc D.lo D.hi, μ θ = D.cdf θ ∧
      (∀ U q : ℝ, HasDerivAt (fun U => (S q - θ * q - U) * D.dens θ - μ θ * q) (-D.dens θ) U) ∧
      ∀ U q : ℝ, OutputMax (fun q => (S q - θ * q - U) * D.dens θ - μ θ * q) q ↔
        OutputMax (fun q => S q - (θ + μ θ / D.dens θ) * q) q := by
  intro θ hθ
  have hd := D.dens_pos θ hθ
  refine ⟨?_, fun U q => ?_, fun U q => and_congr_right fun _ => forall₂_congr fun x _ => ?_⟩
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
      (hc.mono (Set.Icc_subset_Icc le_rfl hθ.2))
      (fun x hx => hμ x ⟨hx.1, hx.2.trans_le hθ.2⟩) D.integrable_dens.intervalIntegrable
    rw [h0, sub_zero] at this
    exact this.symm
  · have h1 := (((hasDerivAt_id U).const_sub (S q - θ * q)).mul_const (D.dens θ)).sub_const
      (μ θ * q)
    simpa using h1
  · have e : ∀ x, (S x - θ * x - U) * D.dens θ - μ θ * x =
        D.dens θ * (S x - (θ + μ θ / D.dens θ) * x) - U * D.dens θ := fun x => by
      field_simp; ring
    simp only [e, sub_le_sub_iff_right, mul_le_mul_iff_right₀ hd]

/-- **A concrete instance of Appendix 2.1**: `S(q) = 2√q` and types uniform on `[1, 2]`. The
monotone hazard rate property holds, `θ + F(θ)/f(θ) = 2θ - 1`, `qSB(θ) = 1/(2θ - 1)²` against the
first best `1/θ²`, and all hypotheses of the appendix are satisfied. -/
theorem uniform_continuum :
    let D := MWG.MechanismDesign.uniformDensity 1 2 one_lt_two
    MonotoneHazard D ∧ (∃ b : ℝ, 0 < b ∧ 1 / √b < D.lo) ∧
      ∀ θ ∈ Set.Icc (1 : ℝ) 2, virtualCost D θ = 2 * θ - 1 ∧
        sbOutput (fun q => 2 * √q) D θ = 1 / (2 * θ - 1) ^ 2 ∧
        output (fun q => 2 * √q) θ = 1 / θ ^ 2 := by
  intro D
  have hdens : ∀ θ ∈ Set.Icc (1 : ℝ) 2, D.dens θ = 1 := fun θ hθ => by
    change (Set.Icc (1 : ℝ) 2).indicator (fun _ => ((2 : ℝ) - 1)⁻¹) θ = 1
    rw [Set.indicator_of_mem hθ]; norm_num
  have hcdf : ∀ θ ∈ Set.Icc (1 : ℝ) 2, D.cdf θ = θ - 1 := fun θ hθ => by
    change ∫ s in (1 : ℝ)..θ, D.dens s = θ - 1
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le hθ.1] at hs; exact hdens s ⟨hs.1, hs.2.trans hθ.2⟩]
    simp
  refine ⟨fun x hx y hy hxy => ?_, ⟨4, by norm_num, ?_⟩, fun θ hθ => ?_⟩
  · have hx' : x ∈ Set.Icc (1 : ℝ) 2 := hx
    have hy' : y ∈ Set.Icc (1 : ℝ) 2 := hy
    simp only [hdens x hx', hdens y hy', hcdf x hx', hcdf y hy']
    linarith
  · change 1 / √(4 : ℝ) < 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · have hv : virtualCost D θ = 2 * θ - 1 := by
      rw [virtualCost, hdens θ hθ, hcdf θ hθ]; ring
    have h1 : 0 < 2 * θ - 1 := by linarith [hθ.1]
    have h2 : 0 < θ := by linarith [hθ.1]
    refine ⟨hv, ?_, ?_⟩
    · rw [sbOutput, hv]
      exact sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output h1).1 (sqrtSurplus_output h1).2
    · exact sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output h2).1 (sqrtSurplus_output h2).2

end Incentives.RentExtraction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Implementation by a nonlinear tariff

Laffont and Martimort, Appendix 2.1, last part (p. 89), (2.150), (2.151), and footnote 32. An
incentive compatible mechanism `(q, t)` with a continuum of types is replaced by a tariff `T(q)`,
from which the agent chooses an output.

`ψ` is a right inverse of the output schedule: `ψ(x)` is a type in `[lo, hi]` with `q(ψ(x)) = x`,
for every output `x` that some type produces. If `q` is strictly decreasing it is the inverse
function `θSB(q)` of the book.

* `equation_2_150_151`: the tariff (2.151) pays every type the transfer of the mechanism, also when
  `q` has flats, and every type finds his own output optimal among the outputs offered.
* `claim_2_tariff_choice`: the choice is unique when `q` is strictly decreasing.
* `claim_2_tariff_deriv`: `T'(q) = ψ(q)`, the marginal cost of the type that chooses `q`.
* `footnote_2_32`: a tariff is not differentiable at an output chosen by two types.
* `claim_2_tariff_secondBest`, `uniform_tariff`: the optimal mechanism, and a closed form.
-/

namespace Incentives.RentExtraction

/-- **(2.150), (2.151)** (Laffont-Martimort, p. 89). Let `(q, t)` be incentive compatible with
`U(hi) = 0`, let `ψ` be a right inverse of `q`, and let `T(x) = ∫_ψ(x)^hi q(τ) dτ + ψ(x) x`. Then
`T(q(θ)) = t(θ)` for every type, and `q(θ)` maximises `T(x) - θ x` over all outputs `x` offered. -/
theorem equation_2_150_151 {q t ψ : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi)
    (hU : t hi - hi * q hi = 0)
    (hψ : ∀ x ∈ q '' Set.Icc lo hi, ψ x ∈ Set.Icc lo hi ∧ q (ψ x) = x) :
    let T := fun x => (∫ s in ψ x..hi, q s) + ψ x * x
    (∀ θ ∈ Set.Icc lo hi, T (q θ) = t θ) ∧
      ∀ θ ∈ Set.Icc lo hi, ∀ x ∈ q '' Set.Icc lo hi, T x - θ * x ≤ T (q θ) - θ * q θ := by
  intro T
  have hT : ∀ x ∈ q '' Set.Icc lo hi, T x = t (ψ x) := fun x hx => by
    obtain ⟨h1, h2⟩ := hψ x hx
    have h3 := (typeIC_iff.1 h).2 _ h1
    rw [hU, zero_add, h2] at h3
    simp only [T]; linarith
  have hTq : ∀ θ ∈ Set.Icc lo hi, T (q θ) = t θ := fun θ hθ => by
    obtain ⟨h1, h2⟩ := hψ _ (Set.mem_image_of_mem q hθ)
    rw [hT _ (Set.mem_image_of_mem q hθ)]
    have a1 := h θ hθ _ h1
    have a2 := h _ h1 θ hθ
    rw [h2] at a1 a2
    linarith
  refine ⟨hTq, fun θ hθ x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hψ x hx
  have a1 := h θ hθ _ h1
  rw [h2] at a1
  rw [hTq θ hθ, hT x hx]
  exact a1

/-- **p. 89** (Laffont-Martimort): "the agent confronted with this nonlinear transfer chooses the
same allocation". When `q` is strictly decreasing, `q(θ)` is the only best choice of type `θ`, for
any tariff `T` that pays the transfers of the mechanism. -/
theorem claim_2_tariff_choice {q t T : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi)
    (hq : StrictAntiOn q (Set.Icc lo hi)) (hT : ∀ θ ∈ Set.Icc lo hi, T (q θ) = t θ) {θ x : ℝ}
    (hθ : θ ∈ Set.Icc lo hi) (hx : x ∈ q '' Set.Icc lo hi) (hne : x ≠ q θ) :
    T x - θ * x < T (q θ) - θ * q θ := by
  obtain ⟨θ', hθ', rfl⟩ := hx
  rw [hT θ hθ, hT θ' hθ']
  exact typeIC_strict h hq hθ hθ' fun he => hne (by rw [he])

/-- The inverse of a strictly decreasing output schedule is continuous on the set of outputs, even
if the schedule jumps. -/
theorem inverse_continuousOn {q ψ : ℝ → ℝ} {lo hi : ℝ} (hq : StrictAntiOn q (Set.Icc lo hi))
    (hψ : ∀ x ∈ q '' Set.Icc lo hi, ψ x ∈ Set.Icc lo hi ∧ q (ψ x) = x) :
    ContinuousOn ψ (q '' Set.Icc lo hi) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hψ x hx
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a lo with hal | hal
    · filter_upwards [self_mem_nhdsWithin] with y hy using hal.trans_le (hψ y hy).1.1
    · have haI : a ∈ Set.Icc lo hi := ⟨hal, ha.le.trans h1.2⟩
      have hxa : x < q a := by rw [← h2]; exact hq haI h1 ha
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxa)]
        with y hy hya
      obtain ⟨h3, h4⟩ := hψ y hy
      rw [← h4] at hya
      exact (hq.lt_iff_gt h3 haI).1 hya
  · intro a ha
    rcases lt_or_ge hi a with hal | hal
    · filter_upwards [self_mem_nhdsWithin] with y hy using (hψ y hy).1.2.trans_lt hal
    · have haI : a ∈ Set.Icc lo hi := ⟨h1.1.trans ha.le, hal⟩
      have hxa : q a < x := by rw [← h2]; exact hq h1 haI ha
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxa)]
        with y hy hya
      obtain ⟨h3, h4⟩ := hψ y hy
      rw [← h4] at hya
      exact (hq.lt_iff_gt haI h3).1 hya

/-- **p. 89** (Laffont-Martimort): the first-order condition of the agent facing the tariff. The
marginal transfer at the output `x` is the marginal cost `ψ(x)` of the type that chooses `x`:
`T'(x) = ψ(x)` (derivative within the set of outputs offered). -/
theorem claim_2_tariff_deriv {q t T ψ : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi)
    (hq : StrictAntiOn q (Set.Icc lo hi)) (hT : ∀ θ ∈ Set.Icc lo hi, T (q θ) = t θ)
    (hψ : ∀ x ∈ q '' Set.Icc lo hi, ψ x ∈ Set.Icc lo hi ∧ q (ψ x) = x) {x : ℝ}
    (hx : x ∈ q '' Set.Icc lo hi) : HasDerivWithinAt T (ψ x) (q '' Set.Icc lo hi) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (inverse_continuousOn hq hψ x hx) c hc
  obtain ⟨hx1, hx2⟩ := hψ x hx
  have hTψ : ∀ y ∈ q '' Set.Icc lo hi, T y = t (ψ y) := fun y hy => by
    rw [← hT _ (hψ y hy).1, (hψ y hy).2]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)]
    with y hy hyb
  obtain ⟨hy1, hy2⟩ := hψ y hy
  have h2 := h1 hy hyb
  rw [Real.dist_eq] at h2
  have a1 := h _ hx1 _ hy1
  have a2 := h _ hy1 _ hx1
  rw [hx2, hy2, ← hTψ x hx, ← hTψ y hy] at a1 a2
  have e1 : T y - T x - (y - x) • ψ x ≤ 0 := by rw [smul_eq_mul]; linarith
  have e2 : (ψ y - ψ x) * (y - x) ≤ T y - T x - (y - x) • ψ x := by rw [smul_eq_mul]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos e1]
  calc _ ≤ -((ψ y - ψ x) * (y - x)) := neg_le_neg e2
    _ ≤ |(ψ y - ψ x) * (y - x)| := neg_le_abs _
    _ = |ψ y - ψ x| * |y - x| := abs_mul _ _
    _ ≤ c * |y - x| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)

/-- **Footnote 32** (Laffont-Martimort, p. 89). A flat of `q` is associated with a
non-differentiability of the tariff: if two different types choose the same output `x > 0` from a
tariff defined on all outputs `y ≥ 0`, the tariff has a kink at `x`. -/
theorem footnote_2_32 {T : ℝ → ℝ} {θ θ' x : ℝ} (hx : 0 < x) (hne : θ ≠ θ')
    (h : ∀ y, 0 ≤ y → T y - θ * y ≤ T x - θ * x)
    (h' : ∀ y, 0 ≤ y → T y - θ' * y ≤ T x - θ' * x) : ¬ DifferentiableAt ℝ T x := by
  intro hd
  have key : ∀ c : ℝ, (∀ y, 0 ≤ y → T y - c * y ≤ T x - c * x) → deriv T x = c := fun c hc => by
    have h1 : HasDerivAt (fun y => T y - c * y) (deriv T x - c * 1) x :=
      hd.hasDerivAt.sub ((hasDerivAt_id x).const_mul c)
    have h2 : IsLocalMax (fun y => T y - c * y) x :=
      Filter.mem_of_superset (Ici_mem_nhds hx) fun y hy => hc y hy
    linarith [h2.hasDerivAt_eq_zero h1]
  exact hne ((key θ h).symm.trans (key θ' h'))

/-- **p. 89** (Laffont-Martimort) for the optimal mechanism. Under the monotone hazard rate property
and the Inada condition `qSB` is strictly decreasing on the whole type set, so a tariff exists that
pays the second-best transfers, from which every type has `qSB(θ)` as his only best choice, and
whose slope at `qSB(θ)` is `θ`. -/
theorem claim_2_tariff_secondBest {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D)
    (hI : Inada S') :
    StrictAntiOn (sbOutput S D) (Set.Icc D.lo D.hi) ∧ ∃ T : ℝ → ℝ, ∀ θ ∈ Set.Icc D.lo D.hi,
      T (sbOutput S D θ) = (sbMechanism S D).2 θ ∧
      (∀ x ∈ sbOutput S D '' Set.Icc D.lo D.hi, x ≠ sbOutput S D θ →
        T x - θ * x < T (sbOutput S D θ) - θ * sbOutput S D θ) ∧
      HasDerivWithinAt T θ (sbOutput S D '' Set.Icc D.lo D.hi) (sbOutput S D θ) := by
  have hanti : StrictAntiOn (sbOutput S D) (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    (claim_2_no_bunching hS hb hM).2 x hx y hy hxy ((equation_2_143 hS hb hx).2 hI)
  obtain ⟨⟨-, hIC, -⟩, hU⟩ := sbMechanism_feasible hS hb hM
  set ψ := Function.invFunOn (sbOutput S D) (Set.Icc D.lo D.hi) with hψd
  have hψ : ∀ x ∈ sbOutput S D '' Set.Icc D.lo D.hi, ψ x ∈ Set.Icc D.lo D.hi ∧
      sbOutput S D (ψ x) = x := fun x hx =>
    ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  obtain ⟨hT, -⟩ := equation_2_150_151 hIC hU hψ
  refine ⟨hanti, fun x => (∫ s in ψ x..D.hi, sbOutput S D s) + ψ x * x, fun θ hθ =>
    ⟨hT θ hθ, fun x hx hne => ?_, ?_⟩⟩
  · exact claim_2_tariff_choice (T := fun x => (∫ s in ψ x..D.hi, sbOutput S D s) + ψ x * x)
      hIC hanti hT hθ hx hne
  have hmem := Set.mem_image_of_mem (sbOutput S D) hθ
  have h1 := claim_2_tariff_deriv
    (T := fun x => (∫ s in ψ x..D.hi, sbOutput S D s) + ψ x * x) hIC hanti hT hψ hmem
  rwa [hanti.injOn (hψ _ hmem).1 hθ (hψ _ hmem).2] at h1

/-- **A closed form of (2.151)** for `S(q) = 2√q` and types uniform on `[1, 2]`: the tariff
`T(q) = √q + q/2 - 1/6`. Every type `θ` has `qSB(θ) = 1/(2θ - 1)²` as his only best choice among all
`x ≥ 0`, his rent is `(1/(2θ - 1) - 1/3)/2`, and the least efficient type gets no rent. -/
theorem uniform_tariff {θ : ℝ} (hθ : θ ∈ Set.Icc (1 : ℝ) 2) :
    let T := fun x : ℝ => √x + x / 2 - 1 / 6
    (∀ x, 0 ≤ x → x ≠ 1 / (2 * θ - 1) ^ 2 →
      T x - θ * x < T (1 / (2 * θ - 1) ^ 2) - θ * (1 / (2 * θ - 1) ^ 2)) ∧
    T (1 / (2 * θ - 1) ^ 2) - θ * (1 / (2 * θ - 1) ^ 2) = (1 / (2 * θ - 1) - 1 / 3) / 2 ∧
    0 ≤ (1 / (2 * θ - 1) - 1 / 3) / 2 ∧ (θ = 2 → (1 / (2 * θ - 1) - 1 / 3) / 2 = 0) := by
  intro T
  have hc : 0 < 2 * θ - 1 := by linarith [hθ.1]
  set c := 2 * θ - 1 with hcd
  have hθc : θ = (c + 1) / 2 := by rw [hcd]; ring
  have hs : √(1 / c ^ 2) = 1 / c := by
    rw [show 1 / c ^ 2 = (1 / c) ^ 2 by rw [div_pow, one_pow], Real.sqrt_sq (one_div_pos.2 hc).le]
  have e : T (1 / c ^ 2) - θ * (1 / c ^ 2) = (1 / c - 1 / 3) / 2 := by
    simp only [T]; rw [hs, hθc]; field_simp; ring
  refine ⟨fun x hx hne => ?_, e, ?_, fun h => by rw [hcd, h]; norm_num⟩
  · rw [e]
    have h1 := Real.sq_sqrt hx
    have h2 : √x ≠ 1 / c := fun he => hne (by rw [← h1, he, div_pow, one_pow])
    have h3 : 0 < (√x - 1 / c) ^ 2 := by
      have := sub_ne_zero.2 h2; positivity
    have h4 : T x - θ * x = (1 / c - 1 / 3) / 2 - c / 2 * (√x - 1 / c) ^ 2 := by
      simp only [T]
      rw [hθc]
      generalize √x = s at h1
      rw [← h1]; field_simp; ring
    rw [h4]
    nlinarith [mul_pos hc h3]
  · have : 1 / 3 ≤ 1 / c := one_div_le_one_div_of_le hc (by rw [hcd]; linarith [hθ.2])
    linarith

end Incentives.RentExtraction

set_option linter.style.longLine false
#print axioms Incentives.RentExtraction.ConcaveFn
#print axioms Incentives.RentExtraction.ConcaveFn.mk
#print axioms Incentives.RentExtraction.ConcaveFn.cont
#print axioms Incentives.RentExtraction.ConcaveFn.deriv
#print axioms Incentives.RentExtraction.ConcaveFn.anti
#print axioms Incentives.RentExtraction.OutputMax
#print axioms Incentives.RentExtraction.ConcaveFn.strictConcaveOn
#print axioms Incentives.RentExtraction.ConcaveFn.lt_tangent
#print axioms Incentives.RentExtraction.ConcaveFn.le_tangent
#print axioms Incentives.RentExtraction.ConcaveFn.max_unique
#print axioms Incentives.RentExtraction.ConcaveFn.max_strict
#print axioms Incentives.RentExtraction.ConcaveFn.max_of_foc
#print axioms Incentives.RentExtraction.ConcaveFn.foc_of_max
#print axioms Incentives.RentExtraction.ConcaveFn.max_iff_foc
#print axioms Incentives.RentExtraction.ConcaveFn.deriv_neg_of_gt
#print axioms Incentives.RentExtraction.ConcaveFn.deriv_pos_of_lt
#print axioms Incentives.RentExtraction.ConcaveFn.lt_max_of_deriv_pos
#print axioms Incentives.RentExtraction.ConcaveFn.max_lt_of_deriv_neg
#print axioms Incentives.RentExtraction.ConcaveFn.lt_of_max_lt
#print axioms Incentives.RentExtraction.ConcaveFn.lt_of_lt_max
#print axioms Incentives.RentExtraction.ConcaveFn.exists_max
#print axioms Incentives.RentExtraction.ConcaveFn.existsUnique_max
#print axioms Incentives.RentExtraction.ConcaveFn.max_pos_iff
#print axioms Incentives.RentExtraction.ConcaveFn.max_zero_iff
#print axioms Incentives.RentExtraction.ConcaveFn.exists_foc
#print axioms Incentives.RentExtraction.ConcaveFn.max_lt_max
#print axioms Incentives.RentExtraction.ConcaveFn.add_anti
#print axioms Incentives.RentExtraction.ConcaveFn.sub_mono
#print axioms Incentives.RentExtraction.ConcaveFn.sub_linear
#print axioms Incentives.RentExtraction.ConcaveFn.const_mul
#print axioms Incentives.RentExtraction.outputMax_const_mul_iff
#print axioms Incentives.RentExtraction.SurplusFn
#print axioms Incentives.RentExtraction.SurplusFn.mk
#print axioms Incentives.RentExtraction.SurplusFn.zero
#print axioms Incentives.RentExtraction.SurplusFn.cont
#print axioms Incentives.RentExtraction.SurplusFn.deriv
#print axioms Incentives.RentExtraction.SurplusFn.pos
#print axioms Incentives.RentExtraction.SurplusFn.anti
#print axioms Incentives.RentExtraction.Inada
#print axioms Incentives.RentExtraction.InadaTop
#print axioms Incentives.RentExtraction.Inada.exists_gt
#print axioms Incentives.RentExtraction.InadaTop.exists_lt
#print axioms Incentives.RentExtraction.SurplusFn.concaveFn
#print axioms Incentives.RentExtraction.SurplusFn.net
#print axioms Incentives.RentExtraction.SurplusFn.strictMonoOn
#print axioms Incentives.RentExtraction.SurplusFn.value_pos
#print axioms Incentives.RentExtraction.SurplusFn.sub_deriv_mul_pos
#print axioms Incentives.RentExtraction.SurplusFn.sub_deriv_mul_strictMonoOn
#print axioms Incentives.RentExtraction.SurplusFn.output_iff_foc
#print axioms Incentives.RentExtraction.SurplusFn.output_existsUnique
#print axioms Incentives.RentExtraction.SurplusFn.output_pos_iff
#print axioms Incentives.RentExtraction.SurplusFn.exists_foc
#print axioms Incentives.RentExtraction.SurplusFn.output_anti
#print axioms Incentives.RentExtraction.SurplusFn.output_strictAnti
#print axioms Incentives.RentExtraction.SurplusFn.foc_strictAnti
#print axioms Incentives.RentExtraction.SurplusFn.output_tendsto
#print axioms Incentives.RentExtraction.SurplusFn.output_tendsto_zero
#print axioms Incentives.RentExtraction.output
#print axioms Incentives.RentExtraction.SurplusFn.output_spec
#print axioms Incentives.RentExtraction.SurplusFn.output_eq
#print axioms Incentives.RentExtraction.SurplusFn.output_eq_of_foc
#print axioms Incentives.RentExtraction.sqrtSurplus
#print axioms Incentives.RentExtraction.sqrtSurplus_output
#print axioms Incentives.RentExtraction.satSurplus
#print axioms Incentives.RentExtraction.IsBest
#print axioms Incentives.RentExtraction.Program
#print axioms Incentives.RentExtraction.Program.mk
#print axioms Incentives.RentExtraction.Program.X
#print axioms Incentives.RentExtraction.Program.We
#print axioms Incentives.RentExtraction.Program.Wi
#print axioms Incentives.RentExtraction.Program.Φ
#print axioms Incentives.RentExtraction.Program.ν
#print axioms Incentives.RentExtraction.RentContract
#print axioms Incentives.RentExtraction.RentContract.mk
#print axioms Incentives.RentExtraction.RentContract.Ue
#print axioms Incentives.RentExtraction.RentContract.qe
#print axioms Incentives.RentExtraction.RentContract.Ui
#print axioms Incentives.RentExtraction.RentContract.qi
#print axioms Incentives.RentExtraction.Menu
#print axioms Incentives.RentExtraction.Menu.mk
#print axioms Incentives.RentExtraction.Menu.te
#print axioms Incentives.RentExtraction.Menu.qe
#print axioms Incentives.RentExtraction.Menu.ti
#print axioms Incentives.RentExtraction.Menu.qi
#print axioms Incentives.RentExtraction.exPost
#print axioms Incentives.RentExtraction.exAnte
#print axioms Incentives.RentExtraction.Program.payoff
#print axioms Incentives.RentExtraction.Program.IC
#print axioms Incentives.RentExtraction.Program.Feasible
#print axioms Incentives.RentExtraction.Program.IsOptimal
#print axioms Incentives.RentExtraction.Program.virtualWith
#print axioms Incentives.RentExtraction.Program.virtual
#print axioms Incentives.RentExtraction.Program.ArgMax
#print axioms Incentives.RentExtraction.Program.PairMax
#print axioms Incentives.RentExtraction.Program.PrivateValues
#print axioms Incentives.RentExtraction.Program.IC.monotone
#print axioms Incentives.RentExtraction.Program.implementable_iff
#print axioms Incentives.RentExtraction.Program.minRent
#print axioms Incentives.RentExtraction.Program.minRent_feasible
#print axioms Incentives.RentExtraction.Program.reduced
#print axioms Incentives.RentExtraction.Program.optimal_outside_iff
#print axioms Incentives.RentExtraction.Program.optimal_common_iff
#print axioms Incentives.RentExtraction.Program.argMax_implementable
#print axioms Incentives.RentExtraction.Program.pair_max_iff
#print axioms Incentives.RentExtraction.Program.optimal_iff
#print axioms Incentives.RentExtraction.Program.optimal_exAnte_pair_iff
#print axioms Incentives.RentExtraction.Program.optimal_exAnte_iff
#print axioms Incentives.RentExtraction.Program.payoff_of_optimal
#print axioms Incentives.RentExtraction.Menu.toRent
#print axioms Incentives.RentExtraction.Menu.ofRent
#print axioms Incentives.RentExtraction.Menu.toRent_ofRent
#print axioms Incentives.RentExtraction.Menu.ofRent_toRent
#print axioms Incentives.RentExtraction.Menu.IncentiveCompatible
#print axioms Incentives.RentExtraction.Menu.payoff
#print axioms Incentives.RentExtraction.Menu.program
#print axioms Incentives.RentExtraction.Menu.incentiveCompatible_iff
#print axioms Incentives.RentExtraction.Menu.payoff_eq
#print axioms Incentives.RentExtraction.Menu.Feasible
#print axioms Incentives.RentExtraction.Menu.IsOptimal
#print axioms Incentives.RentExtraction.Menu.feasible_iff
#print axioms Incentives.RentExtraction.Menu.isOptimal_iff
#print axioms Incentives.RentExtraction.BasicModel
#print axioms Incentives.RentExtraction.BasicModel.mk
#print axioms Incentives.RentExtraction.BasicModel.S
#print axioms Incentives.RentExtraction.BasicModel.S'
#print axioms Incentives.RentExtraction.BasicModel.θL
#print axioms Incentives.RentExtraction.BasicModel.θH
#print axioms Incentives.RentExtraction.BasicModel.ν
#print axioms Incentives.RentExtraction.BasicModel.surplus
#print axioms Incentives.RentExtraction.BasicModel.θL_pos
#print axioms Incentives.RentExtraction.BasicModel.θ_lt
#print axioms Incentives.RentExtraction.BasicModel.ν_pos
#print axioms Incentives.RentExtraction.BasicModel.ν_lt
#print axioms Incentives.RentExtraction.BasicModel.attain
#print axioms Incentives.RentExtraction.BasicModel.Δθ
#print axioms Incentives.RentExtraction.BasicModel.cV
#print axioms Incentives.RentExtraction.BasicModel.qL
#print axioms Incentives.RentExtraction.BasicModel.qH
#print axioms Incentives.RentExtraction.BasicModel.qSB
#print axioms Incentives.RentExtraction.BasicModel.prog
#print axioms Incentives.RentExtraction.BasicModel.IncentiveFeasible
#print axioms Incentives.RentExtraction.BasicModel.payoff
#print axioms Incentives.RentExtraction.BasicModel.Optimal
#print axioms Incentives.RentExtraction.BasicModel.Δθ_pos
#print axioms Incentives.RentExtraction.BasicModel.one_sub_ν_pos
#print axioms Incentives.RentExtraction.BasicModel.θH_pos
#print axioms Incentives.RentExtraction.BasicModel.odds_pos
#print axioms Incentives.RentExtraction.BasicModel.θH_lt_cV
#print axioms Incentives.RentExtraction.BasicModel.attain_of_le
#print axioms Incentives.RentExtraction.BasicModel.qL_spec
#print axioms Incentives.RentExtraction.BasicModel.qH_spec
#print axioms Incentives.RentExtraction.BasicModel.qSB_spec
#print axioms Incentives.RentExtraction.BasicModel.qL_nonneg
#print axioms Incentives.RentExtraction.BasicModel.qH_nonneg
#print axioms Incentives.RentExtraction.BasicModel.qSB_nonneg
#print axioms Incentives.RentExtraction.BasicModel.equation_2_4
#print axioms Incentives.RentExtraction.BasicModel.equation_2_5
#print axioms Incentives.RentExtraction.BasicModel.claim_2_firstBest_order
#print axioms Incentives.RentExtraction.BasicModel.qH_lt_qL
#print axioms Incentives.RentExtraction.BasicModel.claim_2_W_order
#print axioms Incentives.RentExtraction.BasicModel.equation_2_6
#print axioms Incentives.RentExtraction.BasicModel.claim_2_completeInformation
#print axioms Incentives.RentExtraction.BasicModel.sqrtModel
#print axioms Incentives.RentExtraction.BasicModel.satModel
#print axioms Incentives.RentExtraction.BasicModel.claim_2_transfer_order
#print axioms Incentives.RentExtraction.BasicModel.firstBestMenu
#print axioms Incentives.RentExtraction.BasicModel.claim_2_firstBest_not_IC
#print axioms Incentives.RentExtraction.BasicModel.definition_2_1
#print axioms Incentives.RentExtraction.BasicModel.definition_2_2
#print axioms Incentives.RentExtraction.BasicModel.claim_2_pooling
#print axioms Incentives.RentExtraction.BasicModel.equation_2_13_14
#print axioms Incentives.RentExtraction.BasicModel.equation_2_15
#print axioms Incentives.RentExtraction.BasicModel.equation_2_16_17
#print axioms Incentives.RentExtraction.BasicModel.equation_2_18
#print axioms Incentives.RentExtraction.BasicModel.equation_2_19
#print axioms Incentives.RentExtraction.BasicModel.equation_2_20_23
#print axioms Incentives.RentExtraction.BasicModel.optimal_iff_rent
#print axioms Incentives.RentExtraction.BasicModel.sbMenu
#print axioms Incentives.RentExtraction.BasicModel.prog_argMax_iff
#print axioms Incentives.RentExtraction.BasicModel.prog_privateValues
#print axioms Incentives.RentExtraction.BasicModel.prog_dom
#print axioms Incentives.RentExtraction.BasicModel.prog_virtual
#print axioms Incentives.RentExtraction.BasicModel.prog_virtual_max_iff
#print axioms Incentives.RentExtraction.BasicModel.prog_We_max_iff
#print axioms Incentives.RentExtraction.BasicModel.prog_Wi_max_iff
#print axioms Incentives.RentExtraction.BasicModel.proposition_2_1_optimal_iff
#print axioms Incentives.RentExtraction.BasicModel.proposition_2_1_existsUnique
#print axioms Incentives.RentExtraction.BasicModel.sbMenu_optimal
#print axioms Incentives.RentExtraction.BasicModel.claim_2_downward
#print axioms Incentives.RentExtraction.BasicModel.qSB_lt_qL
#print axioms Incentives.RentExtraction.BasicModel.qSB_pos_iff
#print axioms Incentives.RentExtraction.BasicModel.equation_2_28
#print axioms Incentives.RentExtraction.BasicModel.equation_2_27
#print axioms Incentives.RentExtraction.BasicModel.proposition_2_1
#print axioms Incentives.RentExtraction.BasicModel.proposition_2_1_foc
#print axioms Incentives.RentExtraction.BasicModel.equation_2_24_25
#print axioms Incentives.RentExtraction.BasicModel.equation_2_26
#print axioms Incentives.RentExtraction.BasicModel.claim_2_binding
#print axioms Incentives.RentExtraction.BasicModel.claim_2_participation_implied
#print axioms Incentives.RentExtraction.BasicModel.claim_2_reducedProgram
#print axioms Incentives.RentExtraction.BasicModel.claim_2_implement_firstBest
#print axioms Incentives.RentExtraction.BasicModel.claim_2_marginal_tradeoff
#print axioms Incentives.RentExtraction.BasicModel.claim_2_incentive_pareto
#print axioms Incentives.RentExtraction.BasicModel.claim_2_not_profit_max
#print axioms Incentives.RentExtraction.BasicModel.equation_2_33
#print axioms Incentives.RentExtraction.BasicModel.claim_2_renegotiation
#print axioms Incentives.RentExtraction.BasicModel.claim_2_reneging
#print axioms Incentives.RentExtraction.BasicModel.optimal_iff_mwg
#print axioms Incentives.RentExtraction.BasicModel.claim_2_shutdown
#print axioms Incentives.RentExtraction.BasicModel.equation_2_30_31
#print axioms Incentives.RentExtraction.BasicModel.claim_2_31_never
#print axioms Incentives.RentExtraction.BasicModel.claim_2_inada
#print axioms Incentives.RentExtraction.BasicModel.ExMenu
#print axioms Incentives.RentExtraction.BasicModel.ExMenu.mk
#print axioms Incentives.RentExtraction.BasicModel.ExMenu.ce
#print axioms Incentives.RentExtraction.BasicModel.ExMenu.ci
#print axioms Incentives.RentExtraction.BasicModel.exUtility
#print axioms Incentives.RentExtraction.BasicModel.exGain
#print axioms Incentives.RentExtraction.BasicModel.ExFeasible
#print axioms Incentives.RentExtraction.BasicModel.exPayoff
#print axioms Incentives.RentExtraction.BasicModel.exShut
#print axioms Incentives.RentExtraction.BasicModel.exBoth
#print axioms Incentives.RentExtraction.BasicModel.exShut_feasible
#print axioms Incentives.RentExtraction.BasicModel.exBoth_feasible
#print axioms Incentives.RentExtraction.BasicModel.exShut_payoff
#print axioms Incentives.RentExtraction.BasicModel.exBoth_payoff
#print axioms Incentives.RentExtraction.BasicModel.exPayoff_le
#print axioms Incentives.RentExtraction.BasicModel.equation_2_32
#print axioms Incentives.RentExtraction.BasicModel.withν
#print axioms Incentives.RentExtraction.BasicModel.odds_tendsto
#print axioms Incentives.RentExtraction.BasicModel.footnote_2_11_limits
#print axioms Incentives.RentExtraction.BasicModel.footnote_2_11
#print axioms Incentives.RentExtraction.allocUtility
#print axioms Incentives.RentExtraction.DirectMechanism
#print axioms Incentives.RentExtraction.Truthful
#print axioms Incentives.RentExtraction.Mechanism
#print axioms Incentives.RentExtraction.BestResponse
#print axioms Incentives.RentExtraction.revelation_principle
#print axioms Incentives.RentExtraction.truthful_iff_bestResponse
#print axioms Incentives.RentExtraction.proposition_2_2
#print axioms Incentives.RentExtraction.equation_2_34_35
#print axioms Incentives.RentExtraction.claim_2_mechanisms_no_gain
#print axioms Incentives.RentExtraction.CostModel
#print axioms Incentives.RentExtraction.CostModel.mk
#print axioms Incentives.RentExtraction.CostModel.S
#print axioms Incentives.RentExtraction.CostModel.S'
#print axioms Incentives.RentExtraction.CostModel.C
#print axioms Incentives.RentExtraction.CostModel.Cq
#print axioms Incentives.RentExtraction.CostModel.θL
#print axioms Incentives.RentExtraction.CostModel.θH
#print axioms Incentives.RentExtraction.CostModel.ν
#print axioms Incentives.RentExtraction.CostModel.surplus
#print axioms Incentives.RentExtraction.CostModel.θ_lt
#print axioms Incentives.RentExtraction.CostModel.ν_pos
#print axioms Incentives.RentExtraction.CostModel.ν_lt
#print axioms Incentives.RentExtraction.CostModel.C_cont
#print axioms Incentives.RentExtraction.CostModel.C_deriv
#print axioms Incentives.RentExtraction.CostModel.C_conv
#print axioms Incentives.RentExtraction.CostModel.C_le
#print axioms Incentives.RentExtraction.CostModel.attain
#print axioms Incentives.RentExtraction.CostModel.Φ
#print axioms Incentives.RentExtraction.CostModel.Φ'
#print axioms Incentives.RentExtraction.CostModel.virt
#print axioms Incentives.RentExtraction.CostModel.virt'
#print axioms Incentives.RentExtraction.CostModel.IncentiveFeasible
#print axioms Incentives.RentExtraction.CostModel.Optimal
#print axioms Incentives.RentExtraction.CostModel.SpenceMirrlees
#print axioms Incentives.RentExtraction.CostModel.ConvexRent
#print axioms Incentives.RentExtraction.CostModel.θL_mem
#print axioms Incentives.RentExtraction.CostModel.θH_mem
#print axioms Incentives.RentExtraction.CostModel.one_sub_ν_pos
#print axioms Incentives.RentExtraction.CostModel.Φ_nonneg
#print axioms Incentives.RentExtraction.CostModel.Φ_cont
#print axioms Incentives.RentExtraction.CostModel.Φ_deriv
#print axioms Incentives.RentExtraction.CostModel.net
#print axioms Incentives.RentExtraction.CostModel.virt_deriv
#print axioms Incentives.RentExtraction.CostModel.virt_concaveFn
#print axioms Incentives.RentExtraction.CostModel.Φ_strictMonoOn
#print axioms Incentives.RentExtraction.CostModel.Φ_pos
#print axioms Incentives.RentExtraction.CostModel.equation_2_39_42
#print axioms Incentives.RentExtraction.CostModel.equation_2_43
#print axioms Incentives.RentExtraction.CostModel.proposition_2_3_optimal_iff
#print axioms Incentives.RentExtraction.CostModel.equation_2_50
#print axioms Incentives.RentExtraction.CostModel.virt_foc
#print axioms Incentives.RentExtraction.CostModel.proposition_2_3
#print axioms Incentives.RentExtraction.CostModel.proposition_2_3_existsUnique
#print axioms Incentives.RentExtraction.CostModel.proposition_2_3_foc
#print axioms Incentives.RentExtraction.CostModel.remark_2_3_reverse
#print axioms Incentives.RentExtraction.CostModel.spenceMirrlees_of_partial
#print axioms Incentives.RentExtraction.CostModel.convexRent_of_partial
#print axioms Incentives.RentExtraction.CostModel.quadraticCostModel
#print axioms Incentives.RentExtraction.CostModel.quadraticCostModel_spec
#print axioms Incentives.RentExtraction.CostModel.reverseCostModel
#print axioms Incentives.RentExtraction.CostModel.reverseCostModel_spec
#print axioms Incentives.RentExtraction.CommonModel
#print axioms Incentives.RentExtraction.CommonModel.mk
#print axioms Incentives.RentExtraction.CommonModel.S
#print axioms Incentives.RentExtraction.CommonModel.Sq
#print axioms Incentives.RentExtraction.CommonModel.θL
#print axioms Incentives.RentExtraction.CommonModel.θH
#print axioms Incentives.RentExtraction.CommonModel.ν
#print axioms Incentives.RentExtraction.CommonModel.surplusL
#print axioms Incentives.RentExtraction.CommonModel.surplusH
#print axioms Incentives.RentExtraction.CommonModel.θ_lt
#print axioms Incentives.RentExtraction.CommonModel.ν_pos
#print axioms Incentives.RentExtraction.CommonModel.ν_lt
#print axioms Incentives.RentExtraction.pooled_improve
#print axioms Incentives.RentExtraction.pooled_pair_max
#print axioms Incentives.RentExtraction.CommonModel.Δθ
#print axioms Incentives.RentExtraction.CommonModel.Steep
#print axioms Incentives.RentExtraction.CommonModel.WL
#print axioms Incentives.RentExtraction.CommonModel.WH
#print axioms Incentives.RentExtraction.CommonModel.WV
#print axioms Incentives.RentExtraction.CommonModel.WP
#print axioms Incentives.RentExtraction.CommonModel.IncentiveFeasible
#print axioms Incentives.RentExtraction.CommonModel.payoff
#print axioms Incentives.RentExtraction.CommonModel.Optimal
#print axioms Incentives.RentExtraction.CommonModel.Δθ_pos
#print axioms Incentives.RentExtraction.CommonModel.one_sub_ν_pos
#print axioms Incentives.RentExtraction.CommonModel.WL_concaveFn
#print axioms Incentives.RentExtraction.CommonModel.WH_concaveFn
#print axioms Incentives.RentExtraction.CommonModel.WV_concaveFn
#print axioms Incentives.RentExtraction.CommonModel.WP_eq
#print axioms Incentives.RentExtraction.CommonModel.WP_concaveFn
#print axioms Incentives.RentExtraction.CommonModel.steep_of_partial
#print axioms Incentives.RentExtraction.CommonModel.claim_2_firstBest_reversed
#print axioms Incentives.RentExtraction.CommonModel.claim_2_contract_C
#print axioms Incentives.RentExtraction.CommonModel.claim_2_contract_D
#print axioms Incentives.RentExtraction.CommonModel.equation_2_55
#print axioms Incentives.RentExtraction.CommonModel.claim_2_nonresponsive_optimal
#print axioms Incentives.RentExtraction.CommonModel.equation_2_51
#print axioms Incentives.RentExtraction.CommonModel.claim_2_small_ν
#print axioms Incentives.RentExtraction.CommonModel.equation_2_54
#print axioms Incentives.RentExtraction.CommonModel.equation_2_54_lt
#print axioms Incentives.RentExtraction.CommonModel.claim_2_pool_position
#print axioms Incentives.RentExtraction.CommonModel.claim_2_exAnte_nonresponsive
#print axioms Incentives.RentExtraction.commonExample
#print axioms Incentives.RentExtraction.commonExample_spec
#print axioms Incentives.RentExtraction.orthant
#print axioms Incentives.RentExtraction.MultiOptimal
#print axioms Incentives.RentExtraction.multiVirt
#print axioms Incentives.RentExtraction.claim_2_multi_optimal_iff
#print axioms Incentives.RentExtraction.claim_2_multi_exists
#print axioms Incentives.RentExtraction.claim_2_multi_unique
#print axioms Incentives.RentExtraction.multi_foc
#print axioms Incentives.RentExtraction.equation_2_56
#print axioms Incentives.RentExtraction.equation_2_57
#print axioms Incentives.RentExtraction.equation_2_58
#print axioms Incentives.RentExtraction.equation_2_59
#print axioms Incentives.RentExtraction.claim_2_multi_monotone
#print axioms Incentives.RentExtraction.twoGoodS
#print axioms Incentives.RentExtraction.twoGoodCL
#print axioms Incentives.RentExtraction.twoGoodCH
#print axioms Incentives.RentExtraction.claim_2_multi_example
#print axioms Incentives.RentExtraction.UtilityFn
#print axioms Incentives.RentExtraction.UtilityFn.mk
#print axioms Incentives.RentExtraction.UtilityFn.zero
#print axioms Incentives.RentExtraction.UtilityFn.deriv
#print axioms Incentives.RentExtraction.UtilityFn.pos
#print axioms Incentives.RentExtraction.UtilityFn.anti
#print axioms Incentives.RentExtraction.UtilityFn.strictMono
#print axioms Incentives.RentExtraction.UtilityFn.continuous
#print axioms Incentives.RentExtraction.UtilityFn.strictConcaveOn
#print axioms Incentives.RentExtraction.UtilityFn.lt_tangent
#print axioms Incentives.RentExtraction.UtilityFn.le_tangent
#print axioms Incentives.RentExtraction.UtilityFn.jensen
#print axioms Incentives.RentExtraction.caraUtility
#print axioms Incentives.RentExtraction.Program.payoffV
#print axioms Incentives.RentExtraction.Program.optimal_riskAverse_iff
#print axioms Incentives.RentExtraction.BasicModel.ExAnteFeasible
#print axioms Incentives.RentExtraction.BasicModel.firstBestValue
#print axioms Incentives.RentExtraction.BasicModel.claim_2_exAnte_optimal_iff
#print axioms Incentives.RentExtraction.BasicModel.equation_2_61
#print axioms Incentives.RentExtraction.BasicModel.equation_2_62_63
#print axioms Incentives.RentExtraction.BasicModel.equation_2_71_72
#print axioms Incentives.RentExtraction.BasicModel.equation_2_73_74
#print axioms Incentives.RentExtraction.BasicModel.proposition_2_5
#print axioms Incentives.RentExtraction.BasicModel.claim_2_residual_claimant_rents
#print axioms Incentives.RentExtraction.BasicModel.raPayoff
#print axioms Incentives.RentExtraction.BasicModel.raObjective
#print axioms Incentives.RentExtraction.BasicModel.raObjective_continuousOn
#print axioms Incentives.RentExtraction.BasicModel.raObjective_strictConcaveOn
#print axioms Incentives.RentExtraction.BasicModel.raObjective_deriv
#print axioms Incentives.RentExtraction.BasicModel.raObjective_lt_of_gt
#print axioms Incentives.RentExtraction.BasicModel.raObjective_max_le
#print axioms Incentives.RentExtraction.BasicModel.raObjective_exists_max
#print axioms Incentives.RentExtraction.BasicModel.raObjective_max_unique
#print axioms Incentives.RentExtraction.BasicModel.claim_2_interim_riskAverse_iff
#print axioms Incentives.RentExtraction.BasicModel.claim_2_interim_riskAverse_existsUnique
#print axioms Incentives.RentExtraction.BasicModel.claim_2_payoff_states
#print axioms Incentives.RentExtraction.BasicModel.equation_2_75
#print axioms Incentives.RentExtraction.BasicModel.claim_2_interim_output_larger
#print axioms Incentives.RentExtraction.UtilityFn.deriv_continuous
#print axioms Incentives.RentExtraction.spreadUtility
#print axioms Incentives.RentExtraction.expRent
#print axioms Incentives.RentExtraction.rentSlope
#print axioms Incentives.RentExtraction.UtilityFn.spreadUtility_strictMono
#print axioms Incentives.RentExtraction.UtilityFn.expRent_spec
#print axioms Incentives.RentExtraction.UtilityFn.expRent_le_iff
#print axioms Incentives.RentExtraction.UtilityFn.expRent_eq_iff
#print axioms Incentives.RentExtraction.UtilityFn.expRent_zero
#print axioms Incentives.RentExtraction.UtilityFn.expRent_pos
#print axioms Incentives.RentExtraction.UtilityFn.expRent_lt
#print axioms Incentives.RentExtraction.UtilityFn.expRent_lipschitz
#print axioms Incentives.RentExtraction.UtilityFn.slope_denom_pos
#print axioms Incentives.RentExtraction.UtilityFn.expRent_subgradient
#print axioms Incentives.RentExtraction.UtilityFn.rentSlope_continuous
#print axioms Incentives.RentExtraction.UtilityFn.rentSlope_monotone
#print axioms Incentives.RentExtraction.UtilityFn.expRent_hasDerivAt
#print axioms Incentives.RentExtraction.UtilityFn.rentSlope_zero
#print axioms Incentives.RentExtraction.UtilityFn.rentSlope_lt
#print axioms Incentives.RentExtraction.UtilityFn.rentSlope_pos
#print axioms Incentives.RentExtraction.UtilityFn.expRent_strictMonoOn
#print axioms Incentives.RentExtraction.BasicModel.exAnteU
#print axioms Incentives.RentExtraction.BasicModel.premObjective
#print axioms Incentives.RentExtraction.BasicModel.premObjective_concaveFn
#print axioms Incentives.RentExtraction.BasicModel.premObjective_existsUnique
#print axioms Incentives.RentExtraction.BasicModel.premObjective_max_bounds
#print axioms Incentives.RentExtraction.BasicModel.proposition_2_4_optimal_iff
#print axioms Incentives.RentExtraction.BasicModel.proposition_2_4_existsUnique
#print axioms Incentives.RentExtraction.BasicModel.proposition_2_4
#print axioms Incentives.RentExtraction.BasicModel.claim_2_riskAverse_above_qSB
#print axioms Incentives.RentExtraction.BasicModel.footnote_2_21
#print axioms Incentives.RentExtraction.BasicModel.lagrangian
#print axioms Incentives.RentExtraction.BasicModel.equation_2_153_156
#print axioms Incentives.RentExtraction.BasicModel.equation_2_152
#print axioms Incentives.RentExtraction.BasicModel.equation_2_158
#print axioms Incentives.RentExtraction.cara
#print axioms Incentives.RentExtraction.cara'
#print axioms Incentives.RentExtraction.cara_utilityFn
#print axioms Incentives.RentExtraction.cara_mix_pos
#print axioms Incentives.RentExtraction.expRent_cara
#print axioms Incentives.RentExtraction.rentSlope_cara
#print axioms Incentives.RentExtraction.rentSlope_cara_strictMono
#print axioms Incentives.RentExtraction.rentSlope_cara_tendsto_zero
#print axioms Incentives.RentExtraction.rentSlope_cara_tendsto_top
#print axioms Incentives.RentExtraction.BasicModel.equation_2_66
#print axioms Incentives.RentExtraction.BasicModel.equation_2_66_printed_false
#print axioms Incentives.RentExtraction.BasicModel.equation_2_67_68
#print axioms Incentives.RentExtraction.BasicModel.equation_2_158_printed_false
#print axioms Incentives.RentExtraction.BasicModel.claim_2_cara_decreasing
#print axioms Incentives.RentExtraction.BasicModel.claim_2_cara_limit_zero
#print axioms Incentives.RentExtraction.BasicModel.claim_2_cara_limit_top
#print axioms Incentives.RentExtraction.BasicModel.claim_2_infinite_riskAversion
#print axioms Incentives.RentExtraction.IsLottery
#print axioms Incentives.RentExtraction.IsLottery.mk
#print axioms Incentives.RentExtraction.IsLottery.prob
#print axioms Incentives.RentExtraction.IsLottery.nonneg
#print axioms Incentives.RentExtraction.IsLottery.int_t
#print axioms Incentives.RentExtraction.IsLottery.int_S
#print axioms Incentives.RentExtraction.IsLottery.int_L
#print axioms Incentives.RentExtraction.IsLottery.int_H
#print axioms Incentives.RentExtraction.lotteryU
#print axioms Incentives.RentExtraction.RandomFeasible
#print axioms Incentives.RentExtraction.randomPayoff
#print axioms Incentives.RentExtraction.Menu.toRandom
#print axioms Incentives.RentExtraction.virtOf
#print axioms Incentives.RentExtraction.claim_2_random_transfers
#print axioms Incentives.RentExtraction.Menu.toRandom_spec
#print axioms Incentives.RentExtraction.random_payoff_le
#print axioms Incentives.RentExtraction.lottery_mean_le
#print axioms Incentives.RentExtraction.claim_2_random_le
#print axioms Incentives.RentExtraction.claim_2_random_optimal
#print axioms Incentives.RentExtraction.claim_2_random_support
#print axioms Incentives.RentExtraction.claim_2_convexRent_deterministic
#print axioms Incentives.RentExtraction.claim_2_exante_randomization
#print axioms Incentives.RentExtraction.claim_2_jensen
#print axioms Incentives.RentExtraction.equation_2_81
#print axioms Incentives.RentExtraction.claim_2_convexRent
#print axioms Incentives.RentExtraction.twoPeakS
#print axioms Incentives.RentExtraction.twoPeakCH
#print axioms Incentives.RentExtraction.twoPeak_spec
#print axioms Incentives.RentExtraction.claim_2_expost_randomization_printed_false
#print axioms Incentives.RentExtraction.claim_2_random_commonValues
#print axioms Incentives.RentExtraction.SignalContract
#print axioms Incentives.RentExtraction.SignalContract.mk
#print axioms Incentives.RentExtraction.SignalContract.u11
#print axioms Incentives.RentExtraction.SignalContract.u12
#print axioms Incentives.RentExtraction.SignalContract.u21
#print axioms Incentives.RentExtraction.SignalContract.u22
#print axioms Incentives.RentExtraction.SignalContract.q11
#print axioms Incentives.RentExtraction.SignalContract.q12
#print axioms Incentives.RentExtraction.SignalContract.q21
#print axioms Incentives.RentExtraction.SignalContract.q22
#print axioms Incentives.RentExtraction.claim_2_signal_determinant
#print axioms Incentives.RentExtraction.signal_span
#print axioms Incentives.RentExtraction.BasicModel.SignalFeasible
#print axioms Incentives.RentExtraction.BasicModel.signalPayoff
#print axioms Incentives.RentExtraction.BasicModel.equation_2_87
#print axioms Incentives.RentExtraction.BasicModel.signalPayoff_le
#print axioms Incentives.RentExtraction.BasicModel.claim_2_signal_firstBest
#print axioms Incentives.RentExtraction.BasicModel.claim_2_signal_uninformative
#print axioms Incentives.RentExtraction.BasicModel.claim_2_signal_gain
#print axioms Incentives.RentExtraction.hasDerivAt_of_subgradient
#print axioms Incentives.RentExtraction.SurplusFn.output_hasDerivAt
#print axioms Incentives.RentExtraction.posterior1
#print axioms Incentives.RentExtraction.posterior2
#print axioms Incentives.RentExtraction.equation_2_88_89
#print axioms Incentives.RentExtraction.BasicModel.qS
#print axioms Incentives.RentExtraction.BasicModel.valueS
#print axioms Incentives.RentExtraction.BasicModel.qS_eq
#print axioms Incentives.RentExtraction.BasicModel.qS_self
#print axioms Incentives.RentExtraction.BasicModel.valueS_eq
#print axioms Incentives.RentExtraction.BasicModel.qS_cost_le
#print axioms Incentives.RentExtraction.BasicModel.qS_spec
#print axioms Incentives.RentExtraction.BasicModel.odds_lt
#print axioms Incentives.RentExtraction.BasicModel.claim_2_qS_anti
#print axioms Incentives.RentExtraction.BasicModel.valueS_ge
#print axioms Incentives.RentExtraction.BasicModel.equation_2_90_91
#print axioms Incentives.RentExtraction.BasicModel.claim_2_signal_distortion
#print axioms Incentives.RentExtraction.BasicModel.claim_2_signal_shutdown
#print axioms Incentives.RentExtraction.BasicModel.claim_2_signal_no_shutdown
#print axioms Incentives.RentExtraction.BasicModel.claim_2_signal_valuable
#print axioms Incentives.RentExtraction.BasicModel.qS_continuousAt
#print axioms Incentives.RentExtraction.BasicModel.equation_2_93
#print axioms Incentives.RentExtraction.BasicModel.claim_2_value_strictMono
#print axioms Incentives.RentExtraction.BasicModel.equation_2_94_95
#print axioms Incentives.RentExtraction.BasicModel.claim_2_rent_small
#print axioms Incentives.RentExtraction.BasicModel.claim_2_rent_shutdown
#print axioms Incentives.RentExtraction.claim_2_rent_sqrt
#print axioms Incentives.RentExtraction.claim_2_rent_large_printed_false
#print axioms Incentives.RentExtraction.BasicModel.equation_2_96
#print axioms Incentives.RentExtraction.BasicModel.claim_2_regulation_weight
#print axioms Incentives.RentExtraction.ValueModel
#print axioms Incentives.RentExtraction.ValueModel.mk
#print axioms Incentives.RentExtraction.ValueModel.g
#print axioms Incentives.RentExtraction.ValueModel.g'
#print axioms Incentives.RentExtraction.ValueModel.K
#print axioms Incentives.RentExtraction.ValueModel.K'
#print axioms Incentives.RentExtraction.ValueModel.θL
#print axioms Incentives.RentExtraction.ValueModel.θH
#print axioms Incentives.RentExtraction.ValueModel.ν
#print axioms Incentives.RentExtraction.ValueModel.g_zero
#print axioms Incentives.RentExtraction.ValueModel.g_cont
#print axioms Incentives.RentExtraction.ValueModel.K_cont
#print axioms Incentives.RentExtraction.ValueModel.g_deriv
#print axioms Incentives.RentExtraction.ValueModel.K_deriv
#print axioms Incentives.RentExtraction.ValueModel.g_pos
#print axioms Incentives.RentExtraction.ValueModel.K_pos
#print axioms Incentives.RentExtraction.ValueModel.g_anti
#print axioms Incentives.RentExtraction.ValueModel.K_mono
#print axioms Incentives.RentExtraction.ValueModel.strict
#print axioms Incentives.RentExtraction.ValueModel.θL_pos
#print axioms Incentives.RentExtraction.ValueModel.θ_lt
#print axioms Incentives.RentExtraction.ValueModel.ν_pos
#print axioms Incentives.RentExtraction.ValueModel.ν_lt
#print axioms Incentives.RentExtraction.ValueModel.attain
#print axioms Incentives.RentExtraction.SaleMenu
#print axioms Incentives.RentExtraction.SaleMenu.mk
#print axioms Incentives.RentExtraction.SaleMenu.tH
#print axioms Incentives.RentExtraction.SaleMenu.qH
#print axioms Incentives.RentExtraction.SaleMenu.tL
#print axioms Incentives.RentExtraction.SaleMenu.qL
#print axioms Incentives.RentExtraction.ValueModel.Δθ
#print axioms Incentives.RentExtraction.ValueModel.θV
#print axioms Incentives.RentExtraction.ValueModel.Feasible
#print axioms Incentives.RentExtraction.ValueModel.profit
#print axioms Incentives.RentExtraction.ValueModel.Δθ_pos
#print axioms Incentives.RentExtraction.ValueModel.one_sub_ν_pos
#print axioms Incentives.RentExtraction.ValueModel.θV_lt
#print axioms Incentives.RentExtraction.ValueModel.g_nonneg
#print axioms Incentives.RentExtraction.ValueModel.net
#print axioms Incentives.RentExtraction.ValueModel.existsUnique_max
#print axioms Incentives.RentExtraction.ValueModel.prog
#print axioms Incentives.RentExtraction.ValueModel.prog_privateValues
#print axioms Incentives.RentExtraction.ValueModel.claim_2_sale_optimal_iff
#print axioms Incentives.RentExtraction.ValueModel.claim_2_sale_existsUnique
#print axioms Incentives.RentExtraction.ValueModel.claim_2_sale_distortion
#print axioms Incentives.RentExtraction.ValueModel.claim_2_sale_shutdown
#print axioms Incentives.RentExtraction.ValueModel.claim_2_sale_binding
#print axioms Incentives.RentExtraction.ValueModel.claim_2_labor_insured
#print axioms Incentives.RentExtraction.pricingModel
#print axioms Incentives.RentExtraction.qualityModel
#print axioms Incentives.RentExtraction.equation_2_101_102
#print axioms Incentives.RentExtraction.equation_2_107
#print axioms Incentives.RentExtraction.claim_2_quality_spectrum
#print axioms Incentives.RentExtraction.equation_2_112
#print axioms Incentives.RentExtraction.pricingExample
#print axioms Incentives.RentExtraction.LaborModel
#print axioms Incentives.RentExtraction.LaborModel.mk
#print axioms Incentives.RentExtraction.LaborModel.f
#print axioms Incentives.RentExtraction.LaborModel.f'
#print axioms Incentives.RentExtraction.LaborModel.ψ
#print axioms Incentives.RentExtraction.LaborModel.ψ'
#print axioms Incentives.RentExtraction.LaborModel.v
#print axioms Incentives.RentExtraction.LaborModel.v'
#print axioms Incentives.RentExtraction.LaborModel.θL
#print axioms Incentives.RentExtraction.LaborModel.θH
#print axioms Incentives.RentExtraction.LaborModel.ν
#print axioms Incentives.RentExtraction.LaborModel.prod
#print axioms Incentives.RentExtraction.LaborModel.ψ_cont
#print axioms Incentives.RentExtraction.LaborModel.ψ_deriv
#print axioms Incentives.RentExtraction.LaborModel.ψ_pos
#print axioms Incentives.RentExtraction.LaborModel.ψ_mono
#print axioms Incentives.RentExtraction.LaborModel.util
#print axioms Incentives.RentExtraction.LaborModel.θL_pos
#print axioms Incentives.RentExtraction.LaborModel.θ_lt
#print axioms Incentives.RentExtraction.LaborModel.ν_pos
#print axioms Incentives.RentExtraction.LaborModel.ν_lt
#print axioms Incentives.RentExtraction.LaborModel.attain
#print axioms Incentives.RentExtraction.quadrant_max
#print axioms Incentives.RentExtraction.LaborModel.Δθ
#print axioms Incentives.RentExtraction.LaborModel.payoff
#print axioms Incentives.RentExtraction.LaborModel.Accepted
#print axioms Incentives.RentExtraction.LaborModel.IncentiveFeasible
#print axioms Incentives.RentExtraction.LaborModel.Δθ_pos
#print axioms Incentives.RentExtraction.LaborModel.one_sub_ν_pos
#print axioms Incentives.RentExtraction.LaborModel.θH_pos
#print axioms Incentives.RentExtraction.LaborModel.neg_ψ
#print axioms Incentives.RentExtraction.LaborModel.f_mono
#print axioms Incentives.RentExtraction.LaborModel.f_nonneg
#print axioms Incentives.RentExtraction.LaborModel.slice
#print axioms Incentives.RentExtraction.LaborModel.beyond
#print axioms Incentives.RentExtraction.LaborModel.v_incr
#print axioms Incentives.RentExtraction.LaborModel.claim_2_labor_firstBest
#print axioms Incentives.RentExtraction.LaborModel.slice_pos
#print axioms Incentives.RentExtraction.LaborModel.claim_2_labor_firstBest_exists
#print axioms Incentives.RentExtraction.LaborModel.claim_2_labor_firstBest_not_IC
#print axioms Incentives.RentExtraction.LaborModel.claim_2_labor_order
#print axioms Incentives.RentExtraction.LaborModel.claim_2_labor_secondBest
#print axioms Incentives.RentExtraction.LaborModel.claim_2_labor_secondBest_exists
#print axioms Incentives.RentExtraction.LaborModel.equation_2_122
#print axioms Incentives.RentExtraction.laborExample
#print axioms Incentives.RentExtraction.claim_2_overemployment_printed_false
#print axioms Incentives.RentExtraction.TypeIC
#print axioms Incentives.RentExtraction.typeIC_iff_linearIC
#print axioms Incentives.RentExtraction.equation_2_126
#print axioms Incentives.RentExtraction.typeIC_iff
#print axioms Incentives.RentExtraction.rentTransfer
#print axioms Incentives.RentExtraction.rentTransfer_IC
#print axioms Incentives.RentExtraction.equation_2_134
#print axioms Incentives.RentExtraction.claim_2_ae_differentiable
#print axioms Incentives.RentExtraction.equation_2_135
#print axioms Incentives.RentExtraction.claim_2_same_points
#print axioms Incentives.RentExtraction.equation_2_128_131
#print axioms Incentives.RentExtraction.equation_2_130
#print axioms Incentives.RentExtraction.typeIC_strict
#print axioms Incentives.RentExtraction.virtualCost
#print axioms Incentives.RentExtraction.MonotoneHazard
#print axioms Incentives.RentExtraction.ScreenFeasible
#print axioms Incentives.RentExtraction.screenPayoff
#print axioms Incentives.RentExtraction.sbOutput
#print axioms Incentives.RentExtraction.sbMechanism
#print axioms Incentives.RentExtraction.cdf_continuousOn
#print axioms Incentives.RentExtraction.cdf_pos
#print axioms Incentives.RentExtraction.cdf_ends
#print axioms Incentives.RentExtraction.virtualCost_facts
#print axioms Incentives.RentExtraction.MonotoneHazard.virtualCost_strictMono
#print axioms Incentives.RentExtraction.antitone_mul_dens
#print axioms Incentives.RentExtraction.integral_rent_eq
#print axioms Incentives.RentExtraction.virtual_integrable
#print axioms Incentives.RentExtraction.equation_2_142
#print axioms Incentives.RentExtraction.equation_2_138
#print axioms Incentives.RentExtraction.sbOutput_spec
#print axioms Incentives.RentExtraction.claim_2_no_bunching
#print axioms Incentives.RentExtraction.footnote_2_31
#print axioms Incentives.RentExtraction.sbMechanism_feasible
#print axioms Incentives.RentExtraction.claim_2_continuum_optimal_iff
#print axioms Incentives.RentExtraction.claim_2_continuum_unique
#print axioms Incentives.RentExtraction.sbOutput_continuousOn
#print axioms Incentives.RentExtraction.equation_2_143
#print axioms Incentives.RentExtraction.claim_2_continuum_distortion
#print axioms Incentives.RentExtraction.equation_2_144
#print axioms Incentives.RentExtraction.virtual_surplus_zero_iff
#print axioms Incentives.RentExtraction.cutoffValue
#print axioms Incentives.RentExtraction.claim_2_cutoff
#print axioms Incentives.RentExtraction.claim_2_cutoff_inada
#print axioms Incentives.RentExtraction.equation_2_145_149
#print axioms Incentives.RentExtraction.uniform_continuum
#print axioms Incentives.RentExtraction.equation_2_150_151
#print axioms Incentives.RentExtraction.claim_2_tariff_choice
#print axioms Incentives.RentExtraction.inverse_continuousOn
#print axioms Incentives.RentExtraction.claim_2_tariff_deriv
#print axioms Incentives.RentExtraction.footnote_2_32
#print axioms Incentives.RentExtraction.claim_2_tariff_secondBest
#print axioms Incentives.RentExtraction.uniform_tariff
