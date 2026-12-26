/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact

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
